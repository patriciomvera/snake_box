import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906349229) (lf 16443416725) (lf 85771570872336)) (node (lf 113811198697611) (lf 12685058197) (lf 893029) (lf 16643981342)) (node (lf 32437673631771) (lf 7084401006900703232156) (lf 70926083956785) (lf 12885450816)) (node (lf 1876141) (lf 58829979607051) (lf 16376365244) (lf 1876141))) (node (node (lf 10134560903) (lf 26941189333009) (lf 16711885001) (lf 85772107743256)) (node (lf 7674638247921714299016) (lf 35737953558553) (lf 15638257863) (lf 15436374118)) (node (lf 3394345040695296950284) (lf 680003) (lf 134156727894194) (lf 15435874371)) (node (lf 100617059360903) (lf 15906611405) (lf 3293443) (lf 100617059360903))) (node (node (lf 1138699) (lf 864788446912512144) (lf 1810525) (lf 10201464856)) (node (lf 29139004497941) (lf 549472143847866410) (lf 1117020815994978472) (lf 11677769774)) (node (lf 35736342749201) (lf 1026937276964864194) (lf 8121147447) (lf 827482)) (node (lf 15637815465) (lf 62127843418129) (lf 3211577) (lf 15637815465))) (node (node (lf 42333143965709) (lf 133603213615283) (lf 14564335777) (lf 133051376877596)) (node (lf 1253401) (lf 33539064504349) (lf 62129722712141) (lf 128655075131446)) (node (lf 319523) (lf 5973352521) (lf 16712106216) (lf 16644874360)) (node (lf 129205167055019) (lf 14295916691) (lf 3211625) (lf 129205167055019)))) (node (node (node (lf 1335431) (lf 26391433527310) (lf 14161600663) (lf 100065222246416)) (node (lf 927837190414786698) (lf 65424767508519) (lf 1941733) (lf 12215148598)) (node (lf 32437673615379) (lf 576496490458316832) (lf 576522881958805552) (lf 12885729344)) (node (lf 30239724216359) (lf 129206509461643) (lf 1056887) (lf 30239724216359))) (node (node (lf 11208417415) (lf 62126769446957) (lf 14564368537) (lf 95667712540696)) (node (lf 5570453523) (lf 66524816023605) (lf 1044962122311188646) (lf 1335408)) (node (lf 121506572230805) (lf 1728707) (lf 13724904574675183108148) (lf 917571)) (node (lf 8486285992611741450374) (lf 423382350740144198) (lf 3195173) (lf 8486285992611741450374))) (node (node (lf 10403029131) (lf 32439150206995) (lf 14832803997) (lf 10940022812)) (node (lf 1237015) (lf 103916399648939) (lf 59930564976683) (lf 11677859886)) (node (lf 35736342700049) (lf 12027736542807803314182) (lf 13798705064518622167094) (lf 917594)) (node (lf 58827026571307) (lf 114912858316945) (lf 3293509) (lf 58827026571307))) (node (node (lf 918828892453732493) (lf 133603213598867) (lf 14497218720) (lf 12214255646)) (node (lf 3246879176145877778452) (lf 11658630518499585720364) (lf 15906726061) (lf 105565599039546)) (node (lf 1368227) (lf 14564270279) (lf 8255332459) (lf 136354877866086)) (node (lf 8633913991695749628042) (lf 6241820755) (lf 3244397) (lf 8633913991695749628042)))) (node (node (node (lf 1597579) (lf 11879702699) (lf 14094483606) (lf 113259361976336)) (node (lf 44531361882121) (lf 531454995955236886) (lf 57731273252903) (lf 12886237248)) (node (lf 102814874558603) (lf 106115489988768) (lf 67627683438643) (lf 12885819456)) (node (lf 56628540203047) (lf 5436448843) (lf 974943) (lf 56628540203047))) (node (node (lf 13745036271623) (lf 106114751783081) (lf 16711884953) (lf 10201096216)) (node (lf 12013707411) (lf 66524816023577) (lf 108807456308923179341512744) (lf 16644333688)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 136905641320629) (lf 16644595832)) (node (lf 3825541159) (lf 14027448523) (lf 3326245) (lf 3825541159))) (node (node (lf 13624270987) (lf 63225610002451) (lf 14832803997) (lf 105563585773596)) (node (lf 30238650327059) (lf 103366643826858) (lf 549498535348355114) (lf 105565330604086)) (node (lf 106113677893777) (lf 13490512007) (lf 70926621024345) (lf 15436914790)) (node (lf 58827026554891) (lf 14027432081) (lf 3162451) (lf 58827026554891))) (node (node (lf 25840603766799) (lf 8929061900174174208146) (lf 106993846205060452603936802) (lf 1597470)) (node (lf 7969714099905612644488) (lf 12953559227) (lf 1925327) (lf 12482986042)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 8255266875) (lf 16241279088)) (node (lf 4094042157) (lf 14564368595) (lf 3178869) (lf 4094042157)))) (node (node (node (lf 2617319431) (lf 1450033) (lf 14564368537) (lf 128652524994576)) (node (lf 2951695242168969052168) (lf 100617260679318) (lf 531481937547149350) (lf 13825761358)) (node (lf 1286173) (lf 12953452704) (lf 134706483716307) (lf 13826023502)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 8657969217) (lf 88859811120682653817520134))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 4501428942933745877018) (lf 10201374744)) (node (lf 12013756563) (lf 1531963) (lf 136904835915945) (lf 11677491246)) (node (lf 18144022470673) (lf 1745097) (lf 16712114357) (lf 128656685744206)) (node (lf 11879653543) (lf 44535523155985) (lf 3195179) (lf 11879653543))) (node (node (lf 7453250302387237781643) (lf 102816619602099) (lf 6375989279) (lf 15369207836)) (node (lf 12282175639) (lf 1548349) (lf 15906726059) (lf 12214550582)) (node (lf 10805780625) (lf 8486430125394151096454) (lf 4722911483303528431672) (lf 1876080)) (node (lf 102815948431499) (lf 63228026200147) (lf 3228003) (lf 102815948431499))) (node (node (lf 43433863667727) (lf 4094107701) (lf 8634112179769926238370) (lf 15435874334)) (node (lf 972865490711117960) (lf 12953559221) (lf 1695919) (lf 128655343566906)) (node (lf 1417385) (lf 1663051) (lf 16443482301) (lf 1417385)) (node (lf 12684992683) (lf 16443449557) (lf 3342711) (lf 12684992683))))) (node (node (node (node (lf 9518817198302440800262) (lf 8707709976289488486540) (lf 14564352199) (lf 9663922192)) (node (lf 113811198697607) (lf 16443220149) (lf 958565) (lf 11677319203)) (node (lf 50029859676187) (lf 1581121) (lf 576522881959002192) (lf 13087801408)) (node (lf 1876149) (lf 129206509478091) (lf 15839494332) (lf 1876149))) (node (node (lf 11208302727) (lf 35737416622097) (lf 14564270233) (lf 10200793112)) (node (lf 7674638256168252850312) (lf 66524816023607) (lf 15638257831) (lf 15704342563)) (node (lf 3394471143134332141588) (lf 811075) (lf 134156727763122) (lf 15436636262)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 3350935) (lf 127005875364007))) (node (node (lf 5033517067) (lf 1466419) (lf 51133398294557) (lf 133051108442136)) (node (lf 46731190542357) (lf 549472143847866394) (lf 1925227) (lf 15369355310)) (node (lf 18143888220177) (lf 1630279) (lf 7986896999) (lf 1876058)) (node (lf 1044931881915957384) (lf 62127843385361) (lf 3277117) (lf 1044931881915957384))) (node (node (lf 9887797121270329483274) (lf 102816619585683) (lf 14765719760) (lf 136349911810076)) (node (lf 31337759301653) (lf 33539064438813) (lf 13429720636300764741676) (lf 12214730806)) (node (lf 352291) (lf 7047094345) (lf 16712106200) (lf 128658296356966)) (node (lf 129205167022219) (lf 133604958691475) (lf 3228009) (lf 129205167022219)))) (node (node (node (lf 1597575) (lf 26391433494542) (lf 14497235142) (lf 102264245534736)) (node (lf 927837190414786694) (lf 531455546046693414) (lf 2007269) (lf 12482723875)) (node (lf 32437673615371) (lf 576496490458251296) (lf 576522881690370096) (lf 15369502784)) (node (lf 56628003282983) (lf 927853687049044106) (lf 1056863) (lf 56628003282983))) (node (node (lf 13355901063) (lf 62126769446953) (lf 136903762026649) (lf 100065759117336)) (node (lf 3025491222364862709779) (lf 66524279119897) (lf 1908841) (lf 16241279011)) (node (lf 121506572230797) (lf 1859779) (lf 13724918087123332661300) (lf 1597552)) (node (lf 8486322024707295297670) (lf 423382350740144142) (lf 3227941) (lf 8486322024707295297670))) (node (node (lf 13624254603) (lf 63225878454323) (lf 1810637) (lf 95667980976156)) (node (lf 17044108140563) (lf 103916399648923) (lf 58830516477995) (lf 133052584837166)) (node (lf 88521223381137) (lf 13893181639) (lf 2039929) (lf 16241279066)) (node (lf 58827831877675) (lf 14027448521) (lf 3342661) (lf 58827831877675))) (node (node (lf 1171471) (lf 6863008549520194945170) (lf 120960776274080) (lf 12482723870)) (node (lf 3246879176145877778440) (lf 11658617006051033448476) (lf 15906480301) (lf 12482797626)) (node (lf 1400995) (lf 15638012103) (lf 8255332443) (lf 15704391786)) (node (lf 1417261) (lf 7852433491) (lf 3260781) (lf 1417261)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 1777753) (lf 9664413712)) (node (lf 44533509398537) (lf 100617327796375) (lf 65427854647335) (lf 548899)) (node (lf 85772310036618) (lf 12953551024) (lf 4501537042520553046098) (lf 133053792796736)) (node (lf 56628003266567) (lf 7315529805) (lf 70376932425822) (lf 56628003266567))) (node (node (lf 22541666230281) (lf 97318524493969) (lf 136903761928345) (lf 13087473688)) (node (lf 10403111059) (lf 66524279021593) (lf 108807751456828358694338600) (lf 100067235512366)) (node (lf 8117414157133615890572) (lf 1646787) (lf 16443662549) (lf 13825163342)) (node (lf 3825606697) (lf 14027448519) (lf 3162407) (lf 3825606697))) (node (node (lf 11476885643) (lf 63225878437907) (lf 14832738461) (lf 13087506460)) (node (lf 30238650327047) (lf 103366643826842) (lf 549497984988561450) (lf 12214362166)) (node (lf 10805813393) (lf 15503843527) (lf 70926621024313) (lf 15704342629)) (node (lf 58827831861259) (lf 14027399313) (lf 3277139) (lf 58827831861259))) (node (node (lf 43432789811215) (lf 3825639475) (lf 106994141352965631956762658) (lf 13825064990)) (node (lf 972865490711134356) (lf 12685107381) (lf 1925295) (lf 12483076154)) (node (lf 1384611) (lf 15638143177) (lf 8255135803) (lf 16643981424)) (node (lf 7315267629) (lf 14832804051) (lf 3277173) (lf 7315267629)))) (node (node (node (lf 2617368583) (lf 35737416622125) (lf 1777865) (lf 9664593936)) (node (lf 88520417992841) (lf 12282282134) (lf 531481387455791142) (lf 737315)) (node (lf 33537050976269) (lf 1597507) (lf 134706483716275) (lf 737347)) (node (lf 100617059377319) (lf 14832771277) (lf 3162371) (lf 100617059377319))) (node (node (lf 110512261243017) (lf 864788446912544936) (lf 4501428942933745811482) (lf 15369175064)) (node (lf 14161240211) (lf 67624059232299) (lf 136904835670185) (lf 13087653934)) (node (lf 35736342749213) (lf 1876169) (lf 9150688575524852891828) (lf 13825343566)) (node (lf 11342766217) (lf 62127843434569) (lf 3244331) (lf 11342766217))) (node (node (lf 1155085) (lf 100617462112403) (lf 14832836817) (lf 126454307012636)) (node (lf 12282159251) (lf 35738222026805) (lf 15772442795) (lf 12214640694)) (node (lf 12953329817) (lf 1646665) (lf 4722911483302723125304) (lf 16241279077)) (node (lf 129205167038635) (lf 63228026183699) (lf 3260771) (lf 129205167038635))) (node (node (lf 113809185431691) (lf 12685058227) (lf 8929260084949279064226) (lf 15704342558)) (node (lf 1269787) (lf 12953559213) (lf 128658297176238) (lf 12483166266)) (node (lf 1482921) (lf 50033081294923) (lf 15906611389) (lf 1482921)) (node (lf 15906218155) (lf 14564368533) (lf 3187075) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 14564352151) (lf 10939924496)) (node (lf 783705509597364358) (lf 1499191) (lf 1876195) (lf 11678277678)) (node (lf 50029725442067) (lf 35738222010417) (lf 576522881959002160) (lf 113262583201856)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 134156258083004) (lf 1026919682631073954))) (node (node (lf 10134610055) (lf 62126769446959) (lf 16711884953) (lf 10200834072)) (node (lf 1204243) (lf 66524279136281) (lf 128108608413863) (lf 15704809578)) (node (lf 3394471143134332141580) (lf 1630403) (lf 133605831098546) (lf 15704342595)) (node (lf 127005875298439) (lf 1695823) (lf 3293453) (lf 127005875298439))) (node (node (lf 2730307288387953983499) (lf 32439284441139) (lf 51133398229021) (lf 136349643374616)) (node (lf 86321931657363) (lf 549472143847800858) (lf 67627280851019) (lf 126455514972206)) (node (lf 35736342732825) (lf 56630151028807) (lf 7986896951) (lf 15435874394)) (node (lf 1400875) (lf 12396716465226540220488) (lf 3178821) (lf 1400875))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 14765719712) (lf 1335326)) (node (lf 31337759301641) (lf 35738221977629) (lf 13429734148748914294828) (lf 133053121708086)) (node (lf 417827) (lf 7047159881) (lf 16712007896) (lf 15435956326)) (node (lf 8633913991695816810658) (lf 16309182611) (lf 3342697) (lf 8633913991695816810658)))) (node (node (node (lf 1204363) (lf 25841342136334) (lf 14497235094) (lf 105562780467216)) (node (lf 927837190347636870) (lf 531455546046693398) (lf 1892455) (lf 12483584058)) (node (lf 50031738740763) (lf 576496490189815840) (lf 1990771) (lf 126456722931776)) (node (lf 56628540153895) (lf 1053954476615417994) (lf 1007735) (lf 56628540153895))) (node (node (lf 13356032135) (lf 62126769446929) (lf 16711885001) (lf 102264782405656)) (node (lf 10134659219) (lf 35737953443865) (lf 66528037642343) (lf 16241680498)) (node (lf 121508719763613) (lf 598083) (lf 16712114419) (lf 16241942642)) (node (lf 1384489) (lf 423382350740111374) (lf 3260709) (lf 1384489))) (node (node (lf 10403045515) (lf 32439284424723) (lf 14832738461) (lf 100066027552796)) (node (lf 17044108140551) (lf 103916399583387) (lf 549498535348551754) (lf 136351119769646)) (node (lf 106113677893785) (lf 113812943986823) (lf 66528440295513) (lf 16643981402)) (node (lf 32438747488267) (lf 114912858284177) (lf 3211591) (lf 32438747488267))) (node (node (lf 25839664226311) (lf 8929061901273753084066) (lf 1859683) (lf 12885426206)) (node (lf 3246879176145877762056) (lf 106115557187765) (lf 1067481769849749676) (lf 13087752250)) (node (lf 1466531) (lf 14564335817) (lf 8255332411) (lf 133056611369066)) (node (lf 4094009387) (lf 5704933397) (lf 3309933) (lf 4094009387)))) (node (node (node (lf 1597587) (lf 11745452199) (lf 66526426865689) (lf 15369109520)) (node (lf 1771031555610981269512) (lf 12282380454) (lf 531481937547378758) (lf 1335363)) (node (lf 102265051635858) (lf 12953551008) (lf 4501537042520553046066) (lf 136352327729216)) (node (lf 56628540137479) (lf 14027432139) (lf 8658034801) (lf 56628540137479))) (node (node (lf 40133852274697) (lf 106114751783057) (lf 4501428942933745877066) (lf 113259898847256)) (node (lf 12013723795) (lf 94300641405253634983526424) (lf 108807751488355205353373736) (lf 102266258800686)) (node (lf 1318945) (lf 1679555) (lf 16443662517) (lf 15369617486)) (node (lf 7046832169) (lf 936862535504150670) (lf 3211559) (lf 7046832169))) (node (node (lf 13624369291) (lf 92487031301390908245950482) (lf 6376087631) (lf 113260167282716)) (node (lf 10268893331) (lf 103366643761306) (lf 15906726115) (lf 13087719478)) (node (lf 12953329821) (lf 13893165191) (lf 4722911483303528562776) (lf 15705350250)) (node (lf 90068884532266470469812234) (lf 941365585509941392) (lf 3318163) (lf 90068884532266470469812234))) (node (node (lf 43433863553039) (lf 4094074931) (lf 106994141370980030466244642) (lf 737310)) (node (lf 972861642219094152) (lf 12685107373) (lf 1892559) (lf 15369453626)) (node (lf 1417379) (lf 14564270217) (lf 16443613405) (lf 136355683172466)) (node (lf 7315365933) (lf 16443416787) (lf 3342709) (lf 7315365933)))) (node (node (node (lf 4765048839) (lf 26941189365777) (lf 2040025) (lf 133050571571216)) (node (lf 114910844559497) (lf 100617260679318) (lf 15638257891) (lf 1335386)) (node (lf 51131384569869) (lf 581699) (lf 134706483585203) (lf 1597530)) (node (lf 100616656707719) (lf 15906513101) (lf 3187075) (lf 100616656707719))) (node (node (lf 900803498022609030) (lf 797232803100295312) (lf 4501419935184131276826) (lf 126454038577176)) (node (lf 14161436819) (lf 67623924949035) (lf 1117020816129425608) (lf 113261375242286)) (node (lf 18144022437905) (lf 1745101) (lf 8121147507) (lf 133054732320846)) (node (lf 15637749927) (lf 44535523123217) (lf 3162419) (lf 15637749927))) (node (node (lf 15944059559947) (lf 133602945179827) (lf 14832836769) (lf 128653330300956)) (node (lf 12282159239) (lf 35738222026797) (lf 1062978719843958954) (lf 15369420854)) (node (lf 12953329809) (lf 5436416071) (lf 136905641238745) (lf 16242221170)) (node (lf 129204227498123) (lf 12470512450370236071954) (lf 3309923) (lf 129204227498123))) (node (node (lf 96216999387271) (lf 12148170901) (lf 827491) (lf 917534)) (node (lf 17044376608787) (lf 12953559197) (lf 62129722695761) (lf 133053390143546)) (node (lf 1876137) (lf 58829979639883) (lf 16376496348) (lf 1876137)) (node (lf 12685025453) (lf 16443482325) (lf 3219847) (lf 12685025453))))) (node (node (node (node (lf 1204359) (lf 26391433527334) (lf 14564253847) (lf 95667175669776)) (node (lf 927820697673220230) (lf 31339772796967) (lf 1908965) (lf 12214255651)) (node (lf 50031738724379) (lf 576496490458316848) (lf 508966138500743216) (lf 12885639232)) (node (lf 1368103) (lf 129206375243915) (lf 1056891) (lf 1368103))) (node (node (lf 11208351879) (lf 62125695688721) (lf 16711885013) (lf 10939990040)) (node (lf 3422724115) (lf 35737953542169) (lf 15504007335) (lf 917539)) (node (lf 121506840682651) (lf 1663171) (lf 2007157) (lf 15705071722)) (node (lf 6715398561535624495238) (lf 44535523139655) (lf 3178789) (lf 6715398561535624495238))) (node (node (lf 9597722763) (lf 63225610018867) (lf 1810645) (lf 10469228572)) (node (lf 954862087519248530) (lf 549471593488007194) (lf 67627280850987) (lf 128654538260526)) (node (lf 35736342732817) (lf 56630151012359) (lf 7986798647) (lf 15704342618)) (node (lf 32438747504683) (lf 14027448525) (lf 3195205) (lf 32438747504683))) (node (node (lf 918828892453707914) (lf 133602945163411) (lf 14765654176) (lf 11677319198)) (node (lf 3246771085906328846344) (lf 35738221912093) (lf 15906726093) (lf 136351656640566)) (node (lf 811043) (lf 14027399367) (lf 136905574121688) (lf 133056342933606)) (node (lf 8633859947400709554314) (lf 1089987672217763986) (lf 3178861) (lf 8633859947400709554314)))) (node (node (node (lf 1335435) (lf 97318524510375) (lf 14497136790) (lf 13087408144)) (node (lf 1187857) (lf 531455546046595094) (lf 65427989127239) (lf 12885426211)) (node (lf 102814874558611) (lf 106115557105825) (lf 65428660183091) (lf 128655746220096)) (node (lf 30239724199943) (lf 1679437) (lf 1007711) (lf 30239724199943))) (node (node (lf 1122313) (lf 106114751783085) (lf 14564270233) (lf 105563317338136)) (node (lf 10403094675) (lf 66524816023593) (lf 66528037642281) (lf 16643981347)) (node (lf 121508719730837) (lf 696393) (lf 136905641320661) (lf 16643981379)) (node (lf 3288670247) (lf 423381800648753166) (lf 3309861) (lf 3288670247))) (node (node (lf 11476787339) (lf 63225878470707) (lf 1810589) (lf 102265050841116)) (node (lf 30238650343447) (lf 102816351084699) (lf 549498535348551722) (lf 102266795671606)) (node (lf 10805813401) (lf 15503794375) (lf 66528440295481) (lf 15435874405)) (node (lf 58827831894059) (lf 14027448465) (lf 3211601) (lf 58827831894059))) (node (node (lf 43431850270727) (lf 8929043885775664726162) (lf 63229100089443) (lf 548894)) (node (lf 720660063086346376) (lf 106115557187757) (lf 1925351) (lf 113262180548666)) (node (lf 1859747) (lf 15638077641) (lf 8255266907) (lf 136355146301546)) (node (lf 7315234859) (lf 7852466261) (lf 3285391) (lf 7315234859)))) (node (node (node (lf 873787397950750854) (lf 792729753094504590) (lf 1777877) (lf 126453501706256)) (node (lf 2951695242168969052172) (lf 12282380438) (lf 531481937547378726) (lf 1597603)) (node (lf 102265051635850) (lf 106115489988768) (lf 4501537041969656250418) (lf 13825065027)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 8658034753) (lf 88859811084653856798556166))) (node (node (lf 84122371432583) (lf 106114751766673) (lf 3468402267056396386330) (lf 10201284632)) (node (lf 14161207443) (lf 94300641436780481642561560) (lf 136904835915977) (lf 105564793733166)) (node (lf 18144022470681) (lf 1679561) (lf 16712114389) (lf 126457662455886)) (node (lf 7046897705) (lf 1712209) (lf 3162411) (lf 7046897705))) (node (node (lf 13624500363) (lf 92487031319405306755432466) (lf 6376087583) (lf 10469720092)) (node (lf 10268893319) (lf 102816283967642) (lf 15906726091) (lf 113261912113206)) (node (lf 106113677861009) (lf 15503777927) (lf 4722911483303528562744) (lf 917605)) (node (lf 102816082665643) (lf 1728595) (lf 3162467) (lf 102816082665643))) (node (node (lf 43432789794823) (lf 7852171315) (lf 133606435250403) (lf 1875998)) (node (lf 972865490711134344) (lf 12685107357) (lf 1892527) (lf 126456320278586)) (node (lf 1482915) (lf 8560262142083443769480) (lf 16443613373) (lf 1482915)) (node (lf 11879686315) (lf 14832836821) (lf 3252619) (lf 11879686315)))) (node (node (node (lf 9597689991) (lf 35737416622121) (lf 1777817) (lf 136349106503696)) (node (lf 7674566190327676371080) (lf 31339772813337) (lf 128108608643239) (lf 15435874339)) (node (lf 2213753419977885646860) (lf 614467) (lf 134156727894226) (lf 1876163)) (node (lf 127005875314855) (lf 14027432077) (lf 3285391) (lf 127005875314855))) (node (node (lf 900812294115631238) (lf 864788446912544912) (lf 4501428942383386017818) (lf 128653061865496)) (node (lf 15944596496403) (lf 270248416591036442) (lf 1049465172316979368) (lf 11677679662)) (node (lf 35736342749209) (lf 1876173) (lf 8121147495) (lf 136353267253326)) (node (lf 11879653513) (lf 62127843434513) (lf 3277107) (lf 11879653513))) (node (node (lf 24740957921293) (lf 102816485367955) (lf 14832771233) (lf 10469900316)) (node (lf 819738705199775878) (lf 35738222026781) (lf 1941613) (lf 126456051843126)) (node (lf 864779649611399312) (lf 7047028807) (lf 136905574121688) (lf 16643981413)) (node (lf 102816082649227) (lf 16309199059) (lf 3342691) (lf 102816082649227))) (node (node (lf 113809185431687) (lf 16443154611) (lf 860261) (lf 16241279006)) (node (lf 17044376608779) (lf 12684992669) (lf 70926084153425) (lf 136351925076026)) (node (lf 1482925) (lf 50033081278475) (lf 16376496316) (lf 1482925)) (node (lf 15906250925) (lf 14832803989) (lf 83572547584016) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ada3bbc48109c5 0x18323bcc227045a 0x1de63bc8607044a 0x142a3bdc53f0929) (w 0x1c4104477d8ef2 0x1e06111830c8eff 0xc323c1c1910935 0x108c1a04785845a)) (q (w 0x12b429f85548847 0x1e262b985928f0f 0xa2a3c5c53f0b25 0xf341a0478d8546) (w 0x17dc2f443cd8792 0x81a271c4e30b56 0x99416845e98322 0x1e46112830c8f1f))) (q (q (w 0x103a3c9c2df0cbd 0x15c4378479581ae 0x90410147978ade 0x13c040807b008e) (w 0x1b7a3ccc00f030a 0x1da23cdc53f0a82 0x1e6e3cd86e70a8e 0x1e763b2819f0dc5)) (q (w 0x8223bec4ad0ef9 0xd4c30b479f839e 0x16f62fd85bc8f43 0x9560b882550b4e) (w 0x1e8e1b3836d081d 0x156a3d2c4ad0931 0x10942b247a7895a 0x1eae29685228f53)))) (q (q (q (w 0x1a7638e869d002d 0x1eb6378810f0222 0x1a463818691002d 0x1a36376868d002d) (w 0x16c419885a30b95 0x111c1e583408f5f 0x1ec623284690896 0xd0422583c708cd)) (q (w 0x1ece3d8842f0852 0x112c3dac4470681 0x160c0ff83168f6f 0x106421147b985f6) (w 0x1d0c3d987328847 0xc042bf47bb8e3a 0x6040c184890916 0x45c00681148603))) (q (q (w 0x45e1e38340822b 0x1ef6244848b0af9 0x1efe39f85410dad 0x1a2636a8689002d) (w 0x1f0617d822f062d 0x16a23e1c1bd0309 0x17060b885c10bfa 0x16b412b859f0b7d)) (q (w 0x16fe2e283308b3f 0x1f16244848b0afd 0x19a43e3c5410d01 0x5c42d185b08f93) (w 0x16c629685628b47 0xbbc18981f705a1 0x122c29887c28f97 0x1f0e0b485630aca))))) (q (q (q (q (w 0x1f36242848b0a41 0xb423e7c2f105a5 0x10423e8c2d300a6 0x1c4a3e9c3250652) (w 0x1c523eac7150a7a 0x5c23ebc6d10a82 0x14b429044e389c6 0x1f6e296855e8fb3)) (q (w 0x1f762ca85990e29 0x31a3efc39708cd 0x4be14083ff025e 0x1d1a140c27b0529) (w 0x1f863cb86f90ae6 0x199a3f1c0ad025d 0x196a3f2c6bd08b2 0x1d323f3c6f705be))) (q (q (w 0xad23f4c68108ae 0x1aec00b42b58b82 0x4a406347eb8d0a 0x5a057c0af07fe) (w 0x31a094c7190d32 0x122c28f43ff84fa 0xf842064699890a 0x6a220cc4190fdb)) (q (w 0x40432d41a982d2 0xb423f7c6f70cf2 0x15823f8c2ed04b2 0xa5a3f9c4870916) (w 0x93c16147f584c6 0x1b640c887448fef 0x1fee1eb85128ff3 0x14223fec2190411)))) (q (q (q (w 0x71410647ff844e 0x200e0e7820c9003 0x169c402c5fb0b35 0x744403c1710006) (w 0x33c14748098392 0x203611182089017 0x166e2ce859b0005 0xa3a2cec2430521)) (q (w 0xa84147480f854a 0x204e09a83089023 0x191240ac2d90611 0x1b3240bc2a10546) (w 0x156240cc6ff039e 0x121423d481b854a 0xa8c186447b82de 0x207e16f8308903b))) (q (q (w 0x208629382d90b01 0x14ea411c2270411 0x644105482587f2 0x20a6067828c904f) (w 0xb64162482b854a 0x20be26f8582905b 0x160a418c2d90615 0x17ec2e8483387fa)) (q (w 0xbc42c045d18b8a 0x1b24111861a906b 0x20e61028225106f 0x1e9a41bc779106d) (w 0x155a41dc5910b16 0xa9438a483d8a4e 0xd2c20b8340907f 0x1c1a420c411081a)))))) (q (q (q (q (q (w 0x103a421c66d08ae 0xd02422c41b0696 0xb41da484787ee 0x2cc2064849804e) (w 0x21361fc83409097 0x213e20b841b0681 0xd02428c3550821 0xfcc1a04853885a)) (q (w 0x9040bc823e90ab 0x90625581c2847f 0x159242bc4ab0931 0x12b428248598956) (w 0x21760e0856490b7 0x45a42fc2190a15 0x189c00b41178796 0xecc20546278c66))) (q (q (w 0xc62431c46910c3 0x21960bd817f047a 0xcc400188050b89 0x2fc01a80310b8b) (w 0x50c07480eb0186 0x13dc2798478900b 0x914126880690cf 0x5ce0b98016848b)) (q (w 0xa72434c46d0a41 0xe6c232486b84ca 0xec43ef486d88d2 0x142a3efc4f1071a) (w 0x89c105486f895a 0x21ce13282d690e3 0x5c243ac2ef05a9 0x7f418a47af8f5e)))) (q (q (q (w 0xefc28448778632 0x21ba43dc22710f3 0xdb4232487d877e 0xfe42be487f88ce) (w 0x220e296857c9103 0xa5a23cc48508f1 0x108c3ca488584ca 0x1acc03886088f2b)) (q (w 0x167e2cf8170910f 0x222606d80dd002d 0x119a445c2650a49 0x164a446c15d07a2) (w 0xacc075488f8a7a 0xdfc2e240338066 0x40416245c586f6 0x224e20e840c9123))) (q (q (w 0x225613f851d0a75 0xf5244bc5970611 0xce4231846502a6 0x16642c94899867a) (w 0x2276086843a9137 0x10ea429c42710a5 0x227e2b7837d0206 0xb42269c37d09a5)) (q (w 0x1882450c27f0506 0x1042451c5ff0272 0x99429048a586a6 0x22a62ca86c8914f) (w 0x1b22455c2fd0629 0x21ca456c77b095a 0x14cc28f48af83c6 0x22ce11c83189163))))) (q (q (q (q (w 0xcc245ac1b90351 0x1e1c36445cb8b96 0x1dee256877a916f 0x1eca456c8ad0d89) (w 0x135428f48b982b6 0x11542c948bb8a66 0x22de45b86c4917b 0x22fe205802b0819)) (q (w 0xc52460c77d0d99 0xd6420548c382b6 0x10742b148c5917e 0x232620e8462918f) (w 0xa5414b80290351 0x22ec27383409197 0x10e245dc6bb0d86 0xfd42b148cd821a))) (q (q (w 0x139c1ef8340919f 0x22ee45d86bb0d86 0x23461d0839d08c5 0x214c46748d38682) (w 0x149c3c348d58682 0x235e05b82968f0f 0x148246cc4b90ac9 0x2312298c53104ba)) (q (w 0x236e35d841d09e2 0xa5a46ec10d058d 0x1f0c14a48df8486 0x1b0c3db88828f87) (w 0x6f425f48e18d76 0x17262e4833091c7 0x13c446284130aa9 0x22ec3db857d0a4e)))) (q (q (q (w 0x14fc2ca86c30d76 0x1b2446d86cd095a 0x16542aa48db8d8a 0xa5a472c4ad0a7e) (w 0x107446248e781b2 0x23ae03983aa91d3 0xcc2476c0730759 0x214c2b145d18ba2)) (q (w 0x22762b9889c91df 0xc4a478c4470af9 0x1edc2be48f385b2 0x236e27788da91eb) (w 0x23d247bc3530815 0x1b0c35d88bb0a32 0x1e1c47a48f991b6 0x232423186cd0826))) (q (q (w 0x22ec26e8397072a 0xd0447c86c90d8a 0x1b0c35d88db07be 0x1e1e0818438872b) (w 0x1aec1ef844b0681 0x1b3247dc8db0d86 0x22de209841d116e 0x1b0c35d851d11e9)) (q (w 0x22240ee87c291fb 0x151c36686b3052e 0x1b1435d86850a7e 0x1a16150830c83bb) (w 0x160c44182f11181 0x7742c985730d6a 0x1b1423183b707a2 0x1af435f84550d92))))))) (q (q (q (q (q (q (w 0x148429388b709e2 0xd041ca88fb11fa 0x22ec35d86c307be 0x1b320eec8f911b6) (w 0x7741cac8e10b2a 0x11ea0eec8bb0d92 0x2c41ff447b8656 0x11e60b7847887ff)) (q (w 0x69a138c16d04e1 0x5a40d541a782d2 0x14ee245853a8357 0xf9a137c16d04dd) (w 0x5ac0f243e78652 0x79e0b581e683cb 0xd621c5c3270715 0x5b41364359864a))) (q (q (w 0x9ae0b6826a84db 0xe320f4c16b03d1 0x1224276438d864e 0x12f624384bc89db) (w 0x130225fc487097d 0xc0c41b44c1890e 0x209624588248f87 0x225241bc16f10cd)) (q (w 0x11fc25848678916 0x14a624185288963 0x7521a4c31d0691 0x11fc25941d582c6) (w 0x12d623f84b48967 0x95a295c4830a55 0x1204272425782ca 0xf7619083dc89cb)))) (q (q (q (w 0x65a0ccc1610331 0x59c239419782c2 0x11c60b3847088e7 0x106223ac16708e9) (w 0x59412a441981aa 0x2226224889884ab 0x2022420c7d31081 0xc7c2e2480982c6)) (q (w 0x225622c88ec8b8b 0x5c2001c5a10005 0x16a40b845a18b4e 0x16a62d581708b4f) (w 0x5c22d5c5ad02e1 0x171c19841718b5e 0x15262fc85488663 0x16ca2d6c5fb0bad))) (q (q (w 0x17ec2db45af8bf6 0x16de2fe85b88b67 0xcc22d3c5fd0b4d 0x17dc2ec43318bfa) (w 0x171e2fb85e28b73 0x176a2d4c5f70b51 0x17bc2f545d78bde 0x16ae2f785aa8bb3)) (q (w 0xa2d2c5d50b49 0x17542e440038baa 0x5a60b480168b93 0x5a0bbc177002d) (w 0x5ac00b416f82de 0x5b60b6801682d7 0x5a0bac175002d 0x199400b45d58d2a))))) (q (q (q (q (w 0x178e35080168bb7 0x5a2f5c6ad002d 0x192400b45ef8d52 0x17e635880168bef) (w 0x5a2fdc6a5002d 0x240c240178c0a 0x3e00781848013 0x612009c0130309)) (q (w 0xc8c23941858d2e 0x11c6191847088e7 0x11ca23ac32308e9 0x11f4238447388fa) (w 0x11d623e847488e3 0x20da2fec32b08f1 0xfd44334605890a 0x5be195816e8c93))) (q (q (w 0x6122eac31b0ba9 0xe7427641858e3e 0x176e33885da8ccb 0x17aa2f1c7230bc5) (w 0x1cac2f745eb8e5a 0x17de32985f68bdf 0x17ea2fcc7310bf1 0x183c00b45fb8e4e)) (q (w 0x1a562a0878c802f 0x227234bc3270fbd 0x16543be46a188ae 0x1aa62a0882a8d4b) (w 0x772356c78b0d99 0x11e445841dd89de 0x23d223cc1dd0d76 0x1aec256850309be)))) (q (q (q (w 0x1b2446a86cd0d86 0x1aec361834107ea 0x235436646b18d8a 0x118c1db86b11152) (w 0xd0423c83f307e2 0x6a223cc6bb0d86 0x240b640238046 0x115c33346b1801e)) (q (w 0x15bc3c5871f8d7e 0x1df60ee86c70d7e 0x164a3c6c2b1103d 0x1df436247df8ade) (w 0xdf421a477d8d9a 0x219e463877c906f 0x219c45485630d99 0x219c45486cd083a))) (q (q (w 0x226645e86bc90cf 0x44a44ec05303cd 0x1eda45bc2d300a6 0x226245dc6c30d76) (w 0x14fc45d8463078e 0x1afc2b786c50d9a 0x14b423c81dd0d8e 0x10743be447990ce)) (q (w 0x22a4366447988f2 0x219c23c852d0efb 0xe561ca86c888f3 0xfd42924867873a) (w 0x137c47848998a42 0xdf42b7846d099a 0x22f61a183a89177 0x1b1c35f85331175)))))) (q (q (q (q (q (w 0x77435d86c30682 0x230615883089177 0x22ec46ac4f50d79 0x1b0c1a088b108f2) (w 0x80427648b18d76 0x111c47888bb8b02 0x22c4476c3f511c3 0x77435d86c30682)) (q (w 0x181c47586669163 0x181c3bc887891e3 0xefc475487982a6 0x119a47cc60711d7) (w 0x23ee22683d102a6 0x164a46ac37d11a9 0x243f548fd8a82 0x22723f5c00f0026))) (q (q (w 0x160c16982d109d6 0xdf447848ff8896 0xedc1e883c70d7a 0x23c645881dd0d8e) (w 0x13d435e88eb0d91 0x235444686670c0e 0x20542c148d58896 0x240615888b10896)) (q (w 0x1ad247fc26511fd 0x23f435988ff103e 0x137c43c864b102a 0x15bc27a86bd1202) (w 0x1adc1588467026a 0x1b34363847911aa 0x23c4231841f0c52 0x77436488b10896)))) (q (q (q (w 0x220c1ce88c883bb 0x776458844b03ba 0x160a23cc24310d1 0x6e414a481585e2) (w 0x1c7c0ee86be90d3 0x22c41d0839483bb 0x1074366439583ba 0xe5423188799152)) (q (w 0x7760ee88b110ce 0xeb21cac46f0a25 0x1712433c06f068e 0x1e1c33348a987b6) (w 0x1aec36187b48f0f 0x22c62b585928f6b 0x223a46ac1dd0d96 0x1b2c36688f18ad6))) (q (q (w 0xac43d348fd83ba 0x20842ac47a78d8a 0x178425848218612 0x13bc36244b18b4e) (w 0x1c7c47e86be8bc3 0x23fe1be83a891fb 0xc6418a81fd0479 0x240e44786cc9203)) (q (w 0x2352482c5370ac5 0x1b2c27786c50a86 0x15f246ac6bf03ba 0x241e29b88bb9176) (w 0x1b0c1a088fd0f6a 0x1ed638f88d50d76 0x14ea46ac0bd11ad 0xd0c20848d78506))))) (q (q (q (q (w 0x15f446b858291fb 0x13340f784e491af 0x1fae36187ea9213 0x20da2e8c5d107b9) (w 0x114c1a0490b87ae 0x23c435f445388a2 0xf5c21a490d8d9a 0x235c1fb8880921f)) (q (w 0x102c05b83e69103 0xf7c28f48d7881e 0x14d429049118a66 0x168c2f2491384ba) (w 0x24561a7840a8bcb 0xb5248bc5271069 0xd5c207491985e2 0x246e13d826e86af))) (q (q (w 0x148248ec3510681 0xb5248fc53504c2 0x2272490c1e30222 0x3e2491c2d303ee) (w 0x1f8e18a80f70fc6 0xce4492c36711ad 0xce41a788d6924f 0x243648686ca9253)) (q (w 0xc5a495c2650529 0x12b435282f110be 0xedc1e984ef0d8a 0x1b2242fc6c903ba) (w 0xbc418a47a78f4e 0x13bc3d386b7125b 0x11a4209842f0c52 0x15bc35a86c710be)))) (q (q (q (w 0x1afc36685930ae6 0x23aa3d3c90d03ba 0x181c33386c706fa 0x106c23483d309de) (w 0x1b243d3853f0d8a 0x24340ee86cd0d7e 0x3e405680c68f4f 0xefc35240ad81ee)) (q (w 0x3e61be83aa818f 0x181c33386c700e6 0x118c1db83d309de 0x1b342c9853f0d8a) (w 0x106c35f890d03ba 0x20ba42fc90d03ba 0x12b4352850305e2 0x1b1c35a84ef0d8a))) (q (q (w 0xedc1e9856f0ae6 0x77436684630d7e 0x106c42f86c9121a 0x1e1a417c90d03ba) (w 0xd3c3c3c40b07ae 0x1b342c9853f0d8a 0x1174220890d03ba 0x1afc227864b0f4e)) (q (w 0x1f0c186485f905e 0x181c06386c8925f 0x13bc362815b02b2 0x7c42d185f4818f) (w 0x63413a83ef0a52 0x155c2ad8309061a 0xac4067828f051a 0x17b40f987769263)))))))) (q (q (q (q (q (q (q (w 0xe9c2e4850b0a06 0x11b421b88ad06f6 0xfbc291852107ae 0x9942ab855b0a4e) (w 0x1b0415889310d66 0xd6c28686830d72 0x18a42c68441026a 0x113c3258103018e)) (q (w 0x1e9c36484ad0cce 0x15bc36384ef0d8a 0x217c2b986b503ba 0x1b34486882f0d7e) (w 0x7ce10c8312818f 0xbc430383bf0a16 0x12b406386b702ba 0x1ad427786c50d92))) (q (q (w 0x217c2b785730d8e 0x31e36687a70d7e 0x1a0e36285430b25 0xd5a359c351081d) (w 0x10ac1a046b581ba 0x129414d442b8866 0x1b0606c8565081e 0x160a3d3c5390ac1)) (q (w 0x1602417c4e905ea 0x65a42fc53905e6 0x2e413748ad8b6a 0x15dc486c2d105aa) (w 0x13bc23d493189b2 0x17862a185e09267 0x160a49ac36f0ac9 0x1afa17fc4e905fe)))) (q (q (q (w 0x1ed2458c6cb1162 0x22c249bc339067a 0x22f22f0c6cb0bc2 0x13ac2c148b1876e) (w 0x24e61a188d6917b 0x1edc46488b111ad 0xdf436186bb096e 0x24dc35f85e10d8e)) (q (w 0x1a0c0638565018e 0x178636586bf0ad6 0x31a1ecc3d91151 0x102a2f0c5e1083a) (w 0x1602341c8db06d6 0xe6c1a048a98402 0x236e13282d29163 0xc4a47cc8f90ccd))) (q (q (w 0x994465493b85de 0x11d42d685a0927b 0x250621685b0927f 0x31e06385e103ba) (w 0x15fa2f0c1c1097d 0x241c1a0494389d2 0x25161b7855e920f 0x251e19c834b11ad)) (q (w 0x8a6114822b0b45 0xc52115c2f105a1 0xe5c423415182a2 0xf9406d840c9293) (w 0x253613d826a9297 0xf9a42ac39710a9 0x12e42b0494f87e2 0x254e19e84ec92a3))))) (q (q (q (q (w 0x25561a583e50815 0x240a4abc50d128d 0x1b2c35f856b083a 0x1b2c4ab87b69207) (w 0x24dc08b890308c6 0x31c35e86bb0d86 0x240c20d81dc9207 0x24dc2d88902926f)) (q (w 0x1e1e1a587869207 0x1b142b789030d59 0x1af427884f50d8e 0x158a063c6bf018e) (w 0x57447c46ad8a72 0x1b1606385990d6e 0x11a4233842d0f6d 0x1174273857c91f3))) (q (q (w 0x24e22aec8530aba 0x111c21c83d70d06 0x161c2ae84630882 0x1aec36188f90d7e) (w 0x1a0e43c80c68abb 0x24e4296855d0abd 0x199c1df8103112a 0xdf40ae86c70c0e)) (q (w 0x11a42cc86c50d6e 0x118c227864b088e 0x1afc35e80c70d06 0x1576063877d0d92) (w 0x1b160ee852d1289 0x181c44a89051271 0xedc232815d0cce 0x1b1436485990d6e)))) (q (q (q (w 0x31c2ae86bd0d06 0x181c49a87b68c0f 0x157434186c30d76 0x1e1a2aec0c70efa) (w 0x11042ae86bf0b0e 0x192c35d86c30f6e 0x31c3418463089e 0x165448286cc8c0f)) (q (w 0x31c30386c9022e 0x157435d86c30d06 0xe561eb8394818f 0x15fa2aec3c710a5) (w 0x146c26e460783fe 0xa405b81688c97 0x1af61aa840e8d07 0x1b0e2d085b303a9))) (q (q (w 0x822362c56f0dc1 0x107c20746c7838a 0x1df615886e68d9b 0x5aa3c3c1e105ad) (w 0x8b4185487980a6 0x24d603c82089207 0x5c249bc2250615 0x1a224a2c21b043e)) (q (w 0x2436e8013001e 0x256613d858092af 0x119a4abc6dd12ad 0x9a4169495b879e) (w 0x7f40ff858292bb 0xb5405c82d092bf 0x258e1be843a92c3 0xed2267c1cf099d)))))) (q (q (q (q (q (w 0x82a4b2c35500fe 0x9fc1374967830e 0x25ae158879092d3 0x202a4b6c22d0a15) (w 0x25c60c8896f854a 0x149428f827f04d5 0x10341b4835892e7 0x68c14d49758822)) (q (w 0x21441f8840e92ef 0xd3c1a0497986aa 0x5ec138829692f7 0x182a4bec29b0352) (w 0x1fcc3b0497f844e 0x260e11286849303 0x2616191847d100d 0x15fa4c3c0750415))) (q (q (w 0xb5416984d90c92 0x262e11282089313 0x45a4c6c4f50bf9 0xc2a4c7c4690892) (w 0x157447c49918446 0x17402f88069327 0x41405f8122900f 0x26562378514820b)) (q (w 0x9aa4cbc52d114d 0xe5c13d84dd0592 0x2666273857d0afe 0x26644cdc32910a5) (w 0x14b4290851f017a 0x14b42b1854b1302 0x16641df896c9333 0x26761df889492db)))) (q (q (q (w 0x267e03a80790c05 0x267c33980710c21 0x1f963f280c69343 0x19524d1c3bf0a15) (w 0x269637786730202 0x1bec33e81010cbd 0x1c1403c866c934f 0x3c00485ea9353)) (q (w 0x8bc35845eb8eba 0x19dc00949ab8462 0x3c004868c935b 0x2434e49af8dea) (w 0x19dc00749b1801e 0x19dc00449b38bb6 0x26ba4d6c9ad1366 0xff429d49af8026))) (q (q (w 0x1a424d9c5830afe 0x1c2c004800f0026 0x26de17a890c936b 0x13b2419c8330a75) (w 0x26e62c0857f0742 0x15f24ddc1fb09d9 0x181429048a99152 0xe3e1c78804937b)) (q (w 0xa724dfc3e512e9 0xf841a049c18342 0x2716296857e9387 0x2624e3c46f0dbd) (w 0x8c40c24035806a 0x103445f80de9393 0xf441e983409397 0x22c61fe88b087a3))))) (q (q (q (q (w 0x15842b1837311c5 0x1ec03f85da939b 0x273e112885a80ff 0x19d24e8c2f10625) (w 0x160a4e9c67f0ad6 0x23c2458c57f1162 0xbcc2bf49d588aa 0x14dc08b49d78a72)) (q (w 0x235c003835893b3 0x11dc48849db87ce 0x277e1f2852493bb 0xc624f0c4f5097d) (w 0x2f413849e38462 0xf524f2c27f0a3a 0xa524f3c339067a 0xdac46249e984fe))) (q (q (w 0x17f429249eb8816 0x27be17d831293db 0x2d413849f1845e 0x16124f9c29b052a) (w 0x161619e844709da 0x15924fac22d0a11 0x27e620589f786d6 0x11a2033c04b00cd)) (q (w 0x40416149fb909e 0x27fe03c86d693fb 0x1992302c32b0c09 0xca4341466583fe) (w 0x238e24388e28d07 0x2152193c3271291 0x4c35848558652 0x252606e89c08d63)))) (q (q (q (w 0x249a44fc455113d 0x59c4c2492786da 0x133e2b884ce82cf 0x27e24c2c595139d) (w 0x2c3ca49c18842 0x174619085d08f2b 0x23aa4e6c7f31399 0x1404548eb88b2)) (q (w 0x61435840898112 0x1ac621089468117 0x1f7a4c1c5991305 0x16643c847df88aa) (w 0x27e602a838c939f 0xc4a4d7c6f5135d 0x1c0d44a0185f2 0xd642074a0384e2))) (q (q (w 0x281e012829a940b 0x2732504c52d1399 0x2ec2924a0b8346 0x283e505829a941b) (w 0x28464ba80bd052d 0x12ca037c06f0131 0x129c29044b38bca 0x20c04085da8bcb)) (q (w 0x1d9c25687748103 0x1c3443787148107 0x3c00985f890df 0x44a509c7610012) (w 0x66c14a4a158166 0x286602682d4942f 0xb4a50dc0b305a5 0x5fc3f8889d913a))))))) (q (q (q (q (q (q (w 0x11344274a1d85da 0x28860ae8314943f 0x24f649e81b91255 0x5ba511c0070225) (w 0x1214004800f0026 0x289e0e282d0944b 0x5a2514c2590115 0x6140078a2b8026)) (q (w 0x28be117893a945b 0x28c630e83bf0e79 0xc4a519c5ab0b85 0x1540894a358462) (w 0x201a51bc96105aa 0x49409180bf0182 0x28ee20e85649473 0x28a2499c93309b9))) (q (q (w 0xa5a51ec2370472 0x28fe132892b0052 0xa40ce8a29052d 0x290e4d186029483) (w 0x291625f83730ac5 0x10443e98369108d 0x113c0894a47881a 0x26cc4a9853a9493)) (q (w 0x9c50349539372 0xdbc1b68564804f 0x292e05982d6940f 0x290e2568a430ce5) (w 0x26ca526c2271345 0x180a527c95303fe 0x36c14b4a51844e 0x2956277867a94a7)))) (q (q (q (w 0xc6423281bf0fc5 0x56c18c4a5782b6 0x13dc26c81e694b3 0xbcc1694a5b83f6) (w 0x18dc22b862294bb 0x3c009862694bf 0x298631d80090c76 0x4c00780090bf5)) (q (w 0x123c4d14a638eaa 0xefc2b988950b26 0x29960eb8960891f 0x299e009800902d5) (w 0x4c00780090251 0x64436b4a698e6a 0x40432b4a6b8e6e 0x2656127899494db))) (q (q (w 0x1582537c0710415 0x15c41624a718a5a 0x1fde2b687f694e7 0x1a82536c10d14d9) (w 0xbc42bf4a7586fa 0x15b42b486f894ef 0x29ee2a3876694f3 0x29f612785450519)) (q (w 0x29fe36781cf0dc1 0x2a06083810d0c8d 0x2a0e22a84570ce5 0x2a1636b88950c11) (w 0x178a543c00f002d 0x1d4400780130012 0x2a2e17c83149513 0x2aa2f5c0130bd5))))) (q (q (q (q (w 0x2fc065825307b6 0x1864038867a87b7 0x6443b44a8d839e 0x73c3bf4a8f8dce) (w 0x2a4e30e867f1523 0x11e254ac459075d 0x155c34a84970a4e 0xa8409f830888f3)) (q (w 0x2a6603c820a952f 0x157a54dc13b0f21 0x1c4254ec48b090e 0x1dca54fc8390ef2) (w 0x1e3a550c5990b2e 0x148a551c2ef03b2 0x2d42064aa584ca 0x181426d81e6954f))) (q (q (w 0x2aae11b83169553 0x17d2556c5730875 0x662114c5290452 0x16bc10382090036) (w 0x42c2cd4aaf8b42 0x119422483d08217 0x23ec2118ab188d2 0x2ad60aa83149567)) (q (w 0x174255bc3c70845 0x45c23143ed87da 0xfae1f5852a9573 0x11aa295c2df13f9) (w 0x11ae218853707a2 0xf42099c3fb0265 0xfee23284670852 0x12d24fec52d0b01)))) (q (q (q (w 0x12d624b849b06be 0x42a55dc24f0581 0x62412241098212 0x42e0e381cd031e) (w 0x214a55ec191130d 0x2afe2338469089a 0x145a560c0790419 0x11c41f5c51507d6)) (q (w 0x16842d185ad0bea 0x16b623b899888e3 0x256a561c5330b01 0x1c4411495b82ba) (w 0x2ab61be8aac958b 0x16c453883730bc1 0x27f41b984528bc3 0x2912563c5b114e2))) (q (q (w 0x26e23d3c7a70a72 0x29160bf853904f6 0x14a24c2c4df1309 0x2b262ab855b07de) (w 0x1592565c5391371 0x27ca219c4b70866 0x22241e84acd8336 0x2b3e42984649113)) (q (w 0xfea568c3d30f6d 0xa8c18443fb82b2 0xbae51982ea95a7 0x8f2519c2230efd) (w 0xc4c56ac17b02fe 0x2b66151828c95af 0x4b6096812705a5 0x19a256dc5790ac5)))))) (q (q (q (q (q (w 0x1df431549ff93fe 0x20fc317477d902e 0x3c5334817902e 0x24dc3a4483f830a) (w 0x2b76112877094cf 0x2b7e009800f0225 0x2b862b5856f0ed9 0x5c2571c2a30ee5)) (q (w 0xc2c15782a905ce 0x1e42572c2250f22 0x8944184ae78546 0x2ba636382d09063) (w 0x17aa44ec89d05a1 0x15bc39c45eb8eba 0xa8c3044aeb8e66 0xc2c18482230c3e))) (q (q (w 0x5a60b4829495db 0x19ea577c009001e 0x1340894af18fbe 0x197c081874895e7) (w 0x7b40d882ea95eb 0x25840894af784f2 0x41c1614af985aa 0x2bf60cf89f295f7)) (q (w 0x155257fc7e10b25 0x24aa580c48308fe 0x15a43a54b03833e 0x288a2b4cae10e8e) (w 0x28a452e4a23800a 0x4c5434ae1801e 0x88c5484a878012 0x2bbe0458aee960b)))) (q (q (q (w 0x1d22583c16d02d1 0x20643b74b098ae6 0xa261448a989617 0x1cf2586c5b10ee1) (w 0xc7c54a4b0f8a7a 0x165c5734b11863a 0x2c4e2cc893695cf 0x1a5258ac0790f3d)) (q (w 0xf6421c4b178322 0x15bc3a44b198876 0x1b1436c4b1b8ed6 0x4400a85e28d8b) (w 0x255c1518a12963b 0x2c862b7867a963f 0x3c00480130bed 0x1a0429f86789647))) (q (q (w 0x2400985ee964b 0x1ca43d74b27801e 0x19d23d7c6a70eae 0x6ec0114b298ae6) (w 0x2cae2b787068047 0xed2596c0bb05a5 0x170415b4b2f80d6 0x17063eb8592856f)) (q (w 0x1c1a2cec59d05a1 0x73c46e4b318ad6 0x2cce0fb883e91bb 0x2cd633f85450cd1) (w 0x2cde2a285430dbd 0x29ee59b8a7b0dc9 0x2ce64d7857114c5 0x29e437e85710ed9))))) (q (q (q (q (w 0x2cf64d0820a9677 0x18241be88eb0dc5 0x1ff41894b3f8dc2 0x2d0e16282d91683) (w 0x28925a2c37d11d5 0x1b625a3c2fb05f2 0x2d1a5a4c74d0a82 0x15c43354b4b8972)) (q (w 0xbe45094b4d8cf6 0xbe44dc4b4f85f6 0x15bc3a64b5182fe 0x15bc3a24b538ede) (w 0x294433e4b558ec6 0x1bec0e7876a94a3 0x6140098aee96af 0x1bbc03c866a95df))) (q (q (w 0x25fe4bf86fa96b3 0x18425adc5430ec5 0x19aa5aec73b044e 0x2d242c94b299652) (w 0x1b3c2a086fe96bf 0xbc0c3824096c3 0x182c08086008483 0x26e25b1c9a7044e)) (q (w 0x19d25b2c17f0a6a 0xbbc5554b219642 0x15ac2b986fc96cf 0x1bc42b6874a96d3) (w 0x15cc3164b6996d2 0x15043b94b6b8c6e 0x15ac3214b6d8dc6 0x15cc3674b6f8c6e)))) (q (q (q (w 0xbf40a84b718db2 0x26c600989b082a3 0x67c25c8a7113e5 0x2c9e3ac8b2696e7) (w 0x2dd637789a50585 0x26c24b1c56f12c5 0x20fc11549b18e86 0x185630a8a8696ef)) (q (w 0x22a543c28113e5 0x22c3ec4b799302 0x16c41b989e096f7 0x2da42c949e194e2) (w 0x1dac2b886fa96fb 0x28f651e88ca96ff 0xa6c208802d12e9 0x128e25185649703))) (q (q (w 0x2e0e37b853f0dfd 0x1d9a5c2c4a70bf9 0x1dd25c3c53d0a7e 0x14f430f4b898a86) (w 0x5ec57e4b8b8c3a 0x2e1c5c4876895fb 0x287612c8a1c970f 0x1dc45c4c53d0ee5)) (q (w 0x2c3e587873e971b 0x1cf25c7c5430ec9 0x103a5c8c7370a86 0x22c14b4b9386a6) (w 0x2e5e0938a22972b 0x3c0c280091455 0x2e66202851e9457 0x16c2303c6071371))))))))) (q (q (q (q (q (q (q (q (w 0x250a5ccc52d1732 0x15cc399494385f6 0x6e41894b9b8dde 0x250a5cec2951196) (w 0x20ce17d84e91066 0x16041cc82fb09d9 0x101c41283b51102 0x235451f816a973f)) (q (w 0x13ec26d888b0652 0x1e3c13282d300a6 0x2e5c0b54ba185e2 0x27425cbc815062e) (w 0x8e451e4ba3949e 0xa6c0dc8a28947b 0xbc43e289d1052e 0x2e9e2fe8b98974b))) (q (q (w 0x2ec5cb4ba989e2 0x222c16981f703f6 0xbc41328aa30f1e 0x2a8e113879e8177) (w 0x7fc11e4b9780e2 0x17ac4478a129757 0x2eb601681a8911f 0x280e4658a0313e5)) (q (w 0x1e2a2e8c0a90ba1 0x19645914baf8ae2 0x1d4629f87509647 0x2ec63a2853f0e99) (w 0x27e25d9c53f0edd 0x81454f49f9872e 0x23fe22a88fe953f 0x134a419c17f1065)))) (q (q (q (w 0x2d450d44d38ade 0x216e2ca885a9437 0x42a259c47f0965 0x52c559410b82ca) (w 0x2ace0a089908297 0x23725dac1410f01 0x2d8c52848dd8ade 0x9160b2824496c7)) (q (w 0x2b925dbc4590b25 0x15ac58c4ae58b32 0x28e60a18a389633 0x23824b1c45512c5) (w 0x5ec5b948e18a66 0x20762cb881c96e7 0x123a58cc4551631 0x216c3a4445588aa))) (q (q (w 0x2ee60fd883e891f 0x2b5a5bbc08b16ed 0x8644e84bbb85f2 0x2efe0e28bbd8412) (w 0x2f06321856d0c59 0x2cc05d8b850539 0x14c0f38113002a 0xbc4132878f05a6)) (q (w 0x182c2b98612970b 0x2f16194851e9787 0x73c5ab82270c31 0x2f2616c82c5178f) (w 0x2f2e49984f10715 0x4ce224813308c9 0x188a224c13d0c01 0xbb42f548a39146))))) (q (q (q (q (w 0x4dc22442ef85de 0x268c39e44499146 0x11944128580979b 0x2f4643e86ee979f) (w 0x17225e9c87d0e65 0x20c5e643c38786 0x89c30b40838c3a 0x23f424c4bcd8eca)) (q (w 0x9c40c38293017a 0xf0a47ec27b13e6 0x1c434043c18782 0x2b360bd8acc8787) (w 0x12b411c89a30c15 0x86437b89af0dde 0x2254249820a97ab 0x187c11383bf0b26))) (q (q (w 0x1cfc0ae86811342 0x2f5e29e8bb68927 0x2f6632181370cc1 0xc5a5edc3431339) (w 0x8644bf8b631792 0x245648a83409793 0x1f4c207886d12f5 0x16d4000819892f7)) (q (w 0x2f760b285a704aa 0x2f7423e8481099d 0x8340f88275035e 0x73c3cf88dd14e6) (w 0x28745d14481821a 0x123c3a644cf85e2 0x20e0418770891f 0x20c2b5848f0e89)))) (q (q (q (w 0x26cc26f8b870b26 0x1f1410c8a3d1776 0x274426784f105e2 0x222c19480ba8107) (w 0x14c27885fd03ce 0x9943c78ba105a6 0x1fc2041c2f10106 0x27441788a4f0422)) (q (w 0xa5205dc08309e6 0x2ec132878f042a 0x118a041c2f10106 0xfd4223840b0766) (w 0x1eda05dc8250a76 0x111c4a388d7064a 0x13ec05d858108ba 0x20c5c38b7c891f))) (q (q (w 0x21a643488ca8fe3 0x2c2c30f83c30411 0x1dcc30f8227018e 0x2f3454843c3818e) (w 0xf0c29f87630c2e 0x57457f8b251706 0x237604183c3818e 0x16419480dd160d)) (q (w 0x6e4034851f0536 0x112c26c84d509ae 0x16042bf823d022a 0x19e2034c3131286) (w 0x135e33e86811486 0x287637f8bd10df5 0x15cc3a68bd30e91 0x15cc3a24a3d943a)))))) (q (q (q (q (q (w 0x2f0c51e8a438dee 0x124c3b94b7d8b26 0x3a2249c58d0a7e 0x25c2a6854f0236) (w 0x196c30b83bf1346 0x1da43b2863d0e6e 0x2e0c53682c30926 0x3245be858d164a)) (q (w 0x2684034851d1702 0x5540ad815d0112 0x864434824304ce 0x237427881350626) (w 0x1a63f88083018e 0x182a044ca5109ad 0x28f208dc97f143a 0x15cc5e18749044e))) (q (q (w 0x46e08d84d78b26 0x1bdc3a28573176d 0x13c4044811b0e6e 0x268c120820a8113) (w 0x2f3454483bf0132 0x124c3b287370c2e 0x13c40ae89a10112 0xbe417d830f0786)) (q (w 0x20c063813500d2 0x46e53682c280d3 0x1f8457f8b251706 0xb6417e88690486) (w 0x1a404183150632 0x1bfc5ea86fa8483 0x8e43c489b08787 0xc6443b83c30112)))) (q (q (q (w 0x1a4545824109e2 0x180a044c083018e 0x112445186470286 0x163408d8b248287) (w 0x21a412183c30112 0xc6443b82d905fa 0x13c40348a8b062a 0x1bba034c0830482)) (q (w 0x19ac30586f1168a 0x29b433a40898df2 0x2d1439b411b9502 0x1d8c33c86170e8a) (w 0x1d345a2873e8483 0xf0e3b786810c3e 0xf0c27987e10f15 0x20c0ae84f90482))) (q (q (w 0x258a120c06909e6 0x1e2c5094449820e 0x1f044f18a891672 0x13cc04182411516) (w 0x2ebc37d424180d2 0x9043b987650ed6 0x1a6041806909e6 0x133a041c0790901)) (q (w 0x55403484ef170a 0x22604486fa8483 0x124e4d08b5d0411 0x164c5c688231715) (w 0x31c4d08b3b039e 0x1ce45eb867a8a9b 0x15362a6876f0eda 0x13bc59d84f50112))))) (q (q (q (q (w 0x1e2e120815d00d2 0x5744d08a510411 0x1d2441186128fe3 0x73c3f884930106) (w 0x124e0ae89a10a1a 0x12bc0cc85af0bcd 0x1424105801d0eee 0x22540e3837b1346)) (q (w 0x6661df877f11d6 0x1ce433d8619044e 0x124c3a3876b0ede 0x1e2c27a89a10112) (w 0xa140ae8241018e 0x90603484ef091a 0xbec18b82370111 0xbf45e74493935e))) (q (q (w 0xbec55544af889e 0x124c447854d0b5f 0x2a2c59d8afd09ea 0x1a42778241125a) (w 0x22cc2d789ae8927 0x13d454584ef0112 0x73c5e482088113 0x6622a6c7e11342)) (q (w 0x19ec30c87471792 0x15343b5876f0e72 0x22424682850fc2 0x90449680c71342) (w 0x66603484f509de 0x119c18b86650b05 0x26c22a6c44f05fa 0x298c53489ad0106)))) (q (q (q (w 0x15340cc88b30b5e 0x124c28684f50112 0x904545892d018e 0x1a4277848d050a) (w 0x294a034c06909ee 0x83c168408984c6 0x8c40ccca29052a 0x90615889ce841f)) (q (w 0x2b82249c1bb0351 0x24aa2f3c2d505ea 0xbcc17a8adf0336 0x9940ef878f05ae) (w 0x179c0ec8ae08eef 0xb4c131816a8bcf 0x7144c5478b85aa 0x1cf42b587328fe3))) (q (q (w 0x1a342b9869c9047 0x228e2b98706911f 0x124e45a84930141 0x2376186854f0a15) (w 0x15a250ec3df0a45 0x228c3744a3d89e6 0x1e2e17b878a9147 0x2e1a555cb090df5)) (q (w 0xd9c1ac4ae190e6 0x1bfc2b9874c95fb 0xce41f88a049613 0x25621f8c97507ce) (w 0x2e4506495984fe 0x17ec2b8868c940b 0x19d422c87328d1b 0x103c1aa84599506))))))) (q (q (q (q (q (q (w 0x1532506c0dd083a 0x904311454d82aa 0xf7c48e4a838cfa 0x2c42788bf081e) (w 0x1d1422b8678923b 0x2cee06e829a9673 0x244c2c182fb1729 0x674424839910aa)) (q (w 0xf1c42885fd1676 0xe6606e891d066e 0x115c3a482410c6d 0x212434b81351506) (w 0x7741cc88431676 0xcdc50687e9000a 0xd54366891d078e 0x21441f384f901ba))) (q (q (w 0x37422c8979000e 0x19dc22b874283bb 0x23d20eec1dd0733 0x116234bc33709ce) (w 0x7760ee884989e2 0x7760ee84f508b1 0x21462ed84570d39 0x2e740af84930529)) (q (w 0x57a025c0510096 0x12c1da807b173a 0x1ec42318579089e 0x2144008845901b2) (w 0x45c24581dd01b6 0x226424584050812 0x4422c85210a4a 0x17f40ee80db10a2)))) (q (q (q (w 0x1d2422b867c8097 0x3c10c81c280a3 0xf426f84eb10b6 0xed4023807b0746) (w 0x101c42784bd070a 0x1ef408b84630836 0xf65cc89110022 0x11e42784050d31)) (q (w 0x19d43358a810879 0x2e5c309443d8b1e 0x115c3a386bf0de2 0xde4597879e8927) (w 0x19ac3338a51087a 0x1440ae84930cf6 0x1ec422c84f909e2 0x210a21ec459022e))) (q (q (w 0x4d41eb843d0482 0x11c1a587b10816 0x113c2258a5f0f6e 0x2e643f4803d0882) (w 0x244448982650526 0x13e42fe804b0e3e 0x116459c80d909e2 0x77406d88510022)) (q (w 0x287201ec39900a2 0x21242fe40478a66 0x10f629788c68097 0x107429388e50fd1) (w 0x252c29184bd8826 0x1e7a297c26707ca 0x124c33d866b14a2 0x2214249c71f00a2))))) (q (q (q (q (w 0xed427c806b00f6 0xf7c1a083850806 0x21441cc88450fa6 0xf459c80510a5e) (w 0x1edc231440383ba 0x21141cc84030a5f 0x1032201c03d0fa6 0x13c4201851f097a)) (q (w 0x100e01e8b3900a2 0xf1c08b83df1081 0x12f40258402897b 0xf601e87d30732) (w 0x1162025c26713bd 0x13e44be403d807a 0x1fd447e85808807 0x13e45dd80bb052e))) (q (q (w 0x1edc01e859112b6 0x5422c80db108a 0x1443f484ad0732 0x261444044bd9672) (w 0x13e438f88d5081a 0x36c42287b71672 0x1fa41cc801508b2 0x544e188408b1f)) (q (w 0x163c4214667908a 0x2324028803d097a 0x21143db8667078e 0xe64428801501b6) (w 0x124a25ec1dd08b2 0x2e7c035815f1232 0x2eec08a840303ca 0x210c4ad8155099e)))) (q (q (q (w 0x13ac23381350482 0x213c4408a5f022e 0xf40ee841f082e 0x14425e800d0022) (w 0x116427c871f0732 0x13b42be41158fd2 0x2eec24780bb05f6 0xf1c35284f9007a)) (q (w 0x1ec423183b7079e 0x2ce425e8011022a 0x116427c839900a2 0x106c4a340bb8fd2) (w 0x443db80ba822b 0x116408a8399097a 0x45c29740bb807a 0x2ec20e81dd920a))) (q (q (w 0x4541cc84bd0022 0x1164278803d08b2 0xca4192840a807b 0x4400a88508177) (w 0x7961ff8298822b 0x220201ec4f50079 0xa6620e884f073a 0x210a01ec03d08b1)) (q (w 0x1c44d643ff82b6 0x19a422b86d88807 0xffc52f403d807a 0xffe01e82a50546) (w 0x45c2b183f510c1 0x2ce441d805088af 0x119c20983ff09ea 0x123e3f4845908c6)))))) (q (q (q (q (q (w 0x123a08ac00b0229 0x20f445d448f9192 0x1ec41ff85910b16 0xe6408a83c7109e) (w 0x1fa427a8b39095a 0x77422c848f00a2 0x123c1e583c7109e 0x14608a839908b2)) (q (w 0x7761e388e1022d 0x14622c84f100a1 0x106c3b087310681 0x107405d43c7883a) (w 0x124e1a587b6891f 0x1ec406483ff051d 0x6443db841b108a 0x13d427c8b390e3e))) (q (q (w 0xe6422c80510b22 0xf63f48115007a 0x1441cc81150f6d 0x1442d8894680a3) (w 0xf601e841d08b2 0x1460a281490c01 0x1b243718b170ec9 0xe663be830c822b)) (q (w 0x182c377896d0df5 0x18244b686e287ff 0x107c23244598dae 0x133e3c285fe897b) (w 0x231a2c5c84f0f61 0xd9c205458f87fa 0x1d6439583408b23 0xca400a89728ccf)))) (q (q (q (w 0x150437046a58656 0x1c7e01e85928d7f 0x18023f4c8170da1 0x19ca300c1410276) (w 0x233241dc67515e2 0x15043ef483d807a 0x1cfc29f87369083 0x212653a867c9087)) (q (w 0x214633a813b0cad 0x194431781370cd9 0x218609f862090ab 0x1c0a35fc6bf0edd) (w 0x258c38748cd827e 0x23d62a3871e91cb 0x245247ec8370cf5 0x14fc38649118d32))) (q (q (w 0x29d435f49138e2a 0x243c48847c98f92 0x24561e98468921f 0x19ca48ec3470b89) (w 0x151c3714979907a 0x217418c497d8eca 0x218609d886090bb 0x1d924c2c06904d5)) (q (w 0x1efc2c949c38a7e 0x2126424876a93bf 0x1f9c16f853f0cc5 0x287601e8438941b) (w 0x297e01e82b915fd 0x1cca541c8430e3d 0x1f245a4497992f2 0x2bc654084388f93))))) (q (q (q (q (w 0x25ac3a44aff807a 0x2bfc3a686370e0e 0x24441eb84f7018e 0x25ae01e82b90fc2) (w 0x1cfc32a878d0c69 0x2ecc3b1478d8e0a 0x2cbc4b18bb0965f 0x2ce652f8b2514da)) (q (w 0x50a3c6c96b0f1a 0x1e363c68135122a 0x3644bc87c914bd 0x24441a783d7081e) (w 0x2a0a3e4c2b90fc2 0x25ae15c87e11672 0x25e61e9815908d1 0x11043c687c912d5))) (q (q (w 0xc043db84470896 0x1cfa3c6c2b9089e 0x2ab23e4c7050b2e 0x165c331876f020e) (w 0x165c383496b807a 0x2a843884a5f8e9a 0x25ac47247dd8fba 0xd461a8879491cb)) (q (w 0x1f2452f8a8111c9 0x1e36220844f0f1a 0x14922e0c03d0b81 0x1e562068973016a) (w 0x239601e883d11f9 0x1e2247ec9c30ee5 0x25ae3ee8789807a 0x14fc3f388c10c79)))) (q (q (q (w 0x28724b9c5890572 0x4141f649c38ae6 0x270c350837b0246 0x1d7c322866305be) (w 0x28321f6c50d12e6 0xd6c1f649738572 0xf5c20688c501b2 0x2c9448988431386)) (q (w 0x25ac54084ef0f36 0x2b221f6c78d0882 0x113c1f6496b8bea 0x2f0c5ed840e87db) (w 0xac45b5897901b2 0x2b4c36c8749103e 0x13bc3a2853f0e3e 0x113c32b82df0cea))) (q (q (w 0x1d343838a5f0f6e 0xae41f687430e66 0x1d443b043ed8f1a 0x1ace06e86b28ea3) (w 0xf5c3c6c5731079 0xae418087b6907b 0x102c1eb8af09387 0x11044e1846906ce)) (q (w 0xf42b983ed026a 0x51c30949c3889e 0x113c234865707a2 0x270c3a18707088e) (w 0x1cea1f6c3ed026a 0xfb2424c7491092 0xf944c243ed8b62 0x1a643b085950a42)))))))) (q (q (q (q (q (q (q (w 0x1edc3338183090a 0x261601e844b088e 0x103429180d504d5 0xfb415c89849387) (w 0x1cfc2ca873a941b 0x1dbc2ca876a94bf 0x1d342ca87489507 0x270c05a80de9543)) (q (w 0x270e20688bf0a46 0xae43f08aff16bd 0x29d43404aad807a 0x165452f8a830e9a) (w 0x21244e183d7155a 0x17f2424cb510572 0xcdc28f89c39222 0x23945504ac98672))) (q (q (w 0x297c56483d711cb 0x1104506884900d2 0xf415c83ed0fc2 0x122c3db4849889e) (w 0x270c3ca4a0d9092 0x1a042ca867c9387 0x2ab44728a5e9593 0xae43f089c307ae)) (q (w 0x29d456448e5866e 0x1a452f8a831542 0xfb42208a0d11ca 0x113c01e88490a66) (w 0x261424583409093 0x135a472c4470896 0x245226bc03d0572 0x135c3a2491582ba)))) (q (q (q (w 0x135e48a879b0f12 0x26163b485950ec9 0x12540c884ff0dc5 0xd0c23683ad0936) (w 0xf415c840b0f2a 0x2a845648985107a 0x24544d084d714be 0x110447284ef0f36)) (q (w 0x212415c84f3018e 0x201224dc03d07da 0x168a26bc5530aa2 0x28e42ef82e305c2) (w 0x12540c9818b08ea 0x190430d84d70932 0x1dcc3ab86a70cbe 0xefc30f44ff8b12))) (q (q (w 0xeb427f85538b2a 0x1a84588837b06fe 0xd0c5648a811342 0x103420580c901b2) (w 0x13fe01e8a5f0a1a 0x13fc1eb878d1591 0x261422788e5122a 0x126c03484ef1542)) (q (w 0x212426184f3018e 0xf41f682b90882 0x15cc54082c287db 0xfb62d883ec8937) (w 0x1d5227fc41b0f6d 0x13fa2efc7350fbe 0x1e4c38843018602 0xfb415c83008f27))))) (q (q (q (q (w 0x106c4724795889e 0x1e563ca83ed0572 0x1e5241ec9510bf9 0xb0a1f6c3ed083a) (w 0x117418a870305be 0x223c2fb85790176 0x5415c800b0022 0x1c74338810d0486)) (q (w 0xca4292851f089e 0x19aa1f6c3ed0656 0x227c3364795913e 0x2126382870f0ca2) (w 0x218431181450c8d 0x2a7c104485590aa 0x101414b48619342 0x1bc42208794911f))) (q (q (w 0xfb432786f90dde 0x185c0c886088f2b 0x9840eb808a91cb 0x272e55389ca92a3) (w 0x254616a895105a5 0x28360d280dd10d5 0x236c029810f02d5 0xf421a4a758f1e)) (q (w 0x2a9e087816e886b 0x2a9a556c4a71255 0x2bc61698aa78222 0x5aa57fc2250ed5) (w 0xa8c23c4b1183be 0x1d940c886e288f3 0x2d7e25684789673 0x270c37c87e11215)))) (q (q (q (w 0x111c22586f10882 0x242e01e86f509fe 0xb940c685a312d5 0x33c54b828f05ce) (w 0x63615185410b2e 0x1bdc0c88b5f0df5 0x150427980c709de 0x1ba436786ff0b2e)) (q (w 0x1bd427f85b1007a 0x25ae1f686ef1216 0x1bec4bf859510f9 0xfb4377860b0dfe) (w 0x16c401e84f3018e 0x25ac48a84ef0dee 0x1bd43db84ff1216 0x277a43ec3ed0dde))) (q (q (w 0x1f2601e8aeb0f92 0x1d8438585970bbd 0x212438345df8e86 0x1dbc44f86809217) (w 0x15042ef496b8cc6 0x2a6c3b549c38ec2 0x2a6c3a449df8cba 0xa8c4ef87df0cae)) (q (w 0x1f742a0890b1076 0x20ee01e84f7018e 0x1d343b78b53106d 0x13fc48883d71076) (w 0x111c22584411386 0x243a41bc03d0f92 0x1b842b7837d09fe 0x110441b86d90dba)))))) (q (q (q (q (q (w 0xf43e484470896 0x25e43c28618906f 0x4ec256818d0c7e 0x197433d87630ed6) (w 0xa8c3ef86a30ea6 0x1f744b588490a1a 0x1492351c4410f36 0x63431b47df9396)) (q (w 0x1d34256869b0e82 0x25e43c28612831b 0x1d24151813b031a 0x1d3438386750e8a) (w 0x1f7428686a30cae 0x177c3db84ff0f92 0x19a20c6c8370f36 0x1b6432686e1113e))) (q (q (w 0x6363e48441031a 0x164e01e8b530b25 0x1cdc2568a6b08f1 0x1c1439f86d70e76) (w 0xc3223cc7dd0f36 0x5f40c08225163e 0x112c3db86670306 0x2af430d45df888e)) (q (w 0x16dc2e646678eca 0x63c1bf834903aa 0xeac1d6820903de 0xefc03a85090416) (w 0x199a0f7c03d0c2e 0x33c32089790f86 0x19f41518191051e 0xf406387730eca)))) (q (q (q (w 0x1a045478a988693 0x1e6c1a4822515ce 0x177c01e841b018e 0x13cc06384790fba) (w 0xd2601e818d09de 0x16de3068a9f130d 0x205c317880b0cd9 0x13fc0c885b712f2)) (q (w 0xd24385870d0f6e 0x13cc06384790f36 0xd2601e818d09de 0x89422c89790731) (w 0x1b8c3db84ff095a 0x1b9c36e86df0da2 0x13cc06387dd0692 0xd2601e818d09de))) (q (q (w 0x173632c813b0ced 0x180432381470c05 0x13fc23483d1028f 0x177e09a84470b9a) (w 0xf4436881910b6d 0x1c2c38684ff08d2 0x11e41a481350bbe 0x13cc2778447018e)) (q (w 0x636227803d031a 0xb4c0ef8a2302d5 0xbc41f2851d0456 0x26e4303893a8693) (w 0x15bc31b447985e2 0x1f143db45df8c7e 0x180643e818d05e2 0x37c28e8a2305a5))))) (q (q (q (q (w 0x12a2351c2f108f2 0x69c303836f0a32 0xd4452b831708d2 0x103c1f286a302b6) (w 0xce41a784f71222 0xbc43e28337109e 0x19cc4b7863486a3 0x1e6c39f86d714d6)) (q (w 0xbc445b822a8a33 0x11e41a487de8d47 0x1f0456f89508693 0x13ec1a4815b14ae) (w 0x213c1a885fd123e 0xbc43e28601066e 0x29da1a4c18d10fa 0x136c26a822b0a36))) (q (q (w 0x19e4528882686a3 0x199c0c881ee8a37 0x7be4e882190416 0x19a4371899d0c11) (w 0x1d3435486368c03 0x2a820f7c51b03de 0x18040f785870872 0x90c06f840f0686)) (q (w 0x262435180fb1446 0x14643ef83d707ca 0x26841a884c305e2 0x7be01e84f3018e) (w 0x2eac0ed8a3709b9 0x56c52b8317047a 0x13fc1ad891503de 0x1f141f684410f6e)))) (q (q (q (w 0xd4427984ef05e2 0x113c43e818d0692 0xbc40968314831b 0x7be20e85b0825b) (w 0x28945bd418d831a 0xd4622787948693 0x236c3c786b310f1 0x122c2bc87b709fe)) (q (w 0x17f2025c04b114e 0xd440c6804b155a 0x236c029878e86a3 0xbdc51f8a748873) (w 0x25e4158862c8a33 0x19ac09d83ff061a 0x1bdc37d8225095a 0x1bd418087b709de))) (q (q (w 0x193c37f86e90b2e 0xfb41a884f3018e 0x1cea180c44f007a 0x19021ffc705126e) (w 0x146e49b87731182 0x10dc3bd80c31239 0x1c343178123020a 0x1c1c38a86510e22)) (q (w 0xffc28d87090d1e 0x2a943f2885507ae 0xb642bc80fb01b2 0x1e3c439835b110a) (w 0x11b424284db0f6e 0x110402584ef09e6 0x63418083510fba 0x6341808519007a))))))) (q (q (q (q (q (q (w 0x1a42ca86fa8097 0x634025803d0dfe 0x22435140fb87da 0x994025812d04ca) (w 0x2e82025c18d01f6 0x99411581e109de 0x2a9444785b081f7 0x158a082c52d04ca)) (q (w 0x41437a812d89fe 0xfb40c6804b0a5a 0x2c7458b86ba8097 0x210439384ef09e6) (w 0x222c34487030b2e 0x90c0058011002a 0x1cc419583290a4a 0x63622e8314820b))) (q (q (w 0x15e429681050176 0x1c7438c86ed0a3e 0xfb4025832b0652 0x15042a287748097) (w 0x1b9429e86e6820b 0x287c4944301820a 0x36c0b5435188a6 0x10ea1f6c29d1292)) (q (w 0xf421f4437807a 0xeae01e83aa8877 0xea21d6c03d0759 0xf41d743a9807a) (w 0x10fe01e88f0875f 0x31a26dc03d10cd 0xf444d40c7807a 0x3e601e80f88a33)))) (q (q (q (w 0x2f1201ec03d00d1 0x9745bc40698656 0x146e08382c484bb 0x118a2cbca6d0589) (w 0xde421a460195b6 0x199e27b84be886b 0x142426484ef0ed9 0x13d453d44c98412)) (q (w 0x21b41a046bb850a 0x12dc250840b07ea 0x109439685630aca 0x1d74082828514f6) (w 0x1dee0a586608943 0x273a3cac7a90209 0x1872144c2250512 0xa243898157149a))) (q (q (w 0x4d459a87950956 0x13dc3b886cb0942 0x1cf41428a7b0b12 0xa243b841578d76) (w 0x1e561f9897a8943 0x119423489270f6d 0x29ea3e4c72d0eba 0xd423efc28509ee)) (q (w 0x1b2a3f2c72d0eba 0x1aec39e87df0942 0x2cd40ab8643027e 0x5743894157850a) (w 0x107430e87c902ae 0x89c2644105820a 0xefc1d587df0d96 0x16243b8810500e6))))) (q (q (q (q (w 0x2cd435d873d14f6 0x13dc0634105850a 0x1cb43ae845682af 0x1d743db4457883a) (w 0x115c46486b10e5a 0x1286113815688af 0xbbc54389670d95 0x414372831309ee)) (q (w 0x132649b815685df 0x1aee2b284ab12d9 0x7d40d882790569 0x1414105830b061a) (w 0x198215ac4ab044a 0x4d409d84650fca 0x1f2620e87c88fbf 0x9e417382ad0b45))) (q (q (w 0x205e2c4830b061a 0x205c32182b50f51 0x1aac3ad87e50cc2 0x115c39e80790b12) (w 0x152c2a48771044a 0x10743ef848d020a 0x79407a42b58cfe 0x103c01f89e7094a)) (q (w 0x10cc06c81590f52 0x1d6c33088170c86 0x1dc411284570d56 0x1ad4246854b0a92) (w 0x1f7c08286e511b2 0x23243e4867f083a 0x1aec30e41e5856a 0x10743e481e502a6)))) (q (q (q (w 0x55c22b873d0ee2 0xad64f4856283cb 0x23c2508ad505dd 0x2a62177c17b0ee2) (w 0xa0410c8433830e 0x18740ae83150632 0x13dc365807905de 0x79408286e50e26)) (q (w 0xbbe33f84570e7a 0xc5418c81fd0bd5 0x1d2a250c15d1166 0x1e4277876d01f2) (w 0x1b2c17784a11462 0x1dc422b873d09ee 0x79633f81e50e26 0x2354177c3f507cd))) (q (q (w 0x1cb42b1856513d6 0x107422b81050dca 0x23441ea41e583ca 0xd4c3db84630b06) (w 0x36420f86cd069e 0x2e1c396875d02be 0x1b942c481e5007a 0x55a1a7c2d9020a)) (q (w 0x1dd432182b1176a 0x79401e8713170e 0x19fc08286e50b12 0x1b9406c897688af) (w 0x12860f28b87020a 0xd3c25089910d95 0x2e2c0a08457029e 0x16240f2803d0e26)))))) (q (q (q (q (q (w 0xd3e33f81050dca 0x107c23287950819 0x115c5c544a181b2 0x1d741a784a103ca) (w 0x41437281e5170e 0x1d740ac84a0869f 0x41437281e5170e 0x273c0ab434f869e)) (q (w 0x19fc09f8b8708af 0x162401e87130562 0x7943ba81050dca 0x7963b8834f0c86) (w 0x1fb212dc25b14a5 0x37435e434f81b6 0x129603c83ac8943 0x28422a4c1b1040d))) (q (q (w 0x6dc25946b5800e 0x12ce2a48aae836f 0x17aa2a4c1e50e3d 0x27a35dc3190472) (w 0x159401e412b8256 0x187409e867e8d7b 0x19fa3cac64302a2 0x82a3cac79517b2)) (q (w 0x12bc33047c98216 0x295c30e84310272 0x19fc3ca817b0472 0x17aa257c1350632) (w 0xc540fe84af05f2 0x19fa257c1350632 0x187425787130282 0x19fc09d877a8f2b)))) (q (q (q (w 0x1e5439684af0e26 0x4fc33f477b8eba 0x12bc389877b0c86 0x1dee2738582895f) (w 0xc2a3cac5871041 0x824105830d15ee 0x1f7e2c3822500f2 0x24ca3f2c4f3018d)) (q (w 0x1e454a47ed89ce 0x1db43638932902f 0x2edc26f8379098a 0x13161d5850903ca) (w 0x190c16c82b1060d 0x109c21485810eea 0xfe41fb8599044a 0xe0c3f643f78ee2))) (q (q (w 0x10a651b89328707 0x292a321c3b70751 0x13c44fc46c784c6 0x208622f87ed876a) (w 0x10ea41bc56b0e3d 0x21062c3883b86fa 0x235a1c5c3970715 0x124c3ee88498b62)) (q (w 0x1f7454e811708c6 0x24143ee48678176 0x219e3ee841d10ce 0x21e63b885990e25) (w 0x21f632f85990ca1 0x223e38385990e91 0x226e33e85990cd9 0x1fa245bc24f15f5))))) (q (q (q (q (w 0x12742fe47e98efa 0x1c142cc873a9183 0x10743ee48d590ce 0x113c0a9846491e3) (w 0x243e48283d09217 0x1404488c209018d 0x13741d681c509e6 0x2c64387837900ee)) (q (w 0x157c2ba8963086e 0x11ec1a1836b0206 0x24a446b887d10f2 0x111c227804b06b6) (w 0x219c2c384410f6e 0x1c24381870b11e2 0x1de3ee87110d1e 0x267423dc3431091))) (q (q (w 0x1c0c38583d10c1a 0x1dc23187dd0e22 0x23c43ee890511e2 0x140603983aa80ef) (w 0x1de44d8077111d 0x1f72347c0750755 0x1d43f24709921e 0xedc47f83ad0ed6)) (q (w 0x166444788f108c6 0x1dc2cc861b00ee 0x1d643958708875b 0xeb2384c8f108c6) (w 0x219c38489e708f6 0x118c03b85990fba 0x27dc46b43ad91e2 0x219c02588f1088e)))) (q (q (q (w 0x1f7439587590f6e 0x1de1d680770b32 0xeb623183b70755 0xeb223dc10d0875) (w 0xeb61be89630882 0x1c7c03bc07711a9 0x1f7609f86848e13 0x14b42d8869710a5)) (q (w 0x219e17a88bc9093 0x160a43cc4411439 0x664189487d9492 0x60c1768a2f146a) (w 0x1f401b80a28333 0x5ec0bf823a80fb 0x27f4296812c8147 0x14242638ac4825b))) (q (q (w 0x1f72176c2270e3e 0x2f413744c7844a 0x223e21789788fbb 0x160244dc3fb0f6e) (w 0x2b2a45ec46313b2 0x6d425848d582fe 0x159e21585668963 0x1b42478c2a3112d)) (q (w 0x153403b445988b2 0x8345e3897e91ff 0x2cc4389490f8416 0x1edc22e8376923b) (w 0xc0c384437788be 0x1b2411a8318923f 0x254603980790c36 0x259e36484f90e75)))))))))) (q (q (q (q (w 0x19f430d807100e6 0xda43db496b82ba 0x19a1b4c7590e56 0xdd447f809f0b5e) (w 0xda41da8397064e 0x13c436480710c36 0x119c035875909f2 0x19e03b896b08d2)) (q (w 0x25ac03389510e75 0x19e1db867d00ee 0x13fa04fc44f08cd 0x11a423387590e56) (w 0x1d2457a8436864f 0xedc19343698882 0x1d242e283c4864f 0xd8420a83310b9e))) (q (q (w 0x1dcc3ab86a70e52 0xc9c03b815b0c82 0xdfc3a443978722 0x1dac1c08748886f) (w 0x11421b873b09e2 0x186c32f80ff00ba 0x1dc0aa867d02ba 0x1d22022c32700ce)) (q (w 0x17639d876b06fa 0x2ef436484f909e6 0x1bec46f82c681ff 0x32406786e301fe) (w 0x55457a815b0c82 0xb8c16240ff8cfa 0x83e10786c88703 0x1bec1788bbd13a2)))) (q (q (q (w 0x1b8c0b881eb0702 0x201401982a50556 0x1a9c394800301fe 0x1dcc32f87590eae) (w 0x57430d815b0c82 0x4d40aa8af50722 0x256414a40ff8cfa 0xc4c1188213164e)) (q (w 0x1b2416c844113e2 0x82408f81210dc6 0x3a40498091054a 0x24605f80cb01ce) (w 0x13e43d783bd0e75 0x82404a86c900be 0xc4c41686fa81d3 0x3a410c812193a2))) (q (w 0xcc07382ab0186 0x3fc0668031100a 0x1d5c35387290122 0x56c32087730cbe) (w 0x2bd41c8815d0c36 0x3fe33e813502aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(17,126455515504777),(19,12282093703),(25,36573252854964684002082833),(26,24181209833117721066348558),(30,136352395354240),(34,581025930018111499),(35,16309199026),(37,16309264590),(40,702640711069343769),(46,128656685793355),(51,70926016847887),(52,16376553667),(55,24181431194046605044023303),(59,1572993),(62,62870636662092568835793031),(63,932325396946477086),(64,932341339932188702),(65,2312459644815663563120083932143647),(68,12550856851),(69,1026919683100868776),(72,144430799649584341688690699824538313594247855078514702),(79,13959954589),(81,105565264421038),(86,65289816489413132611166344),(87,121508115734677),(93,1769667),(99,1425454),(116,10231448202878774316745911520962639506022959529992),(124,481935193277063182),(125,8966176078997925355703),(127,337592178876739304261775926959620267032586),(130,133048893849655),(132,117570471193471488694116358),(133,247607957310063223079140941863),(138,69519950026376870955065394),(139,1026937277300465858),(141,10469466139),(144,7121235913064029962266),(148,927821796849270862),(149,547232367410423296172934414472),(150,1121529913180438716),(151,121508719665298),(153,959370085461631116),(161,85772108693537),(163,85771571175457),(165,1026927378205712529),(168,12953297041),(171,1892398),(179,29922832695026112912244742),(180,7158160957197448724614),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,14905419600110310195234),(185,873791246241448070),(186,873793445264703622),(187,873797843311214726),(194,107214464712872),(198,121510599073980),(203,10847144907794660253702),(204,869297544702107823),(211,819750800968704134),(212,1035923583082487942),(213,1035927981531652230),(219,297137347494716231541116469282),(234,10994736881380184383498),(238,8966171587493999796418),(242,16241320050),(243,1053937981860438154),(244,1053944579064422538),(247,2040051),(249,12953550897),(263,4624867291314158441873273070157870),(276,2373324208112046637570627813646370),(277,106115422896298),(287,105564995960976),(288,4464621008332886638617),(290,2028404386284037923462673126735878),(298,282280554095039643588122443794),(299,11289920815357093109778),(301,12282405011),(302,8965941876972485673080),(309,837769598330101906),(310,1089973376620331187),(311,1089971177462849682),(312,1089973376486105234),(320,103916131229862),(324,294663884419202946561789394975),(332,8929251073351306846402),(346,1121515066753458342),(347,2434136759790973803798492227059736),(373,247606446115881701997610811420),(374,316948317538182071736936423441),(375,134706416476306),(383,129207381631133),(384,136355683680375),(403,10738335825),(408,14499591248083033849922),(420,9187573048773214306472),(423,118761551487123),(424,8929264588548503781533),(427,127008089751687),(428,1035941177416278150),(436,8154163509199217704991),(443,70126110248350486008963208),(448,4501271291104975888410),(449,1090000316333138090),(453,121509860958346),(454,128656552321162),(455,279048158010132321621127127005903496290314),(458,63775338521714209518870631),(459,614057251475702725553879662598),(460,74960116115567355575533600),(468,43985767317574),(469,43985767317518),(470,7969475375035735818254),(471,43435675926542),(480,122407908650548009959440401),(481,9150639016132104618097),(483,119311240364152),(486,8412670175645416308881),(488,1026937277300359313),(492,2332724719933924086383570313297926),(493,284753714274889124271362351123),(494,1522279351851835410),(499,133055135768722),(501,921064265893571236389594759218),(502,58639654561377445085495434),(504,8929260072849483382918),(507,8929201529900201680943),(509,1026941674339901585),(511,62266763836381344249012256),(513,6641602578033477296143),(524,14295441555),(529,1026940025743884441),(532,73148720008337135053914268),(533,9187505488733100589209),(537,752144571701780511),(538,914297800740266066),(540,1094478076094898315),(541,549489187821797402),(542,16712098005),(543,70376865292379),(548,3948017612972643278877),(553,1026942224498704541),(554,2596428234849489828522301130530833),(555,1040393640692088864),(556,7600923349562013057078),(565,616568194683276969129658228881),(568,1360508812254935739502189928356846109486022690),(569,194621209362531),(570,194621209395299),(572,134156123644091),(573,4501415426636164587551),(576,2312459644815663473045342135771150),(583,2040003),(585,1026942224968507586),(589,702611573675876402),(592,118761148833927),(593,136904701575335),(594,360331405596942367),(599,16241279009),(600,2271889873848535090615370587144226),(601,16949685328359529442341665865445228578),(602,891353100413998297987756130342),(606,14765260953),(607,128108541313192),(608,136355079848104),(610,40211743303207456632460107328354770958),(611,38689795484593007452479513),(612,8522972284932885807136),(615,376377297995137155585047527448),(617,481939042305957930),(619,1438562779418960800669590602711336997122875402),(621,463914747386011655),(625,269902968788123804504984715298),(626,1639371844329504812),(630,130307833036972),(639,125359158403266),(640,360331405865246737),(652,67078129066049),(653,4501415414540529909789),(660,1675403390463148084),(661,4501298320399858393117),(663,1026939476256555202),(664,1121529913046130869),(669,1117027414004367540),(676,133049497895026),(678,15705055389),(681,9150233649832362909775),(686,9187505488733436240066),(691,75264635327079107953967257),(692,16242262139),(706,1099006966234579116),(709,1026934528185745568),(711,16711917781),(712,118761350373577),(713,1117021359039250550),(715,5755933623141227905055),(717,14351864145614343323654),(718,56826413369847950113816598),(719,2312442300355490579888528234397714),(720,14315123789751604543522),(721,15089887040847405711394),(722,3318029),(723,14499591230488700059682),(724,14647165183078376472610),(725,14794739135668052885538),(726,1121529913650503862),(727,106114483224721),(728,16712098008),(729,3186987),(731,7084198286085813821478),(732,3252579),(734,3186995),(735,14315123807345938333762),(736,9150449851752541798464),(738,2028466290842674116885172300431366),(739,3252585),(740,14942313105852063088706),(741,15052993570294320398402),(742,125904550895649),(744,34458075586179676921987123),(746,80273610948675),(747,3285347),(748,3285357),(749,80273610948638),(751,128653062004760),(752,136905506996401),(753,1035908187906162790),(754,1099011915244781735),(755,8412557571358463312011),(756,463901001410535466),(757,1089970077414260850),(759,80273610948720),(763,702641815480746012),(764,1116972981198831736),(765,1053922586415644778),(766,15705358563),(768,136903694876861),(770,1859759),(771,134156123603121),(778,810742502202146832),(787,684627416971264024),(801,114904267309126),(804,136355885244595),(805,74055672631994578025996458),(818,130307833077937),(819,128106527842472),(833,116009685147786),(834,4722659247085215547417),(836,819735405792378934),(838,8633913976300372017275),(839,360331405865377809),(840,864771402066083904),(842,544971292731129894),(843,1099007516997165250),(844,16309330130),(846,80273610948698),(848,414381198463688735),(849,869297544366358674),(850,133603750527158),(852,544965794837291033),(854,16711876789),(856,136905439699145),(857,118760746180743),(858,1035941176275026067),(861,73147133340640018621931634),(862,1044953873759264896),(863,1117021362663121002),(864,1121523315305275545),(865,2150183023526277184971203076702218),(866,128655075270710),(867,842273747041968275),(870,13288808598),(900,12885901430),(911,8590934134),(936,136354878759031),(955,73450656099160081296490635),(956,864786795631353905),(957,129207381893308),(958,1116992773347090489),(959,216198623455862801),(960,4722659247634904252433),(961,4353895526037841174575),(962,4722875425365424341009),(963,1058448728716075162),(964,70376663769147),(965,58639802157838136153030790),(966,414381199000559647),(967,1094478076094898346),(968,4722875425365424463904),(969,864776897878794299),(970,544730796219164009779352240160),(971,12483256427),(972,4787213229688703915013966830624907),(973,136354878374007),(974,761200153763561526),(975,481917598943272974),(976,932354533937168400),(977,14027399318),(978,4464643552723060965414),(979,136904634179752),(980,16712007833),(981,136905506832562),(982,707150362641645626),(984,1026939476189397152),(985,1026934527514378393),(986,918844286824349742),(987,125359158264002),(988,120959232483488),(989,87971198615630),(990,1876188),(991,1117005969500332110),(992,106114617548960),(993,95667175825457),(994,1876156),(995,136347428249630),(996,2028404386284037923464872620023822),(997,106115422896301),(998,16309330098),(999,106115422896282),(1000,103366643826827),(1001,1597590),(1002,1117025761380720704),(1003,1116998272918937664),(1004,136905506963634),(1005,136905507012824),(1006,1089987120515678387),(1007,167437701898978760499243808347466338918428),(1008,15704998011),(1009,8154433764212744593544),(1010,1925166),(1011,8486340029205837258813),(1012,1116998272919207993),(1013,810743601982406702),(1014,8154397743114857177230),(1015,1035930179346415643),(1016,770177663049785358),(1017,2040037),(1018,102816619348115),(1019,517946946456313882),(1020,1035927975893524519),(1021,7785075503138941591650),(1022,97309933518862),(1023,4722875449006535073809),(1024,94011398602766),(1025,481917598876090382),(1026,136127569817955574348880391086603411529738),(1027,16616688715103144019930474951534026758),(1028,2170465435547780508135207559380998),(1029,4353683833213707083801),(1030,292759817121046542),(1031,4464643520832861315094),(1032,4353724365610353369110),(1033,725149913113395256),(1034,129757137608891),(1035,355825057190502431),(1036,9150422825756194070571),(1037,38690090871222504912248857),(1038,544971292731113504),(1039,4722659249284775673885),(1040,8154393234564944453774),(1041,133054732394574),(1042,1117027414004408500),(1043,463901001410535438),(1044,4353683833214512390169),(1045,4464643520833666670617),(1047,129207381745837),(1048,6973445782741283364896),(1049,1117025764267008173),(1050,134155184119995),(1051,70376663965787),(1052,79169199677487),(1053,4501487489178541875226),(1054,1121530463339176105),(1055,1026919682631098536),(1056,4759741906210475597850),(1057,1117019165250478158),(1058,13893181590),(1059,8412710712439907877058),(1060,1121529913650479298),(1061,118761349931155),(1062,9039931536143424225474),(1063,125358889861314),(1064,85767947296801),(1065,1121521666105114818),(1066,105563586494497),(1067,1049403591276150822),(1068,16711876713),(1069,544997684567400496),(1070,1121515067424448672),(1071,136903963140277),(1072,927847086018650154),(1073,118761350357152),(1074,869294245563072656),(1075,120960037904557),(1076,1035928531555983534),(1077,1094477526070509718),(1078,14497194144),(1079,614087779804302704712058667056),(1080,508932598966394894),(1081,1094477526070542490),(1082,869297544030929050),(1083,12953428128),(1084,995362593965752346),(1085,4722875449006467964945),(1086,1062952876555518090),(1087,14765596832),(1088,1117025764334338265),(1089,136905507045596),(1090,133603213631638),(1091,6715398548333900587023),(1092,68916741652839290323050641),(1093,1094498968359362743),(1094,120960037953681),(1095,13490135185),(1096,4501275802401184669725),(1097,16711827606),(1098,360331405596811281),(1099,544971293066723360),(1100,133605831123122),(1101,125357345939601),(1102,8633923006042299809964),(1103,3948017612972643049501),(1104,134702725243050),(1105,105565599522880),(1106,127007687565462),(1107,1099011914909311159),(1108,16376365229),(1109,12953321629),(1110,14462706746241732370438),(1111,8966176068551893532811),(1112,8707890138418337300668),(1113,106114214789265),(1114,1035925232752582790),(1115,36876480659243698424832029),(1116,1026934527514648729),(1117,134156123865292),(1118,75264044977218956851429564),(1119,14497235079),(1120,15705383139),(1121,12953551001),(1122,8486475166888452751554),(1123,2040052),(1124,16711909584),(1125,1035928531555958952),(1126,878307482668359705),(1127,136903694917843),(1128,15906570445),(1129,8744783630414852456642),(1130,136904902672565),(1131,133055404212422),(1132,136904701575337),(1133,1094478076094898330),(1134,316949224453934733192304394272),(1136,133606367994060),(1137,128108541313191),(1138,8486322008206566809616),(1139,12282380441),(1140,9187514492084198899906),(1141,508950193568473105),(1142,128657156366540),(1143,1121530462936334530),(1144,544971293066715168),(1145,12953452605),(1146,70376932302903),(1147,127008090243279),(1148,1121521665501053088),(1149,13758603409),(1150,136354877857904),(1152,869290396869722256),(1153,4722875425365692776465),(1154,16711876821),(1155,75264266374178837206991042),(1156,901257224969807697868629819435),(1157,14496800913),(1158,8929070911221921120426),(1159,8633913975194752696334),(1160,95660733186062),(1161,1117019164310954048),(1162,118760746262673),(1163,120959232598133),(1164,106115422830746),(1165,1089975025887764626),(1166,133053792870464),(1167,8188248129),(1168,1058449279075721355),(1169,70729097265498520244568235),(1170,1089989871308251337),(1171,16242057417),(1172,133056410878153),(1173,133603213631654),(1174,12953542816),(1175,6420115526370372026400),(1176,74055635743010029227655348),(1177,1090000867967975594),(1178,355810761995796511),(1179,4722875425365692899360),(1180,133055404212295),(1181,106115422879917),(1182,8966153550553756868782),(1183,282282369181081190045405478946),(1184,16712097993),(1185,134156190752941),(1186,122105197422654854925770786),(1187,133055404171465),(1188,100617260753031),(1189,133605159788691),(1190,851282596369686674),(1191,133055471313042),(1193,9150675060325239652524),(1194,1094493470600011923),(1195,819754099772031030),(1196,14765433011),(1197,120960172171409),(1198,1094478076094660755),(1199,14765400237),(1200,103366643761299),(1201,481935743771074586),(1202,936862535503716487),(1203,7516831790),(1204,1103514961828012178),(1205,106113677525007),(1206,508963937799643153),(1207,4464643520832861364249),(1208,36574359938844929332338713),(1209,74961887021007882399752251),(1210,1035943376841785478),(1211,127005875363990),(1214,126456051982448),(1215,837748699420827695),(1216,1876088),(1217,4169256924873861890073),(1218,136354877939814),(1221,508942495175229454),(1222,15705333967),(1223,68916926151805774565998749),(1224,4722659249833927507985),(1225,9187505488733301915808),(1226,302093037177474016524588507191),(1227,1121529913046163639),(1228,1121529913650462902),(1229,1121521666105172172),(1230,508950193300037649),(1231,79170139185167),(1232,113259361722383),(1233,4722875446807444717585),(1234,927843788289327131),(1235,102265051283483),(1236,927847080649941007),(1237,564559297937638673671957897362),(1238,98967590600734),(1239,837768498281513018),(1240,98967590600794),(1241,1117025764334076084),(1242,864790096045736000),(1243,8929066404873380405418),(1245,130307833036971),(1246,1099011912761753775),(1247,8966153560996902494342),(1248,16711827657),(1250,136905507045564),(1251,8486321992267675230262),(1252,7195099482442733838508),(1253,972892980448223384),(1254,136905574105255),(1255,508942495779250208),(1256,12953542832),(1257,16241352734),(1258,576527280475168847),(1259,136905036882101),(1261,73148498561853053369696456),(1262,133606435250389),(1264,136905506807976),(1265,106114617516192),(1266,134704335896755),(1267,117112015798416),(1269,8597218685024296616130),(1270,1094503367748239538),(1271,12953452717),(1272,12953444525),(1273,1089973376687440038),(1274,4722875449006535221265),(1277,1026935077941559456),(1278,136905506914492),(1279,927841582420713487),(1280,12953493680),(1281,73148498426729119549341864),(1282,133605830647955),(1283,16711819465),(1284,136905506996391),(1285,1121530459916198055),(1286,1094501715594895495),(1287,1121530459916198038),(1289,1116991675178483832),(1290,85772310077578),(1291,100617260753065),(1292,846779545692528779),(1293,103366643605651),(1294,549489738181656602),(1296,12953550993),(1297,10470252679),(1298,124806650757288),(1299,103366643826731),(1300,8412557571359201657000),(1301,1026919682631073959),(1302,8412526040113757872262),(1303,106115422871725),(1304,8929151952371149840465),(1305,292759817121161233),(1306,106115489980585),(1307,914334090999971996),(1308,136128234229114510654125435729395507666950),(1309,2040040),(1310,16241778811),(1311,133603213631623),(1312,8412557571358731853959),(1313,126456320450662),(1314,136904902615219),(1315,1026942225169875094),(1318,4722875446807444709393),(1319,9150675060325239652529),(1321,12282380435),(1322,15503015966),(1323,118760209195161),(1324,12953452697),(1325,130307631440010),(1326,102816485359770),(1327,136353267327054),(1328,810742502202212376),(1329,1053941280395296874),(1330,846779546028318867),(1331,4722771842574263377952),(1332,927840490828922958),(1334,85765866643483),(1335,216198623187427345),(1336,16712098024),(1337,481918149437243418),(1339,134156257861819),(1340,128655343706227),(1342,517946396499173398),(1343,8633913996085943459883),(1344,85768014356507),(1345,136355146375274),(1346,62266394973558564278681631),(1347,1089975026156232870),(1348,1035926881885814886),(1349,12953493664),(1350,8633724777281158995983),(1351,9150620988537844391975),(1352,3947868970543292342289),(1353,73145325262447478772727855),(1354,355825057190371342),(1355,4722659249834464370713),(1356,355810761995763743),(1359,105562780344367),(1360,16644055130),(1361,4169446078257234583566),(1363,1022419930287661190),(1364,124806113878154),(1365,12483256432),(1368,8412688181794434162833),(1369,4722659249833927499793),(1370,12953551005),(1371,8412692693643553161369),(1372,8412706208291061620930),(1373,4501523500931586908202),(1375,9187505483784626897053),(1376,355810211904405535),(1377,133605428469948),(1378,508932599234945041),(1379,9187573048774153961629),(1380,16644055070),(1382,1089973376687399081),(1383,9187505490382368030880),(1384,1026942225102684305),(1385,4722911454162711928864),(1386,99517682008208),(1387,869298094323646608),(1388,4464643526331560509462),(1389,136904030486717),(1390,1089933786348920879),(1392,74961887160654662267519095),(1393,1116954284601581623),(1394,8194393095520625958989047787683869),(1395,4464621008333423632416),(1396,6936818042704866172942),(1397,128656685883470),(1398,614073270923579871696223854624),(1399,1026921332435419304),(1400,8375668589010365948038),(1401,85772310036623),(1402,85769423413275),(1404,846779545692635274),(1406,1035942827086372998),(1407,1053900591283445807),(1408,576527280676577368),(1409,1094501715594895529),(1410,3947895998188370518033),(1411,873798942822842502),(1412,136351925100664),(1413,9150639005139001606187),(1414,136903694106736),(1415,1117025762320244814),(1416,7158178969948368552070),(1417,508942496047685664),(1418,3947959048583220944927),(1420,2332724720236450689190755142156294),(1421,15704481904),(1424,15704481822),(1425,810742502202245148),(1426,136354877857822),(1427,98967590600816),(1428,12483256350),(1429,105561371533376),(1430,950362888019001491),(1431,1117021365884346474),(1433,1026919682966642856),(1435,126456051982451),(1436,1035927977369919527),(1437,12282282119),(1438,927820691297132582),(1439,70728875710867016419557407),(1440,869298085329977358),(1441,58335172067698062167064590),(1442,4169446095851568226321),(1443,124807523311784),(1444,136351656632410),(1445,9187528014429362331837),(1446,128655343706142),(1447,1116998823144915064),(1448,134156123644085),(1449,136355146326136),(1450,128658296496230),(1451,1053944574902657067),(1452,927843781712404495),(1453,1053968764628787306),(1454,927820693310414895),(1456,1116994974384054330),(1457,6862891436129948917787),(1458,133606367789237),(1459,869297544030847121),(1460,16241868923),(1461,102264782938136),(1462,136351656632432),(1463,133051108515864),(1464,102266796204086),(1465,1121523313292009641),(1466,62266542601577439764643890),(1467,8412584595156056244392),(1468,810746350761476216),(1471,128655343706224),(1472,1035943376842055830),(1473,1117019163908300858),(1475,136355684073591),(1476,136347428741232),(1479,126451824091248),(1480,1089997567486255182),(1481,127008090218646),(1484,136905506963607),(1485,113262180917326),(1490,869297544702034070),(1491,1121529913583386775),(1492,1121529913314762903),(1493,1067450430144184464),(1494,1035937327380496551),(1498,4722659247634904244241),(1499,576527830432210975),(1500,1067478468093370536),(1501,106115020210320),(1503,869297543895703566),(1504,1089973374606598168),(1507,70729023284802011896602667),(1509,8929287110393790283914),(1515,4722915988552356061215),(1517,896278453555552273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b241ec81930931 0x13bc27987710eca 0xe941d38a830096 0x1d241e28a1d06fa) (w 0x118c19884410b9e 0x104c1b08551082a 0x1ca41c88af501fe 0x1dcc1db87570d4e)) (q (w 0x55433e815b0c82 0x161c2c4806700ee 0x3a207fc045064e 0x48410c809500c2) (w 0x3ac07382ab0186 0x33606680310066 0xe04104820f0df5 0x5c410c830f03d6))) (q (q (w 0xa9415581210dc6 0x39e3ac87570d4e 0x134439d84f11505 0x3a62c383930772) (w 0x1ca401980e71009 0xce09a87570d4e 0x201c08f81f10129 0xaac07180e502e2)) (q (w 0xef44b340e38566 0x30c0b885bf043a 0x1ca404980ed0182 0x47a049c7570d4e) (w 0x13940fa80c300be 0x1dac1de84d10b7e 0x1ca427c84f30e76 0x884049405f8eae)))) (q (q (q (w 0x38c02f86c90412 0x166c2f680e90066 0x104c04880cd0006 0x1a9c394836908c6) (w 0x1dcc32f83b70eae 0x57430d815b0c82 0x4d403b81550cfa 0x19f2001c58700ce)) (q (w 0x3fc001403395ea 0xc9c0aa8033008a 0x1e3c371400380ee 0x228412188250d52) (w 0x213a022c7730456 0x17e3ac872b09ce 0x14d42758a35164d 0x1d942378771109e))) (q (q (w 0x2d5c26686c909ee 0x137c022805f0ed6 0x1d6439585810b06 0x285c3714045838a) (w 0x2a540e58347048a 0x13cc39d87650ed6 0x1d5c39484f909ee 0x1742048c243035a)) (q (w 0x1d2451c847b0886 0xee454a850d068e 0x1d9439d8881077a 0x2d5c27784f100be) (w 0xb0c0d680910d92 0xbc417d86fb164e 0x118c02282d905f2 0x1d5c353872906d2))))) (q (q (q (q (w 0x1904019865f076e 0x5540ae861b02b6 0x135c24c405f8cfa 0xa5c14a80c9030e) (w 0x25c437140918b12 0x1d9439d83a70122 0x1ca45ab84ef09e2 0xe442c487570d4e)) (q (w 0x1b8c06784d68127 0xe9c2658091092a 0x13cc39d87650ed6 0x24c36484f909ee) (w 0xbc437d82c30486 0x1d5c353872905b2 0xe4403b85890b0e 0x1434170893e8123))) (q (q (w 0x1bec13882c3038e 0x24e12187570d4e 0x2c64220884f08c5 0x24c49e87710e92) (w 0x2eec273818b0326 0x2d427984dd0d92 0x11b4265829b1506 0x1a9c24c8495030e)) (q (w 0x161c3ac872b0eae 0x71432f80770b12 0x1b22049c76506f2 0x8640c382130416) (w 0x26ac13f86068183 0x1dc3ac872b09e6 0x2d5c49e8a4e819b 0xe9c04940e38d92)))) (q (q (q (w 0x38c278873b077a 0x2d426b80cd1776 0x1ca414a829b0192 0x186c1db87570d4e) (w 0xcc3b986410cbe 0x24e03b83130722 0xe5c115824d0df5 0xa3c4028243032a)) (q (w 0x1ca415280cf0d52 0x71432f87570d4e 0x1dcc001805f0722 0x57430d815b0c82) (w 0x19c19381550cfa 0x3362c3858900ee 0x250a060c0c10625 0x38e41984e90c96))) (q (q (w 0x33437180c10125 0xc02f80910eca 0x1dcc2c380670066 0x55432f815b0c82) (w 0x1dc33e815d0c36 0x13d402e4033864e 0x161c02f803309de 0xc03b832700ce)) (q (w 0x1b242798a828067 0xbc437d81cd03a6 0x10c1b48463008a 0x161c1db80030066) (w 0x56c320867d02aa 0x1402001c077064e 0x4ec40f403386fa 0xbcc17a8b268087)))))) (q (q (q (q (q (w 0x43c08885ee808b 0x1a0c2fe888a80bb 0x77c0f0892b0346 0x36c06e85ee80bf) (w 0x246428870680cf 0x24e03b830d0cd9 0x3063a4810d0df5 0x1c92066c5450e3d)) (q (w 0x39618f8323099a 0xc2a073c54303c9 0x161c03c82090576 0x3ae067881081d3) (w 0x103a074c22501d1 0x57430e40ed8192 0x24cc0e28ac5062a 0x28c43ff40ff85e2))) (q (q (w 0x3fc26f8a210c3a 0x15a45b4858705e2 0x7b40d886c281ff 0xc34104820b05ca) (w 0x3fc48e8add0616 0xae42c3837906fe 0x1aac2b484c316d2 0x198441180790eb6)) (q (w 0x2be207fc56b089e 0x16842d981d50082 0xb6417281ed0362 0x161c105830b061a) (w 0x15a42618b690572 0x2b740e2875b0d56 0x4862b586610276 0x1e40c9c4f11045)))) (q (q (q (w 0x48622781210ad2 0x8220cac0790cfd 0xb643bd41218242 0x2b741fb830b0682) (w 0x1cb43ae85690b0e 0x20d4273884c83d7 0x7ac48e420f902a 0x2da43db8463041e)) (q (w 0x12bc396875d0ad2 0x83e2c6879483d7 0x10b43ba84af0481 0x84e3b8842f16de) (w 0x84c10ec4f30d95 0x53c23342138ad2 0x84c0f54221889e 0x2da4178818c83d7))) (q (q (w 0x274c07f83aa831b 0x1d2c0c689151462 0x1edc4118195095e 0x3fe3b8875d0e5a) (w 0x247456e81210cfd 0x1d2c411819501fe 0x486278856881ff 0x24740f5846301fe)) (q (w 0x161c03c84c4831b 0x1dc456e88230cfe 0x24740c68121076e 0x6341788a20831b) (w 0x28c4284419596d2 0x65430e82270242 0x4863b8858709be 0x48440a84f101fd))))) (q (q (q (q (w 0x3fe5b48569031a 0x872090c45f0629 0x243207fc56901fe 0x184a0c6c5811142) (w 0x2e457941959136 0x1ac51e891083d7 0x7ac48c81c50427 0x2da41788ab516d2)) (q (w 0x7ce5b482f103e6 0x28f40638bbf0455 0x7ce0f98b6900d6 0x2dbc4e781350f75) (w 0x274c0468829074a 0x247451e80c70b1a 0x3fc2b586d903e6 0x9064e78748843b))) (q (q (w 0x93602680270d39 0xb6417b885114cd 0x15ac2c3824d05aa 0x247451e80c701fe) (w 0x9365b4826303e6 0x1c740f1802702d5 0x3fc2b5824d04c6 0xb52126cb690ad2)) (q (w 0x2dbc077814f03d6 0x1b645b485870d0a 0x9f448d80ff0ad6 0x7c012824d04de) (w 0x31c0f9891d044a 0x3bc5b7401f947a 0x20a2138c135027e 0xdd442342ab8542)))) (q (q (q (w 0x1a72159c0ef01e6 0xacc09a801f1432 0x2dbc38e874316d2 0x163436c89d30556) (w 0x15ac3a4827d0486 0x25640f9891d01fe 0x25a42bf84e704de 0x7e2b4824d1236)) (q (w 0x108c2b18ad90e99 0x15fc273801f0192 0x2dbc38e87430ad2 0x15ac36c89d30556) (w 0x2474121858d01fe 0x9344b4891b03e6 0x3d404d80f2803f 0x1d34151821c8137))) (q (q (w 0xe0c04d842b0e92 0x2d40588085011a 0x2dbc00f8007001a 0x15a42c689d30556) (w 0x247451e871d0e86 0x93436c824303e6 0x1d2200fc0ff0ad6 0x71451e80c71316)) (q (w 0x247407f856b003e 0x84a00fc06b03e6 0x2474112801f144e 0xbcc51e80c703e6) (w 0x1004078408596d2 0xe4211853b004a 0x26c4273846b0d3a 0x20bc2c185810fa2))))))) (q (q (q (q (q (q (w 0xbdc5b78613089e 0x4d4048813f0282 0x1c743a1856916d2 0x7cc48e80ff0ad6) (w 0x2da2012c9d3003e 0x89400f806b15d2 0x28f406381f3123a 0x161c04280251062)) (q (w 0x7cc48e8a3d018e 0x9607f856b0e92 0x8942c3883115d1 0x7c0358b69010b) (w 0x247407f856b0e92 0x7e51e80c703e6 0x4d409f87b316dd 0x1c006808d003e))) (q (q (w 0x1c743a189d3004a 0x247451e80ff0ad6 0x161c3c8401f83e6 0x1dfc0ae8612804b) (w 0x28f406380ff0ad6 0x274410c81c513a6 0x2365b482f1062a 0x1d2428483bf0325)) (q (w 0x161c51b893309be 0x23407f856b0ad2 0x86455a8b6905e2 0x15ac3098b6905e2) (w 0x274418a815d01fe 0x2432046cb6905e2 0x28c137409b8146 0x2dbc0ac80ee81e3)))) (q (q (q (w 0x3be3a4823f1306 0x28f406380ff0ad6 0x23448e89d304e2 0x28f407780c681eb) (w 0x9c407f856b0db2 0x3be046891d13a6 0x2c459981bf01e9 0x1d0c0788a1b04be)) (q (w 0x26c07f856b0db2 0x2c65b48a3d011a 0x4aa078c44f0121 0x285407740f5824e) (w 0x1e441183cd01ea 0x160c1fe80af15d2 0x31c38e87430afe 0x78c10c89d3003e))) (q (q (w 0x6fc11f80a305a6 0x3fc2b580b10476 0x2da451e809b03b6 0x26c26c808d0ad2) (w 0x15a45b48a3d011a 0xbdc428830a803f 0x161c10c801f05b2 0x15ac046891d16d2)) (q (w 0x29bc309401f81fe 0x159a01cc1c30072 0x26e4eb853909ce 0x1d2426387a916dd) (w 0x23448e89d30b0e 0x15ac36c8a3d018e 0x163407540a381fe 0xa442888496815f))))) (q (q (q (q (w 0x103a058c1910b1a 0x2dbc05880c9084a 0x274c05184ab015e 0x31c0c8808d123a) (w 0x3fc2b586d9147a 0x6442c6828e8147 0x24741518a3d018e 0x3fc2b586d9011a)) (q (w 0x1d0c0a08194815f 0x12b43a440b18e3a 0x2c4151824081d7 0x1d3405780cf16de) (w 0x274c51e80c70146 0x15ac36c808d123a 0x13bc2b440a381fe 0x3fc2b580a30e8a))) (q (q (w 0xb442b80388147 0x7c2b484f106b2 0x2dbc11280a30686 0x28f40638191098e) (w 0x161c3a489d30b1a 0x1d1436c808d123a 0x26da057c0ff0ad6 0x1e92058c9b103b6)) (q (w 0x31c0c880a30686 0x1b643a4858d147a 0x2c2077c0ff0ad6 0xd3404d81ab0072) (w 0x1d0c2b48b6906d6 0x2dbc051801f0e3a 0x3bc3a68587098e 0x1d140c88a991046)))) (q (q (q (w 0x15ac3a482250db2 0x31c046891d01fe 0x2c200fc9d3147a 0x2da405784bf0136) (w 0x2dbc38e87430ad2 0x274c51e80c7098e 0x23448e85870e92 0x1d14077874d0db2)) (q (w 0x7e00f80ff0ad6 0x3fc2b580250e91 0x28f4063808d123a 0x63403c87f0804b) (w 0x3c417b8b6f0f76 0x2da409a8091027e 0x24744e98a3d018e 0x3fc2b58749011a))) (q (q (w 0x12941df81948073 0xd0c4e9871d0e86 0x28f406387490146 0xe401282a116de) (w 0x15ac36c808d123a 0xd4c411402581fe 0x7e051801f004a 0x161c11289a30329)) (q (w 0x1594255871d0e86 0x31c2b484f11046 0x23448e8425147a 0x15ac3a480ff0ad6) (w 0x268c0c9402581fe 0x226c3a28613095a 0x1c743a1858709de 0x8942b480250e9a)))))) (q (q (q (q (q (w 0x247407f856b0e92 0x9651e80c7011a 0x6c40f682790d85 0x824105830b061a) (w 0x46408940398b0e 0x9e402082d505d6 0x7140d882d903da 0x82c185830d0072)) (q (w 0x98c15c85870412 0x4fc1128079010a 0x28f4063808d123a 0x15a426187410d36) (w 0x945b789d316d2 0x64c00f80ff0ad6 0x3fc2b587490ad2 0x16640a08902803f))) (q (q (w 0x98c247816c804b 0x21600f871e8073 0x114c47d8153159d 0x26e4c987b0811b) (w 0x28e08b855d1209 0x219a057c44b0719 0x37401c40b18896 0x1dc428c87128073)) (q (w 0xbbc27b89ea81df 0x99420e85630aca 0x31c13180390022 0x3d60f1842881e3) (w 0x234a07fc1d90405 0x14dc177841d1382 0x98c13285810b06 0x49e3f980390022)))) (q (q (q (w 0x15d425b80f509f5 0x1edc21685630aca 0x441328127089e 0x3c410287f30072) (w 0x253c1778562824f 0x5661c389328257 0x2edc07389370e19 0x109c482418d80ee)) (q (w 0xd040ac84fa8327 0x10742b288d90976 0x179c0c988c70aee 0x81409382c90596) (w 0x4413287f301e2 0x1ac43db40f18072 0x994178841d117a 0x1fcc07880390022))) (q (q (w 0x179c3cc8820824f 0x15d43db84bb06d6 0x159408b860108c6 0x231c20e81930136) (w 0x96409387f30022 0xa6c01cc03901e2 0x49e5c3871e81e3 0x5660cc819b15dd)) (q (w 0x27ca0cac7f315dd 0x27ba0ccc1b90bc2 0x13a42c141ab846e 0xa54121849a837f) (w 0x7661b181b68387 0x15920f6c10d0e99 0x66c51441f390a6 0x80e14d8297145e))))) (q (q (q (q (w 0x2eb440a80271041 0x24b427a8875116a 0x2de2013c93b02f2 0x283c0cd827f13e2) (w 0xf42a5829b052e 0x282c29c8a688427 0x8764f8803d0336 0x9fc2b083730ccd)) (q (w 0x1fcc11889ab056a 0xf414a80b50e32 0x2a1c2798ba6816b 0x87405a84f70626) (w 0x2d627c8213007a 0x232c0de841d0d79 0x84e149803d09ea 0x22cc18c81fd1459))) (q (q (w 0x8ee4c68b98843b 0xc6454381fd04b9 0xa542a588b3062a 0x90601e815d047f) (w 0x13c4126c52d0c0d 0xf41898ad513e6 0xf2120c2130482 0x90454384f10476)) (q (w 0x2a3448742138426 0x29bc3354207840e 0x2d8c15f423b8c16 0x22aa120c207178e) (w 0x864103425d82aa 0x31c12082d90626 0xa6c14b8243030e 0x2de2103c25d0426)))) (q (q (q (w 0x98e45985af1516 0x6e4480427182ba 0x25fc11d427d8632 0x152c13882070477) (w 0xa6c0c38297018e 0x81e2788213007a 0x1782109c54b04c5 0x82c0c389f309de)) (q (w 0x268410481cf0e72 0x81c5ae86ef007a 0x1cf2131c0b5018e 0x1ce4161856d1092) (w 0xb644d289a10f3e 0x1c6418c831302aa 0x2b5413142b38dde 0xf43f982430566))) (q (q (w 0x2d4063820716ba 0xa540c38b3c84c7 0x31c1038b5d04c6 0xa0c4634263816a) (w 0xc6445981fd14d2 0x81c131815d062a 0xc5205ac03d016a 0x574103ca8b043a)) (q (w 0x1fcc103421d8fe6 0xa5c014821c840f 0x16545094029852a 0x2a2c2d7821d964e) (w 0x84a131c15d1166 0x2d4131802902ba 0x31c120823a8053 0xa6c14b8243030e)))))))) (q (q (q (q (q (q (q (w 0x13c45ae82b28427 0xc4c16c82fd0426 0x66c0dc8243018e 0x5f4014829b052e) (w 0x8ee5ae8b3c8427 0x2ea20dec1bd1475 0xbf45ba8a710972 0x29c40e0831305b2)) (q (w 0x6f414a89f30486 0x5ec05a85870426 0x31c5858ac48427 0x1a0427884f90483) (w 0xc62159c5950c3e 0x269c5a142b58ffa 0x2b2403882b502aa 0x13e454180c7039e))) (q (q (w 0xacc37d861b09e2 0x2d42c3821314be 0x2d5c5a042138052 0x186c17d807109e2) (w 0xace5dd80c7164e 0xacc2ca82410c3d 0xb8424d424189e2 0xace2c4858707d6)) (q (w 0x297c56484f90481 0x2d61098029016a 0x2eec27a89e11405 0x1ce42778a028483) (w 0x8245d581cf138a 0x2d7417d89a10626 0x2eec12086ef14d2 0x2d41098029018e)))) (q (q (q (w 0x90629c8b508053 0x13cc27c89f114d2 0xa605a82130052 0x80c01c81590529) (w 0x297a05ac7f3145e 0xa405a803d09f2 0x24f42788a4e816b 0xbc45dd84f513a2)) (q (w 0xa401e8a5f04c6 0x3c414a4159816a 0x7dc013823a81e3 0xe45d289d103fe) (w 0x24b40ae80b5018e 0xa40ac80f1030e 0x80e178889c804f 0x9c3e5823b09e2))) (q (q (w 0x24b40ae80b5018e 0xa40ac80f1030e 0xf9406d8410804f 0xac435402986a6) (w 0x7e450d402b805a 0x24dc063402d8d8e 0x5bc194888a816b 0x1e3c50d815982d6)) (q (w 0xb4554888a83f3 0x221400686c7016e 0x26f42f281a88427 0x5ec141828100d2) (w 0x31c27883fe8477 0xa0603b86050bfa 0x13ec141c1170769 0x122c2bb877709ba))))) (q (q (q (q (w 0xa0444585210812 0x1540268855008e 0xb6401380110222 0x221406c82cd04ca) (w 0x13e409f80b48503 0x17bc2ed81290c4e 0x1dc06c82810d22 0xb644428213004e)) (q (w 0x122c2048282816b 0x13ec44585211132 0x4445781df0bfa 0x21cc0ac804f00ae) (w 0x9944428213016a 0x13d45818a68809f 0xbd4132823b009e 0x28fc0fc404f947e))) (q (q (w 0x13e442804f0872 0x26da05ac4bb1195 0x8ee4dd84ed02fe 0x3c2140c58715a5) (w 0x161c4fa419d833a 0x227402f82968507 0xbcc0bf85690f1e 0x2bfc54c804e80bf)) (q (w 0x1c3c49581870cf6 0xad62b480c705e2 0x24ac0cd82f514c5 0x17e15a805f0ad2) (w 0x10e451f81f9052d 0x7e202fc56900be 0xb40f341f98872 0x17f40b781a30d8e)))) (q (q (q (w 0xad62b486831116 0x31c33a8ac1009d 0x17c2b781c503be 0x24ac14b82b5030e) (w 0x28215dc569147e 0x17f4309889907a2 0x6e40dd819f1566 0x1ddc0078707018e)) (q (w 0x1d0c17982f105ea 0x1eb402680490cea 0xad400882bb10e6 0x24ac14b81f905b2) (w 0xae42b48587147e 0x2d9202fc05f0ade 0x17c3f041bb85f2 0x19b409c860c80bf))) (q (q (w 0x18620a3c1470ca2 0x4fc0a0863f1136 0x1c3c39387550cf6 0x2274119807c852f) (w 0x2ee42ef861307a2 0x14d429987ad03f6 0xb4c168813f0282 0x113c2c186750b02)) (q (w 0x1d0c383809105ee 0x15a414b856f0e3a 0x24b43f082b9026a 0x41203ec7e1026a) (w 0x105c1e340918a8a 0x8ce296851e820b 0x2382131c26300ed 0xcfc34b4297867a)))))) (q (q (q (q (q (w 0xaee15c8bc6856b 0x231211fc92d047d 0x2ec4f542bf8176 0xc9e3e288b0859b) (w 0x12c2198c5990f09 0x4041c0433f88fe 0x2d625b80b4869b 0xa0a1a9c5990991)) (q (w 0x1dc2e04283877e 0x3d649080f486c3 0x1f7a1b1c47f09ad 0x1dc185436981d2) (w 0xcd415a43738606 0xcc60a08330856b 0x1ad2103c207047d 0x116c14c423f81b6))) (q (q (w 0xdd616c83728533 0xe062c685871035 0x17f21c1cb2b0e1d 0x7dc55443878972) (w 0x15bc39341f793a2 0xbcc512438d8e3a 0xe844e2439785ea 0x12dc1cb83410b02)) (q (w 0x29c41cbc52d0972 0xee610d833e874f 0x9d40f881af05d5 0x115c19f41f1861a) (w 0x17f4294848d065e 0x149c2d185210bea 0x16342ad8559036a 0x1f418685690a1a)))) (q (q (q (w 0xc2417282e70b0e 0x161c580807d0b0e 0x40cb42758b1a 0xcfc2cf85b5139e) (w 0x6d417282e70b4e 0xc24186847f06ca 0x61478557051a 0x169c4e788ad0515)) (q (w 0xd940da833f0b3e 0x155c06880d308fe 0xb9c172830d0002 0x34412b40018612) (w 0x16ac0d7828f0d2a 0x14a42f885f30b7a 0xb9c000848307de 0x1234184830d05ca))) (q (q (w 0x15a4286858d0b0e 0xae402f86c500fa 0x2c6a000c2750fc2 0x161c068c557095a) (w 0x14842938b550b1a 0x62b480010bfa 0x5940b086950d0d 0x1b12000c05f0002)) (q (w 0x2c82069c05f0546 0x195a000c0d30002 0x14920b0c65d0ade 0x1f842b482f715e2) (w 0x17ec08882d282cb 0xbdc2b4816507ca 0x7ec2c141658fc2 0x1f840b082f703ce))))) (q (q (q (q (w 0xa0c47d8618832f 0x13e45758b1b1376 0xbdc0cb858309be 0x15bc0b280050fc2) (w 0xbdc168800102c2 0x113c00081610fc2 0xa320b2c00102c2 0x33c54b828f03e2)) (q (w 0x103c209820e832f 0x35c0b08355089e 0x1a6c3a081970bbe 0x2c843f082b902ca) (w 0x1f406980010d8a 0x65e02f85870b1a 0x13dc29380d116a9 0x16342c386050a42))) (q (q (w 0x2c6a068c0d30ad2 0x2bac06880c706d2 0x59434d8741032e 0x1f603e80011642) (w 0x59403e87ad05a5 0x1f8415c816105ee 0x7dc50240018002 0xb4c02985690d3a)) (q (w 0xe0c3f0822b05e2 0x1534511407d8002 0xe0c17882d300fa 0x205203ec7e10002) (w 0x17f4452804b14b6 0x17ec1f28a1b140a 0xbc416980530ad2 0x1f42b787e10456)))) (q (q (q (w 0x288a029c0010706 0xc5402982d302aa 0x41c187e105e2 0xcac1d385fc8003) (w 0x43f08b530fb2 0x62b487cd008e 0xa029c15508c9 0x165430d407d8aa6)) (q (w 0x2b2401e40d18c3e 0x111422185c881a7 0x57403e802682cb 0x1d74025857c832f) (w 0x1daa0d7c48b0912 0xe00181b581f2 0x7c62ca8749004e 0x62c0b881c70699))) (q (q (w 0x11d405584970492 0x5942e285dd017e 0xd8c1eb8a1d0886 0x16242c380ed0816) (w 0x1712076c37f06f6 0xb0c08f8443014e 0x160c02d82d9024a 0x118442784e70746)) (q (w 0xd141a386fb01da 0x3ec02583790686 0x1a9c3b883ab112a 0x1cac32f87290eae) (w 0x31c0688af50c82 0x65c27784f3130a 0x1d240d781f10986 0x56c09a8027074a))))))) (q (q (q (q (q (q (w 0x161c069815d02aa 0x1a8c37d40a78b2a 0x2fc055824304a6 0x2c6422185c50196) (w 0x136c11f834507b2 0xeac44a84ef130a 0x190432f87570d4e 0xe9455080d115ea)) (q (w 0x5740aa815b004e 0x65c053859501a6 0x29c0018aa0814f 0x31a001c0270b2a) (w 0xa540c3819b10e2 0x2d3c37f849b0486 0x57430f82d905e2 0xc3b9874d02aa))) (q (q (w 0x124426f8506814f 0x13bc1058583130a 0x8c40e080c706ee 0x21a2065c2190686) (w 0x8f459980e309de 0x32c279815d1776 0xc4c10c8099005e 0x267403e87310ec2)) (q (w 0x2a0c09a88eb06f2 0x1d340138773168a 0xc069815d0c3e 0x1f82001c03d014e) (w 0xf2017c05f04ca 0x34c001807301a2 0x872001c02702ba 0x2a2c06389e30f82)))) (q (q (q (w 0x9c13180d100ea 0x2dda02fc03d0006 0x24b204cc2f10f8a 0x14ec30340a78006) (w 0x1ee417d8447062e 0x198c2ca865e8197 0x1f40198a8281a7 0x1f655080d11592)) (q (w 0x1bfa071c0031155 0x70a076c6fb0b2a 0xc5416c827d01c6 0xc4f1826301da) (w 0x38e01e8aa1014e 0x2a0c419804b0b05 0x31c5d582190f3e 0x87417d87c1062e))) (q (q (w 0x98c54580ed01c6 0xc02f80a7007a 0x664001c027074a 0x66c063403d82f6) (w 0x29e5b9800280bf 0xf2071c1950005 0x288c45a403d814e 0x28040f789f281f7)) (q (w 0xbec07181bd0006 0x2712092c3131402 0x6ac4f983131756 0x5fc0bc82fb13e2) (w 0x1e9a0c5c00301e2 0x656001817b09ee 0x49600189d10249 0x1e9c07189f11405))))) (q (q (q (q (w 0x65e00185e1007a 0x2ccc4f880fb1231 0x27340dc853901c6 0x2604092819701e2) (w 0x3ee001825d0a96 0x2eac2c1845d0945 0xbc40dc81a302ba 0x3ec00180f1125a)) (q (w 0xe940ae8b3c824b 0x9e01380c70432 0x69401382071201 0xf407d8003030e) (w 0x9c411e4027824a 0x152c01382950316 0xe092803d0006 0xc4f8819501c5))) (q (q (w 0x38a001c125007a 0x28044e882fb014e 0xe07d80030626 0x5d2013c22f1391) (w 0x1b6201ec0dd01b6 0x1bfa053c637019e 0xe0a071c62d0562 0x150438f40fb922e)) (q (w 0x436086883a824b 0x2c520bac1911015 0x804045418b844a 0x6563ec89fd1106) (w 0x65e3718ae30e21 0x1bda0ccc8a30e3d 0x180a0d1c6cf0a8e 0x696336867d045a)))) (q (q (q (w 0x244c0ccc0770331 0x6663eb81988357 0x6be33e80790e75 0x107c23387e91025) (w 0x23441ce82d9083a 0x22ec2be85810706 0x1faa0dcc587106a 0xa940a284f9139e)) (q (w 0x11e40be81810e16 0x107c42781050bbe 0x112c58d86c50652 0x2d520a2c44f02c2) (w 0x2d4a0b0c19109ea 0x90c1c186950ac6 0x7ac3f641bd8002 0x45c48c834b0387))) (q (q (w 0x29dc3e289bb0f6e 0x5140b081bd05e2 0x111c02583290a3a 0x4130844f0896) (w 0x51601786c50fc2 0x58605d84930815 0x16343ca80fb0701 0x413286c5054a)) (q (w 0x6e207dc7e1003e 0x1f8400082650a3a 0x4d407d41b9803e 0x2d4c20f85df0826) (w 0x3ee1c684ff083a 0xb6417b8051112d 0xe7440a85830706 0x213c07d846707a2)))))) (q (q (q (q (q (w 0xa9420b838d09fe 0x994362841f0bbe 0x2d4c3f0801f0002 0x15bc3aa4051883a) (w 0x51406340fb8e86 0x7c02584f902c2 0xa020a2c0fb00a2 0x160c1c18b5305b2)) (q (w 0x99436288151106 0x40a28465026a 0x3ec028801f0fc2 0xd9c14b8340837b) (w 0xe740dc84630816 0x1440a28463037a 0x14607d801f071a 0x2d4a07dc4f9018d))) (q (q (w 0x1cb20a2cb1b15ce 0x2b20dcc6ed0ada 0x15cc37a403b8076 0x1a43db80ad8e86) (w 0x7c4a0801f0a5a 0x1a43de88ee837b 0x220c3f084e70a5a 0x2c24034c1bd003e)) (q (w 0x188c1588680837b 0x10e40f3878e83d7 0x2afc1e9808c83e3 0x7de29e871e811b) (w 0x21fc42642018ad2 0x2222103c44f1216 0x23ec4fd884f079e 0x180c0e7880c841f)))) (q (q (q (w 0x1ac040807f018e 0xf9401489ec80ff 0x2c8421a402984ce 0x102c1da83d70cea) (w 0x19dc24984f10882 0x19c433b81170ce2 0x19b403f866a8103 0xe94001804f0052)) (q (w 0x13d433c40298cf6 0x13c401486690a8e 0x10742c780808053 0x1fc27a8b2480ff) (w 0x1eda014c04b0052 0x1eda03fc6710cee 0x5ec0be84230076 0xee2258447089e))) (q (q (w 0x5fc02588330195 0x2b2403880d08103 0x1dc43787108197 0x12dc05d8340847f) (w 0x257c22584470302 0x94e19984be8493 0x94c3db836b11ad 0x111c0c081790492)) (q (w 0x257c0fe81ff138a 0xefc11f41fd8aca 0x8fe388860d0e0a 0x9260818a810c9d) (w 0x113c32c86530f6d 0x29b412486f084a7 0x95e1c183608493 0x98632a82df0e09))))) (q (q (q (q (w 0x1fda131c2df06a5 0xc384427191e6 0x9f612e807684eb 0xa0636881410c11) (w 0x8f2141c19f01e1 0x14ec45d42d382ba 0x492175c3370672 0x27d2197c6811592)) (q (w 0xbbc449433f877e 0xb4401c89611152 0xd1617a858303f6 0x1d343b7807901f1) (w 0x794587853d0d02 0xd6427b87b504ea 0xedc45f840b0766 0x192441282eb08c6))) (q (q (w 0xc03b817f068a 0x20bc2b488a90162 0xbd42c181fb05a2 0x58420381c285d7) (w 0xf9c0588181148e 0x258416a82d1088e 0xbac22781fb05ea 0x70c22d81608387)) (q (w 0x6040fd896107ce 0x70e175844705ea 0x214c00581a901e1 0x5820d4c18102f2) (w 0xbac3fa816185de 0x15fc27c81a90302 0xbd40bf81c31366 0x5821a2c0b109ea)))) (q (q (q (w 0x13e40d48345005a 0x5fc0e189b30afe 0xbac17a80b10302 0x3d45e5402d89ea) (w 0xbd405884e903b6 0x214c0fe80fe81eb 0x2c40c080110092 0x75c16a811305ea)) (q (w 0x5fc4d984fb14ca 0x3d4175844f05ea 0xa4c5c040ff805a 0x13416884fb042e) (w 0x25841f38af905aa 0x3fc0ff81fb088e 0xbac22780f5005a 0x213c49440f585ea))) (q (q (w 0x1c640b0c7b701ff 0x3ba0d4c0b10302 0x2f5c33840ef83ca 0x1dc05d872d020a) (w 0x3d40d481610006 0x7c0588181005a 0x7ec43e402d85d6 0x1e3c21c88db0426)) (q (w 0x2e1a016c2f5005a 0x1c4df40b1937e 0xe441c984cc81eb 0x6a62288ac282c3) (w 0x19f20e1c9c70dc1 0x7fe388861b0282 0x7a109c2810cd1 0xa06278802f805e))))))))) (q (q (q (q (q (q (q (q (w 0x17da149c5cd0e15 0x1192175c6910276 0x1a8a17ac467156e 0x15821a2c2f1165a) (w 0x12c23243479696 0xd361db88c88697 0xafa1aac41d08d1 0xf944a643618b22)) (q (w 0xd8e29682330a42 0x1e6c2a281ef03c9 0xd8c4fe41ef850a 0xc6018806e86cb) (w 0x83a037c2f70f1d 0x68459d420f82a6 0x1cfc086874c8343 0x6cc12a84f90152))) (q (q (w 0xc240e5881904e6 0x1d7c53982c30616 0x1a0438a8077050a 0x1dbc2b882b90006) (w 0xc03b81270a1a 0xcfa054c76f0ae2 0x83c2c1861f09be 0x13e439f8773089e)) (q (w 0xb6403b87610e62 0xc38a82df0cc6 0x2a634081ed0152 0x81c09980650b09) (w 0x113c23388fb07a2 0x24640e2877e80cb 0x2e433f86cb044e 0x1aea05cc7710c3a)))) (q (q (q (w 0x97c05c815d16ce 0xc5416983128173 0x5fc0bd891b024f 0x2e600180b904de) (w 0x4ce232888d10a5 0x57433f8ac50c39 0x8ac17881c5062a 0x2e636587710172)) (q (w 0x86430e8a6f0cfd 0x64418a831302ba 0x1b9436584ef0ece 0x89c54c41b38006) (w 0x57430e867f03db 0x23e414c885c84ab 0x1d74278873d04aa 0x13bc3b381910e5a))) (q (q (w 0x17ac00186e50d96 0x6ce0d982fb05f2 0xb6417e851b0cc1 0x6cc3b681cf003e) (w 0x1dd436586fd0e96 0x95605c87710b2a 0xc4c0ae82191525 0x6cc3b68255062a)) (q (w 0x1b2c3b885950eea 0x1e220d9c0b90dfa 0x1bf40d9874b03ca 0x1f243bf40b98172) (w 0x7c05c80ee8367 0x3be1c984e28173 0xbd212ac5690a91 0x1dc54b425f82b6))))) (q (q (q (q (w 0x79448f426f8606 0x17ac17c832684e7 0x9cc3898231045e 0x15a405c872d0cca) (w 0x19fc019874a84e7 0xa6627c873c8067 0x2e40ae861d0066 0x9cc18c83b70eda)) (q (w 0xce2b481e50e12 0xcc396875d0a5d 0x165420e87748067 0xce019877104aa) (w 0x2e433f889f0531 0x1dd42ca877083cb 0x9ce396875d11f2 0x794220841b08c5))) (q (q (w 0x1d2c0aa86610eda 0x24920f2c07704e6 0xce412a81e506da 0xce05c84f30066) (w 0x2e600184f70d6d 0x79638784810e0d 0xc06e80db0d21 0x9ce278863484ab)) (q (w 0x19042ca853f0e3d 0x14431e841d0c8a 0x9cc31a84f50533 0x155429382b484e7) (w 0x18ec319884f0826 0x191425685950a7e 0x13bc320863d083a 0x137c43d85fe856b)))) (q (q (q (w 0x18ec3db8815111a 0x19042ca86290c66 0xefc34742d38c8a 0xeec0b28ae485eb) (w 0x1e408183ab12c6 0x23ec310862310aa 0x18941be82f50bfe 0xbd631786390c62)) (q (w 0x18da100c2010065 0x18a431f864505ea 0xad427b82d30c82 0x18ec319884f04e6) (w 0x1902169c41d0836 0x13dc31480751546 0x18b415a863f04e6 0x213c44685ff05a6))) (q (q (w 0x106c31d86330f6e 0x89449a862285eb 0x18b427b8629039e 0xad431f827305a6) (w 0x9ce32082f50c5e 0xa62169c20f0bfd 0x200a139c2b504e6 0x209c31e42998322)) (q (w 0xbd61a58032856b 0x1192185c4f50095 0x4d442a8327889e 0x21541a88464867f) (w 0x9cc319863b026a 0x13dc54886288697 0x18bc320822d0c46 0x113c2ff82ff0c7e)))))) (q (q (q (q (q (w 0x2984319863b041e 0xbfe13988d90d5a 0xd2c17f82630c41 0x150c29e863d0c8a) (w 0xcc31786410e12 0xb4a17fc62d1782 0x18cc31d88550282 0xa5a169c6230c5e)) (q (w 0xcc42ff434b93ba 0x237438f433187a2 0x2ae41db863501d2 0xd2c322830b08c6) (w 0xb4c319863b0b62 0x1dc311862d05fe 0x13dc314822504e6 0x1c22169c6410c5e))) (q (q (w 0x18f4322853f16d6 0x9cc2d842d385a6 0xb4e16982ff0617 0x3fc31e80e7106d) (w 0x1edc22580770066 0x39e31b863b0c66 0x144b284f1015d 0x162c02780df02be)) (q (w 0xe941e58955108a 0x113c3db80e70096 0x9cc319863b0896 0x11c19840af85a6) (w 0x1904319863b1396 0x1fa423186230c5e 0x39e13980af0b62 0x39c1ef83d1099d)))) (q (q (q (w 0x1dc319863b0fd2 0x1904231833f0c5e 0x39e13980af0b62 0x160c46884d91375) (w 0xf440af82f700de 0x18ec0738265008e 0x119423182d30c66 0x189a037c0af04e6)) (q (w 0xf5449086b30112 0xbdc2c188d109da 0x18ec55c83d102be 0x9cc23284630c66) (w 0x39e169802d015e 0x15a448381f70c89 0x2bc03b86330c76 0xcf419c806f0066))) (q (q (w 0x20dc31b40af81ce 0x13bc4828b8701ff 0x9cc03b80e7015e 0x3fa057c06f0066) (w 0x18ac048803300ee 0x7b2037c06f015e 0x18f431a86290322 0x18ac27784f109e6)) (q (w 0x246320806f0006 0x19142a0859505d9 0x18fc03780030c56 0x13d415a40af8c82) (w 0x89c05783bf0c6a 0x1904001862b00e2 0x18da057c06f0122 0x31c27c8635168a))))) (q (q (q (q (w 0x24431f8641015e 0x24543db84648123 0x9cc319863b02ba 0x24431140af80de) (w 0x262048c0af0bfe 0x2be42e88770d5a 0x217c46889310475 0xc40a88350b62)) (q (w 0x235c5ed863481cf 0x5742ff8623128e 0x39c3db84470b62 0x9cc319863b015e) (w 0x246048806f0c82 0x279c31189391129 0x9cc232815d0bfe 0x1bc18583b70c6a))) (q (q (w 0xe6c49383d4815f 0x3fc48a87b681ff 0x18cc31d830b015e 0x18da057c06f04e6) (w 0xd0c20583d70f1a 0x17fc31183bf112a 0x118c234844102ba 0x19041398635015e)) (q (w 0x2be048862d00de 0x118c05789470f6d 0x16c431d863304e6 0x18cc05780a304e6) (w 0xf7c09540af8c76 0x18b43c486368257 0x150432085950122 0xc31580af0c8a)))) (q (q (q (w 0x165432040af80de 0x7142ce41ed8c8a 0x2a0a0fbc191041a 0x18641e7815d11f2) (w 0x1c9c03c80710e72 0x4b4019423b8eaa 0x1d54393858908e2 0xb0c16c81910a96)) (q (w 0x6242d081090b0e 0x42c0c78163038e 0x29fc0e787250ea6 0x1dc00180c70572) (w 0x10742d8890c8213 0x9ce00182f111aa 0x426414829f0211 0x19ec11d81b30416))) (q (q (w 0x57431f86190576 0x1b84102858902b6 0x1be439287530006 0x1dc0e28a8304e6) (w 0x243c14b83d08367 0x1b84127810b0066 0x1be439287530006 0x23e403b81c504e6)) (q (w 0x1c9c54187550366 0x42c08482908217 0x8142c4823b019e 0x9cc37c80030dc2) (w 0x19ec03b81c51506 0xec48041098c7e 0x424218889b08ca 0x1c9c3aa8a830366))))))) (q (q (q (q (q (q (w 0x3b2084c20500ee 0x235a085c109039e 0x116c1b783670fb6 0x1bd437684470f6e) (w 0x1d407c86f08367 0xedc0d981330c16 0x42c04d88f90dde 0x73c03b86ed0dea)) (q (w 0x1d603b892d0212 0x63c12882471011 0x1624147828d0312 0x42e139807681f3) (w 0x2420d9cad700ed 0x714085423b819e 0x13d45a28a5e8217 0x20ac0fb8773130a))) (q (q (w 0x1c403b82f10b12 0x1b8c2ca86e683ef 0x7da123c0770006 0x90c55082470476) (w 0x344564822b0122 0x1dc0ad815d0216 0x24603a8109038a 0xfa41e080350b91)) (q (w 0xba408f812300c2 0x170c05f80fd0156 0xa7c0b885ab1012 0x1dc18185891052) (w 0x6240e481cf02c6 0x1c4067820b031e 0x104c1c78852806b 0xa1c07c80330b62)))) (q (q (q (w 0x33c038820b006a 0x193c305897f0cd6 0x56c0aa815d0c5a 0x1bd43758b5701da) (w 0x24453f86f30dda 0x73c0b180770006 0x1d409a810903a2 0x18606780ae806b)) (q (w 0x34203ac31500ed 0xc5403b815d0efe 0x24610c80771592 0x1074055c7dd1395) (w 0x9fc048824d1186 0xd403b80030c0e 0x2fe18980768123 0x165c07640918122))) (q (q (w 0xa4444340f99592 0x1dc0018589041a 0xe1c11940fd840a 0xb04076410994e2) (w 0x90c01a85870212 0x2f413d826d05b2 0xc04882f1129a 0x2f434c808b00ee)) (q (w 0xbc417d894d04da 0x24413d80770006 0x24655d80328117 0xca085c5871575) (w 0xd43fe41238a4a 0x110422489b08313 0x1a8c1a2884a831f 0x248c11541d18f9e))))) (q (q (q (q (w 0x6260c480be83ef 0x8ee3ec88c114e1 0x242128c41d11b1 0x26bc5a389570fb2) (w 0xd4001858704a2 0xbec17882d90116 0x24603b818905f2 0x255c53182991511)) (q (w 0x89c59c4251935e 0xc106820911ca 0x256c136c03500ee 0x24427d85610af2) (w 0x24603b8189040a 0x70418c815d04d9 0xbec178800304a2 0x24403b818905f2))) (q (q (w 0x3c44885da84a3 0x26bc59180130012 0x24424382510972 0xbc416c80350b0e) (w 0x62417c82fb05fa 0x41c550401380ee 0x3e2083c2c50123 0xb6417882fd0026)) (q (w 0xd403b85870312 0x161c08380ec8027 0x1dc2a680d3006a 0xbc40fb80be81f3) (w 0x8dc065410780ee 0xb640098077017e 0x814045810701f2 0x49e09380768313)))) (q (q (q (w 0x7de03b82390195 0x7dc18b815d0195 0x3e416c8189024e 0x22c1028077020e) (w 0x70451d40cb8026 0x3e606580770626 0x26a083c6710135 0x268408380710c1e)) (q (w 0x4c1878239020f 0x49e065807702fa 0x1c433c85e90cd1 0x62603b8003044e) (w 0x182c067824f01f9 0x180c47285ff0c12 0x8ec17880330312 0x25ac0ae89a109ea))) (q (q (w 0x3e4093831914b2 0x22c01a80770006 0x185207cc0cb0026 0x1dc0ae82410806) (w 0x3f607c80cb0026 0x26c3e282d90215 0x1f6403c803314d2 0x255c0c28a25135a)) (q (w 0xc1208099135e 0x4c045803500ee 0xd607e80f90196 0x60403b85af020d) (w 0xd44f780768117 0x7f422e858281f3 0x22c0ae80f91756 0x1dc01a817905f6)))))) (q (q (q (q (q (w 0x4e0658013040a 0xd600186a50259 0x57447c8ad10265 0x14b441e83488117) (w 0x60410e40cb8fb2 0x87207cc18302fa 0x3f603b82fb05f2 0xccc083c41d057d)) (q (w 0x116c2d8410b8652 0x121426a857d11f2 0x1dc00189990a5a 0x3c41f8bca824f) (w 0x49c20e885d10da 0x123c04588650026 0x482096c077040a 0x139c42984650af6))) (q (q (w 0x23e40098077025a 0x48603b8877091e 0x2644d782d9116d 0x1ef43e2874304a6) (w 0xcec0be81810dba 0x49c01981210306 0x4c03b80030b0e 0x11f428a4121891e)) (q (w 0x93c2c485870906 0x4b6220878c824f 0x2aa099c4ef0025 0x13c407381d10096) (w 0xc178841d0366 0x1dc0aa815d040a 0xafa055c0130242 0x4cc00984f11382)))) (q (q (q (w 0xdac0f940e7883a 0x42c4ed88d7066e 0x39c20e890509e2 0x4c05587c5006a) (w 0x2b6a01ac0770266 0x276c1b040ab88ba 0x232420e8a070b62 0x13c401a81930156)) (q (w 0xd609081330026 0xf6a073c11b04e1 0x92c16141218202 0xbe405f418985c2) (w 0xbe403a40bf80ee 0x2fc1028ad502ba 0x1654395407580ee 0x29bc56440bf8e62))) (q (q (w 0x86411b819101a2 0x8742778313130a 0xd403a824701fa 0x82a009c01300ee) (w 0x8e412280d100da 0xc64397875f0432 0x1dc2c4828f054a 0x7341238191035a)) (q (w 0x161c14882c5038e 0x4cc4c281910b12 0x3b404882d9048e 0x34c03b831505e2) (w 0x4e01a801304fa 0x91c00980cf1591 0x203c3b94013806a 0x2b2453780cf044e))))) (q (q (q (q (w 0x644009815d01a2 0x1dc2c48247130a 0xd40f68133006a 0x56c01d84bc8027) (w 0xd605f801300ee 0x3f403b815b0621 0x2eac04085828077 0x3f401d8205047a)) (q (w 0x1dc45c815b006a 0x2fc00980f91136 0x8409780f2806b 0x2741b8803f000e) (w 0x295c23284690fc6 0x10c40ad88c30632 0x4e03b8013006a 0x9c2010c7ab0065))) (q (q (w 0x1f452f40358202 0xc5c0ae84f309f2 0xee03b8013018e 0x13cc10888a10c0d) (w 0xec1178231043a 0xfe03b8013018e 0x6ec29389950065 0x13cc4c286071506)) (q (w 0x91c2c4858709ee 0x3b41178231043a 0x4c063803b007e 0x1e84308403b80ee) (w 0xebc04a841d0816 0x6400e811d07ae 0x59c350843b0036 0x17d4159846f0996)))) (q (q (q (w 0x152c09381210b46 0x58c3fb82e30312 0x161c08182c703a6 0x4641488a7d0362) (w 0xada00cc24f0b12 0x58c0d880190c72 0x62453e829105c6 0x16242c387f7058e)) (q (w 0x40c2a580770606 0x6612781190286 0x6446a8099135d 0x8d41178219146a) (w 0x230c030824d0066 0x1dc00980c70076 0x2c8c22780528033 0x31c01d8a3511aa))) (q (q (w 0x6420e80770026 0x4c063803b045e 0x23544ab401980ee 0xec1178a350006) (w 0x6e03b8013018e 0x6c00c88d514c5 0x4c063822f146a 0x1dc189803b00ee)) (q (w 0x9044f889b08033 0x31c01d8019146a 0x31a00cc0770026 0x6e03b801313e2) (w 0x6451a88d51359 0x1dc00980c70076 0x4c06384f30036 0x6e00987e48033)))))))) (q (q (q (q (q (q (w 0x281c1ea841d10d9 0x3f427c87f311f2 0x8c411a830f004e 0x6417c8013018e) (w 0x63c591401d80ee 0x29a400d8a6305fa 0xbe400980c709f2 0x9e03b801905f6)) (q (w 0x240458087042d 0x1ef441f8a2b001e 0x4c06384f9004e 0xbe417d8185003a) (w 0xca004c0770032 0x7400c82fd01ce 0x2f44a6400f80ee 0x5f400781090196))) (q (q (w 0xbe417d80030012 0x6c03b801905e2 0x2a0c4208a5e8013 0xbf427c811b1542) (w 0xf5c00d80090032 0x3e03b8013018e 0x40416182430a49 0xb642c380d31592)) (q (w 0x13dc2fe801905fa 0x31c004800f0036 0x2b22007c0770026 0xcc03b80d3006a) (w 0x6417e8009001e 0x1fea004c01d00ee 0xcc50388e90386 0x180446c8ab90a4e)))) (q (q (q (w 0x2ac0c985630b62 0x6c2c48587083a 0x91c18c86dd0daa 0x255c00980c70462) (w 0xc00482f905f6 0x55a004c0770032 0xe54166400f8026 0x159455c80330a4e)) (q (w 0x2ac0c983630ac6 0x16242c38319083a 0x1bb437a86f90006 0xbe417d89af0462) (w 0x6c2fe8013018e 0xbc4004800f0dee 0x2407680770032 0x2603b801905e2))) (q (q (w 0xa0438f400f8e3e 0x1ddc5c340138012 0x1d8408884f70f36 0x17e406d80b08033) (w 0x1e6c5c382651292 0x6627c801909ee 0x6427b8ae10f35 0x6600484f30b26)) (q (w 0x226a00dc0f50065 0x21540a382930e06 0x4ec329889a803b 0x51c42a8293003a) (w 0xa4c338889a803b 0x7600e814710aa 0x17fa013c0090a15 0x188a01ac603027e))))) (q (q (q (q (w 0xd601a81490282 0x33201dc009176d 0x1e438c403f8012 0x24092406d8ce2) (w 0x1de291803280eb 0xc3203ec4770065 0x2418340818012 0x24628683e6810f)) (q (w 0x156a04ac52d0065 0x242ab40998012 0x2ae1ef8032813b 0xca058c3e30065) (w 0x147401940bd87ca 0x32e0048508817f 0x1412066c0090a05 0x99401940cf8012))) (q (q (w 0x34e134803281a3 0xc22073c2670065 0x14343ea40ed8012 0x3e6445803281eb) (w 0xca07ec8830065 0x143446b410990d6 0x476004843e8233 0x249a090c50d1251)) (q (w 0x252c01941258a1a 0x4be28686b0824f 0x2752099c9970065 0x2574019413b8012) (w 0x58e3ec80328293 0xca0b3ca3f0065 0x1e3c0194185914e 0x63e49580328313)))) (q (q (q (w 0x254a0c9c9c50065 0x29c401941ad8a1a 0x6ce00484548363 0xca0e0c50d1265) (w 0x16c401941c393fa 0x7465638032838f 0xca0e9c5310065 0x243c441ed8b5a)) (q (w 0x7de004878083e7 0x2ed20fec0091565 0x143448642118012 0x8662868b86842f) (w 0x293210ec50d1721 0x282401942278012 0x8c62868acc845f 0xca11ac8850065))) (q (q (w 0x11c0194237887a 0x8e600488dc808f 0xca11dc50d07e1 0x2814019423d8eee) (w 0x91628683008483 0xca025c04b0065 0x241cc4247941a 0x93621c80328497)) (q (w 0xca127c6a50065 0x14344ed425190e6 0x8ce119803284a7 0x10a132c50d16d1) (w 0x2457640438012 0x13e027803284cf 0xca00fc50d003d 0x5640194269872e)))))) (q (q (w 0x7e60fc803282b3 0x632136c50d0ad1 0x244c8418d8a1a 0x9ce28682ee84e3) (w 0xca015c02b0065 0xd2401940298052 0x6560ca803284f7 0x6e20f8c1f10065)) (q (w 0xd9401941b98a1a 0x6a60d4803284fb 0x24ba143c00911e9 0x774019428d8012) (w 0x24286808483bb 0x10b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704932475),(1,1581239),(4,129),(7,999542),(9,13893034102),(11,657604719695413264),(12,1116995523670524024),(13,1035941174060408946),(14,12886179873),(15,1007731),(16,136903291977842),(17,126455515504777),(18,508942496047554577),(19,62129386946608),(20,121504021757982),(21,896319142465953906),(22,12550856877),(23,15704973435),(24,24181431194046605580967943),(25,1982578),(26,83572547919905),(28,1121499123834839191),(29,67078128787487),(30,873798944634888330),(31,8188223543),(33,292766415130451997),(34,103916399558768),(35,14295646322),(37,14832746610),(39,102816619053134),(40,1917051),(41,120960776151197),(46,842259452384034928),(47,100616656707630),(48,83566574952471),(50,70730573036555110817439889),(51,100615448510576),(52,16711630971),(54,113262784274447),(55,12886147096),(58,8188272695),(59,134154512908402),(62,129208120270962),(63,14832697374),(64,35737886392352),(65,2312459644815663563120083932143647),(66,966771),(67,35738154893360),(68,12550856851),(69,1121521664561520785),(70,9187505476085763776657),(72,116562393710707),(73,864721918002200606),(74,16712114290),(76,545000433077911608),(77,1121521665433944224),(78,545000433883349048),(79,13959954589),(81,1121521665568268482),(83,819738701105192983),(84,614088990132322601010209447968),(85,14295916658),(86,15369453691),(87,1245208),(88,117112149532786),(90,9187527997933735002286),(92,127005874454574),(93,1769667),(94,14161174642),(95,134704335839346),(96,102262097829915),(99,1425454),(101,62129655382064),(102,62129655578704),(103,62129655578672),(104,102816619585650),(105,102816350888050),(113,9150422813657874776121),(114,128651048616003),(115,100617327632498),(116,304567404733485990960005644319),(117,66527500755034),(118,35738154893344),(119,269902968788146322503121567778),(120,136901748514982),(122,1116998268691046464),(124,1017928977057505394),(125,1695790),(126,136905037152370),(127,1089992619885969552),(130,14564294776),(131,1121522765146996936),(132,842273746773524594),(133,136904634384579),(134,36876185511350615042121759),(138,69519950026376870955065394),(139,1026937277300465858),(140,118761484501107),(141,10469466139),(142,8121114715),(144,127008090169459),(145,124258908258418),(146,14027399283),(147,118759537926258),(148,927821796849270862),(149,136903493574802),(150,995345550931353631),(151,136903090839667),(153,1121520564580049010),(157,66528171745359),(161,85772108693537),(162,74962034446311996887785504),(163,105563586428961),(164,846779544618819698),(165,1026927378205712529),(168,12953297041),(171,1892398),(172,56524034345510701504708722),(176,549497984988618829),(177,136904365719666),(178,122407429003680743806222365),(179,102816619225202),(180,7158160957197448724614),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,14905419600110310195234),(185,873791246241448070),(186,35667111960142563678347289),(187,873797843311214726),(194,1099002566443196530),(196,846779546565165170),(197,34156102363165156679475231),(198,38219199403552362838972536536890081311),(199,102816619479154),(201,136905036890226),(202,75264045004242751826755698),(203,1116998272918880313),(204,1116998273187889216),(206,1121499123834757255),(208,12282355847),(209,1035930181091385402),(210,105562780344350),(211,819750800968704134),(212,117110606110834),(213,1117019164311502912),(214,9150639006238916313203),(215,113257214238735),(216,16712007794),(217,279805582076014257052965920785),(218,8633580679687484071950),(219,297137347494716231541116469282),(220,107214866964595),(221,133606367830197),(222,12483256440),(223,129207381754029),(224,1062978718233084019),(225,136903963148402),(227,16711876722),(232,9187505476087642824818),(233,1121520564311597170),(234,10994736881380184383498),(236,297137347494756763937762803746),(238,8634103162123968856178),(242,38883813381633849330073613609208111118),(243,1053937981860438154),(244,1053944579064422538),(245,1116976274834137118),(246,1121525515335155826),(247,15436013623),(248,70729097265501268822294642),(249,7919591483),(251,292764765259038737),(252,6936818045460558168178),(254,292766964282286097),(255,105562780860449),(256,133056611483769),(257,8633945524040436662444),(259,74055119085534635856470161),(263,125357345972369),(264,292764765259030545),(265,864791193677381665),(267,6936818044912748806259),(268,136354877857907),(270,1035941171979771982),(272,13959930009),(275,508963937799495697),(276,2373324208112046637570627813646370),(277,106115422896298),(279,136904634065010),(280,837770147750289523),(281,136904365981810),(282,102816619348082),(283,16711852146),(284,36574396877382818128592928),(285,8486430097902803140723),(286,68915671624572379876909170),(287,74961887246228001244315696),(288,124255217016946),(290,136351656632435),(291,1040434330541809778),(292,102265050619931),(293,9150404799259365212192),(294,846779546564911218),(295,107214867447922),(296,842273747041992818),(297,69521204576160153377243251),(298,100615448510528),(299,1117021363334725696),(301,12282405011),(302,1581213),(303,8412706203342051221657),(304,7600923335263932358715),(305,8522904704549793300509),(306,12483256435),(307,74960116079503923604742176),(308,5050896941191451743247091623223410),(309,837769598330101906),(310,15704481907),(311,292766964819157017),(312,292766964282294289),(313,134704335569011),(314,12281921654),(317,9187505468389987778674),(318,9187496483181905231986),(320,13893034107),(321,1121523313359118505),(323,8188125239),(324,294663884419202946561789394975),(326,783705504362201120),(341,4353724365611158724633),(358,1049465171511754958),(373,58034195383254618657267743),(378,118761081536626),(403,14496825501),(407,136347629576222),(419,9187577554025263407293),(422,16711909457),(423,118761551487123),(424,8929264588548503781533),(425,1040393640692121632),(426,16711811232),(427,127008089751687),(428,1035941177416278150),(441,35738154827808),(442,103908211294240),(453,121509860958346),(454,15705071739),(468,43985767317574),(469,43985767317518),(470,7969475375035735818254),(476,2271889873847502041422045460684834),(481,9150639016132104618097),(486,8412670175645416308881),(488,1026937277300359313),(494,1522279351851835410),(502,58639654561377445085495434),(509,1026941674339901585),(524,14295441555),(529,1026940025743884441),(537,752144571701780511),(541,549489187821797402),(553,1026942224498704541),(556,7600923349562013057078),(569,194621209362531),(570,194621209395299),(573,4501415426636164587551),(583,2040003),(592,118761148833927),(601,16949685328359529442341665865445228578),(602,891353100413998297987756130342),(606,14765260953),(607,128108541313192),(608,136355079848104),(617,481939042305957930),(652,67078129066049),(661,4501298320399858393117),(717,14351864145614343323654),(720,14315123789751604543522),(721,15089887040847405711394),(722,3318029),(724,14647165183078376472610),(731,7084198286085813821478),(732,3252579),(739,3252585),(741,15052993570294320398402),(746,80273610948675),(747,3285347),(748,3285357),(749,80273610948638),(753,1035908187906162790),(759,80273610948720),(764,1116972981198831736),(766,15705358563),(801,114904267309126),(836,819735405792378934),(838,8633913976300372017275),(840,864771402066083904),(854,16711876789),(863,1117021362663121002),(864,1121523315305275545),(870,13288808598),(900,12885901430),(936,136354878759031),(956,864786795631353905),(958,1116992773347090489),(961,4353895526037841174575),(963,1058448728716075162),(965,58639802157838136153030790),(969,864776897878794299),(971,12483256427),(973,136354878374007),(974,761200153763561526),(975,481917598943272974),(977,14027399318),(985,1026934527514378393),(987,125359158264002),(990,1876188),(991,1117005969500332110),(993,95667175825457),(995,136347428249630),(1001,1597590),(1003,1116998272918937664),(1008,15704998011),(1010,1925166),(1011,8486340029205837258813),(1012,1116998272919207993),(1015,1035930179346415643),(1017,2040037),(1020,1035927975893524519),(1024,94011398602766),(1031,4464643520832861315094),(1034,129757137608891),(1035,355825057190502431),(1038,544971292731113504),(1047,129207381745837),(1052,79169199677487),(1055,1026919682631098536),(1057,1117019165250478158),(1063,125358889861314),(1065,1121521666105114818),(1066,105563586494497),(1068,16711876713),(1069,544997684567400496),(1072,927847086018650154),(1073,118761350357152),(1076,1035928531555983534),(1084,995362593965752346),(1094,120960037953681),(1095,13490135185),(1097,16711827606),(1098,360331405596811281),(1101,125357345939601),(1102,8633923006042299809964),(1103,3948017612972643049501),(1109,12953321629),(1116,1026934527514648729),(1117,134156123865292),(1123,2040052),(1124,16711909584),(1126,878307482668359705),(1127,136903694917843),(1130,136904902672565),(1132,136904701575337),(1137,128108541313191),(1139,12282380441),(1141,508950193568473105),(1142,128657156366540),(1144,544971293066715168),(1147,127008090243279),(1148,1121521665501053088),(1149,13758603409),(1150,136354877857904),(1154,16711876821),(1156,901257224969807697868629819435),(1161,1117019164310954048),(1162,118760746262673),(1164,106115422830746),(1167,8188248129),(1186,122105197422654854925770786),(1188,100617260753031),(1195,819754099772031030),(1201,481935743771074586),(1206,508963937799643153),(1207,4464643520832861364249),(1209,74961887021007882399752251),(1210,1035943376841785478),(1211,127005875363990),(1214,126456051982448),(1215,837748699420827695),(1216,1876088),(1223,68916926151805774565998749),(1229,1121521666105172172),(1231,79170139185167),(1232,113259361722383),(1236,927847080649941007),(1238,98967590600734),(1242,864790096045736000),(1245,130307833036971),(1255,508942495779250208),(1266,134704335896755),(1267,117112015798416),(1277,1026935077941559456),(1279,927841582420713487),(1283,16711819465),(1294,549489738181656602),(1297,10470252679),(1300,8412557571359201657000),(1305,292759817121161233),(1312,8412557571358731853959),(1313,126456320450662),(1314,136904902615219),(1321,12282380435),(1322,15503015966),(1326,102816485359770),(1335,216198623187427345),(1340,128655343706227),(1346,62266394973558564278681631),(1351,9150620988537844391975),(1352,3947868970543292342289),(1354,355825057190371342),(1356,355810761995763743),(1359,105562780344367),(1363,1022419930287661190),(1365,12483256432),(1368,8412688181794434162833),(1372,8412706208291061620930),(1378,508932599234945041),(1395,4464621008333423632416),(1402,85769423413275),(1406,1035942827086372998),(1410,3947895998188370518033),(1411,873798942822842502),(1414,136903694106736),(1416,7158178969948368552070),(1417,508942496047685664),(1421,15704481904),(1425,810742502202245148),(1426,136354877857822),(1427,98967590600816),(1428,12483256350),(1429,105561371533376),(1431,1117021365884346474),(1435,126456051982451),(1436,1035927977369919527),(1439,70728875710867016419557407),(1444,136351656632410),(1446,128655343706142),(1448,134156123644085),(1452,927843781712404495),(1453,1053968764628787306),(1456,1116994974384054330),(1462,136351656632432),(1464,102266796204086),(1465,1121523313292009641),(1471,128655343706224),(1473,1117019163908300858),(1476,136347428741232),(1479,126451824091248),(1481,127008090218646),(1485,113262180917326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x802149c50d06a1 0x3fa004c50d0012 0x6ec01940ff8a1a 0x2dc415181bc8067) (w 0x8063c986fa8377 0xb5214bc79b001d 0x3a14cc1491622 0x914007429f966e)) (q (w 0xa960ad80608547 0x32e06581d9019d 0x1822067c543001d 0x7c15141d99136) (w 0x19a2159c41d0547 0x113c15ac64d026e 0x4e40ec42b78c56 0xadc33486d50dba))) (q (q (w 0x764227864c83b3 0x1b5436e889a83b3 0xadc15a862a856f 0xbf41038580856b) (w 0x19a409f86d111f6 0x1b7415b862b056a 0x7660ec81350daa 0x76409a88ab0425)) (q (w 0x193409c8668840f 0x4e60ec8609040e 0x3b20ecc1531561 0xb6417e86d10fd2) (w 0x52c09c83d10352 0x7641598153011a 0x54c04f86dd0daa 0x1b8c116824a813f)))) (q (q (q (w 0x81e4c784648353 0x2ae2109cb370109 0x1b5436e88f7119e 0x15942558458856b) (w 0x27c1498053056a 0x1b5436e8085048a 0x2322029c2130566 0x1b5436e844f0146)) (q (w 0x70c16c8024856b 0x18240298669089e 0x107423242b7813e 0x12c15b86d102aa) (w 0x14e02986e3056a 0x27c30481390351 0x14e029825d0da2 0x113c029814f0979))) (q (q (w 0x27e16c81c280a7 0x1e6a0d4c4f50f35 0x13c402542b5883a 0xaee594800e856f) (w 0x4e415fc5450109 0x8943ac41398006 0x1e7c27787548583 0x61439a86f500f2)) (q (w 0x12143b0853d09ea 0x31c3f982c10916 0x5f44d689b509ee 0x1d420bec1830302) (w 0x3a0bec17d0fe6 0x612056c17d015a 0x1fcc3b080ad023a 0x2b63a1848b090a))))) (q (q (q (q (w 0x7c02882b70f79 0x1b7403a876082fb 0x2b605687f302fa 0x60636e85411301) (w 0x6020bec17d001d 0x2b60be80ad0006 0x3c59280291191 0xca408b84f50502)) (q (w 0x13d433c80cf015a 0x231c0f540298502 0x5f4001809282fb 0x118c1e78035034a) (w 0x19b401483f507e6 0xa620280d90006 0x23b2049c3f31175 0xed41e683c909e2))) (q (q (w 0x17e20bec0ad0652 0x3c2a1853f04f6 0xf427a81770bc6 0xca40be807b02e6) (w 0x10142508281016e 0x13c4597403d815a 0x3c0e38b830f3e 0x45a035c06b1072)) (q (w 0x2a44387407b815a 0x1ac0b9c6e90c1a 0xa04001877909e2 0x1ae1d2804f018e) (w 0x1ac0078b0d11f9 0x13e420284f50502 0x101408c8029007a 0x13d42b1821880d7)))) (q (q (q (w 0x2ac2028281001e 0x1192035c06b07ea 0x16020bbc00302be 0x5de0bb811113ca) (w 0x5dc0bec3f3022d 0xa5404b805b00b2 0x29bc16c81c5030e 0xedc03881fd1466)) (q (w 0x12845838003153e 0x16605680350652 0x238c14a80f113c9 0x187c2b18a070aca) (w 0x13d402c85ff0562 0xa405b80350102 0xc54f80d9080a 0x1ba42a1804e80b3))) (q (q (w 0x1c3c56281cf001e 0x164388860d0e1a 0x13d427c84f1018e 0xe9401e806b076a) (w 0xf601482810006 0x5cc02cc0cf009d 0x2cba02dc0030e1a 0x27942b18b83039e)) (q (w 0xb640c3829505aa 0x7f45198a6f001e 0x184c23d860a80d7 0x16c035861700b2) (w 0x2a7c583805700aa 0x13e427a84f1018e 0xc1eb8329074a 0x128401e83790502)))))) (q (q (q (q (q (w 0x15605b8029080a 0x24a02bc13508d1 0x2d202cc11904e6 0x16e2b18565017e) (w 0x195c035c2df1625 0x287438388fd1706 0x7642208249001e 0x2ac1a0805b08c6)) (q (w 0xf5c1948059009e 0xe9406382810006 0x13d41d88057015a 0x2dc1c2838909f2) (w 0x15401e84050052 0xca420284a1160e 0x19e2014c409016e 0x144007403d850e))) (q (q (w 0x16614386f680ab 0x56c12f817d08d1 0x15202dc0ad0652 0xa601481a909e2) (w 0x118c1f98091038d 0x2460148405016e 0xa4048812b022d 0xa605680b70652)) (q (w 0x1eca048c0ad041d 0x2b43db4093815a 0x2ae0568422812f 0x214a05ac0ad109d) (w 0x2b447c40b7815a 0x4ae0568452822f 0xf420b9c0ad1171 0x2b44cd4177815a)))) (q (q (q (w 0x6060568a2882fb 0x7420c1c0ad1481 0x2b41fd4185815a 0x52e056814a834b) (w 0x27ea0d4c0ad107d 0x2b444d41d1815a 0x28e05680a283fb 0x26a107c0ad04d1)) (q (w 0x2b40ca409b815a 0x236056808c832b 0x19212fc0ad1571 0x2b40ee4065815a) (w 0x22e056808a83bb 0x8f2134c0ad0525 0x2b40ec423d815a 0x2b6056820683b3))) (q (q (w 0x5fc103c18301e1 0x9ee2b7871a84e7 0xa647b80291725 0xc7c18e88170cdd) (w 0xa5640b86b88527 0x15cc190831f08f5 0xc743c142b78cde 0x13d439085470646)) (q (w 0xb0635c82930e2e 0xb02163c41d0051 0x13cc07242d389f2 0xc7424a83a909fa) (w 0x1c5c1608323063e 0x396394872105a6 0xb0213dc27b0e49 0x396072827b09e6))))) (q (q (q (q (w 0x39607284f70581 0x151c13dc4f70e41 0x1c5a072c2c101ca 0x9d436942c18c86) (w 0x8f414a427581ca 0x7e42ea866f05ee 0xc7c18e80dd01b6 0x1b4a14ac0e50da6)) (q (w 0xa5614a80e5009e 0x8d2084c4a70211 0xa5607286d3052a 0x1c6c14a82b70dd5) (w 0xc841918516852b 0x33c39042b7852a 0x9dc1dc42d3852a 0x144c04089cf0132))) (q (q (w 0x18c429e82b1056e 0x104c20e841f0e5e 0xa4c38b82810052 0xcb419086930646) (w 0x1b4c00182950e02 0x9b2072c48d01ca 0xa5429e827509de 0x26c160811684ef)) (q (w 0x4d418d831f063a 0x1ae407282770e5e 0x26e14a801f05a6 0x26c14a854304f5) (w 0x26e14a801f04ea 0x396139819d0351 0x232208bc4ef0719 0x59c0ac419d82ee)))) (q (q (q (w 0xca40b44273803e 0x4440878aa70246 0x5aa088c16701a2 0x59e0f181db0306) (w 0x9ca0c1c17708c5 0x6bc10642738112 0x31c59c84f1038a 0x78c13984ef03c2)) (q (w 0x183409e866c83c3 0x18ca01ac0350c5e 0x2d209ec671119a 0x1e6c3844273911a) (w 0x9de034800e84eb 0x3b411782b10ee5 0x1c4409f824d05b2 0x19c00f8aab0006))) (q (q (w 0x9ee06c86410cfa 0x9ea149c18f1555 0x9ee00f829309de 0x9b400080d116fd) (w 0x413d82348003 0x44a000c01f1556 0x23c213dc2d105ee 0x16a423a84b505ca)) (q (w 0x7542dd85b90b8e 0x82c106821f0436 0x13c40d741d58b1a 0x1d9410dcb3903aa) (w 0x7427984ef018e 0x1c4416b805d0cbe 0x17bc0f080410456 0x1b8c3ab86a7017a))))))) (q (q (q (q (q (q (w 0x87e15c84c30002 0x74279821b018d 0xb5c388805d0cbe 0x1a9c02081e30456) (w 0x130c00086e30eae 0xb5a10dc7650572 0x31c59c81af1002 0x13c400d80b30f0e)) (q (w 0x48c03e821b0bde 0x1f6000801f043e 0x9ea059c1e105ad 0x2cc03e8007000a) (w 0x13c458d407d83c2 0x197c00e81d48167 0x246416a871105ee 0x15bc15c87570d4e))) (q (q (w 0x32405f897483ab 0x75416582910b02 0x90c371858d035e 0x34c395816d0082) (w 0x31c0008b390eca 0x7843a484ef09e6 0x2c6c059807d0096 0x25bc32040bf803e)) (q (w 0x31c0898b39029a 0x1b8c2798919062a 0x408a41138cfa 0x70c3b9807d0486) (w 0x70c3b981130e22 0x34c02580010b1a 0x1f405f84f3000a 0x2c6c00f81e10166)))) (q (q (q (w 0xa2c2128196817f 0x19040648343081e 0xdfc1558291152a 0xb2c17881d50e22) (w 0x19f459c81af017e 0x1b8c2c687490eca 0x31c121873b0002 0x784059807d09e6)) (q (w 0x2c6c2778b1b003e 0xbc413787108003 0x2db4007407d85b2 0x1f402581c30167) (w 0x190412386e30002 0x2fe27a867d01ae 0x91c000841d0165 0x3ca05fc0bf06ae))) (q (q (w 0x34e062841f029e 0x3ce388820104dd 0x3a089c1b50e75 0x7cc3a44115971e) (w 0x43c03e8148829b 0x7cc37d407d8cfa 0xbd203ec74900fa 0xa145b6841d015a)) (q (w 0x2f420f840c8293 0x17437d416d81aa 0x119c1cf8131029a 0x1c19380ab089a) (w 0x52403e8641018a 0xfe403b405d802a 0x54233807b0162 0x113c02e86e301ce))))) (q (q (q (q (w 0x44a03bc015015a 0x6c23384ef076e 0x186c03980670096 0x5403b873b0122) (w 0x1b8c33e8749001a 0xb64137405d80ba 0x1de4be800e80e7 0x294a03dc2d90309)) (q (w 0x1cc14c407d81ce 0x31c00a8007021e 0x1c4432082a10422 0x1b8c0a9861b02aa) (w 0x19f402e814f00fa 0x9bc03d80b280e7 0x1f437180731556 0x53c0aa86410e22))) (q (q (w 0x17633e801500ba 0x54003810f0f15 0xd340184007801a 0x16843b981cd0b36) (w 0xac416e873b10c2 0x9c427a8279055a 0x25dc06387c3051a 0x1c443ab86a7014a)) (q (w 0x186c32086fb0006 0x45404d800d00ce 0x1c227805d003e 0x1dca003c0150122) (w 0x119439d84310276 0x113c003814f0126 0x1e02e8749002a 0x19040ff80150295)))) (q (q (q (w 0x1c4433e8007027e 0xafc02e40078006 0x119a003c0070dc6 0x3a018c1d10896) (w 0x17600f841d1712 0x1c57a88790e91 0x10341eb801f0cfa 0xafc371800d00ce)) (q (w 0x1741a7818300e7 0x1ee15f86e3002a 0x1740af807308c9 0xafc3718003000e) (w 0xedc44a405d80f6 0xd0c12f84630e76 0x107c366841900e6 0x19c03d861b00ba))) (q (q (w 0x3400a82bf0dc6 0x1760b6800d8cfa 0x71a033c0011555 0x3c5b68073883a) (w 0x24e001807b80ce 0x11cc1be890909a5 0xf742e985d70bb2 0x227c21d8443088a)) (q (w 0x19f457a865f014a 0xdf458d848d000e 0x1d2400684ef0ed6 0x400740a58e76) (w 0x36c371897d01e6 0x24c32080a50036 0x19f4003800d00ba 0x13cc59c80c68003)))))) (q (q (q (q (q (w 0xa0437182a1051e 0x49a003c00f1636 0x344be88fd083a 0x6c00980008037) (w 0x1b8c03080068027 0x1c44320801b0026 0x3433e805d0126 0x600084f50002)) (q (w 0x8bc0b1849f0361 0x3604d85ca800f 0x942009c09b02c9 0x1c3b9401b8222) (w 0x1c4406882b1031e 0x8d45b640078006 0x17620e8067001e 0x1da015c02b00ed))) (q (q (w 0x1e740224077809e 0xa14068829d049a 0x19c24681c70166 0x600085ef00ba) (w 0x41ac87a308c5 0x602e840f0096 0x41d2802900ed 0xaa000c05d00ce)) (q (w 0x103c0338001017e 0x1c076400180ba 0x190433e82d9027e 0x1ec06e80d903f2) (w 0x604987110002 0x3a003c0f5001d 0x2d34007402b8432 0x19e0c580c680bb)))) (q (q (q (w 0x7a203bc0c90521 0x1dc3e9407b89de 0x1ee27b807a80ef 0xccc25480f10981) (w 0x61c1064093864a 0x5e427a806d0126 0x13dc063807b038a 0x79a03dc16f02d6)) (q (w 0x1ee27b807b09de 0x5e40d384c10951 0x5bc27784f703ce 0x1ec0b583250666) (w 0x24c15f82328127 0x1a240b5832902de 0x107c06f407b80f6 0x64403b40938176))) (q (q (w 0x12c2c1409b8a8e 0xcd427984f91376 0x5bc19481230592 0x26c06340a582d6) (w 0x48c3448243014a 0x5ac194816f02b2 0x21204dc07b0bc6 0x1ec2f1809b0a86)) (q (w 0x14fc08387308137 0x13e4279868d001e 0x178c0b583290666 0x82203dc09b00f6) (w 0xc348822500da 0x2962f7824f00db 0x6e4036803f0d11 0x7a427885ef014a))))) (q (q (q (q (w 0x71404d807b018e 0x13cc1c6406d82d6 0x252400a806c80f7 0xa0c5b9406d87da) (w 0xcd408280ba8137 0x12c092812a814b 0x2d403f888c8157 0x1fa058c6710836)) (q (w 0x2c60588465122a 0x1192059c41b1229 0x194c04b80bf84e6 0x2cc09a80b1026e) (w 0x50a057c0af02a2 0x218a057c0af04ba 0x107c232804b00b6 0x4d4057813900b7))) (q (q (w 0x2c65c1800e815f 0xd202bc41f00ad 0x15c059c8550122 0x119202bc00b015e) (w 0xd40a3841f0256 0xdc400580af026a 0x24442a403580ae 0x2c0578035006e)) (q (w 0x2c05780b2806b 0x35c20f80f6806f 0xd601a8135006e 0x119201bc7e1001d) (w 0x24202bc0ad0156 0x35406940ab8022 0x5c0a08690815b 0x4f405940178bb6)))) (q (q (q (w 0x32629e800e818b 0x4d420c817708d1 0xbaa069c41f0176 0x2ec06985db03b2) (w 0x2ee20f8035015e 0x2ec0a380ad002d 0x2bc0628035015e 0x4407080b2802f)) (q (w 0x5a01ac0af002e 0x76057801d0156 0x15e20f805708d1 0xd4037801d028e) (w 0x2bc09a80170022 0x5e27380fc8023 0x3a00ec1d7018d 0x47437f403584da))) (q (q (w 0x2b608e873e8157 0x6da032c4ef00c9 0xb7416d896d06be 0xefc44a80250102) (w 0x2be357861f045a 0x2bc04882630cc5 0x32424687310ee6 0x2ae05580ad003e)) (q (w 0x7c05580c90e99 0x1960a980648157 0x2ae00884f50155 0x2ae05580f50109) (w 0x1504056c08302ad 0x1dac0078773091a 0x1bec555874909de 0x1b3205dc0ab0e76)))))))) (q (q (q (q (q (q (q (w 0x2041a180e301b2 0x13dc0638225102e 0x13bc37c837d0176 0x18fc110865c818b) (w 0x8e415882df076e 0x8944e78b130ede 0x123427b80c70106 0xa1405584ef0176)) (q (w 0x2c1406340c5818a 0x98403284f70c22 0x1ce41a9871905b2 0x13bc05d80c50dde) (w 0x19627787e1001e 0x1bc43a384f700cd 0x13bc05d80650e66 0x1fa4021866280cb))) (q (q (w 0x2bc39881fd0122 0x7f43be40438f7e 0x182432682df01da 0x10c2a086d500a6) (w 0x1efc5b0837d11d6 0x19400786bf1692 0x123405d84ef0fc2 0x19625989ce8087)) (q (w 0x1c3a021c4f50085 0xa1405c808309de 0x6643748707091a 0x13d402180ab0e0a) (w 0x7c01580438022 0x9c0fa80ee80cf 0xaa4157830510b6 0x189431e8083895a)))) (q (q (q (w 0x2ae15886410c72 0x2be0b084e10199 0x1f92058c0430161 0x16436740b981d2) (w 0x204041837280b3 0x1bec27980c7044a 0x1bdc37f868b0de6 0x10c05887970fc2)) (q (w 0x2ee0d080c68163 0x187c04889731625 0x1cc400782250366 0x31639f87730ed2) (w 0x31406384f30151 0x3163a684f10153 0x187c16f81530cc5 0x77458283730062))) (q (q (w 0x31c11280c50ede 0x1d3439880a909f2 0x19c02182970ee6 0xedc11040a98162) (w 0x273c11c89730156 0x1f9447e82251626 0x196a055c4c3001e 0x48c121852b0122)) (q (w 0x185c391810d07ae 0x2cbc3a2837d11d6 0x17f429f88fd1086 0x2a402180ab001e) (w 0x25ca055c0670162 0xc430b837302a6 0x13c459781dd160a 0x1c8c27c80c7044a))))) (q (q (q (q (w 0x10c007853f11fa 0x2ac05880a900ce 0x1f8405c8aaa8063 0x2aaa054c2811736) (w 0x2741f782db0452 0x204075809911e2 0x1d0434d81bd0b1a 0x2a45b881bb0ae6)) (q (w 0x2c401880431486 0xc602181ab00ce 0xc2021c1fd0c59 0x1a406740318022) (w 0x5c05b81c680cf 0x66c202829a802f 0x12c0e381950466 0x5e02580168133))) (q (q (w 0x26606381d30131 0x9da04ec4210ac9 0xc15140a98a8a 0x2c627780548157) (w 0x23ac30f815d017d 0x2db45a4837d0e62 0x2c435f85410f7e 0x2ac27780030096)) (q (w 0x1b3c05686e08163 0x13bc05886d90dae 0x2ae24680030156 0xd0c08c40a98152) (w 0xd344648a8513ce 0x1b54090808b012e 0x2ac00180a90566 0x102c05e80de8117)))) (q (q (q (w 0x1cc05540a9881e 0xd1c0e1408b8116 0x12c001809504fa 0x83415e82908157) (w 0x22e27a808a815b 0x2c60458003053d 0x8cc0b180bd04d5 0x1fe403c80ac816f)) (q (w 0x15cc2c68b711736 0xc0458058815b 0x1bb40b9806080b3 0x12a05cc0030d9e) (w 0x2e420f846504ca 0xc3678061054a 0x5cc407862c80c3 0x1bb427980c70322))) (q (q (w 0x1bfc00186cf0346 0x16403086f700d2 0x10c4bf40618116 0x31c0c88a9912de) (w 0x1bfc03086ef09e6 0x68c367805900d2 0x22c00186ed0dee 0x1e6c15a81c68087)) (q (w 0xc058800f00b3 0xa9402d40618116 0x29e0018b71014e 0xc27980ad018d) (w 0x15cc2b680a70116 0x10e021806109e2 0xda030c2b5001d 0x2cdc02c40378086)))))) (q (q (q (q (q (w 0xde0458003006e 0x10e36c8b3f0dad 0x1f1a02cc26d007d 0xdc00781ef0156) (w 0x1f1a045c037169a 0xdc00181ef03da 0x29c01b82ba814f 0x1f1c02e80a7857e)) (q (w 0x13d4045405d806e 0xc01980b70bfa 0xce15f805d014e 0x13ea02ec1df018d) (w 0x854063408b840a 0x2ae4a480c6814f 0x8a056c20510d1 0x1b40634023840a))) (q (q (w 0x2c6102889c80db 0x31a05cc20503e1 0x8f406340198032 0x2fe1028202817b) (w 0x31a062cb11018d 0x8c4063407b80f6 0xc0198668818f 0xc401e4033806e)) (q (w 0xcc0188b290066 0x23201bc1ef04ee 0x13bc01b403d82a6 0x23604b8462806f) (w 0xfa064c4df0195 0x2da01fc03714f2 0xdc1428163148a 0xc419740b7807e)))) (q (q (q (w 0xdc3f040cb8066 0x12740d840cb8196 0x32c05b85fd007e 0x1cc3eb4037806e) (w 0x4bc051808c807f 0x2362a580a5083a 0xdc3cd8b710e11 0x2c9428c40a38066)) (q (w 0xcc018867d0cda 0x28e27a80a30502 0x1a401980cf0e19 0x9dc05140b78146) (w 0x1bdc2a185188197 0x33605180690df6 0xdcc16d82dd00c9 0x8940e7869f0e9e))) (q (q (w 0x32c5c78b5b0a86 0x33407d84f1006e 0x1cc05182c7016e 0x1932032c0110146) (w 0x272035c05300d6 0x19404c409d896e 0x216401340998bfa 0x1bbc1308372804f)) (q (w 0x212051c0650066 0x19e03380858432 0x3403180c3023d 0x12fc28780af06b6) (w 0x159416185a50956 0xa9c15681710b46 0x196c16280ed0396 0x23c04887ef0fce))))) (q (q (q (q (w 0x1c34085841d00d2 0x1d3c34f86f70066 0x2322006c06504ee 0xf841298367025a) (w 0x224c11d840f07ae 0x1d1437b841d00ca 0x34475861680c7 0x1043f2876306fa)) (q (w 0x36c06c85e300de 0x19e439b874500c6 0x31c01980bb00ce 0x2140328069053e) (w 0x360428069022a 0x182411b804b0339 0xc432682df004a 0x1b5433486e300a6))) (q (q (w 0xdc01986d10d9e 0x692012c00d00ca 0x106338888f00fe 0xcc0188b250575) (w 0x343f2809880c7 0x2c92006c063004a 0x180a012c0330062 0x273c11381eb0082)) (q (w 0x19b4339867d095a 0xcc01886810cf2 0x3613b800d00ca 0x464166836b04a5) (w 0x18e20e89050aca 0x34012807300ca 0x9600f8518801b 0x21a033c1570019)))) (q (q (q (w 0x2440f5864705be 0x26843cf40418082 0x19b41128a550082 0x34032867d0cd6) (w 0x10603380330062 0xcc368806b0d9d 0xeb43834069806e 0x194408084ef0e1e)) (q (w 0x1ba433687051352 0xf420e80650066 0x25c064858280d7 0xd4c16c82e700ff) (w 0x1a2c3278081054e 0x2c8a043c225091a 0xb7c3568097037e 0x4840438b1305b2))) (q (q (w 0x1b0403788d90a96 0x1ac01e8033083a 0x9241d6408780d2 0x19ac5ac86f10df2) (w 0x1e41d6408f80ca 0xb7c323865d0cae 0x28c047811b1626 0xf40358225010e)) (q (w 0x10420e8067001a 0xd5407f8464807b 0xd34013406b883a 0x2a7c035815f04d2) (w 0xcc20e86c1007a 0x1a4020800d00ca 0x1040e3802780ce 0x19b44d481e4807b))))))) (q (q (q (q (q (q (w 0x19401b80330dd2 0x2c4c04b809e806f 0x13bc01b803d085a 0x3424680270082) (w 0x1074020402780ce 0xeb4277876a806f 0x19c0d7873b0182 0x9c33e874900ca)) (q (w 0x19c2006c037001a 0x123c00680330062 0xd2006c011001a 0x32013cb370fca) (w 0xbcc006403184b2 0xd60ed800c8067 0x3201bc1e30019 0xb44006403d859e))) (q (q (w 0x196068800c8083 0x3200ec01d0019 0xbc4006405d80ba 0x1a6164800c80cf) (w 0x32035c0f90019 0x4cc0064087905e 0x24640a800c811f 0x3204bc9190019)) (q (w 0x62400640998302 0x28e0c7800c813f 0x32057ca5d0019 0x22400640b7846a) (w 0x2ee123800c8113 0x32060c24d0019 0x85c00640c384a2 0x2c6058800c818f)))) (q (q (q (w 0x32027c04f0019 0xe400640c981e2 0x32e107800c8073 0x32016c02d0019) (w 0x6400640b98172 0x2f605e800c8033 0x3205fc0bf0019 0x42400640c5818a)) (q (w 0x33e072800c819b 0x32068c2070019 0x59c006401b8036 0x116022800c81a7) (w 0x322000c0010019 0x1f94028400d80be 0x207433640d5852e 0xbc01540d78cd2))) (q (q (w 0x33c06240d98fca 0x5dc05040c5803a 0x1a603481ac8143 0x182067c0d70d01) (w 0x9c3f281c700a2 0x1a4032402781aa 0x17c03640318062 0x9c01880af0352)) (q (w 0xc602e801d0fca 0x6202fc0d9004d 0x9c01880c30012 0x96c0d440198fca) (w 0x9c006801d018a 0x3403180c2801b 0x3607d80270032 0x17401380a700d9))))) (q (q (q (q (w 0x5a200cc00d007a 0x6c12080bd0156 0x342fe805f00ca 0x363f280270032) (w 0x3400cc0fb00c5 0x343f285fd02c6 0x6c00c80648037 0x360ab8027001a)) (q (w 0x665478a990e7d 0x5fc05f827f16a1 0xb6413c807e8037 0x82404083730392) (w 0x14f4343848d044a 0x3c122800d013a 0x7613686e10dc6 0x4ac36c889f0c99))) (q (q (w 0x31c0fd80910882 0x19c00d88d912ae 0x91404e801d0da2 0x9b400686d7001e) (w 0x84c27a86e10566 0x27fa00dc0590cd2 0xacc109801b0052 0x84c277800d00b2)) (q (w 0x178c2a1803a8037 0xe2c0e0401d8252 0x34401a808709d2 0x63200ec089003a) (w 0x3c020821d05b2 0x1401b823b0072 0x340448003003a 0x6c277801f022a)))) (q (q (q (w 0x3b2002c4ef010a 0x19b200ec2a905ca 0x19f400d8003004a 0x1427786790a86) (w 0x260048772800b 0xb640198b131369 0xc01680990162 0x14006809b004b)) (q (w 0x14006808b0036 0x6c0018006804f 0x1e002826d004e 0x940bd83750359) (w 0x6c0038225005a 0x1e0138005001a 0xb402288d5164d 0x1c08a80090136))) (q (q (w 0x16002826d0036 0x234002400789ea 0xa04003802a8013 0x44004801b000a) (w 0x1c32003c017000b 0x2633686d102ea 0x5e2318afd0151 0x4403789cf0011)) (q (w 0x1c3f484ef0f36 0x260028001001a 0x28200dc9cf0019 0x16dc0618049009a) (w 0x61c069802304aa 0x3405180b7015a 0x194023807d009e 0x8e002800909de)))))) (q (q (q (q (q (w 0x28a012c0b30035 0x89401281eb0866 0x3402780010046 0x1e0038009000a) (w 0xea004c01b0cf9 0x14382803f00a2 0x1c02a401b800e 0x3414480008047)) (q (w 0x744a24025800a 0x107400986e70496 0x2a541d6896306ba 0x19341be81030756) (w 0x1b6c37080530db2 0x3403c80250d0e 0x4c03987be8027 0x1c002801b0046))) (q (q (w 0xa8400440138166 0x19b405986690c46 0x10142af40098026 0x2542fe80cd0196) (w 0x194023808f0042 0x61c0514013800a 0x1400682250416 0x26d40cf80a28037)) (q (w 0x4c05c89130066 0x1c24002800d005a 0x4e0038009005e 0x13c00680790035) (w 0xdd4060401b800a 0x1f404580bb0bb6 0x14000801b044a 0x24009800d0022)))) (q (q (q (w 0x262788007800e 0x1c32009c4f5000d 0xe9402786d1050e 0x1ca00dc005000e) (w 0x2cac00d401d800a 0x1fa44e780090e1e 0x340008013003a 0x1400383a5009e)) (q (w 0x288c00b40078166 0x139c26c80b5012e 0xc12e804b0122 0x26002800709de) (w 0x4e002804b0385 0xf0c03a80430cd1 0x4c000831502ba 0x1c001805100ce))) (q (q (w 0x13d4004c009000a 0xe840be81c68027 0x19c0e181930466 0x1400384f10bfa) (w 0x242788050802f 0x6c00182968037 0x4c0038009002e 0x89457380188007)) (q (w 0x1944738002800f 0x1c454f820a8013 0xc00681fd0c1a 0x34368870d0322) (w 0x1c000401389de 0x7400284ef001a 0x20c37140018026 0x7f4133860903ee))))) (q (q (q (q (w 0x1a1c36d86e70dbe 0x130c001800d0002 0x13c4009801d09de 0x88c00e80ce8003) (w 0xc0fe80078c06 0x600680010cda 0x32416c8373047d 0x82c0e28187013e)) (q (w 0x13c4cf83a510c2 0x13bc0068a9f000a 0x44000800303fa 0x400e82568003) (w 0xa2427a87be8027 0x4c0a2891f16da 0x4e000800d003a 0x15a00bc00100a1))) (q (q (w 0x1c1200cc003029e 0x107c0148103075a 0x1834328870700e2 0x7f4000800d0e1e) (w 0x1162000c0190006 0x20420f854f0052 0x18243738223001e 0x3400e80010026)) (q (w 0x600181fd002e 0x5c000801d04e9 0x4003866c8003 0x44001800d03fa) (w 0x16a000c0050012 0x4001800502b6 0x2001c32b0003 0xca400040058016)))) (q (q (q (w 0x261928000800f 0x2005c0150001 0x24c208400d822e 0x1c00080050016) (w 0x292002c2850012 0x1ac000800f0a7a 0x400680050daa 0x1b52002c0070006)) (q (w 0x1c2a1854700d6 0x1da004c0010006 0x1b5409181910486 0x1c8c004801f00d6) (w 0x1c0018001000a 0x143918009001e 0x1ec00740038002 0x1439180090006))) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h55 h79 h92 h95 h107 h109 h112 h120 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1120 82),(R u98 Z2163 98),Z3896⟩,⟨Z342,(R u82 Z1331 82),(R u34 (R u18 Z2560 18) 34),(R Z3979 u79 79)⟩,⟨Z621,Z1547,Z2879,Z4065⟩,⟨(R u82 Z912 82),Z1872,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1188,(R u107 Z2257 107),Z3918⟩,⟨Z402,Z1400,(R u119 Z2626 119),Z4006⟩,⟨(R Z693 u142 142),(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),Z4091⟩,⟨Z960,(R u98 Z1948 98),Z3325,Z960⟩⟩,⟨⟨Z194,(R Z1233 u120 120),Z2329,(R Z3936 u120 120)⟩,⟨Z471,(R (R Z1469 u31 31) u157 157),(R Z2699 u120 120),Z4026⟩,⟨Z785,(R u98 (R Z1745 u66 66) 98),(R u63 Z3025 63),(R Z4125 u109 109)⟩,⟨(R u82 Z1009 82),Z2027,Z3582,(R u82 Z1009 82)⟩⟩,⟨⟨Z262,Z1268,(R u112 Z2479 112),Z3958⟩,⟨Z565,Z1506,Z2756,Z4045⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4150⟩,⟨Z1064,(R u107 Z2094 107),Z3794,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u107 Z2211 107),Z3901⟩,⟨(R Z350 u79 79),Z1350,(R u98 (R u82 Z2586 82) 98),Z3984⟩,⟨Z630,(R (R Z1629 u31 31) u160 160),(R (R Z2883 u55 55) u184 184),Z4071⟩,⟨Z922,Z1894,(R u63 Z3233 63),Z922⟩⟩,⟨⟨(R u65 Z128 65),Z1197,(R u112 Z2262 112),Z3922⟩,⟨(R u1 Z426 1),Z1407,(R Z2644 u123 123),(R Z4010 u120 120)⟩,⟨Z704,(R u98 (R u65 Z1694 65) 98),(R Z2990 u62 62),(R Z4095 u120 120)⟩,⟨Z966,(R (R Z1979 u55 55) u167 167),Z3489,Z966⟩⟩,⟨⟨(R u65 Z225 65),Z1241,(R u112 Z2368 112),Z3942⟩,⟨Z512,Z1478,Z2710,(R Z4030 u120 120)⟩,⟨Z794,(R Z1770 u43 43),(R Z3042 u43 43),(R (R Z4129 u109 109) u120 120)⟩,⟨Z1027,Z2041,Z3639,Z1027⟩⟩,⟨⟨(R Z299 u66 66),Z1280,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z3964 u79 79)⟩,⟨(R Z588 u140 140),(R Z1522 u62 62),(R u126 Z2788 126),Z4050⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R u63 Z3135 63),Z4156⟩,⟨Z1075,(R u34 Z2122 34),Z3813,Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u119 Z1159 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3906⟩,⟨Z366,(R (R Z1367 u31 31) u155 155),Z2604,Z3988⟩,⟨Z652,(R (R Z1653 u92 92) u95 95),Z2930,(R Z4075 u120 120)⟩,⟨Z935,(R u34 Z1906 34),(R u63 Z3242 63),Z935⟩⟩,⟨⟨Z146,Z1213,(R u112 Z2268 112),Z3926⟩,⟨(R u65 Z440 65),Z1413,Z2670,Z4014⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),Z2995,Z4100⟩,⟨(R u18 Z972 18),(R u119 Z1987 119),Z3496,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1251,(R u126 Z2374 126),Z3946⟩,⟨Z524,(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u181 181),Z4035⟩,⟨Z817,(R u107 Z1781 107),Z3088,Z4142⟩,⟨Z1039,(R u112 Z2052 112),Z3697,Z1039⟩⟩,⟨⟨Z308,Z1286,Z2511,(R Z3968 u79 79)⟩,⟨Z613,(R u126 Z1530 126),(R u127 (R u119 Z2846 119) 127),(R Z4055 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),(R u63 Z3139 63),(R Z4162 u120 120)⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3842,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1182,(R u107 Z2253 107),Z3913⟩,⟨(R Z378 u136 136),(R (R Z1391 u92 92) u123 123),(R (R Z2619 u55 55) u179 179),Z3994⟩,⟨Z671,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2946,Z4080⟩,⟨Z941,(R u98 Z1937 98),(R u63 Z3273 63),Z941⟩⟩,⟨⟨Z184,Z1225,(R Z2299 u173 173),Z3932⟩,⟨(R u65 Z449 65),Z1447,Z2682,Z4020⟩,⟨Z779,(R u98 Z1736 98),(R u126 Z3004 126),Z4109⟩,⟨(R u82 Z997 82),Z2015,Z3519,(R u82 Z997 82)⟩⟩,⟨⟨Z244,Z1262,(R u63 Z2402 63),Z3954⟩,⟨(R u107 Z548 107),Z1500,(R u119 Z2730 119),(R Z4040 u109 109)⟩,⟨(R u112 Z821 112),Z1795,(R Z3094 u188 188),(R Z4146 u120 120)⟩,⟨Z1057,Z2070,Z3769,Z1057⟩⟩,⟨⟨Z320,(R u18 Z1299 18),Z2537,(R Z3975 u79 79)⟩,⟨(R Z617 u92 92),(R u126 Z1539 126),(R u127 (R u119 Z2852 119) 127),Z4060⟩,⟨(R u82 Z906 82),Z1852,(R u126 Z3222 126),(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3857,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1126,(R u107 Z2198 107),(R Z3897 u79 79)⟩,⟨Z345,(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z3981⟩,⟨Z622,Z1606,(R (R Z2880 u55 55) u184 184),Z4066⟩,⟨(R u82 Z914 82),Z1881,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1190,(R u107 Z2258 107),(R Z3919 u79 79)⟩,⟨Z404,Z1401,(R u119 Z2627 119),Z4007⟩,⟨(R Z694 u142 142),(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),Z4092⟩,⟨Z961,Z1955,Z3328,Z961⟩⟩,⟨⟨(R u1 Z213 1),Z1235,Z2336,Z3937⟩,⟨Z472,(R (R Z1470 u31 31) u157 157),Z2700,Z4027⟩,⟨Z788,Z1746,(R u63 Z3029 63),(R Z4126 u109 109)⟩,⟨(R Z1021 u92 92),Z2030,Z3602,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z270 u2 2),Z1273,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3959⟩,⟨Z568,Z1508,(R Z2778 u62 62),(R Z4046 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4153⟩,⟨Z1069,Z2100,Z3795,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3902⟩,⟨(R Z351 u79 79),(R (R Z1363 u31 31) u155 155),(R u98 (R u82 Z2587 82) 98),Z3985⟩,⟨Z632,(R (R Z1630 u31 31) u160 160),(R (R Z2884 u55 55) u184 184),Z4072⟩,⟨Z924,(R Z1900 u109 109),(R u63 Z3235 63),Z924⟩⟩,⟨⟨(R u65 Z129 65),Z1200,Z2265,Z3923⟩,⟨(R Z429 u137 137),Z1410,Z2647,Z4011⟩,⟨Z706,(R u98 (R u65 Z1695 65) 98),(R Z2991 u62 62),(R Z4096 u120 120)⟩,⟨Z969,(R (R Z1982 u55 55) u167 167),Z3491,Z969⟩⟩,⟨⟨(R u65 Z227 65),Z1242,(R u126 (R u112 Z2369 112) 126),Z3943⟩,⟨Z513,Z1479,Z2719,Z4031⟩,⟨Z814,(R u107 Z1777 107),Z3071,(R Z4130 u109 109)⟩,⟨Z1032,(R u112 Z2042 112),Z3641,Z1032⟩⟩,⟨⟨Z300,Z1282,(R (R u112 Z2487 112) u128 128),(R Z3965 u79 79)⟩,⟨(R Z590 u140 140),(R Z1525 u62 62),(R u126 Z2799 126),Z4051⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),(R u63 Z3136 63),(R Z4158 u120 120)⟩,⟨Z1076,(R u34 Z2125 34),Z3814,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u119 Z1162 119),Z2223,(R Z3908 u109 109)⟩,⟨Z372,Z1381,Z2614,Z3989⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2933 u185 185),Z4076⟩,⟨Z936,(R u34 Z1917 34),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),Z936⟩⟩,⟨⟨Z158,Z1214,Z2269,Z3927⟩,⟨(R u65 Z443 65),Z1414,Z2671,Z4017⟩,⟨Z723,(R u98 Z1730 98),(R u126 Z2997 126),(R Z4104 u109 109)⟩,⟨(R u18 Z981 18),(R u119 Z1990 119),Z3498,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1254,(R u126 Z2375 126),Z3948⟩,⟨Z529,(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u181 181),Z4036⟩,⟨(R u112 Z818 112),(R u107 Z1789 107),Z3089,Z4143⟩,⟨Z1043,(R u112 Z2055 112),Z3703,Z1043⟩⟩,⟨⟨Z309,(R u18 Z1290 18),Z2512,(R Z3969 u79 79)⟩,⟨(R Z614 u92 92),(R u126 Z1533 126),(R u127 (R u119 Z2847 119) 127),Z4057⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R u63 Z3140 63),(R Z4163 u120 120)⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),Z3847,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1184,(R u112 (R u107 Z2254 107) 112),(R Z3914 u120 120)⟩,⟨Z384,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2620 u55 55) u179 179),(R Z3997 u109 109)⟩,⟨Z688,Z1659,Z2947,(R Z4083 u109 109)⟩,⟨Z948,(R u98 Z1942 98),Z3317,Z948⟩⟩,⟨⟨Z187,(R Z1230 u120 120),(R Z2300 u173 173),Z3933⟩,⟨(R u65 Z450 65),Z1456,Z2693,Z4021⟩,⟨Z780,(R u98 Z1737 98),Z3015,(R Z4110 u120 120)⟩,⟨(R u82 Z999 82),Z2017,Z3521,(R u82 Z999 82)⟩⟩,⟨⟨Z247,Z1264,(R u112 Z2472 112),Z3955⟩,⟨(R u107 Z554 107),Z1501,(R u119 Z2739 119),Z4042⟩,⟨(R u112 Z822 112),Z1799,(R Z3096 u188 188),Z4147⟩,⟨Z1058,Z2083,Z3771,Z1058⟩⟩,⟨⟨Z330,(R u82 Z1319 82),Z2538,(R Z3976 u79 79)⟩,⟨Z618,(R u126 Z1541 126),(R (R u119 Z2855 119) u120 120),(R Z4061 u120 120)⟩,⟨(R u82 Z907 82),Z1854,(R u126 Z3223 126),(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3866,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,(R u107 Z2200 107),Z3899⟩,⟨(R Z347 u79 79),Z1341,(R u98 (R u82 Z2577 82) 98),Z3982⟩,⟨Z625,Z1617,(R (R Z2881 u55 55) u184 184),Z4067⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,(R (R u126 Z3229 126) u128 128),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1191,(R u107 Z2259 107),Z3920⟩,⟨Z406,Z1404,Z2630,Z4008⟩,⟨(R Z695 u142 142),(R u98 (R u65 Z1689 65) 98),(R (R Z2964 u123 123) u125 125),Z4093⟩,⟨Z963,Z1958,Z3378,Z963⟩⟩,⟨⟨(R Z218 u133 133),Z1236,Z2338,Z3938⟩,⟨Z486,(R (R Z1471 u31 31) u157 157),Z2708,Z4028⟩,⟨Z789,Z1752,(R u63 Z3031 63),(R Z4127 u109 109)⟩,⟨Z1023,(R Z2032 u48 48),Z3632,Z1023⟩⟩,⟨⟨Z287,Z1274,(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z3962 u79 79)⟩,⟨Z573,Z1512,(R Z2779 u62 62),Z4047⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4154 u120 120)⟩,⟨Z1071,(R u107 Z2106 107),Z3800,Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3903⟩,⟨(R Z352 u79 79),(R (R Z1364 u31 31) u155 155),Z2594,Z3986⟩,⟨Z634,(R (R Z1631 u31 31) u160 160),Z2912,Z4073⟩,⟨Z926,(R Z1903 u109 109),(R u63 Z3237 63),Z926⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R u112 Z2266 112),Z3924⟩,⟨(R u65 Z434 65),Z1411,Z2652,Z4012⟩,⟨Z713,(R u34 Z1714 34),(R u126 Z2992 126),Z4098⟩,⟨Z970,(R (R Z1983 u55 55) u167 167),Z3493,Z970⟩⟩,⟨⟨(R u65 Z231 65),Z1247,(R u112 Z2370 112),Z3944⟩,⟨Z517,Z1481,(R (R Z2721 u55 55) u181 181),Z4032⟩,⟨Z815,Z1779,Z3079,(R Z4131 u109 109)⟩,⟨Z1037,Z2044,Z3644,Z1037⟩⟩,⟨⟨Z306,Z1283,Z2488,(R Z3966 u79 79)⟩,⟨(R Z591 u140 140),Z1527,(R Z2802 u120 120),Z4052⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R u63 Z3137 63),Z4159⟩,⟨(R u18 Z1081 18),(R u34 Z2126 34),Z3816,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u119 Z1168 119),Z2239,Z3911⟩,⟨(R Z374 u136 136),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2615 u55 55) u179 179),Z3991⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2934 u185 185),Z4077⟩,⟨Z937,(R u98 Z1932 98),(R u63 Z3269 63),Z937⟩⟩,⟨⟨Z159,Z1216,(R Z2297 u173 173),Z3928⟩,⟨(R u65 Z446 65),Z1418,Z2673,Z4018⟩,⟨Z777,(R u98 Z1731 98),(R u126 Z2998 126),Z4107⟩,⟨(R u18 Z983 18),(R Z2006 u111 111),Z3500,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1259,(R u63 Z2396 63),Z3949⟩,⟨(R u107 Z542 107),(R (R Z1497 u95 95) u125 125),(R u119 Z2727 119),Z4037⟩,⟨(R u112 Z819 112),(R u107 Z1790 107),(R Z3092 u188 188),Z4144⟩,⟨Z1048,(R Z2060 u120 120),Z3756,Z1048⟩⟩,⟨⟨Z310,(R u18 Z1293 18),Z2513,(R (R Z3971 u79 79) u109 109)⟩,⟨(R Z615 u92 92),(R u126 Z1535 126),(R u127 (R u119 Z2849 119) 127),Z4058⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),(R u126 Z3220 126),Z4165⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3849,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1185,(R u112 (R u107 Z2255 107) 112),Z3915⟩,⟨Z398,(R (R Z1393 u95 95) u123 123),(R u119 Z2621 119),(R Z3998 u109 109)⟩,⟨Z691,(R u34 (R u1 Z1663 1) 34),Z2948,(R Z4084 u109 109)⟩,⟨Z951,(R u98 Z1943 98),Z3318,Z951⟩⟩,⟨⟨(R Z189 u66 66),(R Z1231 u120 120),(R Z2301 u173 173),Z3934⟩,⟨(R u65 Z452 65),Z1465,(R Z2694 u120 120),Z4022⟩,⟨Z782,(R u98 Z1739 98),(R u63 Z3019 63),Z4111⟩,⟨(R u82 Z1000 82),Z2018,Z3553,(R u82 Z1000 82)⟩⟩,⟨⟨Z249,Z1265,(R u112 Z2474 112),Z3956⟩,⟨(R u107 Z558 107),Z1502,(R Z2751 u125 125),Z4043⟩,⟨(R u112 Z823 112),(R u34 Z1800 34),Z3111,Z4148⟩,⟨Z1059,(R Z2088 u43 43),Z3773,Z1059⟩⟩,⟨⟨Z332,(R u82 Z1322 82),(R u34 (R u18 Z2551 18) 34),(R (R Z3977 u79 79) u120 120)⟩,⟨Z619,(R u126 Z1542 126),Z2871,Z4062⟩,⟨(R u82 Z909 82),Z1866,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 Z909 82)⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3868,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u107 Z2205 107),Z3900⟩,⟨(R Z348 u79 79),Z1343,(R u98 (R u82 Z2583 82) 98),Z3983⟩,⟨Z628,(R (R Z1628 u31 31) u160 160),(R (R Z2882 u55 55) u184 184),(R Z4069 u109 109)⟩,⟨Z917,Z1888,(R u63 Z3232 63),Z917⟩⟩,⟨⟨(R u65 Z126 65),Z1192,(R u112 Z2261 112),Z3921⟩,⟨(R u1 Z414 1),Z1406,(R u119 Z2633 119),(R Z4009 u120 120)⟩,⟨Z701,(R u98 (R u65 Z1692 65) 98),Z2965,Z4094⟩,⟨Z964,Z1959,Z3488,Z964⟩⟩,⟨⟨(R u65 Z221 65),Z1239,(R u126 (R u112 Z2367 112) 126),(R Z3940 u79 79)⟩,⟨(R Z510 u66 66),(R (R Z1473 u31 31) u157 157),Z2709,Z4029⟩,⟨Z791,Z1765,(R u63 Z3036 63),(R Z4128 u109 109)⟩,⟨Z1025,(R u112 Z2039 112),Z3633,Z1025⟩⟩,⟨⟨(R Z298 u66 66),Z1277,(R (R u112 (R Z2485 u111 111) 112) u128 128),(R Z3963 u79 79)⟩,⟨(R Z587 u140 140),Z1514,(R u126 Z2787 126),Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R (R Z3123 u92 92) u128 128),Z4155⟩,⟨Z1072,(R Z2115 u109 109),Z3810,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1156,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3905⟩,⟨Z353,(R (R Z1366 u31 31) u155 155),Z2602,Z3987⟩,⟨Z650,Z1646,Z2927,Z4074⟩,⟨Z934,Z1905,(R u63 Z3239 63),Z934⟩⟩,⟨⟨Z141,Z1210,(R u112 Z2267 112),Z3925⟩,⟨(R u65 Z437 65),Z1412,Z2665,Z4013⟩,⟨Z716,(R u34 Z1720 34),Z2994,Z4099⟩,⟨(R u18 Z971 18),(R (R Z1984 u55 55) u167 167),Z3495,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1248,(R u126 (R u112 Z2371 112) 126),Z3945⟩,⟨Z518,Z1490,(R (R Z2722 u55 55) u181 181),Z4034⟩,⟨(R u112 Z816 112),(R u107 Z1780 107),Z3080,Z4141⟩,⟨Z1038,(R u112 Z2046 112),Z3690,Z1038⟩⟩,⟨⟨Z307,Z1285,Z2499,(R Z3967 u79 79)⟩,⟨(R Z612 u92 92),Z1528,(R u127 (R u119 Z2843 119) 127),Z4053⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R u63 Z3138 63),Z4160⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3823,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1176 u95 95),(R u112 (R u107 Z2250 107) 112),Z3912⟩,⟨(R Z377 u136 136),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2616 u55 55) u179 179),Z3992⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1656 u95 95) u128 128),(R Z2938 u185 185),Z4079⟩,⟨Z940,(R u98 Z1936 98),(R u63 Z3271 63),Z940⟩⟩,⟨⟨Z172,Z1222,(R Z2298 u173 173),(R Z3930 u109 109)⟩,⟨(R u65 Z447 65),Z1420,Z2681,Z4019⟩,⟨Z778,(R u98 Z1735 98),(R u126 Z3003 126),Z4108⟩,⟨(R u18 Z985 18),Z2011,Z3517,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1260,(R u63 Z2398 63),(R Z3951 u109 109)⟩,⟨(R u107 Z547 107),(R (R Z1499 u95 95) u125 125),(R u119 Z2729 119),Z4038⟩,⟨Z820,(R u107 Z1792 107),(R Z3093 u188 188),(R Z4145 u120 120)⟩,⟨Z1051,Z2064,Z3765,Z1051⟩⟩,⟨⟨Z318,(R u18 Z1297 18),Z2525,(R Z3974 u79 79)⟩,⟨(R Z616 u92 92),(R u126 Z1536 126),(R u127 (R u119 Z2850 119) 127),Z4059⟩,⟨(R u82 Z903 82),Z1850,(R u126 Z3221 126),(R u82 Z903 82)⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3854,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1187,(R u112 (R u107 Z2256 107) 112),Z3916⟩,⟨Z401,Z1397,Z2624,Z4005⟩,⟨(R Z692 u142 142),(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),Z4090⟩,⟨Z952,(R u98 Z1944 98),Z3324,Z952⟩⟩,⟨⟨(R Z190 u66 66),(R Z1232 u120 120),(R Z2302 u173 173),Z3935⟩,⟨Z460,(R (R Z1468 u31 31) u157 157),(R Z2696 u120 120),(R Z4024 u109 109)⟩,⟨Z783,(R u98 Z1740 98),(R u63 Z3023 63),Z4112⟩,⟨(R u82 Z1008 82),Z2021,Z3559,(R u82 Z1008 82)⟩⟩,⟨⟨Z261,Z1267,(R u112 Z2476 112),(R Z3957 u120 120)⟩,⟨(R Z559 u79 79),Z1503,Z2753,Z4044⟩,⟨(R Z824 u79 79),(R u34 Z1802 34),(R (R Z3118 u123 123) u128 128),Z4149⟩,⟨Z1063,(R u107 Z2093 107),Z3774,Z1063⟩⟩,⟨⟨Z333,(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),(R Z3978 u79 79)⟩,⟨Z620,(R u126 Z1546 126),Z2876,Z4063⟩,⟨(R u82 Z910 82),Z1867,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3895,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

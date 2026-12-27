import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2572718 : Store4 := (node (node (node (node (node (lf 90119) (lf 11289668611578937106450) (lf 1558296054712647754) (lf 3522871)) (node (lf 14161436819) (lf 136901614297257) (lf 66528037642343) (lf 3178861)) (node (lf 121506840682645) (lf 1035941177416278150) (lf 13577380161131920359472) (lf 133051376877596)) (node (lf 1400875) (lf 5436465225) (lf 3129472) (lf 1400875))) (node (node (lf 11208417415) (lf 3825639445) (lf 6241820701) (lf 3178821)) (node (lf 100615582834823) (lf 12550824107) (lf 1080992019110232232) (lf 3424633)) (node (lf 4362346521) (lf 1663051) (lf 133605831098546) (lf 119859250413626)) (node (lf 1053944579064430763) (lf 133605361361107) (lf 3293443) (lf 1053944579064430763))) (node (node (lf 10403045515) (lf 1396146674501828646) (lf 1135028616360984732) (lf 3162451)) (node (lf 1269787) (lf 12953428125) (lf 68726792478797) (lf 1425454)) (node (lf 56628003282983) (lf 1053962173398221003) (lf 139104664576181) (lf 126457662455886)) (node (lf 25841409253391) (lf 14832804051) (lf 3408159) (lf 25841409253391))) (node (node (lf 113261375774858) (lf 66524816023607) (lf 1892455) (lf 3473761)) (node (lf 120407060603027) (lf 1679561) (lf 1974447) (lf 113259898847256)) (node (lf 1384489) (lf 15906611405) (lf 136905574121688) (lf 138553901154406)) (node (lf 106114751783085) (lf 8120901717) (lf 3244331) (lf 106114751783085)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 121510733439179) (lf 3391803)) (node (lf 86321931657363) (lf 136901614280857) (lf 66528037642281) (lf 3375473)) (node (lf 14832345237) (lf 5973352521) (lf 64329148424243) (lf 136351119769646)) (node (lf 32438747488267) (lf 7583965257) (lf 8658067521) (lf 32438747488267))) (node (node (lf 110512261243017) (lf 1482931) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 12282159239) (lf 102816283967642) (lf 58830516477995) (lf 3375485)) (node (lf 2214830105) (lf 58829174300683) (lf 66528306159669) (lf 133053390143546)) (node (lf 3288703019) (lf 133605361344659) (lf 3482023) (lf 3288703019))) (node (node (lf 13624500363) (lf 101717107957911) (lf 1585337443753328720) (lf 3211609)) (node (lf 6107144219) (lf 864793395117523100) (lf 13429734148749316948012) (lf 1687630)) (node (lf 56628003266567) (lf 1679437) (lf 1135041812513849524) (lf 136353267253326)) (node (lf 1360112928808026126) (lf 16443449557) (lf 3522847) (lf 1360112928808026126))) (node (node (lf 1812127763) (lf 66524816023605) (lf 1612345848116068390) (lf 3162467)) (node (lf 120409073868947) (lf 1630279) (lf 1892559) (lf 131951596797976)) (node (lf 7046832169) (lf 44535523139599) (lf 136904768684216) (lf 138554169589866)) (node (lf 864788446912544936) (lf 8120901657) (lf 3522863) (lf 864788446912544936)))) (node (node (node (lf 2617368583) (lf 133602945163411) (lf 120410617757850) (lf 3350935)) (node (lf 1677910035) (lf 136901614182553) (lf 136905372803303) (lf 3391859)) (node (lf 157232310468630) (lf 14564270279) (lf 1666395090623021106) (lf 119858981978166)) (node (lf 10994520702001000833034) (lf 1728595) (lf 1056881) (lf 10994520702001000833034))) (node (node (lf 1006739467) (lf 16443187381) (lf 121510733389981) (lf 3342663)) (node (lf 101715094462613) (lf 16980123835) (lf 1630361895557480490) (lf 3383707)) (node (lf 10805805208) (lf 120410416455883) (lf 66528305913909) (lf 119859653066816)) (node (lf 1417387) (lf 6241820755) (lf 3162383) (lf 1417387))) (node (node (lf 3154239499) (lf 101167352037526) (lf 1585337443484827680) (lf 3490139)) (node (lf 3959644179) (lf 35737953509409) (lf 139104396091597) (lf 1966192)) (node (lf 10847144912192706764806) (lf 6241787981) (lf 66528305946681) (lf 131956025983066)) (node (lf 35737416622125) (lf 14564253847) (lf 3260709) (lf 35737416622125))) (node (node (lf 5570256915) (lf 94300641405253634983526424) (lf 15638257863) (lf 3457383)) (node (lf 981886983818403978) (lf 1468229558448218118) (lf 1974385) (lf 100066027552796)) (node (lf 11342766217) (lf 1504246261309030414) (lf 1711438235534524524) (lf 136355683172466)) (node (lf 63225610018867) (lf 16711885001) (lf 3277107) (lf 63225610018867)))) (node (node (node (lf 4765048839) (lf 1089973376486105234) (lf 8389369947) (lf 3473729)) (node (lf 3691175943) (lf 172627285393450) (lf 136905372803273) (lf 3309941)) (node (lf 1318945) (lf 15638077641) (lf 133605898215603) (lf 136351656640566)) (node (lf 129205167038635) (lf 1522266157712302098) (lf 3187075) (lf 129205167038635))) (node (node (lf 2885902347) (lf 31339772796967) (lf 1135028616763703500) (lf 3457359)) (node (lf 6789122479188201341064) (lf 16980074669) (lf 1941613) (lf 3506559)) (node (lf 1482925) (lf 129206375243915) (lf 139104933028083) (lf 133053792796736)) (node (lf 1433647) (lf 5973385237) (lf 3391773) (lf 1433647))) (node (node (lf 5301723143) (lf 31339772813337) (lf 194621209362531) (lf 3318163)) (node (lf 6107389979) (lf 11806492703664302850080) (lf 1135037413930401964) (lf 85772107743256)) (node (lf 100617059360903) (lf 14832738507) (lf 13872528070710125068344) (lf 128658296356966)) (node (lf 62126769446959) (lf 118761350283414) (lf 3211559) (lf 62126769446959))) (node (node (lf 12013723795) (lf 106115288719529) (lf 15504007335) (lf 3342697)) (node (lf 10805813403) (lf 13490512007) (lf 62129454063665) (lf 119857237147676)) (node (lf 15637815465) (lf 936862535504150670) (lf 16980549869) (lf 15637815465)) (node (lf 32439284424723) (lf 136903761928345) (lf 3424565) (lf 32439284424723))))) (node (node (node (node (lf 141838208024582) (lf 11289920815357093109778) (lf 1558296054712647706) (lf 3211577)) (node (lf 1220629) (lf 136901614297241) (lf 62129454243913) (lf 3244397)) (node (lf 10805813389) (lf 1646665) (lf 16175145169) (lf 136349911810076)) (node (lf 32438747504683) (lf 62127843434569) (lf 8658067577) (lf 32438747504683))) (node (node (lf 13355901063) (lf 7852204085) (lf 8389369933) (lf 3195205)) (node (lf 10268893319) (lf 12550824091) (lf 1925227) (lf 3449251)) (node (lf 270361) (lf 50033081294923) (lf 2007157) (lf 126456320278586)) (node (lf 1053937981860438154) (lf 16309248211) (lf 3326211) (lf 1053937981860438154))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 6241853521) (lf 3277139)) (node (lf 1946378259) (lf 16980123821) (lf 68726792478765) (lf 1490998)) (node (lf 56628540153895) (lf 1053955576194228362) (lf 139104933028053) (lf 128656685744206)) (node (lf 1360113478899417126) (lf 16443416787) (lf 3440927) (lf 1360113478899417126))) (node (node (lf 113261375774854) (lf 66524279136297) (lf 57731273482279) (lf 3490145)) (node (lf 102814874558603) (lf 1745097) (lf 1925351) (lf 119856968712216)) (node (lf 3825541159) (lf 14832738445) (lf 136905574121656) (lf 131957099724906)) (node (lf 106114751783081) (lf 5973385241) (lf 3309867) (lf 106114751783081)))) (node (node (node (lf 9799024774) (lf 133603213615283) (lf 120960977617098) (lf 3440955)) (node (lf 117108525703317) (lf 106115288604825) (lf 13282160193960348811304) (lf 3457393)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 1666395641519816786) (lf 102266795671606)) (node (lf 58827831894059) (lf 12396716465226540220488) (lf 8658034801) (lf 58827831894059))) (node (node (lf 109961364447366) (lf 12148170901) (lf 139103053766869) (lf 3342661)) (node (lf 819738705199775878) (lf 12953542837) (lf 1630362445917470794) (lf 3391869)) (node (lf 4362346525) (lf 58829979607051) (lf 68727329415221) (lf 136351925076026)) (node (lf 7315234859) (lf 1089990970819895442) (lf 3514795) (lf 7315234859))) (node (node (lf 7453250302387237781643) (lf 100617327796375) (lf 1585317652275527712) (lf 3359067)) (node (lf 32437539397651) (lf 1135009372759752860) (lf 13429788191944845393964) (lf 1785946)) (node (lf 56628540137479) (lf 5436448843) (lf 1135043461982617780) (lf 138552290541646)) (node (lf 11879702695) (lf 16443482325) (lf 3178789) (lf 11879702695))) (node (node (lf 3422740499) (lf 66524816023593) (lf 1612345298024710182) (lf 3309923)) (node (lf 120409073868939) (lf 56630151028807) (lf 1892527) (lf 133051108442136)) (node (lf 7046897705) (lf 43435743043599) (lf 2072701) (lf 133057014022256)) (node (lf 1080961229026328744) (lf 12691900403601361141784) (lf 3178801) (lf 1080961229026328744)))) (node (node (node (lf 4764852231) (lf 133603213598867) (lf 1810525) (lf 3375425)) (node (lf 1677910023) (lf 7084382990303170461848) (lf 136904835915977) (lf 3424627)) (node (lf 157232310468622) (lf 15638012103) (lf 134706483716307) (lf 126456051843126)) (node (lf 10994736874783114616842) (lf 63228026200147) (lf 8657969217) (lf 10994736874783114616842))) (node (node (lf 1812062219) (lf 1482901) (lf 139103053766813) (lf 3162443)) (node (lf 119307280507029) (lf 12550840477) (lf 15772442827) (lf 3408255)) (node (lf 160532187676712) (lf 113813212455051) (lf 13724918087124272185396) (lf 126456722931776)) (node (lf 1450157) (lf 7852433491) (lf 3244303) (lf 1450157))) (node (node (lf 5301723147) (lf 100617260679318) (lf 1859683) (lf 3539291)) (node (lf 6107127827) (lf 1441222253865271344) (lf 139104396091565) (lf 1982578)) (node (lf 100617059377319) (lf 7315529805) (lf 66527500640313) (lf 133055537627226)) (node (lf 62125695688749) (lf 14161600663) (lf 3309861) (lf 62125695688749))) (node (node (lf 5570453523) (lf 106115288719541) (lf 15638257831) (lf 3539303)) (node (lf 1286173) (lf 13893181639) (lf 62129722695761) (lf 102265050841116)) (node (lf 15637749927) (lf 1504245711217672206) (lf 1711438235534524508) (lf 138554706460786)) (node (lf 32439150206995) (lf 14564270233) (lf 3309875) (lf 32439150206995)))) (node (node (node (lf 13355786375) (lf 1482805) (lf 6241869853) (lf 3506497)) (node (lf 10256632912558071889926) (lf 172627285393434) (lf 136905372803241) (lf 3342709)) (node (lf 2214830105) (lf 15638143177) (lf 134156727894226) (lf 138550679928886)) (node (lf 102816082649227) (lf 1522279351851835410) (lf 3195139) (lf 102816082649227))) (node (node (lf 5033385995) (lf 31339772796951) (lf 995415378645057692) (lf 3490127)) (node (lf 7969822186296669536392) (lf 16980074653) (lf 68727060930667) (lf 3539327)) (node (lf 12081004712) (lf 129207314800843) (lf 136905641320661) (lf 136352327729216)) (node (lf 26941189349415) (lf 7852499029) (lf 3490077) (lf 26941189349415))) (node (node (lf 43433863536647) (lf 66524279136309) (lf 194621209395299) (lf 3375457)) (node (lf 50031738707987) (lf 106115221553312) (lf 1974507) (lf 100065759117336)) (node (lf 127005875364007) (lf 15906480331) (lf 13872528070709319761976) (lf 131956831289446)) (node (lf 62126769446957) (lf 14497136790) (lf 3309863) (lf 62126769446957))) (node (node (lf 14161207443) (lf 106115288719513) (lf 15503777959) (lf 3359083)) (node (lf 121506840682651) (lf 15503843527) (lf 13577380161132188991568) (lf 126454307012636)) (node (lf 15637881001) (lf 1712209) (lf 16980549853) (lf 15637881001)) (node (lf 63225878470707) (lf 1117012018828214424) (lf 3359031) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 102816619602099) (lf 1558296054712582170) (lf 3277113)) (node (lf 46732801122323) (lf 106115288703129) (lf 66527500755017) (lf 3342701)) (node (lf 14832378013) (lf 5973286983) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 58827026571307) (lf 7583965263) (lf 8658067569) (lf 58827026571307))) (node (node (lf 13356032135) (lf 11363716797751741530132) (lf 6241755165) (lf 3227973)) (node (lf 12282175639) (lf 12550758555) (lf 59930565173323) (lf 3187075)) (node (lf 532513) (lf 58829979639883) (lf 68727597867123) (lf 128655343566906)) (node (lf 1053944578930204810) (lf 14698569875) (lf 3350935) (lf 1053944578930204810))) (node (node (lf 11476885643) (lf 1396146674501730326) (lf 6241853473) (lf 3293523)) (node (lf 1946378251) (lf 16980123805) (lf 68727060930637) (lf 1523770)) (node (lf 30239724199943) (lf 1053962173263995018) (lf 139104933028021) (lf 131955220676686)) (node (lf 1360113478899417102) (lf 14295916693) (lf 3473695) (lf 1360113478899417102))) (node (node (lf 1204243) (lf 66524279136281) (lf 1612345848116297798) (lf 3514795)) (node (lf 120407060603019) (lf 1745101) (lf 1925327) (lf 126454038577176)) (node (lf 7046766631) (lf 8707854109071898132620) (lf 136905573990584) (lf 133056611369066)) (node (lf 132504104607917) (lf 8120901705) (lf 3359023) (lf 132504104607917)))) (node (node (node (lf 1105927) (lf 102816619585683) (lf 120960977617050) (lf 3506491)) (node (lf 954862087519248530) (lf 136902151184553) (lf 13282196222757367775272) (lf 3482023)) (node (lf 2214813719) (lf 7047159881) (lf 1666395641519816754) (lf 105565330604086)) (node (lf 58827026554891) (lf 131955422773452) (lf 1056889) (lf 58827026554891))) (node (node (lf 109962438189190) (lf 16443154611) (lf 121510733455517) (lf 3162439)) (node (lf 1253401) (lf 12953542829) (lf 1630362445917470762) (lf 3416479)) (node (lf 4362346521) (lf 12175328513094859710474) (lf 68727597867093) (lf 138550948364346)) (node (lf 3288702989) (lf 1744981) (lf 3547567) (lf 3288702989))) (node (node (lf 112710479093899) (lf 101167352135846) (lf 1585337443753328672) (lf 3391835)) (node (lf 32437539397643) (lf 1135012671294636188) (lf 13429788193594314162220) (lf 1884262)) (node (lf 10846928735012546469894) (lf 6241755211) (lf 2039929) (lf 126458467762266)) (node (lf 792729753094504590) (lf 14832803989) (lf 3195173) (lf 792729753094504590))) (node (node (lf 5570224147) (lf 66524816023577) (lf 15638257891) (lf 3342691)) (node (lf 837755303000948874) (lf 56630151012359) (lf 1695919) (lf 136349643374616)) (node (lf 11879653543) (lf 1504246261309063238) (lf 68727329366109) (lf 136355548954736)) (node (lf 1466419) (lf 16711885013) (lf 3211569) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 837769598330101906) (lf 6241869909) (lf 3408193)) (node (lf 3691192343) (lf 1531963) (lf 136904835915945) (lf 3178869)) (node (lf 157232310435854) (lf 13490512009) (lf 134706483716275) (lf 128655075131446)) (node (lf 10994736881380184383498) (lf 63227623530515) (lf 1056833) (lf 10994736881380184383498))) (node (node (lf 2885804043) (lf 2007221) (lf 139103053717661) (lf 3342667)) (node (lf 119307817394327) (lf 16980074677) (lf 15772442795) (lf 3441023)) (node (lf 1417385) (lf 129207314784459) (lf 13724936101522781667380) (lf 128655746220096)) (node (lf 1417357) (lf 6241853525) (lf 3211543) (lf 1417357))) (node (node (lf 43433863536651) (lf 1515577) (lf 63229100089443) (lf 3244381)) (node (lf 3959644171) (lf 1441222253865271328) (lf 1135039063399415980) (lf 2031736)) (node (lf 100616656707719) (lf 5436448781) (lf 13872528070710125199448) (lf 136354072559706)) (node (lf 35737416622121) (lf 14497235142) (lf 3326245) (lf 35737416622121))) (node (node (lf 12013707411) (lf 101717107974297) (lf 128108608413863) (lf 3178857)) (node (lf 10478164982626875818004) (lf 113812943986823) (lf 62129722695729) (lf 105563585773596)) (node (lf 12416589993) (lf 13893198023) (lf 1711438235534458972) (lf 138555109113976)) (node (lf 63225878454323) (lf 16711884953) (lf 3326259) (lf 63225878454323)))) (node (node (node (lf 10134610055) (lf 3825639475) (lf 68725718605853) (lf 3522881)) (node (lf 100615582834835) (lf 172627285327898) (lf 132506789159081) (lf 3252619)) (node (lf 4362346525) (lf 15638012041) (lf 134156727894194) (lf 105565599039546)) (node (lf 129205167022219) (lf 14698586323) (lf 3227907) (lf 129205167022219))) (node (node (lf 5033517067) (lf 31339772698647) (lf 1135028616763703452) (lf 3539279)) (node (lf 7969822190145161576584) (lf 12953493661) (lf 62129722712141) (lf 1245208)) (node (lf 1368103) (lf 120410416439435) (lf 136905641320629) (lf 138551351017536)) (node (lf 26941189349391) (lf 7852433429) (lf 3522845) (lf 26941189349391))) (node (node (lf 5301985295) (lf 35737953558569) (lf 15705358563) (lf 3408225)) (node (lf 85232590957988797898440714) (lf 696397) (lf 1974503) (lf 102264782405656)) (node (lf 1035923583082487942) (lf 14832771277) (lf 136905641238745) (lf 133056342933606)) (node (lf 62126769446953) (lf 14094483606) (lf 3326247) (lf 62126769446953))) (node (node (lf 12013756563) (lf 136902151184567) (lf 1044962122311188646) (lf 3391851)) (node (lf 10537361557) (lf 13893165191) (lf 13577380161132188991536) (lf 128653330300956)) (node (lf 15637749897) (lf 5436465229) (lf 16980484317) (lf 15637749897)) (node (lf 63225610002451) (lf 1794139) (lf 3424567) (lf 63225610002451))))) (node (node (node (node (lf 1204359) (lf 100617462112403) (lf 1558295504352788506) (lf 3359035)) (node (lf 29139004497941) (lf 136902151184565) (lf 66527500754985) (lf 3285391)) (node (lf 10537312397) (lf 7047028807) (lf 1990771) (lf 105564793733166)) (node (lf 58827831877675) (lf 7583965261) (lf 1056893) (lf 58827831877675))) (node (node (lf 92919001325703) (lf 12416622771) (lf 8389369885) (lf 3260741)) (node (lf 12282159251) (lf 102816351084699) (lf 59930564976683) (lf 3219847)) (node (lf 35736342732825) (lf 50033081278475) (lf 66528306159701) (lf 131953878499386)) (node (lf 1417261) (lf 16309182611) (lf 3449251) (lf 1417261))) (node (node (lf 13624369291) (lf 1396146124410372118) (lf 5973352481) (lf 3342675)) (node (lf 3959660571) (lf 16979959965) (lf 68727060930605) (lf 1572928)) (node (lf 56628540203047) (lf 1053962173398212746) (lf 1117027414004367540) (lf 133054732320846)) (node (lf 1360113478899384334) (lf 14832836821) (lf 3490079) (lf 1360113478899384334))) (node (node (lf 1543675923) (lf 35737953542169) (lf 1612345848116297766) (lf 3539297)) (node (lf 120409073885339) (lf 14228750536) (lf 1925295) (lf 128653061865496)) (node (lf 3825606697) (lf 1695823) (lf 1121530463204868280) (lf 136355146301546)) (node (lf 132504104607913) (lf 5973286937) (lf 3457327) (lf 132504104607913)))) (node (node (node (lf 1543626759) (lf 133603213631667) (lf 120960977551514) (lf 3522875)) (node (lf 1237015) (lf 136902151184537) (lf 13282196226605859799080) (lf 3506545)) (node (lf 1812127759) (lf 14027399367) (lf 1666395641519685682) (lf 113261912113206)) (node (lf 58827831861259) (lf 131955422773448) (lf 8658034753) (lf 58827831861259))) (node (node (lf 1138699) (lf 1515701) (lf 139103053766861) (lf 3211591)) (node (lf 84122774184073) (lf 12953542813) (lf 1630362445917274154) (lf 3359103)) (node (lf 106113677893785) (lf 12175328519691929477130) (lf 68727597867061) (lf 113262583201856)) (node (lf 7315267629) (lf 5973385299) (lf 3383707) (lf 7315267629))) (node (node (lf 1171471) (lf 101167352135830) (lf 1585337443753263136) (lf 3473755)) (node (lf 50031738724379) (lf 1581121) (lf 139104127639757) (lf 1917034)) (node (lf 10847144907794660253702) (lf 7315497035) (lf 66528306077785) (lf 128657491050586)) (node (lf 1450033) (lf 14564352151) (lf 3227941) (lf 1450033))) (node (node (lf 3422773267) (lf 94298575369917379513745432) (lf 128108608643271) (lf 3424615)) (node (lf 981886983818403986) (lf 1468216364308684806) (lf 1080992568866095278) (lf 138548666662936)) (node (lf 12416524455) (lf 1504246261309063182) (lf 14020102025498824900700) (lf 138554572243056)) (node (lf 32439284441139) (lf 14564368537) (lf 3162419) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 1089971177462849682) (lf 6241869901) (lf 3440961)) (node (lf 3691175955) (lf 32439015923739) (lf 128108608430249) (lf 3277173)) (node (lf 157231907782670) (lf 14564335817) (lf 134706483585203) (lf 131953610063926)) (node (lf 102816082665643) (lf 63228026183699) (lf 3162371) (lf 102816082665643))) (node (node (lf 5033287691) (lf 1499191) (lf 139103053652125) (lf 3359055)) (node (lf 101715094462601) (lf 12550774941) (lf 1062978719843958954) (lf 3473791)) (node (lf 1482921) (lf 120410282221707) (lf 13724936103172250435636) (lf 131954281152576)) (node (lf 1941677) (lf 7852466261) (lf 3244315) (lf 1941677))) (node (node (lf 3154239495) (lf 35737953558581) (lf 194620672491619) (lf 3342685)) (node (lf 6107127819) (lf 1441222253865205792) (lf 1080994218401956012) (lf 2064508)) (node (lf 127005875314855) (lf 7315628109) (lf 13872528070710125199416) (lf 138553095848026)) (node (lf 62125695688745) (lf 14497235094) (lf 3162407) (lf 62125695688745))) (node (node (lf 10403111059) (lf 136901614297269) (lf 15504007367) (lf 3309929)) (node (lf 10478164982626875817996) (lf 15503794375) (lf 62129722499121) (lf 113260167282716)) (node (lf 11879653513) (lf 13893165199) (lf 139104664527069) (lf 11879653513)) (node (lf 63225475784723) (lf 136903762026649) (lf 3391797) (lf 63225475784723)))) (node (node (node (lf 11208351879) (lf 7852171315) (lf 8389369941) (lf 3547567)) (node (lf 10268893331) (lf 1414162721943142426) (lf 136904835670185) (lf 3375481)) (node (lf 270365) (lf 8560262142083443769480) (lf 134156727763122) (lf 113262180548666)) (node (lf 837765199746654346) (lf 16309199059) (lf 3260675) (lf 837765199746654346))) (node (node (lf 10403029131) (lf 30239992635415) (lf 1135028616763637916) (lf 3260753)) (node (lf 7969822190145161560200) (lf 16980123829) (lf 62129722712109) (lf 1277980)) (node (lf 30239724216359) (lf 129207314768011) (lf 139104664576213) (lf 119860592590926)) (node (lf 26941189316623) (lf 14564368595) (lf 3359007) (lf 26941189316623))) (node (node (lf 9961593105863866925062) (lf 35737953558553) (lf 16242229475) (lf 3440993)) (node (lf 102814874558611) (lf 178126521466952) (lf 1974479) (lf 105563317338136)) (node (lf 1035927981531652230) (lf 14027432077) (lf 136905641107641) (lf 136354877866086)) (node (lf 11216124826914795126824) (lf 1777753) (lf 3162411) (lf 11216124826914795126824))) (node (node (lf 14161240211) (lf 101717107875993) (lf 1908841) (lf 3457387)) (node (lf 14832345243) (lf 15503777927) (lf 13577380161132188794928) (lf 131951865233436)) (node (lf 8560118009301034123400) (lf 62127843434573) (lf 139104597410012) (lf 8560118009301034123400)) (node (lf 63225878437907) (lf 51133398212635) (lf 3506487) (lf 63225878437907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dde36081d90d8d 0xb9a3bcc38506d9 0x28c005477b862e 0x16fe35885be8efb) (w 0xfa4372477f8c26 0x184a3c1c4810f03 0xfa437447858d62 0x36408847878eda)) (q (w 0x1d5439581250f13 0x1e360ce800a8f17 0x1af230ec5ad0c39 0x1e043af478f87d2) (w 0x1e4635186a08f03 0x1e3c36a47938c2e 0x1e5618b83fa8f1f 0x17921f9c3f305cd))) (q (q (w 0x1a8c32f47978d62 0x494228465f8d42 0x1e6624085548d43 0x1e6e3a680d90e45) (w 0x4543cec5bf0cb5 0x16bc35785808f3f 0x196a3d0c69f0b5f 0x1ac435747a38d62)) (q (w 0x1e9e2c087a58cb6 0x1ac430347a988a2 0x19c62d486708c0f 0x1e843cc47ab88d6) (w 0x17963c285e48f5b 0x93a3d7c33b0815 0x1ac434447b184aa 0x11c00547b38d5e)))) (q (q (q (w 0x17262d685c88f6b 0x132c312869d0d05 0x51c0e147b785be 0x1eee0ec82d88f73) (w 0x1ef63a8841b0dfd 0x16023d0c7a10ab1 0x171c2d587bf8d72 0x1f0e047824e8f83)) (q (w 0x44a3e2c0a307b5 0x1f2609287c781b2 0x1f2e3ad81570e2d 0x14023e6c18b0389) (w 0x84c00545538aa6 0x17be35285ee8f9f 0x152a3e8c2610481 0x122427e47d38462))) (q (q (w 0xc5c1ed448983ae 0x11ec1ed47d5861e 0x1f6611382148faf 0x15a23edc6070c25) (w 0x1dfc08a47dd87ea 0xabc39647df85ae 0xa1409d47e18e7a 0xb1415d871c8fc7)) (q (w 0x199433147e18fc2 0x18e23f3c61b0fcb 0x79c16d46398d1a 0x18ee332863a8fd3) (w 0x17f23f5c2bf0275 0x1e7422745a78b4e 0x1aac35686148bfb 0x384072800a8c2b))))) (q (q (q (q (w 0x37c071800a8fdb 0x192e358864a8fdf 0x16ac30647f18cb6 0x182635686088fe7) (w 0x1fcc32847f58b82 0x1fde2ca87308fe7 0x1fb63f787ed0e41 0x18aa3fcc64b0d51)) (q (w 0x1fee2ea82df0b4a 0x16023fec3a50015 0xa2c3f146b58d6a 0x10bc198840e8fc7) (w 0xfbe1f783f28fff 0x179a1f9c3a307a9 0x18640e388018b52 0x201612a82449007))) (q (q (w 0x3be078800901dd 0x3c639784ed0e0d 0x184c2fdc6b10bf5 0x201e0f6829a8e0f) (w 0x170a2ffc5ab0bfd 0x17fc12345c38b4e 0x1a3435b45ff8b8e 0x71c2f3c5810bce)) (q (w 0x17a62d685e89013 0x1aaa405c42f05cd 0x16ac2e3480d8d5a 0x203e1fa85648b57) (w 0x1732408c1730275 0x180e09986030d4e 0xb7a409c1e10275 0xa2c09d48158c42)))) (q (q (q (w 0x4cc2d285d4902f 0xb7c110862b0b4b 0x175619e840e8443 0x204a40cc5390ac9) (w 0x14f4408481383c6 0x196a408c5650ad2 0x1f9c16b481b8f2e 0x207e0cd800a903b)) (q (w 0x2a410c3a507ad 0x14e428e4823867a 0x18de3588636904b 0x20a61b888278cb6) (w 0x1cea415c6ad0c99 0x1582416c5890b06 0x164c39d482f8a72 0x18e42e248318b16))) (q (q (w 0x16542c6873a9067 0xf34084808c906b 0xcf420542338466 0xb5c3c286ae879b) (w 0x120423447858b02 0x9c63018270906f 0x1bea046c22b0119 0x1ae2301c723018e)) (q (w 0x4522e3c5c70cca 0x16343b646b98f82 0x83412748398b22 0x16a4345409d813a) (w 0x19ee358867a9077 0x1a4a358c18b0539 0x143430586938d46 0x10441ac83428c17)))))) (q (q (q (q (q (w 0x5d40f4483d881a 0x1c440a3874c83d3 0x210634f855a907f 0x68a421c61305a9) (w 0x165a422c2a90362 0xc2e588478d4a 0x6140c688498266 0x1a4635686909097)) (q (w 0x1cd2426c18b0391 0xb5a427c76704c2 0xa428c1c50bca 0x6922cbc5990b2e) (w 0x149428741a58362 0x214e159813a8b33 0x1bb612f82610dd9 0xb2a42ac7db0539))) (q (q (w 0x1c2242bc135026e 0x85a384c72b0316 0x1dc00548598452 0x16b62d6860e90b7) (w 0x11aa307c5250ae5 0x109c2b7485d828e 0x16a62d4861890bf 0x1a2a430c5230afd)) (q (w 0x5b40ae45a98b52 0x67e022819e8d17 0x2182215c42b1015 0x1032405c50b0972) (w 0x1a3433f486181d2 0x15fc11a854690c7 0x219e0fd829a90cb 0x85233ec6ad0cf9)))) (q (q (q (w 0x115425848698452 0x21b62d6829890d7 0x1902437c1470481 0x21c631086418d4a) (w 0x1d2a319c6a50c65 0xb0c09d48738a4a 0xc54189817e90eb 0x21e60ec86d090ef)) (q (w 0x15d243dc7770da1 0x7b4127487d8976 0x22062a5851c90ff 0xc02132c2650e75) (w 0x220e1ee83d70622 0x19ba442c3a30821 0x864127466f8d46 0x222617982e6910f))) (q (q (w 0x222e010802507b9 0xde2446c3c705cd 0xb9a447c01f004a 0xbf41ee43318662) (w 0x224e0f682529123 0x225625b84e308bd 0x15842b482310a91 0x1ccc22a8734912f)) (q (w 0x226e40584aa9133 0x15842b2817b0941 0x15fc0db84d6913b 0x228640081c4913f) (w 0x228e127816f02b9 0x211c31048a584a6 0x1172310c2df0006 0x229e275884789ce))))) (q (q (q (q (w 0x22a60f781f91091 0x15ec455c2350a95 0x22be453851c915b 0x94a458c4530a39) (w 0x135c2bf48b3841e 0x158a26bc2e70792 0x119c45ac25508fe 0x83c15448b7848a)) (q (w 0x1fee3fd81329173 0x15fa45dc1b305b5 0x127c2b048bd8792 0x161c2ca873c917f) (w 0x207640e844c9183 0x10f621e82e5087d 0x4ea21fc6650d1d 0xe8c1eb468f82de))) (q (q (w 0x10bc19a840e9187 0x1f161f787c4918b 0x1034463c3cb0a35 0x5ec2b248c98742) (w 0xc441eb417b8ac2 0x1e7422648cb87ba 0xd6420648cd8222 0x83c29048cf8822)) (q (w 0x234e35685c091a3 0x113246ac5250f41 0x20ac35948d78f4e 0x236e2c0840111b3) (w 0x188246ec5870832 0xa72191c323064e 0x11c1a143278fea 0x45246fc40d0816)))) (q (q (q (w 0x4ea2e1c2430b86 0x162416a48e1836e 0x8b428b854691c7 0x12c414b85108a8f) (w 0x239e25d84aa91cb 0x1012326c8d30c99 0x193a469c3250192 0x114233fc67f0d1a)) (q (w 0x23a6089868d8f3a 0x1132475c0c70221 0x44a3f8c4030fe2 0x18d22e3c5810b8e) (w 0xc19685a30c22 0x10fe21f8662865b 0x13ea331c20f0a39 0x4ea476c4830712))) (q (q (w 0xe1427d48ef851a 0x23ce0ce88b891e3 0x113247ac38108a1 0x1acc2c048f787d2) (w 0x23ee21388d691f3 0x23f60aa827f04a1 0x1aca47fc41911ad 0x1aae2c086ab0d5a)) (q (w 0x18ac16f46b38ade 0x240613c813a8c57 0x1abe35787a30891 0x1aea3d1c19d0f9d) (w 0x160414f89038b5a 0x180630f8600920b 0x241e2c082430d76 0x24261ea802307ad))))))) (q (q (q (q (q (q (w 0xf52485c12d11ad 0x572486c9090602 0x934127890f8042 0x244e06c89049223) (w 0x9341278137121d 0x1602487c7d30a96 0xa0409d47b38f66 0x245e2408464922b)) (q (w 0x93a48cc2790499 0x82428e491b80f6 0x189416f491d8a7a 0x247e24885608c4b) (w 0x93a490c5390afd 0x36414f49238abe 0xf6617483d8924b 0x1282493c1790941))) (q (q (w 0x148c2b9492982e6 0x24b606c84049257 0xb7a497c037065d 0xcd420546298c52) (w 0x24ce229851a9263 0x146c290822d0a95 0x24de4458250926b 0x15523dbc1af0f6d)) (q (w 0x1a64299465f8cbe 0x11ac0b2848e9273 0x1abc2c0493b88ca 0x21c643882de8d5f) (w 0x1942414c82908a1 0xf1c20546518cca 0x24fe0758410927b 0x240e14d89030b01)))) (q (q (q (w 0x1e962c087a5089d 0x236420149418832 0x1e400548d98b02 0x251617d83d49287) (w 0xb624a3c2e906e1 0x9f42b2494984be 0x1d603a808c9297 0x22b2046c2cf10f5)) (q (w 0x162c3cc487b8796 0x1a862ca86a08f33 0x1222050c0a111f9 0x165440e44898b16) (w 0x22b62c48784903b 0xa2d0c5a10005 0x166c00145a38b46 0x16762ce80028b37))) (q (q (w 0x4ca001c59f0005 0x1734099459f8b96 0x17362e781328b97 0x4ca2e7c5d10265) (w 0x17dc11241338ba6 0x8962fc82248ba3 0xb7a2e9c62305bd 0x1aec2c042df8c4e)) (q (w 0x160635b85808bef 0x17422dcc6ad0b71 0x1a8c11245d18d5a 0x16ee33285ba844b) (w 0x19a22dec61f0b79 0x1a9431645f98d4a 0x16c635285b08c3f 0x177a2ebc6a50bad))))) (q (q (q (q (w 0x1a9c2cd45df8d4a 0x172e35385ca8b37 0x16722e9c6a70ba5 0x1a742e6459d8d3a) (w 0x188e34e86248b9b 0xa312c6870c7d 0x1a1c2e740038d0e 0xb7e34382de8b9f)) (q (w 0x1682313c6590c89 0x196431445a18cb2 0x177630885dc8c53 0x168a2fac6110be9) (w 0xf0c2a345a38c22 0x18462c482d28a8f 0x2502316c58711fd 0x9243ec463f8b0e))) (q (q (w 0x23e440685708c8b 0x121424387fa8cb3 0x1c03d88a48ccb 0x2403f88448cd3) (w 0x1a762d786128d0f 0x4ea351c7b309fd 0x16842f946a583ce 0x14140f286a48d4f)) (q (w 0x1ab61e088c683cb 0x1ade28e83c30a41 0x23e235dc8330225 0xe4449948c79056) (w 0x23fe229852091fb 0xb62499c5a30cd9 0xe4428f49418d3a 0x23fa4a7c1ed129b)))) (q (q (q (w 0x22c247fc1ed0722 0x12ec35148b183da 0x25461c8840c8d47 0x4424a9c2ff07b9) (w 0xc8a4aac7bf0b56 0x1aa42b94957872e 0x23be14388ee92b3 0xdca34ec69d05a9)) (q (w 0x14242b9495b8c72 0x257604783da8a13 0x142a3e1c1ed0f85 0x168c33c495f8a46) (w 0x172c2f681de92c3 0x258e15e813a8bdb 0x259626384c50ff5 0x7ae16d81b303d5))) (q (q (w 0x13ea4b3c4c30ff5 0x30408849698f66 0x25b62a1889e92d7 0xf5a4b7c5430afd) (w 0x16a428049718722 0x107420145a985b2 0x20433449738192 0x25d631782f08cd3)) (q (w 0x25de25581ab0999 0xe6a4bcc12b1039 0xc9446d497b90e2 0xbc600982f091b7) (w 0x18c2357c3850d5d 0x10dc173497d8b46 0x205c16d497f886a 0x1a162d286849303)))))) (q (q (q (q (q (w 0x22f643283c71179 0x15ba4c1c12d05a9 0x1ec1d5456f8976 0x13224c2c3db07aa) (w 0x1642d144c98d06 0x262613f813a930f 0xbc61b782f106d9 0x14d62ad82230a69)) (q (w 0x14fe29f839f0a35 0xf6a29ac5350aa9 0x150428e498b814a 0x263e11d8200931b) (w 0x10a24c8c07b0015 0xdb232ac6230caa 0x254a497c371125e 0xd5c3db49938152))) (q (q (w 0x265624084fb0a02 0x12aa4cbc2e907b5 0x19e24ccc357069a 0xbdc1ea499b8b4a) (w 0x267e3f3844c933b 0x15ba4d0c6ad1269 0x394442456f8a4a 0x3ac19f840e9347)) (q (w 0x269e03a80ba934b 0x53a4d4c32106dd 0xae40d149ab8bb6 0x16844d549ad8552) (w 0xbfe17f83da9357 0x44242cc8590551 0x27c00549af8bfa 0x15442b949b18146)))) (q (q (q (w 0x1a1e04086869367 0x259413581dd05a5 0x15d42b9852f0a5a 0x131626284fa936b) (w 0x143a4dbc08f12e1 0x26ee0f689b98722 0x1a3a4dec321081d 0x83c126468f845e)) (q (w 0x270615c813a937f 0x10b417349c3856a 0x17840c949c58862 0x1e920c9c1a90b9a) (w 0x13442bf45e1870a 0xe44190889a938f 0x86244dc40d081e 0x89e1298251044e))) (q (q (w 0xb9a4e4c25505b1 0xbfa4e5c3f107da 0xfdc17342ff8152 0xa3c16d43f787f2) (w 0xf1c1ae877a939b 0xb8c24c88968ef7 0x27462a48564939f 0x10324e9c28f0ad1)) (q (w 0x9dc2b140e181c2 0xa9425b49d58a8a 0x275e19a88c5099e 0x276635a86930a15) (w 0x8d42a449db88aa 0x277e140856893bb 0x4dc2a449e1892a 0xb1c09d49e38942))))) (q (q (q (q (w 0xe4e1c9895693cb 0x4ea4abc20d0015 0x27a60ab89e7840a 0x4ea491c9230a39) (w 0x25408849eb82f6 0xd841ad840a93db 0x27c6217892093df 0x272a4b1c2c112c5)) (q (w 0x147a4f9c3a313de 0x27c24fac53d0416 0x24824f8c9cb13e6 0xe8421582e709a2) (w 0x27de22984b693e7 0x100a4fcc20f1221 0x150c44e49fb821e 0x12440ae49fd85c6))) (q (q (w 0x87c29b49ff8936 0xb9a10fc50b0a22 0x25bc173496d92da 0x9542b3496f8856) (w 0xbcc4c24a018a46 0x4c416d4a0385c6 0x6431782ee940b 0x174a503c4670ba6)) (q (w 0x18be177862f070e 0x10ea3f5c2c30fd5 0x7742d24a0985c6 0x50c2334a0b83b6) (w 0x3ac0054143890e 0xba4232448781d2 0x24e63148938941b 0x1012507c07d0819)))) (q (q (q (w 0xf5a508c7bf0ca2 0x146a509c3a7014e 0x28561cf853b8a76 0x285e2ce85b300bd) (w 0x12c250cc6290d31 0xea40704a1b831e 0x28761df83aa81c3 0x219232fc65f08a1)) (q (w 0x15a2432c2e509a2 0xb6250fc4950522 0x184c228855b09f2 0x1ad42d787e50f22) (w 0x10fc28044f98f7e 0x156e3f9829c887f 0x1dee2bf877b0ac1 0x7962a0857703c9))) (q (q (w 0x15a22a0c5ad0539 0xaac09d47f3851a 0x288e1e485489443 0x14b44b24a258ac6) (w 0x33c2014a278a5e 0x264601089909453 0x1bc2515c2fd07b5 0x106420d871b0576)) (q (w 0xd541dc8220945b 0x3dc07a8167035a 0x8861368718835b 0x1c621dcc94707b5) (w 0xadc429494787d2 0x34406a85a290a7 0x28c613482d4945f 0x28ce16a82230ae5)))))))) (q (q (q (q (q (q (q (w 0x28d60e881d50b3d 0xf6a42ac85505ad 0x35c2d048899112 0x106c4bc4a3781a6) (w 0x28e613382d492f3 0x28ee0e881d50265 0x146a51ec2290551 0x14d251fc3c9077e)) (q (w 0x16543df45359432 0x82c29e851c9433 0x23f647e88e69483 0x1132521c2ad1441) (w 0x33c3584a458cb6 0x29260648112948f 0x1032525c2d70d8d 0x278c44e4a4d8856))) (q (q (w 0x148c2b34897912e 0x216e42d83d68acf 0x26461ea899107b5 0x278e03c83cd0015) (w 0x852527c2290599 0x2946290851b045a 0x220a529c4c30ae1 0xe8c2904a55874a)) (q (w 0x146c116852094af 0x8542904a598746 0x216252dc3a314b2 0x24cc22d4a5d8336) (w 0x22441df83da9267 0xaac10b4a5f85fa 0xbdc1734a618552 0x4dc0b7888694c7)))) (q (q (q (w 0x2122443c22702ba 0x143a532c1490282 0x17a40e14a678d22 0x29ae0fd824094d3) (w 0x70a4a4c1d91291 0xc4c1ed45e58bca 0x15ec4ee4a6d8636 0x29be1ef899693bb)) (q (w 0x1662538c5250aad 0xbdc1ed4a7383da 0x29de3ff82e694eb 0x224a53cc4550da5) (w 0x12ec2b84893827a 0x29f622a850c94f7 0x1b2253fc5390cc5 0x179c0e44a8180ba))) (q (q (w 0x2a0e02e86b88bcf 0x2522542c62d0e61 0x49436349498b26 0x2a2643786c0950f) (w 0x1bda545c3a30a35 0x1bfa546c71f018e 0x1132547c727018e 0x164c3b74a91884e)) (q (w 0x2a561c2836e9527 0x23c254bc5c90225 0x21b42fb48f18b22 0x2a6602e872e90db) (w 0x2a6e0c885a10bc5 0x1f4a54ec2ad0275 0xb254fc51d0d6e 0x6dc2bf4aa1862a))))) (q (q (q (q (w 0x5d40b781cc9547 0x106420d8704954b 0x65e0cb86c0954f 0x1b62554c2730275) (w 0x1b8a555c70307d2 0x4ea556c75507d2 0x106c3794aaf8582 0x2ace192836c9563)) (q (w 0x4ea55ac3a71105 0x256c3274ab7856e 0x94a327c40105d2 0xa1c09d495b82b2) (w 0x2aa613c8aa89573 0x2a9c37c84270ead 0x2aee4398746954f 0x1b4a55ec5250ec9))) (q (q (w 0x117255fc6d70a4a 0x24d2560c4db09ba 0x11543894ac3947e 0x2536291894c958b) (w 0x24a2563c28d05b5 0x158c2b28ac98636 0xb8c49485689597 0x2b3656585490792)) (q (w 0x103a567c5850ae1 0xe3a568c33f01ca 0x113a1c6c38d05c2 0x120427e438f870a) (w 0x874035898e95a7 0x1efc31d836e931f 0x11c0764ad5864a 0x242e2ca890a95af)))) (q (q (q (w 0x4c256cc1750a09 0xc9420240fb81f6 0x2614003830095b7 0x12ec4b44add8756) (w 0x62c25649698b0a 0x2b8619f800a95bf 0x2b8e2c3858d0ee9 0x2b9626f84e90941)) (q (w 0x1eae22a87ab0b01 0x15a2508c0cf1421 0x9e416d4ae784fa 0x20410c4ae983c6) (w 0x1da2575c22d0a2e 0x8b41264aed864a 0x2bc634484fa95df 0x2bce1ea83131219))) (q (q (w 0x94412680790431 0x2bde0a9813a95eb 0x2f2550c0251541 0x27b257cc0270146) (w 0xc4c2b449ed8236 0x10345534afb87aa 0x2a8405e4afd8826 0xe143874aa187b6)) (q (w 0x1442d14aff8e2e 0xf2c4ee4b018c56 0x2c0e2c1860e93bb 0x256a43ec58510f9) (w 0x160c518495b8152 0xe3e2c8838e9463 0x2bea4c1c5951305 0x162c3d64afb87e2)))))) (q (q (q (q (q (w 0x23562c188d48f5b 0x28ca357c5910d5d 0x163432f4a338b12 0x2c162c186588cbf) (w 0x186030800500c5 0x280a031c59111d9 0x162c2b748ed87e2 0x280e0048a5c8adf)) (q (w 0x265252ec58910d9 0x1adc44049958b16 0x2c1e0ac82269103 0x3b6002800701d9) (w 0x119a0d2c1a50399 0x13843604b0988aa 0x2c363f2844c9617 0x1c0ae4b0f884e))) (q (q (w 0xc041ed4b118432 0x2c5600e82509627 0x2b2a48ac2771229 0x2c661288b1782b6) (w 0x2c6e3b084810ee9 0x1472246c99b0919 0x8b4127499b88f2 0x12043b84b1d8ac6)) (q (w 0x12043b34b1f8eba 0xc942034b218eb2 0x2c9619284b09647 0x1fe64b987f90ae5) (w 0x2a7a593c0a5049d 0x19fc2584b29841e 0x22040ab845c8cff 0x2cb610789bf1657)))) (q (q (q (w 0x2cbe4fc816d137d 0x1b4a598c3c30a91 0x14943b54b338a1e 0x149438c4b358ede) (w 0x2ce62408556966f 0x168a59dc3a31211 0x168a061c0c50186 0x39c20740c58126)) (q (w 0x2cfe19f893e967b 0x279a5a0c92b0ac9 0x2b9a5a1c2a9056e 0x841274b4587be) (w 0x93a5a3c20f137e 0x86010815513ce 0x22325a4ca0b0c55 0x22361eb83dd0622))) (q (q (w 0x152200fc01f1629 0x104258ac20f040a 0x29c1274b4b8642 0x93c4f48250969b) (w 0x160c3558b0293d3 0x100c4a685728d57 0x16bc32886a9129b 0x28945734b038f7e)) (q (w 0x9425a7c49b144b 0x16bc4ac4b518152 0x158c511856892b3 0x2d56146849516a7) (w 0x90a5abc28d0ac5 0x2d5c55c4b5983f6 0x8d43314ab98ac6 0x114024888496af))))) (q (q (q (q (w 0x2d6e1498564808b 0x1c3a401c80305a5 0x119a5aec741028e 0x51c3664a7994f2) (w 0x1be25b0c6c316bf 0x44c3e38b63818e 0x62c06386fc96cb 0x170430482990536)) (q (w 0xfd40984b6796ca 0x126c56382c50ad2 0x158a5b4c7eb03ce 0x62c3674b6b8a72) (w 0x2d8a5b7c1c916db 0x23bc5b44b6381b2 0x16343d248ef8586 0x16341f488d696d3))) (q (q (w 0x2dce2c687a896e3 0x2dd60a380950dc9 0x1f1a5bbc82b11a5 0x29a42fb4b798b56) (w 0x1c640a3875e94d3 0x233c446840c96f7 0xc6c1f94b7d8746 0xc5c1f94b7f8626)) (q (w 0x1743cf430f861e 0x16142c04317871e 0x119c29188b09703 0x169c33785570fa2) (w 0x76416b48b18f22 0x58c11181329707 0x2e1e13e824c970b 0x1cda3f9c4950fe5)))) (q (q (q (w 0x1d623bbc8790eee 0x71c3e68715028e 0x164c2c7876c90f3 0x2e2e25d8ade9713) (w 0x1fe25c6c2611281 0x67a3fcc41d0b12 0x67e25b89d709ce 0x68a4ebc20f0a3d)) (q (w 0x10120d1c8a7096a 0x107c3144b8f8ab6 0x2e4e13689829723 0x1a6a262c3870989) (w 0x107c315469b9416 0x1a6c2994b958846 0xf9447a45338446 0x23d62118b908d37))) (q (q (w 0xb9a5c8c66b08b1 0x440a848c99192 0x4ea5cbc1c3038a 0x540a741a7834e) (w 0x98c12d85a49733 0x84448d85209737 0x2e7643184ac9237 0x25925cfc5a31729)) (q (w 0x2a5d0c3e107ca 0x26cc46b4ba38baa 0x2e544d9c5af0d52 0x28c416a869b0b4a) (w 0x210a5d2c5af0cb6 0x2e92421c5af1366 0xe6a4d9c5af0c26 0x3542cb439b875e))))))) (q (q (q (q (q (q (w 0x2e9e2488562974b 0x1ae2264c5cd0991 0x15042fb4ba9811e 0x2eae092869c8a83) (w 0x2536406882b1299 0xb6c40bc2c1102d 0xa1c2b24bad857a 0x2642cb4baf8a7a)) (q (w 0xc7618e802c9763 0x19c00783090c41 0x15cc1aa8031077a 0x44c088844d089e) (w 0x1f9435480f701ea 0x183430385bb0b56 0x161c06384270536 0x36420c89ae8063))) (q (q (w 0x25ec20140678b0e 0xd561c38b4881ef 0x28a21dec64d11a5 0xd450b4bb38836) (w 0x14de1d98536976b 0x2c324dcc5231371 0x2ce2586c60d0836 0x106c3d24bb78b16)) (q (w 0x11ac183848e9773 0x6242d14bbb88ce 0x4fc1204bbd8cda 0x43c1234bbf84c6) (w 0x2644244bc18392 0x3445d24bc3812e 0x2ec25e2c59f174b 0x4fc4544bb1812e)))) (q (q (q (w 0x2f1e0c18189028a 0x15ca5e4c3e50891 0x62c4364bcb8832 0x143429b8510979b) (w 0x115c294850c8a6f 0x1682335c66b0266 0x70a5e7c05700a2 0x2f3c09941c38306)) (q (w 0x106406c894c97a3 0x2f5602c8a2e97a7 0x28ea5ebca9f049d 0x201c5e94bd991ea) (w 0x19241f54bd381b2 0x62c14c43eb8ba6 0x2b2c1168acc8c93 0x2f7622a851097b7))) (q (q (w 0x249a5efc41311ad 0x249e40c8b6b0636 0x1514250831b0ac9 0x8244c649d593aa) (w 0x1a1634284cc931b 0x2f8647c867d0961 0x19e45dd4be388aa 0x9325f3c5a517cb)) (q (w 0x13225f4c229045e 0x7644564beb835e 0x2fbe02e87c697db 0x2bd25f8cbcf1475) (w 0x104c4de4bf382a6 0x2a16542873c97eb 0x1142101c6a70405 0x187416b46a78f3e))))) (q (q (q (q (w 0xaa40d882cc97ef 0x16742db80dc97f3 0x16de2d08a3a81bb 0x2912101c06f0405) (w 0x10643654a4587be 0x2ff612b859e97f7 0x2ffe029805901b9 0x3006173849f0ad1)) (q (w 0x300e3608a990d71 0x1b5a602c38f0da1 0x2a0c3644c078b0e 0x302e1c286d09813) (w 0x3244664c0d8d92 0x303e02786b8919b 0x256240fc81f0d81 0x88436d4c118832))) (q (q (w 0x99436f42218dda 0x17408a42658dda 0x304e0ec87848ddb 0x14024f5c53913d5) (w 0x165436347b38f66 0x20260a38808982b 0xebc1a580571601 0x100c2028a49072e)) (q (w 0x235c41583090b92 0x106c47c87a50bee 0x166c2da43978192 0x98436a409b8136) (w 0x1d941cb86fc8b6b 0x233620d88cc9603 0x1b0a60bcc0d0f51 0x292a60cc6d504c2)))) (q (q (q (w 0x1cc2525c6670c3a 0x10fc1c74c1b8c7e 0x2fec36b443f870a 0xe3c3f387ba97f7) (w 0x30762cb86808fcf 0x292260fc6291475 0x108431543bd877a 0xf8440a4421884a)) (q (w 0x308e2e48a489843 0x1132612c0d912a9 0x7b44814c2797f6 0x1cfc06786f69853) (w 0x30b60ab8af49857 0x1f1a617c18b0a81 0x22b42a085ab037a 0x28d2618c0d90f7e))) (q (q (w 0x9541284c33974a 0x30d60e382d9027a 0x183416b81bd0539 0x12442b44c378c36) (w 0x20ac1a584049873 0x30ee20b88f90f4a 0x1b1261ec9e71221 0x3643854c3f81b2)) (q (w 0x1c2638487669883 0x19d2621c5950f09 0x2ec451a4c459762 0x9d41048b26988f) (w 0x163c0ec8b8c84eb 0x30c62c48c30971b 0x1592609c5931825 0x7ec4814c49962a)))))) (q (q (q (q (q (w 0x313619286fc9897 0x1afa627ca810d81 0xe045e44c518256 0x10141c984029793) (w 0xa2429e85648727 0x1d0c25d874498a7 0x1c3c130874898ab 0xa4424a856298af)) (q (w 0x316e09586f698b3 0x4ae2ca812b0f09 0x31763b484190e9d 0x146c28e80810fb1) (w 0x1f863f086f498bf 0x158a600c9fd1801 0x2584247453d8a7a 0x1c740c58912891f))) (q (q (w 0x158a489c1ed041e 0x47c37a45158a2a 0x24960c5892492c3 0x24b2630c41b0de9) (w 0x101a33fc18b0cfe 0x2c22195c0d70656 0x106c5084c63828e 0x319606381129423)) (q (w 0x23bc3b34c67823e 0x1f72634c7690ec6 0x1746334c6b851e 0x319e39287430dfa) (w 0x1be402e811f16c9 0x1d9a636c7210e7e 0x2ce63ac87631672 0x2922637c4950fd5)))) (q (q (q (w 0x1b122fec41b0bfa 0x47c35f4c7196da 0x31d62c686d498e7 0x1d9c3818a470ea9) (w 0x23ec35f4a478e56 0x29246364c778dae 0x21e643c86c498f3 0x31ee2c885870edd)) (q (w 0x31f6393818b0ec5 0x2c9a352c6a51301 0x1c7a4c0c0a5134e 0x29412849a780ba) (w 0x1b2a640c16d18ff 0xe142fe4c838bfa 0x321608f88ea8bfb 0x2ac2643cc790d7d))) (q (q (w 0x1e942d58c6d16ca 0x31e43794ab18f7e 0x32262c886d098f3 0x1afa142c285102d) (w 0x258c6394c8b818e 0x323e5468954991b 0x2ac2641cc830d7d 0x2ac641c8a81181a)) (q (w 0x2b7a648c2e31301 0x31cc46b4c9388aa 0x23c4aa4c958826 0x1ba40968736992f) (w 0x49409186de9933 0x1b8c5f786dc9937 0x48c35e4c9d8dc2 0x48c08f86d8993f))))) (q (q (q (q (w 0x1b841f487489943 0x9cc13c88749947 0x17f602e85fc994b 0x1b14653cbef0d95) (w 0x1d5406c872a9953 0x199c2e48ca89957 0x32b61f4872a9953 0x2ab46518c9d17de)) (q (w 0x1e3e3c7844c995f 0x32c637783e90ee9 0x1b7263cc9a718f1 0x109c3814cad995a) (w 0x1bdc213874a9967 0x1dbc21386fe996b 0x32ce6598774996f 0x281616081b31409))) (q (q (w 0x26fc5124cb98276 0x9e409b816d02f2 0x32f606486f69977 0x113c65183850f0d) (w 0x31543a54cbf889a 0x1b8409486f69983 0x1ba409486fe9987 0x331e5f48af4998b)) (q (w 0x33263a58c550ae9 0x2476560891d0275 0x14402b80d1173d 0x1d1435c89550712) (w 0x2a0460686a69997 0x323e5418c8e8d4f 0xd443c883bb0a69 0x1ad424087ad0712)))) (q (q (q (w 0x4c229acb7311ae 0x79c16d8ccd855e 0x33461608130999f 0x244465cc2091971) (w 0x102a66ac4dd19a7 0x335e20880fb81f6 0xcfc00580a9126d 0xe8c09d88bb19ae)) (q (w 0x138c48882090422 0xf740128882926f 0x1e7465f4cd784a2 0x102c06084130222) (w 0x336623c85208f3b 0x11b428a4cdb970e 0x2b9c23883f288db 0x94423d83dc8a2b))) (q (q (w 0x11f61e8847c88f7 0x2a2c28a855d0496 0x14561d18cdb08da 0x104266cccd90499) (w 0xf7c353479d8f3a 0xbdc23b88c899b7 0xcdc0238cdb07e6 0x145466c89430f3a)) (q (w 0x14564c9847b011e 0x23260dc84ef0746 0x250e17183c91219 0x12cc3e983cb0815) (w 0x102a66eca9f0a3e 0xfec4e28a3f0966 0xf5c44180ed05f2 0x33741248b7d07ba))))))))) (q (q (q (q (q (q (q (q (w 0xfea076c3a309c6 0xf5c17b8477147e 0x1f4a259c24907ba 0xf2c46f49439286) (w 0x23223e9c7d305ca 0x2b40918cd5126e 0xe143d448c98372 0x3b613e80ec926f)) (q (w 0xbdc023893d07f5 0x2df41ee83d70016 0x117410882491326 0x3b43e9851b0a3e) (w 0x2b4464827d0746 0x1f4e1d1840c81db 0xb6c16580f9020a 0x9e409a813703ce))) (q (q (w 0x16fc52283f29193 0x104c57d81110602 0x2214205879d0182 0x23c05480a715c2) (w 0x9e41d184e319ae 0x6e428a84ee8f3b 0x23243ce83a304f2 0x3b609180ad01da)) (q (w 0xcc41d180fb1109 0x4ec45d8afb142a 0x102a07dca590746 0x28fc35683f306ea) (w 0x9f407d45158746 0x13a422e8515126a 0x102a07dc4e50746 0xcc41d1888501fe)))) (q (q (q (w 0x145449a8afb10ae 0xe8c27284e908ba 0x2b407680fb04f2 0x158c1f884a081db) (w 0x145613e894b01f7 0x172463c878918d9 0x336c57348bb8cce 0x2bec66b84a1011e)) (q (w 0x9f4488851515d6 0x145627184db0372 0x22ee55388bb197d 0x334a464c13b0582) (w 0x2916271893d8372 0x192c64389fb18d9 0x32fc333865b0b92 0x9cc5578aa71176))) (q (q (w 0x136c0568391148a 0x22ee09180ed0a2a 0x32b465880671559 0x335c0478c0d0d4e) (w 0x303441486c893f7 0xf5c17483df1502 0x250c28f824907ba 0x138c28a88bb13f6)) (q (w 0x48c07680ad09b6 0x57400283468a2b 0x140c21e825106ca 0x6d40db83cf1396) (w 0x2bac4a585630582 0x9f426e891d1222 0xf3c2398ae6868f 0x140e13e824f170e))))) (q (q (q (q (w 0x158c1e7847304a1 0x13bc2818aeb1296 0x24721a3c27d068e 0x140e13e80ad140a) (w 0x22ee573847107a9 0x146c45d855d08f9 0x11ec66c824b08da 0x9f41a3850309de)) (q (w 0x11b65fd878e868f 0x182432d88f7148d 0x11f655385c10b7e 0x31e463680d90fe1) (w 0x2b4553847d195e 0x8d428e447d8246 0x140e12684791102 0x11f42818209155d))) (q (q (w 0x14540dc83470722 0xb04480450381da 0xe4423e850304e6 0x3b428a81b9068e) (w 0x24f41398aae8a07 0x2b41c8847d0a06 0x6e40768515068e 0x23c10488c888fb)) (q (w 0xd1c056847b19b2 0x6e407681230a2a 0xf5223dc4dd08fa 0x147c23b854b0792) (w 0x11ec13984b3153e 0x3b428a8347015a 0x243223bc47d0372 0x117449a82e3147e)))) (q (q (q (w 0x14541a3847d08ee 0x11b21a3c0ed0372 0x1b2223bca810f3e 0x2b4236c46d1952) (w 0x33440f5447b8246 0x11da259c1b908fb 0x1fca281c123015a 0x23c26e847719b6)) (q (w 0x11de13c815704a2 0xf3c3538ac10a41 0x4d448c881107be 0x252a28ac08f04f2) (w 0x5fa2aecaeb079e 0xf7c35381e70936 0x2bec180802b07aa 0x2a428a824b0aba))) (q (q (w 0x158a015c279011e 0x94466b817315d6 0x11dc13c802b049e 0x48c056834708da) (w 0x2494367402b81da 0x199c2d686cb0d8a 0x3643ab4347984e 0xf7c1a3446d8e5a)) (q (w 0x157457d8ae515ce 0x6e4274891103da 0xfa436a447789ca 0x1e3e09183470a2b) (w 0x1e7e6568c851555 0x24443c7c1ed0f1d 0x139407681b909d2 0x3b401584770056)))))) (q (q (q (q (q (w 0x1e2436544778246 0x232628a8c269177 0x2b423b8cb9049d 0x23de274802a88ef) (w 0x92447b845d153d 0xac272847704fa 0x3b43c78bd691ef 0x23dc274878f88ba)) (q (w 0x11dc13e802b09ca 0x11741e7852088ef 0x4d448c81571022 0x12a47bc4e504f2) (w 0xdd41bb810301f2 0xf540bc8ac70016 0x15741a383df15ce 0x13940d088f703da))) (q (q (w 0x29c05481b9026a 0xdd661f86ca868f 0x199c2e4855d8222 0x48c04783471192) (w 0x11dc42b802b01da 0xf741bb804a81db 0x2b2c4e58aeb0666 0x1e3c09a84df1022)) (q (w 0x2c16d810301f2 0x8440ab815502da 0x684076824f04a2 0xac0dc84e510ae) (w 0xae23b8279026a 0x3b609b8b2b1231 0x12d42e4896b1171 0xf3c22688d10cce)))) (q (q (q (w 0x25aa081c08f07be 0x2c33388f30b92 0x2a9c0818ae7197e 0x1e740b980a7055e) (w 0x136c27284e313f2 0x93c0478b47137e 0x40e10782ad1552 0x2b9c1a3c3cf11a1)) (q (w 0x5cc596824f08ba 0x290c13c891902ae 0xac10781030556 0xae09180ad0372) (w 0x40e0f582bd0261 0x289223bc4b30276 0x244426e84730206 0x12ce5c3827d0372))) (q (q (w 0x12ca23bc1b908ed 0x862259c02b015a 0x12cc03c878f8452 0x48c60444b38056) (w 0x137405684768f3b 0x1b5a23bc1b91222 0x232636986d511aa 0x95401584b30a2a)) (q (w 0x92c5f4447788ee 0x11dc01580790432 0x11d404083dc88ef 0x2f6c0818a250432) (w 0x12ce13e8251049e 0x23de13e8b1d1449 0x6e44ff80070f1d 0x93c12888f70966))))) (q (q (q (q (w 0x93a259c1b904fa 0x1f441e42298452 0x8a410c8009074a 0x93c05684b308f6) (w 0x137c01584db08ee 0x137426f88828453 0x89c12980070102 0xf6c1ef88c888f7)) (q (w 0x11ec26e815d004a 0x12cc0dc822904aa 0x8a6056802b08ee 0x11ee3b788d50ed5) (w 0x113422883851969 0x8a428a8c168f1f 0x48c01584770966 0x2c42464c4e9015a))) (q (q (w 0x40e12782510206 0x95436a8abf0f41 0x11dc25985150206 0x6e4114802b015a) (w 0x62c3b441039192 0x2a0c3a242298e5a 0x1c7c665874a88ef 0x11342288477070a)) (q (w 0xe0440a44b38f4e 0x1dbc3a2841f0b2e 0x2e7c3a5451586a2 0x145628a83850712) (w 0x23260e480390225 0x23de3b689370e91 0x17dc2d585e91191 0x2352464c0510f7e)))) (q (q (q (w 0x944396872904aa 0x2324089813d01aa 0x24c2d5851500a2 0x1efc3d488d70122) (w 0x12ce09188f70966 0x19a41138025110d 0x23de09b8c2c8a2b 0x136c26c835b081d)) (q (w 0x196c228837b0a0a 0x48c08a85030b7e 0x221c3348cd686b7 0x6e4540835b011e) (w 0x41407c88f7026a 0x55442b81e705b6 0x9e457a8173144a 0x137c0158103026e))) (q (q (w 0x12cc047879c86b7 0x1b1425d8c928967 0x1b3c36886d30dae 0x139447c86cd0cfa) (w 0x23dc1ad8acd0966 0x9e4015813715ea 0x2b9c36a435b8206 0x9e409b8af502e6)) (q (w 0x40c1ad83e907be 0xab461e41038056 0x1d22259c27d06b7 0xab44f345039506) (w 0x24060dc835a8f3b 0x24665418abb0f41 0xd6c139c2731539 0xd6e0dc810309ba))))))) (q (q (q (q (q (q (w 0x9f415584731449 0x247604786a688e7 0x9cc0dc8ccd03d5 0x9ce1ad80ad0206) (w 0x27421adc47b0ed9 0x289425082e30636 0x11ee13e8911040a 0x1b343688abf0f31)) (q (w 0x24f62d7869f0daa 0x250e13c8137169d 0x2c282833709b1 0x103c0aa8173041a) (w 0x136c0608251049e 0x1745418113011e 0x104c65a8aa70b56 0x1ea446b87bf06f6))) (q (q (w 0x9e40f382af026a 0x252e13c8cce89b3 0x23c353c4e90d4d 0x9e409a89e912d7) (w 0x32ec6668ac693a3 0x9cc4a589d1127a 0x2b4091802b0206 0xd2c01d86209297)) (q (w 0xf6c174837306e2 0x23c04880930226 0x48c651850300ba 0x2b41f383e307be) (w 0x26a4207450387d2 0x171455687ed0c72 0x45420984191966 0x1746588295062e)))) (q (q (q (w 0xbec1ed45c5870a 0x11ac31784fe85f7 0x12ec25681c1037a 0x13943b341c188aa) (w 0x1ae402b81c10c5f 0x16bc344876d011e 0x1ad433788f90cfa 0x2b466741c186ce)) (q (w 0x26a613982790206 0x2a42e284e90e91 0x1fcc4f4876d011e 0x171613c813507be) (w 0x1da24e8c3df15e5 0x15cc3b9876114fa 0x16bc47c86a90d22 0x7b457e89d109ca))) (q (q (w 0x2e1c15782a30786 0x159456685230a92 0x9e409b83df15ce 0x4f43d5862e8a93) (w 0x7041ed825105d2 0x1efc2d5863b0a06 0x152465887810ee2 0x9cc13c89a90b8a)) (q (w 0xf7c1f183e707d2 0x2b401581031296 0x23c647402b8246 0x31b44928c668207) (w 0x17dc2d585ad18f2 0x7b466b83a30f7e 0xe8c66b41c1849e 0xb1408181c084e7))))) (q (q (q (q (w 0x137426d87eb04f2 0x2102081c2b109be 0xafc10c41c18b5e 0x137c1628c8e8a07) (w 0x137c66b4549811e 0x93c15f82190cd2 0x6e426e8549194a 0xac4091802b0206)) (q (w 0xf3c28d41038056 0x8240ab88748a93 0x17164b5824f04a2 0x1744d380d90e7d) (w 0x1712317c1150222 0xac0818123194a 0x14e443d89e28b8b 0x21061d18a571516))) (q (q (w 0x206243ac7c10ab9 0x21d22a4c5390a92 0x139422e80a91082 0x40c091808f123a) (w 0x18ba420c5c50056 0x17f4381494b8f82 0x17f63a4876d0eaa 0x2a3c3de87f10ea1)) (q (w 0x1bdc1968a108fe3 0xe141c3871f0e7e 0x24c2fe87f116e6 0xbc162894b0122) (w 0xb0c09d81550016 0x335c1c88aeb1596 0x6e427784a304e6 0x171401581030246)))) (q (q (q (w 0x93c108820904a2 0xc441fd42739082 0x14e4188c3d707ba 0x117454583a30a7e) (w 0x252e29c8aca8fe3 0x1e541708345111d 0x1417e899107f6 0xb6c1628130868b)) (q (w 0x252c1a2815d02da 0x139422e87f10a7e 0x2b40dc825104e6 0x21042e2802b0206) (w 0xd1624081c084e7 0x9ce0158ca504e5 0x1e2229fc7d704a1 0x1b52193c0d9064e))) (q (q (w 0xfa465283df1032 0x140a139c02b04e6 0x11f409d45c58102 0x2b40dc88f7057e) (w 0x3294081802b04e6 0x19a4281447d8056 0x6e448e824f19ae 0x244400382188faf)) (q (w 0x151457a817302ba 0xee23f8cae70aca 0xe143df808f0c76 0x1e1c651805d1506) (w 0x9f43f8484187be 0x6e460b83df1082 0x40c0158123015a 0x272a420c47d04e6)))))) (q (q (q (q (q (w 0x2c02783790666 0xf443d486b906f6 0x1fc404780a9014e 0x1c045868648923b) (w 0x25ae3b287290ea6 0x168c04980570d71 0x25ac28783b10c56 0x232434887bd0712)) (q (w 0xb1447c87a911ae 0x864032807d0ffe 0x272c29185450692 0x9440f6813d1596) (w 0x1fc4272891d049e 0x2e8a3dec1b90246 0x2a405389550182 0x19a4507491d811e))) (q (q (w 0x140e48e824f0a06 0xbcc172813509ad 0xf5c1ee831102ba 0x93c12885c51122) (w 0x104c2818875011e 0x1ef40dc84e511ae 0x28ba26bc123015a 0x23c4aa86b900ae)) (q (w 0x1a6410f839107ae 0x12c41a786290c56 0x115433e869115be 0x1dc4384876711f2) (w 0x1fc42728cad0f02 0xf7c1f183e707d2 0x15ac09180ad09ae 0x11f44208ca50372)))) (q (q (q (w 0xac4081802b04e6 0x2c3c306402b8056 0x16bc2b68af08207 0xe1424087ad0d5e) (w 0x11f64a184b284e7 0x1ac226bc02b0d79 0x258c54786ff0206 0x40e3b787270ec6)) (q (w 0x40c4b187a70f1d 0x40e27184dd09d2 0x4bc16d81e70d4d 0x94404786bd0596) (w 0x40c09b813502ae 0x7b45e641038056 0x79e12686cf0d8a 0x138c0818c8d02ae))) (q (q (w 0x1b1401886be8207 0x1c82018c1ed0dae 0x294550456d8192 0xb411580ba8b8b) (w 0x2a045d442198432 0x4bc01689808457 0xe7c0ab85c505ee 0xbfc1eb825107b6)) (q (w 0xac1ef86bd014a 0x20410c402d8206 0xbfc1ed83d705ee 0xf7c35e80a5164e) (w 0xac081802d11ee 0x40e5668af4805b 0x9440128081110d 0x29459383db07ae))))) (q (q (q (q (w 0x7ac64082da8433 0x171626d84d70372 0x171217ec2fd02b9 0x31da2e2c4d7025e) (w 0x57234cc5c518e6 0x2941ed8251004a 0x5c44c046a787be 0x2941eb8251073e)) (q (w 0x1a641ef86a70d63 0xb426b81b90b8a 0x1a641ef82188b8b 0xb426b81b90b8a) (w 0xb7c26380628b8b 0x14bc13786050b9e 0x1a7c3cc81c10a5a 0x16bc3448481098a))) (q (q (w 0xb7e24087b284df 0x4bc16d816d03cd 0x79e26b85c512c6 0x31cc0dc80311221) (w 0x79c42b802d03ce 0x1d8c59a8a7c805b 0x12ec55e40318ed6 0x1d642928a7a83cf)) (q (w 0x131e3ad87610eba 0xac016827b0d79 0x1b9a296c2c5005b 0xa7c370818b09ca) (w 0x93c08981ed00ba 0x17dc04785ab0b5a 0x31c65089550f7e 0xac36e852d0db2)))) (q (q (q (w 0x2062015c02d194a 0xac36a827b07ea 0x322c2e345c5805a 0x137c54086c518e6) (w 0x43c48246058a5a 0x7b409e818b0392 0x17a4127825118ce 0x1efc2fb808f0b56)) (q (w 0x13a434cc6c5191e 0xac13d852d09c6 0x335c1d18ab08d4f 0x14b4272827b014a) (w 0x18142e2854d0056 0x14d454747718d4e 0x2db448247998c06 0xbf41ed47998f32))) (q (q (w 0xbf605282510d62 0x1ac6283856b0f31 0x1ac439385350e45 0x2c9c0f682fd07be) (w 0x6e4353877109de 0xac13d852d0ad6 0x18142e2802d0a0e 0x1be217ec52d18e6)) (q (w 0x1d3a2e2c8eb0f12 0xf7c3eb46059602 0x21fc14f46b18432 0x17140c5810f011e) (w 0xe5c390477196ca 0x18143b886f30e52 0x17dc2d687bf0b56 0xac13d86b08c0b)))))))) (q (q (q (q (q (q (q (w 0x6e417e84db0d4e 0x1a62358c02d09ca 0xac13d86b109be 0xf7c5ef46998a5a) (w 0x1a6427782190a06 0x14b401681b90c0a 0x1a9c358802b04f6 0x115444d402b85fa)) (q (w 0x14b4639802a805b 0x26fc0ab8a428057 0x1e3c65b88d68433 0x94217ec5af0cb6) (w 0xac13d84730456 0x140e25d86b288e7 0x86436a84e908e5 0x86601584d704f6))) (q (q (w 0x136c47980eb0bf9 0x2b9c076800b09ca 0x93c0b982db016a 0x2d1c4fc8b2f013a) (w 0x8640dc820f137e 0xac26b827b055e 0x4dc5668c7e813b 0x9ec0dc847d08f6)) (q (w 0x135c04e86d50056 0xabc650409d8432 0xab465d813a81db 0x1b544e682198556) (w 0xac04e811901da 0xf7c052853e813b 0xabc26e84e905fa 0x3b601584d704f6)))) (q (q (q (w 0x135c13d820f164d 0x3b448044738056 0x11ee01584d704f6 0xf6c0b88c910601) (w 0x1ae41ef808f04a2 0xabc26f8a8109b2 0x284076802b04f6 0x2bf2050c4d708f6)) (q (w 0x1d415187a5078a 0x9440b880bb181a 0xbf41ef80a5049e 0xac26b827b055e) (w 0x1d627280a108f6 0x1b3a17ec0a509ad 0x131c018848114f2 0x93c12881ed027a))) (q (q (w 0x28426b827b05fa 0x23e434885af0d52 0x11cc03a86b50cde 0x31ca03ac09d01da) (w 0xac03a809d855e 0x1d42015c02b0562 0x14943d6407590fa 0x3b60dc87768143)) (q (w 0x1eea17ec13716a9 0x161426243c58b26 0x11ee2c3885e88e7 0x2f2223ec58b15a5) (w 0x23bc4a144c58b1a 0x135e2ca8baa898f 0x1f9a26cc5871821 0x164c4da452d8b2a))))) (q (q (q (q (w 0x162e2c6869a8a7f 0x10fa2fec5871795 0x1614351443f8b22 0x1a6608f88cc8c0b) (w 0x2f4a0cfc4cf033d 0x47c1cb469b8b0e 0x1db4018875a872f 0x13f425d86ce8063)) (q (w 0x1a9e29387fa8d47 0x1034205821115ad 0x20ec23e46b18a42 0x70446a8b1a8de7) (w 0x1dc627586c08e53 0x1ca60e08729163d 0xd6a3bbc4e70d81 0x14d43b0435b8e52))) (q (q (w 0x2afc53d86ce8e53 0x16bc35486d10dae 0xac360478f8daa 0x1e9e5a6800a8f33) (w 0x7aa3ddc2e912b9 0x139c3cc416d82da 0x5060a087fa83d7 0x21f23decaa710f9)) (q (w 0x15c42918a8b17f6 0x1aa436b86cf0976 0x1b443c7845d0b5e 0x1f5e40987988f1f) (w 0x192c14d894f1451 0xe7c48647e78c0e 0x1e3e0f5878e873f 0x2b3a3f8c13717e5)))) (q (q (q (w 0x9e447b484192ca 0x217e1d1840a90af 0xa6a20ec41d1299 0x13ac3cc4875818e) (w 0xb9a3c7c78f10ff 0x2674173489b94ea 0x23de1ef8970919b 0x1ac2480c4550d9d)) (q (w 0x1e62358c3a31342 0x1e3e3c7891d89c2 0x24924a1c2790fe1 0x25f4177494d83da) (w 0x259657b825092bb 0xb6a4b5cc0f0399 0x2ba409d497d83c6 0x305a4c8c2c3057e))) (q (q (w 0x26443cc811909da 0x20da4c8c78f0f32 0x9444cec2e9027a 0x1af4052827b07b6) (w 0x1ad433783e907be 0x11aa4d0c9910d9a 0xe4417485111126 0x1b52449c3d707b6)) (q (w 0x26343b549a19342 0x4f40a987ab0276 0xf6c161825105d2 0x1d8c3c380a504f6) (w 0x26841ef845d0eb6 0x1e3c3cc84e71322 0x2d3213dc87f123a 0xba448b478f841a)))))) (q (q (q (q (q (w 0x247622a889290ff 0x1a7c375848114e1 0xfa43c08cb10f0e 0xc424c6c35b0b5e) (w 0x844053851f0792 0x2082108c3a71426 0x5c40ae4311814e 0x1cf4050873882e3)) (q (w 0x1baa1e4c7330e6e 0x1ba437786e50142 0x2861ad83c904da 0x229c45782351101) (w 0x2d5c440435b841e 0xf2610788f308ba 0x208610788a31165 0x1ca43168bed0e61))) (q (q (w 0x107c29786649147 0x7040e88b7306a2 0x9b4456890b0f42 0x1cdc3b7875b0dd2) (w 0x2e4c37041c18d82 0x24dc0dc84ed01e2 0x1cdc5c986e88ccb 0x83405388a491e7)) (q (w 0x1e1c60986de9323 0x9ec36080a107d2 0x26a625d8ace9343 0xfa465887870dce) (w 0x263405086a90aa2 0x326c4d040a18b5e 0x28613d80a109ce 0x84420687b50815)))) (q (q (q (w 0x235c45184130746 0x284283827b0382 0x28613d8c9b0d82 0x16bc309866511e5) (w 0x28613d80a11936 0x11144568a311415 0x1aa4239853f0c56 0x2e042d7883b0c26)) (q (w 0x32c43c387830dbe 0x2841f483e107ca 0x28ec3c240a184f6 0x22920e0c8d711ea) (w 0x84605283d71376 0x14fe39e87390a4a 0x1a4436083df1826 0x1aac58d466591f2))) (q (q (w 0x1e0e0ec8501163e 0x1e0a29fc3df0a7d 0x1b043328445088e 0x1a4429f85af0d12) (w 0x1daa222c27b11f2 0x1a442228b350422 0x24f41ef80a111f2 0x1cd429289a88423)) (q (w 0x11f2222c73d0e72 0x79c239875d1692 0xf941f0854f0a4a 0x1d9425d8b0483cf) (w 0x282c5ca856e8ccb 0x2c9c12a82d91672 0xe44332850f03da 0x28c40f380a507ae))))) (q (q (q (q (w 0x1a2430983e507be 0x1a442d786a90d3e 0x29448e41e791f2 0x1d843b987690adf) (w 0x9ec273844503ce 0x1a442d786a907be 0x79e35a866f11f2 0x16bc35481250889)) (q (w 0x79e13d81e709ce 0xf5c3b1839113b5 0x2cd43b584e7014a 0xf7c10881e70eb6) (w 0x20820f3c0a1127a 0x2840f3835b014a 0xd6e2a882d48423 0x11161298081044d))) (q (q (w 0x122425d84e50e69 0x2e04137872f1076 0x9ce399873d04e6 0x11f42808389144d) (w 0x16bc34484810f5a 0x11f61a2826b0dae 0x2b413981d90d9a 0x284360823704f6)) (q (w 0x12ec0b386f284e7 0x1cd413783451702 0x1fea137c7330e7a 0xe240ee81db1462) (w 0x22b43098423083e 0x12262d788d716e6 0x1b341a282d108f9 0xb44244872885a3)))) (q (q (q (w 0x8dc13984e704de 0x2840f38507015a 0x165a137c6d104f6 0x100c40a814901b6) (w 0x19c43288473106e 0xbc20c87bf1076 0x2c39884811702 0x36e399873d0e3a)) (q (w 0x76422382df0d99 0xf8436080db1826 0xba41c88a1307ca 0x2941eb83a307b6) (w 0x8440f3826f07be 0x3c206dc27b0142 0x1cc439a841911b6 0x2722108c1b90e7a))) (q (q (w 0x4f431582511416 0x28c4240883708e6 0x1d6420c887c84e7 0x49413942d18e9a) (w 0x1a24354866f05a2 0xf842d786b50c26 0xf7c1ed82e907ca 0xe145594273814a)) (q (w 0x1efc31d84ed0e96 0x84413987690eae 0xba41c880db09ce 0x2941eb83a307b6) (w 0x2840f3826f07be 0xd3c0a040db84f6 0x15d42348611035e 0x19bc2a785510a5e))))))) (q (q (q (q (q (q (w 0x1ad426c86130d52 0xf8436088dd0b5e 0x50620c875b07ca 0x153c2ba84a508c9) (w 0x1ad426c86a90cde 0x139c3b188dd0b5e 0x1d6c3a884190282 0xba406d87370ede)) (q (w 0xf5c1ed83910746 0x79c13783df014a 0x1b1a050c27b0142 0x2a944df40db84f6) (w 0xae4020813b02a6 0x83c0cd82a9056a 0x79e19e87408283 0x1b6437183970dd5))) (q (q (w 0x1d341cb875c8423 0xbcc53b426f8df6 0x9fc014898084e7 0xb5a014c9c30856) (w 0x104c2ea42d18bca 0x30943a642df8e5e 0x24dc16f43978e46 0x304c36042df91ae)) (q (w 0x111e13d8a8701b6 0x110c27d84a51329 0xf8424084070806 0xf7c1eb447387ca) (w 0x111e22386d088fb 0x1a4439889510a21 0x2da447c84130836 0x1cbc39a838508aa)))) (q (q (q (w 0x1bd439c84ed09ce 0xaa410781ed0e66 0x92c4b544898336 0x9544b245d5811e) (w 0x73c30985d505aa 0x17560cd87850b5e 0x12222f2c0a50d79 0xaec15a82b90baa)) (q (w 0x122613d819b0552 0xe2420a85b11029 0x24dc5b988d700be 0xf6c239887e8b63) (w 0x16c41ef847d0722 0x364047800f1876 0x1a2438e8c250f8e 0x1efc32885ab0b5e))) (q (q (w 0x89a239c6b50cde 0x2945be83db133a 0xb7c1ef83e90dbe 0x1ad433784730e62) (w 0xbc004856b0e66 0x18ac505878485bf 0xd143d682690776 0x16c40078396868b)) (q (w 0xd14391874d0f8e 0x2dcc46b83870712 0x1e7a239c7bf0b56 0x2ab22d8c08f014a) (w 0x23c0528cad0f12 0x94412a82d48bab 0xa6a332c837027a 0x30ec40a859700d6))))) (q (q (q (q (w 0xe5c3e380d9001e 0xba433287230e9a 0xf841f285d507b6 0x184c017847307be) (w 0x16b43df85ab0b5e 0xe5e35a866f0bee 0x104c1a281e7081d 0x2dcc46b83870712)) (q (w 0x115447241e7926e 0xe441d186e70dd6 0x103c2068321067e 0x16c4656843312aa) (w 0x1efc2d5808f014a 0x11ce47c86910cfa 0x11cc1ed82e90cc9 0x1ad433785af0c26))) (q (q (w 0x1de2379c3e907be 0x9cc3a0838f17ea 0x11f41ed839d05d2 0xf7c3798781014a) (w 0x196c31d839703ce 0x9ec16f85af0f7e 0x111c05084890372 0x184c33786648143)) (q (w 0xd120f3c5af0d6a 0x2dcc46b83870712 0xf6c17481e685bf 0x1b3416f83df192e) (w 0x284060827b0d8e 0x9543c7800a8143 0x16bc30986c705aa 0x267422241e784f6)))) (q (q (q (w 0x29c509847d07b6 0x1b1c16f83df0016 0x79c36686b50cde 0x1cc2050c0a104f6) (w 0xb7e46b81e798c2 0x1cba1a2c12512c1 0x10cc2064397824a 0x111e0928732888b)) (q (w 0x284244c27b150d 0x13c5d440a18da2 0x73c0e682510ccb 0x54c26b878504aa) (w 0x1b52379c19b1386 0x8745a440a18142 0x30ec4818389075e 0x2ee45d982d511ae))) (q (q (w 0x184c20d812b019e 0x1ca63df86510b5e 0x194446b88f70805 0x1d764aa808f0f7e) (w 0xeac17183bf1625 0x1bce3798aa6877f 0x23c25c88bd1125 0x1bdc1928a830956)) (q (w 0x2a9c380845509be 0x1c023b2c4130836 0xfa406482110ade 0x1d9446b875d07be) (w 0x2c0433786930cfa 0x1b0435a88f904de 0x106c37986f48423 0x1c042b786fc84df)))))) (q (q (q (q (q (w 0xfa406486d90df6 0x9bc46b875d07be 0x136c35a866f0d26 0x28413d84db0422) (w 0x18b415d86d68423 0x11542f2889284df 0xf7c35a86930cde 0x317430787688bcb)) (q (w 0xfa42d786a90bca 0x9bc36986cd0576 0x14fc36f42118422 0x136c108426f87d2) (w 0x32f44aa42118142 0x208426f808f1506 0xaa415d819b0d82 0x284108820f0792))) (q (q (w 0x264400542118d96 0x28427082110a7f 0x155424281c08423 0x1ad43c885251462) (w 0x1b022f2c5af0c26 0x137c3df85ab0c5e 0xefc441460f811e 0x1b6626d80a0877f)) (q (w 0x1cd2379c62d0dad 0x9a451d47659226 0x162c314869d0f0a 0x28438e84df0e3e) (w 0x10543df87e50d82 0x1de613d88d7082e 0x1e0e5e68bef0e85 0x183c26f88a503da)))) (q (q (q (w 0x1efc2d580a10ef2 0x2aca307c2110d82 0x137c38f88db0886 0x1de63df863b0e4a) (w 0xba43bc84df0f05 0x22941ed839103da 0x2841ef85d508fa 0x84436087bf0b56)) (q (w 0x84605084e10c1e 0x18a42a88a3b05b1 0x23743d2834b0ae6 0x1aa430984191462) (w 0xd2e1f283e10b5e 0x84636586d90421 0x28c435583e517b1 0x16bc30985e5115a))) (q (q (w 0x154447a85728bcb 0x22b451882d51476 0xf942d786a90c26 0x18a626d87348c1f) (w 0x7023c1c9b31575 0x1ea43c185550616 0x1e140ea81d10d3e 0x16bc30982d504d2)) (q (w 0x1dcc5ee87688383 0xaa40f681c10ec2 0x103c1c8833d0092 0x1ad42098693081a) (w 0x84429f86c111ae 0x136c05084e101b6 0x26cc3a341c18142 0x12415481ed0a1e))))) (q (q (q (q (w 0x103420783911046 0x1a4c35485730826 0x32c2185c5af0d6a 0x1d843b987690ade) (w 0x7440ea85510616 0x264429f878505aa 0x1ad4309866f0d26 0x36c10886c10b5e)) (q (w 0x224a06dc1c107be 0x70622a866f0d26 0x136c05084e101b5 0xb439a40db8142) (w 0x136c20986930cfa 0x1ce446b86b511f2 0x1a9c287430b8e66 0xe7417383030da6))) (q (q (w 0xaa40f6878503a2 0x9a4135800b0092 0x219434e83910d0e 0xd44349840d081e) (w 0x235c3d486b50826 0x84406d86c10616 0x28426d827b0142 0x2940e086b48adf)) (q (w 0x1ccc39c86df0c52 0x2c9c37341c187be 0x2764287845503da 0x184c16a82550aa2) (w 0x1a9e35a86930b5e 0x1b4c35380290f01 0x103c1c883c10866 0x136c1f483df0822)))) (q (q (q (w 0x10341c88b328053 0x2bcc1bd85048d4f 0x104c204857d0f4a 0xb540e785510d4e) (w 0x12415481ed0f0a 0x1ad430986930052 0x70429f84df0b5e 0x9ec2b783df07d2)) (q (w 0x138405080db0422 0xcfc3fe40298142 0xe444ec84550e6a 0x235c209840d081e) (w 0x1ce439e826f0a4a 0x12639986b50d26 0x1baa06dc26d1231 0x36c37786e50bca))) (q (q (w 0xcf4443808f014a 0x1b0410880490012 0x103c3fe827b0052 0x84446b8413081a) (w 0x7061ad857281b7 0x27641ed854f1419 0x1da43778455014a 0x104c0e087610ee6)) (q (w 0xf7c208840f0722 0x19bc2d786a90c26 0x21ac3b441c18d6a 0x183c3b087730452) (w 0x23e433e81c10642 0x2b8420841c187d2 0x702137c3df0622 0x12436080db09b6)))))))))) (q (q (q (q (w 0x9ec05082110052 0x1b9a024c0a109c2 0xb637286eb005a 0xb40528669110d) (w 0x104c206869d04da 0x1a4c108830b11ae 0x136c47c867d0d6a 0x9ec01480a10092)) (q (w 0x2942398780805b 0xf7c188800b110e 0x11f421985b081b7 0xfa406d41c1881a) (w 0x8440248029005a 0x2a014c0a109c2 0x1f4c014402d8792 0x21ec4eb40498422))) (q (q (w 0x24d2016c02d0752 0x9bc2d8845d085a 0xf7c2d583a307ae 0xa401688d70f7e) (w 0xb602484130422 0x22e426d80451359 0xe8c0e040db841e 0x104c3df88d70b56)) (q (w 0xb405080db0092 0x28427082110052 0xb62ea847c8053 0x30464b84df077d) (w 0x1a72024c0290142 0x37c13d82df0f62 0xa4024807d00ee 0x1dc03f83d681b7)))) (q (q (q (w 0x36c1ef80290092 0x2292024c029090e 0x325c44340db89c2 0x229206fc4e10182) (w 0xa406f807d00ee 0x12605084e10092 0x127428281e9165d 0x236a06fc36505ce)) (q (w 0x2aac65186e70836 0xdec3d483e9155a 0x36c09d80a501be 0x50415c857909be) (w 0x38c11a887b1102 0x1fc0058047007e 0x234433186b70722 0xa4050827b041e))) (q (q (w 0x2fa01fc45d0092 0x94464e83ef02e2 0x9b426880fd01f2 0x151c34e857f04aa) (w 0x325c45288830eca 0x172420980ef09be 0x1b0406085f711ae 0xfc36586f30142)) (w 0x37e024827b0052 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(15,101167351849095),(16,6899911046515666509959),(20,614087779472378416523692154912),(21,106115154051119),(22,708176663915779898577106182176),(24,7505115550093248009750285254524978),(31,41210814522697957979247662244161331232),(34,133605361016971),(36,614091407983961807729107869728),(48,13825851535),(49,1657386792527913033),(51,4612095889977903415318),(58,114856808282398597606768730),(70,131953072807985),(77,1992356458997280227334),(78,12953542689),(80,9150666050926625734784),(97,224852074258438),(98,1841985993033531402),(109,8892366572059559641222),(110,27202970889757340920266758),(111,337598992569941670556738988096213679276064),(112,1094495670428213395),(118,131954280636463),(119,119859250954395),(120,105558351282222),(123,7017996001001086570290467074949138),(125,75264635363109005356892328),(129,5111783787408652625982233968566452),(149,4362469405),(153,222104838832168),(160,9335146978823103701131),(161,13208413748962376736809),(182,72542670448849852262834336),(189,136905573990569),(201,32038452901873012317683722),(203,102815948431406),(207,626468692609219500911581560987),(209,124806113878154),(210,70729023428980979499384970),(211,12080971821),(214,47189460052425859838996917693020610586),(225,11142099159290017587238),(242,626471715551056930027127570625),(243,981890282352779328),(245,129205569773696),(257,34456525915544701768908806),(268,9298280515572252205233),(271,921139219441970303187357958226),(272,1116992773347090489),(274,15532680958410100195348),(275,8929061901822569136274),(276,9298212957725321977899),(277,927824544956538912),(281,14832279698),(306,1116998270905163831),(312,36269877760486248263516184),(313,9335038906177552965786),(314,133602945179801),(317,136352395354240),(322,106115288506521),(360,38688024520596339288227872),(376,100957333674368742474727496),(381,127008090218646),(382,9298280542513239957673),(383,127008090022023),(391,133605361328329),(395,4169378535257940426774),(398,128104380047494),(401,27506161805062804009533446),(403,409860004502568982),(405,1558304301049856011),(406,32039412254177976394006534),(408,986404880519880904),(418,12886179873),(419,8966135552648190288023),(421,2596457950850598910963371794096160),(426,34155253821948813988233265),(442,14631256091),(454,16107839694),(455,1585329197416046624),(457,856689267197407851383156326406),(459,113262583201825),(461,1522279352187379730),(463,8966153566498688975048),(476,12323397901226233946126),(478,32342160285471891928621070),(482,11806425149669892284448),(486,990912328639307915),(492,118761349890119),(501,4427619444241717592088),(503,14564294809),(505,133605361385670),(507,136903761952921),(526,1032515441575166157706720682010),(528,224306613780509),(533,139103053766856),(542,138553297944732),(543,4169432585602442068000),(546,1139531116342124698),(547,126456722931745),(566,1135026965348057115),(571,72543149811958446926594070),(573,1711436585663037469),(579,120409073868934),(580,136351723814945),(582,36271648864101102147436584),(583,297139463225581012236298698758),(601,75264118642582117221253288),(610,1585333595462557769),(611,9187568552321285021865),(612,33853944816841031007174696),(619,532536),(620,8389558363),(636,38690090848689112069111840),(641,4722929496602325114972),(644,114852675792885822756905011),(650,599232500034174211926862971030),(662,34155548960842945191600160),(665,297140974715081595626671513649),(666,316950131222090942203143323680),(667,921139219441970303187357696050),(669,1121529913046376658),(670,1121529913448792245),(672,70372703944730),(676,9335174031210079256727),(681,911162559004888571988586995760),(685,190769227186202),(686,1288149352677900310),(691,1121523865061097589),(694,981886977240703003),(704,3473536),(709,1585333594590093344),(715,213856219643910),(716,13651153631026661179442),(717,216055242899462),(718,218254266155014),(719,213308745809960),(720,222652312666118),(721,224851335921670),(722,224853617901608),(723,3449143),(724,316946806048744554688024018976),(725,3514655),(726,3547451),(727,3383424),(730,136343804387383),(731,19646963250823611354791942),(732,3416349),(733,3514653),(734,3547421),(735,3383583),(737,2066283061724913516558),(738,10552519480646496944150),(739,70370891874318),(740,3547423),(741,216057524879400),(742,218256548134952),(743,220455571390504),(744,15385107005820423782420),(745,216059672625224),(746,708176663915671810534634364960),(747,3186983),(750,3350823),(751,3186987),(752,576522880885055520),(755,576486593645559822),(756,3547439),(758,4132304886632685076520),(759,3186995),(762,3350835),(763,3539072),(764,3187043),(765,3383607),(766,208915598835803),(767,1292563332980850710),(768,3547447),(769,1035930179346415643),(770,563012083009585200),(771,3383611),(772,3416379),(773,1418697662014439474),(776,1441220604597829680),(778,3121473),(782,3547457),(783,3187015),(784,3099395317538511470598),(785,218258695880776),(786,3285329),(787,3318099),(788,132504036917312),(789,224306009833544),(790,68725584363552),(791,86446239810705904330080278),(793,3187019),(795,3383631),(796,3481935),(797,3514703),(799,68725584298016),(800,3187027),(802,837771247530205330),(804,1414189110826254383),(805,3383643),(806,2842911),(807,60147454136610015368790030),(808,3514715),(810,37480131907821365445066780),(812,70377133736044),(815,4464634540574997348384),(817,1099011914909311159),(818,83022725513248),(821,8195009592078595304595239553302568),(823,3449191),(824,3481959),(829,3383659),(830,3416427),(831,32342381650910975959195695),(834,37480832969660159670714408),(835,1053958323832209555),(837,1035925232752582790),(838,1292603467705745440),(839,12416549031),(840,3416435),(841,3449203),(844,576510785988304918),(845,15385998821355812511803),(846,70373106712608),(848,193519952724033),(849,111229809057301859507437616),(850,8892199937223676919961),(853,68727597850716),(854,133605831188693),(855,62128581705807),(856,623996742166783319305625198748),(857,576529479565672540),(858,3440768),(859,133605831123122),(860,70370891841550),(861,184170345349134),(876,9150643532928488882304),(886,1288072927291637782),(899,2629943),(900,9150639005139001606187),(916,38689795601692096127565853),(942,576511335945469978),(952,1892398),(955,1925166),(956,4888640126638211518579566480769082),(957,9335174031760506552529),(958,84122774159498),(959,2629919),(960,1117019161626460249),(962,70373106647072),(964,1288079525166710806),(965,86447346669393527330840598),(966,1058448728246075526),(969,3088705),(970,1117012018828288152),(971,3383599),(972,106115154428032),(973,1035947773545725979),(974,869297544702091432),(976,576527280542253112),(977,8966176068551625236614),(978,70374918848544),(979,828762948696621190),(980,70374650413088),(981,4722884455657577693222),(982,544999334170386520),(983,1058466873409683663),(985,576522881690370096),(987,37480722275689318188646449),(988,11142297321521979711530),(989,14496096279),(990,114857251004273410274369643),(991,3506304),(992,2351232),(993,101167351095319),(994,112163474841735),(995,1288079525166710798),(996,1288079525569585166),(997,8855198355534348337206),(998,11142315338119512449038),(999,1094477525801844870),(1000,11437526296992653131814),(1001,133605428519066),(1002,14027399318),(1003,869295345477492864),(1004,837771247731761298),(1005,2629947),(1006,136904768422041),(1007,4722659243235851026446),(1008,864759302471499804),(1009,106115288629401),(1010,3514721),(1011,1022612225890252600466632581146),(1012,1085473625417785504),(1013,16980123816),(1014,707150362641645626),(1015,102814874558598),(1016,8929061902373466005673),(1017,1121523315305357481),(1018,2580767),(1019,119859653386330),(1020,4612208486017445404701),(1021,3099395317540793450536),(1023,1139531116141191322),(1024,3481903),(1025,38688024556625686398550030),(1026,1396217593001721878),(1027,172635338530842),(1028,4722830383871055749134),(1029,111834973357709642949214290),(1030,3416445),(1031,136905573728409),(1032,9187573042176412975271),(1033,106114953126063),(1034,213310893555784),(1035,869296444988956825),(1036,1139547611231617208),(1037,2892079),(1038,414379548592177184),(1039,842267148361449518),(1040,73450729886136376067539078),(1042,1139547611231699122),(1043,2892111),(1044,38688873214956512068501518),(1045,3416411),(1046,136352327803005),(1047,1139547611231748312),(1048,136352327802993),(1049,2744607),(1050,16644571265),(1051,13208413754460270542886),(1052,16644964481),(1053,3481969),(1054,8634062630277010899082),(1055,8486484158686758821927),(1056,940872213068905544127873450024),(1057,4722929499349694554144),(1058,8633918497494601515146),(1059,15436898479),(1060,1918659564040838266886),(1061,32340684347767820887670790),(1062,11142315338119445266446),(1063,9150639008432972570679),(1064,38688024520596339288178702),(1065,12550733981),(1066,38688024570136484945068058),(1067,8929264569304701395113),(1068,8929066404872709161106),(1069,972892978635948166),(1070,13208332681418425950255),(1071,133605428519114),(1072,990912328639144083),(1073,3481963),(1074,9335169527061703000269),(1075,1414193508872806426),(1076,102266796662930),(1078,70372704010282),(1079,11437445227251558137903),(1080,186372858675272),(1081,9298086821201158496334),(1082,172627285393437),(1083,7416487435123968778406),(1084,747786514375157185341655736334),(1085,16645005533),(1086,1711436585461702748),(1088,9298276039463032750258),(1089,1035943376841785478),(1090,133605361270938),(1091,599232499111764944048062873734),(1092,972894081637777558),(1093,14094229639),(1094,121510129402006),(1095,936862535503896711),(1096,115462613680263),(1098,1090000867967975594),(1099,623997044361407791259610415304),(1100,8634112159971199967296),(1101,1040450275407134870),(1102,9187577558973267247304),(1103,9335151511563212128460),(1104,1914056233065988110),(1107,1859759),(1108,17833685210871661313736710),(1109,138555110105300),(1110,68723839205408),(1111,134156727500975),(1112,69955552220664109067963232467118645286),(1113,1094477526070509718),(1114,136905573081145),(1115,7261870236196289693586831184281622),(1116,1094477526070542490),(1117,1288149344155074582),(1119,1121530462131003561),(1120,16913006721),(1121,133605361385622),(1122,1139539913039519898),(1123,2842752),(1124,576486593377075211),(1125,14094508182),(1126,1040450275407184076),(1127,120410617782426),(1128,1094498968359362743),(1129,12765628834750780792861),(1130,563016481593032760),(1131,70374918914080),(1132,576511335945879578),(1133,4722848418613416312911),(1134,68725584314442),(1135,8634067138824709456076),(1136,15906275496),(1137,1441220604597829664),(1138,7505387856700126030729720984199195),(1139,13356005721448725102666),(1140,4722762843619466625038),(1141,1288061931168702486),(1142,1121529362753642697),(1143,139104932995265),(1144,1657386792527921231),(1146,222659493994568),(1147,10067058771),(1148,3408000),(1149,576529477686001693),(1150,896342341883292443312474710090),(1151,133597307232307),(1152,128650578813027),(1153,70372704010266),(1154,576493191252230170),(1155,576491542320398358),(1156,14497235079),(1157,50583440990233),(1158,1035946675645563080),(1159,623996742240588306150480822446),(1160,8486331036855090659496),(1162,136901614297260),(1163,13208413754460270772294),(1165,1094498966614499475),(1167,1121530463808970968),(1168,1139547611231781084),(1169,75264598406563314047271062),(1170,11585037213481465954351),(1171,76473745663680668939780273),(1172,1080992019110232231),(1173,1711502557166149724),(1174,1558296054712582203),(1175,827043686533867342118183862342),(1176,1058466873409683661),(1177,4206335084793312657414),(1178,9298276039463033012434),(1179,576522880616620064),(1180,36272091640008665385730100),(1181,891425031574052344718489616454),(1183,986403780672577675),(1184,576496490189815840),(1185,8929093428670369226921),(1186,127008090243279),(1187,1116992769119141913),(1188,96718234826095207838384153),(1189,76473745663680668939780263),(1190,11585361481452877209647),(1191,134156726722611),(1193,127007687098503),(1194,70370891874326),(1195,842273747645841542),(1196,70377133736028),(1197,100617260753031),(1198,2878016373705731555334),(1199,1666466560019808338),(1201,12953387165),(1203,309517956997911143298609086504),(1204,563012083009781840),(1206,76473745650166570851860680),(1207,9335174027361318961352),(1208,14496743507),(1209,1558314196654506013),(1210,1765467133854670854),(1211,7383693401798483610300883088785451),(1212,409875948964806685),(1213,4206235996809310306322),(1214,869295894897696928),(1215,139103053611165),(1217,175926222979097),(1218,1089990971088339142),(1219,1842015679511912458),(1220,833266548458487961),(1221,118760544854169),(1223,1378133375638200343),(1225,127007687368839),(1226,61147003124512628533347499552801423432),(1227,14496743495),(1228,1630361895557636173),(1229,1099011915244781735),(1231,1445725855304843296),(1233,1094495119531548811),(1234,1058466873409495179),(1235,927843781712404495),(1237,30829305680793252013359110),(1238,76473192009122789901680778),(1239,4722780858017976107030),(1240,10268893322),(1243,14496194583),(1244,1666466566462398514),(1246,120960977158219),(1247,1094477526137757862),(1248,139100771745960),(1249,16980074664),(1250,121510733349021),(1251,1139544862318362829),(1253,16711885004),(1255,9298280542513911234761),(1257,1121523865061171353),(1258,626472924366146514227314466984),(1259,1099011913835569335),(1260,576524531696156754),(1262,16443654365),(1263,1121523865061089449),(1264,1121523315305275561),(1266,139100301885597),(1267,842273747646120104),(1268,8523238036351483216022),(1269,9335174031209408135340),(1270,1288059731944095769),(1271,130306826453197),(1272,1139547611231641817),(1273,76473745663681217957617864),(1274,1121529911972421813),(1275,1062978718233084003),(1278,9335174029561080512725),(1280,1121523865060548665),(1281,8929066404873044705419),(1283,7261360160768925166130698052501575),(1284,995415378108162204),(1285,1842034374364004401),(1289,133605159788691),(1290,136905506963669),(1291,2877899250978160459782),(1292,3506241),(1293,13355924648406880313355),(1294,1089990971155439762),(1295,1121523315305160857),(1296,106115422847144),(1297,1135041812513890484),(1300,12765561280206010277917),(1301,118761148563591),(1302,842273192118280246),(1303,224854087524358),(1304,11806479223652350337056),(1305,114859759342597481028821024),(1306,1747432393037717551),(1307,222657211752454),(1308,11806492703664101392409),(1309,1819489987075645487),(1310,102816485294234),(1312,1121529913046163637),(1316,1288079523354746894),(1317,1589876230168379424),(1318,1139531116342476954),(1319,1135012671227527324),(1320,8966135548799832473746),(1321,14020102025498824892461),(1322,8486488675484553076870),(1323,133605831172274),(1324,133605831172277),(1325,8966135553747634798738),(1326,562985691509047338),(1327,117111881121927),(1328,73147133372170714242826386),(1329,127007821758663),(1330,31131758528153741401669642),(1331,1878064824006098994),(1332,576487143736950822),(1333,11437499272096421175334),(1334,15638012054),(1335,10067058759),(1337,13651396827605965365330),(1342,13651113095330943262770),(1343,9335174031210079281335),(1344,13824811023),(1345,576504186167099414),(1346,9298140903427403153440),(1347,1572897),(1348,11437765008663691845682),(1349,134156727894235),(1350,927843788289327131),(1351,1080966175620202523),(1352,12987084357369210339357),(1353,1135039056150757441),(1354,1504264403250921486),(1355,238046415110158),(1356,927847080649941007),(1357,17531121683048928624328710),(1361,139104597278893),(1362,833262149740863630),(1363,138553096110173),(1365,1116978479696125980),(1367,106114953052317),(1369,12322906976431257542726),(1370,8966153560996902494342),(1371,102816418168989),(1372,1121530463204679852),(1373,9298248997517256466510),(1376,1974499),(1377,9298276039463033053394),(1378,8486321992267675230262),(1380,1080992019110371495),(1381,9187577558973266985127),(1384,1058466873409249419),(1386,4722848418062922276878),(1388,8892393620597372297385),(1389,12765628834750780792858),(1390,599232500292505204447992463560),(1391,13355929156955920621615),(1393,16913465473),(1398,9298212923638247186507),(1399,1103483076057931942),(1401,1049465171511754958),(1402,8929061902373466046630),(1403,824257699600760999),(1404,7969822195093433688199),(1405,136903292166328),(1407,1080977172481056822),(1409,73448811159008440918695962),(1411,73146875099735434166681735),(1412,13208386729564038815782),(1413,1974318),(1418,9298262511619103187123),(1419,75264635363083714307678375),(1420,75264635363083714307678358),(1424,9150639029324163661929),(1425,12765628834200420999194),(1426,13355924648408021327914),(1427,101167352135833),(1428,76171477315281164759933111),(1432,1135041812513841332),(1434,9298249016208954138736),(1435,9150404784419448447030),(1437,133605361385607),(1438,990912328102273181),(1439,1058466323049701515),(1440,114857140314817162126532700),(1441,6899906535768945041562),(1442,1121523863517585497),(1443,1094477526137757831),(1445,120410617364555),(1446,101167352135827),(1448,101167352037511),(1449,9298280542513306992820),(1452,11437499272096421175318),(1453,616567892008974100318041473176),(1454,8486430115490425069607),(1455,126447528566823),(1456,126456051392551),(1457,119857236893723),(1458,10552519480646496944142),(1459,579421830598376856809151660046),(1460,66526628151328),(1461,1139547611231748280),(1463,11142887295272121319438),(1464,66526627758105),(1465,66526359715872),(1466,8486186851289478258711),(1467,15385066493217537122333),(1468,1932094271880691726),(1469,9150620988537844391975),(1470,133605360877718),(1471,133606300934345),(1473,11806492730053185888288),(1474,1819518574713471015),(1475,1121502422369714342),(1476,136355549028417),(1477,109412398870107956040917039),(1478,4464621008333423632416),(1479,3394610777814538207258),(1480,222109000056931),(1482,224308761436232),(1483,747804643539490373091471999016),(1484,10847144907794660253719),(1485,1842038771873669164),(1486,1914089222441812010),(1488,37783396483989686670753832),(1489,8117553794560386285702),(1490,213858971246598),(1491,1121530463808970936),(1494,869291495844454553),(1495,1121529912375124149),(1496,213858702778378),(1497,1558295504352665629),(1498,2877899264722257174534),(1499,13872496542763753201720),(1501,891425031574052344718489354278),(1502,13097454030553205587974),(1503,11437526291494759424041),(1504,767614100285683728870908674075),(1505,2029376059480614297610),(1506,2176950012070290743302),(1507,2176963526717933445159),(1510,576519580135342127),(1511,222654258888719),(1512,1918673077040220094479),(1514,1842015682263474191),(1517,623997044361407791257462661287),(1520,576519582752784426),(1521,4722884455657577725994),(1522,1010267275345448851108805279782),(1523,7261399777570449922909246547361830),(1524,12282405030),(1525,33853944816841031007215656),(1526,563012080190742560),(1527,10551947481162623344672),(1528,2398310943704054120463),(1531,1950129011758071840),(1532,76169411027718040785748122),(1533,16913219677),(1534,14314966166514163875880),(1535,27203745788116975902408719),(1536,626472924366146531820909822121),(1537,62266764043574415167062038),(1538,1585399016404410400),(1539,2064513),(1541,16106790991),(1542,16107814993),(1543,78623671582742),(1545,62126769430560),(1546,1572993),(1548,136351656190009),(1549,8043645175990665609248),(1550,200662080110598),(1551,25390246441301327309316143),(1552,1747463181846544456),(1553,1950108668578209806),(1554,576510784042172438),(1556,98414881103898),(1557,8043708243427744768027),(1559,576519580135317530),(1560,4612095881731566329888),(1561,19647221518752543628550150),(1562,53175245572228331539964286925090848782),(1563,1059715361652855651248168452111),(1564,1121528813870317752),(1565,576510785250131994),(1568,837769592356388891),(1569,4362469408),(1570,198465539989514),(1571,19647073944799953952104458),(1572,623997043402050974995499638963),(1573,576523978181894170),(1574,8633778838071021232156),(1575,13825851407),(1576,10469515297),(1577,1121529912375025817),(1578,8855491110951476633678),(1579,9150512902143969075257),(1580,1121530463137374361),(1581,927827290380312609),(1582,1135035763588415581),(1583,9003105606937009922230),(1585,108203104088588605979025455),(1586,1288061931168702478),(1588,8633945489401927565418),(1589,136904768495769),(1590,86446239810705911645421615),(1591,1139547610560651457),(1592,128655343083563),(1593,1277985),(1594,2031745),(1597,16913399937),(1598,8855491099955487432747),(1601,8043483048053347450894),(1604,1966209),(1606,12953387041),(1610,121506504900696),(1612,1080969473886650401),(1613,12886147105),(1615,1245217),(1616,10470228001),(1619,10552519438315299397664),(1621,1117012566838542363),(1625,1135043456009175133),(1626,1135020366264770638),(1627,1135039057962598493),(1631,871584749913088801013112733728),(1632,9298240005716868702286),(1633,927827295346475041),(1634,1080949682677350433),(1635,1089973376754573478),(1636,940910601039015841513018720334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572718,get4 s2572718 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572718 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4406d8c290ef1 0xf7c1ed82e9005a 0x17dc2e485d50142 0xfc36580290182) (w 0xfe05084e101be 0x1f603e807f0a41 0xfa4555812b0dbd 0x141405281cf11ae)) (q (w 0x15dc4468b7f061e 0x1ac4209842f0856 0x2c02380e50816 0x9ec1d18a8b11a2) (w 0x117401f807d0142 0xa636c80290092 0xa201fc12d0d79 0x12636a80298912))) (q (q (w 0x25b203fc6090d35 0x2ca45a340db8ffe 0x39601283da81bf 0x1c52f83ab1121) (w 0x7060cd82a882e3 0x29520f4c3370815 0x3ac2074211814e 0x7a446f426f866e)) (q (w 0xb7e42d840c83d3 0x165a185c1470fa1 0x1afa065c0cb019a 0xc2c3ad40cd824e) (w 0x30ac14e41278e2e 0xc3e53183f28617 0x1c32066c0cd0d79 0x2b6c3ab426584ca)))) (q (q (q (w 0xd02188c7690e96 0x1d43a7435b86b2 0x20ac188840300eb 0x36420143a9901a) (w 0xf263c4864d077f 0x20221f4c8c7077d 0x11ce38a875900ba 0x1cc223ec1250e69)) (q (w 0x17843a84489824a 0x1bd408d86de893b 0x16bc354887c8237 0x30a458144d18b0a) (w 0x98430e82d48a7f 0xb8c21c45478bee 0x23fc200454f85c2 0xc940c586490962))) (q (q (w 0x12c633d864b0c0e 0x2e3a2b7c39111b5 0x15bc4864577864a 0x51c2f345b18e96) (w 0x179612a8b408bab 0x156e06c855b077d 0x14fa1f4c39107d1 0x1b2c2c380d90826)) (q (w 0x179e24d89de8a7f 0xe3a29fc53f0dad 0xe9c10a46078cba 0x1b840918cbe8c1f) (w 0x19a6495889c8c9b 0xa543b18c7d0aed 0xedc1c089388cf7 0x1a9e03c86448d37))))) (q (q (q (q (w 0x1cda358c0610095 0x170236cc5850b12 0x11bc28d46eb80fe 0x253428e46f38ac2) (w 0x19fc32984530b5a 0x19fe06c832515b6 0x1b02379c6f307a9 0xe143a8473992b6)) (q (w 0x1abc3a847478e7e 0x1abc09186e88ecb 0xa2c4be412391ae 0xaf4160813b0ee7) (w 0xc944734779825e 0x11742b789348f07 0x28a437e456f8ed2 0x1e1e47c882b11b6))) (q (q (w 0xe441eb808f0b89 0x17163df85ab0f0e 0x1e1e4188b890e6d 0x1b8217cc2f90f89) (w 0xe145b4478f9216 0x1cfc5d986f68f23 0x20d41cb875c8f3f 0xd142e247b181b2)) (q (w 0x1ec641a87b10b8b 0x2d8c3d88c2f0e9d 0x20d420984e10d82 0xe5c39487448f63) (w 0x1ca641a872f0dee 0x171639488350b89 0xd142e2849d0e7d 0x127641a84130f62)))) (q (q (q (w 0xf5c52880790a41 0xefc1c8802d0b8b 0x16ac46b84dd08ba 0x104c47c87bf1056) (w 0x1712016c835052a 0x1ca61c883d7014a 0xb63658a870059 0x2334052845d0b89)) (q (w 0x32fc1df839107ae 0x23e43df882b0fca 0x10d421b8413052a 0xfa446647b18a7e) (w 0x10d421b88350826 0xefc3948c9a87d3 0x117414a88f91056 0x14fc20987b107d2))) (q (q (w 0xfa6016849d106a 0x1d543a884890f21 0x104c01683e90e7e 0x25ec03688ea805b) (w 0xda45b243e98dee 0x30ec18483af07d2 0xefc202844f089a 0x1efc41585ab0fca)) (q (w 0xefa1f4c0d911f2 0xb84504443592e2 0x1b41b4832c8913 0x24b461d8037001e) (w 0x36461287c7077e 0x1efc3d285ab0ca2 0xb420988350946 0x1edc280402d8d96)))))) (q (q (q (q (q (w 0x1abc24083e111e2 0x1bfc37d84c5070a 0x1944514879f0e06 0x16bc3df865b0d12) (w 0x12760ec82d2865b 0x2a016ca870059 0xa4c17f84eb0d62 0x2d8c4d7429386c6)) (q (w 0x23c60683c90fee 0x1f64412846f07b6 0xb240d882930506 0xe9c1e0843b045e) (w 0x5ec24886f30722 0x14e42b0881906b6 0x14fc01680ef0826 0x2a045b340ef852a))) (q (q (w 0x14740f684e10d82 0x14e4077845d113a 0xd1429f802d0912 0x14741d3864481df) (w 0x124c536845d15e6 0x206414a80ef12fe 0x14fc01685390ac2 0x122426d889c81df)) (q (w 0x1cda149c4e30a72 0xf22164c5910b2a 0x14b43bb42ff811e 0xbfc39f87310ea2) (w 0xa244f242ff84aa 0x126453682ff1936 0x2bcc1c8829312fe 0x206420980ef09c6)))) (q (q (q (w 0xb429c856102f6 0x16343e0402d8a7e 0x3be14a875518da 0x3be077850707d1) (w 0x16343a4867f18d1 0x3be63980ee8527 0xa4e2c682930ea9 0x15ac15f821504f6)) (q (w 0x146c1d3851d09e2 0x138436084dd08ba 0x104c29f802d052a 0x1b3c0c5829e842b) (w 0x36420186530b5a 0x3be20980ee853f 0x13ac486860f115d 0x20e413d80ef0d82))) (q (q (w 0xb410a82bf052a 0x183c28d40ef8a7e 0x856275845d115e 0x14fc162848901dd) (w 0x16343a440ef805a 0xa542c6870885ff 0x3be43d80ee86b7 0xd2436588390659)) (q (w 0x24341c883c10876 0x104c26d848909c6 0x14fc07784a30ad6 0x3be29f802d058a) (w 0x1faa196c0d90535 0xb4077853902f6 0x316c397402d8a7e 0xf7c1a288d681df))))) (q (q (q (q (w 0xd8e209802d106a 0x235a1e4c78f0e5d 0x20d41f783df1936 0xb429f84370826) (w 0x7644bc436386c6 0xfa639a86fd0ec6 0x11be01683df1929 0x1c0c3b380cf0aed)) (q (w 0x11bc2c6835b05fe 0x1bfa1adc41309c2 0x47c37b846f8d5e 0xd6c248c83911ae) (w 0xd6e01683df0826 0xf7c2098c9f11ad 0x13140f28292898b 0x104c1fd87950636))) (q (q (w 0x13c401683c70ad6 0xd8c29f84e10d82 0xd6c29f843707de 0x48c32641e5805a) (w 0xa4e41c87bf0fca 0xd6c21b83ef03ca 0x14fc01683df0826 0x104c26d849083cb)) (q (w 0xd6e0f2802d07be 0x10dc26d83ef0525 0x14fc20981e506b6 0x796365802d07be) (w 0xe44270829f0d81 0x1174412851b03da 0x14fc29c841309ba 0x12c4185429383ca)))) (q (q (q (w 0x62c333865b0b5a 0x3bc1c28c98853f 0x3be164844d0892 0x100a185c29f07d1) (w 0x16b406c832d129e 0xcb632d864b0cce 0x28a42008c4d0f3d 0x13ac22e851b0722)) (q (w 0x196c325830b0d82 0xfd41ef829301de 0x14fc01681e50a72 0xa7c22642938826) (w 0x1f9a185c7431986 0xa7c37e835b819e 0xe14662429f8cb6 0xc2e185844d0892))) (q (q (w 0x1d1437f80cf0cf5 0xa7e14f830b0b22 0xc2e22e85491631 0xafc10a84eb04fa) (w 0xa7c360853911de 0xa54209829311de 0x14fc29c83f507be 0x1b0210ac02d03ca)) (q (w 0x172414a84e118da 0x4a43fb844d0cce 0x1b8c20983df0df2 0xa4e01681e507ea) (w 0x76436084eb0615 0x97c38882930ea2 0x199c30e898304aa 0x1cc43fb881d089a))))))) (q (q (q (q (q (q (w 0x14fc29c83df0826 0xfd437186f90252 0xa7e01681e5042a 0x1cfc14f88ef0ec9) (w 0xb41ef8413042a 0x14fc4bf853f03ca 0x85601681e507e2 0xa7e61587e70ded)) (q (w 0xf7c26d832d01dd 0x112a185c3f50a72 0xd6c237432d981a 0x3284196429f853e) (w 0xc2c477829f0cb6 0xa7e1fa853907be 0x20743a881d90eed 0x4a41ef87310526))) (q (q (w 0xa7c1fa86e30df2 0x794209853f042a 0x32c07a4293805a 0x1734497808705da) (w 0x132c34086830c66 0x11fc478843f035e 0x2dac2de86371076 0xa34333865b0cc2)) (q (w 0x4ec1c2838f02c2 0x23bc16182bf0ea2 0x1be43a681290526 0xd2414f873f0dc6) (w 0x15ac20984e30876 0x7941fa853f078e 0x25fc10a84a3005a 0x14fc01681e507e2)))) (q (q (q (w 0x1dd42c7873c805b 0x83c4874087905a 0x2ddc47c40cb8cc6 0x1cbc39a86f501eb) (w 0x336066811a8253 0x236c33e852311f9 0x46e19288f90a06 0x20820f2c02d0d89)) (q (w 0x1da2072c8b301ca 0x8563a5870511a6 0x1bda149c5b10ed1 0x25cc37e429f92e6) (w 0xa7e200829f064a 0x2e0a185ca490ded 0x1754386432d8c2a 0x21121adca990e66))) (q (q (w 0x315c26b43638f9e 0xf661c883d887d3 0x100619288db06e6 0x1d9c1a583e112f5) (w 0x23c08980d30802 0xc241be86390b56 0x16043df8a8307be 0x17428388d70f4a)) (q (w 0xf6c1c8864e8697 0x236c23e440187ae 0x1c7c46d8724886f 0xfa61f4872e8897) (w 0x15bc46d834b0e69 0x24d41c8808707d2 0x117406586c108ba 0x32c21b83968197))))) (q (q (q (q (w 0x24d41c884e10896 0x1ab40168413010e 0x80a043c4dd08ba 0x11ac2ea8bc10026) (w 0xe4446e84a5094e 0xf7c2ba8a33121a 0x184c2d3866f1002 0x16043ae88d7101a)) (q (w 0x232447c85af0d6a 0x1d0c3a0870f16ba 0x32e460874b0e5e 0x11cc1a5c03b188d) (w 0x23742018a830e2a 0x2434519839111b6 0x203430983df0526 0x23e42d788d71056))) (q (q (w 0xc9404784008527 0xf7c39a8a991806 0x141c06588d70526 0xb420986c11182) (w 0x2a1c27084dd0a9e 0xa4e1e789228197 0x234414985e7156d 0x79452080cb041e)) (q (w 0x137422e843d010e 0xabc0f240878d96 0x12b2043c43d010e 0x32e3a5874318aa) (w 0x1b84096899f1291 0x4b639787450e1e 0x10fa196c32d10f9 0x292c227439783b2)))) (q (q (q (w 0x48e091812c87d3 0x4b6107829311a1 0x46a149c0950d79 0x161438f87250826) (w 0x1cf221bc72d0e4e 0x15d221fc6d91526 0x3154225c8f9101a 0x18fa237c43f0e96)) (q (w 0x11ce3b1847d070a 0x46e239811b0da1 0x1cf43b781250bc1 0x10fc08d8473887e) (w 0xabc209808708de 0x21c21e802d086e 0x1d5c20984d08237 0x46c04387510e9e))) (q (q (w 0x46e092838e810f 0x1b0a21bc4e7010d 0x3fc154443f971a 0x1740f681c90302) (w 0x1d6c38b8127028e 0x11be13088b0824f 0x11f61e083c71219 0x902248c4db010d)) (q (w 0x1ad42d3890716ea 0x1b6c4a3890a894b 0x21ba110c221094a 0x884399870d04ca) (w 0x2202110c6b50b4e 0x3fc15482b3096a 0x4345c6812684cb 0x241c1208b5d16f6)))))) (q (q (q (q (q (w 0x160440086b50b4e 0x2be408080ba821b 0x26c4013810d04aa 0x6740cc87a30276) (w 0xe4428c8403096e 0x23e44158413121a 0x13e205dc20b03da 0x2a245bd875b088e)) (q (w 0x4061ef86c10482 0x315c13086af0ed9 0x169c05d83df0202 0x1b040f682210d6a) (w 0x46c38b40bb8826 0x2ec13241018e1e 0x2b8c3df87e50202 0x27dc23340bb8826))) (q (q (w 0xd6c24081470302 0x1cdc399873b0e1a 0x2b8c35a866f0176 0x10e41b083590d82) (w 0x153c0f2843d08fa 0x10dc248808709c6 0x2ee21e81e5055e 0x83c04382650879)) (q (w 0xf041e589d68203 0x79408080ba821b 0x2d740ec8a688177 0x256423941018e8a) (w 0x12dc0c0835b0202 0x243444e85230a26 0x51c38b41019182 0xfd4091411b8eb6)))) (q (q (q (w 0x2304209810107be 0x144c44e41018d82 0x136c0804123921a 0x139c1ac83610176) (w 0x153c271847d0872 0x20343344101810e 0x1c9c35788f907be 0x1c7c396858709b6)) (q (w 0x153c271802d0826 0x40415780870176 0x5ec5ad4101887a 0x49e1e083cb13ea) (w 0x10e44e583cb1139 0x206c1c741998a9e 0x269c0c08125038a 0x1c7c2098123096e))) (q (q (w 0x1c9c27386c103b2 0x6741ef86ae833b 0x1c7c393871d0826 0x12440cc836106b2) (w 0x138c2a780bb005a 0x1e3425b4199810e 0x3940918a130152 0x12d407f88b88247)) (q (w 0x153c21e8123025a 0x136c273835906c2 0x138c080810d0872 0x2ee0cc80870176) (w 0xabc396858703d5 0x10f401681010176 0x1cd2016c6cb010e 0x1d9a043c6f5077a))))) (q (q (q (q (w 0x3da05dc70301ea 0xc241f0882b012e 0x235c47c89551876 0x1d2437b80c916d2) (w 0x104c41a85070e7e 0x25c2d140f5868a 0x104c2a380ba81ef 0xd1420988350252)) (q (w 0x2ee36186cb01ea 0x15403583e10c41 0x914242844d00b6 0x11bc3f281c70fa2) (w 0x185c30d87970bf6 0x9840a382d90c26 0xf14237861680ab 0x1d04240870f16ba))) (q (q (w 0x16e3a48c570e8a 0x1db43ad80ed00a9 0x20d402d83490826 0x1b54130852c80ab) (w 0x20d402d841300aa 0x1c5c240839680ab 0x16c02a87190e26 0x139c21d86c109b6)) (q (w 0x2ec271841308fa 0x1b1c6288489106a 0x15415d81e480ab 0xb40f282b1005a) (w 0x16e0ba892680ab 0x320a043c0870e61 0xb244a581cd009e 0xb5402780868177)))) (q (q (q (w 0x187405d8255154a 0xb2460680ef0cce 0x4ec1e4805b068a 0xae415083df07ea) (w 0x11744578a41113a 0x79420984e109d6 0xb402a84890a72 0x2ee1e3812680b7)) (q (w 0xb246508c0d07d1 0x40636080f581da 0x4ec24d8ad916d5 0xad415c835d0202) (w 0x104c05d843b0afa 0x16c016805503ca 0xb44e081e480b7 0xfd440c817b0512))) (q (q (w 0xb402a853900b6 0x1cc461186f480b7 0x2a04077881d0cce 0xfd41a284db01da) (w 0xae409d817b07be 0x104c27386c1056a 0x15402d853903ca 0xb40f282b1005a)) (q (w 0x15601681e50576 0x2b0402dc87b0cc5 0x26fc13f80f48177 0xad415c899b0276) (w 0x104c27586c10af6 0x79405d820f005a 0x117402d40bb80aa 0xaec02a81e50176)))))))) (q (q (q (q (q (q (q (w 0x2e0a02dc02d03ca 0x1cbc3a281110efe 0x39405480a08177 0x2c9a072c78707f6) (w 0x139c07282751312 0x434107848909c6 0x16c01684db0572 0x79415d805503ca)) (q (w 0xac40f2405b805a 0x93a02dc02d00b6 0xae448a8819079e 0x79429c820f13ae) (w 0xb6016805500b6 0x91a02acabb0e91 0x8bc4f5405b96ba 0x3be3dd837081cb))) (q (q (w 0x3d61f183e70c55 0x40613b8aef0ac9 0x28aa086c2071699 0x1741b841238152) (w 0xdf420b844e824f 0x4b6209887c8253 0x168a0baca6d0941 0x39c5a141998122)) (q (w 0x1bb41c2868c833b 0xec4038862083cb 0x81e413844e83d7 0x82e30e85e91869) (w 0x15a4189892904a1 0x8861fa828307b6 0x2412132c7c1022d 0xe1441442758316)))) (q (q (q (w 0x83403b82a88513 0x93c0d8868e80ef 0xb2610788b31172 0xd6e06c80c90fc1) (w 0x8be2a2822f0ac9 0x13321aec4550ecd 0x7ec3934397983a 0xf1e0d5829c877b)) (q (w 0x247c1e4caf30ac1 0xf8e35d836e8797 0x1ad21f4c4df0d91 0x113a1fdc50d0d26) (w 0x315c39744038826 0x250441d8552886f 0x16143a544398b02 0xadc62d82d48877))) (q (q (w 0x11ce0ec894088df 0x104223eca6711f1 0x1064226433b8676 0x1246143853c8913) (w 0x129625d85850cb1 0x1142040c081042d 0x9641014217870a 0x129e11c8bba84b3)) (q (w 0x30e2258c63b0f7d 0x30a25acba71446 0x12de08981150132 0x1882262cc710391) (w 0x24b403683af006e 0x3c3288c3b1452 0x25543df85ab0226 0x1e9446b8309018e))))) (q (q (q (q (w 0x3c0c388488997 0x2554089829d006a 0x23e430487bf0b56 0xe0c1bf862a8a07) (w 0x161c21387a486ff 0x144e29286b28707 0x23e228cc11d05a9 0x98438e452d982a)) (q (w 0x364393453d8e56 0x7ec482453f8ea2 0x9f410c82da8a8b 0x31c3fa81168433) (w 0x1c1c16a454790ea 0x43c14d454f96b2 0x241c5d28bfc8aa7 0x16b4454855312aa))) (q (q (w 0x154e1678c150bee 0x154a2b7c39d1135 0x2ec22bbc05300b2 0x1a1c41e457d80a6) (w 0x30922d8c00901d2 0x125c18f45bd812a 0x173602e8372892f 0x4c22f0ca950e95)) (q (w 0x31ec35c40b5816a 0x23c15882190232 0x83c3ce84c7009e 0x2a1c60a86648263) (w 0xc6c62445e78262 0x83c5a984a105c6 0xe1430245fb840a 0x12ce26384b28c0b)))) (q (q (q (w 0x255a307cc151505 0xa840e646158152 0x322401546179026 0x4d44e146218d82) (w 0x1b3422a83fa8c67 0x23bc60a86cf0da6 0x4ec24d85630a46 0x81410781ed0c66)) (q (w 0xfee26d84dd0492 0xd143608c150455 0x4ec25a84b3056e 0x2d4c27084df0936) (w 0x814124820f07f6 0xfee0718b428457 0x1d4c259ca7d0e9d 0x1c0453e86fc896b))) (q (q (w 0x1d3225ac4b50192 0x1a4425a86fb0192 0x12d660a852d12aa 0x18ce1588c7b0055) (w 0x24da322cc150f7d 0x1e14397464b982a 0x5e42b483df0c96 0x8ac36881b30276)) (q (w 0x8141248617182a 0x18540cd81cd039e 0x305435c464b8496 0x23c325804f0262) (w 0xf0c1d5464b993e 0x192e32586c08787 0x13ac0e681790bf5 0x8141078b530bce)))))) (q (q (q (q (q (w 0x66c115824b0492 0x29432545e78c2a 0x19361e7893e8c97 0x10f2327c2d70e6d) (w 0x12544e183fb0c9a 0xd641b0889509de 0x27742b285631396 0x15944e18b3086c3)) (q (w 0x103427789cb13c2 0x1592137c26f134a 0x12a1e1ca1d0786 0xab40da8345181e) (w 0xd0427789e10276 0xd841378c7b011e 0x192c0dc82a30542 0x83c10286150456))) (q (q (w 0x9242b28b1505ca 0x6d42718af2836b 0xa841b0826f0786 0x8ac32581b90546) (w 0x83c10682050c2a 0x22520dac2490ad2 0x127c27782e70672 0x270c2a1857913c2)) (q (w 0x8ac30a820f036a 0x1594150864b0372 0x1d420dac2490ad2 0x2072172c6ff0d32) (w 0x21c397433983b2 0x138c17283391532 0xd1452781350bf6 0x31ec0da83df011e)))) (q (q (q (w 0xa841b0826f154e 0x8ac32581b90546 0x814124820f0c2a 0x21e115864b0c66) (w 0x1cfa0f2cc1503c9 0xb940f286f70d32 0x21c1588345182a 0x9bc04781b507be)) (q (w 0x6e415182a106c2 0x92430a822b0c96 0x1cba043c20f040a 0x1cfc20c83171826) (w 0x305423b860f0e96 0x21c15782bb150e 0xd84047820504de 0x192c0dc82a10546))) (q (q (w 0x83c12486150456 0x1bb441985cc810f 0x3ac0718aa6836b 0x2a1c158821883cb) (w 0x31ec3cc42198232 0x4c430b822b04df 0x4c615882050496 0xb9600280eb1745)) (q (w 0xf44025835f06f1 0x12d218bc9cb0666 0x159429189dd05ca 0x23c27284e9062e) (w 0x7b415082a30576 0x185404381310432 0x303c107820d0492 0x4c460a8219011e))))) (q (q (q (q (w 0x1b5c35186d0841b 0x30542d7868901da 0x8141248b5308fe 0x139410781310d82) (w 0x8ac10685e7010e 0xa0424d8b52810f 0x9444f48bda8263 0x83c09d82810262)) (q (w 0x212a098c087040a 0xaac57b42058a52 0x8665bc87be841b 0x1d143a584a50e85) (w 0x4ec16184e709da 0x2c640a98523045a 0x9ec13e8251049e 0x73402785468457))) (q (q (w 0x92604781ed0496 0x2e1c58b85230949 0x6c427387430492 0xb0c160874b0dee) (w 0x8ac13d827d03c2 0x4ea124c7450e3e 0x9f40a98b17046a 0x1282125c24904f6)) (q (w 0x8b42b1831b09d6 0x9f40f188130202 0x1cfa150c27b170e 0x41460680670fa6) (w 0x1c7c3a582cb01f2 0x139c22e85490232 0xb6c2758be9198e 0x9f4124824b0542)))) (q (q (q (w 0x13b4115808f04f6 0x3e62d5855c80cf 0x1e620b6c16d05b5 0x8ae2c8806780ce) (w 0x1254272845d0a91 0x4dc1288af516d6 0x182c324424984f2 0x115405a824f03da)) (q (w 0x277c16285230ed6 0x1b040b68acb1296 0x54c0ab81730f96 0x1c9c27287630492) (w 0x9e411b822b0e8a 0x5b621d8744816b 0x20e403380b518f5 0x2e1a05ac7eb00ce))) (q (q (w 0x8245d784911592 0x161405a86d682e7 0x19e26f80670da2 0x1b2205acae304f5) (w 0x1f0c481406780ce 0xac4033420992aa 0x932124c26f0457 0x9241568131041a)) (q (w 0x19c11580b504fa 0x83623a8928816b 0x2e1c043c08704a1 0x2b041a3422b84fa) (w 0x20444778131049e 0x19c05a82ad0456 0x131c510413184fa 0x2d403382ad0262))))))) (q (q (q (q (q (q (w 0x9ec26f82fe80cf 0x22ca033c0b500ce 0x1da012c0250046 0x28dc39f40b58362) (w 0x1160478111008a 0x1ec05a81a311a1 0x208203bc00900ee 0xb2403e88a708f2)) (q (w 0x83c003807704a6 0x764540880280ef 0x117427287450e5e 0x305445384790d82) (w 0x95409e83e900ce 0x2d61078253049e 0xae406f855f07b5 0x1474118813b004a))) (q (q (w 0x83c129824f02de 0x1d2c3fc86f6804b 0x13a415c873f0e5e 0x208409d80e301d6) (w 0x1dc03380250016 0xe44129816f0592 0x1474118852311a2 0x96107824f016a)) (q (w 0xae439f87f90e95 0x4ec3f784870dee 0x6e40ac84ed01e2 0xe442918231004a) (w 0x5bc05a88d10a3a 0x19c129824f0592 0x9545a34025841e 0x184c39f846f090e)))) (q (q (q (w 0x4442e085bf083a 0x1cbc37b874b023a 0xadc5fc80c1182a 0x19c09c82b9041e) (w 0xdec0f289ae816b 0x11c02083d306f2 0xa0c06680a90016 0x117448888d11652)) (q (w 0x2d427684e509d2 0x4d40478077182a 0x83c15b8bf90182 0x10603381390572) (w 0x2fa4457899b02b9 0x2ea05ac137046a 0x229c22e86c109ca 0x29fc05040bb982a))) (q (q (w 0x38c16680cd0176 0x1040478067182a 0x30410780b507d2 0x1dc0058025014a) (w 0x26fc14080a08177 0x327c36382d1027a 0x4ec0528c1501da 0x604005819b0d82)) (q (w 0x1dc03380bb1172 0x2d41f480250082 0x176c5cb40bb841e 0x30445c8181008a) (w 0x1e5c3ef811100ae 0x1b8430981210b7e 0x26fc12a827f05a6 0x2c0ec816102ae))))) (q (q (q (q (w 0x1b043a2872f0276 0x2ec23084eb09d2 0x19c60a8237016a 0x1040478077041e) (w 0x9405483e9004a 0x106043824c804b 0x1b02022c1550502 0x124c215407782b2)) (q (w 0x2d629c851a810f 0x219205dc5871521 0x1c10840cd885e 0x3c62c98b8281bf) (w 0x85a08ec5870911 0x163401441318b22 0x4d61e681e88053 0x67a0aac2e105f1))) (q (q (w 0x16141964157866a 0x5be2c4854e82bb 0x23ea0b6c16d1991 0x164c2d4419f8b0e) (w 0x6c660a864e8347 0x210a0f2c59509f1 0x163c34e41e98b2a 0xb3c60a82d68423)) (q (w 0xa2118c613042f 0x164414440298a9a 0x9262c18512846b 0x2752125c5890895) (w 0x164449b424d84ee 0x8860528220849f 0x702129c3f51675 0x4d400541c181d6)))) (q (q (q (w 0x1b542c6827a84df 0x9ee047811484f3 0x1b02144cb630ad9 0x2dac42b42a182a6) (w 0xb2e13c827d092a 0x942106c3130419 0x250c0a9845d0a92 0xb0c273813b0596)) (q (w 0xac4310827904fa 0x139c3104153857e 0x8b407d81008597 0x54c13e81031286) (w 0x8ac5c3862109d6 0x204c0d240fb84f2 0x8ac13e801f0596 0x188427580fb02e6))) (q (q (w 0x94403c800b04f2 0x7e13c827d170e 0x2c13c827d1235 0x13ac22e801f02b2) (w 0x2f6c3d340fb8c42 0x13ac13e815301f6 0x188400f815904f2 0x2d1200fc62109ce)) (q (w 0x9e44b487a908fe 0x19c1b38c0d0d9e 0x54c36b86d11912 0x322401586c109ce) (w 0x140e5868a80cf 0x3ec5f487d681f7 0x9f4033811905b6 0x7e00f8c8904f2)))))) (q (q (q (q (q (w 0x7e00f84eb0c41 0x9e400f88ef0dad 0x19c2c3802a80cf 0x191200fc01f1616) (w 0x1bac3e4402b8b56 0x1b8c04a871080cf 0x40610a875681f7 0x1c7a081c46d0621)) (q (w 0x2c8a0a9c73f01b2 0x11409d417381b2 0xe9c1098520808b 0x30345fd87a4834b) (w 0x84e57687568397 0x8563a5876f0bc2 0x91c122821d0405 0x72e63d81ca8407))) (q (q (w 0x2482115c2610421 0x14f4385422d91c2 0x1cdc130876c84f3 0x106c265427d8e2e) (w 0xb360ed85528597 0x1d043ad8781049d 0x1d24127876c85a3 0x6de0db892085c3)) (q (w 0x1d2a172c63f0dad 0x1743a242f98832 0xbe617c873e85ff 0x3302188c4ed0d81) (w 0xc4e28084fd070a 0x1cba18bc2bd18e5 0x268a18dc737070a 0xe14393432d867e)))) (q (q (q (w 0x242419f82de8667 0x1e1216fc85f0746 0xe045ca4335811a 0x167a19cc44d08a2) (w 0x59c2ba8a33035e 0x64a19fc2d705aa 0x64e14d82990072 0x2cea0d6c3090359)) (q (w 0x14e40bd434187be 0x49e174812682f7 0x1cc21a3c01f0d85 0x71a1afc6e304be) (w 0x3104388436181da 0xb54078827c8787 0xf7c08e43cd982a 0xf4e503846487a3))) (q (q (w 0xb5422781ad0899 0x16e4309865b05ae 0x2ad216bc5c10b7e 0x141c4e743fb800e) (w 0x28d40e1859e883b 0x119a0e1c25704ba 0x20620b5c16b02c6 0x317c2b240e581ca)) (q (w 0x10f62c386b28877 0x112e39284550e45 0x1ee2228cac50e29 0x178c0ca446f8316) (w 0x11de0db80e488eb 0x1b1a0bec17d0639 0x7c64d431d803e 0x121e447825088f3))))) (q (q (q (q (w 0x121a011c3790046 0x250200ec023003a 0x2c1a011c255011a 0x30c43a64487800e) (w 0x9444a58bfa8913 0x7c60a83a311ae 0x48c1ef80a91122 0x5c2248c4e909be)) (q (w 0xdec00e84910662 0x48c1f880a914be 0xf7c00f8c150f52 0x7c60a80230246) (w 0x13b436084df0372 0xfd4091401d863a 0x92a00ec01d08f2 0x8e45687a509ee))) (q (q (w 0x48e0ec843916e5 0x1a7446b855109b1 0xcc656189088497 0xdee134826b1081) (w 0x1f343dc8bcf1721 0x175422c43f18316 0x167c09985f9179e 0x2e2c1f881d303ae)) (q (w 0x31bc55c43f18316 0x21a443d851e8873 0xb8c1f6839e88b3 0x14741d3886885c7) (w 0x197a1cfc539016a 0xe9e27a84f71742 0x1a9223cca391789 0x2cf215ec2c1057a)))) (q (q (q (w 0xe0431544918866 0x3d446b87a9082a 0x124e3df87e50252 0x34c4aa806d080d) (w 0xdba203c7bf0ca2 0x10341908413040e 0x100c20542078822 0xf8c2df83210cb6)) (q (w 0x81e10380c10226 0x1a740d6c5bb0359 0x109c3df819f0706 0x100e1c2838287c7) (w 0x1a720ccc19901e9 0x109e50584a50446 0xa224ac12f0ee5 0x1a720acc15902b6))) (q (q (w 0x45a0adc2cf182a 0x33c37a411781b2 0x128619088e4893f 0x239c190812d081d) (w 0x7dc1ca8510825b 0x1a0434185970c46 0x5a427a84cd0d0a 0xc1c01b8013035e)) (q (w 0x17a458481c914d2 0x1a442c086710bee 0x11545f0834f11f2 0xe5629284a483ef) (w 0x26a258c4b11565 0x179447144b583fe 0x132e0378510898f 0x105e20a84171029))))))))) (q (q (q (q (q (q (q (q (w 0x7ec53581bb0531 0x7bc0fc83f089b3 0x2f342f4886303f6 0xc3a0fcc5f70b02) (w 0xfc6218842d1396 0x1b4a218ca570da5 0x7c4425407f80fe 0x23bc60344f783fa)) (q (w 0x140629086d289f3 0xa6a289cb610391 0x74c454451b83ea 0x305427c8c888a3b) (w 0x147e02e811689f3 0x2312290c02d1241 0x272c600415782ae 0x13e627c8c748a7b))) (q (q (w 0x13e43b38ad50ea9 0xfee1fd86d28a8f 0x1cf439a83950e6d 0x1cdc62887848a93) (w 0x1aa4284454f89f2 0x13e42d7890311b2 0x154601b8a168a13 0x157e27c805d0b8d)) (q (w 0x158e64d82c11941 0x2a0a24ec4f90939 0x13e43d9456d89f2 0x160e27c86b88af3) (w 0x1d8a093c1270d81 0x95c0c945859642 0x1b4a0c9c16703f6 0x1f3c36943a38746)))) (q (q (q (w 0xb6627c82d88b0f 0xeaa169c4f905a5 0x13e422643ab8a0e 0x14e629c86d2889b) (w 0x15522acc4f90ab1 0x13e42ab455589f2 0xe861d086d28aaf 0x13fa28bc5170da5)) (q (w 0x13e427d44ff89f2 0x13f627c84fc89f7 0x113a2b8c4f90ae1 0x13e4224444f89f2) (w 0x15ce27c85728893 0xb52107c20f0da5 0x221436942d589f2 0x117e283845e8b13))) (q (q (w 0x1b4a2c6c4f911ad 0x13e4483458f91a2 0x164e49086d28b23 0x16ba2cac5071309) (w 0x13e43d045a989f2 0x16e627c85f68b5f 0x23e22ddc4f90d69 0x13e43df45c789f2)) (q (w 0x160627c85808bb7 0x1b4a2f0c4f91209 0x1adc36945e38d5a 0x179e27c89548bcb) (w 0x15d22fbca150da5 0xfcc369457589f2 0x17e64f886d287e7 0x23b22fdc9f30da5))))) (q (q (q (q (w 0x13e451c460b8a0e 0x38607086d28c1f 0x1b4a30ac4f910a1 0x141c443461794b6) (w 0x188e52c86d28c43 0x1ea2113c507044d 0x141c44b463389f2 0x192e52086d28c8b)) (q (w 0x280a326c50714c1 0x13e43d5464f8a0e 0x196627c89d88ca7 0x1b4a32fc8250da5) (w 0x2a2c36946619676 0x19a627c87a48ccb 0x1b4a33dc5071669 0x198c369467f968e))) (q (q (w 0xbf628382fc8cc7 0x240a341ca510da5 0x2df4369468b89f2 0x1a3e27c8bcc8d1b) (w 0x2f8a348c4f910d9 0x13e4534469989f2 0x1a8e27c8c368d3b 0x30ea352c4f91011)) (q (w 0x13e42a046ad89f2 0x1ac627c8cbe8a83 0x14d2359c4f91895 0x141c28a453589f2) (w 0xc628380308a2b 0x28235ac5070fe1 0x13e461240a189f2 0x33628380cc8d6f)))) (q (q (q (w 0x1b4a0b8c50702e1 0x13e402441418282 0x1f603e86d28093 0x1752016c02d0da5) (w 0x171436945d589f2 0xc3e18786d28b8b 0x1b4a35cc4f911b1 0x141c02a436386c6)) (q (w 0x4a627c812880ab 0x1b4a35dc4f917ed 0x13e44a046d99172 0x82e27c820a8db7) (w 0x1b4a375c50715b9 0x20bc36940b5816a 0x146627c85188de7 0x140a2a2c4f90a89))) (q (q (w 0x13e42de450389f2 0x1be627c8be08b7b 0x992165c4f90595 0x94369426589f2) (w 0x82627c8208804b 0x2162164c2c90da5 0x141c50e47018a0e 0x94e12986d28e0f)) (q (w 0x294a23ec4f908f9 0x14ec369472989f2 0x1d4e27c88e88a77 0x1b4a0dbc1b70da5) (w 0x27ac36940e581ca 0xb7e16f86d28ebb 0xcd2116c22d0da5 0x13e413a433589f2)))))) (q (q (q (q (q (w 0x86627c821884eb 0xce20bdc17b0da5 0xd04369433989f2 0xcb619686d28683) (w 0xc4a0d2c1a50da5 0x13e416b431389f2 0xcfe27c833e85af 0x1b4a033c0670da5)) (q (w 0x13e4617439f873e 0x116622c86d28ecb 0x8a239c4f908e5 0x13e4091402389f2) (w 0x92e27c824a8247 0x121a249c4f90925 0x11dc36944878a0e 0x1dae46186d288ef))) (q (q (w 0x20223cc4f908f1 0x10ec36940818a0e 0xcc619886d28877 0x1b4a1f1c4f907c5) (w 0x13e410342e385c6 0x101e27c8406840f 0x109a283c4f910a9 0x13e40fb442789f2)) (q (w 0x12c627c84b083ef 0x7e2263c4f9098d 0xfc436941f989f2 0x13e629086d287e3) (w 0x20f2290cc530da5 0x14942ab46d38746 0x1e1612f815a8f03 0x1e1e2c084551739)))) (q (q (q (w 0x19223c6c7410e86 0x1e3e2dc85ad03ea 0x19523c8c4811611 0x4dc12647958842) (w 0x9361c48354826f 0x1ccc39a8c630e19 0x1c9c127871e86ab 0x1e660fd82748f2f)) (q (w 0x187436385b505a9 0xb0c16383450b72 0x12643bd85048b6b 0x14e421781b312de) (w 0x6ce26985b5036e 0x1b140fd868f0d9d 0xae426d84e10d82 0x2a1a0d9c1b30933))) (q (q (w 0x104c33444d38586 0x19e425385368a0b 0x9742e785a50d2e 0x56c38e44a784ae) (w 0x1cc213cc2b904f2 0x33c3aa449f893e 0x155c3c982d4819f 0x33c381453784c2)) (q (w 0x16341ef843a819f 0x104c29c843b9582 0x8ac06745b5836e 0x6cc11b849f0b6a) (w 0x126416182c709a6 0x213c0ad40cf852a 0x1b0426d87650c52 0x33c16184d309c2))))) (q (q (q (q (w 0x127e3b286c0819f 0x104c29c82950875 0x134c11b80cf036e 0x8dc13c40cf8932) (w 0x33e06782c309a6 0x8dc06782b90b69 0x902067c49909a6 0x1c4213cc2431732)) (q (w 0x2a1a161c70b0432 0x9d4367443b862e 0x13f213ac6c503f6 0x3c40ec86191076) (w 0x1f403c868c8933 0x2e203ec6170862 0x30343194027804e 0x82e047820a89a7))) (q (q (w 0x1e1a27ec26105a9 0x95410445b58976 0x173e05484868413 0x310a0b8c0a902e1) (w 0x1b04076831d007e 0x29400f84ed09be 0x3e607c85da8c2f 0x1b0c3668c630d9d)) (q (w 0x1b2c08b86c48c33 0x18a635b86ca822f 0x1b52085c12f0215 0x1e4423f86590ace) (w 0x19bc367861908aa 0x51c40281470b76 0x1b3436185b90c02 0x13b436084e90da2)))) (q (q (q (w 0x185c1c8808f09be 0x13941d183cf879e 0x12ac0d58a9a8d2f 0x2c0518c9e8ef7) (w 0xf3e27283ce8f27 0x1b0c02b8b610405 0xa5401784ed0d82 0x16e42f385830c02)) (q (w 0x185c1e7808f09d2 0x1e7e19a86c68f3b 0x23c07c47a1855e 0x1e7634b879d01f3) (w 0x1b1436781f90dad 0x13b436081f98da2 0x13945438c73058a 0x185c3ce86c309be))) (q (q (w 0x1b141df86ca8f47 0x1e8c04e8a86877f 0x1a5c07c409d8f3a 0x3e603d809d0f26) (w 0x1af412382590489 0x180401986c3028e 0x1b342dc85e70b06 0x3405184ed0d82)) (q (w 0x1e4c07c82950016 0x13a430b807b011e 0x2a1a03dc3cf013a 0x11742e287a1055e) (w 0x1ec4a284e509da 0x51c32986ce813b 0xba404e86cd0d86 0x13b427283d50d82))))))) (q (q (q (q (q (q (w 0x1b1204ec07b128a 0x1b0c0a3824703f6 0x3e62dd85a70d9a 0x27626f801f0139) (w 0xabc27480f908b1 0x134360801f0216 0x3e422e868284b3 0x96407184e909ca)) (q (w 0x27405983f507de 0x23c03d84ed0d82 0x27600f80050156 0xd9416282c109a9) (w 0x1ddc540826481c7 0x30402680ff01c6 0x11e1f7838d008e 0x30342ed87e50891))) (q (q (w 0x134085841307be 0x23c059804707de 0x27400f80050156 0x1360bb82da808f) (w 0x73436040b3817e 0x2dc097804c81c7 0x258c00f80050156 0x2dc14280be816f)) (q (w 0x7c00280ab025e 0x2d740e340b7808e 0x16e431d85e906e2 0x5e418f82e90bb6) (w 0xfca07cc01f039e 0x16ec3378ad10c32 0x11fc2ed85ab022e 0x57c07c887702fe)))) (q (q (q (w 0x258c002808f003e 0xe3415786c11502 0xbdc24b40f9981a 0x3e61c6896301f2) (w 0x2b4419b81a10095 0x16ac28f86ca8097 0x12c2ed86c50d92 0x1b0403080f905ce)) (q (w 0x1dcc15782c1011e 0x2c4023809d025e 0x14055808b015e 0x41c0848963003e) (w 0x1f8c059404b816e 0x4bc160896301fa 0x1405580470096 0x126c3ee4047803e))) (q (q (w 0x4bc14587e88097 0x4bc15e804680c3 0x11e00f80050156 0xeec299408b8efa) (w 0x1294268815b1886 0x2be2098476813b 0x4e413b80210081 0x2c611e86da8043)) (q (w 0x2ce4a2807b05f5 0x272a05bc66f0b75 0x3e629c8477138e 0x11207ec3df098d) (w 0x110446f40218042 0x14c06b8112808b 0x31604880c481ff 0x3e2083c0d3130d))))) (q (q (q (q (w 0xfc0ad40f9805a 0x4ec12a827f063a 0xacc15b87ef0cfe 0x11941ec8510807f) (w 0x44c3bf82d88213 0x7640ea86848217 0x106c3a34117835e 0xf3209cc58d0c66)) (q (w 0x57e16785a90c26 0x5de04c814b116d 0x121423283050aa9 0x5fe31c858082f3) (w 0x16e20d0c20902b5 0x2ec420b42598b92 0x16342d5838101fe 0x12c2159c5db0c66))) (q (q (w 0xaf62218417060a 0xdcc2cd838112e9 0x160c31d809906de 0x6f463242cf8bb6) (w 0x176c2a785410b56 0x1cdc62886ff0e4e 0x21345f8869c85ef 0x5ba17dc5811002)) (q (w 0x48612f80950242 0xf5a0b7c4550ec5 0x2c9218fc7e507a2 0xf5a19bc32512ee) (w 0xfc36c4365813e 0xdce1b48112807f 0x11a144c0f30511 0x7c32640478012)))) (q (q (q (w 0xeee24a8aae871b 0x1b4208fc11f0595 0xf3636382cb9826 0x13121e7c0c70a81) (w 0x2a1c3cf43d1809e 0xf6627684df003e 0x16e430e8c1905a9 0x4b622a812c8893)) (q (w 0x1b4436b86cf0d9a 0x171c33e85a90d52 0x139419e84e90b12 0x9cc3ea837888b3) (w 0x103c20883c100f6 0xcf422c840f0856 0x73c5d6427389be 0x13942dc85e910f2))) (q (q (w 0x327c639838d09d2 0x13b43608009150e 0x4641398043009e 0x261ec833d0b12) (w 0xddc1ed83df0b19 0x24139840f0826 0xf42004c07b067a 0x13a42dc85e916c2)) (q (w 0xcf4004893f0676 0x9cc27686c107b2 0x1b0413a86c28013 0x3ac06083d900fa) (w 0x13b4272845d0012 0x10e0fe82468013 0x1032004c4e90011 0x69403e42738746)))))) (q (q (q (q (q (w 0x5fe0bf821484eb 0x2c9210aca6f06e1 0x2c2219dc3250ef6 0x2a3c17b40b7816e) (w 0xcf61948a1a85ef 0x14c404281f30ba1 0x166c2e985cb04d2 0x1332042c14d0bb2)) (q (w 0x118c1da8adf0ae6 0x9a429885570b5e 0x165c5328681102a 0x1aa4347876500de) (w 0x5362c088630b52 0x7ce14c80390535 0x8ee345823b0bcd 0x5d6379817b02e9))) (q (q (w 0x1cf20bdc1250e39 0xfdc05f4125824a 0xe1410340bf8522 0xa660fb87868523) (w 0x1c5a14dc3e31885 0x1f6c27e4377877a 0x6b462143bd90ce 0x28642c6866909ae)) (q (w 0x3242a88404835b 0xc2e37b830b0836 0x179a1e0ca810b05 0x124c0628583020e) (w 0x41e2ed85ab01fe 0xdf41b7834d0cd1 0xe4a1a6c5db0c76 0x8021c9c11300b2)))) (q (q (q (w 0x36438e43d18c1e 0x165c20b43d98e62 0xdb41b78013060a 0xf8e07f80d307fe) (w 0xffe40a83e10b19 0x3fc5d88c210565 0x4ea22cc5db0b56 0x11c005443b8876)) (q (w 0x2e945d88264808f 0x60c09f81450b3e 0x17a40e281c70312 0x27c02341458b72) (w 0x1f8c013813a808f 0x11c64f40278146 0xa14639404798e6 0x258c145804c8313))) (q (q (w 0x13608c8c9f18e6 0x11c02681890171 0x327c08c82c1004e 0x258a013c31718e6) (w 0x11e6398c9f00c2 0x2f41ed801b02f9 0xa3c4e9808b0037 0x9c044811907ea)) (q (w 0xefa026cc73193e 0x14bc112406197f6 0x22e2728a808113 0x5145e3825b0111) (w 0x7140e385bb0d8a 0x7e404585b90bd2 0xb6c2b586d5039e 0x20c026801f0d86))))) (q (q (q (q (w 0x1b0463982af004e 0x46464f8c8d0ee6 0xc5c64f8817008e 0xb14639402798e6) (w 0x9e54380270dae 0xf52023c3f508ed 0x27c1fd404d80f6 0x15a410682268107)) (q (w 0x226052898b0506 0x1a6a045c32d0015 0x17f4284824b1466 0x1ab420c863f0c5a) (w 0x16a430985c7101a 0x2e62678592813f 0x2f62f389b70d71 0x22420a2c39108f9))) (q (q (w 0x4a422c417d8146 0x6262d4865b0d6e 0x194a0e2c0d30bcd 0x1be20fcc0110026) (w 0x1bca106c0390076 0xb52043c477010e 0x1c442d4835f0c26 0xe8429d42258e62)) (q (w 0xa0e31686ee8497 0x166c02980d504c9 0x91c131814f0bb2 0x16e430081fb16b2) (w 0x1d04127875a84cb 0xa2e1c48632850b 0x184c456819311c5 0xb062e386090b52)))) (q (q (q (w 0xda420242d597da 0x162c22c43178cd2 0x1f94094872b0e16 0x2ec415e432d8bb6) (w 0x1c643b383a18566 0xefe2ed85ab01fe 0x122c293853702a1 0x166c33c862b0bb2)) (q (w 0xf560ea80150b46 0x205419284070b2d 0x176c2d580ff0e2a 0xefc20a858b0312) (w 0x179c3f28129062e 0x176c2d5811300b2 0xefe13586da8313 0x54c3a483bd0e1d))) (q (q (w 0x1dc21dec72f0e3e 0x8c3a544598abe 0x1c62231c74505f2 0x313a232c0d90d66) (w 0x1b2c362821909d6 0x1cac27e870a890b 0x121224ac5b90c3a 0x113a242c02709d2)) (q (w 0xce21bec37d0846 0xdf413385a501ea 0x125e0fa827104cf 0x722091c3850245) (w 0x15da24dc1510072 0x310c2c181db03ba 0x131e2af86c8898b 0x1c6438181fb10e9)))))))) (q (q (q (q (q (q (q (w 0x13f438d44cd8e56 0x134613585ec899f 0x1c2402e81d90c29 0x135636087490eda) (w 0x147e38f81230e4d 0x7643b183d51099 0x310c1a680d501a2 0x17422c856d0b16)) (q (w 0x196c2dc85e908c2 0x304c3a243d58b52 0x135428f83d50a5f 0x137427184eb0d82) (w 0x135627e871687ab 0xce21eaca8707a9 0xdf42c5862b07c2 0x29ac0b282788673))) (q (q (w 0xce42ee8b9b0aae 0x7ec29287290d1e 0x31942be88ea82cb 0x1dc213cc655102a) (w 0xf8413c834d1532 0x137439b824f071e 0x162c18e870d02ca 0x1c7424283fd08c2)) (q (w 0x196c39787350e76 0x16ac2d486a90d3e 0xf542dd85a70bb6 0x5962748a8709c6) (w 0x184c063823b0a31 0x30413942798b52 0xf562c685e70826 0x81a070c0e104dd)))) (q (q (q (w 0x141a103c05d1816 0x2a343a2818b03b2 0x382283c2070e86 0x264c28383a30866) (w 0x121427586c10746 0x1bb40b6453189c6 0x199c32e85c9101a 0x232c04780a50d62)) (q (w 0x141c0708413138a 0x13ac36083a31326 0x59424284e30a62 0x29654384dd0d8a) (w 0x452070c22b0d85 0x29422441658132 0x179a052c4e9150e 0x3da224c58317aa))) (q (q (w 0x1b1a07bc4490132 0x304c3b640a5814a 0x141e6098726890b 0x85e0898c33042d) (w 0xcdc203800d1839 0x4a419280ff0052 0x1cac392870b0896 0x16a432d87210e3e)) (q (w 0xa2298c5db0b56 0x14de36085338b9e 0x14ee3c4862f0eaa 0xf5c02484870a29) (w 0x222c113451587b6 0x145402480070e0e 0x176c2d5853b011e 0xf0c0c44049814a))))) (q (q (q (q (w 0x14c402487110e1e 0x176c29686510cfa 0x13c42b580a509b6 0x26c2098b708093) (w 0x3041068069081e 0x1384360856d0abe 0xa4002800d0686 0x1cac392870b0896)) (q (w 0x5240a645158e3e 0x1c0c0e8884d0b16 0x3541a68c430dfa 0x157c02e8603018e) (w 0x16a434f865b014a 0x1d920a6c5b90bd2 0x5360a68743151a 0x136c28a84f11616))) (q (q (w 0x14c60528049019a 0x165c3b3878f1469 0x173400280170052 0x310c20783210686) (w 0x157c06080d501a2 0xd0e2ed863b0ada 0x62c22a880b0f0d 0x1a4c1a187430e82)) (q (w 0x1b0446f83910b76 0x1454298843309c2 0x29402480cd09b6 0xf3c0d484d08687) (w 0x4ac06385190a36 0x16a430986f1029a 0x4ae38c85b90b5a 0x1e1c13582970a05)))) (q (q (q (w 0x148c2bf84b909ae 0x144428581ff03ea 0x4ac21988df0722 0x1c4c38c871508a2) (w 0x16ec34985150686 0x29402480cd09b6 0x13f4395404989e2 0x622095c5a90c26)) (q (w 0x5362ed865101b2 0x8dc0a684fd0ea9 0x4ac1de85a90c26 0x13f42664189846e) (w 0x16b42d48613046e 0x11543af41ff8b72 0x14440ad84fd109e 0x16a430988df0722))) (q (q (w 0x7fa1a1c5bb0d26 0x4ac0fd83430866 0x12426d8189019a 0x732024c4df014a) (w 0x63c50b40cd8302 0x6261c884a08257 0x1b0404784870141 0x16ac242878b0e32)) (q (w 0x48c29f418f8bb6 0x157c297412382a6 0x14cc36141238246 0x1240c781230d82) (w 0x11943aa41cd814a 0x184c0e6823709fa 0x173c05041cd8b52 0x310c0c9815a83ff)))))) (q (q (q (q (q (w 0x121436081ff0e32 0x64e2dc85ad0e56 0x354068860f0135 0x15b417f855f042e) (w 0xa400685330d82 0x16ac2d48613046e 0x135410bc7450bb6 0xd0e05285a90c26)) (q (w 0x16a430984fd0e25 0x162c1f08994877b 0xf3e1c2824f071e 0xef41e784fd0e1d) (w 0xd0c60986c10a66 0x12436a84a30ad6 0x16a4344865b0c26 0x119627280a50d8a))) (q (q (w 0x63c29981230d81 0x48e02480a5046e 0x48e09181cd0929 0x29402481710141) (w 0x4ac2a241718246 0x86404c80970f32 0x1d9c3c5871901b2 0x4ae2ed85ab0eaa)) (q (w 0x12d20c7c27d02b5 0x11cc492805104da 0x1adc0fc84ed0d82 0x1c5438987110586) (w 0x4ac0c785b90b5a 0x48c1b38171092a 0x13f402480a508ca 0xd9c0b884950256)))) (q (q (q (w 0x11942d486130246 0x1cac28f85368247 0x12140ff86c08257 0x5c410b812a82e3) (w 0x4ac60985368257 0x4ae02480a502e2 0x266421480f70cad 0xe3c1da8279067a)) (q (w 0x1d24170871908aa 0x196c3af87670eda 0x6404241718b52 0xcf44cc81db03ba) (w 0xe141c78579122e 0x1c3c22887910b16 0x19f42d4865b0e2a 0x2162dd866f0902))) (q (q (w 0xf7c36784550211 0x98412181e5011e 0xef4240808503f6 0x57c24a8171031e) (w 0x19bc2d3856b0256 0x14b433e85bb0d26 0xff4052804908ca 0x121436040858246)) (q (w 0x45c1df86848257 0x103c060878f078e 0x1be42568321069e 0xbdc63e84550866) (w 0x16b42b5875b0ec6 0x304c296867d0b72 0x13b436085070256 0x1242328085014a))))) (q (q (q (q (w 0x73c06640498246 0x36404f86d6810b 0x15c41358bea819b 0x4ae29285708247) (w 0x155a0b8c0490dad 0x1aa41f083e506f6 0x14942d487ad0d3e 0x1c9c39687230902)) (q (w 0x13943a5418f8e56 0x16a432d8689079e 0x128c3b087750ede 0x1d4416a8710839b) (w 0xd0c5f6853683cb 0x63c0e6819309ca 0x12425184db014a 0x1eb41f2837a83ff))) (q (q (w 0xef4354841f04fa 0x14942d481e902b6 0x2940e6819303fe 0x64e26d84a30092) (w 0x92433484c10715 0x17d431288f50672 0x8020e6c5f10be6 0x143403981cd09fa)) (q (w 0x19bc3498a3102f2 0x13c430e87e50d3e 0x176c32c85a90b76 0x112c0c785b90a4a) (w 0x1cac392872d0e46 0x1ca424b850c831f 0x61c26184ac839b 0x99c295827083ff)))) (q (q (q (w 0x299417d41cd839a 0x1a3c06a80d103ea 0x1d9c36087090eca 0x7342768748842f) (w 0x59c2dd8693046e 0x17b20e6c8ad02b6 0x6e40e6871904ae 0x19f40b381ff042e)) (q (w 0x22b40ad87e50d52 0x176c2d484550a5a 0x5c4278875f0ece 0x2940248193031e) (w 0x108c1348122839b 0x22b40f4815b0d52 0x34442441238b52 0x1b045e28764842f))) (q (q (w 0x15c40d7812309c2 0x56c354826904d6 0xa400685a9115a 0x5e43fd424389e2) (w 0x9ac39484510e26 0x108c20f826104d2 0x48c34f86a90cde 0x16a42dd81e902b6)) (q (w 0x73429282430a4a 0x64c0c784f102e2 0x2e52091c0a50092 0x109c25d817180c6) (w 0x1d9c3b6887d031f 0x16a435486890ebe 0x90e1d38762839b 0x1d6c3fd845502f1))))))) (q (q (q (q (q (w 0x107c0d78243072a 0x28c40f485710846 0x238c0b381cd0a4a 0x1aa433786d7115a) (w 0x16a42dd86130d3e 0x64c02480a50246 0x61c0d784ac8093 0x12602486c68247)) (q (w 0x64e060840f07b1 0x1a2c03581f50a05 0x6240c941cd8bce 0x31c37a8433088a) (w 0x1a4c38e80c107b2 0x31e296867d0b76 0xe140c4c3e3071d 0x113420982728327))) (q (q (w 0x196c06080290682 0x13f436141e98b52 0x16a430981e903eb 0xdd436a8049014a) (w 0x7a60ac82508093 0x1a32121c0a90051 0x7741664267811e 0x1d0a134cc4300a6)) (q (w 0x1b02135c55f0eca 0x9b626f84e1098e 0x16a430980f105fd 0x9c612c81130eee) (w 0x7b436d80850bc1 0x7a40ac895b04aa 0x16ac089804f0052 0x1b042f3808f0bb6)))) (q (q (q (w 0x9b413880a504d6 0x38402486c50daa 0x82410840858daa 0x29602486c50daa) (w 0x1b44276843f0d81 0x1241368085014a 0xa443b640498daa 0xf7c20982de810b)) (q (w 0x2f2052c131071e 0x38620c862d07be 0x28c45e78a3b1885 0x2ffa098c5a90c26) (w 0x5662c8858300de 0x22220f4c2d70225 0x13c089420987de 0x12602486c68423))) (q (q (w 0x8642ed8651062d 0xcac5d8426b8e5e 0x126013804884db 0x9c625e835109f5) (w 0x12c4364427d8c56 0x165417486cf0d96 0x1242b282c38a86 0x68c275808c859b)) (q (w 0x1b4423f82cd04aa 0x2341618560811b 0x12426e8c0d09c6 0xf7c26e84d2811b) (w 0x13740e5408d811a 0x105c226408d811a 0x1e2404881990b2e 0x14402b85bf0fca))))) (q (q (q (w 0x1b8408586130c36 0x7641e2871f02a6 0x1d4a048c3850712 0x1874078853f05fe) (w 0x42e1ef86a10cce 0x68e32b834d0851 0x131407b83b5021e 0x35406c86330cd2)) (q (w 0xb620e5c2890786 0x1acc38b428983ba 0x1cb2161c53f0e4e 0x1c7a166c7210c7e) (w 0x22d404842d78666 0x12e436083f50932 0xb427c84eb08ee 0x1d1c36883870a72))) (w 0xb7e12c8bee8123 0x244016810b08ed 0x48c4eb0d82 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(4,14698537099),(13,8597155617033971507350),(14,136903090692231),(15,1581239),(16,1121499123834781831),(17,563012082002829344),(18,102816619053134),(19,33),(20,126456119214201),(21,2351296),(22,121510666289266),(24,7505115550093174195750185911320626),(31,842273747042017394),(32,1121499123901980838),(33,11437499269896189689875),(34,623992510040907897224212086940),(35,1139547609687597170),(36,16644571322),(37,1121528810715816089),(38,118761148956823),(42,9298276019114752237646),(45,6288116491816483782657345130455062),(48,1558384024166547538),(49,1657386792527913033),(51,4612199478817049763854),(58,114856808354507320143347802),(59,100616522227758),(61,14161666199),(62,1017933924792713330),(63,1878069771741388859),(64,950359589014364275),(65,1035941174261735538),(66,614090803115345220282978926606),(67,9335174024612539990130),(68,616566683083127464639046238323),(69,8670956089283345170546),(70,571994192207938036052506714144),(72,42041886280970316113291997856190177312),(77,1992356458997280227334),(78,37783359595007339110342688),(79,37782289526198685497819162),(80,1117024664419754118),(82,106394143082153009004273696),(87,1139547609418842205),(88,2398324453952643661847),(89,15503917263),(90,1139547610090717298),(91,517972787999858726),(92,9335174026811630264434),(93,1585335794216992797),(94,972828103154073626),(95,75263159303789047847223432),(97,224852074258438),(98,224851805790218),(99,626455695180450689506892840987),(101,896344759624742151614636867626),(102,9297568884150776586272),(103,139104395567159),(109,5132066196407619980652129329676442),(110,27202970889757340920266758),(111,1035948324644380819),(112,68725583904794),(113,792727004046802990),(114,1139547609419317362),(118,131954280636463),(119,12323397862743259406350),(120,1441214007527989280),(122,224306345377817),(123,15089792469104259760138),(124,9335174030110030938226),(125,981884784526180375),(126,940931153109499728501597020192),(127,1288079526508888075),(128,856730678146176996343205036124),(129,856730678146176996345218302044),(131,50033080926233),(132,7505377983706775189520537713655858),(134,101167352160403),(139,37480722140570882396266543),(141,8855473083357954695207),(142,1585335794418778144),(143,6107389981),(144,4612203968122623287321),(145,13355924648405873598509),(146,138551351017505),(147,1504311688626307151),(148,1585317101915709472),(149,1711436585998639212),(150,7708211984170448160507815235772519),(152,37783396267782815871025167),(153,222104838832168),(154,1053963273782313099),(155,9335174029561080242357),(156,8855419053354955046941),(160,9334894775044410531954),(161,13208413748962376736809),(162,116006262300722),(166,74962034712038670164516896),(169,981897980947316763),(170,13490135175),(171,9335110971468977643692),(172,1825612476386348095702638751080470),(173,4362534944),(174,37783101309053562094215200),(175,9150666024530427109408),(178,1288059732145324039),(181,1612345298024603689),(182,114857251103395488465649742),(183,8855491060922825105507),(184,123324010967342509126901853),(185,12765628834200420999227),(186,76473745650164371559727218),(187,886458769066929894236673728519),(188,113652235457531251960594505),(189,105565598990369),(190,115462613704839),(191,76171182126839191988830222),(196,58492806847479776049039025318490538011),(199,7464236253309738532348254556135456),(201,7140235210873996099736209077829659),(203,102815948431406),(204,3283862732437419278342),(206,8080516178031825715357),(207,68725382578205),(208,824194469896388634),(209,8275530155530470405597851094843406),(210,124257364500594),(211,12080971821),(214,414366901993709594),(216,11806997176645314805792),(217,1139543211574140983),(218,2914918868504595922966),(219,1139547609687761010),(224,986391134678147211),(225,960732746783178471124440047654),(226,50029926727699),(229,296757132197665930583560701646404478828571),(230,4243233054551603150874),(242,39881261889489029726236577530265428000),(243,981890282352779328),(244,3394493661132468994062),(245,28110587807869520008265734),(249,172627285393419),(250,1441251944437391392),(251,2515303550009019421672902249234470),(252,517972787932028935),(255,13356005718149585920045),(257,6287829244992428595538186706436102),(258,2454461274771610029127131088437254),(259,8855423559153001816096),(260,954876934147481750),(261,1072111384775679615552410804238),(262,58830448975883),(263,102816619585650),(264,157239759601690),(265,9298212975317508284491),(266,12323100630115722846222),(267,17833574498879821769162758),(268,50031738748942),(271,921139219441970303187357958226),(272,1121528264047124633),(274,8043645207331579052064),(275,6863013045421294633075),(276,9298212957725321977899),(277,66524816007200),(278,9335174018562608398450),(279,139104932790453),(280,226503757791264),(281,14832279698),(282,4169360520860974448654),(285,265743717787500570),(289,126456119353465),(292,563016481593196636),(293,1121520566727778418),(294,4169342507561641214001),(295,62128313196576),(297,1121516714007257202),(300,287),(306,20106906165914918995887324693736341510),(307,120406858940439),(308,279798327561775803252376461318),(309,510089328019528947775805063194),(310,117580801586356887660978199),(311,8634067138824708964486),(312,13577312603838975025229),(313,120960977158258),(314,1017933924523991154),(316,292766415063351325),(317,157240296472590),(318,1010270297401720953201092100168),(321,9297843610326659235864),(322,8855473096551423475744),(324,11806425149669892235296),(325,62128313147424),(328,8080619722334240243726),(329,10200997911),(332,307043890308155370335036063782),(333,562985689696935962),(335,856725236946691794672770834514),(336,100616656707630),(345,3357703781616747544599),(350,14315155337492139024463),(352,309519770349661499355042267168),(353,8855419042366147682416),(356,842273745968218226),(357,131945757794336),(358,9298140900128331350048),(359,252563647029520803487534923786),(360,74962256289203563610816544),(361,175926222979120),(362,309519770608100567270501572640),(363,1080977172749492282),(364,1441187618644951072),(367,409871000759820320),(369,1121522765348323442),(370,138544572661792),(376,100957333674368742474727496),(380,1135026966689980494),(382,9298280536463375671411),(389,57494912096922703531031275544233787398),(391,8523382169133691535474),(392,1695790),(393,911200040096166714914433204272),(395,104575478007445985117290511),(397,1080977173152145472),(398,1499200),(399,15828252253636304527392),(401,27506161805062804009533446),(403,409860004502568982),(406,614074481251185410437558829079),(408,9298276030116109803634),(410,131953072807968),(411,7383693401798483610300884095459404),(412,15054128499943426088992),(413,60149737269758787654810196241998233606),(415,117279825469335655615569952),(418,12886179873),(419,1581110),(421,185710652966751841188820770839),(422,43435876941838),(426,7261682063566002567025611843829807),(429,864759304283488283),(430,9150638968851158327395),(431,8043645190834743615543),(432,11142914389987408789518),(433,70729060313450380912541810),(434,118761349914771),(441,10551902445167423258650),(443,8855274924974552252467),(446,1585335793613381664),(447,1837530776011939919),(449,68724845707293),(454,7121285479051029528691),(455,1585329197416046624),(457,7018421859325961128904144206430234),(458,563016481593237611),(459,307042983687456023622700843014),(461,1522279352187379730),(463,9335174021861546049650),(464,264947279290040654981142601738),(465,14698569842),(468,8458388799046729633446774136520730),(469,981901281160478835),(476,12323397901226233946126),(477,869293695874343065),(480,113252852039702),(482,11806425149669892284448),(484,9187577553474769535182),(485,9187577559522083487950),(486,131954280620064),(487,7464798281412636652810498506088480),(488,6491128712119761822664052644716562),(489,886396504000112935318688727112),(490,986350996462764054),(492,981890284365807643),(500,1974350),(501,4427619444241717592088),(503,14564294809),(504,9187519001732012286066),(505,120411020378226),(507,136903761952921),(509,1035941174060408946),(511,14315218387336159625248),(512,65287528696793287098974222),(513,563012081130143773),(515,50032745381907),(523,213311497658440),(526,9298280541962477576307),(528,224306613780509),(533,139103053766856),(536,124259512238194),(538,12766119758996068589627),(539,9150512907648506642489),(540,9335174031760170688684),(541,11544100897),(542,68727262249052),(547,126456722931745),(548,1842015682263515158),(549,8634112156672665083962),(551,193520221159456),(552,8634112154473641828406),(556,126998894870554),(559,15436898419),(561,76171182054774992290717728),(566,1135026965348057115),(567,91277847448039477437923375),(570,14905446625006609326090),(571,1139547609688113266),(572,6490532023206920968054703158140934),(573,1711436585663037469),(574,63779392602162),(580,569518309140589345071086034976),(582,36271648864101102147436584),(583,297139463225581012236298698758),(584,1139531115805499549),(585,1837518681048088601),(589,50184320121860138040179832348880232454),(590,1441214007528063023),(591,95664692748314),(594,68727262290027),(595,4126125166683064173642484422395012804478689324),(600,481935193277063238),(601,916146359274931756155043266610),(603,15090724712026558668814),(610,34155069282443335357956118),(611,113252852039706),(612,33853944816841031007174696),(613,13651108582383788711955),(615,96723363547906793613565984),(620,777520040665255826518918438959),(635,284758549830683712087677796358),(638,1441218405574565920),(639,1657386792527724592),(640,124258908258418),(642,14831714336),(643,8855274860649296289824),(644,4612203982968177778714),(649,11142869348493576978446),(651,134704335839346),(654,2292058378761886241077369967296518),(656,1121515066619011186),(662,3408064),(663,8855364939789139042336),(666,37481165033591828967522336),(668,139104933027954),(670,76473745650164370754699433),(671,1080983769819512859),(674,517946396431958042),(675,74962034874184199735730190),(676,76171182126824892633342016),(681,1318502717786347765770225310580742),(683,1693419988130267192),(684,1693419988130136120),(685,414381199000559658),(686,1288149352677900310),(687,43433863675930),(689,11611078689),(691,1121523865061097589),(694,43433863675926),(695,8523382169133624426646),(696,208915598835820),(697,208915598835804),(698,208915598770268),(704,424),(705,2147663886),(706,9150666053128802877545),(707,842271545871089778),(708,120410080493682),(709,1585333594590093344),(710,6174736416),(711,1017928977057505394),(712,30790016974870),(713,1139547610761887858),(715,213856219643910),(716,13651153631026661179442),(717,216055242899462),(718,218254266155014),(720,222652312666118),(721,224851335921670),(722,224853617901608),(723,3449143),(724,413),(725,3514655),(726,3547451),(728,8634062628076712738963),(730,4612203994514123972650),(731,19646963250823611354791942),(732,432),(733,420),(734,409860005374984217),(737,2066283061724913516558),(739,416),(740,3547423),(742,1504245711217672239),(743,837770147750010995),(746,463901001343385614),(747,3186983),(749,428),(751,3186987),(753,124259646742642),(754,124259109585010),(755,2147696662),(756,3547439),(758,4132304886632685076520),(759,3186995),(763,136904366006386),(764,1139547609621012594),(765,76473745654661923538010226),(767,1292563332980850710),(768,3547447),(769,1035930179346415643),(770,563012083009577008),(771,1873559573567758368),(772,3416379),(773,1121516167875862643),(775,1441187618443493401),(776,1441220604597829680),(782,3547457),(783,3187015),(784,569508639874179046496250413171),(785,124259512262770),(787,3318099),(788,119850727112726),(789,224306009833544),(790,68725584363552),(793,5906235424),(795,3383631),(796,3481935),(797,3514703),(799,68725584298016),(800,3187027),(802,623997044287575771271648575603),(804,1414189110826254383),(805,1121520564580032626),(807,6899902034917157068915),(808,3514715),(809,517972787932479526),(810,37480131907821365445066780),(812,63779392733266),(815,1139547610090455154),(816,120411019862130),(817,1099002566443196530),(818,134155586986098),(820,6174670880),(821,8195009592078595304595239553302568),(823,3449191),(824,3481959),(829,9298239943588489093232),(830,3416427),(833,8338874179505261527154),(835,1053958323832209555),(838,120406859235442),(839,58827831918639),(840,3959832618),(841,3449203),(844,517972787932512298),(846,26391433527334),(849,129357461041233122621079567),(850,463901001410535438),(851,102266997989527),(853,68727597850716),(854,50032946708506),(855,62128581705807),(857,63225878470682),(858,6863017558368448749683),(859,50031738748950),(861,238048629882912),(873,8634062628074497851506),(876,842273747041992818),(877,35737886392352),(885,569518312498392242719450267763),(886,1288072927291637782),(889,1139547610493419634),(892,58830449360938),(896,6899902032168378056819),(899,981904029939548275),(924,100617260425262),(931,1080983771161509969),(942,9335174016363585175666),(946,58827831894042),(949,120411019985010),(952,1892398),(955,1925166),(956,106114617417881),(960,13872514559911175979064),(961,109412398870107956041179215),(962,35737819152409),(963,517973337956999210),(964,1288079525166710806),(966,70730646877534465519370282),(968,108203325485551235583762470),(970,123315008812106704795304008),(971,8855364999164310536224),(972,4243233054552609906714),(973,1035947773545725979),(983,1058466873409683663),(988,11142297321521979711530),(990,114857251004273410274369643),(996,1288079525569585166),(1000,11437526296992653131814),(1006,136904768422041),(1010,3514721),(1014,707150362641645626),(1017,1121523315305357481),(1021,3099395317540793450536),(1023,1139531116141191322),(1024,3481903),(1027,172635338530842),(1030,3416445),(1031,136905573728409),(1034,213310893555784),(1039,842267148361449518),(1045,3416411),(1051,13208413754460270542886),(1054,8634062630277010899082),(1055,8486484158686758821927),(1059,15436898479),(1060,1918659564040838266886),(1061,32340684347767820887670790),(1062,11142315338119445266446),(1063,9150639008432972570679),(1065,12550733981),(1070,13208332681418425950255),(1072,990912328639144083),(1073,3481963),(1075,1414193508872806426),(1080,186372858675272),(1081,9298086821201158496334),(1086,1711436585461702748),(1089,1035943376841785478),(1094,121510129402006),(1096,115462613680263),(1100,8634112159971199967296),(1102,9187577558973267247304),(1103,9335151511563212128460),(1104,1914056233065988110),(1109,138555110105300),(1110,68723839205408),(1117,1288149344155074582),(1119,1121530462131003561),(1127,120410617782426),(1130,563016481593032760),(1134,68725584314442),(1137,1441220604597829664),(1143,139104932995265),(1147,10067058771),(1152,128650578813027),(1158,1035946675645563080),(1163,13208413754460270772294),(1175,827043686533867342118183862342),(1176,1058466873409683661),(1177,4206335084793312657414),(1181,891425031574052344718489616454),(1183,986403780672577675),(1188,96718234826095207838384153),(1193,127007687098503),(1195,842273747645841542),(1198,2878016373705731555334),(1199,1666466560019808338),(1203,309517956997911143298609086504),(1204,563012083009781840),(1213,4206235996809310306322),(1223,1378133375638200343),(1227,14496743495),(1228,1630361895557636173),(1237,30829305680793252013359110),(1238,76473192009122789901680778),(1240,10268893322),(1244,1666466566462398514),(1246,120960977158219),(1249,16980074664),(1250,121510733349021),(1253,16711885004),(1257,1121523865061171353),(1267,842273747646120104),(1270,1288059731944095769),(1271,130306826453197),(1278,9335174029561080512725),(1280,1121523865060548665),(1285,1842034374364004401),(1291,2877899250978160459782),(1295,1121523315305160857),(1302,842273192118280246),(1303,224854087524358),(1304,11806479223652350337056),(1305,114859759342597481028821024),(1306,1747432393037717551),(1307,222657211752454),(1309,1819489987075645487),(1310,102816485294234),(1316,1288079523354746894),(1318,1139531116342476954),(1326,562985691509047338),(1330,31131758528153741401669642),(1333,11437499272096421175334),(1337,13651396827605965365330),(1342,13651113095330943262770),(1344,13824811023),(1346,9298140903427403153440),(1347,1572897),(1350,927843788289327131),(1351,1080966175620202523),(1354,1504264403250921486),(1355,238046415110158),(1356,927847080649941007),(1357,17531121683048928624328710),(1361,139104597278893),(1363,138553096110173),(1391,13355929156955920621615),(1401,1049465171511754958),(1405,136903292166328),(1407,1080977172481056822),(1413,1974318),(1435,9150404784419448447030),(1438,990912328102273181),(1439,1058466323049701515),(1445,120410617364555),(1448,101167352037511),(1452,11437499272096421175318),(1454,8486430115490425069607),(1455,126447528566823),(1456,126456051392551),(1463,11142887295272121319438),(1469,9150620988537844391975),(1474,1819518574713471015),(1478,4464621008333423632416),(1482,224308761436232),(1490,213858971246598),(1496,213858702778378),(1498,2877899264722257174534),(1499,13872496542763753201720),(1501,891425031574052344718489354278),(1502,13097454030553205587974),(1503,11437526291494759424041),(1504,767614100285683728870908674075),(1505,2029376059480614297610),(1506,2176950012070290743302),(1511,222654258888719),(1512,1918673077040220094479),(1522,1010267275345448851108805279782),(1523,7261399777570449922909246547361830),(1526,563012080190742560),(1538,1585399016404410400),(1542,16107814993),(1545,62126769430560),(1549,8043645175990665609248),(1551,25390246441301327309316143),(1560,4612095881731566329888),(1569,4362469408),(1570,198465539989514),(1580,1121530463137374361),(1582,1135035763588415581),(1585,108203104088588605979025455),(1589,136904768495769),(1593,1277985),(1613,12886147105),(1619,10552519438315299397664),(1621,1117012566838542363),(1625,1135043456009175133),(1626,1135020366264770638),(1627,1135039057962598493),(1632,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572718 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dba023c02d008d 0x118c06c8385013e 0xa22085c74705ae 0x1640b2428984ba) (w 0x24408582e482cb 0x12426e808d0d96 0x64417685cc811b 0x6ac34085df0b2e)) (q (w 0x4a407f84ab066e 0x16ac31d86f90cfa 0xc9429684070cb6 0x112c39285a90bb6) (w 0x682048c7230e3e 0x136c048810b81b2 0x23720d5c4f10ad6 0x160c1b4890d0722))) (q (q (w 0xb8631683df0c7e 0xc041d6800d0645 0x24341ed84010dd6 0x34c170808f021e) (w 0xe041ef8393083a 0x18fc31685ab0ca2 0x1cb438f84190bb6 0x43613b810c85c3)) (q (w 0x36436b84190a11 0x6ae02481ab05c2 0x10d213bc0f90dad 0x474328808f07be) (w 0x170432e86a30f12 0x139c033807f0d82 0x19a03fc41901b2 0x19e27086c100ba)))) (q (q (q (w 0x18341c8808f063d 0x62c14e855b064e 0x19c3a184e10d82 0x9dc03f841901b2) (w 0x12404681ab0d8a 0x29c1fd40678d96 0x29e283877680ff 0x29e05382df0eed)) (q (w 0x184c27380f10d81 0x29e05387450b52 0xbb420380ff0b2d 0x19a419285ab057a) (w 0x1c942ed86330962 0x42c391871f05ae 0x19e033808d014e 0x1294471847f1401))) (q (q (w 0x3bc08a40a792d2 0x196c31b86670b92 0x2e44e5847681df 0x19e03386ca8173) (w 0x1c6a078c2e10e41 0x42e06c80e10d66 0xfac4fe83030dd5 0x23c04a811d87ae)) (q (w 0xf7c1da82cd0bce 0xb5c0c98129071e 0x1c7c393870b0f2e 0x16a432d854d0e42) (w 0x64e2ed863b0b56 0xdb403283030645 0xf5c17483ab0dd6 0x93c1ef89fd07b6))))) (q (q (q (q (w 0xc5c20a86d1070a 0x136c2ed86510c76 0x23c024810b01b2 0x19635b8219001e) (w 0x36403288670e1d 0x44a032c5b90b5a 0x1d440b282690396 0x7943a3873f0e22)) (q (w 0x194085c5db0b56 0x23402484db0326 0x1b2a032c4a300ce 0x1d2a066c0f9019a) (w 0x1b8402381ab81c2 0x54c38785bd0397 0x19c36280cd0e7e 0x1cb2066c0650092))) (q (q (w 0x18fc33483df015e 0x1c7c39382d7049e 0x9a43b740af8e42 0x86404f800f0e36) (w 0x27e0d580d90d6e 0x2bc06c802d0172 0x23c13483b88357 0x131404c83df0c76)) (q (w 0x1c443a886330bb6 0x2bc0d587470e7e 0x19c0248065019a 0x2442b580f080cb) (w 0x24627880490e42 0x16b406c88670d85 0x3c604880cd8b72 0xe441e583f50449)))) (q (q (q (w 0x115425985110a46 0x1d34388874f03f6 0x16ec349809101e2 0x120c08440918092) (w 0xed44cc808f07d6 0x131404a845507be 0x42c319866903f6 0x1d1c39f87110ea2)) (q (w 0x2440c980cd0e9a 0x14b433786930cfa 0x234024854d0b76 0x2372048c06500ce) (w 0x3e4396862d0736 0x3fc0b280030c86 0x176c19285ab080e 0x33638f870b0e4a))) (q (q (w 0x1d2c08180ff0741 0x16ac32887690e36 0xe7c2ed86b701c2 0x33606680d908ba) (w 0x148402581a71789 0x8ec12e825707ea 0x1e1447186e304aa 0x16a430980f90eae)) (q (w 0x1cfc2ed85ab02ca 0x12e06687210e22 0x36422e839f013d 0x1d5a04fc04b015e) (w 0x1d443a7809d073e 0x1174048804b013e 0x234024854d00ca 0x7a437f404b80ce)))))) (q (q (q (q (q (w 0x1962098433151e 0x18f41eb85c904f5 0xe1411a837107be 0x13ac29786c080cf) (w 0x13742758334811b 0x27e23c809a8123 0x2be1ce83ed1219 0x744310800d013d)) (q (w 0x354068808f03aa 0x157c2b68c430c26 0x37c27086c10b52 0x12c04886c5046e) (w 0x7ac26585a2813f 0x31408a85e700b2 0x1c94225899901ea 0x1b7401784e707ce))) (q (q (w 0x37c2e780890016 0xb5c31983df0cd2 0x16ec34985db0b56 0x141c29686c10cfa) (w 0xa0435a402f8092 0x282c246827c818b 0x139c30783e70eb2 0x76c36080890dca)) (q (w 0xe3c1ef83b503ba 0x1d6c14282311826 0x196c30980df0a9a 0x3012066c5a90d12) (w 0x3c62d4865b0826 0xe4429189010cb1 0x139c09d81351546 0x37c09b80f10016)))) (q (q (q (w 0x12c048809f019a 0x31602480c50b9e 0x1d8c1ef89970ca5 0x16a432d838f0b1a) (w 0x5a411187fa81e3 0x107c0ff850b05d6 0x194c05b88ad11c6 0x184c3b1876f08aa)) (q (w 0x3e62dd86930b52 0x3e41c28215049d 0x139c1c8813d01e2 0x160c0478883044e) (w 0x176c31d80df069a 0x2e940d040f18b9e 0x184c1c7876f067e 0x3e62d486a90cb6))) (q (q (w 0x59c0ef8ba50bd5 0x22b447181ff0342 0x184c3b1876f08aa 0x282c5ca41038b52) (w 0x1da430783e7115a 0x112407a410b8dce 0x29c4cc86ef0332 0xf7c044810b08aa)) (q (w 0x184c0818385049e 0x14c27380f90b52 0x6e406280f100b2 0x334296867d01be) (w 0x12c048809f005e 0x24c23c40898092 0x7640ea81d10dd2 0x8842af856d1886))))) (q (q (q (q (w 0x16a430980890d82 0x24404f802f0092 0x2d2017c6c90096 0x19841374089908e) (w 0x2bea049c41307be 0x22c22e84310d4e 0x233c22089c50152 0xb8c03f840d0d1a)) (q (w 0x24a044c3a30112 0xe8c127838f014a 0x22406081a08117 0x24403f808b0e4e) (w 0x196c025802f09c2 0xfca044c0490b52 0x23c4e581b505d2 0x104434688cf0642))) (q (q (w 0x201c28040938746 0x81c1d184db08ba 0x30408985c10c12 0x1b1402e83a30126) (w 0x24402480890d82 0xf22017c04b005e 0x2261d185390bf2 0x179a017c02f0d91)) (q (w 0x48c253409182b2 0x2dba049c45502b6 0x16e42f4805d16c2 0x138436084db07d2) (w 0x27e01784dd0d8a 0x44a052c2c10ed1 0x16ac0b28269145e 0x26f416740c58bb6)))) (q (q (q (w 0x30406a80d100ca 0x310c2af805d03b2 0x23423084eb0d82 0x27c01786c50d86) (w 0xe444af40658096 0x56a046c90d113a 0x4ec29e80cd84aa 0xfac06189ec81bf)) (q (w 0x234181862b0caa 0x139c392844b1332 0xf7c1c786c1076a 0x1e5c393850702ca) (w 0x15ac1fe854d0e3e 0x176c2d585a90cb6 0x19f436185bb0d26 0xbc04f80650a5a))) (q (q (w 0x29aa078c0490096 0x7645d2811b0386 0x16ec2d38c430abe 0x16ac0b285b90bd2) (w 0xed40d140f58bb6 0x93c1c78269018a 0x59413c85a90cb6 0x310a062c5db0b56)) (q (w 0x3143ad87630126 0x153407a86c109ce 0x1a4c337856b07fa 0x124296867d0b76) (w 0x272c11780de8127 0x9e437b82c702ae 0x227c4f7857e81bf 0x143428885230722))))))) (q (q (q (q (q (q (w 0x37c3a1845501eb 0x24c3a086f70866 0x1b0c078827903f6 0x12c2dd8693013e) (w 0x124032845f005e 0x24e01786c280cb 0x97412b81a9042d 0x238c52e86b303e6)) (q (w 0x16a4309876f1886 0x16ac0b285b90b5a 0x29206fc1fb0bb6 0x184c60980c5014e) (w 0x93c1ef83850b52 0xff436284e301be 0x12c04f80650126 0x93405340f18092))) (q (q (w 0x107c370825707ea 0xb5401188ad11c6 0x1c7c3a587450242 0x24c2d4861301e2) (w 0x24e0248065013e 0x3c61da878507d5 0x3c418180af0c89 0x1c9c1be83df071e)) (q (w 0x196c2a6872d0f2e 0xb52057c6c30b52 0x3142d48613014e 0x37c1c2824f07be) (w 0x29e36183fd015e 0xb54011818f1159 0x1d0438f874b0e8a 0x16a434486c3014e)))) (q (q (q (w 0x27c03280930047 0x196017804b0092 0x53a049c1631355 0x27e2cd85d91502) (w 0x29e29c81b70871 0x182057c12f0035 0x176c32883d70722 0xa0c07d4061811e)) (q (w 0x184062c3df07ea 0x29c3628629012a 0x1dc2030c01f005a 0x1adc39f80a78ada) (w 0x37c053871e81bf 0x13ac65386c081bf 0x1d2a078c5db0b56 0x47c07086f7058a))) (q (q (w 0x3c6078873f02a6 0x3c4390832d0e3d 0xd1c030801f01be 0x1bbc06c80e080c3) (w 0x148c2b2828f01f6 0x3141eb83910a1e 0x23c2dd8693003e 0x3c606c86b281bf)) (q (w 0xfd4275812707b5 0x7c07880fb0e8e 0x23bc04785db0c76 0x37e0fd809501be) (w 0xfd43ee80af0ded 0x1cfc370811f051e 0x18a4047809501be 0x1b2a057c6c500c2))))) (q (q (q (q (w 0x18603080df81e2 0x7142cb841707fd 0x4a40b280ff065a 0x1cac390871f0b16) (w 0x196c2d580af00c2 0xd1c00f85a90bb6 0xb3c347832e80c3 0xd3451780d50c6a)) (q (w 0x7ec3b8805d0abe 0x26404b83fd08c2 0xf5a057c0610d8a 0x99436a40f98ade) (w 0x179c2b6805901a2 0x2bc36284610b06 0x14345de845680b3 0x7ec02a868f0d22))) (q (q (w 0x19aa081c5bb0d26 0x44c3cc8183179e 0x1a4c2ed85ab0a8a 0x7ec2dd85a7177e) (w 0x42c1628a8c8217 0x26427586c10206 0x1c7c3a48461012e 0x4404f410380b2)) (q (w 0x91c01980d104c6 0x40c2c185e70b22 0x1c7c0fd85bb0b4e 0x16623080590e92) (w 0x18434680c108b1 0x127a04fc08f00b2 0x27c38f874309d6 0x23c271868d0182)))) (q (q (q (w 0x29c04fc06100b2 0xf7c216830e814f 0xe8c1ea8273119e 0x29c2f380c1151a) (w 0x1660308059013e 0xfd440789b907ad 0x24c123409f851e 0x24e0fd8b5901a2)) (q (w 0x179c2b680530d8a 0x11840b280af0b06 0x16ec2d385db0b56 0x25404f86e0814f) (w 0x27e38f81fb011e 0xcc0088a810125 0x27c2c185e7048e 0x1a4c053871f03f6))) (q (q (w 0x16423085bb0b4e 0x137403386e8814f 0x1dac1ee83f505d2 0x17404780950746) (w 0x16403084eb0d82 0x1b0402e8583014e 0xfd43b5406789d6 0xf0404780950dc2)) (q (w 0x29c27586c100ce 0x13a41a3806100b2 0x1861f780f880b3 0xb6c0f181e10875) (w 0x158c09d40678232 0x1660138058814f 0xa3c1468287014d 0x1e645af8bc0814f)))))) (q (q (q (q (q (w 0x169c0c5834703f6 0x1642dc85e90b76 0x75c28e40af8d9e 0x117400f807c81f3) (w 0x2be36080af00b2 0x40e3b780e10ea1 0x17545e0805701f1 0x35429f846f028e)) (q (w 0x16ec2d3818b0f36 0xd1c3b285b90bd2 0x2bc36086cf00b2 0xfd400d87dc815f) (w 0x4bc095875f051e 0x1d8430186e50976 0x42e2d486a900b2 0x144428683b30731))) (q (q (w 0x191c08584550233 0x23c04c8095145e 0x34406c85bb0d26 0x61c3c3410b83f6) (w 0x11542868b85097e 0x91c00885a10126 0x6e4085858316b2 0x3542dd86930b4e)) (q (w 0xa008c1fb01a2 0xecc1cc864302ee 0x1154288850d0a46 0x7ec008875b0062) (w 0x16ec349866f0b4e 0x34406a80d900b2 0x1b3c22e801f00fa 0x4602c8347015e)))) (q (q (q (w 0x21f41cc842310e1 0x115425985110766 0x16ec34986a903f6 0x12ec03180d901a2) (w 0x1d2049c5a90d12 0x1d62d486a9172a 0x1d451780991175 0x14fc23684bb00c6)) (q (w 0x1b3c06c80110f36 0x176c2d585a90d12 0x1f2008c059068e 0x1d8203ac01f0d66) (w 0x17a085c74d01c2 0x168c2d98b95071e 0xd4257405f8b3a 0x12ec031805f006e))) (q (q (w 0x19f42d486890cb6 0x176c2d581130b8e 0xa3c00d89d28243 0x6e047801f018a) (w 0xf844bd826d1029 0x6c3ba853507ca 0x1ab408f8705025e 0x1acc09087570dde)) (q (w 0x176c32881b90d9e 0x179c04a8099012e 0x4403a810b0206 0x1641a380af08ba) (w 0x6e02c86cc8023 0xe3c1a984f307a5 0xc8420984ab0cd2 0x2934208840d0606))))) (q (q (q (q (w 0x144428683910766 0x16a432d81fb08aa 0x19f42dd86930cde 0x30400f807d0b8e) (w 0x3141628a8e818b 0x1b2c02c845d0036 0x1de437d401b81b2 0x3163a686e5023e)) (q (w 0xf8413885a30f29 0xe3c029858b0902 0x196c39f8755049e 0x1b82081c5a90d12) (w 0x40c0b9830b0776 0x176c32885ab0372 0x1d440a687448207 0xe7c34183910206))) (q (q (w 0x1acc15f84ed07f6 0x26404a8075018a 0x179c089808f012e 0x16ac008856b0036) (w 0x117400f83470bb6 0x4605786cf00b2 0x4200dc0a700cd 0x19e2738011804e)) (q (w 0x52c2c18013106d 0x4e2dd866f0132 0xba437483f507b5 0x18d419785cd152a) (w 0x25404f834d145e 0x18ec047810f0132 0x3542dd86930bb6 0x16e2b6805a80eb)))) (q (q (q (w 0x88c3a481450109 0x60c0b3884904b6 0x51c2ea86a514d6 0x19b4323811908ae) (w 0x3440878a2f00ea 0xff434984a301aa 0x44272805b0132 0x1b042dd85a703f6)) (q (w 0x131c00f805900ce 0x19c360801109ca 0x3e43dc407581be 0x1d043a28085852e) (w 0x15b402b84e500b6 0x30406a82670b06 0x16e42f485bb0b4e 0x24c41f786e080b7))) (q (q (w 0xf7c2c684130f5e 0x23c04a876b0746 0x16e02d855f0bce 0x119c655847f18d5) (w 0x9045e2845b04b6 0xa5c0c181d70cda 0x3ec2ea86a5145e 0x19bc2d3810f0132)) (q (w 0x16441f879b0b76 0x21204fc0d9003e 0x27c2c1824700ae 0x3543cd853f107e) (w 0x16ec2d3801f01b2 0x21602c85b90bd2 0x1d2204fc1cb0e7d 0x2d7404f84670902)))))))) (q (q (q (q (q (q (q (w 0x16ec33787410e8a 0x14449984e50abe 0x44c04b8099012a 0x1d402d80850bce) (w 0x1b0400884a3003e 0x16403385db0b56 0x19e1f2828a8023 0x460138011068d)) (q (w 0x7ec347407589c2 0x99c2ea874c810b 0x1572053c0c1021e 0x7c06c80a700fa) (w 0x176c2d5818b08ba 0x166360808500b2 0x1b0402c855f07d1 0x7c36780750d86))) (q (q (w 0x9c00884db0022 0x25c4ae40118d8a 0x15c27b40598132 0x16ec2d38583048e) (w 0x51c02b820280eb 0x168423a40338066 0x175435280390352 0xe604b8099021e)) (q (w 0x14c089803b1529 0xfbc02682088077 0x452026c2e705e6 0x172430081110066) (w 0x14e0fb885c8067 0xd92053cc0d0cd1 0x21cc53e40af874a 0x2b7a062c7410e92)))) (q (q (q (w 0x187c178405380a6 0x2d2c37c40d1857a 0x16ec34985110722 0x37e0cd86c081ab) (w 0x1a1a07cc1b909dd 0x193c36040fb8372 0x4560dc89ac8207 0x16c208cc1b906c5)) (q (w 0x704360411f8372 0x48e0a086c08243 0x12200dc01b0d81 0x4436340498022) (w 0x15944dc8af2824f 0x22401641298ad2 0x95409440b98172 0x51c127824107be))) (q (q (w 0x1ccc39b872f03f6 0x16e430080110e3a 0x304c095c5bb0d26 0x1ba41fa8128825f) (w 0xddc535825504be 0x4ac09787270236 0x1a4c2dc8601046e 0x1ddc27280b90b76)) (q (w 0x4454340b98092 0x1c7205cc0b90237 0x159a094c0110a0e 0xe44234847d08fe) (w 0x23c1ed83d705d2 0x19bc2dc8601048e 0xb0436b412b8b76 0x14402b8552825f))))) (q (q (q (q (w 0x4ae1fa812a826f 0x1b120a0c0110799 0x49c05c84a3025e 0x4be0138141004e) (w 0x1d4205cc0b90dad 0x16c05c8bed1862 0x8dc3bb86c5024e 0xc6c60d405b825e)) (q (w 0x9c02d40b98e7a 0x106407e862c80b7 0x3f62d486a90c26 0x9aa02dc4db00b5) (w 0x1cc41ec873d0832 0x1364308412f8022 0x50630e86010b5a 0x1c7202dc4e300b5))) (q (q (w 0x440bd801100ca 0x18ac182892e828b 0xec07b414b8c6a 0x176c31d85b90b92) (w 0x2be1fa80ae81ef 0x1cd444c80c70d65 0x194063c05b0022 0xe3a0a6c1450022)) (q (w 0x1cd425d80f702e2 0x1ccc39e87370e5e 0x3de2d486890cb6 0x3dc02482370045) (w 0x4402d8145029a 0x3c43a740238622 0x3641fa835e81e3 0x148c0e6815b113a)))) (q (q (q (w 0x1a4c0fd84550a1a 0x16a430982890b76 0x25c04c8bb481b3 0x1e6c3c487c90a8a) (w 0x172400880d90e9a 0x36602d80f10b72 0x362078c53f0d65 0x31c07883670c16)) (q (w 0x36636280230092 0x3c600883d90d65 0x16c359809308d9 0x24c3cd810a8127) (w 0x8dc07880a50586 0x364362802300b6 0x4402580c68127 0x12c09740a5828a))) (q (q (w 0x8c0498145014a 0x1d62011c0270022 0x1d8c3b38743079e 0x12e2d486890cb6) (w 0x1d6a049c25d0bd9 0x4a401140a582de 0x11bc27a8ade818f 0x1cdc39a889906aa)) (q (w 0x4aa06cc2370e66 0x1274373814704aa 0x16a430987630eb2 0x8c06380d903f6) (w 0x16ec33785c70cfa 0x4402d85b90bd2 0x1d8c5c689490ece 0x31c06c85a90c26)))))) (q (q (q (q (q (w 0x19bc2e3867d0046 0x16c2dc85e90b76 0x31c0fd868f0022 0x192011c0270046) (w 0x8c09384e90022 0x10ac06d40238236 0x8c11b839e80cb 0x2ce1fa80b2818f)) (q (w 0x16c063877108b9 0x13a422e40d98092 0x36e02d8049018e 0xc941ef80870e61) (w 0x3c639b872f0d5e 0x45c16982390d39 0x19240f780db01e2 0x12e41a785930826))) (q (q (w 0x184c2d6867d15be 0x16a42dc85c70df2 0x117406c86cf0316 0x15ac02480c708a6) (w 0x1b14011805b0022 0x27436740c78dae 0x8c02486d10a9a 0x46c02d8127018e)) (q (w 0x8dc5b08a6a8047 0x1ee204ec5b90c02 0x8a063c18503a2 0x51c02940d99616) (w 0x1cd439988990316 0x16ec2e3867d0cde 0x1b1404e80d880a7 0x21409586e6813b)))) (q (q (q (w 0x1d6206dc1fb028e 0x3c60fd80db0d1e 0x36e12f825501b5 0x27412a825f01e1) (w 0x15ac02d801100a6 0xe7c06c80490d8a 0x12402d823708ba 0x27606384a680a7)) (q (w 0x14e01184dd00a5 0x56c12b825d17cd 0x112c3918147018e 0x13c400887250e3a) (w 0x19bc2dc85e90046 0x502078c05b0b76 0x2143b4875901b6 0x153406c80f10d8e))) (q (q (w 0x14c00885b90092 0x1f2042c02700b6 0x16c042845d046e 0x31c0ea813680fb) (w 0x8a43b087b90baa 0x14c2dc85e90ed2 0x49c06c86c500b6 0x8ec02b8bc480a7)) (q (w 0x3f40a3874f109a 0x16e42f4807d0912 0x22b40ea81d10092 0x14c471825701b2) (w 0x1b1402d85a90c26 0x8a024c11b024e 0x8e361804909ba 0x15d2024c07b02e9))))) (q (q (q (q (w 0x304c18840538832 0x137c08d81270da2 0x8c017812680b7 0x4608d805b0022) (w 0x8e37b819f0e95 0x42017c2950021 0xaec008405b8562 0xdac25b842080f7)) (q (w 0x7d4363407d871e 0x2162d486130daa 0x4415d805b068a 0x3661578010818f) (w 0x36e3af85b50ee9 0x1da42c2884f0f01 0x16a434f87150ece 0x245c03e871a81e3))) (q (q (w 0x11542da80cb0df2 0x16e42e485a90cb6 0x19c2c088630ce2 0x1d84201874080fb) (w 0x12da03ec07d0197 0xce41c186f906d2 0x1c5c3a2876f014a 0x17242d4865b00fa)) (q (w 0x36c3b6407d8b72 0x36c639807c81b7 0x60436780d90d7e 0x8fc06a40f78622) (w 0x98422a87910122 0x1c6c3a5873d0ec2 0xbc2c0867107fa 0x19ec32c4091872a)))) (q (q (q (w 0x20f41c88091014a 0x36c03e86bf01ce 0x3dc013801101e2 0x440c080df0622) (w 0x1a41068a9a8123 0x38c02781130b06 0x4f400c81cf0352 0x12043c889170626)) (q (w 0x17242d4868908aa 0xbc2c086710b72 0x259a00cc07d0196 0x50c0f8847b07c2) (w 0x19ec1be858b0176 0x1d6c3b780a50062 0x196c00c87170e8a 0x160433885a90d52))) (q (q (w 0xe3a00cc5bb0d26 0x643a4876d1966 0xc4406c86bf18e6 0x2442d4865b0d9e) (w 0x152200cc777018e 0x16a43098395099e 0x1b4436a802701e2 0x663bb80c70032)) (q (w 0x16d43a084030df5 0x1f60c086d70063 0x1dbc37f8c0d0705 0x1b3c02d80d900fa) (w 0xc4400c87770036 0x87c5d8869480fb 0x102c06083910bce 0xed437c8321081e))))))) (q (q (q (q (q (q (w 0xe3c01d84550826 0x1c6c3a58761049e 0x16e42e485a90cb6 0x16ec34985810c72) (w 0x20f2018c0310123 0x28f415481030102 0x25c02f40bb8022 0x31e00786f100bf)) (q (w 0x31c201805f0e1d 0xe0c37d405f801e 0x12ec02f80630712 0x1a2432d8031006a) (w 0x179c36b86d10b52 0x16c05d80c10226 0x6c188807d01b2 0x1ddc2dc85c90d9e))) (q (q (w 0x4202fc0190a9a 0xad4008407d8556 0x32e2c38010818f 0x4206dc0eb0021) (w 0x39c00840e981d2 0x3ae153801081cf 0x42078c2a30021 0xbc0ca40f78552)) (q (w 0x40e017820081fb 0x4208bc02f0321 0x65c008411b841e 0x37e06f8010824f) (w 0x42094c2ad0021 0xadc008412b8572 0x4de1528010825f 0x420a0c02f0fd9)))) (q (q (q (w 0x3ec00841458b1e 0x536516801081f7 0x420a7c8610021 0x192c0084153927e) (w 0x5661c6801082af 0x2a6a08ac1150021 0xbc4c74163805e 0x5be4f3801082cf)) (q (w 0x420b8cb3f0021 0xbc06e41738cc6 0x5d64e1801081bb 0x4208cc1190021) (w 0x1b640084177967a 0x60e0ce801082f7 0x4208fc11f0021 0x4840084025804a))) (q (q (w 0x10602080108243 0x420c3c2c90021 0x694008418b8e02 0x48e0918010831f) (w 0x420c8c81f0021 0x84008419392ae 0x65642980108043 0x4201fc03f0021)) (q (w 0xbc19d40118922 0x66601783d0832f 0xca01cc02f0071 0x1ddc367402f805e) (w 0x15ec4e588be8067 0x4dc207842f0856 0x1be419080c70276 0x49c366818108aa))))) (q (q (q (q (w 0x5da09bc0190066 0x12bc1c783210826 0xc404884bb0f1a 0x160443185a90cb6) (w 0x19a406e83728063 0x5dc06a841303fa 0x5941fe80f301ce 0xca419085b90b92)) (q (w 0x28cc04940918df2 0x24465b81b111c6 0x1dbc05287870986 0x1c5c39b87450eb6) (w 0x16a435486130062 0x15343bb8033026e 0xc440c0805f0032 0xc8400881248067))) (q (q (w 0xd1422386990b6a 0x60401986d10d9e 0x52a008c05f0eee 0xed421280970b46) (w 0xe140b2803b0bce 0x1d0c060824f071e 0x1d8c37e83110176 0x16a432d83fd0e2a)) (q (w 0x160431c85b90b92 0x8fc07a403380f6 0xe3c1b584130ca6 0x115437c8037142e) (w 0x16ec34985a90cb6 0x16e42e48113001e 0x2ec06085e7012e 0xc6a048c6c30d9a)))) (q (q (q (w 0x12fc0d484ff1886 0x1442049c5a90d12 0x25c035806d08a2 0xd4049816281ab) (w 0x3c01980910127 0x3542dc85c90226 0xc4405d80c10bce 0x16ec349807b068a)) (q (w 0xfd40aa808c8067 0x29400580950dd2 0x1a4c2f380330e2e 0x3a406d80c10b76) (w 0x1ec1a283110176 0x246467888c8067 0x1da437e84030e85 0x3d4049803081eb))) (q (q (w 0x3c07380330a9a 0x3542dc85c90226 0x1a4c05d80c10bce 0xa6c37f40318b76) (w 0x39c01887370ede 0xcc18880bb0182 0x1ddc00c805f0022 0x494073812c8063)) (q (w 0x1b443678345088e 0x17c00880330062 0x160435488630032 0x1b4a008c7770b52) (w 0x2a00cc43101d6 0xc61d182750662 0x1d245db805b086d 0x196c34f808b0e82)))))) (q (q (q (q (q (w 0x199404485230b52 0x1ddc22e86d104ea 0x4d2019c3110022 0xe8c018854b0bc6) (w 0x2fa02fc6230cca 0x4141f9813b062a 0x1144e582e7025e 0x233c00280ab0466)) (q (w 0xe8c369868d04e6 0xf7c1278022808b 0x39c06d80cb0cc2 0x188c02f824b008a) (w 0x117436882750862 0xcc18880110eee 0x6c5434011804e 0x9fc22a82d08037))) (q (q (w 0x9440f6816f0a22 0x20f439c80a90722 0x28403b80df024e 0x1d9a011c5bb0d26) (w 0x1ce41c8804b14e6 0x28406f883d0046 0x1ce2011c5bb0d26 0x64050802301d6)) (q (w 0x1ddc18880df08ba 0x3a407b40198022 0x282011c1930016 0x56c44c40338e72) (w 0xe44128851104aa 0x7c36a883d0486 0x842044c5bb0d26 0x1b1a045c5b90b92)))) (q (q (q (w 0x22c07181cf05b2 0x2d42045c5a90c26 0x224060808b04aa 0x1403b803303da) (w 0x10c2019c01f0142 0x6418880330236 0x663bb801108ba 0xce14082a10081)) (q (w 0x840c8810d0275 0x4400c8033024e 0x226074800a80ef 0x76004801d0045) (w 0x48407487390015 0x8e008807701ee 0x1afc36b84030d91 0x740c186d10256))) (q (q (w 0x8c03b803302de 0x2c2c01380110032 0x1c6c59b850a8023 0xd743af401988a2) (w 0xdc04b8a16803b 0xd6c52484050bce 0x1ccc0f386f50026 0x16e42e4870d0e62)) (q (w 0x6b2009c5db0ca2 0x1c44378814d0192 0x15ac03d801309fa 0x1c42009c5b90c3a) (w 0xe3c0f384fd029a 0x16e430e807b0026 0x1cda009c5a90cb6 0x4c30e871709fa))))) (q (q (q (q (w 0x16c1a286d50b72 0x1c6a009c01100f6 0x8e57f87110c7e 0x4406c8aa7014d) (w 0x2e203bc3110026 0x4401180770456 0x9c36a83110026 0x18ac06186548027)) (q (w 0xed44cc808d0606 0x5941c7845507be 0x1d443a6874f049e 0x16e42e487110e7e) (w 0x160443185a90cb6 0x93a03bc5bb0d26 0x16e42e483850312 0x176c31d85a90cb6))) (q (q (w 0x23603d86f68117 0x1d8c0cb81650e2d 0x324046808b014a 0x15ac03b80d301ae) (w 0x218c2dc85c90eee 0xe6410f40778b02 0x115434a8643076a 0x2ec4001824f071e)) (q (w 0x1d443a6874f0076 0x16e42e487110e7e 0x176c31d85a90cb6 0x24e2dd869301aa) (w 0xfd405e841b0119 0xf7c08e408d8dc2 0x23418b824f082a 0x44c2ed86510a9a)))) (q (q (q (w 0x16e42e48111011e 0x41c38740a78d5a 0x65c3b140a9812a 0x23405380ff014a) (w 0x35400780930152 0x153403b81110226 0x16e42e487770ad6 0x16ec349858110c6)) (q (w 0x93c37b400f8622 0x39403d83df0272 0x3c368802d036e 0x3e00880130622) (w 0x24ea016c0f10cbd 0x1de5d880590cea 0x45a03dc407032d 0x18c0d488150bbe))) (q (q (w 0x16d425d8605083e 0x1d3c1be838f0076 0x172439f87510e9a 0x16a4344865b0b72) (w 0x5b2031c5db0c76 0x16a435487770116 0x165c15e408d8832 0x3fc0b2838f080e)) (q (w 0x1da43a58213049e 0x16a432d85b90b92 0xe1466085748127 0x1b2c049863f0832) (w 0x8c2d486a90da2 0x4400783110eee 0x3e58580130036 0x1da4109845500f5))))))))) (q (q (q (q (q (q (q (w 0x3fc2c088630ec2 0x422009c5b90b92 0x90c39c83df03da 0x1d3412784550902) (w 0x1604338873f0eaa 0x28436885bb0d26 0xf6c38383dc8037 0x115448b82e90486)) (q (w 0x1c36885810ce2 0xe1406840238142 0x1d041428325071e 0x18ec32d80670046) (w 0x8e2d486d10bb6 0x74192803b00f5 0x16e42e480230e92 0x160443185db0c76))) (q (q (w 0x6c050800d0da2 0x8e2b5804b0037 0x12e3a18c5d071d 0x16a432d80230036) (w 0x4458580270da2 0x6e1888777001e 0x1fc00581231155 0x5cc1b385e50e72)) (q (w 0x117400d80250236 0x64200dc00f0eee 0x5d2010c1270042 0x4ac09d40238066) (w 0x18e031875680cf 0x1ee3a5808d01c1 0x1e0c25882ed0025 0x218c22a807b070a)))) (q (q (q (w 0x196c02580630b02 0x22c08540138b52 0x8c03180130e82 0x1ddc18880110da2) (w 0x9c585800f0036 0x2a9c1d486068027 0x840bd803f0182 0x197c0a2807f0722)) (q (w 0x46c008877708ba 0x2c2c368802506ce 0x46007801b0026 0xcc00881950689) (w 0x3e007801f0036 0x1b4436785b50d99 0x1dc400740118dae 0xf7c06480bc801f))) (q (q (w 0x200454085128027 0x60400784e50b02 0x16c0c080108037 0x1e444140118036) (w 0x3dc27280070102 0x1ef436740078316 0x86048814e8037 0x8436b801b0da1)) (q (w 0x62c07b80fb00f2 0x16a4354805b01b2 0x1e0078011000e 0x1b1a008c0390225) (w 0x160a00dc00f02be 0x1c36340118022 0x1e368800f1826 0x860f882570481))))) (q (q (q (q (w 0x1a011c3cd001d 0x16c0424007804e 0x1f440fe8bce8067 0x194a01fc7671476) (w 0x1ee401f804b8532 0x842c088010baa 0x212a01fc5bb0b4e 0x4406a809903aa)) (q (w 0x176c2d585830d4a 0x16ec2d380210d26 0x840de8c428043 0x664286403f807e) (w 0xc04d85290be2 0x31145dd40039096 0xa640b08075031a 0x51c067885d0276))) (q (q (w 0x1ccc38687351132 0x1604338856b09e2 0x51c02586ce80c7 0x1b6c22a809c80eb) (w 0x1d401081bd0d9e 0x20042a684f1028e 0x16ec34985810ce2 0xe5a010c56b0d9a)) (q (w 0x1e1c37c8149069e 0x1d62c088010392 0x136c03180210d85 0x3c02d80330a9a) (w 0x136c0034021800e 0x176c2d580108067 0x18e30984fc8023 0x1e60f8825b0481)))) (q (q (q (w 0x11542d081430265 0x35404c818d030a 0x19c42c185d50022 0x51c03c86930b02) (w 0x2f4203dc5bb0b4e 0x212c3c3869d035e 0x31422a81fd0286 0x15c02e84df0e86)) (q (w 0x1604338807900f6 0x51c2dd86930b4e 0x168c5f2407b801e 0x35404c8169031a) (w 0x1a4c2c186a50baa 0x19c40a384670b76 0x1ec36a407f8b02 0x190451b839880f7))) (q (q (w 0xc3424586750cee 0x23542ab847d075e 0x1a7c09f823d047e 0x20604c85250b52) (w 0x212c13181690aad 0x20403c81c70392 0x1ee03d86cc80f3 0x7e426180371091)) (q (w 0xde2ea87870df2 0x1aac2b8835703d5 0x52400b86528103 0x160c089820d0102) (w 0x5e435485db0b56 0x16a434f85810ce2 0x168c5ca86aa8103 0x1cc040805700a2)))))) (q (q (q (q (q (w 0x2cdc38a850d02f2 0x6438d84510e32 0x19c4349807b0e26 0x16a42c085bb0d3e) (w 0x84003800f0066 0x119c18382ee8033 0x1fa039c14710ba 0x1ca008c01108aa)) (q (w 0x1ce2d186311202 0x8740b5884b006d 0x179c122824700de 0x318c329830700ee) (w 0x137c3a1874b08aa 0x4402b805d00a2 0x19c42a684f1028e 0x3c2dd85a70b02))) (q (q (w 0x6401080330d9a 0x5a42474007800e 0x2dc0e38017060e 0x1c36140198ca6) (w 0x8c03e8007804e 0xce18380588043 0x160201bc1470d39 0x136c01040599142)) (q (w 0x10e04b804280ef 0x6140c6813f1785 0x200402c81c70b06 0x174039407f8b02) (w 0xd40a3804300ae 0x160433880370d4a 0x3c36685bb0b4e 0x16dc363403580ee)))) (q (q (q (w 0x10c008805700a2 0x16ec2d384f10436 0x153401a807d028e 0x1dc010800700f6) (w 0x1b1a01ac00f0d9a 0x1741f44037807e 0x13c4007854d0022 0xd42b5807d006e)) (q (w 0x8400386cd028e 0x9c361800f00ee 0x157c27286c8800f 0x4600780070182) (w 0x1b3c63180330ca5 0x1b340a385810ce2 0x179c2af811300a2 0x3c2dc85c90182))) (q (q (w 0x1e3618011000e 0x1c00784e91501 0x16e42f483608023 0x287c0334021801e) (w 0x23dc2ac403387ea 0xcc39d85290a1e 0x16a434f807f0436 0x1b7c2dd8693011e)) (q (w 0x3c0768583012a 0x160c010823f047a 0xcc1e286d08067 0x16a43098021047a) (w 0x1cd2010c00f0b06 0x3c01087631826 0x71a010c4dd00b6 0x4401040338162))))) (q (q (q (q (w 0x1c27186c3000e 0x764031876c8023 0x1a010c5a91886 0x11c41ed403589c6) (w 0x304c1fa873d13a6 0x238a01bc76f0dde 0xca45d88a3504ae 0xfd41ed82e90b9a)) (q (w 0xcc0ec87630dd2 0x4ea019c095011e 0xbf401fc07d0252 0x187431d80330d8e) (w 0x23c04a85db006e 0xd42dc85e90b06 0xce00780070022 0xfd439787f3007d))) (q (q (w 0xcc3a286e11826 0x1c0078583012a 0xdba019c00f1502 0x1694424837f0652) (w 0x8fc23e85290a4e 0x1640e481d703a6 0x56446781810722 0x176c31d811f00c2)) (q (w 0x23c00785b90bd2 0x1dd4377873d02fe 0x25404b87690ede 0xec06e40378132) (w 0x18ec2d584030116 0x160c04c80970bb6 0xee2ed85ab0226 0x1d8c3b6867b00f1)))) (q (q (q (w 0x1a7c30080370076 0x17a423080210b52 0x160c04c80970b72 0x176c2d581130182) (w 0x1542b84021801e 0x1aa4010874b1982 0x1c0198a810b52 0x4601a800f0022)) (q (w 0x8f4010c84b0391 0xf7c200403384ae 0x1c26e8010806b 0x1e361800709d2) (w 0x1742dc820b0ad9 0xde18e80068023 0x35c2d184930135 0x304c007403b80d2))) (q (q (w 0x1c18e803f8da2 0x14604086588087 0x6202bc4dd0085 0x115410680750376) (w 0x1662dc85e900d2 0x28d42eb81510041 0x334020402183aa 0x11541068019027a)) (q (w 0x17a403486cd0d9e 0x15342dc856d0abe 0x13c426d831d00ba 0x1c02b86c9001e) (w 0x175c24d40418086 0x75451d8a350b42 0xc9420c803480c3 0x18e39e8731150a))))))) (q (q (q (q (q (q (w 0x17340e484a90a19 0x17bc00b80150206 0x722010ca350042 0x400a807381fa) (w 0x1a451a80610bbe 0x18ec010400183a2 0x17a42dd86930bb6 0x166200ac05d0b72)) (q (w 0x160c098807100de 0x862dd86930bce 0x186035806d08f9 0x1ae2948527183d) (w 0x162036c4db0085 0x1d9c3af86bb03a2 0x16e402e855f0ada 0x11f4035801080b3))) (q (q (w 0x45441e81ed0722 0xa41a6858b000a 0x30402e85db0fca 0x1d32008c0590abe) (w 0x1aec035803b0966 0x14006811503da 0x8dc014834d0b16 0x16ec34985db0fca)) (q (w 0x3042dc805d0ada 0x13c402c80110abe 0xbb40014005801e 0x83403a81bb0ca6) (w 0x1aec22a81d103aa 0x16400287610ed2 0x1742b6855f00d2 0x16e430e84f1046e)))) (q (q (q (w 0xe00785bb0d26 0x7b400b82050a19 0x6040dd80f70ca6 0x8340e881d500ea) (w 0x44c35d80c100d2 0x176c2d585b90b06 0x1622a85bb0d26 0x310c0de81bf0095)) (q (w 0x1d043a48743000a 0x13c4003806d0006 0x10402b800f0086 0x28c40004003806e) (w 0x17a430e875f0d76 0xec426482488003 0x40c2cc839905ba 0x28ec51a86270bde))) (q (q (w 0x28c435d81d103aa 0x1a4c11b80058c3a 0x157c03485b90b76 0x177c039400d8ada) (w 0x1aec0e88a3514ca 0x3407f80118bd2 0x1a400086d51462 0x8dc02e856d0abe)) (q (w 0x18742ed85ab09e2 0x6251800f0b72 0x44c00880d70009 0x16ec34985db0b56) (w 0x1842dc861d1462 0x18409880058042 0x1d043a480550042 0x13c411b84a30002))))) (q (q (q (q (w 0x56a000c56b001e 0x14ac2f9850d02ce 0x640a48a650b42 0x7435d820d03a2) (w 0x16ec34987670ebe 0x1a42dc85e900ba 0x1aea006c56d0abe 0x1a42dc8759002a)) (q (w 0x142008c56d0abe 0x16292800508aa 0x342928a310022 0x362dc861d00ba) (w 0x1401080610261 0x343a0874900aa 0xdc001856b0002 0x8dc007804100ae))) (q (q (w 0x602184f1000e 0x600084df0085 0xe3ab80c90e09 0x61a000c0270001) (w 0x1bb4089808f0182 0x1740008025001e 0x160008025001e 0xa4c2b6400784b2)) (q (w 0x3600786c30d92 0x326c00340119936 0x4627480078022 0x25400ac02f0b71) (w 0x3c36f870d0e66 0x40038367004a 0x44368800f1826 0x1e64d800709be)))) (q (q (q (w 0x1b32008c03901c1 0x16e4000800f005e 0x6612e8032802f 0x14a00ec8910015) (w 0x12ec39885a90d52 0xa42010c73d0e6a 0x3c3a0802580ba 0x15b401787408053)) (q (w 0xbe00780010b72 0x13a4003801f0019 0x95402785c2801b 0x145c204856506f2) (w 0x54007403383da 0xa4c00b40158002 0x1c00f86c3001a 0x5c44d84007804e))) (q (q (w 0x1c1fa83a30ed6 0x26c43b5400d8002 0x41d18171000e 0x1cf40088014802f) (w 0x3c38687330e62 0x8e26d80228023 0x8a01bc26116f5 0x10bc1164023804e)) (q (w 0x21c29c83f718b2 0xe60038001018e 0x39c00083f104e5 0x1bcc18c80328077) (w 0x1d741fc85fa8067 0x55c00381b3016a 0x9400740418002 0x32d40ae874a804b)))))) (q (q (q (q (q (w 0xe8c36880250e86 0x3c00380010166 0x9601d84dd0072 0xca01cc0f9001d) (w 0x32c1fc889f05ea 0x1c00480650ffe 0x99c01c80010a72 0x432f80b5005a)) (q (w 0xd64220402d88ba 0x10c4065826f02a6 0x1c12983a3015e 0x1174019c0010496) (w 0x1d2a01cc025005a 0x1340da8cc1087a 0xba429184130642 0x19941398589119e))) (q (q (w 0x1c1fa83a307e6 0x422e824b001e 0xb401c80e704ce 0x112016c0250002) (w 0xcc0a080cb0012 0x1c12980af0862 0x1174125815707fa 0x117401680410002)) (q (w 0x1b0c01186c7004a 0x14e462c8066804b 0xb60008007018e 0x2a6439780ef089d) (w 0x1c1fa80b30636 0x1cc439e8419001e 0x1374016803f004a 0xfd40248046805b)))) (q (q (q (w 0xe60038001016a 0xe401f80210e6d 0x8c012802d08ba 0x33c1fa875c8043) (w 0xe60008157000e 0x23c03184df0e5d 0x1ccc0708015021e 0x4600887310e7a)) (q (w 0x1cfc0ad805d0031 0xe44080829f0e9e 0x23c04b809907ae 0x3c2c08801005e) (w 0x1d5c00180bc802b 0xfac1db85728007 0xc2400a804d0692 0x1534056844f0b1a))) (q (q (w 0xc2d4865b0bee 0x117401c800707ea 0x117401c8aa70002 0x1d2c10985cc8007) (w 0x37401e85d4802b 0x1742af85cd0e9a 0x173200cc2f90832 0x18e42af8c430696)) (q (w 0x12a40e4403b8b02 0x2d7423588dd021e 0x1d0439f8743013e 0x5400c8a330076) (w 0xf6c1eb82e90722 0xbc04780970132 0x1c1fa8001015a 0x16ec33785a90c26))))) (q (q (q (q (w 0x3c2c086391002 0x3cc22e803909be 0x14b4415880d0006 0x117401080390022) (w 0x1b0c012802d0046 0x4626e801b0007 0x99a00ac5ff0dd9 0x3c00a801981e2)) (q (w 0x7200dc1ed0002 0x6c39780091362 0x1c0078733028e 0x170a00dc0010746) (w 0x5602e8015006e 0x5421b8a810b85 0x421881ed001e 0x10c400c802308ba))) (q (q (w 0x6c011845d0002 0x1174000818f0862 0x5600880230006 0x54004817d0195) (w 0x1c00083a30862 0x1b0c011801108ba 0xacc2218034802b 0x1d2402e8547064a)) (q (w 0x13f404787670eaa 0xbc2d48613001e 0x6426f82ca8033 0x4401186c7001e) (w 0xe36180150006 0x2a1c001802b0009 0x254a002c05b0007 0x4c2c640118146)))) (q (q (q (w 0x4e01386cb0d7e 0x4400585050269 0x47c00380270746 0x1374606800f09c6) (w 0x19cc42e40118002 0xf7406082e9152e 0xfbc22980a3119e 0xa400b80310016)) (q (w 0xe8c04186d102e2 0x1c00080270d86 0x340078a81000a 0x136c001801f0022) (w 0x1406c80328017 0xc005801108ba 0x4008845d00be 0xc00f80050016))) (q (q (w 0x3655380128017 0xc002800b01b2 0x3c04481188017 0xe8c272817d0002) (w 0x2c00480070002 0xc06c8005001a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h31 h55 h59 h61 h72 h79 h94 h95 h107 h112 h119 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2572718 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1256 u17 17),(R (R Z2297 u47 47) u61 61),Z3579⟩,⟨(R u65 Z452 65),Z1429,Z2652,Z3810⟩,⟨Z710,(R Z1795 u97 97),(R Z2884 u55 55),Z3958⟩,⟨Z1023,(R u48 Z2016 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1023⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1302 18),(R u48 Z2342 48),Z3632⟩,⟨Z546,(R u94 Z1478 94),(R Z2696 u114 114),Z3860⟩,⟨(R u15 Z783 15),Z1852,(R (R Z2964 u123 123) u125 125),Z4055⟩,⟨(R Z1071 u81 81),Z2096,Z3325,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1363 u31 31) u59 59),(R Z2381 u112 112),Z3697⟩,⟨Z618,(R u94 Z1540 94),Z2761,(R (R Z3900 u8 8) u72 72)⟩,⟨Z924,(R Z1899 u97 97),Z2998,Z4108⟩,⟨Z1141,(R u98 Z2148 98),Z3462,Z1141⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1401,Z2594,Z3761⟩,⟨Z651,(R u98 Z1735 98),(R u127 (R u119 Z2841 119) 127),Z3928⟩,⟨Z970,(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4157⟩,⟨Z1210,(R u48 Z2235 48),Z3521,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,Z2307,Z3591⟩,⟨Z486,Z1436,Z2665,Z3826⟩,⟨(R u94 Z716 94),(R u34 Z1810 34),Z2922,Z4032⟩,⟨Z1037,(R u48 Z2028 48),(R u63 Z3268 63),Z1037⟩⟩,⟨⟨Z187,(R u94 (R u82 Z1319 82) 94),Z2354,Z3639⟩,⟨(R u107 Z558 107),(R (R Z1499 u95 95) u125 125),Z2719,Z3873⟩,⟨(R u48 Z790 48),Z1868,Z2969,Z4062⟩,⟨(R u18 Z1077 18),Z2109,Z3335,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1370,(R u48 (R Z2456 u47 47) 48),Z3726⟩,⟨(R u15 Z622 15),(R u94 Z1547 94),(R Z2776 u50 50),(R (R Z3906 u8 8) u72 72)⟩,⟨Z936,Z1905,(R Z3016 u114 114),Z4112⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3467,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),Z1407,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z663,Z1746,(R u127 (R u119 Z2849 119) 127),Z3936⟩,⟨(R u18 Z983 18),Z1962,(R (R Z3122 u123 123) u128 128),Z4161⟩,⟨(R Z1229 u72 72),(R u48 Z2242 48),Z3543,(R Z1229 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1277,(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨(R u15 Z513 15),Z1440,Z2678,Z3835⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z4040⟩,⟨(R Z1044 u17 17),Z2064,(R u63 (R u48 Z3272 48) 63),(R Z1044 u17 17)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1329 82),Z2364,Z3651⟩,⟨Z594,(R u94 Z1530 94),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z1880,Z2981,Z4069⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u34 Z2122 34),Z3382,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1392 u95 95) u123 123),(R u48 (R Z2460 u47 47) 48),Z3739⟩,⟨(R u15 Z630 15),Z1623,Z2793,(R (R Z3914 u8 8) u72 72)⟩,⟨(R Z941 u17 17),(R u34 Z1916 34),Z3087,Z4129⟩,⟨Z1184,(R u107 Z2205 107),Z3493,Z1184⟩⟩,⟨⟨(R u1 Z424 1),Z1418,(R u119 Z2626 119),Z3789⟩,⟨(R Z668 u79 79),(R (R Z1770 u33 33) u43 43),Z2859,Z3944⟩,⟨(R u82 Z999 82),(R (R Z1983 u47 47) u55 55),(R (R Z3199 u30 30) u61 61),Z4165⟩,⟨Z1239,(R u107 Z2257 107),Z3559,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1286 u81 81),(R u48 Z2332 48),Z3617⟩,⟨(R u15 Z529 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2690,Z3848⟩,⟨Z777,(R u98 Z1837 98),Z2958,Z4048⟩,⟨Z1058,(R (R Z2086 u33 33) u43 43),Z3318,Z1058⟩⟩,⟨⟨(R u1 Z211 1),Z1343,(R Z2376 u112 112),Z3684⟩,⟨Z612,(R u94 Z1535 94),Z2753,Z3885⟩,⟨(R u82 Z910 82),Z1888,Z2992,Z4076⟩,⟨Z1129,(R u34 Z2132 34),Z3452,Z1129⟩⟩,⟨⟨(R u15 Z318 15),Z1397,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3756⟩,⟨(R u15 Z634 15),(R Z1631 u31 31),(R Z2804 u114 114),Z3918⟩,⟨Z960,(R u98 Z1936 98),(R Z3094 u59 59),Z4153⟩,⟨Z1191,(R (R u107 Z2220 107) u123 123),Z3500,Z1191⟩⟩,⟨⟨(R u65 Z446 65),Z1425,(R u119 Z2633 119),Z3800⟩,⟨(R u94 Z700 94),(R u107 Z1781 107),Z2878,Z3951⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),(R u94 Z3221 94),(R u82 Z1009 82)⟩,⟨Z1247,Z2269,Z3566,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1260 u17 17),(R (R Z2299 u47 47) u61 61),Z3582⟩,⟨Z459,Z1430,Z2653,Z3813⟩,⟨(R u94 Z711 94),Z1799,(R u119 Z2891 119),Z3959⟩,⟨Z1025,Z2017,(R u63 Z3265 63),Z1025⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R u48 Z2343 48),Z3633⟩,⟨(R u107 Z547 107),(R u94 Z1479 94),Z2700,Z3861⟩,⟨(R u48 (R u15 Z784 15) 48),Z1854,Z2965,Z4059⟩,⟨(R Z1072 u81 81),(R u107 Z2102 107),Z3327,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),(R u48 Z2446 48),Z3703⟩,⟨(R u15 Z619 15),(R u94 Z1541 94),Z2762,(R (R Z3901 u8 8) u72 72)⟩,⟨Z926,(R Z1901 u97 97),Z3003,Z4109⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3463,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1403,Z2598,Z3762⟩,⟨Z652,(R u98 Z1736 98),(R u127 (R u119 Z2843 119) 127),Z3930⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),Z4158⟩,⟨Z1213,(R u48 Z2236 48),Z3524,Z1213⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1268,(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨Z498,Z1437,(R Z2670 u50 50),Z3829⟩,⟨Z719,(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),Z4034⟩,⟨Z1038,(R Z2034 u8 8),(R u63 Z3269 63),Z1038⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),(R u82 Z1322 82),Z2361,Z3641⟩,⟨(R Z559 u79 79),(R u94 Z1527 94),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨(R u48 Z793 48),Z1872,Z2972,Z4063⟩,⟨(R u18 Z1083 18),(R Z2115 u97 97),Z3337,(R u18 Z1083 18)⟩⟩,⟨⟨Z244,Z1381,(R u48 (R Z2457 u47 47) 48),Z3733⟩,⟨Z624,(R u94 Z1551 94),(R Z2778 u50 50),(R (R Z3908 u8 8) u72 72)⟩,⟨Z937,(R u34 Z1906 34),(R Z3017 u114 114),Z4113⟩,⟨(R u119 Z1162 119),(R u98 Z2160 98),Z3488,(R u119 Z1162 119)⟩⟩,⟨⟨(R u1 Z420 1),Z1412,(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨Z664,Z1752,(R u127 (R u119 Z2850 119) 127),Z3937⟩,⟨(R u18 Z985 18),Z1971,Z3177,Z4162⟩,⟨(R Z1231 u72 72),(R Z2247 u43 43),Z3545,(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1280,Z2329,Z3614⟩,⟨(R u15 Z517 15),Z1441,Z2681,Z3837⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1828 98),Z2946,Z4044⟩,⟨(R Z1046 u17 17),Z2070,(R u63 Z3273 63),(R Z1046 u17 17)⟩⟩,⟨⟨(R u1 Z205 1),(R u94 (R u82 Z1331 82) 94),Z2365,Z3661⟩,⟨Z595,(R u94 Z1532 94),(R u119 Z2738 119),Z3882⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1882,(R Z2989 u50 50),Z4073⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u34 Z2125 34),Z3385,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1393 u95 95) u123 123),Z2488,Z3741⟩,⟨(R u15 Z631 15),(R (R Z1628 u30 30) u31 31),Z2794,(R (R Z3915 u8 8) u72 72)⟩,⟨Z948,(R u34 Z1917 34),Z3091,Z4130⟩,⟨Z1186,(R u107 Z2211 107),Z3495,Z1186⟩⟩,⟨⟨(R u1 Z426 1),Z1421,(R u119 Z2627 119),Z3792⟩,⟨Z671,(R u107 Z1777 107),Z2871,Z3945⟩,⟨(R u82 Z1000 82),(R (R Z1984 u47 47) u55 55),(R (R Z3200 u30 30) u61 61),Z4166⟩,⟨Z1241,(R u107 Z2258 107),Z3560,Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1288,(R u48 Z2333 48),Z3618⟩,⟨(R Z536 u43 43),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2691,Z3849⟩,⟨(R u15 Z778 15),(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z4049⟩,⟨Z1063,(R (R Z2088 u33 33) u43 43),Z3319,Z1063⟩⟩,⟨⟨(R u1 Z212 1),Z1344,(R Z2377 u112 112),Z3686⟩,⟨Z615,(R u94 Z1536 94),Z2755,Z3886⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1892,Z2994,Z4077⟩,⟨Z1130,(R u34 Z2134 34),Z3456,Z1130⟩⟩,⟨⟨Z319,Z1398,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3758⟩,⟨Z637,(R (R Z1657 u95 95) u128 128),(R u127 (R u119 Z2834 119) 127),Z3923⟩,⟨Z961,(R u98 Z1937 98),(R Z3096 u59 59),Z4154⟩,⟨Z1197,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3505,Z1197⟩⟩,⟨⟨(R u65 Z447 65),Z1426,(R u119 Z2639 119),Z3801⟩,⟨Z701,(R u107 Z1789 107),(R Z2880 u55 55),Z3955⟩,⟨(R u82 Z1011 82),Z2011,(R u94 Z3222 94),(R u82 Z1011 82)⟩,⟨Z1248,(R Z2275 u112 112),Z3572,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1262,(R (R Z2300 u47 47) u61 61),Z3585⟩,⟨Z469,Z1432,Z2655,Z3817⟩,⟨(R u94 Z713 94),(R u34 Z1801 34),(R Z2911 u128 128),Z3960⟩,⟨Z1027,(R u48 Z2019 48),(R u63 Z3266 63),Z1027⟩⟩,⟨⟨(R u65 Z130 65),(R Z1311 u30 30),(R u48 Z2344 48),Z3635⟩,⟨(R u107 Z548 107),(R u94 Z1481 94),Z2706,Z3866⟩,⟨(R u48 (R u15 Z787 15) 48),Z1866,Z2966,Z4060⟩,⟨(R Z1074 u81 81),(R u107 Z2103 107),Z3328,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u31 31) u59 59),(R u48 Z2448 48),Z3704⟩,⟨(R u15 Z620 15),(R u94 Z1542 94),Z2767,(R (R Z3902 u8 8) u72 72)⟩,⟨Z934,(R Z1903 u97 97),Z3004,Z4110⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3464,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z406,Z1404,(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨Z653,(R u98 Z1739 98),(R u127 (R u119 Z2846 119) 127),Z3934⟩,⟨(R u18 Z974 18),Z1955,(R (R Z3120 u123 123) u128 128),Z4159⟩,⟨Z1223,(R u48 Z2240 48),Z3536,Z1223⟩⟩⟩,⟨⟨⟨Z88,Z1273,(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨(R Z510 u66 66),Z1438,(R Z2671 u50 50),Z3830⟩,⟨(R u15 Z725 15),(R u34 Z1813 34),(R (R Z2934 u59 59) u61 61),Z4035⟩,⟨Z1039,(R (R Z2061 u72 72) u112 112),(R u63 (R u48 Z3270 48) 63),Z1039⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u82 Z1323 82),Z2362,Z3642⟩,⟨Z565,(R u94 Z1528 94),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨(R u48 Z796 48),(R Z1875 u33 33),Z2977,Z4064⟩,⟨(R u18 Z1088 18),Z2117,Z3339,(R u18 Z1088 18)⟩⟩,⟨⟨Z282,(R (R Z1389 u95 95) u123 123),(R u48 (R Z2458 u47 47) 48),Z3735⟩,⟨Z626,(R u94 Z1552 94),(R Z2779 u50 50),(R (R Z3912 u8 8) u72 72)⟩,⟨(R Z938 u17 17),(R u34 Z1910 34),Z3071,Z4127⟩,⟨(R Z1176 u95 95),(R u98 Z2161 98),Z3489,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z421 1),Z1413,(R u119 Z2621 119),Z3774⟩,⟨(R Z665 u79 79),Z1765,(R u127 (R u119 Z2852 119) 127),Z3938⟩,⟨(R u82 Z997 82),(R (R Z1979 u47 47) u55 55),Z3194,Z4163⟩,⟨Z1235,(R u107 Z2252 107),Z3546,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1282 u81 81),(R u48 Z2330 48),Z3615⟩,⟨(R u15 Z518 15),Z1447,Z2682,Z3842⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1829 98),Z2947,Z4045⟩,⟨(R Z1048 u17 17),Z2074,(R u63 (R u48 Z3274 48) 63),(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),(R u94 (R u82 Z1332 82) 94),Z2374,Z3670⟩,⟨Z598,(R u94 Z1533 94),(R u119 Z2739 119),Z3883⟩,⟨(R u82 Z906 82),Z1886,(R Z2990 u50 50),Z4074⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u34 Z2128 34),Z3424,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z316,Z1394,Z2499,Z3745⟩,⟨(R u15 Z632 15),(R (R Z1629 u30 30) u31 31),(R Z2801 u114 114),(R (R Z3916 u8 8) u72 72)⟩,⟨Z951,(R u34 Z1918 34),(R Z3092 u59 59),Z4131⟩,⟨Z1187,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3496,Z1187⟩⟩,⟨⟨(R u65 Z440 65),Z1423,Z2630,Z3793⟩,⟨(R Z694 u30 30),Z1779,Z2872,Z3946⟩,⟨(R u82 Z1007 82),(R u119 Z1996 119),(R (R Z3201 u30 30) u61 61),Z4167⟩,⟨Z1242,(R u107 Z2259 107),Z3561,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1290 18),Z2339,Z3619⟩,⟨Z541,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2692,Z3854⟩,⟨(R u15 Z780 15),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4050⟩,⟨Z1069,(R u107 Z2091 107),Z3321,Z1069⟩⟩,⟨⟨(R u1 Z213 1),Z1349,(R Z2378 u112 112),Z3688⟩,⟨Z616,(R u94 Z1538 94),Z2756,(R (R Z3895 u8 8) u72 72)⟩,⟨Z917,Z1893,Z2995,Z4078⟩,⟨Z1132,(R u34 Z2137 34),Z3458,Z1132⟩⟩,⟨⟨(R u15 Z320 15),Z1399,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3759⟩,⟨Z643,(R u34 Z1723 34),(R u127 (R u119 Z2837 119) 127),Z3924⟩,⟨(R Z966 u81 81),(R u98 Z1942 98),Z3111,Z4155⟩,⟨Z1200,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3506,Z1200⟩⟩,⟨⟨(R u65 Z449 65),Z1427,(R Z2644 u123 123),Z3803⟩,⟨(R u94 Z703 94),(R u107 Z1790 107),(R Z2881 u55 55),Z3956⟩,⟨(R u82 Z1012 82),(R u48 Z2013 48),(R u94 Z3223 94),(R u82 Z1012 82)⟩,⟨Z1251,Z2276,Z3575,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1264,(R (R Z2302 u47 47) u61 61),Z3589⟩,⟨Z471,Z1433,Z2656,Z3823⟩,⟨(R u94 Z714 94),(R u34 Z1802 34),Z2912,Z4019⟩,⟨Z1032,(R u48 Z2025 48),(R u63 (R u48 Z3267 48) 63),Z1032⟩⟩,⟨⟨Z175,(R u82 Z1316 82),(R u48 Z2345 48),Z3637⟩,⟨(R u107 Z554 107),Z1490,Z2710,Z3868⟩,⟨Z789,Z1867,Z2968,Z4061⟩,⟨Z1076,(R u107 Z2106 107),Z3333,Z1076⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u31 31) u59 59),(R u48 Z2453 48),Z3706⟩,⟨(R u15 Z621 15),(R u94 Z1546 94),Z2768,(R (R Z3903 u8 8) u72 72)⟩,⟨Z935,(R Z1904 u97 97),(R Z3015 u114 114),Z4111⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3465,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z408 1),Z1406,(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨Z654,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u119 Z2847 119) 127),Z3935⟩,⟨(R u18 Z981 18),Z1958,(R Z3121 u123 123),Z4160⟩,⟨Z1226,(R u48 Z2241 48),Z3540,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1274,(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨Z512,Z1439,(R Z2673 u50 50),Z3831⟩,⟨(R u15 Z735 15),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z4038⟩,⟨Z1043,(R (R Z2062 u72 72) u112 112),(R u63 Z3271 63),Z1043⟩⟩,⟨⟨Z194,(R u94 (R u82 Z1325 82) 94),Z2363,Z3644⟩,⟨Z593,(R u94 Z1529 94),(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨Z815,(R Z1877 u33 33),Z2978,Z4067⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),Z3341,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),(R u48 (R Z2459 u47 47) 48),Z3738⟩,⟨Z628,Z1606,Z2787,(R (R Z3913 u8 8) u72 72)⟩,⟨(R Z940 u17 17),(R u34 Z1911 34),Z3085,Z4128⟩,⟨Z1182,(R u107 Z2200 107),Z3491,Z1182⟩⟩,⟨⟨(R u1 Z423 1),Z1415,Z2623,Z3787⟩,⟨(R Z667 u79 79),(R (R Z1768 u33 33) u43 43),(R u119 Z2855 119),Z3939⟩,⟨(R u82 Z998 82),(R (R Z1982 u47 47) u55 55),(R Z3198 u61 61),Z4164⟩,⟨Z1236,(R u107 Z2253 107),Z3553,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1285 u81 81),(R u48 Z2331 48),Z3616⟩,⟨(R u15 Z524 15),Z1464,Z2683,Z3847⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1836 98),Z2948,Z4046⟩,⟨Z1051,Z2083,Z3317,Z1051⟩⟩,⟨⟨(R u1 Z207 1),Z1341,Z2375,Z3680⟩,⟨Z599,(R u94 Z1534 94),(R Z2751 u125 125),Z3884⟩,⟨(R u82 Z907 82),Z1887,(R Z2991 u50 50),Z4075⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u34 Z2131 34),Z3445,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u15 Z317 15),Z1395,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3749⟩,⟨(R u15 Z633 15),(R (R Z1630 u30 30) u31 31),(R Z2802 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨Z952,(R u34 Z1922 34),(R Z3093 u59 59),Z4132⟩,⟨Z1189,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3498,Z1189⟩⟩,⟨⟨(R u65 Z443 65),Z1424,(R u119 Z2632 119),Z3799⟩,⟨(R Z695 u30 30),(R u107 Z1780 107),Z2875,Z3949⟩,⟨(R u82 Z1008 82),(R u119 Z2003 119),Z3220,(R u82 Z1008 82)⟩,⟨Z1245,Z2265,Z3564,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1297 18),(R u48 Z2341 48),Z3620⟩,⟨(R u107 Z542 107),(R (R Z1473 u31 31) u61 61),Z2693,Z3858⟩,⟨(R u48 (R u15 Z781 15) 48),Z1850,(R (R Z2961 u123 123) u125 125),Z4053⟩,⟨(R Z1070 u81 81),(R u107 Z2093 107),Z3323,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),Z1355,(R Z2379 u112 112),Z3692⟩,⟨Z617,(R u94 Z1539 94),Z2757,(R (R Z3896 u8 8) u72 72)⟩,⟨Z922,Z1898,Z2997,Z4104⟩,⟨Z1135,(R u98 Z2145 98),Z3460,Z1135⟩⟩,⟨⟨(R Z323 u8 8),Z1400,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3760⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u119 Z2840 119) 127),Z3925⟩,⟨(R Z969 u81 81),(R u98 Z1944 98),Z3113,Z4156⟩,⟨(R Z1205 u8 8),Z2223,Z3517,(R Z1205 u8 8)⟩⟩,⟨⟨(R u65 Z450 65),Z1428,Z2647,Z3806⟩,⟨(R u94 Z707 94),(R u107 Z1792 107),(R Z2883 u55 55),Z3957⟩,⟨Z1021,Z2014,(R (R Z3224 u125 125) u128 128),Z1021⟩,⟨Z1254,Z2285,Z3578,Z1254⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

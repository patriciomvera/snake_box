import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s1871702 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 113812943986823) (lf 1693419987324829752) (lf 9518817198302440800262)) (node (lf 12282159251) (lf 123709085524113) (lf 3506539) (lf 12282159251)) (node (lf 127005875364007) (lf 15101305037) (lf 1523886) (lf 127005875364007)) (node (lf 12685058227) (lf 1071986469458690218) (lf 12685058227) (lf 12685058227))) (node (node (lf 1122313) (lf 14564270217) (lf 139104597409980) (lf 1122313)) (node (lf 121508719763613) (lf 16443416725) (lf 3375485) (lf 121508719763613)) (node (lf 96218878664843) (lf 12986944727638820388896) (lf 15033876576) (lf 96218878664843)) (node (lf 828762948696850582) (lf 9298226494919463764140) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 11745222795) (lf 14832771277) (lf 3162419) (lf 11745222795)) (node (lf 6509830169) (lf 1777753) (lf 138548129792016) (lf 6509830169)) (node (lf 15906250925) (lf 1892455) (lf 16107651184) (lf 15906250925)) (node (lf 1116994424494424216) (lf 1657386792259289136) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 12013707411) (lf 1071971074416623758) (lf 3490135) (lf 12013707411)) (node (lf 1859747) (lf 9150593986187843240136) (lf 1425571) (lf 1859747)) (node (lf 132503030849709) (lf 66528037642343) (lf 16108003440) (lf 132503030849709)) (node (lf 499769) (lf 8389599349) (lf 499769) (lf 499769)))) (node (node (node (lf 1204363) (lf 963883583378350214) (lf 1121531563521802424) (lf 1204363)) (node (lf 14429642887) (lf 14430150867) (lf 3457393) (lf 14429642887)) (node (lf 11879653543) (lf 14832803997) (lf 15033811040) (lf 11879653543)) (node (lf 12416622741) (lf 1941613) (lf 12416622741) (lf 12416622741))) (node (node (lf 11476787339) (lf 58829174317131) (lf 2015470) (lf 11476787339)) (node (lf 1310870) (lf 1540279456911376406) (lf 3383707) (lf 1310870)) (node (lf 102816082649227) (lf 123709823844512) (lf 15704965226) (lf 102816082649227)) (node (lf 1107986125593821334) (lf 16175194319) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 113811198697607) (lf 1504246261309063238) (lf 3522881) (lf 113811198697607)) (node (lf 15100813469) (lf 66526426882073) (lf 12483493912) (lf 15100813469)) (node (lf 96218744414351) (lf 1612345298024710182) (lf 15369617486) (lf 96218744414351)) (node (lf 12617998514) (lf 132507057660081) (lf 12617998514) (lf 12617998514))) (node (node (lf 945853788350218387) (lf 53331750412305) (lf 3440993) (lf 945853788350218387)) (node (lf 1417385) (lf 9150593986187708924056) (lf 1523875) (lf 1417385)) (node (lf 132503030833297) (lf 132506789404841) (lf 136354877866086) (lf 132503030833297)) (node (lf 1679561) (lf 1117027413064843444) (lf 1679561) (lf 1679561)))) (node (node (node (lf 2617434119) (lf 14027399367) (lf 1711436585663037500) (lf 2617434119)) (node (lf 84628054252200188107210760) (lf 14564368595) (lf 3359091) (lf 84628054252200188107210760)) (node (lf 12416589993) (lf 139103322218709) (lf 15704899690) (lf 12416589993)) (node (lf 101717107957927) (lf 139104396091627) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 95118293049483) (lf 13758980235) (lf 3449251) (lf 95118293049483)) (node (lf 1318945) (lf 119311441649815) (lf 12214992912) (lf 1318945)) (node (lf 8633859947400709554314) (lf 106993846205060452603936802) (lf 1523779) (lf 8633859947400709554314)) (node (lf 136901614297269) (lf 16040943791) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 88520417992841) (lf 114912858300615) (lf 3440975) (lf 88520417992841)) (node (lf 123705863905425) (lf 123709622509769) (lf 131951596797976) (lf 123705863905425)) (node (lf 792729753094504590) (lf 135805189808295) (lf 15369683030) (lf 792729753094504590)) (node (lf 8389107741) (lf 1085498367919390896) (lf 8389107741) (lf 8389107741))) (node (node (lf 1237015) (lf 114912858316945) (lf 3539297) (lf 1237015)) (node (lf 1876141) (lf 1802450) (lf 15033720928) (lf 1876141)) (node (lf 1378130076700524562) (lf 136905372803241) (lf 138555109113976) (lf 1378130076700524562)) (node (lf 1876173) (lf 16712130743) (lf 1876173) (lf 1876173)))) (node (node (node (lf 13355835527) (lf 14564335817) (lf 139104664527037) (lf 13355835527)) (node (lf 119309428072601) (lf 16443449557) (lf 3424633) (lf 119309428072601)) (node (lf 15637749897) (lf 1843297) (lf 1523894) (lf 15637749897)) (node (lf 100617327796375) (lf 139104396091597) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 9731956875) (lf 1053955576194228362) (lf 3326231) (lf 9731956875)) (node (lf 53328528777233) (lf 972895731106496662) (lf 15369109520) (lf 53328528777233)) (node (lf 12684992683) (lf 1876195) (lf 1523813) (lf 12684992683)) (node (lf 136901614182553) (lf 8855513644349823500462) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 114909770817673) (lf 131405532717199) (lf 3359063) (lf 114909770817673)) (node (lf 811043) (lf 136904298930389) (lf 12215091228) (lf 811043)) (node (lf 1071952929991475342) (lf 9076843046387410583718) (lf 126458870415456) (lf 1071952929991475342)) (node (lf 103916399599773) (lf 203417436569650) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 10268893319) (lf 132506252353743) (lf 3424615) (lf 10268893319)) (node (lf 100617059377319) (lf 53332555767837) (lf 16107462768) (lf 100617059377319)) (node (lf 102816619585683) (lf 1630362445917274154) (lf 102816619585683) (lf 102816619585683)) (node (lf 47834058006599) (lf 1117028512710705334) (lf 47834058006599) (lf 47834058006599))))) (node (node (node (node (lf 1138823) (lf 127008023109831) (lf 136905775554745) (lf 1138823)) (node (lf 14429642899) (lf 8855378520966094717072) (lf 3375473) (lf 14429642899)) (node (lf 127005875298439) (lf 16980386013) (lf 1425475) (lf 127005875298439)) (node (lf 12148170901) (lf 1071986469458493610) (lf 12148170901) (lf 12148170901))) (node (node (lf 900812294115631238) (lf 15638012041) (lf 139104597278908) (lf 900812294115631238)) (node (lf 121508719730837) (lf 1761367) (lf 3391869) (lf 121508719730837)) (node (lf 129204361732267) (lf 123709890961569) (lf 1491045) (lf 129204361732267)) (node (lf 1107986675685277862) (lf 9298240007367613317292) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 13892706443) (lf 15906513101) (lf 3350935) (lf 13892706443)) (node (lf 6509830161) (lf 53332287348809) (lf 10939990040) (lf 6509830161)) (node (lf 15906349229) (lf 1612345848116297798) (lf 16644522104) (lf 15906349229)) (node (lf 103916399648939) (lf 132507192074449) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 12013723795) (lf 1071970524325265550) (lf 3539287) (lf 12013723795)) (node (lf 10773348927599370633250) (lf 8265118743802991411352) (lf 1490979) (lf 10773348927599370633250)) (node (lf 97318524493969) (lf 66528037642313) (lf 16644874360) (lf 97318524493969)) (node (lf 1441184869865881632) (lf 8121131093) (lf 1441184869865881632) (lf 1441184869865881632)))) (node (node (node (lf 1335435) (lf 1035941177416278150) (lf 1121531562716496056) (lf 1335435)) (node (lf 14429905047) (lf 14295916691) (lf 3482023) (lf 14429905047)) (node (lf 12416524455) (lf 16980353229) (lf 1425509) (lf 12416524455)) (node (lf 16443187381) (lf 68727060930667) (lf 16443187381) (lf 16443187381))) (node (node (lf 13624270987) (lf 58829174300683) (lf 3326211) (lf 13624270987)) (node (lf 1310862) (lf 1540278906820018198) (lf 83572547584016) (lf 1310862)) (node (lf 129205167055019) (lf 123709823778976) (lf 16107618416) (lf 129205167055019)) (node (lf 1515577) (lf 16175194287) (lf 1515577) (lf 1515577))) (node (node (lf 13892968591) (lf 1504246261309063182) (lf 3547567) (lf 13892968591)) (node (lf 10805780625) (lf 66526963769369) (lf 117657945423896) (lf 10805780625)) (node (lf 131403384971431) (lf 131407277777095) (lf 131955220676686) (lf 131403384971431)) (node (lf 12617998506) (lf 132506789224625) (lf 12617998506) (lf 12617998506))) (node (node (lf 954862087250813074) (lf 62127843434513) (lf 3473761) (lf 954862087250813074)) (node (lf 1482921) (lf 14832787659) (lf 1335363) (lf 1482921)) (node (lf 132503030800529) (lf 136904835915977) (lf 138553901154406) (lf 132503030800529)) (node (lf 1745097) (lf 1135041811574325428) (lf 1745097) (lf 1745097)))) (node (node (node (lf 11208302727) (lf 14564270279) (lf 1711436585662906428) (lf 11208302727)) (node (lf 101715631349911) (lf 14832804051) (lf 3391859) (lf 101715631349911)) (node (lf 15637815465) (lf 123709890928797) (lf 16107552880) (lf 15637815465)) (node (lf 101717107957911) (lf 132507057873101) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 918828891648401546) (lf 15772278987) (lf 3482023) (lf 918828891648401546)) (node (lf 2214830105) (lf 135804250415255) (lf 12483428368) (lf 2214830105)) (node (lf 8633913990596238000266) (lf 126459139874978) (lf 13825949774) (lf 8633913990596238000266)) (node (lf 101717107875993) (lf 16040911055) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 97317584773263) (lf 131405666967755) (lf 3457359) (lf 97317584773263)) (node (lf 1008894837687255184) (lf 136904298930391) (lf 136349643374616) (lf 1008894837687255184)) (node (lf 1071953480082866342) (lf 9076870068535266394310) (lf 126458199326806) (lf 1071953480082866342)) (node (lf 68723570810909) (lf 1085498367650955440) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1252013892092182534) (lf 123709085573321) (lf 3342691) (lf 1252013892092182534)) (node (lf 1876149) (lf 1802442) (lf 1335397) (lf 1876149)) (node (lf 102816619602099) (lf 8855486620552901755048) (lf 102816619602099) (lf 102816619602099)) (node (lf 1876181) (lf 16577781975) (lf 1876181) (lf 1876181)))) (node (node (node (lf 11208417415) (lf 15638077641) (lf 139104664395965) (lf 11208417415)) (node (lf 7969822190145161576596) (lf 14564368533) (lf 3449251) (lf 7969822190145161576596)) (node (lf 8560118009301034123400) (lf 1585320401323098144) (lf 1491011) (lf 8560118009301034123400)) (node (lf 135801968418983) (lf 139104396091565) (lf 135801968418983) (lf 135801968418983))) (node (node (lf 9731956871) (lf 14027432139) (lf 3522841) (lf 9731956871)) (node (lf 6509830173) (lf 1108004270019068054) (lf 128652524994576) (lf 6509830173)) (node (lf 11611234445) (lf 1908965) (lf 1876154) (lf 11611234445)) (node (lf 833265998702641304) (lf 1657386792527921232) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 114910844690577) (lf 131405532684431) (lf 3408215) (lf 114910844690577)) (node (lf 1368227) (lf 123709622493337) (lf 12483526684) (lf 1368227)) (node (lf 1450033) (lf 9076870068535266164902) (lf 131956428636256) (lf 1450033)) (node (lf 139100906021037) (lf 203417436438578) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12282175639) (lf 132506252353741) (lf 3457383) (lf 12282175639)) (node (lf 127005338443943) (lf 53332555702301) (lf 16644333688) (lf 127005338443943)) (node (lf 819754100241744018) (lf 1630361895557480490) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 56630687948871) (lf 2039929) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1204359) (lf 127007486173319) (lf 1121531563521933528) (lf 1204359)) (node (lf 118209782145171) (lf 1728595) (lf 3408241) (lf 118209782145171)) (node (lf 8486285992611741450374) (lf 15101304989) (lf 13825851470) (lf 8486285992611741450374)) (node (lf 16443154611) (lf 1062978719843958954) (lf 16443154611) (lf 16443154611))) (node (node (lf 900812294652502150) (lf 8560262142083443769480) (lf 139104060407996) (lf 900812294652502150)) (node (lf 990895282651824268) (lf 1540279456911474758) (lf 3416479) (lf 990895282651824268)) (node (lf 102815948431499) (lf 123709890896033) (lf 1876150) (lf 102815948431499)) (node (lf 1107986675685277846) (lf 16175194347) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 11745222791) (lf 15906611405) (lf 3375425) (lf 11745222791)) (node (lf 10805813401) (lf 66526963769431) (lf 11678187544) (lf 10805813401)) (node (lf 97318524510351) (lf 1612345848116297766) (lf 16912957564) (lf 97318524510351)) (node (lf 103366643826858) (lf 132507057856721) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 14161207443) (lf 1712209) (lf 3375457) (lf 14161207443)) (node (lf 1384611) (lf 9150593986187843240088) (lf 1491107) (lf 1384611)) (node (lf 132503030849705) (lf 66528037642281) (lf 128658296356966) (lf 132503030849705)) (node (lf 811075) (lf 139104933028053) (lf 811075) (lf 811075)))) (node (node (node (lf 1335443) (lf 1035945575462789254) (lf 1121530463204868280) (lf 1335443)) (node (lf 7896026202252887867526) (lf 14430134419) (lf 3506545) (lf 7896026202252887867526)) (node (lf 11342766217) (lf 14832738461) (lf 1876142) (lf 11342766217)) (node (lf 12685058197) (lf 68727060930637) (lf 12685058197) (lf 12685058197))) (node (node (lf 13624500363) (lf 13893214411) (lf 3350935) (lf 13624500363)) (node (lf 10738647182) (lf 135804250415315) (lf 10939924496) (lf 10738647182)) (node (lf 129204361715851) (lf 123709555343520) (lf 16644489336) (lf 129204361715851)) (node (lf 8120639513) (lf 16040943847) (lf 8120639513) (lf 8120639513))) (node (node (lf 7600842263877932630150) (lf 1504246261309030414) (lf 3342661) (lf 7600842263877932630150)) (node (lf 15100813465) (lf 123709622509781) (lf 123155503644696) (lf 15100813465)) (node (lf 131403384971407) (lf 131407277777063) (lf 136353267253326) (lf 131403384971407)) (node (lf 12550815914) (lf 1085498367919587536) (lf 12550815914) (lf 12550815914))) (node (node (lf 954862087519248530) (lf 62128917192721) (lf 3490145) (lf 954862087519248530)) (node (lf 1876137) (lf 14765670602) (lf 13825761358) (lf 1876137)) (node (lf 1080961228892078224) (lf 136904835915945) (lf 136355548954736) (lf 1080961228892078224)) (node (lf 1876169) (lf 16712130791) (lf 1876169) (lf 1876169)))) (node (node (node (lf 10134610055) (lf 15638012103) (lf 1711436585126035516) (lf 10134610055)) (node (lf 119307817394327) (lf 16443416787) (lf 3506547) (lf 119307817394327)) (node (lf 12416524425) (lf 139103322218701) (lf 16644423800) (lf 12416524425)) (node (lf 135802102669491) (lf 132507057873069) (lf 135802102669491) (lf 135802102669491))) (node (node (lf 1171471) (lf 13893197963) (lf 3547567) (lf 1171471)) (node (lf 53328528777241) (lf 135804116164759) (lf 113259361976336) (lf 53328528777241)) (node (lf 8633913991695749628042) (lf 128658163130530) (lf 14362820694) (lf 8633913991695749628042)) (node (lf 136901614297257) (lf 16040911023) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 114909770817679) (lf 114912858300559) (lf 3490127) (lf 114909770817679)) (node (lf 1335331) (lf 136903762043081) (lf 10940022812) (lf 1335331)) (node (lf 1071953480082866318) (lf 9076870068535266394278) (lf 136353804124246) (lf 1071953480082866318)) (node (lf 68723570745373) (lf 7852548179) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 10268893331) (lf 132505178595529) (lf 3359079) (lf 10268893331)) (node (lf 1026919682631073954) (lf 1720522) (lf 1876131) (lf 1026919682631073954)) (node (lf 100617462112403) (lf 9150634525732254580904) (lf 100617462112403) (lf 100617462112403)) (node (lf 125358554317000) (lf 16577781943) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 13355901063) (lf 14027399305) (lf 139104127525053) (lf 13355901063)) (node (lf 7969822186296669536392) (lf 16443482325) (lf 3506553) (lf 7969822186296669536392)) (node (lf 1400875) (lf 1585320401323032608) (lf 13825917006) (lf 1400875)) (node (lf 135801968418967) (lf 132507057627309) (lf 135801968418967) (lf 135801968418967))) (node (node (lf 11745239183) (lf 14832738507) (lf 3178789) (lf 11745239183)) (node (lf 2214797329) (lf 1108004270018969750) (lf 131951059927056) (lf 2214797329)) (node (lf 15906218155) (lf 1941733) (lf 15436562534) (lf 15906218155)) (node (lf 1116994424628740248) (lf 1657386792527921200) (lf 1116994424628740248) (lf 1116994424628740248))) (node (node (lf 7674638247921714299016) (lf 1071971074416656582) (lf 3424599) (lf 7674638247921714299016)) (node (lf 1400995) (lf 136904298930377) (lf 136349911810076) (lf 1400995)) (node (lf 7583703057) (lf 9076870067985174806694) (lf 136354475212896) (lf 7583703057)) (node (lf 139100906021021) (lf 203416228479026) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 14429659287) (lf 123709085556881) (lf 3506535) (lf 14429659287)) (node (lf 127005875314855) (lf 68725987057693) (lf 16912769148) (lf 127005875314855)) (node (lf 837768498751226002) (lf 130307900137643) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 47834057990151) (lf 1693419988130267224) (lf 47834057990151) (lf 47834057990151))))) (node (node (node (node (lf 1335431) (lf 127008023044231) (lf 1121531563521933496) (lf 1335431)) (node (lf 12282159239) (lf 5704933395) (lf 3441009) (lf 12282159239)) (node (lf 8486322021408760414342) (lf 16980353237) (lf 14362722390) (lf 8486322021408760414342)) (node (lf 12685090997) (lf 1071985919098699946) (lf 12685090997) (lf 12685090997))) (node (node (lf 13624254603) (lf 1663051) (lf 2023663) (lf 13624254603)) (node (lf 10805764239) (lf 1540279456911474710) (lf 3441021) (lf 10805764239)) (node (lf 129205167038635) (lf 123709823844560) (lf 15436529766) (lf 129205167038635)) (node (lf 1107986675685179542) (lf 16175194343) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 13892706439) (lf 1695823) (lf 3408193) (lf 13892706439)) (node (lf 10805813393) (lf 53332287348761) (lf 12215058456) (lf 10805813393)) (node (lf 97318524477583) (lf 1612345848116068390) (lf 123159127523406) (lf 97318524477583)) (node (lf 103366643826858) (lf 132507057856689) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 14161436819) (lf 62128917192783) (lf 3408225) (lf 14161436819)) (node (lf 1482915) (lf 9150562459341049888920) (lf 1523747) (lf 1482915)) (node (lf 132503030849681) (lf 136905372803303) (lf 131956831289446) (lf 132503030849681)) (node (lf 11953940565911115726914) (lf 139104933028021) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 89070240874630) (lf 1035945575865442438) (lf 1711436585663037532) (lf 89070240874630)) (node (lf 1253401) (lf 117661972979858) (lf 3539313) (lf 1253401)) (node (lf 15637749927) (lf 16980353181) (lf 15436464230) (lf 15637749927)) (node (lf 16443220149) (lf 68727060930605) (lf 16443220149) (lf 16443220149))) (node (node (lf 95117487743115) (lf 15772262603) (lf 3416479) (lf 95117487743115)) (node (lf 1228942) (lf 135804250415303) (lf 11678122000) (lf 1228942)) (node (lf 129205167022219) (lf 7181492323) (lf 16912924796) (lf 129205167022219)) (node (lf 101717107974297) (lf 16040943823) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1187857) (lf 1504245711217672206) (lf 3359055) (lf 1187857)) (node (lf 15100813457) (lf 119311441764505) (lf 128653061865496) (lf 15100813457)) (node (lf 131403384938639) (lf 135805190037671) (lf 123159664394326) (lf 131403384938639)) (node (lf 1548349) (lf 1085498367919587504) (lf 1548349) (lf 1548349))) (node (node (lf 954862087519273109) (lf 132505178595533) (lf 3514795) (lf 954862087519273109)) (node (lf 1482925) (lf 14765670602) (lf 14362632278) (lf 1482925)) (node (lf 1466419) (lf 136905372803273) (lf 138554572243056) (lf 1466419)) (node (lf 1745101) (lf 16712130775) (lf 1745101) (lf 1745101)))) (node (node (node (lf 11208351879) (lf 13490512009) (lf 139104664527069) (lf 11208351879)) (node (lf 101715631349909) (lf 14832836821) (lf 3375481) (lf 101715631349909)) (node (lf 15637881001) (lf 9298167940976408625308) (lf 16912859260) (lf 15637881001)) (node (lf 101717107859607) (lf 139104127639725) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 43431850270727) (lf 15772246155) (lf 3383707) (lf 43431850270727)) (node (lf 2214830097) (lf 1108004270019068102) (lf 117657408552976) (lf 2214830097)) (node (lf 11879686315) (lf 827491) (lf 15033909344) (lf 11879686315)) (node (lf 136901614297241) (lf 16040714415) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 97317584773257) (lf 131405532717255) (lf 3539279) (lf 97317584773257)) (node (lf 417827) (lf 119311441666201) (lf 11678220316) (lf 417827)) (node (lf 1071953480082833550) (lf 8781695141208057757862) (lf 15369764960) (lf 1071953480082833550)) (node (lf 139100906021045) (lf 203417436569682) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 100615582834835) (lf 114912858284177) (lf 3408231) (lf 100615582834835)) (node (lf 1368103) (lf 1810525) (lf 15436374118) (lf 1368103)) (node (lf 102816485367955) (lf 1630362445917470794) (lf 102816485367955) (lf 102816485367955)) (node (lf 1630279) (lf 16577650871) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13356032135) (lf 15638143177) (lf 139104597410012) (lf 13356032135)) (node (lf 7969822190145161576584) (lf 14832803989) (lf 3187075) (lf 7969822190145161576584)) (node (lf 102816082665643) (lf 1585320401054597152) (lf 14362787926) (lf 102816082665643)) (node (lf 135801968320663) (lf 8855504637150434525356) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 13892722831) (lf 15906480331) (lf 3326245) (lf 13892722831)) (node (lf 53328528744465) (lf 1108003719927611542) (lf 136349106503696) (lf 53328528744465)) (node (lf 12685025453) (lf 2007269) (lf 15704997994) (lf 12685025453)) (node (lf 1116994424628641944) (lf 1657386792527724592) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 1204243) (lf 1071971074416656526) (lf 3473751) (lf 1204243)) (node (lf 1466531) (lf 123709622395033) (lf 1425443) (lf 1466531)) (node (lf 97318524526737) (lf 1908841) (lf 15436914790) (lf 97318524526737)) (node (lf 1135011022027194524) (lf 2007157) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 118209782161559) (lf 132506252353737) (lf 3359083) (lf 118209782161559)) (node (lf 100617059360903) (lf 15101305045) (lf 1491118) (lf 100617059360903)) (node (lf 12416622771) (lf 1071986469458690250) (lf 12416622771) (lf 12416622771)) (node (lf 127007486189767) (lf 1693419988130136120) (lf 127007486189767) (lf 127007486189767))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d22b9c15d095d 0x12a423a45758432 0x10d621a84488aef 0x121a224c49b0931) (w 0xf04243c4990936 0x142409585368af3 0x15f616b81f48af7 0x15fe24c849b08d1)) (q (w 0x160e1ff8581863e 0x125a2c2c36107f9 0x10cc23d45878aee 0x162611d857488f7) (w 0x12a4241458b84c2 0x9c413b81f48b1b 0x9de095815884e3 0x57413685790b09))) (q (q (w 0x12c280457986c2 0x162e2c582628b1f 0x2ba220c49f0881 0x86415e449f8116) (w 0x163423a45918422 0x82c13781f488eb 0x4f421045938422 0xa442c445958272)) (q (w 0xbcc17883290656 0x165e08083548b13 0x119a2ccc3f70851 0x3a2cdc4a3094a) (w 0x12c28e459d89de 0x104007459f89fe 0x168e27f84e50b43 0x168627e85a10a2d)))) (q (q (q (w 0x11b22d2c4370941 0x122c22945a788de 0x1156237845488a7 0x3a245c4fd001d) (w 0x13a400744f189e2 0x79c216844c89d3 0xc440fa44fd887e 0xb3c2be4311862a)) (q (w 0x151c0258508859f 0x7d427a800e862b 0x15f61fb81a489eb 0x16a619e833f083d) (w 0x116222ec49b08b9 0x139400744598952 0x16ae22e845089cb 0x7d22d6c1010351))) (q (q (w 0xb1429645af8616 0x11922d8c5210a3e 0x129425145b388b2 0x16de02580ae8b6b) (w 0x3d22dcc2ff03e9 0x10fa277c55109de 0xbc2216c0e3085a 0x104055443f80ca)) (q (w 0x16ee03a80a88aa3 0x16f602180410a09 0x16fe06d80df0351 0x2ba2e0c12b02a5) (w 0xedc21445c38082 0x171e04080a88b8b 0x113a2e4c30305e1 0x173623285cb8952))))) (q (q (q (q (w 0x28c03645cf849a 0xd6a051c18d053e 0x5620c6c101076a 0x74428b429f8202) (w 0x138400745d189ae 0xfdc2df800e89c3 0x13b6276800e8b7f 0xf4a036c18300d9)) (q (w 0x36c08241838b26 0xf3c10d8374820b 0xcfc203459387a2 0x5e40d245d38676) (w 0xf4a2ebc0770bab 0x12222ecc219043e 0xb1428a44338866 0x12a423f44898a0e))) (q (q (w 0x6fc07581bc8bb7 0x6fe14282f4837b 0x12a424845dd844e 0xbd411e82388953) (w 0x178602585df85e2 0x104a2f1c1790391 0x10bc25185e587c2 0x12462d28490885f)) (q (w 0x129a251c4970801 0x10c624c84130862 0x7221d0c33d0741 0x2aa24cc17f030e) (w 0x1c405745a58162 0x73409c81308bcf 0x129424945e98392 0x17b625484968bd7)))) (q (q (q (w 0x11de24984a508ed 0xde2249c2110419 0x16d4242437988fe 0xde621b837888ff) (w 0x2ba21bc01d04c1 0xf841ed443f887e 0x98c249825e890b 0x4ca252c2350927)) (q (w 0x5640ab85ef826e 0x36c06e81588be3 0x109c2f845f3884e 0x9d40fa45f18be6) (w 0x17de119837e8beb 0xcca2fcc065051d 0xe1a2fdc0e10672 0x10022fec0290056))) (q (q (w 0xe02190c3210afe 0x163422745ff8722 0x163613683c0889f 0x147a300c391083d) (w 0x2a2301c3f107de 0xfd4199460580f6 0x16be18385ae8667 0x552303c28d05e9)) (q (w 0x552304c139027e 0x6c083460b8212 0x109c0aa81590212 0x18360c283e88213) (w 0x109420f818f07d1 0x2bc15a82f48c1f 0x18461978348856b 0xbc4309c295051d)))))) (q (q (q (q (q (w 0x185e13a82608c2b 0x34a30cc3c9073d 0xc8230dc0a9007e 0xc9a190c26d06c2) (w 0x12c270461d84f2 0x3742f4461f808e 0x15cc28945e9839a 0x188e1c584148c43)) (q (w 0x1896023801b015d 0x1a40c4829b00dd 0x626109820a80df 0xefa14dc2bf0576) (w 0xc8c15d46278716 0x18ae07481de8c53 0x7d223cc49b08f1 0xedc12f449b8602))) (q (q (w 0x18a4178462d8096 0x18be11e82f08c53 0xf341e8811306e9 0xb3416881f48c63) (w 0x8ec10881f4859b 0x7d2168c327057a 0x84c0fa42dd85ba 0x17b62f683fe8c67)) (q (w 0x70231ac2cd0571 0xbac31a463781d2 0x17ea31ac2f1047a 0xfaa31cc385075a) (w 0x62e202840b0316 0xffa24dc2ff0935 0x18f61f0863b8592 0x1014204811706e5)))) (q (q (q (w 0x190609681588c7f 0x190e1db804b04c5 0x694322c10b0209 0x130e261800e8c8f) (w 0x7d2072c0e5001d 0xcfc0c5427f84fe 0x2aa324c427080a 0x13f4071464b8072)) (q (w 0x193614c841e89fb 0x193e20d818f03bd 0xc7a328c2130411 0x11bc246465384da) (w 0x195611782f2891b 0xbd232bc3030845 0x5d40d2462f8c5e 0x196e1b383d28cb3))) (q (q (w 0x16ce15485b3063d 0xb7232ec3ed080d 0x9ec13f42dd85b2 0xb2c2c0840084ff) (w 0x80c15f458186c2 0x182e30581588407 0x32c056465f876e 0x11b6246846c8cc3)) (q (w 0x922246c0390cc1 0x72a331c31f0b9a 0xda41aa4665839e 0xb2c18d436981fa) (w 0x79e22681e68ccf 0x11361dd84750685 0x232230c46f08c1 0x11be05580af019a))))) (q (q (q (q (w 0xeea334c0cd0651 0x144c1b08585090e 0x7415d43bb8a1e 0x6412e466b856e) (w 0x334054466d84be 0x19ac10582b68cdf 0x974336820c8cd7 0x69400d810484bb)) (q (w 0x90c193466d8346 0xa5431f4671848a 0xd0a31fc1f505ba 0x1174153467386c2) (w 0x1940d2467588d2 0xd54085840a8cef 0x3f41aa467986da 0xd5400f82088cf7))) (q (q (w 0xd9c202467d86a6 0x1a0614a84048cff 0xff2341c10f06e5 0x173c18f46858afe) (w 0x1a1e04584fe8b9f 0xf32344c35f07f9 0x184036468b86ce 0x5f606f817c80db)) (q (w 0xfaa1f4c33f07d1 0x38419a43eb867e 0x5ee06f817a866b 0x4c2099c0dd0265) (w 0x36c083413181ba 0x4d606e8134820f 0xdca1cfc33d073d 0xcf41d143738676)))) (q (q (q (w 0xdd619d83748747 0x187a0c6c3f50319 0x3742f7461f8086 0xcce07083328bdf) (w 0x19fa306c33f0c19 0xfcc101467f87da 0x35e06b81708407 0x186206cc0d90661)) (q (w 0x1043204171867a 0x4262f981088663 0x22f9c3ed0cf1 0x10f407140018856) (w 0x10ae225843a81c7 0x221cc4430871 0x36c00740018886 0x39e073800e81b7))) (q (q (w 0x3a070c0e1001d 0x37400740d581aa 0x37e06f800e81bb 0x3a21dc4eb001d) (w 0x13dc007443d89e6 0x112e27c800e8887 0x3a26ac4d5001d 0x12b400744eb89f6)) (q (w 0x1e00380f4801f 0x3d2005c00b01e9 0x79406c400d801a 0xce419a40d9866e) (w 0x79614a860c81eb 0xcc20b8c24302e1 0x33426243318762 0x144c1c583bb0592))))))) (q (q (q (q (q (q (w 0xf4a19ac2650a22 0xe840a080e906ea 0x4e0098104866f 0x37a1bac0190415) (w 0x6a2256c00b000e 0x242f444f38c8a 0x8b6116825c89ef 0xe8212ec3b30851)) (q (w 0x13e61e683d30282 0x13ee2118143073d 0x1382306c0290261 0x1866005800d000e) (w 0x10a2320c28505e1 0x14342dc4679875a 0x21c04084e08b73 0x1a3e14a84228d1b))) (q (q (w 0x1a461f0838b0775 0xa92218c43107fd 0xfd421445ab8b56 0xada34ac3a70d27) (w 0xfdc176842904ae 0x1a4428942578512 0xebc1d98334856f 0x14441c485f6866b)) (q (w 0xfd419982b70776 0x14341f083350852 0x1314164826509fe 0x8cc17942b7819a) (w 0x107c0a1839f0667 0xa5415b85170cae 0xa0c12b850705e2 0xca427f80cf064e)))) (q (q (q (w 0x95e2dc850d03ea 0x2b215bc3ad0d25 0xa4417843358076 0x14340fa82570777) (w 0x19aa12bc5150b72 0xbca2fbc28907ee 0x117c2298249044e 0x7ec1788285054a)) (q (w 0x13142fb85070592 0xc9c28280cd04ca 0x1a54287861d0652 0x7d412b83bb09fe) (w 0x95e28a85b90a1a 0x17de11983af04c5 0xe361c7838d09f9 0x95c16c85b90651))) (q (q (w 0x1a021c7c50d03ea 0xc9c14182f10786 0xbb227ec42905b2 0x18741d982530c7e) (w 0xfc4193842909fa 0xb642dc84ff019e 0xe3c28681f504ae 0x95e27d841e84a7)) (q (w 0xbb21c7c3e5083d 0x109227dc285044e 0x63c1f444fd831e 0x18622dcc41f084a) (w 0x1f415d46198a1a 0x18fe21a84568c3b 0x19362dc82970c99 0xf32335c38b081d))))) (q (q (q (q (w 0xf3a340c2150422 0xaf2348c3d10436 0x8fc11c407d80fa 0x138234bc02b0d27) (w 0x2a4015803b00ca 0x1a6605582f105e6 0xdfa34dc3f50349 0xc6a1c9c393045e)) (q (w 0x19aa34ec4130b36 0x8dc179466b87c2 0x1b6036809c8d3f 0x1a861ae821506a9) (w 0x1a8e0e681db0261 0xaf233ac6750635 0x5ea103c3f3040e 0x7340e586a58302))) (q (q (w 0x195618086548d4f 0xbca27bc06709ed 0xbca354c5b9047e 0xa3c00486ab8472) (w 0x76c30c46ad85e2 0x19e61f686788d5f 0xc26186830903e9 0x1a62186c3a50851)) (q (w 0x166c20a4699818e 0x69c0bf817c882b 0xdbc0fa459b8352 0xd4e1b583528d63) (w 0x15d2359c29d0315 0xbc22bac2970482 0x6c420346b5851a 0x86c0c546b787ce)))) (q (q (q (w 0x5e40d4418b83d6 0x1ae60c783ea8437 0xfb41b681b50815 0xf3c088840a8d77) (w 0x1af61c883a506e2 0x1afe0f581ef04a5 0x7d2360c5a70901 0x61c35742418482)) (q (w 0x1b0e11f841e8d5f 0x7d2362c5af05e1 0xc721c7c5af071e 0xa92363c26d0172) (w 0x15fc18d46c988b2 0x9be13785f48aff 0x7d413a836f09f1 0x7bc17044f98752))) (q (q (w 0x8fc19b45f583d2 0x1ec0d243378c62 0x1b3614582f08d97 0x16e2342c685063d) (w 0xd4a367c1ef0732 0xf021a9c3b303fe 0x9b4329846d88da 0x1f6167807c8da3)) (q (w 0x1022369c3df0cad 0x19c14746d587ce 0xbf420a831a8daf 0x10be2178466882b) (w 0xa641f546d98636 0x10a236ec4070db7 0xbf434e46df87e2 0xbf405c869c8dc3)))))) (q (q (q (q (q (w 0xf6414380d68173 0x11cc22080d907ae 0x35e1c6842d01c6 0x35a06cc3e10861) (w 0x7540e9836506c6 0x19ac20783fd0b0a 0x119425483e10826 0x11a422484670b6a)) (q (w 0x38e1f8840a81af 0x2a20e9c1290395 0x6b429641d58192 0xd8e09581cc850f) (w 0x147a1b2c12f0399 0x1d404184c7058e 0xff61f0852c871b 0x6fe22c81bf0549))) (q (q (w 0x72c207c1810399 0x3400584e4885b 0x9a425844318a4a 0x10c600384308883) (w 0x552239c1dd0395 0x4ac0e544a982ce 0x5560b081548b0b 0x562335c075015d)) (q (w 0x56232fc65f020e 0x55a371c1570bde 0x324055416782ce 0xeee14b83ba8dcb) (w 0x109c373c04b04c1 0xd4113824e8dd3 0xaa403880af037e 0x6fe2e582c103f6)))) (q (q (q (w 0x84c375c01d0419 0x14742cf86e9015e 0xbdc18d46e989fe 0xa1405482f10162) (w 0xaa4152846500e2 0x6fe0fd82c1037e 0x9a417983230a41 0x93c12684b1044e)) (q (w 0x2bc0548035007a 0xc0416e83f88ddb 0x17e417846ef8a4a 0x1bb41dd86ef0bf3) (w 0x1bbe27f845f08a6 0x17e637683bb0bf1 0x30c055803d0961 0x17e417b831b0162))) (q (q (w 0x117c22c845308ca 0x13fc1608521037e 0xbc20dfc1fb0546 0x1c414280a90646) (w 0x6fc37782a9054a 0xa8c1a082c103f6 0x162c10c86ea837f 0x14742cf86e9015e)) (q (w 0x109c29282a3037e 0x16120dfc3410776 0x10406982390142 0x18d4167804b007a) (w 0xbc417a80af0152 0xab415982af0c5e 0x51408d800c855b 0x7340ed81d70292))))) (q (q (q (q (w 0xbd418b80670392 0x172c125822705e6 0x31404c831f08ca 0xb94134821f0442) (w 0x149429082e10bea 0x2c401a83bb0582 0x8e208dc03d0962 0xbcc0f4806706c6)) (q (w 0x33419182e705e2 0x10402285a30236 0x2bc054804b0b3e 0x4ac11c411b8776) (w 0x1940e6862f05ea 0x10402285a300c6 0x10fc14742218096 0x254172832305e2))) (q (q (w 0xfb408d82210156 0xab428f81bf0a4e 0x13fc28c85250776 0x46e22c84a2812b) (w 0x18ca0dfc5250861 0x109c12f8261047a 0xfb41f985b08443 0xb1c301852c855b)) (q (w 0xd4408342af8596 0x10042c383468567 0x1092167c1ad06c2 0xf42170c13f0282) (w 0xf422042e5827e 0xfa218bc4ff0b3e 0x1acc2024347852a 0x10860e784208777)))) (q (q (q (w 0x164a218c29705e1 0xf62220c0e902c2 0x20c05743d988ee 0x11de0c081de88a7) (w 0x6640e644a3827e 0x37a2c5c1590b0f 0xa4c120459380c6 0x844120c2f505e6)) (q (w 0x17e604180a88beb 0x180e0228089015d 0x10a2319c1290d4d 0x4040d346358756) (w 0x37406d81588d67 0x13ce279857c8dd3 0x97a375c0890159 0x1ae22fac2630bea))) (q (q (w 0x640c4441b8836 0xe120c4c2bf0576 0x8be11782f3048a 0x2ba122c1430745) (w 0x2042ce438580ca 0xa4c14743a3810e 0x1bb617a82f30d73 0x1a8c0e446ef846a)) (q (w 0xc004808c8d47 0xbcc1c286b8811b 0xbdc17946b985ea 0x68c04385928de3) (w 0x66405746f3834e 0x2437746f5839a 0xea410086168ddf 0xc1c34786c48403)))))))) (q (q (q (q (q (q (q (w 0x9d4106461783d6 0xea41b783cc841b 0xe0411f83868d1f 0x1be60fd824c8def) (w 0xf0237dc2670969 0xe541c046fd84d6 0x9140e546ff874a 0x1bde37b8381048b)) (q (w 0x14ec005800709d1 0x1c0e1e8852a8e03 0x1c06e80db02a5 0x37c0e647058016) (w 0x12562d384948e0f 0x1c02217c42f0639 0x4a406e4709801a 0x1c1600687048e17))) (q (q (w 0x54a220c3ab0881 0x90c1d0470d8756 0xffa121c3cf07a6 0x12c082457f8afe) (w 0x4e40e4470f802e 0x1a841044711839a 0x1a860c381c68413 0x14f219ac0cb0669)) (q (w 0x7dc0fd835f031a 0x172c224824d0802 0xb1418f846508d2 0x187429982690a6a) (w 0xd402584b30a6e 0x2c406580cd0132 0x150c0d580a9015e 0x5e40338501036e)))) (q (q (q (w 0x16ac1264713832a 0x14cc16281fb04d2 0x14d429e84b30a6e 0xc842b045ab8a86) (w 0xb142d483cf05ee 0x158c25c85570abe 0x13bc0ef833b067a 0x73408f8145001a)) (q (w 0x109c02585ab0bc6 0x2a405883f507ee 0xc860d480af006a 0x18642f181390399) (w 0x1a414283210a02 0x31406580cd012e 0x6bc0d587130152 0x1862034c1b3036e))) (q (q (w 0x6cc0d785010e22 0x19aa04bc0690322 0x10ba190c1cd0292 0x1b22217c1d105fa) (w 0xe6c22044b983f6 0x48c1cb83808883 0xd14197853f0762 0x5741e084830aee)) (q (w 0x17ec220854106c2 0x14ec134842f0a8a 0x48e058853d0a86 0x14da1a2c58f015d) (w 0x31406684db0246 0x2bc01e84b30152 0x14ec00683450a66 0x64404b81010642))))) (q (q (q (q (w 0x6dc0d7806901ee 0x11405740698366 0x47c30481ca812f 0xd7c0c684428247) (w 0x93420081f703f6 0x119423485cb0892 0x13c413482c5063e 0x16fc05880cd0b3a)) (q (w 0x13b4275800f0152 0x114020803d0c3e 0x6dc0d580af006a 0xeb407a418d80d2) (w 0xd7c190c35b06b2 0xd1623484490802 0xfd41038489063e 0x7ec2e742078a2a))) (q (q (w 0xaf21cbc5070912 0x81c287839707ee 0x81e01a80170032 0x73c35785e50b41) (w 0x4940db85150396 0x6bc30c850109c2 0xc7423385b50366 0x81c270802b0de2)) (q (w 0x264257850904d2 0x2a405880cb019a 0x187c28281b70356 0x1a6057818d00d2) (w 0x6fc293811706ad 0x5340a481fb01ea 0x73428f812b023e 0x89c17a8067051a)))) (q (q (q (w 0xd4126824b03ee 0x6e40df40998932 0xa340e685b1023e 0xc7c17b82f100ce) (w 0x2642e58465063a 0x167c18b85a30932 0x2a405780b1008a 0x1a428c84ff0632)) (q (w 0x26433785208133 0x168c055406980d2 0x1ec03c80750126 0x5fc350406980d2) (w 0x44408581508127 0x9a4136854a8133 0x34c16981c0831b 0x194c37d831e8373))) (q (q (w 0x624080804c840f 0x80c387439787ee 0x62614681888407 0x173a1e0c27f07a5) (w 0xed4214442f84d2 0x12c1fb81890883 0x1042df808b093e 0x5f20c4c08b093e)) (q (w 0x9b42c0454b80ce 0x6260c485008b1f 0x144c05fc0bf0b1d 0x1314257850f0a12) (w 0x3fc2cd458f8a2a 0x62400285010b43 0xa6a0c4c08b07ee 0xf3a2d5c427076a)))))) (q (q (q (q (q (w 0x62428c46098722 0xf4020800e8313 0x24c0dd466f808a 0x139409480938132) (w 0x62403480890116 0x26633780af0cde 0x5e40d4828d072d 0x6ee004800507ee)) (q (w 0xdea037c06f0575 0x6ec25846a18d82 0x20c057804b007a 0x114a04cc1890132) (w 0x180c06e828d0bc2 0x6f20ddc12b0252 0x16fa0dec3f707de 0x6ec0c444538116))) (q (q (w 0x1abe02285a28bc3 0x1b262fc86c18156 0x1b2437dc08b0151 0x10424f80928d93) (w 0x178435780928e1f 0x16fa049c0690312 0x1c3c049808b0c06 0x24e03481890bc2)) (q (w 0xbc4050862901a5 0x20c0de828d0396 0x13c2f086c90126 0x13e0c480690132) (w 0x13fc0c481910399 0x1a5c3074093809e 0xc0c1d983ad05e6 0x3a407681df0852)))) (q (q (q (w 0xd2c32440998382 0x186421482bd03b6 0x5fc04c81b505a6 0x13fc03481bd0352) (w 0x96c10a83748133 0x10a415e81db0c92 0x5fc0da82d30c32 0x13fc03481bd0352)) (q (w 0xb4411f82cc84b7 0x77c18182f30c1e 0x96c0e080e901da 0x6a40bf80c90132) (w 0x26627f8069037a 0x22c01c803b0b7d 0xb4624a83da84b7 0x14241f08269063e))) (q (q (w 0x145425785170a0a 0x11c00c82bd0582 0x186401581b50b7e 0x2840ec81dd05e6) (w 0xa14144809901a6 0x2a4058817f02de 0x86c0d480af04b6 0x62403481bd0116)) (q (w 0xbd204cc04f09fe 0xafc00c85bf0056 0x62410d80af0132 0x13fc0458069037a) (w 0x24c0e58099809e 0x642df40938312 0xafc24f82d38052 0x31c1cb434b8116))))) (q (q (q (q (w 0x1bc057810b0406 0x242fc81790436 0x1be045834b000a 0x13fc0de8093051a) (w 0x80e0348189009e 0x3c409d83090149 0x70430c81b905aa 0xeb41ad413b80d2)) (q (w 0xc6c1f082d08373 0xc3c2bd85170a2a 0x7a401980a505ee 0xb0405880c905d2) (w 0x195416640338262 0x6d4098803301a6 0x1ac09d80e901da 0x6a404c816f02fe))) (q (q (w 0x16fc15e80170522 0x2bc014825b05a6 0x1bc142808b0152 0x13c27f81bd0126) (w 0xce10180690312 0x362027c3e10981 0x1abc27f406b85ee 0x24e03285de80df)) (q (w 0x2660e6812b0152 0x10ba09dc10b02ad 0x1b0427f417f83f6 0x6f61d882768313) (w 0x19f2101c0f506ad 0x9de19c81ed0676 0x62404cc0090131 0xaf627f80ab0096)))) (q (q (q (w 0x62415e80630151 0xeac09582428313 0xa040fa42438e1a 0x6c0ab427d84fa) (w 0x87c34142bd802a 0x102a166c4070812 0xfac14c81eb0d06 0x99c18e4299859a)) (q (w 0xb4e1b083bc85a3 0xb561c884fd0c01 0xba61b383a7079d 0x38a13fc27f064d) (w 0xf1420f434b836a 0xdd6119825e86b7 0x14221cbc3a907a5 0xb2426443bd8912))) (q (q (w 0xb2428343c58a86 0x13141f883f70a2a 0xb2426343db89fe 0xf414144958a5a) (w 0xb2426644fd8096 0xb1c2ae44cd858a 0x132a266c4cd09a6 0x10a2269c54f0596)) (q (w 0x8ec356457b8762 0x133426985548bc3 0x6160c281a2899b 0xa7a269c5bf0b39) (w 0x8c4177429f876a 0xac0ac45f98602 0xa3406d4629805a 0x180c15d81a70082))))))) (q (q (q (q (q (q (w 0x54a15dc08b093e 0x18c0be46498052 0x55a32ac1a70346 0x43c0ab46498c92) (w 0x5240e6467d8226 0x2040bc80af0d2f 0x1b060fd85b28d5f 0x7cc19d82e30809)) (q (w 0x164a364c1ed067e 0x1c3e0e481cb0252 0x13922c4c3050b11 0x5c203ac07500f2) (w 0xa7420d41718282 0x1a0e19d86828837 0x1ada1c9c3a50725 0xfb41a946b787e2))) (q (q (w 0x1a2e1d3868a86a7 0xaca1d1c08b0745 0xfd415642b3803e 0x1d603d8074855b) (w 0x12b21c6c0810719 0x9d434744ad801a 0xcd603c83348d1f 0x197a304c3a50c11)) (q (w 0xfdc279465f876e 0x88614b822089e7 0xb3230bc1f30c2d 0x7a411642cd8ba6) (w 0x16ae1db85aa845b 0x18ca110c5750441 0xfdc15d45758012 0xd3e1a785fa8577)))) (q (q (q (w 0xbca319c53b0e11 0x7f412647098606 0xd42f34037806e 0x179e11985f483fb) (w 0x54c324813d0265 0x1c4e04086588e23 0x836316820d0c85 0x15f42df80670535)) (q (w 0x2e2321c03307ee 0x1408240b987c2 0xcf41e7471582fa 0x1a6c08247178676) (w 0xb3234dc0eb0302 0x1102166c3f10202 0x5fc25f471987ea 0x1c6e022844a82ff))) (q (q (w 0x7ec1b0811b0551 0x1c7613386c08237 0x15c62b583610ae1 0x36a38fc081015d) (w 0x1ba2390c6f301fe 0x10da391c081010e 0x1aca21bc3b70092 0x8241ae46b387ea)) (q (w 0x1c96019857c8413 0xcda012c2230049 0x16bc21143378476 0x1ca603f857c8e4f) (w 0x1cae1ed80cd0779 0x1c005800d01c1 0x5cc256472d8672 0x1cc600680da8e5f))))) (q (q (q (q (w 0x15ba14ac29507d5 0x125428f456f87c2 0x19ce1978672892b 0x1cce39781d90395) (w 0x11fe311847f0c4d 0x732254c3ab0951 0x18e41c147338e66 0x18e606b831a8707)) (q (w 0x69a39ac01d034d 0xfaa39bc017002a 0x5e40e643eb82e6 0x1cee042857c8e73) (w 0x6940d380fd0e5d 0x12442f2473d87ea 0x1b6e36d840a8923 0x130a39fc1d70391))) (q (q (w 0x3723a0c081010e 0x13b23a1c00d000e 0x1524006800b000e 0x17fe1d285fe8e8b) (w 0x2c006800709e1 0x1c22147478aae 0x157e2af800b001a 0x10123a4c0810e41)) (q (w 0x1c823a5c33f0676 0x18da3a6c6f30d5e 0xebc1ba463781de 0xebe1f0841086eb) (w 0x10460af816309dd 0xeba1c3c237070d 0x8d412f43af8716 0x1b2e03486ca89df)))) (q (q (q (w 0x18da05ac0b50dc1 0xd9c32e474f80d2 0xca4189827c8cbb 0x57437e4313865a) (w 0x88c10e83d28ea3 0x1d4e1b783c0843b 0xca419582db04f9 0xb6e20b840484fb)) (q (w 0x9ba194c0d10659 0xe941e8432b87ca 0xe74358432d8722 0x164a1cec3d107a6) (w 0x1acc0d18649057a 0x51405743d38202 0xdcc10f84088d63 0xdce1f886b707ce))) (q (q (w 0x19ee1fa81170cf5 0xda235bc0c50159 0x3e432a436987ea 0x6040c381a28eab) (w 0x1d661f8830c8eaf 0x72a068c0d104f9 0x4e40ef427d8946 0x77a3adc1c9039a)) (q (w 0x1240ac475d8286 0x12d413384bc8093 0x35c363418d831a 0xa741f540d785fa) (w 0xa5c10f82e2853b 0x131a10fc409080e 0x2c3a14287850e 0x76c0eb8746852f)))))) (q (q (q (q (q (w 0x5a40b584ac896b 0xdf61be869282d3 0x36c0d14693805a 0x99c23682d08d8f) (w 0xbec17c81e685a3 0x2c397873e85f3 0x11b61f2840885f7 0x69a363c0df0d8d)) (q (w 0x34225473f821a 0x4a3a1c00b000e 0x1cfc04f4013821a 0x10861ef8420813f) (w 0x1b603f806d0e51 0x150a394c5610e85 0x6c436a473f8596 0x1cfe39f84c88dab))) (q (q (w 0x1b5a12ec3f504b9 0xc3c17881c90c2e 0xafc00f829a861f 0xfc42aa42bf834e) (w 0x1c398461787ee 0x2fc25946d78016 0x1cc62a1853d0a82 0xac600e82b10ca1)) (q (w 0x195232cc0770cb1 0x1d0e1f885d30532 0x19b633687150ca9 0x12ec25e838b05a5) (w 0xebc2b242d38982 0x14d21d7c5670ad6 0x1bca25ec4c9058e 0x1322260c6c70206)))) (q (q (q (w 0x10c05745658e62 0x9608c80248acf 0x1d0208cc08b0e49 0xe9c1b4456b80f6) (w 0x165e1da859686d3 0x192a024c3b70091 0xed41e94715818e 0x62e0f6818a87a7)) (q (w 0x1a6a321c08b0c85 0x7ac3a9469b830e 0x60e38b81828e4b 0xc3a1cec0f10739) (w 0xfdc15f430f83ba 0xa662e98298857f 0x165a373c3b70dcd 0xfd41e9459787ea))) (q (q (w 0x62e10c818a87a7 0x3c27580b90915 0x9a412540b989aa 0x92e01586ec8433) (w 0x1c5e043808101b9 0xa3c14981ef0d55 0xfd426042938bbe 0x92c38b87068983)) (q (w 0x2ac05485c7002a 0x1cc609e82968d57 0xafa3a0c3610da1 0x14d215fc57d0a96) (w 0x1a6c0d043c5878a 0x9ac37c41818302 0x3e41d885c08a97 0x17060bc80de8afb))))) (q (q (q (q (w 0x112420083e10ae1 0x194c13684690b06 0x12cc3a085368ae3 0x14da329c5410a7a) (w 0x194c34dc535058a 0x135c1f080b48e83 0x2d628b8509098a 0xe0210ec21d0045)) (q (w 0x10424f47478762 0xcc0bc87210ea7 0x1a123afc3f70232 0xf841b082cb04da) (w 0x14f426485370966 0x1d5607587548ec3 0x150a199c3030665 0xc0c176469b8d36))) (q (q (w 0x1cee0bc873a85db 0xa5a31cc2fd0c71 0x16341694763823e 0x1d842a042d386c2) (w 0x19222c6c5430a8a 0x1c5413e464981f2 0x1d960d684c284fb 0x131418c81ad0b1d)) (q (w 0x1c542e880b48b1f 0x2d627083190b1e 0x2d23b3c10d0209 0x77a3b4c319099a) (w 0x72407580e9018e 0x171c0d081050b1e 0x18aa3b5c1790102 0x31c08281c901d6)))) (q (q (q (w 0x5e404085c70342 0x18ae3b5876881d7 0x61c0ef80c70b1d 0x18dc05a85e30b8e) (w 0xc6426685010c56 0x16d416983ae8c57 0x11ac233815b0866 0x73c0cc820702a2)) (q (w 0x7340578235046e 0x4a402086ed0396 0x1d942b8800e840f 0x18ac18c84cd040e) (w 0x160c11a818c840f 0x134422581ad0dda 0xc6426682070ade 0x66413e8150840f))) (q (q (w 0xf40578129039a 0x1c84213872284fb 0x81c01e80af04fa 0x1abc0d042d38c56) (w 0x7021d7c1790102 0x81c24c827d01ca 0x15ba103c62b05a6 0x6342c1804f0ae2)) (q (w 0x6ac05785b7007a 0x133410383af0102 0x19ba027c62b0632 0x2c4055818d8186) (w 0x13c103c0b10b8e 0x171c274404f8c56 0x18e426d8715018e 0x14e429884e70b1a))))))))) (q (q (q (q (q (q (q (q (w 0xc6426685450a82 0x304264427d809e 0x13e027827d05a7 0x9f611b82350771) (w 0x2d21dcc0c70b8d 0x1314165811902f2 0x2d6027875f009e 0x8be1c1822f0489)) (q (w 0x2160bc808509e5 0x18e426d80c70df5 0x139c39f82d30ec2 0x15142a085390a62) (w 0x13e02780b50632 0x137c28180d70a25 0x12bc26b85170a16 0x2a424680b5818a))) (q (q (w 0x16ec07580b481af 0x1ec03480d709c2 0x135433786b6816b 0x122c1f086390af2) (w 0x110c21e80d50876 0x1a403d83af0b86 0x170c22540d5816a 0x1a403d80d7875e)) (q (w 0x13c05a80d501d7 0x1ec0c680ac81ab 0x2d406a83af0162 0x72a056c04f00d2) (w 0x2bc062802908ee 0x138408280e9013e 0x1a42eb81a5034e 0xef204fc07b0582)))) (q (q (q (w 0x27c05ac31907ee 0xebc2e184d2813f 0x2b4162809f00f6 0x86a04fc04f00d2) (w 0x1de03b85d70c8a 0x1402056c07f09a5 0xf433040d5813e 0x1d0416082ba831b)) (q (w 0x12cc061815d0af2 0x14f41f0807b031a 0xc6403485450a82 0x6a4033859a848b) (w 0x13c12280d48867 0x574329404f813e 0x191c10d409f8966 0xe427080d582f2))) (q (q (w 0x19041534245815e 0x127c28380af00e2 0x1414333803f05ee 0x127413384590b4e) (w 0x163c2008581092e 0xd8426280c1035a 0x1b4425742a78a1e 0x32c302443b8ae6)) (q (w 0x12bc061843a887b 0x143c1b082a7087a 0x15cc37882d0854f 0x10f42de802b0162) (w 0x1fc24f86fb0b7e 0x2d41de84c500ee 0x143c1b082a70596 0x76c17d40778632))))) (q (q (q (q (w 0x1c742af407f8396 0xedc20881630e8a 0x664069815902a2 0x2ac0ee81d703b6) (w 0x104038870f039a 0x1d7c18c81290b86 0x13b41db86e8854f 0x2fc2c0866f04ce)) (q (w 0x2fe26187650886 0x774168c03d01a5 0x10460e480af0152 0xa9c05f81790102) (w 0x57436840bf8632 0x634221800f06c2 0x1a403d83af0b86 0x170c2ce400f817e))) (q (q (w 0x1334034807b075e 0x2fe3af8319058a 0x1dc05f8207001d 0xdd4099400f809e) (w 0x55c0ac815f005a 0x18b40fb82cf01ee 0x99c29983b70dce 0x15942c0803d04ca)) (q (w 0x1de29e84c9035a 0x1dc03d818d013d 0x1de00785010632 0x1cfc34d80690575) (w 0xb4a04fc3190582 0x27c03b80b10c0a 0x542007c00f0a02 0x7740cc80d302c6)))) (q (q (q (w 0x1c3c0e680ab00fe 0x20422581290082 0x5e420840778ac2 0x3ac03b85c30896) (w 0xc6400785410a26 0x49417d400f809e 0x11cc069404f80fe 0x2a401c802900ef)) (q (w 0x5e406e407f815e 0x130a04fc1cb0392 0x109c0d340eb8c0a 0xec40968386831b) (w 0x2b605684c2825b 0x732103c12b0e71 0x702153c0df01ba 0x1b1c07280e7011e))) (q (q (w 0x23e15183f7015a 0x27a056c0c101d5 0x3c28a40e583ba 0x133438e854c81d7) (w 0x1bb4038807b046a 0xc643af85c30aaa 0x3c2b685690012 0xf40bf42bb81d6)) (q (w 0x2bc266854d006a 0x2042aa80690b6e 0x13ac18c875f075e 0x3ac00785690576) (w 0x5fe108820a81d7 0x150a15dc0350cd5 0x13aa075c00f01d6 0x137425f85c70e2a)))))) (q (q (q (q (q (w 0x3ac05880bb0186 0xa84052400f801e 0x3ae0628604814b 0x23a0c0c4990301) (w 0x4ac3834085810a 0x594324408f840e 0x7860f0857e8543 0x8fe0f8823f0c61)) (q (w 0xeac0b280f902a5 0xb4e00486ec859f 0x72c04f82fb805a 0x74e0e9809e86eb) (w 0xe1e119804d0709 0x23c208c2370dd9 0x6b42f6443b840e 0xa1426283d7087b))) (q (q (w 0x135c17b82f101d6 0xcbc1f086e10d3a 0x119e28885170a1e 0xac016858b0b85) (w 0x1c8a235c0090dda 0x7c419b448b814e 0x16dc179823903d2 0x1aac1d5846b0916)) (q (w 0x34c03483ae866f 0xf419b80a10172 0xeac235848b015e 0x1aac1ba81cf08ce) (w 0x138205cc00f0632 0xbc41798699070e 0x1b8417b84d70d3e 0xdd41f081cf0d3a)))) (q (q (q (w 0x2420843378a2e 0x2e421d8336870f 0x119c01486648173 0x2e43af849f010a) (w 0x3c05c83f7061a 0xa243b3806c810b 0x22c075861d034e 0x2d426283bd0066)) (q (w 0x127a036c2c10632 0x1b205ac1cb0052 0x2fc042806d8596 0x14c1964085810a) (w 0x8cc057804d00aa 0xdfc09787170d56 0xe941c885ff0b32 0x84215809080a7))) (q (q (w 0x6b40b5805d08c6 0x131406982a904ca 0x1c403d81fb0d82 0x8d401380af0a0a) (w 0xc6400486ed0496 0x1382010c6ab0a0e 0x82013c6a302f2 0x86286804f061e)) (q (w 0x10bc18581f700f9 0x16f401584af05e6 0x127c122807f006a 0x9c01083f70d0e) (w 0xc64029850d0a1e 0x1b4042800f0bf6 0x1a41d782a68043 0x122c057803d01a6))))) (q (q (q (q (w 0x7741fb846b0d56 0x841d581d30852 0x860078319010a 0x78436c40278a02) (w 0x10f4264405387c2 0x136c14280eb07ae 0x14c17b82fd05e2 0x151429f83e1065e)) (q (w 0x9a425940558a7a 0xee429a81fb0cc6 0x8cc27486430a66 0xbcc26d8227046e) (w 0x151402982f705fa 0x19da029c0550a7a 0x84029405580ce 0x14d41d5859880a7))) (q (q (w 0x840138053058a 0x10840f14053801e 0x11c421a81ad0c76 0x8e2036c4690892) (w 0x1ec03ec5c30b6e 0x1a440ad806d0992 0x14fc19783770712 0x11942ed82270756)) (q (w 0x1a4438b86b080db 0x1b41c885ff046e 0xbd436282f70636 0xb141d582f10c5e) (w 0x18a4274406d8a76 0x1b3c03e8065033e 0x2161d5842905e6 0x83423284b90a65)))) (q (q (q (w 0x14f417b82eb0636 0xb541a34091850a 0x1b404880850c02 0x14d416285fb0a7a) (w 0x14c1d5842907ee 0x86010800f004e 0x9e10982170139 0x192c06180c10955)) (q (w 0x2a405680b100f6 0x8601080b10b8e 0x1d8a029c0b506e9 0x1b60ab81590222) (w 0xbca042c1290399 0x184c12b40918462 0x2d62488484815b 0xbcc146802b0b7d))) (q (q (w 0xfdc045829b015e 0x2fe0c582828173 0x3ae19d833d0799 0x2bc0abc19d0399) (w 0x62e0e8862282d7 0xaca0cfc15d08fd 0x7862f8813301d2 0x7320cfc1d1033d)) (q (w 0x1c441e8420d80ce 0x85e14083288427 0x2ba0cfc26b033d 0x1b6a119c0a905a2) (w 0xba432e83670736 0x37c00a8158848b 0x1cd200ac1790332 0x614204401f803e))))))) (q (q (q (q (q (q (w 0x19441ac41858362 0x3d2140c36d0d76 0x1cbc088867b0afa 0xed435981a90c6e) (w 0x161c0a842838202 0xeac0aa42898252 0xa361d3865a82ab 0x19fa14dc39b05c9)) (q (w 0x50414642a787ca 0x1040aa41418d16 0xa3613385ce82ab 0x77a159c61b015d) (w 0x74c18182c5860a 0x732165c2f30932 0xb9c3384195832a 0x48c305800a85a3))) (q (q (w 0xac16941238252 0xc0c05682f085ab 0x37a056c0c903be 0x4e40e681790496) (w 0x185432b42e586ea 0x6d40d242e78606 0x173410c42eb87e2 0xa0a185c269063a)) (q (w 0xa0e1fa86b300d2 0xca63a383950ded 0xfcc15c817f064d 0xbdc113830a82ff) (w 0xcb61c2828e8617 0xcde1b88111072d 0x16bc347836f05b5 0xcdc20642db8e96)))) (q (q (q (w 0xbec098436786e2 0xdde18186ac85f7 0x1c121bfc3030b51 0x1af407a413b8276) (w 0xe461f683a70be6 0x14121adc35b0819 0x1d141cd82e902c2 0xba633f83e70722)) (q (w 0x1c1cc835309e9 0x1a2c396800d0016 0xf9c174826f0282 0x19fc1538391067e) (w 0xa5c0e387008283 0xcdc1f3800d095a 0x102c202839b0832 0x71e1d480eb079a))) (q (q (w 0xe6c1e387050c31 0x71c1b883a901d6 0xdc431a861884df 0xb6c21242a7838e) (w 0x9bc1d482a70536 0x10240c3872684df 0x71c1b7826f07ce 0xd9a0e3c3a901d6)) (q (w 0x3ac006843f082e 0xf941b3426f8752 0x3ac100800703ea 0x1ba427040078752) (w 0x97c11a826f000e 0xea40e383ef045a 0x5040e383f10b3e 0x7d42d786cc800f))))) (q (q (q (q (w 0x103424c85188403 0x3ac073820106de 0x71c1f7822d07e2 0x1c1f381410752) (w 0x10e02184ee800f 0x11c130801d015d 0x1e1d48043000e 0x1a021c68f071d)) (q (w 0xfbc11680430736 0xea40758141038e 0x10e19f832a800f 0x3cc07680f1037d) (w 0x39c13a85ae81cf 0x108a075c3a90dbe 0xf2409d41418086 0x10a4201841f0736))) (q (q (w 0x12c021835b030e 0x3ac0a084ff0752 0x1c1d486df01ce 0x10e1f886d4800f) (w 0x5ea073c6830815 0x9b418e40eb80ce 0x50616f82168277 0x1b620e3c267063d)) (q (w 0x14b429085b105fa 0x1462100c4d90a5e 0x85e06681898312 0x19d418d83d50d41) (w 0xbdc0dd851f058e 0x47411380b10a42 0x14bc1f683fc845b 0xaf40748595020e)))) (q (q (q (w 0xf7c2f781330be2 0x1d421484c7045a 0x1f41db804b00e2 0x8f401682390a52) (w 0xe2c1bc8464845b 0x12c41e8852b0276 0x2bc01f825504b2 0x16540bd852f00c6)) (q (w 0x17a4077813d026e 0xf7c11681350262 0x89c058852105ee 0xb411c811d0a52) (w 0x1a241ab403f847a 0x1c3c0e5801b007e 0x11a422480f50a5a 0x1d424a85210636))) (q (q (w 0x2c417b83f307da 0xc1c13880d2826b 0x4d40e780a10402 0xfb42928261064a) (w 0x8f411c80b107e6 0x73c100413580ea 0x1c3c2d7849b0612 0x13fc09a820503fe)) (q (w 0xfcc1f685250a32 0x8f411c80b10852 0x91c2cf80ab015e 0x13fa09ac23d0472) (w 0x4d609a85190aea 0x6f41b1801b0b25 0x4ee28c84ff0037 0x4f601682b50119)))))) (q (q (q (q (q (w 0x224041857509c9 0xbfc01f841282f7 0x149400384f90a5e 0xc6a003c2f7048e) (w 0x14bc1818521071a 0x1284003852b0316 0x12042ed84d90b4e 0xdec17b82210142)) (q (w 0xcbc31782f1044e 0x149429383f90926 0x2ac0e780b1084e 0x139403281cd023a) (w 0x14a40bd870f0b26 0x16dc02585750036 0x149409a85f4800f 0x1c178803f884e))) (q (q (w 0x15d400d84e500ca 0x5b2003c04b0b6e 0x19621383cb0cfa 0x34a0b6c4270405) (w 0x7fe187838f04e6 0x9e429082c7063d 0x7fc29786270a56 0x12042ed85a70906)) (q (w 0x14941fc832f06f6 0x994263851f0162 0x5c4032816d0a4e 0x56c2db801b0a52) (w 0x109c13182270476 0x16e02580ab00b6 0x47402d85f70dc5 0xaf421b8049026e)))) (q (q (q (w 0x18940448079003a 0xc02584270b6e 0x197c1a88158803b 0x782024c04b084e) (w 0x98412f8049005a 0x902024c04b084e 0x124292821104a2 0x41a024c01d000e)) (q (w 0x1b8c074843f007e 0x98c016813309ca 0x1c02584270092 0x4d421f4007803a) (w 0x197c11a842709ca 0x109c0248263000e 0x179a003c01d0096 0x1c02584270a4a))) (q (q (w 0x2bc09d85de800f 0x760038009070a 0x2bc066813d0211 0xfe00e84e50156) (w 0x7401f83f308dd 0x140018292803b 0x22428c80030036 0x7600e8007015e)) (q (w 0xc9418883230449 0x1c04c8518807f 0x10427280a90b26 0x60a024c01d008a) (w 0x82c10a852b03d6 0x78c15c815b02ba 0x72c0e681cf00ce 0x146202dc3f3084e))))) (q (q (q (q (w 0x1a0429540658376 0x934297826b083a 0xbdc0fb820b0bca 0x5fc15c85cb0b6a) (w 0x73c0338445088e 0x1940e581cd00b6 0x139401a8427012a 0x29c05880450082)) (q (w 0x7401e84b10a32 0x3341f782870a5a 0x1c28e83f30092 0xe840cf870280b7) (w 0xc9418183010a5e 0x196294842705ee 0x19417985e1064d 0x19c0e6811f028a))) (q (q (w 0x139428e85df0516 0x12428c80450082 0x136400e803d0962 0x54a024c05b000e) (w 0x77c2518329069e 0x5dc03382f10606 0x124095858506c6 0x1142728519084e)) (q (w 0x7604a801d0082 0x149400e80c90b11 0x89c01a86b8803b 0xa8c2e582490df2) (w 0x1844294404983f6 0xaac03983630022 0x117423c805f00ce 0x2bc22880450b46)))) (q (q (q (w 0xa1411380750492 0x131c17882f30aea 0x1464003851d03f6 0xc7417b82f90872) (w 0x12c4134804908ca 0x131c06280cb09b2 0xab415782c30a4e 0x1c28e851b0a46)) (q (w 0x46058801d0a42 0xbd417880350615 0x1a940318067015e 0x1a1202dc58506c6) (w 0x41af81e707c6 0x524114822b06ae 0x73410c81f703f2 0xa140338035054a))) (q (q (w 0x3d42ef805f070a 0xdc02d85290526 0x146c29185190aea 0x172c151842709c6) (w 0x149c1f6852d08b2 0x4418f84650092 0x7429082690162 0xa4a000c0070a3a)) (q (w 0x2bc2ba801b0126 0x4258803d0a32 0x60c482a3000e 0x2ac05480830b45) (w 0x1baa008c0010a3e 0x428f8011008a 0x4301851e8023 0xde17b86b48037)))))))) (q (q (q (q (q (q (q (w 0x172c10c82270c0d 0x12c401b831d08ca 0x2bc01a8317007a 0x14642ba817b09ca) (w 0x147c00880b10036 0x1484003851d0002 0xed40074001803a 0x461fa85ac800f)) (q (w 0x35a00dc0ff03a5 0x3fc07c8729030e 0x1d7c17280ae803b 0x6e00d80ff003a) (w 0xfc40a8821b0e35 0x1ca40e0813f0272 0x760c385c30036 0xc0c1a386c30471))) (q (q (w 0x3240ef85df0596 0x2a402280210ab6 0x15b414185b7015e 0x3a4088857d036a) (w 0x15840348187003a 0x1140ac401d8b86 0x6840bc81c30896 0x170c00d801d031a)) (q (w 0x5e404b844a8037 0x6e00d81c90b86 0x20404380850895 0x6c0c9801d8036) (w 0xb4c11880ac806f 0x156c0a8813f0093 0x1bcc00380410aa2 0xdc1d8808b010e)))) (q (q (q (w 0x6640b9819d0e72 0x5202dc01d0036 0x66402d81590082 0x560e5801b003a) (w 0x5400d81290e2d 0x7636e80e2802b 0xfc401b87490035 0x63c166405b802a)) (q (w 0x3e40e2804f0532 0xdc00d85610332 0x10414f801507e2 0xbc202fc05b0252) (w 0x44c20386130836 0x5cc0e5813f0e52 0x10402f81a302a2 0xfc401b801b0116))) (q (q (w 0x16c0948009002a 0x2427b85de802b 0x274028809a8037 0x1460ee81c8806f) (w 0x7202dc2670b01 0x584256401d87e2 0x5cc167870d00bf 0xfc414e821e80cb)) (q (w 0xa3c148840880cf 0x21c2e04073852a 0xa7405283ea80eb 0x5e4039843080f3) (w 0xfc40c981730116 0x7d42fc82e28113 0x5e4039807b0112 0x7403a808b06de))))) (q (q (q (q (w 0xfc40c981730ba6 0x34c17280aa8113 0x1d4045800300f6 0x174c00e8371095a) (w 0x2561f8819302e6 0xc60ec803100f1 0x17403cc3c30851 0x940b48039005e)) (q (w 0x5cc256800300f6 0x25403c8326804b 0x102414e8031004a 0x741b884ad0112) (w 0x64c1f885d302e6 0x193c178402580ea 0xdd2017c1cb08e6 0x101c309802f0386))) (q (q (w 0x9402780e906e2 0x5e41f885d30116 0x9603a80030326 0x44c0b180770039) (w 0xbc424d8066805f 0x13c00e807306d6 0x174c214827d0502 0x64c0b9817907e2)) (q (w 0x1ec01280030332 0x1bbc169838701ea 0xba00ec0750116 0xa2409f84ad015a) (w 0x2ac11885d3003a 0xdd40e1824b05a6 0xfc4045807b070e 0xc0c9817302f2)))) (q (q (q (w 0x11b200ec02500ea 0x6dc364402585b2 0x1d1a017c3f10ba6 0x9ac12640318256) (w 0x42c24c829680bb 0x127c043837480cf 0x7240bc861f015e 0x37a039c5050a02)) (q (w 0x127c39d807f008e 0x1d634380330232 0x1d4377868d0565 0x8428a40758a02) (w 0x11c30f817905d6 0x1a403d873d015e 0x77418c850d00ea 0x14040eb81db0c32))) (q (q (w 0xb9a039c50500e6 0x7240bc861f093e 0x1bbc34640758a02 0x187c057849f00ef) (w 0x2ba03cc50102f2 0xccc306407780ee 0x1e408c81cd00ee 0x1cc284807503b6)) (q (w 0x1bba039c5010a0a 0x1d627f868d0116 0x841fa80fd0435 0x3428482eb0a2a) (w 0x7343ad81390192 0x187c04f81790302 0x2a42b380af008e 0x13fc286850100ea)))))) (q (q (q (q (q (w 0x11e27f850500e6 0x11c28e80010b89 0x1d616e840a80e7 0x1c8c043825d0949) (w 0x16dc045804b076e 0x11a025c04700e6 0x1de02585330d2e 0x19341e784fd064d)) (q (w 0x16e203cc1ef03d6 0xfc17986cd06fa 0x45418a80c90eb6 0x153414b8021022e) (w 0x65424c81390b8e 0x1dc0d485e307e2 0x5e41d78011041e 0x1524057804509da))) (q (q (w 0x11c02585330ebe 0x1de02385c300e6 0x7400380490a8d 0x74c0e68757027e) (w 0xcc40a883ab0aa2 0x4a40ab875f02b2 0x20427685bd0a66 0x11c0398077010e)) (q (w 0x13b409485870096 0x14cc03b80870102 0x12602380730096 0x9fa025c01d034d) (w 0x732039c1f50bb2 0x244016825703ca 0x1de18182f105e6 0x12e1f8804b0345)))) (q (q (q (w 0x1fe0228087015d 0xa82044c33d0e61 0x7b439240958756 0x2660d78658812f) (w 0x552048c3010121 0x10bc024409f8242 0x2b600280d4814b 0x24a062c3f10309)) (q (w 0xeac00340938012 0x3563a583ba800f 0x12206bc11b0091 0xfb412241078e3a) (w 0x42e1d582128213 0x16e2063c0c70625 0xac41a5407980f2 0xecc0da818d06b2))) (q (q (w 0xdb41f880fd06aa 0x861fd80208227 0xdca084c0ef0211 0x104091411b8362) (w 0x48e2bd80f4823b 0x4ce26481ad0a85 0x4d626d81d10a89 0xa9202fc16500bd)) (q (w 0x88c04e413783f6 0x3440a0849a8277 0x4f618182e081a3 0x14f20a0c1fb0ce5) (w 0x1aa20aac53f065e 0x157c1818377036a 0x177c0c381df0516 0x2bc10382e50392))))) (q (q (q (q (w 0x91c22183af02f2 0x170c293875f0092 0x14f428780a90192 0x586293850f00fe) (w 0x8220b2c0050b41 0x124123835d003e 0x11406f401f87ea 0xd8c1038331037a)) (q (w 0x154402284e881bf 0x33430241698156 0x5c606683c482db 0x1bf20b4c5c702d1) (w 0x3c2ae417b889e 0x6b416480d6801f 0x4041fa821a82ff 0x3fc08080208303))) (q (q (w 0x60e048872081ff 0xb4202ec17b00b9 0x1a920bdc39f03d2 0x6160e5800500fe) (w 0x61427581790a59 0xec4216811c831b 0x4fc03b81de831f 0x6642ae81510dca)) (q (w 0x1042e180070756 0x10b40e58575023a 0x158c0c6818f030a 0xf40574007839a) (w 0x90c064800e823b 0x1a4c384400f8eb6 0x394119803f00f2 0xa5c08b8115001e)))) (q (q (q (w 0x5242f181870152 0x1c107814d028a 0x20403480110c6e 0x14b40bc8119075e) (w 0x91c022804109d6 0x177a007c5630092 0xb541494011841a 0x2241e880e680f3)) (q (w 0x66c0c881750296 0x1a0c07140898202 0xdc08080890952 0x434011805700b2) (w 0x18404d809d000a 0x102a011c0630322 0x6440cd8429069a 0x27408680230cda))) (q (q (w 0x6440ba806300c2 0x4ea011c1790336 0x102c0be802300c2 0x8e0db83f10086) (w 0x72425a81b30465 0x13c4040817900a2 0x16aa01bc0450082 0x10e214814d041a)) (q (w 0x10a028c45309c9 0x404180af0c06 0x10e30180510ebe 0x123c028c43503c5) (w 0x10c3a9857480af 0x58c0af800a8087 0x180c2e180da80b3 0x146402184fe8107))))))) (q (q (q (q (q (q (w 0x460a680108113 0x177c1498291065a 0x42bd85750852 0x91c28c808909fe) (w 0x34426340898092 0x148405b84b10166 0x26e29284d90176 0x16ec01c803b09c9)) (q (w 0x19a201cc5a50162 0x12c406185210112 0xc1429040b38072 0xe4258809b0186) (w 0x2f425840398166 0x131c04d8525018e 0x1482044c0890072 0xe426380890182))) (q (q (w 0xa340fe85b28073 0x22602380c104ce 0xadc0bd83030c1d 0x7dc04485090d7e) (w 0x45c28a83210592 0x141c28681b501fa 0x13fc34a851307ea 0x186204dc069098a)) (q (w 0xd1204dc09b0932 0x30404481c703ee 0x2260d682c9008e 0x22428482b700ed) (w 0x13c07e804b0a2a 0x1cf403d868d098a 0xfd434a85130136 0x26e27f850d0a0e)))) (q (q (q (w 0x1c6400040b38882 0x12204dc09b0166 0x3ac2ef40b3848e 0x1c640e4807902ee) (w 0x2cc1da81530256 0x5140e540b78082 0x48c10440b7816e 0x2ee1da80450166)) (q (w 0x18c05480a105e1 0x73435381df01d6 0x26c05d83f5085a 0x41044063816e) (w 0x18c09580f50e32 0x18e02280b3076a 0x72a05bc1010001 0x9dc36b840f0292))) (q (q (w 0x18c07d8149016e 0x10a2031c0b3076a 0x2ce38c83b50002 0x131437280890a11) (w 0x1ec23b85130a2a 0xfd407e83690226 0x1e4353872f015e 0xbec00d81cb039a)) (q (w 0x91c283850d01ea 0x6e04d80b3008e 0x6e410d801901c1 0x186407e867b022e) (w 0x1a3439e80af0932 0x13fc1d6850d07ea 0x66059801b070e 0x1fc35682c503a5))))) (q (q (q (q (w 0x8401785628037 0x14ec3af855700fe 0xbe19c833b0b2e 0x7cc0f8837f0035) (w 0xc43af8049048e 0xbc29d833d0672 0x3cc07681bf0c32 0xbe2d7801b81e2)) (q (w 0x2a006c01b0019 0x6c1e0400b8036 0x11e00d873c8063 0x1b2044c01b052d) (w 0x6c24d406d8036 0x2ce00d87328137 0xfa027c01b009d 0x6c032403f8036))) (q (q (w 0x19e00d806680cb 0x17a03ac01b00e9 0x6c039405f8036 0x6e00d805880e7) (w 0x150202cc035015d 0xc341174015802a 0x2ba05bc12f046e 0x54289403b8076)) (q (w 0x14040b48518802b 0x14dc06784b28177 0x150c3ac8154817b 0x59c07b80ff0692) (w 0xc7c13484b3007a 0x117c22c847b08ca 0xeac29e85190092 0x47428040c18a02)))) (q (q (q (w 0x12cc02c80a48187 0x30415480710186 0x14f40fd80b10a6e 0x4d406c40598092) (w 0x1b4c09a40c18a8a 0x11240f183ff039e 0x30e22b8451086a 0x31e0ac802d0dd9)) (q (w 0x55423d834901ee 0x1c8c154812d08be 0x146405780710102 0x14f40fd82a30bf6) (w 0x34628083ab0092 0x118412784fb0549 0x25c23e809b08aa 0x7ec07b81470692))) (q (q (w 0xd428083ab0092 0x9ec03e82ee81b3 0x17c04b810b0136 0x69c0d484330362) (w 0xfc4186815501b2 0x14041d5853d0a32 0x7a413d823e80bf 0xc0c060407d8472)) (q (w 0x1f4179409785ee 0x1041d58049048e 0x56c061407d8a02 0x1b341138073049e) (w 0x25c03e839305e6 0x13a402f85430266 0xd402280a70082 0x16406480cd01a2)))))) (q (q (q (q (w 0x17ec05885010756 0x166024853d03f6 0xd8420084870ea1 0x17e02485430266) (w 0x15dc1a1857b02a9 0x140402487510906 0xa1417640738a7a 0x9241528135044e)) (q (w 0x10d42e5845903c6 0x1f6024848f0906 0x89c0f1863f0491 0xc0c21282f3039e) (w 0x189c1c485450092 0x14f40fd807d077e 0x54024826b02ba 0x14641f8857b0a7e))) (q (q (w 0x1c7c0c1407d8a02 0x9432a86ad029e 0x12412383030236 0x1b7c28083f10af6) (w 0xd7c03a40258a32 0xe2c389844d0306 0x14f401285450e86 0x2ec06784b304d6)) (q (w 0x55429f80150092 0x140428c83f10af6 0x12cc02f807d0356 0x2c406480cf019a) (w 0x12429e81fb0546 0x146405d8059002a 0xa340fe8106804b 0x54012853700eb)))) (q (q (w 0x146402481fb00b2 0x9629e80bb0162 0xafc0ba8083034d 0xfdc04581190066) (w 0x140428c8049048e 0x20e0b8869a80fb 0x5bc1ef83d90691 0x69c0d2840901ee)) (q (w 0xbfc1ce409787e2 0x152c1328541064e 0xd2423e84550df2 0x140407b814f028e) (w 0x26e01a804903f6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16577380527),(3,1116995523670524024),(5,98967590600843),(6,98967590600851),(7,1116995523670302840),(8,591806068539760054924288843914),(9,126455515504777),(10,16107626608),(12,127007955837100),(13,810745251450986635),(14,1121499123834839191),(15,71939609680763665587298470),(16,1035928528602734689),(17,5132066189152294008878099034480790),(18,1035930180151607383),(19,7416487435122425118868),(23,16980353224),(24,8892402627797768110256),(25,1761465),(27,626465366624216388448235413600),(28,1490977),(29,10067517575),(31,76473118393306922014220424),(33,14429937839),(35,8523238036351483216022),(36,78),(37,1121499123901980838),(39,1139513522344231051),(40,1950091627758747680),(41,846779546564911238),(42,1108001519159402643),(43,1661861251607035936),(44,8892366573707685724247),(45,299615645461932311582263738393),(46,34155991682703462462791694),(47,74960263689511701465202705),(49,8523359635190152790159),(50,72844680538322124993282214),(51,842274846687977639),(52,1515673),(53,8154023897059402678328),(54,71937986182618902122774670),(55,12215009423),(57,74357424246305260715950097),(58,279805582297415733729370357792),(59,76473708756678423768162443),(60,1053959974374490255),(62,15436800186),(63,12282355847),(65,1117010367815622745),(66,102816284008587),(68,98967590625448),(70,963870386017198219),(71,8670811988390866665606),(72,15101173899),(73,128656686112915),(74,1085468127255666827),(75,616559428347604627202406891590),(76,1107986125795041427),(77,338958626372097200744025056535189211766801),(79,132502896615563),(81,121508719665298),(82,3579064705551916212238),(86,74357424250847347948568723),(89,842273747042107549),(90,4612231004565338030130),(91,9298267027865731555467),(92,8486493184035741163654),(93,1523872),(94,102265386696720),(95,623997044508981732303743582352),(98,1121515066753458342),(99,71938982261755187637108875),(106,9298280544712330551512),(107,36574175471422336863240214),(110,94018043199622),(111,1058448729051619494),(113,1121523865061097655),(122,1917155),(130,1035923583082487942),(131,34155954870290006558375958),(132,9187564043223495475373),(140,14429905074),(142,11745280145),(150,129207784300683),(152,1053937981860438154),(153,136351925338169),(155,12618036865563303231567),(158,139103321858221),(160,108203325476540737525571663),(170,128658297012323),(171,1112491924580024471),(176,126458937917542),(178,9076635854412849528967),(181,1112491924580024462),(182,15100993689),(191,4464621029226291863574),(192,8523238035801190350995),(196,1491104),(197,14020088508102268911645),(202,1112491924714348714),(207,37783101309053563033591825),(234,15100780694),(267,15100985497),(269,9076640358011872919699),(270,72846562074686396581355654),(289,623994626140594960057253593254),(297,123708749971630),(301,968374534997680271),(326,34155733468823776454246414),(329,1053959974374490250),(349,10268860431),(361,14362951819),(362,14362468491),(381,1053959972227219627),(390,16510755051),(408,129204361674891),(410,10268844167),(434,129205167079563),(449,129758144315562),(451,15772336267),(465,100615448510550),(471,842274297670394003),(482,1117010367815549017),(489,1040432681274704047),(493,135801364217945),(500,136355885252788),(522,37782916796574629366071325),(537,9076748446053338235030),(545,1035908187906162790),(548,3449209),(556,3383639),(560,3514711),(570,3023207),(571,1135011021960085660),(580,1117010367009792089),(581,8781474434035628564618),(588,12550873269),(591,14429905038),(593,1135011021960126620),(606,963872585040011353),(608,1040432681274458250),(624,95667310641286),(628,102264380407942),(629,1116972981198831736),(693,100615448510488),(698,102816552444043),(699,3383655),(701,16510705839),(712,1108003719860527254),(718,963850593868234838),(728,1117015867252981849),(732,1139547061006074068),(736,842273747645841542),(737,11745280139),(739,12282232979),(740,16980386002),(741,3383631),(744,138550143320125),(746,9076640358562769584275),(750,680011),(751,128656954998922),(753,103366643867795),(757,3416435),(765,1884387),(766,1071985919098216587),(767,1139543212648317098),(772,1139543212648366256),(779,135801967935574),(780,98967724851368),(784,131953073455153),(793,102266662387880),(794,16510754991),(798,13872514559909296537625),(811,139104597319868),(828,16712032487),(838,100616992120970),(841,130305953980587),(863,15101239470),(869,135252212596889),(870,14765695123),(882,15100780686),(889,1107986675685179530),(890,842273747042099342),(893,14429905056),(895,1085496717980573866),(900,16980385994),(901,842269349062525062),(903,846779546028138630),(908,15503646895),(917,9150697567327320547417),(923,1107986675684991111),(925,968376736571383955),(929,623997044287575754777094971572),(934,9076640358562769789066),(935,16644513965),(936,1657386792259280913),(938,9076635854963142418601),(941,1135009922515615900),(942,1135037410910306460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1871702,get4 s1871702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1871702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x18cc04d84330bbd 0x15ec0aa80970362 0x12429e81fb048e 0x47425985c30582) (w 0x9404183f1015e 0x140405d807d0a6a 0x8743a140978a32 0x2740a781470046)) (q (w 0x6dc04c8061034e 0x25c29b84bd0d96 0x47405785c309d2 0xfc4160850102ca) (w 0x1f429a80250106 0x1502011c5190176 0xd7c24187510c6a 0x65c1a480e30aee))) (q (q (w 0x14d40fd850101ee 0x12cc28c83f10092 0xc9a030c0bb019e 0xd7c04880d5017e) (w 0x540a88073027a 0x314319809f0242 0x55406784b300c2 0x13a425e812d0a6e)) (q (w 0x204043807b014e 0x17ec28082470046 0xb04024853d03f6 0x14d4012808307e2) (w 0x1c6428c80bb00fa 0x1462011c5010a32 0x1d52012c5010e32 0x146401183f1036a)))) (q (q (q (w 0x35c00a40618a02 0x2540998535078a 0x1bcc038807b0116 0x146401180f9034e) (w 0x31a039c5430a02 0x8c07c80090082 0x17203ec5010a32 0x47401a84b302ba)) (q (w 0xd8403e848b015e 0x20c0fd8059002a 0x109c1fb80bb0a6a 0x140428c804900e6) (w 0x2f2039c5430a7a 0x16400a805b00be 0x14f402480bb0162 0xf1426481ab0a86))) (q (q (w 0x14d401185190366 0x9403080730066 0xe2c24484148047 0x135c284801d0162) (w 0x144405780ab0a2e 0x73c3ad83d304a6 0x7ac0f783870056 0x3bc0ed81d9027e)) (q (w 0x6414782d300a6 0x8c02a84c10006 0x6b431e402587ea 0x129c26285150892) (w 0x2bc0c5807b003a 0xb5428882f709ae 0x145c1c382f10166 0x5e42608125009e))))) (q (q (q (q (w 0x8c00c80e9004a 0x4940e6401d8a0e 0xfd400e81a50d1a 0x7638c80230032) (w 0x6416a81250de9 0xe1c07a40258046 0x541d38025003e 0x1754260401d803a)) (q (w 0xfd4011801d0d1a 0x2d428a401d8e32 0x14440cf80150212 0x135c14282f70706) (w 0x12bc0e7813f0286 0x14c05982f505e6 0x127c28b802b04b6 0x3a40928103009e))) (q (q (w 0x11c0d3816f0982 0x22c08c80430e76 0x8c02483f5003a 0x16440138224803b) (w 0xc0c01780d305ae 0x43c05180a108ee 0x41405c805301d2 0x127c00b825b09c2)) (q (w 0x10c39d81a70026 0xfdc04586fb0232 0x740118049048e 0x7e16a80ae8027) (w 0xbec0e640258026 0x3a4012819906ca 0x4c0118003020a 0x1cdc0574003803a)))) (q (q (q (w 0xe001868d09c2 0x1422012c12f0bfd 0xf7414285c90042 0x145c0128511065e) (w 0x11642f584970c7a 0xb2400a82a908b6 0x5bc262817f035a 0x1454038808700f6)) (q (w 0x12c0d386f30346 0x7ec01185fb0006 0x7428780130a0e 0x49417d40038092) (w 0x7e00f802302ae 0x7c09785fd02d5 0x742fd80130046 0x1d7200fc003084e))) (q (q (w 0x8c0e583810b92 0x17440354025884e 0x70c32b82f10a2e 0x7541f4828f004a) (w 0x68428481730d7e 0x2c401a8017014a 0xec05480af095e 0x4c28381fb0046)) (q (w 0x742fd80490a1e 0xf6c00f84e10d1a 0xfc428a84c5035a 0x29428440178006) (w 0x5b401a80b10e56 0xcd425780af0152 0x4c28381fb002e 0xfc4024801d0a1e)))))) (q (q (q (q (q (w 0x7c270868d0006 0x91c03c80ae8007 0x1a3400180178092 0x1422001c013003e) (w 0x14540268021019e 0x2b41f885c7015e 0xc00280090102 0x740118049048e)) (q (w 0x4c04780168007 0x11401183af0b86 0xa002c0af0006 0x214004c0230e9a) (w 0x140cc80030046 0x1d4423a8140803f 0xd840bf84ab099e 0x1dc25140258092))) (q (q (w 0x8c01285590192 0x6b402b8750804b 0x154c26584b706c2 0x2c438781cf004a) (w 0x840ad801b002a 0x54403280070156 0x2409480410662 0x7c02581a302e6)) (q (w 0x4c00e80230092 0x1ec04380710006 0x1c2c0ab4007800a 0x21c0118003075e) (w 0x732001c005000e 0x2bc04081930e16 0xcc283807f0046 0x1a4c2dc40058006)))) (q (q (q (w 0x1d6c01f87090d9a 0x45c08a854f03aa 0x185c2e381c10042 0x86c1f88499032a) (w 0x17041d1859d00d2 0x1040248247041e 0x141c03f8341000a 0x1e00180330046)) (q (w 0x1402085c10399 0xcc283807f0046 0x1c2a940098006 0xe8c00481810292) (w 0x1fc00280410b3a 0xc01980230a0e 0x5741b0805c800b 0xc401b40078092))) (q (q (w 0x2600180230486 0xb2423e8461026d 0x1c25d84ab0282 0xa141458009002a) (w 0x12412381fb0bbe 0xf401a800500d2 0x18c1f8800f0042 0x3408b807f0066)) (q (w 0x8c040821b0932 0x5842ac40098006 0xfc400780210012 0x18c06e80810436) (w 0xc019814d028a 0x4ac094811f00fe 0x126401140098046 0x5fc275400d8006))))) (q (q (q (q (w 0x2042b58443036a 0xeac057801500e2 0x64006806d0112 0x1fc08f81290012) (w 0x1400180330046 0x1d6c01f82f28013 0x83c01085090dca 0x2ac0198049048e)) (q (w 0x2bc0c980870932 0x145400c80030046 0x2c0da8117022a 0x12643468125005a) (w 0xc0198023015e 0x33c257400b8012 0x12414680070a12 0x177409b40078162))) (q (q (w 0x125c2e58459049e 0x5430485170c7a 0x45c28a80a9000e 0x49c30c81b50222) (w 0xc03484c50356 0x1428781fb0046 0x178c03c400d8092 0xcc12381310272)) (q (w 0x2400580290006 0x1452007c0490046 0x3430c82c9036a 0x14011800f024e) (w 0xd40018069098a 0x2400580290d1a 0x86c0938078801b 0x12412383f50032)))) (q (q (q (w 0xa434680030066 0x2601180090016 0x8c00484990019 0xc3400a40098006) (w 0x2bc0548035000e 0x18640da85150592 0x7ec03484c5032a 0x126402480050a1e)) (q (w 0x8c00481cd0326 0x188402840078006 0x1704127803b08ae 0x2dc11380350162) (w 0x76c1c180af0152 0x73c00381430dfe 0x6ac0e681cb0326 0x242fd8003032a))) (q (q (w 0x1428781fb0046 0x91c03c40058092 0x2bc00180330092 0x8c00481950436) (w 0x8a002c0050006 0x19e403c4007839a 0x1400c874f015e 0x91c00381790326)) (q (w 0xc00480330092 0x37c00b40058046 0xcc0e681790326 0x1401180090006) (w 0x72409c8066800b 0xc0028191000e 0xb1c08340038046 0x33c08e852100e2))))))) (q (q (q (w 0x10c28f81890072 0xed429386350a56 0x13fc00080230852 0x62406584c70006) (w 0xaec02e40058006 0x102c1af85750526 0x7ec12382c10b62 0x147c21483b50a4e)) (q (w 0x12c40ae80490086 0x8c31a852b000a 0x1a427f80010af6 0x148403a8003042e) (w 0x18d42958039042e 0x10a41da852703f6 0x13fc021851f0002 0x1602480030046))) (q (w 0x170c057801100dd 0x10a42bd8049048e 0xc27f80010046 0x24c0468292800f) (w 0x91c2bd8005000e 0x13fc02180010092 0x30046 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h57 h59 h61 h77 h79 h95 h96 h97 h109 h111 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1779,(R (R Z3096 u59 59) u64 64),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z550 79),Z2055,Z3808,(R u79 Z550 79)⟩,⟨Z961,(R u109 Z2357 109),(R (R Z4018 u23 23) u29 29),Z961⟩,⟨(R u82 Z1319 82),(R Z2748 u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z141,(R u98 Z1840 98),(R (R Z3225 u125 125) u128 128),Z141⟩,⟨Z713,(R u98 Z2163 98),Z3873,Z713⟩,⟨Z1052,(R Z2461 u64 64),(R Z4041 u27 27),Z1052⟩,⟨(R Z1388 u95 95),Z2804,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1942 98),Z3553,(R u79 Z340 79)⟩,⟨(R u32 Z796 32),Z2223,Z3917,(R u32 Z796 32)⟩,⟨(R u82 Z1115 82),Z2594,(R Z4061 u29 29),(R u82 Z1115 82)⟩,⟨(R Z1446 u96 96),(R (R Z2884 u55 55) u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z440 65),(R Z2009 u111 111),Z3722,(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2270,(R Z3982 u23 23),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1212,Z2652,Z4146,Z1212⟩,⟨(R u32 (R u31 Z1607 31) 32),(R u57 Z2966 57),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1794 u97 97),(R Z3120 u128 128),(R u65 Z28 65)⟩,⟨(R u79 Z556 79),(R u109 Z2091 109),Z3829,(R u79 Z556 79)⟩,⟨(R u82 Z997 82),(R u109 Z2362 109),(R Z4025 u23 23),(R u82 Z997 82)⟩,⟨(R u82 Z1328 82),Z2753,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1855,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u65 Z232 65)⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111),(R (R Z2195 u47 47) u59 59),Z3881,(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111)⟩,⟨Z1063,(R (R Z2484 u111 111) u128 128),(R Z4045 u27 27),Z1063⟩,⟨(R Z1393 u95 95),(R u127 Z2840 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨Z345,(R (R Z1979 u47 47) u55 55),Z3619,Z345⟩,⟨(R u79 Z807 79),Z2233,(R Z3924 u29 29),(R u79 Z807 79)⟩,⟨Z1167,(R (R Z2620 u55 55) u59 59),Z4107,Z1167⟩,⟨(R (R (R Z1496 u77 77) u95 95) u125 125),Z2901,(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R (R Z1496 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R Z455 u77 77),Z2020,Z3760,(R Z455 u77 77)⟩,⟨(R u82 Z906 82),Z2275,(R Z3986 u29 29),(R u82 Z906 82)⟩,⟨Z1224,Z2680,Z4156,Z1224⟩,⟨(R u98 Z1735 98),(R Z3015 u121 121),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1826 98),(R (R Z3199 u61 61) u64 64),(R u1 Z102 1)⟩,⟨Z590,(R u98 Z2145 98),Z3833,Z590⟩,⟨(R u82 Z1007 82),Z2367,(R Z4029 u23 23),(R u82 Z1007 82)⟩,⟨Z1369,Z2781,Z1369,Z1369⟩⟩,⟨⟨Z281,(R u109 Z1887 109),Z3333,Z281⟩,⟨Z777,Z2205,(R Z3901 u27 27),Z777⟩,⟨Z1072,Z2511,(R Z4051 u29 29),Z1072⟩,⟨Z1424,(R u127 Z2847 127),Z1424,Z1424⟩⟩,⟨⟨Z384,Z1985,Z3683,Z384⟩,⟨Z821,Z2254,Z3936,Z821⟩,⟨(R Z1176 u95 95),Z2640,Z4117,(R Z1176 u95 95)⟩,⟨(R u32 Z1516 32),(R Z2909 u128 128),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z512,Z2041,Z3764,Z512⟩,⟨(R u82 Z912 82),(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z4000,(R u82 Z912 82)⟩,⟨(R (R Z1256 u27 27) u29 29),Z2691,Z4167,(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 Z1740 98),(R u127 Z3051 127),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1836 98),Z3221,(R u65 Z127 65)⟩,⟨Z610,(R u98 Z2157 98),Z3860,Z610⟩,⟨(R u82 Z1012 82),Z2435,(R (R Z4034 u27 27) u29 29),(R u82 Z1012 82)⟩,⟨Z1381,Z2793,Z1381,Z1381⟩⟩,⟨⟨(R u79 Z328 79),(R Z1901 u97 97),Z3430,(R u79 Z328 79)⟩,⟨Z792,(R Z2218 u111 111),Z3911,Z792⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2577 82) 98),(R Z4057 u29 29),(R u82 Z1107 82)⟩,⟨Z1440,Z2855,Z1440,Z1440⟩⟩,⟨⟨Z397,Z2000,Z3716,Z397⟩,⟨(R u18 (R u1 Z840 1) 18),Z2261,(R Z3944 u27 27),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1181 u95 95),Z2644,Z4135,(R Z1181 u95 95)⟩,⟨Z1534,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1534,Z1534⟩⟩,⟨⟨(R u79 Z543 79),Z2045,Z3787,(R u79 Z543 79)⟩,⟨Z948,Z2342,Z4010,Z948⟩,⟨Z1273,(R (R Z2724 u55 55) u61 61),Z1273,Z1273⟩,⟨Z1751,(R Z3068 u121 121),Z1751,Z1751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1789,Z3101,(R u65 Z24 65)⟩,⟨(R u79 Z551 79),Z2060,Z3826,(R u79 Z551 79)⟩,⟨Z963,(R u109 Z2358 109),(R Z4020 u23 23),Z963⟩,⟨(R u82 Z1322 82),(R Z2750 u125 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1841 98),(R (R Z3226 u125 125) u128 128),(R Z190 u66 66)⟩,⟨Z716,Z2170,Z3874,Z716⟩,⟨Z1053,Z2474,(R Z4042 u27 27),Z1053⟩,⟨(R Z1389 u95 95),Z2805,(R Z1389 u95 95),(R Z1389 u95 95)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1943 98),Z3613,(R u79 Z341 79)⟩,⟨(R u32 Z797 32),Z2228,Z3921,(R u32 Z797 32)⟩,⟨(R u82 Z1120 82),(R (R Z2615 u55 55) u59 59),(R Z4063 u29 29),(R u82 Z1120 82)⟩,⟨Z1478,Z2891,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z446 65),(R Z2010 u111 111),Z3724,(R u65 Z446 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2271,(R Z3983 u27 27),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1214,Z2664,Z4150,Z1214⟩,⟨(R (R u32 Z1632 32) u64 64),(R u57 Z2968 57),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1795 u97 97),(R Z3122 u128 128),(R u65 Z29 65)⟩,⟨(R u79 Z557 79),(R u109 Z2097 109),Z3830,(R u79 Z557 79)⟩,⟨(R u82 Z998 82),(R u109 Z2363 109),(R Z4026 u23 23),(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),Z2755,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1868,Z3327,(R u65 Z233 65)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111),(R (R Z2196 u47 47) u59 59),Z3895,(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111)⟩,⟨Z1064,(R (R Z2485 u111 111) u128 128),(R Z4046 u27 27),Z1064⟩,⟨Z1394,(R u127 Z2841 127),Z1394,Z1394⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1982 u47 47) u55 55),Z3620,(R u79 Z346 79)⟩,⟨(R u79 Z808 79),Z2242,Z3929,(R u79 Z808 79)⟩,⟨Z1168,Z2626,Z4110,Z1168⟩,⟨(R (R (R Z1497 u77 77) u95 95) u125 125),Z2904,(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R (R Z1497 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R Z509 u66 66),Z2021,Z3761,(R Z509 u66 66)⟩,⟨(R u82 Z907 82),(R u109 Z2307 109),Z3991,(R u82 Z907 82)⟩,⟨Z1227,Z2681,Z4157,Z1227⟩,⟨(R u98 Z1736 98),(R Z3016 u121 121),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1827 98),(R (R Z3200 u61 61) u64 64),(R u65 Z117 65)⟩,⟨Z597,(R u98 Z2148 98),Z3835,Z597⟩,⟨(R u82 Z1009 82),Z2368,(R Z4030 u23 23),(R u82 Z1009 82)⟩,⟨Z1370,Z2782,Z1370,Z1370⟩⟩,⟨⟨(R Z296 u66 66),(R u109 Z1892 109),Z3335,(R Z296 u66 66)⟩,⟨(R u32 Z789 32),Z2206,(R Z3902 u29 29),(R u32 Z789 32)⟩,⟨Z1074,(R (R Z2538 u97 97) u121 121),(R Z4053 u29 29),Z1074⟩,⟨Z1428,(R u127 Z2849 127),Z1428,Z1428⟩⟩,⟨⟨Z387,Z1987,Z3684,Z387⟩,⟨(R Z829 u96 96),Z2255,Z3938,(R Z829 u96 96)⟩,⟨(R Z1177 u95 95),Z2641,Z4118,(R Z1177 u95 95)⟩,⟨Z1519,(R Z2910 u128 128),Z1519,Z1519⟩⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z2042,Z3774,(R (R Z533 u15 15) u27 27)⟩,⟨(R u82 Z914 82),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z4003,(R u82 Z914 82)⟩,⟨Z1262,Z2696,Z1262,Z1262⟩,⟨(R u98 Z1742 98),(R u127 Z3061 127),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1837 98),Z3222,(R u65 Z128 65)⟩,⟨Z614,(R u98 Z2158 98),Z3861,Z614⟩,⟨Z1021,(R (R Z2458 u47 47) u64 64),(R Z4036 u27 27),Z1021⟩,⟨Z1382,Z2794,Z1382,Z1382⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1932 98),Z3439,(R u79 Z331 79)⟩,⟨(R u32 Z793 32),(R Z2219 u111 111),Z3913,(R u32 Z793 32)⟩,⟨(R u82 Z1108 82),(R u98 (R u82 Z2583 82) 98),(R Z4058 u29 29),(R u82 Z1108 82)⟩,⟨(R Z1441 u96 96),(R (R Z2880 u55 55) u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z399,Z2003,Z3718,Z399⟩,⟨(R u82 (R u65 Z859 65) 82),Z2262,(R Z3945 u29 29),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2645,Z4137,Z1182⟩,⟨Z1535,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1535,Z1535⟩⟩,⟨⟨(R u79 Z544 79),Z2051,Z3789,(R u79 Z544 79)⟩,⟨Z950,Z2344,Z4014,Z950⟩,⟨(R Z1285 u121 121),(R (R Z2726 u55 55) u61 61),(R Z1285 u121 121),(R Z1285 u121 121)⟩,⟨Z1763,Z3071,Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1791,(R Z3118 u128 128),(R u65 Z25 65)⟩,⟨Z554,Z2064,Z3827,Z554⟩,⟨Z966,(R u109 Z2359 109),(R Z4022 u23 23),Z966⟩,⟨(R u82 Z1323 82),(R Z2751 u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1850,(R (R Z3227 u125 125) u128 128),(R Z191 u66 66)⟩,⟨(R Z722 u77 77),(R (R Z2191 u47 47) u59 59),Z3875,(R Z722 u77 77)⟩,⟨Z1057,Z2476,(R Z4043 u27 27),Z1057⟩,⟨(R Z1390 u95 95),(R u127 Z2834 127),(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1948 98),Z3614,(R u79 Z343 79)⟩,⟨(R u79 Z804 79),Z2229,(R Z3922 u23 23),(R u79 Z804 79)⟩,⟨Z1158,(R (R Z2616 u55 55) u59 59),(R Z4064 u29 29),Z1158⟩,⟨(R (R Z1494 u77 77) u95 95),Z2897,(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩⟩,⟨⟨(R u65 Z447 65),Z2011,Z3758,(R u65 Z447 65)⟩,⟨(R u82 Z901 82),Z2272,(R Z3984 u27 27),(R u82 Z901 82)⟩,⟨Z1215,Z2665,Z4153,Z1215⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3003,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1796 u97 97),(R Z3123 u128 128),(R u65 Z31 65)⟩,⟨Z562,(R u109 Z2103 109),Z3831,Z562⟩,⟨(R u82 Z999 82),(R u109 Z2364 109),(R Z4027 u23 23),(R u82 Z999 82)⟩,⟨(R u82 Z1331 82),Z2767,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u109 Z1880 109),Z3328,(R u65 Z239 65)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2199,Z3899,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1065,(R (R Z2486 u111 111) u128 128),(R Z4048 u27 27),Z1065⟩,⟨(R u32 Z1413 32),(R u127 Z2843 127),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨Z349,(R (R Z1983 u47 47) u55 55),Z3641,Z349⟩,⟨(R u79 Z810 79),Z2250,Z3931,(R u79 Z810 79)⟩,⟨Z1171,Z2627,Z4112,Z1171⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z2906 u128 128),(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R (R Z1499 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R Z510 u66 66),Z2031,Z3762,(R Z510 u66 66)⟩,⟨(R u82 Z909 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3994,(R u82 Z909 82)⟩,⟨(R Z1234 u96 96),Z2682,Z4163,(R Z1234 u96 96)⟩,⟨(R u98 Z1737 98),(R u127 Z3049 127),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1828 98),(R (R Z3201 u61 61) u64 64),(R u65 Z125 65)⟩,⟨Z598,(R u98 Z2151 98),Z3840,Z598⟩,⟨(R u82 Z1010 82),Z2369,(R Z4032 u23 23),(R u82 Z1010 82)⟩,⟨Z1371,Z2783,Z1371,Z1371⟩⟩,⟨⟨Z300,(R u109 Z1893 109),Z3339,Z300⟩,⟨Z790,Z2212,Z3906,Z790⟩,⟨Z1075,(R (R Z2539 u97 97) u121 121),(R Z4054 u29 29),Z1075⟩,⟨Z1429,(R u127 Z2850 127),Z1429,Z1429⟩⟩,⟨⟨Z388,Z1988,Z3686,Z388⟩,⟨Z830,Z2257,Z3942,Z830⟩,⟨(R Z1179 u95 95),Z2642,Z4122,(R Z1179 u95 95)⟩,⟨Z1520,(R u57 Z2920 57),Z1520,Z1520⟩⟩,⟨⟨(R u79 Z539 79),Z2043,Z3784,(R u79 Z539 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z4004,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1264,Z2697,Z1264,Z1264⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 Z3062 127),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1838 98),Z3223,(R u65 Z129 65)⟩,⟨Z615,(R u98 Z2160 98),Z3863,Z615⟩,⟨Z1023,(R (R Z2459 u47 47) u64 64),(R Z4038 u27 27),Z1023⟩,⟨Z1383,Z2795,Z1383,Z1383⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1936 98),Z3488,(R u79 Z334 79)⟩,⟨(R u32 Z794 32),(R Z2221 u111 111),Z3914,(R u32 Z794 32)⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2586 82) 98),(R Z4059 u29 29),(R u82 Z1109 82)⟩,⟨(R Z1443 u96 96),(R (R Z2881 u55 55) u64 64),(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩,⟨⟨Z402,(R Z2005 u111 111),Z3719,Z402⟩,⟨(R u82 (R u65 Z862 65) 82),Z2266,Z3959,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1202 32),Z2646,Z4139,(R u32 Z1202 32)⟩,⟨Z1536,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1536,Z1536⟩⟩,⟨⟨(R u79 Z545 79),Z2052,Z3791,(R u79 Z545 79)⟩,⟨Z952,Z2345,Z4016,Z952⟩,⟨(R Z1286 u121 121),Z2736,(R Z1286 u121 121),(R Z1286 u121 121)⟩,⟨Z1764,(R (R Z3092 u59 59) u64 64),Z1764,Z1764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1792,(R Z3119 u128 128),(R u65 Z26 65)⟩,⟨(R u79 Z555 79),(R u57 Z2074 57),Z3828,(R u79 Z555 79)⟩,⟨Z967,(R u109 Z2361 109),(R Z4023 u23 23),Z967⟩,⟨(R u82 Z1325 82),(R Z2752 u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1852,(R u127 Z3257 127),(R u65 Z227 65)⟩,⟨(R u79 Z755 79),(R (R Z2193 u47 47) u59 59),Z3876,(R u79 Z755 79)⟩,⟨Z1058,(R (R Z2482 u111 111) u128 128),(R Z4044 u27 27),Z1058⟩,⟨(R Z1392 u95 95),(R u127 Z2837 127),(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨(R u79 Z344 79),Z1958,Z3615,(R u79 Z344 79)⟩,⟨(R u79 Z805 79),Z2230,(R Z3923 u27 27),(R u79 Z805 79)⟩,⟨Z1161,(R (R Z2619 u55 55) u59 59),Z4105,Z1161⟩,⟨(R (R Z1495 u95 95) u125 125),Z2898,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z452 65),Z2019,Z3759,(R u65 Z452 65)⟩,⟨(R u82 Z903 82),Z2273,(R Z3985 u29 29),(R u82 Z903 82)⟩,⟨Z1218,Z2678,Z4154,Z1218⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3004,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1798 u97 97),(R (R Z3198 u61 61) u64 64),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z565,(R (R Z2114 u97 97) u121 121),Z3832,Z565⟩,⟨(R u82 Z1000 82),(R u109 Z2365 109),(R Z4028 u23 23),(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),Z2768,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z276,(R u109 Z1886 109),Z3331,Z276⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z2204,(R Z3900 u23 23),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1069,(R u57 Z2499 57),(R Z4049 u27 27),Z1069⟩,⟨Z1423,(R u127 Z2846 127),Z1423,Z1423⟩⟩,⟨⟨Z353,(R (R Z1984 u47 47) u55 55),Z3680,Z353⟩,⟨(R u79 Z812 79),Z2253,Z3935,(R u79 Z812 79)⟩,⟨Z1174,Z2635,Z4115,Z1174⟩,⟨Z1500,(R Z2907 u128 128),Z1500,Z1500⟩⟩,⟨⟨(R Z511 u66 66),Z2040,Z3763,(R Z511 u66 66)⟩,⟨(R u82 Z910 82),(R (R u109 (R Z2324 u77 77) 109) u111 111),Z3996,(R u82 Z910 82)⟩,⟨Z1235,Z2690,Z4164,Z1235⟩,⟨(R u98 Z1739 98),(R u127 Z3050 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1829 98),Z3220,(R u65 Z126 65)⟩,⟨Z603,(R u98 Z2154 98),Z3858,Z603⟩,⟨(R u82 Z1011 82),Z2381,(R Z4033 u23 23),(R u82 Z1011 82)⟩,⟨Z1375,Z2788,Z1375,Z1375⟩⟩,⟨⟨Z307,(R u109 Z1898 109),Z3341,Z307⟩,⟨(R u32 Z791 32),(R Z2217 u111 111),Z3907,(R u32 Z791 32)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2551 18) 34),(R Z4056 u29 29),(R u82 Z1103 82)⟩,⟨Z1430,(R u127 Z2852 127),Z1430,Z1430⟩⟩,⟨⟨Z396,Z1996,Z3688,Z396⟩,⟨(R u18 (R u1 Z838 1) 18),Z2258,(R Z3943 u23 23),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1180 u95 95),Z2643,Z4134,(R Z1180 u95 95)⟩,⟨Z1533,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1533,Z1533⟩⟩,⟨⟨Z541,Z2044,Z3786,Z541⟩,⟨Z917,Z2329,Z4006,Z917⟩,⟨Z1267,(R (R Z2721 u55 55) u61 61),Z1267,Z1267⟩,⟨Z1746,(R u127 Z3063 127),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),(R u65 Z130 65)⟩,⟨Z616,(R u98 Z2161 98),Z3866,Z616⟩,⟨Z1051,(R (R Z2460 u47 47) u64 64),(R Z4039 u27 27),Z1051⟩,⟨Z1387,Z2802,Z1387,Z1387⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1937 98),Z3496,(R u79 Z335 79)⟩,⟨Z795,(R Z2222 u111 111),Z3916,Z795⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2587 82) 98),(R Z4060 u29 29),(R u82 Z1113 82)⟩,⟨(R Z1445 u96 96),(R (R Z2883 u55 55) u64 64),(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩,⟨⟨Z406,(R Z2008 u111 111),Z3721,Z406⟩,⟨(R u82 (R u65 Z864 65) 82),Z2267,(R Z3981 u23 23),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1211,Z2647,Z4142,Z1211⟩,⟨(R Z1552 u96 96),Z2965,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨Z548,Z2054,Z3801,Z548⟩,⟨Z960,(R u109 Z2356 109),(R (R Z4017 u23 23) u27 27),Z960⟩,⟨(R u82 Z1316 82),(R Z2747 u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1778,(R (R Z3094 u59 59) u64 64),Z1778,Z1778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

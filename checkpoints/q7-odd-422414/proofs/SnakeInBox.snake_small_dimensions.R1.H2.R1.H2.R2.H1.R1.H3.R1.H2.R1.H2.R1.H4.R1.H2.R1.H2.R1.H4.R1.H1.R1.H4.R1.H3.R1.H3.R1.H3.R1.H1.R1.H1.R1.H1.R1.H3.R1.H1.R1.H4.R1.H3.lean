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
private def s2394387 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 14027399367) (lf 13577380161132188991536) (lf 136354475212896)) (node (lf 1319063) (lf 132506252353681) (lf 139104597278908) (lf 1319063)) (node (lf 15906250925) (lf 136904298930377) (lf 3227973) (lf 15906250925)) (node (lf 1107986675685277846) (lf 66528037642313) (lf 3539327) (lf 1107986675685277846))) (node (node (lf 25839664226315) (lf 1679437) (lf 8389599349) (lf 25839664226315)) (node (lf 15100813457) (lf 16443416787) (lf 8657969249) (lf 15100813457)) (node (lf 3288719405) (lf 8389369933) (lf 3375457) (lf 3288719405)) (node (lf 101717107875993) (lf 1630362445917470794) (lf 117657945423896) (lf 101717107875993))) (node (node (lf 82209907429036952849072140) (lf 12322848423038629232654) (lf 16577781943) (lf 82209907429036952849072140)) (node (lf 15503646887) (lf 119311441748119) (lf 3244303) (lf 15503646887)) (node (lf 132503030849681) (lf 123709890961617) (lf 3375473) (lf 132503030849681)) (node (lf 4094107697) (lf 68727060930637) (lf 113261912113206) (lf 4094107697))) (node (node (lf 12282175639) (lf 62128917192721) (lf 1121531563521933496) (lf 12282175639)) (node (lf 1342130966025822218) (lf 66526963769429) (lf 3391797) (lf 1342130966025822218)) (node (lf 12148170901) (lf 1612345848116297766) (lf 3449251) (lf 12148170901)) (node (lf 118211393167559) (lf 1135039063399170220) (lf 117661569302606) (lf 118211393167559)))) (node (node (node (lf 1368215) (lf 15638077641) (lf 132507057660081) (lf 136354877866086)) (node (lf 10738647182) (lf 1728595) (lf 1056831) (lf 10738647182)) (node (lf 11142112670088899674150) (lf 9150562459341049888920) (lf 3211591) (lf 11142112670088899674150)) (node (lf 1515577) (lf 13282196226605859799080) (lf 1179664) (lf 1515577))) (node (node (lf 1215997189231337482) (lf 6241787981) (lf 8389566517) (lf 1215997189231337482)) (node (lf 1417385) (lf 14832803989) (lf 3187075) (lf 1417385)) (node (lf 62125695688745) (lf 16980353237) (lf 3424615) (lf 62125695688745)) (node (lf 1548349) (lf 130307900334283) (lf 131951596797976) (lf 1548349))) (node (node (lf 114910844690577) (lf 1071971074416623758) (lf 66528306077785) (lf 114910844690577)) (node (lf 7046832169) (lf 972895731106496662) (lf 3375389) (lf 7046832169)) (node (lf 1080961229026295952) (lf 123709823844560) (lf 3482023) (lf 1080961229026295952)) (node (lf 11806492702015303909408) (lf 13429788193594314162220) (lf 128655075131446) (lf 11806492702015303909408))) (node (node (lf 118209782161559) (lf 123709085573321) (lf 2072701) (lf 118209782161559)) (node (lf 15704899755) (lf 66526426767385) (lf 3522871) (lf 15704899755)) (node (lf 16443187381) (lf 135805190037703) (lf 3375485) (lf 16443187381)) (node (lf 14430052551) (lf 16175194287) (lf 131955220676686) (lf 14430052551)))) (node (node (node (lf 1188989886728962057) (lf 1663051) (lf 1085498367650955440) (lf 138554169589866)) (node (lf 270353) (lf 1522263958689046546) (lf 2015470) (lf 270353)) (node (lf 97318524510351) (lf 1728715) (lf 3440975) (lf 97318524510351)) (node (lf 8120639543) (lf 136904835915977) (lf 126453501706256) (lf 8120639543))) (node (node (lf 13892722831) (lf 15906480331) (lf 139104933028021) (lf 13892722831)) (node (lf 1368103) (lf 48934106488855) (lf 3326211) (lf 1368103)) (node (lf 3288702993) (lf 6510338135) (lf 3359083) (lf 3288702993)) (node (lf 8389107757) (lf 8781713157805590528170) (lf 1425454) (lf 8389107757))) (node (node (lf 3556974613) (lf 44535523155985) (lf 13872528070710125068344) (lf 3556974613)) (node (lf 15637749927) (lf 1777753) (lf 3309861) (lf 15637749927)) (node (lf 3557187603) (lf 1013430876934635680) (lf 3391859) (lf 3557187603)) (node (lf 178126521466952) (lf 139104127639725) (lf 1687630) (lf 178126521466952))) (node (node (lf 14429905047) (lf 123709085573265) (lf 14020102025498824769596) (lf 14429905047)) (node (lf 7315267629) (lf 123709622509769) (lf 3408193) (lf 7315267629)) (node (lf 31339772796967) (lf 9076843046387410583718) (lf 3473789) (lf 31339772796967)) (node (lf 15503909063) (lf 16040911055) (lf 126458199326806) (lf 15503909063)))) (node (node (node (lf 5033287691) (lf 129206509478091) (lf 203417436569650) (lf 5033287691)) (node (lf 53328528744465) (lf 7852433491) (lf 1056893) (lf 53328528744465)) (node (lf 1071953480082866318) (lf 68725987057741) (lf 3359063) (lf 1071953480082866318)) (node (lf 8120639513) (lf 1117020816129196200) (lf 95667712540696) (lf 8120639513))) (node (node (lf 13892968591) (lf 1695823) (lf 16712130791) (lf 13892968591)) (node (lf 12282306727) (lf 12617996333166656798742) (lf 3482023) (lf 12282306727)) (node (lf 7583703057) (lf 106390194929471084095537184) (lf 3244397) (lf 7583703057)) (node (lf 16912982188) (lf 1941613) (lf 131953073193006) (lf 16912982188))) (node (node (lf 47832447000599) (lf 53331750412305) (lf 136905641238745) (lf 47832447000599)) (node (lf 1400875) (lf 66526963769431) (lf 3359023) (lf 1400875)) (node (lf 4094107701) (lf 1917155) (lf 3277173) (lf 4094107701)) (node (lf 14228750536) (lf 139104127393965) (lf 1917034) (lf 14228750536))) (node (node (lf 7969714099905612644488) (lf 132505178579089) (lf 139104664395965) (lf 7969714099905612644488)) (node (lf 12684992683) (lf 119311441666201) (lf 3522881) (lf 12684992683)) (node (lf 11437260579116744491030) (lf 66528037642343) (lf 3408255) (lf 11437260579116744491030)) (node (lf 5973352521) (lf 1974385) (lf 138552827412566) (lf 5973352521))))) (node (node (node (node (lf 1171593) (lf 14564270279) (lf 13577380161132188794928) (lf 138553498501216)) (node (lf 1319055) (lf 8265082710607389065360) (lf 139104060407996) (lf 1319055)) (node (lf 15906349229) (lf 123709622395033) (lf 3260741) (lf 15906349229)) (node (lf 9076626847213796245654) (lf 66528037642281) (lf 83572547584016) (lf 9076626847213796245654))) (node (node (lf 43431850270731) (lf 5436448843) (lf 8121131093) (lf 43431850270731)) (node (lf 123705863905425) (lf 14832836821) (lf 1056881) (lf 123705863905425)) (node (lf 26941189365777) (lf 15101305045) (lf 3490145) (lf 26941189365777)) (node (lf 136901614297241) (lf 1630362445917470762) (lf 123155503644696) (lf 136901614297241))) (node (node (lf 82209907429036952849072136) (lf 1071971074416656582) (lf 16577650871) (lf 82209907429036952849072136)) (node (lf 1035927981531660455) (lf 135804116164807) (lf 3457297) (lf 1035927981531660455)) (node (lf 132503030833297) (lf 123709890961569) (lf 3408241) (lf 132503030833297)) (node (lf 4094107681) (lf 68727060930605) (lf 117659958689846) (lf 4094107681))) (node (node (lf 14429659287) (lf 123709085573325) (lf 1121531563521802424) (lf 14429659287)) (node (lf 129204361732267) (lf 66526426865689) (lf 3359031) (lf 129204361732267)) (node (lf 16443154611) (lf 1612345848116068390) (lf 3473785) (lf 16443154611)) (node (lf 127007486189767) (lf 16175194347) (lf 123159127523406) (lf 127007486189767)))) (node (node (node (lf 1630359) (lf 14027399305) (lf 1085498367919587536) (lf 138553901154406)) (node (lf 1318945) (lf 5839167571) (lf 778303) (lf 1318945)) (node (lf 11142112670088899674126) (lf 14832787659) (lf 3162443) (lf 11142112670088899674126)) (node (lf 3825655861) (lf 136905372803303) (lf 113259361976336) (lf 3825655861))) (node (node (lf 1187983) (lf 7315529805) (lf 68727597867093) (lf 1187983)) (node (lf 1482921) (lf 9003002018649834406036) (lf 3227907) (lf 1482921)) (node (lf 3288719377) (lf 16980353229) (lf 3457383) (lf 3288719377)) (node (lf 499765) (lf 130307900137643) (lf 136349643374616) (lf 499765))) (node (node (lf 3422740499) (lf 1071970524325265550) (lf 66527500640313) (lf 3422740499)) (node (lf 7046897705) (lf 1108004270019068054) (lf 3178789) (lf 7046897705)) (node (lf 1080961228892078224) (lf 123709823844512) (lf 3506545) (lf 1080961228892078224)) (node (lf 11806492702015303843872) (lf 139104396091627) (lf 131953610063926) (lf 11806492702015303843872))) (node (node (lf 1499287) (lf 132505178595529) (lf 68726792364093) (lf 1499287)) (node (lf 4094009387) (lf 123709622509781) (lf 3326265) (lf 4094009387)) (node (lf 12685058197) (lf 9076870068535266394310) (lf 3391869) (lf 12685058197)) (node (lf 127008023109831) (lf 16040943847) (lf 136353267253326) (lf 127008023109831)))) (node (node (node (lf 13490135177) (lf 58829174300683) (lf 1085497268139327664) (lf 136355548954736)) (node (lf 6509830161) (lf 14430150867) (lf 8658067577) (lf 6509830161)) (node (lf 97318524477583) (lf 14765670602) (lf 3490127) (lf 97318524477583)) (node (lf 66524279136281) (lf 136905372803273) (lf 131951059927056) (lf 66524279136281))) (node (node (lf 113811198713999) (lf 14832771277) (lf 138555110105268) (lf 113811198713999)) (node (lf 56628540153895) (lf 47834326425623) (lf 3350935) (lf 56628540153895)) (node (lf 7583703085) (lf 6510338127) (lf 3391851) (lf 7583703085)) (node (lf 1024061) (lf 1071986469458493610) (lf 113261375242286) (lf 1024061))) (node (node (lf 14228553877) (lf 53331750412361) (lf 13872528070709319761976) (lf 14228553877)) (node (lf 12416589993) (lf 53332287348821) (lf 3326245) (lf 12416589993)) (node (lf 3691405331) (lf 7181492323) (lf 3424627) (lf 3691405331)) (node (lf 1679561) (lf 139104396091597) (lf 1753174) (lf 1679561))) (node (node (lf 1253401) (lf 132505178595473) (lf 14020102025498287898684) (lf 1253401)) (node (lf 7315365933) (lf 136904298930391) (lf 3440961) (lf 7315365933)) (node (lf 11437260579666835947558) (lf 9076870068535266164902) (lf 3539325) (lf 11437260579666835947558)) (node (lf 1035945575865450695) (lf 16040911023) (lf 128657222615126) (lf 1035945575865450695)))) (node (node (node (lf 5033517067) (lf 15772262603) (lf 203417436438578) (lf 5033517067)) (node (lf 6509830161) (lf 6241853525) (lf 8658034801) (lf 6509830161)) (node (lf 1071953480082833550) (lf 6510321741) (lf 3490135) (lf 1071953480082833550)) (node (lf 94300641405253634983526424) (lf 1117024664621220008) (lf 100065759117336) (lf 94300641405253634983526424))) (node (node (lf 13892968591) (lf 43435743043599) (lf 16712130775) (lf 13892968591)) (node (lf 127005875314855) (lf 12617996332616565440534) (lf 3547567) (lf 127005875314855)) (node (lf 97318524526737) (lf 106390194929471084095471648) (lf 3309933) (lf 97318524526737)) (node (lf 516151) (lf 68727060930667) (lf 136351119769646) (lf 516151))) (node (node (lf 47832446984211) (lf 62127843434513) (lf 136905641107641) (lf 47832446984211)) (node (lf 58827026571307) (lf 53332287348761) (lf 3408175) (lf 58827026571307)) (node (lf 93091568025198314593337364) (lf 1892455) (lf 3252619) (lf 93091568025198314593337364)) (node (lf 1630279) (lf 1135039063399416012) (lf 1966192) (lf 1630279))) (node (node (lf 7969822186296669536392) (lf 132506252353737) (lf 139104127525053) (lf 7969822186296669536392)) (node (lf 15906218155) (lf 136904298930389) (lf 3547567) (lf 15906218155)) (node (lf 101717107859607) (lf 62129454243913) (lf 3441023) (lf 101717107859607)) (node (lf 7047094345) (lf 62129722695729) (lf 126458870415456) (lf 7047094345))))) (node (node (node (node (lf 1368207) (lf 15638012103) (lf 13577380161131920359472) (lf 128658296356966)) (node (lf 10805764239) (lf 8855378520966094717072) (lf 1139544861982818492) (lf 10805764239)) (node (lf 8707709976289488486540) (lf 136904298930329) (lf 3293509) (lf 8707709976289488486540)) (node (lf 1107986675685179542) (lf 13282160193960348811304) (lf 95667175669776) (lf 1107986675685179542))) (node (node (lf 43433863553039) (lf 6241755211) (lf 8121131061) (lf 43433863553039)) (node (lf 123156108083344) (lf 16443449557) (lf 1056865) (lf 123156108083344)) (node (lf 3288719401) (lf 15101305037) (lf 3514795) (lf 3288719401)) (node (lf 136901614182553) (lf 1630362445917274154) (lf 126454038577176) (lf 136901614182553))) (node (node (lf 82209907429036952849055752) (lf 936862535504150670) (lf 1117028512710705334) (lf 82209907429036952849055752)) (node (lf 1384489) (lf 118211661586583) (lf 3490065) (lf 1384489)) (node (lf 797232803100295312) (lf 123709890896033) (lf 3441009) (lf 797232803100295312)) (node (lf 4094042145) (lf 13429734148749316948012) (lf 123157516910646) (lf 4094042145))) (node (node (lf 12282175639) (lf 132505178595533) (lf 1121531562716496056) (lf 12282175639)) (node (lf 11678351531) (lf 66526963769417) (lf 3408183) (lf 11678351531)) (node (lf 12685090997) (lf 1612345298024710182) (lf 3187075) (lf 12685090997)) (node (lf 13893181639) (lf 16175194343) (lf 126457662455886) (lf 13893181639)))) (node (node (node (lf 1630375) (lf 15638143177) (lf 1085498367919587504) (lf 131957099724906)) (node (lf 270361) (lf 5704933395) (lf 210015311609918) (lf 270361)) (node (lf 11142112670088899641358) (lf 1810643) (lf 3342667) (lf 11142112670088899641358)) (node (lf 3825655849) (lf 132506789404873) (lf 117657408552976) (lf 3825655849))) (node (node (lf 11745239183) (lf 7315628109) (lf 13724936103172250435636) (lf 11745239183)) (node (lf 1482925) (lf 1761367) (lf 3260675) (lf 1482925)) (node (lf 7583703087) (lf 139103322218709) (lf 3309929) (lf 7583703087)) (node (lf 8389107765) (lf 1071986469458690250) (lf 138548666662936) (lf 8389107765))) (node (node (lf 5570453523) (lf 1712209) (lf 13872528070710125199448) (lf 5570453523)) (node (lf 7046766601) (lf 1108004270018969750) (lf 3227941) (lf 7046766601)) (node (lf 1466419) (lf 123709823778976) (lf 3539313) (lf 1466419)) (node (lf 11806492702015035408416) (lf 132507057873101) (lf 136351656640566) (lf 11806492702015035408416))) (node (node (lf 1761431) (lf 114912858284177) (lf 14020102025498824900700) (lf 1761431)) (node (lf 3020251149) (lf 136903762043093) (lf 3350935) (lf 3020251149)) (node (lf 16443220149) (lf 9076870068535266394278) (lf 3416479) (lf 16443220149)) (node (lf 14430101703) (lf 16040943823) (lf 138552290541646) (lf 14430101703)))) (node (node (node (lf 900812294652559497) (lf 1486246156249423882) (lf 7852417075) (lf 138554572243056)) (node (lf 794657) (lf 14363033811) (lf 8658067569) (lf 794657)) (node (lf 792729753094504590) (lf 1810525) (lf 3539279) (lf 792729753094504590)) (node (lf 8120639541) (lf 136905372803241) (lf 136349106503696) (lf 8120639541))) (node (node (lf 1433743) (lf 15906513101) (lf 136355885252788) (lf 1433743)) (node (lf 56628540203047) (lf 12617996333166656897094) (lf 3416479) (lf 56628540203047)) (node (lf 3288670225) (lf 6376054863) (lf 3457387) (lf 3288670225)) (node (lf 12685050028) (lf 1062978719843958954) (lf 117659421818926) (lf 12685050028))) (node (node (lf 1237015) (lf 44535523123217) (lf 136905775554777) (lf 1237015)) (node (lf 15637815465) (lf 66526426882133) (lf 3162411) (lf 15637815465)) (node (lf 1474739) (lf 194620672491619) (lf 3473779) (lf 1474739)) (node (lf 1745097) (lf 139104396091565) (lf 1835104) (lf 1745097))) (node (node (lf 48929945346057) (lf 132506252353741) (lf 139104664527069) (lf 48929945346057)) (node (lf 7315234829) (lf 123709622509721) (lf 3473729) (lf 7315234829)) (node (lf 11437260579666835947542) (lf 9076870067985174806694) (lf 3359103) (lf 11437260579666835947542)) (node (lf 1646665) (lf 16040714415) (lf 131955757547606) (lf 1646665)))) (node (node (node (lf 13691388045) (lf 15772278987) (lf 203416228479026) (lf 13691388045)) (node (lf 10805780625) (lf 14564368595) (lf 8658034785) (lf 10805780625)) (node (lf 1071952929991475342) (lf 8389402717) (lf 3539287) (lf 1071952929991475342)) (node (lf 101717107974297) (lf 1925227) (lf 1245208) (lf 101717107974297))) (node (node (lf 1187857) (lf 12322848423588720623686) (lf 16712130743) (lf 1187857)) (node (lf 12282355879) (lf 119311441748167) (lf 3383707) (lf 12282355879)) (node (lf 132503030849709) (lf 106390194929471083827036192) (lf 3342701) (lf 132503030849709)) (node (lf 516143) (lf 62129722712141) (lf 138550143057966) (lf 516143))) (node (node (lf 1252030384833749010) (lf 62128917192781) (lf 136904835801273) (lf 1252030384833749010)) (node (lf 58827026554891) (lf 66526426882121) (lf 3457327) (lf 58827026554891)) (node (lf 12416622771) (lf 57731273482279) (lf 3375481) (lf 12416622771)) (node (lf 56630687948871) (lf 1080994218401956012) (lf 2031736) (lf 56630687948871))) (node (node (lf 7969822190145161576584) (lf 123709085524113) (lf 139104597410012) (lf 7969822190145161576584)) (node (lf 12685025453) (lf 123709622493337) (lf 3178821) (lf 12685025453)) (node (lf 828762948696850582) (lf 62129454243881) (lf 3473791) (lf 828762948696850582)) (node (lf 7047159881) (lf 62129454063665) (lf 128657893703776) (lf 7047159881))))) (node (node (node (node (lf 1630351) (lf 14564335817) (lf 132507057856721) (lf 131956831289446)) (node (lf 1237135) (lf 8855446076609772716176) (lf 1056863) (lf 1237135)) (node (lf 1433647) (lf 136903761928345) (lf 3342661) (lf 1433647)) (node (lf 1107986125593821334) (lf 13282196222757367775272) (lf 100065222246416) (lf 1107986125593821334))) (node (node (lf 43433863536651) (lf 7315497035) (lf 8389566549) (lf 43433863536651)) (node (lf 160532187676712) (lf 16443482325) (lf 3162371) (lf 160532187676712)) (node (lf 26941189333009) (lf 16980386013) (lf 3162467) (lf 26941189333009)) (node (lf 833265998702641304) (lf 1630361895557480490) (lf 128653061865496) (lf 833265998702641304))) (node (node (lf 97317584773263) (lf 1071971074416656526) (lf 2039929) (lf 97317584773263)) (node (lf 7046766631) (lf 1108004270019068102) (lf 3277079) (lf 7046766631)) (node (lf 1080961229026328720) (lf 123709622460577) (lf 3457393) (lf 1080961229026328720)) (node (lf 11806492702015303909424) (lf 13429788191944845393964) (lf 126456051843126) (lf 11806492702015303909424))) (node (node (lf 14429659287) (lf 114912858316945) (lf 1121530463204868280) (lf 14429659287)) (node (lf 15704883371) (lf 66526963769369) (lf 3424567) (lf 15704883371)) (node (lf 12416622741) (lf 131407277777095) (lf 3219847) (lf 12416622741)) (node (lf 127008023060679) (lf 16175194319) (lf 128656685744206) (lf 127008023060679)))) (node (node (node (lf 891803995751956616) (lf 14564270217) (lf 1085498367919390896) (lf 136355146301546)) (node (lf 6509830169) (lf 5839151123) (lf 2023663) (lf 6509830169)) (node (lf 11142112669538808283150) (lf 1810635) (lf 3359055) (lf 11142112669538808283150)) (node (lf 3825655833) (lf 132506789404841) (lf 123154966773776) (lf 3825655833))) (node (node (lf 11745239183) (lf 14027432139) (lf 139104933028053) (lf 11745239183)) (node (lf 12081004712) (lf 48934106587207) (lf 3293443) (lf 12081004712)) (node (lf 62125695688721) (lf 139103322218701) (lf 3342697) (lf 62125695688721)) (node (lf 499757) (lf 1071986469458690218) (lf 100067235512366) (lf 499757))) (node (node (lf 1677893651) (lf 53331750412365) (lf 13872528070710125199416) (lf 1677893651)) (node (lf 12416524455) (lf 1108003719927611542) (lf 3260709) (lf 12416524455)) (node (lf 3691421747) (lf 123709555343520) (lf 3359091) (lf 3691421747)) (node (lf 11806492700915523780640) (lf 139104127639757) (lf 138550679928886) (lf 11806492700915523780640))) (node (node (lf 14429905047) (lf 132506252353743) (lf 14020102025498824900668) (lf 14429905047)) (node (lf 4094042157) (lf 119311441764505) (lf 3375425) (lf 4094042157)) (node (lf 1499191) (lf 8781695141208057757862) (lf 3441021) (lf 1499191)) (node (lf 15503843527) (lf 16040943791) (lf 123159664394326) (lf 15503843527)))) (node (node (node (lf 2885804043) (lf 13893214411) (lf 203417436569682) (lf 138555109113976)) (node (lf 2214797329) (lf 1744981) (lf 8658067553) (lf 2214797329)) (node (lf 1071953480082866342) (lf 6510321749) (lf 3162451) (lf 1071953480082866342)) (node (lf 8120639529) (lf 1080992019110232232) (lf 138548129792016) (lf 8120639529))) (node (node (lf 1695887) (lf 15906611405) (lf 138554908508340) (lf 1695887)) (node (lf 100617059377319) (lf 12617996333166656897046) (lf 3449251) (lf 100617059377319)) (node (lf 7583703081) (lf 106390194929471084095537232) (lf 3178861) (lf 7583703081)) (node (lf 16912982196) (lf 1071985919098699946) (lf 123156980039726) (lf 16912982196))) (node (node (lf 30238247673875) (lf 62128917192783) (lf 136905775554745) (lf 30238247673875)) (node (lf 15637881001) (lf 53332287348809) (lf 3309867) (lf 15637881001)) (node (lf 7852171315) (lf 1884387) (lf 3506547) (lf 7852171315)) (node (lf 1745101) (lf 132507057627309) (lf 1884262) (lf 1745101))) (node (node (lf 101715631349911) (lf 123709085556881) (lf 139104664527037) (lf 101715631349911)) (node (lf 11879686315) (lf 136903762043081) (lf 3506497) (lf 11879686315)) (node (lf 11437260579666835849238) (lf 1908841) (lf 3383707) (lf 11437260579666835849238)) (node (lf 7047028807) (lf 8855513644349823500462) (lf 136353804124246) (lf 7047028807)))) (node (node (node (lf 1171471) (lf 128656686547147) (lf 2007157) (lf 1171471)) (node (lf 15100813465) (lf 14832804051) (lf 1056889) (lf 15100813465)) (node (lf 1450033) (lf 8389369941) (lf 3318163) (lf 1450033)) (node (lf 136901614297269) (lf 59930565173291) (lf 113259898847256) (lf 136901614297269))) (node (node (lf 26939175854093) (lf 12322848423588720590862) (lf 16577781975) (lf 26939175854093)) (node (lf 127005875364007) (lf 135804250415315) (lf 3293449) (lf 127005875364007)) (node (lf 132503030849705) (lf 106390194929469984315408416) (lf 3285391) (lf 132503030849705)) (node (lf 4228309039) (lf 62129722712109) (lf 1490998) (lf 4228309039))) (node (node (lf 1253527) (lf 53331750395921) (lf 1121531563521933528) (lf 1253527)) (node (lf 1342097980676988938) (lf 66526426882073) (lf 3522863) (lf 1342097980676988938)) (node (lf 12685058227) (lf 1612345848116297798) (lf 3424633) (lf 12685058227)) (node (lf 1468220762757857351) (lf 1135037413930401964) (lf 2064508) (lf 1468220762757857351))) (node (node (lf 1279055281669701644) (lf 132505178546321) (lf 139104597409980) (lf 1279055281669701644)) (node (lf 11879686285) (lf 136903762026649) (lf 3195205) (lf 11879686285)) (node (lf 1107986675685277862) (lf 66527500755017) (lf 3506559) (lf 1107986675685277862)) (node (lf 5973286921) (lf 13577380161132188991568) (lf 131956428636256) (lf 5973286921))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x161609c812d0b09 0x186612b83330479 0x91a30dc20703b1 0x13ba30ec24b0402) (w 0x12ec27c461f8aee 0x18862b0855e89f3 0x15842a2462389e6 0x4e40e646258abe)) (q (w 0xbe617c81d88c4f 0x16ba314c57709b1 0x11322d7c1bd0376 0x15d4246444d86f2) (w 0x15dc2ba462b897a 0x18be24685210c5b 0x12e42954631867a 0x1572319c3650a57))) (q (q (w 0x18d6246862d8c5a 0xc4a26cc61f09b1 0x3441cd4637843a 0x18ee117861a8c73) (w 0x15dc2a0463d8492 0x762320c5750c7f 0x14e2136c26704da 0xf1c26686438ab6)) (q (w 0xf1c3218500899b 0x149426243c783a2 0x190e05a8108898b 0x1232322c12d0399) (w 0x19c166457f8afe 0x191e0dd85be80cf 0x16c231ec63d0495 0xb643184649837a)))) (q (q (q (w 0x192e2e985d50bba 0xcf4326c44b0809 0x13bc2908541039a 0x194605080888c9f) (w 0x1002329c19102e5 0xb32094c1290706 0x102a32ac201040e 0x110c24846578796)) (q (w 0x196e1e583ac8cb3 0x124232ec303069d 0x1494291465f887e 0xd3a27bc4f70cc3) (w 0x1494289466384f6 0x139e25b84e68a27 0x19962b5856d09e1 0x12942ea46678396))) (q (q (w 0x19ae24c86028cd3 0x134c0e884b30a0d 0x19be13481d88cdb 0xd2c1a7832f065a) (w 0x19ce0f582428ce3 0x123233ac3250cdd 0x98c1a6457b8af6 0xc0c17e81d9065e)) (q (w 0xcb40ec46778ce2 0xbbc17c4679865e 0xbe625c84dc85df 0x17ba33dc4f5021a) (w 0x76233ec333066a 0x15dc271467f84c6 0x1a06311845089c7 0x1a0e0bb84e309dd))))) (q (q (q (q (w 0x1462342c4430301 0x15242be45198aee 0x1376086848d09ba 0x61a25dc4bb09bd) (w 0xcac0ec44df817e 0x1a2628c85208d0f 0x1802345c56d0ad5 0x762346c5c50322)) (q (w 0xec08c468f8646 0x1a4e27e81d08d23 0x12ce05384b309a5 0x134e2ea83310ba5) (w 0x29a34ac3f50921 0x15dc28744cd899a 0x8fc34cc5210d2f 0x126c25086008d37))) (q (q (w 0x129424f86008d3b 0x72c30f85748d3f 0x6cc2de4575891a 0x1a861bc83628c3f) (w 0xe62029c2a900a5 0xaa6207840d0412 0x184a351c16302a9 0x1a7634e85ff093a)) (q (w 0x1a96103820d0821 0xeca353c4b90a8d 0x14c2354c0f90206 0x7bc12446ab8aee) (w 0x1abe006811a8d5b 0x732358c12b0399 0x122c243812b0cf6 0x154e2b085528cf7)))) (q (q (q (w 0x13bc2bbc5770a9d 0x1ad61cc84108d67 0x51235bc42108e1 0x7b400746b981a6) (w 0xccc01b85d08d77 0xdc2f046bd8baa 0x1b0633281c88d7f 0xc740d986c388e2)) (q (w 0x1b1e05a867a8d8b 0x122c24380950d89 0x1b260f6824a8d8b 0x15ba365c55d08a5) (w 0x12de2af8471096e 0x7222afc06d0111 0x26c33d46cd89de 0x1b4601b85e28d9f))) (q (q (w 0x132c369c565094d 0x36c06e80a70002 0x108e211845081bb 0xccc2e880310b11) (w 0x1b3e2ea801f0d9e 0x16da2a8c56d0aa1 0xd42d945b7806a 0x16de2db8333006e)) (q (w 0x15dc2ae46cf8d9e 0x1b3c05a85b68dab 0x10fc01b85e48b6f 0xccc35f46cf8666) (w 0x16dc2ea86cf0662 0x110c01b85c08b6f 0x1afc19985b70d9f 0x1ac236bc3330662)))))) (q (q (q (q (q (w 0x19f436846d989de 0x1b5c2e284430da3 0x10ec34645b78b6e 0x1a362db86d10886) (w 0x1b460c880370bd5 0xcc4368843b0d7d 0x16de2db868d0666 0x136608584d90395)) (q (w 0xcc42db86cf0d7d 0x22dbc68d0666 0x150a253c4a9094e 0x13c25344a98d16) (w 0x84053807f0996 0x43c0918127007e 0x106a010c48b0212 0x3dc073403f8842))) (q (q (w 0x1fe2b684da809f 0x13e08e804f0235 0x6442d54123891e 0x10ec2ee4127831e) (w 0x1a3621086c48a87 0x10ec09385430bbe 0x664346454389a6 0x150c2e785cd0b36)) (q (w 0x150e269843b0886 0x30c35d820b0029 0x150e2a185d48187 0x85c18882ef0591) (w 0x150c03181ed0496 0x150e26985b7091e 0x16de21081910d89 0x1a362e283330b81)))) (q (q (q (w 0x1aee30083330bd5 0x180e2f683330c05 0x110c34685b70ba9 0x150c301843b0d76) (w 0x9ac0ec454389a6 0x178421d85ea8b6f 0x1a3601d86c88c07 0x22235dc0b506c9)) (q (w 0x82414146bf806e 0xa0e247840d081e 0x1b162f183310bc1 0x121c130812f0809) (w 0x1b3e1bc84528d93 0x143a1d7c3cb075d 0x12e427a450f8c7e 0x6a424044b98a8e))) (q (q (w 0xccc2e84547883e 0x11f2368c5d50c7f 0x87436846d78796 0x157c01a80e48db7) (w 0xd5c1db83ad07a2 0xd5a36ec43f091e 0x11041ab46df8872 0x1b8e27781cc8dc3)) (q (w 0xa1c02486af01c9 0xeb41e883cb079e 0x92c1238201076e 0xca434346e5891e) (w 0x1112373c3130d0f 0x1b9436f86e106d2 0x92c0f6848f0496 0x1b6c2a1848f0106))))) (q (q (q (q (w 0x19f436243698da2 0x2c125867d8dba 0x1b6c2a1848f0112 0x19f42a146c586d2) (w 0x1b1401b83690db6 0x19f6152843486d3 0x11f229ac5490a69 0x762362c48302da)) (q (w 0xca419586db83d2 0xb0e16185430626 0x120c23e816d0869 0xc3c0eb82310dbb) (w 0x10ec1b48543043e 0xb0e16181ed0dcb 0x39c20481190b61 0x120423e810307ba))) (q (q (w 0x1b4164863b054a 0x92410b854306d2 0xb0c18783110dca 0x37401046e9891e) (w 0x5dc0b984250096 0x157426d84e508a2 0x12f425a80c50992 0x14c429985890186)) (q (w 0x40c1ee83a104e6 0x11f40c981a90772 0x18ec152859d0902 0x22c16482d105de) (w 0x2d42ee855f00da 0x122c24386e9020e 0x10fc21d844306d2 0x1b9412482170a86)))) (q (q (q (w 0xb0c108830f0622 0x175c1b485d9091e 0xd4c2eb4021887e 0x1764010843f0187) (w 0x8622185bf06d2 0x18fa062c56d0a65 0x123c16180210496 0xa52010c4d30baa)) (q (w 0x9ac12442c38542 0x1fe03f853286d3 0xe82010c6bd0041 0xa9c24144b58772) (w 0x136e2b285168993 0x159428544e589fa 0x145e21085ec8a17 0xd22298c3230ce9))) (q (q (w 0x150e193853384de 0x157e24584870c4d 0x16e62dc812b0b25 0x16e2313c107025a) (w 0x121c36745b98b0a 0x19d61dd84728c7f 0xbac178821703b1 0xbc40f082cc8d9f)) (q (w 0x1ba61dd84028dcb 0x19ca294c5610a51 0xc940ec456187e2 0x1bae19283128ce7) (w 0x24376c00d059d 0xec1fa82468ddf 0x1400682448de3 0x1bd6056814a8de7))))))) (q (q (q (q (q (q (w 0x102c20780d50731 0xe6617881d881ab 0x3f40da46f785d6 0x1bee1f384908df3) (w 0x762167c1ed059d 0xd24166822f0402 0x1bfe18081d88dfb 0x1002380c6f70591)) (q (w 0x106a381c4730952 0x106e21084510daa 0xd4c25e854f082d 0xed41f58356897b) (w 0x1b5619286f68a9f 0x117c2328169086d 0x1c1e19186728e0b 0x51a384c2df08a1))) (q (q (w 0xe5a0a3c1490152 0x52622f846301ae 0x19fa385c21d0485 0x1b4c27e467f84d2) (w 0x76227ec1d10002 0x8cc1a546d384f6 0x75c184870d869e 0x19b4053470f83a6)) (q (w 0xd34103834a8cdb 0x11f2389c3270e23 0xa741894715854a 0x1c6614e82948e2f) (w 0x17ce2f383350be5 0x16362c683350b15 0x16d62d983350b69 0x1c6e2fa83350bd1)))) (q (q (q (w 0xf9c2c6812b0b69 0x4ac2d945b58b72 0x16ce2dc83e70b16 0x19a38ec5250a95) (w 0xfb4385406785de 0x1c2e193848085df 0x1c7e22f80d708c5 0x18b6246862d08a1)) (q (w 0x18bc19c47218842 0x1c9621f83568e47 0xc4a393c10308f9 0x6cc0e4421f843e) (w 0x1a040e447298932 0x8dc1ef4681893e 0x1cb61dd83a08e57 0x1cbe15c86890679))) (q (q (w 0x762398c43908c1 0x1042399c30305fa 0xbec37f473586ee 0x1b4e13a86d28dff) (w 0x104420581010e55 0x1cde1e783ac8e57 0x27404447398432 0x148e38e85228e77)) (q (w 0x1c7619e86990479 0x1c8a39ec5790919 0x15b42bc473f863a 0x7422b5c48d0ad6) (w 0x15a423745078a0e 0x199633284728af3 0x146a3a0c40708bd 0x27c1a5451b8a4a))))) (q (q (q (q (w 0x13a627d84e88a4b 0x5d624681750b02 0x13ee163800b0595 0x1d0e12380070485) (w 0x95c201474584de 0x1d2617983488e8f 0x60231ac6350899 0x8d41a4474b8012)) (q (w 0xa840a4474d846e 0x1906320848c8e9f 0x7423a8c0bb06d9 0x341b645018a02) (w 0x18e41ba475386d6 0x86c375463986d6 0x1d5606883968dd7 0x172282c50503a1))) (q (q (w 0x3c41e3475780e6 0x1d6617984fa878f 0xcf2272c4e503a1 0xa8c1a7469b8d36) (w 0x77430c475b869a 0x1d760f582c68c33 0x7323afc1990d01 0x126c2264761831e)) (q (w 0x4a624d8128889b 0x1cba329c1bb0ca5 0xccc38e472f8662 0x193e24f864e8e3b) (w 0x2257c4af0001 0x12ac00044b18962 0x625680008957 0x29a256c4cb014d)))) (q (q (q (w 0x134405344cb899e 0x56e270815a814f 0x742267c4ff03a1 0x160424641d18a06) (w 0x12362be848c89a3 0x130a0adc56d02b5 0x159429344c38a92 0x13562b284d489c3)) (q (w 0x12aa267c567099d 0x156c28044ab8ab6 0x629f800089ff 0x742265c53f0995) (w 0x147c25f41d18a7e 0x12be28f84ae897f 0x13aa280c51f0a09 0x13b425844eb89da))) (q (q (w 0x13b61f387448963 0x1402281c4d30c95 0x1ad216ac2dd05aa 0xb761ef81010152) (w 0x100423781c1089d 0x18ac353868b0aba 0x13ba282c48d0e7a 0x1904201451f8c56)) (q (w 0x14fe10b87428a4f 0x12422a4c3d301a9 0xf94248455b87e2 0x104408083de8acb) (w 0x40c1ee43df8816 0x12ca2b6c4810acf 0x1a9c201457d8362 0x147e28f81cc8b03)))))) (q (q (q (q (q (w 0x114a325c6650395 0xddc332c1cd0c46 0x1ad6207840b023e 0xc4a293c3bb0a4d) (w 0xfac248422f845e 0x1d8e1f684908e8b 0xedc1f0c0fb07c1 0x12dc2284765875a)) (q (w 0x1d9e20f8416896f 0x12423b4c5010a59 0x14ea3b5c3e50882 0xf161e2853b8a02) (w 0x92a3b6c02b0111 0x13ea3b7c21d07da 0x1ac04447718526 0xf0c1e0866c8ee7))) (q (q (w 0x1d7e0d9875e8eeb 0x11f2320c64107fd 0x1dde217856d8ada 0x1d923bcc42f08f9) (w 0x12e42024765843a 0x72a3bdc1cd0973 0x5b424144b98972 0x1dfe27c85148efb)) (q (w 0x1c5229ec4b30a79 0x1e0636e87158546 0x3523c1c3bb08d9 0x102a3c2c48f087e) (w 0x10323c3c2050402 0xb323c4c40f0412 0x89411e478b80d2 0x64258478d8452)))) (q (q (q (w 0xa423c7c23f047a 0x13620c8417009a 0xa461e6821b0759 0x8fc11e80190429) (w 0x195e1f18656842b 0xf1a3c8c1f10599 0xde41ff8405045a 0x8b411283a0878f)) (q (w 0x1e4e01184b087ff 0x1323cac4b30a5d 0x10843c144e589ca 0xdd4102836c8f07) (w 0x1e6621f87448f2f 0x195a3c8c43f0f21 0x1baa3cdc207041a 0xd323cec1d7052a))) (q (q (w 0xbac1a5479f8da6 0xe341ef47a18f3e 0x87a3d1c1d307ca 0x151c0e447a5852a) (w 0x10e424845478c5a 0x1ea621c87448f4f 0xeb41db823707c1 0x1eae1f1849087c3)) (q (w 0x1b43c847ad8876 0x18be317833a8f5f 0x142e10a850b0d25 0x11f22b2c4390ac9) (w 0x5740aa47b187a6 0x3040c3c187030a 0x7623dac06b0f67 0xbb40ec47b78726))))) (q (q (q (q (w 0x1c43c847b985ee 0xc1c17f81d88f23 0x1eee153870485ff 0x186e15182330c35) (w 0x1ef60ea83930e09 0x120a3dfc2950625 0xdc2354c3d10d52 0x60a3e0c2cd0012)) (q (w 0x67c23047c3829a 0x86c39b47c58862 0x75410487048437 0x1f1e10887be8e6f) (w 0x37e25684d501bd 0x1f262bd8553082d 0x10da3e5c0f70289 0xed221bc3970156))) (q (q (w 0x50c20947cd8422 0x8dc11883128f9f 0x11fe1ea847e8fa3 0x1d941f081d70f7d) (w 0x1f4e14e87be87c3 0x7ac1b547d58c6e 0xa7431b47d787e2 0x1f6e10b87be8fb3)) (q (w 0x52207dc0fb01c9 0x7623eec1d5085e 0x55c21647df8542 0x18da3f0c417083a) (w 0x76231bc2a70542 0x75c3ed47778eee 0x1a1c3bc81d88fc7 0xff61fe81cc8ef3)))) (q (q (q (w 0x1d0a1f0c21d07c1 0xf3c36e47e5843a 0xa8c3ec47e783b2 0xeb407d83b68fb3) (w 0x1fa61f6821d01f7 0x1fae267850903bd 0x16da267c4cf0a11 0xe4c1ef450984ca)) (q (w 0x16de1f381d904d6 0xf2c3cd871503b1 0x35411882dc8fdb 0xb7616c833c8463) (w 0x18e23f7c1ef0495 0x1b7231cc36b041a 0x156a3f8c1d707a6 0x8d42b347f38872))) (q (q (w 0x114a2b3c48108fa 0x1884277833d07fa 0x15fc2bd862b0cc2 0x1fd6210868087fb) (w 0x1f9a3edc3250fb5 0x107c38547e78cf2 0x1fe621884628fef 0x117a3fdc2a703b1)) (q (w 0x19e23fec47d0c36 0x1ffe1a7834d0602 0x124222ac4550921 0x98c37f48018876) (w 0x201621e84909007 0x12da403c0610111 0xb3225bc4890842 0x1354070480983da)))))))) (q (q (q (q (q (q (q (w 0xbd416644ad895a 0x202e0cc85cc89ab 0xb3c0f683110495 0x6540d681c8901b) (w 0x204611583c8901f 0x472409c15f0901 0x8743ea4815801a 0x19ce15186728fab)) (q (w 0x92240bc1410235 0xde433248198076 0x3f42074665825a 0x20761ac83749037) (w 0x207e1f683570ec9 0x5223ddc7bb08bd 0x1a5221bc705086e 0x2416648218042))) (q (q (w 0x2a409e82a89047 0x209e34181cc904b 0x1242341c6830391 0x2fc0c2482987d2) (w 0x121c09386829057 0x208436846838916 0x20b60c788269043 0x7b4167829d0599)) (q (w 0x20c604b855e905f 0xfc410e80370fdd 0x1fbc0f7881c8fdf 0xdc3b9483387e2) (w 0x1ab61f886ac906b 0x22241bc1eb06e9 0x1b426946bd8d7a 0x148c19f46bd8d7a)))) (q (q (q (w 0x199c33a45238dd2 0xe7c20b46678366 0x42405a85be9073 0xc5c267483b8916) (w 0x19841b2833f03be 0x20e42df8557016a 0xbe4295883b073e 0xd4c20b41df890e)) (q (w 0xdec0ef855505f3 0x4bc24386c90806 0x77c25e854083bf 0x6042ec85b10b12) (w 0x5b420f845b02aa 0x8d4241847d0dba 0x8e40ec822104ce 0x77e12683ed05a2))) (q (q (w 0x99c291812f0b11 0x177c2ec81d9063a 0x9341f682d1090e 0xc44122865503be) (w 0xb3c144880d061a 0x20441781ed059a 0x208435e808b055a 0x175c41085b10042)) (q (w 0x204010880d07e2 0x20341f385db0d7a 0x175401086bd0102 0x122c24388268043) (w 0x77e1ab83b0825f 0x1d82110c4bb0211 0x8141664267825a 0x84368433f841a))))) (q (q (q (q (w 0x1c7c0b281a68043 0x140c3439f88c6 0x1400383748763 0x12f6210844e882f) (w 0x8635e80830041 0x134a267c06b0309 0x6cc3fa40218042 0xf9c0f2836889a7)) (q (w 0xf7c102824883cb 0x1cd21b4c3e704d6 0x16441643df849a 0x148e04b848b090e) (w 0x1ffa2aac0370d59 0x200c1a645579006 0x18fa356c0210696 0x66416f81cd0c46))) (q (q (w 0x102a35ec48b090e 0x1b461f386c98726 0x101239ac1dd047d 0xd4044476184b6) (w 0x1408b480380be 0xfa409e88218232 0x20961f48824904f 0x10d2416c09d0ed9)) (q (w 0x38c02744c98992 0xf54412482f823a 0xdc41f58358904b 0x1324219483986e6) (w 0x96413085e88867 0x107c24285de8993 0xcec22781b3062a 0x13e43308621039e)))) (q (q (q (w 0x10142a6854b0a8a 0x16242ea837904c2 0x27c2ee85db0bae 0x40409d88030116) (w 0x4541f9811f01fa 0x122405e8827023a 0x191c0d181890916 0x45604f80888203)) (q (w 0x2bc32480350201 0x40632381a1033a 0x2f401a8123030d 0x2bc030864901c6) (w 0x404323819d0342 0x406369841081c7 0x122c24482590d35 0x6861f984908247))) (q (q (w 0x19242a2c0bd030d 0x1a6e03784430a97 0x191a413c3cb0819 0xfac1b9469b8d36) (w 0x20ee210859686e7 0x12da41ec3530b8d 0x33c08d483f862a 0x2106168834a819f)) (q (w 0x210e13b827d03b1 0x1d52422c6870905 0x1d562308463041a 0x29a008c1ff0021) (w 0x10c0768011097e 0x95c19d40118082 0x3b61bc84008083 0x7fe0ea86d30f45)))))) (q (q (q (q (q (w 0x12fe1e5877d0dad 0x1df61c583e50819 0x11f23d1c6d30691 0x9fc0ec4847880e) (w 0x12541dd86409093 0x35c106839a8c83 0x874123445d88ba 0x21361f384109097)) (q (w 0x6de0db80ad0371 0x12320dcc4a50cd5 0x1672319c3530c66 0x1682335c5dd05be) (w 0x168a427c59b0886 0x1802428c2d905be 0x214642885ab05b6 0x17be2f782e70b41))) (q (q (w 0x1c341a582090ff5 0xfbc2484209869e 0x7540eb82848ff7 0x21442f785f690a7) (w 0x214635181808bdf 0x12120bfc15502fd 0x21560eb832d07ba 0x215e0e987330cc5)) (q (w 0x1cba1b4c1d306d1 0x1bdc1a7472f83ba 0xcd436a85c290b3 0x2841a6485b8042) (w 0x1f5e21f87d690bb 0x1f12148c3e30521 0x125437447c5887a 0x1b4613586d08dd3)))) (q (q (q (w 0x19d235bc4930d6d 0x17c4164675892a 0x209e1f18826905b 0x203a41bc3f1106d) (w 0x1284020480f8926 0x1d6621d87588083 0x99a3c2c43b0f09 0x126c31a42678376)) (q (w 0x1c8624987208c6b 0xf82361c4990d85 0x6f426c43e187da 0x19960de866489b3) (w 0x1412281c69d0a05 0x127c35a45058926 0x1ad621f875c8d3b 0x1023aec43f106d))) (q (q (w 0xfb43b240418666 0x1d9624d87828667 0x99a3c1c4410f69 0x128c33242678946) (w 0xf1e24d83c68ccb 0x177c3dac1b30d85 0x217e3ce86fe906f 0x197a430c21d009d)) (q (w 0xd4c1b0465f87e6 0xefc1de866c90c7 0x17b412c859690cb 0xd8e0ee836290cf) (w 0xe6a0d0c4410341 0x1cba1b6c36d0f2e 0x185a244c2570912 0x5fa397c60b06f2))))) (q (q (q (q (w 0x1e541c340bb8176 0x1e5601b81e4870f 0x178a3cbc0bd099d 0x5f2434c58f04b6) (w 0xbc328486b82aa 0x20ae220882a8ca3 0x21b605e806b02f9 0x1202437c06b030d)) (q (w 0x10cc23f48718d0e 0x74082487387aa 0x108430a401d87b6 0x21d607580de87b7) (w 0x1abe01c86af0495 0x1aba153c2a7086d 0xde422746af891e 0x19d425486e890ef))) (q (q (w 0x21e635386e88953 0x6121d9c54f0765 0x15ac35b454f8016 0x49c228456b8926) (w 0x124c220859b0842 0xdae1f8836b0b56 0xde42d483e70e55 0xbbc1ac836b0b4a)) (q (w 0x80c2d083350b3e 0xb4419286730dee 0xddc23484470682 0x6cc096870286d7) (w 0x16a42cc83790776 0x1c0e24983e707ea 0x1694381830f0e85 0x167c17785a7062a)))) (q (q (q (w 0xd3a381c5a1066a 0x6cc0e5808b06d6 0x934010848b0926 0xdae24984010806) (w 0x13e43538621025a 0x1d942b985710ade 0x1bc2249c3bb062a 0x3641d282110a62)) (q (w 0xec1b5811f0232 0x13e435586a70c42 0x15a42b8856f0b32 0xc543b284930ae6) (w 0x169c1dd83f10042 0xe96298802086d7 0x16a41b587f30b55 0x16b40f182ef03fe))) (q (q (w 0xc8c192832703b2 0x192a0ffc021074a 0x160c1dd81b30272 0xda404580a10b52) (w 0x8742d38037069e 0x7642458487062a 0xc9c2d683250646 0xeec2d343698042)) (q (w 0xee420581df0b52 0x364278868b08e6 0x6cc09584d90396 0xc42c1834f0116) (w 0x91c2cc8205003e 0xc541b486f10486 0x7640ff848b090e 0xc9c2d683250646))))))) (q (q (q (q (q (q (w 0x161433340318042 0x16a42d3808b0142 0xf9c1fa83ed069e 0x122c24383150062) (w 0xc601083270b5a 0x1bfc10187030b55 0xc8c0ec81ff0062 0x8419385ad064a)) (q (w 0x8419288588063 0xda6187824283ff 0xc8c0ec803103c2 0x9121b5c021064a) (w 0x1b94163830b010a 0x7840ff836b091e 0xc940ec80310dee 0x1ed2018c0210646))) (q (q (w 0xd3c0458421024e 0x84245884f03c3 0x4e425c41ff8b56 0x122c24380910366) (w 0x84298803086d7 0x168403687008063 0xc8c0ec8201061a 0x167c19a8021064a)) (q (w 0x10ec0ff43a58062 0x7842d541ff8b42 0x1ed20f0c0210916 0xd3c20f81890116) (w 0x166c0f0845f08ca 0xb1c165820500de 0x16b41d281ff061a 0xc9c2d081d90dee)))) (q (q (q (w 0x167c19a8323064a 0xc5424580210062 0x78639384808063 0x2d41d0807f0219) (w 0x16fc2eb8353037e 0x7fe1c5875280ff 0xd2a163c7690711 0xf8c1d7438b8cf2)) (q (w 0x124e24e862e874b 0x23e049808f0b05 0x462049c49d0c61 0x134208cc00501ce) (w 0x2d430442218442 0x4b40e544b98b9a 0x6e4218869e89b3 0x118c10484648373))) (q (q (w 0x127c3094209860a 0x64428f45718946 0xed41f780e48a3f 0x27c32e43b5875a) (w 0x16161f6884a8ae7 0x15f22ccc49908e5 0x14d41d1457d835a 0x168605e811a8747)) (q (w 0x15dc27245a78072 0x192e10e84ec89cb 0x1d8232ec271069d 0x98c29f46678272) (w 0x1b960eb87da8d57 0xd2a380c38f104d 0x1e2434347038e66 0x1cae11a87328e4f))))) (q (q (q (q (w 0x10b23a9c3d30dfd 0xe4c08042998532 0x1e7c17d834a885b 0xd3417e88428ec3) (w 0xc3c12347698696 0x11d623a845e8fb7 0xe223f9c0a3069d 0xd861b0836503ee)) (q (w 0x103c352823703b1 0xd9619186d2846f 0x198a1c4c3250dfd 0x1bfc1a748278dfe) (w 0x213e21785089097 0xa6620c82990839 0xa0605082810699 0x1e0211bc2a3046d))) (q (q (w 0xc9c1a6834b0e56 0x27c193834a8e57 0x18ec3df487b860a 0x10441eb87b68c77) (w 0x9e442443d7881e 0x118a1ebc3d704f3 0x1f142188397041a 0x35c3a847b7887a)) (q (w 0x3941d740d78882 0x14f629e83c8875f 0x1d461c6827f0821 0xd8205bc0b702fd) (w 0x1eaa3e2c4b30a5e 0xa8410f4849887a 0xd341c4834e8543 0x28e05187688713)))) (q (q (q (w 0x17aa3b4c87909e9 0xce419d82d904b2 0x21f621086c290f3 0x1df243fc1350399) (w 0x16523bec10301fa 0x21e643c833905b2 0xc7430b886705b9 0x95c2c942dd90f2)) (q (w 0x1b62264c4c90b16 0x202c2cd46d98c56 0x4b42ba480b824e 0x137605a84dc90cf) (w 0x1d1a43cc2570c61 0x6cc30a4747825a 0xc6c18b85069103 0xc6e0c48464862f))) (q (q (w 0x118a082c1a90209 0x4b428f4883885e 0x128c4334885893e 0xd8e05a836290cf) (w 0x179e2f383bb0bd1 0x2ba145c28b09f9 0x2d443144fd81ee 0x176c43b85dc910f)) (q (w 0x77430348778bae 0x167c17385ea9113 0x223617385dc9117 0x16723fcc19f0ff1) (w 0xb6c2d2488d911a 0x179e2f385ec8b4b 0x156a1d7c3e3075d 0x1bb40c2455b8882)))))) (q (q (q (q (q (w 0x5ec16283748ddb 0x7ac31c82cc82f7 0x26004836c8c73 0x2ea447c00d030d) (w 0xb3205dc0ab0882 0x18ac365489183d6 0x18f2449c3790d97 0xa8244ac1eb07e2)) (q (w 0x1204241843507b2 0xf6613086e88543 0x225e2d482db0be9 0x1db2267c0c1099d) (w 0x942f5476d80d6 0xcd439a48998b2a 0x1d461f287508e6b 0x1912333c4a30ccd))) (q (q (w 0x126c07646458946 0x1ac60de86b081db 0x7fa439c0ad10e5 0x75421641ff8872) (w 0x13760df84dc885b 0x147a442c1bf1109 0x110c376451f8376 0xb7619882dc8ddb)) (q (w 0x1912198c3f51031 0x81c39b4645837a 0x7fe1f281fe8e6f 0x147a3a3c4a30e8d) (w 0x1254293451f893e 0x50e0a183d68a4f 0xed21ebc43f0c71 0x10fc00443b5879e)))) (q (q (q (w 0x179428b844c8013 0x1104267444d8bd2 0x17d41ed8708899f 0x1cd22fac5a90c26) (w 0xd22287c4050a1e 0x18dc4294639864e 0x1c2c33e84350692 0x96c2e84435864e)) (q (w 0x1d6c18447358b12 0x19ac2e9475b869e 0x18ee31d834c9033 0x226e1a582fd0f3d) (w 0xdb244ec3270699 0xdb622080bf07e6 0x227e2e982d90ba9 0xfbc0ef8111048d))) (q (q (w 0x2de05580b683bf 0x1d741eb80d10011 0x45a004c3f10fae 0x227c2ee40d181ce) (w 0x146028815a822f 0x19920adc3270625 0x4b408443d78332 0x1996017873a8213)) (q (w 0x92a39dc48f0309 0x6f436c47d787ea 0x227e1f3824a8db3 0x76243fc19710fd) (w 0x3e443945498a92 0x151a450c3af074a 0xeba2a3c62b09de 0x1c9a451c3a501f2))))) (q (q (q (q (w 0x123c118447b88f6 0x58c409423183aa 0x90e284824282c7 0xa2a393c1650369) (w 0x10f4419428b851e 0xcd42e848138182 0x214423148338ba6 0x6dc00e48a5887a)) (q (w 0x1ddc1348348803b 0x67c057801d064e 0x1d8c07486ff114a 0x2840a381870172) (w 0x8434a806b0d7e 0x20141f386e5087a 0x1db200ec8330042 0x3a601080b98142))) (q (q (w 0x76421b874d1089 0xb320a3c0210f46 0x7403882f3111e 0x1bfa00ec021087a) (w 0x1af42ce48a5842e 0x229e2ee85db0bae 0x12442e985b507ce 0x22c08a80e9003a)) (q (w 0x1ac41980370d7e 0x20cc34a87830042 0x185c35e85ac8b6b 0x229e2dc88a69153) (w 0x6d40af816502f9 0x8c438a870b0206 0xd240068309054a 0x13b4137830f0492)))) (q (q (q (w 0x743f488a70f2a 0x1afc045811501d2 0x123c03580370ba6 0x842da84410dc2) (w 0x6d421a415f9066 0x13b41f0814b0156 0x46c417804f043a 0x123c370815f017a)) (q (w 0x3a441980370b6a 0xd5a0afc01d0042 0xfb43b780fb03de 0xfd40274231843a) (w 0x1b6a1f0c0bd0072 0x1bdc27d82cd0526 0xc4412244358042 0xdc35f82cd068e))) (q (q (w 0x110c01081ed059e 0x1512276c15f00e2 0x57a2dac0710886 0x13b42da83f70cb2) (w 0x106c2ef43f782be 0x6642ce441b890e 0x134c2ef441b8836 0x187c3fa46598916)) (q (w 0x62432c461f8b7a 0x177420d814d0d0a 0x22c16884350fe2 0x22414482cd061a) (w 0xec4377800d022a 0x84038801d030e 0xfde0af844307ee 0xdc41f2845d0e75))))))))) (q (q (q (q (q (q (q (q (w 0x1e440f8835906ea 0x1c422183f70182 0x106c2ee437182be 0x434012883a86eb) (w 0x18a430f844d08a2 0x734279862109de 0xfde2dc848b090e 0x17ac2dd80250cf5)) (q (w 0x1a140c483f70b2a 0xb440458375029a 0x135416680b10112 0xa2444781870762) (w 0x74c0eb86eb0fce 0x3a427685b5086a 0x1c41b8801d0042 0xdc43d5815f0886))) (q (q (w 0x60a074c15f0886 0xe6c22e80ab02aa 0x7c41b982f10f56 0xdc407480c10f22) (w 0x840af844300e2 0x122c41b401d803a 0xde40cc877a8183 0xd22074c48b090e)) (q (w 0x157c2c4415f8cf2 0x2b408182a08307 0x87c14986dd07ba 0x20ea150c021064e) (w 0x664074844f012e 0x20ea1b8c379090e 0x6641b8844f0272 0x1c2a1b8c379090e)))) (q (q (q (w 0x1e0405681030cfa 0x1f541ee4103864e 0x1b9419387810206 0x1af42cf41038042) (w 0xdd619a859e86e7 0x17dc1cdc3350bd5 0x17941b985ea8763 0xbc42a44373866a)) (q (w 0xf9c13782f305d6 0x167c210875e87bb 0x174c19a85ed0bd6 0x84245808b013e) (w 0x174c16f839a87ef 0x27c2e9837507ee 0x8d43c043758042 0xd2c1cdc2f30dee))) (q (q (w 0x240bd846287ef 0x5ee35a83f10882 0x11ba05dc0d70175 0x35e24584870d82) (w 0xa82117c22f043d 0xa8601086dd0e9a 0x1bdc3c082bf0fa1 0xa8220dc43b0042)) (q (w 0x111424842a18da6 0x113610c86f6886b 0x158406a83cd0ded 0xfb429982f1089a) (w 0x11440c98030889b 0x8424382d10e66 0xc2e185824488bb 0x1772153c2a70291))))) (q (q (q (q (w 0x1356045846f8cb2 0x1352276c01d0b7d 0x1bdc3f884ed024e 0x841a682f505a2) (w 0xf6c440868089ab 0x177a299c08b0916 0x18842ee84510842 0x13b409381cd09e6)) (q (w 0x16e4045848b090e 0xbd416880210142 0x188c0c144ed8042 0x28404585330c7e) (w 0x49c2eb85dd0042 0x187e00e85618b7e 0xbd416884ed07e6 0x1cd420144ed8042))) (q (q (w 0x13d435384870bb6 0x16e42df8127039a 0x22c00e848b090e 0x3a2311c0210142) (w 0x161c2cd813904b6 0x172c2e085cd0b8e 0x84050808b003a 0x175c31f85dc8c53)) (q (w 0x176c0c184f30c42 0x188c1f98629024e 0x124427686dd0772 0x22c17582f505a2) (w 0xd3426a80210142 0x6cc2ef41278042 0x96c09c858089ab 0x72428b883b09ea)))) (q (q (q (w 0x13b624584870d02 0x187a2c0c0910b05 0x87c3e8841b0f0a 0xd3421f82f505a2) (w 0x106e09382bf0042 0xbac20d86eb0731 0x49e0108127057e 0xe6600e885b0b81)) (q (w 0x49e09386d50041 0x106e045848b09a5 0x108c201842510c9 0x1a9c1c1838108a2) (w 0x13cc27a877b0c42 0x17b409c883104b6 0x14cc20d86110b2e 0x284045848b090e))) (q (q (w 0xd5402644238042 0x35c27084db0776 0x109622483790d26 0x8225ec4870979) (w 0x20ea093c1270692 0x35c22485170cce 0x84050808b09da 0x13b604082ca89a7)) (q (w 0x49e0108707024d 0x199228bc6390041 0xcd42f6453380c6 0x49e09388328c3f) (w 0x22c04f880b0e51 0x188e00e80210916 0x18a62c980970b51 0x122c41d87b50b2d)))))) (q (q (q (q (q (w 0x7b403682c88cb3 0x19ee383834883db 0x20c12246818042 0xd3418982bd0d7b) (w 0x49c01086cf0ce6 0x155409342bd8d02 0x155600e82bd086a 0x74010809f0ac1)) (q (w 0x1ccc3ad456185a2 0xf9c1f886e50ac2 0xaf409380210aaa 0x7bc22245558d02) (w 0xf9c04184910492 0x75c3ec82a50ada 0xc9c1a6809f0612 0x49c00e80210aaa))) (q (q (w 0x4ba093c681057a 0x742e685bb0972 0x7be09c84a8825f 0x185444083db08e1) (w 0xc2632c8594857b 0xb22254c1b310f9 0x7a416444b9861a 0x20401082f1061a)) (q (w 0xde433385e683d3 0x1a2c32c82bd01da 0x73427a86a709e2 0xd222aac48b090e) (w 0x49c01082f103d2 0x158601286c683d3 0xd3a074c13901d1 0x49c01082f103d2)))) (q (q (q (w 0x179e30f85f883d3 0x17821bac1e906e9 0x96c2e0859f0a46 0x157c27a86a70806) (w 0xdbc38d80b10272 0x11141dc83cb0752 0x12443df87810f4a 0x22c0ea81d3090e)) (q (w 0x27c40580a10b1a 0x8340108327003a 0x49c1ba85170406 0x11741cc436f83d2) (w 0x15bc310834f03a6 0x8418a81b30d6e 0xec4210836f024e 0xdbc010834d03d2))) (q (q (w 0xdbc38981e90bce 0x12a21b7c1270042 0x202c1ccc08b0916 0x182a22ec01d0753) (w 0xfa41f285bd0ac2 0x1f022b0c01d0b9e 0x1dec305837703ce 0x185409c825b0aaa)) (q (w 0xd6422e85ed0ac2 0x1964247848b090e 0x22c18a801d1016 0xbc428b83490142) (w 0x49c1b780210ae6 0x17b4397866683cf 0x1a2c35382bd0732 0x16e40e684f109ea))))) (q (q (q (q (w 0x79c1f583e307de 0x202c24584870cb2 0xc54050808b003a 0x15cc17885170692) (w 0x79e093836f0042 0x16ec30488990d8d 0x173404583e907ca 0x840508595003a)) (q (w 0xdf41f586088733 0x19d433387750c1e 0x1a9c23983990c26 0x13d421384290d16) (w 0x6cc31186c309e2 0x79c2f586170b2a 0xbc428b8349062a 0x202c0fa848b090e))) (q (q (w 0x741b781270ae6 0x79e01080a10116 0x15b41f583730be1 0x1884228863f083e) (w 0x1c6c09c855f09e6 0xec400e880b090e 0xdcc1f187a486e7 0xdd4193851705a2)) (q (w 0x22c05081e70b1a 0x842b981d503a6 0x1fd20e9c36f024e 0xec42f3808d09aa) (w 0xb4417883270062 0x202c0e9834f0e22 0x74010848b0ae6 0x4e445441d3824e)))) (q (q (q (w 0xda20f3c60b0c2a 0x10d40e9812703c6 0xea20f1c1e9003a 0xda600e8021013e) (w 0x19641b481e70bf1 0x27c40580a10116 0x18f20f3c01d0042 0x75410183698106)) (q (w 0x74c09381e30692 0x16409741e38042 0x202c2fb85cd0b56 0xc540f3412f803a) (w 0xb4431f85d683cf 0xf9c2fa81e70692 0x202c0e684f30c42 0x4bc2458487003a))) (q (q (w 0xfd411c80a10b66 0x27c0e981e307e2 0x4be0f4808b0042 0xf9c09781030a2d) (w 0x40e0f481d303c6 0x1c440e9830f0489 0x84081834f0406 0x40e0e98037024e)) (q (w 0x742e183350b81 0x1c1c040833e824f 0x841a183270f76 0x1dd40598522825f) (w 0x11cc2f285e10167 0x4e41b5868b04b6 0x1c6c213842909e2 0x1ef41c886c30392))))))) (q (q (q (q (q (q (w 0x1c1c0d9818f03ea 0x4bc2c685e7024e 0x122c24387bb06ee 0xd0c18a80a10116) (w 0x84193809f0062 0x180c05985e4825f 0xcd42e940b38272 0xee4364871b0166)) (q (w 0x10a4278868b08e6 0x7d436181c9084e 0x49c38381b3031e 0x10ec21c858d0bce) (w 0xc4193812f091e 0x111c2458487062a 0x28404f808b0206 0x1d2441940b38042))) (q (q (w 0x2ce01081030166 0x1eec21b82050d79 0xc8c3b185b707e2 0x40c1a18327064a) (w 0xc3c01080b30922 0x123c04187da824f 0x1efa093c0b3024e 0xbec3a480b3114a)) (q (w 0x8408181270692 0x2ce01081030712 0x3a2081c48b0f69 0x12e2074c0b3049a) (w 0x49e05980210682 0x93409c87691061 0xd2c010412f8166 0x8417a852483a7)))) (q (q (q (w 0xe7c3a0848483c7 0x2cc00e86d3085e 0x3a430241e78042 0x1dec397812f0c1e) (w 0x93424584870272 0x74039880b0166 0x6cc0e540e9812e 0x121c374854d09f2)) (q (w 0x4e4059824d0916 0x816149822e83d3 0x2cc1a283358da6 0x15c3c9433f8042) (w 0x4d406686830086 0x141c2968385018e 0xb8c22783210a02 0x108c1ed82bd05d2))) (q (q (w 0x13d434586210986 0x16a431184f109e6 0x17a42e586131102 0x22c1268487067e) (w 0xd6c00e809f1016 0x164a021c0210166 0xd140508043066a 0x1b4a021c0210166)) (q (w 0x2cc01083470ee2 0x13bc19084e480af 0xd4c17482e30206 0x181c21183db0c46) (w 0x10c02b86130b52 0x27c405808b055a 0x1832021c01d0042 0x2cc1a28043066a))))) (q (q (q (q (w 0x1c1c3d040438042 0x15e059802104f6 0x210c2c980910205 0x2cc01083150646) (w 0x18a444087f4818f 0xb4417a82eb1086 0x6441ed80c703a6 0x122c02b85cb0c26)) (q (w 0x10c059801d0042 0x1bdc14984ec8087 0x185413a86d300ae 0x10e05980210086) (w 0xf6c17c86b30c45 0x1b4c309860d0c0e 0xd1411782890526 0x10c21f80b30042))) (q (q (w 0xd2c15f822e819b 0x6441ed80c7026b 0x33402b85cb0c26 0x10c059801d0042) (w 0x1b4c19182048087 0x2cc01080430c2a 0xf0418f84248087 0x106c26986b70702)) (q (w 0x15e0d9808b097a 0x15c30781e90b29 0x1a2c27785770116 0x1a9c279862109e2) (w 0x74405862309ea 0xab401080a1013e 0x4e42c440578086 0x158c35386e9018f)))) (q (q (q (w 0x934243842108a2 0x4bc2d540cd8166 0x7440580cd0b2a 0x4bc210860e83a7) (w 0x202c04683090206 0x210c10080670062 0xc5411983230e0e 0x10c059801d0042)) (q (w 0x8442080cc80cf 0x740f1880a819b 0x40c06685d88207 0x8bc14988430bba) (w 0x15c059802100ce 0x6ac02840678086 0xef428384b3029e 0xe0c2248403077e))) (q (q (w 0x13c427a877b0d4e 0x20c4174813905c6 0x2842d685970846 0x122c243808b013e) (w 0xfe4059824d0042 0x742e781910c22 0x19e03385de80a3 0x202c074808d0611)) (q (w 0x80409380630062 0xc5419187071086 0x4d4059801d0042 0x2cc01080570063) (w 0x15e033843f0086 0x2cc01080510061 0x185c033843f0086 0xe6c150403180ae)))))) (q (q (q (q (q (w 0xc4193822f0526 0x7b2018c0b30042 0x98c0ec86f70526 0xc4059802104d2) (w 0xc9c39b87068063 0x10e21d80210166 0x10c1a5843b09d9 0xd2a028c02105e6)) (q (w 0x8417980578102 0x1242033c0310086 0x1c1403382cd06ce 0x14414986d3086e) (w 0xbcc21d80b30e6e 0x1192028c0210062 0x2a40d387af072e 0x211423e816d036a))) (q (q (w 0x19c32a8777046a 0x10c0f1805103ce 0x84018843b05e6 0x7ba018c0b3003a) (w 0x210c38d858d0366 0x9342f985e70da6 0xc9c05983150062 0xc8c33780210646)) (q (w 0x10e05980210466 0x176a028c0311065 0x84059805104de 0x9c40e985d880cf) (w 0x19c059802100a2 0x33601885d30cd6 0x98c066809f0e05 0x10c01080b300a2)))) (q (q (q (w 0x1c242ce40cd8bbe 0x13cc31085dd090e 0x27c40581830ba6 0x107c152834b0116) (w 0x19c066856d0cfe 0x144131826f04e2 0x2cc00e80210086 0x7a42ec40318062)) (q (w 0x176c2ef808b0b12 0x1ab2021c27104de 0x10c01040678a62 0xc2021c0510166) (w 0x10c059802100ce 0x9a43bb404380a2 0xc4059826304de 0x10c0288021064e))) (q (q (w 0x80403681268063 0x20cc05980210e0e 0x1463cc80308087 0x4c407a80750089) (w 0xdc41ae83c502ee 0x138426d804d06aa 0x130c1168693089e 0xba427185770c42)) (q (w 0x13d406080d705c6 0x10843fa84ef09e6 0x16fc2c481b30e52 0x93424584870bba) (w 0xab4018839d0166 0x22c00e880b1066 0x1162ef80210142 0xd2c168808d08dd))))) (q (q (q (q (w 0x202c0218021008a 0x51a022c59d003a 0x13b402881b70526 0xbcc21d834b0e6e) (w 0x11441980210166 0x1fbc1ab40438086 0x9bc13180310666 0x10e05980210086)) (q (w 0x1c164404583c6 0xbd40318115061a 0x11602180450042 0x1e403e816700a5) (w 0xd2c383820b00be 0xc4059879d0e66 0x1140108043013e 0x841fb80b28087))) (q (q (w 0x3e41d940458086 0xa140a38235076a 0xe6c32a86fd0fce 0x11405080b310a6) (w 0x840218031064e 0x1eac3a2808106ae 0x10c0188327008a 0x20940da40518042)) (q (w 0x12fc1e588a10866 0x18e01880430dae 0x13d435380c70805 0x93424385db0306) (w 0x18c050808b0166 0xee40218021064e 0x2cc03188530dba 0x202c392843f0142)))) (q (q (q (w 0x114028801d0876 0x20cc0108043064e 0x1cac42f834a803b 0xc9c00e809f03c6) (w 0x7601880430042 0x340a5811b0461 0x20c0da876f0156 0x1f6431b834b0e16)) (q (w 0x87419386a90cfe 0x741f6826f04e2 0x8405980310086 0x860468580803b) (w 0x18aa018c08d0b39 0x26c2c54043803a 0x25c2c740458bc6 0x199a028c08f0b46))) (q (q (w 0x9f43f9406386f2 0x1d60a0875080cf 0x23e1e583e30f11 0x71a059c0ab0369) (w 0x6f426c40c1825a 0x9f4050834e818f 0x35e1e58844819b 0xcf2074c01d0569)) (q (w 0x7419c40f5803a 0x49e00e833a8207 0xae2097c01d066d 0x7415d4135803a) (w 0x5b600e82b6828f 0x8fa0c1c01d0c9d 0x7411e41b3803a 0x74e00e8240836f)))))))) (q (q (q (q (q (q (q (w 0x1c820f1c01d0e45 0x740ba41e7803a 0x7a600e862c82eb 0x13420f6c01d0a09) (w 0x742bd41ef803a 0x81600e873c8403 0x1232105c01d0afd 0x7410a422f803a)) (q (w 0x8c600e878e842b 0x142a119c01d0f19 0x74318423d803a 0x90600e8640847f) (w 0x1f2213ec01d0c65 0x743174285803a 0xad600e86348543 0x147a15bc01d0ad5))) (q (q (w 0x7404942b9803a 0xaee00e84928127 0x15d215ec01d0a4d 0x7411042bf803a) (w 0xb8e00e84dc8443 0x219a174c01d1109 0x7444942f9803a 0xc7e00e86ca8613)) (q (w 0x1b62190c01d0e7d 0x7443c4323803a 0xcde00e83fc866b 0x104a00ec01d0a8d) (w 0xce636987a30ea6 0x1d0a19dc51b0269 0xcf61f3826f114a 0xd3a19fc00d0a9d)))) (q (q (q (w 0x8b42014237846e 0x9742908541024e 0x9760388808845b 0x119423183930fbd) (w 0x2de06980b68687 0xe1a1a2c3d51035 0x198409743478196 0x4be24e82d90416)) (q (w 0x14e1a5805300f1 0x6ca17cc1bd05f1 0x6ce12b80f50d32 0x6da1aac3f30f4d) (w 0x12642ef435d849a 0x11c08887ca86cf 0x11e10e8585076e 0xf5422f81b9015d))) (q (q (w 0x4461b386d10726 0x6e625284a30bfd 0xdae0dc867f0c71 0x21521b7c6fb06ce) (w 0x5ec0d3839f015a 0x118c03b871f06b2 0x22440dc8671085e 0x1d8c2b883670fba)) (q (w 0x6e203bc36f0df6 0x5ee03b82f30df6 0x1212089c1131039 0x51405683450cfa) (w 0x103c205838f0226 0x7ac44a844d07a6 0xf9c2a4867903b2 0x15c413782eb05e2))))) (q (q (q (q (w 0xd9c03b817b0d3e 0x15c41ee854280ef 0x1dc21f843b0d3e 0x127c2ee407786ce) (w 0x1a7c2a185708227 0x52c357414586ce 0x12942fe417b8156 0xe54069884c834f)) (q (w 0xdbe0b280ae85d7 0xdba1a2c367068a 0x120438f846303c2 0xdbe1b3842f0652) (w 0x1a1c368839308e9 0x444175846486e3 0x1efc10b81d90726 0xd9c2a1850906e2))) (q (q (w 0xd9c1b7836b06de 0x3940bd81b48223 0x8741e88481076e 0x7643bb8779085e) (w 0xc9c1a486ab04d2 0x1b7c24783670372 0x3960a280770222 0xd9c07285430cd1)) (q (w 0xe54175846681cb 0x5ac18882aa8223 0x15c418081b8828b 0xf9c0ea836882d7) (w 0x81c1a6820302d6 0x5ee0728367064e 0xf9c1b384550901 0x3940bd869f02d6)))) (q (q (q (w 0x20a435c846084d3 0xc3c13442ab887a 0xf9c175834484d3 0x1fc2d842eb8d3e) (w 0xaac17587310076 0x1a7c0d3826908ee 0x1a9408f821102f6 0x83420583d50772)) (q (w 0x5ac1f3863d003e 0x81c177836703aa 0xf9c12180e50406 0x3940ea820302d6) (w 0x44c17d866880ff 0x85c03f80e503b2 0x1a1c3e986e682d7 0xd9c03f80e500ee))) (q (q (w 0x128c2ed407782d6 0x19a442e807680ff 0x9cc13881b881cb 0xc9c334407780ee) (w 0x1de03b836701ca 0xa74072c7ed043d 0x1dc072836682d7 0x39633482750682)) (q (w 0x3920bdc6d30cd1 0x5aa072c17b053a 0x1dc1b381d70546 0x69e19387a482f7) (w 0x1dc33483670dee 0x81e19787f08373 0xd9c10387ed0371 0xd9a0dcc66902f6)))))) (q (q (q (q (q (w 0xbcc0bd8077034e 0xce203bc6690372 0x120c3d884590df2 0xd9c1e9832f0d8a) (w 0x5ec33481b900ee 0x116433c86d680ef 0x3941b380770cae 0x1fc33481b90602)) (q (w 0x284066838a80ef 0x3963938462819b 0x119a0bdc6630715 0x101c0af41a78e4e) (w 0x69c385415f8726 0x57c19387a3085e 0x19a41b3807707aa 0xcb423e415f80fe))) (q (q (w 0xc9c3d181a7885e 0x1fc334807706ce 0x2ba03bc11302be 0x211c233407f819e) (w 0x44e02186e2819f 0x57e2eb82e30b7d 0x2bc0ec842f0221 0xdc1f3853f03ca)) (q (w 0x1a1c0a288708223 0x10c43ca874303b2 0x4461f3853f0222 0x4420a2c6d10ef1) (w 0xf9c29f814507aa 0x1dc02186cc8223 0x6e61358686828b 0x512103c84f0901)))) (q (q (q (w 0x9bc05781a500a2 0x5940c485af0352 0xf540838207019e 0xf9c402884f08fa) (w 0x1fa0d2c1b904e6 0x115c23e83d50812 0x213c06781650922 0x16c203fc3e70076)) (q (w 0x6e4103807f034a 0x10f43fc407f8222 0x1fe03f85d0819f 0x44620280430a81) (w 0x100a0b2c1990b3d 0x1a9c32641a58272 0x51a0dcc22f0226 0x1dc10541478a36))) (q (q (w 0x85e0968112840f 0x8ba121c077057d 0x10c2bc42698a6a 0x19da135c3bb092a) (w 0x1dc1714271813e 0x19e18180668547 0x85a155c0a30cf2 0x95c07a42178946)) (q (w 0xbae03b804285c7 0x402177c13907b1 0x40633c832d071a 0x7a2180c17106c1) (w 0x1c1c1a5430f8326 0xb4c16b8506865b 0xec24788608673 0x125c18e82a08683))))) (q (q (q (q (w 0x77419d820a868b 0xd8603b823e8677 0x137a1b3c7070e91 0x47c08943698882) (w 0x9a613483a686d7 0x44a1b7c1910bb9 0xf54154437180ee 0x1fb403f42a98152)) (q (w 0x4e009807a86e7 0x1ee10e83ed0c39 0x1f9a1bac43f1121 0x1ba217ec2fd0606) (w 0x155c3384303825a 0x1dc0de820a8707 0xe1644b85fe8417 0x17fa17dc2fb1105))) (q (q (w 0xd1a1c3c4c910d2 0x16409a41fb83f6 0x16141f0438985b6 0x156c40f438b8076) (w 0xf84137826308d2 0x98e32486470716 0x1c2a1c5c06b0c8d 0x192c161814b0166)) (q (w 0x20bc1a083270626 0x12442da811b009e 0x177c1fa803b017a 0x2ce324864704c6) (w 0xeb405584090295 0x20bc2c2834102aa 0x2f4436811b009e 0xfd407187970dc2)))) (q (q (q (w 0xec04480a50076 0x2cc32486470716 0x47410e80e68167 0x1bc401d83f5017a) (w 0xec044813b0092 0xfd405985a100d6 0x174432386490076 0x38e137889c8167)) (q (w 0x1e8a09dc32b0fc5 0x10420a5c3270dee 0x10bc438426387d2 0xb6408142c383aa) (w 0x98e1ca82628683 0x2274152839b0c75 0x4b42ed42a58696 0x976221825c8717))) (q (q (w 0x1fc21c6c3f50d21 0x128c063438f8656 0x6fe0df8642818f 0x2ca171c4a105c5) (w 0x128411641238246 0x4260de8108845b 0x2ca1cac49f10fd 0xf9408043978912)) (q (w 0xbf618282fc8203 0x1dea190c4970641 0x129419b43998946 0x11e1f68046866f) (w 0x72a00ec49f0039 0x126c18441cb80ee 0x6ce25081b28613 0xcd21cdc19f0f6d))))))) (q (q (q (q (q (q (w 0x225441143358942 0x7ae3ae841703d6 0x5aa0a5c2930295 0x5ae44e879f04ea) (w 0x17721cfc23f0ba9 0x6e21d3c59d0332 0xdbc2df43a98272 0xec619a861286df)) (q (w 0x167c2f5888b07ad 0x3a21d9c5e50bd2 0x22242f443b583ba 0x254048858e876f) (w 0xefe12b85da877b 0x8f2131c13f04c5 0x1a241da4225844a 0x16e415f423d85c6))) (q (q (w 0x6240378180857f 0x19c38343c58886 0x108413540a38146 0xcf619e867a84d7) (w 0x1e21e9c3790a1d 0xd4203cc07d02ce 0x4fc380407d849a 0x59e12d81a4827f)) (q (w 0x6962f583b10c01 0xd46300809b0b29 0x88e111822b0741 0x17621d8c0950b45) (w 0x20f42e440c38186 0xf6616c823e87af 0x74a1edc07703dd 0x26411f43dd8a26)))) (q (q (q (w 0x22c41a409984b2 0xfde2dc8112847f 0xe405e882f015d 0x46c21e80b707ea) (w 0x2de1fa8039017a 0x2dc0cf833f0edd 0x2f41fa804f087a 0xe2c08940398072)) (q (w 0x6242d880b780ee 0x21bc42887548227 0xe4089843d00d6 0x5b201cc2390166) (w 0xf9c40241138a36 0x41201cc8130072 0x4160e681c9023e 0x169a01cc23f0071))) (q (q (w 0x1c4167419f87ea 0xcfe1f687e4859f 0x1bd2033c0670659 0x6e4049432d8156) (w 0x11b20dcc12d037a 0x141c21581e90536 0x15a427781c70afa 0x150420083810086)) (q (w 0x1942a240438086 0xff6179834e8703 0x1dca203c5a50bf5 0x27c40c4417806a) (w 0x215c383889a8837 0xc9441387068847 0x8dc1a643258ec2 0x7f422582c6846f))))) (q (q (q (q (w 0x8ac26640cb8196 0xb1e1f488168457 0xd12212c19302ed 0x23c06b442984ae) (w 0x68c21e8180811f 0x5760ae83688303 0x2f4435816302f9 0x34124406580ca)) (q (w 0x87434641638236 0x58e1f4816286d3 0xb7e0cc82df0039 0x107218fc077063d) (w 0x129c27f8151051a 0xf2429e85370a72 0x6407880c907f6 0x218c087822103ee))) (q (q (w 0x8bc29581ef0976 0x9a411382050aa2 0x4ac2c140c986a6 0x43e24e80f481e3) (w 0x38c0bd832702d5 0xf9c137824681c7 0x5ae3c4884482a3 0x19a0f7c327097d)) (q (w 0x1dc0604067860a 0x44603b81108183 0x73a0e6c0770399 0x1dc0e341cf80ee) (w 0x3d603b80f4838f 0x1142081c0770205 0x1dc22941f780ee 0x89e03b844e8443)))) (q (q (q (w 0x1002123c0770805 0x1dc093426980ee 0xa3603b8470824f 0x10120e4c0770391) (w 0x1dc0f143c980ee 0xfee03b871c83c7 0x7a20bac07702e9 0x1dc10041e980ee)) (q (w 0x81603b82048403 0x9f2117c077045d 0x1dc142427d80ee 0xa8603b82a0850b) (w 0xb72200c0770d61 0x1dc43b42dd80ee 0xc8e03b83228807 0xcea0afc07702bd))) (q (q (w 0x1dc1a0433b80ee 0xe7e03b839e8683 0xea215fc077057d 0x1dc1e943a980ee) (w 0x59e03b816687a7 0xdaa187c077061d 0x1dc1fb436b80ee 0x6e603b81b887ef)) (q (w 0x412021c0770085 0x1dc04c410580ee 0xf6603b83d88133 0x55203bc0770191) (w 0x64425440c9819e 0x10160c78144819f 0xe8a215c24d024d 0x175a1a9c22f06a6)))))) (q (q (q (q (q (w 0x218a1d1c5d904fa 0x7ec134443186f2 0x2ac1cd41fb848e 0x175c44385be84d3) (w 0x156414c439b8bb2 0xfee12b83fa8867 0x176c2ea83350ba1 0x10de38b87be886b)) (q (w 0x71e0e382eb09dd 0x161c04680a30b35 0x112604a85c50122 0xe4c24787fd0825) (w 0x3f41ea868708f6 0x624082444b88fe 0x123c27e80ff08ca 0xa8412686c90826))) (q (q (w 0x13e41c980a9015a 0xc6c1b540a987b6 0xf543648413091e 0x9415140ad8726) (w 0x47c09e85b101ff 0x16c40c48400820b 0x5ac14183e908ca 0x2b413c858f020a)) (q (w 0xca403f80a90bf6 0x1b441c984790656 0xc54193844b0d0e 0x6ec1ed84f907aa) (w 0x168c0c7836a80ff 0x186c17f81030826 0xe4c195807f05a2 0xf5418a83270d0e)))) (q (q (q (w 0x1fe0dd82eb0a42 0x1fa054c27f0f9d 0x1a1c1c980a9077a 0x1fe2b2832707aa) (w 0x218c0a281710831 0x14a42eb85d90186 0xef40dd82010aa6 0x1e8c1bb841f0286)) (q (w 0x1df407c8357074a 0x10bc1ea84830352 0x2a603f81e108b2 0x2a41f4839b0b61) (w 0x804294816f06ee 0x3e41ab83a50376 0x1fc1ea84830efa 0x162409582428153))) (q (q (w 0x1b4c1f483bd0b62 0x2a4209840d04f2 0x7840d480fd085e 0x6ec1ea807f0906) (w 0x25407185d480ff 0x5bc1b781450116 0x1fc43981a90376 0x2a604a85d480ff)) (q (w 0x156429783010531 0x62c0c684cb0966 0x3e609287c4815b 0xec207ec2d90611) (w 0xc9c1de4103811a 0x4f622d867c820b 0x81a0a1c1910391 0xeec1a94147828e))))) (q (q (q (q (w 0x5c621e87dc82d7 0x19fc0f0c30b0691 0xa7402b42798526 0x9e202bc67f053e) (w 0xb04162834f010a 0x1c640f0408580ae 0x15c04280370016 0xa540ea874e8017)) (q (w 0x146c0b682d10bde 0x1b402f85d3040e 0x92c44f848f07e2 0xa2402a82390166) (w 0x2e04383110016 0x76c16281470ba5 0x15411c80b30016 0x164212400b8512))) (q (q (w 0x1ad4005837480af 0x47c0d4808e810b 0x21e0c881cd0286 0x3520b6c09f0845) (w 0x3ac25641e18f0e 0x9e603d86e68497 0x754193879b0f45 0xa0e194877684ff)) (q (w 0x203214ac24f024d 0x16fa14cc3ed006e 0xa7632481bb082e 0xa7e01780bd102d) (w 0x148407a82590b12 0x6ec2df80b30a32 0x16fa160c64907d2 0x19241f481bb053e)))) (q (q (q (w 0x131c3ab80a4853f 0x162409180230002 0x3a409a828f053e 0x22c0dd85d50582) (w 0x48e05985d703ba 0x196c2ef84d5096d 0x6dc10a82110466 0xe7432483e90166)) (q (w 0x6a43fb84d4826b 0x18840fbc1cf03ee 0x85628a851109f2 0x4d412882550515) (w 0x4d605984b10a1a 0xc4c2ef84d5107d 0x8c0e982110cb6 0xfa40598289026a))) (q (q (w 0x15740fb40238c92 0x4d628e851909f2 0x4d4074828f0045 0x47c2ee83a7042a) (w 0x151408d804f087a 0xfa40dd85bf017a 0xd5c04580810c92 0x162405985d703ba)) (q (w 0x20c091809f0142 0x88431286668047 0x2cc2ee83a706f2 0x844144815a8103) (w 0x73c0db80e909aa 0x150427c86970a32 0x6da041c0b30a9a 0x6a410881cf0efe)))))))))) (q (q (q (q (w 0xc9c0d384830f7e 0x1ba41dc85df0166 0x7741568083048e 0x2cc12d81390bae) (w 0x10f43fd85d90bb6 0x20e32481bb0b7e 0x16fc324843d0f2d 0x20404181890376)) (q (w 0x22c050809f0b12 0xa7401185db0bae 0xf403980a48103 0x1304263802900ba) (w 0xa3c00c84ab0002 0x8f40d9839707f6 0x8c2ed80810baa 0x6ec0de80b303ba))) (q (q (w 0x62eb829d0116 0x152a00cc41b022d 0x174c0008019087a 0x6ec2df829d0d36) (w 0x6840dd85bf00d6 0x632481bb0b7e 0x43a00cc4070be1 0xf642f5402385b2)) (q (w 0x410340298002 0x17600083da807b 0x3d2040c00105d5 0x41b0408385b6) (w 0x3a600081748167 0x81207ac0010689 0x4202410f8002 0x4d600081e28247)))) (w 0x15e00080b500ad 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,63),(4,9150666051479267893455),(5,14161666199),(8,370242004494155684002153376731147054227470),(9,7969898764532966408340),(12,8486511197880870289497),(14,76472675203001665087537184),(16,10201727009),(17,12987052816778589241376),(20,74961001311562375147143200),(24,1245217),(28,16711803063),(30,428),(31,1666400589724663858),(32,12987016787981905813536),(33,2535600816102105108160787746521128),(34,1008919575892967457),(35,71032730767543314557501601),(38,13652112894997371207764),(39,1071985365920039054),(40,123155504037921),(41,68010047157498637729317000),(43,93696215596118192817561625),(46,432),(49,13577348635934461648913),(50,9335043394382406738073),(51,1121520013012050065),(58,1085494517279613073),(59,2515288694123937369229563317796902),(60,7969808679346279465096),(61,129206509445262),(62,1013430876934242385),(63,139104395567159),(64,413),(65,12986944724889504055321),(66,127008090284239),(67,792358098593123057195790295072),(71,1139543212648005808),(73,4464548963385447268384),(76,3579064710501731868689),(81,15100747921),(83,222104838832168),(84,1835041),(86,61484056214735868069710193856604463148),(89,53332220182560),(91,1080897999187861536),(92,15100993681),(93,1071983720075288745),(96,11806425148020893351983),(97,15705358435),(98,3416427),(99,1441214007192444960),(100,1139547609419407539),(101,4132543599405718667321),(102,139103322177681),(103,4612231004563995811872),(104,8781704118167319969958),(106,74962293218737005958660296),(107,1139543212648104124),(110,3947837444795876573202),(111,1918668573440794230794),(113,139104395993248),(114,9187586568370605498540),(116,30790016974870),(118,13577348635934797389872),(120,684626311486234648),(122,68725986951200),(124,59485386977857125768472550465236992038),(125,1071985919098699950),(126,36574175471427284665614392),(127,3800385093794521276433),(128,9335137995815923720368),(129,15033630753),(130,139103053152289),(132,1360149213027319846),(135,416),(136,508963937866727472),(137,1932092624492707862),(138,123705327009934),(139,136354475982937),(140,8781704118167319969959),(145,32989040082969),(147,1585320401323032608),(148,13577348635934796931113),(151,4464548965584940433470),(154,53332488683552),(157,139102583906509),(158,134704738541748),(159,9335137998015349252265),(161,11806461176817912307744),(162,34088887451680),(163,391858252256100374),(164,75264709168105197135397064),(165,9335137992516717666508),(168,1085491219147604110),(174,8523229028602338467990),(175,1035927973074952206),(177,8892267506061763010702),(178,927825094242844729),(179,1657386792527716369),(181,4612194984016065577002),(182,16175079577),(184,76473745650164371560243383),(189,1139543211977146528),(191,1107986675685294246),(192,1121496924475826326),(193,1020099166546597742856253079584),(195,135252212498582),(207,113811735838895),(208,15503646895),(210,614090803299794646622169186336),(219,1504246261309063238),(220,4464621025927287398432),(223,11142297321521979711530),(227,34088887451696),(228,1441185969646010400),(229,1441185969645944864),(230,1441185969377509408),(232,220457719136328),(239,584378731421040985658298343599),(240,74962293218737005958660295),(242,132505044328590),(243,563016479780880440),(244,544999332492329016),(245,74357719596934553157664975),(246,37783396497502685851615294),(247,1139543212648308917),(253,7464223873909382567510261274902572),(255,136905372786914),(256,3440702),(260,9187586557923097313433),(261,3506223),(267,508940846511808544),(269,1139541563380875469),(271,1053963273178300620),(273,1630361895557537869),(274,6774587279018611141592577993146438),(275,1693419988130267192),(277,37480722275687667310362664),(278,15200626076826045120544),(279,3473470),(280,15090940898555722252306),(281,1504253408134668358),(283,8892402623948336267424),(287,13893034017),(288,4612194984016132833342),(289,34088887386144),(291,1657386792527724592),(293,3910984491793882873866),(302,118761685901495),(305,1121528812326477993),(307,11806425144171730042905),(308,9335174029561080242357),(309,4612231016111887859772),(310,116562259992721),(312,139103322103961),(316,9335110962672079290510),(318,481941789675601958),(319,1139543212648308937),(320,132506252443793),(321,76473745650166570382098632),(322,63778251751486),(325,391858802414649354),(326,1711436585662906428),(328,132506923581645),(330,12986944727638216384544),(332,1108014715379507350),(336,436899746759032864),(337,463901001410535438),(338,1139545411000434848),(339,623997044508981743849622405320),(340,76473708761184222754242733),(341,139103321661585),(346,4464634545523806371902),(347,563016480049315900),(348,66524144861216),(349,4464548965584470523936),(350,4612194984014522073136),(351,8855220860884745682976),(353,139104932765884),(355,1085463728604979342),(359,1108003719927685303),(362,1824024375511933004),(366,871585959134056316421513338912),(367,76472675203001115331526681),(369,12987016787981637378080),(372,544997681010171936),(375,13577366650333239713809),(380,62126433886240),(381,9335174032859279827128),(382,1139539913442271385),(383,136903761952921),(385,13577366650333239574575),(388,4464621029226359275576),(391,4464634531777159290905),(395,224306882388040),(399,544992735422562360),(400,563003285641347104),(401,30789479956497),(402,136905372737696),(406,131953543487632),(408,114363102445743),(409,9298240006267967496396),(410,4169401058206027333664),(411,36574175444400737421295648),(412,1837521980254511180),(413,3800425643785434152982),(414,9187564039926571458760),(415,15772287183),(416,12987052816778924843040),(417,75264709154581202838585528),(419,36271648864101102483046444),(424,1117015862554853409),(425,486447590540820522),(426,16711999663),(430,1504317179809054790),(433,108202698242195238399959087),(434,132506252452049),(435,1121520016703488200),(436,1071985918360543407),(438,74962256293718160435437736),(439,16644489273),(440,34088618950688),(441,9335174030111171772494),(448,135252212572313),(449,1139547610023583904),(450,8855446079355061403737),(451,1080987069696835665),(452,12618009843414642122777),(453,16106528815),(454,113811266068650),(455,139104865886413),(458,11806461176816637050897),(460,34155991687202664580775968),(461,13208922725544895512623),(463,1008854700411830304),(465,1053968761340018726),(466,1139543212648317098),(467,16644243513),(468,36574175408367542355623953),(471,9335137998015013699756),(473,5030631862445306618670890688569376),(474,12618036865563303231567),(475,8855473096552094556231),(478,15033565217),(479,131947905556559),(482,118209782366265),(483,61147003124512628533347499552801423432),(484,1657386792259289136),(489,299615645461887276137289482254),(491,1053968768856514614),(492,4464548962835691454496),(494,1932087675817869326),(495,1085498363892015185),(496,128656753483951),(507,8855220860884745650208),(510,1121520016703488160),(511,1630361895557636173),(513,13873068568094002020408),(532,4612194978516896825376),(533,1585381974309830688),(534,9187564047074537840816),(536,13208413754460539248678),(537,120906233110589793607516210),(538,8855446074952719515680),(539,120960843432138),(548,12214255649),(599,27179237386),(601,224853617901608),(602,1630433364417462346),(605,3547439),(610,3514641),(613,220455571390504),(615,15503655095),(618,2064445),(621,3187027),(627,3449143),(628,3547447),(629,3350841),(635,2892097),(636,3547457),(637,135254427492562),(638,98967926169768),(640,222656742391880),(641,74962256262186359060938784),(643,224306009833544),(649,3514703),(653,3514711),(658,123709823844505),(660,3449191),(665,118209245290641),(669,200666509836360),(681,3449203),(691,9335151511563212128465),(706,129206576603278),(716,1711436585126035516),(730,14429905071),(780,100949475365906288218857546),(787,131951059410991),(802,1441214006924009504),(805,132506923573455),(808,123706803404945),(809,1396182408629731366),(811,1139543212648366288),(813,9335137999664885547210),(814,1013428677307007121),(815,15503909039),(816,3514721),(818,96217536315537),(822,3099395317540793450536),(834,968375087236792470),(839,123709890855112),(841,213310893555784),(842,16510476463),(846,4888650045273050160963861608857632),(848,13208413754460270542886),(849,2007219),(851,3481969),(855,1112502920971419823),(861,13208332681418425950255),(865,37783211921947516931080224),(868,9187564047075276095689),(875,1139544862318485724),(879,16712130787),(886,968389380955103382),(887,135254360342695),(888,114363102478511),(889,114363102478503),(891,123709622509772),(892,12685050033),(895,136904298930380),(899,15101305032),(901,139104597319868),(902,123709555318944),(903,9150598488137598763160),(917,1139547060267384985),(918,13356005721448725102666),(921,123709622419609),(923,1135044011805515977),(924,9335124487216131858637),(929,130855844045002),(931,13577312604388260962351),(933,1107986675685277863),(940,136904298914002),(941,74961702814824861019668632),(946,14020088512500718198876),(947,203426093613138),(949,16175128759),(950,12282232977),(951,129206509420686),(953,12282232974),(956,1139547610761756872),(961,1892535),(965,9076770979995400462489),(972,15772475607),(974,129207717511373),(976,1085491220020125856),(980,16712032487),(982,136905372819671),(983,15503917271),(984,1139544862318362829),(985,135255433863318),(988,136903762043084),(990,9298280544712934490313),(993,9076626847212990808115),(994,7261399777570449922909246547361830),(995,120960642089035),(998,1062978719843696715),(1003,932356186829086862),(1008,112443752373287389384835154),(1012,129207784562862),(1013,3173218325932796346439),(1018,37783396371373855517114400),(1021,16510705839),(1023,1139547610023592096),(1024,16712057047),(1025,11745362073),(1027,100616052613262),(1029,136351656902713),(1030,9076870059187806322830),(1031,11806479223652149010464),(1032,13429788193594314203180),(1034,1071966124466585742),(1036,136353804386393),(1040,130853696299178),(1044,16510754991),(1045,1040432681274695830),(1046,1253521),(1047,1071952930192801934),(1052,1108013067185733798),(1057,123709286916241),(1060,136905372819639),(1061,1121520016233693344),(1064,1108020210857074838),(1068,1013428127618662560),(1073,1612347497450889254),(1077,828762948831068310),(1079,16510279846),(1082,2250736989464842010634),(1085,139104932864153),(1093,9150512885652569923662),(1094,136349643186265),(1102,139103322112160),(1104,9335169526511544582318),(1105,9335137998015013822638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394387,get4 s2394387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x56e42c832f0699 0x4320bac0010a05 0x4085410d8002 0x69e00081cc8217) (w 0x5da0d9c0010395 0x40e441778002 0x60e00081828377 0x5e20b9c00102e5)) (q (w 0x40f341798002 0x72600081e8837b 0x8020e5c00103d9 0x411741cd8002) (w 0x74e000869c839f 0x203a0f1c0010d85 0x43fa41e78002 0x7b6000824083d3))) (q (q (w 0xa120fbc00104f9 0x415042018002 0x81e00082b4840b 0x24a10ac001056d) (w 0x415d40938002 0x8be00082bc8443 0xc2211ec0010485 0x418f42418002)) (q (w 0x94600083208487 0xcd212ac0010731 0x419b427d8002 0x76000801c850b) (w 0xdc2097c001025d 0x41ca428f8002 0xa7e000833a853b 0x692150c001073d)))) (q (q (q (w 0x415f41a58002 0x5160008144856b 0xc3a15bc0010751 0x410b42bb8002) (w 0xaf600083f6842f 0x10a088c0010221 0x404c40438002 0xafe00084288133)) (q (w 0x1da160c00105bd 0x41ec40778002 0x9ae000826a858b 0x50a060c0010181) (w 0x407e41438002 0x5ae000816a81fb 0x51a067c001019d 0x421a41478002))) (q (q (w 0xb7e000835285b7 0x71a175c0010745 0x405b41c78002 0x60008086816f) (w 0xb3a043c1690279 0x464068413d8886 0x5a622087b28233 0x42a0f1c31d03c5)) (q (w 0xce2085c12b004a 0x16c15882310466 0xf420a81128463 0x64c02c82bb01d2) (w 0xb601682c681d3 0x46c43580d3015d 0x44c328832c8227 0xfbc01a811b105e))))) (q (q (q (q (w 0x80c0074193817a 0x80e1a7875b041e 0xeac06a820d0815 0x52106c349086e) (w 0x9ec0f9800f02da 0xb4055811d041a 0x61c221843d02d2 0xfbc41781130c96)) (q (w 0x3e0c980bd006a 0x1ccc0be81610025 0x8f2009c0bd033a 0x135400982030116) (w 0x7bc00783650e0e 0x61c21e84430f3a 0x47c41781130326 0x2f41f780350236))) (q (q (w 0x1c4406400f80d6 0x5603b82de8027 0xb60ee83dd0079 0xb8c0ac81fd068d) (w 0x13bc29081b3034e 0x1de0ae882a80e3 0x1c200ec3150039 0x1c61e4824701e6)) (q (w 0xef2029c2f500a5 0x14c1de40ab8056 0x22c03680030056 0x1e417a80aa80a7) (w 0xc036808b00a6 0x164404d85fa8007 0x22c001808880a7 0x22c044400380da)))) (q (q (q (w 0x90c04b859480f3 0x167417983771016 0xac00280511072 0x1ebc168800300f2) (w 0x1e0c036843f03e2 0xb24186834a80f3 0x110c0c3409780da 0x1400f806d02be)) (q (w 0x1e8431380350b62 0xd42d882f10e0e 0x1440458007012e 0x22403c80030056) (w 0x16c2001c06d0116 0x34c27e4005809e 0x172003c11b023a 0x110c3c5402b89f2))) (q (q (w 0x1b60a085b0809f 0x2e01d800b0111 0x1e605983df0485 0x74a00ec01d0269) (w 0x98c2d84097849a 0x2ae05d836c8137 0x95c16982d70449 0xb6c30c81dd0082)) (q (w 0x2ee2ed85d70ba2 0x34e2f2827d0c0d 0x51a089c11705b5 0x1c415411d8516) (w 0x4361c5810c800f 0x1e05f8077000d 0x177a03bc069030d 0x5062ee836f037a)))))) (q (q (q (q (q (w 0x16c203bc0771115 0x9840c141478ff6 0x2142e9415d8272 0x1752042c2d105b2) (w 0x57e2ee836f050a 0x49a003c3f3000d 0x852093c24f0632 0x5862ef84d5063a)) (q (w 0x167a0b4c4af09ad 0x174a0bec1990702 0x1de2f582d900ee 0x2fc03b817d0509) (w 0x1de22085eb0bd2 0x16c2055c0ab0b61 0x159c44e40bf87e6 0x38e19380e3054a))) (q (q (w 0x17642ed826b0bbd 0xac000417d8bba 0xa520c1c5dd0057 0x29c2598501062e) (w 0x110c00941938356 0xb8417283c68027 0xffc3f5419d8a82 0xb14110829705ca)) (q (w 0x8e4126826d0166 0xc9c0a5821e8167 0x3cc115414b871e 0x65c0e080ed0792) (w 0x6d2076c379032a 0xf8c06b86f90552 0x1f0a06bc27f03de 0xa24350803f0162)))) (q (q (q (w 0x110c02782cb03b6 0x29c16a85d300d2 0xe9c0cb83c10786 0x72c0f3818906de) (w 0x15742948553044e 0x7341bc82d109de 0x175c2ed82070102 0xb8429d404f8842)) (q (w 0x4d411181f91022 0xfa42d84069840a 0x79412680d4814f 0x16c206ac3e70046) (w 0x93419f40f387c2 0x67c2d841358046 0x9f40ce8220832f 0xaac2ef419d8102))) (q (q (w 0x7620cfc5890b3a 0x4dc0d341b3885e 0x69e1df85d0826f 0x1fea09bc18d026d) (w 0x197c2d841b5887a 0xebc07b808e837b 0x13ea047c8a3074a 0x1ef207bc29305da)) (q (w 0xd542d841c185ee 0x1504038823c8397 0xf4407240718102 0x7643bc842f0586) (w 0xa243b340e58436 0x52621d84fb0292 0x16720e9c7fb0fd1 0x20543eb40e981d2))))) (q (q (q (q (w 0xcc0b141e587ea 0x5ac00a403384e6 0xdf40a9814f01ba 0x2d41cd817905d6) (w 0x139c2ec85bf0bae 0x9e200ac1cd0a52 0x2e10e800b0076 0x16242ed826102e9)) (q (w 0x5e644682da82eb 0x1f820f3c43b09f5 0x117c144837703da 0x79e21d844703ce) (w 0x15640f3841f0099 0x7d434981d109b6 0xb4414d83ff0292 0x30c16d81a70082))) (q (q (w 0x154c01e86610bb6 0xab408780c5039a 0x8cc109811c809b 0x186402082d70462) (w 0x176c16d81a703ba 0xf433085130bae 0x11141b487e8823b 0xa1a0a4c3ed06ae)) (q (w 0xee01d86f100f6 0xeb419982350de1 0x8741f6807b8fd2 0xee10e803a83a3) (w 0x9420f3c6950b61 0x2620f6c5df111a 0x16742c485d1111a 0x174412c80f48133)))) (q (q (q (w 0xd8a0f8c5df0b12 0x175c2ee85d106f2 0x189c07f41f38bb6 0x1f3207fc5d10b12) (w 0x3a42ee41f58772 0x16c2074c5d31032 0x2f42d841f987de 0xd601a85b0817b)) (q (w 0x16c208dc11b0b61 0xfd42d8402f805e 0x3ee08380fa83fb 0x16c2101c8030b61) (w 0xcc42d842078d5e 0x83e32885b0841b 0x16c208cc1190b61 0x41c45041df83be))) (q (q (w 0x85608387e88427 0x16c2047c107011d 0x1d42d8421b9052 0x87e1c685b080eb) (w 0x16c2110c8210b61 0x19942d842238a66 0x89e08382b4844b 0x16c2083c1070579)) (q (w 0x1942d841a18342 0x58e0b185b080cb 0x16c2068c0d10b61 0x16d42d8400f801e) (w 0x2e00585b08457 0x16c209fc13f0b61 0x1c2d840338066 0x7960f285b0800f))))))) (q (q (q (q (q (q (w 0x16c203bc0770b61 0xec2d841b5836a 0x8c600185d28077 0x118a119c445028d) (w 0x1c320d9c3910366 0x8c40ce4235860a 0x5240e9419d81fa 0x3f42ed414986ae)) (q (w 0x52207ec5d50bae 0x6742e8414982de 0x17542eb85db034e 0x524234839d0322) (w 0xc0c141498bba 0xd5c109821b088a 0x16220a4c14902de 0x223417481838446))) (q (q (w 0x90411885d302ba 0x175c2ea80fd0102 0x5bc1b785dd0bb6 0xb6404b802281fb) (w 0xc54126812e8047 0x107c1bb86d70cae 0x25e16c81c90486 0x512097c3570429)) (q (w 0x6440a4819d89aa 0x7260c8819c8293 0x80a04ac0950291 0x2542ea41498116) (w 0x96c12a40958bba 0x84e066858883a7 0x176c120813905a2 0x20415c84ef0002)))) (q (q (q (w 0x2540b785d706de 0x91e1ab808e8487 0x722127c09f0405 0x4e40e941c98486) (w 0x176c2e8858906f2 0x5bc11941d38bae 0x7ca119c1c90006 0x73429480e904e2)) (q (w 0x8cc0e482310006 0x7ce1198247012a 0x90e2ef84210805 0x7cc0c880810aba) (w 0x2540b6859c83e7 0x174274805703e6 0x175c0e482310466 0x10ec0a340958bba))) (q (q (w 0x8942ce41c9812a 0x2c40bb805500b2 0x47c09c811b0b12 0x16602e84e9051e) (w 0x1674005809d0075 0x10ec2e98059031e 0x51c36f8739006e 0x2e2ed81f9012a)) (q (w 0x144c04085210175 0x10ec2e9839d007a 0x51c00585d5012a 0x2ee0a481028017) (w 0x1b7c10a400b8016 0xfb404a800b0922 0x6fc00b824a8207 0x85c0ac85d70546))))) (q (q (q (q (w 0x13bc09682f9026e 0x176c02e84bb0102 0x7ce0058149873a 0x3ac070804b02d1) (w 0x6fc0b98177002e 0x4b406080b50546 0x1d1c0fa8618802f 0x6fc06c85d50ba2)) (q (w 0x8c42eb812d06ae 0x12ec04085410bb6 0x2c01e851300ba 0x1622005c10303e6) (w 0xa3c02c8139005e 0x63c43d859c80b3 0x7e400585db00b2 0x3060e485d3012a))) (q (q (w 0xf3c0b386ff0425 0x6dc10883ad0772 0x175c2ed85d103ba 0x1ffc12683830462) (w 0x150428980e18116 0xd5c0608081007a 0x3060fc800b012a 0x62417d41038292)) (q (w 0x5c24780ff1086 0x176c07083830ffe 0x13bc005839d0bae 0x13a425d80810a82) (w 0x30401e851300ba 0x40c0458357012a 0x74415f85d08017 0x2c2ea85df0bb6)))) (q (q (q (w 0x87403d40c186ae 0x30605480c080f7 0xff41a58737054d 0x1672070c2f30876) (w 0x3fe04f84d50246 0x93c2ce40e181c2 0x3842e98059031e 0x30400580950bb6)) (q (w 0x93c01840e183f2 0x524070c0e10182 0x109c1bd866c8207 0xa341e483c30782) (w 0xd3c18a824d0b32 0x62c2ce83050a4a 0x4b40c781c3031a 0x175c2ef85db002e))) (q (q (w 0x2042b4854109de 0x22c02e84e90976 0xe7406080e10206 0x46a005c00b012a) (w 0x135411e811f001a 0x5e0fc80370ede 0xc14048865d0b11 0xdca060c08b0062)) (q (w 0x5c11c83e30e72 0x2c1ab821506ae 0x77c2074017812a 0xf8c1e682650432) (w 0xeb4204820681c3 0xf8c0a3821d0b0a 0x80c0284103806e 0x1b401941238116)))))) (q (q (q (q (q (w 0x2c00b812f0246 0xcf4023842c802f 0x384425809b07c6 0x5c04a835704de) (w 0x76200bc12f0016 0x10ec3dc87bd01ee 0x8441ae86c88067 0xa441e5865b0ef2)) (q (w 0x8940f8404787c6 0xe242ce804700be 0x77401e85130a36 0x5c2ea85d70ba2) (w 0x2543d685d306ae 0x274101405f8016 0x17e054805e8137 0xed414782d30195))) (q (q (w 0x94c208828b023e 0x6dc0138377049a 0x7740168363024e 0xfe42eb85d10bbe) (w 0x146c28980810a42 0x17540e68529007a 0xcc2e980fb0422 0x5c04a83e30522)) (q (w 0x17c0058357011e 0x9fc07240278152 0xb6179843b07c6 0xd0c0c484d50375) (w 0x7041b3875904ea 0xd5c21d82f3005a 0xce07f8324805b 0xb42e981dd008e)))) (q (q (q (w 0x5c00585d70ba2 0x2042778357004e 0x5e04a803d0a26 0x9c00b808b0649) (w 0x60a005c0950016 0x57c0bc8113056e 0x5e0d385db0bba 0x10fc0a340278baa)) (q (w 0x11e09c828e805b 0x672016c02d0015 0x16202fc16f06de 0xb42e9800b07d6) (w 0xb62ed816f06de 0xb404582030061 0xaac0828524805b 0x13dc011408f85fa))) (q (q (w 0xf2c00087990ba6 0x13540f1400187d6 0xdbc00085df0842 0x2c0b785d50bba) (w 0x2ba000c0bb005a 0x2c03f813f03de 0x2062011c001005a 0xc541688525037a)) (q (w 0x13542ef80cf03d2 0x5bc2ee836f0046 0x1a3a011c0010016 0x84387828100ea) (w 0x8c0b680030116 0x6016800b0002 0x42ee82e90bb5 0x1352016c0a90047))))) (q (q (q (q (w 0xc07481c7011e 0x4b401681910046 0x62ee80010bb6 0x2011c4d50285) (w 0xdbc0ce85dd0056 0x25c0a0402b82de 0x17741b785d5022e 0x40b782310006)) (q (w 0x5b4074402d8056 0xac001800100eb 0x6cc2324001805a 0x2015c43905fe) (w 0x1c2000c00b0f52 0x176c2e881a7025a 0xb605185888017 0x802047c1d50505))) (q (q (w 0x93420f82a1055e 0x1674183824908ce 0x63c0ec837703b6 0x23c43181f70312) (w 0x174c09d80b100b2 0x7f401b8801000a 0x30c2eb81cd0a52 0x407e85db0bb2)) (q (w 0x47402685d2800b 0x175400085d90ba2 0x1607e8005009b 0x84401781e50099) (w 0x5ac396858901b2 0x175400285df05de 0x30c2ec80fd0bb6 0x31404085410bae)))) (q (q (q (w 0x160548001021e 0x16742c4818f008d 0x4071809f0142 0x21d2026c5db000a) (w 0x4cc06f408f835a 0x23c0a2823d0316 0x177c0b5872d0036 0x17642ed8137009a)) (q (w 0x20427785d70186 0x6e000810f018a 0x3340ad82770ded 0x4071404d8142) (w 0x23e00d808b000a 0x2562ee836f0485 0x59c2c480670061 0xeec04a80c10ba2))) (q (q (w 0x5bc2ec85db0bbe 0x4040855d0a82 0x23c00d808b000a 0x132c0a98432800b) (w 0x62c08480eb01ba 0x2d41bc837d018e 0xe6c2ec85db016e 0x13bc0b785d70186)) (q (w 0x14a402e84bb0102 0x1400081cd0aa6 0x55c100401b88d2 0x42415980dd083a) (w 0x2d435d837d00b6 0xe6c2ec85db002a 0x12ec0b785d70186 0x7342a9852900ba)))))))) (q (q (q (q (q (q (q (w 0x6c11880050002 0x7c12285d0802b 0x76c108823b049a 0x1aec3968303021a) (w 0x17642ed85df016a 0x2042a085d70186 0x734294805d0976 0x14000810f018a)) (q (w 0x27c3954005802a 0x240268026802b 0x16409c85d30b12 0x5bc2ee836f0572) (w 0x1405f800106b2 0x72c00240098bb6 0x38c05440098012 0x9e000801b8116))) (q (q (w 0x72c02f80098012 0x1f41174059800a 0x1d940e282d1062a 0x5bc2ee817d0282) (w 0x2a404085690116 0x176c00085d900b2 0xc202dc0090bbe 0x3042e88167005a)) (q (w 0x176c2ef83bb00b6 0x404085410bb2 0x2600480590152 0x2c1f881eb0275) (w 0xac0eb843906b6 0x176c322836f0312 0x8d2005c08109de 0xac00585d5013e)))) (q (q (q (w 0x176c322836f0312 0x7ea005c08109de 0x2c2ef83bb0362 0xba4133818b0b3a) (w 0x176c096864505f2 0xd6c1ac816f0bb2 0x2042a084ef000a 0x6c002c0010012)) (q (w 0x2a4002400b8002 0xc4182834e8037 0x8a4021402b8116 0x17741b787650252) (w 0xeec126801b0056 0x176c2ef812d0606 0x15a42a0816f0bb2 0x400580050102))) (q (q (w 0x2442c940058012 0x141c12f82048013 0x162414e84b3062e 0xb943298223029e) (w 0x2c408b888d05c2 0x47c07780d100f2 0xae40a284ef09d2 0x29c03f808100ba)) (q (w 0xdbc2ee8001000a 0x2e05485d502de 0x5ec11b82750e65 0x87c0a5401b813e) (w 0x47c00d80e901ce 0x29c03f80270572 0x2c2ee8001000a 0x37403482de8017))))) (q (q (q (q (w 0x53c259837f062e 0x1764061839b0096 0x175c05a81770ca6 0x141fc800102de) (w 0x14a402e84e90322 0x48408780c5039a 0x174200dc2b9024a 0xb8417280850326)) (q (w 0x175400d83e500f2 0x19840c8814508d2 0x48408f80050416 0x6e00582b9024a) (w 0x1772015c2d90039 0x174a00dc0a90036 0x67c2c48057009a 0x6c00584690bae))) (q (q (w 0x17427481910646 0x404140402d8016 0xc8c08f802d0b12 0x1400d800b0572) (w 0x67a005c5dd0322 0x2c234808d0122 0x47c08c400b8036 0x29c000807f051e)) (q (w 0x4c42c4401b800a 0x16740d7809b047a 0x30c00d818f015a 0x175c0e685290aa6) (w 0x111c23483f90002 0x86a00dc0050016 0x2c002801b0872 0x36c09081be8037)))) (q (q (q (w 0xa3c0d580f8805b 0xfe406180ad028a 0x2d42238469000a 0xb40e685530a52) (w 0x175c005805d0976 0x7fa018c0010bb2 0x6c018804386b2 0x2e00580050002)) (q (w 0x6e126811f02c5 0x1752005c0270015 0x9e00585dd02c2 0xee4235842b081d) (w 0x47c11080d905be 0x148427781bb051e 0x3d2018c0a70102 0x7c411e80370036))) (q (q (w 0x63c2ce809b09aa 0x17542eb85df0062 0x14000800b0bb2 0xa3c0d680f88037) (w 0x14a404084ef0376 0x6343e24031839a 0x2d401680310316 0x176406185d70bbe)) (q (w 0x17425d800507f2 0x400581cd0a52 0x2a401384470036 0x2c01185dc8037) (w 0x204277801b0066 0x1d2011c0050016 0xc0458005064a 0x17a00dc01b0046)))))) (q (q (q (q (q (w 0x1d4002400b8016 0xe013800b0006 0xc00d80430009 0x1240cb40018002) (w 0x1ac044803b0b0a 0xd5c0fe8739006e 0x7f403d80010b7e 0x2cc106400386ae)) (q (w 0xde41af858703b6 0x171c2e483d702ba 0x42e585c50b9a 0x3140e685290102) (w 0xc0798003021e 0x1600085be8007 0xdc002806b000d 0x79a001c003000f))) (q (q (w 0xe0028003087a 0x22c005c0350ee5 0xe00080030892 0x176c2c483a7008d) (w 0x1400780028037 0xc07980048007 0x3e1ac80aa8007 0x8441d083b903c1)) (q (w 0x8e13781510492 0x3cc1ab81030005 0x6a001c007000a 0x1e04481150142) (w 0xc44379824d0541 0x97409e886f05a2 0x20b40ba401b8886 0x6c2ea80b7074e)))) (q (q (q (w 0x1ac01b8003000e 0xe002823f000a 0x17641f380c30045 0x110c14c40078006) (w 0x4d42ea401b80d6 0x19842ee801b0ba6 0xc3258005007a 0x35406184b48037)) (q (w 0x8442ec803d0cc2 0x174c162824d0e86 0x1c2ea85dd0026 0x1408780c5006e) (w 0xe00183e70036 0x4001823f0891 0x12001c0050f06 0x822001c0030072))) (q (q (w 0xc00b40078346 0x90441681648027 0xa416c85e5070e 0x174c00185eb00ee) (w 0x9f200bc0130456 0x8ac00b801b822e 0x1862009c5db0026 0x3d42ef40178f8e)) (q (w 0x9e11580048047 0xb603080c90301 0x62018c0030ba1 0x6840b8802d002e) (w 0xb442e9803d0a26 0x9f402083150046 0x204290803104ae 0x5e0028013004e))))) (q (q (q (q (w 0x1540308385053d 0x18340fb80b1030e 0x17a430383b7036a 0x5c11585d30006) (w 0x6840028013087a 0x21ba009c5d5000a 0x10c407640178162 0xb440d280d3007e)) (q (w 0x1bb40068289059a 0x7342a9852905f2 0x2042a083c5029a 0x85c0c481850162) (w 0xc3c1806f0886 0x135200cc013000a 0x1a140aa84cf04d2 0x4c10b82f90312))) (q (q (w 0x6600c800500de 0xa41d9882d070d 0x642e980030026 0x1c200dc0190036) (w 0xc412b812d0372 0x6e009801b06b6 0xce41be84eb0335 0x9f4088808300e2)) (q (w 0xbe40ac822d04ae 0xc40968081042e 0x6c223820b0cc2 0x4c00080190ba6) (w 0xe9a009c5d50bb6 0x13c0e985df002a 0x5600180130bba 0x4c00a806b041d)))) (q (q (q (w 0x18c2c44019800a 0xc2ee85d10bae 0x5e00b82ea8037 0x174421e81dd028e) (w 0x174c00180010b7e 0x662eb8019004e 0x4c011c0b90009 0x1d2c0bf4015802a)) (q (w 0x135438582690d46 0x41c11381890352 0x4c00a843d0172 0x3a009c0050032) (w 0x4c22080bf028e 0x72c009400f800a 0x624267400f801e 0x3c0028013042e))) (q (q (w 0x4b41e9400f8bb6 0xe1c403801f006a 0x114028835100a6 0x1124118808b0006) (w 0x22c3b68001001e 0x4e00780010892 0x400780b90891 0x22c3b640138026)) (q (w 0x56000800f0892 0x4c0e786a70035 0x3c00084490f06 0x3c00a80088027) (w 0x10f400340098026 0x2405480150042 0x400784490116 0x1e2004c849000f))))))) (q (q (q (q (w 0x1734405859b05ce 0x2f400380010b8a 0x1b4017811b0136 0x1752007c007014e) (w 0xc040852105ba 0x4e002822b0ba6 0xd040c4831500c9 0x177404085210056)) (q (w 0x1411585d30baa 0x14052800a802b 0x3c009800f002a 0xe9c446801c8017) (w 0x20b40f6882d0bba 0x24c0ca8010801f 0x964191829d0216 0x17442c480250256))) (q (q (w 0x13bc10584c50006 0x1cc02e84bb0102 0x175400780030132 0x8c005c00b0bba) (w 0x174c160859c801f 0x86c19384430023 0x2c003816d000a 0x13541d381448027)) (q (w 0x2c003816d0026 0x35c0a580108027 0x5b400283270ed6 0xe001800b000e) (w 0x51411e819901e1 0x4c007800309aa 0x1774005800702da 0x82005c0a90007)))) (q (q (w 0x22c003876d02da 0xc00580010892 0xe04388508003 0x1a140a680c30839) (w 0x1ec426a81450312 0xa2418687b90006 0x61c00686ef059a 0x1421e800700de)) (q (w 0xe00081cd0aa6 0x10f42eb81dd002d 0xc00480310ba6 0xe00080050012) (w 0xc04583250151 0x1c3b580070002 0xa 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h32 h55 h57 h59 h61 h77 h79 h95 h96 h97 h109 h111 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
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
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u14 := (R (R (R Z3945 u29 29) u78 78) u93 93)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u3 := (R u67 Z88 67)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u98 Z1826 98),(R Z2881 u55 55),Z4139⟩,⟨(R u79 (R u77 Z751 77) 79),Z2057,(R (R Z3226 u125 125) u128 128),(R u79 (R u77 Z751 77) 79)⟩,⟨(R u82 Z1115 82),Z2266,Z3635,(R u82 Z1115 82)⟩,⟨(R Z1390 u95 95),Z2664,Z3886,(R Z1390 u95 95)⟩⟩,⟨⟨Z303,Z1905,(R u57 Z2966 57),Z303⟩,⟨(R u79 Z812 79),(R u98 Z2151 98),(R u63 Z3272 63),(R u79 Z812 79)⟩,⟨(R u32 Z1184 32),(R u14 Z2349 14),Z3758,(R u32 Z1184 32)⟩,⟨Z1428,(R (R Z2721 u55 55) u61 61),Z3929,Z1428⟩⟩,⟨⟨Z377,(R Z1984 u55 55),(R u127 Z3062 127),Z377⟩,⟨(R u67 Z963 67),Z2200,Z3385,(R u67 Z963 67)⟩,⟨Z1218,Z2472,Z3826,Z1218⟩,⟨(R u32 Z1617 32),Z2767,Z4038,(R u32 Z1617 32)⟩⟩,⟨⟨(R u79 Z544 79),Z2031,(R Z3119 u128 128),(R u79 Z544 79)⟩,⟨(R (R Z1048 u17 17) u29 29),Z2235,Z3564,(R (R Z1048 u17 17) u29 29)⟩,⟨(R u82 Z1322 82),(R (R Z2616 u55 55) u59 59),Z3861,(R u82 Z1322 82)⟩,⟨Z1777,(R Z2805 u114 114),Z4103,Z1777⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u98 Z1837 98),Z2901,Z4156⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2064,(R u63 Z3236 63),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R Z1151 u55 55),Z2273,Z3644,(R Z1151 u55 55)⟩,⟨Z1394,(R Z2673 u50 50),(R (R Z3902 u29 29) u93 93),Z1394⟩⟩,⟨⟨(R (R Z321 u3 3) u15 15),(R u34 Z1916 34),(R u57 Z2972 57),(R (R Z321 u3 3) u15 15)⟩,⟨(R u82 Z906 82),(R u98 Z2161 98),Z3318,(R u82 Z906 82)⟩,⟨Z1189,(R u109 Z2361 109),Z3787,Z1189⟩,⟨Z1500,Z2732,Z3936,Z1500⟩⟩,⟨⟨Z399,(R Z2009 u111 111),Z3085,Z399⟩,⟨(R u18 Z983 18),(R Z2218 u111 111),Z3451,(R u18 Z983 18)⟩,⟨(R Z1233 u96 96),(R (R Z2482 u111 111) u128 128),Z3830,(R Z1233 u96 96)⟩,⟨(R u32 Z1629 32),(R Z2779 u50 50),Z4045,(R u32 Z1629 32)⟩⟩,⟨⟨Z548,Z2042,Z3177,Z548⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z2243,Z3579,(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨(R u82 Z1329 82),Z2634,Z3873,(R u82 Z1329 82)⟩,⟨(R u67 Z1781 67),(R u127 Z2841 127),Z4110,(R u67 Z1781 67)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1852,(R Z2910 u128 128),Z4161⟩,⟨(R u32 (R u14 Z791 14) 32),(R (R Z2086 u33 33) u45 45),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u32 (R u14 Z791 14) 32)⟩,⟨Z1158,(R u109 (R u77 Z2320 77) 109),Z3683,Z1158⟩,⟨(R u32 Z1401 32),Z2681,Z3912,(R u32 Z1401 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1937 98),Z3004,(R u79 Z335 79)⟩,⟨Z917,Z2179,Z3327,Z917⟩,⟨(R u32 Z1196 32),(R u63 Z2388 63),Z3801,(R u32 Z1196 32)⟩,⟨(R u32 Z1515 32),Z2749,(R (R Z4018 u29 29) u93 93),(R u32 Z1515 32)⟩⟩,⟨⟨(R u14 Z471 14),Z2015,(R Z3094 u59 59),(R u14 Z471 14)⟩,⟨(R u82 Z1000 82),Z2223,Z3495,(R u82 Z1000 82)⟩,⟨(R u57 Z1245 57),(R Z2487 u128 128),Z3835,(R u57 Z1245 57)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2788,(R (R Z4053 u29 29) u93 93),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u67 Z558 67),Z2046,(R Z3200 u61 61),(R u67 Z558 67)⟩,⟨(R u18 Z1089 18),Z2254,Z3615,(R u18 Z1089 18)⟩,⟨Z1343,Z2644,Z3877,Z1343⟩,⟨(R u67 Z1792 67),(R u127 Z2849 127),Z4118,(R u67 Z1792 67)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1881,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u1 Z207 1)⟩,⟨Z795,(R u34 Z2125 34),(R u63 (R u32 Z3268 32) 63),Z795⟩,⟨(R Z1179 u95 95),Z2343,Z3716,(R Z1179 u95 95)⟩,⟨(R u32 Z1413 32),(R Z2697 u114 114),Z3922,(R u32 Z1413 32)⟩⟩,⟨⟨(R u67 Z345 67),Z1958,(R u127 Z3049 127),(R u67 Z345 67)⟩,⟨(R u67 Z951 67),(R Z2195 u59 59),Z3335,(R u67 Z951 67)⟩,⟨(R u32 Z1202 32),Z2458,Z3813,(R u32 Z1202 32)⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),Z2753,Z4030,(R (R (R Z1550 u78 78) u93 93) u96 96)⟩⟩,⟨⟨Z522,Z2020,Z3111,Z522⟩,⟨Z1023,Z2229,Z3536,Z1023⟩,⟨(R u18 Z1299 18),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3847,(R u18 Z1299 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799,(R (R Z4060 u29 29) u93 93),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z613,Z2053,Z3222,Z613⟩,⟨(R u82 Z1107 82),Z2258,Z3619,(R u82 Z1107 82)⟩,⟨(R Z1367 u59 59),Z2652,Z3882,(R Z1367 u59 59)⟩,⟨(R u34 Z1810 34),Z2859,Z4123,(R u34 Z1810 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u98 Z1827 98),(R Z2883 u55 55),Z4140⟩,⟨(R u79 (R u77 Z752 77) 79),Z2059,(R (R Z3227 u125 125) u128 128),(R u79 (R u77 Z752 77) 79)⟩,⟨(R u82 Z1120 82),Z2267,Z3637,(R u82 Z1120 82)⟩,⟨Z1391,Z2665,Z3895,Z1391⟩⟩,⟨⟨Z304,(R u34 Z1906 34),(R u57 Z2968 57),Z304⟩,⟨Z821,(R u98 Z2154 98),(R u63 (R u32 Z3273 32) 63),Z821⟩,⟨Z1185,(R u109 Z2356 109),Z3762,Z1185⟩,⟨Z1430,(R (R Z2722 u55 55) u61 61),Z3931,Z1430⟩⟩,⟨⟨Z378,(R Z2005 u111 111),(R u127 Z3063 127),Z378⟩,⟨(R Z965 u81 81),Z2210,Z3395,(R Z965 u81 81)⟩,⟨Z1224,Z2474,Z3827,Z1224⟩,⟨(R u32 Z1618 32),Z2768,Z4039,(R u32 Z1618 32)⟩⟩,⟨⟨(R u79 Z545 79),Z2039,(R Z3120 u128 128),(R u79 Z545 79)⟩,⟨Z1053,Z2239,Z3572,Z1053⟩,⟨(R u82 Z1323 82),(R (R Z2619 u55 55) u59 59),Z3862,(R u82 Z1323 82)⟩,⟨Z1778,(R u127 Z2834 127),Z4105,Z1778⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u98 Z1838 98),(R Z2906 u128 128),Z4157⟩,⟨Z777,(R u57 Z2067 57),(R u63 Z3246 63),Z777⟩,⟨(R Z1153 u55 55),(R u109 Z2307 109),Z3661,(R Z1153 u55 55)⟩,⟨(R u32 Z1395 32),Z2678,Z3906,(R u32 Z1395 32)⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),(R u34 Z1917 34),Z2977,(R u79 (R u67 Z331 67) 79)⟩,⟨(R u82 Z907 82),Z2166,Z3321,(R u82 Z907 82)⟩,⟨(R u32 Z1190 32),(R u109 Z2363 109),Z3789,(R u32 Z1190 32)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z2736,Z3938,(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨(R u1 Z420 1),(R Z2010 u111 111),Z3091,(R u1 Z420 1)⟩,⟨(R u18 Z985 18),(R Z2219 u111 111),Z3488,(R u18 Z985 18)⟩,⟨(R Z1234 u96 96),(R (R Z2484 u111 111) u128 128),Z3831,(R Z1234 u96 96)⟩,⟨(R u32 Z1630 32),Z2781,Z4046,(R u32 Z1630 32)⟩⟩,⟨⟨(R u79 (R u67 Z555 67) 79),Z2043,Z3197,(R u79 (R u67 Z555 67) 79)⟩,⟨(R u18 Z1081 18),Z2250,Z3587,(R u18 Z1081 18)⟩,⟨(R u82 Z1331 82),Z2641,Z3874,(R u82 Z1331 82)⟩,⟨Z1789,(R u127 Z2843 127),Z4112,Z1789⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1868,(R Z2911 u128 128),Z4163⟩,⟨(R u14 Z792 14),(R u109 Z2091 109),(R u63 Z3265 63),(R u14 Z792 14)⟩,⟨Z1161,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3686,Z1161⟩,⟨Z1404,Z2690,Z3914,Z1404⟩⟩,⟨⟨Z336,(R u98 Z1942 98),(R (R Z3013 u114 114) u121 121),Z336⟩,⟨Z926,Z2185,Z3328,Z926⟩,⟨(R u32 Z1197 32),(R u63 Z2390 63),Z3803,(R u32 Z1197 32)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z2750 u125 125),Z4022,(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z2016,(R Z3096 u59 59),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨(R u82 Z1007 82),Z2224,Z3496,(R u82 Z1007 82)⟩,⟨(R u57 Z1251 57),(R u57 Z2499 57),Z3837,(R u57 Z1251 57)⟩,⟨(R u98 Z1735 98),Z2793,(R (R Z4054 u29 29) u93 93),(R u98 Z1735 98)⟩⟩,⟨⟨Z565,Z2047,(R Z3201 u61 61),Z565⟩,⟨(R u18 Z1094 18),Z2255,Z3616,(R u18 Z1094 18)⟩,⟨(R Z1363 u59 59),Z2645,Z3879,(R Z1363 u59 59)⟩,⟨(R Z1793 u97 97),(R u127 Z2850 127),Z4119,(R Z1793 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u109 Z1886 109),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u1 Z213 1)⟩,⟨(R u32 Z797 32),(R u34 Z2128 34),(R u63 Z3269 63),(R u32 Z797 32)⟩,⟨(R Z1180 u95 95),(R u14 Z2344 14),Z3722,(R Z1180 u95 95)⟩,⟨Z1418,(R Z2699 u114 114),Z3923,Z1418⟩⟩,⟨⟨(R u79 Z346 79),Z1971,(R u127 Z3050 127),(R u79 Z346 79)⟩,⟨Z952,(R Z2196 u59 59),Z3339,Z952⟩,⟨Z1211,Z2459,Z3816,Z1211⟩,⟨(R u63 (R u32 Z1560 32) 63),Z2755,Z4032,(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨Z528,Z2021,Z3113,Z528⟩,⟨Z1027,Z2230,Z3538,Z1027⟩,⟨Z1311,Z2594,Z3854,Z1311⟩,⟨Z1746,(R Z2800 u114 114),(R (R Z4061 u29 29) u93 93),Z1746⟩⟩,⟨⟨Z615,Z2054,Z3223,Z615⟩,⟨(R u82 Z1109 82),Z2261,Z3620,(R u82 Z1109 82)⟩,⟨Z1375,Z2653,Z3883,Z1375⟩,⟨(R u34 Z1811 34),Z2872,Z4135,(R u34 Z1811 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u98 Z1828 98),(R Z2884 u55 55),Z4153⟩,⟨(R u79 Z755 79),Z2060,(R Z3229 u128 128),(R u79 Z755 79)⟩,⟨Z1126,Z2268,Z3639,Z1126⟩,⟨(R Z1392 u95 95),(R Z2670 u50 50),Z3900,(R Z1392 u95 95)⟩⟩,⟨⟨Z310,(R u34 Z1910 34),(R u57 Z2969 57),Z310⟩,⟨(R (R Z829 u78 78) u96 96),(R u98 Z2157 98),(R u63 (R u32 Z3274 32) 63),(R (R Z829 u78 78) u96 96)⟩,⟨(R u32 Z1187 32),(R u109 Z2357 109),Z3763,(R u32 Z1187 32)⟩,⟨Z1440,(R (R Z2724 u55 55) u61 61),Z3934,Z1440⟩⟩,⟨⟨Z379,(R Z2006 u111 111),(R Z3068 u121 121),Z379⟩,⟨Z970,Z2211,Z3397,Z970⟩,⟨(R Z1229 u96 96),Z2476,Z3828,(R Z1229 u96 96)⟩,⟨(R u32 Z1620 32),(R Z2776 u50 50),Z4041,(R u32 Z1620 32)⟩⟩,⟨⟨(R u67 Z546 67),Z2040,(R Z3122 u128 128),(R u67 Z546 67)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),Z2240,Z3574,(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨(R u82 Z1325 82),(R (R Z2620 u55 55) u59 59),Z3866,(R u82 Z1325 82)⟩,⟨(R u67 Z1779 67),(R u127 Z2837 127),Z4108,(R u67 Z1779 67)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u98 Z1839 98),(R Z2907 u128 128),Z4158⟩,⟨(R u32 (R u14 Z789 14) 32),(R u57 Z2074 57),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u32 (R u14 Z789 14) 32)⟩,⟨(R Z1154 u55 55),(R u109 (R u77 Z2309 77) 109),Z3670,(R Z1154 u55 55)⟩,⟨(R u32 Z1399 32),Z2679,Z3907,(R u32 Z1399 32)⟩⟩,⟨⟨(R u67 Z332 67),(R u34 Z1922 34),(R Z2991 u50 50),(R u67 Z332 67)⟩,⟨(R u82 Z910 82),Z2170,Z3323,(R u82 Z910 82)⟩,⟨(R u32 Z1191 32),Z2367,Z3799,(R u32 Z1191 32)⟩,⟨(R u32 Z1513 32),(R Z2747 u125 125),Z3939,(R u32 Z1513 32)⟩⟩,⟨⟨(R u1 Z426 1),Z2011,(R Z3092 u59 59),(R u1 Z426 1)⟩,⟨(R u18 Z986 18),(R Z2221 u111 111),Z3491,(R u18 Z986 18)⟩,⟨Z1235,(R (R Z2485 u111 111) u128 128),Z3832,Z1235⟩,⟨(R u32 Z1631 32),Z2782,Z4048,(R u32 Z1631 32)⟩⟩,⟨⟨(R u79 (R u67 Z556 67) 79),Z2044,(R Z3198 u61 61),(R u79 (R u67 Z556 67) 79)⟩,⟨(R u18 Z1082 18),Z2252,Z3613,(R u18 Z1082 18)⟩,⟨(R u82 Z1332 82),Z2642,Z3875,(R u82 Z1332 82)⟩,⟨(R u67 Z1790 67),(R u127 Z2846 127),Z4113,(R u67 Z1790 67)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z1877 u33 33) u45 45),(R u57 Z2922 57),Z4164⟩,⟨(R u32 (R u14 Z793 14) 32),(R (R (R Z2114 u73 73) u97 97) u121 121),(R u63 Z3266 63),(R u32 (R u14 Z793 14) 32)⟩,⟨(R Z1176 u95 95),Z2329,Z3688,(R Z1176 u95 95)⟩,⟨(R u32 Z1407 32),Z2691,Z3916,(R u32 Z1407 32)⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R u98 Z1943 98),(R (R Z3015 u114 114) u121 121),(R u79 (R u67 Z343 67) 79)⟩,⟨Z935,(R Z2191 u59 59),Z3331,Z935⟩,⟨(R u32 Z1199 32),(R u63 Z2399 63),Z3806,(R u32 Z1199 32)⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R Z2751 u125 125),Z4023,(R (R (R Z1547 u78 78) u93 93) u96 96)⟩⟩,⟨⟨Z512,Z2018,Z3100,Z512⟩,⟨(R u82 Z1009 82),Z2226,Z3517,(R u82 Z1009 82)⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u93 93) u121 121),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3839,(R (R (R (R Z1286 u73 73) u81 81) u93 93) u121 121)⟩,⟨(R u98 Z1736 98),Z2794,(R (R Z4056 u29 29) u93 93),(R u98 Z1736 98)⟩⟩,⟨⟨Z574,Z2051,Z3220,Z574⟩,⟨(R u18 Z1095 18),Z2256,Z3617,(R u18 Z1095 18)⟩,⟨(R Z1364 u59 59),Z2646,Z3880,(R Z1364 u59 59)⟩,⟨Z1799,(R u127 Z2852 127),Z4120,Z1799⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R u109 Z1892 109),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R u79 Z808 79),(R u98 Z2145 98),(R u63 Z3270 63),(R u79 Z808 79)⟩,⟨(R Z1181 u95 95),(R u14 Z2345 14),Z3724,(R Z1181 u95 95)⟩,⟨Z1423,Z2700,(R (R Z3924 u29 29) u93 93),Z1423⟩⟩,⟨⟨Z353,(R Z1979 u55 55),(R u127 Z3051 127),Z353⟩,⟨(R u67 Z960 67),Z2198,Z3341,(R u67 Z960 67)⟩,⟨Z1212,Z2460,Z3817,Z1212⟩,⟨(R u63 (R u32 Z1562 32) 63),Z2756,Z4033,(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R (R Z533 u3 3) u15 15),Z2025,Z3117,(R (R Z533 u3 3) u15 15)⟩,⟨Z1039,Z2231,Z3540,Z1039⟩,⟨(R u82 Z1316 82),Z2598,Z3858,(R u82 Z1316 82)⟩,⟨Z1763,(R Z2802 u114 114),(R (R Z4063 u29 29) u93 93),Z1763⟩⟩,⟨⟨Z616,Z2055,(R (R Z3224 u125 125) u128 128),Z616⟩,⟨(R u82 Z1113 82),Z2262,Z3632,(R u82 Z1113 82)⟩,⟨(R Z1388 u95 95),Z2654,Z3884,(R Z1388 u95 95)⟩,⟨(R u34 Z1813 34),Z2878,Z4136,(R u34 Z1813 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u98 Z1836 98),Z2897,Z4154⟩,⟨(R u79 (R u77 Z761 77) 79),Z2063,(R u63 Z3235 63),(R u79 (R u77 Z761 77) 79)⟩,⟨Z1129,Z2269,Z3641,Z1129⟩,⟨(R Z1393 u95 95),(R Z2671 u50 50),Z3901,(R Z1393 u95 95)⟩⟩,⟨⟨Z316,(R u34 Z1911 34),(R u57 Z2971 57),Z316⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2160 98),Z3317,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1188,(R u109 Z2358 109),Z3765,Z1188⟩,⟨(R Z1441 u96 96),(R (R Z2726 u55 55) u61 61),Z3935,(R Z1441 u96 96)⟩⟩,⟨⟨Z387,(R Z2008 u111 111),Z3071,Z387⟩,⟨(R u18 Z974 18),(R Z2217 u111 111),Z3427,(R u18 Z974 18)⟩,⟨(R Z1232 u96 96),Z2479,Z3829,(R Z1232 u96 96)⟩,⟨(R u32 Z1628 32),(R Z2778 u50 50),Z4044,(R u32 Z1628 32)⟩⟩,⟨⟨(R u67 Z547 67),Z2041,(R Z3123 u128 128),(R u67 Z547 67)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u93 93),Z2242,Z3575,(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨(R u82 Z1328 82),Z2626,Z3868,(R u82 Z1328 82)⟩,⟨Z1780,(R u127 Z2840 127),Z4109,Z1780⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u98 Z1840 98),(R Z2909 u128 128),Z4160⟩,⟨(R u14 Z790 14),(R u57 Z2080 57),(R u127 Z3257 127),(R u14 Z790 14)⟩,⟨(R Z1155 u55 55),(R u109 (R u77 Z2311 77) 109),Z3680,(R Z1155 u55 55)⟩,⟨(R u32 Z1400 32),Z2680,Z3909,(R u32 Z1400 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1932 98),Z3003,(R u79 Z334 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2172,Z3325,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1192,Z2369,Z3800,Z1192⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z2748 u125 125),Z4017,(R u32 (R u14 Z1514 14) 32)⟩⟩,⟨⟨(R u14 Z460 14),Z2013,(R Z3093 u59 59),(R u14 Z460 14)⟩,⟨(R u82 Z998 82),(R Z2222 u111 111),Z3493,(R u82 Z998 82)⟩,⟨(R u57 Z1239 57),(R (R Z2486 u111 111) u128 128),Z3833,(R u57 Z1239 57)⟩,⟨(R u32 Z1632 32),Z2787,Z4049,(R u32 Z1632 32)⟩⟩,⟨⟨(R u79 Z557 79),Z2045,(R Z3199 u61 61),(R u79 Z557 79)⟩,⟨(R u18 Z1087 18),Z2253,Z3614,(R u18 Z1087 18)⟩,⟨Z1341,Z2643,Z3876,Z1341⟩,⟨(R u67 Z1791 67),(R u127 Z2847 127),Z4115,(R u67 Z1791 67)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u109 Z1880 109),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4167⟩,⟨(R u32 Z794 32),Z2117,(R u63 Z3267 63),(R u32 Z794 32)⟩,⟨(R Z1177 u95 95),(R u14 Z2342 14),Z3697,(R Z1177 u95 95)⟩,⟨(R u32 Z1412 32),(R Z2696 u114 114),Z3917,(R u32 Z1412 32)⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R u98 Z1948 98),(R (R Z3016 u114 114) u121 121),(R u79 (R u67 Z344 67) 79)⟩,⟨Z948,(R Z2193 u59 59),Z3333,Z948⟩,⟨(R u32 Z1200 32),Z2456,Z3810,(R u32 Z1200 32)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R Z2752 u125 125),Z4025,(R (R (R Z1549 u78 78) u93 93) u96 96)⟩⟩,⟨⟨Z515,Z2019,Z3101,Z515⟩,⟨(R u82 Z1011 82),Z2228,Z3524,(R u82 Z1011 82)⟩,⟨(R u18 Z1297 18),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3840,(R u18 Z1297 18)⟩,⟨(R u98 Z1739 98),Z2795,(R (R Z4059 u29 29) u93 93),(R u98 Z1739 98)⟩⟩,⟨⟨Z597,Z2052,Z3221,Z597⟩,⟨(R u82 Z1103 82),Z2257,Z3618,(R u82 Z1103 82)⟩,⟨(R Z1366 u59 59),Z2647,Z3881,(R Z1366 u59 59)⟩,⟨(R u34 Z1802 34),Z2855,Z4122,(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨Z300,(R (R Z1901 u69 69) u97 97),Z2965,Z300⟩,⟨(R u79 Z810 79),(R u98 Z2148 98),(R u63 (R u32 Z3271 32) 63),(R u79 Z810 79)⟩,⟨Z1182,(R u14 Z2348 14),Z3756,Z1182⟩,⟨Z1424,Z2707,Z3928,Z1424⟩⟩,⟨⟨Z356,(R Z1983 u55 55),(R u127 Z3061 127),Z356⟩,⟨Z961,Z2199,Z3357,Z961⟩,⟨Z1215,Z2461,Z3823,Z1215⟩,⟨(R u63 Z1571 63),Z2757,(R (R Z4034 u29 29) u93 93),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),Z2026,(R Z3118 u128 128),(R u79 (R u67 Z543 67) 79)⟩,⟨(R (R Z1044 u17 17) u29 29),Z2233,Z3543,(R (R Z1044 u17 17) u29 29)⟩,⟨(R u82 Z1319 82),(R (R Z2615 u55 55) u59 59),Z3860,(R u82 Z1319 82)⟩,⟨(R (R Z1768 u3 3) u33 33),(R Z2804 u114 114),(R (R Z4064 u29 29) u93 93),(R (R Z1768 u3 3) u33 33)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z2056,(R (R Z3225 u125 125) u128 128),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u82 Z1114 82),Z2265,Z3633,(R u82 Z1114 82)⟩,⟨(R Z1389 u95 95),Z2655,Z3885,(R Z1389 u95 95)⟩,⟨(R u34 Z1814 34),(R Z2880 u55 55),Z4137,(R u34 Z1814 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

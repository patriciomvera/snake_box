import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2577354 : Store4 := (node (node (node (node (node (lf 90119) (lf 63225878470707) (lf 4501428942933745877018) (lf 3277173)) (node (lf 96216999387271) (lf 1126003273486450858) (lf 1080992019110461640) (lf 12885426211)) (node (lf 85232590957988797898440714) (lf 13893181639) (lf 1126034063570387122) (lf 12483264570)) (node (lf 88859811120682653817520134) (lf 53331750395921) (lf 778303) (lf 16644874360))) (node (node (lf 2582715319200744800263) (lf 65424633258007) (lf 6510338139) (lf 9664413712)) (node (lf 1812127763) (lf 106115557187741) (lf 1126029664986939562) (lf 16241680498)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 7986798647) (lf 737347)) (node (lf 90068884532266470469812234) (lf 12470512450370236071954) (lf 3195139) (lf 16241361010))) (node (node (lf 2885804043) (lf 35737953558581) (lf 8634112179769926238370) (lf 113259898847256)) (node (lf 1237015) (lf 4722659250934311747616) (lf 7449927727) (lf 131953073193006)) (node (lf 4362346513) (lf 6241755211) (lf 136905573990584) (lf 13825253454)) (node (lf 4058562945784431853606) (lf 16443482325) (lf 3162407) (lf 4058562945784431853606))) (node (node (lf 112709673787531) (lf 136352328261784) (lf 4353927053985891008550) (lf 113260167282716)) (node (lf 48932092846103) (lf 1859779) (lf 1990771) (lf 133053121708086)) (node (lf 352291) (lf 4058707078566841499662) (lf 16846250171) (lf 1015898)) (node (lf 62126769446959) (lf 1777753) (lf 3260741) (lf 62126769446959)))) (node (node (node (lf 1335431) (lf 133602945163411) (lf 53332555817045) (lf 3219847)) (node (lf 113811198697607) (lf 1548349) (lf 61030211084363) (lf 13825761358)) (node (lf 102265051635858) (lf 13893165191) (lf 68727597867123) (lf 12885639232)) (node (lf 127005875298439) (lf 132505178595533) (lf 8658067577) (lf 131956831289446))) (node (node (lf 10134610055) (lf 4353710855362368028694) (lf 778331) (lf 126453501706256)) (node (lf 12013707411) (lf 4362592315) (lf 110016382146554406048989228) (lf 1335420)) (node (lf 423372451980984342) (lf 15638143177) (lf 66528440164409) (lf 1876163)) (node (lf 129205167022219) (lf 1089987672217763986) (lf 3326211) (lf 129205167022219))) (node (node (lf 5033517067) (lf 66524279136281) (lf 860261) (lf 126454038577176)) (node (lf 3691175955) (lf 106115557105825) (lf 62129856946225) (lf 102266795671606)) (node (lf 53330676293661) (lf 14832738507) (lf 8389615731) (lf 131955220676686)) (node (lf 97318524510375) (lf 14564352199) (lf 3244331) (lf 97318524510375))) (node (node (lf 1140973579) (lf 67623924883483) (lf 127558852591782) (lf 15369207836)) (node (lf 7969822190145161576596) (lf 1745091) (lf 4501537041969656250418) (lf 12482797626)) (node (lf 1400995) (lf 999913480378728646) (lf 4722929499901061201980) (lf 16107044960)) (node (lf 62126769446953) (lf 53332287234073) (lf 3342663) (lf 62126769446953)))) (node (node (node (lf 1597579) (lf 1089973376418857106) (lf 68725718605853) (lf 10939924496)) (node (lf 114910844559501) (lf 68723839311931) (lf 4501501009324950503466) (lf 1876003)) (node (lf 3394471143134332141588) (lf 1646665) (lf 136905641320661) (lf 126456722931776)) (node (lf 3288670247) (lf 132505178595473) (lf 8658034801) (lf 131957099724906))) (node (node (lf 13355901063) (lf 101717107859607) (lf 4722803383716721393696) (lf 136349106503696)) (node (lf 12013756563) (lf 4228341807) (lf 7584211051) (lf 13087653934)) (node (lf 1318945) (lf 58829979639883) (lf 4722911483303528431672) (lf 16107724912)) (node (lf 3288703019) (lf 5973385237) (lf 3293463) (lf 3288703019))) (node (node (lf 10403045515) (lf 66524816023593) (lf 1908965) (lf 136349643374616)) (node (lf 10268893331) (lf 106115221553312) (lf 132507057856689) (lf 113261912113206)) (node (lf 88521223381137) (lf 15906513101) (lf 8255332459) (lf 786522)) (node (lf 96768768688270) (lf 14967005383) (lf 3277107) (lf 96768768688270))) (node (node (lf 43433863553039) (lf 4501284809600976371738) (lf 62129454243913) (lf 133051376877596)) (node (lf 3959660571) (lf 1745101) (lf 134706483716275) (lf 12483035194)) (node (lf 434211) (lf 999912930287337614) (lf 1056831) (lf 15435874405)) (node (lf 132504104607919) (lf 14564368537) (lf 3342675) (lf 132504104607919)))) (node (node (node (lf 1105927) (lf 1499191) (lf 14832795852) (lf 105562780467216)) (node (lf 7674638256168252850316) (lf 68723839311925) (lf 138004481532075) (lf 15704342563)) (node (lf 121508719763613) (lf 5973352521) (lf 8121147495) (lf 136352327729216)) (node (lf 58827831894059) (lf 1080978823225868432) (lf 8657969217) (lf 133057014022256))) (node (node (lf 110511187435657) (lf 828762948696850582) (lf 63229100089443) (lf 100065759117336)) (node (lf 86321931657363) (lf 516143) (lf 7449960551) (lf 11677769774)) (node (lf 6509830173) (lf 129206509461643) (lf 136905641107641) (lf 1015875)) (node (lf 26941189349391) (lf 14295916693) (lf 3227941) (lf 26941189349391))) (node (node (lf 13624369291) (lf 136901614297241) (lf 4353927054535982596166) (lf 100066027552796)) (node (lf 12282159251) (lf 811075) (lf 132506990739632) (lf 15369420854)) (node (lf 88521156264080) (lf 61028331806795) (lf 8255266875) (lf 15704342618)) (node (lf 35737416622125) (lf 122060287918230) (lf 3350935) (lf 35737416622125))) (node (node (lf 5301723143) (lf 138001394393259) (lf 136905372803303) (lf 12214255651)) (node (lf 6107127827) (lf 1630279) (lf 138005018468531) (lf 128655343566906)) (node (lf 56628003282983) (lf 62128917192783) (lf 974959) (lf 16107044965)) (node (lf 131953275027600) (lf 136903762026649) (lf 3342691) (lf 131953275027600))))) (node (node (node (node (lf 9518817198302440800262) (lf 92487031301390908245950482) (lf 4501428942933745811482) (lf 3309941)) (node (lf 113809185431687) (lf 1126003273486450842) (lf 1117020816129425608) (lf 12886237248)) (node (lf 102814874558611) (lf 127007486189767) (lf 1099011914909499570) (lf 12885450816)) (node (lf 100617059360903) (lf 62128917192777) (lf 4722915986902753198142) (lf 1015909))) (node (node (lf 9597689991) (lf 65424633159703) (lf 6510338127) (lf 9664462864)) (node (lf 3422740499) (lf 12886450362) (lf 1126029114627145898) (lf 16643981347)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 2039929) (lf 1597530)) (node (lf 102816082649227) (lf 16309199059) (lf 3227907) (lf 16644014200))) (node (node (lf 5033287691) (lf 35737953558569) (lf 8929260084949279064226) (lf 10201284632)) (node (lf 1677910035) (lf 4722659250934311682080) (lf 7449731119) (lf 133052584837166)) (node (lf 6509830161) (lf 7315529805) (lf 1121530463204868280) (lf 15369617486)) (node (lf 4058562945784431853582) (lf 14832803989) (lf 3309863) (lf 4058562945784431853582))) (node (node (lf 112710479126669) (lf 1531963) (lf 128108608413863) (lf 10469720092)) (node (lf 119307817394327) (lf 11953940565911115726914) (lf 4501537042520553046098) (lf 136351656640566)) (node (lf 417827) (lf 4058707078566841466894) (lf 138004951548090) (lf 1876064)) (node (lf 62125695688721) (lf 66526963769429) (lf 3293509) (lf 62125695688721)))) (node (node (node (lf 1597575) (lf 133603213598867) (lf 53332555817037) (lf 83572547584016)) (node (lf 783705509597364358) (lf 35738222026805) (lf 58830516477995) (lf 737315)) (node (lf 102265051635850) (lf 127007486173319) (lf 68727329415221) (lf 12885688384)) (node (lf 819750800901554310) (lf 114912858316945) (lf 8658067569) (lf 133056342933606))) (node (node (lf 11208351879) (lf 4353710854812276670486) (lf 778319) (lf 128652524994576)) (node (lf 10403111059) (lf 4362592311) (lf 132507057873101) (lf 100067235512366)) (node (lf 423372451980984334) (lf 15638012041) (lf 66528305946681) (lf 15436636262)) (node (lf 837765199679471754) (lf 5973385299) (lf 3350935) (lf 837765199679471754))) (node (node (lf 9597722763) (lf 35737953542169) (lf 893029) (lf 128653061865496)) (node (lf 3691175943) (lf 106115490054320) (lf 62129856716849) (lf 105565330604086)) (node (lf 35736342700049) (lf 15906480331) (lf 8389615723) (lf 133054732320846)) (node (lf 97318524510351) (lf 14564352151) (lf 3326251) (lf 97318524510351))) (node (node (lf 1140973575) (lf 4501284810151336230954) (lf 127008761233574) (lf 126454307012636)) (node (lf 7969822186296669536392) (lf 1679561) (lf 138005152948435) (lf 13087752250)) (node (lf 1466531) (lf 936862535504150670) (lf 4722929499900524331068) (lf 16241279072)) (node (lf 62126769446929) (lf 66526963769369) (lf 3244369) (lf 62126769446929)))) (node (node (node (lf 1335443) (lf 3825639475) (lf 68725987057749) (lf 95667175669776)) (node (lf 114910844559497) (lf 68723570860085) (lf 4501501008774590709802) (lf 1876131)) (node (lf 3394471143134332141580) (lf 5436416071) (lf 134706416615636) (lf 128655746220096)) (node (lf 3825541159) (lf 132505178579089) (lf 8658034785) (lf 133056611369066))) (node (node (lf 13356032135) (lf 100617327796375) (lf 4722803383716721328160) (lf 9664692240)) (node (lf 14161240211) (lf 516155) (lf 7584211047) (lf 113261375242286)) (node (lf 2214830105) (lf 50033081278475) (lf 4722911483302723125304) (lf 16241942642)) (node (lf 4094009387) (lf 14564368595) (lf 3244315) (lf 4094009387))) (node (node (lf 11476787339) (lf 66524816023577) (lf 1941733) (lf 10201563160)) (node (lf 100615582834823) (lf 581699) (lf 132507057660081) (lf 12214550582)) (node (lf 106113677893785) (lf 15906611405) (lf 8255332443) (lf 827482)) (node (lf 96768768655502) (lf 14967005335) (lf 3309875) (lf 96768768655502))) (node (node (lf 3154239499) (lf 103916399648939) (lf 66527500755017) (lf 136349911810076)) (node (lf 6107144219) (lf 1876173) (lf 134706483585203) (lf 12483076154)) (node (lf 10773348927599370633250) (lf 1712209) (lf 1007735) (lf 15436914790)) (node (lf 132503030849681) (lf 16711885001) (lf 3211609) (lf 132503030849681)))) (node (node (node (lf 1543626759) (lf 31339772698647) (lf 14832795804) (lf 9664225296)) (node (lf 7674638256168252833928) (lf 68723839311917) (lf 1126029664987136202) (lf 15704809578)) (node (lf 6936696433977169445004) (lf 5973286921) (lf 8121147447) (lf 12885917760)) (node (lf 58827026554891) (lf 1728595) (lf 8657838145) (lf 136355548954736))) (node (node (lf 109960827576454) (lf 101167352037526) (lf 106994141352965631956762658) (lf 102264782405656)) (node (lf 117108525703317) (lf 1581121) (lf 7449960527) (lf 15369355310)) (node (lf 2214797329) (lf 927853687049044106) (lf 136904835801273) (lf 1597564)) (node (lf 26941189316623) (lf 14832836821) (lf 3260709) (lf 26941189316623))) (node (node (lf 13624500363) (lf 136902151184537) (lf 4353927054535982596134) (lf 102265050841116)) (node (lf 12282159239) (lf 1630403) (lf 132506990543024) (lf 126456051843126)) (node (lf 105563922071696) (lf 44535523139599) (lf 8255135803) (lf 16107044954)) (node (lf 35737416622121) (lf 118761350283414) (lf 3178821) (lf 35737416622121))) (node (node (lf 5301985295) (lf 138001394393243) (lf 132506789404873) (lf 12215148598)) (node (lf 3959644171) (lf 56630151028807) (lf 133605898215603) (lf 131953878499386)) (node (lf 56628540203047) (lf 53331750412305) (lf 974911) (lf 16108003440)) (node (lf 131954281685136) (lf 136903761928345) (lf 3309929) (lf 131954281685136))))) (node (node (node (node (lf 1138823) (lf 102816619585683) (lf 4501428942383386017818) (lf 3252619)) (node (lf 113811198713999) (lf 1126003273486385306) (lf 1117024664621449416) (lf 1597603)) (node (lf 102814874558603) (lf 15503794375) (lf 1126033512673722546) (lf 13087801408)) (node (lf 127005875364007) (lf 62128917192721) (lf 2056415) (lf 1876092))) (node (node (lf 11208302727) (lf 4353710855362368127014) (lf 794719) (lf 9664503824)) (node (lf 5570224147) (lf 12685099164) (lf 1941613) (lf 16644333688)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 66528440393817) (lf 786499)) (node (lf 129205167055019) (lf 14295916691) (lf 3260675) (lf 129205167055019))) (node (node (lf 2885902347) (lf 35737953558553) (lf 8929278099347788546210) (lf 10201333784)) (node (lf 1677910023) (lf 4722659250934043246624) (lf 1974385) (lf 136351119769646)) (node (lf 6510092321) (lf 5436448781) (lf 136904768684216) (lf 126457662455886)) (node (lf 4058562945784431820814) (lf 16443416725) (lf 3326247) (lf 4058562945784431820814))) (node (node (lf 112159850864778) (lf 33539064422427) (lf 127558852821190) (lf 10469769244)) (node (lf 119309428007061) (lf 1646787) (lf 4501537042520553046066) (lf 12214829110)) (node (lf 811043) (lf 4058707078016750108686) (lf 4722929499901061333084) (lf 15435874400)) (node (lf 62126769446957) (lf 53332287332377) (lf 3342661) (lf 62126769446957)))) (node (node (node (lf 1204363) (lf 837769598262853778) (lf 68725987057755) (lf 85771570872336)) (node (lf 927820697673220230) (lf 35738222026797) (lf 4501501009324950700106) (lf 1335386)) (node (lf 102264984453258) (lf 15503777927) (lf 112434528969722038816768052) (lf 12885729344)) (node (lf 1035923583015338118) (lf 132505178595529) (lf 8658067553) (lf 136354877866086))) (node (node (lf 13355835527) (lf 101717107957927) (lf 1827023) (lf 131951059927056)) (node (lf 12013723795) (lf 4362592303) (lf 130307833233612) (lf 102266258800686)) (node (lf 423372451980951566) (lf 1663051) (lf 4722911483303528562776) (lf 15705071722)) (node (lf 1053937981793255562) (lf 6241853525) (lf 3211543) (lf 1053937981793255562))) (node (node (lf 11476770955) (lf 66524816023605) (lf 958565) (lf 131951596797976)) (node (lf 10256632912558071889926) (lf 106115490054304) (lf 62129722695761) (lf 12214362166)) (node (lf 53330676293657) (lf 13758980237) (lf 8389615707) (lf 136353267253326)) (node (lf 97318524477583) (lf 14967054487) (lf 3211569) (lf 97318524477583))) (node (node (lf 3154255887) (lf 4501284810151336230938) (lf 1908841) (lf 128653330300956)) (node (lf 7969822190145161576584) (lf 1745097) (lf 138005152948403) (lf 113262180548666)) (node (lf 1859747) (lf 999913480378728590) (lf 1056887) (lf 16643981408)) (node (lf 91882494582086001678942224) (lf 12691900403601361141784) (lf 3162451) (lf 91882494582086001678942224)))) (node (node (node (lf 1597587) (lf 4094107701) (lf 68725987057741) (lf 100065222246416)) (node (lf 114910844690577) (lf 68723570860077) (lf 130307900334283) (lf 15435874339)) (node (lf 121506840682651) (lf 5973286983) (lf 136355885383892) (lf 131954281152576)) (node (lf 3825606697) (lf 132505178546321) (lf 8658034753) (lf 136355146301546))) (node (node (lf 7305658333200028598407) (lf 101167352135846) (lf 4722803383716452892704) (lf 85772107743256)) (node (lf 14161436819) (lf 4228309039) (lf 7584211023) (lf 11677679662)) (node (lf 2214830097) (lf 129206509478091) (lf 136905641238745) (lf 16643981379)) (node (lf 7315365933) (lf 14832804051) (lf 3178789) (lf 7315365933))) (node (node (lf 13624270987) (lf 106115288719513) (lf 2007269) (lf 10469269532)) (node (lf 10268893319) (lf 614467) (lf 132506789224625) (lf 12214599734)) (node (lf 106113677893777) (lf 14832738445) (lf 8255332411) (lf 1876058)) (node (lf 96218677297294) (lf 14161600663) (lf 3277117) (lf 96218677297294))) (node (node (lf 5301723147) (lf 138001394393267) (lf 66527500754985) (lf 10469998620)) (node (lf 50031738724379) (lf 1876181) (lf 138005018599635) (lf 15369453626)) (node (lf 1867938) (lf 53331750412365) (lf 1007727) (lf 15704342629)) (node (lf 132504104607889) (lf 14564270233) (lf 3318163) (lf 132504104607889)))) (node (node (node (lf 2617434119) (lf 65424767508519) (lf 14832730268) (lf 13087408144)) (node (lf 1204243) (lf 68723839311901) (lf 1126029664987136170) (lf 16107044899)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 7986896999) (lf 13825065027)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 3162371) (lf 16107143280))) (node (node (lf 109961364447366) (lf 100617260679318) (lf 106994141370980030466244642) (lf 105563317338136)) (node (lf 116558434312338) (lf 35738356260921) (lf 7449960495) (lf 126455514972206)) (node (lf 4362346521) (lf 1053954476615417994) (lf 136905574121688) (lf 13825163342)) (node (lf 61026184060943) (lf 16443449557) (lf 3309861) (lf 61026184060943))) (node (node (lf 7453250302387237781643) (lf 105565532897432) (lf 4058752127208773959718) (lf 105563585773596)) (node (lf 819738705199775878) (lf 1663171) (lf 132506722107568) (lf 128655075131446)) (node (lf 105563922038928) (lf 61028331806735) (lf 16846315755) (lf 16241279066)) (node (lf 62125695688745) (lf 122060287819926) (lf 3195205) (lf 62125695688745))) (node (node (lf 96216999387275) (lf 138001260044443) (lf 136904835915977) (lf 12482723875)) (node (lf 6107127819) (lf 56630151012359) (lf 1126034063570518226) (lf 133053390143546)) (node (lf 56628003266567) (lf 62127843434513) (lf 909407) (lf 16242221170)) (node (lf 1466419) (lf 1117012018828214424) (lf 3309933) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 133603213631667) (lf 1810525) (lf 3187075)) (node (lf 113811198697611) (lf 1126002723126591642) (lf 1925227) (lf 13825064995)) (node (lf 85772310036618) (lf 15503843527) (lf 2007157) (lf 113262583201856)) (node (lf 127005338427527) (lf 101553901283135817486237712) (lf 2048222) (lf 128658296356966))) (node (node (lf 13355786375) (lf 4353710855362368126998) (lf 6376087631) (lf 15369109520)) (node (lf 3422773267) (lf 12886450332) (lf 68727060930667) (lf 1015843)) (node (lf 1812127759) (lf 15638077641) (lf 66528440393785) (lf 1597536)) (node (lf 129204361715851) (lf 16309182611) (lf 3293443) (lf 129204361715851))) (node (node (lf 5033385995) (lf 66524816023607) (lf 827491) (lf 15369175064)) (node (lf 3691192343) (lf 106115557171377) (lf 62129856946257) (lf 11677958190)) (node (lf 53328528777233) (lf 14027432139) (lf 2056315) (lf 128656685744206)) (node (lf 4058562945234340462606) (lf 14967054547) (lf 3162411) (lf 4058562945234340462606))) (node (node (lf 1171471) (lf 67623924949019) (lf 127558852821158) (lf 10469810204)) (node (lf 119309428072601) (lf 1679555) (lf 4501537042520552914994) (lf 105565599039546)) (node (lf 1368227) (lf 114912858300615) (lf 4722929499901061333052) (lf 15704342624)) (node (lf 35737416572945) (lf 66526963769417) (lf 3162439) (lf 35737416572945)))) (node (node (node (lf 1335435) (lf 1089971177395601554) (lf 53332555816989) (lf 9663963152)) (node (lf 1187857) (lf 35738222026781) (lf 4501501009324950700074) (lf 1335392)) (node (lf 1286173) (lf 8486430125394151096454) (lf 112434676543674628493180980) (lf 15369502784)) (node (lf 1035927981061849222) (lf 114912858284177) (lf 8658067521) (lf 15436054630))) (node (node (lf 11208417415) (lf 101717107957911) (lf 4722803383716721393744) (lf 133050571571216)) (node (lf 14161207443) (lf 532543) (lf 131957302001868) (lf 105564793733166)) (node (lf 423372451578298382) (lf 50033081294923) (lf 4722911483303528562744) (lf 16107044931)) (node (lf 1053944578863022218) (lf 7852466261) (lf 3277079) (lf 1053944578863022218))) (node (node (lf 13624254603) (lf 35737953443865) (lf 1876195) (lf 133051108442136)) (node (lf 100615582834835) (lf 106115489988768) (lf 62129722499121) (lf 13087719478)) (node (lf 53330676293649) (lf 14832771277) (lf 8389615675) (lf 13825441870)) (node (lf 96768768688294) (lf 14564253847) (lf 3162419) (lf 96768768688294))) (node (node (lf 5301739535) (lf 4501284810151336165402) (lf 66528037642343) (lf 131951865233436)) (node (lf 1269787) (lf 1876169) (lf 134706483716307) (lf 12482986042)) (node (lf 368675) (lf 999913480378695822) (lf 1056879) (lf 1015904)) (node (lf 106114751783057) (lf 16711885013) (lf 3277139) (lf 106114751783057)))) (node (node (node (lf 873787397950750854) (lf 7852236853) (lf 68725987057693) (lf 102264245534736)) (node (lf 7674566190327676371080) (lf 68723570860061) (lf 138004481728715) (lf 15436374118)) (node (lf 121508719730843) (lf 7047028807) (lf 8121147507) (lf 133053792796736)) (node (lf 1400875) (lf 941365585509941392) (lf 8657969249) (lf 15704490090))) (node (node (lf 84122371432583) (lf 101167352135830) (lf 1859683) (lf 10939990040)) (node (lf 7748434236364146507923) (lf 516151) (lf 7584210991) (lf 11677728814)) (node (lf 4362346525) (lf 113813212455051) (lf 136905641238713) (lf 16644595832)) (node (lf 1433647) (lf 16443416787) (lf 3195173) (lf 1433647))) (node (node (lf 11476885643) (lf 136902151184567) (lf 1892455) (lf 10940022812)) (node (lf 12282175639) (lf 680003) (lf 132506990739664) (lf 12214640694)) (node (lf 106113677861009) (lf 1695823) (lf 8255266907) (lf 15435874394)) (node (lf 1450033) (lf 122060287918278) (lf 3326269) (lf 1450033))) (node (node (lf 3154239495) (lf 103916399583387) (lf 108807751488355205353373736) (lf 11678277678)) (node (lf 3959644179) (lf 1026937276964864194) (lf 138005018599603) (lf 126456320278586)) (node (lf 1368103) (lf 53331750412361) (lf 1007679) (lf 15705350250)) (node (lf 105564995960976) (lf 16711884953) (lf 3309923) (lf 105564995960976)))) (node (node (node (lf 4764917767) (lf 65424767508503) (lf 1826911) (lf 113259361976336)) (node (lf 1543675923) (lf 95509714816837451367415836) (lf 1062978719843958954) (lf 16107462768)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 7986896951) (lf 13826023502)) (node (lf 90068884478223274941366282) (lf 63228026183699) (lf 3187075) (lf 136355683172466))) (node (node (lf 1138699) (lf 1515577) (lf 133606435250403) (lf 13087473688)) (node (lf 116558702747794) (lf 4722659250934311747632) (lf 7449927759) (lf 128654538260526)) (node (lf 6509830169) (lf 5436448843) (lf 136905574121656) (lf 13825212494)) (node (lf 2287612463763440320526) (lf 14564368533) (lf 3326245) (lf 2287612463763440320526))) (node (node (lf 86321394720907) (lf 136351858475160) (lf 4353927054535982366758) (lf 13087506460)) (node (lf 1253401) (lf 1728707) (lf 1085497268139327664) (lf 131953610063926)) (node (lf 319523) (lf 4058707078566841499718) (lf 16846315707) (lf 16643981402)) (node (lf 35737416622097) (lf 122059885166742) (lf 3227973) (lf 35737416622097))) (node (node (lf 113809185431691) (lf 846779546229620890) (lf 136905372803273) (lf 12483584058)) (node (lf 6107389979) (lf 12027736542807803314182) (lf 1126034063570518194) (lf 136351925076026)) (node (lf 88858040197222780681601030) (lf 62128917192781) (lf 909375) (lf 16643981413)) (node (lf 32439284441139) (lf 4501428942933745877066) (lf 3285391) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ade31181e30d6d 0x7ae0f181eb0d5d 0x7ac30981e10c31 0x184e25a835e83d7) (w 0xde425a842306bd 0x12cc25a87448f4b 0x1ea619282f68f4f 0x1eae1b8831d06d9)) (q (w 0x1eb63c484b70d79 0x1eb425984c10d81 0x1ebe0ef82c48f5b 0x4a23d8c3eb0c91) (w 0x51415787b381fe 0x1ed63af86ff0842 0x1e6c3b483eb0c99 0x1ee61c5836c8f6f))) (q (q (w 0x1ec43b247bb810a 0x3fc37847b18f1a 0x1efe19283fc8f7b 0xbda3e0c43f08c9) (w 0xaac35543f587ea 0x109421a47c3855a 0x1bda3e3c1450f8b 0x4b23e4c75701fe)) (q (w 0xe1431447cb855e 0x12cc2c147cd8f12 0xaac12382248f9f 0x1f4e11f82368fa3) (w 0x1ea23eac02906dd 0x1f661b787d7868e 0x1f6e1c5838f05ed 0x7523eec33705ed)))) (q (q (q (w 0x65c14247df834a 0x34c0c1823a8fc3 0x1f961b984348fc7 0x19ba3f3c1e10589) (w 0x30411b47e9851e 0x1fb615886ae8fd7 0xf723f7c2b70d95 0x156437747f181aa)) (q (w 0x12e43c447f38aae 0x3fc09547f58962 0xdc23fcc1450fef 0x146c36d47d98fb2) (w 0x14843c647fb8a32 0x1d423fdc7fb0dc6 0x70a3fec4250852 0x50431147ff8332))) (q (q (w 0xaa43564801828a 0x82c00b4803855a 0x181c2e7480582d6 0x173e0b982030b6a) (w 0x201e19084630905 0x702404c291057d 0xc941ee480b83c2 0x11bc22f480d863a)) (q (w 0x203e28c84b908bf 0xc74187838905ed 0x204e063812c9023 0xb0240ac2b7027e) (w 0x16340a288178522 0x206e0c284669033 0xb0a40ec3f70a89 0xaa4161481f855e))))) (q (q (q (q (w 0x208e2a687009043 0x163c3b748258dde 0x1c8c3468016904f 0x1bbc08181050d1b) (w 0x1aa439d80169053 0x1c1434180169057 0x1a3c39380168d07 0x1bac33f80168d1f)) (q (w 0xb8c2d585e48cff 0xc1c1b4482d8b7e 0xfd61f883f4905f 0x426085800d0211) (w 0xbdc085c693002d 0x20c60fe826c8d27 0x20ce3a6851b0da1 0x20d6367867b002d))) (q (q (w 0x150241bc1850479 0x91c3b6483987ee 0x5d241dc6d50e16 0x5d233dc6d90cf6) (w 0x15a2354c7850d52 0x176c171483d8a92 0x1c5425a8706907f 0x5cc2d585be9083)) (q (w 0x113c22a84fe8b57 0xa0c02b82808b7f 0x59c0b5823c9087 0xb6c16f83de908b) (w 0x212615a86ae908f 0x212e38582ab0da9 0x213638c85170e2d 0x213e365851b0e31)))) (q (q (q (w 0x214636a851b0ed9 0xdba429c1f10595 0x16243b648558602 0x165c3b648578b1a) (w 0x164c38c48598b22 0x16543b6485b8e16 0x8d242dc85b0b36 0x22a42ec16702d6)) (q (w 0x217e1b7836900aa 0x1fcc37c855b0eb1 0xae415986ac90c3 0x217642e81748d5b) (w 0x19d2431c18503a9 0x160a432c291051e 0xa743cb48678a92 0x130c38348698cda))) (q (q (w 0xae4357486b8d5e 0xb8423546af855e 0x211400b486d85b6 0x1a2400b4845908e) (w 0x10e43b346898e3e 0x113c22a84fc90df 0x21ce15c81c490e3 0xf62408c81109b9)) (q (w 0x21de1f88875874a 0x120a0c6c1670319 0x21e626d84d9064e 0x21ee25c84b30f21) (w 0x21643b485930f35 0x114422a853e90b3 0x33c102823690fb 0xc9419484dc90ff)))))) (q (q (q (q (q (w 0xc941a383989103 0x1b02441c36f06e2 0x1afa442c791097a 0x221644284b70962) (w 0x19943b784110ea1 0x114c1a884ae910f 0xbb417883989113 0x223628485309117)) (q (w 0xb02447c30b06dd 0x8041364891853a 0x1b4c0bd87569127 0x225e1f58530912b) (w 0x70a44cc4a70ac9 0xdcc1b7489b83ae 0x227e22984ac913b 0x71a450c197038d))) (q (q (w 0x181c2ce48a38332 0x5cc00185b5114b 0x22a60eb81c4914f 0x16762cf859d0005) (w 0x15aa2cfc249112d 0xc41b748ab894e 0x22be0eb82c2915b 0x1942458c1d70589)) (q (w 0x1b12459c245048e 0x1f8245ac6ff0332 0x5ec11447e18512 0x22e61c682f6916f) (w 0x110a45dc17b038d 0x712221c16d089e 0x91c16248bd82f6 0x230614782c0917f)))) (q (q (q (w 0x89a461c20109d1 0x231e12488c5818e 0x17b2274c39b09d1 0x1d3a2f6c5db0c0e) (w 0x77c31648c98a12 0x6dc0f088cb8d82 0x232e0f588ca919b 0xf72467c2490e31)) (q (w 0xc1c1b848d18602 0x235614b865c91a7 0x235e017803307bd 0xda246cc3bb05ed) (w 0xcc1ee48db8602 0x120c26b48dd805e 0x238618483de91bf 0xbda471c1990dcd))) (q (q (w 0x144c29e48e5876a 0x23a6240853c91cf 0x8f2475c5610935 0x18dc00b48ed831a) (w 0x22942ed46378c7e 0xb322edc2e30006 0x1154473425f84be 0x81c11e463f8a7a)) (q (w 0x23be1038286914b 0x15a2416c82d02e5 0x10442b548f18a0e 0x1106227844091e7) (w 0x23d62c6859b0e35 0x106e20d82f10839 0x1fc220ec3850869 0xf0427e47f187ea))))) (q (q (q (q (w 0x167e28d859e91ef 0x23e62af82070a09 0x23ee159829104d9 0x160a47ec5170b05) (w 0x240621088ff8b1a 0xcce19783330bb5 0x240e193831d08d1 0xb02448c58f1121)) (q (w 0xd4c25649058b2a 0x12d41bc8360895b 0x12c4253848c920f 0x11e426e49098a96) (w 0x3fc15981289217 0x243e0a982cc921b 0x100a488c0ff0805 0x244e2ab833101e6))) (q (q (w 0x124a48ac4ad09ad 0x1bc09549178662 0xacc07881289233 0x11bc1f585329237) (w 0x247e2af8586923b 0x26c04c80230079 0x10b418383de8047 0x15342068402807b)) (q (w 0xdbc015885e9243 0x164028836c9247 0x249e28c8582924b 0x13f2494c20709fd) (w 0xdec1b0492b8a2a 0x4b2497c06f125b 0x6a4477493180de 0xddc21a49338aba)))) (q (q (q (w 0x24de1f58430926b 0x5d249cc40d0861 0x243a33bc6bb0cee 0x1794171493b8542) (w 0x24f62a785828bcb 0x161a355c2b70d55 0xadc462493f8aba 0x25061b98432918b)) (q (w 0x160a4a1c40d085d 0xc41ec49458a9a 0x534218494787ae 0x252e07f88fa9293) (w 0x25361b6802d06d1 0xf5a4a7c02906e1 0x15924a8c947061e 0x50c21949538a0e))) (q (q (w 0x8dc017818c92ab 0xde42174957846a 0x256e148826a92b3 0xffa4aec0ff0801) (w 0x2bc11b495f8842 0x177e2ef82e292c3 0x11aa4b1c5250ac9 0x121423249658616)) (q (w 0x25a623c853c92cf 0x10024afc40d12bd 0x10844a1496b81de 0x25b629c82369287) (w 0x15124b7c0ff04e1 0x35c1fe49718902 0xb8a4b9c3d707be 0x164429645e38bc6))))))) (q (q (q (q (q (q (w 0x136a4bac46f0a32 0x4fc21849778726 0x25ee037836092f3 0x10c24bec40d0865) (w 0x17b4171497f87c2 0x24462ad89108bdb 0xcea4c0c1450861 0x260e24e849b00b6)) (q (w 0x161a4c2c30707ad 0xbe43d24987885a 0x262e2c585829313 0xd8a4c6c2531209) (w 0x914162498f85f2 0x8dc01782349323 0x265612b85409327 0x2fa221c2e10885))) (q (q (w 0x5b422040a98152 0x8460b58210817f 0x144a0c5c1670315 0x5b4222444188aa) (w 0x83e0b5820e888b 0x6aa1d4c2df0751 0x5a40d741ab82d2 0x6b60b481ac835f)) (q (w 0x63a19dc2dd0675 0x1144403418f82ce 0xc3e16d830e8a27 0x1452106c16b0419) (w 0xb7419e451588aa 0x1f5e16e87d6867b 0x1212403c4510901 0x114c257448588a2)))) (q (q (q (w 0x120e2288482895f 0x232a417c42d105d 0x5840cf48cb8576 0x143e226850e833f) (w 0xbfa3e3c59b0f8d 0x5840d042d385a6 0xbfe22484768343 0x80a23bc44d0a19)) (q (w 0x57c0bf420382c6 0x12a622584a882ff 0x6721d0c2d70741 0x57c0c0419d82c2) (w 0x10ee0b2843a8303 0x205221ec1650879 0x34443b450d884a 0x21de21688e0902b))) (q (q (w 0x24322cfc5930b3d 0x108449048e18852 0x202615488089243 0x1fe220ec5970839) (w 0x58c2e747f9884a 0x173e2a6890082c7 0x2062480c16902e9 0xadc4634819855e)) (q (w 0x265e15b8226918f 0xffa199c2d50665 0x166c21849998a9a 0x23ee2a788fa9337) (w 0x24e248cc42b1231 0x1094094499d8842 0x26862cb842e933f 0x20424d1c4210801))))) (q (q (q (q (w 0x164c48e481185b6 0x169e2d38002923b 0xa2d4c5a90005 0x168c00145a18b42) (w 0xe2d280028b47 0x5ca2d2c5b502e5 0x16e40b945b58b6e 0x16e62dd81728b6f)) (q (w 0xb8a0b9c5bd02e5 0x178417145bb8bba 0x16f630385e685c7 0x171a2e0c6070b81) (w 0x18242d045c78c0e 0x16d630485b48b43 0x168a2ddc6090b75 0x18142db45a38c0a))) (q (q (w 0x177630285de8b6f 0x16e2001c5ff0005 0x17fc17145b98bfe 0x16c62fa85b085c7) (w 0x178a2d3c5f50b4d 0x17642e245df8bea 0x172e2ec85ca8b8b 0x16a22ebc5d90bad)) (q (w 0x59c00b45a98bb2 0x5b60b6801682cf 0x5a0b4c169002d 0x1a5c00b416b82d6) (w 0x178635080168bb3 0x5a2f1c69f002d 0x1a9400b45e78cae 0x17fe34d80168beb)))) (q (q (q (w 0x5d200bc611002d 0x3c0ba40098012 0x4e0098174801f 0x10ea0bac68502e9) (w 0xb6421e443b85b2 0x10ee223843a85b3 0x42a16cc44705b1 0xb8405f410b8e52)) (q (w 0x10f62278444817f 0x5d20b6c2e102d9 0x1cac2ec41758e52 0x111e39985e0888b) (w 0x179a2ecc7310bc5 0x1cdc2fa45e18cbe 0x179e39685fe8bc7 0x202200bc61d002d))) (q (q (w 0x146c3e845f58b1e 0x181615987f88bff 0x2442303c423120d 0x50c48c46098852) (w 0x18762c6899c8c23 0x258a32bc5191239 0x12e42c1465f8b22 0x1a5e117820c8d0b)) (q (w 0x1a6e007800902d5 0xffa34fc5570b05 0xd4c26d46a18662 0x11cc23a882c8d4b) (w 0x1cce0d6828688eb 0x20823e8c2650921 0xed447b47f98522 0x13fc1db85049013)))))) (q (q (q (q (q (w 0x1a7e25d869e91ef 0xda4483c0550679 0x227c26b491186de 0x247612982c0913f) (w 0x23ca4b1c29b0b55 0x14444b448f3852e 0x269e2088912934b 0x8ea4bdc37d12f5)) (q (w 0x14c0d649a98312 0x26b607781209357 0x1402458c8b109b5 0x146c2c149af8736) (w 0x26ce23c89149363 0x13724dac1fd0fa5 0xf7a457c479115e 0xe7c19949b7861a))) (q (q (w 0x26e619889988667 0x26ee2b584a509b5 0x160a07ac0f50801 0xa742b449bd8aa6) (w 0x26fe28485530822 0x59a4e0c4b50b05 0x7f43f549c38056 0x12a42ef85fc8fd7)) (q (w 0x25d20dac1b50953 0x15442c145fd8a12 0x271611f82c492eb 0x159a4e3c5550b05) (w 0xcc41af49c9894e 0x7e4168435f8976 0x27361cd83d89397 0x243a4e7c5070a81)))) (q (q (q (w 0xf7a4e8c2a104aa 0x17b41d049d3805a 0x27561cd86a08bdb 0xf5a4ebc39b07fd) (w 0x27661ff82f90736 0x2bc1d447a58f4a 0x11924edc3dd07ae 0x119223dc30508f6)) (q (w 0xc9c26c49dd860a 0x10fc24d49df89b6 0x26de06d89b693c3 0x22624f1c1450581) (w 0x151c2c349e58a12 0x27a605480ea93cf 0x27ae235832108cd 0x260a4f6c3790869))) (q (q (w 0x260e21f89e10692 0xa1a4f0c30d07b9 0x41414249ef841e 0x161a4f9c1a913e3) (w 0x14ac2b449f58ac2 0xbb418289da8a57 0x139e1cd84e693ef 0x8d24fcc0c10259)) (q (w 0xcc41b049fb840e 0x27fe11f82c093fb 0x22ba500c1f505a1 0x17240cf48af9282) (w 0xde4219419f8b6e 0x17260fa84da8b6f 0x119c23280330315 0x280e108823c9283))))) (q (q (q (q (w 0x126a3ebc3b30fad 0xfbc17b4a058956 0x11f42324a0787e6 0x11f623e89dc9413) (w 0xbda4eec0db13c1 0xb421fcc3fb07f2 0xd3c3d443fb84b6 0x11fc47347a98776)) (q (w 0x11042a048e785da 0x283612d85449417 0xa0414280b1041d 0x16942e3819c841f) (w 0xedc23183da941f 0x35c2a285410476 0x101c4b54a1184b2 0x285607f89189427))) (q (q (w 0x13fa199c39d0665 0xa44457496d92da 0x286607f8920942f 0x26a250dc0c1133d) (w 0x129c4a940d381a6 0x287610382829353 0x255a50fc13f0c39 0x10fc23e4a21840e)) (q (w 0x288e183846488fb 0x7b60f685b50b99 0x16d618487d507b9 0x25022e6c07f06e1) (w 0x1a123eac54504b2 0xc044ed4a258aa2 0x14c1b64a2785da 0x281619a8a049453)))) (q (q (q (w 0x159241ec5091079 0x131e284842f098e 0x62a0b1c21302c5 0x180c23b42138056) (w 0xd2446c44778bbe 0x23664e684008c07 0x85e10b83af08ed 0xdb223bc32106d1)) (q (w 0x3641ec4a2b8672 0x85c2b24a2d874e 0xcd43dc42178ad6 0x20bc1a584d68f73) (w 0xda2517c38908f2 0xe2445c4a31866a 0xe3423f889e9173 0xe3446d447f85ee))) (q (q (w 0x20bc483836e91b7 0xc044884907860e 0x2444190889e9467 0xe361c682eb0aba) (w 0x1f52472c34911c9 0x28d621f87d588f2 0x11a24b2c18912c9 0xea251bc1890616)) (q (w 0x2bc4c24a398766 0x28ee183842d07ba 0x28f605980ab0079 0x259a51fc2310a81) (w 0x2822520c4650652 0xe9c1eb43038606 0x20141414a098602 0x29160fe82349487)))))))) (q (q (q (q (q (q (q (w 0x1102523c47908c9 0x159a524c53f077a 0x1212525c5770ae2 0x273c2b44a4d8652) (w 0x294621f8966949f 0x294e01780af02cd 0x266a52ac30907b9 0xc1c3fd499b881a)) (q (w 0x296612986e294af 0xf7252dc1a5050d 0xfac30e498f931e 0xdc41c5833c94bb) (w 0xf741d987d894bf 0x22aa530c8770612 0x1ec09548ab8a96 0x29960f082c294c7))) (q (q (w 0x299e07b80fb0b51 0x29a612682990581 0x29ae0ec81db0b49 0x169a536c08503a1) (w 0xb02537c0f901fa 0x5ca538c28b0496 0x271a539c1d903b6 0xcd43dd49c78a3a)) (q (w 0xac0e6818a8f77 0x29de25f86d094eb 0x29e61de83b309f9 0x74253dc08103a5) (w 0x134c0e84a7d83e6 0x2a0621f8a7894ff 0x752541c08706e1 0xcc0ea4a85831e)))) (q (q (q (w 0x2a260d781d4950f 0xcf2545c1f303a5 0xd2c19d4a8d868e 0xa0a547c4a3093a) (w 0xcac011420b8416 0x108c4d040238136 0xd4c46f409b86f2 0x196032811c8657)) (q (w 0x4aa46fc3310805 0xdba4d0c0f30852 0x712548c3090106 0x10dc2494a9382ee) (w 0x2a5e236845a952b 0x2a661eb8a5307b9 0x5aa54dca3907b9 0x8342824a9d815a))) (q (q (w 0x2a36546836e953f 0x1f5e1b787d707b9 0xf7c1ec831f061d 0x2a8e0d988a69543) (w 0x167a552c1850475 0x59c0ea459f8a12 0x62c2354aa782d2 0x21dc1d983dc8317)) (q (w 0xe443114aa98612 0x2aae0f081df0ed2 0x128a556c30d08d5 0xc1c2354aaf8356) (w 0x62e183818a9563 0x229a559c18d1405 0x185a0bcc17d02f2 0x21f43c0417d83c6))))) (q (q (q (q (w 0x2ad60f08990914f 0x113c2288a230ee5 0x234c3eb803c956f 0xf243ec47d7860e) (w 0x10e422d43c98766 0x2aee18384689573 0xf7255ec39103ed 0x9aa55fc3290642)) (q (w 0xb42354ac18332 0x5dc0e3402b8056 0xbac4068a329587 0x9ac0bb8a44901b) (w 0x11e42334a338382 0x2b1624b833c948b 0x1392563c4630319 0xd2c2514ac98872))) (q (q (w 0x162c49e4acb893a 0x1ec036861e927b 0x1b544098644959b 0x1f0c42486ca959f) (w 0x21262cb89ec8f87 0x1f2a4f6c07b0259 0x78440f4ad1818e 0x1c2c0a1861895a7)) (q (w 0x2b5e078866095ab 0x1e72400c80115a9 0x14842e74ad58b32 0x2b2c257849c95b3) (w 0x256e2a7895a895f 0x111a565c07b0e0d 0x2b6e3be800f0012 0x1bd400780090cfd)))) (q (q (q (w 0x3c004868c95bb 0x5a40b381ce95bf 0x2b860ba800f0012 0x270a571c2b70cf5) (w 0x270e0e881cf00a2 0x1b22572c25515c5 0x2b72573c2b70566 0xae43554add8026)) (q (w 0x2b860098ae08d57 0x27f23f7c2af0fdd 0x4c3414ae986fa 0x2bae3878009001e) (w 0x2ba62c0857f15d1 0x23de27f88f70a29 0x2b94576c2af15d5 0x2bbe1bd843295cb))) (q (q (w 0x24823f6c7ed0dcd 0xbe42354af18662 0xdec1c2874895e7 0x1034207867495eb) (w 0x2be60b3823c95ef 0x2bee33983eb0c69 0x2bf63af83eb0c85 0x120a3f6c8030fd9)) (q (w 0x103c32d4483957e 0xe9c55048038de2 0x2bfe0c1823c957f 0x1b4a580c40d1345) (w 0x24da581c6b5056a 0x157c1054b05882e 0x198c20b87608417 0x23243a54b0795ee)))))) (q (q (q (q (q (w 0x2c2658384309193 0x2c2e2bd85710a61 0x25f2586c5610359 0x6942514b0f870a) (w 0x26be28389ae9623 0x292a443cb07110d 0x15c45824a4b894e 0xbc0e945818b02)) (q (w 0x110a589ca9d0052 0x2c56250849f0aba 0x14fc2a083290901 0xef417689708903) (w 0xe5a4b8c4810882 0x13c42214b1785e2 0x2c6e23c84d89633 0x160a07ac55b01e9))) (q (q (w 0x166c4c84b1d8b36 0x2c7e56681c29323 0x266a22cc51d08b1 0x14ec526499b8ffa) (w 0xca418f87c09643 0x2c8e25b85828f83 0x1e8a592c0590219 0x215e42b876f0b26)) (q (w 0x209e47a88270e15 0x2642593c2570469 0xc9c2424991829a 0x2cae12b85449653) (w 0x13cc596c0b50421 0x2cc61988796965f 0x2cce1eb832112a1 0x2262029c053039d)))) (q (q (q (w 0x2b41084b35881a 0x74a59bc23b046a 0xcf43d5405380a6 0x5243fc47ab85d6) (w 0x96c15082cc8293 0xcc191803a9673 0x1b42191c3dd01da 0x4aa59dc6df06f2)) (q (w 0x3c41364b3d81e2 0x1ec3684297852e 0x179403985a8967f 0x2d0e25e87fe9683) (w 0x294a21ec2e10879 0x114c2564a5385be 0x2a062ae8a80895b 0x19ea469c42d11a5))) (q (q (w 0xb743014b4584aa 0x239616f88e48c07 0x261259cc1531671 0x15844f94985885a) (w 0x1fe62c787f893e7 0x2a4246dc42d11b5 0x4c34d4a91885a 0x2aa62168aa88d37)) (q (w 0x22aa41ec5891079 0x36c57f48ab8b16 0x244e213891295ff 0x1fda4d3c427134d) (w 0x10b42da44298852 0x1fde17788e68b6b 0x29a2473c42d144d 0xaa45384a278b12))))) (q (q (q (q (w 0xe362c2838c94d3 0x16da424c4231091 0x2c3f845b78b2e 0x24ae438892a8fe3) (w 0x23ca2f6c2d70bd9 0x15444f248f38a9e 0x241e216890693cb 0x1f5a406c42d1019)) (q (w 0xaac55a47d7885a 0xf2616f83c894e3 0x23f2240c87d0901 0x162c2b24ab58b12) (w 0x26fe2c489be968f 0x25ea4e0c5971381 0xfbc508497b8856 0x260e2ae89829423))) (q (q (w 0x24725a4c58f0ad1 0x1084219491d8b26 0x2d3615681c29697 0x256a530c00b14c1) (w 0x57c0bc495b8552 0x1126224847482f3 0x10d223ac4b11315 0xaac4c84b4f8b26)) (q (w 0x1f9e15687e69323 0x160a263c57d098d 0x1654458457d8b12 0xac61588a329163) (w 0xcea154c2a9142d 0xcee24d849d00b6 0x10a234dc1750d35 0x10b450444298566)))) (q (q (q (w 0x285e1f988e69413 0x27922dbc4230b6d 0x166453845918b22 0xf261e383c893cb) (w 0x245a519c5491569 0x108c4e049178976 0x1a7e213869e9383 0x24724bdc4b512f5)) (q (w 0x10b4530491d829a 0x11d62a5847494c3 0x522512c51d1449 0x16643f341498b36) (w 0x131e2b784c68fcf 0x22ba154c59b0551 0x1bd456e48af8b36 0x274e01489d294e3))) (q (q (w 0x63a55ac1831405 0x18ca56ec03308c6 0x19825a8c74f06f6 0x6ba5a9c60d06f6) (w 0x7425aac1cf00a6 0x114c19d4b578932 0x2d6e2278b5985e6 0x84610880070319)) (q (w 0x2d76228845309b1 0x12025afc30f07b9 0x5d40b34b61830a 0x2d8411d4b63801e) (w 0x119c4f5848496c3 0x126c02d81aa93d7 0x11e429f4b65893a 0x188c1be873e96cf))))))) (q (q (q (q (q (q (w 0x3c0098aa686fb 0x2dae0ba8b698012 0x2400780130889 0x2dbe00985e296db) (w 0x2dc63c08009001e 0x2c2a269c4d30935 0x2ac0834b7387d6 0x7c45ae8ae096eb)) (q (w 0x2de61598a7096ef 0x2ddc5bdc2b90ced 0x9fc586828296fb 0x8da586c00d0156) (w 0x104441e4b7f81ae 0x2e0e2af82809703 0x1e125c2c20711ed 0x2e1e3c0877d0a12))) (q (q (w 0x178c415850915b5 0x2e1c004800f0026 0x2ae62378ab89713 0x24007801302d9) (w 0x6144f54b8b889e 0x2e3e0098166971b 0x1e625c8c175001e 0x2b225c9c79d0a12)) (q (w 0x283a2bbc57b0aee 0x16e42ea4a0f8366 0x2b2615b86d28bab 0x11de403832708ed) (w 0x16a25cac40d1155 0x105c4554b97818a 0x2e6e34d82869733 0x8ea5c1c2071705)))) (q (q (q (w 0x1a6c11b40318062 0x2e7e2b0849c973b 0x2e8605f830d08d1 0x292a220c2070881) (w 0x36411b4a4b8a12 0x2e960c282349747 0x26be20089af0ad1 0x13925d3ca491655)) (q (w 0x9742a044e58a92 0x3c00986369753 0x2eae32380090c8e 0x4c00780090bcd) (w 0x240b44bad8eee 0x23da5d7c1750026 0x10b439e4bb19716 0x3c00486889767))) (q (q (w 0x9ba5dac7430026 0x12f43c34bb78566 0x3c43314bb98982 0x2ef609584291777) (w 0x25025dfc2b31685 0xacc5604bc188f2 0x66425e84909583 0xcc43a84bc38ab2)) (q (w 0x15641374bc58e7e 0xacc15a86c8978f 0x224e2aa88929793 0x18225ddc0ff1775) (w 0x14c33f4bcb8662 0x15542a886f8979b 0x2f46290878a979f 0x89e100851f044d))))) (q (q (q (q (w 0x24da5e9c5930865 0x1ff4378863b0b26 0x4c004868e97ab 0x51c00b4bd7801e) (w 0x3c00980090bc2 0x23762c288dc828f 0x1a325ecc0f30cb5 0x4fc3114bdb8852)) (q (w 0xacc0e1413b8276 0x2f7e007801697bb 0x2db25ebc76317ad 0x4c56d4b6d8ee6) (w 0x1b40bd887295b7 0x196c03689a097c3 0x2f960368bdc97c7 0x160a49bc9370c95))) (q (q (w 0x50c2144be796fa 0x6645f24be980da 0xe4426e4be5897a 0x2fb6215836497d7) (w 0x9b249ec2b31279 0xef428a4bef8566 0x91409e82c097e3 0x34406a816897e7)) (q (w 0x130c03d887297eb 0x2fe609b866497ef 0x160a5fdc06d0f95 0x114429e4bfd8566) (w 0x7ac38a4bff88aa 0x2b5415f41eb919a 0x12f43a345f58bea 0x7bc16748cd8986)))) (q (q (q (w 0xb7c174892a9803 0x81c2804c0385c2 0x301e2ad8402980b 0x15b4145824d057d) (w 0x1b40954c098af6 0x19c2144c0b81fe 0x303e20985de981b 0x17924b1c29912c5)) (q (w 0x24d2608c4150826 0x1054607493587ce 0x304e1f185de981f 0x1f9a60ac32d0c11) (w 0x19c1b74c17847e 0x223e041888e9833 0x24f260dc1a703a1 0x2245444c1d8962))) (q (q (w 0x149e29382c0983f 0x149e29385730ad1 0x1fe2610c0fb0b39 0x12cc49e4c2383ae) (w 0x163c15982c0984b 0xcd42504c278522 0x3fc5f74c298956 0x65c0eb81d09857)) (q (w 0x30be1238c26985b 0x2c3a110c22104d9 0x32c2ce426d8b16 0x30c610f82c0961f) (w 0xe541fc89a505ed 0x176a1c9c90b0726 0xacc14b43958632 0x109448642978a9e)))))) (q (q (q (q (q (w 0xacc1108582884b 0x224e15988928443 0x1484486c4c10b05 0x7843fc4c338566) (w 0x163c15989fe986b 0x1ec5a64c378522 0x129c1988bc29873 0x118418b82fe9787)) (q (w 0xcd41b642ff88b6 0x22041a982f6862f 0x86c096446189b6 0x22060fa8bea8437) (w 0x2c3a5f5c0f71841 0xb6417f4b0f8192 0x1dc03985a685ff 0x30ee05a820c9843))) (q (q (w 0x26ba230c3bb08c1 0x26be2a7840d01fe 0x20f261ec59b13c5 0x149c2c14c3f881a) (w 0x310e1488c3e9883 0xacc07f8831135d 0x17cc1f648318a9e 0x8fc4f143ed8b76)) (q (w 0x9ac05381628b77 0x2c4a053c2b304de 0x614552823500a6 0x9ae15989c682c7) (w 0x4b4095801f17d5 0x26be1598a248be7 0x143a4e3c55917f9 0xebe2978533075e)))) (q (q (q (w 0x1f3a287c3e11091 0x1ec2144b138566 0x311e0388b4c988b 0x160a605c2b31815) (w 0x21ec3c34c498556 0x91c16047f58fea 0x152c2a6875890f7 0x31362a4875c9897)) (q (w 0x313e3d1840d0ebd 0x1d7a628c02501d5 0x22fa629c7a30c3a 0x1f840e14c5583be) (w 0x5dc0df47e18586 0x304142823b032e 0x4ac096828901de 0x27c20dfc5850586))) (q (q (w 0x3c57c49f18346 0x1a6c0ba80130012 0x1614153828295f3 0x168c2d98100854f) (w 0x168e2d38a728203 0x22422d9ca250f29 0x1c2c332884b1076 0x74c33b484b8ede)) (q (w 0x75c03381770376 0x17562ea829e8377 0x315e206854d0ad1 0x1982626c54d1899) (w 0x16dc3c84c59853a 0x3176577861498b7 0x10ca62fcb510865 0x1140e34c61910e))))) (q (q (q (q (w 0x1e842a9876098c7 0x19dc565812c98cb 0x31a604481d498cf 0x1d22635c4b10eb5) (w 0x1b7a636c4bb0962 0x18b2637c6db08f2 0x2bd657a861f06f2 0x1d12632cc4d18c9)) (q (w 0x210a638c4c30982 0x45414148438b0a 0x1da2639c5850232 0xdec39e4c758b16) (w 0x31de2188435081a 0x29664598a590c71 0x22ce45988cf0c79 0x1102467c68b0201))) (q (q (w 0x11e45b38545077a 0x4c0078106877b 0x154c2ab8792820f 0x22f626088bc96cf) (w 0x20fa63cc23f0f5d 0xeac19f8073161e 0xc6420084031342 0x103c09484330862)) (q (w 0x1dc5a04c7b81e6 0x26841cf83ab067e 0x10c418c84010806 0x154c079840f0866) (w 0x77c63c81be873f 0x22fc0dd812c9683 0x31e6438877c8377 0x161414088430359)))) (q (q (q (w 0x2b6e3be8ada98fb 0x16145c589010939 0x31fe203897e893b 0x187a623c1df188d) (w 0x1d22640c74d18aa 0x8a2641c4c3096e 0x59c11a41bb8376 0x2d2e2068b4a8453)) (q (w 0x32163ce840d0eb5 0x321e319840d0c41 0x2a2644c07b1341 0x268432e4c8b878a) (w 0x1d6a646c7091596 0xa1a337c66f01e6 0x324634d8c8f9202 0x2ffc2c2812b01de))) (q (q (w 0xfdc33b8acd0f86 0x712649c42d0262 0x86e0ef87af0436 0x1b543118c958986) (w 0xf6a64bc70b0e7e 0x1a6c1534c99861e 0xa9e1fb8bff020e 0x1c1a649cc9302a2)) (q (w 0x29ca640c6d11902 0x22fc1f182990bbe 0x1884123861d13c6 0x186c30786250c62) (w 0x177e1bd837706ea 0x10ca307c51b0b9d 0x18ca2efcc5d0bbe 0x177c3d186e518aa))))))))) (q (q (q (q (q (q (q (q (w 0x1c2442785ce8bbf 0x3154369461b8e36 0x1b92312c40d0ebe 0x177c64386250436) (w 0x2b3464084c30c36 0x209c0988acd192e 0x186e12388908bbf 0x1b44383874d0cc2)) (q (w 0x186c33146258e9e 0x31ec339461b8ebe 0x153439a877f0d46 0x186e261861b0c1e) (w 0x1534448c29d1881 0x186c36986590dc6 0x268433a461b8986 0x186e03d861b0ec2))) (q (q (w 0x1974365854d18f5 0x1a04381871b0e12 0x221c312861b0e1a 0x177c0a8884b104e) (w 0x19dc21681311926 0x6cc2ea45df8f86 0xb0c0e18251049a 0x298a2eac1df0f5e)) (q (w 0x41c143461b8cde 0x1d7a083c5851202 0x632312c6731342 0xfdc50880bb18a2) (w 0x110412c80d70476 0x2dfc1fb815b0a82 0xf6a05dc5df04b2 0x2844220c4630752)))) (q (q (q (w 0x322c0758037031a 0x207410385410476 0x5445bf83f701ae 0x177c12c887f0176) (w 0x3ae549823a8177 0x6fe162823f037d 0x1614103843f11ed 0x2b345a0861e8cdf)) (q (w 0x212e5a086308e07 0x2b0a0dfcacd037d 0x28465c188a5032e 0xa2450888fd0c5d) (w 0x1884319854d1882 0x2b3406b81bf03be 0x321a0dfc6770986 0x19dc56681bf1682))) (q (q (w 0x18be1bd8bd2837f 0x2b3438181bf1095 0x2d0431141bf8cee 0x6fe33b8acd037e) (w 0x6fa381c0d71421 0x2ec42d85df0262 0x25f20dfc6af085a 0x1c6c384884b8262)) (q (w 0x1c2c383861906f6 0x2ec42d842d037e 0x19bc4df874a837f 0x310446684c10e8a) (w 0x19843a7829d0a9a 0x19be443874d1766 0x1c0c5bf828913fd 0x22443b04703840e))))) (q (q (q (q (w 0x145c2e748918cc6 0x130c620829d0ce2 0x19d41cf87a092fb 0x25f439c87830d4e) (w 0xe7e63284c31122 0x1994448c29d1079 0x1c0c1cf876b0ede 0x221c42d807b0c4a)) (q (w 0xe7e42d866f0986 0x18960cb801d038d 0x19dc2168131073d 0x5442ef80bb0d5e) (w 0x6fc0a88c8d037e 0x4c421686af0cee 0x6fe21487008177 0xe7e09680c101d5))) (q (q (w 0x1fe22efc54f0ec1 0x10a20dec429037a 0xa443fc826f0372 0x29aa0dcc55b01fe) (w 0x70a137c12b17d6 0x3252132c12b04ca 0x964075466f8b36 0x130c33786c901ae)) (q (w 0x1c0e21686ed03be 0x1bfc2ea859b1095 0x185c261837b0e06 0x19f437986ed0dde) (w 0x43c2168acd0262 0x2eca0adc59b02b6 0x1c0e26185d58c0a 0x2b34368821b0c3d)))) (q (q (q (w 0x1d8210dc59b085a 0x1b4a425c1df0ff2 0x1882337c66f188a 0x86c337885b988a) (w 0x86e2168acd0e06 0x2cbc1ed8033158d 0x2dfc40e85410476 0xfdc10d80d704b2)) (q (w 0x8ea10dc7ed0cee 0x1752337c177047e 0x212a2eac42d159a 0x19bc1624703988a) (w 0x1c0c42d466f838a 0x1fb4098815b0baa 0x1d420adc0bb0cee 0x1756378873f188a))) (q (q (w 0x2ec33b813102b6 0x322432d415b885a 0x1d3a381c6ed0dde 0x10b42618bb3037a) (w 0x27c1a28394837b 0x238421984310762 0xa3c20781110226 0x1d045d98ad70cc2)) (q (w 0x1ec039871d0d0e 0x2ef42cd842d00ee 0x196428d8672813f 0x10c41978c128223) (w 0x8fc0fe8b7e8227 0x4c404f8702865f 0x10b405d87ed0cee 0x4c42ea815b02a2)))))) (q (q (q (q (q (w 0x27e21680bb0cee 0x1b9c56584290e11 0x19dc216809f02b7 0x1b9204fc1310176) (w 0x65c5a640bb8a9a 0xe562cd881e868b 0xd0c0da43b1828a 0x11920dac5650ad2)) (q (w 0x160a2eac2e105b6 0x1c0e2cd8661855e 0x5142cd82af0589 0x212e2a687a2903f) (w 0x5142cd82af0375 0x10cc19f84028377 0x29bc095433f8816 0x1f862c287e090b7))) (q (q (w 0x2d9c3ac85510eb9 0x284634d895692fb 0x2f7a083c69b020d 0x432531c0090026) (w 0x2212549c005000e 0x1112561c7ad087e 0x4c5c5800f1782 0x3fc3644ad78012)) (q (w 0x2d9e0ef8be49683 0x1bba114c16b0451 0x177a5e0c61717c6 0x91c0dd4bdf8ab6) (w 0x2f8e07f875e8377 0xabc4f681bb0e99 0x22d43ca41bb828a 0x5141578264916b)))) (q (q (q (w 0x304e2618bb484cb 0x31562168c518cee 0x2ed262ec54d0e9d 0x3bc3f04c7b885a) (w 0x5142cd82af0256 0xb1410e8bf68fc3 0x2fde0a2859b055e 0x320633b807b0fc1)) (q (w 0xd840bd831305a5 0x65c02381c706ca 0x258c14288cf0bd2 0x98c2c28289053a) (w 0x3bc390868b0ea6 0x1f5417083928627 0x147c3ab875d0727 0x18843818bff0a42))) (q (q (w 0xfdc62a86d30eb6 0x1de439785a28bd3 0x228414245a383c2 0x4b4095822301de) (w 0x1c0c0a282af0b0a 0xa12111c28900f6 0x4ac0778a6f0c4a 0x1b34312ca73025a)) (q (w 0xa6411186d70cf2 0x51415785850512 0x30c4096422380f6 0x1ec0a2859b055e) (w 0x1aa438182230cf6 0x77c0f081d70bd2 0x19dc62a8c7b1902 0x17a648082848447))))) (q (q (q (q (w 0x4060bd8c630201 0x32c080810f054d 0x1d5c096812b0192 0x152c6268759146a) (w 0x1ec1fb8263028a 0x1b4c390868b0446 0x31ec64081e10eb6 0x1d84157867718aa)) (q (w 0x17dc2fd82fe8203 0x4b409580cb14de 0x1e5c51a878f02f6 0x1b94353873918ca) (w 0x19dc0ed81e107ee 0x155c2a68573055e 0x4042a6879d0aa6 0x51464081e10446))) (q (q (w 0x19dc63d807b18aa 0xf14220818c8203 0x3b40748025040e 0x8dc43f881d0a82) (w 0x40406b82590476 0x216a080c09f07ee 0x51415781bb0196 0x4ac07785e8821f)) (q (w 0x88e0a282af0b0a 0x1c0a080c10116e1 0x91c40f42a78a36 0xf1662e82a685ff) (w 0x2be2220c5170e95 0x1b4406b842d0e86 0xf162168bb3078a 0x32c09583130ec1)))) (q (q (q (w 0x166c4f181bb0192 0x19dc03d842d028a 0xbfc0ed86d3055e 0xf1436982470a36) (w 0x315408085230cee 0x168c513879c8377 0x10fc55642ff83c2 0x71c0bb817b0f12)) (q (w 0xa1410581970bb2 0x1e644f9812b01de 0xabc2c2861b0f22 0xc4e144807b028a) (w 0x2d74144807b0445 0xa9c2ab85530626 0x6ec64081d703c2 0x31540808677078a))) (q (q (w 0xd9449a81128627 0x161414c86248227 0xa2403d8145055e 0x1b3433c86d70dca) (w 0xf140dd8c810626 0xc4e33b8c550202 0x5142cd82af10f5 0x16b62d680cc8b47)) (q (w 0x17de2cd840d1881 0xc4c2d181450dca 0xabc62a81010376 0x6ec18985a30176) (w 0xa642dc40bb8202 0x7406685af0ec2 0x2841428197038e 0x7640ed812b01de))))))) (q (q (q (q (q (q (w 0x37c2c287e113da 0x86403d8145055e 0x6ee34587530512 0x7417f8b5d0445) (w 0x3e41428197038e 0x27b409580ef01fa 0x1ec0a282af0b0a 0xa240dd87e103ae)) (q (w 0x88a0ddc67700f6 0x1ec14481bb0d22 0x35c57c41bb8cee 0x2be2111c7550176) (w 0x17dc17fc0d70f0a 0xf1405d81bb028a 0x88c62a8101055e 0x4042a682fe8203))) (q (q (w 0x1bb205dc0bb0446 0x51433b84c3037a 0x32c1374101885a 0x51415789ed04ca) (w 0x19dc0ddc28b00f6 0x1a2c3a98bb30dde 0x16ec40e41bd8e42 0x30cc3ad875708f2)) (q (w 0xabc33b81bd14ca 0x177c37781450b36 0xf6a0dec6ef0da6 0x3b45978025158e) (w 0x20745bf85410476 0x6f406b802584b2 0x6f6080875f07ee 0x29ac2d282430589)))) (q (q (q (w 0x166c1578129161e 0x1c740398223828a 0xa2c30287410d0e 0x3fc3688677051a) (w 0x166c11088e084cb 0x99407f855b028a 0x88621686ed0da2 0x86e0a2821b0c2d)) (q (w 0x1bdc37e83930df5 0x77c10d8c4517fe 0x148428f81d703c2 0xfdc0a2867717ee) (w 0x86c62286c88437 0x6f411081450e06 0x19dc04f80bb0202 0x86c62286fe8437))) (q (q (w 0x4040de8221028a 0x40633b809f0176 0x9210dc55b1045 0x1d32012c0d707ee) (w 0x40401286ff188a 0x19dc04f81bd0436 0x9605d842d028a 0x130c12381bb13c5)) (q (w 0x1d4c34587210da6 0x166c15786ef1766 0x29cc039810e813f 0xa2c28d88bf0446) (w 0x1d0436880ff051a 0xabc376871d0d0e 0x148c21681450b36 0xa9c3644101813e))))) (q (q (q (q (w 0x404087cc450986 0x278a080c09f028a 0x166c15786d1048e 0x51404f8101021e) (w 0x27c33b4101885a 0x27e33b81010436 0xd8a080c2910ec1 0x310460883770be6)) (q (w 0x130c0a2859b055e 0x29ac2d5876100f6 0xec40ed81d9049a 0x4043a9868b0e42) (w 0x1bbc08082c11766 0x43e0a2859b055e 0x130c15789c5073d 0x1bb40a2859b00f6))) (q (q (w 0x7c08941bb885a 0x29cc095812d14de 0x166c157840d0532 0x1c0403d84c3028a) (w 0x1ba437986ed0376 0x27c087842d0cfa 0x10b43a741138cee 0x5140898c450522)) (q (w 0x19dc05d8025021e 0x130c2fb87008227 0x43c21681450dda 0x2fba0ddc2af0cee) (w 0x166c15789e3065e 0x43c08981bb01fe 0x2ec012809f0cee 0x27e5ef8824804b)))) (q (q (q (w 0x5a2012c0bb004a 0x161414088431326 0x414081868e8177 0x44e15781b8821f) (w 0x2fba0dcc1990561 0x945eb41bb8fd6 0x6f62c28a8e804b 0x2d1a107c585041d)) (q (w 0xccc200421b894e 0x12ac4bb42218806 0x996206878e8447 0x312c3b085570f2d) (w 0xa9e466858284df 0xac63a384a70e91 0xbfe33d824716e1 0x3c00480130bc1))) (q (q (w 0x2400985d88627 0x2c64240432f801e 0xe4e2c28b648667 0xec627e8c3b09fd) (w 0xb7455743c58b0a 0x160a27fc2e10022 0x9457545a3909e 0x16e61fb87d4804b)) (q (w 0x249a2ddc7ed0b05 0x4e432e45df8982 0x17de09c8b3c8be7 0x19722fdc19912dd) (w 0x103c489461b881e 0x1a462aa86e68c4b 0x111a366c32d1241 0x2400780130a3e)))))) (q (q (q (q (q (w 0x147436d46e98cf6 0x2f4437047038a3e 0xa9c33b472f8e06 0x2eb23eac72f0f33) (w 0x15643c947e18ab2 0x160c3f5cbcf0dfa 0x28323f6c72f119a 0x15443cb481f9492)) (q (w 0x1f563ea88238a92 0x1d7449d89a70ce1 0x1f543a587930f42 0x209633b80250fda) (w 0x323a42dc2a118f9 0x237c3ae487b8b0a 0x19c420b887b01de 0x152c11281fd10b6))) (q (q (w 0x1df43c987a102f6 0x1f54370878b0e96 0x94412823f0fda 0x1daa3eac72f0cee) (w 0x23343ea876712ea 0x207a3eac72f0cee 0x1fb60bd8439152e 0x1b943c787a10f2e)) (q (w 0x96c39788cd0b1a 0x1fb43b2481f90ae 0x207c3b386d50ed6 0x1cbc3ea885704b6) (w 0x1cbe33b88cd004a 0x31ba3ccc7eb0f31 0x10343eac5070436 0x1b9412d8839103a)))) (q (q (q (w 0x145c28f86e30dba 0x1cbc22b80250f32 0x147c36947ed8fd6 0x24023f6c7ed0f32) (w 0x83e4a0820f08a2 0x19dc46689751759 0x83e150820e903f 0x96c41c87d51039)) (q (w 0x145c28f86e30dca 0x154422b8b07103e 0x1cbc3f6820f175a 0xb2a2a8c025087a) (w 0x3fc5db82891136 0x1e7c3ae825b00f6 0x1bf40cc87990a36 0x19dc46680250fd6))) (q (q (w 0x15443c9874b0dc2 0x19c4312875c8f33 0x1d2c3c98799041e 0x1cbc21e80250aa2) (w 0x23344ba8766841f 0x1dac36a851f0cee 0x96c40e420f841e 0x215c2dc879c8aa3)) (q (w 0x1cbc21e858d0b2e 0x16e43b44625841e 0x18943b788570b16 0x83e21e872f041e) (w 0x1d1c336807b0bed 0x4e45de45b98df2 0x1bbc39e866300f6 0x189628d8b708bef))))) (q (q (q (q (w 0x146c3694671968a 0x4444d0872f8ebe 0x1832088cacd054e 0x1d7a3ccc1390286) (w 0x31f23eac7950aae 0x55c16747eb8d36 0x2b5c56688bc8fdb 0x7d40eb86770cf6)) (q (w 0x207e12d887d07f6 0x2504228869b11ed 0x1a6a412cb8b0b0a 0x2e2c47b83c508aa) (w 0x9440f885b8b0a 0x22f456b481f841e 0xb2c0eb86770cf6 0x55c5668153054a))) (q (q (w 0x207c12d887d0cee 0x26842fb487b804a 0x21ec430811090ff 0x207c098815302ae) (w 0x2462088c677004a 0x1634354481f81e2 0x2d0a088c11110f7 0x29c45da8bad00f6)) (q (w 0x941fd81d70cee 0x165c2c6879c9137 0x1bec0cc87908b2f 0x83c44d885a9143) (w 0x2bd42cb8c6090b7 0x4c40a981571137 0x446012811110b6 0xbcc2288397113d)))) (q (q (q (w 0x1fac0fa885b85de 0x5a467c2a1059e 0x3c5da841715de 0xc4c0a380130012) (w 0x21f435483fb03ea 0x51e01288cf04b6 0x2d74467c69b1761 0x216c34d49138b0a)) (q (w 0x244c0fa8b8b11ee 0x16340a349138b0a 0x51e01289130d52 0x233a489cb5d020d) (w 0x9bc2c148cf8b0a 0x1b9428d87a292df 0x244e0a9891292eb 0x244c164885b0fd5))) (q (q (w 0x83c012814702ae 0x2ce408341478222 0x160a489c25b10fa 0x20943fd49778b2e) (w 0x244c466826f12ee 0x19dc1078111028e 0x2dfa088cbd7004a 0x3aa0a3c0d713d2)) (q (w 0x55c50040eb81ae 0xb2c0a982a4841f 0x94088825505a2 0x2b3446680ea854b) (w 0x83c15281d70cee 0x3ae012811104aa 0x29c45d688610371 0xb3414488cd0373)))))))) (q (q (q (q (q (q (q (w 0x9540ab82d103ae 0x209603d86ec854b 0x9408882a50ced 0x9540a989ca854b) (w 0x228c0be86fa9227 0x2b344fc823b02ee 0x16e44668acd073e 0x44412a89130f32)) (q (w 0x19dc07582a5004a 0x5f606b823a81d7 0x954107885b10b9 0x1dea152c0250222) (w 0x1aa45d686691732 0x55c166828910ba 0x1e1a2dcc2551276 0x1e6444d485b8a3a))) (q (q (w 0xa9412a893b0b72 0x3ae012811101d6 0x4c40a9881f0cc9 0x3ac5eb41118c46) (w 0x114c1c940eb96f6 0x3c4a08444854b 0x134445e80090026 0x19ec5c5839308a6)) (q (w 0x16e60eb86ab0cee 0x10cc2fb89a116a5 0x207e4438799159a 0x19dc1078acd0b71) (w 0x16e601280eb05a2 0x12bc44dc4531201 0xe4e2c28b8b0726 0x244e20b81390b6d)))) (q (q (q (w 0xe4e2dc839301d5 0x19dc0ab8153103d 0x16e601286ab0726 0x16343808b3d0ce9) (w 0x2b340a981310b72 0x1aac33b839302ae 0x21fc32d45b9804a 0x4443784675977a)) (q (w 0xe4c0ab85b90e7e 0x160a088c0250d56 0x1e821c9c25b0ce2 0x1bf22dcc5550a9e) (w 0x16e62dc87010a92 0x96c42b809f0725 0x304c01286ab0222 0x146c37f41118cee))) (q (q (w 0x54c16743938d92 0x207e5ae81070542 0x2e2c2c28b59020d 0x44443fc93b020f) (w 0x24024bbc02501d6 0x2e2c2c281bd16b2 0x41c4c9c9f3037b 0x3ac40f8977058e)) (q (w 0x19a240fc111004a 0x12bc480877b1226 0x2ed45c58bd70d52 0x207c4c982a10b0a) (w 0x207e01280eb0222 0x41a489c9190c45 0x41e08880eb103e 0x4465c582a50d35))))) (q (q (q (q (w 0x2dfa152c1350cc9 0x3ac08382550222 0x954075887f004a 0x962168025020e) (w 0x18f2075c1431815 0x1e6a083c145027e 0x1b22088c6df0a36 0x2b7a40fc6d30ab6)) (q (w 0x4fc5d5487f8026 0x210c5ba823692ef 0x210e2c2869b0506 0x18d609f81390c69) (w 0x1d32197c77b065d 0x19d24c9c64107d6 0x155c46f46758572 0x21fe3aa887e91bf))) (q (q (w 0xfac37f49cb8852 0x18c41f5860a93c7 0x10c4219899306f6 0x27ce3138a6293d3) (w 0x27e6218840d0d51 0x280632983eb0f45 0x95c5b883eb1755 0x28d60db802513f2)) (q (w 0x18ea479c8f315f5 0x17243db49e393c6 0x10cc2db84a506e6 0x10b44c988f313d2) (w 0x28040db802513c6 0x129644381b7004a 0x17da2e4ca3510fd 0x105c33945f7885a)))) (q (q (q (w 0x944bb85c891e7 0x10b45a84a35836e 0x292621a8431081a 0x2804216840d13d1) (w 0x29260db80251492 0x10d4218840d16a1 0x299643e885c94c7 0x130c1cf4a499492)) (q (w 0xe7e56681d71766 0xb3409881551492 0x29262168a350596 0xf842528bff10b9) (w 0x29242fb8af70862 0x129651a82cd0262 0x10c4643841d1909 0xb340aa8b088bef))) (q (q (w 0x2bf45ff8842946b 0xe7c0aa8a3507c2 0xb3425281b7004a 0x1034500439f8596) (w 0x298c5328a3593d2 0x1dea524c1b7004a 0x2bdc42187430b6e 0xe7c524815503ea)) (q (w 0x10b416582cd094a 0x12960fa832e873f 0x298a421c8f30f45 0x17241cf48f3946a) (w 0xe7e0db802512ee 0x29c45da807b1395 0x2c1445345c9885a 0x21743548bab0cd2)))))) (q (q (q (q (q (w 0x6dc01285c90542 0x221c41e49cb873e 0x2dc45c28adb146b 0x172415086a91716) (w 0xa242c289cb04ae 0x6dc0128977073e 0x17262db875a873f 0x272e0a1813f0c15)) (q (w 0x292643f861d0d51 0x299639e80710c41 0x15aa537ca3315b5 0xe7a547c74f0562) (w 0x2f21cfcaeb0572 0x46e08d81210786 0x14b21e1c8a70d35 0x1cf2266c565099a))) (q (q (w 0x161a54bc6ed11c2 0x2a5a556c2bb073e 0x78c5a14a9793da 0x10342db4aaf80da) (w 0x1aa450c8a70958f 0x109457e4a1990fe 0xcc450c4ad793c6 0x286643f8bb5175a)) (q (w 0x321c3b08afd18ed 0x268a479c9e911e6 0x1aa4538840d01fe 0x1d824d1c09f10fe) (w 0xbd434d41bf837e 0x157450c49e987fa 0xe6c4d14a19955a 0x2a5e15c8a969347)))) (q (q (q (w 0x148c12b83c312ad 0x2bde597853e95bf 0x1d8257cc13f11c1 0x18c2582c70101fe) (w 0xfac3db8795155e 0x4fc06f85f713c6 0x21fc57c8a708bef 0xd2c26d4b3d8182)) (q (w 0x2d0e483882f0697 0x2d8a5a9c39103ea 0x13e401e4b59956e 0x13e42c34b758b0e) (w 0x2dd40c688771733 0x6dc59e82370476 0x2dd650c82bb073e 0xf25d8c34f0831))) (q (q (w 0x268c43b4bcf9346 0x1f9444f49a391da 0xf641f083fd05e2 0x2f3c24189a309f2) (w 0x37c0db8587071a 0xaec1cf893f027e 0x2dd412b8b3d1432 0x203427a8966871b)) (q (w 0x161c01e8307156e 0x1bfa27ac93f08ae 0x17da3f2c6f70a32 0x1eac1fe45f78572) (w 0x14554808311ba 0x2fc11e88ed11ee 0x13e44f483d89347 0x268c49f8587101a))))) (q (q (q (q (w 0x2cf41c684f50bee 0xaec1cf81b7127e 0x2dd412b8a1901be 0x188407f8616871b) (w 0x17de096812900da 0x203606c80db02d9 0xaec1cf891f0719 0x1a2456385d8871b)) (q (w 0x2caa4d1c82b0d1a 0x286623c8a47079e 0x291e3548a6f16e1 0x29be28b85190f15) (w 0x115c01780d916b1 0x2d662b185869657 0x1e7a5bac43d1561 0x21f434d4bcf8a3a))) (q (q (w 0x2f7e12b823717a3 0x2fde0cc84bd0381 0xf7c1ec831f13d1 0xe7c501823d016a) (w 0xe3459e8bdf0576 0xecc45c431f81be 0xc1c55b892307ba 0x248e4238457007a)) (q (w 0x1c46b8aa90751 0x6dc4798923031a 0x7d45ae800e91e7 0x2d744238189171e) (w 0x240c649e983ea 0x23cc0fa8b5d13d2 0xaec1cf81b7063e 0x4fc1c68b3d17be)))) (q (q (q (w 0x2a6c46b48f381be 0x1e8c14b867291af 0x320c52349e98dfe 0xe3459e8bdf11e6) (w 0x1efc4174c0b8572 0xf7452083b3092e 0x302c01e8307156e 0xaec1cf84570b0e)) (q (w 0x23cc06f8b3d17be 0x1c01988d6892f 0x6dc18f8497031a 0xe3459e82bb073e) (w 0x1c040cc8796863f 0xc7c4428a46892f 0x6dc59e8bdf11e6 0x173218fc38d0572))) (q (q (w 0x27dc4b345cd8672 0x115c1838ab71482 0xef450c82368f7f 0xae452343bd84ae) (w 0xe344fa843d077a 0xef618f82bb073e 0xe344fa8b2b16e9 0x235e18f82bb073e)) (q (w 0x2ac2479c9230475 0x23345a988d71246 0x6dc4fa843d077a 0xc7c1c682bb073e) (w 0x235e43e8a10877b 0x248e5378bcf0f19 0x11924fbc13f1491 0x10f43df4a1188a2))))))) (q (q (q (q (q (q (w 0xca45054a1993ea 0x95c5d3880705da 0x282e49185828653 0x1d32523c97d0b05) (w 0x14743c444418882 0x1d1428e874a9493 0x29be2e78afc8e97 0x248c3c68a010982)) (q (w 0xae40db83bd15be 0x27dc1f5838d01be 0x95c43e800e877b 0xe7c4ee80d91346) (w 0x21f45ce83e10576 0x3044c749a384ae 0x264c03d837913da 0xe7c64189a30f36))) (q (q (w 0x4fc06f82b90576 0xef44fb83eb07c2 0x26141db89da931f 0x10345a349a3860e) (w 0x268c2a04b2b894e 0x268e15d839f04ae 0x286259ec30707b9 0xaec1cf898f1346)) (q (w 0x27dc1f0831f071a 0x248c433431f877a 0x1eb41948a010f3e 0xae40db83bd063e) (w 0x27dc1f5838d01be 0xca60cc8bb6863f 0x3c0ba8009171d 0xef607f899e871b)))) (q (q (q (w 0x1cf2433cbb90b05 0x1f624c7c6ed0ab6 0xc1c46987d985ba 0x200e40186ee9347) (w 0x2c9a217c4cd085d 0x1a6c004801302ce 0x21fa266c00f02ea 0x2b0453849f793f2)) (q (w 0x28660a189f293f3 0xb440eb82890371 0x27dc09881b9859a 0x2d4e15d839f127e) (w 0x1d64075820f0c55 0x12f4442864b0df2 0xe7c0db893f16a6 0x2eaa075c31f0576))) (q (q (w 0x1f641b84b53863e 0x2dd643e84cc8fb3 0x27da33acacd0ce9 0xc7c5d5820f1432) (w 0x103428b842e93ef 0x2e245b886a915b6 0x2dd44fb832f10fe 0x1942075c0eb0b72)) (q (w 0x5dc5fb442f91fa 0x2cdc5388bad03ae 0x160a47ec15305a2 0x145c60e49f78b72) (w 0x2dfc27c83d8971f 0xc7c5d58ba781ae 0xf8415d839f0b0e 0x35c1914bcf81d6))))) (q (q (q (q (w 0xf840a98b370647 0x35c479867497bf 0xe7c5ef8799036e 0xc7c5d5820f0576) (w 0x24fa33acbcf01d6 0x13325e7c2bb073e 0x2f3c327842f0c8e 0x18ec329854f0572)) (q (w 0xc7c33a864d096e 0x2dfc59683d8885f 0xaec1cf84cd81ae 0x2f3c075842f07c2) (w 0x3a41dc80a8885f 0x2a606b8b7f07b2 0x19343258aaf0c15 0xec0a34aaf8c76))) (q (q (w 0xe8c191830502a6 0x27741ec823b07ba 0xee1f08aaf01ae 0x55c0db88850371) (w 0xaec1cf803b16a6 0x19d4075831f0572 0x1334557403b885e 0x2e3c327414787c2)) (q (w 0x194c326864b0ca2 0x23f405441b98c76 0xec0a381b902ae 0xf8433a842f16ea) (w 0xae415d839f01d6 0x21f44b8403b863e 0xec0db88d681d7 0x19242a785de828f)))) (q (q (q (w 0xae431d86530ca2 0xcc0c641b9863e 0xc8e1ee823b060b 0x6e2217c2b90b05) (w 0x2cda0dcc1470076 0x6dc5e789570422 0x27e45d642118076 0x255c0fe890f0512)) (q (w 0x84401d8861036e 0xa5c33541b98372 0x27a214bc6f70f1e 0x218415c8147124e) (w 0x7f414b82111772 0xec0dc81b712ae 0x51e28489c88077 0xc7c01d82551755))) (q (q (w 0x6e628b8b228077 0x84648d88e10cc5 0x22a214bc93f017d 0xc1c0bb82cb159a) (w 0xf7411d827502ae 0xf8406b8b7f0152 0xaec1cf82b90862 0x2d4c12a893b110e)) (q (w 0x23ca054caad0076 0x2214466820f01ae 0xe7c0db89f50152 0x2d4c12a803b0576) (w 0xf8406b83228153 0xe7c0db88870862 0x2d4c12a893b0576 0x1aa2054c0a90076)))))) (q (q (q (q (q (w 0x19a4189420f8a92 0x2a409c89d104eb 0x1dca01dc03b16a6 0x248c4fb40a98a32) (w 0xc7e455875a8627 0x1bfa191c4171079 0x2e245b9441797aa 0x92266cbab16e2)) (q (w 0x157c6024025883e 0x7ae0db81ea883f 0x9c22efc25b0ce1 0x157c49442718566) (w 0x19c61598bc68cd7 0x245a1afc42706bd 0x2b458646758aae 0x235e1558bf29153))) (q (q (w 0x9b2211c4231269 0xab43d7426d8842 0x23ce21689a28f5f 0x2e1243ccb5d10f1) (w 0x58450748fd8abe 0x12a622584a8922f 0x17d248dc2b31779 0x156456045f58566)) (q (w 0x22f615a88bc9253 0x2fea49ac4c3188d 0x155c2fd493b8282 0x20465ae88108bf7) (w 0x70a298c5930a61 0xaac45f49578986 0x10ae21589ec8557 0x14ca45fc2b50455)))) (q (q (q (w 0x12ec4c545338a32 0x149e2b6852692e3 0x1efa110c5530441 0x108441847bf885a) (w 0x89e15982268843 0x315a211c5930845 0x109c46f48318b1a 0x17ee15985fa91bf)) (q (w 0xaaa263c575098d 0xabc61e42ab8b2a 0x11865ae84608b2b 0x2682215c2b90855) (w 0x152c4b8498b8272 0x149e2bd85268a97 0x1082110c4270441 0xbb458b44218b1a))) (q (q (w 0x274c0168a9a884f 0x1bb4038892c92e3 0x156c31049a18c2e 0x238437849a38c2e) (w 0x27d444249d18ea2 0x1dac51a876e93a7 0x95c5ba49dd8eda 0x13362668bd693d3)) (q (w 0x2e1c3be85770ee5 0x1db22bbc1fd0d36 0x15dc3bb477d98a6 0x12fc3a445778d36) (w 0x160c3d3c7a70f12 0x15840d284ae93ef 0x614436816293f3 0x1e4c25c878a90db))))) (q (q (q (q (w 0x1e5c25c878e8f27 0x160c3c9888d141f 0x1d9425f873e8f27 0x28d625f874e911b) (w 0x188a54dcb8b1719 0x2eb2152c799054a 0xa2422189f91392 0x19da3ccc32f18ca)) (q (w 0x24fc3fa49c996ee 0x2ab6493878e93f3 0x1bda557c18516a9 0x1d62560c6f90972) (w 0x10ba586c7570972 0x10be491897d13a6 0x64c0248215122d 0x123424785670a5e))) (q (q (w 0x129c21c850908b6 0x1af436186bf08de 0x1b0435c86c50d8e 0x98c217897d1246) (w 0x51c3b3404993a6 0x25f43b587690ede 0x4ce0998664828f 0x23da024c9f50091)) (q (w 0x157c103842f817e 0x12648f8048891b 0x123e16d82e912e5 0x4141148a530f56) (w 0x8d40e681c904fe 0x15dc57f82371746 0x7360f782c902b2 0xa8413c8a6d02b1)))) (q (q (q (w 0x7362c381cd0596 0x111c2ec840d0b21 0x41441485e71056 0x8d40e4827f021e) (w 0x98c2bb8aff1746 0x1d7c0378ae8821f 0x1e6c3ca874d0c62 0x7bc1648159021e)) (q (w 0x160413a410f839a 0xa240a386a91756 0x210c45541478542 0x1db43d1879b0f2a) (w 0xb2c14482a1028e 0x43e0988049021e 0x51e284843909c9 0xb343548b890f31))) (q (q (w 0x1332024c049021e 0x25f42c18049047e 0x27d448f89230fea 0x1a6c55c87728093) (w 0x2dc45d68adb065e 0x35c11d81770fea 0x9545bf82071246 0x2de4024c9f50092)) (q (w 0x5661c28c86821f 0x21843fa810f0b05 0x14645b6410f8092 0x9e62068756839b) (w 0x1992087c1cd021d 0x14645fe41cd95f6 0x43e0878b708593 0xdb2266c26d0c2d)))))))))) (q (q (q (q (q (q (w 0x9aa0e5cb150396 0x1e3c38087a10966 0x103426344e58f3a 0x1d943d887570a5f) (w 0x2db22b3c4b30f16 0x1244918a71184a 0x24fc02484e5065e 0x3bc48c4049821e)) (q (w 0x11a411884f4821f 0x145c2a544e5860e 0x1dbc3b3873f0ed2 0x19dc15c803b0ed6) (w 0x247c21e87bf13ea 0x1d9a2a5c04913ea 0x6e4197457797ca 0x19dc2dc82b915b6))) (q (q (w 0xbac48341b98a96 0x24fc27284851652 0x2d8c34d823489cb 0x139427a80db01b2) (w 0x21fa272c457156e 0x1aa45d68bb51786 0x24fc2728a71065e 0x1242a586770372)) (q (w 0x6e454d80488373 0x1b1401d876c8373 0x1260248a9b0372 0x19da0dcc3e11399) (w 0x30421544e590ce 0x19dc01d8bd689eb 0x160621487508a97 0x173a2c8c4bb0e89)))) (q (q (q (w 0x28d43c746b9897e 0x1245bb854a8d7b 0xb7404583708093 0x152e00582db0022) (w 0x1afe37b855b0ead 0x24a2360c9190c51 0x12cc37b46c383fa 0x12cc3b246c78df6)) (q (w 0x155437f478b8ed2 0x3641188bcc8f33 0x1c44ab47ab81b6 0x8145d140718c46) (w 0x8d40e482809087 0xb9416f848e90cf 0x241e34d8866891f 0x245e3cd84b30f19))) (q (q (w 0x1bec37b85fd0df9 0x8245d149298e02 0x25ce03e8c1a92af 0x1eda4e6c169095d) (w 0x1c5a3dbc7b10966 0x1c4438a871b0bfa 0x28d602482af13a7 0x1d6c536c2911061)) (q (w 0x53431d4ab99726 0x24cc2174ae98dce 0x2292217c2070abe 0x94c32b418d831a) (w 0x1b9c37d86f70c76 0x247232bc0490566 0x2bee326891d8522 0x17f258bc9f90b05))))) (q (q (q (q (w 0x1c5438d871707d6 0x124157863d0e22 0x2c8e06c88ec8bfb 0x1fd45234b29840a) (w 0x17f4523c9f51246 0x2cb60828b088bfb 0x1b9a2fec91f0bf9 0x2d4e1598b37855e)) (q (w 0x22241b64b638092 0x69c19c8087162a 0x176425984449113 0x12cc2b3878e962b) (w 0x159c57d879c8acf 0x16e4505892913a6 0x28043db8a6e8acf 0x1244918b630ace))) (q (q (w 0x1c4448e86488acf 0x1ede3f285190f1e 0x2c5a48ec3c10a01 0x195c02489e70f6e) (w 0x1c522b3c5fd0ace 0xbe422c45fd855e 0x35c1ee846f0872 0xabc38887170e26)) (q (w 0xf842fe857f13ea 0x11662b38049146a 0x291a2bfc0d71089 0x5b447e445988b2) (w 0x116648f84588bfb 0x248c02487ad0b75 0x21122ddc4590b72 0x12cc44487730026)))) (q (q (q (w 0x2d4c18987f50f4e 0x1164024856701ae 0x2ae437d43138b76 0x12418987150f3a) (w 0x249c388431388b2 0x195e30e86ee8b77 0x160c28c82790a4d 0x51455686570522)) (q (w 0x2d4c4f389f90b76 0x16ee02484590626 0x8ec37c8177101d 0x2b9437d86f7127e) (w 0x35c1ee82f90566 0x1d5c59587868caf 0x14962c185190a4a 0x117c0bb8b990479))) (q (q (w 0x27e4292878f0a32 0x27c1ee82f9127e 0xf8432b80d707b2 0x159c22c83130b76) (w 0x14644fc85ce88bf 0x117c3ce87890eb6 0xc4c2dd83e10cae 0x2dfa189c56708b2)) (q (w 0x11661f5863d15ca 0x28aa1a2c345050d 0x14a43f3445f80fe 0x156c34645258b06) (w 0x156c38445298cfe 0x6640fe82708acf 0xf841ec45bb91da 0x2ac06b86368caf)))))) (q (q (q (q (q (w 0x30406b8ad68f6f 0x15fe2bf8636901f 0x21160d28205050d 0x132e21a84cb0589) (w 0x15fc11480df04c1 0x159c37340df891e 0x186e30d87088acf 0x17ca265c4cb0b05)) (q (w 0x51438345f3828a 0x24a60a2871091db 0x25a4e9c1450d05 0xe1c21a40398072) (w 0x17942f585a900d2 0x6c29984730bba 0x102c129860511c2 0x239a04bc4310812))) (q (q (w 0x541fa82f7145a 0x10bc5054435902a 0x1e6c156878d0966 0x2ca42f144738d8a) (w 0x30d43d1447388e6 0x22d645a8bb68a67 0x12438c85330dfd 0x1c64239879b0d8a)) (q (w 0x1c62239c3130092 0x12438c8b1d055e 0xc4c3cd878d0966 0x239e2af88ee8a67) (w 0x11cc0d185331246 0x11ce189878116de 0x10c41f08a1b11b1 0x1bfc07f82b30a67)))) (q (q (q (w 0x10343d148ef8ebe 0x1d7c23988ef13f3 0x6e420044738626 0x39413041b98862) (w 0xe9c4ab8a2d016e 0x1d7a05bc0d90412 0x39623983131096 0x154c37f89330f3d)) (q (w 0x11ce3af87d50ab6 0x212e37f855b0ebd 0x1d7c157840f0a65 0x1c640828a1b8ce6) (w 0x39407783130092 0xacc299875e9457 0x28ac07280ef0dfe 0xc4c3af89f90626))) (q (q (w 0x2fbc06089b493f3 0x26d615981290b2a 0x12438c81031435 0xc4c4fc85e301de) (w 0x2fc42814a1b81ca 0x2c4c49182971457 0x2c43c6879b07b2 0x27e42f180b30156)) (q (w 0xc4c50d86ff01ca 0x3944fa87d481cb 0xc4c072884b0626 0x1241898719028a) (w 0xbb41d98b5e81cb 0x2c342c142978752 0x1c4425c87128627 0x212e02d8a288fab))))) (q (q (w 0x1c6a4fcc07d14f9 0x248c024861d0cc2 0x35c323800e9437 0xea417a800e9453) (w 0xf841f58a2907b2 0x3a50dc00d1436 0x28a65b684b90eee 0x286e48f89f51436)) (q (w 0x12438482af1219 0x28d650d87570a32 0x1d8433188871121 0x198628c8660910f) (w 0x158425183390e79 0x68c3308b0d097e 0x1c242218a350d6a 0x198650d87570092))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1867911),(7,1867915),(9,1867923),(11,657604719695413264),(17,70427603630808318149271692),(18,14966702233),(21,127008760782983),(24,896317493198766215),(28,62871558931738411075223692),(29,7121267441558950232111),(30,127007687565462),(36,9150584965792367902814),(41,96768768655499),(50,544755278406032920444406988938),(56,43524871636807261167673386),(75,52662222755393532849669845348394428632709059188872749125420130322),(77,508960090381549647),(79,1523835),(83,20273039378020927273554197639621591080),(84,126459206115447),(91,74962366933631514348568723),(93,552179897360348958132444479634),(95,15705358563),(105,1040432681274515591),(111,74961592035267479440801926),(114,5030631862445897054113182163673182),(117,1121529364230226104),(122,3468402267056396263453),(128,49482385825851),(131,105563317608481),(132,12483526811),(133,125903880405126),(135,698101377112735761),(136,1117024661198004336),(137,4612095881731566329888),(141,56825417187140972361957516),(153,85768349687833),(157,9663946777),(163,37783396506510984550866994),(164,4612122903329330561053),(172,648580475258642513),(173,7600923351755667136544),(177,8523269561548874842287),(179,873790146729820294),(180,873792345753075846),(181,873796743799586950),(182,124804368777350),(185,14905419600110310195234),(186,195),(188,2089335797133173826439968242941962),(190,101167352037529),(191,10846928735012546469894),(192,10847144912192706764806),(197,8523413689381267292294),(198,73450729886136376067539078),(199,126456052375686),(206,10994520702001000833034),(207,2150183021712667094620374800023562),(208,10994736881380184383498),(213,102266259726474),(214,128654538793098),(215,128655344099466),(218,1427417854162500322854617336213607913999630402),(220,36889119561421489097291573822744690714),(221,55617339760076063580045335),(222,129207583228042),(223,102262903144462),(229,4787230567801684267853193982386351),(230,1116978479696125980),(245,1080969473349263407),(246,2271877479334687806636249575604240),(257,11289920813158069854226),(261,1094478076094660755),(262,102266796662930),(263,1007731),(264,702613222875987990),(265,100067236438159),(267,1427417854162581457445396562946634865632149570),(269,4612235521361185693788),(272,2332724720236450689190755142156294),(273,1085496716571312273),(275,517946396499173398),(276,7158165463545855164550),(303,9150454358654328242328),(306,1035883995898552411),(309,4722884457306845331515),(310,4612194978517701885969),(311,1917051),(312,549471593488007194),(314,1277980),(316,1035896640617848925),(331,599232500440056635736903008390),(338,10470162465),(339,579418202788184108956966699055),(340,41377110001486067257503549450413891616),(341,544971292731113504),(344,8855491110951476633678),(356,38690127778218153685532731),(361,1468229558448218118),(364,194621209395299),(369,14794739153262386675778),(383,136351656190009),(385,1121523315976560841),(386,126457193283751),(391,1035941177416278150),(393,579425456343101796732015165502),(395,8670969628123868012686),(399,8855000164164052926524),(401,4612231017210728382493),(404,4501487472134567878682),(405,614091105752709613889171071176),(407,1966192),(409,9187559539076998037683),(413,9224435015574619799756),(414,128656552321162),(415,316949525873647335261576888346),(418,5071065444290491403667022270554126),(421,1085481873164558512),(431,481935193277063238),(446,927820695659610193),(454,1867943),(457,1116994974384054330),(458,436884902009765920),(463,67404366528360639111888943),(464,1522279351851835410),(468,133055135768722),(471,7545373322689643506665528953864244),(472,9224471048769685110966),(478,3579078211954563874838),(481,12349497464),(482,9003105606939492958390),(484,1026940026213752974),(502,297135835857880420980431011864),(506,1026940025743884441),(508,9187505488733100589209),(509,1121502421899804825),(523,9150422813659686715424),(525,1810588),(526,4169401061505165950993),(527,1099011913835569335),(528,75566829406537432103878715),(529,544988886527975456),(530,436899195593687062),(531,117112015798416),(532,50031738748942),(533,43433863675926),(535,74962366969657562588463243),(538,68916963004759875333070995),(541,194621209362531),(542,16242262243),(544,1117025762320244814),(545,16242229475),(546,1035908187906162790),(547,1089951383434608754),(548,2454431560583041301546289728946210),(556,475424290009419273973805875263),(559,8670969628123867521163),(560,8892326058356624605360),(569,9150409303963470880888),(570,4612217505313006010430),(571,8855486620552499159242),(573,132506655146185),(574,1121529913650503881),(575,616566985978854322080776290498),(576,1121530463741853880),(577,1117020816129376406),(578,136355549880520),(582,9150679563927685652663),(583,136354341609655),(587,1053944575707963435),(590,129758144528607),(594,106114751537264),(596,277331515939597768003812868140),(598,15906717917),(599,1126031864010391722),(611,309521584070648515997811310680),(613,174244844984060350260004697923757833388064),(614,460557220555862567430465732640),(617,75566756115028022696427697),(626,579425458040229275311692038206),(627,7785075503138941591602),(628,7785075503138874343474),(634,83018429882400),(639,1126029112546640046),(646,53330005139470),(647,977343248056573984),(649,136355079839911),(650,16645005524),(658,174244845044907582999968627446744032337952),(659,37783396511001936975593504),(660,837749804301860987),(661,316950433490470847659435851833),(663,309521584070648515997811302488),(664,4464643554371925901368),(665,36888673333547372392055620058870972442),(677,999912929817378960),(680,136904768495769),(691,105565599522880),(699,8633508604499112353809),(702,37783433413511580320776254),(703,8191178607732460666904),(704,52780517818382),(712,1035941171442835558),(714,53330676514872),(715,16107184225),(718,14351864145614343323654),(719,4612231017210728341529),(720,14499438098204019736582),(721,5030513005691547559612610664464446),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,14462490561363849658374),(728,3318039),(729,614088986368903050210447179838),(730,118761216139399),(731,508960090381475872),(732,16241868923),(733,38219016990622272935496829325522886682),(734,3187015),(735,137455262802098),(736,3186983),(738,3350823),(739,3186987),(740,8854874055128015036448),(741,3350827),(742,8670969627573507727499),(743,4612217503663067455550),(746,15571148995),(747,3350845),(748,1080944184179867760),(749,2028448957264014187361744988487686),(750,14647165200672710262850),(751,106115288473719),(752,702641815480746012),(753,1116972981198831736),(754,15052993570294320398402),(755,1053922586415644778),(756,1126025263786188954),(758,34458075586179676921987090),(761,105563586043937),(762,8854729922345672572976),(763,56220363697745937962369046),(765,481935191867539503),(766,74962366776000577105117318),(767,544971292731129894),(769,1026942225639629000),(770,436899195996561422),(771,508960089509019662),(772,50583642390587),(775,37783396470472290853175351),(776,436892598725197841),(777,4169387543009098809414),(781,864776896872423488),(782,563003285842886688),(786,16643973175),(791,36573585135081779997442065),(794,85772108308513),(795,684627416971264024),(799,1121529363693240532),(811,122059884773465),(815,309521886523491371237633654873),(816,22655974081894684874967382482927062795222751363104),(821,1099011914909311159),(823,30409133081966396258690910418658131982),(824,481918149437243418),(826,481939042305957930),(827,1425454),(829,1490998),(831,837749804301860922),(833,864771402066083904),(834,38690127764705705535979582),(836,927821796849270862),(838,80273610948698),(839,80273610948704),(840,864793391291850816),(841,64080595611984007657504902),(843,837771247530205330),(845,1867955),(847,4722897966455654572094),(848,36876185524866912287866959),(850,1085489020191482032),(852,124),(853,12215238719),(854,12483674175),(855,12886327359),(859,783705507583754289),(860,37783285758482651204411454),(862,126457662636143),(863,126456320450662),(864,69518547749545002758570010),(865,806203161198420015),(867,1080990366889271354),(870,914299450343251994),(884,133056209272951),(897,126456051982451),(919,136351656632410),(921,75566497644411818020651146),(933,1089997567486255182),(958,136347495628832),(965,131956831281248),(969,329432215763616299788472452997173322694712),(972,1116994970424639603),(978,36890458185597329553020858126897373258),(979,131956832059503),(980,1026942225639678146),(981,56221876731643029735268410),(982,131956831797359),(983,4722659247634904252433),(984,1117019161626460249),(985,3468397747512306565142),(986,9150422796067836272662),(987,6752206471942328336408),(988,8670969627573977489550),(989,8670969627573977735313),(990,102261024579611),(991,9150675063626660593871),(992,1094503917571219657),(993,105565331505215),(994,576514084523606048),(995,53332220182593),(996,126456320278555),(997,423374101248393230),(998,8855473062466563088465),(999,38690127764709004070862910),(1000,302090619030650835145106874395),(1001,100617260548153),(1002,1053968769527701568),(1003,1040456872140914830),(1004,68916963049800271264268430),(1005,8412670175645416308881),(1006,68916594069877852527411339),(1007,1058448728514674830),(1008,15704481851),(1009,828762948495417479),(1010,1117019163908300858),(1011,508942495779250208),(1012,8855139778499468304443),(1013,8634103169819275124910),(1014,869298093987930257),(1015,12886392895),(1016,8412715208892306628743),(1017,12483256427),(1018,131957100691567),(1019,1121529364297220297),(1020,562985691509030944),(1021,136354878374007),(1022,95),(1023,33249407921889691860066318),(1024,12886081569),(1025,102265051127866),(1026,8965991420966902775942),(1027,131957033582792),(1028,1126033512673812693),(1029,34156212980577554080808998),(1030,124806851911818),(1031,74960263829144180231970848),(1032,72846340956976084891861126),(1033,3468267139273010126862),(1034,122060086124691),(1035,38690238206454625577926688),(1036,563003284097818680),(1037,1044962122311065775),(1038,136904768422041),(1039,102266796204086),(1040,4722659249834732945440),(1041,15704481907),(1042,927843781712404495),(1043,1572993),(1044,707150362641645626),(1045,80273610948732),(1046,2028448957264014187371642338213922),(1047,127007553347786),(1048,563013731606028348),(1049,1117005969500332110),(1050,819735405792378934),(1051,1040432131183337622),(1052,136905573728409),(1053,1116998272918749241),(1054,563016481593065532),(1055,14315123807345938333762),(1056,1080977173152391232),(1057,102816686727315),(1058,75566534537902714285932691),(1059,14899765398),(1060,508960090113040416),(1061,999913480378474635),(1062,1117025761380720704),(1063,1116998272918937664),(1064,136351656632416),(1065,1085473625686343855),(1066,999913480378720398),(1067,2031745),(1068,16644964481),(1069,1053968764628787306),(1070,15302328503),(1071,67103057766500568564629638),(1072,15704998011),(1073,1040432130981970062),(1074,85766269542459),(1075,619026846056123071536842547375),(1076,1053928081825734717),(1077,927847088032440384),(1078,1040432681274704047),(1079,1053905541636317280),(1080,137455262802130),(1081,495422350444249102),(1082,999917878827466899),(1083,115462613680263),(1084,1117025214578606256),(1085,1056865),(1086,16711983288),(1087,90),(1088,1085495067438227601),(1089,72543740508641409404895374),(1090,131957100232815),(1091,702628070041534529),(1092,72544220182542367950495883),(1093,131955691233424),(1094,126457662529632),(1095,8523395675534191108231),(1097,517946946456313882),(1098,1035927975893524519),(1099,38690090871222505516236825),(1100,38690238463189494776291420),(1101,1941675),(1102,999912930018443345),(1103,1085496168627699916),(1104,8855491099955487432747),(1105,33249407921889691792883726),(1106,1094477526070509718),(1107,15369437304),(1108,846779545961029779),(1109,563012083009683516),(1110,8191291231259122057351),(1111,41377110001477604666076760561070604320),(1112,596758433233301061579059953696),(1113,1116998270905163831),(1114,5030616993865470451630607920750618),(1115,35667111987164711735386134),(1116,8892357580805304344770),(1117,33249260347934903093248014),(1118,463901001410535438),(1119,4353679326865904680982),(1120,38688024583653332080656413),(1121,36876591447815424003498039),(1122,531455546046693401),(1123,545000429789265945),(1124,1089984367642452046),(1125,1080959577744744497),(1126,128656685785135),(1127,136355751166175),(1128,999917878425231510),(1129,127007486197902),(1130,7084252354570109820987),(1131,576496490458308633),(1132,549710664971540744981271240730),(1133,132505044336841),(1134,138003206168711),(1135,481935743771074586),(1136,50031738748950),(1137,7084387452663326171179),(1138,1026942225236975816),(1139,1094477526070542490),(1140,75264635363109006095352008),(1141,1062978719843958971),(1142,927847082864787489),(1143,41210571024816787472787304827578974240),(1144,9039481125597648486460),(1145,8523422702080093708430),(1146,12885958753),(1147,1126036262593773746),(1148,1094498968359362743),(1149,562985691509047322),(1150,1117026313418793143),(1151,37783433399996382519738430),(1152,1867947),(1153,127007620407462),(1154,4464404833902378024992),(1155,619038935351226217324982182063),(1156,563012083009732682),(1157,1121528813870252208),(1158,38690127764703505908482095),(1159,869298094524833945),(1160,8634076139976448901318),(1161,5313094682227448741914),(1162,8892384613399460028624),(1163,1117024664419237999),(1164,355818457570426897),(1165,702613222875987982),(1166,9224466533074557616306),(1167,16309272763),(1168,563003285842771994),(1169,136355684073591),(1170,999913480378343563),(1171,38690127778218153685532734),(1172,1035933474257379361),(1173,9224489063168194805970),(1174,33249039131134402605752334),(1175,4058720597062305005585),(1176,3468343704314966097937),(1177,8966176068551893532811),(1178,355820107844632593),(1179,4746460219716524451976090560987168),(1180,38690238350587407987572768),(1181,423374102255026193),(1182,4612217505313207337019),(1183,16309379294),(1184,1044962122311057582),(1185,4722929486155488100432),(1186,38690238445171796456726590),(1187,122060287918215),(1188,38689205319407381657427993),(1189,4612235507614068727858),(1190,999913480378728583),(1191,8191286724913869807751),(1192,69521425955102886645530818),(1193,9039481125597648617564),(1194,4722803383716721328145),(1195,133603012305043),(1196,38689795628729639025442895),(1197,562985691509047338),(1198,4501428942933745877051),(1199,4612235510914348630090),(1200,950360688727310483),(1201,123617277192009961460531234),(1202,1040455772629557383),(1203,74962256293719262832951494),(1204,1121530463808970968),(1205,5719040153687721467986),(1206,619045284241096700763609383062),(1207,8633652752126942363710),(1208,8929224013265870381191),(1209,1058442681200550027),(1210,136351656673399),(1211,10201341985),(1212,4722803383716721393689),(1213,62127709175825),(1214,16242262139),(1215,8006463442074871758880),(1216,4722803383716721393729),(1217,73450951463264434129584322),(1218,127008090243279),(1219,2048207),(1220,896278454763905098),(1221,436899195794989070),(1222,4464404833902377828377),(1223,113262180917326),(1224,436884901674221593),(1225,9150512885652569923662),(1226,1121530462130938039),(1227,531455546046693398),(1228,4612109407376003186762),(1229,4612122917624928018464),(1230,4722929486155488100384),(1231,436883250863095830),(1232,4178636935572246495519108497883183),(1233,102264246067216),(1234,9187573055923462799573),(1235,563008783400951837),(1236,74051429380895937810751580),(1237,128654538793103),(1238,8117414157133615824923),(1239,4722884455657577889851),(1240,38690127778218153081290807),(1241,75264524655623515829674192),(1242,3711983044157760726677002341580826),(1243,1040453573807628423),(1244,37782879889577884168896591),(1245,596749969572003696644192960572),(1246,38689980177243965640892478),(1247,4612231017210325770269),(1248,4501537040870077489214),(1249,7158129430352400441490),(1250,6825871803763126566944),(1251,4722897968105995878459),(1252,16174817326),(1253,83572548182049),(1254,619042563862854650021746393222),(1255,136903694680181),(1256,102261024096278),(1257,7084207325725359611937),(1258,63775338472162517446254671),(1259,7785075489943191248970),(1260,549710663938396974964391100487),(1261,1089993170111594694),(1262,1117025758964613180),(1263,132506990485680),(1264,1040453574210011271),(1265,9150422813660022513722),(1266,4169256924873861890073),(1267,1818747),(1268,16711688375),(1269,1117024664487215270),(1270,3468343704315972812822),(1271,75566792792319196128297106),(1272,9224218816400803995787),(1273,1179664),(1274,15772401851),(1275,594280739692245459327892832318),(1276,1085463728873414795),(1277,1094477526137757862),(1278,33249408066022474269712398),(1279,6825871803763126665248),(1280,1116976278793887833),(1281,8929061901822569136274),(1282,9224457533572756660429),(1283,1121521666105114818),(1284,1094493470600011923),(1285,614091407983714103151324545086),(1286,1121523865061171353),(1287,128658296504431),(1288,127008962789574),(1289,8154159005598382514258),(1290,3357663239874520809489),(1291,136905439699145),(1292,9664471073),(1293,22655840266528642496038362968014320765459564814368),(1294,9224466514930870706330),(1295,563003285842886681),(1296,8966153550553824026798),(1297,127558852821199),(1298,4722884455657577889854),(1299,4612230989720588820512),(1300,128658296627311),(1301,9150679559528766914738),(1302,1094496769738727571),(1303,1121528813870244045),(1304,8670969628123868012742),(1305,4612231017211601076286),(1307,1044962121035997319),(1308,133055471313042),(1309,127008090218643),(1310,127007485812883),(1311,9187577545775973195927),(1312,74962256293719262833090758),(1313,619043469044415206315850285190),(1314,1121528813870399654),(1316,1080990362393010288),(1317,37783396492999086156800060),(1318,136355549880537),(1319,616559428347356915480281186364),(1320,614091710584585833374241325254),(1321,116009685147786),(1322,999917878424813703),(1323,1117006520397512823),(1324,1116992773347090489),(1325,9224430485583491883162),(1326,4612231007314720849945),(1327,579423041480217957366827696266),(1328,1026934524561440903),(1329,510074822237886183625382887456),(1330,927820694115704847),(1331,15089733922307694616582),(1332,4722659249284574347289),(1333,117269494144196338226946082),(1334,4612208489316584267835),(1336,1523770),(1337,122105197422654854925770786),(1338,100067437764751),(1339,927841586246377526),(1340,1126033512673779925),(1341,792729752825897095),(1342,1085463728873414798),(1343,8892398111550401233038),(1344,1094503917571219669),(1345,8191286724913870004363),(1346,8486322025257252274310),(1347,896312544523829383),(1348,8633913992245169733770),(1349,1085463728604979342),(1350,70730351734181270345859210),(1351,594281948618065073955322576956),(1352,114363102011527),(1353,12483518599),(1354,8375371309098996416554),(1355,7600896279579227062294),(1356,8191327255111224582282),(1357,1117024664486863023),(1358,873796744135131270),(1359,75566829861463123251609746),(1360,8486502188486216564870),(1361,16616688737389691836617105506075492358),(1362,1040432681274695830),(1363,7158124910807975280774),(1364,117111881121927),(1365,7711671320714378879023),(1367,8634116660276856488111),(1368,127008761307302),(1369,599232499111764944048062873734),(1370,73146875099735434166681735),(1371,15369625702),(1373,127558852665510),(1374,8892272009662464139438),(1375,73450730043775005798588550),(1376,1053968769125048378),(1377,1094506666081501295),(1378,1130528314731618442),(1379,4612194978517702271008),(1380,12214550591),(1381,927847080649941007),(1382,113259361722383),(1383,55011733035061280587907086),(1384,3468280650071892238350),(1385,4722875425365692899360),(1386,131950053392449),(1388,37782990610577471851446327),(1389,1982578),(1390,128106460790951),(1391,1121522764005957806),(1392,15302262959),(1393,1491007),(1395,12483739711),(1396,7084387477404552478753),(1397,1572928),(1398,1572927),(1399,38689205319407381053177873),(1400,4612167956919938048026),(1401,127008760971335),(1402,1080977169931051089),(1403,9187523499831867146419),(1404,436899195593629718),(1406,1116976276981891161),(1407,100617260753031),(1408,4612235510914348630042),(1409,100067235807295),(1410,12483264539),(1411,10469777501),(1412,5755960665082306428960),(1413,544999332492337208),(1414,128658296397914),(1415,14351864157160289263626),(1416,9224430507025579335855),(1418,8855473063568490938479),(1420,134705611301043),(1421,1121528814205984944),(1423,62264992867876677941059626),(1424,131957033476281),(1425,8486326530506415562886),(1426,111612913737874),(1427,1121502422369714342),(1428,8486344547653704114310),(1430,463036425697013656268973998112),(1431,134704335896755),(1432,1053910488633172043),(1433,70428415494743934446977218),(1434,316950433490448341207379353691),(1435,105565599031354),(1436,1121502422637977753),(1437,8855364996965891448886),(1438,1040453574210478230),(1439,927841582420713487),(1440,837769592356388891),(1441,8892384612848361922736),(1442,106115288473654),(1443,4612235521361185701980),(1444,4612235521359776063548),(1445,4722929486155488034848),(1446,4058576456583313965070),(1447,4464548966684519170080),(1448,927820696397815889),(1449,12886425663),(1450,1053944579198673062),(1451,9261323982526869790862),(1452,133056612253882),(1453,137454725931214),(1454,16175112368),(1456,75264635363083714307678358),(1457,74961592008245880468258879),(1458,9224435015574619635886),(1459,481920898216353809),(1460,125357346119822),(1461,15302254734),(1462,1884262),(1464,2031736),(1465,4464634536725028732953),(1467,16174817455),(1468,1523775),(1469,1425471),(1470,16174817343),(1471,101167352135833),(1472,4612231017210325729309),(1473,1094478076094898346),(1476,16644980853),(1477,227),(1478,9150666051479267631279),(1480,15302189190),(1482,4612194984015663161404),(1483,123615100178949695544115210),(1485,1126025263718940826),(1486,125356675096726),(1487,1062978719843836074),(1488,1053969871388590215),(1489,101167352135827),(1490,1040432681274720431),(1491,75869061298355680436478105),(1492,9187577545776577298584),(1493,1245208),(1494,1917034),(1495,15302221962),(1496,14832795857),(1497,14966014030),(1498,1687630),(1499,549472143847800858),(1500,128658296397871),(1501,10469466139),(1503,481917598943272974),(1504,56220806644783689098453024),(1506,113256879095883),(1508,102266795712559),(1509,481935743771074619),(1512,16711614643),(1513,4464548966684787605536),(1515,96),(1516,837755298705260571),(1517,5387070839943004946446),(1518,4058549434985549742094),(1520,4058747597217511890961),(1521,136347495391259),(1522,481917598943272977),(1523,72844901651521690095435870),(1524,436899195593809937),(1525,14351864159359312551942),(1526,495439394686681102),(1527,549472143847866394),(1528,16645005529),(1530,873792346222944394),(1532,85768349949985),(1534,4722915986902753198139),(1535,16711983320),(1536,869298093920878737),(1537,137455598461123),(1539,3468402267055859392538),(1540,4464648029931456340016),(1542,78621188775968),(1543,122408351372412926619615298),(1544,123315045737123898500644930),(1546,111606604980283),(1547,833228057832972320),(1548,999913480378695695),(1551,70729798237268071574225031),(1552,14942159963120948363279),(1553,797205857883873312),(1555,562985691509096480),(1556,9224457533571481575594),(1557,549489186345279538),(1558,96216797290539),(1559,4612230989720387510304),(1562,4612194960923368480800),(1563,833234654902837280),(1564,4058639516324013137962),(1565,116010960470195),(1567,4612231017210728636476),(1569,37783396492990288990052411),(1570,409871000759820320),(1572,38690127764707354199203895),(1575,136347495702621),(1576,13825851503),(1580,7600761188634916823101),(1581,72544182730539139542409248),(1583,510074822238007782464790691872),(1586,1982587),(1587,510089331044808486663254966294),(1588,932341341542989959),(1589,131948845293658),(1590,131955220668523),(1592,126457662529583),(1593,8228243255208392794269),(1594,131950053400672),(1596,137454323122290),(1597,1826894),(1599,8154438232074015719456),(1601,131955220668463),(1603,79171347521552),(1607,1126025263719006362),(1608,137454255825050),(1612,69521204567150204940370054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577354,get4 s2577354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146433089330625 0x286c3848757055e 0x116421843138092 0x12459480de8cc3) (w 0x103433048918626 0xabc341871b040a 0x5aa102c3130092 0x69414384a305ba)) (q (w 0x1c4a330c561108a 0x21163888717144a 0x211416281d71021 0xf841ec83dd074a) (w 0x210c11f80d90f26 0x81406f80d90906 0x110c49188910cc2 0x247c18980e50092))) (q (q (w 0xe964938756840b 0x110c4488661161a 0x1243848313055e 0x1392102c91f040a) (w 0xa5c550431396c6 0x19dc089878e852f 0x282c26087110dee 0x2d8c02484838cee)) (q (w 0x2d8c2c144e5840a 0x1e4e51482051246 0x21c1b68a7f093d 0x193a24fc1a70672) (w 0xfac500863d1886 0xa5c06b8a6313c6 0x1e4c0d389f9093e 0x394024844309ca)))) (q (q (q (w 0x1922272c00d040a 0x1e4e06080d715f2 0x1034408c2910a4d 0x1c0459b85ce908b) (w 0x160a448c0491582 0x24ce159861d141e 0x192a50dc2b30b9d 0x2362512c7b10972)) (q (w 0x286c51280d701fe 0x23661f583e1081a 0x11242d58251075d 0x1794146828b0c02) (w 0x3fc19f89b505c6 0x1e0c38d86a70e72 0xf8c1f388d90f1e 0x138402488911266))) (q (q (w 0x1c44422878e84a3 0x12412887e50a32 0x139449f84e5040a 0xb8e1048b2284a3) (w 0x142441882bd1615 0xacc37386fd0e02 0x283a1d7c583057b 0x310c41544499886)) (q (w 0x111e341867f088e 0x1d3c4648a6d0e0d 0x180630e870089cb 0xebe4918049075d) (w 0xc5a224c4490fa9 0x194c40a84351172 0x13140df809700ce 0x1a9c3c28783013a))))) (q (q (q (q (w 0x12fc27280978e72 0x10c4206878f0e36 0x124300848f0892 0x266c3d0409d875e) (w 0x814024809d0e2e 0x12412880df01ca 0x14241488b48813b 0x2bac3548317881a)) (q (w 0x205c3d043af8092 0x8fc02483af0e2e 0x2d45d18a710566 0x37c06c809d0cae) (w 0x27612882050092 0x37a1d7c9390e35 0x94404e80b7816e 0xacc1d2409d8092))) (q (q (w 0x12fc24f873c84a3 0xacc48643a5961a 0x1d5c37786770a32 0x1a341d28250886b) (w 0x94607284430eae 0x1d54482823f1739 0x1d8414880d90566 0x10d412887090dde)) (q (w 0x81404e86ef0092 0xb2449f8b0c874b 0x2741d286ef0eae 0x1bb204ec9e7040a) (w 0x2582102c6f7097e 0x10bc2fe40b5816a 0x1c44408878e8593 0x1e1a1d2c7e50a32)))) (q (q (q (w 0x22e41b4442f8b22 0x123e0818b088893 0x272272c8870eb9 0x123c06f4591965a) (w 0x123e04e80490b22 0x193c0e689bf0c79 0xf6406b86431402 0xf8404e8049020a)) (q (w 0xf620e6c48f07d6 0xf8404e81cd0f6e 0x11620e6c48f07d6 0x14cc3844459855e) (w 0x2c1c29984e48b23 0x2c1c34d84590b22 0xea42bf82f5020a 0x123c1f581cd0166))) (q (q (w 0x25f404e80ef0092 0xacc15e86ee839b 0xa5e4078296857b 0x1a320e6c1cd16b1) (w 0x27d40e64447888e 0x16e4241843488b3 0x120e0248459057a 0x42453182511051)) (q (w 0x16e424189f9093e 0x39402b800d08b2 0x42604e8443039a 0x282c06b84c10f61) (w 0x342dc86771566 0x12422c810916a6 0x94424f829684a3 0x734221800d0212)))))) (q (q (q (q (q (w 0x2412084c45901ca 0x1d8437782910fa6 0x25c38042518e12 0x3941d7899b0f1e) (w 0x2a841ab8015039a 0x42422380b30156 0x94404e804908b2 0xaf422380b10156)) (q (w 0x42422c809d0092 0x195c05980de812f 0x42404b83eb0f6e 0x1d1a04bc09d0092) (w 0x2ae21784b9097e 0x42605f88fd012d 0x73608488610625 0x14643c387930b75))) (q (q (w 0x27407781cd0fca 0x42443084350cee 0x2c3430e8a0e839b 0x1d5a128c8610b06) (w 0x99628c83a504ca 0x1bba0dcc40d0371 0x203c0dc87090ff2 0x2d4c12886a90092)) (q (w 0x14402b81d103ae 0x218404e80ef01be 0x12408481cd04ca 0x2cc5158a2c81bf) (w 0x25c04e80df0162 0x25e04b893f017e 0x2760a7814d0c15 0x117a058c14515d5)))) (q (q (q (w 0x202420c40b38722 0x25c02480b081bf 0x4260a2870e812f 0xab42f184731415) (w 0x1b1426080490e32 0x1e8a0e6c0970f1a 0x51416486ff0226 0x73436280490e32)) (q (w 0x10820e6c0970ebe 0x1a143ca42518522 0x1ae43a64297893e 0x11cc3af87a3052e) (w 0x12438c82af0f1a 0x110c07281cd0bc6 0x23ba072c0971246 0x153c3af840d028a))) (q (q (w 0x12438c86ff0f46 0x396072891f012e 0x1c6415789bd0ebd 0x1e3436284c10092) (w 0xb8c04b879f1246 0x19842d941cd81ca 0x6e43d14297801a 0x1bfc07f80d9028a)) (q (w 0x110c3cf8553052e 0x1c6415780e5039a 0x25c3af878d0092 0x3940068049016e) (w 0x3960c18c1e816f 0x21da0dcc90103a9 0x7360038aa90752 0x188214bc00712e1))))) (q (q (q (q (w 0x2c8411c42bd8f5e 0x8e655884fb08d2 0x1412164c05506dd 0xda2171c209074e) (w 0xf5a189c2db05ba 0x135a1b4c2df05b6 0x136a1d2c45108a6 0xc8418743af895a)) (q (w 0x10865088a4087d7 0x28ec54c816d1561 0x31c113442f860e 0x10d6060803c844f) (w 0x2732221c7e70ef5 0x2964162444782da 0x97612e887c88b3 0x117e1da83c10a05))) (q (q (w 0xbda239c1a31509 0x2a7a241c77b0e62 0x123e17082df002a 0x1b7224fc2911155) (w 0x1ff42c144e58a36 0x154e45986ca8a67 0x1e5c3a788df0ec1 0x31b425a87908aff)) (q (w 0xc7e18f87588b23 0xb6016802907b9 0x246a108c7fd0421 0x144c11e45b38ffa) (w 0x16141ec83dd09f2 0x16242c5879a89f3 0x50409b860c8a27 0x50648c8632826f)))) (q (q (q (w 0x1a7a2ddc7fd12b9 0x14643a245fd8a36 0xe6c2dd460d8e9a 0x18f452e870a8c9f) (w 0x1ff435046578e32 0x109e2138bb08cc3 0xeba342c5210d3d 0x27641af46a183ea)) (q (w 0x1ff419885470b0a 0x2e9c12c84f88d73 0x1db227cc58501ae 0x1882362c6d51362) (w 0x1c5e3a886fd95de 0x1d763b38bc50c11 0x187a3c9c7f90e11 0x2f723d7c74717ca))) (q (q (w 0x1ec60eb8bad0332 0x1ede4e5813b0c89 0x1ec23e9ca1917ad 0x7c433b88cd159a) (w 0x12ec198892e8f63 0x2046476873e901f 0x20c63b381450e25 0x1d44422c1450e11)) (q (w 0x1c2c09e8644910f 0x117c3494891820e 0x3c4ef869b069e 0x1a8400980091716) (w 0x15740fa8b5d095a 0x1c1c1488a8e88bf 0xde435c4693904e 0x22ce3ae87508d43))))))) (q (q (q (q (q (q (w 0x172240bc2b3102d 0x20c22e4cc5b1796 0x2f2c43f48c99796 0x15742038bb5175a) (w 0x23b61bd86b891b3 0x3e42f683e50861 0x151c27088df07fe 0xddc1ba83310de6)) (q (w 0x1bb437c81450d72 0x1c04378858d0dde 0x236431d855d080e 0x157c37387fd0abe) (w 0x26cc37f45ed91b2 0x1bd4290851b0dee 0x1b2427c85ec91df 0xdcc48a869f11de))) (q (q (w 0x1bd42038b530d72 0x157437c86ed0dde 0x236438086f10b1a 0x23b430b44f98abe) (w 0x1bbc20384f908be 0x1bc42ae86f90dda 0x1bea27cc55f11b2 0x1bb437c84f90d42)) (q (w 0x101c46c86f10dde 0x22ca27cc55f0aba 0x160a2f6c55d080e 0x1ff449e46a18e5e) (w 0x23663fe84308d73 0xc7e3848291063d 0xf8447a80b111b1 0x23b62f684f9080e)))) (q (q (q (w 0x2362349c6930e9d 0x1e52477c31f1192 0x1ff402484e589ca 0x117c3d8846091eb) (w 0xeec20c834f0aba 0x1d6a22fc8ed09f2 0x1f4446f47b19796 0x55404c47d18662)) (q (w 0x1ff463f490d83de 0x1ff44ac87b09237 0x192c1fb88f49267 0x24cc3c8813f1382) (w 0x151c2c284071236 0x165c5da82b307c2 0x15742f688ed08be 0x2604378445f89f2))) (q (q (w 0x163c27c83e1080e 0x157c22f87010dce 0x5142db45ed8ffa 0x1bc49686f091db) (w 0x1ea423081f50c2e 0x12ec37783310dea 0x1bb42f6855d0df2 0x1ff422f855f09f2)) (q (w 0x19dc48686169237 0x181c033882500de 0x106c20c86f106aa 0xcc42f6891b0df6) (w 0x1bbc37686f90f52 0x13e41dd845f0dea 0x106222fc55f0aba 0x117c173c2e905ce))))) (q (q (q (q (w 0x1ff4159894485d3 0x18840cc893488bf 0x205a27cc7590e12 0x17b62c786d3048e) (w 0x2b34214490d8ebe 0x31c47044f989f2 0x24b617485869237 0x24ce17582ed0831)) (q (w 0x188a49ac7fd15dd 0x27604e86450296 0x52e1a98c2309b5 0x24e63a786850f1d) (w 0x193a49ec9750d3d 0x77c3d74945880e 0x200427c87070c3e 0x1c1c25d871289f3))) (q (q (w 0x1d6425d873c92bb 0x117c128885092c3 0x1864317871892e3 0x18be3fe87070e16) (w 0x200431789711219 0x1c4456c86ca921b 0x200415987f90e16 0xd4c26d81d70f26)) (q (w 0x26cc05f88090832 0x20041d28827121a 0x2d523c9c427080e 0x200413181851846) (w 0x20240a58418921b 0x109c400890d017e 0xba43c984f90cee 0x1c1c50a86188297)))) (q (q (q (w 0x52e40082b30296 0x13e63fe87171765 0x1d9a38bc2510e7d 0x257438b84bb04a2) (w 0x24b427c814b0e2f 0x209c17484071002 0x1fe40eb89ba8297 0x209c131809f080e)) (q (w 0x7f461544f98522 0x10641da83c10a02 0x98c04f84f9069e 0x165227cc2e90522) (w 0x14ae3fe84310a56 0x7cc33b81991871 0xd3c1a984db03ae 0xaa405f88090832))) (q (q (w 0x1d6439e852b0ebe 0x101c14884f90ea2 0x209c131809f05d2 0x1c4a0a5c7fd0296) (w 0x1c2438387939796 0x5a20a5c4070296 0x20611e80810412 0x161a464c4071191)) (q (w 0x2324408490d804a 0x9c18748c98296 0x221a013c3dd01da 0x25820a5c14b1192) (w 0x52e174814b0e2e 0x260c21f835301bd 0xf0434d850081bf 0x7cc1118419076a)))))) (q (q (q (q (q (w 0x35c01280268447 0x1db436a822304b2 0x1d9432285190a42 0x51409e845f0ec6) (w 0x24cc27c81311002 0xba40a580df104e 0x13e61ad8608804f 0x88c38bcc450ced)) (q (w 0x1c3c15989190c32 0x3fc174814b0e0e 0x88c01248c9804e 0x101c2dd839b12a2) (w 0x37c4998263013e 0x2324400810705d2 0x52c013870f0e16 0x209c20386fc804f))) (q (q (w 0x165411f8a4e8447 0x1a961a786a48dfb 0xa4429586fd0ebd 0x9c3a88709108a) (w 0x209c131809f080e 0x1c1c25f8710804f 0x1cf425f87568dfb 0x223437e82511193)) (q (w 0xba40a580df004e 0x52e4eb83d8804f 0x1bf64d989a51761 0x183a4b8c8df0ecd) (w 0x7c4557497d8566 0x1b444c0c03b0cee 0x98c3ae874d12fa 0x23d24bec7fd080e)))) (q (q (q (w 0x233a47ac0ff11be 0x260433d49838f02 0x286c47a89830a36 0x98c203875d12fa) (w 0xec4e448f58ffa 0x2024327892a92fb 0xba420388f5017e 0x19da47ac263013e)) (q (w 0x75c0fa81f10f5e 0x1ffa4c0c6a50f5f 0x7c4315867700f6 0x1a9415981d703ea) (w 0x3fc15989811232 0x4fc1fd86408fff 0x1ebe098873f0f5e 0x106435281f51431))) (q (q (w 0x1ebc4b880bf1012 0x2fc40484190ffe 0x3fc47a8bff0dfa 0x1ebe01382e9080e) (w 0x101c3d7858d0eb9 0xcae1a7832a8ebb 0x2db23d7c7fd12f9 0x1ebc33d87ff8a42)) (q (w 0x37c0138bd71436 0x2f5a3aec2e90eba 0x20223aec75d0b1a 0x1a9447ac4191716) (w 0x25c6466867703e2 0x25f600380ad1931 0x14044be87af0419 0x1a9420c83b50782))))) (q (q (q (q (w 0x31c4446867703e2 0xba42b7897101be 0xfec01149719266 0xd3c0fa815509be) (w 0x1b4a011c35506a6 0xdec4aa44df8a42 0x8321bdc0230c42 0xf04280895592fa)) (q (w 0x1ebc1958419076a 0x25c43ae887e8f5f 0x6fa013c263004e 0x1d84131843309f2) (w 0x1c6c0a281bf8ffa 0x1d3c3b78407104e 0x101c2bf44f9804e 0x15fc06f87ae8aff))) (q (q (w 0x1dbc49982e910ae 0x9c3b080ff0f0a 0x5023aec26309f2 0x50607f874f0566) (w 0xf04280899512a9 0x50c0a047af876a 0x1ebc20c80230c66 0x13e43ae857f01be)) (q (w 0x9c3b7876101fe 0x98c174841b1266 0x13e6289845e804f 0x1c422bfc7fd1371) (w 0x1d1a3aec7190a32 0x13e44aacc6d0b22 0x25c65e584e489f3 0x101c17482511165)))) (q (q (q (w 0x129c32f88ee92fb 0x1c2c38a87190e26 0x101c27c897d0e0e 0xc7c2898263013e) (w 0x1d1a18fc027080e 0x1ff4159874908ea 0x197e35c87b089f3 0x197c3b389c10f21)) (q (w 0x98c04f82b309f2 0x2a6c33b44f992aa 0x1834419803b0cbf 0x18363fe85130e7e) (w 0x18323e8c4a70fa1 0x2a6c3c348ef9796 0x1e5401d85190cee 0x18344b888ef0ece))) (q (q (w 0x9c289840709f2 0x1d5a27cc7fd063e 0x1cbc28c803b0cbe 0x1d6c3af87511382) (w 0xacc18f84f90e7a 0x9c2898263013e 0x1e9c5fe431f8ffa 0x24a413244f98ffa)) (q (w 0x27c27c85190eca 0x2ff2132c51304c6 0x94438c44f98ffa 0xba406f82650eda) (w 0x117a132c31f004e 0x113c47b460d8f4e 0x23de0f188bc91df 0xba418f80df13ed)))))))) (q (q (q (q (q (q (q (w 0x98c04f80270a26 0x1b024b8c7fd0566 0x260a360c13102aa 0x1fec0248b6d0a32) (w 0xba413280df12e2 0x1ff418f80270a26 0x144e17480de84cb 0x144c3ab851912e1)) (q (w 0x99618f82650ebe 0x37c013895508bd 0xc7e013860d05d2 0x1c1c38a87d10e25) (w 0x22ac3d8445f8522 0x1e4447687128a27 0x117c45986930a26 0x27c174840701be))) (q (q (w 0xc7c2bc802704c6 0x1d1429086d088bf 0x1e1c29086dc8a27 0x2b605686968c1b) (w 0x94639f82510e0d 0x23c2349c25916fd 0x1a5e2038263013e 0x1a5c3c3cbff11d1)) (q (w 0x9c499845f04ca 0x1e4e20387928d2f 0x69c187880d07b5 0x126c33b84f115fe) (w 0x25144a8839f0942 0xf0420c83530692 0x24cc131809f05d2 0x1e4c3c387fd0e16)))) (q (q (q (w 0xa4438885210d96 0x117c49982510d2e 0x99401382e9063e 0x162c2c7871484a3) (w 0x9460138251063f 0xf121cfc13f0b6d 0xf1613189951716 0x2eb2158c2b10ac9)) (q (w 0xac615880ff11be 0x37c49683c50a0e 0x98c04f82e9080e 0xf161328251004e) (w 0x1cfc3a4826d0c3d 0x1e2429086de88bf 0x162e327895089e3 0x141c131809f0561))) (q (q (w 0x148430a42b18f0e 0x244c36089191436 0x55409880ff0566 0x162c24e82b08c9f) (w 0x24cc3d782f706a6 0x27c1748407078a 0x9445ff802704c6 0x163463a425184ca)) (q (w 0x21fc013825104cb 0x9461cf8642804f 0x10ca158c7fd0f49 0xf163b78379028a) (w 0x1aa224ec7fd0865 0x20cc1534027804e 0x41e0838430854f 0x162e3fe804910a1))))) (q (q (q (q (w 0x101c34bc9790c81 0x1b063fe858d07c2 0x1ff42c6895909e1 0x1cf41bc875a8f27) (w 0x2640f786768f4b 0x4ec097806700f6 0x193c36a80c70f66 0x2663fe80ff0566)) (q (w 0x193209dc7fd0d2d 0x1ff421889c1027e 0xba45c5892a8c9f 0x9c1dd892d078e) (w 0x2fc29a84fc8d2f 0x1ebe43889b309ae 0x1e42360c6c10e7d 0x1ff445989591796))) (q (q (w 0x190c4bc87508f63 0x1b043d887fd080e 0xeec20c83530f5e 0xf841e388710f52) (w 0x24b434b83f7080e 0x1ebc13282e9004e 0xba41e388710f52 0xeec496841906a6)) (q (w 0x1c2a132c697004e 0x14040fe810712b6 0xf8420384d70a6a 0x12840cb88710f52) (w 0x2c645b045358ffa 0x78411f8677046e 0x235c3fc86d5102e 0x19143b48291027a)))) (q (q (q (w 0x209c29a81070e16 0xfdc1e683e1080e 0x99424d80df0d2e 0xba41e388710c06) (w 0x24b420c83531266 0x14d63fe80270776 0x7c433b8c71163d 0xacc011846103ae)) (q (w 0x95c199823688c3 0x1cfc04c86448667 0x1d5a04cc7a70ea2 0x1e4c32744df89be) (w 0xccc04c858d0276 0x12840cb853508c2 0xfdc13280df0936 0x180c1a983550d2e))) (q (q (w 0x106c49984190f52 0x24b41e383cd10e2 0x27c15982e9080e 0x9c1dd83e104c6) (w 0xfdc4a486528133 0x101c38d88270d2e 0x9c04c876f07c2 0x8c0a0413b8ffa)) (q (w 0x194c09f81bf0b2e 0x106409d869707ee 0x1d3c3b0841b0ede 0x101c01383bb0132) (w 0x2663fe8400804f 0x1a7c3b389370f29 0x2bf4218413b8ffa 0x25020a0c7fd0ea2)))))) (q (q (q (q (q (w 0x21420dfc44f08a2 0x1c2a132c1110b6e 0x16da199c5f317f2 0x12ec3b343cd908a) (w 0x27fc55244018e7e 0x4a63fe812888c3 0x114443883d108c9 0x2a43c04535889e)) (q (w 0x16ee2ad85ba8153 0x148436a45f38736 0x1a5e39789c08c07 0x2a52360c1551801) (w 0x1a7c3bb47938332 0x1fa438a47af8e86 0x144c4ea84fc8f63 0x1ece3fe80bf0c1a))) (q (q (w 0x160a013c2e7004d 0x145433547d19066 0x1fa662c874e8a2b 0x205e3cb89390dc9) (w 0x22ce3b0858f0e11 0x1bc2474c07b15a1 0x23b63768617126a 0xff420c82f31365)) (q (w 0x183a478c9330776 0x1bc437f86c90976 0x31ca489c6ed0df2 0x1bc2496c5870d36) (w 0x1bb437c8617101e 0x1ff421383a5125a 0x2d744968416901f 0x101c407815103e6)))) (q (q (q (w 0x27c452144178262 0x9c1748416901f 0x2ffc37e44178836 0x24de004880e925b) (w 0xba420b87550dde 0x24b408a8119004e 0x7dc1d744178836 0x278c21843af884e)) (q (w 0x116249cc7fd0de2 0x247222cc13103ae 0x116435282f7076a 0x4c40df86570d36) (w 0x28740a886af104e 0x101c1d781511272 0x464098802705d2 0x24b44138933022a))) (q (q (w 0xaf20dfc4170836 0x1b4c0a0824702a2 0x1bbc384875f143a 0x24b420b8677037e) (w 0x4c401382e9080e 0x106c41381150232 0xba449b89128283 0x26cc08a8119004e)) (q (w 0x39c55287ef05e6 0x10641a788f101c6 0x38e0a0841b0776 0x38c073c4310ea1) (w 0xf844138131080e 0x188a071c7fd0282 0x65c0e181df0c3a 0x101c476862f050a))))) (q (q (q (q (w 0x23344d983e1104e 0x19dc56680e70cee 0x23c40a880e30d5e 0xeec20c82f3069e) (w 0xba4203814107c2 0x45408c8131004e 0x1aa43fe841b104e 0x39e3fe892e81c7)) (q (w 0x74c02987ab0101 0x7cc0c28163039e 0x1bf43528a0680a7 0x14c36485fd0dfe) (w 0x2d4c073861703e6 0x12ec37886f5104e 0x9c37686f90662 0x1d9c428869e80a7))) (q (q (w 0xe0441640818e7e 0xa6c0f383e307ce 0xaac30e84330532 0x1d34368861f0a56) (w 0x1ff43a0871d0d0e 0x173c19884e4822b 0x17f430a411981ce 0x45408c862b0c62)) (q (w 0x2063f7862f0102 0x1ff425d8aef0c55 0x101c0408401176a 0x23f208ac82704de) (w 0x2d445e941199716 0x46408a876f0f46 0x4563fe8053080e 0x45408cc3a51365)))) (q (q (q (w 0x61c53d4115884e 0x40c0b489c28283 0x14ac5eb41bf820a 0x101c3548b7115d6) (w 0x6fc4078289104e 0x5042568b1b057b 0x14c137811503e6 0x2f5a029c2e90836)) (q (w 0x7cc57081158212 0x1d42029c0531002 0x88e3fe873d0446 0xaf44078289115d) (w 0x88c0f98141037e 0x1d443848845055e 0xba420380530dde 0x1ff4137841b004e))) (q (q (w 0x1b9c2c788ec80a7 0xd120a0c4070e02 0x2040ef8207021e 0x1dbc39f870b0c46) (w 0x43e56688cd104e 0x1ff4413808118bd 0x4ae3fe812a8103 0xa240ef85270c61)) (q (w 0x4ac0778a1d068a 0x6fe1038acd119a 0x88e38389350c31 0x6fc3a789350c65) (w 0x43c04085330446 0x209c3578677119a 0x101c0a084270232 0x14c137802705d2))))))) (q (q (q (q (q (q (w 0x101c48689388103 0x1c042c7805305d2 0x24b2087c0270dce 0x43c08cc9b30f52) (w 0x1cca087c0270dea 0x23343624141900a 0xa9c33b41bf8ffa 0x6b2111c7fd0d5e)) (q (w 0x243408d405f80be 0xa24105828500be 0x9bc09580ef0a56 0x17e203867700f6) (w 0x25fc0a5c7fd0295 0x14340608651004a 0xcc402f86e313da 0x88c03d853309ca))) (q (q (w 0x1abc33b81bf119a 0x209c17480e30102 0x9bc20d8053021e 0x52a02fc7fd080e) (w 0xcc421880c107c2 0x195c3898c67004a 0x101c0df805f0e0e 0x1abc33b882704de)) (q (w 0x1e5a02fc7fd00a6 0x209c02f874f127a 0x229202fc0530d5e 0x5a2040c18901b6) (w 0x2e0c50e80570206 0x15c08b8c8e80af 0x38e10388ef0102 0x43c20d82e900be)))) (q (q (q (w 0x10641a788f080bf 0x43e49683bb07ee 0xab4350405f80be 0xa2429541bf8ffa) (w 0x1d7c0df808100ae 0x1ad43ac84bb0dde 0x1c2445987510232 0x17c3aa873d0ec2)) (q (w 0x106c01382e9080e 0x1bc202fc05304de 0x1b1208cc6e7028a 0x1f0c33b88cd104e) (w 0x5142d141bf8ffa 0x1f0c33b88cd037e 0x14c02f826f104e 0xba408c80e30ffa))) (q (q (w 0x43c013841b00be 0x1064179832a80a7 0x2fc17488091266 0x234553405f80a6) (w 0x7cc0048013001e 0x202420c82f30d4a 0x38e1748053017e 0x1b520dfc02714e1)) (q (w 0x88e3b387650d0a 0x209c05585130b05 0x2ac4b742a78ffa 0x1ff41ff42bd8ffa) (w 0xe6c4bf89508657 0x1ff430683310656 0xa9c11182bd0657 0xa9e357882704de))))) (q (q (q (q (w 0x1c1c36889910c81 0x1a6c1a242bd8e7e 0xaf403d812b01de 0x1b2a15ec1d70156) (w 0xaf45658711117a 0xa9c01284db03ae 0xd3c1798933080e 0x20240df841906a6)) (q (w 0x19dc1748053017e 0x1b2a153c0e30d5e 0x24a40a288310d0a 0xa9c40886af0446) (w 0xa9e029882701c6 0x245215ec3cb12d9 0xa9c3358a210a6e 0x6fc20c82f3069e))) (q (q (w 0x2fc404805f01c6 0x14e43f82e900a6 0xeec05f89a5119d 0x2d7435284191012) (w 0x17e174858703e2 0xec3648bc90c1d 0x14c02f86770de2 0x162437686f90976)) (q (w 0x1bfc3fe80270e02 0x14d446740e3804e 0x2f9a1a2c587054f 0x2ac24687fb10ae) (w 0x9bc17480e3068a 0x2682071c7fd00a6 0xcc437884190046 0x1bb437c86770976)))) (q (q (q (w 0x204c32043818ffa 0x1d921d7c7fd0da2 0x14cc19583ff8c06 0x1edc56680ab075e) (w 0x1cfc2c6874e8657 0x2df459c8ace875f 0x2d444fe44178ffa 0xebc20b858d0f2e)) (q (w 0x19dc56687b70656 0x2ac137840716fa 0x106401189331672 0x43c05f88090702) (w 0x38c174802700be 0x8e3fe80530836 0x8a195c2f30fd5 0xa8420c832b15be))) (q (q (w 0x43c05f88090702 0x9c174805f01c6 0x1062011c0530836 0x22f202fc1f10d4a) (w 0x136c0eb81f514ca 0x1b4c20c834f06a6 0x202402f86b5091a 0xba41a280bf0eae)) (q (w 0x14c01380230dde 0x10642c6837a80bf 0x43c05f88090ea2 0x8c39e876100be) (w 0x106c174840700a6 0x12145d040238ffa 0x17e1e988a480a7 0x1e42071c2650275)))))) (q (q (q (q (q (w 0xba41a2410f86f2 0x67402288de8277 0x124421d85f90b96 0x22ac253829b1212) (w 0x1c0437386fb0662 0x115c4aa86ed0df2 0x61c2354265836e 0x5a4140429b861a)) (q (w 0x203c195c8050206 0x45c648434593e2 0x1064179829b068a 0x101c1328b8b1012) (w 0x8c137802709c2 0x2792132c2e90836 0x1d243688641029a 0x43a1a7c73f0e0e))) (q (q (w 0x1ff41b283630662 0x1e441cf864a821f 0xdee3fe8a1286cb 0x2a3a1b2c8df06c9) (w 0xfdc1584381904e 0xcc42db8ae9004a 0x1bb437c86fb0de2 0x41408186888563)) (q (w 0xebe0408056873f 0x2ea2195c1050655 0xcac2f4441789e6 0x109e20382b105e6) (w 0x3541bd84170505 0x109c4a389e10736 0xac41d784070562 0x3c0a043af880e)))) (q (q (q (w 0xbcc1d781170012 0x5021d7c4070562 0xdec39944178656 0xf6c1cd84f306f7) (w 0x2042358ba9005e 0x109e20382b1061a 0x109c0a08117082d 0xbcc1d78025001e)) (q (w 0x19121d7c4070562 0x1ff438586d511d2 0x46c0988431084f 0xd3c20b832b001a) (w 0xfdc02b83e10cee 0x109a218c8270ffa 0x41c3858645027a 0x1ff41f0834f020f))) (q (q (w 0x101c21880810cee 0x2061fb8355104e 0xf8441381070ced 0x1ff4137838107ee) (w 0x81c15e88f8820f 0xebc0408289020e 0x2e2c40484190562 0xba4203813b04ca)) (q (w 0x8c137841b004e 0x41e1e687508103 0x101c040873d0eb6 0x2f242fe40818046) (w 0x1be437f86770d92 0x1eba09dc8590dda 0x50412f800f0bbe 0xa841668ae30656))))) (q (q (q (q (w 0x19fc01f819c8283 0xa6c2fc83a70b96 0x10ec0d988091256 0x22ac4848491086e) (w 0x1c0437d8331094e 0x138420386ed0df2 0x6760db845712aa 0xc340c3848508d1)) (q (w 0x6760ce82a1068a 0x1bc433b803b0275 0x1f4209dc7fd10b2 0x6ce3fe885912aa) (w 0x38e098815301c5 0x38c15080570281 0x1aac42c84070366 0x67409d82a100ae))) (q (q (w 0x9c13780231266 0x38e20d808105d2 0xf7c1dd80d507f9 0x9bc4b54141928e) (w 0xc340a0839b080e 0x259a0d9c7fd1266 0xa840d9828309f6 0x50417480270276)) (q (w 0x10641798933061a 0x24cc0ce8141076a 0x9bc01180810836 0x38c18682e9004e) (w 0x4ee0d6828481c7 0x38e17482a701c5 0xd140c380530535 0x2c0c34b40538542)))) (q (q (q (w 0x1d4402986b50076 0x1cf4377875b1266 0x9c174885901c6 0x204011826f0836) (w 0x39c30b40538ffa 0xcc445582890d82 0x1bb4412860681c7 0x1bc419880e30cee)) (q (w 0x1bb437c87010df6 0x14d400440e392aa 0x5061508587068a 0x1c20cec45f0e9d) (w 0x1272038c7690d6e 0x6740388af50b2e 0x13408d813102aa 0x105c142820b032e))) (q (q (w 0xae459c82a10656 0x1d0c004404d8cee 0x46e3b1800880e3 0x46c1b280ef0275) (w 0x101c026800500e2 0x504026cb390542 0x942038c40701c6 0x1d6c071c7511672)) (q (w 0x14c038873d0dde 0x9c17484070102 0x1c02029c0230836 0x101c37686f90afe) (w 0x20662486d080e3 0x14543fd8ae30b05 0x2554137802700e2 0x24ac1cd802310b2))))))))) (q (q (q (q (q (q (q (q (w 0x14c05f82e91012 0x19ac56440718ffa 0x1d444e08b470a0e 0x1d7c3ab84a70a32) (w 0x1d8437787590eb6 0x9c20380710e7a 0x14c05f802304de 0xc7c56a871a80e3)) (q (w 0x4ee0d181688237 0x255438385130101 0x1eca040c7fd0236 0x13c4253895304de) (w 0x1fbc08d826f0d3e 0x1d9c306864e8283 0x1b9429089c082ab 0x5043c7879d0ede))) (q (q (w 0x9bc1f083f702aa 0x173a0a0c7ef0236 0x88c330819d8c1a 0x5044a888170736) (w 0x46c49989550fde 0x14c03882e90102 0x506203826f0046 0x1fbc34f889909e1)) (q (w 0x6b40ce8766835b 0x1e720cec7ef12aa 0x1ff408d871b078a 0x1e1c283819c835b) (w 0x13f44d484f0833b 0xfdc1e381550d3e 0x1fbc0d6819d07c2 0x20408d89330282)))) (q (q (q (w 0x14c03882e9017e 0x206203826f0046 0x15c08b813b050d 0xdea02bc20715fe) (w 0x247c1e9818d000a 0xb8c47c839b00ae 0x9bc5388081040e 0x14c05f80270836)) (q (w 0x241a2405785d2 0xbcc02b804d0542 0x106c0138a710832 0x14c05f88090046) (w 0x41a026c07105d2 0x1d6c071873d080e 0x1c4026873d0dde 0x106c01384070046))) (q (q (w 0xbcc17a84188047 0xed41e0841e809b 0x12840d48bae80a7 0x10641a48353009a) (w 0x148447f405380a6 0x81437b86c90de2 0x37c0138701013e 0x1ff457182e90046)) (q (w 0xd245c588ea804f 0x8c01388f506a6 0x14c0df402785d2 0x8e01382e90046) (w 0x1db2013c07b0255 0x278c4244053828a 0x8e173802280af 0x1c628d851f0f3d))))) (q (q (q (q (w 0x1c437085170dc5 0x1d3425d879480e3 0x1d3c25d87968103 0x1ff41ac843281bf) (w 0x5a2071c7fd0806 0x41e11e8aff01b2 0x4ba08bc7fd0259 0x1ff4201411b8ffa)) (q (w 0x4be3fe8404825b 0xd8a09dc7fd06c1 0x1ff43e541418ffa 0x6363fe899882ab) (w 0x28ca0cec7fd0839 0x1ff430941a98ffa 0x6ce3fe857c835b 0x9aa0dfc7fd0551))) (q (q (w 0x1ff407a420b8ffa 0x88e3fe847481eb 0x271a128c7fd169d 0x1ff4603425f8ffa) (w 0x9ae3fe89ae84cb 0x24ea141c7fd067d 0x1ff4498429b8ffa 0xaa63fe8926854f)) (q (w 0x1f3a01dc7fd0075 0x1ff42fb42b18ffa 0xb8e3fe8a96857b 0x25a024c7fd0091) (w 0x1ff426540978ffa 0xba63fe852485cf 0x19da05bc7fd016d 0xcc018430d83a2)))) (q (q (q (w 0xce0bd88be8063 0xc7e09488e117b1 0xa5a195c06d022d 0x31c0aa42978052) (w 0x10b4016842e867f 0xd160bb8872805b 0x17d21a4c2f906bd 0xfa42f2434f847e)) (q (w 0xd56533835387ca 0x8fc0eb81630ced 0xd66033811682c7 0xb0c56981630581) (w 0xd7e033815482c7 0x8f21b0c3b70751 0x1fc1b743638d36 0xdee06c887486cb))) (q (q (w 0x6321c0c143022d 0x1b41c0418d865a 0x10b406d8a548753 0xeee03d8140875f) (w 0xf061ba840b0939 0xdba1e2caa501d5 0x30c2d443cd885a 0x740c98aa287cb)) (q (w 0x7140e180a1008a 0xb0c10a81170256 0x10b459e4193858a 0x15b417487c48387) (w 0x7162b985790af6 0xf742a28321100d 0x85601283f704b2 0x250a174c4b70a65)))))) (q (q (q (q (q (w 0x492190c3e10b1a 0x12d429941258122 0x100e03d8bec87fb 0x1016634808702d5) (w 0x1972203ca8d06e1 0x296a20bc7091702 0x61423544198ac2 0x1076198812e8837)) (q (w 0x175220fc5770c45 0x29642a9442788f2 0x10ce14788928863 0x19da21dc06f0275) (w 0x5400b44599036 0x1b4095445f8022 0x11d6413853288d3 0x1992242c2bd0ced))) (q (q (w 0x209c38586f11182 0x84418f86ee891b 0xc7e25c87668423 0x124615985550a65) (w 0x11d2256c2ad0a65 0x241c16544cb95da 0xe4426d44e58b0a 0xcc425d80e689e7)) (q (w 0xa16150828481cf 0x15b4162821d0381 0x14c227ec5790af6 0x91c482450d8492) (w 0x149653a836e8a2b 0x4b229bc4bd0a65 0x176a244c56b0912 0x182405283ab0086)))) (q (q (q (w 0x4ac00d828301ea 0x236418c80f10252 0x30b45db4043893a 0x104446f40f18ff2) (w 0xeae15d847481eb 0x1046148854f0ad5 0x23e223ac13d022d 0x27ec0c28a53017e)) (q (w 0x17622a2c1a3034a 0x1b9a2a9c0d901b6 0x1bea2bbc6ff048e 0x13e22bdc75b01fe) (w 0xc941cc457d8a3e 0xe6628e8ada864b 0x13e22bfc06d11ed 0x9144624583897a))) (q (q (w 0x49604a81248b2f 0x45a2d1c02507b9 0x8bc5e845cb8572 0x176e4e987268bab) (w 0x19222fac7ad0a65 0x1d9209fc765027e 0xae401345f790de 0x28e41b085408bfb)) (q (w 0x234c19c843c86c3 0xec5eb46039562 0x9b43aa460790ae 0x7bc197876313e6) (w 0x181c33b86a909ca 0x139616582cd0262 0x7c45eb803b0ced 0x139642b82cb09ca))))) (q (q (q (q (w 0x81c307c03b13b9 0x19dc150828910ae 0x51c5d6461396ee 0x2e3425785170ee6) (w 0x1aa456d8b8b0786 0x81c0fe85850d36 0x51c3078676828f 0xa2413982a10c26)) (q (w 0x51e42b820709ca 0x1ddc0d2c1a5173d 0x2eac28b889684e7 0x2b6c5eb8b711712) (w 0x215c0a3823f04aa 0x95c1e14147840e 0x51e0a382078a46 0x19a2272c5930075))) (q (q (w 0x2b6c14482a10646 0x11543c2844f0cd6 0x219c16543238f02 0x164c01d86bb0646) (w 0x161442e87810ec6 0x2d72191c9e9028e 0x2dcc158460f83e2 0x206c3b9860f0ef6)) (q (w 0x2e2463286770a2e 0x19ac2c9803b15b6 0x11443c087630c8e 0x8fc4f4844f08aa) (w 0xa0201dc32304aa 0x16145708901058e 0x2dc4272867684ab 0xec4f4825517ae)))) (q (q (q (w 0x29c201dc323028e 0x146425986a90d72 0x2e2c1978b8d16da 0xec5b886771392) (w 0x51e03385808077 0x1bba12ac9230a65 0x27a401d42b1899a 0x27a4303403b836e)) (q (w 0x46a163c03b0cee 0x61433b411b856e 0x161402480eb0647 0xa061408b83099b) (w 0x2dec01dc03b0b0d 0xae42b8828104f6 0x8cc1188aed16fa 0x239c266828684f7))) (q (q (w 0x2df415c857104f6 0x9ee118823315da 0x2b6c5d68a4b16e1 0x10642a280eb0d52) (w 0x9dc5bd832f030a 0x8cc5768b7d0512 0x212a13bc27b0462 0x7e411480bb012a)) (q (w 0x72435986b11152 0x9ec13b82cd0596 0xae401782330462 0x12205dcaed16fa) (w 0x15c459381c9858e 0x17540e441f995da 0x7e20e4caed0ae2 0x2b8c5bc81c90176))))))) (q (q (q (q (q (q (w 0x12412b83c48177 0x2df401d85850abe 0x15c45768ae30176 0x3aa0e4c2b90cee) (w 0x2d84552823709da 0xec2c2804904ae 0x2ec57181c90d5a 0xee2b88aed16fa)) (q (w 0x2ee16d82dd06e1 0x3ae1b8834706dd 0x2c9a0e4c02f1721 0x81e02481f9840e) (w 0x7e610381f910ad 0x148c1e181c9046d 0x1220e4c25710fa 0x1260fc81c910ae))) (q (q (w 0x1220ddc1bb0251 0x175411d4049858e 0xe9c06c83de8393 0xcac30c41f9860e) (w 0x7260e48234840f 0x228211ac36510bd 0x4d430c425783c2 0x2bb209ac1370cba)) (q (w 0xd5c2c8413796fa 0x9ee2c2853484ef 0x162a140c5611621 0x130c1dd42878ada) (w 0xb2e2618402858f 0x25a166c3691531 0x157c2f440978b26 0xcfe09e833e8657)))) (q (q (q (w 0x25421a3c2ad1015 0xda459943bb86d2 0xaf615c82bc8787 0x10ba1e2c58d0ad1) (w 0x15545f74403885a 0x133626088ba885f 0x67a087c277021d 0x1484019419f82c2)) (q (w 0x8d600282348067 0x1f4a13bc2b91781 0x16640b142b983ea 0xb9e2cd82e682c7) (w 0x38a11cc2390079 0x166c29540e38ade 0x1186159846089cb 0x19ba0c9c2af0325))) (q (q (w 0xacc02142ad855a 0xaec41382c28087 0x25e2918096855f 0x1332161c4b7068d) (w 0x163c20842b5856a 0x8e61838238868f 0x19da10ac0d70429 0x155c396441180f6)) (q (w 0x1f6c54844cd8e46 0x1466033840689db 0xc1c00288f30599 0x14ae0c58ab10056) (w 0x3a1ebc4ef07ad 0x6f62c281bd16b6 0x116a240cb2f0901 0x1d943b583990bee))))) (q (q (q (q (w 0x2b6056850089df 0x4ce31a81330c89 0x14d6576804915c5 0x2eb40dec42d0379) (w 0x15162168bb50976 0x155e32180c70da5 0x1d44378894b0e15 0xa8c08f456f8ede)) (q (w 0x18ec12986fe823f 0x162e28d85328ae3 0x11aa2c7c27b0d35 0x163c28283d1071a) (w 0x1bb213dc27b0b0a 0x10721e8c73d01fe 0x246c326441d81fe 0x9de2d9827688d7))) (q (q (w 0x1a6a02fc05f11f1 0x8f42c2858f90e2 0xf1c5ff869a8b23 0x922c8c23d0b22) (w 0x6f42c8826116aa 0x98611d805f0092 0x2f5c57581090ff1 0x75c34d86a914e2)) (q (w 0x17c024823d04c2 0xf4c2c7850480bf 0xe3202fc05f0b0a 0x42602f85850b7e) (w 0x1aa443f80a90b9d 0x2cbc2a0856f0d36 0x2bb41378545078e 0x163c11681fd0092)))) (q (q (q (w 0x16140de827b0212 0x11541c6410980be 0x17e02f81090cd6 0x426003800d0119) (w 0x21fa0decb310ec1 0x19ec3548b6d15b2 0x2b8c13d854517ae 0x14c38c405f80be)) (q (w 0x8b62bb86c880a7 0x1b7c38a82470f35 0x10e2078042847b 0x1d343b688490f35) (w 0x188c1be843a84c3 0x1d9c198873f0ed2 0x1bda13dc7510e7e 0x235a1bec6c90a42))) (q (q (w 0x31c21243c78522 0x18721e9c7090c7a 0x10ee29186ef13c6 0x1d3a02fcb8b00bd) (w 0x1ec3a4456f881a 0x209c1e3870a8aef 0x163e1f0861c878f 0x219432d829d0e01)) (q (w 0x15be2b7873c853b 0x16463a684bf0f19 0x7522c9c55f130d 0x18c0904405880a) (w 0x69c202406382a2 0x2e940c280cf153a 0x226c25140cf954a 0x12cc38841218936)))))) (q (q (q (q (q (w 0x12cc3c744058e2a 0x1e822ccc79d0937 0x2edc13882910402 0xd9e1b384d284e3) (w 0x1bea1fcc3f91419 0xddc60844d386f2 0x67a2cdc8d90f8a 0xb2446d45b38362)) (q (w 0x140a164c3011172 0x28b410489570a72 0x2fc2828a2b0b0a 0x28b410483a703f2) (w 0x12cc3b9453980be 0x17a625f86408bab 0x17de37d84b10df1 0x1bbc07980ff0cb5))) (q (q (w 0x8fc0dd40f39776 0x181e5a086d28377 0x20bc1b780550805 0x17c55f46138b6a) (w 0x13843fb461f800e 0x18d602f85868c5f 0xd44485464f8abe 0xfc41ec43519636)) (q (w 0x159232bc05f0746 0x17c49f45658b1a 0x198602f8c648cb7 0xbda337c3391505) (w 0x2242342ca810f82 0x103438d46978092 0x77c03681928d3f 0x1a96036862c8d43)))) (q (q (q (w 0x1e3a1b1c45106c5 0x11e451b46ab986a 0x278411c81cc8d5b 0x624002842d101a) (w 0x2ad20c4c6ad12ca 0xa44564239800e 0x1abe08987568d5b 0x2a4c05e811d04ed)) (q (w 0x1a5c33b8a39123e 0x19c044815d069a 0x281c1fb83f311ca 0x2aa45308a91129a) (w 0x10b41d780db10ee 0x1240058007074a 0x1d8c34b87c484ef 0xebc1f08a0707ee))) (q (q (w 0xdcc02488270016 0xeba13bc2770712 0x12441387c507c2 0xd360c482770f9a) (w 0xe9611b880715ed 0x209c1ab803b1389 0xe9402482771196 0xebc06d887707e6)) (q (w 0x9dc0c483990b26 0x17d21a6c34d036e 0xec1a6842d13ce 0x6dc024882706ae) (w 0x221a6c18904ee 0xe6613b823f0886 0x36c43b8481046d 0x29820c4c2770312))))) (q (q (q (q (w 0xe6443e808301b6 0x24c1b74237869a 0x36c1848883006a 0x60c0e9842d075e) (w 0x1dba01ac2770112 0x247c0c486f1186e 0x21dc21680071472 0x19dc11b83af01b6)) (q (w 0xe143e24007806a 0x2aa41f084ed0c32 0x1c5438583af01b6 0x209c00580070e1e) (w 0xeba003c2770092 0x1e003869707ee 0x27d2049c00501c9 0x193c63240e5885a))) (q (q (w 0x212c2504189813e 0x21c23942378672 0xc142d14277800a 0x184425805c860b) (w 0x17603f8925066e 0x1fe424e84cf068d 0xd1e0e284ac80c3 0x15aa1a6c4e707b1)) (q (w 0x11ea1ccc58d0992 0x227c17b831d07ae 0x25a417b847d00be 0x2d741a88a07134a) (w 0x291218ec479084e 0x2ffc1a8c38d1716 0x11e45c58940874b 0x9741a843d78432)))) (q (q (q (w 0xe941fb83d703e2 0x147c56d8219063a 0x2ac426a8524874b 0x309a1ebc3071446) (w 0xbc5304443843e 0x84e558818b0426 0xbda239c3a50c49 0x30341b7447b81d6)) (q (w 0x2b6056854088fb 0xf62240c55d1851 0x17c1d18511015a 0x136c0e581aa815b) (w 0xe2424083350956 0x11ce23987fe8357 0xbb41f783a30775 0x10342dd448180be))) (q (q (w 0x1e3c26f87650943 0x24a2256c2190a42 0xbac212813f07f2 0xf641dd83c30182) (w 0x1dcc02f84ad0736 0x147c56d84df0e56 0x148410c87650ff6 0xfdc290813e8777)) (q (w 0x21241e1c2190ff6 0x1d141dd83e10eca 0x148410c847309e2 0x16d419c84468777) (w 0x282419380bf08ee 0x17c3c383b10a7a 0x11cc131851f15b6 0x148439582190ff6)))))))) (q (q (q (q (q (q (q (w 0xf0c46c43b18776 0x1d9420683b107c2 0x1e3c10c84df0ada 0x26743b243b18a42) (w 0x137c2b683e10786 0xf0e10c85210f1e 0xbac18083271221 0x15741e187870a7a)) (q (w 0x147c56d805f0762 0xeec10c87fb08e6 0x15b459a87648603 0x137c23984f10ae6) (w 0xc04283878f0432 0x8642ae860d0a42 0x2b6a180c51f15b6 0xc0428f83278c6a))) (q (q (w 0x176461a86828603 0x2adc23d43b19056 0x2b1c38443bb860e 0x26141d183ba8787) (w 0x19d434c43f980be 0x2d2a212c16102ca 0x1ac5f544478b1a 0x1ae15981170252)) (q (w 0x60c06d88a51511 0x10743af42b3800a 0x19dc1598aa10736 0x156402f874d00f6) (w 0x80a23bc0670f2a 0x16bc2e880cd14d2 0x1cd435180a30006 0x12438c88270432)))) (q (q (q (w 0x15642f18bef007e 0x22d223dc01b09c2 0x11dc29c847b0566 0x4ac09480670182) (w 0x1564131804915da 0x12e441382550f2a 0x15640248aed0f1a 0xa443d142558f2a)) (q (w 0x2f8c12a80490e32 0xace29a853284ab 0x1f1420483770bc9 0x11de1e0835311b2) (w 0x3e409480a5025d 0xbc01487de825f 0x11ee2a78532805f 0x101a256c2910ce1))) (q (q (w 0xd4a264c37100b6 0x61404b43e587ca 0x2b741b741838306 0x235a267c4dd03a6) (w 0x2baa26ec2bb104e 0x1a6c5d244e78092 0x14242c4852c89db 0x1496148832889e3)) (q (w 0x184a164c2ed0591 0x102c41f42ed860e 0x514322453d8812 0x15662f486488a9f) (w 0x1b422b6c93f15b5 0x1d322c4c61500de 0xa022c6c63100de 0x1db2140c2e105ba))))) (q (q (q (q (w 0x2db22d1c6310286 0x21ec5eb45af916e 0x157e2af8ada8ba3 0xf622f4c91f15b5) (w 0x141456d45f5965e 0x189623688808a0b 0x2b6a31ac1f509e5 0x1744299464f8cb6)) (q (w 0x196e2e882b28a67 0x2b6a159c26f0565 0x174423d461f8c3e 0x12262e8848888f7) (w 0x1bb220cc4190ced 0x19c63a7873d0226 0x7bc1fd4027804e 0xace2e882b287f7))) (q (q (w 0x23ea1fec53507f9 0x14d448c46758402 0xff62e883fc8d2f 0x12422bec5d10af9) (w 0x1ec38f44918ba2 0x162e2e8858a8d33 0x2b6a280c50115b5 0x157456d45038a06)) (q (w 0x10fe21f8ada8abb 0x2b6a21ec4e10879 0x13dc56d44fb89f6 0xb162e882c489ef) (w 0x1f1215fc5d1057d 0x174446c46b18ba2 0x14b62e8852c8d67 0x2b6a1d1c3a315b5)))) (q (q (q (w 0x13ac56d43a7874e 0x15ae2e8856a89d7 0x15a224ec5d10939 0x13842b145698ba2) (w 0x14462888ada8ac7 0xb02104c20915b5 0x174441042c18ba2 0x1ade270884c8d6b)) (q (w 0x2b6a31fc4e10c7d 0x13844ed46b991f2 0x13e62e884f88d77 0x82a10bc5d1042d) (w 0x294456d420b8ba2 0x1b1653c8ada8d83 0x29a2370c4e1142d 0x138450146fd8ba2))) (q (q (w 0x1c763e08ada8e1f 0x2e2212fc5d104bd 0x19ac56d472d89c2 0x1cce6018ada8cd7) (w 0x6d2135c5d104d5 0x174414141b58ba2 0x1cd65618ada8507 0xaa2374c4e10dd1)) (q (w 0x138449142a98ba2 0x1e7e27087be8ed7 0x11023a5c4e10e95 0x13842dc444189c2) (w 0xa5e27082968b73 0x2da0e6c4e10399 0x174423040b78ba2 0x1c6270807088c3)))))) (q (q (q (q (q (w 0x2b6a011c02315b5 0x17441e0448f891e 0x64e2e881928783 0xab23d0c8e715b5) (w 0x174402142ad8ba2 0xd8627083608087 0x28e23d5c4e113dd 0x138427747af89c2)) (q (w 0x180e270860289df 0x2b6a2dfc5bf15b5 0x164c56d41f983f2 0xcae1958ada8b27) (w 0x9c22c1c5d10b05 0x17c56d427189c2 0x166e2e8859a80bf 0x1a8229cc53915b5))) (q (q (w 0x1a1456d46a18ba2 0xba62e882e88d0b 0xd1a030c5d100c1 0x174423b43478ba2) (w 0x8e6270823888ef 0x2b6a1fcc3f915b5 0x195c56d40ad815a 0x14de2e8853689c3)) (q (w 0x2b6a18ec31d15b5 0x120456d41ab8356 0x17463b5805e8903 0xbda32bc7b10df5) (w 0x48419a84830baa 0x17d2241c7f50f4e 0x20e434980d707ee 0x14ca2c2c58504b2)))) (q (q (q (w 0x147c29945d58a3a 0x1a4e12282c08beb 0x1ec6322861d0ca5 0x1be23d9c3730939) (w 0x14ca3dfc6ed0976 0xec29947c1841e 0x1f161fb80dc8f87 0x19da3e5c5470a65)) (q (w 0x31ac3ac47cd897a 0x1b7425886de8f9f 0x1f7e033889c8fa3 0x1f0a0a6c14d0a9d) (w 0x2ee4299454f86ae 0x123641d848c8f87 0x176a3f5c9290ec9 0x17822edc00b0022))) (q (q (w 0x5a2f0c68f0272 0x17d23f7c68f0286 0x12dc2be42b7856e 0xdcc35845f58aaa) (w 0x1ff625a86fa8fef 0x1b7a3ffc2e90ed1 0x3041564805896a 0x202e627876c9013)) (q (w 0x1c6a406c4b10a65 0x235438d4417882e 0x183c3bd480f853a 0x205e04f85329027) (w 0xafa410c81b0ee5 0x69433b42bf847e 0x113c25c84c10eee 0xcc4165482588a6))))) (q (q (q (q (w 0x1d542a687848597 0x189a265c4cb0f0b 0xdcc0f98447029e 0x114c22884d716ba) (w 0x1d54354876315d6 0x11942b08366829f 0x2d743b987770e86 0x20943e684c309ae)) (q (w 0x19dc2298451089e 0xf840a6861c86cf 0x1e04453863f04b2 0x132c28f85170db2) (w 0x2bac22882f506ce 0x53c3aa86a90ec6 0xc9e2af8326829b 0x24c04b414d829a))) (q (q (w 0x16fc61d8c7886cf 0x2d7455e874288cb 0x114c22884c309ae 0x1d5231fc14f0cee) (w 0x2bb43c085170b9e 0x21f2412c6a90ec6 0xa445768825057e 0x19a215fc6a915d6)) (q (w 0x5241988265135a 0x1d540268777081a 0x2bac3b182bf0aba 0x1b0c2df404d8d52) (w 0xafc33b8aeb0522 0x1d0c0268b650eee 0x7dc1c880950122 0x113c26b8b5d03ae)))) (q (q (q (w 0x1bd4151845308a2 0x18fc0a786a9029a 0x120c25b8458809b 0x114417a82ef089e) (w 0x246026877b0e52 0x97204ac0db0471 0x7320a4cbff07ee 0x124437a40db81b6)) (q (w 0x147441086d8829b 0x12cc105414f8a3e 0x1bd4026877b16da 0x19dc25b847a83ef) (w 0x1aa4026877b15da 0x14fc17f42398dea 0x2bac22a8225047e 0x1144233817715da))) (q (q (w 0x1b6410086d9089e 0x114422782391036 0x132a0fbc1f70dea 0x896026877b0962) (w 0x157423280910a65 0x2bb40fb82250eee 0x15745b240918f0a 0x229a0fbc453089e)) (q (w 0x7840fb8517069e 0xa44026877b0cee 0x24437a8aeb0d52 0x1144227814e83ef) (w 0x42c01a833a829f 0x206c10481a70152 0x157423285bf095e 0xbcc22781f7029e))))))) (q (q (q (q (q (w 0x244026845308a2 0x1d8c5ca8754806b 0x1aa4148804d0ef6 0xd43bb86f515d6) (w 0x24612c881c806b 0x114422a8c170a85 0x143c026877b15d6 0x1dcc5118743022a)) (q (w 0x19ac28b851d0f02 0x1d8c2288455089e 0x2a6026877b006a 0x1b6428d81490f01) (w 0x2a633b80a90217 0x2a40a7866b0215 0x2a601a8455089e 0x113c0d2880d0eed))) (q (q (w 0x1dec3c28aed08a6 0xd60548035009a 0x1dec01a82e90ced 0x1e1457680a9009a) (w 0x1dec1f0809a806b 0xe945ff8743081a 0x1e043b98ab70eaa 0x12436c851b0a42)) (q (w 0x1f2c026c6a9006a 0x26e01a804915ce 0x26c25888130f99 0x26e01a855d0eee) (w 0x2504054c4c116d9 0x124228844f0cee 0x183c01a410b806a 0x1dcc5118742822b)))) (q (q (q (w 0x4543bd84b3096a 0x456228844f0216 0x13408a814d0135 0xdcc15c8446809b) (w 0x114c22884d716ba 0x26e3548755006a 0x96c1f08a1f0c8d 0x86c3968bff10fa)) (q (w 0x1ddc206809b0ef6 0x1342af85610eaa 0x13635480350a8e 0x113c08584b104e5) (w 0x1e14299409b88a6 0xc8204dc77b0136 0x1d0c3aa8bff06f2 0x146c2908781156e))) (q (q (w 0x1aa401a80490db2 0x45429a809a822b 0x4544e0409b8ef6 0x12404f8ae70ef6) (w 0x161a04dc0350136 0x136026809b18f6 0x135c5ae81f5072d 0x114c22882f305de)) (q (w 0x26e1ab8035009a 0x25040858be116d9 0x189c0eb81f10cee 0x26c3a1888116ba) (w 0x1b64228844f009a 0xd63b180350092 0x1a3a026c2a1059d 0x200403f809b93a6))))) (q (q (q (q (w 0x1e1c51f86028217 0xb243ee8448822b 0xdaa0a4c035085a 0xdc20a6c07f0fb6) (w 0x11d431b414f885a 0x53c033807f0d06 0x2bc06083570076 0x35c1e583af0092)) (q (w 0x5a40fd81ce834b 0x2bc16f808714a6 0x7de1e583af0092 0x7dc33b88010b95) (w 0x12416f80c10892 0xd403381a5085a 0x4c408e813483ef 0xec028804b022e))) (q (q (w 0x69402480c106ae 0x7dc1da83b900ce 0x1a0c04e8154826b 0x2bc0608067026a) (w 0x35c1e583af0092 0x2762168371034a 0x130415e85d50bd1 0x6241ab803b0c52)) (q (w 0x17a40e4876a826b 0x10b414d8134834b 0x1241ab803b040e 0xd5c01d8206826b) (w 0x7de06080491002 0x115c301890307f1 0xd844c6863083f7 0xaf42f4827f0512)))) (q (w 0x8cc14d82310c16 0x16c02c81f703f6 0xd5c01d81350806 0xdbc024880105be) (w 0xf2c1d780d7013a 0x4d621680c1015e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(3,136903090692231),(4,1867911),(7,1867915),(9,1867923),(11,657604719695413264),(17,14832746610),(18,14966702233),(19,62266542191716886244491290),(21,127008760782983),(22,8523368653385798639754),(23,1058448728514551943),(24,109413756493959),(25,463901001544753174),(26,229),(28,62871558931738411075223692),(29,639039),(30,127007687565462),(33,2474701588973169598122730388193309),(36,1581239),(38,869297544232173725),(41,136352327729185),(43,614074480144479855103802032160),(46,8191291231262745960587),(47,1826930),(48,37783101264017565820608544),(49,66498484090637877469454481),(50,544755278406032920444406988938),(53,117570471193471488761184273),(56,136351656632435),(64,1117021364273741935),(72,136904768413849),(73,8634008573885799587975),(74,837770147750010995),(75,8486502173637977514081),(76,549489738181656602),(77,864771402066083873),(78,7785458355292259934359),(79,1523835),(83,20273039378020927273554197639621591080),(84,15435948079),(85,128658297176175),(86,9224493551923542573170),(88,12885696545),(89,8892389111500119351435),(90,116010826260627),(91,74961887318280648151580769),(93,122059683815566),(95,15705358563),(103,4766938247725361725835215040094342),(105,1040432681274515591),(109,113811735502963),(111,128656685891695),(113,302090920856209824533436432410),(114,15772278971),(115,481938492550144017),(117,999912930488664206),(120,3549773293393632533466952254095386),(121,12483526683),(122,4612167953620597448730),(128,49482385825851),(131,58639654561377445085495434),(132,113259563843727),(133,7637816817918155997217),(135,72544182690003443488702478),(136,1117024661198004336),(137,4612095881731566329888),(138,338961783775439307086307548071774498414707),(139,34087008124942),(140,105565598990369),(141,30238314774542),(143,66498004466286411235147924),(144,137454725906634),(146,66498631664601462463430801),(148,34087008157718),(149,34087008157710),(150,549489738181591066),(151,4501415422237312548883),(153,10470228001),(154,522473265795330428010805444655),(155,1974335),(157,495439944778072078),(159,126454038577185),(160,495439944778039310),(163,78621524320288),(164,8892285520461749043339),(165,67103352657658782212120650),(166,564564738620434863205414740107),(167,113813011087502),(170,35736275566606),(172,648580475258642513),(173,7600923351755667136544),(177,571986937804114269992246542368),(179,873790146729820294),(180,873792345753075846),(181,873796743799586950),(182,124804368777350),(185,14905419600110310195234),(186,195),(188,2089335797133173826439968242941962),(190,101167352037529),(191,10846928735012546469894),(192,10847144912192706764806),(193,8191178623677325320289),(196,123),(197,8523413689381267292294),(198,914299450007707730),(199,126456052375686),(201,2231312664359215139258764009668622),(206,508960090112655377),(207,262473513392659557448776220682),(208,10994736881380184383498),(210,69521425824484202256842871),(212,563016481593212990),(213,4888642615819942615468230025756786),(214,508950743660183622),(215,128655344099466),(217,4612235524110300332094),(218,170161456540441796331366764112777616883778),(220,125356070977678),(221,453122928903613940359953121306),(222,128651182596171),(223,5050916748228279694518374927654944),(225,127008090218646),(226,299617459219596615550576746528),(228,136901547188390),(229,4787230567801684267853193982386351),(230,113809520910451),(245,1080969473349263407),(246,2271877479334687806636249575604240),(252,8523395674982824697970),(253,571993587855776251576056922251),(257,11289920813158069854226),(258,1035941176476033082),(260,100617327632498),(261,63229301415995),(262,102266796662930),(263,1007731),(264,837755296758890518),(265,8523422707027560284334),(266,9187559539074045165721),(267,170161456621576387110593497139729249402946),(269,4612235521361185693788),(272,2332724720236450689190755142156294),(273,563014832191529022),(275,517946396499173401),(276,7158165463545855164550),(278,9150449853955188408377),(282,8191291231262276436107),(283,75566571647585086510588043),(286,9150666030035837517881),(296,544988887132012576),(298,74962034928262032564641824),(299,72544183090809514660061227),(303,64878568890427),(304,9150666037728257966112),(309,63229100089403),(310,4612194978517701885969),(311,1917051),(312,36876480542149558088843290),(314,1277980),(315,8486434621845811880075),(316,1035896640617848925),(317,8855491110952751710304),(320,129205704024239),(321,4501442453181932240922),(322,9224241334398605303962),(323,1117014766331551840),(331,122055388356723),(334,102265050898493),(338,10470162465),(339,355818457570394129),(340,549505682375499838),(341,544971292731113504),(342,453131393155261185790444830734),(343,292768064666468384),(344,56220363837385567313018912),(345,15704440942),(346,463901001343385614),(347,67077927714871),(350,837748698682490902),(352,292768064666533920),(353,508942495175229478),(354,292768064398032928),(355,43985767284783),(357,481935193209880623),(358,999917877820973194),(361,1468229558448218118),(364,194621209395299),(369,927843780974084118),(371,2474746159650508610282520186388512),(372,549504033309048879),(374,8523395679932305236162),(384,126451823632439),(385,1121523315976560841),(386,8486475147094625820822),(390,96768432914478),(391,1035941177416278150),(393,122059751022787),(395,309521886523473348041890078779),(398,1121528813869990002),(399,128650310377568),(401,127005875298350),(402,1080983221607956624),(403,1532018),(404,4501487472134567878682),(405,1026924081684103282),(407,1966192),(409,12886179873),(414,128656552321162),(415,35737819095054),(418,752161614132011022),(419,2474753587291223978450729214271520),(420,896275155826376783),(421,1085481873164558512),(422,549710664971540758177021583410),(424,136905372786916),(425,123314123386405014953541657),(426,16617317561419301641935026824428068870),(428,78619242397718),(431,78619443724310),(432,1121512318041210995),(433,128105386918038),(434,8191291231262276198539),(435,4746653366775582932558693098528865),(436,14899937475),(445,999917878827737235),(446,1035930181091385402),(448,436883250191933454),(454,1867943),(457,1116994974384054330),(458,436884902009765920),(460,309521886228307428464094838833),(463,7600900817820719300686),(464,1522279351851835410),(465,14295916658),(467,14161174642),(468,436883251869696017),(469,549504033107746878),(471,118761148833927),(472,594269252683394874094970593312),(477,571995401355186141262490222694),(478,3579078211954563874838),(480,436899196936232992),(481,58033051536480717282738208),(482,4612235521360111829052),(483,7084112727038407139353),(484,1026940026213752974),(486,114363102445710),(488,113262180548635),(489,58034047588584960276488224),(491,72846304045479037058334897),(498,16617317561419301641822431885672923142),(501,1049465170840576134),(502,297135835857880420980431011864),(506,1026940025743884441),(509,9187347839653445312657),(510,67078129066063),(511,126456051982432),(512,128656685785184),(513,8523368653385798598790),(514,1080990367291924544),(515,8634076139426088599690),(520,11677589519),(523,7084252352374509142076),(524,1058448728715903022),(525,1040455772025577647),(526,4501487489178541875259),(527,8633724797622929457199),(528,9150666051479267909830),(529,544988886527975456),(530,128648968003619),(531,136905372786883),(532,50031738748942),(533,43433863675926),(535,517946946456272922),(536,1116998272919207993),(537,4243043903368260198426),(538,127007687565335),(541,56220658985295144712355872),(542,15705333875),(543,129208120270962),(544,1117005965272440910),(545,37783322480813119646203927),(546,1035908187906162790),(547,563003285842821152),(548,596756015898580572025390678210),(556,1044962122311065646),(559,107212048482320),(560,571983612963129057768741756960),(564,279249017567920145),(565,72541157491529348190494752),(569,16174211127),(571,1010189298781438891347935494169),(574,67103057766500562993897504),(575,616566985978854322080776290498),(576,1121522765348323442),(578,6862972500924113879062),(580,309521886154502435021900972058),(582,614076294787898654870836068384),(583,1126007121710071922),(584,64878904459323),(587,1053944575707963435),(589,126452159619183),(590,53332488618016),(591,4612194984015327404091),(592,563003285842837563),(594,106114751537264),(596,277331515939597768003812868140),(598,4612167939325604216858),(611,309521584070648515997811310680),(612,8634076139426088837262),(614,15705071739),(615,596754201993319784273983955086),(617,8855274878243026100282),(622,35738154885145),(623,126456051982426),(624,117108257243250),(626,309521886523392280498073468960),(627,1499200),(628,7785075503138874343474),(629,138005152686194),(630,1040456870597681327),(631,70730646467704150381297702),(632,4612231018861204144216),(633,1085497266461343889),(634,83018429882400),(635,138003944464498),(636,67078129041467),(637,124808731189362),(638,35967941457989171128123424),(639,1126029112546640046),(640,1126034061355532402),(641,1099002567986659442),(642,1126024165750882418),(646,36574359997414816983998489),(648,136905641074802),(649,1035941176207663182),(650,4464404833902378016800),(652,8634076139426088566799),(658,37783433350432045056516122),(659,37783396511001936975593504),(660,837749804301860987),(661,571997215260491957862472794286),(662,545000433883349080),(663,309521584070648515997811302488),(664,4464643554371925901368),(665,67078129041470),(666,63),(667,549504032906395695),(668,1053956124540297330),(670,117269494288334069109948482),(674,1826927),(677,999912929817378960),(679,113807641722990),(680,136904768495769),(681,1080964526017429616),(683,100065759412247),(684,1035941174194331672),(686,16846250098),(687,16845856882),(689,138004414283891),(690,4612235521360850067548),(691,105565599522880),(692,563017031415988284),(693,563017030879117372),(694,15772401778),(695,113256207982670),(696,9150422813657874776121),(699,1080977167783157775),(701,131953878499355),(702,549502383840256055),(703,508963386433069073),(704,52780517818382),(705,549504032906371119),(706,1130540408151400601),(708,927841588460568591),(709,549505682375163959),(710,1117005966950203407),(711,977349845126438944),(712,1117019165250486383),(713,13893066866),(714,53330676514872),(715,531460493849018393),(716,131956831387759),(717,1010196854678518973768973959200),(718,14351864145614343323654),(719,4612231017210728341529),(720,14499438098204019736582),(721,136349106503713),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,14462490561363849658374),(727,69517588338696539913707542),(728,3318039),(729,262473513392673069347169959946),(730,118761216139399),(731,508960090381475872),(732,12483256435),(733,50583642456123),(734,3187015),(736,3186983),(738,3350823),(739,3186987),(740,72544182690003993244426272),(742,8670969627573507727499),(743,4612217503663067455550),(744,136354878709879),(746,549502383840616510),(747,3350845),(748,1080944184179867760),(749,107215269806113),(750,14647165200672710262850),(751,106115288473719),(752,702641815480746017),(753,1116972981198831736),(754,15052993570294320398402),(755,1053922586415644778),(758,55010737023469092134674464),(761,116004651491387),(762,517976083514449967),(763,1080992565912526906),(765,481935191867539503),(766,43433863675930),(767,544971292731129894),(768,6862625694617493258272),(770,436899195996561422),(771,102266795638811),(772,50583642390587),(774,1053968768856678506),(776,436892598725197841),(777,69823657410005444494672066),(781,864776896872423488),(782,563003285842886688),(783,1035941174060408946),(786,1085481322602963049),(791,1121528812863561843),(794,1085497266461483153),(795,684627416971264024),(807,1925234),(811,8855301948774091194429),(813,8188248174),(815,1117024664486862894),(816,1826939),(823,8670969627573507973259),(824,7600896270784342122528),(826,4612203968122623287322),(827,1425454),(829,1490998),(831,837749804301860922),(833,864771402066083904),(834,71032915325061543570718834),(836,927821796849270862),(838,80273610948698),(839,80273610948704),(840,864793391291850816),(841,2398355985748178763801),(843,43432856993809),(844,113262784274447),(845,1867955),(847,864744461010952256),(848,272377034223537003753420095505),(850,1080943082922696719),(852,124),(853,69517404051404735983771680),(854,999913480378310791),(855,69517846773262505013010464),(856,53332220182560),(857,53332488683552),(858,292766965087731744),(859,1116998268691046464),(860,1017928977057505394),(861,999917878760751219),(862,126457662636143),(863,126456320450662),(864,614090803705735665615608791154),(866,1126024166220931186),(867,1080990366889271354),(870,914299450343251994),(880,136903090839667),(884,125356540354675),(894,292766414929133593),(897,126456051982451),(903,6863013045421294633075),(907,783676368243613728),(910,1058472920589344882),(918,16643956851),(919,136351656632410),(921,137455598067826),(922,1080988716816547951),(933,1035941171979771982),(942,1117019164310954048),(949,136354877857907),(958,136347495628832),(963,9187577558973267247304),(965,131956831281248),(969,68611041764138978644549679),(972,1116994970424639603),(975,9150666051479267827827),(976,842273747041992818),(978,1080977166776877137),(979,131956832059503),(980,1026942225639678146),(981,75564763627946491797192819),(982,131956831797359),(983,119311172780147),(984,684597177045221400),(985,114905475416096),(986,9150422796067836272662),(987,10201727009),(988,8670969627573977489550),(989,8670969627573977735313),(990,102261024579611),(991,1053955574985515066),(992,64878904459326),(993,8634112121488494018607),(994,9187455929892188864646),(995,53332220182593),(996,126456320278555),(998,11677851755),(999,131957099716698),(1000,1080992565644091446),(1001,1179681),(1002,1053968769527701568),(1003,1040456872140914830),(1004,68916963049800271264268430),(1005,8412670175645416308881),(1007,999912930017943567),(1008,15704481851),(1009,828762948495417479),(1010,1117019163908300858),(1011,508942495779250208),(1012,927827290380312637),(1013,126456722931745),(1014,869298093987930257),(1015,657604719695413281),(1016,8412715208892306628743),(1017,12483256427),(1018,131957100691567),(1019,114905475383328),(1020,562985691509030944),(1021,136354878374007),(1022,1080966172600033338),(1023,8854986659412752973871),(1024,12886081569),(1025,102265051127866),(1026,1080963973576777782),(1027,131957033582792),(1028,453119302236781511120410304526),(1029,16643981405),(1031,864793393506000955),(1032,113262583201825),(1034,122060086124691),(1035,102262501130302),(1036,563003284097818680),(1038,136904768422041),(1039,102266796204086),(1041,15704481907),(1044,707150362641645626),(1045,80273610948732),(1047,127007553347786),(1049,1117005969500332110),(1050,819735405792378934),(1051,1040432131183337622),(1052,136905573728409),(1053,1116998272918749241),(1054,563016481593065532),(1055,14315123807345938333762),(1056,1080977173152391232),(1057,102816686727315),(1059,14899765398),(1060,508960090113040416),(1063,1116998272918937664),(1064,136351656632416),(1065,1085473625686343855),(1066,999913480378720398),(1069,1053968764628787306),(1072,15704998011),(1073,1040432130981970062),(1076,1053928081825734717),(1077,927847088032440384),(1078,1040432681274704047),(1081,495422350444249102),(1084,1117025214578606256),(1087,90),(1089,72543740508641409404895374),(1090,131957100232815),(1091,12885639201),(1092,72544220182542367950495883),(1093,131955691233424),(1094,126457662529632),(1095,8523395675534191108231),(1096,12886147105),(1097,517946946456313882),(1098,1035927975893524519),(1101,1941675),(1104,8855491099955487432747),(1105,33249407921889691792883726),(1109,563012083009683516),(1112,596758433233301061579059953696),(1116,8892357580805304344770),(1118,463901001410535438),(1121,36876591447815424003498039),(1123,545000429789265945),(1124,126457662529626),(1126,128656685785135),(1128,999917878425231510),(1129,127007486197902),(1134,138003206168711),(1136,50031738748950),(1137,7084387452663326171179),(1145,8523422702080093708430),(1152,1867947),(1153,127007620407462),(1159,869298094524833945),(1163,1117024664419237999),(1168,563003285842771994),(1187,122060287918215),(1189,4612235507614068727858),(1191,8191286724913869807751),(1194,131957100494959),(1198,1053955575388168256),(1199,4612235510914348630090),(1200,128656685785178),(1201,123617277192009961460531234),(1203,74962256293719262832951494),(1209,1058442681200550027),(1210,136351656673399),(1211,10201341985),(1213,62127709175825),(1218,127008090243279),(1220,896278454763905098),(1221,436899195794989070),(1223,113262180917326),(1225,9150512885652569923662),(1227,531455546046693398),(1231,436883250863095830),(1233,102264246067216),(1235,563008783400951837),(1237,128654538793103),(1243,1040453573807628423),(1249,7158129430352400441490),(1252,16174817326),(1255,136903694680181),(1256,102261024096278),(1257,7084207325725359611937),(1265,9150422813660022513722),(1267,1818747),(1269,1117024664487215270),(1273,1179664),(1274,15772401851),(1282,9224457533572756660429),(1283,1121521666105114818),(1287,128658296504431),(1292,9664471073),(1297,127558852821199),(1299,4612230989720588820512),(1303,1121528813870244045),(1304,8670969628123868012742),(1310,127007485812883),(1316,1080990362393010288),(1318,136355549880537),(1321,116009685147786),(1323,1117006520397512823),(1327,579423041480217957366827696266),(1328,1026934524561440903),(1333,117269494144196338226946082),(1336,1523770),(1337,122105197422654854925770786),(1339,927841586246377526),(1342,1085463728873414798),(1346,8486322025257252274310),(1347,896312544523829383),(1349,1085463728604979342),(1350,70730351734181270345859210),(1352,114363102011527),(1363,7158124910807975280774),(1365,7711671320714378879023),(1368,127008761307302),(1373,127558852665510),(1376,1053968769125048378),(1378,1130528314731618442),(1379,4612194978517702271008),(1392,15302262959),(1397,1572928),(1400,4612167956919938048026),(1401,127008760971335),(1407,100617260753031),(1408,4612235510914348630042),(1410,12483264539),(1414,128658296397914),(1415,14351864157160289263626),(1418,8855473063568490938479),(1424,131957033476281),(1426,111612913737874),(1436,1121502422637977753),(1437,8855364996965891448886),(1439,927841582420713487),(1441,8892384612848361922736),(1442,106115288473654),(1446,4058576456583313965070),(1450,1053944579198673062),(1451,9261323982526869790862),(1459,481920898216353809),(1460,125357346119822),(1461,15302254734),(1462,1884262),(1464,2031736),(1467,16174817455),(1471,101167352135833),(1477,227),(1483,123615100178949695544115210),(1485,1126025263718940826),(1490,1040432681274720431),(1494,1917034),(1498,1687630),(1499,549472143847800858),(1500,128658296397871),(1503,481917598943272974),(1509,481935743771074619),(1515,96),(1517,5387070839943004946446),(1524,436899195593809937),(1525,14351864159359312551942),(1526,495439394686681102),(1528,16645005529),(1530,873792346222944394),(1540,4464648029931456340016),(1542,78621188775968),(1543,122408351372412926619615298),(1546,111606604980283),(1548,999913480378695695),(1552,14942159963120948363279),(1555,562985691509096480),(1559,4612230989720387510304),(1562,4612194960923368480800),(1567,4612231017210728636476),(1570,409871000759820320),(1575,136347495702621),(1576,13825851503),(1588,932341341542989959),(1592,126457662529583),(1597,1826894),(1601,131955220668463),(1603,79171347521552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7540fbc0350719 0xebc16f8aa700b6 0x4d433b80af0796 0xc7c3b24135813a) (w 0x1540aa8682840f 0x304400813500ce 0xf2c1d78049015e 0x14741744135813a)) (q (w 0x19dc1d18553044b 0xdbc55387db0722 0x10b40c483570076 0xebc16f8403088a) (w 0xd7c01a80af0796 0x3043418637027a 0xf2c1d78049015e 0x1bda09ec13501ae))) (q (q (w 0x1ffa112c6fb044a 0xedc3c380b70ed6 0xe3c0fd86770746 0xdbc0ea87db0722) (w 0x62416f83570076 0x8c41e583af085a 0x4f402c813500fe 0x4f402d8035013a)) (q (w 0x238437b413d813a 0x14cc28e81a50eae 0xec0ea81fb0f5a 0x62416f80c106ae) (w 0x6961d183cb085a 0x1da43b2846f09dd 0x201c2a180b70eda 0x1e7a05bc1770fea)))) (q (q (q (w 0x10b40d280b7022a 0x10f41db83cb075e 0xe441c788910746 0x12416f836f0fb6) (w 0x1fc09e80d7085a 0x16402d8339026a 0x45a02cc035013a 0x164114405b9832)) (q (w 0xb7c1e583af027a 0xd40a64059815e 0x1661ea8058813b 0x2de407829d0dcd) (w 0x4563ad84b30ead 0x1ab209ac7b50e31 0x20fa09ec40d0f66 0x1a2c3a986ef00d6))) (q (q (w 0x2c1420684150e42 0x4a435883ad190e 0x7c45ab406b893a 0x194108414d8b0e) (w 0xbc086814d02ba 0xa400287b70182 0xaf2017c0af01ba 0x19dc4fa87b70182)) (q (w 0x16d41b8888b005e 0xd5c01d80dd0052 0xee417880af00b2 0xf5432786bb076a) (w 0x472017c42d0796 0xef433f406582a6 0xaf433b866f0d1e 0x10b41ab803b01ca))))) (q (q (q (q (w 0x4361ac837081cb 0xec072868d0672 0x192072c42d06ae 0xce41b880510096) (w 0x39440082a50fde 0x2bc060802f01aa 0x193c35d83b50772 0xbe21683cb07aa)) (q (w 0x19fc2b0818d0945 0x1a34415840d11c2 0x3545fa816d0d1e 0x2bc1cd82df0182) (w 0x190c1aa86ee8097 0x1054390868b0ea6 0x12743588b05027a 0x3041ab803b0252))) (q (q (w 0x27d406089d10032 0x3740178a9106e6 0x10b405780590096 0xcb4304867e8097) (w 0x1460b684a313ea 0x1442b085bb0cfd 0x1a3c346882b081a 0xe6c16f80d517ea)) (q (w 0x1bc2028c0af085a 0x804377870112be 0x19dc09f817b0456 0x2b1424c8c691562) (w 0x83c1ab803b0ac2 0xdc42c3832d0a3e 0x2bc02880dd0052 0x294c02580590cf6)))) (q (q (q (w 0xf2c1ea86bb05e2 0x3041cd864f085a 0xf54216802f0b9a 0x1da43528380805f) (w 0xea43b2404b8c5a 0x240c1dd40518c52 0x184c22b8a53005a 0x10b416f83d50796)) (q (w 0x1962648a84805b 0xb34007c035001d 0x39621683cb07aa 0x47604384c903a9) (w 0xec08e87c30ced 0x10b41ea826f06ae 0x10f40728ab10e06 0x230a08ec059005e))) (q (q (w 0x179c222867f0872 0x4fe216894e827b 0xcf409f813d1069 0x2bc137839b023a) (w 0xf2c1ea86bb05e2 0x3945588703085a 0x47602c802f087a 0x3041ab803b0219)) (q (w 0xf5435d82f1067a 0x436017842d0796 0x22441508125059d 0x3541b587b70266) (w 0x1cb2092c1310052 0x10e44e984e31672 0x179c34784450bc2 0xcf4086812501ba)))))) (q (q (q (q (q (w 0xbc4057826f0736 0xf5435d83b50772 0x2ac4381842d0796 0x164017843d01ca) (w 0x2ee42a7410d823a 0x47408682770cee 0x10f40728ab10e06 0x396017826f00b2)) (q (w 0xec02d410d8b26 0x16e21680c106ae 0x19c15e80650ced 0x141ab803b022e) (w 0xc4403589d080cb 0xd5c01d80870776 0xdcc3ed806508ae 0xd421683a305be))) (q (q (w 0x43402d87db090a 0xbc06083570076 0xb7c1ea80e50746 0x18aa02dc03500b2) (w 0x2efc37840658a6e 0x50c03681e30ece 0x2daa035c04b00ca 0x19da086c035010e)) (q (w 0xec3ed810d00d6 0xbc13780c106ae 0xf5407283a30292 0x1ae01a805b05be) (w 0x144025857f00c9 0xd5c01d810d0cee 0x13c01c82f68097 0xe603f809d066e)))) (q (q (q (w 0x30403582ed0096 0xbc13783cb085a 0xf5407283a30292 0x2bc00280dd05be) (w 0x16402d867b0262 0x414195404b806a 0xd440082a50542 0xd43ed803880a3)) (q (w 0x196180837c8073 0x96c2a084eb0b0d 0x144025851b0b46 0x4c433d80391002) (w 0xb7c00280dd00b6 0xf2c2168059015e 0xe607283a307aa 0x12e3f780d50f6d))) (q (q (w 0xd5c01d8519022d 0x2bc060804b0077 0xe401783d5085a 0x10b4060803a8097) (w 0xee01c802f07aa 0x12c3ed83d50799 0xd407283a305be 0x19fc2af828480a3)) (q (w 0xad408d819901de 0x42c2f384450bc2 0x14403380291356 0xbc05780c10cee) (w 0x3941d18039005a 0xa602c803b0cf6 0x12c0148085080d 0xf54216802f0072))))) (q (q (q (q (w 0xf3c1f887d88053 0x140a016c035085a 0xa9a017c55d017e 0x205a01cc9f30fde) (w 0x19dc26182cf0542 0x146c3448153026e 0x12441a825b0bc6 0x12e01a8ae08077)) (q (w 0x12c00780d50075 0x2401c8bb48077 0x3c060803b03ea 0x2db201cc035026e) (w 0x2e2c0368ab1117a 0x19ec33b89f3071a 0x1240eb81f103ea 0x2ac42d7403b806a))) (q (q (w 0x177c5a2838d1716 0x19dc01a823f0182 0x4dc01c803b0096 0xee20685648073) (w 0xfd2028c03505ed 0xd43f84059806a 0x1ae01a896680b7 0x4a04ec0350fb1)) (q (w 0xd40044013806a 0x2be01a847e8013 0x1ea2072c035140d 0xd4360410b806a) (w 0x46e01a8a60821b 0x1a6a08ec0350fad 0xd41e44125806a 0x4de01a88b88267)))) (q (q (q (w 0x240209ec0351735 0xd4374413f806a 0x53601a88f28293 0x6e20a9c0350891) (w 0xd45b4417b806a 0x69601a87da831b 0x1a120dcc0350a55 0xd410941e3806a)) (q (w 0x7ee01a835083eb 0x13e201ac03509d9 0xbc280421188e6 0x261401481c2805f) (w 0x84e28f805e8387 0x28bc114c0e50385 0x8ce033833e8463 0x78a11cc2910a29))) (q (q (w 0x83c2ae843f140a 0xb544af425d8386 0x10b40e5426585ae 0x70c36281b88397) (w 0x6e6216855d087e 0x9ce04483090139 0x1ce208dc0890235 0x1392132c72104ca)) (q (w 0x9943924277881a 0x139c36542658312 0x3f409542138426 0x30c5cb428580ea) (w 0x158421e429b84ca 0x76c2d5429d8abe 0x2a9c20842a383b2 0x22a152c0670d12))))))) (q (q (q (q (q (q (w 0x234c41782970722 0xe445484297885a 0x14d43638532856b 0x1e6c11c86fa8573) (w 0x8e63ce87150dbe 0xaf63858b010e11 0xb0215fc0c10239 0xfea0ddc5350376)) (q (w 0x2a34469415782ae 0xb3618384208593 0xb3e0e183f70f3d 0x29a095c5350255) (w 0x14d435a82c1032a 0x6561228226814f 0x1e42113c5350d25 0x193c44242d58872))) (q (q (w 0xbb629a851485af 0x1372177c64f12a9 0x265a178c6fb0522 0xbce28f86fb0402) (w 0x4a217ac5630b0d 0x1a41c341298a6a 0x177458785eb050a 0x99429a84090a7a)) (q (w 0x70629a81c085ef 0xb120e3c535038d 0x14d415742c58a6a 0x45e29a8116855f) (w 0x8aa160c5350581 0x14d42e7422b8a6a 0x6a629a81a885ff 0x267a18fc5350c21)))) (q (q (q (w 0x14d40d943218a6a 0xcae29a88b08367 0x169a001c2650005 0x9942d4433784ca) (w 0xcf6132883e8677 0x167219fc2650bc9 0x9942d0434f84ca 0x85e132821686a3)) (q (w 0x5e21aac535144d 0x14d4111417984ca 0xd6613284a88447 0x30821b5c265181d) (w 0x994587438184ca 0xe361328bea870f 0xa9a0dac2650369 0x14d44c542a78a6a))) (q (q (w 0xaa629a82a8871f 0x64a173c53505cd 0x14d40b1419384ca 0xd4e132835282c7) (w 0x11a21cbc5350755 0x9941f643a58a6a 0x10e13280428753 0x166a1d5c5350b15)) (q (w 0x99435043ad84ca 0xba629a82e8875f 0x4ba1dac26508ed 0x14d4013412f8a6a) (w 0xede29a8536804f 0xf921dcc2650a79 0x14d42ea426584ca 0xf2629a87c0877b))))) (q (q (q (q (w 0x8921e5c5351145 0x14d414242258a6a 0xf3629a848c850b 0x176211cc5350471) (w 0x156c02143cf810e 0x19610c80648087 0x7e21eac0490cf5 0x50c15341f9885a)) (q (w 0xa9e21683d68287 0x196a021c1390085 0x1ebc01e43d78976 0x2ee432d43e58386) (w 0xfd61d2863287db 0x1e521fcc76b0cb5 0x1b7438986f9185e 0x218432d43fb8f2e))) (q (q (w 0x101e04f865a8807 0x196a208c0c1022d 0x157428244398986 0x113e10783bc8893) (w 0x17c05f84fb136d 0x12ac11b81aa817f 0x17c1c4882f0712 0x4aa0d5c3350aba)) (q (w 0x12d43ce423780ce 0x114e507865a88a3 0x1156329894b0c85 0x196a0fec1fd1295) (w 0x83c21c4465919a 0x2e401b85d88873 0xde0a880e901da 0x2e612280c705e5)))) (q (q (q (w 0xbca074c43d059d 0x1040cf40ed857e 0x15ec44986fa82a3 0x1a401b862c848b) (w 0x3041c383f7007e 0x169434e812b0252 0x1de411f8243047a 0x19342bd82190d3a)) (q (w 0x195c146828b0172 0xde37d82450576 0x176205cc8e30e25 0x5a2121c689096a) (w 0x152432d416982ea 0xaee0c4865a82eb 0x53a179c4290e45 0x12fc227414f80ce))) (q (q (w 0x14a414084cc88d3 0x2bfc00a81688503 0x145c32d4107820e 0x3fc071870688df) (w 0x12d43ad44758522 0x11443a744778e7a 0x1af425f827888f7 0x11442b742798ade)) (q (w 0x38a228c477081a 0x8dc431447f8d3e 0x130c3384483827e 0x123610088c6890b) (w 0xee224cc0ff10fd 0x1e0c1428423070e 0x265c254c40d0d4e 0x49408344af848e)))))) (q (q (q (q (q (w 0x278c286863a897f 0xe1c08b44cb8dfe 0xf0424e833d06ba 0x196a1aec3e707c6) (w 0x198432d43878e96 0x113c3a243c18a8a 0x1e407c833a899b 0xed414d81170252)) (q (w 0xed614286790dae 0xdd409d83410939 0xd3e07c834e8683 0x14743c781fb0f45) (w 0x18743ce805f0a2e 0x1e411044d78782 0x212426b42218256 0x5c414f44d798f6))) (q (q (w 0x102c1a982650bae 0x79424e80c5081a 0x45c07082c50582 0xde41c782850852) (w 0x384470829e82e3 0x38615782c50496 0xa6c19d80f90251 0xd4c2eb80e102de)) (q (w 0x1d4206840f0816 0xde424e817100f2 0x5be132812881c3 0x75c0e9818516d9) (w 0x19c03d867701c2 0x5ba070c51d02e2 0x5be0a0840b00ea 0xb4c0b780fd069d)))) (q (q (q (w 0x5be1f483b90b7a 0x5bc03c80c5022d 0x151463d83c10a3a 0x103435384d700be) (w 0xa6c094416f893a 0x5bc1ba8353050a 0x19da0b8cc7b09ae 0xa7e0eb8a7310da)) (q (w 0xa6c19d8079022d 0xd4c0b880fd01f2 0x135c63d816f06ea 0x1a540fd86a281f3) (w 0x135c07080f90d3a 0x147463d80490426 0x19ec02f83c10a2e 0x38602f83c10a3e))) (q (q (w 0x72207cc1e10325 0x38443f416f830a 0x1d4c01d878281c3 0x1984070844d0896) (w 0x9412c816e81c3 0x2b1c0fd864c82df 0x31ec0b786430ca6 0x113c324416f81c2)) (q (w 0xf6c05a836082e3 0x1f8c40e83f707d6 0x5c401280d704b2 0x1514216805f02de) (w 0x1e940a040b581c2 0x3fc373410f821e 0x174432d41418e12 0x5be05a85450cc2))))) (q (q (q (q (w 0x9406b8125106d 0x11bc328416f82de 0x17c3308545016a 0x88205ac16f01c2) (w 0x386094812b05ee 0x238403c83510b59 0x19ea0b7c2850852 0xde407040b5816a)) (q (w 0x7b2070c37506ee 0x17fc145828d0322 0x2d20b8c2ed0556 0x1514330805f056e) (w 0x17f433b405f97ae 0x12c0f78a18816b 0x17c5eb80b1004a 0x2f5c4bb805e804b))) (q (q (w 0xfbc0564025804a 0x2b628f83c880bf 0x2c602485f50cf5 0x130432581b90c91) (w 0xeaa0f6c6770f9a 0xba433b4213896e 0x1bfc0d487008443 0xade01283688353)) (q (w 0x2f5a162c2430cb5 0x942c342d392ee 0x21fc2068bd685ef 0x1fb4169434f8d52) (w 0xa601482c486a3 0x179c01488930891 0x177c01c832f1156 0x3fc16880091716)))) (q (q (q (w 0x16ec538402994e2 0x2dc441e85028073 0xe6c1ec83f717e2 0x27c5c580290072) (w 0x4c43f820d0d52 0xd3c1a88289001e 0x12433d8131004a 0xa6098804d05a6)) (q (w 0x2dc4354854d0425 0x12433d84a510fe 0x2ce401481ef0cee 0x17cc282404d85a6) (w 0x2eb42ef83b68263 0x1034098855d121e 0x2c40928b8b0d52 0x4c5eb887f0a52))) (q (q (w 0x29c4252800f0012 0x7bc33b82d3009a 0xca45d6404d8052 0x2c401c839b0892) (w 0x2f5c43f80ff081a 0x27c53884a51716 0xa84009820d0d52 0x7bc33b804d0512)) (q (w 0x2f5a014c0490052 0x8aa01cc2750272 0xa401c404d82ee 0x47401681c28053) (w 0xa601487d2805b 0x196a01ccc870c45 0x255432d40b180ca 0x4e61f081c28263)))))))) (q (q (q (q (q (q (q (w 0x26a106c02507bd 0x1444017409b801e 0x12cc32d402f8746 0x8fc5bf883a8427) (w 0x9d604286768457 0xa8640884690fd5 0xa400480130135 0x26e0f986768053)) (q (w 0xf7a07cc4b701f1 0x4ce01283dd0266 0x14447830b14bd 0xb16283834c800b) (w 0x11e02280470925 0x89a168c2910375 0x121443542278522 0xa440b142d38cee))) (q (q (w 0x269c32c430b8ed2 0xcbe3de87508653 0x1b6a1a6c3990729 0x5a4251434f94ee) (w 0x1e520b4c01505ba 0x1b721a8c78d0972 0xcdc53943618972 0x5840af81c686ef)) (q (w 0x1b7c25986da82bf 0xb46168876e82c3 0x1e5a1c7cc270edd 0x196a1cac79d0962) (w 0x7640534399880a 0xb6419d85f88757 0xede32788cc85b3 0x95c43943b98cee)))) (q (q (q (w 0x6140bd4257838e 0x196402186d28783 0x10e36b86790d92 0x4b624e835b0259) (w 0x195433381710ce5 0x186c401840f0402 0x198a0b8c20f025a 0x5c437787090866)) (q (w 0x19c1e083cd0086 0x17f433b812b0d2e 0x5c60798333098a 0xb02021c0430da9) (w 0x139c01a823f016e 0xe8420e866c806b 0x17bc4018409081e 0xa141e68003025a))) (q (q (w 0x32c06484250256 0x3cc19988610252 0xa3c17640038086 0x1bbc384875f0cc6) (w 0xccc021864f0006 0xd405a400382e2 0xe19980f30006 0x10a40338a8b0b19)) (q (w 0x1bfc38b8357030a 0x145c038875f00a6 0x10e03383c0806b 0x202c20684a90dc9) (w 0x14e0958129025a 0xd610780350cb5 0x39c30b81f316a9 0x181c0c2864f0df2))))) (q (q (q (q (w 0x2de239832f01fe 0x185c09580671515 0x1bc41c98185063e 0x2144206852682e3) (w 0x213c37189750522 0x18ac01c8bca8667 0x4ac033806f1516 0x5c419981850c9e)) (q (w 0xe62398035016e 0x52c30b806300b1 0x193c37c833101ce 0x10ec011828901ae) (w 0x1bac37f840d0a4e 0x50407f8607160a 0x15cc1ab80ef065e 0x19dc03d812b004a))) (q (q (w 0xd400184730072 0x2d32001c029080e 0xa7a01ac1990756 0xd5411f86d306d6) (w 0x165417684e50846 0x27c3b087f90522 0x221c37787090ebe 0xc34587530ea2)) (q (w 0xe623786fe8007 0x1c6437186750f45 0x2de1d7861680c7 0x73a073c0c108c1) (w 0x6140f98973097e 0xf04084870e8297 0xd5c30b81430182 0x1bc437c814b030a)))) (q (q (q (w 0x1db440580e28213 0x3fc24141438aea 0x130c33b81090297 0x3f41ae41098976) (w 0x142420680e30a62 0x1bfc364822d0e02 0x15d437886f30cfa 0x80425740fd8af2)) (q (w 0x15d4071840d0dca 0x1b520b8c0ff0af2 0x3fc0b8876f0cea 0x5c423f870a82e3) (w 0x42407e80ff0286 0x3f601480030aea 0x39e14880e711c1 0x37a031c0ff00c5))) (q (q (w 0x139c32787bf01ce 0x193c1fd41098cee 0x130c25d83570212 0x21fc01480fd0006) (w 0x3f603382be8007 0x19da084c8e10852 0x1c1c1e88483004e 0x163c0e140278006)) (q (w 0x196c28b876d0f46 0x1d3a013c027041e 0x1bb43a686d1185e 0x4240d441438e0e) (w 0x9e00180270286 0xc8402c80c70ca1 0x1b420b8c76d0e6e 0xb4c14880e71126)))))) (q (q (q (q (q (w 0x1c1c37683d10e9e 0xf8430e86f08353 0xafe38081c3053f 0xcce00180270352) (w 0xd5e08980e70ced 0x1aa21aec39107e9 0xd7423e436b81ce 0x3fc1b586770226)) (q (w 0xccc2738025060e 0xd7600180270352 0xfc402c81371461 0x9439d865306d7) (w 0x1c141b5863c8757 0x19ec24683ab0cea 0x942bc81c3060e 0x17fc278871a86d7))) (q (q (w 0x2ac4511817708da 0xf8433d843d0402 0x3fc03181c306d6 0x15e40d4835d0666) (w 0x2ac2013c003004e 0xe442a5406382ce 0x1d3a0d4c0250626 0x50c383831386ae)) (q (w 0x70a001c0030dda 0x1574502873303c6 0x13244314143887e 0x24c33f81e3810e) (w 0xd9433f4333804a 0x2dc0128391056a 0x7e419986770f9a 0x1b9c33e86f3060e)))) (q (q (q (w 0x9c00181430df2 0x106c0f1816c816f 0x11f2049c0250126 0x107a0f1c025060e) (w 0xf406083211556 0x78c1c881370746 0x2fa438542b581fe 0x78c15a83910c32)) (q (w 0xc1c0fc80930cee 0x2dc01380030286 0xb6c20d81a8816f 0x2de00180b705c2) (w 0xe3a0a1c29f0e01 0x10c401e80c10642 0xe2409b80590746 0x4de07f81c303c6))) (q (q (w 0xaf41cd84350641 0x4dc38d80ff0e16 0x27c01381c30286 0x2ea013c0b70006) (w 0xc01386eb181a 0x7e40494003804a 0xc43f4027860e 0x52c05a40038052)) (q (w 0x320c1a3409381fe 0x2de0a58220816b 0x19da09bc44105d1 0x1d3a0a1c5fd0906) (w 0x52e3a4856f00c2 0x1bb4110c3fd0df5 0x19d43a7429f80e2 0x12d41cb42b58da2))))) (q (q (q (q (w 0x1bfc28b8220857b 0x88610780030dda 0x88611080930625 0x3fc36f86750f39) (w 0xc1078221053e 0x83c110807107fa 0x88414f80ff056a 0x1d7a110c20f0006)) (q (w 0xc110847708de 0x34c0674221841e 0x4e4173823f0ae2 0xe425b85f70cee) (w 0x145c37d86eb0de2 0x88410780030dfe 0x9411b88828073 0x34e09c82e6819f))) (q (q (w 0xa7e01c81090441 0x58a15ac3570f39 0x1d6c080c7230202 0xe60018039053e) (w 0x1bec11e8c0d01d9 0xe411080030dbe 0x8b417386f081db 0x83c0e183e10212)) (q (w 0x3b401c80710442 0x1b4c12380d281db 0x3b43af875b0ea2 0x1c4110820f0006) (w 0x1fc2ec40398072 0xe6014803881a7 0x3b610783fd0e0d 0x88637381090e11)))) (q (q (q (w 0x1adc38a802901da 0x8e201cc0030072 0xc3a4857b0286 0x27ac27b858681db) (w 0x940c28143906e 0x8e406b80568473 0x1bc41bc80b50cee 0x15e2b986ed0dfe)) (q (w 0x311409d80430ced 0x193c3ca40438662 0x1d343b683790086 0x238402b42398af2) (w 0x19dc0738796847b 0x15e41bc80b50086 0x5aa021c64f0ae6 0x27ac10480bf00fa))) (q (q (w 0x19dc0c288370782 0x193c021827b188a 0x15e411e80c1108e 0x10e01280570472) (w 0x28c10183370ba5 0x78403985fb1812 0x193c3a383c10cee 0x10a447080670036)) (q (w 0x15c11c80430d0e 0x23841c940438432 0x17c41d0841c80af 0x4ec20480750676) (w 0x3243ca83310c12 0x1b8c02b864f0196 0xde42b985790d46 0x15e1c9883310a2))))))) (q (q (q (q (q (q (w 0x3041f0898907b9 0xcc4424802511c2 0x15c28d864f0dba 0x10c42888330726) (w 0x15e1af83c08087 0x61402b80c10285 0x1cbc3d280b50cee 0x15cc021875f0ea2)) (q (w 0x193c4304043804a 0x10c01c83fd00af 0x1ce001803901da 0x1cc4c782ef0cb5) (w 0xc01c80ed0086 0x58c148874e8087 0x4ca039c71f0dda 0x10a419080670182))) (q (q (w 0x1bec2bd8769060e 0x185c041867e80fb 0xdcc1c2836f046a 0x10fc0138677068e) (w 0x70c18381f90842 0x15e40c486ff0de2 0xe432740a3804a 0x2fe16681c2816b)) (q (w 0x1db409a80fd0c09 0xe4021807d0146 0x48c33240c98006 0xa241478b25009e) (w 0x19c35a88d30592 0x107c0d28429077e 0xb840f081c50216 0x78c210867706e6)))) (q (q (q (w 0x70c18381f9004e 0x1f405180b50192 0x9402180390006 0x1884041868c809f) (w 0xdcc1c2823506de 0x1d440128677068e 0x7e4210843f004e 0x1d7c3ad81c3060e)) (q (w 0xe40018579009e 0x1bea013c0430312 0x17dc32d404f856a 0x193c05b818900fb) (w 0x62401c8003009e 0x1f3c32d404f804e 0x9c0c480390c9e 0x372013c003009e))) (q (q (w 0x47401682c9001a 0x160128085000a 0x1b8a016ca57019d 0xdcc1c581c502e2) (w 0xb4002867703c6 0x70c52b811110a2 0x108421f872f01fe 0xc1c98a570386)) (q (w 0x9e01380430072 0x2184013800300f9 0x424021402d816a 0x2241e7402d805a) (w 0x20e21f80be809f 0x20c43087cf072d 0xc0218027005a 0xe0148aeb0072))))) (q (q (q (q (w 0x9e1ba84150939 0x16ac016c3530759 0x196a01cc0270496 0x1140e340438b72) (w 0x1ec07c40458302 0x22640286d08107 0xeb2051c41b0ced 0x9c211833f07c6)) (q (w 0x2de10783f8816b 0x1e52064cac10cb5 0x32e3b5835104be 0xd9a067c00307f1) (w 0xd8436d40ed804a 0x3f63b582b881f3 0x42e0128095012d 0x3fc1c687530b49))) (q (q (w 0x33e10780ce8247 0x4ce3b587990cb5 0x1642029c0ff00a5 0x81435e8291107a) (w 0xc067888d04f2 0x19c14880f0826b 0x16e43af80ff0852 0x130433b86ff0f46)) (q (w 0x1272078c0030f1a 0xf9c1f184c5036a 0x42c116840d0a62 0x19dc28486f30ed6) (w 0x1c0437786f70982 0x3c424385b90006 0x6440a84143819e 0x80421485ff04e2)))) (q (q (q (w 0xaac449828d0516 0x130433b810b0dca 0x1d843c78b050f06 0x3c424385b90006) (w 0x25a0a8c143019e 0x17b206dc02501b6 0xc0a880db062e 0x4d406780f10b72)) (q (w 0x7f411540cf8286 0x1d443b682530c8a 0x16e406786f10ede 0x33c378876f184e) (w 0x36e2dc80fc819f 0x1dac3c782130f39 0x245c09940f18b72 0x4ce08a865a81fb))) (q (q (w 0xc07e876b062e 0x16e400180db01e2 0x12cc0d940db819e 0x1db43b287690ede) (w 0xc3b580cf01b6 0x1dac06440cf8b72 0x1dac22940c98b72 0x36e00180cf0b72)) (q (w 0xc06780cb0191 0x2ee407686768197 0x3c632d80ed8156 0x196c07ccc2f01f1) (w 0x1dac06d80cb01e2 0xc06780c90b72 0x1bc413587648193 0xc06780c90ece)))))) (q (q (q (q (q (w 0x10602085b28193 0x1dac06486910cb5 0x32438d40cb8006 0x36e0648140819f) (w 0x1acc1a1831906b1 0xa541ce803b093a 0x1b2c100842f0132 0x1a44373840d0216)) (q (w 0x19dc25984b90a12 0x36c38487110982 0x3240658719019e 0xee064870b0006) (w 0x32600187e50cb5 0x32e01281830475 0x2184067c03b0c9d 0x3c62b6886081b7))) (q (q (w 0x940d2885500a1 0x32606d80c881fb 0x36e012856d04a9 0x36c085c7fb0cb5) (w 0x36e064803b0006 0xc06d82a90f1d 0x19da02bc03b00ae 0x25c065801906ee)) (q (w 0x94c32180d7065e 0x1fe4160823f049a 0x3dc3af868b0ea6 0x9414880ff01f6) (w 0xc06482910376 0x27c0858057013e 0xec2b640198006 0x9400c80031582)))) (q (q (q (w 0x643278a0e80af 0x1aba01dc0030076 0x234402840978982 0x3e202cc4e100b2) (w 0x33c1a8820701da 0x15c01d80190006 0x1c1c09684288033 0x33c3ea865a8077)) (q (w 0xc00c875d0ace 0x15e0fd80198052 0x64a064c51f072d 0x1de407040cb82be) (w 0x1e942bd87490d3a 0x1b5428f82bc819f 0x1c5a06dc73f0ed2 0x1e7437d80e181ce))) (q (q (w 0x1cc3a440e786f2 0x39e3d280e700e7 0x1bc4393830b0edd 0x3e6223870081db) (w 0x3843ce410b8dde 0x24c08040e18eb6 0x39c039810b01c2 0x8044a5407381da)) (q (w 0x33c1bc86ed0e9e 0x1b92049cb3b0f4a 0x32436940cf8192 0x36c04980cf088e) (w 0x24e02b809f00e6 0x1ca064c4d30dd9 0xd6c490407380ae 0x3fc1bc879d0c0a))))) (q (q (q (q (w 0x33e3d280c90296 0x1034455864f0db9 0x36e37286df0522 0x194c1fb834907b9) (w 0x30432780c70f2e 0x1d3c012844711c2 0x33c07c80db088e 0xc6c03c802081b7)) (q (w 0x8741d48123062a 0xa4461384dd0482 0x105420981290f8e 0xabc0f481e5093a) (w 0x6404f8523057a 0xa443ad87530d16 0x87c16040218dde 0x8432787590446))) (q (q (w 0x1bbc148875b0da6 0x33c06d873d0ec2 0x1cc00c80570126 0x1d9c22182228043) (w 0x1da436a88e10c9e 0x8437887510ede 0x8602b809300e6 0x12a02bc18d0ced)) (q (w 0x1c5c025c9f303e6 0x29c45da80ff063e 0x33e227875680e7 0x187a06dc0730042) (w 0x47c07940d981b2 0x57405e812b01de 0x1614025808f00de 0x12e01280190b0e)))) (q (q (q (w 0x12c33b807b0069 0x27c011848101b2 0xa4439e87530432 0x193c3ac86ef0ec2) (w 0x1cc00c802101b6 0xd606480f88047 0xf741d48311061d 0x1024060801b04ca)) (q (w 0x10a4141828507c2 0xde4358849d11c2 0x2543ce87830d4e 0x9407f809f0a46) (w 0x196c2db8a488037 0x311433b801b081a 0x842668035013e 0x8406780230032))) (q (q (w 0x5ba025c64f0037 0x2384424812f04ca 0x4ec205807500f2 0x1e0c35383790c12) (w 0x1722039c1bd0f3a 0x86404f8073081a 0x15bc24f4073806a 0x1cc3a387490e9e)) (q (w 0x12e011804b006a 0x6b4053848b08b9 0x170c23882fb02fe 0x20c1c68337067a) (w 0x3ec15781e503d2 0xbf4087407381ee 0xc4187407980f2 0x190c1d482590622))))))))) (q (q (q (q (q (q (q (q (w 0x21241f0826507ba 0x4a4060812b00ea 0x1054209807900e6 0x148c3b08291093a) (w 0x1cf43ad86ef0432 0x1d5c34587530f4a 0x643278759013e 0x8c00d804b004a)) (q (w 0x27c168401b8042 0x6e00d832f0de2 0x8404f87030cb5 0xdf432d40238036) (w 0x15b2025c09f0063 0x1bba011c0250046 0x2bc43544035806a 0x12c07f860d0a26))) (q (q (w 0x196a025c09f0cb6 0x8c04f804b09be 0x196a011c01b0042 0x8400d802307fe) (w 0xfcc317401b813e 0x211c3e283688043 0x56012800b002a 0x8e358861d0f49)) (q (w 0x21fa025c8e110fd 0x27c1ec839b083a 0x155a039c0250182 0x1d61f083f70f62) (w 0x1cf439f84a10e9d 0x1d41ec80730736 0x30432780c7175a 0x940248a710096)))) (q (q (q (w 0x74400781ae8097 0x19c03d867703de 0xcc44bd813b0c62 0x4441bc864f0f2a) (w 0x11cc28d88330e5e 0x940258049050e 0x12c078865a8097 0x55c029404b804a)) (q (w 0x17f431c85890cee 0x181c36483b50852 0x207c36a86d30da2 0x2b4024804b00a7) (w 0x12c02480528097 0xfdc16288388097 0x304063864104b6 0x1bb4100851f013e))) (q (q (w 0x5b40314053804a 0xdbc3fb832e80c7 0x940e1830707c2 0x45c3ef86b080e7) (w 0x18ea03ac307004a 0xfdc03385570852 0x30406381c3023a 0x70c1f783ba80f3)) (q (w 0x20e01280bb08ae 0x19da047c0ad07a9 0x1a3408d802b0f26 0xe9c19680550852) (w 0xf45d6882f00ce 0x3043278373023a 0xf8404780750d62 0x43202ac04b0386))))) (q (q (q (q (w 0x9bc247825d0e3a 0xc1c0e180490a8e 0x3040a3811c80eb 0x4a40338072812b) (w 0x1d402a8095022e 0x180202ac04b011e 0x1bbc02581c307c2 0x15602a86f100aa)) (q (w 0xf52039c079022d 0x12c02a804900f2 0x8a40758067022e 0xc1c02a8049002a) (w 0x1da2025c0250096 0x1bb202ac73f096a 0x13a401e40758ffa 0x18a03cc5790aea))) (q (q (w 0xc92031c0d101aa 0x70c469882f010a 0x29340268aba811f 0x10dc10080790182) (w 0x1240e1879f0cf6 0x1c02026c04b0af2 0x1bbc09c86fb0a5e 0x136025804d0dfe)) (q (w 0x12c44418013009d 0x10fc39a8bad000a 0x1240e18307017e 0x136012804d0096) (w 0xa9c03cc7f71685 0x1240e183e1087a 0x54c24a8634812b 0xecc006818b0116)))) (q (q (q (w 0x47401e83e5039a 0x9418381c30092 0x190c2cf8760801b 0x9241d5403d8ebe) (w 0x18244cb8c4f081a 0xa5c031832d007a 0x6a400680c1001e 0x80404a83070af2)) (q (w 0x12c02481c30cf6 0xf60268b77009a 0x1424265800f00c5 0x1f345d6800d0e02) (w 0x12433d804d0af2 0xf437f86eb0096 0x2eb2006c04d16ee 0xf602487cd0372))) (q (q (w 0xf40f8856d00f1 0x13400681c307c2 0x12a006c0250096 0x1d3a01ec00d18a2) (w 0x11440718749098e 0x11dc07f857504c2 0x1a22026c04b001a 0xf644a380d1001e)) (q (w 0x38c4c980990736 0x3fc02683e108a2 0x12c00684770aea 0x340258075004a) (w 0x255201ec03d16ee 0x2ddc177404d8ada 0x3401e83b70cee 0xb6c035400d8096)))))) (q (q (q (q (q (w 0x2f5a01ec2e105ca 0x9417a400d801a 0x12c4074846a80c7 0x1f3c5d685f70fa2) (w 0x1602035c0490096 0x28c403383730d62 0x8a4370808307c2 0x1ac0e18307002a)) (q (w 0x1ae012800d0092 0x1ae03582bf0ddd 0x114407180530641 0x124044857500aa) (w 0x12c035847701fe 0x12c0358075001a 0x1ae213823080a7 0x190203cc00d00a6))) (q (q (w 0x1b4417180c70aa2 0x1e44e480490986 0x34025805308f2 0x1e602582d700a7) (w 0x21c25880130bb1 0xfbc0a68bad04e6 0x12c03c856d0386 0x1340128053001a)) (q (w 0x13601280530096 0xc7203cc00d00d6 0x13403c83b903e2 0xa4025800d00a6) (w 0x12e3818490801b 0x343fa80b107a9 0x2a1c542404d8fc2 0x2c2029c02506e2)))) (q (q (q (w 0x12402540798fea 0x94026856d001a 0x3407f81150113 0x46c0098b148117) (w 0x222409487a70182 0x13404580250f4e 0x2c2044c00d0112 0x22e00680890f5a)) (q (w 0x3f204ac16505b1 0x1eb402540998f72 0x10a2053c049001a 0x262056c6d3167e) (w 0xe94095861500ce 0x196c3fd805f015a 0x19dc303855d0d9e 0x22400687ad014e))) (q (q (w 0x94024808b009a 0x49c44a81c680bf 0x22c01986be8117 0xce2ad826704d2) (w 0x268a045c5fd0e79 0x4ac033806d0132 0x211c2ab84e10116 0xcc2ad85550182)) (q (w 0x22433b87ad00be 0x94024800d009a 0x19dc02480330252 0x17c00680890f5a) (w 0xa4024805f103e 0x21e2026cb770067 0x63c42988dd0a76 0x226c5db84d90512))))) (q (q (q (q (w 0x7440e98587032e 0x7c4024812b00ce 0x181a02fc025001a 0x21426740898092) (w 0x160a042c0250722 0x22e33b800d00ca 0x22204cc00d0161 0x2fa430a40898116)) (q (w 0x1b341b640a78cee 0x940338b3f0722 0x1b4c37280a70852 0x13433b808b0112) (w 0x1360198049175a 0x17e019849900bd 0x15f2044c4c10f91 0x3402f86770152))) (q (q (w 0x6ac02c81ec8117 0x304063809918e2 0x13fc33b800d0092 0x116a02cc0250aba) (w 0xf4444a86210c4a 0x1dc03680950f92 0x121c0068049022e 0x3ec07b80890856)) (q (w 0x34032867701fe 0x13402f808b00b2 0x17c02c81290066 0xce019804d0116) (w 0x19dc36d84c10095 0x3402f80330ada 0x2f5c012804d0092 0xce01289e70052)))) (q (q (q (w 0x124006837d0571 0x34018404b8066 0x12a018c0330092 0xc4260867716ee) (w 0x279c019800d0dee 0x440b4400d804a 0x10a005c2e10016 0x1b8404140318a3e)) (q (w 0x10e04f80b08067 0xf72025c8610161 0x941b6404d804a 0x17e01283d880b3) (w 0x16a036c0251029 0x9404e405b804a 0x22601287ba80ef 0x1ee2045c02513e9))) (q (q (w 0x944444095804a 0x27601280b28133 0x2ea053c02506f5 0x9402e40ad804a) (w 0x1760d38676804b 0x19da058c1870ced 0x7c433b40b3839e 0x2f60ea86768177)) (q (w 0x19da05fc1a30ced 0x6dc4424087810e 0x2260448676818f 0x19da064caa70ced) (w 0x29f433b40cf9386 0x356431867681a3 0x19da06cc1cb0ced 0x41c33b40998132))))))) (q (q (q (q (q (q (w 0x3860db821481b7 0x7d2073cba50ced 0x6dc18240e9836e 0x3b60bd867681d7) (w 0x19da078c1b705a5 0x6dc0d440f38502 0x216042867681ef 0x19da027c04f0ced)) (q (w 0x23c33b4005800a 0x14e0298676811f 0x58436d820b0d91 0x66006801881f3) (w 0x10a07dc00d0731 0x27c2be40fd8d8e 0x1014613878e8203 0x20643ce4107801a))) (q (q (w 0x1e2c07e81070966 0x41e021800d080a 0x194099840d0699 0x126c00684050522) (w 0x1e2c2028107006e 0x3f404f800d0086 0x44c3ad40378052 0x193a07ecc3500cb)) (q (w 0xc2402d4037806e 0x21c02e805280b7 0x36426d40538672 0x1762558389066a) (w 0x115206cc3d30e15 0x30343464107832a 0x16e036805b0192 0x27c083800d01b1)))) (q (q (q (w 0x84028805b0402 0xdc02e8a71002a 0xde10c80530032 0x130438886af0f1d) (w 0x10c0068a71006e 0x26c04240378c9e 0x1bbc26082fe80a7 0x16e37886f70e02)) (q (w 0x1c4201bc029006d 0x6a036c4c1012e 0x21600686e7040a 0x50438d840d0075) (w 0xee006870b0e12 0x15f4464894b0d79 0x27c04282010076 0xdc00682a1006e))) (q (q (w 0x3400180378c9e 0x1cc03380328007 0xdc10c800d0126 0x70c02a403b8006) (w 0xc01b803b07ee 0x3438585970c8a 0x1ce28f86f10402 0x464006801b0dcd)) (q (w 0xb740474085801a 0x23e01b80030452 0x40401ac0350de1 0x11d41a682448127) (w 0x15423d884108a2 0x27c006809308ee 0x25e0478093806a 0x23c08080750109))))) (q (q (q (q (w 0x1540a28840810b 0x340478097010a 0x1cc1f087f680ab 0xcd401b81c3105e) (w 0x34044880100aa 0xa4049405580aa 0x12dc01d405580aa 0xee00686e70df6)) (q (w 0x12dc38a80650f39 0xa4006803b0062 0x7ec01b403180aa 0x6fa001c0310006) (w 0xba43ce4031881a 0xc327403781fa 0xee16a87888007 0x1561f082f90099))) (q (q (w 0x19638a84b10e25 0x1be2039c00300f9 0x1ce03980030fe6 0xfbc03b82330c75) (w 0xd40e1830707ee 0xdf41c9800d0dce 0xd6014821900e6 0x1ce00689550035)) (q (w 0x12a03bc3f70385 0x196006800300ca 0x2bc203ec07701b1 0x1f438387090282) (w 0x1c4c00c803500ca 0x34385871b0006 0x218403c40658052 0xe5432d40798006)))) (q (q (q (w 0x100a03ec00310c2 0x89c32540858006 0x214258895500ee 0x64032807900fa) (w 0x62044c003006a 0x2144aa807900ee 0xbc432640858006 0x1f40328085011f)) (q (w 0x3054310407d8112 0xdcc1c28159105e 0x70c00283e10d62 0xc006801b060e) (w 0x8642bc807900ca 0x23a002c03500fa 0x1e7400d808580ee 0x1e403e8579000a))) (q (q (w 0x160328019001a 0x3403b83c70c89 0x6c3b78019006a 0x1dbc11184b10602) (w 0x3400287690ece 0x160328003006a 0xc00280c70095 0xc24b84fc8097)) (q (w 0x1f4002806503c2 0x19401a81e10ff2 0x21400c4005800a 0x14039879d00ca) (w 0xa400180650096 0xd6006815a800b 0x79c0cf80690c09 0x7fc5db87f90362)))))) (q (q (q (q (q (w 0x18ac586894b01fe 0x283c14888610eea 0x14c00687d51582 0x10c5dc82190156) (w 0x1222025c0050006 0x12e458687c9081a 0x283c14888610096 0xc02187d51582)) (q (w 0xc0218207001a 0x12c50c82068097 0x10c5dc80ab00a6 0x10e00280030432) (w 0x1400682110dcd 0x6a025c00310c2 0x14025800d00d6 0x12e01480190086))) (q (q (w 0x10c002806b0031 0x1efc018896080a7 0x14c06f895d0802 0x10c0028003001a) (w 0xe01480190096 0x1b94369840d00c1 0x1b2c36486df0daa 0x19ea002c003001a)) (q (w 0xc07c40318006 0x147400984448087 0x75c09f830c8097 0x45421480670ff2) (w 0x101c36384050b32 0x264003800d0096 0x101a021c0430032 0x15aa025c0430fea)))) (q (q (q (w 0x129c04f8757081a 0x1c4437b878f0522 0x292428e8765001a 0x10e021804b10b6) (w 0x3c064404b8c9e 0x12c00380ad0a72 0x14e00280190086 0x20ac347826d002d)) (q (w 0x21c13a804f0d1a 0x14c0258539002f 0x640218005000e 0x12e09f80d48087) (w 0x1c0258013002d 0x5e00c80430062 0x10e11482eb0105 0x19fa00bc029002d))) (q (q (w 0x15a025c68d0852 0x29c028404f8dd6 0x19fc010c02101ca 0x1c375804f010e) (w 0xc400b801900ba 0x1460568056809f 0x19c003802117b5 0xbcc0188017010e)) (q (w 0x64028806700ba 0x13e031804f002e 0x14605685390191 0x14403380130095) (w 0x64003864f001e 0x62025c031009e 0xa4025801703f6 0x12e00680b8802f))))) (q (q (q (q (w 0x13e00b809f0449 0x34388851d01f5 0x27c01b4051813e 0x14743554037802e) (w 0x14400b80371492 0x19c0654037809e 0x1b9c37d81e10de6 0x193a027c017001a)) (q (w 0x341104051806e 0xca02bc05100a7 0x5c37d84b7009e 0x1d82019c0510032) (w 0x14400b80fd0212 0x8a2019c03300ae 0x10fc0058121066a 0x6402880330aba))) (q (q (w 0x7740b9400b8052 0x5e41e581c10702 0x1b9c05285ba8067 0x504094800d0e12) (w 0xa541498033001a 0x1c6c253840d0ad6 0x1c2429c8683007e 0x1c44389804b0e16)) (q (w 0x1b9c340870d0e2a 0x64003809f001a 0x2c01b8017018e 0x85c359404b8062) (w 0x103424e838306fe 0x1bc43778701094e 0x148c37986f90df6 0x1e5a027c019013e)))) (q (q (q (w 0x9640be40518ff2 0x194c061812880af 0xb0c019817700ae 0x6643c186a7007e) (w 0x2c1435a828b051a 0x30d400b81e10032 0x64003800d0762 0x1aac29c8017018e)) (q (w 0x13c00b81e100a2 0xc400580370096 0x15ec256879c8067 0x13c01988a10f22) (w 0xdc00580170096 0xde03380428067 0x95a01fc0530065 0x2ac4041817700ce))) (q (q (w 0x31c00c843d0606 0x2c019803f002e 0x10c03f867e8017 0x1bc438082b103f2) (w 0x6401880070dd6 0x10a025c00b0066 0x30d4582404f846e 0x341d88011009e)) (q (w 0x12c00b8019000e 0x7e40188033007e 0x2e00580330062 0x1cc400c857b009d) (w 0x2e01480330016 0x5c37b851d00b5 0x254010882a8023 0x10a43198067013a)))))))) (q (q (q (q (q (q (w 0x1d843c784c1075e 0x3438d86a70f06 0x5c07b8031000e 0x1c42019c0190016) (w 0x8201fc00d077a 0x274279868d0956 0x44c0eb81df0c42 0x3dc01880070ff2)) (q (w 0xfc00c800b002e 0x34008803300da 0x101a008c09f002e 0x8600b80111772) (w 0x1bdc3c787c90a49 0xfc010851d10b6 0x27c00b80111772 0x4600c800b00d6))) (q (q (w 0x8bc02f40218c9e 0x14442a0802f0746 0x18ca017c0af01ca 0x20ac3cb8b67004a) (w 0x2fa430c40338e36 0x1c2c3848683004a 0x29c429c802f0712 0x2c008802101ee)) (q (w 0x5c00c8031000e 0xd2c02c4025801a 0x4ac3fc806703ae 0xcc01284990712) (w 0x29c429c802f0712 0xc4003800d0042 0x2c00b80f70032 0x64005806b0022)))) (q (q (q (w 0x139c002400b8052 0x2c006801a8023 0x11da00dc011002f 0x11ec03a87a706ae) (w 0x2c00280110036 0xb1c0608054800b 0x3457540119092 0x1c2c1e1871a8037)) (q (w 0x96075823a8043 0x12017c00b0069 0x161417b40058052 0xc00686cb0063) (w 0x2c001834e8067 0x6401980170062 0x9641fb80248063 0x1d041278040804b))) (q (q (w 0x1bf461387f9176e 0x9e421480ff01c6 0x121c35e82911192 0x2ac1028559111a) (w 0x27c005801b002e 0x5c017401b8062 0x6e005801b18e2 0xc33d8b8b08b1)) (q (w 0xb2001c00508f2 0xd40014005804e 0xbe00580190036 0xc01780f1002d) (w 0x6c00c800b001a 0x2e13180038052 0xa006c5610005 0x9f40014017820a))))) (q (q (q (q (w 0x6e08180028033 0x682017c27f0005 0x2fc00140318016 0x2e00588288067) (w 0xa01ac6b90005 0x22c001403f864e 0x12e09e80028083 0xa027c8430005)) (q (w 0x1e840014051873e 0x15620c800280a7 0xa02bc7ab0005 0x14745b64003853a) (w 0x16e0208bac80b3 0x16c1e484b916d9 0xbda02cc03f00b2 0x3d438d40198032))) (q (q (w 0x1c4c38387090cba 0x4ac03380bc80b7 0x17e03882b280bb 0x18621e879f00b1) (w 0x18202fc95500bd 0x17e020805f0082 0xbb420b4061807e 0x196040865a80c7)) (q (w 0x1c6c3858c3f0e11 0x1b52036c2ed00d3 0x1b437286d304ee 0x1b4a034c82300d2) (w 0x1b7437286d10652 0x21a41eb87e880db 0x156092805480e7 0x16421e81f71561)))) (q (q (q (w 0x194144806880eb 0x2724411807100ea 0x15409f8061005e 0xbe01f8029024a) (w 0x23406440198032 0x3bc11b830c80c3 0x17c153802f0032 0x196020843d00b2)) (q (w 0x272402d807300c5 0x33c00d882301de 0x33c5b8801b00da 0x17c0388019005e) (w 0x19ca031c0650082 0x1e543af874d01ea 0x1b402d82ab0f46 0x184058805c80b7))) (q (q (w 0x26c02d801b002e 0x19403181d70176 0x3bc02c805f0082 0xfc0148019005e) (w 0xbe02c865f0033 0xc8c019812501b5 0xcaa019c0590032 0x2e2c23384d509a2)) (q (w 0x26c0738801047e 0xcc059812516e2 0xbc19184e70092 0x1b200cc0590032) (w 0x372017c1310a3e 0xc019c3e5059e 0x4c09f805900ae 0x25540a4865a8007)))))) (q (q (q (q (q (w 0xe001820f00aa 0x10421e8a3d0065 0x2fb2019c00300b2 0x179c152833115e6) (w 0x5c005805102ce 0x255401780590036 0x83c0198041087a 0x2e2c01540038006)) (q (w 0x4fc00180b1017a 0x162001c03f00b2 0xe00c800303f6 0x1162005c00d0095) (w 0x14c005843d06c6 0xc02c8323027e 0x30444881548017 0x96427380490016))) (q (q (w 0xc8c0e480ed00ce 0x2e00180590032 0x9640248891046d 0x724076800b01de) (w 0x16400183230032 0xc02083ec8007 0xa005c20f0e06 0x1194001400d8856)) (q (w 0x5e02088230a3e 0xc020843d01d1 0x2e33d800b002e 0x461bc80110855) (w 0x5e03d88090855 0xa8c05a401983c2 0x6e3cd819306aa 0x4638380110e15)))) (q (q (q (w 0x82015c019026d 0x8664180190092 0x15bc1f089cf0435 0x208c3f3823f0046) (w 0xc02487070e9e 0x2c01087470e7e 0x42010c0410006 0x208c64180490056)) (q (w 0x104001800b0042 0x24423181c88023 0xf84326804d04b2 0x1da43bc83ad06a6) (w 0x8406b864c8043 0x9c3bc83ad06a6 0x1de416089630ed2 0x76c3ce87490d3a))) (q (q (w 0x8600180490e2a 0x24406b84630099 0xe4326402387ee 0x8411f81c90046) (w 0x1de400181d903b6 0x1c543ce87490d3a 0x320c06587690092 0x12438a87790006)) (q (w 0x11c14d802c8043 0xd0408b85fd0c9a 0x320c010803b01c2 0x1a743bc88230006) (w 0x1e443b4879d0e92 0x1e7438a87690036 0x1de434e85770e92 0x320c00580490022))))) (q (q (q (q (w 0xab2008c0410006 0x7ec008401b8822 0x6040cd81c68023 0x1406285c50536) (w 0x1603d842b03b6 0x13d401286490036 0x1a543b8878f0eca 0x1ec1e4885b0a3a)) (q (w 0x139c1c380410432 0x4402088cd1046 0x112008c00b0006 0x29cc53583370b82) (w 0xa010c15f03b6 0xc40e340238872 0x842e38001003a 0x60ec80a114d6))) (q (q (w 0x7628582990789 0x7400d84c30001 0x121c215812b1016 0x1ec26184570432) (w 0x12435b85730006 0x1e8c3b6877f0d46 0xb2c3af40018a2e 0x29cc2d880cd003e)) (q (w 0x1a8c3d18457000a 0x86426187950efe 0x15a2002c0a10006 0x1428582991016) (w 0x1ec09587a30eda 0x130c00b40058006 0x1adc000800d000a 0x12401185730a2e)))) (q (q (q (w 0x6001800b0022 0xc02088cd02e9 0x43a780110882 0xc63880b68003) (w 0x1862000c0010022 0x13c0ce868300fe 0x1c2c38a83e11642 0x1ac0e180431446)) (q (w 0x147400380490e22 0xc1a28ab0800b 0xc0f0801a801b 0x34a002c43d000a) (w 0x3459081eb009e 0x140e180431446 0x10f400380490006 0x402082bb006e))) (q (q (w 0x2db4000806b0016 0x31a002c2bb0a3a 0x1ac00280030082 0xc00280a90002) (w 0x70c1f0877c800b 0x400282bb0a2e 0x1e0c4800507f2 0x142423683e10a59)) (w 0x1e543cb8a230386 0x4020843d1772 0x1c25e8579000a 0x601f80290006))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,194),(4,135),(7,139),(9,147),(10,16711704758),(12,55312525706969337183985696),(20,33),(26,124258908299378),(30,136355549864131),(36,1581239),(81,1040455772025577518),(104,1085460978416599086),(121,7194887790167617134638),(139,2147663886),(159,171),(167,113813011087375),(262,14094483606),(289,8855364977177434046575),(296,544988887132012576),(347,1769667),(559,107212048482320),(748,1080944184179867760),(749,107215269806113),(813,8188248174),(844,113262784274447),(1477,227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x2001c3e104a1 0xb6c000400585be 0x2e16e8000800f 0x405180150079) (w 0x1cda006c0071716 0xa400a82b70006 0xe00083790432 0x1242ed80190e09)) (q (w 0x1c7c39380030d9e 0x4c00082430bb2 0x34001c009001e 0x148401a86ce801b) (w 0x45c580050a3a 0x2407980008023 0x90c32d800f0026 0xc006872b0022))) (q (q (w 0x4c004800f0002 0x36068845e8007 0xa408b80c10419 0x32002c007000a) (w 0xc38f806700de 0xe09f80090002 0x600086990009 0x600080030009)) (w 0x1c000814f0009 0x16 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h79 h84 h86 h90 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577354 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1248,(R Z2299 u173 173),Z3847⟩,⟨Z332,(R Z1495 u95 95),(R Z2696 u84 84),Z3987⟩,⟨Z643,(R u107 Z1777 107),(R Z2961 u123 123),(R Z4064 u126 126)⟩,⟨Z941,Z2026,(R u63 Z3246 63),Z4150⟩⟩,⟨⟨(R Z113 u131 131),Z1357,(R u63 Z2385 63),(R Z3908 u109 109)⟩,⟨(R u1 Z417 1),Z1529,(R Z2750 u119 119),Z4012⟩,⟨Z721,(R u98 Z1828 98),(R u63 Z3036 63),(R Z4083 u109 109)⟩,⟨Z1048,(R Z2088 u43 43),Z3319,(R Z4166 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z1395,Z2537,Z3928⟩,⟨Z512,(R Z1629 u160 160),(R u63 Z2824 63),Z4030⟩,⟨(R u15 Z785 15),(R u34 Z1910 34),(R (R Z3120 u123 123) u128 128),Z4106⟩,⟨(R Z1151 u151 151),(R u98 Z2160 98),Z3498,(R Z1151 u151 151)⟩⟩,⟨⟨Z277,(R (R Z1446 u84 84) u90 90),(R Z2620 u179 179),Z3949⟩,⟨Z575,(R u98 (R u65 Z1695 65) 98),Z2912,Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u167 167),(R u127 Z3165 127),(R (R Z4132 u109 109) u126 126)⟩,⟨Z1191,Z2223,Z3637,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1277,Z2330,Z3868⟩,⟨Z345,Z1500,Z2703,Z3994⟩,⟨(R (R Z667 u79 79) u109 109),(R u107 Z1790 107),Z2966,(R Z4069 u109 109)⟩,⟨Z963,Z2040,(R u63 Z3265 63),Z4154⟩⟩,⟨⟨(R u65 Z125 65),(R Z1366 u155 155),(R u63 (R u15 Z2398 15) 63),Z3912⟩,⟨(R u65 Z440 65),(R u63 Z1557 63),Z2776,(R Z4016 u126 126)⟩,⟨(R (R u15 Z747 15) u143 143),(R u98 Z1839 98),Z3081,Z4090⟩,⟨Z1069,(R Z2115 u109 109),Z3327,Z1069⟩⟩,⟨⟨(R u1 Z213 1),Z1404,(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨(R u15 Z524 15),Z1646,Z2863,Z4034⟩,⟨Z793,(R u98 Z1936 98),(R u63 Z3125 63),Z4110⟩,⟨Z1156,(R u107 Z2198 107),Z3521,Z1156⟩⟩,⟨⟨(R u15 Z302 15),Z1467,(R (R Z2645 u119 119) u123 123),Z3954⟩,⟨Z614,(R u98 Z1732 98),(R Z2938 u185 185),Z4051⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2005 u119 119),(R Z3200 u190 190),(R Z4137 u112 112)⟩,⟨Z1200,Z2241,Z3651,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1286 u90 90),Z2339,Z3899⟩,⟨Z395,Z1504,(R Z2724 u181 181),Z4002⟩,⟨(R Z694 u142 142),Z1799,Z2994,Z4073⟩,⟨(R u18 Z971 18),Z2047,(R u63 Z3269 63),Z4158⟩⟩,⟨⟨(R u65 Z129 65),Z1375,(R Z2458 u176 176),Z3916⟩,⟨(R u65 Z449 65),(R u63 Z1568 63),(R u63 Z2808 63),Z4021⟩,⟨Z777,Z1866,(R Z3094 u188 188),Z4096⟩,⟨(R u18 Z1077 18),(R u34 Z2132 34),Z3428,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1412,(R u98 (R u82 Z2583 82) 98),Z3938⟩,⟨(R u107 Z542 107),(R (R Z1657 u95 95) u128 128),Z2898,Z4038⟩,⟨Z814,(R u98 Z1943 98),(R u63 Z3135 63),(R (R Z4124 u109 109) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u107 Z2207 107),Z3559,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z310,(R Z1473 u157 157),Z2653,Z3958⟩,⟨(R u15 Z621 15),(R u98 Z1739 98),Z2947,(R Z4056 u112 112)⟩,⟨(R u18 Z887 18),(R Z2010 u119 119),(R u63 Z3236 63),Z4141⟩,⟨Z1217,(R u107 Z2253 107),Z3706,Z1217⟩⟩⟩,⟨⟨⟨Z88,Z1341,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3903⟩,⟨Z403,Z1513,Z2746,Z4007⟩,⟨Z713,(R u34 Z1810 34),(R u63 Z3023 63),Z4077⟩,⟨Z1038,(R Z2063 u112 112),(R u63 Z3273 63),Z4162⟩⟩,⟨⟨Z185,(R Z1391 u123 123),Z2499,Z3923⟩,⟨Z486,(R u63 (R u15 Z1573 15) 63),(R u63 Z2817 63),Z4026⟩,⟨(R u15 Z781 15),Z1894,Z3113,(R Z4101 u126 126)⟩,⟨Z1132,(R u98 Z2152 98),Z3491,Z1132⟩⟩,⟨⟨(R u65 Z238 65),Z1430,(R Z2615 u179 179),Z3944⟩,⟨(R u107 Z554 107),(R u34 (R u1 Z1669 1) 34),(R (R Z2907 u119 119) u128 128),Z4043⟩,⟨(R (R Z825 u79 79) u112 112),Z1961,(R u63 Z3139 63),(R Z4128 u109 109)⟩,⟨Z1184,(R (R u107 Z2219 107) u123 123),Z3613,Z1184⟩⟩,⟨⟨(R u15 Z318 15),Z1482,Z2678,Z3983⟩,⟨(R u15 Z631 15),Z1746,Z2957,Z4060⟩,⟨Z924,Z2019,(R u63 Z3241 63),Z4145⟩,⟨(R (R Z1231 u84 84) u86 86),Z2265,Z3774,(R (R Z1231 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1259,(R Z2300 u173 173),Z3848⟩,⟨Z333,(R Z1496 u95 95),(R Z2697 u84 84),Z3988⟩,⟨Z650,Z1778,(R Z2962 u123 123),Z4065⟩,⟨Z960,Z2028,(R (R u63 Z3247 63) u191 191),(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z115 65),Z1361,(R u63 Z2390 63),(R Z3909 u112 112)⟩,⟨(R u1 Z420 1),(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z2752 u119 119),Z4013⟩,⟨Z722,(R u98 Z1829 98),Z3071,(R Z4084 u109 109)⟩,⟨Z1063,(R u107 Z2093 107),Z3321,(R Z4167 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),Z1399,Z2538,(R Z3930 u109 109)⟩,⟨(R u15 Z513 15),(R Z1630 u160 160),(R u63 Z2826 63),Z4031⟩,⟨(R u15 Z786 15),(R u34 Z1917 34),(R Z3121 u123 123),Z4107⟩,⟨(R Z1153 u151 151),(R u98 Z2161 98),Z3505,(R Z1153 u151 151)⟩⟩,⟨⟨Z288,Z1447,Z2630,(R Z3951 u109 109)⟩,⟨Z598,(R u34 (R Z1729 u2 2) 34),(R Z2933 u185 185),Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u167 167),(R (R Z3175 u109 109) u126 126),(R Z4134 u112 112)⟩,⟨Z1192,Z2235,Z3639,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1280,Z2331,Z3895⟩,⟨(R Z347 u79 79),Z1501,Z2719,(R Z3997 u109 109)⟩,⟨(R (R Z668 u79 79) u109 109),Z1791,Z2972,(R Z4070 u112 112)⟩,⟨(R Z964 u84 84),Z2041,(R u63 Z3266 63),Z4155⟩⟩,⟨⟨(R u65 Z126 65),(R Z1367 u155 155),(R u63 (R u15 Z2402 15) 63),Z3913⟩,⟨(R u65 Z443 65),(R u63 Z1560 63),Z2782,Z4017⟩,⟨(R (R u15 Z748 15) u143 143),(R u98 Z1841 98),Z3087,Z4092⟩,⟨(R Z1070 u86 86),(R u34 Z2119 34),Z3328,(R Z1070 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z1406,(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨(R u15 Z529 15),(R (R Z1654 u95 95) u128 128),Z2869,Z4035⟩,⟨Z794,(R u98 Z1937 98),(R u63 Z3126 63),Z4111⟩,⟨Z1158,(R u107 Z2200 107),Z3525,Z1158⟩⟩,⟨⟨(R u15 Z305 15),(R Z1469 u157 157),(R (R Z2646 u119 119) u123 123),Z3955⟩,⟨Z615,(R u98 Z1735 98),Z2944,Z4052⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2007 u119 119),(R Z3201 u190 190),(R Z4138 u112 112)⟩,⟨Z1202,Z2242,Z3691,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1290 18),Z2341,Z3900⟩,⟨Z398,Z1507,(R Z2726 u181 181),Z4004⟩,⟨(R Z695 u142 142),(R u34 Z1800 34),(R (R Z3016 u90 90) u126 126),Z4074⟩,⟨(R u18 Z972 18),Z2053,(R u63 Z3270 63),Z4159⟩⟩,⟨⟨(R u65 Z130 65),Z1381,(R Z2459 u176 176),(R Z3917 u126 126)⟩,⟨(R u65 Z450 65),(R u63 (R u15 Z1569 15) 63),(R u63 Z2811 63),Z4022⟩,⟨(R u15 Z778 15),Z1867,(R Z3096 u188 188),Z4098⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),Z3445,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1413,(R u98 (R u82 Z2586 82) 98),(R Z3939 u126 126)⟩,⟨Z546,(R u34 (R u1 Z1663 1) 34),Z2901,(R Z4040 u109 109)⟩,⟨Z815,(R u98 Z1948 98),(R u63 Z3136 63),(R Z4125 u109 109)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u107 Z2209 107),Z3560,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z314 15),Z1478,Z2655,Z3959⟩,⟨(R u15 Z622 15),(R u98 Z1740 98),Z2948,Z4057⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,(R u63 Z3237 63),Z4142⟩,⟨Z1218,(R u107 Z2257 107),Z3726,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1349,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3904⟩,⟨Z405,Z1515,(R Z2747 u119 119),Z4008⟩,⟨Z718,(R u34 Z1814 34),(R u63 Z3025 63),(R Z4078 u126 126)⟩,⟨Z1039,Z2064,(R u63 Z3274 63),Z4163⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1392 u95 95) u123 123),Z2512,Z3924⟩,⟨Z498,Z1606,(R u63 Z2820 63),Z4027⟩,⟨(R u15 Z782 15),(R Z1900 u109 109),Z3117,(R Z4102 u126 126)⟩,⟨Z1135,(R u98 Z2154 98),Z3493,Z1135⟩⟩,⟨⟨(R u65 Z239 65),Z1439,(R Z2616 u179 179),Z3945⟩,⟨(R u107 Z558 107),(R u98 (R u65 Z1689 65) 98),(R (R Z2909 u119 119) u128 128),Z4044⟩,⟨(R (R Z827 u79 79) u112 112),Z1962,(R u63 Z3140 63),(R Z4129 u109 109)⟩,⟨Z1187,(R (R u107 Z2220 107) u123 123),Z3632,Z1187⟩⟩,⟨⟨(R u15 Z320 15),Z1483,Z2679,Z3984⟩,⟨(R u15 Z632 15),Z1752,Z2958,Z4061⟩,⟨Z935,Z2020,(R u63 Z3243 63),Z4146⟩,⟨(R (R Z1234 u84 84) u86 86),Z2269,Z3799,(R (R Z1234 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1273,(R Z2302 u173 173),Z3854⟩,⟨Z336,(R Z1497 u95 95),(R Z2699 u84 84),Z3992⟩,⟨Z652,(R u107 Z1780 107),(R Z2964 u123 123),Z4066⟩,⟨Z961,Z2031,(R u127 Z3255 127),(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1363 u155 155),(R u63 (R u15 Z2392 15) 63),Z3910⟩,⟨(R u1 Z421 1),(R (R (R Z1551 u86 86) u90 90) u126 126),Z2753,Z4014⟩,⟨Z723,(R u98 Z1836 98),Z3074,(R Z4085 u112 112)⟩,⟨Z1064,(R u107 Z2094 107),Z3323,Z1064⟩⟩,⟨⟨(R u1 Z211 1),Z1400,Z2539,(R Z3931 u112 112)⟩,⟨(R u15 Z517 15),(R Z1631 u160 160),Z2859,Z4032⟩,⟨(R u15 Z787 15),(R u34 Z1918 34),(R (R Z3122 u123 123) u128 128),Z4108⟩,⟨(R Z1154 u151 151),(R u98 Z2163 98),Z3506,(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1455,(R (R Z2641 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨Z607,(R u98 Z1730 98),(R Z2934 u185 185),(R Z4049 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u167 167),(R Z3198 u190 190),(R Z4135 u112 112)⟩,⟨Z1197,Z2236,Z3641,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1282 u90 90),Z2332,Z3896⟩,⟨(R Z348 u79 79),Z1502,(R Z2721 u181 181),(R Z3998 u109 109)⟩,⟨(R (R Z670 u79 79) u109 109),(R u107 Z1792 107),Z2989,Z4071⟩,⟨(R Z966 u84 84),Z2043,(R u63 Z3267 63),Z4156⟩⟩,⟨⟨(R u65 Z127 65),Z1369,(R u127 (R u107 Z2425 107) 127),Z3914⟩,⟨(R u65 Z446 65),(R u63 Z1562 63),(R (R Z2804 u86 86) u126 126),Z4018⟩,⟨(R (R u15 Z749 15) u143 143),Z1852,(R Z3092 u188 188),Z4094⟩,⟨(R Z1072 u86 86),(R u34 Z2128 34),Z3424,(R Z1072 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z1407,(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨(R Z536 u43 43),(R (R Z1655 u95 95) u128 128),Z2871,Z4036⟩,⟨Z796,(R u98 Z1938 98),(R u63 Z3127 63),Z4112⟩,⟨Z1161,(R u107 Z2203 107),Z3546,Z1161⟩⟩,⟨⟨(R u15 Z308 15),(R Z1470 u157 157),Z2647,Z3956⟩,⟨Z616,(R u98 Z1736 98),Z2945,Z4053⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2008 u119 119),(R u63 Z3233 63),(R Z4139 u112 112)⟩,⟨Z1205,(R Z2247 u43 43),Z3697,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1299 18),Z2343,Z3901⟩,⟨Z399,Z1509,Z2732,Z4005⟩,⟨Z701,(R u34 Z1801 34),(R (R Z3017 u90 90) u126 126),Z4075⟩,⟨(R u18 Z981 18),Z2056,(R u63 Z3271 63),Z4160⟩⟩,⟨⟨Z139,(R (R Z1389 u95 95) u123 123),(R Z2460 u176 176),Z3918⟩,⟨(R u65 Z452 65),(R u63 Z1571 63),(R u63 Z2814 63),(R Z4024 u109 109)⟩,⟨(R u15 Z779 15),Z1881,Z3111,Z4099⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3488,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1426,(R u98 (R u82 Z2587 82) 98),Z3941⟩,⟨(R u107 Z547 107),(R u34 (R u1 Z1666 1) 34),Z2904,(R Z4041 u112 112)⟩,⟨Z817,(R u98 Z1949 98),(R u63 Z3137 63),(R Z4126 u109 109)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u107 Z2211 107),Z3602,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z315 15),Z1480,Z2656,(R Z3960 u126 126)⟩,⟨Z628,(R u98 Z1742 98),Z2955,Z4058⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2013,(R u63 Z3238 63),Z4143⟩,⟨Z1228,(R u107 Z2258 107),Z3756,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1350,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3905⟩,⟨Z406,Z1516,(R Z2748 u119 119),Z4009⟩,⟨Z719,(R u98 Z1826 98),(R u63 Z3029 63),Z4079⟩,⟨Z1044,Z2070,Z3317,(R Z4164 u126 126)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1393 u95 95) u123 123),Z2513,Z3925⟩,⟨(R (R Z509 u66 66) u90 90),Z1607,(R u63 Z2821 63),Z4028⟩,⟨(R u15 Z783 15),(R Z1903 u109 109),(R (R Z3118 u123 123) u128 128),(R Z4104 u109 109)⟩,⟨Z1139,(R u98 Z2157 98),Z3495,Z1139⟩⟩,⟨⟨Z244,(R (R Z1441 u84 84) u90 90),(R Z2617 u179 179),Z3946⟩,⟨(R Z559 u79 79),(R u98 (R u65 Z1692 65) 98),(R (R Z2910 u119 119) u128 128),Z4045⟩,⟨(R (R Z828 u79 79) u112 112),Z1968,(R u127 Z3161 127),(R Z4130 u109 109)⟩,⟨Z1189,(R (R u107 Z2221 107) u123 123),Z3633,Z1189⟩⟩,⟨⟨Z329,Z1493,Z2681,Z3985⟩,⟨(R u15 Z633 15),Z1765,(R Z2959 u123 123),Z4062⟩,⟨Z936,Z2021,(R u63 Z3244 63),Z4148⟩,⟨Z1235,(R Z2275 u112 112),Z3816,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1274,Z2329,Z3866⟩,⟨Z342,(R Z1499 u95 95),Z2700,Z3993⟩,⟨(R (R Z666 u79 79) u109 109),(R u107 Z1789 107),Z2965,Z4067⟩,⟨Z962,Z2034,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4153⟩⟩,⟨⟨(R u65 Z118 65),(R Z1364 u155 155),(R u63 Z2396 63),Z3911⟩,⟨(R u1 Z423 1),(R (R (R Z1552 u86 86) u90 90) u126 126),Z2755,(R Z4015 u126 126)⟩,⟨(R u15 Z735 15),(R u98 Z1837 98),Z3075,(R Z4086 u112 112)⟩,⟨Z1065,(R u107 Z2106 107),Z3325,Z1065⟩⟩,⟨⟨(R u1 Z212 1),Z1401,(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨(R u15 Z518 15),Z1643,Z2862,(R Z4033 u126 126)⟩,⟨Z792,(R u98 Z1932 98),Z3124,Z4109⟩,⟨(R Z1155 u151 151),(R u107 Z2197 107),Z3517,(R Z1155 u151 151)⟩⟩,⟨⟨Z300,Z1466,(R (R Z2642 u119 119) u123 123),Z3953⟩,⟨Z610,(R u98 Z1731 98),(R Z2935 u185 185),Z4050⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,(R Z3199 u190 190),(R Z4136 u112 112)⟩,⟨Z1199,Z2240,Z3642,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1285 u90 90),Z2333,Z3898⟩,⟨Z353,Z1503,(R Z2722 u181 181),(R Z4000 u112 112)⟩,⟨Z671,Z1795,Z2990,Z4072⟩,⟨(R Z967 u84 84),Z2044,(R u63 Z3268 63),(R Z4157 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z1370,(R Z2456 u176 176),Z3915⟩,⟨(R u65 Z447 65),(R u63 (R u15 Z1563 15) 63),(R (R Z2805 u86 86) u126 126),Z4019⟩,⟨(R (R u15 Z750 15) u143 143),Z1854,(R Z3093 u188 188),Z4095⟩,⟨(R Z1074 u86 86),(R u34 Z2131 34),Z3427,(R Z1074 u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z1411,(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨Z541,(R (R Z1656 u95 95) u128 128),Z2875,Z4037⟩,⟨Z797,(R u98 Z1942 98),(R u63 Z3128 63),(R Z4113 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u107 Z2205 107),Z3553,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1471 u157 157),Z2652,Z3957⟩,⟨Z618,(R u98 Z1737 98),Z2946,(R Z4055 u109 109)⟩,⟨(R u18 Z886 18),(R Z2009 u119 119),(R u63 Z3234 63),(R (R Z4140 u112 112) u126 126)⟩,⟨Z1216,(R u107 Z2252 107),Z3703,Z1216⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1306 18),Z2345,Z3902⟩,⟨Z401,Z1510,Z2743,Z4006⟩,⟨Z707,(R u34 Z1802 34),(R u63 Z3019 63),Z4076⟩,⟨Z1023,(R Z2059 u112 112),(R u63 Z3272 63),(R Z4161 u126 126)⟩⟩,⟨⟨Z172,(R (R Z1390 u95 95) u123 123),Z2488,Z3921⟩,⟨Z455,(R u63 (R u15 Z1572 15) 63),(R u63 Z2815 63),(R Z4025 u112 112)⟩,⟨(R u15 Z780 15),Z1882,Z3112,Z4100⟩,⟨Z1129,(R u98 Z2151 98),Z3489,Z1129⟩⟩,⟨⟨(R u65 Z237 65),Z1427,Z2594,Z3942⟩,⟨(R u107 Z548 107),(R u34 (R u1 Z1668 1) 34),(R (R Z2906 u119 119) u128 128),Z4042⟩,⟨Z820,Z1958,(R u63 Z3138 63),(R Z4127 u109 109)⟩,⟨Z1182,(R (R u107 Z2217 107) u123 123),Z3604,Z1182⟩⟩,⟨⟨(R u15 Z317 15),Z1481,Z2673,Z3982⟩,⟨(R u15 Z630 15),(R u98 (R Z1745 u66 66) 98),Z2956,Z4059⟩,⟨Z917,Z2016,(R u63 Z3240 63),Z4144⟩,⟨(R (R Z1229 u84 84) u86 86),(R u107 Z2259 107),Z3773,(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1351,Z2382,Z3906⟩,⟨(R u1 Z408 1),Z1525,(R Z2749 u119 119),Z4010⟩,⟨Z720,(R u98 Z1827 98),(R u63 Z3031 63),Z4080⟩,⟨Z1046,Z2083,Z3318,Z4165⟩⟩,⟨⟨Z194,Z1394,Z2525,Z3927⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1628 u160 160),(R u63 Z2823 63),Z4029⟩,⟨(R u15 Z784 15),(R u34 Z1906 34),(R (R Z3119 u123 123) u128 128),(R Z4105 u112 112)⟩,⟨(R Z1150 u151 151),(R u98 Z2158 98),Z3496,(R Z1150 u151 151)⟩⟩,⟨⟨Z275,(R (R Z1444 u84 84) u90 90),(R Z2619 u179 179),Z3948⟩,⟨Z565,(R u98 (R u65 Z1694 65) 98),(R Z2911 u128 128),Z4046⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1979 u167 167),(R u127 Z3163 127),(R Z4131 u109 109)⟩,⟨Z1190,(R (R u107 Z2222 107) u123 123),Z3635,Z1190⟩⟩,⟨⟨Z330,(R Z1494 u95 95),Z2690,Z3986⟩,⟨(R u15 Z634 15),(R Z1770 u43 43),(R Z2960 u123 123),Z4063⟩,⟨Z938,Z2025,(R u63 Z3245 63),Z4149⟩,⟨Z1236,(R Z2297 u173 173),Z3823,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

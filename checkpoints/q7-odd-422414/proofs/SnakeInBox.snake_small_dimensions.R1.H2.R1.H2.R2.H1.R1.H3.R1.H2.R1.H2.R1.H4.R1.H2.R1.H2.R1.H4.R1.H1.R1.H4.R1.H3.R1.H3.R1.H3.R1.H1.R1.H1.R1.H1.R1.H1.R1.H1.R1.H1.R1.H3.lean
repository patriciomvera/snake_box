import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2501440 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131956428636256) (lf 141838208024582) (lf 141838208024582)) (lf 26941189316623) (lf 8855446076609906966728) (lf 13872528070710125068344)) (node (lf 113811198713999) (lf 12685058197) (lf 123709622509721) (lf 3309861)) (node (lf 48932092846101) (lf 4094042145) (lf 1859683) (lf 3490145)) (node (lf 100616656707719) (lf 128656686538890) (lf 132507057873101) (lf 131951059927056))) (node (node (lf 13355835527) (lf 3288719405) (lf 7852466261) (lf 139104664527037)) (node (lf 6493974569610265067656) (lf 3825655849) (lf 1558297154291318810) (lf 3424567)) (node (lf 102814874558603) (lf 56630687899719) (lf 15503777959) (lf 3178861)) (node (lf 11879653513) (lf 15906480269) (lf 13577380161132188991568) (lf 123155772080156))) (node (node (lf 2885902347) (lf 132503030800529) (lf 48934106488855) (lf 1056889)) (node (lf 10403111059) (lf 103916399648939) (lf 139103322218709) (lf 3178821)) (node (lf 1318945) (lf 1035941177416278150) (lf 132506789159081) (lf 3277173)) (node (lf 102815948431499) (lf 114363102445710) (lf 203417436569682) (lf 2064508))) (node (node (lf 95118293082253) (lf 102816619602099) (lf 53332287348761) (lf 3547567)) (node (lf 1237015) (lf 4094074909) (lf 53332555800657) (lf 3424599)) (node (lf 160532187676712) (lf 15638143177) (lf 1062978719843958954) (lf 3359103)) (node (lf 7315267629) (lf 123709085573325) (lf 138555110105300) (lf 136351925076026)))) (node (node (node (node (lf 9799024774) (lf 131956831289446) (lf 9799024774) (lf 9799024774)) (lf 1360113478899384334) (lf 5839167571) (lf 16712016089)) (node (lf 927820697673220230) (lf 1499191) (lf 136904298930389) (lf 3309863)) (node (lf 972865490711134356) (lf 1441222253529727008) (lf 1917155) (lf 3309923)) (node (lf 1035923583082487942) (lf 7315497035) (lf 139104396091597) (lf 100065759117336))) (node (node (lf 7305658333200028598407) (lf 62125695688721) (lf 14832804051) (lf 139104597278908)) (node (lf 7674638256168252850312) (lf 66524279136281) (lf 6510321741) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 62129454243881) (lf 3285391)) (node (lf 1400875) (lf 43435743043599) (lf 132507057856721) (lf 136349911810076))) (node (node (lf 11476770955) (lf 1080961229026295952) (lf 12617996333166656798742) (lf 3162371)) (node (lf 14161240211) (lf 846779546229620890) (lf 139103322218653) (lf 3293509)) (node (lf 2214797329) (lf 5973286983) (lf 1117024664621220008) (lf 3408249)) (node (lf 129204361715851) (lf 62127843434573) (lf 2007157) (lf 123157516910646))) (node (node (lf 918828892453707914) (lf 102266662445202) (lf 53332287332377) (lf 3162391)) (node (lf 10256632912558071889926) (lf 8389107741) (lf 106390194929471084095537232) (lf 3277145)) (node (lf 12081004712) (lf 5302231115) (lf 1941613) (lf 3473791)) (node (lf 11611234445) (lf 132505178595529) (lf 2040023) (lf 128656685744206)))) (node (node (node (node (lf 4764852231) (lf 136355146301546) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 679955) (lf 68727329366109)) (node (lf 44533509529617) (lf 1396146674501828646) (lf 123709622395033) (lf 3326251)) (node (lf 1269787) (lf 178126521466952) (lf 1612345848116297798) (lf 3457383)) (node (lf 3825541159) (lf 14027432139) (lf 1135039063399415980) (lf 126454038577176))) (node (node (lf 92919001391241) (lf 7583703081) (lf 14564368533) (lf 1056863)) (node (lf 1812127763) (lf 8120639513) (lf 8389369885) (lf 3277117)) (node (lf 121508719763613) (lf 113812943986823) (lf 66528037642281) (lf 3457393)) (node (lf 32438747488267) (lf 12322848423038629232654) (lf 132506990739664) (lf 1523770))) (node (node (lf 13624270987) (lf 3691421747) (lf 14430134423) (lf 3260675)) (node (lf 10182981059645284720658) (lf 846779546229620890) (lf 1135028616360984732) (lf 3162443)) (node (lf 10625756950164750401552) (lf 7047159881) (lf 58830516477995) (lf 3539321)) (node (lf 1053944578930204810) (lf 53331750412305) (lf 8389566549) (lf 136351656640566))) (node (node (lf 43433863553039) (lf 7852171315) (lf 66526426767385) (lf 3522845)) (node (lf 100615582834823) (lf 103916399599773) (lf 123709890961617) (lf 3440987)) (node (lf 30239724199943) (lf 7181262859) (lf 68726792478797) (lf 85771570872336)) (node (lf 15906250925) (lf 132505178595473) (lf 1761463) (lf 123159664394326)))) (node (node (node (node (lf 11208302727) (lf 138555109113976) (lf 11208302727) (lf 11208302727)) (lf 96768768688270) (lf 14363025554) (lf 14020102025498824900668)) (node (lf 97316510998665) (lf 12282388647) (lf 9150562459341049888920) (lf 3522863)) (node (lf 3959644179) (lf 14228750536) (lf 128108608643239) (lf 3359083)) (node (lf 7046897705) (lf 14832771277) (lf 1974385) (lf 1277980))) (node (node (lf 2885787659) (lf 97318524493969) (lf 9003002018649834406036) (lf 8658067553)) (node (lf 5570453523) (lf 1414163272303001642) (lf 53332555702301) (lf 3440961)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 132506789404873) (lf 3391859)) (node (lf 10994736874783114616842) (lf 113813078204559) (lf 1085497268139327664) (lf 1884262))) (node (node (lf 7453250302387237781643) (lf 3959873587) (lf 53332287348821) (lf 3416479)) (node (lf 117108525703317) (lf 4094124077) (lf 778327) (lf 3457359)) (node (lf 123705863905425) (lf 13490512009) (lf 1630361895557480490) (lf 3391869)) (node (lf 3020251149) (lf 62128917192777) (lf 13724936103172250435636) (lf 123157785346106))) (node (node (lf 96216999387275) (lf 7852236853) (lf 136903762043093) (lf 3178789)) (node (lf 963870385950048390) (lf 139100905906333) (lf 123709823844512) (lf 3318163)) (node (lf 10847144907794660253702) (lf 129206375243915) (lf 13429734148749316948012) (lf 102264245534736)) (node (lf 8707709976289488486540) (lf 132506252353737) (lf 66528305946681) (lf 136353804124246))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 25841409253391) (lf 8265082710607389065360) (lf 13872528070709319761976)) (node (lf 113811198697611) (lf 16443220149) (lf 136903762043081) (lf 3326245)) (node (lf 84122774184073) (lf 3825606689) (lf 7181492323) (lf 3514795)) (node (lf 100617059360903) (lf 1679437) (lf 132507057873069) (lf 136349106503696))) (node (node (lf 11208417415) (lf 3288719401) (lf 5973385237) (lf 139104127525053)) (node (lf 7674566190327676371080) (lf 3825655833) (lf 1558297153620230170) (lf 3506487)) (node (lf 85772310036618) (lf 56630687948871) (lf 1044962122311188646) (lf 3244397)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 13577380161132188991536) (lf 126454307012636))) (node (node (lf 5033385995) (lf 797232803100295312) (lf 47834326425623) (lf 8657969249)) (node (lf 12013723795) (lf 103916399648923) (lf 123709890928797) (lf 3195205)) (node (lf 2214830105) (lf 1035945575462789254) (lf 1117024664621465800) (lf 3342709)) (node (lf 129205167038635) (lf 113813011087502) (lf 203417436569650) (lf 131953073193006))) (node (node (lf 112710479126669) (lf 102816485367955) (lf 66526426882121) (lf 3383707)) (node (lf 47832447000599) (lf 8389107765) (lf 53332555800609) (lf 3473751)) (node (lf 1417385) (lf 14564270217) (lf 129758144315562) (lf 3383707)) (node (lf 7315365933) (lf 132505178595533) (lf 138555110105268) (lf 138550948364346)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 1360112928808026126) (lf 696403) (lf 136905641238745)) (node (lf 927837190347636870) (lf 31339772796967) (lf 123709622493337) (lf 3162411)) (node (lf 972861642219094152) (lf 1441222253529661472) (lf 1892455) (lf 3342691)) (node (lf 1035927981128999046) (lf 6241787981) (lf 139104396091565) (lf 102264782405656))) (node (node (lf 84122371432583) (lf 3288702993) (lf 16443416787) (lf 139104060407996)) (node (lf 7674638256168252833928) (lf 8120639541) (lf 8389402717) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 12027736546106405347334) (lf 66527500755017) (lf 3375473)) (node (lf 32438747504683) (lf 12322848423588720623686) (lf 132507057856689) (lf 138548935098396))) (node (node (lf 13624254603) (lf 1080961228892078224) (lf 12617996332616565440534) (lf 3187075)) (node (lf 14161436819) (lf 103366643826858) (lf 139103053717661) (lf 3342661)) (node (lf 53328528744465) (lf 7047028807) (lf 1925227) (lf 3424633)) (node (lf 129205167022219) (lf 53331750412361) (lf 8389599349) (lf 126456051843126))) (node (node (lf 1171471) (lf 1482805) (lf 66526963769417) (lf 3277079)) (node (lf 10256777027746147745798) (lf 95509714816837451367415836) (lf 106390194929471084095537184) (lf 3342681)) (node (lf 1368103) (lf 7181295691) (lf 68727060930667) (lf 3506559)) (node (lf 15906218155) (lf 114912858284177) (lf 2039991) (lf 131955220676686)))) (node (node (node (node (lf 2617434119) (lf 138554169589866) (lf 2617434119) (lf 2617434119)) (lf 96218744414351) (lf 118211795902611) (lf 68727329366077)) (node (lf 114908697059469) (lf 1396146674501828630) (lf 136904298930329) (lf 3359023)) (node (lf 32437539397651) (lf 1679561) (lf 1612345848116297766) (lf 3539303)) (node (lf 7046766631) (lf 14832738507) (lf 1080994218401956012) (lf 131951596797976))) (node (node (lf 110511187435657) (lf 7583703057) (lf 16443482325) (lf 25636634718)) (node (lf 3422740499) (lf 94300641405253634983526424) (lf 68725987057749) (lf 3350935)) (node (lf 121506572181645) (lf 127008023060679) (lf 13282160193960348811304) (lf 3482023)) (node (lf 58827831894059) (lf 114912858300615) (lf 132506990739632) (lf 1687630))) (node (node (lf 11476885643) (lf 3959857203) (lf 14430036119) (lf 3293443)) (node (lf 86321931657363) (lf 102816283967642) (lf 794719) (lf 3342667)) (node (lf 88521223381137) (lf 14027399367) (lf 1630362445917470794) (lf 3187075)) (node (lf 1417261) (lf 62127843434513) (lf 8389566517) (lf 138550679928886))) (node (node (lf 43433863536651) (lf 4094107701) (lf 103971162662587912732344344) (lf 3178785)) (node (lf 118207768879239) (lf 139100906021037) (lf 123709890896033) (lf 3473755)) (node (lf 56628540203047) (lf 12175328513094859710474) (lf 68726792478765) (lf 1179664)) (node (lf 12684992653) (lf 132506252353741) (lf 136354878636214) (lf 126458199326806)))) (node (node (node (lf 13355786375) (lf 96768768655502) (lf 1744981) (lf 14020102025498824769596)) (node (lf 114910844559501) (lf 100617260679318) (lf 6241738779) (lf 3162419)) (node (lf 3959644171) (lf 1630279) (lf 15638257863) (lf 3391851)) (node (lf 11879653543) (lf 15906513101) (lf 62129722695729) (lf 102265050841116))) (node (node (lf 1812062219) (lf 132503030849705) (lf 1761367) (lf 1056893)) (node (lf 10134659219) (lf 1414163272303001626) (lf 68725987057693) (lf 3506497)) (node (lf 8117414157133615939724) (lf 127007486173319) (lf 132506789404841) (lf 3424627)) (node (lf 10994736881380184383498) (lf 114363102478534) (lf 7852548147) (lf 1917034))) (node (node (lf 42333143965709) (lf 3691405331) (lf 66526426882133) (lf 3449251)) (node (lf 117110136348821) (lf 4094124061) (lf 778319) (lf 3490127)) (node (lf 88521156264080) (lf 14564335817) (lf 130307900137643) (lf 3416479)) (node (lf 7315234859) (lf 53331750363153) (lf 139104933028053) (lf 126456320278586))) (node (node (lf 113809185431691) (lf 12685058227) (lf 119311441764505) (lf 3195173)) (node (lf 1253401) (lf 1135011022429913260) (lf 123709823778976) (lf 3375457)) (node (lf 100617059377319) (lf 129206509461643) (lf 13429788191944845393964) (lf 123154966773776)) (node (lf 1433647) (lf 123709085524113) (lf 66527500640313) (lf 138552827412566))))) (node (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 8855378520966094717072) (lf 16712114409)) (node (lf 113811198697607) (lf 16443154581) (lf 119311441666201) (lf 3162407)) (node (lf 720660063086346376) (lf 1441184869865881632) (lf 194620672491619) (lf 3539297)) (node (lf 127005875364007) (lf 5436448843) (lf 139104127639757) (lf 138548129792016))) (node (node (lf 13355901063) (lf 3288719377) (lf 7852499029) (lf 139104597410012)) (node (lf 7674638247921714299016) (lf 8120639543) (lf 1810525) (lf 3522871)) (node (lf 102264984453258) (lf 47834057990151) (lf 1908841) (lf 3309933)) (node (lf 15637749897) (lf 1695823) (lf 13577380161132188794928) (lf 128653330300956))) (node (node (lf 5033517067) (lf 1080961229026328744) (lf 12617996333166656897094) (lf 1056881)) (node (lf 14161207443) (lf 103916399583387) (lf 139103322218701) (lf 3227973)) (node (lf 2214830097) (lf 1646665) (lf 1117024664621465768) (lf 3252619)) (node (lf 102816082649227) (lf 1712209) (lf 203417436438578) (lf 102266795671606))) (node (node (lf 112711552868493) (lf 102816619585683) (lf 66526426882073) (lf 3211535)) (node (lf 47832446984211) (lf 4094009373) (lf 53332555735073) (lf 3490135)) (node (lf 1482921) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 3408255)) (node (lf 11879686315) (lf 114912858316945) (lf 136355885252788) (lf 123159127523406)))) (node (node (node (node (lf 1543626759) (lf 138553901154406) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 5704933395) (lf 136905574121688)) (node (lf 1187857) (lf 31339772796951) (lf 136903762026649) (lf 3244331)) (node (lf 972865490711134344) (lf 1441222253261226016) (lf 57731273482311) (lf 3359079)) (node (lf 1384489) (lf 7315529805) (lf 132507057627309) (lf 117657945423896))) (node (node (lf 92919001325703) (lf 7583703085) (lf 14832836821) (lf 1139544861982818492)) (node (lf 1204243) (lf 3825541145) (lf 6510321693) (lf 3506491)) (node (lf 121506840682651) (lf 118211393167559) (lf 66527500754985) (lf 3408241)) (node (lf 58827026571307) (lf 12322848423588720623630) (lf 132507057660081) (lf 1425454))) (node (node (lf 10403045515) (lf 1466419) (lf 14564384967) (lf 3195139)) (node (lf 7748434236364146507923) (lf 103366643826842) (lf 139103053652125) (lf 3162439)) (node (lf 6509830169) (lf 5973352521) (lf 59930565173323) (lf 3449251)) (node (lf 837765199746654346) (lf 62127843434569) (lf 8121131093) (lf 128655075131446))) (node (node (lf 25839664226311) (lf 3825639475) (lf 53332287234073) (lf 3244315)) (node (lf 100615582834835) (lf 103916399665309) (lf 106390194929471084095471648) (lf 3359067)) (node (lf 30239724216359) (lf 5302214667) (lf 62129722712141) (lf 3539327)) (node (lf 12685025453) (lf 132506252353743) (lf 1892567) (lf 136353267253326)))) (node (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 14363033811) (lf 68726792364093)) (node (lf 88520417992841) (lf 1396146674501730326) (lf 136903761928345) (lf 3457327)) (node (lf 32437539397643) (lf 1745097) (lf 1612345848116068390) (lf 3309929)) (node (lf 3825606697) (lf 15906480331) (lf 1135037413930401964) (lf 136349643374616))) (node (node (lf 110512261177481) (lf 97318524526737) (lf 14832803989) (lf 8658067577)) (node (lf 5570224147) (lf 1531963) (lf 53332555767837) (lf 3375425)) (node (lf 6936696433977169445004) (lf 127007083520135) (lf 13282196226605859799080) (lf 3539313)) (node (lf 58827026554891) (lf 114912858300559) (lf 132506990543024) (lf 1753174))) (node (node (lf 13624369291) (lf 3557187603) (lf 972895731106496662) (lf 3326211)) (node (lf 117108257235091) (lf 1548349) (lf 6510338135) (lf 3359055)) (node (lf 123705863938201) (lf 14564270279) (lf 1630362445917470762) (lf 3219847)) (node (lf 3288703019) (lf 62128917192781) (lf 68727597867093) (lf 113262180548666))) (node (node (lf 43433863536647) (lf 3825639445) (lf 103972048106303450790821912) (lf 3244321)) (node (lf 118209782161559) (lf 139100906021021) (lf 123709622460577) (lf 3490139)) (node (lf 56628540137479) (lf 129206509478091) (lf 68727060930637) (lf 95667175669776)) (node (lf 15906349229) (lf 123709085556881) (lf 2039929) (lf 128657222615126)))) (node (node (node (lf 10134610055) (lf 96218677297294) (lf 7852433491) (lf 14020102025498287898684)) (node (lf 97317584773257) (lf 3825655861) (lf 1558297154291384394) (lf 3326259)) (node (lf 10404224881745549475850) (lf 47834058006599) (lf 15638257831) (lf 3457387)) (node (lf 11342766217) (lf 14027432077) (lf 62129722499121) (lf 113260167282716))) (node (node (lf 2885804043) (lf 132503030849681) (lf 48934106587207) (lf 8658034801)) (node (lf 10403094675) (lf 1414163272302936090) (lf 68725718556701) (lf 3522881)) (node (lf 8117414155484147122316) (lf 1035945575865450695) (lf 136905372803273) (lf 3473779)) (node (lf 102816082665643) (lf 936862535504150670) (lf 7852417075) (lf 1966192))) (node (node (lf 86321394720907) (lf 3959840787) (lf 53332287348809) (lf 3482023)) (node (lf 954862087250813074) (lf 8389107771) (lf 6376054863) (lf 3244369)) (node (lf 123156108116112) (lf 15638077641) (lf 129758144512202) (lf 3441021)) (node (lf 4094042157) (lf 62128917192721) (lf 139104933028021) (lf 128655343566906))) (node (node (lf 96216999387271) (lf 12148170901) (lf 123709622509769) (lf 3227941)) (node (lf 31337759301653) (lf 4094107697) (lf 123709555343520) (lf 3408225)) (node (lf 96218610196615) (lf 113263389532298) (lf 13429788193594314162220) (lf 126453501706256)) (node (lf 26941189349415) (lf 132505178546321) (lf 13872528070710125199448) (lf 126458870415456))))) (node (node (node (node (node (lf 1204363) (lf 128658296356966) (lf 1204363) (lf 1204363)) (lf 1360113478899417102) (lf 1728595) (lf 16712114393)) (node (lf 783705509597364358) (lf 1098981675319574676) (lf 136903762043033) (lf 3211559)) (node (lf 7969714099905612644488) (lf 1441222253529727024) (lf 1884387) (lf 3162467)) (node (lf 127005338427527) (lf 6241755211) (lf 139104127639725) (lf 1245208))) (node (node (lf 13356032135) (lf 7583703087) (lf 14564368595) (lf 139104597409980)) (node (lf 7674638256168252850316) (lf 66524279136297) (lf 6510321749) (lf 3211577)) (node (lf 1286173) (lf 56630151012359) (lf 66528037642343) (lf 3342701)) (node (lf 1044931881915957384) (lf 44535523106831) (lf 13577380161131920359472) (lf 131951865233436))) (node (node (lf 10403029131) (lf 1080961229026328720) (lf 12617996333166656897046) (lf 1056865)) (node (lf 12013756563) (lf 102816351084699) (lf 123709890863261) (lf 3260741)) (node (lf 6509830173) (lf 5436416071) (lf 1117020816129196200) (lf 3375481)) (node (lf 129205167055019) (lf 53331750412365) (lf 203416228479026) (lf 113261912113206))) (node (node (lf 918828891648401546) (lf 100067639189650) (lf 66526963769429) (lf 3277077)) (node (lf 47832446984199) (lf 8389107757) (lf 53332287299617) (lf 3211609)) (node (lf 1482925) (lf 1663051) (lf 129207784521898) (lf 3441023)) (node (lf 12684992683) (lf 123709085573321) (lf 2040039) (lf 126457662455886)))) (node (node (node (node (lf 2617368583) (lf 131957099724906) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 712787) (lf 2072701)) (node (lf 44532435656719) (lf 30239992635415) (lf 136904298930377) (lf 3309867)) (node (lf 972865490711117960) (lf 630857) (lf 57731273482279) (lf 3424615)) (node (lf 3288670247) (lf 7315628109) (lf 1135039063399416012) (lf 123155503644696))) (node (node (lf 110511187370119) (lf 3288670225) (lf 16443449557) (lf 1139544861982818492)) (node (lf 5570207763) (lf 8120639529) (lf 8389369941) (lf 3522875)) (node (lf 103914386186389) (lf 127007486189767) (lf 66528037642313) (lf 3441009)) (node (lf 58827831877675) (lf 12322848423588720590862) (lf 132506789224625) (lf 1490998))) (node (node (lf 11476787339) (lf 32439284441139) (lf 14430134471) (lf 3227907)) (node (lf 1220629) (lf 103366643761306) (lf 1008927826794610844) (lf 3211591)) (node (lf 6509830161) (lf 7047094345) (lf 59930564976683) (lf 3473785)) (node (lf 1053937981860438154) (lf 62128917192783) (lf 8121131061) (lf 131953610063926))) (node (node (lf 43431850270727) (lf 4094074931) (lf 66526963769369) (lf 3391773)) (node (lf 118207768879251) (lf 139100906021045) (lf 106390194929471083827036192) (lf 3391835)) (node (lf 56628540153895) (lf 58829174300683) (lf 62129722712109) (lf 83572547584016)) (node (lf 11879686285) (lf 123709085573265) (lf 1892535) (lf 138552290541646)))) (node (node (node (node (lf 9597689991) (lf 138554572243056) (lf 9597689991) (lf 9597689991)) (lf 96768768688294) (lf 14228807826) (lf 14020102025498824900700)) (node (lf 97317584773263) (lf 1396146124410372118) (lf 9150593986187843240136) (lf 3506479)) (node (lf 3959660571) (lf 1745101) (lf 1612345298024710182) (lf 3342697)) (node (lf 7046832169) (lf 13758980237) (lf 1135039063399170220) (lf 138548666662936))) (node (node (lf 900812294115631238) (lf 132503030849709) (lf 16443416725) (lf 8658067569)) (node (lf 5570256915) (lf 33539064487979) (lf 68725987057741) (lf 3408193)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 136905372803303) (lf 3359091)) (node (lf 10994520702001000833034) (lf 114912858267791) (lf 132506722107568) (lf 1835104))) (node (node (lf 13624500363) (lf 32439284424723) (lf 1777753) (lf 3350935)) (node (lf 99516339658901) (lf 4094124085) (lf 6510338127) (lf 3440975)) (node (lf 123705863938193) (lf 15638012103) (lf 1630362445917274154) (lf 3375485)) (node (lf 4094009387) (lf 53331750395921) (lf 68727597867061) (lf 117660227125306))) (node (node (lf 9961593089371192508422) (lf 7852204085) (lf 123709622509781) (lf 3326241)) (node (lf 118209782145159) (lf 139100905971869) (lf 123709823844560) (lf 3539291)) (node (lf 10846928735012546469894) (lf 113813212455051) (lf 68727060930605) (lf 100065222246416)) (node (lf 15906218125) (lf 132505178579089) (lf 66528306077753) (lf 131955757547606)))) (node (node (node (lf 11208351879) (lf 1450033) (lf 6241853525) (lf 139104664527069)) (node (lf 114910844690577) (lf 66524279136309) (lf 1558297154291384346) (lf 3359031)) (node (lf 102814874558611) (lf 56630151028807) (lf 128108608413863) (lf 3539307)) (node (lf 15637749927) (lf 15906611405) (lf 62129454063665) (lf 117658213859356))) (node (node (lf 5033287691) (lf 132503030833297) (lf 48934106587159) (lf 8658034785)) (node (lf 12013707411) (lf 1414162721943142426) (lf 68725718491165) (lf 3547567)) (node (lf 8117414157133615890572) (lf 963883583378350214) (lf 136905372803241) (lf 3506547)) (node (lf 129204361732267) (lf 114363102478478) (lf 6644457523) (lf 2031736))) (node (node (lf 112709673787531) (lf 11289668611578937106450) (lf 66526963769431) (lf 3514795)) (node (lf 954862087519248530) (lf 68723570860061) (lf 1843297) (lf 3359063)) (node (lf 368681) (lf 14027399305) (lf 129758144512170) (lf 3539325)) (node (lf 3288702989) (lf 101553310987325458780586000) (lf 139104664330421) (lf 131953878499386))) (node (node (lf 113809185431687) (lf 16443154611) (lf 136904298930391) (lf 3260709)) (node (lf 48930482233367) (lf 4094107681) (lf 1013430876934635680) (lf 3440993)) (node (lf 127005338443943) (lf 128656552321162) (lf 139104396091627) (lf 128652524994576)) (node (lf 26941189349391) (lf 132506252353681) (lf 13872528070710125199416) (lf 128657893703776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd611982270ee9 0x206e1e784d70755 0xefa40ec35b0631 0x169a40fc3c306a6) (w 0x1d8c38648218eea 0x1ff429388028e1b 0x20963b186b49047 0x204413c3e5077d)) (q (w 0x1af633086bc9053 0x1ae4415c74d0e95 0x20be18685ff105b 0xc62418c2330619) (w 0x1d3437f4833890a 0x1d2e277874b0dff 0x18ca41ac5270bf9 0x1d8241bc6630ec2))) (q (q (w 0x18cc37d88398ec6 0x1d1a41ec4ef1077 0x149c41a85110e1a 0x1aa63b186a8907f) (w 0x21063de83dd0ee5 0x145c388c65d0e21 0x20e641c87469087 0x209434948458c66)) (q (w 0x211e1c8881c8d27 0x1d8c39548498782 0x18cc2d3884b8ec2 0xf941f58318909b) (w 0x21463a28722909f 0x1b12429c57b0cfa 0x2146188857b10a2 0x81242ac1c70439)))) (q (q (q (w 0x89c186485782e6 0x216e3b5863290b3 0xf0242ec2db0f4d 0x71c3d8485f8636) (w 0x21241e148618f5a 0x208629388209093 0x81a431c4d30f6d 0x17ec2d348658366)) (q (w 0x1bec395830d09de 0x1d4c34d48678d6a 0x21a615282908d37 0x16ca435c2dd060d) (w 0x189a436c5b70736 0x1ad2437c1e703d6 0x15fc2d848718d52 0x21d63a286c490e7))) (q (q (w 0x13f243bc57f0ab9 0xbd4166487987da 0x1c06381870090f7 0x1ccc36c487d8d76) (w 0x21fe1fc84fc8db3 0x1b6a440c6470f6d 0x1a5e34b86db8e06 0x1ada441c65b0d41)) (q (w 0x1bb2442c7590eb6 0x222637d88878ec6 0x1aaa356c65f0d59 0x1ab437a46ab8eb6) (w 0x222e32387d88d5b 0x19fa446c63b1009 0x3440b086670e52 0xc4432b86ca81a3))))) (q (q (q (q (w 0xf9c18c46678d06 0x13f426284c1111f 0xcdc1dd489189f2 0x1d9e3b386329127) (w 0xc6426283e109f5 0x225644884910916 0x225e26284c10631 0xc2a419c47b1065)) (q (w 0x197434a489990fa 0x22761f083189137 0x1a7a44fc4db0f65 0x20b4300469f8ec6) (w 0xa5434f86b49143 0x197e32f86a29147 0x1b7a351c74d0dc1 0x30407c46df8ec6))) (q (q (w 0x1a543998768914b 0x229e10486958c66 0x82434cc6610d31 0x1b5e35186d69153) (w 0x1bea455c45f0f7d 0x1d6c3ac46df8dbe 0x1f241528802915b 0x22c63608310915f)) (q (w 0x195e0b086570d05 0x196632c87390b89 0x85a341c1c50011 0x71c2b148b3838e) (w 0x214e4298160916b 0x1b5245bc2590575 0xfe444b46d58ec6 0x1bbe3ad86ee9173)))) (q (q (q (w 0x22ee3e088b90f79 0xf0245ec6410f7d 0x19043fc48bf865a 0x18f432188029183) (w 0x191c32088029187 0xeec0288086918b 0x13643da48c78782 0xb7416d87aa9193)) (q (w 0xc2c41287609197 0x209617487618c66 0x1eea466c5270a29 0x140c3ff48cf8a06) (w 0x234e0e2821891a3 0xd742a348d58106 0x9a246bc5b50b66 0x1c0c3b548d984fe))) (q (q (w 0x200431f88148ed7 0xd842db48c39186 0x197439848db86b6 0x1e8425888048cbb) (w 0x79c0fa85628e63 0x1c663b1871891bb 0xcec1e048df8e8e 0x238e112830c91c3)) (q (w 0x1cea472c40708a9 0xe441bf473b8e9a 0x282473c3c10786 0x1cda024c049009e) (w 0x1d8e35a87378ec6 0x16dc2d9839b0b29 0x23ae2e5861a91d3 0xc22476c3390051)))))) (q (q (q (q (q (w 0x180a442c61b110a 0x22b43a448ef8e8e 0x23ce3a9864891e3 0x23d60b080010cf2) (w 0x180247bc1ad036a 0x172c3df48f98b9a 0x1ce63ad873891f7 0x1fe247ec1b30415)) (q (w 0x1fca47fc80b0bda 0x23fe47f85e70bd2 0x1f02480c2a51021 0x1a4c18548fb91f6) (w 0x19240004693840e 0xd4c1a146498c96 0x1cb6456872c8c97 0xefa481c5cb0b89))) (q (q (w 0x742325c3c30c96 0x964149490583ca 0xa8c1528794920f 0x242e10e87ac9213) (w 0x82a486c3e90631 0x1984357490f82e6 0x1abe0b985168cc3 0x244602980550acd)) (q (w 0x244e02780510acd 0x180a48ac2a50619 0x15fc2af49178a4e 0x246e0e382189233) (w 0x172448ec2d50c51 0x24861ee85a6923f 0x141a491c57f0c49 0x17bc28349258bce)))) (q (q (q (w 0x24a621785e4924f 0x24ae41980ef08a9 0x24b625285c90c51 0x1892497c7330e39) (w 0x862498c62b0506 0x862499c1e703da 0xa0c2f249358336 0x1c6a49bc62b0c4a)) (q (w 0xfa41e0471b8eb6 0x24ee33082b89273 0xa4249ec5390b61 0x196e126865b0d42) (w 0x1b42350c4330c55 0x172c3f746d18ea6 0x25061f684f6927f 0x69a418c6311061))) (q (q (w 0x1e024a1c35906ae 0x89c3e1c7c3044a 0x1dd43e1494583f6 0x1f0e31889168eeb) (w 0x169248bc56b0c39 0x1d3438749478ad6 0x1d3621683188e1f 0x92a4a4c32d0775)) (q (w 0x68c2a3494b82ce 0xdfa4a6c5b10b6a 0x11f418c494f80aa 0x123c18c495188ee) (w 0x25561aa831892a7 0x255e2e584650c01 0x91e1248163048d 0x2272124c429082d))))) (q (q (q (q (w 0xfb41dd495987ce 0x198c3ab861c92b7 0x447986c08cc7 0x95c47a46c18622) (w 0x32420b424f849e 0x25761fc831891e7 0x257e27e839909f1 0x258618983170932)) (q (w 0x13e2333c66702c1 0x18924b1c4fb06b6 0x250c1a14965885e 0xd601a83189287) (w 0x20e631988390c01 0x20ec27549678b96 0x25ae377876492d3 0x12ac4b6c633093a))) (q (q (w 0x141a4b7c4d30c72 0xdb436049718bda 0xba4184436986d2 0x2284184436d8c76) (w 0x55c20248a18c82 0xc5c18a84f709f2 0x25d61cf859492e7 0x198e24e86630dd9)) (q (w 0x16da376c56b0aa5 0x1b7c27749778a6e 0x21d436e46df8892 0xc621efc3df0622) (w 0x16da36ec4910916 0x25e610f88758a4a 0x25ee158830d0c06 0x25724a9c48912a5)))) (q (q (q (w 0x7c44ba495d87e6 0x1bca4bec5b70b62 0x156424e871d0e66 0xc641cd85608de7) (w 0xb2a38ec35b108e 0x180a399c27f0506 0x1d2e293846f0e96 0x231a423c9350439)) (q (w 0xefa49ac3c1003e 0x13aa4bfc055009a 0x15724c0c49f1112 0x1b924c1c3750b0a) (w 0x13aa32fc2930cbe 0x1682370c6e10dfe 0x12b44b446ff879e 0x261e1e584ee930b))) (q (q (w 0x1dae319876b0dc9 0x25a24c4c7650c65 0x1d6c3b2498b8956 0x185c3acc6330eb2) (w 0x1b2e36583108ecb 0x1b7a4c6c7570c31 0x1b9236fc0e3029a 0x19843b646e58e06)) (q (w 0x264631982bf131f 0x1db4352c6bf0d49 0x25a24c9c6330526 0x841dd4995829a) (w 0xb7c15d4997877e 0x266e1f689969333 0x26761dd89970685 0x13da4cfc3cf0b49))))))) (q (q (q (q (q (q (w 0x211441a49a188fe 0xe7c1cd84f6908b 0x212e42586329347 0xc424d2c5270a21) (w 0x1cb430b46c58d8a 0x7c1e0472d8b42 0x6a41b38562934f 0x26ae1ba899c9353)) (q (w 0xc424d6c31912b2 0x78442846c98d92 0x145c0c9853490a3 0x1c0c37a41938a22) (w 0x1c0e4c786328deb 0xdf24c7c0d90871 0x26be2af855d00ae 0x127a381c7030575))) (q (q (w 0x13f24b5c63312d6 0x206a4d8c4fb085a 0x79c0e6481b8646 0x14dc2d849b38582) (w 0x20d631e8834936b 0x25ca41fc63d107d 0x134c4c549738986 0x260626989809317)) (q (w 0x1d2a412c63b1049 0x118436f474b8c7e 0x219e32088668dbf 0x2329c6530001) (w 0x193400046558caa 0x193e32780008c9b 0x582000c6510001 0x19ec0b046518cf2)))) (q (q (q (w 0x19ee33e81608cf3 0x58233ec67f02c1 0x1b0c18841618d02 0xc4636383108cff) (w 0x18ca340c76d0c65 0x1d6c33746338ed2 0x19c635f86708cdf 0x1b3235fc7530e0d)) (q (w 0x1d4c33446c38ea6 0x1a163a986848cd3 0x1932345c7530d15 0x1d5433c464d8eaa) (w 0x19fe3aa867e8cf3 0x19ea327c7450c9d 0x1d14362467b8e8a 0x639480008d8b))) (q (q (w 0xc4233ec7290cf9 0x1be432943118e52 0x1b1e37c86c88ca7 0x1a4233bc6b30ced) (w 0x1acc34e46918d66 0x195635986548d3b 0x2082359c63b10d5 0x18e44c546c98c7a)) (q (w 0x1be618d83ba8d9b 0x7c40b185470b6d 0x1ca64a687078b2a 0x17fa3a2c1171331) (w 0x1d1c2d1861905fa 0x262441b865d115a 0xb6c18447538c66 0x1d6e1cf85b48eab))))) (q (q (q (q (w 0x199a3b4c34d0ccd 0x73a3b6c52b0a5a 0x20dc35a482180a6 0x262e42585a490d7) (w 0xdfa4ccc5891299 0xf041dd89b780a2 0x16dc0f885949373 0x7d42c949bb8b62)) (q (w 0xb9c32b49bd8c52 0x2706435830c937f 0x13ea385c6550e15 0x131c1fa89c382ae) (w 0x271e02781ce938b 0x2726186882d0c05 0x16d42d8821f0a4a 0x262e2b5898a9397))) (q (q (w 0xc224e6c7590c35 0x15ac3b2486b90d6 0x17042a68616939f 0xf022a6c8ad093a) (w 0x274602880030686 0x27564ce89d386fe 0x186c3a285bd093d 0x275e17a86288e8b)) (q (w 0x224ecc1eb0b2d 0xc741b449db803e 0x195438b431d864a 0x27762bf89ae864b) (w 0x1c962bc86c70e49 0x1c2c28249df83c6 0x154c49786e28e17 0xdac1918503088a)))) (q (q (q (w 0x237c37646e3881e 0x237e2e58503106a 0x42a4f0c06b10bd 0x15d43334037806e) (w 0x26f431245778aee 0x1d824f1c5db137b 0x45c3a249e585ba 0xa0c31547458962)) (q (w 0x25b61b5896c8507 0xc624f3c3930ab9 0x1c9a4f4c4cb099a 0x10b44b249eb8cae) (w 0xc224f6c93712cb 0xf144a649ef829a 0x27ce2b5861693e3 0x25322bcc7230af1))) (q (q (w 0xd4c2d849f58bda 0xd742d949f786ae 0xe1c1d549f98b6a 0x3432a49fb8716) (w 0x27f61d783ab007e 0x97a4ffc2af02c1 0xbdc0b4428d851a 0x1c2638485049403)) (q (w 0x2142501c3970145 0x149c2d085a7071e 0x281632b871690a3 0xeb24f9c5cb13e5) (w 0xbcc0e74a0786ce 0x9ec1334a0985a6 0x283616982cf1417 0x283e1ad836110e5)))))) (q (q (q (q (q (w 0xb3a508c6b50619 0x28560e58a138242 0x285e07980ef0011 0x111250cc95d09f5) (w 0x8c41834a1b8646 0x175c2ea8577055e 0x13e250ec61d0c36 0x21fa50fca1908ee)) (q (w 0x14e42834a21941e 0x288e2bf8873135e 0x43408780bb01bd 0x37e48f83088177) (w 0xe7c4ec491f9072 0x6e24ecc55d0ace 0x13b2512c67b0d1a 0x1624312483b9076))) (q (q (w 0x28a62c0855c944f 0xc62515c53d0631 0xc6223cc48308f2 0x2072241c495091a) (w 0x16c2246c42d0732 0x237431544958b02 0xb74184481d8b0e 0x28b616e830a91bb)) (q (w 0x28be2c382f30c55 0x28c62ee82ef0c51 0xb2c16780c704cd 0x194434581b69467) (w 0x1d9c39d85c0946b 0x28e6018810c946f 0x159251dc1e50485 0x2574439456586ce)))) (q (q (q (w 0x286e2078a1a947b 0x286a24ac95d0929 0x1cec3b3476b8ed6 0x290611f85b8947f) (w 0x282521c1f50c51 0x162c3134a4580c2 0x1be61b386f8948f 0x26723a2c2df0e89)) (q (w 0x22524c3bb06aa 0x293603f8a4b80f6 0x1b4645886d106e5 0x17042e382710bb1) (w 0x29462ed8318949f 0xc62529c23f0b69 0x30c16649e393c6 0x9400d810a94ab))) (q (q (w 0x9442e14a578686 0x5419545d38ba6 0x24da195c447088a 0x296e18c8a598b0a) (w 0x28a252ec04f077d 0x3540664a2986ea 0x8b4118865694bf 0x14b40b7851294c3)) (q (w 0x298e14585fe8a5b 0x1d32532c31b0a21 0xdd44134a678726 0x29a61ca85b0904f) (w 0x2432535c3750775 0xfa44a4490d87c6 0x26ae18989aa9293 0x15fc50789650631))))) (q (q (q (q (w 0x224c4db83c094db 0xc5c24b4337866e 0xcb44dc49b78626 0x1c1e1ca870694df) (w 0x2532534ca691375 0x15a42ae47078e0e 0xd3e1a7851094e3 0x24da539c33b0785)) (q (w 0x164a53ac3170b12 0x167c1864a77862e 0x20ac35a84ef0c06 0x216c3b388370e02) (w 0x29e619883c08b3f 0x111253dc40f088d 0x172c4504a7d881e 0x7420b84549143))) (q (q (w 0xaf2463c8c7000a 0x225c52d46ad8d5a 0x29fe1aa89b894b7 0xc4c1aa8a0f1371) (w 0x97c34e86ca9503 0x1282541c2710d3b 0x123c44b4a85910e 0xaf2543c4fd09f6)) (q (w 0xf844a94a898cc2 0x2a3630585b09517 0x189a547c5890c4a 0x45c24f4a9183e2) (w 0x2a5645785fe9527 0x2a5e328868b0375 0x34254cc1c5059d 0x4042118275015e)))) (q (q (q (w 0x4a424f819503be 0x221c184830b0256 0x1c1437d86bd0ce2 0xac43e840af85b6) (w 0x4060e382d281a3 0x77e29785310aed 0x9d615582e30611 0xb8c18482770c35)) (q (w 0x884111865084ef 0x131c26183188847 0x58254ec4f71537 0x20a254fc2210446) (w 0x9ec1694aa186ea 0xbd43154aa3859e 0x2a9e03e821a954b 0xb3a554c23d0431))) (q (q (w 0x16bc10d4aab838e 0x62c10e451d8a3a 0x9ec3144aad908e 0x86c482821c955f) (w 0x2ac611e821a920b 0x1272450c2dd1141 0xdf2444c4eb1112 0x2ace2b3855f072a)) (q (w 0x255255ac3ef09f5 0x25561df83c10726 0x2ade17a811f0271 0x151a55cc0810435) (w 0x146c1ab899d0bd2 0x89c29389c89577 0x1486290818a9393 0x2af609d80bd027d)))))))) (q (q (q (q (q (q (q (w 0x85a55fc19f0315 0x31c1654ac182fe 0x7b42da4ac3859e 0x22bc243878e958b) (w 0xba43cc4ac78546 0x2b2e12c85c29593 0x99a566c3e90775 0x8dc46b4acf84fe)) (q (w 0x1bb44024ad182c6 0x2b561c8840295a7 0x22451c8a30619 0x75c47a4ad78186) (w 0x2b6e0e28a0c95b3 0xa42451c2a31145 0x5141854add84b2 0x34c0844adf85b6))) (q (q (w 0x2b1e56387c895c3 0x89440083f10ef5 0xd640834ae3844e 0x2b9e18d851695cb) (w 0x1582574c5030b81 0x1a2c32845618a0e 0x2bb634c820495d7 0x2bbe14881fd0571)) (q (w 0x165a478c8f10bfd 0x1ce42e34af183ea 0x2bd61128a2c95e7 0x24e2504ca090599) (w 0xd5c1e049398662 0x21d24ddc3e91376 0x130c4ac4875878a 0x299c27d4af789fa)))) (q (q (q (w 0x2bee281855495f3 0x225a545ca8b150d 0xd5c1a14afd865e 0x2c0628185c295ff) (w 0x159a581c53d0b61 0x1dca582c55f072a 0x2c263d98b0780e2 0x1e821e9c3d30b4d)) (q (w 0x160c2af4b0b85d2 0x13f409684d0961b 0x190c37f4b0f89ee 0x157c57882ce8dff) (w 0x24ec3404af1960a 0x1a3a588c2dd1277 0x2c560db8b138ca6 0x86410b804d13b5))) (q (q (w 0x2c5e13382c893b7 0x2c661678ac313b5 0x10cc2f24b1b837a 0x2aca58ec62b0c4e) (w 0xbcc5194b1f924e 0x1a8635085e49643 0x2c8e10e81bf1209 0x157a592c58b15a1)) (q (w 0xb3a593c1bf0b0e 0x178a499c1bd1266 0x12b43d545e38d42 0x25742db46a18956) (w 0x52c1ee874a8f57 0x1d2e2bf85b28297 0x2032594c36b0755 0x2cae2e585cf0eda))))) (q (q (q (q (w 0x2cb627c895f09a1 0x1f2a370c6e114f5 0xe7c2c94b2f8a06 0x2cce0e38ab29663) (w 0x134259ac5090a45 0x1cc259bc313062a 0x2cdc4b146a18d42 0x2ce62b587ba8e63)) (q (w 0x2cc63138b310c51 0x2cee10b81c711d1 0x5a459ec17d154d 0x2cfe0de81c50012) (w 0x2d0603e80790011 0x1eea59fcb3f0432 0xeb40d4836b0ac6 0x2d0e3d68071040e))) (q (q (w 0xfd61fa83fb0631 0x2d1600e80230435 0x2d1e11d823702d1 0x27a41cc8897099d) (w 0xe2c3b44b498866 0x16840ee819504e6 0x18dc2d186190c2e 0x2d2e1e784ec8ed3)) (q (w 0x2d3610d804f03a1 0x89c5a7c5270b45 0x8fc120816896a3 0x2d56019810696a7) (w 0x1b5e22286d70755 0x9b613680b30519 0xa0e2bf82831245 0xa363138b490c55)))) (q (q (q (w 0x2d0a5a4c5370b65 0x1bec34c86d5140e 0x53c32384ed0e0a 0x87c11b87ad1612) (w 0xfe43db8863078a 0xff43b983e90f66 0x162c31584a513f2 0x281c0f689f8940f)) (q (w 0x20743dd4a078b16 0x191c1cc86930366 0xb543db840315aa 0x1e640a282f30f62) (w 0x1dcc1128b0905f2 0x100e2c58a07051a 0x2b7c35a889f106d 0x257431285db117a))) (q (q (w 0x1ec41128403112e 0xbe43cc877305e6 0x100e2c58a07051a 0x79c5868519042d) (w 0x2b4414681ed0b66 0x225c312895d0bb6 0x162c20187ad140e 0x216c36d83ac8a33)) (q (w 0x862349c4db06d6 0x14643dd869300d6 0x257431285db117a 0x1ecc0f383c5112e) (w 0xa340f684030f5a 0x13b2201c58b140e 0x146642d8701095a 0x100c43187b70c8e)))))) (q (q (q (q (q (w 0x1e643b98145078a 0x162c503828d05f2 0x13b405789688807 0x191c057c4ad022e) (w 0x100c1f688630f6e 0x1e641e28773028a 0xa3417987b105f2 0x2ba201c58b140e)) (q (w 0x218c3db8647028e 0x1ec43cc840307fe 0x281c14682f305f2 0x189a057c58b078a) (w 0x171a201c5dd05de 0x93432387670e76 0x1ed44678287081e 0x10d42f387b90bd2))) (q (q (w 0x49c26f8863099e 0x133c44b87b6899f 0x16dc29e89e90f32 0x28c41cf82ef0bba) (w 0x1832267c4030afe 0x265240ec5a9091a 0x265626f88630c8e 0xc6454086e30f65)) (q (w 0x1ee43068457085a 0x17742f485e70f6a 0x1832503c4df10c6 0x281c3db8897091e) (w 0x1eec40e84cf0b56 0x100c1cf85690afe 0x1832267c5dd1462 0x14fc2d8881d8c3e)))) (q (q (q (w 0x225c45d848f1463 0x1e1a45dc5990c1e 0x16c42c48483132a 0x129429f8457091a) (w 0x22a24cac8bb0f6e 0x13b448687051612 0x53c0b986470bb6 0x2d1c3b987ad0c1a)) (q (w 0x1ebc29f821f16a6 0x20742d948a9878a 0x1ee44ca8a311152 0x218c3db85eb0bce) (w 0x207629f84a51176 0x43c18c84370c51 0x1e1c1fe82f50062 0x51c0a687730f32))) (q (q (w 0x64a454c141029e 0x1d0438a8a4f087a 0x107c22e83110d8e 0x22a4276883d070e) (w 0x24bc39c86fb0aa6 0x18cc4c488370e22 0x17d42cc860f0c8e 0x16cc1cd8569078a)) (q (w 0x1d2c3dd88cf0b6e 0x13542f387b90a7e 0x183221ec5e90f6a 0x1edc4ae87158bb6) (w 0x10f629f85b7087a 0x2b9a454c95d09ed 0xc6431983650e22 0x21cc2d888cf0b12))))) (q (q (q (q (w 0xc8c36f8786932b 0x2a943d9815d0176 0x26541e285ad121a 0x22a443187b70c8e) (w 0x1eb430681730bb6 0x10f45a98b470342 0x17ac3d7881d0a7e 0x179c3dc85e90f6a)) (q (w 0xa8c323886a8177 0x1e1c43187b7028e 0xbd424189530f32 0x1894314858905aa) (w 0x17ac3d780bb0c0e 0x28fc2e140bb903a 0x2ec0b4415d919e 0x2d1c0e640bb899e))) (q (q (w 0x157c2ae874b00ae 0x1ee412c815d0afe 0x17ac49285e70f5e 0x1ec42e4853f02ca) (w 0x137c43186470176 0x22a20aec53f0c1a 0x1edc45d860d0bb6 0x171a0aec53f02ba)) (q (w 0x1774306443d881e 0x233c2bf8626899f 0x1cec15d85c705aa 0x2a4c37b86f10cc2) (w 0x27a43cc840f022e 0x101c57946df894a 0xc6432384391312 0x189446782810b12)))) (q (q (q (w 0x135436f89230c52 0x13dc2d486248503 0x96414087b7112e 0x17ac2f487af0f6a) (w 0x179c3dc84cf0a7a 0x1ec40ae81690bba 0x225c513415d8176 0x51c4b4428192a6)) (q (w 0x1e6425684078c8e 0x199a21cc62f05ee 0x14440d782ad0642 0x1ad438885550612) (w 0x18cc4b4838b0e36 0x191c41e8989106e 0xbdc46787990286 0x1e1c20d862905aa))) (q (q (w 0x11e424183190f6a 0x115c21c85690b12 0x1edc431826b0a4a 0x248c3dd853d0502) (w 0xab629b87b90c16 0x12944f484070f31 0xa0443187b7055a 0x14fc29e860b02d2)) (q (w 0x57422b80bb0f62 0xab631185b08503 0x162450389530f6d 0x21cc3dd86270ad2) (w 0xab624682ad0bba 0x574156881d02d1 0x191c45142ad8502 0x1dcc3d6814f02e6))))))) (q (q (q (q (q (q (w 0x87c5a98b4701c6 0x17ac3dc85b70f5e 0x1ed43c387b70bce 0x162423c848312a6) (w 0x13ba203c6070c4a 0x1edc0a786471132 0xb54486895d113e 0xf1422b828d12ca)) (q (w 0x2d4c2d6877306b6 0x1eba21cc407043e 0xc2415184cf8bd6 0x53427787050d7a) (w 0x176c31482d50c8e 0xc643c388630f6e 0x16cc2c4848312a6 0xd6c1e284570872))) (q (q (w 0xab4140815d080e 0x101e2ee86248503 0x38c12c82a31325 0x218c2f586470f5e) (w 0x254c3da87870f6e 0x101c2c484790906 0x1ec40ae82ad0502 0x233c3dc40bb8176)) (q (w 0xa061b584a082bb 0x1552156c3fd0631 0x1a5c10444078366 0x135602a81248873) (w 0x14de1f78081077d 0x18ba303c6471119 0x270234bc9e905f2 0x1b7e0a686470546)))) (q (q (q (w 0x1c1628188430c65 0x20763f084650f15 0x235a421c35d0a91 0x11943c7488d83ea) (w 0x1184401489988be 0x1e3244cc8990f2a 0x1e1a451c7f108de 0xc5c20248bb88de)) (q (w 0x228c3fc4995862a 0x117c3da48999132 0x17ac2f887bf1147 0xc4c36e887e940f) (w 0xfb41ff8b089463 0x68c0cf821a947f 0x26ee18989ba949f 0x2b56189837f103d))) (q (q (w 0x1b4a56fc53f11d1 0x53c3db46918d22 0x12c03446d38ee6 0x2d0e4a884fc95e7) (w 0xc625abc0d7021d 0x10ec4644b598bbe 0x926064824896b7 0x28b2290c0270a41)) (q (w 0x18dc4a34a2d8c76 0x2d761f48b02928f 0x245a475c63511d5 0x136453d49178c6e) (w 0x286e26d8a1a94f7 0x9d2540c35b1501 0x190c5a542758c6a 0x2d4631e8b509697))))) (q (q (q (q (w 0x27d24f7c64713dd 0x136c3b549f58bd2 0x255621689548ed7 0x211256fc16315bd) (w 0x18d44b348458c7a 0x1cb631b872c92cf 0x9da442c63b1109 0x137436b42778c76)) (q (w 0x2cae2e68b2a8daf 0x272a3a9c6350ea5 0x19044bd49cb8c82 0x136626c8a7c92f7) (w 0x27ca53ec4d71695 0x18ec57a49f38c7a 0x2b6e0038ada95eb 0x288a4b6c4db12d9))) (q (q (w 0x18ec4f24a238626 0x2c4631d8b1093cb 0x2722371c4dd0dc5 0x18f442849c98c8a) (w 0x2d2e0f5859290a3 0x199a5afc2e91109 0x140c2894b6183c6 0x9c28f8abe96c7)) (q (w 0x15c0f581d08a3f 0xc4c2ca4b658ab6 0x1fbc191880c96cf 0x6140bd88d68fdf) (w 0x2d9e5b3854696d3 0x276a5b5c0570c95 0x12b43cc405380a6 0x157402b81cc96db)))) (q (q (q (w 0x9a414d4b6f8abe 0x2dce041800896e3 0x2dd62af8b050b2d 0x2dde40385271021) (w 0x2de6001837b0c95 0x1fea5bdca7b0fe1 0xdac2ac4b7d8b96 0x2e0618a834096ff)) (q (w 0x35406684270215 0x2e0e0e38b1881ab 0x48a5c2c0050245 0xe840344b878182) (w 0x2e2e0bd829a9713 0x16d45c6c3b50ab9 0x2e462c5862a971f 0x178e2c585e3148d))) (q (q (w 0x205a523c26102d1 0x75c51a4b938b96 0x1ac633e86b0946b 0x2b0c16780550245) (w 0x2e5e27a8a48972b 0x29ca5ccc5270bfd 0x61c2834a73810a 0x178621785e09737)) (q (w 0x8725cec5eb11f5 0xdac3dd4b9f80fa 0x2e8e03e80089743 0x74060804d0011) (w 0x2e9e1b586ec974b 0x225a2cb450011 0x1e645d4c11f0242 0x2eb62328a7a9757)))))) (q (q (q (q (q (w 0x17925d7c2f302d1 0x29de5988b1d14ee 0xa6a5d8c15d0b85 0x7c458e4bb3803a) (w 0x7c42af4bb594ee 0x2d9c4744bb796ea 0x2ee63728a7a96cf 0x1d6631a875911d5)) (q (w 0x23ae46785270a25 0x17f25ddc3230f65 0x18d42bb81df08c6 0x2efe17782cc977b) (w 0xec642d86db0761 0x1f925e0c1bd1585 0x6a410b47e586d6 0x18fc41d4bc382d6))) (q (q (w 0x2f1e31f883c978b 0xc00f81d10431 0x2f2e08b87989793 0x2bb43404bcd857e) (w 0x81401e8ad895db 0x89c1854ad98412 0x95e12b8296979f 0xae415d80410371)) (q (w 0x181c2ee88c497a3 0x2f4e3728b7a8c0f 0x2f5632286411029 0x29c05181a10489) (w 0x270615289c097af 0x12825ecc42f0931 0x7c405346ad8d5a 0x5f410d4bdb83ee)))) (q (q (q (w 0x27be15889ee97bb 0x2c624dfc2e3137d 0xf40dd4bdf83ea 0x8d411c816897c3) (w 0x12dc25986ca97c7 0x8145f082088967 0x261e235898697c3 0xb325f2c52f0d95)) (q (w 0x4c0bc4be784c6 0x2fae08f800897d3 0x2fb62d185f70c31 0xb325f7c05d0269) (w 0x184c2d14bf1823e 0xbbc0b446138bfe 0x1e44694bf385e6 0x2fd6497855491a7))) (q (q (w 0x86a5fbc4ab09d9 0xa425fcc0850306 0x19ec2bc4bfb8d4a 0x19ee1ff85b48af3) (w 0x158a544ca890d01 0x13f25fec58106ea 0x130c1fa4bff87de 0x271436e84fd09f2)) (q (w 0x300e11983d29803 0x2fde31b83dd17ed 0x1d2a602c3e10db9 0x34c07c474b8a76) (w 0x2afe00f8abe81f3 0x1762603c95909ed 0x1a1432845d9883a 0x302e29e87aa9813))))) (q (q (q (q (w 0x303650c848909f1 0xfd2607c5c91245 0x304627c84fb0916 0x2e62381c2590e05) (w 0x89c4f24c138c7a 0x145c1a58534982b 0xe7c18c4c178a26 0xa4260cc5b511b6)) (q (w 0x186a153c2a702da 0x6cc49d4c1b8956 0x30764a984fc9277 0x307e26184c712b2) (w 0x13ec27e84c712a5 0x308e2ed890c9843 0x17662e185d90b8d 0x195c35f87430a0a))) (q (q (w 0x46432945058ca2 0x6ac10241198236 0x30962bf85b48d7f 0x30624e1c3ff1385) (w 0x115c27b4c19885a 0x30a61f685b6984f 0x11d2615c89709f1 0x158a23ac67f0dce)) (q (w 0x28aa616c1e503e2 0x16362da85b70b1a 0x1634156c3f70559 0x28ae28185c68b1b) (w 0x30be2da89f90519 0x15f2618c0ed0011 0xe242be49eb93d6 0x14e41fe85b69867)))) (q (q (q (w 0x30de1138760986b 0x213261cc3670779 0x1c6c2ac484d8a4e 0x305a61dc5031312) (w 0xc6261ec6570e2e 0x2a044e94c3f8a82 0x310e4a984f89883 0x3082608c1591821)) (q (w 0x240a622c4c312ba 0x12ac3e04c47881e 0xbb417881689893 0x31360de88e89897) (w 0x1f0248ac2251229 0x7145094c4f8d9a 0x314622f86cc9427 0x2a7c363838d0c39))) (q (q (w 0x21410d4c53853a 0xbae35882ea98ab 0x1aba358c083108d 0x31c5674c578646) (w 0x2e7e0e38b9e98b3 0x2d260fa81ed1691 0x238a62dc0850439 0x99a62ec8370d6a)) (q (w 0x12ac4e64c5f817e 0x14fc12085b6939b 0x8d410c4c6187e2 0x1e22632c1bd18c7) (w 0x1e1a068c90901a2 0x5ec10d478981c6 0x26143cc4c678472 0x229e0b988a6930b))))))))) (q (q (q (q (q (q (q (q (w 0x1c12634c31b09b1 0x20f2635c1730646 0xa943bb4c6d879e 0xc241128c6f8f06) (w 0xa944354c718616 0x31ce2a085b690d7 0x1e124cfc227133d 0xba440b4c758956)) (q (w 0x1b1c54f4c778f4e 0x12e425a86ca98f3 0x1ebc43587be896b 0x21ae1558c788973) (w 0xaca628cc510f81 0xbe45c842b38d4e 0x2e460d182428d4f 0x31e63d38c250f49))) (q (q (w 0x185c30d838d13bd 0x1bbc1c284a093bf 0x31ee25489891076 0x2e1263ec0610275) (w 0x70c2af4b858006 0x3206031813698ff 0x43a63ec2f918f9 0x2af426a4c838906)) (q (w 0x2e442d844d58746 0x36409b4b918b6a 0x321e06b8104990b 0x1dc234ac6950415) (w 0x35c0844c8985b6 0x190411389c09917 0x2fc61328bf0991b 0x27a2647c1df0b4d)))) (q (q (q (w 0x3246084810506c6 0x30da649c05d0145 0x6ac1034c378c8a 0x70c2c181f8992b) (w 0x135409d4c9780c2 0x1dc326866489ab 0x193c336811c80ef 0x53c3b840b7816e)) (q (w 0x117c301411d828e 0x4da327c647054a 0x96421e4665891a 0x29a336c501087b) (w 0x204a3b8c21f00d6 0x7cc09b4c998956 0xfc42da41f385f6 0x28402e800885f7))) (q (q (w 0x2bbe12c8aee9937 0x5a264ec06b0779 0x141c4894c9f83ca 0x328e2b5872c9943) (w 0x327a652c5891369 0x5cc5b14ca78346 0x32ae2818b7e9953 0x32b63ef81b3101d)) (q (w 0x372657c14d0f0d 0x11843fd40dd817e 0x2df430d47978f2e 0x2dba3fcc7fb0ff2) (w 0x244c5bc4cb18afe 0x32ce4b388169227 0x32d63f181b31025 0x159a659ccb31029))))) (q (q (q (q (w 0x20dc4774cb78396 0x2a465488b3091df 0x29c265cc52711dd 0x14ec4744a7186ce) (w 0x323e64785a49977 0x8a6114884b07a5 0x2d3a425c0270311 0x1e143bf87810ad6)) (q (w 0x203c5c98b008f03 0x32fe5ca8566997b 0x16442c7839b17b5 0x1e0c03887ec8b23) (w 0x7de0fb8b8897b7 0x300a594c4db1651 0x191442c4b898c8a 0x135e26b898690b3))) (q (q (w 0x2fda4c3c63d169d 0x8fc64b4b4f89a6 0x178e0b385e297ef 0x3002601c3151815) (w 0x18e44e64c0182a6 0x1b8626986e0939b 0xec226ec4dd18d5 0x18d464743b189b6)) (q (w 0x28763228a1c9817 0x306a26bc63f09ad 0xbc45fb4c1b8c72 0xa0626d828097ef) (w 0x245226dc645133d 0x19044e049158c82 0x262e31b898a933f 0x27322c6c23f0b19)))) (q (q (q (w 0x18ec62944d389a6 0x205465e88089383 0x314e0f58168939b 0x73a635c16b0535) (w 0x15ac3ff4c8f83ca 0x32f60ed82b8992f 0x153637787390a99 0x1e1a5bdc0e116f5)) (q (w 0x2eec3dc4cc188ca 0x2ee65dc885a9777 0x330e27e89b10931 0x1e6a40ec81d0fad) (w 0x122c50c4cc58962 0x256453f4cc789f2 0x332626088971122 0x258427e8a7f1985))) (q (q (w 0x332e1e28cc294ff 0x22ca666c1f516e9 0x99400448b382f6 0x1f5c22f87d8999f) (w 0x21142e587c08faf 0x235a668c7bd0f72 0x4743db4b6796ce 0x201422f87fa823b)) (q (w 0x22364468b6699a7 0x23ae3de88eb0f71 0x15845b3c20f077d 0x1da62bb87688ac3) (w 0x1ef43df88450f71 0x2d365a6821699ab 0x117c4004cd782f6 0x1f8266cc8150fee)))))) (q (q (q (q (q (w 0x17343334cdb8fae 0x173c3b64cdd8b9e 0x149c490878099bf 0x248615889c88f03) (w 0x3342670c14d0f15 0xb742694cd1940e 0x33962f887b499c7 0x1ec5bc4ce788be)) (q (w 0x33a642687b896f3 0x22273c22709ce 0x2fc617a8a1317e2 0x2450a81c114ed) (w 0xb3c166826504c2 0x15a43164ceb85ea 0x2ee43da4ced96a2 0x33be16a8c369773))) (q (q (w 0x33b2678cccf0599 0x25a439585c9094a 0x33bc3d68837108a 0x339c66887ad0f72) (w 0x3344675879899db 0x51c5d58ced028e 0x2ee25d5c7bd19da 0xdec1df4bb988be)) (q (w 0xaac5b04ceb80f6 0x2d441ea8b61855e 0x1ad4395886710b2 0x33be1138837186e) (w 0x2f5c01989e918f9 0x321418c4cf38146 0x33cc1f583e513d2 0x33a2642c05d00f6)))) (q (q (q (w 0x1e6464287b3079e 0x89c0a38caf0da6 0x33b40a087ad09be 0x280409c4c8599a2) (w 0xc401989e918fa 0x119c2e6884498fb 0x89c42683d919de 0x34c0a9810499d3)) (q (w 0x1ee467487ac99db 0x31f60698c7c99df 0x1e640768cf399da 0x137c0048caf0da6) (w 0x321467781470282 0x27fc42c4c8599a2 0xb5c25383d90d8e 0x2f1c63d86b505b2))) (q (q (w 0x1f6c41b8c3712d2 0x44467387ad19d2 0x1eb24ffcbab190a 0x107436844e789ce) (w 0x6c40d984a1093e 0xf541ec86f51512 0x216c17f84e5079e 0x1ec466a8cb9109a)) (q (w 0x89c08884e70f72 0x2eac64289ff0f5a 0x78c4c3441d8f7a 0x1b2c53086570ec2) (w 0x211415782ab084a 0x1ee441b872b1972 0x2f1c4b483d507b2 0x2e2c0b444e799ce))))) (q (q (q (q (w 0x33c46188bbf05e6 0x1b46004878d04ca 0xb4a4ffc1530269 0x1e625c5c1c704ca) (w 0x2fc65f88bab828e 0x9f40a08bef1755 0x1eca5f7c26904f6 0x145419188eb1226)) (q (w 0x31ee283829b02d6 0x31ec642c0e11771 0x1ed426f86d317de 0x17c429387670e1e) (w 0x2fbe00487b917e2 0x1b4a5f8c2f519e1 0x3b45d584df19e6 0x33445f78141195e))) (q (q (w 0x2eaa20ec4e7083a 0x32143da4bef8242 0x9f4648813e990b 0x50463d826904f6) (w 0x1ed45d58caf000e 0x1d9c3878527190a 0x11c5f787b90be2 0x2fae5f58baa808f)) (q (w 0x18a447585871401 0x5ac24b89e912ca 0xa6c08480310066 0x21142e485f119da) (w 0x32bc0a087670e1e 0x1ee45d584df0da6 0x31c06080bd19ce 0x334420e80470012)))) (q (q (q (w 0x11e3df87bd09ce 0xc6c4898a751371 0xf142528c4909b2 0x216c5e389690dca) (w 0x1ed422f876b0f66 0x17c402385070f72 0x10441c6869c818f 0xb8c2a687650b86)) (q (w 0x26243fc8cd316fa 0x20dc3ab87670e76 0x139e02b8a5c883b 0x10722a6c40f1111) (w 0x11ac3f987f50a06 0x25a441d845f08ce 0x99450484df0d42 0x1fe615a82890012))) (q (q (w 0x171c1a385cf0d39 0x103c22280ad146e 0x1fec40680090a06 0x1b3425384a91932) (w 0x216c3728969178e 0x20ea34ec7670e76 0x1fd42558503083a 0x119c2358cd30fe6)) (q (w 0xa2420ec69d08be 0x103c515469d89be 0x1fe45f8869c8fe7 0x1a7606385f1056a) (w 0xd1c3b0886b0611 0x33c4207844505aa 0x1b3425384a90ff6 0x216c3728969178e))))))) (q (q (q (q (q (q (w 0x20ea3fcc8370d6a 0x334c5be84ab13be 0x1fe422f846708d6 0x20dc3ab87ad09be) (w 0x1d8410f8c788ff3 0x25a45e384ad078a 0x2fc467882d51146 0x166434e854b0ff2)) (q (w 0x1a7606385f1008e 0x10723fccb8b0011 0x250c4dc441d89be 0xf143ce823b02f6) (w 0x2efc5e3876b02d2 0x29d4132879f0f46 0x25a42528009095a 0xa2415a841d164a))) (q (q (w 0x1a7406380470ff2 0x31c3fc841d17e2 0x1e7634e8289056a 0x1e7422f846f0da1) (w 0x1fe415a8289083a 0xc2220ec0c70d3a 0x12a4595830d03ba 0x25a447788390d6a)) (q (w 0x17c420e469d906e 0x1b4650d87b2883b 0xc6c53a89b90f72 0xf1425286e509b2) (w 0x25a43e0885b178e 0x11c3da845f0d9a 0x78c24d8a888f3b 0x140c203855913d6)))) (q (q (q (w 0x326440682ab055e 0x1c6c3f18cb50d3a 0x25a425486cd1312 0x126e2f8879c880f) (w 0x2a0a3cfc9990631 0x13642e38a37068e 0x1cec42d86e5081e 0x129c2548ce50ece)) (q (w 0x1bec14484eb09de 0x1f7428180ad106e 0x17c466d486b8fb6 0x21ae00484df10d6) (w 0x29d43688c691371 0x12940238599080e 0x1bec27783c509d6 0x216c37287b5106e))) (q (q (w 0x128a203c41d0f5a 0x1924195811b06de 0x541a388b10d86 0x201c0568a7b09b2) (w 0x1ed42038009081e 0x21ac42d86f50dca 0x12a425384ef018e 0x107441b86fb09d6)) (q (w 0x32521b7cce70be2 0x1b1c54f865700d6 0xaac15783c10d96 0x1a7418d83470fde) (w 0x12a41e287e309b2 0x1b343728699094e 0x216c3408969107a 0x79c2f1434788be))))) (q (q (q (q (w 0x3392203ccb11232 0x1eb42838407068e 0xd1e023836f083a 0xeec18983951299) (w 0x31443da436f9372 0x5ec5c7821a883b 0x29d40b4837d0476 0x1a762bf855d0506)) (q (w 0xd9c34e84a50a99 0x1074592857f0aba 0x31c3da845f0f3a 0x17c42838047068e) (w 0xc5c1f1879e818f 0x8ec0bd8216868f 0x20dc35a891e883b 0x24640f38cb08a9b))) (q (q (w 0x1b4654c8cf08d87 0xd923cec27f155d 0x25a201ac541006a 0x26123f7cce71892) (w 0x21ae06380090242 0x31c435811f1309 0x2a1437d486b99ce 0x1a7422f84a509d6)) (q (w 0x2b441b385f10f6a 0x15fc20389110aba 0x141c06381110936 0x31e43580470fde) (w 0x13602a804d0c95 0x1dba02ac3b506f9 0x1eca24dc14f029a 0xd0a34ec7bb0502)))) (q (q (q (w 0x1ec1b780a306b2 0x1dac3d947ef87e2 0x1743f7886b8f72 0x50426f86d31756) (w 0x1ed422f80c7008e 0xd5457247ef8012 0x21ac1f8836f0686 0x1ed407680d308be)) (q (w 0x1fbc65786d31756 0x31c0a0804709be 0x222651c81688fdf 0x3341768415084e) (w 0x3b45fb826519e2 0x23ec671441581a6 0x101c213c7c10f62 0x21ac5bc8009082a))) (q (q (w 0x11c3f787b508be 0x1b4c65785070282 0x17c40638bab09be 0x2eac0908bea882b) (w 0xd6405e81068fdf 0xdbc004834306aa 0x109c1f88407009a 0x2ee422f886b01c2)) (q (w 0x32bc28381410f6a 0x17c43f784df0da6 0x10560638047082a 0x136404083f110bd) (w 0x1b4c3da88a310d6 0x1d9c35185f109be 0x31e02380c7082a 0x1efa20ac0811551)))))) (q (q (q (q (q (w 0x2144824427818e 0x24fc580485f8306 0x23ae2f888c890d7 0xc244188c890ef1) (w 0x1ef446f87b88ef3 0x1de631887789063 0x11fc23b847d0f3d 0xe7c394490587da)) (q (w 0x247e1b7832d129a 0x27b249fc1c70485 0x250e23f89510736 0x1af441580df0bfd) (w 0x37e31887350e5e 0x28d2475c8eb0f5d 0x18642a9804502e6 0x155412c82510a2e))) (q (q (w 0x2c0418d85690a5a 0x1ee41b7894d0a06 0x1c6439b88ad0bda 0x18043a387490e1a) (w 0x120423e87870552 0x218c318894108ae 0x172c475889f1192 0x20fa4c2c7bb0f7e)) (q (w 0x172c44f88310df2 0x309c3dc85030f7a 0x232443189850bda 0x2c0237cc7bb0f7e) (w 0x1cdc415851314c6 0x1684395872f0e1a 0x15ac3dc85270a06 0xf141f687bd0bda)))) (q (q (q (w 0x218c31887bb0df2 0x172c475889f1192 0xdd44a846f98f7e 0x25342c089508e5f) (w 0x250423e872f1126 0x20fe10f82169063 0x218c397844d0775 0x218c27b889f1192)) (q (w 0x23224c2c7c10df2 0xa9447549998bda 0x280656e87b093bf 0x157c0e3821b02d6) (w 0x25143d6855d076a 0x16842d38569043e 0x1d443a786a50cba 0x23ac31889df0bfe))) (q (q (w 0x26643dc85270a0e 0x172c37c83c507de 0xfb43de87bf0f82 0x17a444f8863130a) (w 0x241443146f99192 0x282610f830c930b 0xd9c2ac81a9042e 0x5cc18d87ad0776)) (q (w 0x1c6428989a502d6 0x1d443a386bd0e1a 0x26143de87c30a4e 0x277c2f687b90a06) (w 0x13dc27d84570282 0x23ac44f88c90c62 0x1efc3dd88630df2 0x261646488631342))))) (q (q (q (q (w 0x23545528a1702b5 0x87c3d684550f62 0x5cc18d82590ad2 0x269458085a10b4e) (w 0x1c3439b865d0a26 0x10ac2ff87470e9e 0x23ac31889bd0b92 0x277c4ac83ef078a)) (q (w 0x1be41f089511122 0x1ee429387bb0a06 0x1ef43df88c90bda 0x227c431898507da) (w 0x296a4c2c8c90bd2 0x268427b847708fa 0x37c2d049a190c6 0x18c42ae80df8ad2))) (q (q (w 0x22444ef8141078a 0x1ee429385071286 0xfb43de87bf1332 0x232437c89851342) (w 0x189250dc89f10c6 0x149c0a0863101be 0x1efc4ef89990f72 0x250c1f687bd1122)) (q (w 0x26144d083c510c6 0x37e464889f0df2 0x87c515c91b0f59 0xa542d387b102e6) (w 0x384352865d120e 0x17fc22a87510e9e 0xecc06f85c90856 0x1ee42938a1b076a)))) (q (q (q (w 0x18c43df89df1332 0x1ef44ac83c511d6 0x26144d0894307da 0x227c43186f91192) (w 0x1ed206fc8c90bd2 0x2b9c1dd442b8f12 0x1bb42e183670516 0x1d5c38687190e6e)) (q (w 0x15ac28186310c2e 0x224c1c983368df3 0x37c43183ed123e 0x225a19bc89f1192) (w 0xcdc1b78719865a 0x227c06f886307da 0x23c219bc8c90bda 0x18c42e589f30df2))) (q (q (w 0x23ac44f80df094a 0x131453746f98a4e 0x218c37c87c1112e 0x1eec44f88c901be) (w 0x1f042e58ca28df3 0xf141f084f31992 0xcdc3de85270df2 0x37c25288630f76)) (q (w 0x17b43dc87bf113e 0x28242db43379192 0x1af441585ff0a4a 0x172c30b875f0eba) (w 0x225c4fa87c10ad2 0xfb406f84a50c62 0x254443c89df0282 0x227c46489711452)))))))) (q (q (q (q (q (q (q (w 0x71c5c846f990c6 0x1ec4167855b0386 0x4c40ab888505ba 0x1f045878b370b96) (w 0x5041f680df094a 0x218c4a8887913be 0x227c4648949062a 0x83c04b88c68263)) (q (w 0xf040988c251232 0x21e437c8315065a 0x218c1f68a2912a2 0x4c64648971113e) (w 0x233237cc2591799 0x1eb40b9890f13c2 0x6a437c87b1038e 0x22b430b85690abe))) (q (q (w 0x1d2434c86610e1a 0x277c2ff87510e8e 0x27642e58a67153a 0x218c31888970f82) (w 0x23ac44f80df094a 0x1dd237cc7bd0a4e 0x1ec41868af1038e 0x1d4444282dd0d7a)) (q (w 0x2c3c2e581570bfe 0x129431887c1166e 0x50418a831301be 0x232423e84fd13be) (w 0x1af442c470d90c6 0x171407088e48e93 0x23ac4648259120e 0x157c3118b948b8b)))) (q (q (q (w 0x17143d8874f838e 0x1a9439b87490f5a 0x18c42ff87510e8e 0x37c43184c90a4e) (w 0x1a7c35a88588b8b 0x23ac0b98add1127 0x169a463c1410f7a 0xc4453085a3071a)) (q (w 0x3ec23986e90dd6 0x1cd43a887c302b6 0xd145ad84df0c62 0x173c2e680df0992) (w 0x504293870d0b8a 0x1eb404087bd0776 0x11f427e89df118e 0x1be419683c110c6))) (q (q (w 0x17b43dc83370262 0x227c46487bf12e2 0xc4435e87788623 0x1ec446387ad0102) (w 0x11f427e89df0282 0x132444f832d0782 0x1ef429386f90e1a 0xcdc09885ed0f72)) (q (w 0x218c3df88c912e2 0x224c148431181be 0x1d2438985130b76 0x5043de88eb02e6) (w 0x16ec3a787ac8b77 0x1c3426485c50622 0x13f41dd814113be 0x218c37c847d065a))))) (q (q (q (q (w 0x149c4b8889f01be 0x1ee419b81310f7a 0xc463df88c90bda 0x5cc2ddc1c70f59) (w 0x1a9448382950f62 0x1e1c15485ff0ea2 0x11542af80e1142e 0x1cb41bd83b30ad2)) (q (w 0x10a43e089d90b96 0x13cc27889591122 0x1ef42938311078a 0x17b43dc83370262) (w 0x1294431863112e2 0x23ac44f88c901be 0x37e46485e90f7e 0x28c05481ef00d1))) (q (q (w 0x4c6174891680d3 0x16c40d181e5127d 0x13e2188c5b50abe 0x71455643379536) (w 0x10a606f88368767 0x17163d9896d0f75 0x1dea318c1490f0d 0x52624d878f0292)) (q (w 0x126e06f81730d29 0x16d429f858302d1 0xe643ad45838b6e 0xe641cf894c8d2b) (w 0xe4c6168694873f 0x1bae59c87bc8dd3 0x13f237ccc971001 0x1fb2386c3fb02b2)))) (q (q (q (w 0x2eac3db47138c82 0x1cd611e8c348e5b 0x1d2606980ef020d 0x1ef23a7c57f13f1) (w 0x19423adc7b3079e 0x89c18347798556 0x20de4d287b88f87 0x225a431cbcb0575)) (q (w 0x50c3cc489388fa 0x2b243e0489f8f0e 0x23260b18cba918f 0xa0401d806f016d) (w 0x1b5444383ad093a 0xdac1e884ed0df6 0x61c553406f81be 0x1b5624084fc816f))) (q (q (w 0x2c6237cc6f91009 0x2016184821f05aa 0x1f3a443cb09040d 0x1dca475c80902e6) (w 0xc32478c799028a 0x37c4b54805900a 0x15fc146894c921f 0x111606f8444923f)) (q (w 0x13aa277c0df09dd 0x37c25044eb81be 0x127e06f849e8943 0x13b224ec0df0939) (w 0x37c27444ed81be 0x112606f844889d3 0x111a225c0df0895 0x37c251444781be)))))) (q (q (q (q (q (w 0x219e06f88668947 0xeba1d6c0df0759 0x37c1d543af81be 0x209606f88248757) (w 0x25a2331c0df0cc5 0x37c4b3493f81be 0x252606f89929287 0x1d4a41cc0df1071)) (q (w 0x37c340475381be 0x1d9e06f87668d03 0x216a4b3c0df1311 0x37c319485b81be) (w 0x25a606f89fc8c67 0x1d124b5c0df1321 0x37c4fd474581be 0x1bce06f86f2930b))) (q (q (w 0x2792195c0df0655 0x37c41e498981be 0x264606f8b10907b 0x1c124c9c0df1525) (w 0x37c51b470581be 0x52e06f814a9333 0x20ea36fc0df0dbd 0x37c422483b81be)) (q (w 0x1d9606f8764908b 0x1ab23acc0df0eb1 0x37c4cf46ad81be 0x268606f8bc6933f) (w 0x24ea4ecc0df1789 0x37c4c5493b81be 0x277e06f8c149317 0x14623b0c0df0ec1)))) (q (q (q (w 0x37c61d451981be 0x279606f8aec93c3 0x229a25cc0df0971 0x37c54448a781be) (w 0x27ee06f8c8c93eb 0x1c0a4fec0df186d 0x37c65c470381be 0x286e06f8cb29413)) (q (w 0x8a24e7c0df139d 0x37c477422981be 0x31e06f80c691df 0x11a51bc0df18b9) (w 0x37c636404781be 0x167e06f859e94bb 0x1532426c0df1099 0x37c213454d81be))) (q (q (w 0x109e37a885a81bf 0x16d44ce839513a5 0x2a3c4a94a6387da 0x2a0e4da899c94df) (w 0x1122542c2190f59 0x10ac3d744498dca 0x197e32f84468857 0x1ab2544c63b0f81)) (q (w 0x38c32f46ad822e 0x2a6600f818a9527 0x86254ec40f0895 0x1ed2553c217157e) (w 0xc8c54e4aaf8bd2 0x2b260e38cbe957f 0x1b2a568c05d026d 0x3292234c46908da))))) (q (q (q (q (w 0x306427e446d87e6 0x13b41c785a495cb 0x2b9e1ea86fb0e56 0x2b12576c9e9027d) (w 0xb5c1834ac58b16 0x6c43298161053a 0x81c0b681710356 0x2c4635e86990412)) (q (w 0x117c42d870109d1 0x123408744e98c7e 0x4fa59cc1371657 0x1d5c50e409b8136) (w 0xb7434084290d7a 0x1ec649413f8c76 0x2d6e4568966943b 0x1a02029c00700a5))) (q (q (w 0x16142b14b798d7a 0x2e2e0d9896a96fb 0x2df202ac39100a9 0x60c42a4b7d86ea) (w 0x2dce62d8b729723 0xb4a5dcc36b0759 0x103c4874bc5948e 0x28f661f8a3c978f)) (q (w 0x128a5e6c6e509b1 0x19143de4beb881e 0x2fc605d87be97df 0x28ea5fbc23b0f59) (w 0xe4c1be4c15841e 0x29402581f686fb 0x1914400404b877e 0x2b141214c2d8c8e)))) (q (q (q (w 0x100c5d78626986f 0x30542af4baf9512 0xdbc2bf8a3d0e9e 0x131444b832d0782) (w 0xfb448289410982 0x17b42f488c517aa 0x24624b8ca8912e2 0x2a2451d8a3d8a0e)) (q (w 0x28ec1078a3c9477 0xf042d8854113f2 0x225c49e89f706de 0x2f5446283ed1282) (w 0x19043f045419512 0x3840858794927b 0x4a422580cf01fa 0x1af433886a3060a))) (q (q (w 0x45c4c986f70de2 0x129432087a905b6 0xc6c43c81410992 0xd5c614821f06b2) (w 0x250444b84c51372 0x2f5446283ed1512 0x33e3da840f0f6a 0xb3c561897f0245)) (q (w 0x24f45ea88c507da 0x188c2648971019e 0x2a244a085410afe 0x2b5207ecbd5118a) (w 0x3f427381cf041e 0x15fc4dc83571852 0x131444b85410b16 0x23145ea83ed1282))))))) (q (q (q (q (q (q (w 0x2d9c0e740fd9512 0x4a60f284e706fe 0x2a2426084c5111e 0x16bc38a890c860b) (w 0x16241c98a8286b3 0x30b41ac81290626 0x289a2a0ca89060a 0x30b42c485b10c0a)) (q (w 0x4a654484f70252 0x18321acc3591511 0xf841078a4f14a2 0x30b4123824b07ce) (w 0x7942a0812906b2 0x4a607e89711512 0xf8418c84c113c5 0xf865448c2d07ce))) (q (q (w 0x150654485db10dd 0x19c62d9853f175d 0x2daa378cbf11511 0x1bde0e789c70006) (w 0x24342fa85410de1 0x1ff21f0c0fd07c2 0xdfc4ce45418c8e 0x16dc27385890a7a)) (q (w 0x3f2378c9770b6a 0x103c3fb47158c1a 0x4c192486f8c8a 0x1b9428b81930896) (w 0x1cf439f83710e22 0x202428185c10de6 0x21bc32287f7101e 0xd1405687150b92)))) (q (q (q (w 0x265c4ce8aff0012 0x139c4dc837f0636 0x131425281a90bea 0xf843788c2d09ee) (w 0x2a244b880fd0252 0xc9657e89b88327 0x30b427b84c50326 0x2a2409483e10de2)) (q (w 0x26aa094c0fd12e2 0x2d744868319136a 0xc441ac86708327 0x15741b386ad1116) (w 0x225c16a87a1124a 0x248c31384a513d2 0x2d740d481930bb6 0x15fc4b880fd0c8e))) (q (q (w 0x4a60948a8917de 0x1eb2188c6470ffd 0xf860b58359842e 0x275228bc3ed1101) (w 0x25dc2db85890a7a 0x1502338cc250b6a 0x222c18881b315f6 0x5cc32387c88de3)) (q (w 0x1bc438f8699040a 0x150411d87ad0366 0x13dc44581690622 0x177430f86211466) (w 0x16ac30685eb0bce 0x87c2b4858b0afe 0x2b140b443119512 0x1506544862b1262))))) (q (q (q (q (w 0x274448c837f0726 0x16c44ce85070a7e 0x19c41888b5d136a 0x3f44b88a890a2e) (w 0x30e207ecbef0252 0x123c616412980d6 0x1904408431197aa 0x2a2454083108a2f)) (q (w 0x11b418c431181fa 0x22041f68489133a 0x25c407e8311117a 0x18ba30fcbef1512) (w 0x16c4305853f186e 0x2a241f185890ce2 0x30b2305c0fd12e2 0x29b418c8bd50912))) (q (q (w 0xc4407e8a8906ea 0xd1c4e946218c3e 0x23145ea83ed0c42 0x187c18889711512) (w 0x19c411b80ba868f 0x182c4b88a89068e 0x3f44a9831114ce 0x19143de861f068e)) (q (w 0xc4407e8489113a 0x2312188c881068e 0x2fba1a3c3110bce 0x3f4236c95308da) (w 0xd1c54488bd0622 0x13dc2368a8881fb 0xd1e04b88488623 0xdfa188c3111179)))) (q (q (q (w 0xc5418b89d114da 0x2f545448905172e 0x11b618884fb09ee 0x12641aa834711b5) (w 0x2a245ea890508da 0x3f427d815909ee 0x29bc5f743118622 0xc4654484f70622)) (q (w 0x162423c8c411491 0x2a242a085e70afe 0x231407e8c2d18c2 0x17a433843478622) (w 0x181c1a3860d0b56 0x31842a0858b02d2 0x3f418888c5185a 0xfbc61643119512))) (q (q (w 0x18321a3c0fd07e2 0x8fc0b486070b56 0x318454483470ce2 0x11b64628c2d01fa) (w 0x141c1bf81cd1231 0x100c4ce89d10726 0x5a42f3846d16ba 0x2a24338823f047a)) (q (w 0x30b463083470622 0x23142f488c501fa 0x16245408318839b 0xc440e6842d1512) (w 0x16c2201cc2d068e 0x30b40e684030c12 0xf020e6c347118a 0x100e2da89f7012e)))))) (q (q (q (q (q (w 0x26e419680cf1279 0x21fc201857f098a 0x73407e88971502 0x2ec54483470622) (w 0x2a0443f84030b16 0xd1c18881cd112e 0xefc5ca8a8901fa 0xd5c6148305012e)) (q (w 0x100c2bf86231372 0x3f444b8a8110fe 0xc440e684c9098a 0x25e5f78a89068e) (w 0x145a067c3571371 0x1c4a07ec88112a6 0x736440809712a6 0x220432089531015))) (q (q (w 0x2a244b28a18860b 0xc4644084f509e2 0x1f443ca82591525 0x254a1a3c64101a2) (w 0x24f2201c88107e6 0x5fc0b482ef068e 0x103c36b831b0a46 0x23fa1a3c5ef1512)) (q (w 0x142431483470c82 0x13c41e284571512 0x16a42c5850b1102 0x28641b5842f0dba) (w 0x73420184f109ea 0xc44544857f01fa 0x23021a3c88107e6 0x25441a383050dc6)))) (q (q (q (w 0x15fc0e680fd0806 0x115c54483110ad2 0xeb2188c88107e6 0x1e0c5ed82250872) (w 0xc14291816b0c82 0x25c2b485a90dc6 0xc6c18887ad07fe 0xf14460840f0dae)) (q (w 0x29b407e81cd06d6 0x115c44083f31512 0x1224536850913da 0xfcc2788a8908ee) (w 0x257444040979102 0x131453a4097812e 0x22044a988bc81fb 0x7342628a8e839b))) (q (q (w 0x220445e80971512 0x73612c865e812f 0x13e204bc09717dd 0x1eb2182c4c902ae) (w 0x21fc615431190aa 0x225c2798a22868f 0x10be2c58b028807 0x43c086802301f1)) (q (w 0x90401885e9034e 0x163207cc53f0bd6 0x10e62c586970bb6 0x220429e83f90b61) (w 0x2fbc544858b117a 0x225c05784f687f3 0x2fbc5448881012e 0x103c3fa409787f2))))) (q (q (q (q (w 0x2a2404b80ba815f 0x284204bcbef117a 0x103c24f43f98852 0x11de0b380ba88db) (w 0x16ac3138ac50175 0x11e62f486710c0a 0x11e42d8858b0175 0x1266207899888f3)) (q (w 0x20ea27acb790611 0xfb41f886d3078a 0x11e41f687b7012e 0x1f643aa87a08a2f) (w 0xbe45b64541812e 0xfb42fa8bf10f6e 0x145c2528c230c52 0x15fc146447988f2))) (q (q (w 0x1186230883c8a2f 0x18162ae8391135d 0x18aa303c2371635 0x162c48c86e903ce) (w 0x187e23c87b28c17 0x18862d384290e55 0x26ba195c40f0655 0x68c2a2465f8626)) (q (w 0xdcc34881b88ce3 0xdce0df8c628373 0xfe2348c09710b5 0xa0405746d7844e) (w 0x25c4b3890f0dde 0xa0632c8966815f 0x2e6c5cf4659881e 0x1ba604b87608dc7)))) (q (q (q (w 0x245a378c6d90c65 0xac05446f396b6 0x131c640471380fa 0x28c454d8cc6898f) (w 0xb407881048e2b 0x1c7e25584ea805b 0x199239ec01d020d 0x14ec2db46658126)) (q (w 0x18c1fb80aa8e7f 0xb5425281388f43 0x4de06981368feb 0x21260b281670489) (w 0x18ca19fc021067d 0x10a44c6486f925e 0x2cc243fc56b0c6e 0x85a440c2d50b92))) (q (q (w 0x99a445c2191532 0x1244386488f8196 0x227660888970e1b 0x201236bc6450dad) (w 0x61c62d48bd838e 0x59c2ee8b309183 0x231621589488bbb 0x86c2db83b70a45)) (q (w 0x23fe5b9821c876f 0x241617787330c4d 0x18cc497836b0aad 0x130429c87aa921b) (w 0xd4c19f44c1912e 0x5fc39f821b0a46 0x15a4617433f8a76 0x23a2487c1a90aaa)))))))))) (q (q (q (q (q (w 0x1c5249ec5b317be 0xa2c60b471582aa 0x25de258888492e3 0x16c410f8525105d) (w 0xaa441c482f8b6a 0x264e15284f4931b 0x208616688210595 0x24f24dacbfb0d01)) (q (w 0x14c044493d989a 0xdac25140538432 0x271e3d987bb081e 0x33a4e8cb5b0c39) (w 0xba43ac40cf8626 0x17b4226836e93ab 0x26741c989d293db 0x274e1c983ba933b))) (q (q (w 0x116622c845d0d95 0x117635a874712f5 0x25ee1e683c90d95 0x20ea508c9511281) (w 0x27d225dc6390976 0x1ba250cc11705b6 0x289e0a28a2385b6 0x216a51dcc1909f5)) (q (w 0x1d62224c3230892 0x26457642df85be 0xb744e840998066 0x1d962e58764947b) (w 0x1de2528c57f1169 0xc2c184822b045e 0xf5c1ed88b0845f 0x29be37a8bea8ef3)))) (q (q (q (w 0x259a541c21f07f1 0x25545ff4a89812e 0xfbc27d83ef0102 0x21be4378558951f) (w 0xfe2549c2a50fc1 0x1a7c4834a99812e 0x124457c4aed8d6a 0x216a57ccbff07de)) (q (w 0x1ed422b8097179a 0xfbc535831b0902 0x1d9257dcbff0dba 0x12743df87c10a9e) (w 0x1bbc10387b5081e 0x1eec34089670d32 0x225457d84a5012e 0x2ffc2498481043e))) (q (q (w 0x2a3c3d6806b1822 0x153e57c83ef077e 0x235a547c2370f59 0x25aa46bc1630b16) (w 0x89c102496b84b2 0xcd619a8522840b 0x2b0257dc63710b5 0x2d3c3e04afd8476)) (q (w 0x64e2c081929607 0x7261bd81c90acd 0x2952501c3911405 0x54c5aa4a558182) (w 0x10064b98400969f 0x25ce61281a310e5 0x2d56264815509f5 0x71c10c819b10a9))))) (q (q (q (q (w 0x2d6e0788c308433 0x43a5aec9250abd 0x56444b86dd0066 0x4241b1874c96cf) (w 0x254084474d820a 0x14402a40958216 0x2dae08f813480ab 0x122e245849114b5)) (q (w 0x26ba04dc09f0135 0x15fc61283f705f6 0x296e2468c18813f 0x2db654487391761) (w 0x1dca443c945110d 0x1eda1e9c7bd07a6 0x23443fe4b73995e 0x251e113894691a3))) (q (q (w 0x2a6c4e281571885 0x1f0437585a296f3 0xe5c5794b9b8f7a 0x2940f481ce95e7) (w 0x7a65458890839f 0xc2a545cb010f49 0x168c3de4b0198ee 0x158e1bc8562975f)) (q (w 0x2b425d8cc490f6d 0x50439686d30242 0x2f365d8883a95a3 0x1eb25eac1c70abd) (w 0x29e44d6483f907e 0x9c473495992b2 0x136001804c94f3 0xf025edccd702d1)))) (w 0x269a1c8c3c30722 0x225a0c4c1891096 0xfb444884fb1502 0x1097))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(22,6752269527285920596103),(26,4888595568657767060404891605606545),(27,534850549461060152197859377286),(35,74962256289190918019350625),(36,6494024117452704669832),(37,586846450401634976841080094856),(38,1035945575932190859),(41,62266173752290751940788358),(42,14027415695),(52,515044717463179285298995609736),(55,2596413377755666568024655168503825),(59,2877773149089082458118),(74,7969682573058819367055),(75,129),(76,5131915148679515103442208753328265),(77,66498631664601462463430801),(79,9335137998015013716113),(87,1053959966723530778),(91,1040428282691068039),(93,139104932995244),(99,74961887142613322904313953),(103,1053970419869671625),(104,136351656902713),(106,64381867629007709475594376),(110,954862089062776981),(111,9150620989088540393569),(124,616566985314505794458559389841),(126,1139547061341659341),(128,1058448728716075162),(140,222655064268806),(142,123155772473377),(148,936862535234707471),(152,14020088508102268911645),(155,66496823744058005826723980),(159,4612231016110881308731),(164,123155504037921),(165,36574175471427282584936465),(174,15705358435),(176,222104838832168),(196,8486439136440018600103),(201,75264524660117768534352077),(220,262466865186225998015146319882),(228,1058470171138973835),(230,26599578134318276101464086),(231,4746598883509989897574609851596936),(239,37783396483989687744757812),(244,1139547610023583904),(249,5111711970866114490478215791067284),(251,130302598029450),(258,1360149213027319846),(268,1058448728514699406),(276,4722875446807444709393),(279,117277610995353480843231249),(291,131953275027600),(292,14832787611),(295,17833685210871661313736710),(299,11437247068317056942099),(310,1378133375638200343),(314,1441220608355901472),(315,14020966716625668972576),(320,70376529477682),(321,1139543212648267957),(326,1139540462124204220),(339,11437526291494759424041),(342,132505379938449),(345,118479157797546218477649944),(367,563016480049291293),(373,37478951172067865624117276),(381,1085497266461343889),(386,1139534415279661201),(392,1058448727910498350),(398,3210111814629904146450),(402,626468390562259068385643585740),(405,103375185313602399407554632),(410,8560329705973458714759),(411,1013428676837245085),(415,596756922740528242234702028969),(419,1139543211977146528),(423,13208332681419164295238),(428,96768433111086),(436,3099408829990284967942),(438,1441220603993653277),(439,74962293200719307437891782),(441,1058442131310518414),(446,121509860958346),(456,113813212414094),(463,9150670554528803823816),(469,1504246261309063238),(470,1504246261309063182),(471,1504246261309030414),(472,576504187979350030),(473,69520134529876093897367686),(475,596757225156504630374375481510),(489,111230030490289986723242032),(495,29017319088589939268976656),(496,96768432128039),(506,123709286916241),(508,70372502667296),(512,594276508710496062912792690845),(513,76473450479738445626982561),(515,76473708761182573218447534),(522,1085481321395208337),(526,1085468127255675049),(529,213308745850927),(531,2842752),(532,3383424),(533,117659959230487),(535,9335174030109359808685),(540,76473745654651475627057297),(542,1666385744035799095),(546,1540279456911474758),(547,1540279456911474710),(548,4722830402015615115286),(549,1540278906820018198),(556,1837521980254511180),(558,124528251687765581851000857),(560,4722803379867624931353),(564,1837521980254421017),(566,190221686333466),(570,36271058496239748084465688),(571,139104932995253),(572,139104932995279),(577,136903761952921),(581,9335169523212338536601),(582,14832836817),(586,8892389116998885998797),(588,70376529608791),(589,4722830383870988599310),(590,190221686292554),(591,190221686292506),(592,190221686226970),(593,190221015138330),(601,1837537373954220104),(602,1837521980522823709),(604,1116992771736436768),(605,563003285104230429),(608,9335137995815923720368),(611,68009641239055374371422353),(615,2039862),(617,68727262158908),(618,4787193422950786419182440184782988),(619,12987052816778052313120),(620,188022394642502),(621,13577312604388260962351),(622,38689574294818503111663663),(627,114363102224523),(628,544988887400505424),(629,12987084341976316444704),(630,12987084341976316379168),(631,12987084341976047943712),(634,70372771168288),(642,7504798598752546588746912274677800),(651,9335137998013873062076),(652,576514083986341917),(654,8892380109248801398926),(655,128106460790951),(656,109413622153383),(662,13208413748962376736809),(667,1013423729169260689),(672,96722330548270654896406560),(678,76472675234545006165819424),(679,8301967175609681649809),(688,584378731421040985658298343599),(689,1062978718434410635),(690,1062978719843696715),(699,37783101318056363772248104),(700,33853944816841031007174696),(705,9187564045424129376432),(710,1121528812594897041),(712,76171182140358783877128334),(719,38690090848694061414940704),(733,129205167022126),(738,1053955571093045330),(745,1666400588180938805),(748,112443752373287389384572978),(750,9335174029561348718773),(752,138555110105305),(753,1139547061341356205),(770,1062978719844016334),(771,1085470876840091821),(773,9335137998015013953709),(777,62481180045575623294736281731837919280),(783,139104932995150),(784,576522881690370096),(792,10200817681),(793,3473536),(804,213856219643910),(805,8486466158039661658246),(806,216055242899462),(807,13872496536165609562167),(808,213308745809960),(809,222652312666118),(810,224851335921670),(811,224853617901608),(812,70376529518642),(813,1896113853172211750),(814,3481969),(815,1062978719843991753),(816,3547451),(817,38690238400125903772926012),(818,537329149327595157081480634511),(819,3099395317540793450536),(820,3186967),(822,1666456662535790647),(823,3416349),(824,1117024664621465777),(827,3350817),(828,216057524879400),(829,1085497267669303441),(830,220455571390504),(831,216059672625224),(832,3539072),(833,842269349062525062),(834,3186983),(837,3186987),(840,428),(841,576519581544865806),(842,132505983885488),(843,9335151509361906786461),(844,3547439),(845,3186995),(846,1558374127755821082),(847,3383607),(848,138553498763357),(849,3449175),(850,3547447),(851,1139543211641249949),(852,3383611),(853,3416379),(854,3394534208924291514397),(855,13208332681418425950255),(856,932341341543014539),(857,1441220604195176496),(862,3547457),(863,11142099159290017587238),(864,3099395317538511470598),(865,76473450479738993235148974),(866,218258695880776),(867,222656742391880),(868,111227595520068409375907920),(869,224306009833544),(870,68725987016736),(872,6936818045462168944774),(873,15033565217),(874,1013428127618302105),(875,62126165450784),(876,3481935),(877,3514703),(878,123709622419609),(879,53330005327897),(880,38689205310397983312052246),(881,8670992134574984798343),(882,3514711),(884,4026925088),(885,131957099831405),(886,13356005721448725102666),(887,3416411),(888,2744448),(889,4722929494952654897212),(890,3514715),(891,70730646913613844503167147),(892,9298240005718076661856),(895,13577312604388730871887),(896,3514721),(897,576493741612130330),(898,576519583088295974),(899,623996742093032377856596467912),(900,222108463186019),(901,3911169165215450349574),(902,123708548259985),(903,3449191),(904,3481959),(905,62870636662092568835793031),(906,132506251927705),(908,9335065932723656450247),(909,3416427),(910,8670987647470515396778),(911,12987084357369814777888),(914,33853944816845430664527916),(916,623996742093032377856596476104),(918,15033663521),(919,8670983143871089336523),(920,1135030814645682332),(921,134702725243050),(922,1085494517279613073),(923,3383667),(924,3416435),(925,3449203),(926,65287897906425678936473735),(927,1085494517749383337),(930,114860719424489438734409757),(932,65289927079803932852248712),(933,9335137998015349260457),(934,8154379702874804502676),(935,1139543212648112304),(937,4612231017761558331496),(938,11806492700365767835677),(940,68727597662268),(941,131955220553809),(944,70372771102752),(945,3039553),(946,576529479901216860),(947,3440768),(948,4237642504136466491769222900821201007961079848),(949,576517383058546767),(950,36573880323514957748928556),(952,7674566190327541407759),(954,131953073455153),(956,1747449987371507729),(960,500937519657846347408922769385158903341104),(964,83568722632727),(971,9298122867041077305433),(974,139102986346675),(975,76473708761179823500034248),(976,72845344589573134576918664),(981,1085495068646342832),(993,11806492730052850417711),(1003,8265105217604838694970),(1010,1008919573410086987),(1015,842258351462817825),(1017,1666390692912095282),(1018,5903665253400881897533),(1020,71031291808897980798419078),(1026,96720965439677303217389600),(1037,100949475365906288218857546),(1038,9150548933144977547322),(1039,113813011112078),(1040,8633923006042299809964),(1041,9150621011627119288416),(1042,68722698223645),(1043,1058459725644046478),(1044,932357836364963985),(1045,3449209),(1046,3088705),(1047,596758433233332617566401003552),(1048,614091105937163543278098448591),(1049,119311441690777),(1050,13872496542763753201752),(1051,13208904651218371756102),(1052,576527280542253112),(1053,576514084792041504),(1054,576514084523606048),(1055,93469628833838),(1056,131951059804241),(1057,1117024664621293736),(1058,544999334170386520),(1059,96218677321870),(1060,131953543487662),(1061,1139543211977072800),(1062,4722911480553876881456),(1063,116562259992721),(1064,61147003124512628533347499552801423432),(1065,37480722275684918531293224),(1066,1058448728514674830),(1067,11142297321521979711530),(1068,1441214006924009504),(1069,3506304),(1070,1080949679992578107),(1071,70729798237272470224715911),(1072,129204092354606),(1073,1414216048928317490),(1074,11142315338119512449038),(1075,124523824041332732282142752),(1076,1396182408629731366),(1077,916151798998420677817390448690),(1078,132506722082992),(1079,576519582752784426),(1080,2629947),(1081,1139543212648366288),(1082,132502963167313),(1083,1139543212648317130),(1084,1085491219751624864),(1085,1139513522008596634),(1086,2892097),(1087,563013732679901244),(1088,9335133493862006169661),(1089,3449143),(1090,4612208486565724749856),(1091,11142914397690499817514),(1092,65288635861763617979547793),(1093,8486322025807343861928),(1094,623996742093032377855321178280),(1095,116010692018355),(1096,1139534415280070816),(1097,1139534415615697111),(1098,1139534414675706009),(1099,139103322218696),(1100,1117015867252736089),(1101,3481903),(1102,139103321661585),(1103,10470228001),(1104,4612231002364771237920),(1105,117655865139289),(1106,963870386218524806),(1107,4722830383871055749134),(1108,1085491220020134100),(1109,136345952133207),(1110,3416445),(1111,1117015865104793657),(1112,213310893555784),(1113,8670811988390934077609),(1114,1062978718233223343),(1115,1414163272303042586),(1116,1139543211977187537),(1117,83571004678233),(1118,96722736381154323641860128),(1119,968388282987126926),(1120,1040445325121503367),(1121,136355549806721),(1122,64684246648843006986608690),(1123,16912711741),(1124,9298244509318174343337),(1125,138548934582331),(1126,13208413754460270542886),(1127,15704318051),(1128,1053968771675086944),(1129,842269899086766219),(1130,932347939015483531),(1131,9335169526511208628397),(1132,134702658117778),(1133,132505715417264),(1134,11806492736649853075488),(1135,37783396483988588098945098),(1136,1040445877024571527),(1137,11806492698715896414225),(1138,972895730300797011),(1139,1053956125546889354),(1140,9298244509318241452204),(1141,8855473083357954695207),(1142,64987400504012844940984455),(1143,576527279736946744),(1144,10470162465),(1145,14228807835),(1146,1918659564040838266886),(1147,32340684347767820887670790),(1148,13872528070708245995576),(1149,16913465461),(1150,11142315338119445266446),(1151,932341341542989970),(1152,1117021357562339383),(1153,1666400589724663858),(1154,1139540460647653546),(1155,1396148323836420118),(1156,136349642858551),(1157,93469629595694),(1158,576520133112619050),(1159,896345061892883361348715372642),(1160,129207784136843),(1161,8671005666816961405067),(1162,11806461172968749006865),(1163,14020088508102268911676),(1164,1139543212648317098),(1165,1058448728581857422),(1166,139104597278781),(1167,76473708761182573486997692),(1168,36574175471422334178689049),(1169,1139544862318485724),(1170,2040035),(1171,1859767),(1172,136355885293748),(1173,7933045819780329840787),(1174,139100838338653),(1175,3481963),(1176,139104060407989),(1177,842269349196808334),(1178,7674777888649368625296),(1179,1139547061006074068),(1180,1085481323139809415),(1181,4722848401019082522671),(1182,76171219020335034714685615),(1183,576514084792107040),(1184,1085491220020134095),(1185,68727597629496),(1186,131951059410991),(1187,13577366650333239574575),(1188,576491542320398358),(1189,1080963428250878096),(1190,9150670557827942711496),(1191,128656552321179),(1192,123709622509772),(1193,136904298930380),(1194,995414828620832910),(1195,113643749973274491781316633),(1196,581901340000755290431814746247),(1197,1085491219147604166),(1198,132506252378321),(1199,123709555318944),(1200,9150598488137598763160),(1201,123709823721632),(1202,139104060383445),(1203,3408000),(1204,123624987840968476690931730),(1205,576493191587774490),(1206,576519582350196815),(1207,68725986967626),(1208,59822521210098784730594229708680224808),(1209,1139543212648169641),(1210,1135037413930541228),(1211,4612208468973270073373),(1212,132505110650929),(1213,1837530776011939919),(1214,9298244509318241820880),(1215,114363102093451),(1216,38689205310397982976507930),(1217,1139539913509298381),(1218,1504253408134668358),(1219,13577348635934797389872),(1220,68723436552224),(1221,563012083009585200),(1222,4722911482202137485337),(1223,73752592536779443454320793),(1224,68723436568618),(1225,576527276783886368),(1226,1080981022584717456),(1227,114363102478471),(1228,70376529608786),(1229,1085491219147604103),(1230,70730646945142892467445960),(1231,66524144861216),(1232,544988887132012576),(1233,130307229155533),(1234,13208413754460270772294),(1236,129758143275051),(1237,8671005660219488985293),(1238,71032878418060948539039944),(1239,1062978719843991756),(1240,123709354016928),(1241,851278747542053002),(1242,576491542320398374),(1243,1117015867454570701),(1244,1053956675907190982),(1245,9298244509316563935374),(1246,9335151511563212128460),(1247,224858516987944),(1248,517249968773450285720801596761107111223343),(1249,1085491220019650705),(1250,123708816728209),(1251,1558374127755780122),(1252,36574175471422334782791712),(1253,72846488431799447536992288),(1254,916151800548483178192161341490),(1255,4722929496602325114972),(1256,576529479028670524),(1257,995409880751382726),(1258,68727597662237),(1259,1139544860908806301),(1260,544988887400448032),(1261,792729753094414482),(1262,9335137998015013961932),(1263,563012079788089376),(1264,576519583088328746),(1265,76473745650166570851860680),(1266,576487143736950822),(1267,1062978719844114637),(1268,139103053611165),(1269,37480832969660159670714408),(1270,74962293200712161082081487),(1271,1441218407722090521),(1272,9150670557827942645841),(1273,14020088512500718198876),(1274,576493741612023834),(1275,132506990485703),(1276,132506990485680),(1277,544997681010171936),(1278,62126433886240),(1279,56825306493165181198278796),(1280,1396218142824783910),(1281,7564079388915934544008),(1282,198465338834984),(1283,12281716825),(1284,4722911480553876947000),(1285,103916064104594),(1286,842273197286178962),(1287,1139543212648243401),(1288,8892344074404871397580),(1289,846779546028187787),(1290,1058449279075721355),(1291,118207768879242),(1292,70372703944733),(1293,9298276037806114144312),(1294,62871780292669494613074056),(1295,1085491220020125856),(1296,9335137998014946812064),(1297,32438814507037),(1298,32038452888361113923944458),(1299,32438814482449),(1300,1085496717980852429),(1301,1058448728581586990),(1302,1441220604195110944),(1303,1139539913106481325),(1304,1085491218744606873),(1305,846779546498138282),(1306,18438258805648117498970122),(1307,576491541783379985),(1308,7969754636150751019153),(1309,8892344072755133939872),(1310,576529479028670523),(1311,1085491219280551951),(1312,8892393620597372199057),(1313,1139544862049927341),(1314,53199119357155448965939336),(1315,842273747646120104),(1316,8486479672687237652682),(1317,932325396946477190),(1318,113809252556943),(1319,128104850071694),(1320,9335137998013403193519),(1321,1085497266528428177),(1322,103366643605651),(1323,69521204585161304847884436),(1324,9335169523212002951373),(1325,132505983983792),(1326,4722875442959758254112),(1327,64383048328715367900954771),(1328,224857711607857),(1329,596757829582516449792287637680),(1330,1612398074985767010),(1331,121510599155912),(1332,9298244509318241714379),(1333,1058460275534569670),(1334,1139543212648243404),(1335,235851083235354),(1336,129207783759947),(1337,1040445326933483655),(1338,1139547061341618381),(1339,76473708756678421285077164),(1340,8634008563437687357575),(1341,188022394642454),(1342,12987016787981905813536),(1343,614088989947994790009343574168),(1344,1139543211440201929),(1345,97315369451552),(1346,96768432914478),(1347,1139547610023592096),(1348,416),(1349,111834272093205015187308572),(1350,9187582063123053093072),(1351,132503030833198),(1352,9335151511563211866289),(1353,1116994966062047287),(1354,7626800096939074717809861051875424),(1355,32038674276311596202786826),(1356,3758489632),(1357,123709890822301),(1358,188022327394326),(1359,222104838873135),(1360,1058459725644292241),(1361,102816485294234),(1362,1139540462862295197),(1363,8597218666330316988586),(1364,1085463728873414798),(1365,1058449279075868826),(1366,8486322025257252274310),(1367,2039894),(1368,1085463728604979342),(1369,1058470171071824010),(1370,1013430876330262673),(1371,76472675500278829288685715),(1372,932341891634348177),(1373,8597119600884155211944),(1374,8117414157133615882380),(1375,1540287703248658454),(1376,1040428282691272873),(1377,103366643761299),(1378,1139543210836074669),(1379,8265118744350733107257),(1380,8670987631525918793884),(1381,1666395640378646583),(1382,1085481323207401670),(1383,134702389682322),(1384,8265132239754171080737),(1385,896344759033901351275193958474),(1386,1053956125748215946),(1387,98416425255046),(1388,6125438744705404038538038238920710),(1389,842273197621723275),(1390,1396148323836420134),(1391,9298280541963685331113),(1392,7969714102104837243027),(1393,8265082711149895884847),(1394,8892344074954157195424),(1395,124524082295749764014538784),(1396,1666395640982986834),(1397,164380478373928),(1398,1445687919737495574),(1399,777520038636113978410867761199),(1400,76171182131347188388020378),(1401,111611974221965),(1402,11806479189566281744401),(1403,8302030247448095752349),(1404,8301967189903332810897),(1405,28723617905),(1406,1085494515534741673),(1407,1049465171377447046),(1408,792357796324418884872161329184),(1409,12987642797126538493969),(1410,129207784546474),(1411,79170139185167),(1412,113259361722383),(1413,1008892086827352125),(1414,1085496717980573866),(1415,76170628643448889009602715),(1416,1072094761824330511264897974286),(1417,164378196393990),(1418,17531121683048928624328710),(1419,56826413423925238221193362),(1420,846779546095444138),(1421,846779546095444141),(1422,1139547061005811892),(1423,1058459174412042378),(1424,9334894774494990540970),(1425,6862977020473640075402),(1426,9335169526511208620205),(1427,1139539913509036205),(1428,1504261104783188038),(1429,8154402220872941338760),(1430,9298172441827256565916),(1431,1035927977034801206),(1432,9335151511563211866284),(1433,8670987641421523443850),(1434,1053969871657287846),(1435,138553297805468),(1436,517507299247044817684809220232),(1437,623994626140594960057253593254),(1438,792729753027223687),(1439,6899893028269067485329),(1440,96217066512527),(1441,1013428127618662560),(1442,792729751819272330),(1443,132503232192687),(1444,1121528813870096557),(1445,1080994218401956011),(1446,8633913992795529773222),(1447,65289410557456870878118033),(1448,13577348635934797389871),(1449,132503232192657),(1450,1139534414742790297),(1451,7969808679346547925128),(1452,1139545409590984885),(1453,100615582834826),(1454,136905037275306),(1455,4612208486565456117789),(1456,36574027811894756190429241),(1457,1612347497450889254),(1458,130305752514731),(1459,76472860120866142702174353),(1460,74962293209700666021634215),(1461,56826413324833400558870668),(1462,128658296438834),(1463,8707921672960638042284),(1464,6863013053118949802130),(1465,15033630753),(1466,9298240006267967209642),(1467,9150639029324163661929),(1468,1121520015696437393),(1469,12618581870391742693464),(1470,1139539912234213546),(1471,1630361895557521450),(1472,1035945026109628550),(1473,1058449279075877039),(1474,10470252679),(1475,85772310077578),(1476,1657386792259280913),(1477,4722848400468722704410),(1478,8707921672962181816463),(1479,72846488553454369823391887),(1480,8670811988390866698375),(1481,1135039055613829232),(1482,914334090999971996),(1483,69521536640073127620591777),(1484,113643749955257346237980728),(1485,111230473644551595707138096),(1486,16912932981),(1487,8670811983992216232071),(1488,15704121419),(1489,788210208870621322),(1490,10403111055),(1491,13356005721448725102671),(1492,102814874558598),(1493,10469777441),(1494,1540297598852866070),(1495,13577884572536791695408),(1496,16913268829),(1497,824256599484915847),(1498,76473708756678421285077169),(1499,9298240006267967250602),(1500,1504261104783187982),(1501,126457662332999),(1502,62476251402708055010567876863376916520),(1503,1139513522210095258),(1504,846779546028318867),(1505,96768767647783),(1506,6899906536868590977178),(1507,70374918905882),(1508,70729023428980979902242951),(1509,10469466139),(1510,9298167889841399398432),(1511,11806492730052850343968),(1512,777516413555760094553181634604),(1513,15828315339213513621526),(1514,1062978719843836079),(1515,594274089419844137426158207116),(1516,9150688561780017922200),(1517,70729023460508926341406892),(1518,792729753027199111),(1520,747805852612901954708832616486),(1521,98967926202513),(1522,15053088161831360036940),(1523,846779546430816403),(1524,10847144907794660253719),(1525,190221350682650),(1526,63145794043468081231188187460934246448),(1528,139104395559032),(1529,139100906021032),(1530,1914089222441812010),(1531,132503030800430),(1532,932345739992227975),(1534,1085496716705767594),(1535,1013428677307007121),(1536,123705595469969),(1537,1121528813467541680),(1538,1013429227197423769),(1539,1013430876934668495),(1540,162181455118376),(1541,911161652310523858267926855728),(1542,1121528813467697312),(1543,1139543212648267893),(1544,123709823328401),(1545,13872496542763753201720),(1549,1711436585662947388),(1550,1121520016233693344),(1551,9187491980133442781341),(1552,1121520016233332893),(1554,1139543212648169648),(1555,123709823778905),(1556,1085495068646301872),(1559,1139543212715114672),(1561,13429788193594314154028),(1562,1085494517279621265),(1566,7261399777570449922909246547361830),(1567,1085495617529675945),(1570,9187564039927443488925),(1571,1666400589724704818),(1572,16912228445),(1573,103916399558813),(1575,138544975380512),(1577,130304208887976),(1578,932341891634348167),(1579,108202661326189092844003375),(1580,134702389682331),(1581,932341341542989959),(1583,100067639189653),(1584,1121528812259319953),(1586,842269349196734606),(1587,824254950418817166),(1589,100617260548135),(1591,1116992772810154000),(1592,792356585258722914493660520480),(1593,1085481872895901865),(1594,1134986277444886544),(1598,626446022704158281875865084041),(1599,1062978719843836077),(1601,9187397371002539376776),(1603,6678442016945168629896),(1605,7969808679346547925142),(1607,1053939631262097546),(1613,435803256654173686345998860422),(1614,936862535504150543),(1615,98967926169768),(1616,129208052473995),(1619,128105185681579),(1620,13208350699117684908079),(1621,1630361895893065770),(1622,8855491099955487432747),(1623,10201341985),(1624,76473450479738993033724076),(1627,1058470170803527819),(1630,11585046203638290464813),(1632,83571004612695),(1633,74961702814824861019668632),(1634,837755300987248698),(1637,74961702814820460288737361),(1638,76171182140359338062487722),(1639,842273747645841542),(1644,9150666047630171045977),(1646,4464639028780387893288),(1647,36574323054390371930439724),(1648,837753100084658209),(1650,1499222),(1653,1058460275534078091),(1654,5792966772361025167496),(1656,6936818045460759527558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501440,get4 s2501440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269e2f88bd90c51 0x1efa5ecc0810781 0x1fcc40446c98d92 0x59c5904bdf901e) (w 0x1eae61f87aa9643 0x236e18c88db1151 0x164e5a58b210b25 0x16da5a5c45f09d5)) (q (w 0x60414d4bef8a7e 0x89c6564bfb81e2 0x125618b8494982b 0x2372586c1c31619) (w 0x19145e748dd8c76 0x18e631c871e8c8b 0x33a263c157098d 0x18fc06340cf86ba))) (q (q (w 0x1c7e31a8956818f 0x153a4abc64315cd 0x17ac519454f82b2 0x20c61f6883095cf) (w 0x27b21cfc313073d 0x124c24549ed8bd2 0x163e2c9858e8917 0x21322c9c637139d)) (q (w 0xc5401a484d8c7a 0x3e60a980f8806b 0xcfa4e7c4c516cd 0xc54200433f8476) (w 0x2c0604b8b008803 0x184a2cfc6470b3d 0x18fc3c046138c7a 0x1e06320882e8c8f)))) (q (q (q (w 0x27022a6c6410a99 0x25c185464185fa 0x31e2fa80c68617 0x1d9231ec63d1411) (w 0x18ec51e46358c6a 0x190e3218a5c8c77 0x100201ac3fd0069 0xcc418c4401862e)) (q (w 0x20be0fa85948ecb 0x1eba4e0c08517b9 0x21f45a54a09854a 0x18a251ec7b70612) (w 0x2eec4664a5d97e6 0x1ed43df87bd0f72 0x2f3e62387be96cf 0x259c39c87c10f6a))) (q (q (w 0x29ea5f9c24d17bb 0x5ec3d646a38d46 0x30664c587c0982f 0x8943bd84610edd) (w 0x1e5a0a4c1490ec2 0x10ec27784ed0956 0x1dbe67087d888c3 0x26ba3cbc79d02d1)) (q (w 0x329c2d845978b2e 0x2c142c086050b6a 0x50409c889e8f3b 0x7ce0f981389847) (w 0x30ae3c582b10fc1 0xe02521ca430c49 0x1c044405180a2 0x109c34e4089800a))))) (q (q (q (q (w 0x12ac2c943819762 0x50409d872c884f 0x200c4118a94985b 0x1efa411c8c31002) (w 0x2a4c3e248c39412 0x1f3c15288149527 0x1ee45cc87be952b 0x30c63ce89dc9733)) (q (w 0x1ef43b982a90295 0x1ee43d787bf0f0e 0xa9446e414b8f6e 0x1ef41198772986f) (w 0x30ee0778cec9873 0x1eda61fc8330e91 0xba43f14bcd979a 0x11123cdc8cb0f36))) (q (q (w 0x314c2b348cb8646 0xe4c4d74c418aba 0x13da1c9c4ff0aba 0x2fba23ec94d08fa) (w 0x2eec22244ff8476 0x13bc1e584b2888b 0x75451244b389d6 0x13ae15d82b90082)) (q (w 0x28963c382b10f7d 0x218e3cc82db10c5 0x3725f7c2f5113d 0x37609c82cd086e) (w 0x275c06e811f167d 0x2fbc5b9889f0992 0x41206ecbe30282 0x1712621c0c3017e)))) (q (q (q (w 0x2a43da840f0102 0x1294266848d1066 0x34c52a8ab7020e 0x1cb459f82f51706) (w 0x22740188be3012e 0x23ba06ec14101ba 0x12dc2718a6117ca 0x22b435a8917060e)) (q (w 0x2a2421485d70baa 0x1ef404b87bb10fe 0x1fbc62181008bab 0xc448d807d167e) (w 0x17522ebc14117c6 0x179c39f87bf1186 0x115c33284490f72 0x43c0708b5b0f6a))) (q (q (w 0xc43e08ced1876 0x47c00387b7012e 0x1ecc0a0872d01a6 0x230c31e45d58102) (w 0x120c3dc87bd0f7e 0x115c1ce817f127a 0x2a4050821b149e 0x34c2ea810f18ce)) (q (w 0x175c3968031167e 0x3740a087b705aa 0x1d6c4c540a197c6 0x175418085b50f7a) (w 0x2043dd87b70f82 0x24c03e80790012 0x34c09c813512ea 0x1f403c87ef0012)))))) (q (q (q (q (q (w 0x50439687b702c6 0x2cac09c40939706 0x2a459f811f01a6 0x2840498be30062) (w 0x5045f180dd0e5a 0x2cb421a810e8127 0x12943ac87bf0926 0xba401887c11822)) (q (w 0x24c3e08c010f32 0x2312049c0dd0282 0xa8c26183f51686 0x2fc3d78c23098e) (w 0x1e1c1668cf1049a 0x227c08f8097000e 0x1d9a050c0050282 0x5ac15181010cb6))) (q (q (w 0x1f410b87af1752 0x7ec48d88611166 0x1bac2aa40dd856a 0x84c05488cf07fe) (w 0x1f045d482d30352 0x6740be8be30f76 0x5fc3dc89670e36 0x93404b82ed1896)) (q (w 0xa8c3b388830522 0x3740b5817b0f5e 0x25c62582ed17c6 0x1c7c3da417b8f0e) (w 0x5f63df84290e8e 0x5f221ac5cb10fd 0x179c3df82b10bda 0x233c5bf417d8f82)))) (q (q (q (w 0x5f43dc81a90f76 0x2043d989670e36 0x3740bd82170436 0x227c1768c4b17c6) (w 0x5045f78b73012e 0xfec5bc40dd8f0e 0x3fc31e417b9842 0xffc15482950f7a)) (q (w 0x640c180a90f5e 0x86c03e814102d6 0x1efa0bec7671106 0x5f43df42178c7a) (w 0x284004817b00fa 0x504509809716e6 0x5f63dc80dd0f0e 0x234c00480a116e5))) (q (q (w 0x5f606e817d016e 0x2865b980dd0141 0x174164827d0269 0x1ee2164c121038a) (w 0x3fc2f6817b042e 0x1ebc15189490856 0x1ef43c3824d04c2 0x2f8c5b98097047a)) (q (w 0x24c207fc14102fa 0x15a437587c10992 0xcd42f38cca842f 0x14943dc85a50bda) (w 0x19742aa85a3119e 0x14244b386330e36 0x6a410682170f76 0xb2400480ff0596))))) (q (q (q (q (w 0x1ef404b8b730142 0x5f410f823d17c6 0x26d2050c0dd0282 0x2e7c3d7816b0546) (w 0x2404b824d04c2 0x28545f1811f0596 0x2844308b831556 0x3743c382b503f6)) (q (w 0x1d643df40a1913e 0x2f404a84b10926 0x319459f87c10182 0x124c3df40dd82d2) (w 0x30c05f8759012a 0x6f406e84b105a6 0x5a46328b3f0f82 0x1e640b482f305aa))) (q (q (w 0x14da04ac0a10e5a 0x22d437540dd95f2 0x22b430e85690cf6 0x3044252837d12ce) (w 0x3743e082d511a6 0x1cb404a82ef012e 0x274204ac1410142 0x1bcc3de867b0ad2)) (q (w 0x2e0c3dd82e90962 0x3fc44e87c081ff 0x1cb43cc8095012e 0x59404940958142) (w 0x12c437940938142 0x1ef404b87bb01ff 0x23ea0bec7c105d2 0x259c39c85c30bce)))) (q (q (q (w 0xb2c280824d0a0e 0x7ec0be886116ea 0x273a0bec097056a 0xb2c3998a5d04fa) (w 0x83615a81fb10c2 0x6a449b85691219 0xa1439985df139e 0x8343dd8a910bba)) (q (w 0x8d411e809702fa 0x5f62a787b317c6 0x1f0404b82d501fd 0x2f8c3dd87bd05de) (w 0x1d643e040ff847a 0x2dd449287bf0962 0xbbc3e080ff10c2 0x8d45f1817d05aa))) (q (q (w 0x1e643968095047a 0x24c05082b503f6 0x243718bb6812b 0x2e0c50a8ac3047a) (w 0x3fe15a81fb10c2 0x262c48b84e50f6d 0x230c18182ff0926 0x2d5c08280e10526)) (q (w 0x1d9c01588ad1106 0x98c3d7800912ce 0x25c0a0824d04c2 0x29cc3dc417d81ae) (w 0x15542ab88cf06ce 0x259c486871b0f66 0x6a408f80090f76 0x1bac0be82cb059a))))))) (q (q (q (q (q (q (w 0x1eec3e080970f7a 0x24c6258a1301fe 0xe020bec0a1012a 0x2ea438983ff07e2) (w 0x83611e80970222 0x18c1318b450e99 0x83409a82cd0272 0x50406b817d047a)) (q (w 0x312c50980ff0142 0x16420bec093012a 0x7e45e086071746 0x2f8c0b481bd00c2) (w 0x3fc0a08a1302fa 0x3fe04a80931896 0x20e20bec0d316d5 0x172422b80f11186))) (q (q (w 0x25c143810f020a 0x8362ee81f98f7e 0x230c08280e11291 0x85e12682610f5e) (w 0x25c08f8009041a 0x312c2ee80d71426 0x83410b8bbe841b 0x35c62580970bba)) (q (w 0x4140118b9e841b 0x7ec4308ac30012 0x8f404c820d056a 0x26606b8c4b1426) (w 0x2efc5d4802b03f1 0x2e0c2ee80d704fe 0x7e65c181671662 0x27a452d803316ad)))) (q (q (q (w 0x241568712841b 0x8344eb8ab70bbe 0x284c06b809903f2 0xac52240999896) (w 0x2f0400481f980fa 0x284c04c8be302d2 0x24c04a8c4b01fe 0x1002049c1410142)) (q (w 0x25441f783f507fe 0x1d8204ac9c51686 0x124c5ff40999872 0x3fe2f687b48143) (w 0x8363df84a50eb1 0xba444b87c10bce 0x2a6c3cc88970f82 0x1f0425289d4842f))) (q (q (w 0x225c3df8a9b0f32 0x1dac52487b284ff 0x11fc2468a670f6a 0x9fc10b87b908ae) (w 0xb262f5827e850b 0x89c42b89a90939 0x2f543da87ad081e 0x18743dd85690bd2)) (q (w 0x1a6428382e90262 0x2bec37a87450f62 0x1a0433084290eae 0x1ebc3dc87bd0c6e) (w 0x1f04252827f0592 0x2a6c3cc8217112e 0x1874538849c8263 0x259c2e287570dde))))) (q (q (q (q (w 0x21e43da840f0852 0x85c28384a50bd2 0x4c404b828504fe 0x1f0454d879905d2) (w 0x15a42da4217912e 0x209410f88ad0c3a 0x50427982e912ce 0x12940988097042e)) (q (w 0x2a6c3cc88970f82 0x85e0f685e28263 0x157a13fc84d0f71 0x119422e42858a0e) (w 0x31606284188593 0x1eb21beca4f0f59 0x2eec54e43819706 0x106611d874a87f7))) (q (q (w 0x1ed204cc0970131 0x2eec41b447f938e 0x1fda261c7bd0f7e 0x89c2d244c797be) (w 0x1cec32e84c709e7 0x17bc3d687670c66 0x7c42b480971636 0x28bc0f582cb049a)) (q (w 0xf14179862b0b16 0x290c2f5892909ee 0x48a263c5f102ce 0x2b0c16785f1009a) (w 0x13242f781eb05e6 0x17ac58e4501898e 0xbcc0b385010aaf 0x161c0e182848a03)))) (q (q (q (w 0x59c2ab41c38bde 0x17c4057428585e6 0x7ac1678111094a 0xbcc26381c3050a) (w 0x91a057c5010f66 0x1efa0e1c1ef0146 0x12544a841eb9982 0x1e0c44e880283df)) (q (w 0x50c0a281470f2a 0x108c35f8650828b 0x126a142c29d0542 0x95a24ac1b100e6) (w 0x179c4d6425781ca 0x154a247c489091e 0x144a1c2c385071a 0x64a0c8c1990322))) (q (q (w 0xa2c3594193862e 0x10a449d89e50d6a 0x1f6a263c2dd0366 0x1f32280c7dd0a06) (w 0x117c41e4513965e 0x215a2c8c7bf0aaf 0x25cc12145d58366 0x279c4ee45d7984a)) (q (w 0x149c65445dd8afe 0x15fc5c685d68c0f 0xfbc0ab89b08c6f 0x19762928a648cb7) (w 0x2682332c0851721 0x19ee40a880119b2 0x20043ff88d115a5 0x73e64781ce8d7f)))))) (q (q (q (q (q (w 0x1b8e40682e90f45 0x2eba379cbf90f59 0x81c0d4855f0ad2 0x10a403586990e56) (w 0x1dd41e089b90d02 0xc4c198835d0f5a 0x15142a186711382 0x149428380970bd6)) (q (w 0x9b434d87788a87 0x164453d87f30b9a 0x1efc503849911c6 0x1eec3dc88cf0f6e) (w 0x1b9436987730f6a 0x1ce434086bd10b6 0x136224cc09712ce 0x12643d6454588be))) (q (q (w 0x151c0d18a4f14c6 0x150c2f582b515aa 0x12620d1c0030bde 0x843d6836f07da) (w 0x17ac15a81a3010a 0x1f02010c5ef0a86 0x259c39c81a3979e 0x7c5f9829a8933)) (q (w 0xfb42eb83c1003a 0x150c58685eb012e 0x8433285ef0a0e 0x26cc5fd81488b23) (w 0xf1428b854705aa 0x246431b85d71272 0x5263d68003012e 0xa444c846116f5)))) (q (q (q (w 0x151c0cf81a517f6 0x16a41ae85af171e 0x67e2838097078a 0x67c1e089351765) (w 0x1c040a48499049a 0x17ac04b885b0dca 0x17bc2838543161a 0x164436980210cca)) (q (w 0x26cc48f41498f6a 0x9345ee80031232 0xcc401380250536 0x17ac01086650292) (w 0x17bc28380970a86 0x52647d8b988043 0xb045da8b9d16d9 0x940b2829b049a))) (q (q (w 0x17ac0de88e70496 0x60c62d86650436 0x67e2f78003010a 0x576207815d0b8d) (w 0x25c4b387390f6a 0x6a44f241a58bde 0x25c14d816b0596 0x7401288e688c3)) (q (w 0x7c53c44998006 0x69412684990536 0x13cc3de401f8006 0xf140d4855f0ad2) (w 0x5ac0c0818913ca 0x1dd43d685070536 0x62604b84290e56 0x504369889517dd))))) (q (q (q (q (w 0x26cc161876115e2 0x1dd4001809705aa 0xd9c0888bea834b 0x69a24cc567059e) (w 0x69e62083c30036 0x69c2ad8b1d0345 0x6a4103806b0f6a 0x259c39c86810d32)) (q (w 0x69c24c87b4834f 0x91c3ba87ad0042 0x17ac04b885b0dea 0x69414c8261049a) (w 0x17bc283819f003e 0x1ef436487b8834b 0x7401283c1078a 0x7c2f581a50312))) (q (q (w 0x25c0cf84290e56 0x20f45e9401f8bde 0x1b4c2f5889910b6 0x941e083c507da) (w 0x25c070801d01e2 0x20f43db4189803e 0x7c1f686d3078a 0x934230419f812e)) (q (w 0x17e43b0828105aa 0x200c5718a37081e 0x67c45580970ef6 0x7c1f686d30312) (w 0x2f720cfc5eb0f6a 0x18c43b941a5812e 0xa6c12681a4834f 0xdfc2f5819b12e6)))) (q (q (q (w 0x16c40f883950486 0x6240cf89970b6e 0x7c01080030f5a 0x626523829a8043) (w 0x86c11d8c5b037a 0xc47380250306 0x7c0108665010a 0x200c4e48800803f)) (q (w 0x200c490878e8043 0x226441e867b0ffa 0xf141f883ef16e6 0x67e3d6801f012e) (w 0x200c3c782b10041 0x7742128cde8043 0x180c4f783f90c02 0x1d1c34086bd0562))) (q (q (w 0x20f449f838b0852 0x2d820d2c0970f7e 0x27f45a8859f07b2 0x6943ca8793094e) (w 0x8441e893f0716 0x2dcc04b84290e56 0xac42cf40219132 0x202c40487fd0f22)) (q (w 0x865b988990042 0xc841c685cd07bd 0x89c4268b51106a 0xe341ef41a589b2) (w 0x116c113884d16a2 0x7763c6879308c6 0x1194158863d0f79 0x1e4c0ee81a483e3)))))))) (q (q (q (q (q (q (q (w 0x1ed43dc87bf03e2 0x1cac3a3802109be 0x25c34884290dca 0xe943d6801f011a) (w 0x2264214845c8043 0x2363c3809716e6 0x2c342ad82411789 0x55c1bf8b850096)) (q (w 0x2534661801b072a 0xc4cd89390782 0x1efa00dc01f00fe 0x67c010801b011a) (w 0x15143db401b8a0e 0xc6c3df86910dca 0x7c03f83f10782 0x12e25586348043))) (q (q (w 0xe541bf857f0ff6 0x843f8894d0ad2 0xc49c89970f7e 0x8600f83f100fe) (w 0x266c38a8a0300d1 0xc1f8802102b2 0x7c00d802b00fe 0x5642a780a88043)) (q (w 0x10c43b2406987de 0xb451c8029136e 0x2a40e182450336 0x1fc015806901e2) (w 0xf64585857a811b 0x58432b86c70e4e 0x21345a8838d03c6 0x2c7420d8b010dc6)))) (q (q (q (w 0x152c413855b0632 0xcc45ca87bf039e 0x9140c6819b0052 0x10a439580f10f5a) (w 0x9cc16a884902a6 0x87c18689970ec2 0x25c34086bd0006 0x84034808d0282)) (q (w 0x6c00f807f0056 0x1a40f28b9480d3 0x87c3b082d5132e 0x2340a98141012e) (w 0x1a600d801f0042 0x265a0cdcaf3132d 0x66c0328c7f06fe 0x54c03480a503ee))) (q (q (w 0x842838003011a 0x6c00f807f0056 0x1efc113827e8037 0x6c1e280658f7a) (w 0x6e2f787ad0042 0x946338c650311 0x60c5cf800311ce 0x17ac00f807f0036)) (q (w 0x7e4c487c08037 0x111a010c8dd0f81 0x10b404d40698dca 0x28c42780d9020e) (w 0x236522806103da 0x3640c4c331092d 0x6040168a390052 0x1cb4643808d02d2))))) (q (q (q (q (w 0x1b4c03f802b0be2 0xb607885eb0282 0xd92046c00310bd 0x2dca017c331005e) (w 0x20c1d9402d805a 0x139c02c41818006 0x1ec4bf837700be 0x20ec2ce863a80b3)) (q (w 0x5944a5405f9312 0xabc2fd876880f7 0x33342af419b8556 0x13ec60284f8833f) (w 0x70e20781cc834b 0x2520e6c1170f51 0x2edc5c1409582ae 0x21e20cfc1c7033e))) (q (q (w 0x2b9427d41cf9476 0x2ffc2a78a5a83bb 0x178a0f8c1591822 0x214a121c5d7158a) (w 0x8ec1db4245871a 0x2152123c53b02fe 0x6e2011c023003a 0x12840ec803900b6)) (q (w 0x1aac377812b057a 0xf3c25d40398cde 0x4ae0e3873280b7 0x145a0dcc95509f9) (w 0x2bc59041d98e9e 0x51c28c427f837a 0xf0c02b88e68533 0xaf64df899280af)))) (q (q (q (w 0x6160c18185018d 0xc8610d851f0781 0x16da0ecc1d91849 0xcbc56643218642) (w 0xcc60c38b9e865f 0xd5c45483c10805 0x24644398a0f041e 0x2a9a1b2c315184a)) (q (w 0x17ac4a643778b56 0xd96283857f06ca 0x1b1412a840d0b8d 0x27ac39087230c92) (w 0x7840cb859b0afa 0x27941a5803f0022 0x1a0434c8b630416 0x259c39c86330e22))) (q (q (w 0x956281886f0712 0x2ca21c6c3ed0c09 0x132427c43b38de2 0xf7e0a0889f076f) (w 0xae21fcc503174d 0x1a943308add1786 0x12a4458440384b2 0x32bc3c7440d894e)) (q (w 0x1efc4d087b68863 0x118631f84ee88bb 0x125e1a38893143d 0x73a24cc5ed0f71) (w 0xfb41df41cf87da 0xd5c1f4836e894f 0xe544ad43e98a8e 0x25b430889988953)))))) (q (q (q (q (q (w 0xdac319892f0aa6 0xd3c1d944bb812e 0x2c5434683270d8a 0x1c3c1b5886f036e) (w 0x5a21a7c0970ece 0x71c55182191266 0x13be61c8a98838f 0x131419245179186)) (q (w 0xa1e2f08286864b 0xf342d3830311dd 0x25c214872b0a5e 0xabc2bb8bec8a33) (w 0x147e04b83070556 0x28c429dc1311821 0x151607184308a87 0x151e3e086b30f61))) (q (q (w 0x18822bbc0970f85 0x2ddc407457d812e 0xc7618e83ac8b23 0x65412c829d09d5) (w 0x13ae45d87be832b 0xc1a186c0970619 0x25c3004307812e 0x16ae04b86028b53)) (q (w 0x17fa2d7c0970bf9 0x25c2d245cd812e 0x168604b85a08b4b 0x18722ebc0970c2d) (w 0x25c2d145e1812e 0x17e604b86188b47 0x186a276c09709d9 0x25c18445fd812e)))) (q (q (q (w 0x169e04b85a68613 0x198a2ffc09711f1 0x25c49f4601812e 0x184604b89488c07) (w 0x10a230bc0971301 0x25c41c4429812e 0x186e04b86808c33 0x18ca30ec0970ecd)) (q (w 0x25c3b54621812e 0x18ce04b883c8c63 0x1c1231bc0970d25 0x25c4cc463f812e) (w 0x199604b883a8cc7 0x24ea1d8c0970761 0x25c4f0466f812e 0x19ee04b89e48ce3))) (q (q (w 0x229a25cc0970971 0x25c4fa4681812e 0x1a4e04b86e08d1b 0x1c0a26ec09709b9) (w 0x25c11446c9812e 0x1b8604b88ee8453 0x11a371c097146d 0x25c06f4047812e)) (q (w 0x126e04b849a81bf 0x1712378c0971009 0x25c03745c5812e 0x1c0e04b8bc680df) (w 0x25aa382c0971621 0x25c3aa4713812e 0x1c8604b8c708e3f 0x1122117c097045d))))) (q (q (q (q (w 0x25c4374449812e 0x1cce04b890c8e47 0x2d2a39fc0971179 0x25c51e4745812e) (w 0xf4e04b83d28e97 0xa023a6c0971735 0x25c50c4281812e 0x13d604b84f48eab)) (q (w 0x26323b0c0971715 0x25c2594765812e 0x1d9e04b8bcc8967 0x2a0a24ac0970929) (w 0x25c02f4769812e 0x196604b865880bf 0x13ca0a4c0970291 0x25c26344f3812e))) (q (q (w 0xa6604b8298898f 0x155a15ec0970579 0x25c12a4557812e 0xece04b83b284ab) (w 0x1f7a04bc09717d9 0x1f9435f476b90ba 0x1dd625586648d7f 0x13b23bcc5cb0b99)) (q (w 0x34454c477b878a 0x1e3e12c86108f1b 0x18ac314858916b1 0x18842818bf48c53) (w 0x1f0e3f387e90f2b 0x1f6a06dc0db0279 0x4ea3f2c7dd0c7e 0x2d8a092cabd024a)))) (q (q (q (w 0x1b94348413b8a4e 0x1fde12c815c8fe3 0x1f743ed8ca90f89 0x187439d87f68ff7) (w 0x1d042ec47f78f6a 0x1d8612c87609003 0x29ea262c4c5136d 0x2a3431748058fe2)) (q (w 0x20e610f8864906f 0xc1c41dc4290d69 0x20f62158804860f 0x17e2424caf709f1) (w 0x18aa35bc6b7115a 0xe6e17a8b550736 0x1a02429c3c509d1 0x87c11b87ad00e2))) (q (q (w 0xff61fe8a4090b7 0x9643f087d70c31 0x424070885d8c22 0x22642a281c290bf) (w 0x1ed40a0885f0ede 0x1b4a0e1c141068e 0x1dbe4fc8545847e 0xfdc529485f8b16)) (q (w 0x179418c8697023a 0x1ea208ec58b02ce 0x9641404145828a 0x186442e87d7087e) (w 0x47421b8697028a 0x1ed42c581c310be 0x1cb208ec141068e 0x5041a3858b0d2e))))))) (q (q (q (q (q (q (w 0xd1c3b7811d0b92 0x178a08ec1410b16 0x85c2dc41c385f2 0x10b4262831906c2) (w 0x1b8210bc58b091a 0x18bc0f685b30a4a 0x24a40e18145042e 0x162c0b3811d08ae)) (q (w 0x59c1798b1c823b 0x4762c5811d028b 0x85e08e8141092d 0x85c2a285ed11ad) (w 0x47614488c3023a 0x50460688b9150d 0x10e429e83fc842f 0x1cb436983478b16))) (q (q (w 0x47608e8217023a 0x176c4ae88371151 0xbe42c584c90c5e 0x1a9c21789e8842f) (w 0x129433287b685f3 0x85c08e82f9078a 0x1b220e1c1c30d4e 0x1ee208bc11705b6)) (q (w 0x5cc33d42179956 0x1c5c4b885d885f3 0xa8433e86570e82 0xb546174361853a) (w 0x16641b0876909ea 0x4742c581d30c1e 0xfde30e873b0e1e 0x222a1fec2231879)))) (q (q (q (w 0x27720b1c163037a 0x1dfa217c60b08f2 0x162c617858d10b6 0xbcc31385db0c3e) (w 0x162c1fb85030a02 0xfde283842f0bea 0x51454982d509e9 0x1ee221cc58b0bc6)) (q (w 0x474144843907ee 0x1e9208bc11707ef 0x10bc54544398a06 0x162c31385e30b92) (w 0xa9421c8360885f 0xb540f384f51232 0x1cec3dc8117085e 0xfdc12c861d0e1e))) (q (q (w 0x74c30785990a0e 0x178a08bc1c3023a 0x225c2a041d38bce 0x22ba0f3c61b0d7a) (w 0x129433281e7112e 0xa942e641e78512 0x7340f38a430b92 0x16cc4fc83c50a4a)) (q (w 0x2d240f68ac5116e 0x162c15a81d305aa 0x198408b81c3023a 0x70e30e882b0c36) (w 0x129426084ed0fb1 0x1c042e685c90c4a 0xc2435c86bb1056 0x16cc29287e11526))))) (q (q (q (q (w 0x1734416830883a7 0xf140e181d283cf 0x51416a81ed158a 0xa2408b85e70bc6) (w 0x79a08bc11d0b16 0x2fa4148411d854a 0x38440241458526 0x2d5c67687b508ae)) (q (w 0x70e01981411876 0x27a20e9c40f0b89 0x70e5b986d30386 0x79e11f80610155) (w 0x79c0b4824118e5 0x27a415680330386 0x132c0a086d316e6 0x2a040e941c38e5a))) (q (q (w 0x2dcc24287b5141e 0x1ee431887b283a7 0xc6425281d283db 0x74e39684cb099a) (w 0x29345a0873d0115 0x2ac054813300ba 0x22c5ab8b528117 0x2dcc156803303a6)) (q (w 0xc640e181410da6 0x22e39684cb099a 0x2dca054c45f0c79 0x4c2099c89f0992) (w 0x23c409981c38e1a 0x46c38941d38e5a 0x4e413e8c5e8237 0x12b430b4139859a)))) (q (q (q (w 0xfde3778a888527 0xc22198c3310011 0x22b4544442f854a 0x1e52246c9170873) (w 0x76c0dd44978ad6 0x23604680c68983 0x1316152845f0b3d 0x111a265ca4b0da5)) (q (w 0x1ed43df845f0fe2 0x14f627e8b72899b 0x1f022a0c6d70fbd 0x8722a2cc490b26) (w 0x230c36b458b80ae 0x1144062458d8f7a 0x1ebc34087b8818b 0x164e514879c88a3))) (q (q (w 0x2eb218ec31d075d 0x1b9414487870856 0x124409843af8d22 0x182e61c830a8bcb) (w 0x1b4a1d7c3af0f69 0xfdc4e346178126 0x187e496866287ef 0xb7446e81951459)) (q (w 0x87c16a81d88c4b 0x18be152830d085e 0xb544f48c0f0239 0x16cc0ec874f0a4a) (w 0x1c44310411d8afe 0x1a5e4fb894c8b67 0x1012353c1d7152d 0x22541cd84fb0e2a)))))) (q (q (q (q (q (w 0xe6e2648963113a 0x1a4235dc2ed17cd 0xc6c472473d94de 0x62a3a7c5110b8e) (w 0x69a0c5c8550432 0x2dcc10cc89f012a 0x1dbe2098a5e8ed3 0x109a3bfcc3907a5)) (q (w 0x88c4f544278b96 0x1c7a0f0c1e1044e 0x1cc32441438286 0xd242d7479d80ea) (w 0xa0a295c52b0a22 0x261436045dd8bba 0xec424e84a30076 0x103c231845b06d2))) (q (q (w 0x118622f846086d3 0xeca360c5570f7d 0xd26270840d0692 0x4221d9c5dd1861) (w 0x1386069848102aa 0x27fa299c7170a65 0x2a5450d471780c6 0x18fc147844a8f4b)) (q (w 0x1ea6281880e851f 0x2a6a3f8caed0e3d 0x55442481a50922 0x1246173876c834b) (w 0x3032247c5e9091d 0x2f245a64805988a 0x216e2f589a6906f 0x227a323c5990c8d)))) (q (q (q (w 0x50439688f101ba 0x21763cd86e881bb 0x1d2e461874b0f7d 0x1f343ee8c371021) (w 0x1c4103485f9026 0x16cc5b14071844a 0x25a44c284588b67 0x1a2430c0e50882)) (q (w 0x1d9430886910b7a 0x18f2034c2a901c6 0x25e435940e383d6 0x1efc0f58a250dc2) (w 0x1942154c4290d6a 0x1ba454c82e7055e 0x16f621486b504ea 0x1ed23b2c8fb0cb1))) (q (q (w 0x1a4437283fb87f6 0x21fe03e8ab090df 0x21400189271665 0x132443187b09127) (w 0x186c330824d0f2e 0x9343b248998536 0x17ac44c829b0ecb 0x2c7c0df85f10f6a)) (q (w 0x740c180850006 0x5945b841bf9126 0x1400e8183037e 0x23743d8401d9126) (w 0x6fe21486b50f82 0x30ac14d824d1321 0xac4b041bf837e 0xc4c19e8029013a))))) (q (q (q (q (w 0x227c42e409d8b2e 0x2744ac854f0cb6 0x2c8c5b8807b043e 0x17bc10d80050006) (w 0x21542f889270bd6 0x18c204ec183003a 0x207c3dc87b303d6 0x1e5c313889716ca)) (q (w 0x9ec3da809d113a 0xa6c2f585f111b2 0x2dc403d8165043a 0x86c00280031646) (w 0x60c00e88550bde 0xfb42d68604813b 0xd8c1aa802884f7 0x1f0219ec4fd1986))) (q (q (w 0x50410e81a9037e 0x17bc283827b067a 0x21542f585f10436 0x6fe0c1801d013a) (w 0x129c49c855b1299 0x1c54478885c867b 0x86c43f821f037e 0x740c1809d10aa)) (q (w 0x87413d833d0bba 0x17bc2838b710436 0x2154002809d0bd6 0x1ec204ec183003a) (w 0x215410d821f003e 0x151a00fc183003a 0x5ec21486b5144a 0x7c0a081a7113e)))) (q (q (q (w 0x274078821b043e 0x7e0c1801d10aa 0x258c0b482f710b5 0x4cc44f83df18ce) (w 0x21ba099c141034e 0x27407080f70bde 0x156c16a828c81ef 0xf041e186e907ce)) (q (w 0x86c10f821d01ee 0x3c400f8133004a 0xc42a8b23013a 0xaea00ec01d0306) (w 0x7ca00fc2b90082 0x3b445280c30202 0x43c676842d14da 0x230c4a1402581b2))) (q (q (w 0x29b4087404188be 0x1efc6338040813b 0x36404e87c11906 0x1b4c0188bab0f42) (w 0x8ec0a08caf09be 0x1f40128b408083 0x2eac01887a102ca 0x50465786d30476)) (q (w 0x963da804109be 0x41c5a080f31935 0x364012847b187e 0x2eac65780310f42) (w 0x50426f86d30476 0xab46398318804b 0x2eac01887a1004a 0x50411d86d3195e))))))))) (q (q (q (q (q (q (q (q (w 0xbfc15c402589be 0x186c4418661120e 0x1e52020c2590c3a 0x138c381409d84aa) (w 0x3de19183b081db 0x10ba083c50f0b85 0x18a2099c8b710e2 0x15320c1c2f713d2)) (q (w 0xe1c33241bf894a 0x1a4436d83c7075a 0x8d611a86d283e7 0x43211dc2390da5) (w 0x6c412742558056 0x198415d868d0356 0x93e17f82a10c36 0x956079814104a9))) (q (q (w 0x50412a84fd0da5 0x114212ac1410a7a 0x87c3d685ed0be2 0x28c055806b00fa) (w 0x1cb4369802b00c6 0x9540a084811066 0x120419b407d8ed2 0x5040d386d311e2)) (q (w 0x227a12ac07d06be 0xa365b9827b812a 0x1ef212ac2550056 0x120408642bb8292) (w 0x9540a0821901e6 0x504079810c866f 0x3ce19b8b7304aa 0x149c31e83030af9)))) (q (q (q (w 0x1efc22b83c50932 0x11ec15687bd090e 0x3cc03e82558da6 0xefa03ec33716e6) (w 0x50427e40f3909e 0xcde5e586c8855b 0x1e6c2f887af0f62 0x9ee13d889d012a)) (q (w 0x1e3a19ec0ef09c1 0x1efa1aac6c905fe 0x17a41a287c1027e 0x13e420284a50992) (w 0x12040a087b112be 0x69c47887150f7a 0x4dc20b427b84f6 0x4de18b8399073a))) (q (q (w 0xd163a480c918f9 0xd4c03e85ed0681 0x4de479813686bf 0x95613d825516e5) (w 0x5cc3d680791561 0x1ee43df886902d6 0x186c35285ed0bd2 0x1b4c2f887af04b2)) (q (w 0x1154070878e80f3 0x10043df8417054a 0x17c43d7872d0bd2 0x95403e800900f2) (w 0x1e613d87b106be 0xc6210ac2150f59 0x11540198413026e 0x95403c80ef0e92))))) (q (q (q (q (w 0x1cb45b9814106be 0x42203cc27b0da6 0x1f044f4898f018a 0x11ac609813f0b92) (w 0x10a4370874709c6 0x1efc02388c30a4e 0x1cb45b980d90282 0x1f42f487b90f7a)) (q (w 0x213c41987b70bda 0x1ec41f283f107d6 0x31603c8b730da6 0x4260d381a511e1) (w 0x1e603c80c507de 0x5040d386d50da5 0x4de03c82ac818b 0x22ba09fc4150f59))) (q (q (w 0x2043d642558be2 0x25345b28aa884f7 0x322c64f42ad8102 0x87411c84e7142e) (w 0x20439681410436 0x23340b58079018a 0xf0418d82ad0f7a 0x18743878081077e)) (q (w 0x1ee43df8079018a 0x3bc570421b826e 0x1f40a084cb043b 0x50410e42ad8e5a) (w 0xd7e06387b6843b 0x1eec10f85d50f5e 0x2402e8ceb014e 0x86c3d682ad043a)))) (q (q (q (w 0x1f40a0861b0d32 0x1ec43968079018a 0x86e09b87b90f7e 0xcc50e8c3f0011) (w 0x4dc396821b0626 0x1e4062807d0282 0x1efc03e835e826f 0x1ef210dc1370902)) (q (w 0x145410f852510da 0x1ac18d8681119a 0x1874387882714d6 0x1dc447e421d82e6) (w 0x5cc10e87bb0baa 0x186c34c821b0f5e 0x1ee43d881410f5a 0x121423d831900c6))) (q (q (w 0x1efc3968079018a 0x1ef210dc1370902 0x5a417b87c111be 0xc411e8235024a) (w 0x29c4aa87bb06ce 0x20455088290146 0x115c0a080590436 0xc6403187bf0f72)) (q (w 0x1e4062848508f6 0xa3409b84810e5a 0x1b5202cc079018a 0x3163b480790282) (w 0x2b82092c5cb0ea5 0x26bc1bc8009142e 0x149c09285690aba 0x141c3b4807d0282)))))) (q (q (q (q (q (w 0x1efc02c87b90e5a 0x197c4a64125818a 0x172c16e85f8826f 0x49409b87bc8437) (w 0x86c2b4850700f2 0x16421487570f82 0x1732092c7b10f7e 0xadc3b684d304aa)) (q (w 0x12ec2e1840b04a6 0x140c2b885731956 0x2a2439c871b0f76 0x2dba09bc7bf0b96) (w 0x1ef42dc823d047e 0x115c2d788450a4a 0x1b4c2838079024a 0x86c09b85690b96))) (q (q (w 0x1d1c3e087bf0eae 0x1643d987b90852 0x170a092c0c50f62 0x1ebc12c852d19ba) (w 0x15bc4d2831f0be2 0x187438785030ada 0xd041a28454826f 0xde41898009142e)) (q (w 0x1f40a0855d135e 0x154a10dc6d30e5a 0x4de281836b026e 0x1084239867f0dcd) (w 0xf241e6863d0b9a 0x1bfc4c385a10606 0x4dc3dd821b0ad2 0x141c07d843b0a4e)))) (q (q (q (w 0x10a43a3872b0f7e 0x1ee454487390e36 0x3143d881250f66 0x4de3de80590ed2) (w 0x15a449b83151299 0x1eec281836b0aa6 0x141c0458a7513ba 0x1ecc3dc8a890e36)) (q (w 0x1445f180a68437 0x1eb426a83a305ee 0x32ac2a981b30ad2 0x5043dd850306d6) (w 0x1b4c03187b30f62 0x20cc4f48a590e5a 0x86c09b847b090a 0x1ee4544871b024a))) (q (q (w 0x16403c80c50e5a 0x1a043d640518ed2 0x28c10f8be300d6 0x17406b81030156) (w 0x17b42f4805080b3 0x1e611e87ac80a3 0x29e06b82ed0269 0x704055c5f1162d)) (q (w 0xbc40be80090242 0x1f40a0816700c2 0x1b4c3968b7300a2 0x14405380aa80c3) (w 0x9043d040ab8282 0x12c5638942818b 0x1eec2b1856908ae 0x17c406287bd086a))))) (q (q (q (q (w 0x50424388330f7e 0x2dcc03081690062 0xbd43e082d50da6 0x17e2025c72d00a2) (w 0x1eec2b185690872 0x1efa081c5cb086a 0x1ef408181258bd2 0x5a45b98031018a)) (q (w 0x50439686d300c2 0x3d607a8a38818b 0x832062c0c50f81 0xc40a08ad11906) (w 0x1ee2081c6d316e6 0xd4c1998a3900b2 0x40c06c83190f5e 0x12c06287c101ea))) (q (q (w 0x5a405582d505ea 0x29c369800700c2 0x1445b9872d0242 0x12ac41140598282) (w 0x17d42e587590bda 0xd42148747024a 0x40c06c831900b2 0x1f0402580f5018a)) (q (w 0x1b4c05582d505ea 0x4840538169000e 0x5040288b730e5a 0x5cc24c403580c2) (w 0xd6c07a87af0cf6 0x12e3698b730282 0xe6461682f51831 0x1ef406c804b0632)))) (q (q (q (w 0x87c12083c51672 0x1243d687bb0146 0x6a40e281cb009e 0x29c0b48031006a) (w 0x2dcc02881410242 0xd603086d30e5a 0x29c0b480311875 0x50401a8009023e)) (q (w 0x1cb45b9805100fa 0x1dba01ac0610da6 0xc418c816904c6 0x47c07780d3169e) (w 0x18c0048833187e 0x1b4c030803500ba 0x1f40a08b730e5a 0x4c427c403580a2))) (q (q (w 0xd424081410e1a 0x23c419e80088093 0x86401a807d0092 0x2ffc4784049806a) (w 0x5043b481a50902 0x2274478404b806a 0x13e40e188f0809f 0xd40a087690902)) (q (w 0x6a444387ac80b3 0x186c5068adb0d32 0x48438a80950be2 0xd4028876900b2) (w 0x1e0258049000e 0xa140d5828b0571 0xbfc382879d0ca2 0x1a6418182a1053a))))))) (q (q (q (q (q (q (w 0x12622f8602806b 0x12e31988750dc1 0x3e00780110c7d 0x1eb2028c1bd0f59) (w 0x16fc14b40599266 0x180a02ec17318ae 0xf144e54061837e 0x1f637887ac80c7)) (q (w 0x1ec2051c1c70f59 0x34430840a78e7e 0x3160f687b48157 0x65206cc4ff0f59) (w 0xa0c0b440ef85fa 0x40e08f86ba81eb 0x1ef2092c21f0095 0x4d63df88c30b3e))) (q (q (w 0x17e5d8805f0f81 0x18ca09bc23702c5 0xc0415c416387b2 0x230c054417d84b2) (w 0x108c2de41958f7e 0x1eec20784ba837b 0x6fe3da88cf0f82 0x1aac21486b50c49)) (q (w 0x70e4ef81c19512 0x12e2053cc37014d 0x8cc63741c785ba 0x5120e5c30b0612) (w 0x71c3e041ed9812 0x82c60a8208838f 0x50e15881428417 0x1ed2106c4670d95)))) (q (q (q (w 0x250c3f14095812a 0x26e210cc7e11526 0x20b42d7421b93a6 0x16c410f8525145a) (w 0x16ba10ec5cb0b6a 0x1af44158a2d12f2 0x15a42fc875f0eba 0x8762e582dd043a)) (q (w 0x8ce11983dd10cd 0x8d626481571569 0x8de1e384b709d9 0xb6416b823103d9) (w 0x90611b8458847f 0x12ca11fc23f085d 0x8dc26b86cb08ce 0x6be0d782b884a7))) (q (q (w 0x5040d28ab5034d 0xa2e39987c284ab 0xeca146c83b0c5d 0xb6c35642ad8a0e) (w 0x119c42842f7895a 0xf3c3218a7d09ae 0xc7e2c587ac8627 0x267c15289fb047d)) (q (w 0x1ad440487cb04b2 0x8fe30e88830852 0x14aa046c08d0f59 0x30cc39143338a06) (w 0x1d0c2ec82b70aaa 0xb5c16c86570e4e 0x16ca19ec61d0e76 0x2a6419e8197031e))))) (q (q (q (q (w 0x30921a2c50309ea 0x15fc374821f071a 0x42e36e810a86a7 0x5dc2fd80130891) (w 0x140c191863f0a22 0x236c18a862882ef 0x9121adc5890992 0xbf44c385a703c6)) (q (w 0x91629382ab055e 0xac615887930f22 0xd8e2458155076d 0x9143b5436b8f46) (w 0x152c158836b06c6 0xd8e35b83088563 0xc6210ecc270439 0x27c21b5c84f117e))) (q (q (w 0xde606384611272 0x15fc43983571299 0xe1e44e80d086af 0x129a1c6c897180d) (w 0xe661f689bb0e0e 0x66a11ec23d05f5 0x21421cec46308b6 0x1462187c30f0716)) (q (w 0xe8e00387b508c6 0xf1431e83030b4d 0x13241db84fb08ae 0xc321d8c5270282) (w 0x5a2118c2a10462 0x7621b9c37318ce 0x1b0c48c8cb103ca 0xf260e0881283cb)))) (q (q (q (w 0xaca1e6c9911019 0x1e2a159c67908d2 0xd9c33843d980d2 0xf54187866487bb) (w 0x58e2358162861f 0x2061f880810641 0x23da190c4970139 0x96c12883210652)) (q (w 0x1fec14b87e50a52 0x1f743e287db02e6 0xc8630e870f1106 0xc3e214872b061d) (w 0xf7e073870b0879 0x1c221f2c8fb0a89 0x1ef21f3c43d0232 0x1b021f5c7731606))) (q (q (w 0x2ec433244018eb6 0x21ac3f644058eb6 0x41c2e644158fce 0x41e12c85cb15ba) (w 0x96448380e10e9d 0x1c3c30d86a5119e 0x1a220bc61d0e76 0x2c24340406988ca)) (q (w 0x23ec5654421928a 0x10b63d887b9119e 0x10b221cc5690ac9 0x4c2216c61d0e76) (w 0x10ee4028c0d0e62 0x64e1f681931839 0x1ed440e83d90fc1 0x21604287ac87b3)))))) (q (q (q (q (q (w 0x21a0c3c1870f59 0x7143d6408783f6 0x84e10987ac838b 0x1eb2108c2110f59) (w 0x83c3d640838106 0x5fe0bf87ac841f 0x1eb211cc2390f59 0x211c3d6445191aa)) (q (w 0x11a628e87ac88cb 0x1eb2239caad0f59 0x2b6c3d6447b9572 0x121656087ac8903) (w 0x1eb2243cb250f59 0x2cec3d6448b9632 0x12de5a387ac8933 0x1eb225dc9db0f59))) (q (q (w 0x14dc3d644cb9666 0x13865b487ac89ab 0x1eb2273c8370f59 0x7ec5eb44ed9782) (w 0x143e35887ac89ff 0x1eb228acc5b0f59 0x7ec20345198ac2 0x107620e87ac880f)) (q (w 0x79228ec6d10f59 0x1fe43d641e583f6 0x2de05b87ac8a6f 0x1eb229ec7350f59) (w 0x7ec37b4545954e 0x153656487ac8a8f 0x1eb22a7caab0f59 0x7ec41041018202)))) (q (q (q (w 0x14e02987ac8aab 0x1eb22b0cbd50f59 0xcfc3d64563964e 0x7260e487ac867f) (w 0x1eb22b2c88b0f59 0x2bf43d6457d94a2 0x162e46087ac8b13 0x1eb22cbcbdb0f59)) (q (w 0x23fc3d640938126 0x169e5a087ac8b43 0x1eb20fcc1f90f59 0x2f8c3d645ad967a) (w 0x4ae09587ac8b5f 0x90a123c2470f59 0x6043d641fb83f6 0x67e0cf87ac8303))) (q (q (w 0x1eb2121cc550f59 0x9fc3d640238046 0xd961b287ac84ff 0x1eb21bbc3770f59) (w 0x6143d644038806 0x16ce34187ac830b 0x1eb209bc1370f59 0x2d343d643318662)) (q (w 0x16fe30b87ac8b7b 0x1eb20c5c18b0f59 0x29c3d640dd81ba 0x8ee11d87ac814f) (w 0x1eb22eec87f0f59 0x943d6401d803a 0x106620c87ac804b 0x1eb2040c0810f59))))) (q (q (q (q (w 0x2f643d6437386e6 0x8f611e87ac8c0b 0x82230bc0070f69 0x16a2047c091011e) (w 0x250a048c4030ea2 0x9e40b0440388be 0x10bc18786c7045a 0x11ac18682310b9a)) (q (w 0x1ad43a3861708ce 0x149c21480a90c7a 0x1efc3db854b0f7a 0x183c14488c30f72) (w 0xb6408c8160845b 0xafc135817502de 0x1aa425b8add0572 0x1e6435a811d0d3e))) (q (q (w 0x8f436982f70c5e 0xecc12c857f0f6e 0x21dc2af83670352 0x1efc3d88507080e) (w 0x15fc14488c30f72 0x138c4a14119845a 0x1f0416e875909ea 0xa2446181190f62)) (q (w 0x118208cc7b70f7e 0x214a031c45f00c6 0x14944918873094a 0x117c30c86e10b92) (w 0x5d61ab83c0823b 0x41a116c2570069 0x1ae434f87371056 0x1e6211ecc370d6a)))) (q (q (q (w 0x13bc16d8457060a 0xafe3de84f50c7a 0xa2446187b9051a 0xbdc11e87c085ef) (w 0x230c3dc87b10232 0x74c27c423d8512 0x1e7a17bc141076e 0x2884536896507e6)) (q (w 0x115c31e87bd0afe 0xc160a087b905ee 0x1ce43a386a5020d 0x1f0454484290c36) (w 0xa2446187b9060a 0x41e3d88119047a 0x79208cc16b1215 0x6e427d423d8a0e))) (q (q (w 0x26c41cf84d08373 0x1efa182c3ed09f6 0x11ec61c4107820e 0x2a6410f8a0102d6) (w 0x1362187c61b0d4a 0x17642bd85a30a1a 0x195c3a0872708b2 0x255c37482d90cfa)) (q (w 0x1edc3dc87bd01de 0xa8414e87b104b2 0x152c2f487b5061e 0x1ce4355860f0bea) (w 0x1b94214872b1512 0x41a187c1070d22 0x218455f43578bd2 0x1ecc3ad864314fa)))))))) (q (q (q (q (q (q (q (w 0x1ed43db87b90f7a 0x1b6c21486fb06ae 0xc3e18786910dca 0x4621cfcc8b1111) (w 0x38402082970352 0x9ec4138483073e 0x96430d86a50282 0x5f42d2439f8ac6)) (q (w 0x159c2ae81a90ad2 0x1ecc3ad881b06ce 0x185c28387b7073e 0x1cb43d88b730da6) (w 0x10a43958a890d56 0x1ee43de86910db6 0x2b620bec107061e 0x5cc14b825701ce))) (q (q (w 0x1ec41cfc2b7061f 0x1a6411389fd040a 0x1ef40b9861b0d4a 0x5cc50082a1053a) (w 0x1a942f487b50f72 0xede083817d0c36 0x1a0442b803d0d4d 0xc3c28244078fb6)) (q (w 0x9cc203825905b2 0x89c4fe82310dae 0x1a9434c84290d6a 0xc3e30e873b0c36) (w 0x95c22cc0e70c91 0x6ec0598b1288c3 0xa5401e800d03ae 0x1a0442b8add0522)))) (q (q (q (w 0x5b428240b382e6 0x96416c8add05ae 0x89c2bb80b30fb6 0x43c06980088377) (w 0x13fc019802f03ee 0x18342ed86d30632 0x13cc2d183c50a4a 0x6a42af85690b0e)) (q (w 0x504340885700d6 0xbe4c18483044e 0xce15c81ab0a09 0x10c401787db04b2) (w 0xa8c17f82a1053a 0x1ad4307854b0376 0x1a9434c84290e56 0x187439d861b0cc2))) (q (q (w 0x141c1db80071226 0x1ef408385f502fa 0x89c0598576805f 0x136c21c881a8167) (w 0x1942087c7d90faa 0x95c0d5829708b2 0xa8414e810f04b2 0x215c01e81a90166)) (q (w 0x141c2a581730d02 0xa74019410f844e 0x9640dd82ff0542 0x17d42a5810f0fb6) (w 0xce30b860f020e 0x23ac3f5822d15b9 0xa2401987df021f 0x1a64214872b0d6a))))) (q (q (q (q (w 0x1b6c30d86610d4a 0x5f430e873b0d22 0xbe01783b70c2e 0x241c277889d0f11) (w 0x13e2019c61b0d4a 0x1e1c26481550926 0x3bc37482db0f32 0x186c33080330546)) (q (w 0x152c1ab87b50f62 0xbda077c02f020e 0xd9c2ae858512a6 0x1f6c3ea83230756) (w 0x2a1c1e281e90c2e 0x271444f417d8282 0xbdc2498953034e 0xbc08380ef03ef))) (q (q (w 0x8b61878aae81df 0x41c30785f50a96 0x101a187c0ef0f7a 0x89c4fe8231053a) (w 0x10a435a87df0a82 0xba18cc61b0d32 0x41c34886db02fa 0x19220bec30f0a0e)) (q (w 0x1a0412b8297001a 0x6ac282865102e6 0xa8414e801f0572 0x185c11381bb05fe) (w 0x7a4087800d84b2 0xc3c0a0861702fa 0x183c2fa854b0512 0x1a6421486b5005e)))) (q (q (q (w 0x1cec30d86610d4a 0xbe08380ef0c3a 0x152c077c1c10f81 0x5f63d8802f021f) (w 0x6ae3de89df0f81 0x5f42a58319005e 0x17d44ef822c8377 0x18ec0d484388383)) (q (w 0x1edc5d8899112de 0x9643e08617081e 0x141c01781e98f62 0x55c0bd422d8376) (w 0xc3e60f82548573 0xb7419b83198282 0x3721abc7b10f82 0x504083822d061e))) (q (q (w 0xd74306430f82fa 0x196427c81310b92 0x5ec61089950e3a 0xb744c883370352) (w 0x1ec412c830f0f82 0x41c1168507005e 0x5ee0be86170282 0x95c073801f0c91)) (q (w 0xfea0bec285052e 0xc1c3d9803501ca 0x34113835705ba 0x17d42a587bd0f62) (w 0x10a435a822d005e 0x186c33086a50d32 0x187439d86910dca 0x185c003810702f6)))))) (q (q (q (q (q (w 0x11e4087402f8376 0x190201ac107005e 0x1b34269834d0ba2 0xb743db8c490ece) (w 0xd43e0898911ba 0x10a43ab86b50f62 0x43e083802f08f2 0x39c32481b10235)) (q (w 0xa142f487b504ae 0x20340b98add052e 0x96430d86a50d32 0x9cc150839e8237) (w 0x1a643748a9910ae 0x16d20bdc61b0d4a 0x16041f183750a32 0x1c943548cbc8377))) (q (q (w 0xd9c2b48600845b 0x1a4a187c5670abe 0x1ed422b84830856 0x20603c8080869b) (w 0x11e41abc50703d1 0x43e0178107021e 0x30740a080350f61 0xbc08781bb07da)) (q (w 0x2de43b94035820e 0x87c11283371806 0x1ec408d898905ba 0x41c0178479021e) (w 0x1c0c94035806a 0xbc08780350282 0x3bc3d84035820e 0xbc28383b30a96)))) (q (q (q (w 0xecc0f480ef806a 0x43e2838035005e 0x64e1428461052d 0x1ecc0b988dd092a) (w 0x10a435a87b90f82 0x2abc30d86a50d32 0x41c01a87b104b2 0x43c017850703ca)) (q (w 0x43c28381e506ae 0x7f40c9410f805e 0x26244c888dd003e 0x17a43da811b05ba) (w 0x1a9433087b104b2 0x10a430d86b50d32 0x41c28380ef03ca 0x1e6c19b40ef805e))) (q (q (w 0xd428383b30f62 0x3bc0a08805005e 0xbe0178107021e 0x1efc3db845f0269) (w 0x3be09a87b6806b 0xa24083c0350f69 0xba087c02f0bda 0x70c3e0411b8bda)) (q (w 0x28243d887bd0066 0x1ed4087854b0f7e 0x7b2019c2890236 0x2b7416c82d7031e) (w 0x186c35284f51532 0xb6400f410f84b2 0x5e4343864d0cf2 0x39429885cf1402))))) (q (q (q (q (w 0x186435586a501ce 0x2a2430d86110dc2 0x4d622f811b84b2 0xcc30b850b0f6e) (w 0x1ef414487bf1412 0x1f020bcc02f0f62 0x115c21f890305ee 0x2a24308811b0e72)) (q (w 0x9641448a090c2e 0x1ef40bc811b8f62 0xcc017850b0f7e 0x18bc43e80628067) (w 0x117c45087c10afe 0xa243df8a0901fe 0x250c3e040638f6e 0x3d207fc45f023a))) (q (q (w 0x24208ec1170116 0x4743e088fb05ba 0x1b4c012845f00f2 0x28243db80630c2e) (w 0x3d2012c2890f7e 0x18e08b84c90832 0x107c238838f0459 0x22841b188850d6a)) (q (w 0x1f0447d8c3705ba 0x152c38a878700c6 0x18e12c87bf0b32 0x1a3c0a2815f17a1) (w 0x21a400986530d12 0x454089869f0d52 0x1c7c3f881330d6a 0x152c031879905b6)))) (q (q (q (w 0x18e12c87bf0a16 0x69c1ff853d1985 0x23c2048c0070282 0x24604887150a86) (w 0x1ec401280630282 0xbc14487bf1412 0xec38940258066 0x1c140b082030ca6)) (q (w 0xb6416b8add054e 0xc1c35280e701ca 0x96430d86110c2e 0x1ef43d886d7044e) (w 0xce14487bf1412 0x1a943308aef0d65 0x92031c2dd0d7a 0x30dc3e040338066))) (q (q (w 0x10a435a87bf0c5e 0xa5a07ac0330f62 0x19b2089c0e702e2 0x79430b861d0e76) (w 0x3fc3db4115804a 0xcc3df8617054a 0x454019411d81ea 0x1f0208ac7b101ea)) (q (w 0x732099c61b00c6 0x2424152824f0e2a 0x1a9408981150266 0x185c01980250c36) (w 0x1ec412c811d01ea 0xce11385a2804b 0x9207ac31901b9 0x105a012c02f0bce))))))) (q (q (q (w 0x1ef43da84570a4e 0x1ec4461803501de 0x9414487bf0f72 0x3be1b383be805f) (w 0xbc08ac15d155d 0x187439d87b104b2 0x140c21e402f804a 0x185c3dd87b90f62)) (q (w 0x187439d802f023b 0xc4c403402f804a 0x1ffc40788110fd2 0x516214872b0df6) (w 0x28d20afc23f1015 0x1ea4404416185c6 0x1f0416e860a82e3 0x23ec3f98aae82f3))) (w 0x1cec3dc85030b86 0x63e12c83c90c3a 0xa243df88c3057d 0xafc28902be)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1761313),(6,2268332881595202464728532426447414581955002492056842395681),(7,58830784421895),(13,963884132261617799),(14,1058469619772219438),(15,1414163272303001611),(16,1441290423183540256),(17,1058448726903808046),(18,15772106807),(22,1008920128266493985),(23,1080990369440022583),(25,1657386792527921199),(26,9150666047628023357472),(27,534850549461060152197859377286),(28,567608602161244327510371236169081812107281),(32,265742617403465750),(35,9150666050926625734753),(36,544988887400505376),(37,72844274430684240670031904),(38,1035945575932190859),(39,1139534411253096481),(40,102815948431406),(41,62266173729764506728448046),(42,14027415695),(43,1053956125547126926),(44,842268248410013742),(45,4612194978516896579613),(46,7261870192064704909931283600498710),(47,9298167881595062018080),(48,9334597490184164933664),(49,15975443350225244577839),(50,1117024664418910255),(52,66526292402201),(55,264948488252753759407003893777),(56,1360130521329647633),(59,2877773149089082458118),(60,132503030603822),(61,131953543487632),(62,11806758473766678151200),(64,1085481321864765486),(65,113809051181102),(66,113809051148334),(67,648596970684858415),(68,113259563843727),(69,1139543211910078497),(70,579425459257975626490215931950),(71,11142198237931459846161),(72,74962293187205756554166305),(73,102814068359201),(74,123705595404374),(75,7708226811039945284971416212938800),(76,131951059501088),(77,66498631664601462463430801),(78,37480648475195075696345126),(79,9335137998015013716113),(80,9187491972433707212945),(81,1058448727105191982),(83,792352654146776720171770167328),(84,4464621029226963460152),(85,9150404799258694139926),(87,1139534413333717165),(89,6491138687270960293936908026175535),(91,1040428280677720110),(93,139104932995244),(98,126458200178776),(99,1035928528602734689),(103,128658498511049),(104,136351656902713),(106,64381867629007709475594376),(108,1121528812326428718),(109,66498779238556251163148428),(110,113809922834465),(111,1117019163707097185),(113,74959009171303100767199288),(118,436898097961115674),(119,114363101986891),(121,954876934013198478),(122,1121520016165290017),(123,463918595677175822),(124,75264524574524632911257745),(126,1139547061341659341),(127,8892389055967399698488),(128,1058448728715903022),(129,102816485187731),(131,9150666047630171619360),(132,123708950839329),(133,8301953651615988875400),(135,3763401534204780331040),(137,11437373169107428827143),(138,1666468767030100018),(139,139104395567159),(140,93468018196519),(141,557129237193654232635618476065),(142,13651644583314192785441),(146,72842245180744791612596256),(148,936862535234707471),(149,1103511113872875566),(152,15101305032),(153,1134939545448931375),(154,30907005353366615963091122846666514478),(155,8892366574258851520558),(156,66497856896849516015362202),(157,13208413754460539248678),(159,1085481321059459118),(161,1441218405171699737),(162,5030631863655118206320157563633696),(164,13873086586890557988920),(165,74962256289213461229142160),(174,1666460520423284786),(175,626472622134691633101686628384),(176,37781182626968224315801610),(177,544997683828957216),(184,1080992568865325155),(186,626472622171607642006022119566),(187,487333201014065487681190789789440178241576),(188,11807051246231269892128),(189,31133049854288144516898848),(190,427446166563038495605777920413343106326566),(191,127004935774254),(192,8486434621845811585070),(193,1139543210299138205),(194,824250549150687278),(195,127004801294382),(196,614085967338297850456077557895),(197,71032878246906565814698030),(199,76170960747808487656243232),(200,1612345298024603689),(202,9150404777821439008855),(205,63145794036039231885188840001519550521),(207,9298240006267967332398),(209,1666470417235894322),(210,123708950945945),(211,10201727009),(213,1135039051452506144),(215,11585037196439035723821),(220,1013424279260496014),(222,14315236417675976892448),(223,1135035763319955535),(224,5050889499946557264144233935527968),(226,102815813951534),(227,1135043457753505824),(228,1058470171138678830),(229,96723215973965198516518944),(231,1085491219147391136),(233,139103053250593),(236,1139543212648005808),(238,1085491219214500000),(239,37783396483989687744757812),(240,4575283464424284102703),(243,72845455256526777952116872),(245,136349643120727),(247,8892389116998886039767),(248,1085491219147202705),(249,436892599731879950),(251,139104932864033),(252,435807185773817442327222870062),(253,76473708761182572010143791),(258,1360149213027319846),(261,91282754872004453815599118),(262,15053088153034193207368),(263,97318255845422),(264,97317987409966),(265,94019452526638),(266,792727004046802990),(267,1630429516126609450),(268,9298276008123997814842),(269,1053963822799904966),(270,596755109130410825274748264480),(276,508963937799495697),(279,14316114619603850887185),(280,1441214006856851488),(281,15200662114420499152913),(282,1139534414675681425),(283,12987070831176561827872),(284,97318121644078),(285,1008903634651824161),(286,9335137998015282233391),(288,1010265462141119308210408906784),(289,932341891030114350),(290,911161350079068966706804662329),(291,8892371099300633321518),(292,14832787611),(297,123323420671536547729367072),(298,1013430876330237985),(299,11437373171306787553299),(310,1378133375638200343),(314,1441220608355901472),(315,14020966716625668972576),(317,113809185431598),(319,1139534413333635118),(320,7785300018),(321,1139543212648267957),(322,117276946601783268303298598),(323,76171477198166683324661908),(325,8634112167667311665194),(326,9335137998007966294048),(327,846783329437295936797848035379),(329,3579064712148986077210),(332,6510215197),(340,74962293083582830601756731),(342,1139543212648349902),(344,4103681522166565457092358438309416521962037276),(345,67793061914370416743557066646935142440),(348,136904298438801),(349,13873086586891230036024),(350,15089999668771979329568),(356,124528251687765581783891993),(367,563016480049291293),(373,37478951172067865624117276),(380,463901001410535466),(381,1085497266461343889),(386,623996742093014360709240455324),(388,175925887434784),(389,175925887369248),(390,175925618933792),(391,71032730596361443035725884),(392,1058448727910498350),(396,1121520016166199329),(398,100948516049636716015927310),(399,8634008580481728233518),(400,4746653355894327890007787840069654),(402,76473192207307015183794383),(405,103375185313602399407554632),(407,1085494517682487497),(408,71032915140374922225860654),(409,113652235457531252229070921),(410,8560329705973458714759),(414,7342539321923554608827506421620776),(415,72846304045474638944608302),(418,7342539321923554608830255066447904),(419,9335174030107010637969),(420,14315155339691296497743),(422,616559731685958768466231787552),(423,145657968840491532117740717651911742996490),(425,76473450479738995650035744),(426,265742616799428630),(428,96768433111086),(429,626470506403804304727459889309),(431,1035951071879544953),(432,61484056214735868069710193856604463148),(434,5132046387855686588608804010860590),(436,7018540703383010556353637383290886),(437,7933054828629254611086),(438,1441220603993653277),(439,74962293200719307437891782),(441,8670793972341076508718),(443,72846525437937515333238830),(444,3925268755097155835068081283631815346501640224),(446,128104447197230),(448,1058449279075876910),(450,1630361895557537869),(451,9335169517711894126649),(454,9335065929974676054216),(456,113813212414094),(457,584378731273543599210492444832),(460,623996742093032377857737351310),(461,9335065914028267380889),(462,7708226811039945298484965820522553),(465,544997682620997665),(470,1504246261309063182),(471,117657945710647),(472,911200341773872472459888615457),(484,76170960189362133862301728),(486,9298194897142962077738),(489,13577884581332616077360),(492,9150548933144977293367),(494,111607611711530),(495,7504754027470264956863247135424522),(496,96768432128039),(498,1135043453123387489),(499,916107669368928827742095630342),(500,74962293200720958181728424),(501,12987642866948681506848),(506,123709286916241),(507,128656685588506),(508,13356005721448725143631),(509,1540357530760888342),(510,59485386977857125768472550465236992038),(512,9150666037726714454048),(513,563016480385065016),(514,9298240000219310465056),(518,213311766110280),(522,916151800548438126794470178866),(526,1085468126920122414),(528,8855364976075572961327),(529,213308745850927),(531,563016481458970721),(532,413),(533,117659959230487),(534,9298276034515498909751),(535,1441218405239021600),(538,563016481458970684),(541,1135044011470102688),(542,1666385744035799095),(546,12618608887587232473170),(547,1540279456911474710),(548,463919145969901590),(549,1540278906820018198),(552,932347939015188526),(558,1117015858796429344),(562,93469830922286),(564,8892380109248801128494),(566,190221686333466),(569,8486322022506594091054),(570,36271058496239748084465688),(571,139104932995253),(573,932341891030196270),(574,614091105974079552172769075408),(575,1558374128293625882),(576,842273196212314158),(577,136903761952921),(578,1040428282355720238),(579,9335169526511208603694),(581,846779546095403054),(582,563012083009683516),(583,1121525514932789455),(584,309521583701668583682530058292),(587,563012083009773610),(588,623994626140594960057052217390),(589,463901001343385614),(590,190221686292554),(591,190221686292506),(592,190221686226970),(593,190221015138330),(595,1085491219147604110),(596,8892398120348642025670),(601,123323420671523352985853984),(602,1837521980522823709),(603,132503232192558),(604,136351656149024),(605,792727003308638254),(608,10994750418568285085706),(609,108208011521560239305146455),(610,4464621025927757226016),(611,4612167936026800947247),(613,8670987641421523140654),(614,1117010361842286614),(615,2039862),(618,1013423729169014830),(619,12987052816778052313120),(620,188022394642502),(622,3948067150369521066031),(624,74962293209700666021568558),(627,8633913992795328143406),(628,544988887400505424),(629,136349643186265),(630,846779545893888046),(631,131951059468320),(633,1657386792527724591),(634,4026990624),(640,1053968769124950074),(647,932338592696590382),(649,1053968768856514614),(650,932338592495231022),(651,1117024661198209056),(654,6936818045460759494702),(655,63145794518837056316774199828863746096),(656,109413622153383),(661,113652235457531251960594505),(662,13208413748962376736809),(665,15053047625036465766440),(667,71031291808886434852552750),(669,123708481151121),(673,1085491215993086097),(674,8597218666330316947502),(675,70730646913613844368941103),(678,8670987631525918638126),(679,1058449279075696686),(682,8633923006042299793455),(683,544988887064903712),(688,1062978719843835950),(690,8486322025807008301102),(699,1441214007192518703),(700,33853944816841031007174696),(702,9335137998013403193390),(705,9187564045424129376432),(708,1085494515199189038),(709,1040445324785672238),(710,1117024661197414432),(711,8855504637148823773366),(712,9150666053128802877545),(713,1085496717980836020),(715,70729023460508926341382190),(719,4464621025927824343072),(720,932338592495321134),(722,1657386792527724592),(723,80274080784430),(724,1693419988130136120),(725,1693419987324829752),(726,792726452881645614),(727,98967925956654),(729,842267148361449518),(733,129205167022126),(734,8633913992795328397358),(735,123157852045345),(738,128656685629522),(742,1693419988130267192),(745,1666400588180938805),(746,91277847448039477437923375),(747,1711436585663037532),(750,1085458779393286190),(752,1711436585126035516),(753,1139547061341356205),(754,123709890961561),(764,1711436585663037500),(766,1711436585662906428),(767,1693419986251063352),(769,53332488683552),(770,936862535235280942),(771,108203325476540737525309487),(773,1441283831818059808),(776,30790016974870),(777,7627097172625338603273428251639856),(779,704545),(780,66528238829624),(781,432),(782,420),(783,1139514066395177042),(784,424),(788,9335137989766931775669),(791,96723400707168341942788128),(793,53332220182560),(794,68727597793372),(795,58829241442318),(796,1585335794821431328),(799,58830784872486),(801,508960090113040416),(802,1441214007192444960),(803,7464550726651088202417856934846512),(804,213856219643910),(805,8486466158039661658246),(807,13872496536165609562167),(808,213308745809960),(809,222652312666118),(810,224851335921670),(811,224853617901608),(814,1612416773058781282),(816,3547451),(817,7785431122),(818,53332488618016),(819,3099395317540793450536),(820,3186967),(823,481918149437308975),(827,3350817),(829,26391433527334),(830,220455571390504),(831,216059672625224),(832,463901001410535438),(834,3186983),(837,3186987),(838,32989308600346),(840,428),(842,132505983885488),(843,9150670557827942711495),(844,3547439),(845,3186995),(846,1558374127755821082),(848,138553498763357),(849,231453103939606),(850,3547447),(855,13208332681418425950255),(862,3547457),(863,7342856270845887814182774099501152),(866,218258695880776),(869,224306009833544),(870,68725987016736),(873,15033565217),(875,62126165450784),(876,3481935),(877,3514703),(878,123709622419609),(879,53330005327897),(880,66527433523256),(881,30789479956497),(882,3514711),(884,4026925088),(885,131957099831405),(886,13356005721448725102666),(887,3416411),(889,932345739991900206),(890,3514715),(892,9298240005718076661856),(896,3514721),(897,6174728218),(902,123708548259985),(903,3449191),(904,3481959),(905,32439284351002),(906,132506251927705),(907,61964384938171274156474513),(908,9335065932723656450247),(909,3416427),(911,1441184320109936669),(912,96723215973965194959642656),(913,58830449360938),(916,623996742093032377856596476104),(918,15033663521),(919,8670983143871089336523),(921,59380809195562),(924,3416435),(925,3449203),(926,5839077402),(930,12987052816778924843040),(933,74961665777157746266177568),(934,13577938677313427013680),(938,3959767069),(940,68727597662268),(941,131955220553809),(944,481917599413035034),(945,3039553),(946,138555109564503),(947,138553498140704),(950,36573880323514957748928556),(954,68725986951200),(956,1693422187489067064),(957,1585381974309830688),(959,1657456613932204111),(960,72846488431799449416040480),(964,83568722632727),(966,1116992773346951200),(970,59380809392170),(971,1139531664017686696),(973,138550948626493),(974,1751943688910684175),(978,9298276037810811961432),(981,8892344070006086434985),(1003,8265105217604838694970),(1015,842258351462817825),(1018,5903665253400881897533),(1019,1053968771003670583),(1021,886435798775119776134115835951),(1024,120906233110589793607516210),(1026,1121528813467205789),(1041,931005871798895180185370263648),(1042,68722698223645),(1045,3449209),(1047,1135037413930401981),(1048,74962293205220159091564751),(1050,13872496542763753201752),(1052,11142630616482445647886),(1054,963870386016682071),(1055,93469628833838),(1056,131951059804241),(1057,1117024664621293736),(1058,544999334170386520),(1060,1013428677307007133),(1061,1139543211977072800),(1062,544997684231667760),(1063,116562259992721),(1067,11142297321521979711530),(1068,1441214006924009504),(1071,792357796619918102712984354848),(1073,172633795026994),(1074,11142315338119512449038),(1075,124523824041332732282142752),(1076,1396182408629731366),(1084,1085491219751624864),(1085,1139513522008596634),(1088,9335133493862006169661),(1089,3449143),(1090,4612208486565724749856),(1094,623996742093032377855321178280),(1095,116010692018355),(1096,1139534415280070816),(1098,1139534414675706009),(1099,139103322218696),(1101,3481903),(1102,139103321661585),(1103,10470228001),(1105,117655865139289),(1109,136345952133207),(1110,3416445),(1121,16644489273),(1123,16912711741),(1124,9298244509318174343337),(1125,12618036865563303231567),(1127,15704318051),(1131,9335169526511208628397),(1134,1441220604195176480),(1136,1040445877024571527),(1139,1053956125546889354),(1140,9298244509318241452204),(1142,64987400504012844940984455),(1144,10470162465),(1146,1918659564040838266886),(1147,32340684347767820887670790),(1149,16913465461),(1152,1117021357562339383),(1154,1139540460647653546),(1155,1396148323836420118),(1157,93469629595694),(1159,896345061892883361348715372642),(1160,129207784136843),(1162,11806461172968749006865),(1163,14020088508102268911676),(1164,1139543212648317098),(1166,139104597278781),(1167,76473708761182573486997692),(1170,2040035),(1173,7933045819780329840787),(1175,3481963),(1176,139104060407989),(1180,1085481323139809415),(1184,1085491220020134095),(1185,68727597629496),(1187,13577366650333239574575),(1191,128656552321179),(1192,123709622509772),(1193,136904298930380),(1198,132506252378321),(1207,68725986967626),(1209,1139543212648169641),(1211,4612208468973270073373),(1213,1837530776011939919),(1214,9298244509318241820880),(1220,68723436552224),(1221,563012083009585200),(1224,68723436568618),(1227,114363102478471),(1230,70730646945142892467445960),(1231,66524144861216),(1233,130307229155533),(1237,8671005660219488985293),(1244,1053956675907190982),(1246,9335151511563212128460),(1247,224858516987944),(1249,1085491220019650705),(1251,1558374127755780122),(1254,916151800548483178192161341490),(1259,1139544860908806301),(1260,544988887400448032),(1263,563012079788089376),(1265,76473745650166570851860680),(1268,139103053611165),(1269,37480832969660159670714408),(1270,8892384605152250298575),(1273,14020088512500718198876),(1278,62126433886240),(1282,198465338834984),(1283,12281716825),(1284,12214804537),(1285,103916064104594),(1286,842273197286178962),(1288,8892344074404871397580),(1291,118207768879242),(1297,32438814507037),(1298,16644243513),(1299,32438814482449),(1300,1085496717980852429),(1301,1058448728581586990),(1305,846779546498138282),(1306,18438258805648117498970122),(1311,1085491219280551951),(1315,842273747646120104),(1316,8486479672687237652682),(1318,113809252556943),(1322,103366643605651),(1323,69521204585161304847884436),(1332,9298244509318241714379),(1339,76473708756678421285077164),(1340,8634008563437687357575),(1341,188022394642454),(1343,614088989947994790009343574168),(1346,96768432914478),(1348,416),(1351,132503030833198),(1354,1117024661197946937),(1356,3758489632),(1357,123709890822301),(1359,222104838873135),(1361,102816485294234),(1362,1139540462862295197),(1367,2039894),(1369,1058470171071824010),(1373,8597119600884155211944),(1377,103366643761299),(1383,134702389682322),(1386,1053956125748215946),(1387,98416425255046),(1388,6125438744705404038538038238920710),(1390,1396148323836420134),(1391,9298280541963685331113),(1395,1121499673859096746),(1396,1666395640982986834),(1397,164380478373928),(1402,11806479189566281744401),(1407,1049465171377447046),(1410,129207784546474),(1411,79170139185167),(1412,113259361722383),(1414,1085496717980688557),(1415,76170628643448889009602715),(1419,56826413423925238221193362),(1422,1139547061005811892),(1424,1139513522277163178),(1432,9335151511563211866284),(1434,1053969871657287846),(1435,138553297805468),(1441,1013428127618662560),(1448,13577348635934797389871),(1449,132503232192657),(1450,1139534414742790297),(1454,136905037275306),(1455,4612208486565456117789),(1457,1612347497450889254),(1459,108208011521560239842902054),(1462,128658296438834),(1465,15033630753),(1470,1139539912234213546),(1472,1035945026109628550),(1474,10470252679),(1475,85772310077578),(1476,1657386792259280913),(1481,1135039055613829232),(1483,69521536640073127620591777),(1488,15704121419),(1490,10403111055),(1492,102814874558598),(1496,16913268829),(1500,1504261104783187982),(1501,126457662332999),(1502,62476251402708055010567876863376916520),(1503,1139513522210095258),(1509,10469466139),(1511,1666468209958248498),(1520,747805852612901954708832616486),(1525,190221350682650),(1527,1139514622124163105),(1528,139104395559032),(1531,132503030800430),(1533,824256599686324359),(1534,1085496716705767594),(1539,1013430876934668495),(1541,911161652310523858267926855728),(1542,1121528813467697312),(1544,123709823328401),(1545,13872496542763753201720),(1547,100616656707630),(1549,1711436585662947388),(1556,1085495068646301872),(1562,1085494517279621265),(1564,16107307057),(1566,7261399777570449922909246547361830),(1572,16912228445),(1573,103916399558813),(1575,138544975380512),(1580,134702389682331),(1584,1121528812259319953),(1589,100617260548135),(1594,1134986277444886544),(1603,6678442016945168629896),(1605,7969808679346547925142),(1614,936862535504150543),(1616,129208052473995),(1620,13208350699117684908079),(1621,1630361895893065770),(1627,1058470170803527819),(1634,837755300987248698),(1639,842273747645841542),(1650,1499222),(1654,5792966772361025167496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec40af85e90fed 0x1efa017c025005e 0x57e21486b5085e 0x1ec4012802f031d) (w 0x187439d811c831f 0x57430b411d804a 0x47608e818e8327 0x23dc33e825b1001)) (q (w 0x175417e8adc831f 0x6ee12c866f02e6 0x23dc2e382710cc5 0x39c07282050886) (w 0xc840b986af0a52 0x14043fd87dd0fbe 0x186c34c82890fb6 0x9430e873b0e1e))) (q (q (w 0xa9405941c3823a 0x1ad44078807001a 0x198435286990852 0x9430e873b0c36) (w 0x185c0e1860f023a 0x6ec3dc400d805e 0xbc30b81c3001a 0x47430d86a50d32)) (q (w 0x1ac1de87d4801b 0xc6c1b383a9078a 0x1abc37689470416 0x1f743ef87e302e6) (w 0x10a439587db0a02 0x1874387861b0d32 0x4740128a890e36 0x70442f402f801a)))) (q (q (q (w 0x10a435a8289101e 0xbc006811d004a 0x6cc0dd83cc8383 0x5f430b41bb84b2) (w 0x70403182dd02e6 0x9640dd8813100e 0x198408e800d005e 0x9430d86990d4a)) (q (w 0x43c14488c2801b 0x1ec42f3802f8a16 0x4d43de410f801a 0xa243df88c30f6e) (w 0x1ec430b800d0a16 0x47600685e7021e 0x46e3de811b0f7d 0x34285811d03ee))) (q (q (w 0x15441ef4135821e 0xd545f5804501ca 0x10f434886f50e26 0x11630e873b0c2e) (w 0x43c006850b0235 0xfd40d3411b823a 0x13e427d84930912 0x1f0416e8917094a)) (q (w 0x47408d87bb0f7a 0x43c0a081350f62 0x43e01284290eae 0x3408dc5e70b19) (w 0x23d208ec10f0512 0xb5c16c80e502da 0xee01d8041040a 0x187439d83e70089))))) (q (q (q (q (w 0xec43240418c2e 0x1040d987610cde 0x9640898699044e 0x1ef430b861b0d4a) (w 0x43c006850b0f62 0x10943b6400d823a 0x1edc0ca87b88077 0x3aa020c7bd0c2e)) (q (w 0x1944025866908be 0x57c4cf82d9043e 0x186c35288690026 0x11600682590c22) (w 0x5bc2e380b50326 0x2db43dc85cf0a06 0x230c30887bb0f6e 0x21a430e873b0512))) (q (q (w 0x1efc012861b0d4a 0x16f2075c7b104b2 0x5ac01786d300f2 0x3430d86a510d2) (w 0x43e12c87bf004a 0x53436f846f0249 0x3408b810f01d6 0xa2446187b70f62)) (q (w 0x87c2de40eb8f7e 0x94434899f02d6 0x140c1b08344821f 0xb6408788111016) (w 0x45c307859902be 0x1c6c387861b0d4a 0x96430e873b1512 0xbc00680250f62)))) (q (q (q (w 0x1c54431402f8f62 0x1c30d83af0cc2 0x96400687bf005e 0x112017c0eb0f62) (w 0x241c058804b08de 0x186c35287bf0ec2 0x87c3d884f505ae 0xa244618a990446)) (q (w 0xbc012800d0f76 0x96448e866e808b 0x117c30c85c90f76 0x1edc02286170116) (w 0x1ec43df82891186 0x116012800d005e 0x1dcc3cc84c91385 0x3ae48a871f0163))) (q (q (w 0x1ecc3aa80710161 0x11407581411096 0x10a430d86b50d32 0x230c3df87bb0366) (w 0x3401282890f62 0x117c030402f805e 0x1865028534808b 0x1c60d6822110ad)) (q (w 0x3401781170175 0x2c60d78360805f 0x2c2075c11717e1 0x186c3308503067a) (w 0x964544871b0e1e 0x2c6150861d0e76 0x5ec32482fd003d 0x17a43da80e704ae)))))) (q (q (q (q (q (w 0x1a640b98297050a 0x96430d86610d4a 0x94017842c803f 0x18543bd85b481cf) (w 0x15940d487950ad2 0xc2454c821f15be 0x43e21486fb0d6a 0x8621486b50041)) (q (w 0x1592058c0b11019 0x264410f81a915be 0xf2401080b11312 0x9642fa85990512) (w 0x3401780e70f62 0xb8c1fe40b1804a 0x10a435a83091532 0x30f2089c61d0e1e))) (q (q (w 0x1c4089829d0542 0x14043ed87e302e6 0x1a6400685990fba 0xbc30e870f0c36) (w 0x7c0314113804a 0x44c0dd8813100e 0x1a9407385f50162 0x94017861b0d32)) (q (w 0x9430e873b0326 0x71a00fc7b104b2 0x772031c02f0512 0x1ec2058c3ff00f2) (w 0x100c30b406380c6 0x44e38a88f081cf 0x1f0407380910f6d 0x7c14488c30f7e)))) (q (q (q (w 0x18c0a0802f001a 0x39e4df85328123 0xbc14487d70431 0xa940998063000e) (w 0x4763df8091005e 0x1c543cd8cc50eb1 0x18c003800d07b2 0x4cc01787e3023a)) (q (w 0x4960178091054a 0x8940ee83ff0f05 0x206440884c7043e 0x24408e81250fc2) (w 0x9401780630282 0x179c00f400d801a 0x914374400d801a 0x1ed4395821f0152))) (q (q (w 0x11c2f884290de6 0x1ef43dc87bf0f6e 0x152c307800d0f5e 0x1ec402f87b6803f) (w 0x1eda00fc01f0f7a 0x343d787bf011a 0x1eba00fc01f004b 0x7c017c00d0bde)) (q (w 0x17e00687ae803f 0x7e02f85eb003d 0x1eda031c5eb00bd 0x343d7802d008e) (w 0x343d785eb003e 0x7ac2d5401f805e 0x2fac5e581a5144a 0x17c43da864b06ce))))) (q (q (q (q (w 0x149c3d8801f003a 0x1bd43dc87bd0f7e 0x17c21487470d22 0x262451382b0811b) (w 0x1dcc0bc860b09de 0x1cac046827b1872 0x1ec430d84290d7a 0x17c2f5801f0f7e)) (q (w 0x12bc231819a811b 0x23ec3e08149106a 0x2fac24e8bcb0762 0x1efc30b8367081e) (w 0x10a43ab87470e56 0x24634886f50f72 0x1ef404884d50211 0x7c04687b101ea))) (q (q (w 0x28940d28798811b 0x9ec04c84ef05b6 0x14440b5831b063e 0x149c281870f16c6) (w 0x1eec3dc87bd0c3a 0x23400f87bf0f62 0xd0a054c05f0bd6 0x1d32084c8e715aa)) (q (w 0x149c4788c390762 0x9ec0dc411d8f7a 0x10a4395811d07de 0x50407a87bf0f72) (w 0x7c04680a9024b 0x2f2c01c401f805e 0xb5425286fd0f32 0x247c14183790306)))) (q (q (q (w 0x24e42a583a50afe 0x1dcc37984b7010a 0x1efc0c280c70bba 0x17c43da845f189e) (w 0x1ec43df805f003e 0xfb41b2884a8073 0x289438a8b36811b 0x8742528131110a)) (q (w 0x2343e088fb05ba 0x1ec401c87b707da 0x17ac02f801f0f7e 0x15a434b403980be) (w 0x129c1e083670aa6 0x17dc5b6408d87da 0xc2c1868795056e 0x16c4288821f0ad2))) (q (q (w 0xdbc1f4831b1852 0x1efc24381d1083a 0x1ec421486b507da 0x234041861d0e1e) (w 0x1ee42818a890e36 0x17c01c80250f76 0x129410e4083803e 0x20c3e082dd0eb2)) (q (w 0x1efc01287b107da 0x17c2f58039003e 0x6e201cc05f0bde 0xb41af408387da) (w 0x26ac36e81a68153 0x2a41f680b110f2 0x4c600381410f7e 0x21e427d85e5034d))))))) (q (q (q (q (q (q (w 0x4c401283ed0162 0xe43d78141003e 0x343d785ef001a 0x7e00687af0bd6) (w 0x1b5c214872b0489 0x1ec43dc89df13fa 0x7c2a587bd0f7e 0x24452484fc804b)) (q (w 0xf143d880070282 0x1ee411380a9109a 0x7c01287bd0f7e 0x106c0c4402580be) (w 0x54c3658029021a 0x58c01580f111da 0x1ac3db80471082 0x5ac432856d16aa))) (q (q (w 0xcc1e287990cae 0xabc33d872b0d32 0x288c16b82d9144a 0x10a430d8527109a) (w 0x27f436b81ab0366 0x1ec43dd87b9044e 0x9400f87bd0f7e 0x31ac102402980be)) (q (w 0xec444a889e8067 0x89c05485270e9a 0x5043de87bf0f72 0x17c01484290e56) (w 0x1dca012c01f004a 0x1e1c37182c9012a 0x10a43df8715144a 0x8940f887728053)))) (q (q (q (w 0xb6c0a1830b0f0e 0x7c1f680290f32 0x10a435a87b10f7e 0xf140ba8c488053) (w 0x17c43da85570e8a 0x1ebc34887010f7e 0x9401487b7001a 0x2bd411e87c08073)) (q (w 0x1ec401c807f0ee6 0x1edc06384290d6a 0x1efc012801f0052 0x265a01cc00d0f5e) (w 0x1ed42ab83c507ba 0xa43db80c70be2 0x1ebc3df80250f72 0xe43dd81b3001a))) (q (q (w 0x1f02014c7b1003e 0x212c4d586dd0552 0x1ec405483ed10f2 0x185c0a080250f7e) (w 0x3401487af000e 0x73c03588388073 0x1ec43dd80a90106 0x1a640a080250f7e)) (q (w 0x1ebc00f80390c36 0x7e017800d0052 0x22540d38235113d 0x12bc5de40258282) (w 0x18c00f40298eb2 0xe653483be803f 0x1ebc3db840119c9 0x34267801f001a))))) (q (q (q (q (w 0x2462f587be80ff 0xda444e825d0345 0x314009832303d6 0x17c41fd87b516ce) (w 0x2a2439c86ef00fe 0x1b9431087110db2 0x2e243b9805f0d22 0x1cac3d987bf0a4e)) (q (w 0x7c3d887b90852 0x38a009c0630f7a 0x14ea02fc7bf144a 0xbc009407f8e1a) (w 0xdcc0e882148027 0x169c2d7818503f2 0xac64380050006 0x50400687af01e2))) (q (q (w 0x1b4c3ad804700ca 0x1ebc3db8b730e5a 0x1efc00f8013001a 0x185c03f805e8007) (w 0xe00180130f72 0x10a4001872b0efd 0x1ee4293801f0f66 0x17ac3de802f0f7e)) (q (w 0x1772001c00d0f5e 0x281c3194013830a 0x2fec0b481e7078a 0x321c00282690006) (w 0x343d7802b01e2 0x1edc00687af018e 0xbc3df80030e2a 0x270c26480208057)))) (q (q (q (w 0xea010c7b10006 0x1b8411082d7078e 0x13d422e86030c32 0x4c3db87bf1532) (w 0x1edc275803b818e 0x1efc00187b90042 0x1ecc3d8800d0f5e 0x860158a25003e)) (q (w 0x270c3db84eb0095 0xb743e08c3513d2 0x1efc54c84f5043e 0x1ec4010804b944a) (w 0x1ee2010c02b0006 0x1ebc3df80030076 0x7c3d987b1001a 0x55c3db84eb144a))) (q (q (w 0xa015c02102a6 0x840a9802b0096 0x281c22e40218f62 0xf4400687af0f6e) (w 0xc38a802b8f6e 0x843b9801f0f66 0x13841ad87b68077 0x139c2de8597018e)) (q (w 0xb543e088d703b2 0x2a6427a88dd043e 0x10a435a803b144a 0x343d787bf0006) (w 0x119c333403b8f62 0xaac15782d908d6 0x1b8c0f986e908ba 0x1edc1e882250f7e)))))) (q (q (q (q (q (w 0x7c3b98b090f66 0x2894371404b8f62 0xc01d804b0e2a 0x8601780210ee6) (w 0x150a009c013018d 0x12e3db803b82b2 0xac3d940138026 0x1ebc0098773003e)) (q (w 0xae00187bf001a 0xd4c3dd817719c9 0x188438887b90f66 0x1dcc1178685055e) (w 0xc00687af0026 0xac21486b50f7e 0x141c00f84f5144a 0x15e419986ca8057))) (q (q (w 0xb7c2fc84bf097a 0x166401587c111f6 0x1c4454488ad0f72 0x195c30e882b0c42) (w 0x289400987730456 0x1ba4001800d0f5e 0xb6c27a82af0556 0x1e642f787bf0f62)) (q (w 0xae00687af0042 0x276430183c70419 0xec3db84d7096a 0x89411087730cae) (w 0x1ba438082ab055e 0x1efc001869109ea 0x7c3d987b105b6 0x289427a40958f32)))) (q (q (q (w 0x1e6416d802b012a 0x1b4a010c7b10042 0x1efc00180130226 0x4e010800d0f5e) (w 0xc5b980b1034d 0x17bc009402b8282 0x8400687af0056 0xc04021868c8027)) (q (w 0x6c4039820701ee 0x2d4074866b0002 0x112437286991196 0x185c00686910c36) (w 0x1edc063845f0016 0x1ec400687af0f7e 0x8430b801f0f66 0x607d87b90026))) (q (q (w 0x438a803b11e1 0x312000c0210006 0x1c30b800103d6 0x18c017801f0042) (w 0xe1a380ba8003 0x2006c2ab03c1 0xb844f54013856a 0x10bc17287230712)) (q (w 0x203c0b8852d0f2a 0x1f3c40488150f4e 0x188438884290d6a 0x208c440842e803f) (w 0x1d1c35a87c91006 0x4ec13d81188043 0x8cc3e587cd0eee 0x1f40108a95054a))))) (q (q (q (q (w 0x188438884290d6a 0x43df872d1642 0x202c24b88188043 0x164448087788057) (w 0x1d1c3e688111026 0x125c3e0402f8852 0x203402d87e68087 0x205202dc7bd0086)) (q (w 0x1be43ca402b8056 0x87c32340638ffa 0x5ac485835904f6 0x10bc3e940958276) (w 0x18c3ff40e3886a 0x3a6130800080c7 0x2078c2630001 0xbb4000410d85de))) (q (q (w 0x4c62dd80008233 0x2099c2c70001 0x48400041358586 0x47e08f80008243) (w 0x20a1c2cb0001 0xb440004149859e 0x54e1668000829b 0x20abc2f50001)) (q (w 0x4c12f415985a6 0x58e00981b682bf 0x2028c0510001 0x994000416d838a) (w 0x5d6160800082df 0x20bbc2f30001 0xb14000417985e2 0x5f6228800082f7)))) (q (q (q (w 0x20c1caa50001 0x120400041859586 0x64e24580008313 0x20cac4990001) (w 0x132c000419b962e 0x6ae009826c8347 0x20d7c3110001 0x291c000405980b2)) (q (w 0x6ce0098a348363 0x20dbc01317c1 0x13b400041b9977e 0x70600982ea8377) (w 0x20e1cba90001 0x147400041c59896 0x73629b8000838f 0x20e7c7ef0001))) (q (q (w 0x4c037407d80fa 0x74665b800080df 0x20eeca330001 0x153c00041e18a9a) (w 0x406080800083cb 0x20f3c9050001 0x158400041e98aaa 0x7ce1c0800083db)) (q (w 0x20fcc57d0001 0x2b9c00041fd94aa 0x82e2c78000840f 0x2106ca2b0001) (w 0x2c340004215941a 0x87659080008433 0x2049c0930001 0x2fbc00040af815e)))))))) (q (q (q (q (q (q (q (w 0x8b64eb80008457 0x2095c12b0001 0x67c00041818302 0x6e00d8000833f) (w 0x2011c0230001 0x2a8c000422f84fe 0x8fe009834e847b 0x2127c5b30001)) (q (w 0x4c26041398272 0x4de09b800084af 0x212cc3310001 0x333c000425d8b7e) (w 0x9861cd800084bf 0x2081c1030001 0x28c000418b8316 0x643d80008147))) (q (q (w 0x5a2009c01302c1 0x75c374416188ca 0x8e42d641d583aa 0x9962f8801a84c7) (w 0x9a63da88ab0889 0x52a136cae90f75 0xee444785f31256 0x159c11e821504f6)) (q (w 0x4c458280a30202 0xe5c052414b8a0e 0x354079836b109e 0x34413d8a170062) (w 0x7c0b483090396 0x54c00081b905aa 0x186c35e81890c1e 0x29da052c0510352)))) (q (q (q (w 0x3ce0ba80d581e2 0x93c0a58051014a 0x29e412140a58be6 0x9ec0844243810a) (w 0x90c05280070da6 0x93a052c14b0312 0x295a138c05101aa 0x1ed413e84d908ae)) (q (w 0x9c4002833904ce 0x1e3437482d502a6 0x2b5410f86910dca 0x29410788e70636) (w 0x4e2138c1890296 0x504396815713d2 0x2941078ad504e2 0x82052c14b0312))) (q (q (w 0x52c052814902ae 0x2965678b308043 0x4e63dd82170f65 0x52e310892f0352) (w 0x62428380210346 0x55c39684b88043 0x86010814905aa 0x38e071842f0f9d)) (q (w 0x4ee09d88690f95 0x85e63a89f30f09 0xce40b480f1049d 0x9ec23d88e70472) (w 0x8cc09d816b042e 0xb540a9824d139a 0xbc01585f301c6 0x1d5c30d86a50d7a))))) (q (q (q (q (w 0x1cec31087110852 0x18c0b680510c3a 0x141c010819f0352 0x9c6213880c842f) (w 0x173423383850921 0x5c440b877504a2 0x2e4c54a89cd0f4a 0x10a43a388090f9e)) (q (w 0x187439d8621125e 0x186c35e802f01c6 0x239c13d86d282e3 0xac22f84d90636) (w 0x1b9410b86170f76 0x6a4031816d0d22 0x85e2838021033e 0x1ccc2b58cab1019))) (q (q (w 0x188449789cd082a 0x9a213fc61d0e76 0x8c40e04269881e 0x9bc2b5856f0fa6) (w 0x16c071817104fe 0xa2c015861b0d7a 0x85c020805b805e 0x840cf81a900c6)) (q (w 0x25413840638a0e 0x93416a814c812b 0x2e4c4e688171836 0x67c3dd87b7012a) (w 0x187439d87bf0a0e 0x1cac3ab86210e22 0x20fc43340958852 0x105409d83cf02d6)))) (q (q (q (w 0x5c416a814d049a 0x1a9435e842901c6 0x187439d87110c36 0x67c01786210f7e) (w 0x1afc04a80410a0e 0x24bc0318095005e 0x141c010819f0c42 0x18e16a84b88043)) (q (w 0x1484609847b0ef9 0x29dc59881650b92 0x93c5c380c908aa 0x87c22b82430386) (w 0x604152899f0b3e 0x8cc3a3817b00a2 0x13143da81310852 0x87c12140958f5e))) (q (q (w 0x1f3c00f899f0386 0x4c40d48181012a 0x7e01087bf0c1e 0xbc01583e502e1) (w 0x7e09881a9003e 0x7c015c0070be5 0x1814252809a803f 0x1ec13e80270942)) (q (w 0x6140ee85a10012 0x1bd40f981e10286 0xd9c0c0869100c6 0x9e08885070ace) (w 0x1684004821114f1 0x60403181850326 0x10400f8021004e 0x1f2c65587c6803f)))))) (q (q (q (q (q (w 0x1724252862c804f 0x166c2ce85cd13b2 0x1062b484290e8e 0x2564048cab0fd5) (w 0x1064cf82a50081 0x1044058cab0fd9 0x5141458027012a 0x4c40bd805b0c1e)) (q (w 0x188449780210352 0x24440d14027803e 0x16e4cf87ae8083 0x2560c280a50285) (w 0x9c10e809b80c6 0x8400f85070082 0x9a2010c01f080a 0x185c013c6910dca))) (q (q (w 0x7e00f8021000e 0x1eda010c5070081 0x210414c401f803e 0x28c0ab827b0f32) (w 0x1cf2064c1310292 0x159c1b380c90222 0x3263da85070262 0x15c0a2c27b0131)) (q (w 0x5640a9831b05aa 0x574207824d051e 0x1ed43dc87af0f76 0x187439d86910dca) (w 0x8b43cc41718192 0x198c25284ad0b92 0x444467840f0e06 0x1ed406487b902e2)))) (q (q (q (w 0x6240d140c98bd2 0x5c649280418082 0x2ee401e81d502c5 0x1b6c4978cab0d16) (w 0x199434886210692 0x1ee43ad87bb0c66 0x7c06481710f66 0x154c13d80ee803f)) (q (w 0x1bac1f588cf078a 0x1ee43e087670f76 0x188449784290df6 0x32600f8507033e) (w 0x8e5c380230385 0x97400f80c90809 0x1544b9401f8f6e 0x7e40f3816902c2))) (q (q (w 0x29a064c1310afe 0x175c3af88c30d7a 0x141c2af88fb0ad2 0x1f043d781310f7e) (w 0x32462481370192 0x1832053c01f026e 0xc3c16a82070256 0x31243e0840f069a)) (q (w 0x17a45ae87b506ee 0x4c45fe80a7124a 0x1edc00f81370192 0x29c09f86d2814f) (w 0x102053c131003e 0x29e05380418a0e 0xb5410f890f00f9 0x12e44cf86bd125e))))) (q (q (q (q (w 0x230c467861b0c42 0x1ebc3dc87bf0f76 0x4dc05d801f014e 0x151447440c9803e) (w 0xaf436540ef826e 0x15c4296852b08ce 0x23ec46786390bae 0x1efc3dd8c490f82)) (q (w 0x1d1c3ab87110f72 0x32421486210df6 0xeea095c7af014e 0x16d42ca83951576) (w 0x58e06c813711d2 0x5c6207840b08e9 0xd9c1bf896f0706 0xb5408f814c8313))) (q (q (w 0x1ba410780f10f32 0x265c1df8009104a 0x58c0c48169043e 0xf6c1e282a301b2) (w 0x1dcc3b3810f0c06 0x1ee43dd8c490f82 0x4ac2fa80810302 0x7c09b80a70192)) (q (w 0xb9c4df82b281b3 0xf140b1821f0dd2 0x1dd41eb819104ee 0x1ddc08786cd0956) (w 0x1f2c3e685130fa6 0x1af43ab871101b2 0x20430d84290c42 0x29c064812b0bea)))) (q (q (q (w 0x9340a940c9803e 0x1b4c06487b681b3 0x1eda040c01f0102 0x4dc05d40c98256) (w 0xf2c15181708257 0x43c2e28603046e 0x31243e087b30ece 0x17d43d787b90f76)) (q (w 0x1edc09584290df6 0x29c040801f0192 0x99406f401f84ba 0x312040c01f0f6e) (w 0x7c3df85f11146 0x7c2f587b70102 0xe432e83c0803f 0x5dc0dd40818a06))) (q (q (w 0x282415d40a782d2 0x8f402c81608193 0x13dc39785f280b3 0x151461440df8c46) (w 0x37c0cf84b7021f 0x159c0f6823d00aa 0x4c402080a303ca 0x5d4066412b8a0e)) (q (w 0x82c4de862b086e 0x114c2268c07062e 0x2b5402b8897089e 0x9ec28b40cd82da) (w 0x4ac2f980cd02c7 0x5d453b40cd803e 0x284438c89b882e3 0x15a0bbc3ed01fa))))))) (q (q (q (q (q (q (w 0x33412780850672 0x7c09585f302ee 0x72c1c38308819b 0x1ad40a982d50313) (w 0x3ce3de80f30852 0x104c06883411255 0x2fdc3d58309062a 0x54c0dc82d502d2)) (q (w 0x17cc07e84290d6a 0x4ac028824f01e6 0x2e043d54191803e 0x5a425b819388aa) (w 0x64407880cb15ae 0x3cc07e85f312a2 0x14400f812b049e 0x18c0a940f382da))) (q (q (w 0x15a414587ba80c7 0x18c5058acf0c4e 0x4ac06680f3000a 0x1eea066c1a9003e) (w 0x10e3de87b90086 0x4ac06680f38352 0x27b44d14191803e 0x6542da8aff0b2a)) (q (w 0xdbc0428213041e 0x4ac0c883ed0732 0x3360668051003e 0x646310892f0271) (w 0x7c09581a9019a 0x65653c8514819b 0x52402c82d50289 0x1ad40c441a3819a)))) (q (q (q (w 0x5243de82d50852 0x1f4a0c4c01f019a 0x87c4cf87cb07f2 0x105409d816b06b2) (w 0xb540a6824d139a 0x68c0c4802f01c6 0x1a94388892f0e76 0x186c310861d0d6a)) (q (w 0x1efc00f812b0852 0x5dc0c9402f819a 0x32c06180a7096e 0x5642f98951000a) (w 0x4ac07e8215047a 0x87c02d4005803e 0xbc00280cb81de 0x7c09580cd0f7e))) (q (q (w 0x16e02d87be805f 0x1f043d986eb0e65 0x11341c640cd8f76 0x5b409888e715aa) (w 0x29dc2ef85f302c6 0x5ec028801f1662 0x6a40218131005e 0xce41e040e38262)) (q (w 0x1a5439440ef810a 0xe641968941041e 0x17cc0bb836f13da 0x4c400f80e307da) (w 0x38e0d481310322 0x1f343e984350f9d 0x3243df413b8fa2 0x2e1411a824a82d7))))) (q (q (q (q (w 0x6260c58465041a 0x37c27b84c903c1 0x17cc397818900aa 0x7b42b3819f045e) (w 0x2e1c22a40558a0e 0x11cc124812d0772 0x2d0c07781ef1062 0x1541f683770be6)) (q (w 0x7c2b38b0503da 0x239a02ac1810a0e 0x58c0c084730672 0x65423940df8be6) (w 0x5dc2f940ef8302 0x15406f80cb003e 0x32e071802f0f7e 0x38c00f822f0135))) (q (q (w 0x1d1c0b580cb0082 0x12dc029409b8852 0x11f44988b8507fe 0x129400f85f30306) (w 0x44434886f50d3a 0x1ecc5d085530ad2 0x188449787b9119e 0x18da029c0410f76)) (q (w 0x14c0df847d078a 0x15a40ed823f007a 0x12941c7840b0822 0x1a7446784a30aa6) (w 0x1eec3d98ba10272 0x1bd4497809b0f72 0x32c02086910c42 0xbc088801f01c6)))) (q (q (q (w 0x6840ce8358805f 0x3164264822c80a7 0x26e0c281430246 0x6ba065c2d50dd1) (w 0x1e6200bc0170032 0x1efc50487c106da 0x10402a812a8033 0x69a02ac131003e)) (q (w 0x5e40b481050472 0x37e0a08119025e 0x1ee447d840f04d9 0x9430b861d0e76) (w 0x38e00f802f00aa 0x21240d284f114fd 0x4ae003814104aa 0x4b602a80e30321))) (q (q (w 0x2540ab804f0455 0xbc00f822f000a 0x1609681a900aa 0x13e21487470191) (w 0x5040588113034d 0x1efc002804e812b 0x1600f802f012a 0x14027c111138d)) (q (w 0xbc30b86910dea 0x472002c05501c6 0xbe3dc87bf0126 0x144127826302d1) (w 0x1ee40df87b280ab 0xed431184f68163 0x38e05181e50193 0x38c0c480c90135)))))) (q (q (q (q (q (w 0x67c1bd89530b0e 0x159c58281ed0082 0x141c00f80050262 0x115c18b8c068137) (w 0xc6c44b84d913c6 0x17a43da88e715aa 0x57416a80d88193 0x1ed4064827b0132)) (q (w 0x1ce400f80050bd2 0x26c34886e51512 0x26c07980e38302 0x4c1b886ec8227) (w 0x1f0404c88cf0462 0x1ebc3dd80430f7a 0x44c077827b0f72 0x1af4544871b01c6))) (q (q (w 0x52a009c09b0c36 0x452009c0130136 0x140098159049a 0x4e04d8a890e72) (w 0x187a071c5e90161 0x233c207849f0196 0x9ec3da87b91872 0x140c080c90bd2)) (q (w 0x1b9454486ef003e 0x4c088809b0d22 0x32e2f4847e8193 0x2a2437780050192) (w 0x32600981110136 0x9ec1b881b30131 0x3bc5f5823104a2 0x1ebc3dd87bd02ba)))) (q (q (q (w 0x17a43da80430352 0x1af454487390dde 0x32406581110c36 0x2a2437780130222) (w 0x12009c0050136 0x10e00981370176 0x12da04cc5e90009 0x26e098810f047a)) (q (w 0x3264ce80cf12f9 0x25045cb860914d1 0x3261f680c9181a 0x32e22b84931079) (w 0x7c00280430191 0x183204cc0990026 0x2c3c1bb89410866 0x2c140f6848f0136))) (q (q (w 0x141f680990262 0x10c0098507003e 0x4c02080e28027 0x3d4009c0050086) (w 0x1232021c01f000a 0x1eec3e0898b0602 0x13f41e281f70f7a 0x2540a084f9094a)) (q (w 0x1400980430082 0x7c00280cb003e 0x1600980070c2e 0x2e1c0b48c170535) (w 0x4c40a18157021a 0x2f459b80368027 0x7c45c3812309ee 0xde1f681a50dba))))) (q (q (q (q (w 0x4fc0e2815b0609 0x4c0cf841d006e 0x97c0e6814303ea 0x17ac0f68b050392) (w 0x1400f801d0a0e 0x328412f40138262 0x7c00e80a30202 0x4c010401d800a)) (q (w 0x5140844013803a 0x7616a826502da 0x740ac850f04bd 0x2bc08681690be2) (w 0x9940e38013003e 0x3cc0ac401d800a 0x1ba410f817d04be 0x9940e382d5003a))) (q (q (w 0x7c09280050026 0x17c4002401d8026 0x2bfc10785b68043 0x9940b680210212) (w 0x7c1f6836f000a 0xde0d881588043 0x10741f485b7151e 0x7c1f680050042)) (q (w 0x1062f580048043 0x76009801d0042 0x860d480130322 0x10e009802f003d) (w 0x305c021883f0dd1 0x5240ac82d50362 0x10a4395801f015e 0x2c2021c0050042)))) (q (q (q (w 0x7402180998be2 0xda00ec0050026 0x10400e4037815e 0x1ba410f888c803b) (w 0xdc0a4804385aa 0x2540098021083a 0x17ac002801f003a 0x84c14d401d800a)) (q (w 0x93c2f880c10212 0x5b4009800504ca 0x24bc09c801d0266 0x8600981a90c42) (w 0xde074813514ed 0x305c0b08ba50535 0xdc0a1810d02d2 0x2bc0098021003a))) (q (q (w 0x2a1201bc01f000a 0x26e374821f028a 0x8404d82d50285 0x10a4395801f005e) (w 0x4c01b80990026 0x23ec5b6402f800a 0x4c017824d0133 0x4340b4402f806e)) (q (w 0x10a01bc0af0286 0x107401b8143083a 0x4c010802f012a 0x12ea009c01f000a) (w 0x4c074816f096e 0x740028021005e 0x17b408340058082 0x76002825d0027))))))))) (q (q (q (q (q (q (q (q (w 0x18c00fc12b01b9 0x152200ec101003a 0xf04291835d06fa 0x860c3833b010a) (w 0x3340dc80550a2d 0xbe080801d0352 0x6e4000805511e1 0x740d4802f019a)) (q (w 0x6a4066402f8202 0x10d43fa89f2806f 0x34c00087c10f7a 0x1eec5b9872d0f7e) (w 0x23c2020c1410202 0x40e9889f1822 0xbc0318041019a 0x740d484290eae))) (q (q (w 0x2cd2000c1590202 0x21447081651086 0x93c13381870676 0x5c200ec131000a) (w 0x400e80f10262 0x10ac055402f80a2 0x17b400c87af034a 0xbc009861b0d7a)) (q (w 0x4e0028001049a 0x4c40ba80510149 0x4c40ba805101aa 0x4c400980cd005f) (w 0x2009c0010352 0x8ec23d402f805e 0x4140d340418da6 0x5fc00f80408087)))) (q (q (q (w 0x1400e80f102d2 0xda00ec13100a2 0x4c017801d0262 0x8f40b440138002) (w 0x1a8c35c842e803b 0x10ac44884570f5e 0x1ed4083810b02b6 0x8e404485ed16fa)) (q (w 0x55c053848500a6 0xb5405187bf000a 0x30c05f823d03ca 0x7e0008013042a) (w 0x1f0447d84b116bd 0x2f3a017c7991186 0x1ebc3e0842f0ec6 0x1efc12685ed0f6a))) (q (q (w 0x1400f81e505aa 0x58c02c401f8002 0x87400e40378026 0x1efc217813a803b) (w 0x4c00e814905aa 0x7e00f861b0d7a 0x99c48582390111 0x7c0b2817f090a)) (q (w 0x4c0008005006e 0x7c3b28616803f 0xde0008013003a 0x8e405f80c30085) (w 0x594242805304ce 0x1400f8141006e 0xf02000c0130002 0xcec042852308d2))))) (q (q (q (q (w 0x1a843a54013830e 0x14412381690206 0x14242f687b505aa 0x12a4417401f8262) (w 0xfb461485b50a36 0x15c28d8038806f 0x7c1f68037041e 0x6e4009824f02a6)) (q (w 0x1424002824702d2 0x3c402880010262 0x91c0b48013049e 0x14240288001000a) (w 0x2fdc464401f8262 0x257403380da806f 0x1f042e5878107e6 0x1c5454d80d11386))) (q (q (w 0x10629c83348073 0x225c3df80490f6d 0x129412781870082 0xcfc0b4879701e2) (w 0x400285ed0f6a 0x7c098850900a2 0x1bc3b9404380c6 0x1edc3dd8c490f66)) (q (w 0x4f41d085948093 0x49c0248a9b0072 0x177413e817502da 0x93c3df81870082) (w 0x142401b816901e2 0x18c02880050002 0xbc098801f0086 0x25412e401f8086)))) (q (q (q (w 0x7e000801f005f 0x1f0447d89770f31 0x53416a81c51186 0x140008589003a) (w 0xf841484037803e 0x186c4cf86a5043e 0x9343d787bf054a 0x4017801f006e)) (q (w 0x145c44e83ae8003 0x17b43da87af006a 0x12c4381401f800a 0x7c017c7990f82) (w 0x1efc010824f023e 0x142400285ed0f6a 0x7e00081110262 0x1bd423f85ed0009))) (q (q (w 0x44400f80358d22 0x1cb200fc1310002 0x47c0178037804a 0x4440028021049e) (w 0x8630b81310a12 0xfda01cc04f0c2d 0x44400f86170042 0x18a200fc1310002)) (q (w 0xfb41bf8325065e 0x117c149402181fa 0x1efc3cc87b7081e 0x5ec0b681110042) (w 0x1ed4028824702d2 0x4c127811f0bda 0x1400f81310a12 0x146c4be40218002)))))) (q (q (q (q (q (w 0xa1c4a040418436 0x1d2a020c3ed0082 0x8402086a1118e 0x93c3da811f017a) (w 0x91c00985ed02d2 0x4cc0bd8051000a 0x7c09885090002 0x408880348027)) (q (w 0x93a009c0130262 0x1b4c08f8079016e 0x7c00980950e5a 0x1f2009c001000a) (w 0x186c35e80131186 0x860e18036803f 0x185c08881c3005d 0x4c002858b0042))) (q (q (w 0x772010c001003e 0x8c00b807b01be 0x4840e184bb04b2 0x23c200bc005023e) (w 0x4c00080170126 0x1bd401c4017803e 0x5c00f80210d22 0x25436940178002)) (q (w 0x1e408f84ba8043 0x5c04a80210e5a 0x17bc0098001003e 0x600285e7000a) (w 0x226c11388570f71 0x1ef400087af0c42 0x1efc50480b2800b 0x1ad444d88830f72)))) (q (q (q (w 0x421486210c3a 0x181c3df40138f5e 0x1c443de80130f72 0x4e00087af0c42) (w 0x2b6200bc24d0299 0x6da00fc19b015a 0x8e0eb802195d6 0x1ebc0b988570462)) (q (w 0x226c35a854b0f72 0x27f436b82730c42 0xbe0008429044e 0x8c40d4800f003d) (w 0x1eec0b988570d02 0x9cc01787b90f5e 0x27f436b822705aa 0x10a431086b51136))) (q (q (w 0x2bac12b401f8002 0x7c3de402f83b6 0x6a4056819a803f 0x32743d9403595b2) (w 0x94414e8290806f 0xc40618cec8073 0x6a400e814d0336 0x188444d87bd040a)) (q (w 0x1cb40ab8b730da6 0x1ebc0fb87b902e6 0x1dcc03f87b6803b 0x13cc2f0808f09ca) (w 0xa8401e8787005e 0x81410482a305fe 0x5cc05982270072 0x1ebc2a587b90f82))))) (q (q (q (q (w 0x1ad454488ad0f7a 0x188444d84290e56 0xbe000861d1106 0xc6c5dd83c50251) (w 0x251c11386ed0412 0x1f0446781730c7e 0x7401787b90f76 0x188438d872b1136)) (q (w 0x185c0008a890852 0x4c00f87bd0f5e 0x87c04f87208027 0x421486e90d6a) (w 0x15fc58e82d50a0e 0x34184401d8026 0xe2458e82d50dd2 0x183c3ca87230ad2))) (q (q (w 0x5a006c4290d6a 0x3414882d50352 0x282425c88cf02e6 0x1ee43d787bf0f76) (w 0x400e861d1106 0x17d407587ae802f 0x39a00bc013002e 0x10bc4a185cd06a2)) (q (w 0x7615286b50e8e 0xb5444180d910d1 0x28240b984f50c3a 0x1ebc00087b90f7e) (w 0x94414f8290803f 0x15cc01f88f4805f 0x126c3ca8723001e 0x16dc1e2845c8063)))) (q (q (q (w 0xa5410f8c290bf6 0xc9c00a86810f66 0x96c01888f70022 0x1abc2e1802f0a4a) (w 0x233c0b98ca90a5a 0x23ec3df87bb0f82 0x220c31087110f72 0x46000861d0e76)) (q (w 0xeb43d98c290ecd 0x160c2b383c506ce 0x1a0424d821f0352 0x8640b4853f0f72) (w 0x19ec16a80348063 0x1ad401c82250616 0x220c310889b0852 0x63463087730c3a))) (q (q (w 0xfe51f8766806b 0x2d4c2c18041878a 0x1b43b940439612 0xc40218c61006a) (w 0x5a40b986910db6 0x141c00082190f72 0xc6009801f002e 0x126c0cb81ad00c1)) (q (w 0x10404040358d02 0x1eec00086210e22 0x16e2020c06b0f72 0xe9c2a98569007e) (w 0x2c243d98b530752 0xd2c2e980350082 0x233c65486af0a4a 0x1cec3dc87bb0f82))))))) (q (q (q (q (q (q (w 0x188430e8711125e 0x5c2cc80010062 0x1ebc009801f0bea 0x2dcc24180f8802f) (w 0x164c21d86d30e5a 0x8640b4802b0176 0x27200fc1410a0e 0x39422088f71286)) (q (w 0xbc2968a09052a 0x187444186210e22 0xae0b9863f0652 0x20c1e083f10da5) (w 0xac01c803500d6 0x18fc1a587b30636 0x1eec4678ca909ba 0x18743888883003e))) (q (q (w 0x1ebc3dc81730c42 0x400b81410c2e 0x8f2009c0130b32 0x8c10240178352) (w 0x89c4fe88590542 0x1ee43de8173003f 0x10a435a801304d6 0x152c00086211136)) (q (w 0x2d42e340238f5e 0x3c47b825b052e 0x14a411382050d02 0x1eec46781731952) (w 0x226c13587b90f7a 0x1cec44186210e22 0x401187af0c3a 0x5c17c40238026)))) (q (q (q (w 0xefa017c001002f 0xc617d83f10ab6 0x96c14b80e5155d 0x1ac01887b30f3a) (w 0x1dcc11e81a90936 0xbc10f82250846 0x5cc011801304d6 0x43dc861d1106)) (q (w 0x21a408c80d8805f 0x4c01787bf0032 0x220c21486b502e6 0x6600087b90c3a) (w 0x7640d4821f05f1 0x1ee400c810d1232 0x8c00985070002 0x2eec55740198f5e))) (q (q (w 0x1a043dd863f0082 0x4400087b902e6 0x30f2017c0230032 0xbc46782230442) (w 0x4c13580110bea 0x188438880230b32 0x43dc81730032 0xa4423b88c28023)) (q (w 0xbe40d4814d049a 0x4340b9861d1106 0x96c00a88f6805f 0x18fc4348295013a) (w 0x88c3dd8bf11186 0x44307802f08ee 0x9ac0b387b902e6 0x187444180230026))))) (q (q (q (q (w 0x463d780010032 0x1ebc00080170f71 0x120c64540178026 0x46406b87bf0e2e) (w 0xec3db872d01fe 0x220c14a80e10856 0x894181861d0ee6 0x4c00087b902e6)) (q (w 0x1ebc30b80070282 0xff200cc0170022 0x233c0b980710056 0x226c38887b90f76) (w 0x400b80190c42 0x1ebc30b801304d6 0x74a008c5990022 0x1200bc08b0992))) (q (q (w 0x44009823d0352 0x4e2e5801c800b 0x1ed42528a111761 0x159c1b38beb0942) (w 0x141c51480050222 0x1ac01887728033 0xbe424d821f044a 0x1ee400080190352)) (q (w 0x126c0d48ab28033 0x6428380051222 0x43dc86910dea 0x8e02e844a803b) (w 0x19543db82410965 0x8c3c480e50076 0x8e3d987b91776 0x2a7c148825b0ca5)))) (q (q (q (w 0x1ed42f4805b1186 0x2c1c03980750046 0xe400c87b3003a 0x1bd438087111106) (w 0x1a44310861d0dca 0x43dc87c102e6 0xb9c010401d8f5e 0xe432282270462)) (q (w 0x1ee43e087bd02e6 0x226c21486b50a96 0x7430e88830c42 0x2fc200ec7af0002) (w 0x7c3de82190c5e 0x1ad444d88830072 0x152c21486210c3a 0x141c00087b902e6))) (q (q (w 0x23da00ec7af003a 0x172c29685c304b6 0x1cec2e9849b006a 0x5cc31f834b0c3a) (w 0x7e31087111952 0x861e18391129d 0x7c50480150529 0x1cec2e98883006a)) (q (w 0x5cc31f834b0c3a 0x7e31087111952 0x15640ff85e900b5 0x1ecc5dd83a90f6a) (w 0x166400f806b0042 0x18843e088cf125e 0x5cc3dd863f0636 0xf1401b401f8f72)))))) (q (q (q (q (q (w 0x251c34083670752 0x7c3de82270dda 0x1f040b9863f0636 0x143dc87bb119e) (w 0x188449784290e56 0x18fa00fc001003a 0x6640c74021813a 0x3c0ff899f1532)) (q (w 0x18743878ca90e76 0x5cc01c8021035a 0x194a007c61b0d4a 0x21a414a825b002a) (w 0x89c54f8035054a 0x1a6401c800f0412 0x840da861b0d4a 0x18743878ca90696))) (q (q (w 0x1eec46781730c7e 0x400f860f0f72 0x46c007c7af003a 0x11402540158002) (w 0x230c2f687b50856 0x2fc448a87730bce 0x421486b5022e 0x7a200ec015001e)) (q (w 0x230c00e8611049a 0x45c2f384b905aa 0x7600a800f0002 0x1eba00fc11b0001) (w 0xa345f8401d803a 0x3c00f801d022e 0x88c009401d8f5e 0x7e2f3800e8027)))) (q (q (q (w 0x1efc214801300b5 0x1f0400a8599003e 0x74007850b0002 0x4e2f7800f8f5e) (w 0x1ef43d98a070c85 0x9140484015801e 0x10a436b89fd0e56 0x3c2a580010c1e)) (q (w 0x7600987b90f7a 0xf142b484570725 0x21345a8883502aa 0x17ac3df88fb144a) (w 0x1b5c3cc872b0e8e 0x743e088250852 0x1ef411380150f6e 0x3c00985070f72))) (q (q (w 0x3a453b40158002 0x130c672401d83d2 0x140c30e870f0bd6 0x543dd80130f72) (w 0x8040104015801e 0x17ac007401f83fe 0x5400982ac8043 0x1ed416487868047)) (q (w 0x1edc2f8803b07fe 0x88c3b9865704a6 0x1eda015c221044a 0xabc38a865704a6) (w 0x2a643cc82e7144a 0x9d401588250dd2 0x1c0435e80230f82 0x54348861b0852))))) (q (q (q (q (w 0x1efc00087b3001e 0x3dc67240238042 0x1ecc011800f1742 0x2d8a015c0130f72) (w 0x2db400685f70406 0x178c0f4824d01d2 0x7c3748a9905aa 0x3c00a87c10056)) (q (w 0x233c3dd80210f7e 0x4011861d0e1e 0x6f2006c0130f72 0x198c05c815f0d36) (w 0x183c2e582750132 0x186c46786bd001a 0x1ee401087bf0046 0x3c14480010026))) (q (q (w 0x561bd81d0801b 0x6a400481fd0065 0x44fe82d50286 0x2bc00e400984be) (w 0x261328008803b 0x1e6411288250f81 0x7c438a877303f6 0x1edc1f682c90f0e)) (q (w 0x17c43da801b018e 0x243de85eb0f7e 0x5430d84290d32 0x3400080130a0e) (w 0x743db4009801e 0x17042f5804711f6 0x17c43da801b081e 0x233c3de89fd05aa)))) (q (q (q (w 0x4c3dc861d0e76 0x3c00680010012 0x7c40268086802b 0xb242a3878702b2) (w 0x1edc1f6808d015e 0x17ac3df88fb018e 0x574207824d0b82 0x542f887b50036)) (q (w 0x1874544873b0e36 0x4c3dc88cf0852 0x3c00680090f76 0x28447840098002) (w 0x360a08319113e 0x394206879d0639 0xe8c22f84e90bfe 0x179c3df88c3099a))) (q (q (w 0x1a4421486db0e8e 0x185c00387af081e 0x1ecc00087bd0012 0x3e2f787b70eb6) (w 0x1c08880ed0189 0x17ac00240138c2e 0x16941ea867e802b 0x70419581e30d9e)) (q (w 0x17fc298852f04f2 0x193c2bb89430b52 0x89c0a387af1186 0x186c35e86910dca) (w 0x421487470e56 0x185c3df845f074a 0x179c2f787b70012 0x3e3de850b001e)))))))) (q (q (q (q (w 0x1d6c009801500c9 0x3c00080090f6e 0x138c0728a7a802b 0xf4005846d00ee) (w 0x1a0417c8111039e 0x1edc0a787af000a 0x1a4437a86e5044e 0x2430b80010f7a)) (q (w 0x541d2800f0f72 0xb42f580468017 0x2400780150016 0x5c116400b8f6e) (w 0x250c2d487c10b92 0x3c2f78a08801f 0x1d1c2f387bf08be 0x3a00ac6170852))) (q (q (w 0x1cb200bc4290e8e 0x1edc004800b002a 0x142f58026802b 0x543db80070026) (w 0x202002c0090c2e 0x6408f87bb149a 0x17ac00187af0022 0x1c3c34886f50e5a)) (q (w 0xfc400a87b90c3a 0x24369800b000a 0x2a4461800e8007 0x1400187bf08be) (w 0x2c00a84290e8e 0x2430b87b70e5a 0x227c03f88f08007 0x17f425e851e800b)))) (q (q (q (w 0x22743e088fb05d2 0xc44f88f10f32 0x1cac30d86bd044e 0x2400084290eae) (w 0x25ec60540078f7e 0xb9c22d85310cae 0x1f044a182e30c26 0x1a42bb878704c2)) (q (w 0xc0a087af1186 0x1cac30d86bd044e 0xe8c00384290e8e 0x2430b80010f7e) (w 0x25ec2ba85a48017 0x3e33b86750d8a 0x250c14081ab088d 0x1a6c007845b0812))) (q (q (w 0x1cac34886e50ce6 0x17bc005400f8852 0x2e3de87b30bce 0x1b2c605838b0c69) (w 0x116c29881df0cae 0x173417182e708c6 0x4611385771286 0xabc17f8029012d)) (q (w 0x23ec3df80110556 0x2c012800d0f82 0x186c35e82270006 0x10a43ab87470e56) (w 0x2430b80010f7a 0x17 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,224),(2,15100772385),(3,136349911752776),(4,32),(5,1966311),(6,136904298848289),(7,5861925897039440294511705504415792),(11,8892037775195860566049),(18,139103322103841),(47,1116976278055739479),(245,136349643120727),(276,508963937799495697),(348,136904298438801),(349,13873086586891230036024),(462,7708226811039945298484965820522553),(465,544997682620997665),(489,13577884581332616077360),(528,8855364976075572961327),(532,413),(779,704545),(906,132506251927705),(1026,1121528813467205789),(1058,544999334170386520),(1102,139103321661585),(1149,16913465461),(1298,16644243513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0xae42f584210f5d 0x542008c001000a 0x49c3e088fb001e 0xf4c1148007113a) (w 0x17c29383a301f6 0x137c3d980110f7e 0x10a439582270006 0x2430b80010f7a)) (q (w 0x2112000c00b0f72 0x23ec15d87bf073a 0x4012800d0f82 0x1d1c3ab800b0f72) (w 0x185c3de84290e56 0x5a000c0030012 0x1c543df8a2503d6 0xc0008005100a))) (w 0x486170282 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2501440 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4137,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1135,Z2058,(R Z3094 u59 59)⟩,⟨Z336,(R u82 Z1331 82),Z2256,Z3495⟩,⟨Z581,(R u32 Z1620 32),Z2488,Z3762⟩,⟨Z951,(R (R Z1904 u97 97) u109 109),Z2782,Z3914⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1184 32),(R u34 Z2131 34),Z3221⟩,⟨Z400,(R u32 Z1399 32),(R (R u45 Z2300 45) u61 61),Z3575⟩,⟨Z652,Z1754,(R u123 Z2640 123),Z3810⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),(R Z2880 u55 55),Z3952⟩⟩,⟨⟨(R u1 Z211 1),Z1227,Z2179,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u65 Z443 65),Z1478,Z2367,Z3632⟩,⟨Z777,(R Z1795 u97 97),Z2692,Z3847⟩,⟨Z1057,(R (R Z2009 u111 111) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z287,Z1262,Z2230,Z3339⟩,⟨Z512,(R u32 Z1512 32),Z2446,Z3719⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R Z2749 u119 119),Z3880⟩,⟨(R u18 Z1089 18),Z2039,(R (R Z3012 u114 114) u121 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4154,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1154 u31 31) u55 55),(R u57 Z2067 57),(R u123 Z3105 123)⟩,⟨(R Z348 u79 79),Z1341,Z2261,Z3505⟩,⟨(R Z614 u92 92),(R u32 (R Z1629 u31 31) 32),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3773⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),Z2793,Z3923⟩⟩,⟨⟨Z139,Z1192,(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z404,Z1404,(R u45 Z2331 45),Z3589⟩,⟨Z694,Z1766,Z2654,Z3823⟩,⟨Z1023,Z1971,Z2897,Z3959⟩⟩,⟨⟨(R u65 Z226 65),(R Z1233 u96 96),(R Z2195 u59 59),Z3317⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),Z2371,Z3639⟩,⟨(R u32 Z794 32),(R u34 Z1801 34),(R Z2699 u114 114),Z3859⟩,⟨Z1065,Z2014,Z2965,Z4041⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1286 u81 81) u121 121),Z2236,Z3422⟩,⟨(R Z533 u15 15),(R u32 Z1516 32),Z2456,Z3729⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u45 Z1854 45),Z2753,Z3884⟩,⟨(R u82 Z1108 82),Z2043,(R u127 (R u123 Z3050 123) 127),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4160,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,(R u57 (R u45 Z2083 45) 57),Z3194⟩,⟨Z373,(R (R Z1363 u31 31) u59 59),Z2267,Z3525⟩,⟨Z618,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R Z2801 u114 114),Z3934⟩⟩,⟨⟨Z184,(R u32 Z1200 32),(R u98 Z2158 98),(R u63 Z3235 63)⟩,⟨(R u1 Z417 1),(R u32 Z1413 32),(R u45 Z2339 45),Z3602⟩,⟨Z713,Z1779,Z2665,Z3829⟩,⟨Z1037,(R Z1984 u55 55),(R (R Z2906 u119 119) u128 128),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z233 65),(R u57 Z1239 57),(R u123 Z2212 123),Z3323⟩,⟨(R Z483 u2 2),(R Z1498 u125 125),(R Z2380 u109 109),Z3661⟩,⟨(R Z799 u15 15),(R u34 Z1813 34),Z2719,Z3864⟩,⟨(R Z1074 u81 81),Z2020,(R u57 Z2971 57),Z4048⟩⟩,⟨⟨Z310,(R u18 Z1297 18),Z2243,Z3458⟩,⟨Z546,Z1534,Z2472,Z3737⟩,⟨Z934,(R u45 Z1872 45),Z2761,Z3896⟩,⟨(R u82 Z1115 82),Z2047,(R u127 (R u123 Z3063 123) 127),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4167,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),(R Z3199 u61 61)⟩,⟨Z391,(R u123 Z1382 123),Z2273,Z3543⟩,⟨(R u45 Z637 45),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2624,Z3801⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z2859,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z200 1),Z1214,Z2166,(R u63 Z3267 63)⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),Z2344,Z3616⟩,⟨Z720,Z1790,Z2679,Z3835⟩,⟨(R Z1046 u17 17),Z1997,(R Z2911 u128 128),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z244,(R u57 Z1248 57),Z2224,Z3331⟩,⟨Z498,(R u32 Z1502 32),(R u63 (R u45 Z2394 45) 63),Z3684⟩,⟨Z821,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3874⟩,⟨(R u18 Z1082 18),Z2028,(R Z2991 u50 50),Z4056⟩⟩,⟨⟨Z329,(R u18 Z1306 18),Z2252,Z3488⟩,⟨(R Z564 u79 79),Z1546,(R (R Z2484 u111 111) u128 128),Z3756⟩,⟨(R Z940 u17 17),Z1888,(R Z2776 u50 50),Z3902⟩,⟨Z1126,Z2054,Z3087,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1141,Z2059,(R Z3096 u59 59)⟩,⟨Z342,(R u82 Z1332 82),Z2257,Z3496⟩,⟨Z593,(R u32 Z1623 32),(R u57 Z2499 57),Z3763⟩,⟨Z960,Z1905,Z2783,Z3916⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1187 32),(R u34 Z2132 34),Z3223⟩,⟨Z401,(R u32 Z1400 32),(R (R u45 Z2302 45) u61 61),Z3578⟩,⟨(R (R Z666 u79 79) u109 109),Z1763,(R Z2643 u119 119),Z3813⟩,⟨(R u82 Z1009 82),Z1955,(R Z2881 u55 55),Z3955⟩⟩,⟨⟨(R u1 Z212 1),(R Z1229 u96 96),Z2185,(R u63 Z3272 63)⟩,⟨(R u65 Z446 65),Z1479,Z2368,Z3633⟩,⟨(R u32 Z789 32),(R Z1796 u97 97),(R Z2694 u114 114),Z3849⟩,⟨Z1058,(R (R Z2010 u111 111) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4030⟩⟩,⟨⟨Z288,Z1267,Z2231,Z3341⟩,⟨Z522,(R u32 Z1513 32),Z2448,Z3721⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3881⟩,⟨(R u18 Z1094 18),Z2040,(R (R Z3013 u114 114) u121 121),Z4064⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R (R Z1155 u31 31) u55 55),(R u57 (R u45 Z2070 45) 57),Z3111⟩,⟨(R Z352 u79 79),Z1343,Z2262,Z3517⟩,⟨(R Z615 u92 92),(R u32 (R Z1630 u31 31) 32),Z2594,Z3774⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),Z2794,Z3924⟩⟩,⟨⟨Z172,(R u32 Z1196 32),(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z405,(R u32 Z1407 32),(R u45 Z2332 45),Z3591⟩,⟨Z695,(R Z1769 u33 33),Z2655,Z3826⟩,⟨Z1025,(R Z1979 u55 55),Z2898,Z3960⟩⟩,⟨⟨(R u65 Z227 65),(R Z1234 u96 96),(R Z2196 u59 59),Z3318⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2374,Z3641⟩,⟨Z795,(R u34 Z1802 34),Z2700,Z3860⟩,⟨Z1069,Z2016,(R u57 Z2966 57),Z4044⟩⟩,⟨⟨Z300,Z1288,Z2240,Z3427⟩,⟨(R Z534 u15 15),Z1525,Z2458,Z3732⟩,⟨Z917,(R u45 Z1866 45),Z2755,Z3885⟩,⟨(R u82 Z1109 82),Z2044,(R u127 (R u123 Z3051 123) 127),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4161,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1167,Z2094,Z3195⟩,⟨Z383,(R (R Z1364 u31 31) u59 59),Z2268,Z3536⟩,⟨Z624,(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R Z2802 u114 114),Z3936⟩⟩,⟨⟨Z185,(R u32 Z1202 32),(R u98 Z2160 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z420 1),Z1418,Z2341,Z3613⟩,⟨Z715,Z1780,(R Z2670 u50 50),Z3830⟩,⟨Z1038,Z1985,(R (R Z2907 u119 119) u128 128),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z237 65),(R u57 Z1242 57),(R u123 Z2216 123),Z3325⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),(R u63 (R u45 Z2385 45) 63),Z3670⟩,⟨Z814,(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨Z1076,Z2021,(R u57 Z2972 57),Z4049⟩⟩,⟨⟨Z316,(R u18 Z1299 18),Z2245,Z3469⟩,⟨Z547,Z1535,Z2476,Z3738⟩,⟨Z935,(R Z1875 u33 33),Z2762,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u82 Z1119 82),Z2051,(R u123 (R Z3068 u121 121) 123),Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1180 u95 95) u119 119),Z2117,(R Z3200 u61 61)⟩,⟨Z395,(R (R Z1388 u92 92) u95 95),(R u45 Z2285 45),Z3553⟩,⟨(R u45 Z638 45),Z1746,(R u123 Z2628 123),Z3803⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z2872,Z3945⟩⟩,⟨⟨(R u1 Z205 1),Z1215,Z2170,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u65 Z434 65),(R (R Z1470 u31 31) u61 61),Z2345,Z3618⟩,⟨Z721,Z1791,Z2680,Z3837⟩,⟨(R Z1048 u17 17),(R (R Z2005 u111 111) u119 119),(R u57 Z2921 57),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z262,(R u57 Z1251 57),Z2226,Z3333⟩,⟨Z504,(R u32 Z1503 32),(R u63 (R u45 Z2396 45) 63),Z3686⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1836 98),Z2736,Z3875⟩,⟨(R u18 Z1083 18),Z2029,Z3003,Z4059⟩⟩,⟨⟨Z330,(R u82 Z1319 82),Z2253,Z3489⟩,⟨Z565,(R Z1548 u96 96),(R (R Z2485 u111 111) u128 128),Z3758⟩,⟨Z948,Z1894,(R Z2778 u50 50),Z3909⟩,⟨Z1129,Z2055,Z3091,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),Z2060,(R u123 Z3099 123)⟩,⟨Z345,(R u82 Z1334 82),Z2258,Z3498⟩,⟨(R Z612 u92 92),(R u32 (R Z1627 u31 31) 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3764⟩,⟨Z961,(R u34 Z1906 34),Z2787,Z3917⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1190 32),(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z402,(R u32 Z1401 32),Z2329,Z3579⟩,⟨(R (R Z670 u79 79) u109 109),Z1764,Z2647,Z3816⟩,⟨(R u82 Z1012 82),Z1958,(R Z2883 u55 55),Z3956⟩⟩,⟨⟨(R u1 Z213 1),(R Z1230 u96 96),(R Z2191 u59 59),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u65 Z447 65),Z1481,Z2369,Z3635⟩,⟨(R u32 Z791 32),Z1799,(R Z2695 u114 114),Z3854⟩,⟨Z1063,Z2011,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4034⟩⟩,⟨⟨Z289,Z1273,Z2233,Z3384⟩,⟨Z528,(R u32 Z1514 32),Z2450,Z3722⟩,⟨(R u82 Z907 82),Z1850,(R Z2751 u125 125),Z3882⟩,⟨(R u82 Z1103 82),Z2041,(R (R Z3015 u114 114) u121 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4157,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,(R u57 Z2074 57),(R (R Z3123 u92 92) u128 128)⟩,⟨Z353,Z1344,Z2265,Z3521⟩,⟨(R Z616 u92 92),(R u32 (R Z1631 u31 31) 32),Z2597,Z3784⟩,⟨Z970,(R u34 Z1917 34),Z2795,Z3929⟩⟩,⟨⟨Z175,(R u32 Z1197 32),(R u98 Z2154 98),(R Z3228 u125 125)⟩,⟨Z406,(R u32 Z1411 32),(R u45 Z2333 45),Z3595⟩,⟨Z701,Z1777,Z2656,Z3827⟩,⟨Z1027,(R Z1982 u55 55),Z2901,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),Z1235,(R u123 Z2204 123),Z3319⟩,⟨Z455,(R (R Z1496 u95 95) u125 125),Z2375,Z3642⟩,⟨(R u32 Z796 32),(R u34 Z1810 34),Z2706,Z3861⟩,⟨(R Z1070 u81 81),Z2017,(R u57 Z2968 57),Z4045⟩⟩,⟨⟨Z306,(R u18 Z1290 18),Z2241,Z3445⟩,⟨Z541,Z1532,Z2459,Z3733⟩,⟨Z922,(R u45 Z1867 45),Z2756,Z3886⟩,⟨(R u82 Z1113 82),Z2045,(R u127 (R u123 Z3061 123) 127),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3197⟩,⟨Z384,(R (R Z1366 u31 31) u59 59),Z2269,Z3540⟩,⟨Z626,(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R Z2804 u114 114),Z3938⟩⟩,⟨⟨Z186,Z1211,(R u98 Z2161 98),(R u63 Z3265 63)⟩,⟨(R u1 Z421 1),Z1447,Z2342,Z3614⟩,⟨Z718,Z1782,(R Z2673 u50 50),Z3832⟩,⟨Z1039,Z1988,(R (R Z2909 u119 119) u128 128),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z238 65),(R u57 Z1245 57),(R Z2218 u111 111),Z3327⟩,⟨Z489,Z1500,(R u63 Z2388 63),Z3680⟩,⟨Z816,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨(R u18 Z1077 18),Z2025,Z2977,Z4053⟩⟩,⟨⟨Z319,(R u18 Z1302 18),Z2247,Z3471⟩,⟨Z548,Z1536,Z2479,Z3739⟩,⟨Z937,Z1881,Z2767,Z3900⟩,⟨(R u82 Z1120 82),Z2052,Z3071,Z4119⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),(R Z3201 u61 61)⟩,⟨Z396,(R u32 Z1395 32),(R (R u45 Z2297 45) u61 61),Z3561⟩,⟨(R Z639 u15 15),Z1751,(R u123 Z2629 123),Z3806⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),Z2875,Z3949⟩⟩,⟨⟨(R u1 Z206 1),Z1218,Z2172,(R u63 Z3269 63)⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),Z2348,Z3619⟩,⟨Z722,(R Z1793 u97 97),Z2690,Z3839⟩,⟨Z1051,(R Z2007 u119 119),(R u57 Z2922 57),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z275,(R u57 Z1254 57),Z2228,Z3335⟩,⟨(R Z509 u66 66),(R u32 Z1504 32),(R u63 Z2399 63),Z3691⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3876⟩,⟨(R u18 Z1087 18),Z2031,Z3004,Z4060⟩⟩,⟨⟨Z332,(R u82 Z1322 82),Z2254,Z3491⟩,⟨Z568,(R u32 Z1617 32),(R (R Z2486 u111 111) u128 128),Z3759⟩,⟨Z949,(R (R Z1900 u97 97) u109 109),(R Z2779 u50 50),Z3912⟩,⟨Z1130,Z2056,(R Z3092 u59 59),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4153,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u31 31) u55 55),Z2064,(R u123 Z3100 123)⟩,⟨(R Z347 u79 79),(R Z1337 u92 92),Z2259,Z3500⟩,⟨Z613,(R u32 (R Z1628 u31 31) 32),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3765⟩,⟨Z962,(R u34 Z1910 34),Z2788,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1191 32),(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z403,Z1403,(R u45 Z2330 45),Z3582⟩,⟨Z671,Z1765,Z2652,Z3817⟩,⟨(R Z1021 u92 92),Z1965,(R Z2884 u55 55),Z3957⟩⟩,⟨⟨(R u65 Z225 65),(R Z1232 u96 96),(R Z2193 u59 59),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z449 65),Z1490,Z2370,Z3637⟩,⟨(R u32 Z793 32),(R u34 Z1800 34),(R Z2697 u114 114),Z3858⟩,⟨Z1064,Z2013,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4038⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1285 u81 81) u121 121),Z2235,Z3417⟩,⟨Z532,(R u32 Z1515 32),Z2453,Z3726⟩,⟨(R u82 Z910 82),Z1852,(R (R Z2752 u119 119) u125 125),Z3883⟩,⟨(R u82 Z1107 82),Z2042,(R u127 (R u123 Z3049 123) 127),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4158,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,(R u57 (R u45 Z2076 45) 57),Z3177⟩,⟨Z362,Z1355,Z2266,Z3524⟩,⟨(R Z617 u92 92),(R u34 Z1719 34),Z2598,Z3787⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),(R Z2800 u114 114),Z3931⟩⟩,⟨⟨Z176,(R u32 Z1199 32),(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨(R u1 Z415 1),(R u32 Z1412 32),(R u45 Z2335 45),Z3596⟩,⟨Z703,Z1778,Z2664,Z3828⟩,⟨Z1032,(R Z1983 u55 55),Z2904,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z232 65),Z1236,(R u123 Z2210 123),Z3321⟩,⟨Z459,(R (R Z1497 u95 95) u125 125),(R Z2377 u109 109),Z3644⟩,⟨(R u32 Z797 32),(R u34 Z1811 34),Z2710,Z3862⟩,⟨(R Z1072 u81 81),Z2019,(R u57 Z2969 57),Z4046⟩⟩,⟨⟨Z307,(R u18 Z1293 18),Z2242,Z3452⟩,⟨Z542,Z1533,Z2460,Z3735⟩,⟨Z926,Z1868,Z2757,Z3895⟩,⟨(R u82 Z1114 82),Z2046,(R u127 (R u123 Z3062 123) 127),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4164,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1177 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3198 u61 61)⟩,⟨Z387,(R (R Z1367 u31 31) u59 59),Z2270,Z3542⟩,⟨(R u45 Z628 45),(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),(R Z2805 u114 114),Z3939⟩⟩,⟨⟨(R Z190 u66 66),Z1212,(R u98 Z2163 98),(R u63 Z3266 63)⟩,⟨(R u1 Z424 1),Z1452,Z2343,Z3615⟩,⟨Z719,Z1789,Z2678,Z3833⟩,⟨(R Z1044 u17 17),Z1991,(R (R Z2910 u119 119) u128 128),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z239 65),Z1247,Z2223,Z3328⟩,⟨Z497,(R u32 Z1501 32),(R u63 Z2390 63),Z3683⟩,⟨Z818,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨(R u18 Z1081 18),Z2026,Z2978,Z4054⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1303 18),Z2250,Z3475⟩,⟨Z558,Z1545,(R (R Z2482 u111 111) u128 128),Z3741⟩,⟨(R Z938 u17 17),Z1882,Z2768,Z3901⟩,⟨(R u82 Z1121 82),Z2053,Z3086,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1182,(R u34 Z2128 34),Z3220⟩,⟨Z399,Z1398,(R (R u45 Z2299 45) u61 61),Z3572⟩,⟨Z650,Z1752,Z2630,Z3809⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2878,Z3950⟩⟩,⟨⟨(R u1 Z207 1),Z1224,Z2174,(R u63 Z3270 63)⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),Z2349,Z3620⟩,⟨Z723,(R Z1794 u97 97),Z2691,Z3840⟩,⟨Z1053,(R (R Z2008 u111 111) u119 119),(R u57 Z2932 57),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z277,(R Z1256 u17 17),Z2229,Z3337⟩,⟨(R Z510 u66 66),Z1510,Z2435,Z3716⟩,⟨(R u18 Z890 18),(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3879⟩,⟨(R u18 Z1088 18),Z2033,Z3010,Z4061⟩⟩,⟨⟨Z333,(R u82 Z1323 82),Z2255,Z3493⟩,⟨Z572,(R u32 Z1618 32),(R Z2487 u128 128),Z3760⟩,⟨Z950,(R (R Z1903 u97 97) u109 109),Z2781,Z3913⟩,⟨Z1132,Z2057,(R Z3093 u59 59),Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

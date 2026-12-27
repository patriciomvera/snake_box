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
private def s2501643 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8855234388183685070992) (lf 68725718556701) (lf 3473751)) (node (lf 1204243) (lf 139100906021037) (lf 132506789159081) (lf 3473791)) (node (lf 51131384569877) (lf 7315628109) (lf 8389599349) (lf 138550679928886)) (node (lf 58827831877675) (lf 14832804051) (lf 3293443) (lf 58827831877675))) (node (node (lf 11208417415) (lf 4094107701) (lf 6376054863) (lf 3342691)) (node (lf 954862087519273109) (lf 1745097) (lf 129758144315562) (lf 85772107743256)) (node (lf 53328528744465) (lf 114912858300615) (lf 2039991) (lf 123159664394326)) (node (lf 1053937981860438154) (lf 14430036119) (lf 3178785) (lf 1053937981860438154))) (node (node (lf 11476787339) (lf 31339772813337) (lf 7181492323) (lf 3375473)) (node (lf 1253401) (lf 1035945575865450695) (lf 139104127639757) (lf 123155772080156)) (node (lf 1482925) (lf 62127843418129) (lf 16712016089) (lf 136355146301546)) (node (lf 8707709976289488486540) (lf 123709622509721) (lf 3408183) (lf 8707709976289488486540))) (node (node (lf 113811198697611) (lf 846779546229620890) (lf 127008828350631) (lf 3408249)) (node (lf 972865490711117960) (lf 15638143177) (lf 132507057660081) (lf 2064508)) (node (lf 1035923583082487942) (lf 8855446076609906966728) (lf 139104597409980) (lf 1035923583082487942)) (node (lf 62125695688721) (lf 1558297154291384394) (lf 3195205) (lf 62125695688721)))) (node (node (node (lf 9799024774) (lf 3557187603) (lf 123709890863261) (lf 3391835)) (node (lf 10403094675) (lf 16980091053) (lf 1117024664621220008) (lf 85771570872336)) (node (lf 121506840682651) (lf 13758980237) (lf 68727597867093) (lf 126456320278586)) (node (lf 58827831861259) (lf 16443482325) (lf 3449251) (lf 58827831861259))) (node (node (lf 13745036271623) (lf 16443154611) (lf 106390194929471084095537184) (lf 3539303)) (node (lf 47832447000599) (lf 56630687899719) (lf 62129722712141) (lf 102264782405656)) (node (lf 123705863938201) (lf 936862535504150670) (lf 136354878636214) (lf 136353804124246)) (node (lf 4094009387) (lf 53332287348761) (lf 3227941) (lf 4094009387))) (node (node (lf 13624500363) (lf 66524279136281) (lf 1917155) (lf 3482023)) (node (lf 48932092846103) (lf 5973286983) (lf 1080994218401956012) (lf 136349911810076)) (node (lf 56628003282983) (lf 123709085573325) (lf 68727329366109) (lf 138555109113976)) (node (lf 1360113478899417102) (lf 123709622493337) (lf 3522871) (lf 1360113478899417102))) (node (node (lf 1187857) (lf 846779546229620890) (lf 62129454243913) (lf 3539321)) (node (lf 3959660571) (lf 1663051) (lf 132506990543024) (lf 126455514972206)) (node (lf 3825606697) (lf 1728595) (lf 1139544861982818492) (lf 3825606697)) (node (lf 11879702697) (lf 1810525) (lf 3211591) (lf 11879702697)))) (node (node (node (lf 4764917767) (lf 3959840787) (lf 1135030266232471756) (lf 3318163)) (node (lf 12013756563) (lf 12685025441) (lf 1630362445917470762) (lf 113259361976336)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 139104933028021) (lf 138550948364346)) (node (lf 96218878664843) (lf 47834326425623) (lf 3383707) (lf 96218878664843))) (node (node (lf 900812294115631238) (lf 1499191) (lf 123709890961569) (lf 3441003)) (node (lf 118207768879251) (lf 12027664488512367419398) (lf 68727060930637) (lf 126454038577176)) (node (lf 10805780625) (lf 1712209) (lf 66528305946681) (lf 131956428636256)) (node (lf 7315365933) (lf 66526963769417) (lf 3244331) (lf 7315365933))) (node (node (lf 918820095555379338) (lf 1531963) (lf 1612345848116297798) (lf 3391859)) (node (lf 84628054252200188107210772) (lf 7047159881) (lf 62129722695729) (lf 1523770)) (node (lf 56628003266567) (lf 132506252353743) (lf 14020102025498824900668) (lf 56628003266567)) (node (lf 97318524510351) (lf 136904298930329) (lf 3440955) (lf 97318524510351))) (node (node (lf 82209907356971112272592904) (lf 68723570810909) (lf 66528037642313) (lf 3391869)) (node (lf 102814874558603) (lf 113813212455051) (lf 7852548147) (lf 138550143057966)) (node (lf 11342766217) (lf 712787) (lf 8658067569) (lf 11342766217)) (node (lf 16174686383) (lf 6510321693) (lf 3408207) (lf 16174686383)))) (node (node (node (lf 11208302727) (lf 100067639189650) (lf 6510338135) (lf 3490145)) (node (lf 99516339658901) (lf 12617908384) (lf 130307900334251) (lf 128652524994576)) (node (lf 1318945) (lf 12322848423588720623686) (lf 136355885252788) (lf 128656685744206)) (node (lf 129205167055019) (lf 12617996332616565440534) (lf 3522835) (lf 129205167055019))) (node (node (lf 5033517067) (lf 1396146674501828630) (lf 123709823778976) (lf 3178861)) (node (lf 963853893275631750) (lf 127008023060679) (lf 13429788193594314162220) (lf 138548666662936)) (node (lf 1008894837687255184) (lf 53331750412305) (lf 13872528070710125199416) (lf 131956831289446)) (node (lf 12685025453) (lf 136903762043093) (lf 3440943) (lf 12685025453))) (node (node (lf 25839664226311) (lf 1414162721943142426) (lf 15638257891) (lf 3539315)) (node (lf 7969714099905612644488) (lf 13490512009) (lf 13577380161132188794928) (lf 1884262)) (node (lf 100617059360903) (lf 123709085556881) (lf 139104664527037) (lf 100617059360903)) (node (lf 96768768655502) (lf 9150593986187843141784) (lf 3244349) (lf 96768768655502))) (node (node (lf 97317584773257) (lf 12685107373) (lf 132506789404873) (lf 3359103)) (node (lf 102264984453258) (lf 5436448843) (lf 203417436569650) (lf 126456051843126)) (node (lf 1044931881915957384) (lf 5973385299) (lf 8657969249) (lf 1044931881915957384)) (node (lf 11879653521) (lf 68725987057749) (lf 3539279) (lf 11879653521))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 139103322218709) (lf 3490135)) (node (lf 5570224147) (lf 12685058205) (lf 1117024664621465768) (lf 3506559)) (node (lf 85835946946058649289785356) (lf 14027432139) (lf 8121131093) (lf 113262180548666)) (node (lf 32438747488267) (lf 16443416787) (lf 3326211) (lf 32438747488267))) (node (node (lf 13355901063) (lf 7852204085) (lf 1843297) (lf 3359079)) (node (lf 1237015) (lf 1745101) (lf 129207784521898) (lf 1245208)) (node (lf 1297054836503805968) (lf 114912858300559) (lf 1892567) (lf 126458199326806)) (node (lf 1053944578930204810) (lf 972895731106496662) (lf 3244321) (lf 1053944578930204810))) (node (node (lf 13624270987) (lf 66524279136309) (lf 194620672491619) (lf 3408241)) (node (lf 48929945346069) (lf 963883583378350214) (lf 139104127639725) (lf 126454307012636)) (node (lf 12081004712) (lf 62128917192777) (lf 136905641238745) (lf 138554169589866)) (node (lf 1433647) (lf 136903762043081) (lf 3424567) (lf 1433647))) (node (node (lf 113811198697607) (lf 103366643826858) (lf 1044962122311188646) (lf 3424633)) (node (lf 1269787) (lf 14564270217) (lf 132506789224625) (lf 100067235512366)) (node (lf 1035927981128999046) (lf 8265082710607389065360) (lf 139104597278908) (lf 1035927981128999046)) (node (lf 62125695639569) (lf 1558297154291384346) (lf 3227973) (lf 62125695639569)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 139103322218653) (lf 3440987)) (node (lf 12013707411) (lf 16980091037) (lf 1925227) (lf 1179664)) (node (lf 103914386186389) (lf 14832771277) (lf 68727597867061) (lf 128655343566906)) (node (lf 10994520702001000833034) (lf 14832803989) (lf 3482023) (lf 10994520702001000833034))) (node (node (lf 110512261243017) (lf 12685058197) (lf 106390194929471084095471648) (lf 3342697)) (node (lf 47832446984211) (lf 56630687948871) (lf 62129722712109) (lf 113259898847256)) (node (lf 10805813393) (lf 114363102478478) (lf 2039929) (lf 138552827412566)) (node (lf 7315234859) (lf 66526426882073) (lf 3309861) (lf 7315234859))) (node (node (lf 15944059559947) (lf 66524279119897) (lf 1892455) (lf 3506545)) (node (lf 31337759285257) (lf 7047028807) (lf 1135037413930401964) (lf 138548935098396)) (node (lf 56628540153895) (lf 132505178595533) (lf 68727329366077) (lf 56628540153895)) (node (lf 1360113478899384334) (lf 136903762026649) (lf 3309881) (lf 1360113478899384334))) (node (node (lf 44532435656719) (lf 102816283967642) (lf 62129454243881) (lf 3187075)) (node (lf 3959644179) (lf 7181295691) (lf 132506722107568) (lf 128654538260526)) (node (lf 7046832169) (lf 5839167571) (lf 1056863) (lf 7046832169)) (node (lf 97318524493969) (lf 6510321749) (lf 3162443) (lf 97318524493969)))) (node (node (node (lf 4765048839) (lf 102816619602099) (lf 1008927826794610844) (lf 3375457)) (node (lf 14161240211) (lf 12617908384) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 8117288054694580748428) (lf 1695823) (lf 139104664330421) (lf 117661569302606)) (node (lf 129204361732267) (lf 12617996333166656897094) (lf 3522823) (lf 129204361732267))) (node (node (lf 2885804043) (lf 31339772796967) (lf 123709890896033) (lf 3457387)) (node (lf 100615582834823) (lf 118211393167559) (lf 68727060930605) (lf 128653061865496)) (node (lf 123705863905425) (lf 53331750412365) (lf 70926621024313) (lf 136354475212896)) (node (lf 11879686315) (lf 66526963769369) (lf 3309867) (lf 11879686315))) (node (node (lf 918828891648401546) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3424627)) (node (lf 119307280507029) (lf 14027399367) (lf 62129454063665) (lf 1687630)) (node (lf 56628540137479) (lf 123709085573265) (lf 14020102025498824769596) (lf 56628540137479)) (node (lf 96218744414351) (lf 136903761928345) (lf 3473723) (lf 96218744414351))) (node (node (lf 88520417992845) (lf 68723570745373) (lf 66528037642281) (lf 3416479)) (node (lf 85772310036618) (lf 129206509461643) (lf 7852417075) (lf 102266795671606)) (node (lf 15637749927) (lf 679955) (lf 8658067553) (lf 15637749927)) (node (lf 11879686289) (lf 8389369941) (lf 3440975) (lf 11879686289)))) (node (node (node (lf 10134610055) (lf 102266662445202) (lf 6510338127) (lf 3514795)) (node (lf 117108525703317) (lf 1441952) (lf 130307900137643) (lf 131951059927056)) (node (lf 18143888220177) (lf 12322848423588720623630) (lf 138554908508340) (lf 131955220676686)) (node (lf 129204361715851) (lf 14564384967) (lf 3490073) (lf 129204361715851))) (node (node (lf 11476770955) (lf 1396146674501730326) (lf 123709555343520) (lf 3244397)) (node (lf 963870386017198226) (lf 127008023109831) (lf 139104396091627) (lf 1277980)) (node (lf 160532187676712) (lf 62127843434513) (lf 13872528070710125068344) (lf 136354877866086)) (node (lf 15906250925) (lf 119311441764505) (lf 3457327) (lf 15906250925))) (node (node (lf 43433863553039) (lf 103916399648939) (lf 128108608413863) (lf 3342709)) (node (lf 972865490711134356) (lf 14564335817) (lf 13577380161131920359472) (lf 1917034)) (node (lf 127005338427527) (lf 132506252353737) (lf 139104664395965) (lf 127005338427527)) (node (lf 96218677297294) (lf 6241804315) (lf 3350935) (lf 96218677297294))) (node (node (lf 114910844559497) (lf 12685107357) (lf 132506789404841) (lf 3383707)) (node (lf 1286173) (lf 7315497035) (lf 203417436438578) (lf 128655075131446)) (node (lf 1400875) (lf 7852433491) (lf 3162371) (lf 1400875)) (node (lf 16174686377) (lf 68725987057741) (lf 3359063) (lf 16174686377))))) (node (node (node (node (lf 1204359) (lf 3691421747) (lf 123709890928797) (lf 3539287)) (node (lf 82814444134824463330082835) (lf 16980091061) (lf 1080992019110232232) (lf 3539327)) (node (lf 85837127537679366701088780) (lf 14832738507) (lf 8121131061) (lf 117660227125306)) (node (lf 58827831894059) (lf 14832836821) (lf 3350935) (lf 58827831894059))) (node (node (lf 13356032135) (lf 12685058227) (lf 53332555735073) (lf 3424615)) (node (lf 47830433718291) (lf 14228750536) (lf 1941613) (lf 95667712540696)) (node (lf 88521223381137) (lf 113813078204559) (lf 1892535) (lf 128657222615126)) (node (lf 1053944579064422538) (lf 1777753) (lf 3178789) (lf 1053944579064422538))) (node (node (lf 11476885643) (lf 31339772715033) (lf 15705358563) (lf 3441009)) (node (lf 31338296188951) (lf 1035945575462789254) (lf 139104396091597) (lf 128653330300956)) (node (lf 1368103) (lf 62127843385361) (lf 136905574121688) (lf 136355548954736)) (node (lf 26941189349391) (lf 119311441666201) (lf 3473719) (lf 26941189349391))) (node (node (lf 783705509597364358) (lf 103366643826842) (lf 1908841) (lf 3449251)) (node (lf 1946378259) (lf 15638012041) (lf 132506990739664) (lf 117659421818926)) (node (lf 1384489) (lf 8855378520966094717072) (lf 139104060407996) (lf 1384489)) (node (lf 11879702701) (lf 1558297154291318810) (lf 3293509) (lf 11879702701)))) (node (node (node (lf 2617368583) (lf 3959873587) (lf 139103053717661) (lf 3490139)) (node (lf 10403111059) (lf 139100905971869) (lf 59930564976683) (lf 100065222246416)) (node (lf 121506840682637) (lf 15906513101) (lf 13724936103172250435636) (lf 131953878499386)) (node (lf 10994736874783114616842) (lf 1761367) (lf 3514795) (lf 10994736874783114616842))) (node (node (lf 756688309946753158) (lf 16443220149) (lf 106390194929471083827036192) (lf 3359083)) (node (lf 47832446984199) (lf 56630151012359) (lf 68726792478797) (lf 117657945423896)) (node (lf 123705863938193) (lf 114363102445710) (lf 70926621122617) (lf 126458870415456)) (node (lf 4094042157) (lf 66526963769429) (lf 3326245) (lf 4094042157))) (node (node (lf 24740957921293) (lf 66524279021593) (lf 57731273482311) (lf 3539313)) (node (lf 48932092846101) (lf 5973352521) (lf 1135039063399170220) (lf 1425454)) (node (lf 30239724199943) (lf 123709085573321) (lf 68727329235005) (lf 30239724199943)) (node (lf 1360112928808026126) (lf 136904298930377) (lf 3359035) (lf 1360112928808026126))) (node (node (lf 44533509529617) (lf 1548349) (lf 66527500755017) (lf 3219847)) (node (lf 3959644171) (lf 12175328513094859710474) (lf 1085497268139327664) (lf 131953073193006)) (node (lf 7046897705) (lf 696403) (lf 25636634718) (lf 7046897705)) (node (lf 132503030849705) (lf 6510321741) (lf 3293515) (lf 132503030849705)))) (node (node (node (lf 79187223900077411688054791) (lf 102816485367955) (lf 1135028616360984732) (lf 3408225)) (node (lf 7748434236364146507923) (lf 1540272) (lf 1630361895557480490) (lf 123154966773776)) (node (lf 8117414157133615939724) (lf 44535523106831) (lf 138555110105300) (lf 123159127523406)) (node (lf 129205167038635) (lf 12617996333166656897046) (lf 3375377) (lf 129205167038635))) (node (node (lf 5033287691) (lf 31339772796951) (lf 123709823844560) (lf 3506539)) (node (lf 118207768879239) (lf 127007486189767) (lf 13429734148749316948012) (lf 131951596797976)) (node (lf 15100813465) (lf 53331750412361) (lf 66527500640313) (lf 138553498501216)) (node (lf 12684992683) (lf 66526426767385) (lf 3359023) (lf 12684992683))) (node (node (lf 1171471) (lf 1414163272303001626) (lf 1612345848116068390) (lf 3473779)) (node (lf 119307280507017) (lf 14564270279) (lf 13577380161132188991568) (lf 1753174)) (node (lf 100617059377319) (lf 132505178595473) (lf 14020102025498287898684) (lf 100617059377319)) (node (lf 96768768688294) (lf 9150593986187843240088) (lf 3506491) (lf 96768768688294))) (node (node (lf 97317584773263) (lf 11658900734476825231388) (lf 13282196226605859799080) (lf 3441021)) (node (lf 102265051635858) (lf 113263389532298) (lf 6644457523) (lf 113261912113206)) (node (lf 11879653513) (lf 14363033811) (lf 8658034801) (lf 11879653513)) (node (lf 16174686381) (lf 8389369933) (lf 3457359) (lf 16174686381)))) (node (node (node (lf 11208351879) (lf 102266796662930) (lf 778327) (lf 3539297)) (node (lf 954848893111279762) (lf 178126521466952) (lf 129758144512202) (lf 136349106503696)) (node (lf 53328528777241) (lf 12322848423588720590862) (lf 2040039) (lf 136353267253326)) (node (lf 129205167022219) (lf 119311441649815) (lf 3490077) (lf 129205167022219))) (node (node (lf 13624254603) (lf 1396146124410372118) (lf 1013430876934635680) (lf 3309933)) (node (lf 963870386017198214) (lf 118211393151111) (lf 132507057873101) (lf 113260167282716)) (node (lf 1417385) (lf 62128917192781) (lf 13872528070709319761976) (lf 138553901154406)) (node (lf 15906349229) (lf 123709622509769) (lf 3506479) (lf 15906349229))) (node (node (lf 113809185431691) (lf 103916399583387) (lf 15504007367) (lf 3252619)) (node (lf 972861642219094152) (lf 15638077641) (lf 132507057856721) (lf 1966192)) (node (lf 819750800968704134) (lf 123709085524113) (lf 139104127525053) (lf 819750800968704134)) (node (lf 1450033) (lf 6241738779) (lf 3547567) (lf 1450033))) (node (node (lf 114910844690577) (lf 16980091067) (lf 136905372803273) (lf 3408255)) (node (lf 33537319477275) (lf 6241787981) (lf 203416228479026) (lf 131953610063926)) (node (lf 32438747504683) (lf 6241853525) (lf 3187075) (lf 32438747504683)) (node (lf 132503030800529) (lf 53332555702301) (lf 3408215) (lf 132503030800529))))) (node (node (node (node (lf 1204363) (lf 3959857203) (lf 139103322218701) (lf 3359067)) (node (lf 10134659219) (lf 12684992669) (lf 1117020816129196200) (lf 83572547584016)) (node (lf 85837127663781805736280084) (lf 15906480331) (lf 8389566517) (lf 123157785346106)) (node (lf 58827026554891) (lf 16443449557) (lf 3416479) (lf 58827026554891))) (node (node (lf 7305658333200028598407) (lf 12148170901) (lf 106390194929471084095537232) (lf 3457383)) (node (lf 47830433718279) (lf 1630279) (lf 68727060930667) (lf 100065759117336)) (node (lf 10805813401) (lf 114363102478534) (lf 1761463) (lf 131955757547606)) (node (lf 3288703019) (lf 66526963769431) (lf 3195173) (lf 3288703019))) (node (node (lf 13624369291) (lf 66524279136297) (lf 1884387) (lf 3457393)) (node (lf 31337759301641) (lf 5436416071) (lf 139104396091565) (lf 131951865233436)) (node (lf 30239724216359) (lf 62128917192721) (lf 2072701) (lf 138554572243056)) (node (lf 1360113478899417126) (lf 136904298930389) (lf 3506487) (lf 1360113478899417126))) (node (node (lf 927820697673220230) (lf 103366643761306) (lf 66528037642343) (lf 3473785)) (node (lf 1946378251) (lf 8560262142083443769480) (lf 132506990739632) (lf 123156980039726)) (node (lf 3825541159) (lf 8855446076609772716176) (lf 1139544861982818492) (lf 3825541159)) (node (lf 132503030849709) (lf 1558297153620230170) (lf 3342661) (lf 132503030849709)))) (node (node (node (lf 4764852231) (lf 3691405331) (lf 139103053652125) (lf 3539291)) (node (lf 12013723795) (lf 9298010295745849426076) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 121508719730837) (lf 15906611405) (lf 139104933028053) (lf 136351925076026)) (node (lf 102816082665643) (lf 48934106587159) (lf 3547567) (lf 102816082665643))) (node (node (lf 900803498022609030) (lf 1098981675319574676) (lf 123709890961617) (lf 3391851)) (node (lf 100615582834835) (lf 56630687883271) (lf 68726792478765) (lf 123155503644696)) (node (lf 15100813469) (lf 113813011087502) (lf 66528306077753) (lf 128657893703776)) (node (lf 7315267629) (lf 66526426865689) (lf 3162411) (lf 7315267629))) (node (node (lf 112710479093899) (lf 11511308765289616048152) (lf 57731273482279) (lf 3359091)) (node (lf 48932092911641) (lf 7047094345) (lf 1974385) (lf 1490998)) (node (lf 56628540203047) (lf 132505178595529) (lf 14020102025498824900700) (lf 56628540203047)) (node (lf 97318524510375) (lf 123709622395033) (lf 3391803) (lf 97318524510375))) (node (node (lf 82208726765350394861289480) (lf 68723570860061) (lf 66527500754985) (lf 3375485)) (node (lf 102814874558611) (lf 129206509478091) (lf 7852548179) (lf 136351119769646)) (node (lf 11879653543) (lf 5704933395) (lf 8658067577) (lf 11879653543)) (node (lf 11879702673) (lf 8389402717) (lf 3342667) (lf 11879702673)))) (node (node (node (lf 10134560903) (lf 102266796671155) (lf 794719) (lf 3440993)) (node (lf 86321931657363) (lf 1540256) (lf 130307900334283) (lf 126453501706256)) (node (lf 8117414157133615890572) (lf 43435743043599) (lf 138555110105268) (lf 126457662455886)) (node (lf 102816082649227) (lf 12617996333166656798742) (lf 3457297) (lf 102816082649227))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 123709823844512) (lf 3539307)) (node (lf 819738705199775878) (lf 113812943986823) (lf 13429788191944845393964) (lf 136349643374616)) (node (lf 15100813457) (lf 62128917192783) (lf 13872528070710125199448) (lf 128658296356966)) (node (lf 15906218155) (lf 123709622509781) (lf 3408175) (lf 15906218155))) (node (node (lf 25839664226315) (lf 1414163272302936090) (lf 1612345298024710182) (lf 3506547)) (node (lf 720660063086346376) (lf 15638012103) (lf 13577380161132188991536) (lf 1835104)) (node (lf 127005338443943) (lf 132506252353741) (lf 139104664527069) (lf 127005338443943)) (node (lf 96768768688270) (lf 9150562459341049888920) (lf 3522875) (lf 96768768688270))) (node (node (lf 114909770817679) (lf 12685107381) (lf 136905372803303) (lf 3539325)) (node (lf 102265051635850) (lf 128656552321162) (lf 203417436569682) (lf 123157516910646)) (node (lf 15637815465) (lf 14228807826) (lf 8658034785) (lf 15637815465)) (node (lf 132503030833297) (lf 8389369885) (lf 3490127) (lf 132503030833297)))) (node (node (node (lf 13355835527) (lf 1482805) (lf 778319) (lf 3162467)) (node (lf 954862087519248530) (lf 1679561) (lf 129758144512170) (lf 138548129792016)) (node (lf 53328528777233) (lf 12322848423038629232654) (lf 2040023) (lf 138552290541646)) (node (lf 837765199746654346) (lf 14564384919) (lf 3522845) (lf 837765199746654346))) (node (node (lf 10403045515) (lf 100617260679318) (lf 1859683) (lf 3342701)) (node (lf 963870385950048390) (lf 127007486173319) (lf 132507057873069) (lf 117658213859356)) (node (lf 1482921) (lf 53331750395921) (lf 16712114393) (lf 131957099724906)) (node (lf 15906218125) (lf 136904298930391) (lf 3522863) (lf 15906218125))) (node (node (lf 113811198713999) (lf 102816351084699) (lf 15504007335) (lf 3375481)) (node (lf 972865490711134344) (lf 14027399305) (lf 132507057856689) (lf 2031736)) (node (lf 1035927981531660455) (lf 132506252353681) (lf 139104597410012) (lf 1035927981531660455)) (node (lf 62125695688749) (lf 5570650139) (lf 3178821) (lf 62125695688749))) (node (node (lf 6493974569610265067656) (lf 139100906021045) (lf 136905372803241) (lf 3441023)) (node (lf 51129237069845) (lf 7315529805) (lf 2007157) (lf 136351656640566)) (node (lf 58827026571307) (lf 14564368595) (lf 3227907) (lf 58827026571307)) (node (lf 16174686353) (lf 68725987057693) (lf 3424599) (lf 16174686353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcaa3a5c2db0549 0x188a3a6c32f05a6 0x19942dc46238cf6 0x1cca3a8c6250e9f) (w 0x1ac23a9c72d08ce 0x10403247558766 0x1cec3aa872c8eaf 0x1d6633286628eab)) (q (w 0x198e33186650c89 0x16d21e2c3c50549 0x199430b45b58cf6 0x1d6e23385368c2f) (w 0x16462c886790ad9 0x184c3aec67b0cf1 0x1d86216875f8ada 0x1d6c22886230cbd))) (q (q (w 0x19ec2e6476388ce 0x1ce41a386968b9b 0x1b741a3868a8ecb 0x189e2c586268ecf) (w 0x1d7432f476988ae 0x1d2a3b5c56d0ebb 0x1dbe196876d8606 0x19e633c867b0c81)) (q (w 0x12dc2f1865d0c75 0x6640ed44b7853a 0x1dce0a781c68ee3 0x15b22dac5b50c81) (w 0xa9c19646838d06 0x1b340cc86d08eeb 0x1dbe3b7832e8eef 0x7223bcc4170dad)))) (q (q (q (w 0x1b34368877b830a 0x75c02184a08efb 0x1e0625d84e48eff 0x18523c1c4bb0939) (w 0x10ea3c2c6710ce6 0xa2c370478786a2 0x1e2e30d86188f13 0xa6a2fac6490be9)) (q (w 0xd6c21d478d83f6 0x1e4630d85f68f1f 0x16242e147938b7a 0x181e33d86068b13) (w 0x16342ea47958c26 0x173e33985ce8f2f 0x19ba3cbc7970c19 0x6e414746078c0e))) (q (q (w 0x179a3ccc2970536 0x1e6e2d6829d0b0a 0x101c201834d0549 0xc9a3cec4370876) (w 0x19fc2b6479f8576 0x101c1a484388cff 0x1e741e783c9054a 0x101c20182a48f43)) (q (w 0x1e960c286da8f47 0xf123d3c1bb0531 0x83436743c58776 0x1eae2c585ba8f53) (w 0x3d607b800701e9 0x1b4a07bc3490549 0x16342e347ad883e 0x1ec633285fe8f5f))))) (q (q (q (q (w 0x197c2fdc67b0bf5 0x1464186855e8f67 0x23405f47b5854a 0x16ec32486808f6f) (w 0x1ee60e585bb8ada 0x72c2dfc58f0b7d 0x17ce3d885f28f77 0xa623dac7b50871)) (q (w 0x1b7a3dec28903ca 0x83411e47bf874e 0x1f0e33986708f83 0x50a3e2c1e90285) (w 0x177c14e47c783ca 0x4ec2c285ac8bbf 0x161c32884fa8b0b 0x16b60f487c68b0f))) (q (q (w 0x99a3e3c27d04c9 0x65c00447c984fa 0x1f360cc81d48f97 0x17023e7c1f10529) (w 0x8f412a87d18b9e 0x1f5610682548fa7 0x18223ebc35b0f45 0x17f62fe87d98ce6)) (q (w 0x1b4a3edc56f0dc1 0x15bc39947dd863a 0x15dc36f47df8ae6 0x15e439947e18dae) (w 0x1d3c2e147e38aea 0x1d3e0fa82988b87 0x43c04f47e58512 0x1f72087c22b0716)))) (q (q (q (w 0x16362de858d0bee 0xcb4193804300c9 0x17de043810e8b7b 0x11523eec41d0da9) (w 0x110436d445588ce 0x1cb42bb873a8fcf 0x139c16e84868fd3 0x7a40ec47eb89d2)) (q (w 0x15dc3a247ed82aa 0x98a3f1c7e30e62 0x13aa3f7c2770426 0x191a3f8c2db05c2) (w 0xfdc39a458b8b16 0xc3426646478d82 0x18b633d862c8fe7 0xda41d147f58cbe))) (q (q (w 0x194e332865286d3 0xc0c17b47f78ba2 0x193a3fcc32d065e 0xc34265464f8cf6) (w 0x154a33dc4eb09ce 0x18b433747fb8a02 0x1ffe33985c08ffb 0x1982400c65f0a79)) (q (w 0x170c0e648038f86 0x1694335857a8b87 0x61c402c13b0002 0xecc29d418782fe) (w 0x202628086de900f 0xc2328c6730ca1 0x202437042e385c6 0x15f42bd80009013)))))) (q (q (q (q (q (w 0x15f616982c48af7 0x9e4405c1b30529 0x190a0d2c1a50342 0x8c19646438f86) (w 0x94c3e8823c901b 0x15f4195480f841a 0x6cc0d1457d865e 0x204e33985b69023)) (q (w 0xa5240ac20d0471 0x4f409f81fb051e 0x1c3c0c286ee902f 0x206e0ed86cc9033) (w 0xa9240ec145029e 0x53c0e6481f869e 0x163e2c785d69043 0x201a2ebc4a50aa9))) (q (q (w 0x53c22b48078492 0x17362e6866e9047 0x128a412c3ff0a9d 0x127a413c045008e) (w 0x10c2514829894a 0x78426d482b8082 0x119c29e482d868e 0x20c625d849e905f)) (q (w 0x75a419c3890825 0x9b42b148358332 0x136a41cc4ff106f 0x20f6233883b868e) (w 0x157a3e8c7d1046d 0x1474223483f8976 0x210e29284469083 0xcbc19582b306cd)))) (q (q (q (w 0x211e1c38518908b 0x21261f484ff0ac5 0x157a319c6490c65 0x75a425c565045a) (w 0x75a426c1b50372 0x8b428c484f82de 0x124a428c5650abe 0x19cc3174853830a)) (q (w 0x215e27084c890ab 0x139242cc58f04a5 0x16d40e4485b88f2 0x18be409862e8b6b) (w 0x17aa409c3890ac9 0x140438f45eb8cd6 0x217e1a8843490bb 0x5e2430c27d0ac5))) (q (q (w 0x20ba431c2d905ae 0x129c2aa482f8ad6 0x219e25384d890cb 0xcba312c6650c49) (w 0xe1415246658576 0x21ae159832690d3 0x13942748177090d 0x21be02382f690db)) (q (w 0x21c61db83bd0549 0xa92439c35109d1 0xb541524875879a 0x18263ff860890ef) (w 0x76a3ffc38106ed 0xd3407b48798336 0x16d62da84d881ef 0x1e9a43dc7ab0391))))) (q (q (q (q (w 0xc9a3d3c7f3037a 0x9ec20a47f386a2 0xd6c152487d84fa 0x10ec185843690ff) (w 0xa7c15183d71103 0x1e6e3cd813a9107 0x221614d81b9052d 0x221e21c82db086d)) (q (w 0x802444c3870abd 0x218c162488b82ee 0x22361a3842c90c7 0x111a325c61b0c95) (w 0xd6421c446188c2 0x1d7429d488f826e 0x2246280875d8ada 0x19f2449c75f0851))) (q (q (w 0x15b41f088958fb2 0x105c2b983ef112f 0x226e29184469133 0x8341f186090471) (w 0x4b41b2460986e2 0xa8c1508435086e 0x227e18784ca913b 0x123a450c1fb09cd)) (q (w 0x49c14b48a3894e 0xf3c1e482a4914b 0x21d61e38874914f 0x98a43fc35710fd) (w 0xf92454c229045a 0x213c0ed48ab87de 0xf8c3ca8428909f 0x160c2ed85ee915b)))) (q (q (q (w 0x12722f7c00105da 0x1862457c2ef0982 0xd0c26a46198c96 0x1ebc301446988d2) (w 0x17fc30b84288c97 0xcd619a842c8bff 0x58230bc1f90535 0xa2c14b47af82de)) (q (w 0x22ce33e856c9163 0x224a45ac3ff1125 0x9ec45248b787de 0x19c4339867c9173) (w 0x153c339c56d0ce3 0x179e2f3829c8cfb 0x154245dc28b1149 0x4d43d048bd8cde))) (q (q (w 0x180e30d86028f43 0x19c62b686710aa9 0x1a12017c02f02f1 0x15b412c81798b1e) (w 0x17262ee85c8917f 0x23062b682390d0a 0xc9a461c0a90492 0x95200fc32b003e)) (q (w 0x4d414b48c584de 0xc9c00f82c4918f 0x23261df8434803f 0x10d23b5c76b0eb5) (w 0x15b2465c30f061a 0x119c22846798cf2 0x178e2f1829c919b 0x190e26a86430a9d))))))) (q (q (q (q (q (q (w 0x7a467c2e90941 0xa9407b88d185de 0x17962f2829c91a7 0x183246ac1af096d) (w 0x5e42b6460d8c36 0x127402482f482f3 0x5e412a48d7893e 0x15b444a83e282f3)) (q (w 0x10e41c2843a912b 0x236e13d826491b3 0x139246ec2ab0631 0x15d43ad447788ee) (w 0x201e2bb88068eb7 0x1d8a455c4171155 0x15e444647638aea 0x2276202889c911b))) (q (q (w 0x22b245bc417116d 0x160400048ad882e 0x160e2c180008b03 0x52000c57f0001) (w 0x166404240158b26 0x15fe2d2813a810b 0x4ea2c9c5a70275 0x16ac09d45998b52)) (q (w 0xa762f0829c8277 0x15b22d2c6850ad9 0x19242cb456d8d02 0x166e30d859a8b2f) (w 0x167a2cec61b0b39 0x177400a459f8bba 0x2162ee8084802b 0x16ba2d3c66b0c3d)))) (q (q (q (w 0x19b42c945a98cd6 0xa76336829c8b27 0x1662000c65d0001 0x19742f145998cba) (w 0x16be30885ec8b57 0x17922c0c6110b01 0x176c2c145dd8c22 0x176e18688568b07)) (q (w 0x18222f0c573116d 0xa9c19345e3883a 0x17b617588dc8bcb 0x6ec09e848709d5) (w 0x184643686098996 0x13a230dc0e91189 0xb343cd461f861e 0x11b4237879a8c93))) (q (q (w 0x19ae02281a08cbb 0x1362336c04501e5 0x1ecc1ca46818cf2 0x17cc18f46858a76) (w 0x1ece262886c8be7 0xc9c42bc04305ed 0x6ec26548b7865a 0x1322462c4e509d6)) (q (w 0xa6246ec563037a 0x160c31048df850e 0xd6409684388c43 0x7d40a148e18812) (w 0x239613e856491c7 0xa62340c4a70d01 0x19cc2a948e784da 0x181e30383e291d3))))) (q (q (q (q (w 0x154a342c0a90d09 0x181e13780e90c0e 0x2252475c4a70cf9 0xb1419648ed81d2) (w 0xbdc477c0430006 0x186c27983e291e3 0x6dc26648f38aa6 0x23de0ee829491eb)) (q (w 0x2247cc0a90729 0x92434248fb803a 0x23f625d88d68d0b 0x6c425a85dd0c79) (w 0x12d631084428363 0xe4c24786330c01 0xdc417582ab0882 0x1d6c3fa88a28c43))) (q (q (w 0x1dd231ec5010882 0xcc421c477580aa 0x17be17d85ee8feb 0x1e6a303c3f70c0d) (w 0x136a259c4b30962 0x23fe297829b03ba 0xa6c14b81b90401 0x197c47f853c9203)) (q (w 0x14f632f85370c82 0xa6247fc26d052d 0x1352481c1f504f2 0x129c26a49058cf2) (w 0x237646e855e920f 0x23ce1fb80e911e5 0x992484c22d0ac9 0x2436071890b8406)))) (q (q (q (w 0x127244bc2eb112d 0x103c152490f860a 0x161431f440d881a 0x22261c288888c7f) (w 0x129c2a7491190a2 0x2456291886c9227 0x13e248bc1ff0531 0xb4c27249198886)) (q (w 0xb74273491b85ae 0xa0c0a1491d89d2 0x24860ff829a923f 0xc0446a49238256) (w 0x235623384d509b6 0x244a315c5850c55 0x89410c49138a02 0x249e1358267124b))) (q (q (w 0x24a616d82e10f01 0x24ae05a80b10011 0xe4a496c87f0871 0x6cc335492f8556) (w 0x17dc070493184ca 0x13522fbc29701be 0xedc21b49338962 0x11e44624935925a)) (q (w 0x11e42234937853e 0x24e625d878111ae 0x37c0708087013d 0x27e1ff842a810f) (w 0x1274251830f11e9 0x16642d8818c91eb 0x24ee3af842a831b 0x157a3c2c7850aa9)))))) (q (q (q (q (q (w 0x12f424e493d898a 0xf0c1dc82a4927f 0xf4c1e582a48773 0xe14185874a8787) (w 0x1d2e25e84e487a7 0x12944a0c28b0ac9 0x144413f85629287 0x99c0488218928b)) (q (w 0x16a40c5494784c6 0x194c27b45a98afe 0x8b428d49498cfe 0x252e43f87808a37) (w 0x24ba4a6c33109d5 0x21fc3a5492f86e2 0x253e25285608e97 0x1582483c337120d))) (q (q (w 0x9e414a4951898e 0x179617485e492a7 0x7a479c26f11e5 0x67a4aac32705aa) (w 0x17ac1764957836e 0x130c2b045df8bbe 0x23e61d488f88bd7 0x13e24acc61909b1)) (q (w 0x21424adc507040a 0xcaa4aec2a50982 0x257e17984a30082 0x17a249fc2ef127d) (w 0xa140a1429d853a 0x104a4b1c28912c3 0x52c22949658542 0x8cc29c446f88de)))) (q (q (q (w 0x25a6145856292cf 0xa5a4b5c2a708a1 0xc14434496d8256 0x25be13e829690d3) (w 0x207a4b8c30709c9 0xd3c435481f8696 0x234614f88d090d7 0xaec3cf88570659)) (q (w 0x25ce15988b690af 0x2312304c3070c11 0x1824436497592e2 0x25de23d88a08c13) (w 0x195a167c2cf08a1 0x131442846578c06 0xa8c26448518546 0x223430c84da92f3))) (q (q (w 0xdc41ca497b868e 0x25fe1b8839292fb 0x26061f085fd0731 0xddc1d1498386e2) (w 0x26162de80050036 0x25724c3c79704ad 0xb5445b495d8f46 0xb5449488b69313)) (q (w 0x258c14b498b853e 0x263e2ac8294931b 0x10ec21c83cd0f45 0x18d63c886349323) (w 0x264e152830f09c9 0x21d24cac0a90bc5 0x6ec2b049978692 0x1e163c284289333))))) (q (q (q (q (w 0x25661a389591119 0x142e28585090965 0xf8a184c30900a5 0xdc4456499b81d2) (w 0x267e0cc826a933b 0x11ce23884730965 0x268620484050549 0x89413549a3886a)) (q (w 0x100c2b249a584ce 0x22b61f888ac934f 0x76a4d4c19904cd 0x158a427c84f02c6) (w 0x20440ed49ab844a 0x1d2c43a481183b2 0x17cc49749ad878e 0xc1c17a45f38556))) (q (q (w 0xf624d7c4a3093e 0x10e21eac3d50542 0xa0c14b43d986a6 0xcb418288769363) (w 0x17c0ec48778656 0x26d6143891e9367 0x45e08a8089022d 0x7524dbc17302c5)) (q (w 0x9dc0a149b982ae 0x24413149bb84f2 0x47c35d49bd84ce 0x270610684f8937f) (w 0x1faa4e1c2290431 0x7224e2c13d03ce 0x4f40d149c78b7e 0x114408884f02c6)))) (q (q (q (w 0x65c4934811909e 0x272e10682369393 0x273638381850e5d 0x12723e8c7d104a9) (w 0x124a4abc4a312ae 0x273e0e4862f8c5e 0x20124e8c2a708ad 0x104a0a4c1510292)) (q (w 0x5462b18561061e 0x13ea4e9c1e10d1d 0xa7415849d5841a 0x275e1858366853b) (w 0x254a4ecc5bf038d 0x200c29c49db83ea 0x146e2ad851a93bb 0x15422adc1bd0999))) (q (q (w 0x53c39648039006 0x231416b832c93bf 0x101407b48c5869e 0x265c4c849e18876) (w 0x279615a87a293c7 0x279e1e989890f45 0x86a162c2d70589 0x134402421b844a)) (q (w 0x110427c404b8096 0x27a623e84e4809b 0x27ae24f83070945 0x1b4c4f6c05b0d15) (w 0x27c6155831c93df 0x1bda4f9c33b09b5 0xffc21449df93be 0x27de25f849e93eb)))))))) (q (q (q (q (q (q (q (w 0x27ac24f855b04cd 0x216642c85a48ab7 0x16ce0c585810b65 0x27e625283e911c9) (w 0x75c0ea803f11f5 0x27ee10c826091f7 0x27f613389bd11f5 0x15942b083890a31)) (q (w 0xdc4280860693ff 0x181e1b886069403 0x1462501c281128d 0x131c4e248139026) (w 0x63c4268266938b 0x145e4098516909b 0x204e19c83470e35 0x28161f783f10d95))) (q (q (w 0x139a503c87f09d5 0xbac18c4a098976 0x282e280869e8633 0x27ea506c21904d5) (w 0x25f2047c261011e 0x110437c45ff8bfe 0x283e13b829693f7 0x982508c30f0991)) (q (w 0x7a40a18277042a 0x26ba509c1d103ca 0x6642514a158332 0x28662248462942f) (w 0x286e14f82a10829 0x221a323ca050c8d 0x129c36d4a1d9436 0x15845088562943f)))) (q (q (q (w 0x7540cc867a9423 0xd641ae82a49443 0x6c01081d886b3 0x7b40f381428043) (w 0xc2c3d184129447 0x1922512c389081a 0x6b40b4822105fa 0x135c2a8854f09aa)) (q (w 0xcdc21541698ae2 0x76402081a28c93 0x28a623384d6944f 0x7de0fb81fd0285) (w 0x24da0fec27d0529 0x20fa49bc2a110fe 0x159241fc4bb1212 0xc6a484c561144a))) (q (q (w 0x107c17586830f22 0x1e2c1f8842a944b 0x9fc2b04a2b8d06 0x9fc14a4a2d8a22) (w 0x13741e98544945f 0x188631086d29463 0xe941c282a51316 0x147436a86d90a8a)) (q (w 0x108c3bc85110a3e 0x1e8c1e685449467 0x28bc26f8a330dae 0x129425d86db1462) (w 0x14444a28a2d061e 0x28be2ab8544945b 0xf4c518c1fb09d5 0x28bc2734a3588fe))))) (q (q (q (q (w 0x28be23f8a3503f6 0x7f251ac87f0869 0x28b40a18a3783f6 0x22840fd898e945b) (w 0x228623f854508fe 0x15124c7c37109f9 0x12ec2b04a398a22 0x13f413687e71477)) (q (w 0x182c2c7865304aa 0xdc4074899b0c1e 0x10361f4840d0d76 0x1034305c2850ac5) (w 0x13742af440d8832 0x103436b87a3086a 0x147c36786d5041a 0x1b6451c847d0a42))) (q (q (w 0x22840a185110a3a 0x182a206ca2d0da2 0xa142b048a18a86 0x22841c282a5098a) (w 0x11fc23e85430286 0x15742724543881a 0x28cc43a86d69143 0x1b6c2b084a5098a)) (q (w 0xf4c45085110f02 0x228451781429143 0x1b3a450c543081a 0xd543104a2d8a42) (w 0x147436c829b0272 0x1de428785630f12 0xf0c43a82a50daa 0x129426286db0772)))) (q (q (q (w 0x151c0fd84e71412 0x50c51882db074a 0xee64508543081a 0x22841dc85110c15) (w 0x10363f386d88773 0x23a22a1c2eb07c9 0x129c482460b89fe 0x61424846218ae2)) (q (w 0x1e4e3c981ca9143 0x1592342c3ab0d09 0x17c19548e987d2 0x1cd42bb8748920b) (w 0x1da42b647df8fbe 0xeac35447698882 0xeac3724a2f8e1e 0x1a9429085270dde))) (q (q (w 0xeac35746a58dc6 0xea439946e3874e 0x1ab2372c6e30d6e 0x1a8a518c7210766) (w 0x7a414d4a338766 0x1b9451887289473 0x7941448294947b 0x290602081d4947f)) (q (w 0x1b52521c2df0061 0x148429386df074e 0x1aec1a3809e948b 0x46409881270d16) (w 0x1dfe0cd877e813f 0x1e3a520ca4103b1 0x238a523c29f114e 0xd7c4f748e383f6)))))) (q (q (q (q (q (w 0x195c27e4a4986a2 0x76232bc37112fa 0x2312525c17702e6 0xbdc3a648c5853e) (w 0x11fc33d42f7853e 0x293e13d8296949b 0x7cc528c1f90285 0x10e41db80f694a7)) (q (w 0x295e438843a94ab 0x296643f83590401 0x1f7252dc09901c1 0x6ec2ed4a5d871a) (w 0x146e1c4851a8bb7 0xc22049c0930ffd 0x49c4d8403d807a 0x1ffe09886168613))) (q (q (w 0x219a371c6e31461 0xd3c4f448678ae2 0x1fee2b787fa93d3 0x25f2432c57110c9) (w 0x107c2f6497d883a 0x24be20f892e8bdb 0x192216dc2db1315 0x147c48a46498af2)) (q (w 0x241e2bc8906922b 0x293243bc38510ed 0x15d43b5498b827a 0x22462b788908ed7) (w 0x2562321c5710c85 0x10744c049598af2 0x27e2bc809e9303 0x2f229ec5750a79)))) (q (q (q (w 0x11a205dc0bb000a 0x106447c40bd8af2 0x23e620e897e88d3 0x244a324c41b0c91) (w 0xf4c43b49138aea 0x272600389c892ff 0x24e244bc41f112d 0x10842f94939853e)) (q (w 0x260e20e89828be7 0x132246ac57511a9 0x16c18e4a31836e 0xc7620c82ab0672) (w 0x1fea526c45f088d 0x11042294a5f87ee 0x9422d89b694c3 0x298e142829488b7))) (q (q (w 0xce434f4a658286 0xce435e4a678e3e 0x6dc0d146bd8d12 0x28d2534c1d51482) (w 0xa7c2654a6b9436 0x17ce17585f294db 0x1400d821b047d 0x29b653684868437)) (q (w 0x23ea537c92f0da9 0x4dc34548fb808a 0xcdc19d8a718dae 0x1cf4233874894e7) (w 0xe041b2843494eb 0x179a53bc2a10546 0x1240cf45e78a06 0x246253cc49f093a))))) (q (q (q (q (w 0x1c5248cc57f0b4e 0x2253dc6950676 0x29fe0318a7d80c2 0x2a0630985fb12f9) (w 0x1fea541c9b5052d 0x10cc2b14a8584de 0x1332543c285052e 0x1d02544c49f13d6)) (q (w 0x15f2545c73708ce 0x2562546c00305e6 0x25f43904a8f894e 0x2a4e280872a9523) (w 0x17b254ac2eb0929 0x6644fe45ed8662 0x2a6600280f2952f 0x4e254dc08d01e5))) (q (q (w 0x19a1aac35506a2 0xc8c24e4a9d807e 0x19ac1324a9f89d2 0x2a8613b81410fde) (w 0x140468161047d 0x2a8e25d88e482c3 0x2542552c1fb0529 0x21c24a8c4c70a2e)) (q (w 0x4dc14b4aa78812 0x2aae10981429553 0x1d1a556c1e512a5 0xfdc3644aaf8a02) (w 0x1fbc0e782949563 0x6a42d44ab384ee 0x16a60f482948353 0x26f4133804701e5)))) (q (q (q (w 0x2ade2338538956b 0x29421efc3df09f9 0xa5c14d827904ee 0x46408f868b1573) (w 0x2aee2908808823f 0x2af60f981f91555 0x1b6a55fc61910cd 0xbac4514ac185d6)) (q (w 0x2b161fb86ba9587 0x221eac43107a9 0x25f2563c0ef01e2 0xa040a14ac98756) (w 0x27fc4bc85188503 0x6ec4ff49799422 0x6ec24f4acb92f2 0x7843454acd9512))) (q (q (w 0x29b6536867a959f 0x3ca568c60312f9 0x4c455c4ad382c2 0x15bc33987fa95ab) (w 0x114a56cc3f715af 0x21ca56dc7e708ce 0x7a44dc487383f6 0x9ec08f86ba95bb)) (q (w 0x2b7e15586d2823f 0x7ec13685d709cd 0x1f0c13c82770286 0x47c198842b0c2a) (w 0x1b8436b83ff0ae6 0x1de413d86bb04fa 0x185656b86de8baf 0x9b42eb8ae188fe))))))) (q (q (q (q (q (q (w 0x1de413c82770286 0x1aec13e86e107fe 0x13aa2ebc6d704f6 0x1de413685d715c2) (w 0x1aec13e86e107fe 0x9dc0a181fb04f6 0x15122ebc6d704f2 0x15cc449460b8c16)) (q (w 0x1a8c309809e95c3 0x147c36a83a90b22 0xe9430581770536 0x47c30a857315c2) (w 0x9e413b814304da 0x1b8436b83ff0ef2 0x1b7413d86bb04fa 0x5d42fb409f8bae))) (q (q (w 0x47e09a829b086e 0x15122ebc1350535 0x19a305c51b0862 0x9fc132461580ee) (w 0x1c5c0a786f495c3 0xa540fa83b895c7 0x614317877a95cb 0x1c242f987048c5f)) (q (w 0xa241dc45f38e16 0x9f41314ae595ca 0x2ba613e856095cf 0x2bae0a2817b03a9) (w 0x2bb637981850df5 0x1d82577c5771275 0x68c0eb4af18aee 0x1aea579c003003a)))) (q (q (q (w 0xa1414b4af581d2 0x2be657a825895ef 0x9624b0c961052d 0x27642d247a58f4a) (w 0x1bfc0a7873a93b3 0x2bf62b8856c95f7 0x1332105c20b0479 0x180c54843118622)) (q (w 0x27561b889d4899b 0xf5a548c1ef0531 0xcec3404387870e 0x261c1f24aff8ae2) (w 0xfe61fc85dc930f 0x1daa580c5010aa1 0xcf44994b038a02 0xcd61d88334867b))) (q (q (w 0x2c021fcc3fb07f1 0x14bc2a84933894e 0x152c27c4b0589ae 0x12de18084b6960f) (w 0x10aa584c6330921 0x2a4c3b54b0b87de 0x129c5848afc961b 0x12443fe8550961f)) (q (w 0x10dc20283588ffb 0x2c4647088a70876 0x12362aa848d07c9 0x1a4a589c2870285) (w 0x49c14d483d907a 0x2c5418485ac962b 0x15c41a38b0a962f 0xd1c1ff893a9617))))) (q (q (q (q (w 0x2c662b887790e42 0x1f3a58dc349114d 0x12944744b1d844a 0x35c00c82e291d3) (w 0x26da06bc22b01b6 0x3dc21a42e3803a 0x2c861f8899a963f 0x281a591c37b0a19)) (q (w 0xf1c21b447d88fa 0xf241ac4a07925a 0x5e2592c4370872 0x275c1954b27841a) (w 0x15d455b49d78e9a 0x1fc418782a49653 0x51c11b4b2b89d2 0xfbc2a94147848e))) (q (q (w 0x2cbe0c28858965b 0x102407b88750875 0x102443a4b31880a 0x13f2599c4390876) (w 0x196c22184f91646 0x2c8e2bf85850b4e 0x2cd607680eb0b01 0x13a259bc55d0529)) (q (w 0x4dc1ec4b398976 0x2cae1c28b2a9677 0x13aa59ec3a50869 0x1e8c21b4b3f86a2) (w 0x2d0e0c282529683 0x13f2587c441161d 0x7744a64b458882 0x2d1e0578008929b)))) (q (q (q (w 0x2d2613683e90ac5 0x125231fc63f0971 0x2d2e22088b310aa 0x214a5a6c4810549) (w 0x21d421b485385d6 0x2d461ae87a2969f 0x2cca5a9c1331649 0x8fa202c40510fe)) (q (w 0x35e112813f01ae 0xa5c14d81f912c5 0x2d5e28086ca96ab 0x1b825acc3ef0dc1) (w 0x28c4be4b5b8bc2 0x2d7e1d385e096bb 0x208a5b0c06303b1 0x2444e14b638556))) (q (q (w 0x2d9e03181da96cb 0x1a6a5b4c9bb0f9d 0x1a464098691066e 0x10a41a383a70e89) (w 0x15c439848138856 0x2db605486a296d7 0x1ee25b7c4c50ac9 0x6844de47b9829e)) (q (w 0x1d825b8c219000e 0x22a410c4b73866e 0x2dde1f7874696eb 0x3ca5bcc3ef0d3d) (w 0x1e4c4f84b7b807e 0x1fdc4ea4793829e 0xbfc0d847f78faa 0xf920d8c54f0aa6)))))) (q (q (q (q (q (w 0x22cc49d87d905f2 0xc54c43ed87da 0x2df611481429533 0x73240cc8190e81) (w 0x170c11e45bb8b76 0x2dfe0a786d88b87 0xf2e1e5809b01b5 0x1b6a5c0c20d131d)) (q (w 0x6cc0a14b8390a6 0x2e1e2538642970b 0x2e125c4c1bd09cd 0x53c5304b8582ee) (w 0x2e362bc86dc9717 0x24be38c892f0e6d 0x50c5c7c28912a1 0x2e4e2208a949723))) (q (q (w 0x2e5636b85730dc1 0x2e5e0ee89ef0ef5 0x1d0c39f8ae50e81 0x258c3a781429733) (w 0x2b3e56786dc9737 0xa625cec5bf0396 0x15cc3a34b9f8262 0x1dec38c4ba18af2)) (q (w 0x61439f47198e06 0x5041004ba38e1a 0x4c44904ba5827e 0x26fe4df868a974f) (w 0x50a4e9c9d30e19 0x16d25d4ca0f1206 0x1a4a2dac17b094a 0x1c9c35f872b1632)))) (q (q (q (w 0x2eae0dc81429633 0x1b5436f83a712f5 0x2eb656786dd0d16 0x2c4a5d7c1310535) (w 0x2c4c4524bb18612 0xa5a5d9c3091627 0x2eae507829b1756 0x2b9a5dac3470ec1)) (q (w 0x7d414a4bb78406 0x2ed65da868a9773 0x1aea5ddc119052d 0x25da08ec6a3023a) (w 0x7fc09c4bbd8976 0x1c725dfc297052a 0x1a1a355c6ab0766 0x1aac19c869d0766))) (q (q (w 0x1d22355c4290856 0x1b225e0c6b90766 0xfbc5334bc387fe 0x1b1a5e2c42d0852) (w 0x2dda5e3c74707fe 0x2dde2148b79111a 0x1aae35583ef1781 0x2f2635c83a90e55)) (q (w 0x2f125e1cbc30e91 0x1d7c5bb46ab8d56 0x2dde1d486d48ebf 0xa6a5e2c35509d1) (w 0x2f360fc8bcb8256 0x1a2c090c1210d45 0x1ca45498552979f 0x4ac48b4bd18e56))))) (q (q (q (q (w 0x2f56145896c97a7 0x29e25c7c141171d 0x2e3c2238bd78976 0x2a325edc52517b3) (w 0x2a844bc4bdd9056 0x2efa5efc27d1556 0x2a8441f82970212 0x2e3c55582650286)) (q (w 0x262a5c7c27d15ca 0x247c14b4bbf83f6 0x1c9c586872297c3 0x1b0a586c729147a) (w 0x1d0a361cb570eb6 0x1d125f1c711030a 0x1cec3a08819161e 0x84c5504b0f8e92))) (q (q (w 0x2aac55e89528427 0x1a6c505875a9543 0x2ee255ec69d0eca 0x16444004bb98512) (w 0x28de51b8b8e9003 0x17aa4ccc9991421 0x119c40045eb8512 0x1c9c5b98712971f)) (q (w 0x130c28b85ea8e27 0x2f344da45178512 0x4843458bcd852e 0x19ea5f2c119023a) (w 0x2f9e09e81fb08f6 0x2d6e36f83b316b5 0x248c3454be98a42 0x3045f4811d0242)))) (q (q (q (w 0x2fa6404876a8243 0x2fae36e85250db2 0x148436f83b30242 0x464458811c8243) (w 0x2fbe425814297db 0x7ec2744bf19772 0x1f9c45084a517e2 0x1b440e18bdb0db6)) (q (w 0x12942af4bf18db2 0x177409d81df1452 0x13fc2818505049a 0x119c3b583431002) (w 0xfa417e8bf10dba 0x48457888930662 0x21542c886410766 0x1b7c29286d91166))) (q (q (w 0x4840608bed0a42 0x464527811c8243 0x4840608a450bc2 0x6ec52841df8dc2) (w 0xd1c47289450d16 0x7f4449876107d2 0x1b7413e82970232 0x2b4a17ec423146e)) (q (w 0x2f7c5738265033a 0x2f540f981f91542 0x1b7c233897b0d16 0x4640fe81dd05fa) (w 0x28dc36e827d052e 0x108c060812103be 0x291429286d90386 0x4860dd82008183))))))))) (q (q (q (q (q (q (q (q (w 0x6ee09389b50525 0x27ba0efc4671059 0x67c02081c9151a 0xa1c0ee8acd02f6) (w 0x70c09388a50536 0x1a6c2538a288083 0x13217ec69f0d32 0x1cda416c73f155e)) (q (w 0x24ce39c873d1266 0x49c18488e30535 0x1b74522876a92f7 0x148436f880912f6) (w 0x149436c80c10d46 0x9bc55d8552946f 0x19bc51b86bb07fe 0x154e36886e10b22))) (q (q (w 0x30414588a50d45 0x3043514a378aa6 0xfa41988bf0949f 0x215452288930ec2) (w 0x154c29285211166 0x2a860988b5494a3 0x148432081df0dbd 0x294436c86dd0b22)) (q (w 0x2a8434589bf0a4a 0x154e2a98a37149e 0x2f1a51bcbc71125 0x224c3b08abd068e) (w 0x2c62527c5910cbe 0x14ac2118a4f074e 0x1d963b28866949f 0x2b9c13281610cd9)))) (q (q (q (w 0x19b613e89db1556 0x1782528cab50945 0x22e44df86e1148a 0x29162a980c10d46) (w 0x7f429281fb0cd9 0x119c2938bac8cdb 0x149436c85210dbe 0x22e44df866d0dba)) (q (w 0x154c3518ad5148a 0x1af2060c1c30182 0x224c3b08a6707fe 0x1ad41d487268aa7) (w 0x1a241a386c68d7b 0x7d45c482988d13 0x1d3e143874e948b 0xc42533c30510dd))) (q (q (w 0x10844f841bf837e 0xc6620f83188623 0x145a210c4171641 0x7410d45178282) (w 0xcf62b8833c8437 0x209219ac41b0669 0x15d4514441b8ae6 0x27c620b8b0a904b)) (q (w 0x25420efc57503bd 0xdfc53b49518282 0x586048816086ff 0x2c4223ec2a108f9) (w 0x10644094125824a 0x105e20b85fe8833 0x2cb219ac5770669 0x107c2a145ff8ae6))))) (q (q (q (q (w 0x107620e8656883f 0x50a2a1c5710d01 0x21743ad46578fde 0x1ce2340c71b0e2e) (w 0x50a409c745105a 0xfc4344482d836e 0x22b2344c8930ec2 0x2e9414a485d81d2)) (q (w 0x6cc0d048ad850a 0x29de253872e9453 0x100429b84730aa1 0x2b5c12587590f86) (w 0x9bc448867f1166 0x113427b44738a02 0x193c3ac88f90a6e 0xdc433786750bf6))) (q (q (w 0xcc423284ec889b 0x1dec188845103ba 0x197227bc05b0556 0x12b4257836b040e) (w 0x1104450894909f2 0x194c2b686330a02 0x30436b44ad8cfe 0x197629286d88bf7)) (q (w 0x1a8a55dcbeb0dbd 0x2b4e36a8abd8756 0x1c255dc6df1576 0x19f2037c06f129a) (w 0x292427284a507ee 0x29c063804b00de 0x1a2c125897d014a 0x165435186e10d76)))) (q (q (q (w 0x5b4232867f0f62 0x1d742c8865f0a6e 0x1b5455e8abb1012 0x4dc09a86df00df) (w 0x31e08c85fb025e 0x1ae22cacadf0db1 0x2b4434145fb8756 0x2b9c101898e929b)) (q (w 0x19724c7c49102f6 0x27fc252898f0fce 0x1b6c0e1827d0426 0x2f1427b86d2931f) (w 0x13de34581dd159e 0x23e44a482a90bcd 0x72402b858306e2 0x228425282fb09ee))) (q (q (w 0xeac34587e71696 0x180c3c886d50d46 0x189c2d285bf0d06 0x1b6c0c2856d0c66) (w 0x4bc4c786d10cba 0x194c2b68633026e 0x253405380a50cfe 0x1a8c06386df0756)) (q (w 0x1b5406086d7026a 0x27fc2528824814b 0x70c4568acf0dba 0x19b433c827d0dbe) (w 0x4bc0e185250db2 0x29e06086d7026e 0x1b6441284a514f1 0x164432085251086)))))) (q (q (q (q (q (w 0x29c5ed8acf0dba 0x31c0e180a50a2e 0x1b7c06086d7026e 0x78434c40a58a42) (w 0x2092053c1851746 0x2ea2063c4a70cf2 0x297c36242a98f1a 0x1d6c33080c70f86)) (q (w 0x11343fd44f78a02 0x140427b86c707ee 0x38c1018260889b 0x1c9c063872484c3) (w 0x1a82063c72b0e46 0x14041d58a2f0c0e 0x26d456c86be89ef 0x160e136872b0e52))) (q (q (w 0x2ac4387837111d9 0x2b5a2f3c6c90e92 0x181e39987350c8e 0x128422685251265) (w 0x2c6c4f781c902f6 0x19bc1d2856d0f56 0x11361e4876d0b22 0x129422683f70d7d)) (q (w 0x14041f485510872 0x1b842c8866f15ae 0x774480811f0dbe 0x9ec0e186070536) (w 0x29455d829704da 0x113655d8ad50182 0x14dc39f84ad0e19 0xfa421b83a50eb6)))) (q (q (q (w 0x24cc3708ad70a02 0xa3c0208b0f018e 0x70c2928ba5088e 0x1eac2c8866f0cbe) (w 0x6e436b81dd0ada 0x29414b826d0536 0x106060844d1576 0x31e56b83e91649)) (q (w 0x1b2c5a983e91335 0x9b41b880c70e22 0x31e45987d91762 0x160c06381250bcd) (w 0xa5c36b80410c2e 0x3042268abb014a 0x31e453843a8083 0x49609e884314f1))) (q (q (w 0x26d435d811b00dd 0x2943c686a30d16 0x1b7c02081ff0082 0x29414b80c10dae) (w 0x24b2037c0a50536 0xfa4226c4370792 0x1b5c13686e115ae 0x10403782970182)) (q (w 0x10629086df014a 0x84410380570291 0x2cbc3bd84ab13b2 0x1294092872f030a) (w 0x1cb432087ab104a 0x14942c8856d0d2a 0x1cc438381430c2e 0x9b406081c30e66))))) (q (q (q (q (w 0x15e14d81dd052e 0x1be26489e71221 0x10ec35985ed0d61 0x1362060c3a50756) (w 0x526252855d0fea 0x24ba037c06f0f39 0x206406085f30ef6 0x70c4f781c90e32)) (q (w 0x1b740a4812500de 0x1ec43d585f50daa 0x164433f856d0c82 0x77444181c30a4a) (w 0xa6c30b828900ae 0x29414b827d15ee 0x1e8c3da406f8082 0x1bc08f83cf0792))) (q (q (w 0xa5c13e828900ae 0x258c052804115ee 0x15e0528041052e 0x1be21b88470ac5) (w 0x1e8c3ce80f71311 0x1e345cd40c18806 0x2940208af700ae 0xcec18840418a42)) (q (w 0x1b8c3a9880080af 0x4960de8a88814b 0x52639283ab0d65 0x1d6a103c1e90d99) (w 0x68a108c8250cc6 0x55452081d5013e 0x81c14a813d0d9a 0x200c3ad44ad8082)))) (q (q (q (w 0x1ba43528501094e 0x1bb437786eb0de2 0x129c22087fc8993 0x1cac39387250e46) (w 0x2b2435145839526 0x160e2c1867f0f62 0x18b43378ab110c9 0x1cec25384410922)) (q (w 0x160c3a487450e82 0x5ec12d823f0146 0xa3c264815503aa 0x9b425685d7025e) (w 0x8c42928207052a 0x12b609e813f0082 0x105a264c041040d 0x160e36b86e107de))) (q (q (w 0x1b4411f820310b1 0x9b458685830146 0x6641478127147a 0x1b340aa81d502f6) (w 0xa5409e813f0232 0x17b60aa87cc8b07 0x160c097828f0d9a 0x12b409e813f0082)) (q (w 0x12b629284c9052a 0x1a7420c8347157d 0x1ca43a487450e82 0x19bc48944198e66) (w 0x164439a87310e5e 0x4643238419149e 0x84220cc1ef03ba 0x1cb4108c4a70a02))))))) (q (q (q (q (q (q (w 0x1d7c39a87310e5e 0x1a72264ca3d03ba 0x1d243a28741151e 0x49c51e84c90e66) (w 0x4640ee81ef0832 0x149402086cd052a 0x13260cc86568833 0x160e51e81190ebd)) (q (w 0x1cd43988b030e59 0x1b022c1ca3d0b06 0x1cd439087071402 0x160c45285f3949e) (w 0x22945e145838232 0xd1c3b0893b0dca 0x1ccc39487450d3a 0x7940f784c90b06))) (q (q (w 0x1b342568119052a 0x106629284190082 0x65c079808d047d 0x160e1318265039e) (w 0x195e39383ab0d69 0x19760f28aab0b05 0x198e39183ab0d61 0xa52336c5010dc1)) (q (w 0x1b3409784ad0cba 0x84232ec0410832 0x1c4438687090756 0x84638586a90e0a) (w 0x19e641284a70dc1 0x1a6639e826f1265 0x1dac33c85010e85 0x1caa33cc6c30d32)))) (q (q (q (w 0x198c41284a70bf6 0x19bc36e86790292 0x8442c886410cbe 0x4bc32e86df11ee) (w 0x2a5a0a4c419026a 0x84636684c903ca 0x1b7436c866d0ed5 0x1a8454286b88bf7)) (q (w 0x1afc1378bd08cbb 0xfa432e83ab0e56 0x19bc26d8331086a 0xe9423385910c82) (w 0x1b442fd86630cae 0x84436f88f70bf7 0x4bc25680410292 0x5262928419026a))) (q (q (w 0x28f45f48a370e61 0x8462c8866f1266 0x10043b581690a71 0x1d4c56b8501094e) (w 0x1cd439886c10e5e 0x24cc1088131149e 0x1644320865f0cde 0x84613689b50232)) (q (w 0x1d243998bc30ce1 0x1d143a084a7136a 0x84613682110e92 0x100613c81991511) (w 0x1b8445a84730d5d 0x1b742c8865f0d86 0x106608c8a3d0da2 0x46420c81310be5))))) (q (q (q (q (w 0x179c3944419936a 0x100420c89b50bcf 0x1b3429284470422 0x8460a484ad0082) (w 0x2fa439e84730d61 0x10062c8865f0d86 0x10661d584f70d71 0x92c1d783b50965)) (q (w 0x1ab42a8853903c6 0x1064549872b0d26 0x19bc200866308ce 0x1b7436885910cbe) (w 0x9b44dd86df0bf6 0x4d409b85250497 0x12b40a48211025e 0x8463e786cc8293))) (q (q (w 0x27c200c0410292 0x11ce53687ea8833 0x154c3378b010e69 0x2f0c3c244ad8b22) (w 0x154227bc7330e92 0x164445a866f16ae 0x1b8408c84a50dae 0x4643f584a509ee)) (q (w 0x205c51e829104da 0x154e0a484010832 0xc9c26e834f005d 0x68c4318a9f0936) (w 0x754520821b00ce 0xa1c0a181550fda 0xa442a9812b0506 0x10643668525088e)))) (q (q (q (w 0xbe0a484010082 0x290411f821b168d 0x126c2be434f83b2 0xa841ba455383ae) (w 0x3d42758095090e 0x111c05784a30646 0x154c0e980610012 0x13dc1a78159095a)) (q (w 0x8ac23984a504da 0x14943f581bd051e 0x5663398bd0815f 0x181c1d386710e91) (w 0x2c74057864702b2 0x1fac25281bd051e 0xbc0988127102e 0xa4420c86cd0a4a))) (q (q (w 0x464020840104da 0xd54304402f8292 0x8443180670fe6 0x2904240825b047e) (w 0x5543f6867b03aa 0x9e44dd85250bda 0x4dc09a812f0f9e 0x1fc4535402183e2)) (q (w 0x2c02057c4870542 0x1b7c37085910cde 0x149440b87eb094a 0x7c4010840104da) (w 0x524017812f0d9a 0x7a45d540218082 0x10401086cd0536 0x52652786d6805f)))))) (q (q (q (q (q (w 0x5240acc9bf0dad 0xa6c0f785250bce 0xa6c0f281e917c2 0x8402086cd005e) (w 0x9e602086cc8293 0xa5c0f481ef0495 0x52402086cd0a4a 0x7a414b89b50042)) (q (w 0x92e01080410d9a 0x10ec4aa83cf10d1 0x27cc19886810872 0x282c320865f0a7a) (w 0x1b74233876b0b22 0x10ec52180e0869f 0xe941a786d886ab 0x8ac06b80b306aa))) (q (q (w 0x7bc0f481dd051e 0x5245d8829703ca 0xbc366852503d2 0x8412582970082) (w 0xbe010829b0dbe 0x1b3406bc1f10535 0x104010802f0293 0xbe1a285dc8043)) (q (w 0xa5c0f481e5123d 0x4c14e40418536 0xdfc1bb401388a6 0x92e4dd82988457) (w 0xa7639c81e10d2d 0x51436e8adb0db1 0x862938020868b 0xba1a7c34716f1)))) (q (q (q (w 0x5a2017c13b0682 0x5a61da83af0966 0x3ca1a0c3f71509 0x149c13c416182c2) (w 0x1b7c3b586d884f3 0x266427f8a3d0dba 0x2cc004435584fa 0x2343f7819706aa)) (q (w 0x2b2c5708ab3047e 0x9e40f481e51556 0x160a046c02104fa 0x7a4555808d025e) (w 0x8413c827d03ca 0x17b2046c02103fa 0x2ce28b84c903d2 0x23414c8a0f1595))) (q (q (w 0x9e4059827d0a4e 0x9f413c87cf0042 0x1df436d408d8042 0x1cbc3a98a608167) (w 0x15921aac7310e5a 0x46c34543778f46 0x209208dc6a30d76 0xdfe0ee8291129e)) (q (w 0x5541d7ca2703a9 0xba200c1e9076b 0x136c281802f8956 0x1d4c3b58825049a) (w 0x1cbc35780a50d2a 0x162c5da872d0e66 0x77436e8a3d0ada 0x87c09c828b052a))))) (q (q (q (q (w 0x8451f84010286 0x29604682790232 0xa14126c1ef0529 0x28fc2008143014a) (w 0x29604682790042 0x136c2818167005d 0x1d4c3b58b8f104a 0x1ccc396856d0b16)) (q (w 0x1cbc1aa86950e62 0xa1414a81dd0d12 0x19fc3128143043e 0x9e40108a3f0802) (w 0x20f4391402f811a 0x1b7c1d38727074e 0xa1414a81dd0dae 0x4c4093802f0286))) (q (q (w 0x15b42c58119014a 0x9e40108a3f0802 0xa444cc402f811a 0x19fc3ac875b09fe) (w 0x28fc2008963052a 0x1b7c56986d90dba 0x9e4010802f026a 0x29cc188402f811a)) (q (w 0x1c4c39040a58da6 0x26cc02a86d9014a 0x1a0c0aa87ed0f22 0x7bc51e81190286) (w 0xa5414286dd0272 0xbc28b813903de 0xdfa052c02104f2 0x1cb4399876b09fe)))) (q (q (q (w 0x162c51e8119176a 0xa2c14a86dd0ada 0x29601080a517aa 0x4c409386890dad) (w 0x2bba1aac119014a 0x1c8c349834711aa 0x1b7c1d683b1074e 0x46436b856d0b16)) (q (w 0x1c9c1d387308833 0x4c41aa84190e8a 0x842458547014a 0x2d7411f402f805e) (w 0x5ec36882530406 0x9b44b1815503aa 0x1d6c27f837f052a 0x1d642c586df0db2))) (q (q (w 0x19fc2b686030b1e 0x1b7436a86830b4a 0x2960108279011a 0x4d40528ad30dbd) (w 0x28e40a1402f805e 0x2bdc13c87bd014b 0x107a017c021005e 0x3a41f886490f2a)) (q (w 0xbe293802e86ab 0x12ec59c8a9f0c29 0x1fb42008a410436 0x5243e7844702aa) (w 0x7c44e28a630286 0x23401782790386 0xa2c03740218042 0x176c2b2402f8816)))))))) (q (q (q (q (q (q (q (w 0x102c14584390532 0x86292802080df 0x236233883b05f9 0x23439e87650e6d) (w 0x86e02e8a8c82ab 0x159a13cc3f1082d 0xbcc19542fd894a 0xdc45a2440180ba)) (q (w 0x12b63d982a48833 0x2f5c41881b512a1 0xa7c183886c8993 0x2f5a27bc8b7064e) (w 0x26aa2a9c831036a 0xb6406e45678452 0x207c19342d985aa 0x179e19182f48b07))) (q (q (w 0x107e36d841f0da5 0x1f72037c12f00dd 0x1e8c21a45f38a4e 0x1b7431e86d88bf7) (w 0x120c01682e68c0f 0x18f60c286d08c2b 0xefc1db83bd0959 0xc3c308465786a2)) (q (w 0x197627b82b310da 0xefc438830d1221 0x198e27f8860861b 0x15ac32287590a72) (w 0x17ce2f986ce8cdb 0x123c01c814f0351 0x83410284570aa2 0xa9c252846f0922)))) (q (q (q (w 0x13dc4368441009a 0x193c3e185230db2 0x197c33086230c5a 0xef435182490a76) (w 0x15ac42f83a50782 0x17cc3d687dd0ef2 0x6a636d86df0a02 0x1eb430385e50ec5)) (q (w 0x1b6422086dd0a02 0x1de40d48523167a 0x6a636d86df0fba 0x1d6422989670099) (w 0x190432286230c9e 0x1b64233844109aa 0xd4436e8523094e 0x15ac36d81a90662))) (q (q (w 0x17cc3d687dd0ef2 0x21c20d4c6df0a02 0x12f4438453b85de 0xef429d879f10da) (w 0xe6c19345e590be 0x1eb43ee87790a76 0x1b840d48779086a 0x1f7443887788c0f)) (q (w 0x19ce29187dc8ce3 0x92433cc1350d45 0x1b42340c5f30ef2 0x6640ec81451396) (w 0x1b3424e8323093e 0x136c25281dd159e 0x199c2e4858b09aa 0x10dc34085390cd2))))) (q (q (q (q (w 0x111c33885f30ad6 0xd2433986d908ce 0x14040d4833106a6 0xd4436e86df0dc2) (w 0x147c3d687790c0e 0x195c3bc41a98fba 0x50c10f85928c0f 0xac40f281e90bd2)) (q (w 0x7540ee84db058e 0x123c24a84ab02f6 0xa9c366832705d2 0x11bc0a2814f02a6) (w 0x18b42c58453119a 0x119c32f86670c46 0x110430386dd105e 0xe9434085230db2))) (q (q (w 0x29742b584350872 0x17cc3d683130fba 0x1b7c36d87790352 0xac63ee87791192) (w 0x83425288e50da1 0x193c2c5804d09aa 0x13fc29c865f0cce 0xcc42f9856b11ba)) (q (w 0xd24438879d0d02 0x1b6423386db0352 0x1b7436f87dd0a46 0x1eb43bc82b106a2) (w 0x2572026c7dd0a3e 0x232421a83b7077a 0x20dc12942b18ef2 0x1b4429c820d09fe)))) (q (q (q (w 0x1914336858f0eb2 0x12940bd84d50c9a 0x17cc2b5849d0946 0xc343ce86810662) (w 0x19cc36c8467088e 0xac41a886dd0dbe 0x1de43ee81a9009a 0x20744e542c78f5a)) (q (w 0x193433685c90da2 0x157c252849b09aa 0xb1c19185f30ad6 0x1a0433986d908ce) (w 0xd4436e879d0dbe 0xac41988779061a 0x1f743d681a9009a 0x77441a86cc8b27))) (q (q (w 0x8ec26d86d1029e 0x28c2e4858b102a 0x14e41d186690cce 0xc842c984ff0706) (w 0x1b6423382c70646 0x15ac36f86810ce6 0x1b7407b83310be6 0xac4186879d06a2)) (q (w 0x1de40d487dd009a 0x1363ee851f0f5a 0x13aa0d4cb6d0da9 0x274419342b183e2) (w 0x228c27c82e90466 0x19bc311862d0c9e 0x129c220856b0a9e 0x1e7c18288568467)))))) (q (q (q (q (q (w 0x1343bc83510cba 0x1e8a163c7ad0fba 0xb1c27b830d8566 0x1eb4026877906a2) (w 0x2772163c7dd0a46 0x15ac28089130466 0x17cc3d6804d07d2 0x101c4b9423388ce)) (q (w 0x1de411986e10f46 0x1b6c3d687dd009a 0x1b842808b868467 0xcc41a484330182) (w 0xb1c36e84670466 0x1341f487790db6 0x148c36c86df0f5a 0x294436840c18fba))) (q (q (w 0x71c4e5817b0522 0xac40ee86cd029e 0x1d6429c846509d6 0x19dc33a85bf0b92) (w 0x1b8425285010a9e 0x15ac3d189151346 0x1b642f9804d07d2 0x1e1c34083510a46)) (q (w 0x1f7444d893f10e2 0x286a119c7790f5a 0x1e1c158c04d025e 0x1eb43ee877910e2) (w 0x74403a8984858f 0xcb41638b391062 0x1e1c11982a10566 0x1de41a8893f10e2)))) (q (q (q (w 0x8ce3ee889b0f5a 0x1152163c20d15f1 0x1b340a788210eea 0x5ec16386d10332) (w 0x1f0c2a784a5093e 0x19842df858f0c46 0x1a0429c86690cbe 0x1404434843b1346)) (q (w 0x15ac3d186e111ea 0x1eb402683e90ef2 0xb1e36e84670be6 0x1f741de82b10875) (w 0x2edc36842b18ef2 0x20844e5823702f6 0x17242df85f3029e 0x13ec05183688647))) (q (q (w 0x17cc3ee820d102a 0x127c2ae8ab48693 0xd2436883838332 0x172432783230d9a) (w 0x15ac29c86690cbe 0x1343bc840b08ce 0x72c09b8ace8693 0x272c27dc5c50f56)) (q (w 0x153e2f98779029e 0x41a2c9cb37093d 0x205406186bb15ea 0x17542e8859d0b12) (w 0x126c2b0826d04a6 0xdfc351859302f6 0x13420583e90f42 0x464158834909fe))))) (q (q (q (q (w 0x1542f9820d064e 0x19343d682b3065a 0x1a0436e8669105e 0x8cc16383bd0876) (w 0x1b7c3bc889b0182 0x30e3ee85230db2 0x7a42c9817b15f1 0x30c2c787a10c2a)) (q (w 0x153c366806300be 0x1a042f986d1041a 0xcb402a83bd0876 0xac420587ad0566) (w 0x8cc29186d9058e 0x1b7c3ee889b0182 0x8da061c04d0ef2 0x18a422984f109f6))) (q (q (w 0x17cc3bc814f0646 0x41c1c186cc820f 0xac420583490186 0xc9c196868100aa) (w 0xb1c1de82b30876 0x226c3d6804d0ef2 0x30411986dd08ce 0x1b7c3ee85230db2)) (q (w 0x41e0cc86cc8187 0x205411d86d1029e 0x92429c86690b92 0x127c051892b0d46) (w 0xbcc19084a50746 0x1b8447a85010c86 0x10bc07b879d0702 0x119c06183310866)))) (q (q (q (w 0x1b6406082330dba 0x1de42b5889b0a46 0x1eb43ee804d07d2 0x1f7428f86df0be6) (w 0x9945708280809b 0x3063c084c90902 0x13ac17381750059 0x30e0cb884e805b)) (q (w 0x1d1a119c04d0b21 0x1d12140c5750ade 0x1b6a158c56f0ae2 0x1b5a163c6d3112e) (w 0xa842084321979e 0x53c2dd4323853e 0x12fc0a14327809a 0xd2627584e908fe))) (q (q (w 0x1b721bfc30b0c3d 0x4bc5994381943e 0xa0614087488707 0x214a208ca770e61) (w 0xd7421d44f1894e 0xd74099843a89f7 0x25c05880d88267 0x2c625d891c812f)) (q (w 0x1b7206cc29f12c9 0x1c722a7c6d3066e 0x1b722b5c7150aee 0x1cba2c8c6df0aea) (w 0x1b340c288190aee 0x7d4276459384a2 0x17a63dd860e8b77 0x95227dc13709f5))))))) (q (q (q (q (q (q (w 0x4ac54845f395ea 0x18561de87a28c0f 0xa022ddc4c70b75 0x53c34642818562) (w 0x15cc38f42b18d2e 0x2b0c36e461f8e2a 0x1cd2311c6e10db6 0x53c37e44118822)) (q (w 0x2dac39a462d8e72 0x26644a946439742 0x2252322c27d1422 0x173430d464d809a) (w 0x1341c943418682 0x10b6026842c8727 0xf92214c04d0851 0x1341f143e5809a))) (q (q (w 0xf8602683e087c7 0x109a215c04d0855 0x1341cb4427809a 0xe660268398872f) (w 0xf9a1cac04d0729 0x13418d43e7809a 0xc7e026831e8637 0x224a2c6c04d0b19)) (q (w 0x13444645cd809a 0x193e02688908c37 0x230a32ec04d1181 0x1343ae4661809a) (w 0x169602685a48ccf 0x22ca334c04d0cfd 0x134341466d809a 0x15b6026856c8ce3)))) (q (q (q (w 0x22fa339c04d0d09 0x1344794675809a 0x19fe02689588cef 0x266a340c04d0ec1) (w 0x1343104683809a 0x1a1602687688c43 0x24ea344c04d1291 0x1343b54693809a)) (q (w 0x19f6026867c8d2f 0x5e234cc04d15ad 0x1344c34179809a 0x1a960268afe8d43) (w 0x2bf2356c04d15e1 0x13424646b1809a 0x1ace0268b2e891b 0x28aa2a1c04d0a85))) (q (q (w 0x1344ec46bf809a 0x1b1602687b88d87 0xfb2365c04d0f25 0x13459343ed809a) (w 0x1b960268b8e8dc7 0x27d2374c04d11d5 0x13435546eb809a 0x1bb602688008d57)) (q (w 0x2dca010c04d0041 0xc1c478404d809a 0x1bbe1a884e9003e 0xd4443a854112e1) (w 0x1c1630183968de3 0x1a820d4c1a90d9d 0xc7c36946a181d2 0xc7e1cb86010bea))))) (q (q (q (q (w 0xa52300c01d02c5 0x2da457941b5836a 0x58c00e81d7036a 0x1c4e572898b0a3a) (w 0x7540da8b690345 0x2b944c587131482 0xd5c26e88d68347 0x95c3cb8682836b)) (q (w 0x1b4435d8af506e2 0x1b540da843507d2 0x6d60bd851f0a82 0xd445e2849b003d) (w 0x1c4e4d6854489bb 0x1c4a38cc3710731 0x8b428f84dd036a 0x9b40978135051e))) (q (q (w 0x11f457287cf0536 0x68c0cc851d088e 0x2cfc4158a14836b 0x740b189b7102e) (w 0x6d409781d503ae 0x14742238ae50536 0xb8c0eb401d8346 0x64c273816383aa)) (q (w 0x14740d1801d097e 0x163c3ea8a2c803b 0xfdc13786830c1e 0x1b84368837115ea) (w 0x1b540978ae50d76 0x147c36a41a38a3e 0x1b643f3841c836b 0x16340e6428f8daa)))) (q (q (q (w 0x1b3c36c8595029e 0x209c0038a0c85c7 0xcc4171817b135e 0x262c59f84eb13de) (w 0xa4413b814308fe 0x68c2908ae5026e 0x2602171c51d1082 0x165436d837105d6)) (q (w 0x1514271843507d2 0x128c369828f074a 0x3cc54c803f0afa 0x99c55a82030452) (w 0x4bc1318947137a 0x147c09a85210352 0x170a147c1a3052a 0xfdc0a783e3121a))) (q (q (w 0x1aec36786d906e2 0x7242db87d90dc2 0x217c1f48982883b 0xcac15382e90de2) (w 0x1544f78a49065a 0x774147817b083a 0x4dc09782e3052a 0x4d429081a915ca)) (q (w 0x21040d189db0a3e 0x1b3428f86d50a3a 0x68c0f8801c8347 0x15c436e401d8a42) (w 0x66452841a38dc2 0xb8e595843a851f 0x1e2c213441d926a 0x11f62bb83a70ce2)))))) (q (q (q (q (q (w 0x12fe08983d301c1 0x19d226ec00711f5 0x1294467458d830a 0x179e18185e68b87) (w 0x1282378c3b30851 0x2d9c53e4713956a 0xdd405080948e43 0x2861b8864c812b)) (q (w 0xdd625d80b106ed 0xd5c3a5847b0959 0x252a1abc29f0546 0xdc41f34377969a) (w 0xee61dc86de895b 0x22da391c30505e9 0x11dc468472593ca 0x11de4f4881f054a))) (q (q (w 0x24b2393c1d50d99 0x101c42847299112 0x1cde3b886cc8e57 0x1e8a3a0c78f1681) (w 0x1d0e21a855710b6 0x1d4e3d184331271 0x24223acc37107c5 0xc0c46b475b8976)) (q (w 0x8cc320475d893a 0x180c564475f89b6 0x161c33647618ce2 0x181a3b1c3710b0f) (w 0x17d42b6460784f6 0x1da613686988ecb 0x1dae52389a10899 0x13aa3b6c3ef0851)))) (q (q (q (w 0xd5436d447b88f6 0x1b4c36886d70dba 0x9ec13343558d76 0x1de6319856c8eeb) (w 0x129c2b882331179 0x75c30081d48ef7 0x1df61a3842a8c03 0x1e8c099c3cf0265)) (q (w 0x143c07b478596a6 0xf92287c4350ac6 0x13d41f3479387e2 0x56c5b344f5952a) (w 0x1df44fc84d88f2b 0x242c11e47ad868e 0x16a40a147b381c6 0x63c50882290f6b))) (q (q (w 0x5042888a108f73 0x76e39081da8f77 0x9fe13f88a90ac1 0x15b431982eb0925) (w 0x1dae094876a8e43 0x199a3e6c2330cbd 0xcc434046678492 0x1fbe2898ae88fbb)) (q (w 0x19ae132866b04c5 0x19e0eb84dd00cd 0xf9a26ec7db0dbd 0x1b4c36d837105d6) (w 0x111c54c80c08fb7 0xe6c27b40c18b7a 0xc1447847f58a46 0x29c4e947fb803e))))) (q (q (q (q (w 0x7a053c1cb039a 0x2104222886d092e 0x21c442f44459136 0xea4540842c892f) (w 0x15cc1ff86928ffb 0x1e4e07487929003 0x10cc3d1843105cd 0xaac382867085cf)) (q (w 0x1c1613786988557 0x15fa401c5010cf9 0x12b2139c27104e6 0x1de424a44ad8c1a) (w 0x6f42ae889e8aff 0x207629080208ef3 0x72233ac20d0ce9 0x19c2410c5bf159e))) (q (q (w 0x7b44dc48258ae2 0xe5c325881483db 0x1b821cbc3ab0152 0x12f423b464b93e2) (w 0xbcc0cd84a288ef 0xd8644e836085e7 0x1dc2417c433052d 0x1dc60cc81d702de)) (q (w 0x2dea41bc841093d 0x10c2f3483b8122 0xf241e7895c8bcf 0x1b742bc86d68793) (w 0x1b744f9868a907b 0x1b7448386e0908f 0x1a1a429c6db0da6 0x4b45a746878752)))) (q (q (q (w 0x1e7242bc9a111c2 0x1af4398485993c6 0x1c4e0ce87128d7b 0x1cc242dcb590dad) (w 0x1a4a348c69114f6 0x2a940a1486390b6 0x22360cc849e9107 0x162c32981551025)) (q (w 0xa6a0aac56d0cd2 0x224608c81f383e6 0x20642c985770e0d 0x15ac572861e8b27) (w 0x187e0f7829a8ad7 0xa9c4c14819826e 0x160c22e84449127 0xa8c49f82ef0696))) (q (q (w 0x943fc42ef853e 0x159c0848ab4804b 0x111613e8ae70f92 0x1d3419585db1211) (w 0x23941838a308e9b 0x8a4132874d14ce 0x66450881d90b5a 0x50a183c27d155a)) (q (w 0xc0c19643b5876a 0x26c40174303865e 0x164440e45ad825e 0x8244ac5210e9b) (w 0x227e290889d89ba 0x148440ec7df1039 0x22ce5728bda915b 0x2b9445ac7e10041)))))))))) (q (q (q (q (q (w 0x1e8a45ec895113e 0xd443ce843905b6 0x149c1c38562917f 0x1bba460cae50522) (w 0x13a4262852510e2 0x1e843d1885f1182 0x230645f88b306a2 0xf8a059c5bf0165)) (q (w 0xdc40598af50c1e 0x154059c6d10daa 0x18be31786da9187 0xf94307858f0f49) (w 0xcac17486d115ea 0x2e411f82031186 0xbda05cc3510d9a 0x77405c800700ca))) (q (q (w 0xadc15984eb0f5e 0xfa445b82d7056a 0x230414f82db10be 0x16b43d088bf026e) (w 0x2b9445988bd06a2 0x2e63698895113e 0x8fe010856f0e39 0x22b415aca3f14c9)) (q (w 0x12ec54f42b783e2 0x148422380210fbe 0x4fc09e87ed076a 0xade0f88525056e) (w 0x4fc40b84bb0769 0x148405742db83e2 0x6f416d82b5167e 0xadc1a8812f09d2)))) (q (q (q (w 0x1b4c3e7829b0a4a 0x2be44a80b903e2 0x24fc51d81091065 0x1143e781a51546) (w 0x111c5558ae704ca 0x9f42928bb9154a 0x2254057856b103a 0x2b8205cc5210042)) (q (w 0x50c3898aab02c2 0x276c13e84bb154a 0x2bc05c812f113e 0x1bba0b0c8950a4a) (w 0x6f659f85270902 0x149405c8521047e 0x1c7a11fc89503f6 0x50c0fd823f037a))) (q (q (w 0x2e644a85250172 0x9f45528aab0cd5 0x276c0b082130172 0x2e20b0c895015e) (w 0x7f413b89bb0bda 0x276c0b081f10f9e 0x2bc1548895015e 0x159c10c40af912a)) (q (w 0x5860a08a028173 0x6f615287f11469 0xa4a11fc3a70851 0xa8c3a542b583f2) (w 0xb6e0ca89f6856f 0x1baa15ac1310569 0x15e43be44298ae6 0x16b62b9876c8ad7))))) (q (q (q (w 0x7a2f6c521128d 0xd442f2401f91de 0xe5e12483968bcb 0xf22375c51f0fe9) (w 0x15c437443c987a2 0xd8615083608dd3 0x232017c12f005d 0x6643dc408d8aee)) (q (w 0x5562bb81548ddf 0x200a372c5750dc9 0x15e402647138ade 0xd861518360809b) (w 0x10da0aac52b02a9 0x9f44a8471d825e 0x1d2e22388fc8e3f 0x9623b6c48109d9))) (w 0x163c3ec885509ea 0x61418d85f90be2 0x27ac2eb00b6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(9,59485062437019035034756677438475403335),(10,130868802688602808906743815),(14,136905372737697),(15,8486466158589753491595),(16,16644497536),(18,8634008563437687357575),(22,4888635183947949998675866315522182),(23,1139547060267548829),(30,111611974123661),(32,11745362077),(37,15717511525130361974661126),(38,508960090113040416),(43,100949475365900790123339790),(51,62266173752290751940788358),(55,139103926231197),(66,130869245464505973024653331),(67,65289816489413132611166344),(70,61149599567608196705159238151102537776),(71,56826413423925238221193367),(73,14832787611),(74,4340960596166344098156036932944019),(75,65289927079803932852248712),(79,15033934011),(80,70374918905882),(82,98967791960224),(83,747788327911460538984306098190),(87,1499214),(88,1139543212648112304),(89,579420622779879858836833959950),(92,1139531664219070610),(93,117659959230615),(94,13577312604388663763017),(96,23112760260770772640995431994406268229267760578704),(97,69520134529876093897367686),(99,1013424279059169433),(107,16174669984),(108,123160135016604),(122,12483526811),(123,123709286916303),(131,129205167022126),(135,121508719665298),(139,8117414157133615882380),(141,85772108693537),(142,85772108308513),(143,123709555024025),(144,8855504605810728960144),(146,76171182140359338062487722),(153,123708548259985),(157,222104838832168),(163,11437526291494759424041),(164,16174546990),(168,9335151502765642449052),(170,5111761502069724527681245322559536),(172,123155772473377),(176,1139513522277163178),(177,8597218666330316988586),(180,4237642504136567911247602031404567272005894169),(188,576493741612089370),(195,32340684347767820887670790),(198,32038452888361113923944458),(209,16913399937),(210,128654538793098),(212,117659959230487),(216,63140926257732844179407098236942032968),(218,2039894),(221,96768298819737),(222,8892344074404670046384),(223,138554573168781),(237,932341341542989970),(239,111225640025575111036100625),(246,1085494515534741673),(249,11611144337),(251,132503232192657),(254,16980074672),(259,11879653422),(261,11437247068317056942099),(264,16174776366),(265,1053945129424298158),(269,8671005660219421368459),(277,8855450581309045489808),(281,3383424),(287,106390195037559124419862560),(293,102816149733536),(294,12617900177),(304,846779545691775003),(313,1747465378990456861),(316,38689205292383031355744278),(319,1139540460647653546),(320,138555110064257),(327,8670987631525918793884),(334,8855473062466562695215),(340,16174768288),(341,4722830402015615115286),(344,8486322008206566809616),(346,103365435662481),(347,1085496718383653069),(354,1049465171377447046),(355,1053955571093045330),(359,13208332681419164295238),(364,905332936777318548),(365,1085496717980688557),(369,8892344074954157195424),(371,76473118393306922014220424),(375,132506923425997),(377,1058470171138973835),(379,1053956125748215946),(382,1139544860908814445),(385,113813212414094),(387,626470203065373612714256285838),(388,12147990681),(390,9335065932723656450247),(392,12322888959833724805134),(396,1504261104783188038),(397,1504246261309063182),(398,100949106403997718168330257),(399,62262926728964229587714062),(400,123155504037921),(401,138553499295945),(403,4722830383870988599310),(410,12987052816778052313120),(414,13577366650333038387277),(416,563016477834625053),(418,13208949749344904732793),(420,9187564045424129376432),(423,9297807593624872656977),(426,72544183262023825264705568),(427,76473708761182573151494313),(428,123709286916241),(432,8855410050012112601245),(436,972895730300797011),(442,9335137998014946705584),(443,76473450479738445022986409),(447,132505983885488),(448,131957099831405),(449,136904298856605),(451,9150688561780017922200),(457,1540279456911474758),(458,1540279456911474710),(459,4464503917492159569945),(460,1540278906820018198),(471,8633913992795529773222),(474,70729023460508926341406892),(476,139104395559032),(481,136903761952921),(482,119311441690777),(484,1139539913442271385),(485,9187437903399454187670),(489,14832836817),(490,9150580475388960710808),(492,1013430876330262673),(495,1666385743230418971),(496,190221686292554),(497,190221686292506),(498,190221686226970),(499,190221015138330),(502,576514083785015322),(508,1824026575072108616),(512,1058460275534078091),(514,9187564039927443488925),(518,15705358435),(520,9298240005718076661856),(523,38689205310397983312052246),(524,1666390692912095282),(525,14020088509751603503133),(526,8892344071655622312096),(527,1558374127755821082),(528,1558298802887548957),(531,12987084341976316444752),(532,12987070831177165439005),(533,12987084341976316379168),(534,12987084341976047943712),(546,9334966834837874622625),(550,1085491220019675289),(554,13208413754460270542886),(557,128106460790951),(560,15235342503),(564,12618009843415447429145),(567,13208413748962376736809),(569,623996742093032377854448730280),(571,75264524660117768534352077),(573,1085494517749383337),(574,544988887400505424),(582,7708172342585058639872488351555610),(587,8892344074404871397580),(598,235851083235354),(601,37783101318056363772248104),(602,3911169165215450349574),(603,37480722275694266527842348),(607,517507299247044817684809220232),(612,76473708761182573218447534),(614,15828315339213513621526),(622,16913465473),(632,109412398870107954765848623),(634,32341717509559933261266961),(635,74962293200719307437891782),(637,123709555286161),(645,37783396502006285545832488),(647,76473745582604879591497916),(651,139104865837229),(653,16443482301),(669,8670983143871089336523),(670,124525262923408076350095440),(673,563012083009585200),(679,131955220553809),(681,76473450479738993235148974),(685,76171182131347188388020378),(691,139102986346675),(693,12987016787981905428497),(694,3473536),(701,213856219643910),(702,8486466158039661658246),(703,576519582752784426),(704,222652312666118),(705,1085484072322023622),(706,224853617901608),(707,70376529477682),(708,3449143),(709,3481969),(710,4722848400468722704410),(711,3547451),(712,16644964481),(713,74962034901242087692312619),(714,126457662332999),(715,3481873),(716,218256548134952),(717,3514649),(718,3514653),(719,3547421),(722,3539072),(723,3187043),(724,12617900201),(725,218258695880776),(726,1585335794821431328),(727,3318091),(729,17531121683048928624328710),(730,586835264922934209310628372494),(733,1139543212446843053),(734,7674777888649368436870),(735,3547439),(737,129204025663563),(740,3547447),(742,576514084792107040),(743,3416379),(747,15100936345),(749,130307833077937),(750,222656742391880),(751,32039633624114613744893962),(752,68725987016736),(753,27808503850348464511860758),(754,74962293205220159091564751),(755,14027415695),(756,1562775462131056654),(757,139104597401773),(758,1121499673859096746),(759,32947139645564275264667654),(761,1414216048928317490),(762,3481935),(763,995414275643351176),(765,1139534415280079048),(766,2842967),(767,1711436585662947388),(768,8486322025807343861928),(769,3514711),(771,102816082534545),(772,623996742093032377856596467912),(773,9187523507530797392033),(774,3514715),(776,623996742093032377856596476104),(778,1139534415615697111),(779,11342708881),(780,3023201),(781,12987016787981636993041),(783,11745362065),(784,563012083009781840),(785,13356577748428912345167),(786,3449191),(787,3481959),(789,198465338834984),(790,8855473083357954695207),(791,70726145277474539223506958),(793,3481963),(794,2974031),(798,102261762416683),(799,37480832969660159670714408),(801,138554573062273),(802,1139544862251368635),(803,138553498763357),(804,12987016787981905813536),(805,12987642797126538493969),(806,70374918864922),(807,68727597629496),(808,3416435),(809,3449203),(811,76473450457220447221768399),(814,576491542320398358),(816,4722911466257004249113),(817,139102986395765),(818,1040449725315760270),(819,4722911482202137485337),(820,3440768),(821,8633923006042299809964),(822,3408000),(824,3506304),(825,38690090862199362336251929),(826,576493191587774490),(827,114860719424489438734409757),(828,15100813336),(829,9298244509318241452204),(830,576529479565672540),(831,34156139337730741036646417),(832,576514084523606048),(833,1558296054108479517),(834,576519583088295974),(835,5608458770086332391440),(836,70376529608786),(840,1080987069696835665),(841,576514084792041504),(843,544999334170386520),(844,68727597662268),(848,3394534208924291514397),(850,4612194984014454849553),(853,7140032177226189380179675566579744),(854,544988887132012576),(856,28455182449),(857,4722848401019082522671),(862,8855446079355061403737),(863,576514083986341917),(865,576487143736950822),(866,4722830383871055749134),(869,255041945181199821217651351566),(881,576493741612130330),(882,544997684231733304),(884,563013732679901276),(885,8892384605152250298575),(886,576527279736946744),(887,76473413374560222181712043),(888,106390195037559124419411993),(898,563016480049291293),(905,68727597793372),(908,188022327394326),(910,123709823844509),(911,1139547061341348013),(912,576520133112619050),(913,121509860958346),(914,626468390562259068385643585740),(915,96768433111086),(916,76473450484242045187334304),(917,1139547061341659341),(923,1058448727910498350),(928,1139543211977146528),(929,76473598080715931871019216),(933,9335137998015282397388),(934,16644964535),(935,132502762291357),(936,2941231),(937,76473450479738445626982561),(938,9150621011629736509529),(939,783720353071489158),(940,190221686333466),(941,9335137998013873062076),(942,1062978719844016334),(943,576522881690370096),(944,576527278595579926),(945,70376529518642),(946,2744448),(947,131951059804241),(948,103912238424156),(949,132506251927705),(950,8892393607402762928297),(951,977397681265098894),(952,1058448728514699406),(953,11142297321521979711530),(954,102815746990234),(955,129204092354606),(956,130307833176253),(957,563013732679901244),(959,1062978716488294539),(960,1139543212648366288),(961,1139543212648317130),(962,139103321661585),(963,1085491219751624864),(964,12684861564),(965,3514721),(966,16174620832),(967,1085491219751575712),(968,3514703),(969,1558298802350678045),(970,1040445325121503367),(971,2842939),(972,1135009372759654556),(973,3099395317540793450536),(974,1139534415280070816),(975,1040449725382910154),(976,139103322103961),(977,139103322218696),(979,1135039063399211168),(980,12214296627),(981,3481903),(982,61151627840740797424909200175296413713),(984,3449175),(985,93698687838108845269540886),(986,103366174040236),(987,963870386218524806),(989,9335174029561348718773),(990,139099966382240),(991,136345952133207),(992,1396148323769171990),(993,3416445),(994,98967926202540),(995,139100771729562),(996,139100771664026),(997,842269349062525062),(998,3088512),(999,16174776495),(1000,18136064262251954405949466),(1001,18136064257745605194104854),(1002,1414163272303042586),(1003,1139543211977187537),(1004,3416411),(1005,1558374127755780122),(1006,941322697374892064),(1007,138555109933185),(1008,16644833409),(1009,136355549806721),(1010,139104395567264),(1011,15704318051),(1012,1117019166458519654),(1013,9150670557827942449320),(1015,1139540462392533173),(1017,1085491219147604166),(1019,4280036471257505914906),(1020,1053956125546889354),(1021,70730646945142892467445960),(1022,38689205287875583437643798),(1023,11342651537),(1024,563003285104230429),(1026,1918659564040838266886),(1027,13872496542762679066649),(1028,16913465461),(1029,12617883819),(1030,936862532081139847),(1031,2213875031462549700630),(1032,579425458483194356600140841094),(1033,916151800548483178192161341490),(1034,1396148323836420118),(1036,15100928145),(1037,93469629595694),(1039,132505379938511),(1040,15975961310911032279054),(1041,13208332681418425950255),(1042,28723617905),(1043,129207784136843),(1044,129207784259693),(1045,129207784038539),(1046,130304208887976),(1047,123709890896060),(1048,1139543212648317098),(1050,1058448728581857422),(1051,136905037275306),(1052,139102985822269),(1053,98416760938639),(1054,16107962497),(1055,1139543212648267957),(1056,2040035),(1057,1859767),(1058,594278926635913260167079264398),(1059,111230030490289986723242032),(1060,139100838338653),(1061,139104060407989),(1062,842269349196808334),(1063,8486322025257252274310),(1064,1139547061341618381),(1065,111230473644551600941629537),(1066,3416427),(1067,1121520015696437393),(1068,1139547610023583904),(1069,16913268829),(1070,38689205292380284388638749),(1071,1085491220020134095),(1072,139104597278907),(1073,9298167889841399398432),(1074,14020088508102268911676),(1075,13577366650333239574576),(1076,121510599155912),(1077,1085485721589465289),(1078,9150670557827942711496),(1079,128656552321179),(1080,123709622509772),(1081,1085497267669557417),(1082,136904298930380),(1083,995414828620832910),(1084,1058442130840731787),(1085,1914056233065988110),(1086,995412079573180603),(1087,132506252378321),(1088,123709555318944),(1089,132503769088172),(1090,1417376),(1091,123709823721632),(1092,139104060383445),(1093,8855486591412219510928),(1094,1062978719843836079),(1095,123709823754385),(1096,11611021345),(1097,896266909220683798),(1099,576519582350196815),(1100,68725986967626),(1101,1859799),(1102,16913465527),(1104,13355929156955920621615),(1105,13356005721448725102666),(1106,12617752729),(1107,123709622419609),(1108,134702725243050),(1109,1558314197057093658),(1111,1139539913509298381),(1112,16979853469),(1113,9335137998012329418926),(1114,16644833463),(1115,1053956675907190982),(1116,12550643865),(1117,16979828889),(1119,1139543211977072800),(1122,9298244509316563935374),(1123,15101034649),(1125,130307229155533),(1126,13208413754460270772294),(1128,8671005660219488985293),(1129,71032878418060948539039944),(1131,1062978719843991756),(1132,123709354016928),(1133,102816283861146),(1135,96768634388637),(1136,123708816728209),(1137,16174710961),(1138,139104060407995),(1139,11812470845),(1140,139100838273117),(1146,9298240006267967611082),(1147,1540145),(1148,188022394642502),(1150,9335137998015013961932),(1151,1310781),(1153,132503701921952),(1154,936862535503962257),(1158,103366642786331),(1159,1062978719844114637),(1161,14020088512500718198876),(1162,1085497266998477000),(1163,132503768924305),(1164,916110691831119367050493263912),(1165,132506990485703),(1168,16174547089),(1169,16174522513),(1170,103916064104594),(1171,842273197286178962),(1172,1139543212648243401),(1176,70729097265498520244568235),(1178,1085491220020125856),(1179,9298244509318174744777),(1180,9335137998013806002377),(1182,1139544862318362829),(1183,1085496717980852429),(1184,139104060407965),(1185,139102986149997),(1186,1139547609687875765),(1187,846779546498138282),(1189,9335137998015416770772),(1195,8670987639222433071242),(1197,1666400588180938805),(1199,1058470171206344843),(1200,139099765014688),(1201,16980091048),(1204,139104597278877),(1205,1612398074985767010),(1206,12617752721),(1207,16980074656),(1210,9298244509318241714379),(1211,132506990731433),(1212,76473708756678421285077164),(1213,16174522521),(1214,188022394642454),(1215,121510599188622),(1221,9298280541963685331113),(1222,16979919008),(1224,1139547610023592096),(1225,8892375600151817486536),(1226,27808503850348464511860761),(1227,1121520016837714127),(1228,9335151511563211866289),(1230,38689205310397983312052250),(1231,1058448728716075162),(1232,123709890822301),(1234,102816485294234),(1235,1139540463198052540),(1236,1058449279075868826),(1238,9187564045425740357849),(1240,12148015261),(1242,12684951709),(1244,1040428282691272873),(1245,12685107368),(1246,103366643761299),(1247,85771571437601),(1248,1666395640378646583),(1249,134702389682322),(1250,9335169526511208620205),(1251,1950085030084952078),(1252,842273197621723275),(1253,1396148323836420134),(1254,8634085135073625366571),(1255,32644945066119525420056590),(1258,1666395639640449079),(1259,72543814313632103021019278),(1261,16174768301),(1263,8486511180284925698087),(1264,8302030247448095752349),(1269,129207784546474),(1270,79170139185167),(1271,113259361722383),(1272,12987070839973862440977),(1277,1035927977034801206),(1278,846779546095444138),(1279,1139547061005811892),(1282,138548934877277),(1283,1121528813467697312),(1284,1139543212648366256),(1287,12550840480),(1288,9335151511563211866284),(1289,6899879516919020281999),(1290,8670987641421523443850),(1291,1058470170803527855),(1292,1053969871657287846),(1293,138553297805468),(1294,1135030814645682332),(1296,623994626140594960057253593254),(1297,132503232192687),(1298,576519581544865806),(1300,1053939631262097546),(1305,83571004678233),(1308,11745435808),(1309,1139544862318485692),(1310,1117015867252736089),(1311,16979976365),(1312,96768768655499),(1314,132506721820832),(1315,1085491218744606873),(1316,1085491219280551951),(1317,128104850071694),(1318,1859751),(1320,8670987631525918752924),(1321,12081045649),(1322,8302025744398761451680),(1323,1013428127618662560),(1324,68009899714159784504950952),(1325,7969808679346547925128),(1327,1711436585998188573),(1328,1612347497450889254),(1329,16980025520),(1331,128657693171867),(1332,8744810635517526139046),(1335,1540348727217815631),(1336,10805313552),(1337,88518270001231),(1338,9298276032309361516649),(1340,8707921672960638042284),(1343,113811198722191),(1345,11275600029),(1347,1139544861244530869),(1349,9150639029324163661929),(1352,103365838373009),(1354,1630361895557521450),(1355,1058449279075877039),(1356,10470252679),(1357,85772310077578),(1358,927826745054322822),(1359,72846488553454369823391887),(1360,16979796113),(1361,1139543212648267963),(1362,16174776489),(1363,1013431426757615773),(1364,15101034641),(1365,842273747646120104),(1366,12550791341),(1367,1135039055613829232),(1370,914334090999971996),(1371,113643749955257346237980728),(1372,12550668433),(1374,83571004612695),(1376,15704121419),(1378,10470006877),(1379,102814874558598),(1380,1540297598852866070),(1382,9298240006267967250602),(1383,131951059410991),(1390,127005338452137),(1393,8486430115490425069607),(1394,16980582641),(1395,139100771729578),(1396,139104597409979),(1397,96768767647783),(1398,8633913996085943459883),(1402,10469466139),(1403,16980025504),(1405,9150620988537844391975),(1410,63145794043468081231188187460934246448),(1411,13651153624428450390066),(1412,1914089222441812010),(1417,98967322075289),(1418,11812446361),(1419,11745337497),(1421,1013429227197423769),(1423,1013430876934668495),(1425,7504798598752546588746912274677800),(1428,13872496542763753201720),(1432,9187491980133442781341),(1433,1121520016233332893),(1434,222655064268806),(1436,1139543212648169648),(1437,123709823770769),(1439,1085495068646301872),(1441,11585037196439035723823),(1444,139104596238397),(1448,1139534415615631505),(1452,16912228445),(1453,1135043452049031193),(1455,563016480385064992),(1456,932341891634348167),(1457,108202661326189092844003375),(1458,134702389682331),(1459,932341341542989959),(1463,1139543211641512124),(1464,579412764798981893891615473836),(1466,9039746869315570581650),(1467,117654254460953),(1468,1134986277444886544),(1470,134702188298408),(1471,126447528566823),(1472,1666385744035799095),(1473,13356496611057450049583),(1474,128105185681579),(1477,13208350699117684908079),(1478,16107184225),(1480,1139547061341290664),(1481,1630361895893065770),(1482,16913268865),(1483,91281500236679177088491567),(1484,1053910490579599466),(1486,15975961310911032246286),(1487,103365905424529),(1489,8855491099955487432747),(1490,1080963428250927248),(1491,16174489745),(1495,11812413585),(1497,11275575449),(1500,16980517037),(1501,1540129),(1502,1139543212648358057),(1503,1135044011470176425),(1504,9298275989428407902297),(1508,9298122867041077305433),(1509,11812446353),(1510,10738704529),(1513,132503768899729),(1515,76473450479738993033724076),(1516,76473708761182573486882990),(1518,8671005666816961405067),(1521,9298212957725321977899),(1522,10201341985),(1523,1135039612953878697),(1527,1139540462862172328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501643,get4 s2501643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c44e28a630769 0xe944388a6e876b 0xcc431884350f62 0x21443f384f5152a) (w 0x1b340c2848b09ba 0x22d412880e9076a 0x2bc36c802109ba 0x298a1dac5250916)) (q (w 0x2aac0a1866b03e2 0x1b4413e871f154a 0x8426e848b076a 0x13a4421875c876b) (w 0x12ec55188b31446 0x13741da86db107e 0x29c405783130042 0x22d409786bb0846))) (q (q (w 0x13d631786d0876b 0x12ec36d821305d6 0x84e36680af094a 0x1d4c33585270165) (w 0xc4c10985610452 0x8426e83e9025e 0x7d414881dd076a 0x7c4366805b11c6)) (q (w 0x22d42118a71015e 0x13b42408b90815f 0x2bc2198a630f46 0x22d41da802109ba) (w 0x157426388828167 0x13740578a630166 0x2be3a683b50042 0x1b7436c859508a9)))) (q (q (q (w 0x1c42059c6d50dbe 0x1e62109c70f0ade 0x5043a787e51206 0x258444e43b5815e) (w 0x2be05783b50f1a 0x1b1a1dac5170285 0x1c3a240c6c90aea 0x1642293c70d0aea)) (q (w 0x2482010c021015e 0x148401040af826e 0x10ac1f78bc88adf 0x1b7a1c6c38d085a) (w 0x17c636b87e10de2 0x75a2fcc5670285 0x2e14272462f959a 0x27ac25e875d09d2))) (q (q (w 0x1a8c5ad86d68c63 0x36c09880308de3 0x64c30040dd81ba 0x1ba61f786e88e3f) (w 0x1d3636c8ab70dbd 0x18c447e474f8f9a 0x18d631a831a8efb 0x5623ccc8630dad)) (q (w 0x1ebe19087a58612 0x1ee643683bd0869 0x264a015c02b010d 0xe4a043c38507a6) (w 0x69c0c643938b2a 0xde12a8253006e 0x63636d88090ef5 0x4720d3c1191521))))) (q (q (q (q (w 0x1b8212ac6d704f6 0xeac155418d831a 0x952155c6d50352 0xd7442b42559032) (w 0x9540d343d39666 0x7bc51c824a834f 0x19c430687da8497 0x92e08c824a84ab)) (q (w 0xd82155c2ab0d45 0x21c41a9835906be 0x178a1acc8e114ae 0x1e5c3ea436195ea) (w 0x178e1378af50d06 0x1b521a0c20d0681 0xfa434c477b8a46 0x1e8c370851d0dbe))) (q (q (w 0x1a8c09a82a88f2f 0x1f3636f86cf0492 0x1dec339c3710ce5 0x9b414b81350d46) (w 0x1b7c26e88090f2e 0x1e8c29286cf0a3a 0x1c4c252886c8a4b 0x1b841f484330e27)) (q (w 0x1e5e3d186df0a4a 0x1da636f87690531 0x1c4c3668a490d89 0x1e5c3b481dd03e2) (w 0x1b8429286d907d2 0x1b3c36f87a309ba 0x1c4c3a786dc8e27 0x1b7c29286a30492)))) (q (q (q (w 0x1b3c3d1880909ba 0x1a6413688c68e27 0x1b7c37083e90e26 0x1484389c56f0f46) (w 0xf84174849c8e9f 0x129428f86d506e2 0x183443285550db6 0x15c4119866f104a)) (q (w 0x1ecc05047698dba 0x147c36786d50352 0x172414786cd029e 0x111c3b4826d118e) (w 0xfa4389874f0d9e 0x209430686770da2 0x16942c782330cde 0x1e8c37086dd0ae2))) (q (q (w 0x268435d85250db2 0x28413084188f2f 0x12440bd851f0daa 0x1e5c36d83810fce) (w 0x19dc368876904da 0x19bc2c788550ca2 0x8cc2d2866d0c1a 0xfa436e8571104a)) (q (w 0x268435d87a30dc2 0x1c4c29286d9088e 0x178c15486d084c3 0x7428f86d506e2) (w 0x1aec3d186e107d2 0x1d3c36787131342 0xac3d1426184c2 0x100c205813f114e)))))) (q (q (q (q (q (w 0x784365402b880e 0x138c242441980b6 0x17f41cc448585ba 0x98a1ccc3710d06) (w 0x1c8a271c2671076 0x7ec23d40438086 0x1f5441c89d488f7 0x1b32292c6510b9e)) (q (w 0x165438c45e39496 0x1454c89268e9f 0x1e5e3ed86d48ed3 0xdc4050890d0b0d) (w 0x1f9655e86de8f67 0x21c23f6c135148d 0x4c22842b7856e 0xabc0a984568027))) (q (q (w 0x25f42fe86828fe3 0x2ac10545fd86e2 0xf3428e88d28417 0xbfc24743c7878e) (w 0xa8c23b42f985f2 0x1c2c220870885ff 0x1fd64fd86fa88ef 0x200e25d890f11f9)) (q (w 0x16d624e85b50945 0x25aa286c65b0a19 0x1824195465b88ca 0x121c1708786902f) (w 0x20243a644838906 0x2cc44cb8436890f 0xdc420684fc903b 0x6c01187f8881b)))) (q (q (q (w 0x19c434084cc9067 0x20e6101840c899b 0xf601e81bf0939 0x20320dfc6030729) (w 0x15cc5cc43958036 0x184061480d8aee 0x49424f40c38006 0x10e458d8436824b)) (q (w 0x1b8431086dc9077 0x7c4223862e8c43 0x1f3a317c199106a 0x3a43644835813e) (w 0x4b609683588d93 0x6640928acd152d 0x210e1d3842886b3 0x215e21b888f10e9))) (q (q (w 0x10e2431c3d1023d 0x111450742e385c6 0x15bc0cc8a17128e 0xcde19b88009107) (w 0x20ea44ac1991151 0x21dc21d489d826a 0x1d6e058875a90ef 0x227e09e8173075d)) (q (w 0x1fe2453c3e90b99 0x28e2456c32f0092 0x116c19648b3824e 0x1d6c59c445b83b2) (w 0x31e09a80c68eb7 0x58a441c27d1105 0xdbc27e48b589be 0x18ec2bd85ab0412))))) (q (q (q (q (w 0x134425c863f0c72 0xd400781af02d6 0x29840e686c30596 0x15b431385a50b7e) (w 0x15fc17d866d0ca2 0xe2428a41af8882 0x8261a8885f0e86 0x10da17dc7650631)) (q (w 0x22241eb43198816 0x94a1b7c4bb1252 0x17242c789cb15d6 0xa3419144b9841a) (w 0x1adc57286b4851b 0x1f02191c5770af2 0x184c3d644d1829e 0x21e228ac2330c82))) (q (q (w 0x9f44d4803f149a 0x18e43b480088c73 0x66408489bd1106 0x15bc4308a111352) (w 0x7a40a18a0f04fa 0x1ab436b463983e2 0x164412a463b8dbe 0x144444a81f10daa)) (q (w 0x18e4114826501c6 0xc1c13e81e90286 0x18e445481d1039e 0xa540f881e90286) (w 0x63c0b041cf84fa 0x5820e7c56f039e 0x95613e856f1016 0xfa413e883d0f65)))) (q (q (q (w 0xc1c44982e6860f 0x2b9436a849d05d2 0x13fc0d4884107d2 0x7f40ba81770aae) (w 0x15bc14b82550286 0x862183c51104fa 0xc1c33581a1000e 0x9f42b78511128e)) (q (w 0x1332183c255039e 0x10c44bf883d0d22 0x151408c8065074a 0xa5c0ce800503f2) (w 0x251c10c81fd02ee 0x15bc0d481cf0286 0x9f412a83071422 0x9c004406595ca))) (q (q (w 0x67419580d90582 0x128a013c0bb0936 0x14740af8027088a 0x4ac03e807500f2) (w 0x7f414b8121026e 0x2104032813f042a 0x284457481cf0ade 0x2b9413e8255060e)) (q (w 0xe2c044809c804f 0x1514218813880cb 0x50c0fe817703f2 0xa5c0848065045e) (w 0x9f4183802704ca 0xea433f402784aa 0x19634586a30dba 0x27bc41086050e9d))))))) (q (q (q (q (q (q (w 0x19436b853f0a1e 0x5ec47284a510c2 0x25144a382970232 0x2b942b786cd04fa) (w 0x73c36a81a90a3a 0x7f40fc81dd0ade 0x95401389450286 0x1cc420c8714804f)) (q (w 0x1b9c39686f70d2a 0x2e940fe40658d22 0x1d613e856f128e 0x1e62b780270a51) (w 0xee2044c1ff0529 0xfa4331409d8492 0x57e2b786ce8243 0x19ac4bc82291421))) (q (q (w 0xb062bb842c845f 0x1112183c1f90529 0x229c2fc438b8936 0x106618284128753) (w 0xe2e1c588e50fde 0x1f8c36b82790d75 0x4dc51e81a90256 0x15bc36a80270232)) (q (w 0x105a044c27d0112 0xee436b86730242 0x95436a86a30fc2 0x9c51e811902be) (w 0xc8c3ee847a8243 0xea61d4866a84f3 0x8a413280e31339 0xea45518a3b07d2)))) (q (q (q (w 0x1abc19182790286 0x1b5451e81210152 0x9c12a81cf04fa 0x48608c815f00f2) (w 0x2a8c51d82090ea5 0x484013827d06de 0x1f3411c420980f2 0x6401642798b92)) (q (w 0x286421987a305ce 0x9e43028719054e 0x8a41ea8ae909be 0x1b5409f81fd0bf2) (w 0x15bc0d4815f0112 0x80c013812100f2 0x73c12a82090cd6 0x8243358b7104fa))) (q (q (w 0x9540e7827d0ade 0x1b7c2c887608033 0x9c36a81a90d46 0x9f414b80190ade) (w 0x12ec1c5849c8033 0x5bc54c815c804f 0x73c0fe856f1172 0x21c06e402d8032)) (q (w 0x118c54c87b705b2 0x159c113827f09be 0x14a4013866b04be 0x15bc57281fb0286) (w 0xb409a81fd1172 0x73c13e8255052e 0xd9c19540278032 0x130424d87570586))))) (q (q (q (q (w 0x14a4117894708c6 0x126c2da86dc80f3 0xa8428c81508113 0x2e34044407980f2) (w 0x15f434889ef00ca 0x1143ab8a290936 0x1b5403c851d0bda 0x5dc5d281dd0d9a)) (q (w 0x22e42b78a990402 0xb4098813503fa 0x73c13e8255052e 0x1272013c0270032) (w 0xe245b2866b0832 0x15bc01388e50ac2 0x95414b81351172 0x9e00c81cf04fa))) (q (q (w 0x187436b87e10855 0x1e044f789c70662 0x2e941c5858302f6 0x27fc1f483891152) (w 0x1b3445c88e50ac2 0x4d408c81fd03ba 0x73c13e82970262 0x126403a402d8032)) (q (w 0x116422e802d0976 0x9c2248841088e 0x73c13e82970262 0x15e428a40278032) (w 0x1a2c36e86d7005b 0xe1406e404583ba 0xc20980d9017e 0x2ba451d84c51452)))) (q (q (q (w 0x17e41148215044e 0x1f1c02281fb11c6 0x4d409880270f92 0x22e40fe82970232) (w 0x9f40e782550032 0x15e44e640198ade 0x1b342c98ae51746 0x1162bc880c804f)) (q (w 0x1963a086151269 0x1d613e87bb128d 0x15cc5f140798ade 0x6140e180270e0e) (w 0x18f436d40278db6 0x1e340a1408992de 0xa6c47181a281b3 0x10ea06eca0f0112))) (q (q (w 0xa6c28d8545090a 0xe943c34121852e 0x180c5b1897d0e06 0x5462e285c70c4e) (w 0x1fc415780150c51 0x61c34780590052 0x904122820f015e 0x2a40a8823b047a)) (q (w 0x1b2a00ac14f030a 0x1c0c21e805b0662 0x7743c381210d1e 0x1aa414d83d1174e) (w 0x1c24109878d002a 0x147423b81b5030a 0x2f8c10985710e1a 0x15bc04480dd15da)))))) (q (q (q (q (q (w 0x1f8a00ac6db030a 0x9c154864300ea 0x560bd856f002a 0x9e0bd80790345) (w 0x15bc37e85750dfd 0x2b9c4de8b748053 0x9c140864504fa 0x614368817b0ade)) (q (w 0x15cc39e40278db6 0x53c2f440598e5a 0x21ac36c89ef083e 0x1114389852307d2) (w 0x7740fd88e30bf2 0x1f2407189db03fa 0x1b4426e801915ce 0x9c0af8137003a))) (q (q (w 0x5ec36d8185002a 0x2e5203ac7e1002b 0x54013807515ca 0x9e022872e802b) (w 0x1163b987511715 0x15bc37b85730e01 0x147c1c886d480eb 0x194422084fd08ae)) (q (w 0x162411e86250b6e 0x1e60a787730b72 0x1f7c28e805900ea 0x1f8202cc1dd0406) (w 0x9c02c807595ca 0xcb44f74059802a 0x148c36c408980aa 0x8e40a781a9015f)))) (q (q (q (w 0x1a8c2c48249046e 0x7242dc86cf0dbe 0x7fc0ee856f0112 0x376543813515ca) (w 0x1b6443882b90bf5 0x8dc11c814f0352 0x5462b786cf026a 0x1b6415d80190439)) (q (w 0x1eac0e4877313de 0x1a8c12481510b8a 0x80c2b786cf0dbe 0x9620aec13515ca) (w 0x1b442e08af50b9e 0x3740ae821502a2 0x4bc0ee81ff150e 0x1b7c09a86a30492))) (q (q (w 0x15bc10186cf15ca 0x13142b440dd91c6 0x37414b4151880e 0x2df402c801502a2) (w 0x137206ec1fb03ea 0x37414b8151803a 0x3760d1805980b2 0x15bc10b8aa91749)) (q (w 0x16420aec0590386 0x1640ae80190a3e 0x1c514415d81ba 0x26643dd89471386) (w 0x1eec10b416f8ade 0x15bc0ae87e302de 0xa5406e80590386 0x37613e821680b3))))) (q (q (q (q (w 0x68c0aec2250ade 0x57402c416f80b2 0x85c3c689ba82bb 0x164112856f003a) (w 0x15bc06e84dd02de 0x2e5202cc059044a 0xa6a02cc05902ba 0xa6a06ecb9502a2)) (q (w 0xd44195415d826e 0x5de28e86d882df 0x15bc0bb814f0d9d 0xa9c3f986f4839f) (w 0x125422b82e905d6 0x15bc37d86f90fea 0xf340438a068413 0x50c14b822d0a8a))) (q (q (w 0x1b6c0bb804508ca 0x16e442a86250412 0x14740e781c70b6e 0x7740a881f503f6) (w 0x137400a80dd172a 0x1c941598528808b 0x1e8c572856f116e 0x1f5c3698045080e)) (q (w 0xba427a40dd808a 0xe1c16a87f30112 0x1314335856310e2 0x16ec0ee8291094a) (w 0x2cec42f8b3f09ca 0x70c45f87a106a2 0x1b4c0228ae500b2 0x148c32b415181ba)))) (q (q (q (w 0xe5c351417790be 0xa9c36886cf0dbe 0x114572856f116e 0x1b5400c83d70546) (w 0xd4442f82e102ee 0x3740a886d30f42 0x11206ec04515ca 0x37606e807580ea)) (q (w 0x124a0a8cbb90cd5 0x1b420bbc2eb0c6a 0x21545c141cf8cd6 0x544f781c90b6e) (w 0x77425280dd0626 0x273a104c29503fe 0x1c2c34782eb00b6 0x7740ff866b0412))) (q (q (w 0x70c25284c7052a 0x3740228059002a 0x70c5dc81ce8413 0x245a0e7c04500b2) (w 0x2bd420f4213826e 0x27bc0e485b70fb2 0x1bc1f4829503ba 0x37418980150aca)) (q (w 0x73c02280750426 0x1be02289630412 0x1de43d1887f0ed9 0x1bc0fd80750806) (w 0x165418f41cf808a 0xedc36a81a91582 0x11ec0638435074a 0x1b6a104c3130ade)))))))) (q (q (q (q (q (q (q (w 0x5de104833102ee 0x16c5248a710871 0x5dc0de42098846 0x1d406e80150412) (w 0x129449e806f03f6 0x5de02281cf0abe 0x173c3688af504ad 0x2dfc36741bd8b6e)) (q (w 0x25dc10481bd039a 0x542b781770ab2 0x9b4037807501ba 0x73c022828b04fa) (w 0x20f4022c06f154a 0x1d64988ae680df 0x37638685790e0d 0x5de36385790d81))) (q (q (w 0x1e20dec6170285 0x1b4436c8079841a 0x16403a81dd002a 0x1e202cc1c30a3a) (w 0x11400a86d9159e 0x16602c8294802b 0x1b6a03ac51f0031 0x2d4442b405980b2)) (q (w 0x1b3a03cc1371322 0x5202cc56f00b2 0x9f436d86d10a3a 0x1bc03c815f00b2) (w 0x1140d180450b22 0x10dc2ae882e802b 0x21643ae84c110ea 0x5428e84471322)))) (q (q (q (w 0x1e3409040458346 0x15044d640598a3a 0x540228a0700b2 0x151416e8364808b) (w 0x15742ac8875086a 0x70c1448a790982 0x68c03a80151082 0x1660228137003a)) (q (w 0xcc436c86cb0da5 0x14fc14a843503ba 0x68c28f86d50ac6 0x1be09b89ef003a) (w 0x155c2a2888b0529 0x101c21888d70986 0x21040e1805900de 0x7428e81a3002a))) (q (q (w 0x171a02cc045026e 0x1b640a7823d095a 0x2f744ab82e915ea 0x6a4420820d00b2) (w 0x70c2b7851f0daa 0x1d43688015025e 0x11400e851d0346 0x1374022c56f0d9e)) (q (w 0x541ba859080b3 0x302037c285008a 0x252c49c84791236 0x102c3d18b7d10fe) (w 0x20fc51d81ff134e 0x50402281c30976 0x1640378285002a 0x2a42fe85268183))))) (q (q (q (q (w 0x295c1d286d50032 0x1e8c52c848109f6 0xfa420384030816 0x11401486a30282) (w 0x70c0608ba5026e 0xe1a014c05900de 0x223c443856310e2 0xa140228029086e)) (q (w 0x70c0608ba5026e 0xb8a014c05900de 0xed2037c1ff06be 0x137400a80450052) (w 0xfa42924029808a 0x1645de85908183 0x48602280150052 0x2f620a0c0450b21))) (q (q (w 0x5040fd875b04fa 0x11401480590242 0x10da014c0150386 0xa4a015c02b0792) (w 0x1161408963026a 0x70c02285170401 0x5414080290f0a 0xa409a82810056)) (q (w 0x1ca43a0402b802a 0x4d425d8a470f46 0x5600a802b0052 0x1372015c1350899) (w 0x43c06d4015802a 0xb7c0188005002e 0x10dc21d85f700f6 0x5e463829b023e)))) (q (q (q (w 0xa400a83d1026a 0x20f45728b95002b 0x5600a87e1002a 0x1b3414a81f10b21) (w 0x2b9441e4029802a 0x1b3202cc029008b 0x43e00a807b947e 0x2b942d487bb0285)) (q (w 0x43c00a86cd0052 0x543da86cc821f 0x414042804a823f 0xe642cf80cd055e) (w 0x1b64122860f0bfa 0xf8c3518a710d76 0x4641068af506c2 0x1b3c14b86d106e2))) (q (q (w 0x147436a80190352 0x108c463851f025e 0xfa42b78029052e 0x87c28880590ac6) (w 0x142014c029023e 0x15940868073060a 0x75c0e0877f0942 0x1ef40f281930986)) (q (w 0x54366810f0052 0x101c1bf883c8053 0x100c1bb859080a3 0xa240a188410fc2) (w 0x1574028849d050a 0x2ce42c840598052 0x252042c5e700e7 0x20f409a84030176)))))) (q (q (q (q (q (w 0x18c28f80f50012 0x21457282170086 0xa14145856f00b2 0xa42ae877f04fa) (w 0x182a02cc0150d9a 0x1b342b7843308b6 0x5da042c029002a 0xbd404280dd0d42)) (q (w 0x9f4145826d05d2 0xa42ae877f07d2 0x5ec02880150d9a 0x210424e405195ca) (w 0x16402880290aba 0x1f8c5258a0880a3 0xa414282890286 0x1ca042c0150d9a))) (q (q (w 0x16402880850866 0x1f8c19282e680a3 0x5cc0b884e70086 0x128424f81431082) (w 0xa1414481d503ae 0xa400a86cd0aba 0xd8a021c29b00a2 0x2ce44288447153e)) (q (w 0xa6c03b80b10976 0x2143f18b39177a 0xa1414480430286 0x21cc3a540518052) (w 0x50c1ab84bb177a 0x14401482850512 0x32c08140518b22 0x12c1988af500e2)))) (q (q (q (w 0x29fc1e38081086a 0x8f4369824102a6 0x6a43518057102a 0x218c53886d90dba) (w 0x2b940b2828b0846 0x174c2fa85970a3a 0x17542e885890b3a 0x9b40ea817b04a6)) (q (w 0x50c14d8119041a 0x5436682890086 0x1b5402a8029050a 0x20f42b780510a3e) (w 0x4e2021c05115ca 0x15642a288750786 0x74c0b9883713d6 0x50c14d828b0086))) (q (q (w 0x1b340148289050a 0x1b440288841002a 0x15bc367802904fa 0x10e014828b0d76) (w 0x5436688191079 0x20f443181a88097 0x1b4202bc56f0a3e 0x75c0bd8057101e)) (q (w 0x9b402181d9028a 0xa240a1804b04fa 0xa414280150d9a 0x15bc367805115ca) (w 0x10c0f489628087 0x10e01480150d9a 0xa2400a87c50d99 0xa2025c029050a))))) (q (q (q (q (w 0x2bd43e9405192c6 0x1b342af8a69028a 0x9f4145826d002a 0x83402580430052) (w 0x9b457a87f680b3 0x16427f80290516 0x182c28f80570daa 0x10c014827d113e)) (q (w 0x12c028829b15ca 0x1f4202bc0150d9a 0x5143518af5013a 0x164444f84e714d2) (w 0x15c02885d7041a 0xa2413680150d9a 0x10c014827d0516 0x88c40240518096))) (q (q (w 0x440c481810106 0x115c24884fd09f2 0x174431386330ca6 0x1f543e887d30ba6) (w 0x514252816504da 0x1fa40138441041a 0x227c2738a6902ae 0x12c021827d0fc6)) (q (w 0xa44b180150d9a 0x14cc364405780a2 0xa4145862714c2 0x88c2c2850c80b3) (w 0x13e40c0837b0a5a 0x174c32a825309fa 0xa4136854700b2 0xf7c24740598882)))) (q (q (q (w 0x16425c86370cb2 0x9b4106844100ae 0x5142528165004e 0x139c53481570fd2) (w 0x10c13e87e3113e 0x258c00a86cd0096 0x112013c0510052 0x15bc367802700a2)) (q (w 0x9e014827d0da2 0x7c40d1402989ba 0x5601380150d9a 0xa6a021c0270345) (w 0x745ca4015802a 0xa40138043002a 0x225c2a48688802b 0xbac2b68633091e))) (q (q (w 0xb3c17d401d802a 0x16cc2d882ad0b56 0x1894175857f0316 0x50a013c0150cd2) (w 0x6644d28771109a 0x10e0d383208053 0x19c2022ca450cf5 0x543af404b802a)) (q (w 0xdc4280868880a3 0x12c433e4057802a 0x2b8a02cc01507ea 0x5e202dc2b100b6) (w 0x1b44367820d11fe 0x2bd400a856f141e 0x1c650786d11362 0x4dc36b81190d7d))))))) (q (q (q (q (q (q (w 0x1aec36986dd14e6 0x7fc03880150256 0x13fc51d407393de 0x199c42485cc80ef) (w 0x1b7a040c0150766 0x5421640839466 0x25600a8536810b 0x136204ec0150a71)) (q (w 0x5426a40b1802a 0x32e00a85548177 0x1542066c01509ad 0x5421540dd802a) (w 0x40e00a842681eb 0x1732082c01509b5 0x5432e410d802a 0x47e00a8660821f))) (q (q (w 0x1692090c0150465 0x543344139802a 0x54e00a866c8283 0x19da0abc0150ad9) (w 0x543404173802a 0x5e600a8a2482ef 0x1a4a0c0c0150d09 0x542464189802a)) (q (w 0x64e00a86b28317 0x1b0a0ccc0150d7d 0x5436241a3802a 0x6c600a81b0834f) (w 0x1b8a0e0c01507d9 0x5442e41cf802a 0x75e00a86aa83ab 0xc9a0ecc0150dd9)))) (q (q (q (w 0x543264201802a 0x84e00a82c68413 0x19d2050c0150141 0x543fe4217802a) (w 0x88e00a857e843b 0x8fa112c0150e41 0x541c64227802a 0x8b600a88468453)) (q (w 0xaaa117c0150b0d 0x542c64233802a 0x8fe00a874c8473 0x1e62120c0150ccd) (w 0x543b14245802a 0x96600a848684ab 0x2c120d7c015035d 0x2f0439a4015802a))) (q (q (w 0xa061f7818884f3 0xfdc137818b04ad 0x1104584418b81d2 0x604384425782ae) (w 0x1f9c45042898e16 0x452148c6d90db6 0x298207cc11701f2 0x180c025411788ce)) (q (w 0x1c245c586f28543 0xfa408642a38e16 0x8e610682388553 0x372155c0e90141) (w 0x1c1215cc26d094a 0xa844be42bb87fe 0x4bc52a871c8543 0x10241a68a568587))))) (q (q (q (q (w 0xb0e09782c31342 0xe0a163c9e1086d 0x1b62167c12f103a 0x53c0d142d59726) (w 0x4f40c7860085b3 0xb9e0f8875a85c3 0x17f2175c28b1775 0x3a40548995019e)) (q (w 0x295c36a80190da2 0x1a8c08d86bb06ba 0xfa408c840704c2 0x33e2b786cf05d6) (w 0x33c074c11d0dad 0xb7c2fb40cf85d6 0x56421780cf0232 0x56420387a3018e))) (q (q (w 0x4cc13040c7819e 0x193a063c0c7019e 0x2a4150411d8492 0x193c11a822e8267) (w 0x1adc1b882a10a02 0x1b3a11ac6a70d72 0x502099c2350266 0xa3401842358ca6)) (q (w 0x26452d81110226 0xc601d81910286 0x1a52089c7d902a5 0xfdc3ac41918d0e) (w 0x2842a6822e851b 0xa861068371039e 0xbd643287c302a5 0x94a17dc4a704ad)))) (q (q (q (w 0x18644f8431f8a96 0x2bb2191c34710ce 0x53c14481c70f82 0x162456786d90d9e) (w 0x71e09c85bf0282 0xc9e00188b9016d 0xe5418182f706cd 0x6e00480230036)) (q (w 0x2c454584a714e9 0xa6c0ee86dd020a 0x147c45281270516 0x71c15385bd0662) (w 0x6c0018327016e 0x148c09086410146 0x20cc004401b8386 0xa243d482528047))) (q (q (w 0x9b40f48a41028a 0x275c15381150062 0x5ec01d8049115a 0x2dc4278811024e) (w 0x8c0018061064e 0x4e42c7801b0d9a 0x5c40dd401b8a46 0x49c0f78a4100fe)) (q (w 0x213c0cd801b0076 0xb0c001856f0a46 0xeec3b7402380c2 0x22cc0dd4031873a) (w 0x184018802303e2 0x6c14380d88047 0xcbc415805d114a 0x49c2b783091136)))))) (q (q (q (q (q (w 0x1344368401b8586 0x5042c486d90d9e 0x2dc1d0801a8063 0x6e2b78003017e) (w 0x11c05187750061 0x2dc01186cd0092 0xc05f85230036 0x1e7c018401b8ade)) (q (w 0x15bc08884bf04f6 0x13c17886cd024e 0x3c433280308077 0xf14178803b007e) (w 0x1b3400d80d301aa 0x2dc05f80a30046 0x2fa00dc56f0006 0x8e2b78003073e))) (q (q (w 0x38401dc1750535 0x2dc093803a807f 0x2dc5d9856f0006 0x49c070856f0006) (w 0x8c2b78003016e 0x11e29180308077 0x23a024c1271109 0x7240bd80470ade)) (q (w 0x28c2b781390b7e 0xad40f486cd13de 0xa4c0ee80490286 0x26400d8127017e) (w 0x15bc00180b70076 0x1b6456781a68077 0x1b344f786cf0a46 0x49c05f8a390ade)))) (q (q (q (w 0x15bc00180b70036 0x26d43ff803b136a 0x15bc00180b70076 0x26d4085803e8037) (w 0x8c00d88a5024e 0x25ec2b78003016e 0xe2b78003016e 0x6e3f584bd08e5)) (q (w 0x27bc177834b102d 0x1b62011c29f00aa 0xee2b786cf034e 0x6e14a82870035) (w 0x77449180230075 0x8e291851f0036 0x8c01dc1f10d99 0x6e28f85230036))) (q (q (w 0x1b5a011c93f0c61 0x1294148403f83ae 0xa8c01f834b122a 0x54c3c5862510aa) (w 0x1194366804b0282 0x9ec011867b113e 0x7ec14d82950232 0x25ec00d813f027a)) (q (w 0x147c44d88511246 0x6e14f856f0a46 0xfe0fa82870529 0x14744288be70286) (w 0xfc5df8142808f 0x15bc023852915ca 0x11e1458b6e807f 0x11640a181f509cd))))) (q (q (q (q (w 0x12f4011844712ee 0x8043674023807e 0x1b34039817b0db2 0x7c4177856f106e) (w 0xfe14184bd052a 0x68c09c805b138d 0x15bc01f85288093 0x28f4099403f8046)) (q (w 0x1b5401f851d009f 0x8c18480470ade 0x15bc09986d4807f 0xc2428e8a3d008e) (w 0x20e413140478046 0x1b340a080310ca6 0x7c0d487cf034a 0x15bc36a829f0696))) (q (q (w 0xfc01182830612 0xc7436c401f808e 0x1b5c36987910d16 0x1b543e786cd0096) (w 0x7c01fc28317a6 0x6e00d8023008e 0x7ec3fd803f0285 0xc2c48a837f03ea)) (q (w 0x13a00fc30f053e 0x7c28e81430612 0xdfc0fa81fb081e 0xa7c18589150daa) (w 0x21b200fc56f061e 0x7c24e884108b2 0xc3c185830509ca 0x220200dc29f0036)))) (q (q (q (w 0x5200dc01b025e 0xa6c14b81dd04da 0x1a8c0d48ac8802b 0x7e02586030462) (w 0x8e44e83cf04c1 0x1a8c36a81a90439 0x11e3d086d6807f 0x15bc367861b003e)) (q (w 0x11c3f2404f8daa 0x1b54295804f074e 0x1d9c452803e808f 0x11c36f82cf0dae) (w 0x484309868b0516 0x7a023c6dd0ade 0xb3c16386df0046 0x1b844f886d7025e))) (q (q (w 0x184c36a868b008e 0x1b742b786cf0242 0x7e00f86d48047 0x912023c09f0499) (w 0x1b5c3e780750ece 0x10e023809f0086 0x1d4023c8010dc1 0x1f3c0f781190ece)) (q (w 0x1aec04f8295052e 0x1b5c3688043162e 0x80c11a84f88087 0xd64131843f1012) (w 0x1b842a186db0eee 0x1b4413b86dd0386 0x13c3d7802c809f 0x1b743b381430d16))))))))) (q (q (q (q (q (q (q (q (w 0x7c40f481ef03ca 0x10c36b86d103ba 0x13e08987da805b 0x55a02dc5230031) (w 0xa9c1b4405d8c4e 0x1a8a030c45109fa 0x201c367407f8be2 0x197c067856f1012)) (q (w 0x1a8c0418121021a 0x1c7a047c3e90dbe 0xd3c3a340b7827a 0x184c04285e1021a) (w 0xd1c0c840858242 0x184c04282290d7a 0x140437440bf8242 0x11441648094819f))) (q (q (w 0x200c41f40d388da 0x3860ce883081ab 0xb0202ec05d08a5 0x3543be410b874e) (w 0x44e220873e81ab 0x268208ac26d04a5 0x4a4163883b079e 0x295c20384388253)) (q (w 0xe00380028267 0x54209ec405140d 0x9f4377413f84fa 0x236267808c82a3) (w 0x1a320b8c3310a85 0x5d637e86f70ad6 0x1a2c36c81df0dbd 0x11c35d41918dba)))) (q (q (q (w 0x13cc0df40478dae 0x2a4120810f0096 0x202412a40a98492 0x6bc12b419b8406) (w 0xfa42b2885a834b 0x6fe04086a28377 0x8f20e3c44f09f1 0x31610689cb018a)) (q (w 0x120a0e4c61f0d99 0x21c43481fb0f3e 0x24d417183bd077e 0x1aea043c3510f0e) (w 0x10408d41df8682 0x2f9436b81191032 0x4b45f286d683eb 0x21c4130888e83f7))) (q (q (w 0x13ec130421d877a 0x46410ec21d086e 0x2bea0fdc1fb01d2 0x9b413d80a70d32) (w 0x16fc3d3829711ae 0x1e3c37081390a3e 0x148c205844714ae 0xfa44d08409154e)) (q (w 0xb0c4f7856f0232 0x1b340fd83210236 0x1b9405740a783ea 0xefc36f82490dba) (w 0x29c21b8935074a 0x46435181fb0642 0x22053c56f0d9e 0x8ac1d180b50006))))) (q (q (q (q (w 0x268416982df012e 0x10dc21d82c30ed6 0x286c13040038782 0xc1e08437018e) (w 0x46410e8119014e 0x2d608c8616812f 0x2d44da8b9f014d 0x4644d88a52816b)) (q (w 0x4640de40b5816a 0x2ef422340c79122 0xaec36f41bd97ae 0x7d604b86d70a3e) (w 0x1b440fa8aa10dc1 0x2d605a80a70d76 0x2d20a3c1471231 0x2d608c80c7141e))) (q (q (w 0x31e05380970f4a 0x237c063811901b1 0x56406388e30232 0x2c4a0fac097016a) (w 0x25c05a8159018e 0x148c0c840a7814e 0x1b3409086410dae 0x147c0fa81191472)) (q (w 0x25e0538097016a 0x73a053c2590db9 0x17c36640b595ea 0x1540d386cc80bf) (w 0x7d628f86de818f 0x7ee36882390db5 0x6b406542298d9a 0x2ec066813b084a)))) (q (q (q (w 0x142419e850b0bba 0x11f42a480ba835b 0x90c04a81ad0686 0x1f0c320865f048e) (w 0xe9c0a9812103b2 0x6b641a86cc812b 0x34407f81010fa9 0x171c2e0859b0b9e)) (q (w 0x3c0c040d1902a 0x2ab4366400d801a 0x4060c786cc81ff 0x1b320c7c7710d99) (w 0xc5c45140298052 0x15bc0f280b68457 0x79e0f382e0816f 0x72118c34302ed))) (q (q (w 0x1f9c37086db06e2 0x119c04a401d8daa 0xccc1fd80f4846b 0x91e22380d48483) (w 0x178419a83ad0361 0x1c0c28083ef0502 0x19bc309870f0e22 0xec40d8424d8242)) (q (w 0xfbc14085e1075a 0x2ea0d8c1210cde 0x16aa12cc2f90952 0xb5c436428387d6) (w 0x2c7a143c4bb0f02 0x18240b742898f46 0x1d6a14fc351118a 0x154c4188bd70366)))))) (q (q (q (q (q (w 0xa8e09789348367 0x7bc0f287af0285 0x79608c829b03d2 0x1b520f4c3b10461) (w 0xb9a118c097046a 0x31c43b42358516 0xb8c21c80d703ba 0x2bd2160c351025e)) (q (w 0x2e02163c6d1179a 0x112c3bd80ad096a 0xf9405e828285a7 0x9d417484a50bb2) (w 0x88436e84a3093e 0x272c0d9817b02fa 0x1b4422381cf042e 0x151c36c86cd029e))) (q (q (w 0x1724025860d01f6 0x187c09086410272 0x1b5444d8956817b 0x434198838f0802) (w 0x10841f8819905d2 0x183405e86bb0f26 0x187c0e086d10096 0x177c0c18216817b)) (q (w 0x16b410482cd06f2 0x1b8442d82451156 0x1e2c3068313017a 0x704368848b0096) (w 0x187c36682c70dae 0x172436c814f0f82 0x187c36686d10272 0xb4c055877a817b)))) (q (q (q (w 0x14c40ea82748157 0x17641068b23028e 0xdcc44c82210b32 0x4ec2d7858105da) (w 0x20540a681670442 0x5f40c180ab047a 0x112c0e7820d042e 0xc4c30f86cd017a)) (q (w 0x50432981390b92 0x1b5c0e086d10916 0x7ec0e440ab858e 0x1a8a055c0ab058e) (w 0xaec40386bb162e 0x2f637086df1012 0x1b641488441160d 0x1e2c113877a828f))) (q (q (w 0x23fc0e7414d8096 0xa2c04780f882cf 0xb9c3b3408f962e 0x1aec05a819904da) (w 0x23c28f802281f3 0x111c45782f300a6 0x8e36682350f7a 0x1d9c0118523007d)) (q (w 0x15bc07c8b17046a 0x1b72011c6cd0da2 0x8c37089f101ae 0x1a2c025878b0d9a) (w 0x1aec1f489428047 0x2b3c0cc81890162 0x48432087670dba 0x258c0dd814c80a7))))) (q (q (q (q (w 0x2ee40de84470dbe 0x14c25d81b315ca 0x13aa029c1c30dae 0x26415288e305ca) (w 0x1a8c06f80db0136 0x53c05189cb0192 0x1b442b786d90062 0x147436f4031874a)) (q (w 0x6c018808f829a 0x1b741d283310d76 0x27c42d6828102e6 0x8c02986e110b6) (w 0x1724025878b0c1a 0x48433781390b1e 0x2ac34586d70da2 0x8e28f8b768037))) (q (q (w 0x22c437080bd0b5a 0x1b443668b170d46 0x6bc41140538dae 0x1b641488441029e) (w 0x54c42a81410c4a 0x13fc17e4099830a 0xf6c1ee822f0926 0x26e0a9885507d2)) (q (w 0x5343b38ae50dbd 0x151c04c809b0312 0x8345a1826d030a 0x26e36881390b1e) (w 0x1b8442d808f028d 0x2bd40298b430136 0x12c3c5820d02ce 0x48432f81390b1e)))) (q (q (q (w 0x54c42a81410ca6 0x6c36d86d70da2 0x27c439e401b8156 0x14e0a782b10c5a) (w 0x23e345864b0db9 0x26e57280d70991 0x12da00dc01b02bd 0x14405881ab05a2)) (q (w 0xa6c13681dd04a6 0x4e42c78547052e 0x146026818906fa 0x201c35d897b0d45) (w 0x197c36f88090576 0x912055c6e10242 0x1b74106854f00a2 0x122c36886d70da6))) (q (q (w 0x14600d81210c82 0x1a2c0b98bcd0d75 0xce4306858f0cde 0x91402581390242) (w 0x35436886d30dc2 0x6c02886d7088e 0x3565de898c8193 0x36e2a7885b0311)) (q (w 0x83428082550ef5 0x122c055824c81bf 0x14400d80d5099e 0x37c39940f98192) (w 0x147407c87070e6a 0x146064805101aa 0x10fc4b1807709f1 0xd5203bcbbd0136))))))) (q (q (q (q (q (q (w 0x1b743248b591162 0x6c025878b0da6 0xa6204dc6d700a2 0x2d0c1368917172e) (w 0x16fc2c780d70d9a 0x1b6c368820d0272 0x6e04d80510036 0x8340c981470131)) (q (w 0x54c42a81410ca6 0x26e05b80a480a3 0x1b3a052c78d12c1 0xfa00dc56f0036) (w 0x1a8c3b3808103ea 0x15bc093812b0516 0x4c428f8082816f 0xaac3b3810d0daa))) (q (q (w 0x2dc35d819907e2 0xdb42ef40b78da2 0x85c0e083430072 0x2bd40cc87930842) (w 0xe6025860d0d76 0xe409580b7011d 0xc4c00d804b0f16 0x1b7436b86d10916)) (q (w 0x23e29187548073 0x1b643f384670025 0xdf41fe86d50a46 0x1aec2b5861b0216) (w 0x4c4093868b0ece 0x1894025878b0626 0x2de36e81e90282 0x47c37280af0da9)))) (q (q (q (w 0x2dc35180830492 0x1b4410686dd0dbe 0xcc41748904815f 0x2bd40cc87930452) (w 0x1834368812b0d76 0x147c01f40b78096 0x1d9c0cc86bb024e 0x1b5c057856f016e)) (q (w 0x1aea01cc01b0072 0xfe2a781270332 0xfc35180230105 0x6c36986dd009a) (w 0xb9a01cc0390dae 0x127c0d9817b022a 0x163c25d820d088e 0xe401fc6d10272))) (q (q (w 0xe9c154883e809b 0x148c5de86d50286 0xe45dc83b9009a 0x1b7c041811c809b) (w 0x8c2f040838d46 0x13437086a30106 0x1aec13780b48047 0x1b840118127015f)) (q (w 0x8e00d86d1009a 0x514530852f1395 0x1b3427c81f1075e 0x1b4404c87e7041a) (w 0x189409c85c90db2 0xee42a381410ca6 0xa2c0df404d9772 0x13436d4099824e))))) (q (q (q (q (w 0x2de01c8023009b 0x18040bd831f04ad 0x13e40f880bd1316 0x1443f3820d0d9a) (w 0x4e42c786d90ade 0x50432981210cbe 0xe436d86d10dc2 0x11a011c023016e)) (q (w 0x4c4093868b0672 0x2ee404c83b8808f 0x53204cc0390036 0x2ee401183b907e2) (w 0xe604c86bb0072 0x20a047c08f1479 0x5341ff86bb024e 0xe4370801b0dbe))) (q (q (w 0x6e011851d0046 0x14044e581c70139 0x6c36b4023841a 0xe9412481d88037) (w 0xe63d0879d0d46 0xc640ee88e70be5 0x119c3c283c9045a 0xda04cc6df0dba)) (q (w 0x53c0a581dd11ce 0x8fc4e5822d0a0a 0x1a8c1198249043a 0x197c2e4858f0132) (w 0x83409081390c82 0x1b4c24586d10ade 0x1b7436c84670072 0x2d2434140378dbe)))) (q (q (q (w 0x13bc01cc6bb016a 0x28c11f806109fe 0x189432983a50daa 0x47c087865f0c1a) (w 0x48402581410dca 0x1b6423386d1041a 0x1a8c36f82490dba 0xde01b8135025e)) (q (w 0x14f425582c90f35 0x1b5409983310176 0x13e420685030a0a 0x8340a588cd04b2) (w 0x119c36881170fce 0x189409086410db6 0x54c42a81410ca6 0x28c03040998db2))) (q (q (w 0x17243f3820d102a 0x50432986250272 0x1b941d287e50daa 0x26409a86a30492) (w 0x1b6436f8467006e 0x2a201bc6d10dba 0xdc00d40618756 0x2b3c4f781a68133)) (q (w 0xa5c142809a813b 0x1b6442c809d0d9a 0x304050407980f2 0x2bd428f86d50137) (w 0x1b440a98079025e 0x1b543f38b8080f3 0x194c36c86d10a3e 0x26403cc0790282)))))) (q (q (q (q (q (w 0x4b400140998036 0x275412486d50d46 0x77c40480a7025e 0x197c36f86e10da2) (w 0xe0a086530242 0x2702053c0990036 0x1b4436c87e71012 0x8741e782328153)) (q (w 0x10e421d868b04c2 0x18841988a730676 0x1b7c36d86d308ce 0x2d62b786dd0db2) (w 0x5a05bc1ef0d99 0xb3c057401787a2 0x27402086cc817b 0x1b640b986bb07a6))) (q (q (w 0x183436880bd0dc2 0x4e42c786e1104a 0x10636e81210cde 0x1b84020812f015d) (w 0x26405380418da2 0x7c406340998036 0xa1c59c832d03ba 0x27612386d906a2)) (q (w 0x13600d8099009a 0x10e446882c10829 0x21e1a8808711b2 0x6c043812f03bd) (w 0x1b8436c86d10132 0x1b52043c04d0dbe 0xd6c1888261126a 0x69c0ee82e30662)))) (q (q (q (w 0x1bc06b86cd13de 0x12c3c886d30db2 0x1a8c124802280df 0x197c329806f026a) (w 0x4e409081410b92 0x1b6437086df010e 0x13404c801b0da2 0x50432980a88047)) (q (w 0x8e0268023010f 0x281c026ca1d04c1 0x2bc36840a7827a 0x2b94053812f0dc2) (w 0x6c04c8023014f 0xf2418c8af48047 0x148c36a801f0136 0x26636f86d102a6))) (q (q (w 0x1b4404c80df0dc1 0x3444ca40998dbe 0x15bc36a81a90fca 0x1b7c35182490da2) (w 0x4bc35d8af50a46 0x8c00d8099026a 0x3dc09940a98da2 0x1e843ce801f076e)) (q (w 0x4a4161801e8183 0x304370818b0d76 0x1a8c184802e8183 0x8343ed811f15ea) (w 0x1b54025860d0dbe 0x19bc0608523005f 0x183409c858f0242 0x1b4436f86db0096))))) (q (q (q (q (w 0x5ec56e8a82818f 0x62c11286cd0d76 0x31c370838109e2 0x1b7436880c10da6) (w 0x12c30686db0dbe 0x48433781390b1e 0x7a063c15310aa 0x2a406381350a46)) (q (w 0x2a6011801b0dbe 0x1b32031c0630d99 0x70c3ab40c982b6 0x3560e1819e81a3) (w 0x1b3206bc1c30341 0x74c36640f7832e 0x42e0e886cc81f3 0x1b32087c1eb0d99))) (q (q (w 0x70c4ab4115909e 0x4b64e486cc823b 0x1b32098c9b90d99 0x2884366413393fa) (w 0x51e51186cc827b 0x1b320a6ca150d99 0x16a4366415b9426 0x59e53f86cc82bf)) (q (w 0x2e920becb670d99 0x2a4436641838386 0x58e0b186cc830b 0x1b320c4c28f0d99) (w 0x267c36641979352 0x67e30386cc8333 0x1b320d0ca390d99 0x2234366406780ce)))) (q (q (q (w 0x6ce30086cc835f 0x1b320a8c1510d99 0x1e5436641bb83da 0x6fe12586cc837b) (w 0x1b320e0c1db0d99 0xd6436640c38186 0x72631786cc838f 0x4fa0e7cb610d99)) (q (w 0x22d4366413f8386 0x7463e586cc8387 0x1b320e9c1e70d99 0x2c5c36641d5875e) (w 0x10e02186cc83b3 0x1b32016c02d0d99 0x79436641db95ba 0x79604b86d483bf))) (q (q (w 0xa4a0f3c2310dc1 0x1e4c0ee86bb0f12 0x47425282e9019a 0x86c21f80d5093e) (w 0x53c0c880b300ba 0x1f6427f81df0bd6 0x54c34b86410c4a 0x79c2a381210282)) (q (w 0x25c08c86dd08ce 0x1b7c1d386d90da2 0xfc00d81e50dae 0x17640489d4807f) (w 0x1ae036806b0395 0x504329803f00b9 0xfe368801b03ca 0x79404d82eb15e9)))))))) (q (q (q (q (q (q (w 0xd1c082406d82a6 0x93c091846b03c6 0x2cd400085cb0b46 0x53c4e5823d015a) (w 0x3ac28386a303b2 0xa844ea846901da 0x3ec0f2820d06e2 0x1b7403686e1015e)) (q (w 0x190429586d90da2 0x1ec409c85c90242 0x6c36b81410ca6 0x207c0184001807e) (w 0x1ac369810305fe 0xf2c2d08123063a 0x1a8c05180ad0af6 0xa84062823d01da))) (q (q (w 0x4843098097041a 0x82c02587910b7e 0x1b6408c8149029e 0x3ec42d81390b92) (w 0x1b8436b86d1015e 0x79401f800115ca 0x1440ef40018036 0x6c36880010db6)) (q (w 0xc60ef801a8003 0x50c3ff88bb02b1 0x145c08f86a315ee 0x83400d81e50232) (w 0x12ca01fc6df0da2 0x19bc121801506d6 0x8bc2c5816d08e2 0x1ac404a81210c9e)))) (q (q (q (w 0x7941d3820d0232 0x5405586dc802b 0x1b7c01f86e11012 0x147436b86d10036) (w 0xbac02e40158002 0x8e40c980fd0d76 0x50432986db041a 0x5401886d103ca)) (q (w 0x1b3c000851d0036 0x102c4b440018ade 0x56025860d0072 0x5437080bd00b9) (w 0x1b544ea837109fe 0x50432986d10a46 0xda00ac0230002 0x442c88bf0132))) (q (q (w 0x1aea00dc0150232 0x194c0b9805d059e 0x504337860d0b1e 0x1b84090804b0272) (w 0x79400086d10036 0x31c01b401b802a 0xc60008859117e 0x30435d82cf0dbd)) (q (w 0x1b6c01886e10316 0x48433781190da2 0x4e42c7804b0c1a 0x5600a80010036) (w 0x6e000809d006d 0x405481190131 0x1dc3a98bee8063 0x194c01884bb177a))))) (q (q (q (q (w 0x6c10685170282 0x6e36880150002 0x8c001811900dd 0x6c37080df0002) (w 0xe36880150dbe 0x2b9400dc51d00f1 0x102018c0030002 0x4018851d014e)) (q (w 0xdc00040038006 0xc45dc80a48063 0x21a011c0230232 0x31a011c0230006) (w 0x8c00080a90232 0x19401740318006 0xc36880310002 0xec0ea4015802a))) (q (q (w 0x2bd44e58239028a 0x4bc09a86a30492 0x1b4436d86df002a 0x400181390b92) (w 0xaa00ac0311772 0x4018893704c2 0xbe0118003002a 0x62c00f82a30d75)) (q (w 0x1b6c36f86e104c2 0x12c30681210cde 0x1b4401781390b1e 0x40018031126e) (w 0x2001c0150046 0x10200ac0030036 0xc00080150a3a 0x1b3c0018001014e)))) (q (q (q (w 0x36c36b40018ade 0x5620681b48007 0x11d200dc1130e71 0x25d419540238c56) (w 0xc6257879a805f 0x7f201bc2510001 0xb60008037005a 0xe639d82fb0e91)) (q (w 0x1c5a01fc2fb0dc1 0xfc020c73d066e 0xe43a240518dba 0x1760df89be8073) (w 0x196396841104ad 0x1c9c02f81dd0119 0x17e08b81451036 0x484320846710a5))) (q (q (w 0x17400040418082 0xc61d6803080bb 0x10a423782050836 0x204c5578241066a) (w 0x1c6c39c87470036 0x19bc30980410dfa 0x194c0ab86270242 0x1d400040418282)) (q (w 0x196032872e80d7 0x2036c2150001 0x654000406f84ee 0x1de0ce800080eb) (w 0x203cc1070001 0x3c4000408784be 0x26613d8000812b 0x204dc0ef0001)))))) (q (q (q (q (q (w 0x99c000409d84c6 0x29613480008147 0x2053c2650001 0x40400040a984d6) (w 0x2b607b80008157 0x2057c27d0001 0x97400040b384b6 0x30643e8000817b)) (q (w 0x2062c9bd0001 0x4b400040c78ab6 0x3563e48000819b 0x206fc1fd0001) (w 0x4f400040eb8266 0x3be0a6800081db 0x2078c7370001 0x2ad400040f782b6))) (q (q (w 0x40645c800081fb 0x2081c9bb0001 0x2b9c000409f813e 0x41e5638000820b) (w 0x2089c9db0001 0x251c00041179572 0x47e0c48000823b 0x2091c1970001)) (q (w 0x9fc000412d8332 0x4f60cf80008267 0x20a2c8db0001 0x63c0004149835e) (w 0x5460a88000829b 0x207fc0ff0001 0xb6c000415394a2 0x5b6222800082b7)))) (q (q (q (w 0x20b0c1610001 0x1f1c000417389c6 0x62e0d680008313 0x2061c0c30001) (w 0x724000418f838e 0x6600c80008323 0x209fc13f0001 0xdc0134193934a)) (q (w 0x6560e88000804f 0x10a0cbc1d30001 0x16c0004037806e 0xa601480008087) (w 0x172000c0e10001 0x1efc1c9405b81f6 0x940e7405d8daa 0x270c50840e180c6))) (q (q (w 0x1b6c16a86d281f7 0x23c17d82788333 0x4345e5834e811f 0x5de58a808f02ee) (w 0x15ac04787ff0d3d 0x5dc502810d1226 0x3840ca806d0286 0x2ac090866f0c26)) (q (w 0x1b6c01c8065015a 0x29c101881302f6 0x111c0c781410ca6 0x77405b8154811f) (w 0x27c0538203011e 0x5ec03286db0072 0x1a7a047c447031e 0x23a070cb791226))))) (q (q (q (w 0xc8c39e408f805a 0xc2046c08d01c2 0xa040a580d3067e 0x1d1c12b8181010a) (w 0x1bf4557869b0036 0x87c153808d0e72 0x81c08581430ff2 0xe414a81dd016e)) (q (w 0x19bc32f86410db6 0x2ac0ab86270242 0x63c0bd8065015a 0x33c39e401b888e) (w 0x42c04c82928063 0xe9c47c82a70ff2 0x1b6c02d80390d76 0x180c047811903ca))) (w 0x5ec03280ad0096 0xe6223802d031e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139543212648317067),(1,1135039062526771232),(6,58830784421895),(9,7261360160768925175141195976376392),(10,1666468767030100018),(11,136904298463385),(12,2072790),(13,343045836792523128565097496226431471304736),(14,1135035763319955535),(15,117657945710647),(16,2031799),(17,36271907132028932963270696),(18,8634008563437687357575),(19,17780513774474063979216389600538935306),(20,129202952192046),(21,132506252443801),(22,16980377646),(23,76171219020335036124225678),(24,76170812682993228900515937),(27,16711942190),(28,614090803521236688134303072302),(29,16174686254),(30,76171182131347187381174413),(31,1134969235685826602),(32,2810231495004430613698671314102598400695599133),(33,2072807),(34,9298244509318241452192),(35,76170591502230319041994784),(36,69520835506133846121111594),(37,428),(38,1135030815987859612),(39,128656685588506),(40,5111761500859913097704694045999133),(41,479159448174896393712337985498381757505568),(43,68727597711447),(44,68727262289997),(46,103372308198056930239586386),(47,4103824442754493905552916278056353839362875438),(48,66526292402201),(49,113809051148334),(50,76171182126845790266327082),(51,62266173729764506728448046),(53,2072825),(54,12148170899),(55,1548469),(56,1482912),(57,927841040919289871),(58,15772000427),(59,15771984011),(60,15771983918),(61,16979959854),(63,12987624843754615832608),(64,76471494611385895008600089),(65,1116976278860996663),(67,12013887643),(68,936857583808274447),(73,14832787611),(74,10537361547),(75,1761313),(76,1548445),(77,10537361555),(78,12617924778),(79,1835197),(80,6174728218),(81,12617859226),(82,103366039781530),(83,12617924762),(84,11946770586),(85,11611234350),(86,11476754478),(87,2072765),(88,1657386792527724592),(89,12685041835),(90,76171477301774766810341582),(92,1139531664219070610),(93,1657386792527921232),(94,12684976283),(95,5111761499046819718875755083128864),(96,121510263619773),(97,1035941725963640878),(98,12617859219),(99,9298240006267967193242),(100,127004801294382),(101,1711436585126035516),(102,100065894031406),(104,770194710715220015),(105,113652235457531251960594505),(106,16979935386),(107,1053936882281431087),(108,132503232151712),(109,9298240000219310465056),(110,1711436585663037500),(111,2072752),(116,123155772538913),(117,103365905563694),(118,76171219011297048127651886),(119,1058470171071561774),(120,129203757498414),(122,1585320401323032608),(123,797221806306091054),(124,94019452526638),(125,626470204061502300143027060882),(126,111613048078492),(127,1417262),(128,1286297),(129,1548456),(130,16980000938),(131,10537361542),(133,97318255845422),(135,97318121644078),(137,1974445),(138,8486322022506594091054),(139,1310865),(141,85772108693537),(142,103366308298922),(143,1058470169863749678),(144,413),(145,129205233991726),(146,9298240006267967348906),(148,123708950945945),(150,129204562903086),(152,1040428282355720238),(153,139104060088490),(156,432),(157,222104838832168),(158,10537279534),(159,1139543212580814895),(160,420),(162,11946664090),(163,132503232192558),(164,129758144512046),(166,129203958825006),(168,1139542659133956142),(169,1058470169863864476),(170,5111761502069724527681245322559536),(171,424),(172,123155772473377),(173,132506923581613),(174,15100936337),(175,12617850926),(176,139100436144298),(177,8597218666330316947502),(179,113809252540462),(180,4237642504136567911247602031404567272005894169),(182,1139522318303051937),(183,1085491219147604110),(184,941321049181347888),(185,103365502795919),(186,871582331471045670604538036256),(188,58829241442318),(190,932338592495231022),(192,58830784872486),(193,1080963428250681391),(194,103364831617070),(195,32340684347767820887670790),(196,16980000922),(197,16175071278),(198,1135043461243609148),(199,1135039063265132590),(200,1135036314149830702),(201,12148097178),(202,94018043166766),(203,1085493966248714286),(204,1630431723405295658),(205,138555109564503),(208,11342708782),(209,26391433527334),(210,37480648475195075696345126),(211,463901001410535438),(212,117659959230487),(216,37783396497502135961526304),(217,8486322025807008301102),(221,1085494515199189038),(222,1040445324785672238),(224,932338592495321134),(225,72846525437937515333238830),(235,871585959134056320822714048544),(237,127005002899502),(242,704545),(249,11611144337),(251,132503232192657),(256,463901001343385614),(264,16174776366),(265,128656685629522),(270,123709487841425),(273,58830449360938),(274,59380809195562),(277,896306371543924375888534757391),(290,138553498140704),(299,59380809392170),(304,15101305032),(313,1747465378990456861),(324,9335065929974676054216),(326,1558314196385636378),(334,8855473062466562695215),(335,623996742093032377857737351310),(346,103365435662481),(347,8892389116998886039767),(348,1711498163213279348),(354,1049465171377447046),(359,136904298848413),(364,463901001410535466),(378,563012083009683516),(379,1053956125748215946),(385,113813212414094),(387,12617851025),(390,9335065932723656450247),(397,1504246261309063182),(400,123155504037921),(418,13208949749344904732793),(420,9187564045424129376432),(447,132505983885488),(448,131957099831405),(492,1013430876330262673),(496,190221686292554),(498,190221686226970),(499,190221015138330),(508,1824026575072108616),(526,8892344071655622312096),(527,1558374127755821082),(554,13208413754460270542886),(560,15235342503),(567,13208413748962376736809),(587,8892344074404871397580),(635,74962293200719307437891782),(669,8670983143871089336523),(695,183),(702,8486466158039661658246),(708,3449143),(714,126457662332999),(723,3187043),(735,3547439),(737,129204025663563),(749,130307833077937),(753,128104447197230),(754,74962293205220159091564751),(755,14027415695),(759,32947139645564275264667654),(767,1711436585662947388),(769,3514711),(774,3514715),(776,623996742093032377856596476104),(779,11342708881),(785,13356577748428912345167),(787,3481959),(793,3481963),(797,1117015858796429344),(803,138553498763357),(809,3449203),(813,1612416773058781282),(828,15100813336),(829,9298244509318241452204),(843,544999334170386520),(850,4612194984014454849553),(885,8892384605152250298575),(888,1135043460572839968),(913,121509860958346),(915,96768433111086),(917,1139547061341659341),(941,1139543212648005808),(953,11142297321521979711530),(961,1139543212648317130),(965,3514721),(968,3514703),(971,1558374128293625882),(981,3481903),(988,614091105974079552172769075408),(1011,15704318051),(1014,132506252288153),(1020,1053956125546889354),(1023,11342651537),(1024,563003285104230429),(1026,1918659564040838266886),(1028,16913465461),(1033,916151800548483178192161341490),(1039,132505379938511),(1040,15975961310911032279054),(1041,13208332681418425950255),(1043,129207784136843),(1044,129207784259693),(1046,130304208887976),(1048,1139543212648317098),(1057,106390084357094681826557981),(1058,594278926635913260167079264398),(1061,139104060407989),(1067,1121520017038639249),(1071,1085491220020134095),(1079,128656552321179),(1081,1085497267669557417),(1085,1914056233065988110),(1102,123709823770777),(1105,13356005721448725102666),(1106,12617752729),(1110,1053956125547126926),(1115,1053956675907190982),(1125,130307229155533),(1132,123709354016928),(1137,16174710961),(1140,139100838273117),(1146,9298240006267967611082),(1147,1540145),(1161,14020088512500718198876),(1165,132506990485703),(1169,16174522513),(1170,103916064104594),(1184,139104060407965),(1197,1666400588180938805),(1199,1058470171206344843),(1206,12617752721),(1212,76473708756678421285077164),(1221,9298280541963685331113),(1263,8486511180284925698087),(1269,129207784546474),(1270,79170139185167),(1271,113259361722383),(1279,1139547061005811892),(1288,9335151511563211866284),(1294,1135030814645682332),(1316,1085491219280551951),(1323,1013428127618662560),(1327,1711436585998188573),(1331,128657693171867),(1336,10805313552),(1356,10470252679),(1357,85772310077578),(1358,927826745054322822),(1360,16979796113),(1364,15101034641),(1367,1135039055613829232),(1376,15704121419),(1378,10470006877),(1383,131951059410991),(1394,16980582641),(1428,13872496542763753201720),(1439,1085495068646301872),(1455,563016480385064992),(1477,13208350699117684908079),(1486,15975961310911032246286),(1495,11812413585),(1500,16980517037),(1510,10738704529),(1523,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x16e093812b03ad 0x1aec080813d03ad 0x146090861300a2 0x79402ec37100b9) (w 0x1b6c0288085812e 0x63c032804b0c06 0xb40bd8039088e 0xc602f80308073)) (q (w 0x17fc101826d0149 0xc455788130e8e 0x111c0c786db0dae 0x189c0a086530dbe) (w 0x484320866f02ae 0x80c0ee815480a3 0x16c0528299030a 0x184c02086bb0132))) (q (q (w 0x1b7c223818f0242 0x180c36d86d7010a 0x144223818f0096 0x6a01cc02d0072) (w 0x6e01c80bd005a 0x6e00d80970a51 0x2bc08e816d00e1 0xe6223818f0946)) (q (w 0x1b6c01680310db9 0x189c09086410dbe 0x6e00d803902ae 0xb600d802d01b5) (w 0x272018c82701dd 0x172020c0c501f6 0x25c0f2804b0c06 0x6e36b801b005a)))) (q (q (q (w 0xb601880cd01dd 0x63a00dc0370035 0x13aa01bc06b088e 0x70c01d81910bce) (w 0xb6223802c80a3 0x16e0cb81630cf5 0x84200dc18b0035 0xec4c5805d8206)) (q (w 0x1484010801a80bf 0x196c196401b8036 0x14a2010c441005e 0xbe2ae84350a76) (w 0x51c032c163167d 0x64c2f3802f031e 0xa409184a30292 0xa62238079005a))) (q (q (w 0x2bc0c4821102a1 0x125c18688b6805f 0x1b6a042c3510e56 0xfe36e86d9007e) (w 0x6c014802f02f6 0x132c37588ca811b 0x42c07684e9058a 0xa7c27b806301f2)) (q (w 0x6c014808d06a2 0xa52017c02f0156 0x18cc0cc408d924a 0x5ec017808f82ae) (w 0x1c9a017c01b0052 0x2960ab8627068a 0x29405bc0f70011 0x5f2052c0c3022a))))) (q (q (q (q (w 0x2940318025804a 0x1b7c06a80b50186 0x29600d8029005e 0x35402dc03b00b5) (w 0xa401780a5019b 0xe0411240298036 0xbe36d86e10da6 0x1fe417b839b0511)) (q (w 0x37a052c0ad00f2 0x144c29480a50216 0x2ac00d8a1112f2 0xfc03c8029017a) (w 0xcb2052c07902f6 0x1842056c063057a 0xacc42f810b06fe 0x21427b86eb053e))) (q (q (w 0x6c05283510a52 0x5ec03c808f00f2 0xc9454d83a2811f 0x179408a80930212) (w 0x14a452b80ad056e 0x52401c83510386 0x111c00d84a313d6 0xaf43fc40398186)) (q (w 0x312049c0c3022a 0x24c0318009015e 0x452049c0c30a52 0x4a012c0c3004a) (w 0x164069805707e6 0x1b743f384671226 0x1b6436d86e11012 0x197c33786270126)))) (q (q (q (w 0x1b7c189812102ae 0x6c04285288027 0xa401c801300b6 0x2bc0204013811e) (w 0x4c016808f00f6 0x4c016801b016a 0xd7c0a380668073 0x25043dc884b1532)) (q (w 0x107c1f4801b0a52 0x1294071804b0c1a 0x1f9c3698ac1091e 0x1b6c0ab86330db2) (w 0xcc40bc4057805a 0xcc02b801d0f72 0xdcc25281ab004e 0x123c1f4830106da))) (q (q (w 0x66420f87e707ce 0x1b6436d86d31582 0x55c30686330072 0x23c009802d0096) (w 0x4e01480e30036 0x128c0a480d500a1 0x111c0098079006e 0x1ac02f803e804f)) (q (w 0xb6009817b0053 0x940d98063016d 0x7436940338186 0x147c0d080330db2) (w 0x9b40af401d81aa 0x3dc1fb81b305ea 0x59c37086dd0d76 0x33406a80250db6)))))) (q (q (q (q (q (w 0x188a00ec01d025e 0x9636c86d30fce 0x3340ab8633003a 0x4c013802d01aa) (w 0x1e4014401d8036 0x17a013c01302f6 0xec032402995ca 0xb600d80370062)) (q (w 0x1b8435d828d0da9 0x38c00d82cf0a3e 0x74025860d00d6 0x55c31980250026) (w 0x111c013802d00d6 0xb40148013003a 0x740098447004e 0x9b40c640138ade))) (q (q (w 0x4b405380430037 0x122200ec6dd0026 0xcb423182dd0bc6 0x9606482bf00c6) (w 0x9e0bd8043005d 0x65408582bf1159 0x57c0a1806d052a 0x4c00e80b30156)) (q (w 0x9c009401d80f2 0x50a00ec079003a 0x4c0ed819301fe 0x2f9c02e401d803a) (w 0x1e400e80130086 0x740dd805c804f 0x4a00ec0270026 0xfdc05040278086)))) (q (q (q (w 0xa601386bb0dc2 0x1b5401281950136 0x1e422480130a46 0x4a012c01d01c6) (w 0x12c30687970a46 0x1e400e80e3004a 0x7405e8210804b 0x13c36a4025804a)) (q (w 0x1184197402d8a46 0x3140b980fd0382 0x1bc0a1402f823e 0x1c9c0dc81db0067) (w 0xbc013812508be 0x7400981bd020e 0x2a740a64027804a 0x3c2017c131021e))) (q (q (w 0xca01bc17308be 0x94013802f01fe 0x41c01b8013003a 0x9c01880250026) (w 0x66c04e4027803a 0x148c36a80430132 0x7400980271532 0x6f40044027804a)) (q (w 0x1b54014809b012a 0x7407180130a46 0x4c013802d004a 0x3aa00ec01d01c6) (w 0x9400e81bb0206 0x147400e803b0026 0x7e406f40138026 0x740688844803b))))) (q (q (q (q (w 0x1a72012c0190026 0x2ec0f0829d08ce 0x34419583310162 0x1401286dd026e) (w 0x9600981210c82 0x74013cacf0091 0x35c24d84c1004a 0x27fc252882d036e)) (q (w 0x1c057817b0026 0x2bc14b82190a3e 0x1b7a00ec1890032 0xa6370802594be) (w 0x1aec13681210cde 0x86400e8145014e 0x23d418280c0805b 0x4dc1a983d911b2))) (q (q (w 0x1fa017c447013e 0x1e2c4b6864701d2 0x1d40a182b50096 0xbe0178aa90063) (w 0x9b404c80290d75 0x1bc2014c1210cde 0xce0888119024e 0x68a01bc05313bd)) (q (w 0x191c0ba803711ee 0x12c3c5803302b2 0x2ca423381688067 0x9cc2d384430d2e) (w 0x94280827109f2 0x19e435d86e10dbe 0xcc36e8297025e 0xa405382030116)))) (q (q (q (w 0x19bc329802f007a 0x4840a086410cbe 0x122c03a814302ca 0xb401f817b088e) (w 0x9600e817b0026 0x50c0fc815d013d 0x940bd802700ea 0xc401340298026)) (q (w 0x9c0148aa902f6 0x4c0bd801d004a 0x9600e817b007e 0x185c14a8137013d) (w 0x3942f7402983f2 0xa341f080cb01ce 0x1b8435d837107ee 0x29c0a2800b04da))) (q (q (w 0x1dc24582190012 0x12c30686d50626 0x7428f81210cde 0x2fc36b400b804a) (w 0x1b5408082cf0642 0xdc41fb83e0805b 0xba401686e10d76 0x2c00280d10afa)) (q (w 0x1b54025860d0052 0x9400e80130a3e 0x9a002c0750286 0x1d40a180050052) (w 0x7401f817b0026 0x111c063400582f6 0x76002800b81aa 0x80c409801b0239))))))) (q (q (q (q (q (q (w 0x740a0865301aa 0x5200dc0050152 0x2a410181410ca6 0x16002801b0016) (w 0x8643ad800701ad 0x6240578bb911c6 0x1e009800501aa 0x2e24f82b90145)) (q (w 0x1b5c439849b02dd 0x1b8424584cf0362 0x29c4524841c802b 0x1a43ff80830dae) (w 0x80402a801513de 0x484337800b02f6 0x1b7c37088e30286 0x14a436c86cf1012))) (q (q (w 0x111c0ad80070026 0x90c11b400b800a 0xd44024015840a 0x95c111800d095e) (w 0xcc431d400d8402 0x77459f853509d6 0x440d386d30476 0x340c3800f055a)) (q (w 0x13e400a8465041e 0x53c5c5846f1046 0x1b7c36d86e10fce 0x55c31386d91012) (w 0x4c0a086530b12 0x1c002800b0d9e 0x1b4c59f82448017 0x128c19882e90636)))) (q (q (q (w 0x8040ee817b0692 0x50c23f86d9034e 0x2cfc04f400d82b6 0x3e23f88e3052a) (w 0xcc4008ca490489 0x27bc0fb8349002b 0x12c3c8800d001e 0x111c009815b0286)) (q (w 0x3e002800b000e 0x8040b5817f0045 0x54010401b834e 0x1b6c00981570c4e) (w 0x13b200ac0550db2 0xc5424784a50022 0x27bc36981f7062e 0xb2c4ad801b002a))) (q (q (w 0x1f9c5c5882308ca 0x194c36c86db0dc2 0x55c0a086270c66 0x1c2678013001e) (w 0x1b3c002800b0a56 0x111c0ad80d8800f 0x238c022400b8232 0x1b6c5c584650032)) (q (w 0x1b640ab86270016 0x1c08c80970d9e 0x1dca002c0050026 0x64c0bd86d911ee) (w 0x55c3d5800500de 0x55a002c6cf0026 0x22940d4400790f6 0x13840448153057a))))) (q (q (q (q (w 0xa5411e807303fe 0x27406282030012 0xb640d3817b093e 0x1bc2238005104e) (w 0x4c0a08589029e 0x1b3c03786d911ee 0xa54524809e8013 0x238c367800d0692)) (q (w 0x2f441480dc8017 0x2c404829504da 0x1e4433788e30dc2 0x14009804b0242) (w 0x3ca004c4470012 0x5ec039895f018a 0xb640d3807d0256 0x1c414a81dd0306))) (q (q (w 0x111c36c86cf00de 0x2e0098009000a 0x2b3a006c1250239 0x1d416c8143060e) (w 0x3436c817b017a 0x4c004800b0d9e 0x1a004c005088e 0x207c48d832d00aa)) (q (w 0x1c8c1c481dd054a 0x15942b0875b060a 0x43c1817b017a 0x111c00988310976) (w 0x5ec04681048003 0x2e0e581cd03ba 0x804005817b0189 0xf92005c0af029e)))) (q (q (q (w 0xcc417480bb11d2 0x1154153832d065e 0x147c36e86df08ce 0x6400280e30002) (w 0x1904025860d015e 0x1b640ab86270242 0x1b5c538821c8003 0x1ac36f400d80d2)) (q (w 0x2a84351800d0102 0x2c02a800113de 0x1b640a781570f56 0x2405780190026) (w 0x83c0c340018d9e 0x140423784f90013 0x194c4ad82010036 0x53c0c082cb0282))) (q (q (w 0x3e0ab86271716 0x69c0ee81130cf5 0x55c3138b8b08ca 0xcbc181886e8023) (w 0x604153801100aa 0x8f2008c14f0db6 0x1b540d482af0012 0x3d2004c14f0302)) (q (w 0x2ebc004800d07f2 0x69c5ce81dd09a6 0x1624025878b0272 0x4ec0a781810596) (w 0x1f9c4ad803f02fe 0x11ac0a086530dc2 0x189c36d8b8b0dba 0x4c36c800102ae)))))) (q (q (q (q (q (w 0x7140b883288013 0x228c174800900aa 0x1400886dd007e 0x1b843f381570c66) (w 0x436d8181054e 0x4600986d9029e 0x3449188010d75 0x133c00789ed062a)) (q (w 0x4c0a78181055a 0x1b741158008801b 0x1b4c2ca86d5001a 0x1f9c0ab86330022) (w 0x436d81810dc2 0x2600986d9029e 0x299c2ed832b00e5 0x86405c808d0266))) (q (q (w 0x15409f8091010e 0x3e0d28180801b 0x3405781610081 0x53c007817b0016) (w 0x242a386d90db6 0x4c09c85bf000a 0x10c000c6cf0002 0x2c40bd85c2800b)) (q (w 0x208419d831b0013 0x2e36e868b159e 0x2c006c137022d 0x4843c886410006) (w 0x4c36981390096 0x1474000400b800a 0x1b5c0238296801f 0x1fb41304011813e)))) (q (q (q (w 0x1a8c00880158056 0x1b7c29186d500c2 0x400586d3001e 0x34001400b800a) (w 0xe002801313de 0x1b54421800d0dad 0x1b7c49185230d76 0x12c3c58003001e)) (q (w 0x4c00589ef0dc2 0x1a92001c0050002 0x2e36e868b159e 0xdc410981011589) (w 0x148c36a80610d46 0xc000851d0dbe 0x132001c0050dc2 0x3e09a889d0252))) (q (q (w 0x1b7c00f8b5f0dae 0xc29186d50a3a 0x1b3c00080050dc2 0x7cc0a140018ade) (w 0x56430b811902b2 0xc82001c11900e2 0x4640018bcd0202 0x287413088568007)) (q (w 0x25c00c80170236 0x1600081190006 0x4640028099052d 0x2436d40058002) (w 0x2c19d80070636 0x12c3c886d313de 0x1a2c36e81210c82 0x1a8c006800f159e))))) (q (w 0x15bc36781e500c2 0xc04b80190dc2 0x1436f80130002 0x400a8002800f) (w 0x1843514003800e 0x1b3c00286df0006 0x81e50ade 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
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
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2501643 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1231,Z2348,Z3721⟩,⟨Z406,Z1535,Z2692,Z3884⟩,⟨Z690,(R u34 Z1922 34),(R u57 Z2966 57),Z4049⟩,⟨Z1032,(R u98 Z2148 98),Z3325,Z1032⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),(R u63 Z2399 63),Z3774⟩,⟨(R Z511 u66 66),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨Z795,Z1985,(R u127 (R u123 Z3051 123) 127),Z4115⟩,⟨(R Z1072 u81 81),(R u123 Z2216 123),Z3469,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1397,(R u57 Z2499 57),Z3826⟩,⟨Z565,(R Z1793 u97 97),Z2787,Z3952⟩,⟨(R u82 Z910 82),Z2027,(R u123 Z3105 123),Z4160⟩,⟨Z1126,Z2256,Z3574,Z1126⟩⟩,⟨⟨Z342,(R Z1494 u95 95),Z2636,Z3859⟩,⟨(R Z617 u92 92),(R u98 Z1839 98),Z2901,(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z966 u81 81),Z2058,(R (R Z3225 u125 125) u128 128),(R Z966 u81 81)⟩,⟨Z1192,(R (R u45 Z2297 45) u61 61),Z3633,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u57 Z1245 57),Z2370,Z3735⟩,⟨(R u65 Z437 65),(R u96 Z1541 96),(R Z2699 u114 114),Z3896⟩,⟨Z701,(R u98 Z1938 98),Z2977,Z4059⟩,⟨Z1043,(R u98 Z2160 98),Z3333,Z1043⟩⟩,⟨⟨Z146,(R u82 Z1323 82),Z2458,Z3792⟩,⟨Z522,Z1754,Z2756,Z3924⟩,⟨Z816,(R Z2007 u119 119),(R u123 (R Z3068 u121 121) 123),Z4122⟩,⟨(R u18 Z1081 18),Z2230,Z3491,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1404,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3830⟩,⟨Z575,(R u34 Z1801 34),(R Z2802 u114 114),Z3959⟩,⟨Z924,Z2039,Z3194,Z4167⟩,⟨(R (R Z1153 u31 31) u55 55),Z2262,Z3579,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z353,(R Z1498 u125 125),Z2653,Z3864⟩,⟨(R u45 Z628 45),Z1852,(R (R Z2909 u119 119) u128 128),Z4028⟩,⟨(R u18 Z981 18),Z2064,(R Z3229 u128 128),(R u18 Z981 18)⟩,⟨(R u96 Z1213 96),Z2329,Z3644,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u57 Z1254 57),(R Z2376 u109 109),Z3756⟩,⟨(R u65 Z449 65),(R u96 Z1646 96),(R (R Z2722 u55 55) u61 61),Z3906⟩,⟨Z718,(R u98 Z1950 98),Z3004,Z4064⟩,⟨Z1052,Z2185,Z3341,Z1052⟩⟩,⟨⟨(R Z190 u66 66),Z1341,Z2474,Z3805⟩,⟨Z542,(R Z1768 u33 33),Z2767,Z3934⟩,⟨(R u96 Z820 96),Z2011,Z3087,Z4137⟩,⟨(R u18 Z1094 18),Z2240,Z3521,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z295 u66 66),Z1447,(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z588,(R u34 Z1813 34),Z2872,(R (R Z3965 u15 15) u79 79)⟩,⟨Z936,Z2045,(R Z3199 u61 61),Z936⟩,⟨Z1158,Z2268,Z3593,Z1158⟩⟩,⟨⟨Z375,Z1519,Z2664,Z3874⟩,⟨Z652,Z1882,(R u57 Z2921 57),Z4033⟩,⟨(R u82 Z999 82),(R u57 (R u45 Z2076 45) 57),(R u63 Z3266 63),(R u82 Z999 82)⟩,⟨(R u96 Z1217 96),(R u45 Z2333 45),Z3682,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1285 u81 81) u121 121),(R u63 Z2388 63),Z3762⟩,⟨Z497,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2733,Z3913⟩,⟨Z777,(R Z1979 u55 55),(R (R Z3015 u114 114) u121 121),Z4109⟩,⟨Z1064,(R Z2196 u59 59),Z3410,Z1064⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1364 u31 31) u59 59),(R (R Z2485 u111 111) u128 128),Z3810⟩,⟨(R Z560 u79 79),Z1780,(R Z2779 u50 50),Z3939⟩,⟨(R Z825 u79 79),Z2020,(R Z3093 u59 59),Z4154⟩,⟨(R u82 Z1113 82),Z2252,Z3539,(R u82 Z1113 82)⟩⟩,⟨⟨Z306,(R (R Z1473 u31 31) u61 61),(R u123 Z2622 123),Z3841⟩,⟨Z613,(R u98 Z1829 98),(R Z2883 u55 55),(R (R Z3975 u15 15) u79 79)⟩,⟨Z960,Z2052,Z3221,Z960⟩,⟨(R (R Z1180 u95 95) u119 119),Z2274,Z3601,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z396,(R u96 Z1528 96),Z2679,Z3880⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1906 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4044⟩,⟨(R Z1021 u92 92),(R u34 Z2119 34),(R u63 Z3272 63),(R Z1021 u92 92)⟩,⟨(R u96 Z1225 96),Z2341,Z3688,(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2367,Z3722⟩,⟨(R u1 Z421 1),(R u96 Z1538 96),(R Z2695 u114 114),Z3885⟩,⟨Z692,(R u98 Z1932 98),(R u57 Z2968 57),Z4053⟩,⟨Z1037,(R u98 Z2151 98),Z3327,Z1037⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1303 18),Z2435,Z3784⟩,⟨Z512,(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R Z798 u15 15) u32 32),Z1988,(R u127 (R u123 Z3061 123) 127),Z4118⟩,⟨(R Z1074 u81 81),(R Z2218 u111 111),Z3471,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1398,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3827⟩,⟨Z569,(R Z1794 u97 97),Z2788,Z3955⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2028,Z3111,Z4161⟩,⟨Z1129,Z2257,Z3575,Z1129⟩⟩,⟨⟨Z345,(R (R Z1495 u95 95) u125 125),(R Z2643 u119 119),Z3860⟩,⟨Z618,(R u98 Z1840 98),Z2904,Z4017⟩,⟨(R Z967 u81 81),Z2059,(R (R Z3226 u125 125) u128 128),(R Z967 u81 81)⟩,⟨Z1201,(R (R u45 Z2299 45) u61 61),Z3635,Z1201⟩⟩⟩,⟨⟨⟨Z88,Z1247,Z2371,Z3737⟩,⟨(R u65 Z440 65),(R u96 Z1542 96),Z2700,(R (R Z3897 u15 15) u79 79)⟩,⟨Z703,(R u98 Z1942 98),Z2978,Z4060⟩,⟨(R Z1044 u17 17),(R u98 Z2161 98),Z3335,(R Z1044 u17 17)⟩⟩,⟨⟨Z187,(R u82 Z1331 82),Z2459,Z3800⟩,⟨Z528,Z1763,Z2757,Z3928⟩,⟨(R u96 Z817 96),(R (R Z2008 u111 111) u119 119),Z3071,Z4123⟩,⟨(R u18 Z1083 18),Z2233,Z3495,(R u18 Z1083 18)⟩⟩,⟨⟨Z249,Z1410,Z2594,Z3831⟩,⟨Z579,(R u34 Z1802 34),(R Z2804 u114 114),Z3960⟩,⟨Z926,Z2040,Z3195,Z926⟩,⟨(R (R Z1154 u31 31) u55 55),Z2265,Z3586,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z362,(R (R Z1499 u95 95) u125 125),Z2654,Z3866⟩,⟨(R u45 Z637 45),(R u45 Z1866 45),(R (R Z2910 u119 119) u128 128),Z4029⟩,⟨(R u18 Z983 18),(R u57 Z2067 57),(R u63 Z3235 63),(R u18 Z983 18)⟩,⟨Z1214,(R u45 Z2330 45),Z3661,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1262,(R Z2377 u109 109),Z3758⟩,⟨(R u65 Z450 65),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨Z719,Z1958,Z3010,Z4103⟩,⟨Z1053,(R Z2191 u59 59),Z3349,Z1053⟩⟩,⟨⟨(R u1 Z206 1),Z1343,Z2476,Z3806⟩,⟨Z546,Z1777,Z2768,Z3935⟩,⟨Z821,Z2013,Z3089,Z4139⟩,⟨(R u82 Z1103 82),Z2242,Z3524,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨Z595,(R u98 Z1826 98),Z2878,(R (R Z3969 u15 15) u79 79)⟩,⟨Z937,Z2046,(R Z3200 u61 61),Z937⟩,⟨Z1167,Z2269,Z3594,Z1167⟩⟩,⟨⟨Z381,Z1520,Z2665,Z3875⟩,⟨(R (R Z666 u79 79) u109 109),Z1894,(R u57 Z2922 57),Z4034⟩,⟨(R u82 Z1000 82),(R u57 (R u45 Z2083 45) 57),(R u63 Z3267 63),(R u82 Z1000 82)⟩,⟨(R u96 Z1222 96),(R u45 Z2335 45),Z3683,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1286 u81 81) u121 121),(R u63 Z2390 63),Z3763⟩,⟨Z498,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2736,Z3914⟩,⟨Z788,(R Z1982 u55 55),(R (R Z3016 u114 114) u121 121),Z4110⟩,⟨Z1065,(R u123 Z2204 123),Z3437,Z1065⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1366 u31 31) u59 59),(R (R Z2486 u111 111) u128 128),Z3813⟩,⟨(R Z561 u79 79),Z1789,Z2781,(R (R Z3940 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2021,(R Z3094 u59 59),Z4156⟩,⟨(R u82 Z1115 82),Z2253,Z3540,(R u82 Z1115 82)⟩⟩,⟨⟨Z310,Z1478,Z2630,Z3849⟩,⟨(R Z614 u92 92),(R u98 Z1836 98),(R Z2884 u55 55),(R (R Z3976 u15 15) u79 79)⟩,⟨Z962,Z2054,Z3222,Z962⟩,⟨(R (R Z1181 u95 95) u119 119),(R u45 Z2283 45),Z3613,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z398,(R u96 Z1529 96),Z2680,Z3881⟩,⟨Z671,(R u34 Z1911 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4045⟩,⟨Z1023,(R u34 Z2125 34),Z3317,Z1023⟩,⟨(R u96 Z1226 96),Z2343,Z3716,(R u96 Z1226 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z1239 57),Z2368,Z3724⟩,⟨Z429,(R u96 Z1539 96),(R Z2696 u114 114),Z3886⟩,⟨Z693,(R u98 Z1936 98),(R u57 Z2969 57),Z4054⟩,⟨Z1038,(R u98 Z2154 98),Z3328,Z1038⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),Z2450,Z3787⟩,⟨Z516,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z3922⟩,⟨Z814,Z1997,(R u127 (R u123 Z3062 123) 127),Z4119⟩,⟨(R Z1075 u81 81),Z2223,Z3488,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),Z1402,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3828⟩,⟨Z571,(R Z1796 u97 97),Z2793,Z3956⟩,⟨Z917,Z2030,(R (R Z3123 u92 92) u128 128),Z4163⟩,⟨Z1132,Z2258,Z3577,Z1132⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1496 u95 95) u125 125),Z2647,Z3861⟩,⟨(R u45 Z625 45),(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),Z4023⟩,⟨Z970,Z2060,(R (R Z3227 u125 125) u128 128),Z970⟩,⟨(R u96 Z1210 96),(R (R u45 Z2300 45) u61 61),Z3639,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u57 Z1248 57),Z2374,Z3739⟩,⟨(R u65 Z443 65),Z1545,Z2710,Z3901⟩,⟨Z712,(R u98 Z1943 98),(R Z2991 u50 50),Z4061⟩,⟨(R Z1046 u17 17),Z2170,Z3337,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1332 82),Z2460,Z3801⟩,⟨Z532,Z1765,Z2761,Z3929⟩,⟨Z818,(R (R Z2009 u111 111) u119 119),Z3084,Z4135⟩,⟨(R u18 Z1087 18),Z2235,Z3496,(R u18 Z1087 18)⟩⟩,⟨⟨Z261,Z1414,Z2597,Z3832⟩,⟨Z581,(R u34 Z1810 34),(R Z2805 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨Z934,Z2042,Z3196,Z934⟩,⟨(R (R Z1155 u31 31) u55 55),Z2266,Z3589,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z373,Z1500,Z2655,Z3868⟩,⟨(R u45 Z638 45),(R Z1875 u33 33),(R Z2911 u128 128),Z4030⟩,⟨(R u18 Z985 18),(R u57 (R u45 Z2070 45) 57),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u18 Z985 18)⟩,⟨Z1215,(R u45 Z2331 45),Z3668,Z1215⟩⟩⟩,⟨⟨⟨Z113,Z1267,(R Z2380 u109 109),Z3759⟩,⟨Z455,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),Z3909⟩,⟨Z721,Z1965,(R (R Z3012 u114 114) u121 121),Z4105⟩,⟨Z1058,(R Z2193 u59 59),Z3392,Z1058⟩⟩,⟨⟨(R u1 Z207 1),Z1344,(R (R Z2482 u111 111) u128 128),Z3808⟩,⟨Z547,Z1778,(R Z2776 u50 50),Z3936⟩,⟨(R u96 Z822 96),Z2016,Z3091,Z4140⟩,⟨(R u82 Z1107 82),Z2243,Z3536,(R u82 Z1107 82)⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨Z600,(R u98 Z1827 98),(R Z2880 u55 55),(R (R Z3970 u15 15) u79 79)⟩,⟨Z948,Z2047,(R Z3201 u61 61),Z948⟩,⟨(R (R Z1177 u95 95) u119 119),Z2272,Z3595,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z387,(R Z1526 u32 32),(R Z2673 u50 50),Z3876⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1900 u97 97) u109 109),(R u57 Z2932 57),Z4038⟩,⟨(R u82 Z1008 82),(R (R (R Z2111 u97 97) u109 109) u121 121),(R u63 Z3269 63),(R u82 Z1008 82)⟩,⟨(R u96 Z1223 96),(R u45 Z2337 45),Z3684,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1287 u81 81) u121 121),(R u63 (R u45 Z2394 45) 63),Z3764⟩,⟨(R Z507 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2747 u119 119) u125 125),Z3916⟩,⟨Z790,(R Z1983 u55 55),(R u127 (R u123 Z3049 123) 127),Z4112⟩,⟨Z1069,Z2205,Z3456,Z1069⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1367 u31 31) u59 59),(R Z2487 u128 128),Z3816⟩,⟨(R Z563 u79 79),Z1790,Z2782,Z3949⟩,⟨(R u82 Z906 82),Z2025,(R Z3096 u59 59),Z4157⟩,⟨(R u82 Z1120 82),Z2254,Z3542,(R u82 Z1120 82)⟩⟩,⟨⟨Z330,Z1481,(R u123 Z2634 123),Z3854⟩,⟨(R Z615 u92 92),(R u98 Z1837 98),Z2897,(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z964 u81 81),Z2055,Z3223,(R Z964 u81 81)⟩,⟨Z1182,(R u45 Z2285 45),Z3620,Z1182⟩⟩,⟨⟨Z399,(R u96 Z1530 96),Z2690,Z3882⟩,⟨Z674,(R u34 Z1916 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4046⟩,⟨Z1025,(R u34 Z2128 34),Z3318,Z1025⟩,⟨Z1227,Z2344,Z3718,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u57 Z1242 57),Z2369,Z3733⟩,⟨(R u65 Z434 65),(R u96 Z1540 96),(R Z2697 u114 114),Z3895⟩,⟨Z694,(R u98 Z1937 98),(R u57 Z2972 57),Z4056⟩,⟨Z1039,(R u98 Z2157 98),Z3331,Z1039⟩⟩,⟨⟨Z139,(R u82 Z1322 82),Z2456,Z3789⟩,⟨Z521,Z1746,Z2755,Z3923⟩,⟨(R u96 Z815 96),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),Z4120⟩,⟨(R u18 Z1077 18),Z2229,Z3489,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1403,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3829⟩,⟨Z573,(R u34 Z1800 34),Z2794,Z3957⟩,⟨Z922,Z2031,Z3177,Z4164⟩,⟨(R (R Z1151 u31 31) u55 55),Z2261,Z3578,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1497 u95 95) u125 125),Z2652,Z3862⟩,⟨(R u45 Z627 45),Z1850,(R (R Z2907 u119 119) u128 128),Z4025⟩,⟨(R u18 Z972 18),Z2063,(R Z3228 u125 125),(R u18 Z972 18)⟩,⟨Z1212,(R (R u45 Z2302 45) u61 61),Z3641,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u57 Z1251 57),Z2375,Z3741⟩,⟨(R u65 Z446 65),Z1551,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z716,(R u98 Z1948 98),Z3003,Z4063⟩,⟨Z1051,Z2174,Z3339,Z1051⟩⟩,⟨⟨(R Z189 u66 66),(R Z1337 u92 92),Z2472,Z3803⟩,⟨Z541,Z1766,Z2762,Z3931⟩,⟨(R u96 Z819 96),(R (R Z2010 u111 111) u119 119),Z3086,Z4136⟩,⟨(R u18 Z1089 18),Z2239,Z3517,(R u18 Z1089 18)⟩⟩,⟨⟨Z282,(R Z1420 u32 32),Z2598,Z3833⟩,⟨Z584,(R u34 Z1811 34),Z2859,(R (R Z3964 u15 15) u79 79)⟩,⟨Z935,Z2043,(R Z3198 u61 61),Z935⟩,⟨Z1156,Z2267,Z3591,Z1156⟩⟩,⟨⟨Z374,Z1510,Z2656,Z3873⟩,⟨Z650,Z1881,(R u57 Z2920 57),Z4032⟩,⟨(R u82 Z997 82),(R u57 Z2074 57),(R u63 Z3265 63),(R u82 Z997 82)⟩,⟨(R u96 Z1216 96),(R u45 Z2332 45),Z3670,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1283 u81 81) u121 121),(R u63 (R u45 Z2385 45) 63),Z3760⟩,⟨Z486,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2732,Z3912⟩,⟨Z723,Z1971,(R (R Z3013 u114 114) u121 121),Z4108⟩,⟨Z1063,(R Z2195 u59 59),Z3395,Z1063⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R (R Z2484 u111 111) u128 128),Z3809⟩,⟨(R Z559 u79 79),Z1779,(R Z2778 u50 50),Z3938⟩,⟨(R u96 Z823 96),Z2019,(R Z3092 u59 59),Z4153⟩,⟨(R u82 Z1109 82),Z2250,Z3538,(R u82 Z1109 82)⟩⟩,⟨⟨Z303,(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨(R Z612 u92 92),(R u98 Z1828 98),(R Z2881 u55 55),(R (R Z3972 u15 15) u79 79)⟩,⟨Z950,Z2051,Z3220,Z950⟩,⟨(R (R Z1179 u95 95) u119 119),Z2273,Z3596,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z388,(R u96 Z1527 96),Z2678,Z3879⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1903 u97 97) u109 109),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4041⟩,⟨(R u82 Z1009 82),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3270 63),(R u82 Z1009 82)⟩,⟨Z1224,(R u45 Z2339 45),Z3686,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1288,(R u63 (R u45 Z2396 45) 63),Z3765⟩,⟨(R Z510 u66 66),(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3917⟩,⟨Z792,(R Z1984 u55 55),(R u127 (R u123 Z3050 123) 127),Z4113⟩,⟨(R Z1070 u81 81),(R u123 Z2206 123),Z3458,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1388 u92 92) u95 95),Z2488,Z3817⟩,⟨(R Z564 u79 79),Z1791,Z2783,Z3950⟩,⟨(R u82 Z907 82),Z2026,(R u123 Z3100 123),Z4158⟩,⟨(R u82 Z1121 82),Z2255,Z3543,(R u82 Z1121 82)⟩⟩,⟨⟨Z336,Z1490,(R u123 Z2635 123),Z3858⟩,⟨(R Z616 u92 92),(R u98 Z1838 98),Z2898,(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z965 u81 81),Z2057,(R (R Z3224 u125 125) u128 128),(R Z965 u81 81)⟩,⟨Z1186,(R u45 Z2294 45),Z3632,Z1186⟩⟩,⟨⟨Z400,Z1533,Z2691,Z3883⟩,⟨Z678,(R u34 Z1917 34),Z2965,Z4048⟩,⟨Z1027,(R u98 Z2145 98),Z3321,Z1027⟩,⟨(R u96 Z1228 96),Z2345,Z3719,(R u96 Z1228 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

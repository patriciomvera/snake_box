import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2521614 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128652524994576) (lf 141838208024582) (lf 141838208024582)) (lf 7315234859) (lf 44535523123217) (lf 13577380161132188991536)) (node (node (lf 113809185431691) (lf 128656685744206) (lf 113809185431691) (lf 113809185431691)) (lf 7852204085) (lf 119311441649815) (lf 9187586568371679461560)) (node (lf 14429659287) (lf 138001394393259) (lf 68725987057693) (lf 3293473)) (node (lf 368681) (lf 7047159881) (lf 66528037642281) (lf 3539297))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 11142112670088899674150) (lf 132505178595473) (lf 7852417075)) (node (node (lf 44533509529617) (lf 131956831289446) (lf 44533509529617) (lf 44533509529617)) (lf 11437260579666835947542) (lf 53332287348761) (lf 139105067245789)) (node (lf 101715094462613) (lf 68723570860061) (lf 1843297) (lf 3359031)) (node (lf 100616656707719) (lf 7181279307) (lf 1925227) (lf 3506539))) (node (node (node (lf 5033287691) (lf 126455514972206) (lf 5033287691) (lf 5033287691)) (lf 11216124826914795126824) (lf 5839151123) (lf 139104933028021)) (node (lf 10134659219) (lf 9076626847213796245654) (lf 119311441666201) (lf 210015311609918)) (node (lf 3959644171) (lf 178126521466952) (lf 1859683) (lf 3178821)) (node (lf 12416524455) (lf 6241787981) (lf 1126029664987136170) (lf 3473779))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 3557187603) (lf 16443449557) (lf 66528305946681)) (node (lf 810733705035423890) (lf 136901614182553) (lf 5570650139) (lf 3350935)) (node (lf 990878240020267148) (lf 113812943986823) (lf 128108608413863) (lf 3473751)) (node (lf 10994520702001000833034) (lf 114912858300615) (lf 132507057873069) (lf 3359103)))) (node (node (node (node (lf 9799024774) (lf 85772107743256) (lf 9799024774) (lf 9799024774)) (lf 11879686315) (lf 62128917192781) (lf 132507057856721)) (node (node (lf 113811198713999) (lf 123159664394326) (lf 113811198713999) (lf 113811198713999)) (lf 16443154611) (lf 1108004270019068102) (lf 16980598971)) (node (lf 14429642899) (lf 138001260044443) (lf 123709890863261) (lf 3260709)) (node (lf 1482925) (lf 15638012103) (lf 136905372803303) (lf 3359079))) (node (node (node (lf 13745036271623) (lf 113260167282716) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510375) (lf 132506252353737) (lf 203417436438578)) (node (node (lf 97316511015053) (lf 136355146301546) (lf 97316511015053) (lf 97316511015053)) (lf 101717107957911) (lf 53332287332377) (lf 139104664527069)) (node (lf 972861642219094152) (lf 103916399665309) (lf 70925010280529) (lf 3506487)) (node (lf 127005338427527) (lf 7181262859) (lf 1630362445917470762) (lf 3309933))) (node (node (node (lf 10403029131) (lf 113261912113206) (lf 10403029131) (lf 10403029131)) (lf 132503030849705) (lf 14228807826) (lf 136355885252788)) (node (lf 10403111059) (lf 31339772813337) (lf 136903762026649) (lf 8658067569)) (node (lf 12550643867) (lf 14228750536) (lf 1884387) (lf 3342661)) (node (lf 15637815465) (lf 14832738507) (lf 1941613) (lf 3277173))) (node (node (node (lf 918828891648401546) (lf 138550948364346) (lf 918828891648401546) (lf 918828891648401546)) (lf 3959840787) (lf 16443416725) (lf 13872528070709319761976)) (node (lf 1237015) (lf 1116994424628641944) (lf 1558297153620230170) (lf 3514795)) (node (lf 990895282651824268) (lf 127007486173319) (lf 135805189808295) (lf 3359067)) (node (lf 102815948431499) (lf 114363102478534) (lf 139104396091565) (lf 3473791)))) (node (node (node (node (lf 4764852231) (lf 1245208) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 62127843385361) (lf 132506990739664)) (node (node (lf 11745222791) (lf 136353804124246) (lf 11745222791) (lf 11745222791)) (lf 12685058197) (lf 1108004270018969750) (lf 68727329366109)) (node (lf 14429905047) (lf 1126003273486385306) (lf 1008927826794610844) (lf 3359023)) (node (lf 56628003282983) (lf 14027399305) (lf 136904835915945) (lf 3506535))) (node (node (node (lf 110511187370119) (lf 128653330300956) (lf 110511187370119) (lf 110511187370119)) (lf 96768768688294) (lf 8265082710607389065360) (lf 8121131093)) (node (node (lf 7674638247921714299016) (lf 138555109113976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 135802102669463) (lf 103972048137830297449857048) (lf 1139548161054703836)) (node (lf 972878684850651272) (lf 139100906021021) (lf 106390194929471084095471648) (lf 3391803)) (node (lf 1035927981128999046) (lf 129206509461643) (lf 130307900334283) (lf 3441009))) (node (node (node (lf 13624270987) (lf 128655075131446) (lf 13624270987) (lf 13624270987)) (lf 797232803100295312) (lf 7852433491) (lf 16712130743)) (node (lf 14161240211) (lf 66524279136281) (lf 136903761928345) (lf 8657969249)) (node (lf 837755303000948874) (lf 56630687948871) (lf 57731273252903) (lf 3408207)) (node (lf 1400875) (lf 14027432077) (lf 68726792478765) (lf 3375481))) (node (node (node (lf 43431850270731) (lf 1884262) (lf 43431850270731) (lf 43431850270731)) (lf 102816485367955) (lf 48934106488855) (lf 136905775456473)) (node (lf 47832447000599) (lf 11584834534455804051498) (lf 8389402717) (lf 3211535)) (node (lf 1261710) (lf 1035941177416278150) (lf 1108013067185733798) (lf 3490139)) (node (lf 129204361715851) (lf 114363102445710) (lf 1080994218401956012) (lf 85771570872336)))) (node (node (node (node (lf 79187223900077411688054791) (lf 126454038577176) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8707709976289488486540) (lf 123709085573321) (lf 132506722107568)) (node (node (lf 7600842263877932630150) (lf 131956428636256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 34638441930803) (lf 66526426882133) (lf 14020102025498824900668)) (node (lf 48929945346069) (lf 33539064504349) (lf 6510338127) (lf 3506479)) (node (lf 56628003266567) (lf 1663051) (lf 136904835670185) (lf 3342697))) (node (node (node (lf 900812294652502150) (lf 100067235512366) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 696403) (lf 68727597867093)) (node (lf 1204243) (lf 135801968320663) (lf 123709622509769) (lf 1139544861982818492)) (node (lf 32437539397643) (lf 1135011022027194524) (lf 15101296856) (lf 3244349)) (node (lf 7046766631) (lf 1679437) (lf 138004481728683) (lf 3539313))) (node (node (node (lf 7453250302387237781643) (lf 1523770) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 14832804051) (lf 1117028512710705334)) (node (lf 117108257235091) (lf 101717107875993) (lf 9150593986187708924056) (lf 3227907)) (node (lf 51131384569869) (lf 12027736546106405347334) (lf 1612345298024710182) (lf 3539279)) (node (lf 32438747488267) (lf 12322848423588720623686) (lf 13429788191944845393964) (lf 3219847))) (node (node (node (lf 43433863536647) (lf 2064508) (lf 43433863536647) (lf 43433863536647)) (lf 102266662445202) (lf 12617996333166656798742) (lf 136904835801273)) (node (lf 100615582834835) (lf 103916399648939) (lf 6241755165) (lf 3522845)) (node (lf 53328528777241) (lf 5973286983) (lf 62129454243881) (lf 3408225)) (node (lf 1053937981860438154) (lf 62127843434573) (lf 70926084186217) (lf 113259361976336))))) (node (node (node (node (node (lf 1138823) (lf 131951059927056) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 62128917192783) (lf 13577312604388730732592)) (node (node (lf 9731956871) (lf 131955220676686) (lf 9731956871) (lf 9731956871)) (lf 7852236853) (lf 135804250415255) (lf 1121531562716496056)) (node (lf 118207768879239) (lf 138001394393243) (lf 139103322218709) (lf 3178789)) (node (lf 160532187676712) (lf 5973286921) (lf 13282160193960348811304) (lf 3162467))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899674126) (lf 132506252353741) (lf 6644457523)) (node (node (lf 82208726765350394861289480) (lf 136354877866086) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11437260579666835849238) (lf 48934106505241) (lf 139105067180253)) (node (lf 119307280507029) (lf 68723570810909) (lf 53332555800657) (lf 3408183)) (node (lf 127005875314855) (lf 7181295691) (lf 59930565173291) (lf 3539307))) (node (node (node (lf 2885902347) (lf 136351119769646) (lf 2885902347) (lf 2885902347)) (lf 97318524526737) (lf 679955) (lf 136905641074869)) (node (lf 10403094675) (lf 1107986675685179542) (lf 136903762043033) (lf 2056439)) (node (lf 10404224881745549475850) (lf 1679561) (lf 7181492323) (lf 3227973)) (node (lf 15637749927) (lf 7315529805) (lf 1062978719843958954) (lf 3506547))) (node (node (node (lf 112711552868493) (lf 128655343566906) (lf 112711552868493) (lf 112711552868493)) (lf 32439284424723) (lf 14564368533) (lf 13872528070710125199448)) (node (lf 954862087250813074) (lf 833265998702641304) (lf 1558297154291384394) (lf 3416479)) (node (lf 990895282651873428) (lf 127008023060679) (lf 135805190037703) (lf 3490135)) (node (lf 102816082665643) (lf 114912858300559) (lf 139104127639757) (lf 3383707)))) (node (node (node (node (lf 1105927) (lf 95667712540696) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 53331750395921) (lf 132507057856689)) (node (node (lf 11745222795) (lf 126458199326806) (lf 11745222795) (lf 11745222795)) (lf 12685090997) (lf 972895731106496662) (lf 16846250171)) (node (lf 118209782145171) (lf 846779546229620890) (lf 139103322218653) (lf 3309861)) (node (lf 12081004712) (lf 13490512009) (lf 132506789404873) (lf 3408231))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (lf 97318524510351) (lf 123709085524113) (lf 203416228479026)) (node (node (lf 114908697059465) (lf 138554169589866) (lf 114908697059465) (lf 114908697059465)) (lf 135802102669491) (lf 66526963769417) (lf 139104664527037)) (node (lf 972878684850667668) (lf 139100906021045) (lf 106390194929471084095537232) (lf 3522871)) (node (lf 127005875298439) (lf 12175328513094859710474) (lf 1630362445917274154) (lf 3342701))) (node (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 14363025554) (lf 138554908508340)) (node (lf 12013723795) (lf 66524279136309) (lf 136904298930377) (lf 8658067553)) (node (lf 102814874558603) (lf 1630279) (lf 1917155) (lf 3162439)) (node (lf 15637881001) (lf 15906480331) (lf 68727060930667) (lf 3309941))) (node (node (node (lf 918828892453707914) (lf 1687630) (lf 918828892453707914) (lf 918828892453707914)) (lf 11289668611578937106450) (lf 9003002018649834406036) (lf 136905775554793)) (node (lf 30238247673875) (lf 1116994424494424216) (lf 1810525) (lf 3547567)) (node (lf 10335993998) (lf 127008023044231) (lf 1108013067185963206) (lf 3391835)) (node (lf 129205167038635) (lf 936862535504150670) (lf 132507057627309) (lf 3506559)))) (node (node (node (node (lf 2617434119) (lf 113259898847256) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 62128917192721) (lf 132506990739632)) (node (node (lf 13892706439) (lf 138552827412566) (lf 13892706439) (lf 13892706439)) (lf 16443220149) (lf 1108003719927611542) (lf 68727329366077)) (node (lf 118209782145159) (lf 9224218816401005428890) (lf 1135028616360984732) (lf 3408175)) (node (lf 56628540153895) (lf 15638143177) (lf 136905372803273) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 131951865233436) (lf 110511187435657) (lf 110511187435657)) (lf 96768768688270) (lf 8855378520966094717072) (lf 8121131061)) (node (lf 936845489248256140) (lf 100617327796375) (lf 123709622509781) (lf 1139548161054703804)) (node (lf 1269787) (lf 139100905971869) (lf 106390194929471083827036192) (lf 3440955)) (node (lf 1035927981531652230) (lf 128656686547147) (lf 130307900334251) (lf 3457393))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (lf 1080961229026328720) (lf 6241853525) (lf 16577781975)) (node (lf 14161436819) (lf 11511308765289616048152) (lf 9150593986187843240136) (lf 3162371)) (node (lf 33537319477275) (lf 47834057990151) (lf 1612345848116297798) (lf 3440975)) (node (lf 32438747504683) (lf 15906611405) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 43431850270727) (lf 1917034) (lf 43431850270727) (lf 43431850270727)) (lf 102816619585683) (lf 47834326425623) (lf 136905641238745)) (node (lf 47832446984211) (lf 11584834534455804051482) (lf 6510321693) (lf 3375377)) (node (lf 1228942) (lf 1035945575462789254) (lf 1108012517094375590) (lf 3539291)) (node (lf 129205167022219) (lf 113813011087502) (lf 1135037413930401964) (lf 100065222246416)))) (node (node (node (node (lf 9597689991) (lf 128653061865496) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 132505178595529) (lf 1085497268139327664)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 31339772796951) (lf 48934106603545) (lf 14020102025498824769596)) (node (lf 48930482233367) (lf 68723570860085) (lf 778327) (lf 3522863)) (node (lf 56628540137479) (lf 5302231115) (lf 1080992019110232232) (lf 3391851))) (node (node (node (lf 1138699) (lf 1425454) (lf 1138699) (lf 1138699)) (lf 62125695688745) (lf 5704933395) (lf 68727597867061)) (node (lf 5570224147) (lf 828762948696850582) (lf 136904298930391) (lf 1056863)) (node (lf 1946378251) (lf 4228341815) (lf 15101296848) (lf 3309885)) (node (lf 7046832169) (lf 5436448843) (lf 129207851638955) (lf 3359091))) (node (node (node (lf 95117487743115) (lf 113262180548666) (lf 95117487743115) (lf 95117487743115)) (lf 32439284441139) (lf 16443416787) (lf 2039929)) (node (lf 99516339626131) (lf 136901614297257) (lf 6376104019) (lf 3260675)) (node (lf 85837127537679366701088780) (lf 12027736550504451858438) (lf 135805324288227) (lf 3359063)) (node (lf 58827831894059) (lf 12322848423588720623630) (lf 13429788193594314162220) (lf 3375485))) (node (node (node (lf 9961593089371192508422) (lf 117661569302606) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1482805) (lf 12617996332616565440534) (lf 1121531563521933528)) (node (lf 118207768879251) (lf 103916399648923) (lf 8389369885) (lf 3211553)) (node (lf 53328528777233) (lf 7047028807) (lf 66527500755017) (lf 3440993)) (node (lf 1053944578930204810) (lf 44535523155985) (lf 62129722695761) (lf 117657408552976))))) (node (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 53331750412305) (lf 13577380161132188794928)) (node (node (lf 11745239183) (lf 136353267253326) (lf 11745239183) (lf 11745239183)) (lf 12416622771) (lf 118211661586583) (lf 1121530463204868280)) (node (lf 118209782161559) (lf 102816351084699) (lf 123709890928797) (lf 3195173)) (node (lf 1417385) (lf 14027399367) (lf 13282196222757367775272) (lf 3309923))) (node (node (node (lf 13355901063) (lf 102265050841116) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899641358) (lf 123709085556881) (lf 203417436569682)) (node (node (lf 82209907429036952849072140) (lf 138553901154406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11437260579116744491030) (lf 66526426882073) (lf 139105067180221)) (node (lf 119309428007049) (lf 68723570745373) (lf 70925010313297) (lf 3424567)) (node (lf 100617059360903) (lf 5302214667) (lf 59930564976683) (lf 3178861))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 118211795902611) (lf 138555110105300)) (node (lf 12013707411) (lf 1107986125593821334) (lf 136904298930389) (lf 2048246)) (node (lf 10537361555) (lf 1745097) (lf 194620672491619) (lf 3260741)) (node (lf 12416589993) (lf 7315628109) (lf 1126029664986939562) (lf 3178869))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 3959873587) (lf 16443482325) (lf 13872528070710125199416)) (node (lf 954862087519248530) (lf 1116994424628740264) (lf 1558297154291384346) (lf 3449251)) (node (lf 990895282651873420) (lf 127008023109831) (lf 135805190037671) (lf 3539287)) (node (lf 96218878664843) (lf 114912858267791) (lf 139104127639725) (lf 3408255)))) (node (node (node (node (lf 2617319431) (lf 100065759117336) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 62127843418129) (lf 132507057660081)) (node (node (lf 13892706443) (lf 128657222615126) (lf 13892706443) (lf 13892706443)) (lf 12416622741) (lf 1108004270019068054) (lf 138555311341754)) (node (lf 12282159239) (lf 1126003273486450858) (lf 139103053717661) (lf 3326245)) (node (lf 1368103) (lf 14564335817) (lf 132506789404841) (lf 3424615))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 97318524477583) (lf 132505178546321) (lf 2007157)) (node (node (lf 792713258540826760) (lf 136355548954736) (lf 792713258540826760) (lf 792713258540826760)) (lf 101717107859607) (lf 53332287234073) (lf 139104664395965)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 106389051217826615441096736) (lf 3211577)) (node (lf 819750800968704134) (lf 129206509478091) (lf 1630361895557480490) (lf 3285391))) (node (node (node (lf 10403045515) (lf 123157516910646) (lf 10403045515) (lf 10403045515)) (lf 132503030833297) (lf 1744981) (lf 16712130791)) (node (lf 14161207443) (lf 31339772715033) (lf 123709622395033) (lf 8658034801)) (node (lf 12550627475) (lf 47834058006599) (lf 1892455) (lf 3162443)) (node (lf 15637749897) (lf 14832771277) (lf 62129722712141) (lf 3342709))) (node (node (node (lf 1171471) (lf 1753174) (lf 1171471) (lf 1171471)) (lf 102816619602099) (lf 1761367) (lf 136905775554777)) (node (lf 47830433718291) (lf 1531963) (lf 6510321749) (lf 3383707)) (node (lf 10335993998) (lf 1035945575865450695) (lf 1108013067185963174) (lf 3440987)) (node (lf 102816082649227) (lf 936862535504150670) (lf 1135039063399416012) (lf 3539327)))) (node (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 123709085573325) (lf 1085497268139327664)) (node (node (lf 113811198697607) (lf 126458870415456) (lf 113811198697607) (lf 113811198697607)) (lf 9002857885867424759956) (lf 1777753) (lf 68727329235005)) (node (lf 7896026202252887867526) (lf 1126002723126591642) (lf 794719) (lf 3440943)) (node (lf 30239724199943) (lf 14564270217) (lf 136905372803241) (lf 3260777))) (node (node (node (lf 110512261243017) (lf 136349911810076) (lf 110512261243017) (lf 110512261243017)) (lf 96768768655502) (lf 1728595) (lf 8389566549)) (node (lf 936845489248256136) (lf 135801968418983) (lf 136903762043093) (lf 1139548161054572732)) (node (lf 32437539397651) (lf 139100905906333) (lf 123709890961617) (lf 3506491)) (node (lf 1384489) (lf 113263389532298) (lf 138004616011947) (lf 3482023))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 1080961229026295952) (lf 7852499029) (lf 16577781943)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 8265118743802991411352) (lf 3187075)) (node (lf 51129505521691) (lf 56630151012359) (lf 1612345848116297766) (lf 3457359)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 43433863553039) (lf 1966192) (lf 43433863553039) (lf 43433863553039)) (lf 837769598330101906) (lf 12617996333166656897094) (lf 136905641238713)) (node (lf 47832446984199) (lf 11584834534455803985946) (lf 8389369941) (lf 3490065)) (node (lf 10335993998) (lf 1646665) (lf 1908841) (lf 3318163)) (node (lf 837765199746654346) (lf 1712209) (lf 1135039063399170220) (lf 102264245534736)))) (node (node (node (node (lf 10134610055) (lf 131951596797976) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 132506252353743) (lf 7852548179)) (node (node (lf 44531361898509) (lf 138553498501216) (lf 44531361898509) (lf 44531361898509)) (lf 30239992635415) (lf 53332287348809) (lf 14020102025498287898684)) (node (lf 48932092846103) (lf 33539064438813) (lf 778319) (lf 3211569)) (node (lf 100617059377319) (lf 58829174317131) (lf 1117020816129196200) (lf 3441003))) (node (node (node (lf 2885787659) (lf 113261375242286) (lf 2885787659) (lf 2885787659)) (lf 62125695688721) (lf 712787) (lf 13724936103172250435636)) (node (lf 3422773267) (lf 1107986675685277862) (lf 123709622509721) (lf 1056831)) (node (lf 3959660571) (lf 4228341807) (lf 15101264080) (lf 3350935)) (node (lf 7046897705) (lf 6241755211) (lf 138004481532075) (lf 3391859))) (node (node (node (lf 112709673787531) (lf 117660227125306) (lf 112709673787531) (lf 112709673787531)) (lf 3691421747) (lf 14295916693) (lf 66528306077785)) (node (lf 99516339658901) (lf 136901614297241) (lf 6241804315) (lf 3293443)) (node (lf 121506572230805) (lf 118211393167559) (lf 128108608643271) (lf 3408215)) (node (lf 58827026554891) (lf 12322848423588720590862) (lf 139104396091627) (lf 3391869))) (node (node (node (lf 9731956875) (lf 123159127523406) (lf 9731956875) (lf 9731956875)) (lf 4094074931) (lf 119311441748167) (lf 1121531563521933496)) (node (lf 10268893319) (lf 138001394393267) (lf 68725987057749) (lf 3244321)) (node (lf 53328528744465) (lf 5973352521) (lf 66527500754985) (lf 3490145)) (node (lf 1053944579064422538) (lf 53331750412361) (lf 62129722695729) (lf 123154966773776))))) (node (node (node (node (node (lf 1204363) (lf 138548129792016) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 62127843434513) (lf 13577380161131920359472)) (node (node (lf 13892722831) (lf 138552290541646) (lf 13892722831) (lf 13892722831)) (lf 12685058227) (lf 135804116066455) (lf 16980599019)) (node (lf 12282159251) (lf 138001260109995) (lf 139103322218701) (lf 3227941)) (node (lf 1482921) (lf 14564270279) (lf 13282196226605859799080) (lf 3342691))) (node (node (node (lf 13356032135) (lf 1277980) (lf 13356032135) (lf 13356032135)) (lf 11142112669538808283150) (lf 132505178579089) (lf 203417436569650)) (node (node (lf 82209907429036952849072136) (lf 131957099724906) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101717107957927) (lf 66526963769429) (lf 139105067049149)) (node (lf 828746454143238280) (lf 11658900734476825231388) (lf 53332555735073) (lf 3473719)) (node (lf 127005875364007) (lf 58829174300683) (lf 1630362445917470794) (lf 3244397))) (node (node (node (lf 9597722763) (lf 1490998) (lf 9597722763) (lf 9597722763)) (lf 97318524493969) (lf 14363033811) (lf 138555110105268)) (node (lf 14161191059) (lf 1515577) (lf 123709622493337) (lf 8658067577)) (node (lf 10537361547) (lf 1745101) (lf 15705358563) (lf 3293509)) (node (lf 11879653513) (lf 14027432139) (lf 1126029114627145898) (lf 3228021))) (node (node (node (lf 918820095555379338) (lf 136351925076026) (lf 918820095555379338) (lf 918820095555379338)) (lf 3691405331) (lf 14832803989) (lf 13872528070710125068344)) (node (lf 954862087519273109) (lf 1116994424628740248) (lf 1558297154291318810) (lf 3482023)) (node (lf 8117414155484147122316) (lf 118211393151111) (lf 127008828350631) (lf 3178841)) (node (lf 129204361732267) (lf 113813078204559) (lf 139104396091597) (lf 3441023)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 62128917192777) (lf 132506789224625)) (node (node (lf 113811198697611) (lf 131955757547606) (lf 113811198697611) (lf 113811198697611)) (lf 16443187381) (lf 9076770979996205891734) (lf 2072701)) (node (lf 14429642887) (lf 1126003273486450842) (lf 139103053652125) (lf 3309867)) (node (lf 30239724216359) (lf 15638077641) (lf 136904835915977) (lf 3457383))) (node (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 96218744414351) (lf 132506252353681) (lf 8389599349)) (node (node (lf 936828446616682632) (lf 138554572243056) (lf 936828446616682632) (lf 936828446616682632)) (lf 135802102669479) (lf 66526963769369) (lf 139104127525053)) (node (lf 972878684850667656) (lf 139100906021037) (lf 106390194929471084095537184) (lf 3359035)) (node (lf 1035923583082487942) (lf 113813212455051) (lf 138004616012003) (lf 3375473))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 132503030800529) (lf 6241820755) (lf 16712130775)) (node (lf 12013756563) (lf 66524279136297) (lf 136904298930329) (lf 8658034785)) (node (lf 12550627467) (lf 56630151028807) (lf 57731273482279) (lf 3359055)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 62129722712109) (lf 3252619))) (node (node (node (lf 25839664226315) (lf 1835104) (lf 25839664226315) (lf 25839664226315)) (lf 100617462112403) (lf 48934106587159) (lf 136905775554745)) (node (lf 47830433718279) (lf 32439015923739) (lf 6510321741) (lf 3522823)) (node (lf 1261718) (lf 963883583378350214) (lf 1044962122311188646) (lf 3473755)) (node (lf 129205167055019) (lf 114363102478478) (lf 1135039063399415980) (lf 83572547584016)))) (node (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 132505178595533) (lf 132506990543024)) (node (node (lf 13892968591) (lf 128657893703776) (lf 13892968591) (lf 13892968591)) (lf 1499191) (lf 53332287348821) (lf 14020102025498824900700)) (node (lf 1253401) (lf 1548349) (lf 6510338135) (lf 3457327)) (node (lf 56628540203047) (lf 15638012041) (lf 132506789159081) (lf 3309929))) (node (node (node (lf 900812294115631238) (lf 138548935098396) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218677297294) (lf 5839167571) (lf 8389566517)) (node (lf 936845489248239752) (lf 135801968418967) (lf 119311441764505) (lf 1139548160517701820)) (node (lf 1946378259) (lf 851282596235411612) (lf 123709823844560) (lf 3522875)) (node (lf 3825541159) (lf 128656552321162) (lf 130307900137643) (lf 3506545))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (lf 1080961228892078224) (lf 14564368595) (lf 16577650871)) (node (lf 86321931657363) (lf 136901614297269) (lf 9150562459341049888920) (lf 3195139)) (node (lf 51131384602653) (lf 56630687883271) (lf 1612345848116068390) (lf 3490127)) (node (lf 58827831877675) (lf 1695823) (lf 13429734148749316948012) (lf 3187075))) (node (node (node (lf 43433863536651) (lf 2031736) (lf 43433863536651) (lf 43433863536651)) (lf 100067639189650) (lf 12617996333166656897046) (lf 136905641107641)) (node (lf 10268893331) (lf 11584834533905444192282) (lf 6241820701) (lf 3244315)) (node (lf 18143888220177) (lf 5436416071) (lf 66528037642343) (lf 3375457)) (node (lf 1053944579064430763) (lf 53331750412365) (lf 1974385) (lf 1179664)))) (node (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 34637770711055) (lf 123709085573265) (lf 7852548147)) (node (node (lf 44532435656719) (lf 128658296356966) (lf 44532435656719) (lf 44532435656719)) (lf 11437260579666835947558) (lf 66526963769431) (lf 139105067245805)) (node (lf 48932092911641) (lf 68723570860077) (lf 6376054863) (lf 3162419)) (node (lf 127005338443943) (lf 43435877294091) (lf 1117024664621220008) (lf 3457387))) (node (node (node (lf 1812062219) (lf 117659421818926) (lf 1812062219) (lf 1812062219)) (lf 62125695672337) (lf 5839151123) (lf 139104933028053)) (node (lf 5570256915) (lf 1107986675685277846) (lf 136903762043081) (lf 778303)) (node (lf 3959644179) (lf 4228309039) (lf 123709823844560) (lf 3547567)) (node (lf 11879653543) (lf 7315497035) (lf 1126029664987136202) (lf 3424627))) (node (node (node (lf 112710479093899) (lf 123157785346106) (lf 112710479093899) (lf 112710479093899)) (lf 3959857203) (lf 14832836821) (lf 66528306077753)) (node (lf 117110136348821) (lf 136901614280857) (lf 6241738779) (lf 3326211)) (node (lf 846763051944411276) (lf 127007486189767) (lf 135805324288167) (lf 3424599)) (node (lf 58827831861259) (lf 12322848423038629232654) (lf 132507057873101) (lf 3416479))) (node (node (node (lf 96216999387275) (lf 126457662455886) (lf 96216999387275) (lf 96216999387275)) (lf 7852171315) (lf 135804250415303) (lf 1121531563521802424)) (node (lf 12282175639) (lf 103916399583387) (lf 68725987057741) (lf 3277089)) (node (lf 1297054836503805968) (lf 7047094345) (lf 66528037642313) (lf 3514795)) (node (lf 1417261) (lf 62127843434569) (lf 13577380161132188991568) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ce3fb823d1075 0x22d6201851907b1 0xfba45bc38d0691 0x122245cc3f3070a) (w 0x22cc30348bb8696 0x22fe3f18788917b 0x226a460c7d50e29 0x1f4a461c8950aee)) (q (w 0x1f543d848c58faa 0x231e30387b18fa6 0x1c42464c4c10691 0x1f543bd48cb8fc6) (w 0x198a3e9c7d3119b 0x1f8436048cf8aee 0x1f8c3e848d18dda 0x23563f1877691a7))) (q (q (w 0x1ddc46bc7e30fc1 0x236e29988d98d82 0x1cba46ec8bf0fa1 0x1b9c3c7472f8fc6) (w 0x1f42470c55911bf 0x238e36088d791ae 0x167a469c8d30e41 0x741f848e58386)) (q (w 0x23a61e388b691cf 0x1f8c3d748eb87e2 0x1e9a477c7e111db 0xd042ec87430f9e) (w 0x1bd63bf86f491e3 0x7bc11b48f38f6e 0x23de0cb822091eb 0x1b02463c8c7119d)))) (q (q (q (w 0x3f40b948f98fd6 0x104c0be853291f7 0x23fe19e883a91fb 0xfca480c0970469) (w 0x15dc45e48eb91d6 0x240e0ed8222917b 0x5d238fc7d70e3d 0x15842ce49058222)) (q (w 0xf3c30949078712 0xe3424849098c32 0x23b43c4490b870a 0x9d61428274921b) (w 0x243e105820d0d65 0x23a2488c5dd0c21 0x69c2b648e988ae 0x21c432885891227))) (q (q (w 0x21dc43a883b108e 0x245e32b86c4922b 0x14f248cc5dd0b7d 0xcc442c491b899a) (w 0x107429e491d90f2 0xcc4344830e923f 0x248e080816e9243 0x5c2492c10102e5)) (q (w 0x4040944927812e 0x25c4244929897a 0x22c004492b9072 0x1d6c23c492d9072) (w 0x4042608128925f 0x24ce3bf877c9263 0x14f23aac7b50ea9 0x1dfc3ab49358852))))) (q (q (q (q (w 0x1c9238cc7190eaf 0x1f8c3b449378dca 0x1cd249dc7771273 0x1f7c398493d8dd2) (w 0x24f649e87708e63 0x2249fc9390fb5 0x250e0a28941828e 0x1c341a086e10e91)) (q (w 0x140c20c8348928b 0x251e29c853d0a0e 0x1b024a4c36507d1 0x105429d47e78fce) (w 0x131c1a485071297 0xd224a6c947099a 0x23224a7c5070a06 0x1b9c38b48c9896e))) (q (q (w 0x254e046800892a3 0x2556362848707e5 0x21ac4abc4150691 0x256e32b82be92b3) (w 0x1d7a374c6e90e51 0x1f8c3ad47298faa 0x1ee24aec7d10eb7 0x1fa23dcc6070dd6)) (q (w 0x1c5e36087170f6a 0x1bac38d495f844a 0x258e394875292c3 0x21524b2c1a70589) (w 0x259e426884b093e 0x1f724b4c75b0eed 0x130c33f496b8fbe 0x1cb43ec870492db)))) (q (q (q (w 0x2340b8472d8306 0x25c604b823292df 0x8da4b9c7410681 0x1b8438649758572) (w 0x1ef431446e18306 0x1a24362470d8dc6 0x25e6045817092ef 0xcfc0a7897b9076)) (q (w 0x25f642c88470012 0x5344bfc0f702dd 0x25f642c897d1303 0x21644c1c9810011) (w 0x261e3448310930b 0x8c24c4c1ed0011 0x22c0ba498b83de 0x21aa4c7c14f131b))) (q (q (w 0xcfc41d499192a6 0x21ac42380971327 0x265e0a68008932b 0x25c0ba4999829e) (w 0x267639887229337 0xbca4cfc2a505e6 0x1f8c3a749a184ca 0x1daa4d2c7771347)) (q (w 0x269e3ae876b8fbe 0x1b1c43b49a989ca 0xd2421185369357 0x1a0c31f8593129e) (w 0x1b3443b49ad8cfe 0x21bc3678876935f 0x155c46f87609363 0x1c924dac4791367)))))) (q (q (q (q (q (w 0x1a9436248c19182 0xfa41e48348936f 0x1d4a4dcc4150a76 0x69c2b849bb8faa) (w 0x26fe0d38236937b 0xfc41f7837300ae 0x15dc2ab49c1811e 0x271628d886c9387)) (q (w 0x30c233815d01c9 0x27262a18896938f 0x272e04781ed0465 0x2736287833502cd) (w 0x12dc4e7c4450919 0x184c1c7859c93a3 0x1dfc3f549d38c2e 0xe341c986188fd7))) (q (q (w 0x1ece37387b293ab 0x275e41684fb1139 0x276610582170b89 0x19a24edc62f0ccd) (w 0xda41f847b18f62 0xba40c382e693bb 0xba63e889da85cf 0x1ccc4edc7d50f7d)) (q (w 0x277e1e383b68e67 0x1a6a3ddc7e30f75 0x1b8c3ee89e18c5e 0x278e00281508dc7) (w 0x1eba4f2c1c504a1 0x1f7c39149e78f76 0x5140b749e98f7a 0x27b63e8866893d7)))) (q (q (q (w 0x27be08781090011 0x27c6142828b061d 0xc3c18a820b03f1 0x234049899913e7) (w 0x1f5c36949f58d86 0x60c000870313ef 0x27ee0ea81dd13f3 0x1ef24fec4af0ccd)) (q (w 0x76c11349ff8fbe 0x27d613989f49403 0x1ef63de87df0f15 0x21ba501c395006d) (w 0x1b4c0004a058a2a 0xe141b946d38daa 0x281e398878a8dab 0x18a2504c02507e1))) (q (q (w 0x234c3344a0b8c5e 0x1b541f748d38546 0x8240fd46d587e6 0xa82506c237046a) (w 0xa1c13b4a0f84ca 0x284e0cb82a29423 0xbda50ac41b0691 0x1cda50bc6bf04ca)) (q (w 0x43c0b946eb8dd6 0x27f616889fc8e6f 0x156250cc0e902e9 0x1cbc3ed4a1b832e) (w 0x287604981728e5f 0x171a50fc6e70e4d 0x1b0c510c05300aa 0x185c1c784309447))))) (q (q (q (q (w 0x1442e34a258c26 0x8f43034a27809e 0x15dc3344a298826 0x28b62ee85c09457) (w 0x8d23a7c8ed0e9d 0x7bc11948ed804e 0x18b418b86b4945f 0x1ec63d886069463)) (q (w 0x1ac24cec99d053d 0x194444d4a338bba 0x19342a44a35909a 0x28e632a8548946f) (w 0x1e7a51dc4610c91 0xa4c3584a3d8f6a 0x83c1194a3f8d6e 0x6fc1194a418416))) (q (q (w 0x6c2522c1b11487 0x8cc11b81bf0046 0x28340298236948f 0x287e50f878e9493) (w 0x1adc35882930c91 0x281e5038a169497 0x1c8c3cdc7df0f35 0x293620d83f0942f)) (q (w 0x1e72527c60d0be1 0x169c3dfc7bf0faa 0xe540e74a518c4a 0x29563df85ac94a7) (w 0x184252bc6eb05e1 0x4240b74a598b16 0x29764cc816e94b7 0x1d3252fc4650d6d)))) (q (q (q (w 0x107429b474d8fae 0x298e04988fa94c3 0x28aa532c61910e9 0x172c34e4a2b8d76) (w 0x29a6308887494cf 0x5d2535c2d110ed 0x7e2536c0930046 0xa2c346830b045e)) (q (w 0x70417580d10312 0xd244ad8493075a 0x12ec25984b90216 0x14dc3628009097a) (w 0x195c1f183e700a2 0xd74259834894df 0x1a32538c493091a 0x1b141a483ad1332))) (q (q (w 0x124c246835d0966 0x5d402a800901a2 0x2714088865714de 0x29ce1c3837094df) (w 0x21aa53ac493091a 0xf9c2494a778a3a 0x29e606780d302ea 0x264453dc05502e9)) (q (w 0x4445378a790012 0x271432b8a7707ae 0x12e41ae849094df 0x14dc1f0849094fb) (w 0x29c41a4845708b2 0xa3c35c4a7f94fa 0x256c0e082eb0516 0x2425e84bb14f2))))))) (q (q (q (q (q (q (w 0xf2c1d7853714de 0x195c53f84150792 0x14544378a770222 0x142244a6f938a) (w 0x9c248849308ae 0x29e601189c50cae 0x172c3024a6f94de 0x1f563ea878c94ff)) (q (w 0x2714540c11102dd 0x6bc0e0895a9507 0x21ac4c88097019e 0xd9454181730222) (w 0x21ac53c86570926 0x2a0e4e281110a3a 0x2a0c068899102e5 0x2714088851d14f2))) (q (q (w 0x2a1e1b283f2950b 0x256c0e08949035d 0x25c22280d312b2 0x2a0c54281751322) (w 0x44428a886f14fa 0x29e453789c50cae 0x2562537c51d10d6 0x209a4acc86b0832)) (q (w 0x14c0b84a798642 0x4244c889549507 0x744503495587ae 0x2664119855710b2) (w 0x5d40df85770266 0x21c40d981b110ee 0x15a4327834b07ca 0x27140c6848d0916)))) (q (q (q (w 0x290a503ca6f108e 0x6cc0d88a8580a6 0x1b0c244836502e2 0x4244f789551322) (w 0x107443a8a6f140e 0xf5c4ac89c50966 0x8c013848a92ab 0x27144ac84b312aa)) (q (w 0x9c249495587ae 0x117c1a44a078046 0x25564aa8a049513 0x6cc545c09707dd) (w 0x27144aa894914de 0x7c01383ea951b 0x23824aac955151a 0x255453b4a8d8a86))) (q (q (w 0x2a2c04981b292ab 0x21ac4ac83ef1292 0x2a3e53789c50a3a 0x264643580931321) (w 0x6cc0d88a8502e9 0x9c1b284850012 0x1474435899107e6 0x29bc4e28a8f088a)) (q (w 0x5ca4aaca0512aa 0x2714119805713de 0x6cc0d881bf12aa 0x9c53789c506ca) (w 0x291652281b2950b 0x18b4317867b10ed 0x2a165428a76951f 0x255454283e714ed))))) (q (q (q (q (w 0x2a462a5856a950b 0x70c2228349075a 0x25c4f781ad0926 0x2a14537851d10d6) (w 0x194c4aa80510012 0x27bc53e4a93938a 0x271428a83b510de 0x194c549834312aa)) (q (w 0x2a4e4aa8051138a 0x2a4c0d9809714ed 0x12cc2454a9394de 0x21bc1f88959088a) (w 0x27bc28e851510d6 0x245498a85138a 0x2a5e3298a44952b 0x21ac1f884191409))) (q (q (w 0x2a665498a850a3a 0x8cc171818904ad 0x70c2cf81ad0cfe 0x40422d854b0ad6) (w 0x2a5c52281750912 0x256420e841f0966 0x27141eb83f10762 0x15c5498a8514de)) (q (w 0x14544378a9900aa 0x14744358955152a 0x122c22c853892ab 0x2a144e289590966) (w 0x29161eb89550046 0x2812474c8e90921 0x168c3004a45948a 0xfc22d1c2210aaa)))) (q (q (q (w 0x255400f8a85148a 0x28ac2ba8a6892ab 0x255453b4a2b8cd2 0x185c0e4859c92ab) (w 0x11841a44a458c22 0x29be249886c94d3 0xd22542c055076d 0x211a549c4b30972)) (q (w 0x2a5616382d10586 0x21ba54bc3670925 0x132c1a44a998a76 0xd0c1a389b89537) (w 0x14f24dcc17307ce 0x21b44dc8a9d9526 0x26e60b983e30a36 0x281254fca930915))) (q (q (w 0x61417549b99372 0x26e64dc8a769543 0x21ca551c1db10b1 0x25641f44aa58b8a) (w 0x21bc1f98991088a 0x26e428d886d0a2a 0xfa2553c51d10d6 0x21bc5538a9f082a)) (q (w 0x146c28a886b10da 0xd2254fc9b90a3a 0xa3c3254aa788b2 0x28aa554c67b0d06) (w 0x170c4394a2b8d76 0x15640e881db0a82 0x1bb43888789044e 0x216454a8a2b0fa2)))))) (q (q (q (q (q (w 0x26641e9881110ee 0x125454984bd0976 0x255435f853d02de 0x2a2c41d83670696) (w 0x1b44dc894910e2 0x14ec28e8a9f10d6 0x5ba515c51b10da 0x2aae1628a95819e)) (q (w 0x26445158197108e 0x21c4545883b12aa 0x21b428e886b1292 0x26e60b989b90a36) (w 0x216223fc47f0a79 0x12943334a2b861e 0x26e423f89c4955b 0xf940b9447f953e))) (q (q (w 0x11fc54f851d10d6 0x9540c2825288ff 0x95623f8a0484a7 0x11fe438854310e5) (w 0x172c31289e70c09 0x19ea4dcc6bb151e 0x1a5c4f3c5750c5a 0x1aec3d787db0c02)) (q (w 0xb1c2ba8682953f 0x1c843c482a30aae 0x1e2635f8a9f0dda 0x2a7e28a853d10dd) (w 0x1ebc38a878f0b45 0x1c9c37686e50dce 0x15dc15187210e4a 0x65c35f86bb05a2)))) (q (q (q (w 0x1b9622c84488b47 0x120454983af07d5 0x1454437886b153e 0x42428e899113de) (w 0x72c2cd43eb84aa 0x21dc373c67b0cfe 0x22cc2b988710b46 0x8dc439854b1076)) (q (w 0x3a44aa80570762 0x21d420f841904aa 0x122422d83f3083a 0x211c084899113de) (w 0x95408088110222 0x21ac1f589590966 0x1c8628a886f0a3a 0x1aec303890d0aad))) (q (q (w 0x1e2426d89b88e4b 0x18fc43c85430b96 0x3a439285750cf6 0x72434144db84aa) (w 0x8dc0f28257038a 0x65c26d4789846a 0x25543c4883b1166 0x8f42d144db90ea)) (q (w 0x20ec54182368b47 0x255426d88770b46 0x20444c8825501d2 0x107c3fb895907ea) (w 0x1474435841d10ea 0x8da26dc51510de 0x119429c478983e2 0x15d42bb88770cf6))))) (q (q (q (q (w 0x20ec45981970e4a 0x21c426d88730f12 0x21d4390834b06ca 0x256420f841d0966) (w 0x264442383eb07ea 0x4444f781090202 0x147428a886b10de 0x27ba1f5c25512aa)) (q (w 0x7442e384db8762 0x1ebc37687110442 0x1fdc43a823d117a 0x1afc35d841f083a) (w 0x152450286c304aa 0x65c10d864f10ee 0x195c423865310e2 0x21ac29e83f507d6))) (q (q (w 0xfac2418a050a3a 0x168c43a448384aa 0xfc420f841d0fee 0x27bc080808d1022) (w 0x9542438a0501d2 0x193c43b8657108e 0x21cc1f5865310e2 0x29da241ca770906)) (q (w 0x22c523805707e6 0x195c12a848713de 0x120c41d83eb0ca6 0xfae51e85aa84ab) (w 0x255a12ac2551389 0x25c1f944838832 0x168e20e83e8890f 0x1c6a35dc68b0b7d)))) (q (q (q (w 0x7040d747118f72 0xb14390c2bf0e37 0x41c0b780cf0e4b 0x1bb43ed869c8f1f) (w 0x44fb87408ddb 0x98c4fc47418682 0x10a41a447b984b6 0x255603e8170921b)) (q (w 0x12444abc4570891 0x844e2c4931373 0x14f41e6853893ef 0xd0c1a384d7140b) (w 0x25164a2818294ef 0x2a7e29d838d0a71 0x21e2557c4610d61 0xe1c1b74ab18d96))) (q (q (w 0x2ad620985329567 0x19fa55bc77f0f6d 0xafa55cc67b0396 0x109429d4abb84de) (w 0x1b0446b8666957b 0x14ba55fc62f11af 0x1dac3f24ac191b2 0x2b1636084e31587)) (q (w 0x2b1e28a86cb09e2 0x1d02564c6530a91 0x15c2565c39b074a 0x1232566c38f070a) (w 0xf4c2f94acf8976 0x16b4177862a95a3 0x138c376876895a7 0x1214240846a8ddb)))))))) (q (q (q (q (q (q (q (w 0x2b562e585a68ed3 0x14ca56bc5890c31 0x1d024b4c47912d2 0x19f221fc43f086e) (w 0x131c1a44ad98c9a 0x15d430c4adb899a 0x2a6e2628a9a95bb 0x2b42486c4231219)) (q (w 0x2b7e30c86110426 0x138c3cf87b50edd 0x1ed61d1879f8b5a 0x67c00481e50315) (w 0x17ac1a44ae18352 0x124a571c9d50c26 0x290c11b4ae586ca 0x15402683ee9487))) (q (q (w 0x139449d852e95cf 0x18943bf87c295d3 0x178c2df4aeb8ee2 0x2adc3be4aed875a) (w 0x2ade03e816a8efb 0xa84374c6e90ec5 0x1d7c466852e95df 0x233620185fe8ebf)) (q (w 0x15b2578c4f31581 0x14ca579c1a30b1a 0x6fc0d74af587fa 0x1b043f5876295ef) (w 0x2be63f286c08fd7 0x2b023f1c7e3125d 0x1f7c3f2492f89e2 0x1a5c3eec6c10fba)))) (q (q (q (w 0x1d263a483408fbf 0x19ea3f2c7db0d31 0x23542954afb8c12 0x1dfc3b147e18fc2) (w 0x235637587ec8ec7 0x1caa57ec6c105ee 0xa843f6872b8e7e 0x3c416882a18d82)) (q (w 0x1224012848c95ff 0xfbc01083e89603 0x2c1619082f29607 0x2c1e0ba802507e5) (w 0x2c2658083710911 0x2c2e1f48b0306e5 0x233a586c4bb0a6d 0x8c0d748e391c6))) (q (q (w 0x14c2587c2bd057e 0xf3c29b4b119276 0x23bc3604b1387a6 0x2c562bb855291df) (w 0xafa58bc1c50585 0xe642e34b19819a 0x15b40e086829637 0x68c2b64b1d8b22)) (q (w 0xd02590c591163f 0x9c1b747438e86 0x15ca591c56b0ada 0x23942b94b2586d2) (w 0x162433d48e58ad6 0x2ca61d68b0a964f 0x166a595c3490906 0x41426c4b2d8386))))) (q (q (q (q (w 0xd0226cc4890926 0x81447847478e8e 0x15640dc858691e3 0x1f843604b2f8aa6) (w 0xf6c4d285308fc3 0x1dc63bf8770934b 0xed23bfc8d50d81 0x23562e085bf00ae)) (q (w 0x1e323bfc77f05e5 0x2b0c272478d9376 0x117c29e49bb8d82 0xd441ec4ac38a76) (w 0x22d61a888b49663 0x1842599c3650911 0x1340b94b358b12 0x2ce61a583dc966f))) (q (q (w 0x2c9a4dec6551379 0x194c5724b278c9a 0x233e36688ce95cb 0x27324e8c0fb13a1) (w 0x1b3c4fe406580ca 0x1e260458788939b 0x23f24fec6511641 0x1b4455a48fd8da2)) (q (w 0x2c763268b1c956b 0x25a24cfc33b133d 0x145449749698a2e 0x2ba628a8ae8925f) (w 0x236ec6dd0001 0x1b5c00046df8dbe 0x1b6636c80008daf 0x62000c6db0001)))) (q (q (q (w 0x1c0c0c140198dde 0x1bbe38281828db7 0x60a381c7070305 0x1c2c0c147058e12) (w 0xd063a283408307 0x1b02383c7ed0d81 0x1cfc37c46c18fd2 0x6639f80188df3)) (q (w 0x1d2a384c7d70f05 0x1f6436b470b8fae 0x1bbe3ec86ee8daf 0x1b6239fc7cf0f8d) (w 0x1f3c38146d98f9e 0x1d0e3e787428e07 0x23a2c7ad0f29 0x1eb438240018f5a))) (q (q (w 0xd063d683408e0b 0x1b72380c7750e01 0x1dd43a346dd8eea 0x1b7e39e86de8e8f) (w 0x293a39ec1c3120d 0x1b3445e474b879e 0x1e0e00189c08eeb 0x27d23cac6cb125d)) (q (w 0xe8c59847ad812e 0x1f3e3b587508f8f 0x9d23ebc13d1609 0x7c16242758552) (w 0x1fa6275853a8fb3 0x25123f6c3d30c2d 0xb1245ec57b0afa 0x334392471b8e36)))))) (q (q (q (q (q (w 0x3444f94907800a 0x23bc302492f800e 0x199c4ae84769383 0x293e4b183de93eb) (w 0x13a2582c5e71489 0x1441db4b21934e 0x17ca598c3f107d2 0x2cee30886190426)) (q (w 0x2cf635a82170be1 0x1d0259fc149061d 0x2be25a0c353069a 0xa440714b438ed6) (w 0x5bc0b081650182 0x2d1e36f8786968b 0x7e25a4c5091579 0x1f3c2744b4b809e))) (q (q (w 0x2d3e0998a18969b 0x169a5a8c58915bd 0x172c4e04b538f36 0x2d5608980089383) (w 0x124a5abc1bf0579 0x276c3a94b5986d6 0xd541ee4b5b8c4a 0x110c5654b5d80e6)) (q (w 0x2d863e784e296bf 0x139249fc93f09c9 0x27d25b1c7c30ee2 0x53413b49f581e2) (w 0x1b125b2c311061a 0x1dc43c84b678c9a 0xe8c1a8855309c6 0x2dae32786c496d3)))) (q (q (q (w 0xc8409e893f0d35 0x2db61b983f0927f 0xedc5b7c0510006 0x13925b9cb0b16e3) (w 0x2dd634d87d70c42 0x225bbc5e10c2d 0x2dee0868b79820e 0x11da5bec5c90b7d)) (q (w 0x7c0044b7f81e2 0x27d616889f49703 0x2b2a5c1c0e902e5 0x2e1e1a98b85869a) (w 0x1e625c4c7470f2d 0x258c23a4b8b8dbe 0x2e3e2ee88d4971b 0x1ea25c8c6550d89))) (q (q (w 0x175e10385d70e8e 0x1d823d4cb470a89 0x150c23a85a7147a 0x2d1e21e83a306a2) (w 0x2db6001808d16d9 0x225c9c08302e5 0x4340b94b958192 0x24fe27d893e972f)) (q (w 0x2e662ea85d31289 0x4cc5cdc0e902dd 0x2e7e145818a973b 0x2cf631f8b3d0d61) (w 0x12325d0c5891645 0x17843094ba3886a 0x13ec09e8b74974b 0x241e069890696eb))))) (q (q (q (q (w 0xa4c35b4ba78892 0x2eae4ed876c9753 0x1842575caeb09c5 0xe8c5624bad8aea) (w 0x2ebe1e485be958b 0xd6a5d8c3530e81 0x100c3f0435b8022 0x160e0de85828fc3)) (q (w 0xd225d9c1010919 0x1adc5dac50d0a1e 0x4cc036816c976f 0x2ee637087aa82db) (w 0x1b12557c45f155d 0x2abc5254bbb8ca6 0x2efe2e58696977b 0x12245e0c0cd0891))) (q (q (w 0x162c2b54bc38922 0x2f1e2a08626978b 0x189a5e4c68b0d89 0xd8c2b54bcb8a8a) (w 0xe241c28610979b 0x185c1c78612979f 0xf6c1ad83d897a3 0xf041de83d886b7)) (q (w 0x10400786de877b 0x199a5e9c3dd07b2 0xafa2c1c6630b06 0x1e142a24bd58caa) (w 0x2d660898b588f0b 0x17fc30383c511e1 0xd2c24848f18aee 0x2f66370879897af)))) (q (q (q (w 0x15b25dfc62f177d 0x7e25edc5730712 0x154a5eec315065e 0xfd43084bad975a) (w 0x2846508831097bf 0x2f3c2444be1862a 0xe341c9891097c7 0x2f8e2ee8be317cb)) (q (w 0x2f9e0f9814b0621 0x2fa608180fb0011 0x14ea5f5c0cf057d 0xd4423a4bed921a) (w 0x24be069892e97df 0x171c35d81eb0be9 0x174e2e985fe97e3 0x2fce5f684b30a71))) (q (q (w 0x2fd61a283851785 0xd1432983631785 0x2fe65fa853c97ef 0x2fee1a1858b1675) (w 0x15225fec4350c51 0x177448888d50b16 0x304072458b8d0e 0x62a5ffc12f0262)) (q (w 0x43c2484c01865e 0x301646c85309807 0x5c2603cb890b09 0x9c0d64c0980da) (w 0x30362f386b09817 0x302e2b68c0b0ad5 0xb14161828504f1 0x434608c1ab181f))))))) (q (q (q (q (q (q (w 0xd8c25f84909827 0xb1c24a867e982b 0x12440368b38982f 0x177c2df4b3982ea) (w 0x306e2c983489833 0x307625f84b50691 0x2f3260fc58f0ad5 0x14aa5e6c64d0b1e)) (q (w 0x2c8a610c4fd092e 0xd22611c56b070e 0x2aa2264c4d10992 0x193459384d188ca) (w 0xf3445b4c258b12 0x164c55448b788be 0x177c3084c27868a 0x30ae170818a9853))) (q (q (w 0xb0616382590581 0x30b632082d70cf9 0x30be2f2832f0d6d 0x30c6320832b0d69) (w 0x30ce1a2838f1551 0x30d63f389db0c49 0xb1261bc5750ad5 0x30ee0858c3984e6)) (q (w 0x1ada61ec2930c95 0x30fe34385e5066a 0x1a0a620c68716cd 0x17742ca8613038a) (w 0x3116320818a9887 0x192a623c20904a1 0x2442624c59b030e 0x253c29c4c4b921a)))) (q (q (q (w 0x2d7e21c8b5e989b 0x139a627c6870d89 0x5ba49dc52f1276 0xfd430c4c518266) (w 0x31560368b4e98a7 0x30a25f7c43d17dd 0x1fac5f74c29921a 0x315e58e8c0a8fd7)) (q (w 0x2fea62cc24d0c35 0xb7433f4c5b871a 0x317e2f486b298bb 0x5c25bac32116e9) (w 0xd942b54c61810e 0xfa41c38b0a98c7 0x319e1d6834898cb 0x154a634c20d03e9))) (q (q (w 0x31b61a58c6b8a86 0x12424f5c10913d5 0x1b9a473c36711ce 0x31c61a48c6f8c7e) (w 0xd22637c34518dd 0x1d341d54c7388b6 0x15242df43ab92e6 0x16542c481ae8e9b)) (q (w 0x18ac13f863c98eb 0x18fc1a44c778c4a 0x31ee126861698f3 0xd225bfc4a116fd) (w 0xe3c33d4b3d967a 0x99c36f4c7d8d52 0x3206065830e98ff 0x320e31b825d0c4d))))) (q (q (q (q (w 0x11dc23a801506b1 0xd242f18a4a86b3 0x1a1c5194c858d0e 0xd141ae8bc2990f) (w 0x322e02783ee9913 0x2b9260cc3ad1831 0x1f4c2974c8d8222 0x323e1a285108fa7)) (q (w 0x32462be81930aa9 0x2a22649c01f0359 0x1dc42734c958792 0xec41f74c9791f2) (w 0x326e085848c9933 0x252464ec3cb0c21 0xfa264fc4170b12 0x105c50a4ca1875a))) (q (q (w 0x2ca61a18b28942b 0x17745f28aaf0691 0x32960e286189947 0x134e1a1834709a5) (w 0xfcc653c05502e1 0x327664e8b3a9953 0x14ca655c3c9154d 0xda41f94cad893e)) (q (w 0x32c60ef85ac995f 0x2cca659c08707e1 0xd943298491019a 0x32de0a280d4996b) (w 0x32e62b5839311c9 0xfba65dc7630f85 0x179c5254cbd810e 0x17a40c54cbf868e)))) (q (q (q (w 0x164417086829983 0xd7c60f4cc38c9a 0x33161e78348983f 0x181a663c3470be1) (w 0x33262098ab50efa 0x11d2665c43d08ed 0x15dc3034ccd887a 0x1dac21e84e2999f)) (q (w 0x334e083816e99a3 0x27d6317843d13e9 0x335627189a708f5 0x14ea66bc93d05e9) (w 0x336e2658cd9929e 0x2cc2642c94f1909 0x2f945984cdd870e 0x322266fc343070e))) (q (q (w 0x328c66e4ce18c9e 0x190433f4cdd8686 0x3396232834899c7 0x1b1266dccdb0a79) (w 0x1f1a673c6b10cda 0x1e82674c3a316c2 0x1bac17a4ceb8eae 0xd241e9861099db)) (q (w 0x287e50f855299df 0x132c54d894f1295 0x33c62c4856a9297 0x1f2a679c4151535) (w 0x19cc3084cf58dba 0x33e62f386b119ef 0x1b8e29786e30ef1 0x33ee33e84610c95)))))) (q (q (q (q (q (w 0x9e267ec6510d89 0x33fe15e82c3020e 0x231a680c0ff02e5 0xa6413548c78aee) (w 0x151431286270876 0x1b8436d87870e3e 0x18e45cc426b9732 0x15fc13542998c76)) (q (w 0xc9419183210b02 0x1a5c3338663119e 0x1af4317869b177e 0x1de44b587770f76) (w 0x1392135c77b118a 0x19443414323827a 0x15fe0a28008864b 0x222c0c1ef0629))) (q (q (w 0xc8434e471f80a6 0x124422b88ea8ef3 0xc523bdca9706ce 0x12bc56048cf83e6) (w 0x340e31788549733 0x341628485050691 0xa1c18a4d078a6e 0x13cc5744d098622)) (q (w 0x342e125823295d3 0x343634581ef0621 0x8d2687c60d0465 0x9141194d118c1e) (w 0x16243268a909a27 0x157e2af8d109523 0x8da688c08f07e5 0x1ad268aca430362)))) (q (q (q (w 0x10f44d44d17850e 0x1a2435b49a9999a 0x13146148a9a9a33 0x34760cf856c9a37) (w 0x185c68fc5b50d89 0x348e0a481709a43 0x2fba692c09707e1 0x2fba527c351149e)) (q (w 0x11d2590c43d1642 0xed2693c4e9134e 0x34a62e385c10796 0x107c29d4d2b8d86) (w 0x23e43b18cca9a5b 0x34c62b481b09a5f 0x237633488dd0aad 0x34ce0b280c302d1))) (q (q (w 0x1a5a69ac1c30361 0x67c1184d378cba 0xc44067830c9a73 0x34f610786169a77) (w 0x5840b1821500d1 0x1ddc3ad8cca80d3 0x2d4426b42158a5a 0x1fca62dc45f18b6)) (q (w 0x316c0428853080e 0xfd4427853d0a76 0xf7c1ed884b06a2 0xe8c28e810901ee) (w 0x1b400e892b125a 0x15ca495c8511072 0x237c5d6492d8a96 0x1e743ea8554975b))))) (q (q (q (q (w 0x1346268867a98b7 0x31265548c490dcd 0x15643dec7bd0c49 0x350631686809a7f) (w 0xa8a6a1c5c90c09 0x18b4163862513d2 0x224f4c67b0d06 0x274a6a2c0cb003a)) (q (w 0x88a6a3c185048a 0x1c441124d4992c2 0x316e0c68c5a8e23 0xc526a5c2870671) (w 0x32c0044d4d8566 0x6c40c281fa9a9f 0x34540298a0d1a2a 0x277e4ef83f09aa3))) (q (q (w 0x23a41f84d53890e 0x23a61b38a97090e 0x2f8234cc5d10d31 0x69c1614a9783da) (w 0x25c08788e89aab 0xd9402b8d1491d3 0x32a26abc3f107de 0x70c0d64ca9811a)) (q (w 0xa7a6acc56b0ae6 0x1c6c4ad4d5b84ca 0x35762a085ac8e37 0x16fa4cec99d05e5) (w 0x15ca634c5c718d2 0xd2c2ac4d5f86ca 0x358e1b28d589ac3 0x61c0e08279057d)))) (q (q (q (w 0x27e26b2cc0f035e 0x18a20c8c1990322 0x17242e24d6784ca 0x170a6b5c3991ad3) (w 0x25841104d6d8a92 0x115c23e88ea9adf 0xe4c1c4849088fb 0x35ce3568c3c9ae3)) (q (w 0x124c246802114e5 0x359400f8c0e9aeb 0x2f5e24a8bd69aef 0x35e600f80210ae5) (w 0x353a5eecbdd061d 0x35ee16182bd021a 0x29326bec1971129 0xe241f84a4d86c2))) (q (q (w 0x15b259dc41b1676 0x106c1b94d7f8b12 0x2b761fa8adc9b03 0xcec12d831b05e1) (w 0x14f4282848284b7 0x24c4ee4d838a72 0x41c54a82be93bb 0x36160118172952b)) (q (w 0x361e0ed85430b51 0x302a1afc35f129d 0x9dc1864d898a96 0x3636679853a9b17) (w 0xdca6c7c3c9076d 0x8640c54d918712 0x36561c383729b27 0x18426cbc14702e1))))))))) (q (q (q (q (q (q (q (q (w 0xf2c2e34d998b26 0xd441ee4d9b8b82 0x367e20386069b3b 0x21324c9c993108d) (w 0x5240b74d7d9afa 0x368e2f085c09b43 0x17fc6d2c40310d5 0x233636888cc9b4f)) (q (w 0x234252bca570e0d 0x22fc1ee8557043e 0x139a10fc3511346 0x1afc35e84f31622) (w 0x78436e870e9623 0x1c3e048817283c3 0x1f3c1ed4da981fa 0x36b635f84e71b57))) (q (q (w 0x8cc118804d1701 0x36be13b830a9703 0x2e026d8c14f0621 0x78c6d9c3111a76) (w 0x1acc23286489b6b 0x17026dcc6b71b6f 0x78c0c54dbb8a92 0x36fe04880089b7b)) (q (w 0x17ca6e0c01f02e5 0x370e3098619079e 0x371607b814d02e9 0x2c461d184051621) (w 0x8dc0f688fb0011 0x264c423833b10b2 0x371e0458dbe91f7 0x21644c0899311f6)))) (q (q (q (w 0x274a47dc8470676 0x3fc0b74dc9841a 0x24fa6e6c8fb1b97 0x373e436843d0c5e) (w 0x216441382c50cae 0x37340a68145019e 0x21dc07f86bf0d7a 0x29226e6c8fb05ba)) (q (w 0x216419e883b1b8e 0x13ec5b186249ba3 0x37440a48827087a 0x150c0b786bf0266) (w 0xb1432b886d0c5e 0x36fa6e8c0ff0b42 0x914118823503ca 0x8dc10482349ba7))) (q (q (w 0x127c4374dd59b8e 0x18a427d8b629baf 0x4cc35f8149104e 0x37666e3817296c7) (w 0x13ec3138bab09cd 0x209c31785430746 0x20ec19e88590292 0x4cc35f89911b8e)) (q (w 0xb7443b8dcb1a02 0x21dc6e68dd104b2 0x23ee43888fb05ba 0x5bc0b980d11b8d) (w 0x264c6d481b09b9b 0x376e47d81c11ba3 0x34fe1a8843d1a7d 0x28f45f98ad510e9))))) (q (q (q (q (w 0x13ac27887c110de 0x2b5635f8aeb0c4a 0x281c539ca731765 0x21b456a84350926) (w 0x63443885431a7e 0x124a56ac3a307ae 0x3fc56a4a7394e6 0x18bc47d8ddb055e)) (q (w 0x199e3e9866695ab 0x28743e9c097035d 0x7c3e94d3f82e6 0x377669f886a8fa7) (w 0x376c0e080ff15aa 0x127c4364ad591f6 0x21dc16e8dd09bb7 0x23ee47d81c115aa))) (q (q (w 0xcec142828b1455 0xb92515c84705ca 0x2b560e08285054e 0x211c0d4833b12f9) (w 0xcf442c4dd19326 0x69c0d5883b1332 0xcec4cc88589bbf 0x377c4c988470352)) (q (w 0x37466e888fa9bbf 0x1af420283a31349 0x372c6e849a58d7e 0x21b26e8c8fb1bbe) (w 0x23fc42c4de1887a 0x211c32a892c9bc7 0x19542b94de58676 0x37a65ed836e9bcf)))) (q (q (q (w 0x152c6f3802114b9 0x37ae47d8dd10b42 0x37b64c989811b8d 0x334a6f5c8591bd6) (w 0x2aac6e34def819e 0xcf4423883b0caa 0x23ec6e88deb0676 0x3dc6e3899291f7)) (q (w 0x216247dc8fb01fe 0x2411b833b03da 0x3f407b8993108e 0x374447d817301fe) (w 0x3746680899291f7 0xaac2e082170619 0x37ae0f5868b1472 0xa9c00f89990629))) (q (q (w 0x10d421e8a6e9be3 0x9644cc8b630042 0x21dc317816f058a 0x37ac6e88df105ba) (w 0x23ec439868b03d6 0x264c16c82d50316 0x29be41d833d10b2 0x2d8e438835110d9)) (q (w 0x290442c8d3b1b5d 0x211c0c5833b03ce 0x374616e82df05c2 0x62c19d82d5108d) (w 0x79c0e28deb90b2 0x37c611b823503de 0x37ae0f781e71bd5 0x37ce0c582131b75)))))) (q (q (q (q (q (w 0x24fa6faca391a55 0x35d46e74df7887a 0x373e35f86bd0a9a 0xb146e78ddf10e1) (w 0xb6443b8deb1bea 0x209c19d884705ba 0x33c0a280d1130a 0x25c048808b1b8e)) (q (w 0x21cc537816f02e6 0x37445154a6f91f6 0x70434589991b9f 0x371c19d8df110b2) (w 0x3f407b8993108e 0x23ec4398a6f01fe 0x21e43438dce91f7 0x29be6f881c111f6))) (q (q (w 0xb7c0c5832f1b15 0x373e145830c9b17 0x5346c58ad505ca 0x211c19d885914de) (w 0x37ac47d88790d0e 0x37ca537cdf10382 0x8cc53782d5034e 0x1a1c6f881c11bd6)) (q (w 0x1b12537c8fb10f2 0x37ac2f285c11472 0x1a1c16a82d90316 0x8c256ac8fb10f2) (w 0x62c6c5c1c50382 0x34ec145832f1ba3 0x211c19d885903de 0x1a1c5378dc715aa)))) (q (q (q (w 0x30ba537c8fb10f2 0xcbc2f286871b6e 0xb7416c88590316 0x20ec4c9833d05aa) (w 0x29be47d887914de 0x21e419782dd1b71 0xb5416c818b11f6 0xaae15586c495ab)) (q (w 0xcbc56a820d061a 0xb640c588fb10f2 0x4cc5a64ad585aa 0xe8c21e8cd307be) (w 0x21c45a6c3510d7e 0xb1432b865510da 0x1b404b886b0556 0x21cc6ea8007141a))) (q (q (w 0xb640c580ff14de 0x216419e883b05aa 0xabc36242ab95aa 0x23843b742ab8556) (w 0x29cc5a6886c855f 0x25c6e3886b1b9a 0x694438817300da 0x3fc5378873034e)) (q (w 0x3752537c33d1076 0xcf441d8a6f1556 0xaac361868910b2 0xb5416c80ff0316) (w 0x36f2155c8fb10f2 0x29be11b8235038a 0x36f4539c32f16c9 0x1a2453781c10316))))) (q (q (q (q (w 0x2b56668875094df 0xcec4c9809112f9 0x36a44cc497d908e 0x264c0c382df1456) (w 0x211c19d88590d12 0x28ae47d88790556 0x21e4515897d14dd 0xcec42c899311f6)) (q (w 0x1922155c2ab108e 0x79c50648fb94be 0x2e341ee497d846e 0x297e2f48d469457) (w 0x29be0f18a410621 0x2d361b883450891 0xa146e74b8d8922 0x191e47d8646985f))) (q (q (w 0x220e20284131105 0x20de27884f3106d 0x216c3fa8b111049 0x4cc0a788fb90c6) (w 0x4cc0a688fa9623 0x35d247dcb110012 0x4440b94b1196b2 0x1f4e57287d296b3)) (q (w 0x2d643e98ddf1ae9 0x33c06882c50382 0x1f4e32b81110012 0x62a574c6bd15d1) (w 0x255c5c64cd185ae 0x44459b87d292af 0x2e3648686188fa7 0x34e42b685b903f5)))) (q (q (q (w 0xbac0c281c50396 0x69c16286c5050a 0x373e06982789b6f 0x1f4e08887d302dd) (w 0xbac0d282850589 0x303a6eac2ab1bc6 0x146f18deb834a 0x1f4e08886570fa6)) (q (w 0x21646f8c33b108d 0x37d62a5856c9be7 0x37e642f84f31049 0x6c26fdc5dd0c25) (w 0x8cc11880910382 0x37fe1d183d89bfb 0x37ca700ca4902e1 0x53452d47d38fa6))) (q (q (w 0x380e01389b894b7 0x193c1734e05940e 0x6941624e078cae 0x13c44d24e098cae) (w 0x43c4cc4e0b90f2 0x296c6e3817302e2 0x34a63458d289c1b 0x1f4a707c14f02dd)) (q (w 0x19e46314e119c1a 0x11141a44cb5996a 0xc0e181816e9c27 0xc2c0a78e050011) (w 0xaac7038a5b0606 0x38444c982a70222 0x370400443038fa6 0xc0c18a814f029a))))))) (q (q (q (q (q (q (w 0x264c08887d3054e 0x20c00443039c22 0x26e45884dc180fa 0x53c00480930042) (w 0x4441818c3902de 0xaac7038e111326 0x264c08881730fa6 0x8400443039c22)) (q (w 0x281c1624b11809e 0x24140a783050012 0x296c08884931622 0x381652d87d2940f) (w 0x4440ba8b111371 0x264c7038303140e 0x381415587d31c22 0x2470182c49623))) (q (q (w 0x3814588814f060a 0x381c0888303140e 0x38443e982ab1326 0x43c01081748607) (w 0x1afc5b083de8fa7 0x5c40278310940f 0x28142894b11829e 0x1af44fa4b618a72)) (q (w 0xc3a4fac4a50d7e 0x36ba6a2c1711a8a 0x332a701c30b0196 0x150c427475f8ebe) (w 0x2ba621e8ae89c0b 0x10fa6a2cb111a89 0x2042703c3a50736 0x8da70ac9931b52)))) (q (q (q (w 0x17c270bc6c50612 0xcac1864e1987a6 0x38760a781709c37 0x37b66f68dc50012) (w 0x8d24d2c17b1349 0x37b44084e1f8382 0x3f40044ded9c2a 0x264c6e381709c2b)) (q (w 0x34a2711c1491c43 0x1f1c4384d2983de 0x385c29e864d07ea 0x1afc24a84a510ee) (w 0x332a712cded1326 0x38944374e278d7e 0x1d543948e270942 0x1afc273876f0eda))) (q (q (w 0x38961d181331bda 0x21bc35b874b0a75 0x13ac27d84f310f2 0xc240f182ff1c4a) (w 0x354c11a823710d6 0x53c0b980250046 0x21b46f680f10b42 0x38964c988471c1a)) (q (w 0x38944398d8511e9 0x264c6e388270012 0x3886710814f1c46 0x15ba711c1ef0b8d) (w 0x5340b84e258a96 0x5f47054e279c42 0x14ea714c86f1c17 0x584034886f07a2))))) (q (q (q (q (w 0x1c715c4eb09e2 0xe5417381ce9c5b 0xd2429e84cb0726 0x45c29d85050a12) (w 0x21b421e8ce89c5f 0xb9c32688710d7e 0x1b141c8838f039e 0x45c28285090692)) (q (w 0xf4403441cf87ea 0x38a471781cf02c2 0x21cc0b780c11c5a 0x7bc115822f0316) (w 0xc3c18a832d0652 0x296c0a680071bda 0x1fdc4ca806d1c42 0x1a3c4c98e27010a))) (q (q (w 0x26540368e0a80d3 0xe8c56a892a82c3 0x125468341cf9096 0xf6c665858f07ea) (w 0x21c43aa87290ad6 0xd2c1a8876f0eda 0x27d466a84e310ee 0x73c436843d0746)) (q (w 0x86c35f816110de 0x26540368a5b1bda 0x264c71380850fee 0x152c43986c30d1e) (w 0x5340b780e90d16 0x5bc0608e2b1c42 0x38840a6800700d2 0x1a64c98e27010a)))) (q (q (q (w 0x534034892110f1 0x19b426b40699c42 0x17240b0c6b1155e 0xf6c3a8879b0b56) (w 0x14e454f86c507ea 0x13cc1d1886f0a76 0x248627588270d7e 0x58629c8a9f02c1)) (q (w 0xe3c2b7854310e1 0x15040b0894f070a 0x1e6c2d585ad0b92 0x1afc1fa83db0ea2) (w 0x294a0b0c6c50746 0x14f4173894f0726 0x21bc0b08cdb0a76 0x62c4398921134a))) (q (q (w 0x7440f7822b045e 0xc3c18a832f0656 0x5346f681170d12 0x26540368e2114b6) (w 0x264c71380850fee 0x144a0b0c069104e 0x1a6a289c343068a 0x25ac27185ad0c3a)) (q (w 0x1afc35e876b0f36 0x185c568853a9243 0xf6c1fa840710ea 0x269443789210ea2) (w 0x8ac43983a309f6 0xc5c0e881ef03c6 0x53435f830f062a 0x1fdc4ca806d1c42)))))) (q (q (q (q (q (w 0x209c4c98e27010a 0x24860b0887900d2 0x1624495c40710e9 0x21c43aa856b07b6) (w 0x21dc1a583510ede 0x10f44fa8cd509c6 0x269443781cf10da 0x152c07483a309f6)) (q (w 0x1b0c345816f10e6 0x209c0b088791242 0x37b410d86bf00d2 0x1b47108a5b029a) (w 0x389c04287f7132a 0x32c0b740699326 0x38840a6806902c3 0x73e41b89d680d3))) (q (q (w 0xba2490c513153d 0x386435a42e98eb6 0x370a4ebc6b3134b 0x8d24fac23103de) (w 0x2b466bc8a538352 0x2b56361868b1be9 0x341e212842b0691 0x37b600e80230469)) (q (w 0x253c2884e0b9a9e 0x14462328bb5079a 0x2cb26d1c1e71b45 0x386633e867f0726) (w 0x184a710c3470861 0x100c2984e27838a 0x8d402781fa9c53 0x7040c28d8b1c57)))) (q (q (q (w 0x258c1ec4e2d838a 0x24345fd4e2f88ea 0x2ea45194bfb868a 0x144435b4a338bba) (w 0x162430945118d66 0x23e43ab83da9753 0x1aca718c51d0746 0x38ce34486410656)) (q (w 0xc9271ac90d0a6d 0x17743594e3785b6 0x38ee30486b09c73 0x1ae4361828b0cf9) (w 0x139a71ec6410d62 0x10b41a44e3f8746 0x14e42328b609c83 0x1ef63de85529c87))) (q (q (w 0x11245e1800506e1 0x39161c9859e8893 0x16a2723c6790396 0x16442b64e4983b6) (w 0x393638c82249c97 0xfba727c58f0691 0x2cc2728c41f0112 0x394e58583730792)) (q (w 0x1ae2558cab110dd 0x1b0272acbb5066a 0x325a470c54311c2 0x4aa64bc33d027a) (w 0x129441f4e578556 0x202c32886571086 0x1f3c272480b9072 0x221421e835107ba))))) (q (q (q (q (w 0xfd409984eb1146 0x14e432a806d012e 0x21540b9853d02de 0x125425084a51136) (w 0x10f43e783229073 0xfd4275880907ba 0x14f429c814506a2 0x206440b80091026)) (q (w 0x1340368091012e 0x5bc0b98655093e 0x125441c880d103e 0x20e619e833b1016) (w 0x20fe3c4808b1c01 0x210e423865710d9 0x396642a84a51019 0x43415c883f0011))) (q (q (w 0x396435f8839020e 0xbb419e880b1086 0x10f4191433d8676 0xcf432888469017) (w 0xe3c2cf433b8676 0x127c2528816867b 0x207c250889a9073 0x12bc40a48399072)) (q (w 0x61c67f48159112 0x210e2528876907f 0x20fc70882db10da 0x41c555483f833a) (w 0x240f282369cb7 0x396c6e38173021a 0x3bc01480189cbb 0x36b41ee8acb0eb2)))) (q (q (q (w 0x21ac05c87f706a2 0x1b46e380850266 0x21c40b9816f1a7e 0x39740c681a7055a) (w 0x14f429c83f509d6 0x21dc43782d70316 0x129424d84a10946 0x1afc24a8e1110da)) (q (w 0x14e41c78ce48033 0x1232014c53d140a 0x1a0a3acc1111b9a 0x21bc014c67f0052) (w 0x21b425284a110ee 0x204441f80190eb2 0x37c419d82ed092a 0xcee1448dce8033))) (q (q (w 0x8ca3acc43d0c51 0x20fe1c7859b0c1e 0x34fe0c3819d19fd 0x1a1c21e893f10f1) (w 0x36b635f86bd0d8a 0x37361a283470865 0x1afc21e8b5b0f8d 0x36b43464dcf8a86)) (q (w 0x18b4362886d05da 0xfd46e789589b5b 0x18fc343853710e6 0x21b43168dad0d42) (w 0x21aa6d6c6c510e2 0x185c4954dcf890e 0x20e440a88909257 0x22461d188aa902b)))))))) (q (q (q (q (q (q (q (w 0x2c22708c2890579 0x8c272ec4890712 0x17c435c4e5f809e 0x378a730c3470a06) (w 0x21da00cc2ed0032 0x376e32886571bb6 0x395c0b780c31b8d 0x378c6f980ff02e6)) (q (w 0x6600c82ed092a 0x8d26abc08f1aad 0x2b6c49a4e579cbe 0x32ec3154e5f8686) (w 0x8d265dc43d1996 0xfc2731c1c90386 0x2cea732cd91107e 0xedc45c4b3b8686))) (q (q (w 0x16546e14e678686 0x125434188149cd3 0x39b60a7816a9cd7 0x39be736899702d5) (w 0xe8c2a182af09d1 0x7b46a742af8d7e 0x301a738c30f0622 0xd1c26a4c07869a)) (q (w 0x84c3a54e738686 0x35ce2328d728e97 0x30b2631c65318c5 0x1a246184c2d8ca2) (w 0x307e3268c1e9863 0x2f9a698c0271a61 0x1b2453f4be78d16 0x39d620d8d9894ff)))) (q (q (q (w 0x299a4f0c6c713c1 0x146c6654a678d92 0x39de07e8b929997 0x28ca73cc1e71a25) (w 0x44c7044a338d0e 0x1f1e28e87c69c13 0x2fd2610c5171841 0x14745f74bf5871a)) (q (w 0x337e1c68cde97df 0x32d2714c6d11c51 0x1a1c6514cb58ca6 0x304e0028c129947) (w 0x1c6a3f5c51d0fd5 0xc6ab471b8cae 0x2fc63458bf09aaf 0x301a734c1851cd1))) (q (q (w 0x1b344714c0786a2 0x2afe3638abe91c7 0x1ed226cc65709b1 0x1b443f047b58a3a) (w 0x2c8628e8b208fc3 0x3352693c51b1a4d 0x1b446d34cd58a36 0x38be28f8e2e9b4f)) (q (w 0x2cca5b4c51f16d1 0x194c6af4b338ca6 0x30863658c209abf 0x33325bfc51716fd) (w 0x12fc6704ccd8a36 0x38a628c8e2899c3 0x304a5dfc6cd177d 0x1c54b4c138caa))))) (q (q (q (q (w 0x358e3298d62952f 0x2b123f0c5190fc1 0xd0c2c54ac58a3a 0x26a628d89a88b17) (w 0x33a2527c51f149d 0x25c6a94ce98a3e 0x2d1e28f8b469cf7 0x399210fc51f043d)) (q (w 0x1b344784e659486 0x39f610685f091e3 0xd44202807507b9 0xba46664e7f8a2e) (w 0x3a063ad8ccc85d3 0x278a741c5430aa9 0x3a160ba89e38006 0x158601385611a69))) (q (q (w 0x3a1e4438405100d 0x3a263f884051051 0x15c745c20d03f5 0x2a2c1198e8d8b6e) (w 0x395c7454e8f812e 0x27542ce4e8b8462 0x186466d8e918a7a 0x185c745819d034e)) (q (w 0xbb46f18df107ea 0x7ec02580b29d27 0x1fdc04282331d2b 0x21ac749886f080a) (w 0xfd430b8e8f0bd2 0x3a52749c2ed1bc6 0x3a560428233041a 0x3a5e0458a830465)))) (q (q (q (w 0x167432882d7057d 0x17cc0c5834304de 0x3a6e54d853c9d33 0x378c0ce81a70b3a) (w 0x14f274ecdf105da 0x3a642f58e9d0726 0x21bc74b8009020e 0x69474a87f7080a)) (q (w 0x3a2c43581a7033a 0x37c430c86171d1e 0x3a4c1768de307ea 0x21ac20287f69d27) (w 0x16741cb80b49d2b 0x21ac20287f7010a 0x69c0ce873d1a4a 0x21474a40b587ea))) (q (q (w 0x2d605a8235012e 0xe5e3e8875b17dd 0x21c4436862f0cc6 0x16d46908b910cae) (w 0x37c400c86bd0462 0x177443c8e8f10d6 0xbb46f183f50c2e 0xd442ab473d9d26)) (q (w 0x69c0ce8e909d2b 0x37c405a886f0e7a 0x15d41768de307ea 0x41c55d40b590ee) (w 0x6940f880088e7b 0x3a466e382350466 0x6745bbcb770315 0x3a5e003873d1af6)))))) (q (q (q (q (q (w 0x185c74b85e119a1 0x314c05a86510b2a 0xfd46f18e931d22 0x3a5a05acdf105da) (w 0x1864328859519a2 0x21c2629c6170bc2 0xb140c681a71d2a 0x21b43e8826f117e)) (q (w 0xc0c0e5866916ee 0x6435e8e97058e 0x21ac30c8575020e 0x314c43b86171d1e) (w 0x2dde6f882ed1bc6 0x3a4e036818d0469 0x268c45f83dd0aae 0xd4431786630fa2))) (q (q (w 0x195432b887110da 0x21e4629887716ee 0x15d474785dd10d6 0x1afc35e86190c2e) (w 0x378c05a8df10032 0x347c3094b7785da 0x79c142818b0396 0x378c1188d7b058a)) (q (w 0x37c4083800705da 0x62c2ba8ba498a7 0x21dc46f82d70aae 0x1af423a82e90ec2) (w 0x6740c680190d7e 0x378c6f881a710e2 0xc0c43682c705da 0xfcc2de8232974b)))) (q (q (q (w 0xd2c1a8886b012e 0x1b1443c843d174a 0x21c4181886d189e 0xbb46f18df1034e) (w 0x2e961e383b48b7b 0x79c1198d6d012e 0x16f439e818b0bc2 0x378c62981a7033a)) (q (w 0x2ddc6f8800705da 0x36e06d8cb68b7b 0x18bc06d8df7104d 0x274c0c585dd10f2) (w 0x1afc35e819d056a 0x28e46d18655020e 0x21dc36182ed1bc6 0x16f432b886d0ca2))) (q (q (w 0x1ca45f740db9be2 0xd441ee82b58ea6 0x1b404b886b16ef 0x6435f80db046a) (w 0x21c41768de3016a 0x16f432b886d0caa 0xd4451540db9be2 0x5d4036809710d6)) (q (w 0x21b406d843501a2 0x16f432a865710e2 0x378c05a80190d7e 0x36e6f8810705da) (w 0x25c43583a3149d 0x37240fd45bd80da 0x16f411a8233033a 0x194432b887110da))))) (q (q (q (q (w 0xbb46f180190caa 0x36c4398df1000e 0x21ac3ab87c68b7b 0x36442aa8e7b0f22) (w 0x21c423688730aea 0x1c00285430c26 0x21c411a818d10e6 0x8cc0d381fb041a)) (q (w 0xbb46f180b5046a 0x28ae06d8df1000e 0x6342ba8e8b0c25 0x21cc2a185590aa6) (w 0xf743a987d501b6 0x21ac1a880b500da 0xbb46f18a2b012e 0x2f6a629c8710d7e))) (q (q (w 0x69c6f2836f0a96 0x11b4515809718a6 0x37c400282ed1bc6 0x29d206dc5bd01b6) (w 0x33c0d38175012e 0xc0c4ad8d7b01a6 0x41c2de80db10da 0x378c6f88005000e)) (q (w 0x1d543e340db85da 0x5ac07484790ec2 0x2d400c86bf06a2 0x69c4388e9110e6) (w 0x24029890510da 0x37c41198235034a 0xbb46f180db1b8e 0x2a2c6c08486816b)))) (q (q (q (w 0x16f405a886a8b7b 0x240298057120a 0x8d411981a7034a 0xbb46f180db1b8e) (w 0xab40b940b59be2 0x240698a7481b7 0x28ae181865712b6 0x314e13c8005035d)) (q (w 0x32de44383511149 0x61c1438bd5035d 0x69c0ce89d297ab 0x36060a28cd29a3f) (w 0x372632881a71c31 0xc0c4388b7710d9 0x1afc16282bf034e 0x41c03686510032))) (q (q (w 0x1fdc2038df11b8e 0x378c04b886b010a 0x334c6f84b7785da 0x2d443a8b77019e) (w 0x2dde1768de31b8e 0xb5c6f2c1e70315 0x10f415782bf10e6 0x4cc0298009019e)) (q (w 0x6740c6865102ea 0x69c4388351034a 0x37de1768de31be2 0x3a443b08a8d10e5) (w 0x37dc074810708f2 0x8cc00c86bf06a2 0x8d40d38871031a 0xbb46f18df116ee))))))) (q (q (q (q (q (q (w 0x24140298a2a951b 0xf5c546886d0222 0x8d40d281a70466 0xbb46f18df116ee) (w 0x37de7338372951b 0x15c36a4e199cf6 0x41c08880091ccf 0x8cc546886b02e6)) (q (w 0x2ddc11a81a5034e 0x2a361768de31be2 0x2e025bbcc2d0315 0x33c0d28e8f8e3e) (w 0xc0c32b895b0586 0x8cc0d2871e9d23 0x3a5e0678dc7046a 0x22fc2ab83511bb9))) (q (q (w 0x21c42bb86690fa2 0x6346ef819d058e 0x6435e82c5057e 0x3a444368e9710ee) (w 0x378c54680b510ea 0x2fba6eecdf105da 0x5ca4d9c3511366 0x8cc1768de3045e)) (q (w 0x6344d9886b012e 0x378c748886d0032 0x1954438857705da 0x2d443a8df11bba) (w 0x19a24d9ca8d10ee 0x25c163886b072e 0x15dc4d982350576 0x1af46ee865510e2)))) (q (q (q (w 0x21b474b88770032 0x2a3405a88751d22 0xe5e6f882ed1bc6 0x2e024d9c179104d) (w 0x41c7474ddd80a6 0x378c6f88397021a 0x1afc4da439785da 0xd2c1a88dce936b)) (q (w 0x15c4388577136a 0x8d4119818d034e 0x41c4368dc70012 0x64074810d0222) (w 0x21dc1768de31be2 0x5bc54680b510ea 0x16e42a540b5872e 0x15b45ed859e872f))) (q (q (w 0x26d60458d968b3f 0x2372546c08502e5 0x24141b948dd8d7a 0x15c02983f31172) (w 0x41c0038a2a9b9f 0xe7e1cf85d89d1f 0x195c08889b914e9 0x17665a681a7034a)) (q (w 0xd1c22c84330a6d 0x68c67f49b9868a 0x16fc02b81f4969b 0x1c245e54e918b82) (w 0x24c52647098db6 0x15408680089797 0x2274bc17102e6 0x3a5a74ccd7b034a))))) (q (q (q (q (w 0x62c0428df10e7a 0x2d447f82470486 0x3a7615682368e7b 0x2a2c57380571336) (w 0xbb40868dd49d3f 0x15dc46e4dd59be2 0xb146db818d10e2 0xbb46ea8009020e)) (q (w 0xb1c47f8df10032 0x5ca46ec8770556 0xa1474f88dd0562 0x62c0428df105ae) (w 0xd2c05a82470486 0x23fa158c8ff1a4a 0x23766f88b7b151a 0x2b9c02b89751335))) (q (q (w 0x2a2c158873d11ba 0x37c43fb886b010a 0x2dec0b942b191fe 0x104c20182b08e7b) (w 0x8b472d42b187ea 0x2d46f8873d1b8e 0xe5429e48dd91fe 0x1fdc12380af0072)) (q (w 0x3fc545886b080e 0x5c40b980550092 0x21bc045800307ea 0x23fc15880b51be2) (w 0xac6149867c8093 0x21f246ec04911b9 0x349a4bac7fd080e 0x2e5c0044db7887a)))) (q (q (q (w 0x4cc6db4b979b8e 0x2a2c4cd834b0732 0x1fdc203886b1a4a 0x21b45cb8107151a) (w 0x6446e86570092 0x1261fa88ff1be2 0xafa46ec0dd02d1 0x2e5e328867d0512)) (q (w 0x332a6aac6551aa9 0x278274fc7770eb6 0x366c2fa4ea18642 0xae47004ea38b82) (w 0x288c0044e0182e6 0x5c47008107021a 0x202a700ca3902e6 0x33c15d4ea589d6))) (q (q (w 0x371c116810719a6 0x2d46f882ed1c02 0x1af44634ea791fe 0x12405a82390032) (w 0x6435e87b0918f 0x1ec602480b50472 0x3a9c43882c70aee 0x194443b8df10caa)) (q (w 0x4346074ea79be2 0xbb400481a51d53 0x3aae47f8ea71be2 0x51c41384fb1015) (w 0x5d2405c7af1272 0x3ab647f8df11d3a 0x3a9435c86771b59 0x51c405882710f2)))))) (q (q (q (q (q (w 0x24cc47e886f1d5a 0x1afc3d787b71272 0xaac4088ea70032 0x90c3fb8213041e) (w 0x8246e389bf1d56 0x37c416b818b11fe 0xc0c43680b5038a 0x21ac1a882ae8f6f)) (q (w 0x1a1c36a8873087a 0x3ab467e813300aa 0x26fc4388eab0006 0x8dc0c6830310da) (w 0x62c47f8dc70412 0x2d40e28df105ae 0x21cc53d8d6c855f 0x8e4157887914fe))) (q (q (w 0x26fc75582130092 0x62c47f82091b8e 0x2d40e28df105ae 0x23fc6e38e9d0f6e) (w 0x37c416b818b0412 0x15ca157c0b5038a 0x3a9c72d47b79bd2 0x5ca405cdf1055e)) (q (w 0x41c40588fd845a 0x2d46f88877055e 0x41c5f542af91fe 0xc1d886d49017) (w 0x2dec405899a94f7 0x25c5ac480b9d32 0x2fac74b86d497d7 0x25c4058003000e)))) (q (q (q (w 0x3a9c47f8df110d6 0xd4421e8e2e9017 0x2fae1d180490032 0x69453a833b1b91) (w 0xbb4088895b0586 0x3a9c2fb88ff1be2 0x372674087769b5b 0x37a611481f11af5)) (q (w 0x1d842e187b31a85 0x152471784750732 0x2fac4398de9087a 0xf5c6d6886d06a2) (w 0x1afc35e854d1016 0x2d411c8df10032 0x202e753804911fe 0x35ec0458a83137d))) (q (q (w 0x37c44058871034e 0x5d2405cea711fe 0x202c43b4beb820e 0x332c44442af855e) (w 0x350e1d184e89017 0x2d46f888fd0585 0x21c247ecea711fe 0xa142bb82c5034e)) (q (w 0xaac0e282eb0f62 0x2d46f888fd058e 0xabc32d8ea711fe 0x95c02989548f63) (w 0xbac1568189046e 0x196c2fb80b5038a 0x23fc6e380ff055e 0x1ec4083810d0012))))) (q (q (q (q (w 0x152c2cf48fd9be2 0x36b40c382789b5b 0x23f415e85f705da 0x1e24157865b1d4e) (w 0x1ec4083810d0012 0x1eba47ec8ff1be2 0x21ac30383510fc6 0x23f44388dcf0aee)) (q (w 0x6435f86bd046e 0x3a402480b50472 0x2447f8dc7055e 0x4444368107021a) (w 0x15523f1cdf10f62 0x1d6c45f84770c3a 0x231c2bb86070f5e 0x1f8c0c681a710e2))) (q (q (w 0x6435f86bd10da 0x12447f80b50472 0x1ec408880e9055e 0x37545bc40499be2) (w 0x35ec14282d7058a 0x924122818b1be2 0x2d447f804910ea 0x1edc3078a8a855f)) (q (w 0xe8c2d646bf8ada 0x24142a586be8f63 0x1e2411b805700a6 0x21d415780030116) (w 0x2d46f88655034e 0x1cf235fc04911fe 0x23fc6f8848700aa 0x2d642de473d82e2)))) (q (q (q (w 0x21d435f8df107c2 0x1f8e39e88ff0092 0x21b2463c30312b5 0xe6413788c71b6e) (w 0x2b9c545800916f6 0x21ac39e834b0fc6 0x9140c58df10032 0x23fc02488750492)) (q (w 0x1cf60b88133016a 0x13ec4398a3310f1 0x36dc4d483a309d6 0x924122818b0032) (w 0x2d447f804910ea 0x126413801986a2 0x24515814510da 0x4cc35f88711be2))) (q (q (w 0x2d639e83d702e2 0x23fc6f885d90895 0x21b432b8a748bb3 0x8dc41385d90032) (w 0x2d40038053028e 0x1afc43888ff1be2 0x1cf41eb81710266 0x21b40a380488033)) (q (w 0x1cf400c811116f6 0x21c46f881710266 0x51402440198d7e 0x21ac4368cd30266) (w 0x646e380971d1e 0x23fc35f88711be2 0x12629b886e8033 0x2440d28e01055d)))))))))) (q (q (w 0x37c417680190006 0x116c246401991fe 0xabe0f38230816b 0x176630b83e30b7d) (w 0x2f2235fc10512b5 0x1a246dc473d8cae 0x231e2f486b68fc7 0x23f62f4864718bd)) (q (w 0x86247fc5091525 0x23cc0534a2b80ce 0x36b6136818a91e7 0x20d26dbc45b0c95) (w 0x15d43424db989f6 0x25447683f29b9f 0x212e72c884a91db 0x6eac4651891))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,516155),(20,1121531562246734008),(36,120960776274016),(50,9334975834338937225364),(52,12550848575),(90,9076901584935491117206),(109,101717107859598),(176,12013748371),(182,10066550799),(193,222104838832168),(200,31131758528153741401669642),(231,138553498763357),(240,17531121683048928624328710),(266,240188780772721991279926575126),(271,1022577161913338461127598268463),(297,131953275027600),(298,95),(301,11585118260682304167978),(309,874023451131962454419536601117),(314,837771247530205330),(332,37783396502006285545832488),(336,38689094494807957900247062),(341,12416393279),(343,1058442681200779430),(344,9187586561771723751605),(346,1508762505924239439),(352,9076622334266440097843),(371,136351858475160),(372,38690238458670500240998456),(385,14429921343),(401,12765570287955020832797),(402,1121523865061097655),(413,134704335896755),(414,1117024664621293736),(416,220457719136328),(428,6937391252185562137352696987500616),(429,6775131975356348764950071230414920),(431,9335092956520846581959),(459,16846184619),(463,901257829322032526695904673803),(469,32039633624114613744893962),(478,12322848430735546228806),(501,1914089222441615402),(543,3210107309380807507974),(548,609136020532996766752719880392),(574,977399330801049742),(575,15705358435),(577,123709286916303),(579,113813011087535),(612,136903761952921),(616,9298280544712330551512),(617,1117015867454570701),(620,614085967264501865862003212471),(621,1058464123825250455),(648,9335178530960275210428),(649,138553297805468),(687,74660061741312600339505294),(688,128106460790951),(703,86322065784966),(704,9224430485583491883162),(705,7627077366491404415415201427030088),(709,9335137998013806002377),(719,74962477695182193261084838),(721,1085491219147604166),(734,72846267097939447437975686),(745,111225898334040836526440525),(747,33853944816845430664527933),(748,619042866131243591819385503887),(803,9224489064268377325748),(819,2596448045819348736855267885908000),(844,114852675792886373519163437),(861,1062978719843958971),(863,968375087236792473),(864,233105055793214),(873,213856219643910),(874,8486466158039661658246),(875,216055242899462),(876,218254266155014),(877,213308745809960),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,2596457950850820294415753547317280),(882,14832787602),(883,75264709168105197135397064),(884,2810167),(885,3547451),(886,316950432973840416405159755836),(887,216057524879400),(890,3514641),(892,3547421),(896,3318049),(897,218256548134952),(898,220455571390504),(899,237503102304318),(900,916110691831119367050493263912),(901,3187015),(902,229255959691314),(903,11745280135),(904,2596428235151315378489095767769102),(907,166584602312766),(908,2744623),(909,69521167552049472674644102),(911,94018647244934),(912,609136019315345003808002588806),(914,74357424232830200660017286),(916,3449175),(917,3547447),(918,172077059768360),(919,3121467),(920,3416379),(921,3039547),(923,14429569159),(926,129207046201527),(927,3252597),(928,3099395317538511470598),(929,218258695880776),(930,3285353),(931,222656742391880),(932,224306009833544),(933,130307833077937),(934,1126029664987168970),(935,3023183),(938,3481935),(939,3514703),(940,203417436479538),(941,3383639),(943,316941969976585270539126571030),(945,3514711),(948,73752592532275843088703636),(949,3416411),(952,3514715),(954,111227595520068409375907920),(956,114852675792881974466011165),(957,9076766471994505019527),(958,3023201),(959,38689094494810157191938074),(961,64685206127272410331078795),(962,222108463186019),(964,129204361674891),(966,2941263),(967,9076834012796386697350),(970,563003285641347104),(973,3416427),(975,32342381659918725506744362),(980,3911169165215450349574),(982,74659803369777787093278863),(984,1630361895557521450),(985,3481969),(986,3948044635120364806186),(987,74357461319992925412966534),(988,17833685210871661313736710),(989,3383667),(990,4280113056093288677446),(991,3039595),(995,12322906983028797079631),(999,2842959),(1001,118210855911559),(1002,3449191),(1003,11585118262331840020509),(1004,9076622340863510569095),(1006,209465555796030),(1007,38690238436163497690366014),(1008,4169401060405654708286),(1009,9335169523759611076788),(1010,15200693646216236204092),(1011,230906032537662),(1012,15101198429),(1013,4722830402015615115326),(1014,1085489020191482032),(1029,12618581870388051640342),(1034,1117015867252736089),(1051,138548934877277),(1052,1117015863091470423),(1055,70428415436174596618125454),(1057,136345415245849),(1061,9150548930945954291766),(1089,1080977166776803345),(1096,1135035757279961163),(1113,95667176218673),(1114,100949475365906288218857546),(1115,14832836817),(1116,113813011112078),(1117,1108004270019067975),(1118,36573880323514957748928556),(1119,3383655),(1120,2548015),(1121,9150621011627119288416),(1122,3449209),(1123,9335178533709792379053),(1124,119311441690777),(1125,3383599),(1126,13577312604388730871887),(1127,9224430485583491711115),(1128,227057741840446),(1129,2596448042192239092483072089964566),(1130,9224435015574619799756),(1131,38690090862203211029659704),(1132,194072393007166),(1133,38689205319405182097276960),(1134,8117414168678488023180),(1135,3481959),(1136,38689574294822350798438438),(1137,36574286196931022201487422),(1138,74962477695182193261347014),(1139,9076770979996071747719),(1140,1108003719726096519),(1141,977397681265098894),(1142,932356185352691847),(1143,202868486029374),(1144,61147003124512628533347499552801423432),(1145,111526358554691710335696904),(1146,1058448728514674830),(1147,91277699689437103546294314),(1148,235304079048766),(1149,38884097439371284972358231204972412960),(1150,76473782579687361432944813),(1151,1013431426757615773),(1152,113811266068646),(1153,91277847263391892245962766),(1154,118209782169742),(1155,9076834028190153687187),(1156,132506722082992),(1157,1108003719860527254),(1158,132506252378321),(1159,1139548161054187691),(1160,1139543212648366288),(1161,9076843046387410460847),(1162,8338468814851498491950),(1163,16778977463),(1164,9335178533710799323338),(1165,123709018415257),(1166,103914385932346),(1167,132506252411087),(1168,138553566240924),(1169,14429667481),(1170,14429659278),(1171,13892968602),(1172,1013428123927216264),(1173,8707800048275861135377),(1174,1108014166697361574),(1175,9224425995178608017555),(1176,968384431072116872),(1177,3514721),(1178,132506252411081),(1179,3449143),(1180,3383643),(1181,316941969976585270538254155802),(1182,2842939),(1183,38690238436155800303394845),(1184,86322065850502),(1185,10537361542),(1186,3099395317540793450536),(1187,139103322177743),(1188,1040449725382910154),(1189,1139547610023665871),(1190,139103322103961),(1191,139103322218696),(1192,3481903),(1193,113809252540550),(1194,10335953035),(1195,609136020496085260904162279558),(1196,123709286916174),(1197,968375087236792470),(1198,3088727),(1199,38689094494803559316766734),(1200,3547439),(1201,2810191),(1202,9076838516396282732694),(1203,9150593984536427307062),(1204,316941969755201819257287737366),(1205,3416445),(1206,9187586568370538348697),(1207,13892796555),(1208,113811266068650),(1209,213310893555784),(1210,8265069165717538734161),(1211,16980558011),(1212,11745312907),(1213,10335903790),(1214,6862977020473640075402),(1215,10336018579),(1216,12550611091),(1217,102814605983878),(1218,84121901645882),(1219,1139514072368496794),(1220,842269349062525062),(1221,1058448728581857446),(1222,96217603424395),(1223,102816082477195),(1224,9799065678),(1225,12215238719),(1226,100065155334207),(1227,102814740201606),(1228,12550627462),(1229,113811198787734),(1230,153522700935649406041897353242),(1231,18136064257745605194104854),(1232,11584834534455804092442),(1233,3383631),(1234,626473226745220435611039006892),(1235,2842967),(1236,414379550068752410),(1237,16644055165),(1238,76473745677192017242423480),(1239,16644055153),(1240,16644833409),(1241,85768416796697),(1242,11745337483),(1243,139104731635901),(1244,72543851184605551442641040),(1245,4722789871817656352794),(1246,1044962120432017583),(1247,1040432130981970062),(1248,316950433158366405036788400176),(1249,13208413754460270542886),(1250,1108003719121911954),(1251,121508115734677),(1252,1053965465020031072),(1253,932347939015483531),(1254,13872496542762679066649),(1255,9076770979996406825107),(1256,1108003720128569491),(1257,9150670557827942449320),(1258,132505715417264),(1259,76473782561672416254722220),(1260,1126029113016426669),(1261,3449203),(1262,127007553347719),(1263,8634008583232654786698),(1264,1711436585998450748),(1265,102265051635847),(1266,833263249520951440),(1267,1121531561641943145),(1268,41377211416037468693662091008738115606),(1269,14429692051),(1270,15200693644016407478328),(1271,14429642890),(1272,1126002723596443802),(1273,75566497644411818020651146),(1274,623994626140594960057253593254),(1275,9076766440658155200647),(1276,1918659564040838266886),(1277,32340684347767820887670790),(1278,1121523315976364201),(1279,3416435),(1280,91277847263391892178780174),(1281,977373487780929670),(1282,15101264077),(1283,27808319472989616575340558),(1284,936862532081139847),(1285,1666400589724663858),(1286,8633913992245169733770),(1287,11437260581316170539030),(1288,75564763627951440673325202),(1289,93695551328666912121282582),(1290,132505379938511),(1291,2974007),(1292,10335928343),(1293,13208332681418425950255),(1294,13892763783),(1295,1400676665629884486),(1296,1126029114626760843),(1297,1112518315744649355),(1298,72846488503903778604712080),(1299,1126029114626662539),(1300,111225898279992692725637137),(1301,4787153802823830210221431613161610),(1302,9335178533710799323306),(1303,1058448728581857422),(1304,1139548159443116093),(1305,1139543212648267957),(1306,1112512261316673590),(1307,16712130787),(1308,16577749175),(1309,136355885293748),(1310,3481963),(1311,1139548160517701813),(1312,103915594293390),(1313,96218677321870),(1314,9150670557827942711496),(1315,8486322025257252348046),(1316,8633913992245169840270),(1317,9335178537559157080276),(1318,1085481323139809415),(1319,3800425643785434251278),(1320,4280131072690821414986),(1321,1040428282691043463),(1322,1670894292203814954),(1323,38689094494810157191938090),(1324,1085497268072218825),(1325,14429937811),(1326,12550586502),(1327,9335169526511208620205),(1328,1085491220020134095),(1329,13892788359),(1330,127557308907632),(1331,14020088508102268911676),(1332,134704738697416),(1333,136343267500057),(1334,113810661916807),(1335,9224214306203972616334),(1336,74357239909522246041436310),(1337,76473782304935348033396906),(1338,74357424376962983069401222),(1339,1117016417008984216),(1340,85770296074299),(1341,8671005660219421343883),(1342,9076811512392650924182),(1343,13577366650333239574576),(1344,14429905050),(1345,11476779147),(1346,128656552321179),(1347,1040449725315760270),(1348,121510599164104),(1349,114363102478511),(1350,11745280145),(1351,1108013066178502773),(1352,1121528814071767238),(1353,123709622509772),(1354,135252279746707),(1355,9224214310052397531275),(1356,14765654112),(1357,136904298930380),(1358,123709488234700),(1359,15101296841),(1360,1116994424494465176),(1361,102261762416683),(1362,1126029662772084842),(1363,121510196510920),(1364,9298280544712330510548),(1365,1107986124788383891),(1366,113643749955257344492765209),(1367,1139548160517677269),(1368,16913268865),(1369,977398780709625990),(1370,106389641527148872540094481),(1371,84672462856331),(1372,1121531563521802409),(1373,9076626847213997441171),(1374,123709823754385),(1375,4612231005665252327480),(1376,38689205319407381657403424),(1377,15101239504),(1378,4722848418612812308542),(1379,563003285238792254),(1380,16577749207),(1381,3099408829990284967942),(1382,1108012515953549478),(1383,9187586557925178097814),(1384,9076838540035648512135),(1385,916185040805901156987932467227),(1386,1130531065322496166),(1387,1121528813870252208),(1388,1121530463204991160),(1389,123709622419609),(1390,132502963167313),(1391,9298244509318241820880),(1392,8523206506205483950226),(1393,8892375597952793968813),(1394,1040449725517127830),(1395,114363102093451),(1396,29319698144459534712938522),(1397,4280086029547319476298),(1398,9335178530411660304589),(1399,12654745688531666354198),(1400,38689205319405180889071645),(1401,9076883578784056795305),(1402,871548476862227118711013711904),(1403,1035925232752582790),(1404,228707009282110),(1405,75264709168105747360973009),(1406,38689094494809606832078874),(1407,316949223531480426020239458329),(1408,1108004270019068039),(1409,114363102478471),(1410,76473708761179823231574216),(1411,932356183876026503),(1412,74357424381469331744735432),(1413,8486466158589753508040),(1414,1121520017039089872),(1415,74357424237336549335089320),(1416,137451571470475),(1417,130307229155533),(1418,13208413754460270772294),(1419,9076622340315030012054),(1420,9076748444953826705555),(1421,1126029114626883659),(1422,1121523315976634537),(1423,9076843046387410460841),(1424,3800425643785434251290),(1425,74357498236005668575887560),(1426,9076838540037728813191),(1427,1121530463808970968),(1428,8671005660219488985293),(1429,71032878418060948539039944),(1430,1080992019110232231),(1431,891425031574052344718489616454),(1432,1053956675907190982),(1433,1040450275608510671),(1434,1121528814205984976),(1435,10403102859),(1436,6774933939408913381472115136004175),(1437,9298244509316563935374),(1438,626473226929687874697927688392),(1439,1126003273486450845),(1440,26297235985448724523532298),(1441,190773858123838),(1442,8117522241875204046988),(1443,3984978661712146915407),(1444,123708816728209),(1445,1053937981860438159),(1446,74357461139832446100340905),(1447,9529679895),(1448,76171514199766513923891408),(1449,1878060425422848074),(1450,968374535333232778),(1451,9076626847213796335785),(1452,14429905038),(1453,184175983083602),(1454,100949106390483070995275783),(1455,373842204814802950),(1456,1135030815652741276),(1457,126458199138375),(1458,9224218816401273946282),(1459,16779256039),(1460,264950604278852041717978906703),(1461,16779256023),(1462,8486466158589753491595),(1463,69521130771167260804972683),(1464,579425459516329135913662243016),(1465,70730646913614396473835720),(1466,7708172398800220013483080171347997),(1467,9335174025159879524520),(1468,100615448510598),(1469,12282159242),(1470,1126029114627145837),(1471,12618009843415447429145),(1472,792729753094414482),(1473,1163287),(1474,26297235985448174767718406),(1475,3210111814629904146450),(1476,198467486580808),(1477,198463056855046),(1478,1085495068646342832),(1479,76473782548158868056817868),(1480,16779108535),(1481,10067517575),(1482,85222285721734),(1483,9187523484988258820246),(1484,316949223642192432153032392729),(1485,1261591),(1486,221207),(1487,103916265373864),(1488,616568497394396775895111680200),(1489,1108004270018576467),(1490,114912791191690),(1491,9076834028741788623022),(1492,1121528814205984944),(1493,3039579),(1494,128457260727661745998151750),(1495,9224435015574619922637),(1496,215426957192795951850089234442),(1497,1108004270019068057),(1498,139103053611165),(1499,9335178530959671132317),(1500,200664362090536),(1501,16779108567),(1502,9335178537559157080281),(1503,14020088512500718198876),(1504,14228807831),(1505,1108004270019084486),(1506,9076883578784056942790),(1507,203424885801010),(1508,16510705851),(1509,132505044328583),(1510,1121523315976626377),(1511,132506990485703),(1512,132506990485680),(1513,1012735900909727103666564030482),(1514,467996952189899595032875417734),(1515,1108003715900186695),(1516,198465338834984),(1517,1108012517094400166),(1518,626473226376046830916977508490),(1519,132506990739537),(1520,9224214310052061986962),(1521,76473634974206277642240201),(1522,1139543212648243401),(1523,1058449279075721355),(1524,118207768879242),(1525,100615649910926),(1526,132506252443860),(1527,1540287703315832911),(1528,76171182131347189529133243),(1529,132506252443863),(1530,135254360334537),(1531,127008090284233),(1532,1108009217888542921),(1533,9298244509318174744777),(1534,203423812059186),(1535,65289816507438526236926088),(1536,1139514622124392616),(1537,1108004270018969735),(1538,38689205319407381120532512),(1539,297137346941367964621597106216),(1540,1261583),(1541,74357498236005666428141736),(1542,9335178535360469369037),(1543,9076635854412245549202),(1544,74357461139831894129655943),(1545,127006076756103),(1546,9187586561223712907414),(1547,1121531563520761913),(1548,9224457533572756660429),(1549,1121528814004502732),(1550,136903762043084),(1551,1121523315976560841),(1552,12987070831177098764368),(1553,74357498236005668777279694),(1554,9298280541963484373208),(1555,9298280544712934490313),(1556,8892389116998885998797),(1557,1121498024121827481),(1558,1139547610493149365),(1559,1126002723596443818),(1560,1139547609687875765),(1561,9298280544711256711369),(1562,4722888954308798857278),(1563,1108012517094375529),(1564,9076640358011872919699),(1565,9076766461001603530899),(1566,138554908508349),(1567,1139539913106366621),(1568,139104932946151),(1569,76473745677192017913512105),(1570,1139547611365474472),(1571,797232803033186448),(1572,623997044508981743849286828232),(1573,9335137998015416770772),(1574,139103322177736),(1575,16980558059),(1576,1228827),(1577,69520097627382948394500263),(1578,1812127759),(1579,616568497062355382568473772206),(1580,8892393620597372199057),(1581,1634898480936575074),(1582,9187586568370605449369),(1583,9335178535360469106861),(1584,13892796561),(1585,1044962122311327951),(1586,8486479672687237652682),(1587,1058462474557808840),(1588,75566534713553545852207242),(1589,1612347497450889286),(1590,1612398075187101799),(1591,76473745677191467822153941),(1592,626472924587552504399085011144),(1593,134704336044232),(1594,9187564044322335940742),(1595,112443752373287389384835154),(1596,1139547611365736648),(1597,1085497266528428177),(1598,626472924587538988652400615625),(1599,1842002487586930694),(1600,9224218816399394660499),(1601,1666400588180938805),(1602,9335169523212338495688),(1603,1139544862318485724),(1604,1108004270019043529),(1605,936862535503929483),(1606,1040449725517127863),(1607,1008927826257715356),(1608,13208413748962376736809),(1609,819750800968704143),(1610,121510599155912),(1611,38689094629925842594422813),(1612,1058460275534053515),(1613,9076770979996205768851),(1614,9298244509318241714379),(1615,9187564043225576104141),(1616,1058460275534569670),(1617,1139543212648243404),(1618,1085495067505270953),(1619,13624262795),(1620,13893157003),(1621,121510196502728),(1622,871548477747684348347026112544),(1623,1040445326933213319),(1624,13355924648406880313355),(1625,114363102445713),(1626,75264155684704447117074579),(1627,9298194954321929101383),(1628,74962477695182193261486278),(1629,3615985225196395446294),(1630,114363102478481),(1631,9335178537559492624589),(1632,1139543212782157992),(1633,1121523315305160857),(1634,130306356682952),(1635,1080994218402029740),(1636,2596428235151942711924780267995153),(1637,188022394642454),(1638,188022394642502),(1639,111225898316026437949849648),(1640,1121498024323154088),(1641,12282183827),(1642,3394592767815082098710),(1643,12802319643320634392602),(1644,139103322112200),(1645,139104932864208),(1646,76473782548148971244216521),(1647,1139543211440201929),(1648,136903627759817),(1649,9335174032858675609781),(1650,134705007132872),(1651,9335178538108912894169),(1652,32342566118349514568499279),(1653,2974031),(1654,15975159623998677270554),(1655,8892375600151817486536),(1656,9187586566722344992966),(1657,1121520016837714127),(1658,205060126621702),(1659,9187582063123053093072),(1660,626473226929692370600772370637),(1661,76171514222283411609288884),(1662,16779255991),(1663,9076635854963142459558),(1664,12282175630),(1665,1116992771535577142),(1666,123709890822301),(1667,123709286916241),(1668,1126002723327918234),(1669,1085463728873414798),(1670,1058449279075868826),(1671,8892398111550401233038),(1672,932356186829086859),(1673,1085463729074946190),(1674,8486322025257252274310),(1675,9335178535359059763379),(1676,1139540462862303419),(1677,9187564045425740357849),(1678,9076843046387410395305),(1679,74962293209700666021634215),(1680,9076883580981872033963),(1681,12550643854),(1682,114363102445743),(1683,3247018815225405685786),(1684,8670987641421523443850),(1685,9113750042583590322314),(1686,123709823770769),(1687,4722789869618968641558),(1688,1112498521582665895),(1689,990895282651816076),(1690,1049465169229701254),(1691,940873120095347690419899826265),(1692,1040428282691272873),(1693,1126003273486385299),(1694,1085497266528559277),(1695,9076635854963142418601),(1696,9187586561773535690869),(1697,12765628835849688440858),(1698,1126003273486254231),(1699,9150670557827942441133),(1700,15975159617400802197518),(1701,1135011021960085660),(1702,75564763632450092297044119),(1703,98416425255046),(1704,579425458483194356600140841094),(1705,8634008580482332213386),(1706,1040432681274695830),(1707,7933036814229268979851),(1708,74357461319984127709397126),(1709,11437260581316170539046),(1710,1630427866859126826),(1711,1040455773166624934),(1712,1612398074918617126),(1713,69823804979453883109982342),(1714,609136019426047986247255867526),(1715,1666395639304904759),(1716,1126029113016270957),(1717,1126029110868287563),(1718,1062978720112394410),(1719,15975159617400802197542),(1720,1108013615867830422),(1721,16443482301),(1722,74357424376962983069401231),(1723,609136019426047986247255867535),(1724,1108012517093924999),(1725,1107986675685179530),(1726,8486511180284925698087),(1727,9187586566722344992934),(1728,12282208403),(1729,123709555335325),(1730,11208343687),(1731,13355929156956256165935),(1732,74357572027488309672788136),(1733,101716571013289),(1734,1121520017039106255),(1735,128657693171850),(1736,1049465171377447046),(1737,71333560143779537458888844),(1738,1035947225669755014),(1739,10537255051),(1740,1121528814205796553),(1741,1126029114627170474),(1742,100949106390486919353589774),(1743,111225898279992691517685777),(1744,12550643862),(1745,9224457533572756398253),(1746,113257281757265),(1747,13577731441903123890273),(1748,11745304711),(1749,12802463769505168965646),(1750,842273747646120104),(1751,56826413423925238221193362),(1752,1126003273486385291),(1753,9224218816400871252138),(1754,9224218816400871252141),(1755,138554908500148),(1756,1116978477884440669),(1757,1126029664987168938),(1758,842272098110234792),(1759,96217066496138),(1760,9799082127),(1761,9298244509318241452204),(1762,102814606057614),(1763,11745247375),(1764,194069708595270),(1765,12282183833),(1766,1080981022584717456),(1767,1121530462130864233),(1768,833264898855501994),(1769,1085463729074913426),(1770,5111783788617762958097788251603144),(1771,123153423212631),(1772,11745280146),(1773,135801967747161),(1774,792729752087707787),(1775,127004801458239),(1776,1753171),(1777,12483674175),(1778,1058444880224018600),(1779,1040455772025577638),(1781,74355800919350063341387911),(1782,96768768532615),(1783,12282388627),(1785,12483739711),(1786,1108014166764740774),(1787,579425459516324627911827079302),(1788,1008908581582118970),(1789,1139543212648366256),(1790,8486335539904828006570),(1791,12322906978080524984390),(1793,56826413423925238221193367),(1794,1035927977034801206),(1795,3210107311030276784134),(1796,968374537145409671),(1797,806241102067851402),(1798,14429937839),(1799,12550586507),(1800,9076901567341157327014),(1801,968389932053233811),(1802,84122774159498),(1803,9076640353613826449550),(1804,579425459516324614717687545990),(1805,9335178504020361101482),(1806,12550520971),(1807,833262699832221838),(1808,8265100726655300206736),(1809,9224430507025579335855),(1810,1053969871657287846),(1811,1085497268139139241),(1812,12987016787981905813536),(1813,70729023428980979902275750),(1814,1053944579802652841),(1815,26599578134329822517215302),(1816,4722848412015541075982),(1817,1139547610761617589),(1818,1085491220020134100),(1819,1121523865061089449),(1820,9335178535360469491900),(1821,76473782561672965943689425),(1822,9335174027362191507637),(1823,12765628835850359529498),(1824,1085484072456257681),(1825,1135041811373031580),(1826,1117024664621359272),(1827,131957033476281),(1828,13355929156955920621615),(1829,9187586561224450842790),(1830,12359597778953730048014),(1831,1121524415823773900),(1832,1013423729169260689),(1833,579425459774610575093317304454),(1834,9335151509361906786461),(1835,96768768655499),(1837,135252212498579),(1838,74357535124984718876623054),(1839,132506252288153),(1840,626471413208890032881357258924),(1841,128104850071694),(1842,576949579437753854169768378502),(1843,69521130766643865874161798),(1844,9298280541963685331113),(1845,74357498204473872100819033),(1846,102814404690059),(1847,102814404690054),(1848,75564800543955386132258950),(1849,1008925627905581208),(1850,1121528814205788361),(1851,10268844167),(1852,1085496714558021774),(1853,1053956125547159690),(1854,1080994218401956011),(1855,100949106403997718168330257),(1857,1612347497450889254),(1858,837755302665371783),(1859,9298086833846011830353),(1860,7600761199081552486428),(1861,8744810635517526139046),(1862,130305752514731),(1864,75566571647587284057178284),(1865,96768767614991),(1866,13208337187767973437478),(1868,9076626847213594755210),(1869,136904298856652),(1871,194069708595222),(1872,14020088512499308519453),(1873,76171551088751611135492266),(1874,12766142246207544057885),(1876,9076635854412245516423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521614,get4 s2521614 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521614 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ba6f4c5770cc9 0x7bc6d94caf812a 0x13843154db38d16 0xca4136830a9be3) (w 0x9ae135852e9c03 0x8c0d08dad057d 0x3a0634486b29cb3 0x101c53f4e8f8c8e)) (q (w 0x3a762528cca9d2f 0x2d924d2c9a51d01 0x1a244d24ea7985e 0x3a3c6638648934b) (w 0x19fa663c9a50d12 0xb0a755c63f08be 0x3802756c01f003a 0x84c7474e018296))) (q (q (w 0x84c2e04e8f998e 0x42c4ad4eaf9d46 0x19540d382bc9d63 0x3ad60d187b69d67) (w 0x1f7636387dd13c1 0xb4425280f111a5 0x27863618cf091a7 0xc3a617cc2f1ba1)) (q (w 0xf7a678c6890656 0x14f26e8c8f90eae 0x65c4244eb78976 0x9bc15e4eb990fe) (w 0x39243df86269d77 0x1a1c51647bf8a86 0x1efe13287be945b 0x21f275ec5891815)))) (q (q (q (w 0xcfc4224ebf8746 0x285c14f4ec18032 0xcfc2a181971c92 0x11445c44a1784ca) (w 0xdec0dd8587077e 0x15642d6862b0c4e 0x76c50b82210aaa 0x28f446f89510a86)) (q (w 0xa7c39189ff0e4e 0x1c8e19f819704ca 0x1c9e00481b11cad 0x85607884a10429) (w 0x123250bc1fd1455 0x1b3c6024a2b81d2 0x203c3678b989713 0x1fba5ccc25510be))) (q (q (w 0x236a761c17b02f2 0x646ad4ec58d9e 0x65c11088c11ab7 0x217c44b889503b6) (w 0xf6a460cec1109a 0x1c1a760c2230e32 0x108430c4d6f9ade 0x6436486c09d8f)) (q (w 0x1dfe00c877e9d93 0x26c2131c2630549 0x359a765cab10c82 0x133c0144d67887a) (w 0xda766c6c30053 0x30c09483910156 0x2ae07b817302de 0x364e02780471b25))))) (q (q (q (q (w 0xf6c1a883a3113d 0x22cc43a4ecf87ba 0x21440cb889e9da3 0x390a769c2251206) (w 0x3922721c5390d42 0xb7c6154ed58b96 0x3b5e0428d0a9857 0x2702550c1891541)) (q (w 0x139a76cc6c9080e 0x18bc4714cd799ae 0x35166a2816e9db7 0x1d222e9c4090ba5) (w 0x2bd227ec4ff09fa 0x6a45924af58956 0x3b760c68d5a964b 0x1b8269bcd370a55))) (q (q (w 0x175476fc2cf0596 0x3b860a48c608bab 0x5c24bfc14512fd 0x7c41194ee3810a) (w 0x3b9e75d8cfe9dcb 0x14c2774ca3d0b51 0x35e43db4eeb89e2 0x3bbe0a389549ddb)) (q (w 0x392a778c58915b1 0x8346e14e4b833e 0x33b43834ef39752 0x3bd6122818a99db) (w 0x1cac6ad4ef78492 0x3bee20f853c9df3 0x3bf629c85051a0d 0x4cc4cd4eff8a7a)))) (q (q (q (w 0x3c0e0a2816a9e03 0x16942734f0581ee 0x104c7754f078d3a 0x16346fd4eeb8d92) (w 0x3c2e00f8d349e13 0xc8a786c01911a1 0x114431e4f0f89e6 0x2ff63168bfc9e23)) (q (w 0x14e25c6c5931719 0x5a2789cbed098a 0x644d0446388c6 0x14ec2638d069343) (w 0x9943bf4f158a72 0x253c26589349e2f 0x3c6e18e86da9e33 0x3c760e58dfb1c59))) (q (q (w 0x30126f4c6cd1bd1 0x161a78fc01909e6 0x3c862aa855906f6 0x185c4ea83d30691) (w 0xb3c0c7829e87a7 0x640ed8a569e47 0x267600c899c94af 0x14ec29e85091535)) (q (w 0x3c9e2f383489e4b 0x18aa794c63f1429 0x2962788c6271e22 0xdfc2c24acd959a) (w 0x80c10386050c02 0x16162ee8616840f 0xf4a795c42f0a75 0x107430c43d388be)))))) (q (q (q (q (q (w 0x82410985c49e5b 0x18642f58c1a9e5f 0x109c72045eb8c2e 0xbc2720c5eb1837) (w 0x395c7054f3183b6 0x382e0d38d55057a 0x3c72799c28b0d65 0xa3c7994f1d8492)) (q (w 0x3cd62a1862a9e67 0x1ae279bc5491459 0x2c7a79cc4eb062e 0x296258fc6550396) (w 0x2ee42ed4a59885a 0x2bce32a8af29773 0x5a60b484690c91 0x2eda234c39907d9))) (q (q (w 0x1e6c2d64a5994b2 0xaf25dbc54315f2 0xd2279dc2870516 0x194462745978b2e) (w 0x3cfe66f8b709e7b 0x2d247928a9b1df9 0x109454d85389dfb 0x10ac4a74f418a76)) (q (w 0x14144868f249e87 0x3d1e215891a9e8b 0x282a7a4c79510f1 0xd2c2b84f4b887a) (w 0x127c20288849e9b 0xce27a7c52f0a62 0xce618783150416 0x236646c81cf0a5d)))) (q (q (q (w 0x8747a8c2351075 0x87611c806d031a 0x290a529c09514a5 0xd4450d4f53811e) (w 0x85c1078ba89eab 0x12741fe89689eaf 0x25411b4969869a 0x14bc24f88049eb3)) (q (w 0x3a246564f4f9e9e 0x3a1c6564f5b906a 0x3d3c7ad85011162 0x1fe42018802995b) (w 0x128440847f99106 0x165412786189007 0x90c11948838842 0x29ac4084f4f83c6))) (q (q (w 0x91c0ce823494d7 0x319e63386ba848f 0x302a4afc19712bd 0xd444704f5b837e) (w 0x100c46d4f5d832e 0x3d8619788c69ebf 0x3d8e43580750fed 0x20f641e8bef1081)) (q (w 0x1e92420c3cd0861 0x27943414f658da6 0x65c7268d9c9ecf 0x26843998d669c9b) (w 0xcd44634f698c5a 0x3dae2c48682918f 0x1a5c34d83c30bad 0x62c6d68cf08baf))))) (q (q (q (q (w 0x3db61958c008d2f 0x49a098c0370261 0xc1b840dd81ba 0x1c5e38b82269edf) (w 0x2d7e2738b5f09c9 0x5aa74ac1971d29 0xca40c5416b8106 0x3dc60a38ab68653)) (q (w 0x3dce132843d0c55 0x50436e4f758a82 0x30dc4664f77827e 0xb7c0c54c378696) (w 0xb4e39682d29ef3 0xbda396cd2f10d9 0x1cce35e862b0e66 0x2cd27bdc4f3104d))) (q (q (w 0x8240c54f7d8bce 0x3a0a7c0c1c91eff 0x104c46d4f83832e 0x204c25788849f0b) (w 0x201425787ee9f0f 0x14bc2988f87080a 0x338e16b8ce28fdf 0x3b0c404817d0fe1)) (q (w 0x2bc657888269d87 0x62a7c3c62d0eb1 0x12bc4584f898656 0x148446c4f8b9042) (w 0x14bc2788e8691b3 0x13c47c54e878a66 0x128444947ef8fde 0x1fbc7434f8b9042)))) (q (q (q (w 0x3a1e25088188fdf 0x198a7c6c1490621 0x1f9c46287df0bf6 0x3a462ee8e908bf7) (w 0x23927c7c6551791 0x23961b28cb917ee 0x241c60780271ac9 0x61c32a8b4c9f23)) (q (w 0x2ccc22d8bc2969b 0xd942484f9386ca 0x3e5e0f985c69f2b 0x15dc4f6c8d113d9) (w 0x3e6e1b288ea9f33 0x2d651d80b50c91 0x2cc27cec58d1b85 0xd944a486170796))) (q (q (w 0x24cc2fd852a9f3f 0x87c3bb45fb91f2 0x2aca10fc4030a66 0x17ea559c0250902) (w 0x207c40e862f09e2 0x3e455d45fb9042 0x34cc57380089577 0x23bc6cf4fa182ca)) (q (w 0x15dc51448ef847a 0x2c3c6298cfe9453 0x332611e8cc898a7 0x19540d181c90ad9) (w 0x1fc420988329f47 0x20ce0a3896e8fe3 0x3e9640784a110b9 0x22be4038f85115d))))))) (q (q (q (q (q (q (w 0x6ae00481ab1af5 0x2d627c2c10d1725 0x2e644334dc19b82 0x2cc1c880389f4f) (w 0x51c0b740ad815a 0x3eae04681749f53 0x3b42542c3c91509 0x641794ed18436)) (q (w 0xbd600c82f485e7 0xbc217bc01905ed 0x643eb42f18032 0x240e00c89028faf) (w 0x37fa6cec51f1b39 0x14547874dff8a3a 0x2e5e16b8b969e1f 0x2bd22e9c6c90ba5))) (q (q (w 0x145477545198a32 0x3a463438e9095eb 0x2f72514c6cd1451 0xa2c5ea4bdd8d12) (w 0x23f60c488fc97ab 0x335a4dcc4571371 0x193475e4cd78032 0x2ae00280aa9d7b)) (q (w 0x2e3275ac6551d69 0xcfc4af4b8d868a 0x2bf600c8afc92bf 0x3b4a66ec38d19b9) (w 0x146c7674ed38032 0x85628b82149d9f 0x33b20c0c181040d 0x14543af42078032)))) (q (q (q (w 0x147e28f8f5c8a2b 0x23ea3afc01916e9 0x95475248fb8032 0x33b63448e8e96eb) (w 0x3742393c1850e4d 0x145c6564dd18a3a 0x32b63678d368a2f 0x283a489c6551225)) (q (w 0x1b3c28c4a0f8032 0x34de32a8e0a8a33 0x38fa705c33f1e45 0x647984e3f8a3a) (w 0x30ce1c68c329d1f 0xba2752c6531f25 0x146c65d42e98d8e 0x270636489c08a37))) (q (q (w 0x147a65dc24d1c81 0xcfc726451f867e 0x147628e8b5e9c83 0x38825afc65311c9) (w 0x8340c54e21868a 0x236c27987f09c9b 0x195462747f19582 0x3c8e2f486169dd7)) (q (w 0x1ae2574cae91049 0x3024481416982d2 0x3322798c9610266 0x8240fc4f5d8aee) (w 0x35d47428a749f27 0x20c609e88309d0b 0x195c54a8ead0011 0x4440b78173009a))))) (q (q (q (q (w 0x3eb62ba861a9d5b 0x3ebe303874f1b39 0x3ec632a8a950355 0x135a7d9ceef0011) (w 0x28727dac53d1586 0x13ec4124fb7821a 0xa1c5ea82ba9f73 0x141423185389f77)) (q (w 0x22740e787dc88c7 0x131c5f645059136 0x5ca7dfc5391f7b 0x101c6ce4fc180da) (w 0x3a8e10b8ea29f87 0x22417c13d105d 0x69c2cf4fc584e6 0x13c44574fc78caa))) (q (q (w 0x127c42f48af9582 0x129440c485d90ba 0x32dc4704fc99116 0x35e265bc8ab114a) (w 0x32dc4494fcb8caa 0x3f360478a7a996f 0x3f3e44e849f1125 0x35b47e8c22b07dd)) (q (w 0x3a8627d8ea09fa7 0x8c25abcb57161d 0x6344e14e2b9c56 0x9cc7584fd58696) (w 0x9ae280826a9faf 0x3b927ecc3031d59 0x100c6ce4ee580fe 0x3f764cc81709fb7)))) (q (q (q (w 0x1fda7efc07d0011 0x20ec43888751eba 0x21e413588269ebb 0x9ae7ae8eef10ea) (w 0x5f40b8807d0fed 0x24408814f04d6 0x148440a88ae84d7 0x3f8677788d8915f)) (q (w 0x2276dcedb10f1 0x205413588af1fc2 0x5f43fb48af8a42 0x3f742fd8fdf1fc3) (w 0x148440a826b115e 0x17ee0a68cd284d7 0x3b6c43a426b84d6 0x9ac6f188af90e2))) (q (q (w 0xc2a135c521102a 0x22c70e4edb865a 0x17ec7eec0091c3b 0x2162135c26b0bf7) (w 0x22bc1358fe38032 0x22ba135c521102a 0x1c6a7f2c8590032 0x20427f3c2730216)) (q (w 0x9ac7ec88af095e 0x3fc707898284d7 0x21b24c1c26b115f 0x6341604e0f9996) (w 0x270c31786290cca 0xb0643888790aee 0x303a7f2c9831fc9 0xb027f4c2c501a6)))))) (q (q (q (q (q (w 0x1f9c3e889ff0faa 0xd2c21a88d115f2 0x41424a848d0922 0x3f8c24f886d0cae) (w 0x21d44c18fe504d6 0x14547778f7a84d7 0x444083886d0012 0x1c8461c42c181d2)) (q (w 0x3f7c3fb472184e6 0x3d74160816e9307 0x5c466989829873 0x26644088c3902fa) (w 0x21b24c1c9991b96 0x260e4c1849f1fb2 0x1a24188832f0d2d 0x3d7627985149873))) (q (q (w 0x1a2418a8cf11b79 0x21642fd89829fcb 0xb043fb49838032 0x12bc43885771992) (w 0x2ada160c83b1022 0xb040048ab79332 0x21c42bb8cc90fee 0x3fae41d8811095e)) (q (w 0x26647f6c08702e9 0x3f9c436821f10d6 0x33243fb82c11fd6 0x12bc43885771076) (w 0xcc46a2421f9022 0x87c0bc88271332 0x1a5a10fc6891022 0x87a160cc3903d2)))) (q (q (q (w 0xc3a10fc26b115e 0x87c43a46979f8a 0x21b440a8d2e843f 0x3a44c185210222) (w 0x15dc47748af81fe 0x20ec43889910fee 0x30e6003817500fa 0x30e2040c0811931)) (q (w 0x2042457c8af1306 0x372c4aa8c399fc2 0x34be66980089993 0x31b443948af915e) (w 0xfd4435808107da 0x1f542bb8ec51ebe 0x4146b240818fce 0x12bc6ed886d1022))) (q (q (w 0x28a43fb8081093e 0x21c441d88d10f5e 0x31b602a804d000e 0x2b042798145104d) (w 0x376c246886c9fd7 0x3fac7f7c495093e 0x31b400480c901a2 0x3fc0bc881098db)) (q (w 0x1340a38173104e 0x3c3a636cc6d02f3 0x209c4368feb887a 0xb1c42c81451d5a) (w 0x3fbc47c89ed0ee2 0x31b400480c901a2 0x87c45788710aee 0x1cb210fc8751306))))) (q (q (q (q (w 0x22c0ba80e9120a 0x5d448280ff102a 0x87c4c185210116 0x21c404087f08e5b) (w 0x209c5a18f0e8103 0x2d6443647f190b2 0x1540a38081093e 0x2063968983009a)) (q (w 0x127c6ed8c3b10d9 0x1fdc04482468e5b 0x1cb47af8ab510d6 0x241398fe5033a) (w 0x3aea396c8d10eee 0x11d40c5886d0cae 0x2c540c6861d12fa 0x91c1f8834b1386))) (q (q (w 0xfd443587f70112 0x3b147af8ab5058e 0x23443bb8f9911c6 0x1f9c3ea88f90ec6) (w 0x12447ea8fe8848f 0x376c436810b1fde 0x241238495093e 0x91e43887e70faa)) (q (w 0x87c4c1826b0e5a 0x2044cb426b8102 0x87c4c1824704d6 0x25e400440818102) (w 0x171a123c21f19a6 0x350c435426b8d0e 0x280c093461d90e6 0x6740428ec30256)))) (q (q (q (w 0x30c6c082bb02e6 0xb1c00480cf0192 0x91c0bc849f1f32 0xaee4c1821f0102) (w 0x3446c080971d09 0x2dec32b800902e6 0xaec438472d90da 0x91c0bc85fb0e5a)) (q (w 0x20643a821f0102 0x28aa10fc08b1209 0x20443b4247892a 0x264473f883c8103) (w 0x268c3ad87f7011a 0x1ddc55b8175131e 0x13cc7ae852f01d2 0xc2a15dc871000e))) (q (q (w 0x145412c84f1123a 0x5d402b80e90a36 0x146e176808d0daa 0x2d8c20283a31c5d) (w 0x21c42a1851b10d6 0x3bbc3fb886d087a 0xe6427886ec8a37 0x171c2e48317123a)) (q (w 0x1a2c0f985c117ce 0x146c43945fb85da 0x127c15d88270bf6 0xaee2a4886d087a) (w 0x44404689571ae9 0xaec32b8007120a 0x146e02b8c8a8577 0x3eea2fdc07f1a15)))))))) (q (q (q (q (q (q (q (w 0x10f479a46ed93e2 0x20f65bd816e8eb7 0x238443942bb8576 0x25e46f148af90e2) (w 0xe644c883f2923b 0x76c5db886b0696 0x21644398bef199a 0x127c3b1800710e2)) (q (w 0x247441d88f910da 0x4446b249838576 0x260c4c7c657000e 0x1b0c51349838576) (w 0x15240038d6502ea 0x23e43b18ccb01d2 0x29d24d1c86d093e 0x263c4d1495792ae))) (q (q (w 0x260e15d891d1306 0x1d8c66580e91319 0x87c436849f11f2 0x87e4c182bb123a) (w 0x23c1f78d0f0b85 0xd2215dc1f10762 0x87c697491d960a 0x260e24f8f48843f)) (q (w 0x3a44516820b11f9 0xf2c52249a38d0e 0x280e59883e90686 0x9240ce85d90469) (w 0x28cc65f818b076a 0x67634385dd0b7e 0x17661a384171239 0x2ade43c8c4f10e5)))) (q (q (q (w 0x2c16516820b1d21 0x359258cc0d31631 0xa2468b4b43920e 0x30ee5b1886a97cf) (w 0x87a636ca1507d1 0x322e10f814f132e 0x127c7f7811110d9 0x195c0888b429a17)) (q (w 0x3d2424f8d0b10da 0x32da685cc8b1bc6 0x322c36a8fe30f2a 0x13411b818d00aa) (w 0x245c10f80531a16 0x255a65bcc8b0d1a 0x245c4364d0b8222 0x322c3468cb7093e))) (q (q (w 0x3f8c0a288d8922f 0x322c48b88d98012 0x3447f74cb7843e 0x32dc5cac009172a) (w 0x265a48bc21f122e 0x152448b868b1442 0x260c4364cb7843e 0x263a4c1ccb71fc6)) (q (w 0x342a4c7c983196e 0x1c4c1898f0576 0x152448b80811446 0x32dc46c82bb843e) (w 0x87c15d8b95043e 0x344445f8d608577 0x14bc47d818d0eee 0x37e42fd82370a86))))) (q (q (q (q (w 0x646f1886110c6 0x14c02680550a42 0x20410f815115e2 0x17ee10f89411916) (w 0x21b40888b370011 0x17ee10f85fb093e 0x21b4578801915d1 0x11b4396871a917f)) (q (w 0x22fc06480cf000e 0x3447f78133028a 0x322c10f85fb0192 0x127c275893a8bf7) (w 0xe6432b886d033a 0x28842df8d47189e 0x17ec34385dd1346 0xaec2a4821f0266))) (q (q (w 0x1b520cecc8b0102 0x216210fc055009a 0xaee43988711b0e 0x6746698cc90011) (w 0x1cb60bc80088bf7 0x1cb40a2843d0fe1 0x1c6a396c19d1332 0x21b45bd8009019e)) (q (w 0x26646f181790e5a 0x1ec2396c5fb033a 0x21cc3f8c86b0a86 0x209c0bd87f6917f) (w 0x5140b9808511b3 0x17ec0bc80090192 0x21dc0bcc72d033a 0x17ee24a848c833b)))) (q (q (q (w 0x2560d280951419 0x59a396c00513ed 0x9cc5ee40e381c6 0x29f47098a7091f7) (w 0x24ee25c8c88922f 0x24724a0c21f02e1 0x107425d84b30972 0x263e15b83149307)) (q (w 0x3cea4fbc08d1931 0x1340044a2397aa 0x29f67238d5494e3 0x12ec54983cf1779) (w 0x2bc658f8b4c95d3 0x2a4a59bc2c71b9d 0x177c5494b4d875a 0x12e45a68949148a))) (q (q (w 0x194c6274b4d94c2 0x2f561ae894e972b 0x2e4a644cdd50dcd 0x4045464b93821e) (w 0x326625288129917 0xeda65bca5b0011 0xd9c6014cc98006 0x343e2c48c229807)) (q (w 0x15b468bc1bf1cd1 0x2f226a1cebd0b12 0x11142454d478c9a 0x361e0f68d149ac3) (w 0x5c26e7c3b707e5 0x24c0ba4a27944e 0x3926f1c10f1bab 0x384e094812f051a)))))) (q (q (q (q (q (w 0x211a468c25511a1 0xf241d94e4794d6 0x8400e84908767 0x444482849106e2) (w 0x3a1603a8ec09cd3 0x1c5e12a81970e2d 0xf2479783cd0fd9 0x1fb62ca8e36879b)) (q (w 0x9d275dcaf50fed 0xb7435f42758196 0x3cd636488748d7f 0x21d279dc42b0a79) (w 0xa8442349af935e 0x12427aec2551c8e 0x39a408881511ede 0x3dbe2ee8bd09cd3))) (q (q (w 0x21d2647c343191d 0x30e44374fbb8da2 0x3f5625c894e9873 0x3a124d5c9ab10f1) (w 0x21d43fb83a3080e 0x3a1612a8ed110e6 0x1fce3ff81970fe5 0x248a7cec1851f39)) (q (w 0x12f429e4fe38292 0x3cd679a88789fcb 0x3fbe22c845f1611 0x214e450819710a5) (w 0x2042373c4650dcd 0x1d43884ff19766 0x21d43fb8ed1080e 0x26ee12a89ba8e23)))) (q (q (q (w 0x138a7f9c5950c21 0x36ae12a83a31b56 0x3fd65848fef0891 0x1cbe750872f0fad) (w 0x22333c2550ccd 0x195c1628e090216 0x11d612a84749c13 0x14ba299c2550a65)) (q (w 0x954273452f84aa 0x139612a84e489cf 0x14c2271c25509c5 0x954296453184aa) (w 0x14ae12a852a8a5b 0x11ea23cc25508f1 0x95423b447b84aa 0x13a612a84e888ef))) (q (q (w 0xf721edc25507b5 0x9541ec43dd84aa 0xf7e12a83de87b3 0x2ad2560c2551581) (w 0x95455f4ab584aa 0xa8612a82a0957f 0x24fa57fc25515fd 0x95446b493f84aa)) (q (w 0x1c1e12a870691af 0x2be23f3c2550fcd 0x95447c4af984aa 0x1b0612a86c091f3) (w 0xd6a575c25515d5 0x9545e9435b84aa 0x2bf612a8afc97a7 0x2d723afc2550ebd))))) (q (q (q (q (w 0x9541de4b5d84aa 0x2ce612a8b38877b 0x1e7a786c2551e19 0x9541ac479f84aa) (w 0x236e12a88da86b3 0xc8a64bc255192d 0x954470432384aa 0x30d612a8c3491c3)) (q (w 0x238a602c2551809 0x95476048e384aa 0x1f7e12a87de9d83 0x1dfa3eec2550fb9) (w 0x95466b477f84aa 0x3b6612a8ed899af 0x2e22762c2551d89 0x9547644b8984aa))) (q (q (w 0x3c1e12a8f069d93 0x270252bc25514ad 0x95465649c184aa 0x3c7e12a8f1e995b) (w 0x35ba5dbc255176d 0x9544af4d6f84aa 0x390612a8e4092bf 0x3c5a103c255040d)) (q (w 0x9547cc4f1784aa 0x23be12a88ee9f33 0x1fba282c2550a09 0x9544f647ef84aa) (w 0x1b8e12a86e293db 0x22ba0bcc25502f1 0x95430e48af84aa 0x20612a80808c3b)))) (q (q (q (w 0x6727afc2551ebd 0x4cc274419d84aa 0x3fde3b888f884ab 0xfec0388073087d) (w 0xd441d187c707be 0x1ce59a8b0a80e3 0x11da1fdc76308f1 0x267a577c6bd15de)) (q (w 0xc84747499f8642 0x21e4439882710b2 0x2c2c0018d8e9ff3 0x4f466b4d8f9ca6) (w 0x2bbe0788aee99af 0x6c27fdc60f0a79 0x23527fec233003e 0xc8a7ffc4230c12))) (q (q (w 0x3c2c1195001927a 0x3b3c4464f0b8462 0x743964ecf8746 0x29ce3448a728e5b) (w 0x2c9c7b5828f1b6d 0x12a42568748a007 0x12b614782e28953 0x40162b8834b07b9)) (q (w 0x3b061d181db1d81 0x16243458d1715a9 0x3df62118f7c9a2f 0x32ac22c8a8b174d) (w 0x19fa5d3c111091a 0x3ac2655c2d71c22 0x42c4e74eb184de 0x14c41e28604939f))))))) (q (q (q (q (q (q (w 0x401e20487770f5e 0x1a0c33f859318e5 0xfdc277853098e7 0x402e6b8859aa013) (w 0x3bc2806c1c51a7d 0x34f2708c2d71c22 0x18fc593500f8bd2 0x2cd41098ad6a023)) (q (w 0x144838a74a027 0x405e2f08ba8a02b 0x127c47c89330a55 0x22c68950198d9e) (w 0x14e44e38128a037 0x53c34588ce938f 0x40761e785c4919f 0x2bf26eec0071bb9))) (q (q (w 0x194c1b8501f83b6 0x408e5d990218916 0x7041a4846115b1 0x1644326856d183e) (w 0x2cd420b8ca28b23 0x30241ef4ad98bba 0x4cc1d187610eaa 0x11ec3ae876b0c3a)) (q (w 0x40962d083d706a2 0x1d443b58c510c39 0xf5c5c1806d07be 0xd442d083a301d2) (w 0x200c4375025a04a 0x40a60368b82a04f 0x56c503809d07b1 0x11ec07681191596)))) (q (q (q (w 0x1db437c87550e52 0x126c27287730ede 0x28e4034409d8946 0x1a2c0f786c50b8e) (w 0x4bc00d89988233 0xaac07f817302de 0x129467e887682b7 0x264c0ad88110d16)) (q (w 0x12320adc4950232 0x4441818fd70dca 0x56c43643038cae 0x125408c89930606) (w 0x4661d188730732 0x2446782b71791 0x1c920adc107021a 0x287461d42b78fb2))) (q (q (w 0x21b432a8ddb1352 0x56c2798bc90cae 0x52441389990266 0x10f404e89a88607) (w 0x21c47e18874813b 0x1b9620387f68947 0x62a37cc3a307b5 0x2164700814b1db6)) (q (w 0x2eac274414b8032 0x257455647d98c56 0x10f481288729353 0x40946948872940f) (w 0x21ac00c8859087a 0x3b6e31788789c03 0x26a674e862f1351 0x1a22c0c68b0b01))))) (q (q (q (q (w 0x409600c8859020e 0x40ae00c806910b1 0x2164815815b140d 0x13ec4134a078032) (w 0x1dac0a584e3205b 0x3ad43db875d0566 0x21c466583a310f2 0x152c5038689087a)) (q (w 0x1b140468991009e 0x2664074846d02e2 0x21cc812810d0012 0x6442c902b02b6) (w 0x263e361898ea05f 0x21bc0a58e430cfd 0x128415682b310ee 0x3ad43db8495094a))) (q (q (w 0x263c438902f0d8a 0x2644027854b140e 0x56c2368171011a 0x2400c88591332) (w 0x3fc4089025021a 0x101c1ed414ba056 0xafa0adc7f71ec6 0x5ba159c65105b6)) (q (w 0x31442744a078296 0x52c1ed87510ed6 0x3bc3a04e43887a 0x332c27b813b026e) (w 0x1dac39484e309d2 0x4de21e87510ea6 0x4ee1fa84051531 0xad46ce4a999c86)))) (q (q (q (w 0x14e44388495056b 0x209c27d88791dd6 0x5bc099814909ca 0x52c00c885900d2) (w 0x4ec1d18873087a 0x5ba721c76b1532 0x6442c80690606 0x21cc0a58e4310de)) (q (w 0x40aa181ca990746 0x1d441ee8c3b1f1e 0xe8c439813b0606 0x11b400c88591532) (w 0x3e144cc413b87ae 0xc0e00c885902de 0xc0a54cc1a71bcd 0x6442c80690296))) (q (q (w 0x3ad60a581729c87 0x21c42a48e6d1c01 0xf5c0a5801910b2 0x39be0d48e6e9cdb) (w 0x3ad270bce1702e9 0x390c3fb813b00da 0x281c50e89988277 0x21ac0a5801910b2)) (q (w 0x2874435413b8276 0x39b40458e009c87 0x380643588710a92 0x404a736c6891a75) (w 0x39c06a4eb5883a 0xd2c6f340e7888e 0x18ac0bb8541013a 0xb1415582591022)))))) (q (q (q (q (q (w 0x52c32a8ddf0356 0x276c005814f029a 0x4cc21e84e50eda 0x4ec275899900d2) (w 0x21645038149104e 0xf7a04ec7f70032 0x2fbc41d8f630232 0x2744388e0116c6)) (q (w 0x1d54236801910b2 0x13943b687290ede 0x13ac5038133087a 0x1a418183d70276) (w 0x390c00c88590296 0x21640a58a071332 0x3f64034409d8032 0x4ee1d188728233))) (q (q (w 0x216404e811910d9 0x10f44dd409d8032 0xb241668bb88233 0x6ae45f88708297) (w 0x13a2181c5971895 0x150c5b44597887a 0x162468d8b26917f 0x281e2a58c229377)) (q (w 0x138a625cf650bb5 0x1dac21e84230fd2 0x2cac4358bef0eba 0x21c424a84cb098a) (w 0x2a6c79a8d1b0b12 0x2ac44d584bb10da 0xc8c79288269bbf 0xe6435d88590fd2)))) (q (q (q (w 0x2fbc3ae876b1bbe 0x21c42a48b2b10d6 0x346c2ef8589087a 0x21b426284cb092a) (w 0x26ac54d84230976 0x35ea35dcab11e6a 0xebc049867918ea 0x34942d183f1193a)) (q (w 0x30ea2d1c6510846 0x211c32885a31a1e 0x11d4665834b01e2 0x133c4088a9b092a) (w 0x21b421e86bb0a96 0x2ac44d58f350976 0x2fb45a88b0a8b47 0x138c1cc83a310d6))) (q (q (w 0x1fa42d1875d0ed6 0x2a6c21184c50996 0x21b421e86bb10e6 0x2ac44d58f350976) (w 0x16243268c228b47 0x1fa61158c468d77 0x2ac479a85a3123d 0x343e1e483b49657)) (q (w 0x3e5a62ec65118b9 0x14f45584ddf8d16 0x2e7423d4e018b46 0x1d4c3b5872909ca) (w 0xd446ce843d0ea2 0x26ac2758c2510e2 0x2cac435886d0b46 0x14e45cecf3507ea))))) (q (q (q (q (w 0x390e55885a300da 0x38027b2c2251075 0x2d3c23d4e439c86 0x1d4c3b5872909ca) (w 0x37b40ba4b4f8ea2 0xb5c7cbc1b113c6 0x20ec73c82350316 0x183c5a78d9d1ec6)) (q (w 0x1a2c2688ab90cfe 0x390c21783f50d86 0x24342328d0509d6 0x168c612887106a2) (w 0x10a421e8b2b10d6 0x26ac79a886d1c02 0x7047cb4b4f9562 0x20ec119823503de))) (q (q (w 0x2e7434286511ec6 0x23547ff8afb0c1a 0x34142328549169e 0x2cac2d189ab184a) (w 0x24342148423085e 0x390c5588f351c02 0x2d3e55885a30a72 0x154c3c887571bfd)) (q (w 0x162443883510a86 0x21ac43689ab0aea 0x3cd470083f51656 0x14e25cecb4f10e6) (w 0x1d443b584e309d6 0x2ac421e83a31bfe 0x2cac435886d0b46 0x2d3c4398e0107ea)))) (q (q (q (w 0x21c43268b229c87 0x152c5ce8e4306a2 0x3cd47008429169e 0x21ac4368ab11356) (w 0x6440f04b2b9656 0x80405e827f06aa 0x154c2aa8ad30086 0x1ec42d386250c56)) (q (w 0x1e6c4ff87d509d2 0x150c3a887530ed6 0x30947f740bd8746 0x309c20e890d17e6) (w 0x168c5588b2b0c9e 0x2ac429e8f351356 0x143c7d041e18b46 0x2b9c1d780588403))) (q (q (w 0x1661eb80091322 0x2164391814b0f7d 0x16454a8a5b108e 0x1a3c43888731022) (w 0x28b40ff83b90bee 0x2ffc02cc54903c2 0x20ec80782110402 0xdc0c582450412)) (q (w 0x18b476588e70692 0x19fc50a85930b2a 0x196c4d686831ed6 0x24ec4a7414b83c2) (w 0x7844d8820194c2 0x19ec765818a84ff 0x78473a85930bd2 0x355c04b8a0c8b47))))))))) (q (q (q (q (q (q (q (q (w 0xb5c34381b10ea7 0x27940c58e331e66 0xd242f38c9f11ce 0x78410081c50b46) (w 0x1efe13f814b142a 0x10d4413876b1e1d 0x23047698bb30e26 0xfbc0368ba705c6)) (q (w 0x20ec51683c910b2 0x91410486b91d02 0x1efc0c48e55201e 0x327c16382390a92) (w 0xd242f386110cea 0x78410081c50b46 0x52e13f814b142a 0x3c9a100c20f0315))) (q (q (w 0x52c30c86170b26 0x52e0f0827f142a 0x2f0a3dfcfbb10dd 0x1efc241853717aa) (w 0x1efa0a5c1e10296 0x2762460c1e1128e 0x62c244900f07c2 0x1a1c79984590d66)) (q (w 0x19fc55c85dd190e 0x230413f81e10c7e 0x78435386c487c3 0x48406080e08d4f) (w 0x211a070c48d08d6 0x48643888730e46 0x8cc41d84851f22 0x20ea391c85907ca)))) (q (q (q (w 0x40c393893b8242 0x21640c582c705c6 0x111439184910222 0x83c10586a701c2) (w 0x17a472a900f065e 0x17dc1a2828b0316 0x19fc1638ab90cb6 0x9fc80883e10c7e)) (q (w 0x3860f0814b1182 0x240d88e571275 0x62c473885905ae 0x17a430586090d12) (w 0x111422c86b90d6a 0x2ae433d865b0bee 0xf8431f867f058e 0x784460827f2022))) (q (q (w 0x150c50f8a0e8207 0x1a9e4388873108e 0x784353897710b1 0x19fc163867b0aea) (w 0x12241a5811101d2 0xf840708103091a 0x230413f863f2022 0x942070c1e10296)) (q (w 0x19e4756414ba01e 0x1efc25a8a150c22 0x12040ba427f8976 0x23a469280971aa2) (w 0xbdc310805887c3 0x179c30b821103b6 0x139455b81e10f7e 0x1c4c09987310ed6))))) (q (q (q (q (w 0x1b42408ed302de 0xf241f78b0307d2 0x94480786b909d6 0x9fc1f0883b188e) (w 0x8e433986790b2a 0x179c64f86170c22 0x7843478c1d142a 0x1efc26184b50cb6)) (q (w 0x16617680e10976 0x7847198c011d01 0xf347e9825084ff 0x1646438687075a) (w 0x19cc2ca827f10b2 0x179c64f86170c22 0x12d43df8c1d142a 0x16607081e10976))) (q (q (w 0x1ae21f0c22d1259 0x9440c4900f1476 0x185c308858d07c2 0xd947cd8b4d0bce) (w 0x12e448e894f0692 0x26c44d7841d0966 0x1660f080e100b2 0xc0c7b787e90b81)) (q (w 0xd741f88a030bba 0x29842818507129e 0x26c44d7841d1306 0x1b0c56486530c9e) (w 0x26c202cc1e100b2 0x7e2070c9af123e 0x82428d83b71fa2 0x140c28389590607)))) (q (q (q (w 0x62a1f0c3d703c2 0x1a1436181c51e66 0x183450a863f0cf6 0x1ca1f4c2090c1e) (w 0xc0c1a185e70792 0x7841f087bf07d2 0x1b143358c0c80e7 0x179c0fd86110d12)) (q (w 0x14dc181851b0f7e 0x7821f0c20903c2 0x18fc4ac448187d2 0x8ac73181c50d0a) (w 0x12043df825304ae 0x784104807307c2 0x94e070805907ae 0x62a1f0c9590f7d))) (q (q (w 0x19fc1458ab90416 0x39f459e86b90d86 0x10541f0863f0a06 0xf5c0f087bf0832) (w 0x14b416e88028903 0x24e41328777108e 0x5ec21e83230e66 0x21c44138543027a)) (q (w 0x3aac43787f710e6 0x243c13f86c310b2 0x18fc0e881850bd2 0x399a353c4eb03c2) (w 0x7dc0fd8003011e 0x1c8e2ca827e8e27 0xc73347278c26 0x24023f4c1f91696)))))) (q (q (q (q (q (w 0xedc47686d5045e 0x1a9c38987e91396 0x105c20d83f5176a 0x2854808805910da) (w 0x12040f08253083a 0x82c35c46a781c2 0x23b42de48038bd2 0x1fa44e583b70b7b)) (q (w 0x404435388030e26 0x120420b8a150c7e 0x94c070805903c2 0x164c1db8b0a8903) (w 0x185c30c851b0bce 0x2a2c3f446a795ae 0x38433d86c3121e 0x2e2a474c05903c2))) (q (q (w 0x1564597847b0026 0x1f0c1d488df0ec6 0x150c312879f0f82 0xea644788a71142) (w 0x1ef43e085f91dd1 0x21cc43885430c4a 0x23a43168de10752 0x364400483750172)) (q (w 0xedc1a58b031616 0x74432d851b1662 0x1efc29b850709d6 0x38412984810d4e) (w 0x19fa1d4c1e100b2 0xd7c59845f9973e 0x14dc28383a906bf 0x94c24086a70f7e)))) (q (q (q (w 0x94e070805903c2 0x180a1d4cab90bf1 0x24dc3d782a3166e 0x65c11087151196) (w 0x120635e883b1166 0x165413f8cd710b1 0x2dfc4088c2b0d0a 0x10f4271876d0e52)) (q (w 0x28dc42385bf0732 0xea4413886f0ca2 0x13ac5da894f062e 0x7444878c870d66) (w 0xea60f085dd0d0e 0x28541a48b351651 0x21b41d4863f0bf3 0xea60f085dd1cea))) (q (q (w 0x3822fcce750bf1 0x94c46080590752 0x3ccc100851084a7 0x19ec34286c3038a) (w 0x8060f0874b0c1e 0x209c132813d0e65 0x3c2c41d81db108e 0x21c4328843d0a86)) (q (w 0x1b140f08bb510e6 0x184c02c886d0d62 0x78431f872710b2 0x180e118883a8753) (w 0xbd42aa81db031a 0x1dcc3b786eb11be 0x10f42a1813d1e1e 0x3954353c86f104e))))) (q (q (q (q (w 0x1b0c33f828b0316 0x15d42ca88590752 0x21b412986130e4e 0x804808887100b2) (w 0x78420b83490c7e 0x107443980e10836 0x13cc10a43a9862e 0x209c42388111d86)) (q (w 0x216410ac33110de 0x362c170883b0242 0x1944163828b0316 0x17a43048afb0d0a) (w 0x17dc129865b0752 0x18fc02c886d07ea 0x106c20b83492022 0xea620e81e101c2))) (q (q (w 0x19440908ea710b1 0x1c56163865b0d86 0x1a1436186090a21 0x3ff411847338cfe) (w 0x1c546fe883a8ee7 0x14b23cfc5f70ca2 0x204449c84a10eee 0xb7421e817b0646)) (q (w 0x4843fb886f104e 0x13ac5da89711076 0x2bec39386b910b2 0xea439982c70f3e) (w 0x17dc129865b0402 0x18fc02c886d07ea 0x106c20b83492022 0x8060f080e1083a)))) (q (q (q (w 0x8021d4c13d1339 0x105c1a490111e6e 0x94c07081e10836 0x14b62ca8ca48403) (w 0x18642f3859316e5 0x1e7e2c2861715ae 0x1f060f0900f173d 0x1acc35c86871b1d)) (q (w 0x164c2c4860b0cea 0x25c11b46758f3e 0x3b2c616867b1a62 0x179c128818b1662) (w 0x19d448886110bd2 0x1643cf82530f82 0x384100852d03c2 0x194404b8d14911f))) (q (q (w 0x2cc4593867b06c2 0x17a42ee86a904a2 0x141c4a78e750b26 0x94c296888f14c2) (w 0x16407082010f3e 0x65c423436183c2 0xaec3d189610442 0x21c4124883b03b6)) (q (w 0x2d9442c818b10e6 0x1b0c32686410d56 0x182c3418685064a 0x1af42e485e90bba) (w 0x62a110c1e10472 0x78435b8a3f201e 0x150c52a8f72911f 0x20ec62981db108e))))))) (q (q (q (q (q (q (w 0x2164320818b048a 0x223c36186890cfe 0xf24436887310e2 0xe645b78a2d076e) (w 0x184458585490b2a 0xd841108e75166a 0x1640f082010f3e 0xc8a070c25301c2)) (q (w 0xc42100cd671756 0x3844604221865e 0x2164716893a81c3 0x132c3df4253858e) (w 0x14b43e04361935e 0x337c1b048a19362 0x20ea453c0e103c2 0x33640f048c1846e))) (q (q (w 0x232e4d8841d114e 0x13145858f7d0691 0x8b46fa48e9883a 0xd242308ef113ca) (w 0x2b6459a90130bce 0xfbc3cf85890c9a 0x38445388cb1616 0x2452476c1e100b2)) (q (w 0x216475e8d5b0436 0x17dc0f08c3105ae 0x2406163854d0cb6 0x62c2f48f570d71) (w 0x6343b2872b1202 0x152c2c8856d199a 0x19347788a910696 0x16443684950b12)))) (q (q (q (w 0x78420b8ca3116e 0x16460708a1508c2 0x216430985750d4d 0x395413f8317041e) (w 0x6142f488030d72 0x16443688a703c2 0x21c443980e108c2 0x50400a8cf49203)) (q (w 0x332c6668c77027e 0x1bac39489db05ea 0xaec0ed87a30f3a 0x10f40f0868f10b2) (w 0x21c4439854310da 0x38424a81e1042a 0xc5c02c886d07ea 0x542de883a802b))) (q (q (w 0x1ad455785c90c1a 0x22dc32d86c30ca2 0x113420b84c91946 0x23b42c88a1508c2) (w 0x38445388cb11d2 0x1a9a00ac1e100b2 0xc5c19988590e26 0x183c0c586b904fe)) (q (w 0x19f42ba85950c12 0x21c4439886d03c2 0x7144db8612842b 0x16f60f0828b0316) (w 0x62c00f82d70361 0x78478e8e8b0466 0x48416d8cd08d4f 0x216438986a71076))))) (q (q (q (q (w 0x1ae435a860d0d12 0x85416386790b7a 0x196c2fb8901002a 0x118420b8ca3116e) (w 0x23a44768591142a 0x78402c80e1114e 0xf5c1f040159196 0x26bc3df84c519b6)) (q (w 0x5607081e1002a 0x5464a8d8d0f7d 0x1ae210ac8a701c2 0x184433985950296) (w 0x78420b85e70f3e 0x25020a5c0e100b2 0x52c1db800300a2 0x5464a8059042a))) (q (q (w 0x168410d88a701c2 0x176420e8b708297 0x52c10ac9b1135e 0x229c02c81e10b42) (w 0x13143df414b802a 0xeb46518349135e 0x5445380e103c2 0x349c0128f008b7b)) (q (w 0x1254692834b1b2a 0x1efc67985d9887a 0x5402c886d0732 0x21cc0a5883b01c2) (w 0xe642ec46a78b7a 0x38400a805910da 0x16f4439814b1076 0x406c5bb8d148bb3)))) (q (q (q (w 0xc02b8a43107e 0x176420b83e3076e 0x20ec00a81e10d4e 0x8542de88730296) (w 0x229c02c81e10b7a 0x10741f04059802a 0x8560288ca68297 0x2b6459a85e7076e)) (q (w 0x7844d887bf0b22 0x16602c801501c2 0x13144d7841d1585 0x20c21f0c05901c2) (w 0x14ec02c45919d1e 0x1641eb814a8b7b 0x32542de405987c2 0x384453801500b2))) (q (q (w 0x307479f8c64802b 0x228477885dd0bce 0x17a40c58ecb0d6a 0x1efc44181e1111e) (w 0x16629d89b1002a 0x19fc305864f0f3d 0x1ad445080590d0a 0x223c2f4818b1d96)) (q (w 0x14ec4d887bf1106 0x1efa02cc1e1002a 0x38600a8421083e 0x1cc33d87150d09) (w 0x17dc2ee86af0c16 0x3b2c593824b1076 0x3843cf824d0316 0x1efc00a888303c2)))))) (q (q (q (q (q (w 0x7d451640739362 0x2dbc1e48549076e 0x1cc73a8e331616 0x92c0c58ecb164e) (w 0x1640f0879f049a 0x543df888301c2 0x1ce4d88b6b1362 0x7842f38cdd0691)) (q (w 0x38402c807308be 0x19c4362414b8f7e 0x1efc039814b0c22 0x3cea039c0e11362) (w 0x1cc00a894f19ba 0x52e0f080e100b2 0x52c1a483611e75 0x16403985030a0e))) (q (q (w 0x166070801503c2 0x26bc0708cdb03c1 0xb1c09040738f7e 0x196c59a867f05ae) (w 0x3bec4d888590316 0x724126824b1076 0x1a8c35086170c22 0x1a1c34486c3002a)) (q (w 0x17dc070805903c2 0x228435c414b80e6 0x9340c58ecb0cfe 0x16436181e10c2e) (w 0x52c29b89b11106 0xf86039801501c2 0x19d4146810308d5 0x62c1a4867b0cfe)))) (q (q (q (w 0x17a42f386a50d3e 0x26c444185a307c2 0x1b0c00a814b0a6e 0x1cc070805903c2) (w 0x302c51e82ba8207 0x182c3b0883b185a 0x21b43cf8ccd0496 0x62c5988c1d0696)) (q (w 0x1b0c2e485e90bce 0x1a1c2a580e10d12 0x78402c8103092a 0x1cc00a89b11106) (w 0x36546648c648297 0x23aa1f0cb31183a 0x3b4c2a9806d0696 0x1e8c3ce89610faa))) (q (q (w 0xf5405483ee8b47 0xd1c2d185ad0732 0x76c1438b0f07c2 0x62c41d86b90a86) (w 0x15d4339867910e2 0x2cd411c824d0496 0x220c0a586170c22 0x544d8885910e6)) (q (w 0x78434386890d86 0x40c03980e100b2 0x16603980151e56 0x337c02c8c951979) (w 0x5407080730206 0x166435801583c2 0x2fbc2e48bad0ec1 0x1ce2a18351168e))))) (q (q (q (q (w 0x14943a184010ff9 0xbbc71f84e9089e 0x1cfc0c5827b1e22 0x20ec3d3824b048a) (w 0x1ec40eb81db0bb6 0x1dc43cd89ff1bfe 0x154c3c8878b0eae 0x26c432d81e10d1e)) (q (w 0x1641d187bf0bee 0x9a43ec40a98a86 0x75c62540e18886 0x3ce471f410383be) (w 0x1bac3b8814b85ea 0x40c3d887a30f42 0x10061d1868f01c2 0x1ed44ed84550c49))) (q (q (w 0x25cc3d884390f3a 0x50409f86d30206 0x2a41a783550802 0x1efc2fb81e10d1e) (w 0x2942081c54300b2 0x276c26e8c7708aa 0x52a200c5a70f3a 0x3820a5c14103be)) (q (w 0x100427140e1827e 0x1f343a4843909d2 0xd3c0a580e10dbe 0x1dc42aa8553002e) (w 0x1e743d086eb0faa 0x165408185a70f46 0x185c30885750ce6 0x21b460e83b90bce)))) (q (q (q (w 0x784347854300e6 0x26c432d87bf092a 0x21c443980590746 0x33e41e4874c802f) (w 0x5c3438ca30bba 0x5e3df89b103c2 0x24447f9867304fd 0x1efc4d881e10bba)) (q (w 0x1844339872281c3 0x2d1a081c7bf1362 0x52e4368059092a 0x40c2e485e7183a) (w 0x5c42c80e110e6 0x1efc4d881e110e2 0x179c60e8a06802f 0x19342c48b351222))) (q (q (w 0x26c400a81e1002e 0x547b140178f7e 0x1a1c760887281c3 0x40e02c81e10d7a) (w 0x22dc306868919cd 0x5c4d887bf03c2 0x21640818ce684ff 0x183411c83f504fe)) (q (w 0x22dc0f089b10f7e 0xad4438427f802e 0x1643df89b11752 0x1aec438444f87ea) (w 0x169c2a0814b0a4b 0xe8c1ed87510f36 0x21cc1fa8059002a 0x17240f084271946)))))))) (q (q (q (q (q (q (q (w 0x306c25a886d089e 0x1efc24a827f1362 0x19cc484414b802e 0x33ac2d6444f8d72) (w 0x150c1d181db07b6 0x78442c8b0510e6 0x168e10d80590f7e 0x2ee412e8ead108d)) (q (w 0x16b42d3862703aa 0xf6c3a8879b13fe 0x37ec43985430746 0x18b43398677036a) (w 0x1a2419786b10316 0x21b422785a30656 0x2ea44388549056a 0x52c21883b9079e))) (q (q (w 0x540f0868f04fe 0x1efc2fb89b1092a 0xe3445b83f500b2 0x2d1c292414b802e) (w 0x21b402c84950b92 0x109c6518873096a 0x1efc00b8c1b002a 0x21c20dac1e11362)) (q (w 0x6d41a88aaf13c2 0x125421e8e2f0696 0x26c425a886d07ea 0x328c4398c1b0746) (w 0x1efc0f08017084e 0x109c651854b00b2 0x7840a580e1036b 0x7820a5c0170f7e)))) (q (q (q (w 0x6d63df8017036a 0x9fe51b8c4f0a95 0x2ea47258e3d1de9 0x26c40f0864d0b12) (w 0x38f40c542b58f7e 0x78430782450492 0x1552292c7bf1362 0x1b40c683db0f1a)) (q (w 0x200c52085a38462 0x168e2d182328b7b 0x7ec3d88c5b1cad 0xe8c2de85a303a2) (w 0x321c39388730a86 0x113c30985750ce6 0x9fc15a88710a4a 0x20ec0da8431079e))) (q (q (w 0xfd445b838d0296 0x26c43df8059002e 0xf6a00bc01503c2 0x1f543ab85551d26) (w 0x150c3d8879d0f42 0x7442d1414b8746 0x52e1d185430296 0xfd40f0868710e6)) (q (w 0x2abc5f641b580b2 0x9fe00b853503c2 0x2044723826515dd 0xd2c2b98d1f108e) (w 0x2b6c436843d1c5e 0x162442c83a31526 0x6d42a5887310e2 0x9fc36186890d0e))))) (q (q (q (q (w 0x784309857500b2 0x5c21183f5092a 0x38bc1a88870836b 0x152c21e83a31846) (w 0x2a4c43986c310da 0x21ac0c58a33147e 0xfd424a801503c2 0x92400b84230a6a)) (q (w 0x6d60da860f048a 0x9fe00b84231535 0x391c41382650751 0xcac1998859108e) (w 0x15bc0c6819f0316 0x78421e8e2f0696 0x1ad443683171226 0x7842a58c230d86))) (q (q (w 0x14d41fa8495002a 0x2a4c30485e9002e 0x2fb41d1846115b6 0x21cc02c827f0a6a) (w 0x108c0da81e10bba 0x2d1c436427f802e 0x21cc549827f10e2 0x6d42e485dd00b2)) (q (w 0x5c211849503c2 0xf6c4b18e9c836b 0x211c7b1881101e2 0x21c4611865510ee) (w 0x542e48609168e 0x21b40da883b085e 0x21cc02c83a307ea 0x5c21181e11946)))) (q (q (q (w 0x1c64113427f892a 0x6340ed8f6307b6 0x1b0c344857310b2 0x9fc1a88bbd10e2) (w 0x21b421e8e2f0696 0x328c439854b0746 0x12cc26284c700b2 0xfd424a801503c2)) (q (w 0x20ec21784230a6a 0x6d600b86bd036a 0x6d60da890d002d 0x9fe40880f1108d) (w 0xea60da8ac3002d 0xd2454983931845 0x113e283853a8847 0xea400b80150846))) (q (q (w 0x168e0f081b50d86 0x12e4438807310d9 0x21cc2a585a3123a 0x6d424a81e10d0e) (w 0x5443580170752 0x2ef427584e280e7 0x10f43ae85c90ed6 0x21b41d18bef168e)) (q (w 0x12540f08a9310e2 0x21cc00a886b002e 0x16f62838cbe8b47 0x1d9439582a3108d) (w 0x634723827f1996 0x21b4211856f0caa 0x2b6c2a58393070e 0x328c2d183491526)))))) (q (q (q (q (q (w 0x78435e80730b7a 0x5c1d48495002a 0x6d400b81e119b6 0xfd460483da80e7) (w 0x13141a485070a76 0x5c0398361135e 0x1dac274813303c2 0x11dc3b0875d0eaa)) (q (w 0x21b41d1843d092a 0x1cc00b89af0976 0x293c0b68b20836b 0x9fc53e8c2282db) (w 0x3a40b688710c9a 0x125400a854b036a 0x26bc26784bb10da 0xe8c2d08073002e))) (q (q (w 0x6d6683853a82db 0x1dac09b814309d1 0x38bc37b8751069a 0x77420386d907b6) (w 0x3a147b187f703b6 0xee424a801510ea 0x5b441d83a30b42 0x3bc076843d0d7a)) (q (w 0x204425d886d036a 0xd240f08507099e 0x1cc4d784c506c2 0x1cc43a40ed802e) (w 0x3bc0da815a81df 0x13141a48507002a 0x5b441d81e106c2 0x3b423b87610eaa)))) (q (q (q (w 0x12ec436843d092a 0xe8c0398017135e 0x1ac43368c4e81db 0x78428385e30d0e) (w 0xd844d784c50692 0x1cc02c80ed10e6 0x142c29c4017802e 0x21643b58b7480e7)) (q (w 0x3be21e847a81db 0x19ec09bc6a10d89 0x140c5e183890287 0x1efc00b81e1129e) (w 0x5c29c89af0c9e 0xbec35b415b8f7e 0x304c0ba82c50d12 0xdb40868021004e))) (q (q (w 0x2d6a0b6c38506de 0x6d621e87c70a86 0x2f21a6cc4f03c1 0x21cc3e381b513ce) (w 0x26bc00b8871069a 0x10f443a87f7080e 0x50a1a6c15b10da 0x5c0f0894f0b1e)) (q (w 0xd3429c87bf135e 0x1efa0a1c7bf002e 0x31321a6c0170a72 0x6d443943619e76) (w 0x2c4c35885bf0c5a 0x544a785370866 0x21b443a87f7080e 0x21c451b86c302b6))))) (q (q (q (q (w 0x1efc1b081430c9a 0xdb64d781e1002e 0x12043ae81ef01d9 0x21d44d7801708f6) (w 0x7843df850b104e 0xe3c34240ed83a2 0x3b413f891b1856 0x171c2e485e50d52)) (q (w 0x13ac67488730b7e 0x30ec21e836d069a 0x193451b884710e2 0x21b40a186c30ca2) (w 0x101c4d7801502b6 0x5c3df83610fee 0x138a076c87503c2 0xd4421e83d90f9e))) (q (q (w 0x50c5b5886c8287 0xd843fb8407135e 0x13ac1cc8875002e 0x7841d986870f7e) (w 0x21c20a1c0ed002a 0x541d981431882 0x14e407681e1135e 0x4a2076c7bf002e)) (q (w 0x397433d40e581ca 0x315a0adcb270287 0x38d45848589056a 0x18fc34f86a1179e) (w 0x122400a81e102b6 0x313215ac6c3002e 0x7844d8834d926a 0x2daa1b6c0ed002e)))) (q (q (q (w 0xea60f088590d12 0x540ad813703c1 0xad209bc0170c9e 0x2dac0f086870a96) (w 0x21b4327848d0222 0x3b400b843d06da 0x9240c542b5886a 0x18445e7851086db)) (q (w 0x19ec5e186a10d5a 0x5c22c84470c9e 0x3d9a1d9c1e11362 0x83c2238c1b0c9e) (w 0x5c35886b70c7e 0x306c07043b983c2 0x2164439863f1d82 0x1b0c34486870cf6))) (q (q (w 0x8e4292883b0772 0xecc308861307ea 0x3b400b81e10d7a 0x112422343b39362) (w 0x4842228e688773 0x1f1c19a883b10da 0xfd4307818b0296 0x1ae416387c10516)) (q (w 0xee41a3863f18e6 0x1a1c42c8873017a 0x5c00a86c30d12 0x15d432d82b50bee) (w 0x162443885950b26 0x7844d880ed0766 0x18fc33583b88243 0x52c09086b08297))))))) (q (q (q (w 0x164c00b801503c2 0x26c407683b30b12 0x111c32783b88243 0x162409084590297) (w 0x5c00a83b30b26 0x3dda090c9b101da 0x1f2c2a984e906aa 0x1e8431e87d50ee2)) (q (w 0x150c2d38a510f3a 0x116413d8c3110b2 0xd240c58871089a 0x15d42c985950b12) (w 0x196c07681e10d1e 0xece43983a31362 0x1f1c3a2837d165d 0x21b43e48b4706a2))) (q (w 0x13a4271864f0802 0x1f543ab87710cf6 0x29443ce87a10c5a 0x17dc34785430b4e) (w 0x5c1d1865b01da 0x1bec1e11362 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(10,1695873),(11,1777793),(12,516155),(20,1121531562246471833),(36,120960776274016),(44,1056846),(50,9334975834338937225364),(52,12550848575),(56,826976288808729852949821980689),(57,139103322177693),(64,74962256289190918019350625),(74,70729798237272470224715911),(78,63),(84,304922413338331839417664560485545261187131),(85,972892429752672403),(86,53198934853679317580349574),(90,9150693080772875026582),(94,12359800471727045754959),(109,101717107859598),(110,6789217056979600720008),(112,79173494628367),(113,4462655056206179551408873255616652),(114,534854176681254366302696521864),(115,4340960596166344098156036932944019),(118,16107184207),(119,188022327394326),(129,75864854801109406781399054),(140,576511335677280282),(144,1062972671522775119),(152,534850550051423518200243028102),(155,9187564037728017989761),(157,15704121419),(161,616568497505072731240250622158),(165,75264118746178654425432264),(173,616568497505122270836151697614),(176,12013748371),(180,626472621987072624182892404876),(181,84672462856327),(182,5132058767557941912894691503300791),(188,74961887142613322904313953),(192,911232676960712175905661231149),(193,222104838832168),(200,31131758528153741401669642),(206,9150620989088540393569),(213,1630431723405295658),(218,4280126566891432575055),(231,138553498763357),(240,2064513),(256,35062243361592060141821981),(259,576493741612023834),(266,1663115),(270,3288653839),(271,8486466158036507517062),(272,9335178504019824165018),(291,1108003719926718487),(297,579425458483207871248252993648),(298,190225914150986),(301,11585118260682304167978),(305,93694038682141518159069203),(309,1139539913509257386),(314,102266997989527),(319,100065759387671),(332,37783396502006285545832488),(336,4722645736836559159318),(341,12416393279),(343,1058442681200779430),(344,9187586561771723751605),(345,1121496924475957398),(346,8657723471),(347,74357424232830200660017295),(349,13356496678134840393775),(352,9334894775043940892811),(361,4427475311459307946008),(371,136351858475160),(372,4612231002366650400824),(376,1414163272303001642),(377,1414163272303001626),(378,1414163272302936090),(379,1414162721943142426),(385,8634013089031708352683),(401,1558296054108479517),(402,1121523865061097655),(404,851283145454321821),(412,76171550850030591093735578),(413,134704335896755),(414,1117024664621293736),(416,220457719136328),(422,139104395993304),(428,846849518089030855946956030024),(429,827042477460455760500823244872),(431,626468390562259068385643585740),(432,139103322177681),(438,1085466478122492076),(446,574471882834061285394582487119),(459,16846184619),(463,901257829322032526695904673803),(468,136903627120698),(469,32039633624114613744893962),(473,38884645232807356085526443201676329039),(478,1504253408134668358),(486,9224457533572421099693),(489,1085489020795486384),(492,1504246261309063238),(493,1504246261309063182),(494,1504246261309030414),(495,1504245711217672206),(496,75264266383184387462783180),(500,626472924402976965725456310443),(501,1914089222441615402),(509,1932092624492609558),(543,3210107309380807507974),(551,139103322112205),(561,1013427026764472460),(564,936862535235256395),(570,1540279456911474758),(571,1540279456911474710),(572,1540279456911376406),(573,1540278906820018198),(574,977399330801049742),(575,15705358435),(577,123709286916303),(579,113813011087535),(593,100954161410852665025503246),(596,1837521980254421017),(598,1103483625746530456),(612,136903761952921),(616,9298280544712330551512),(617,1117015867454570701),(620,614085967264501865862003212471),(621,1058464123825250455),(625,190221686292554),(626,190221686292506),(627,190221686226970),(628,190221015138330),(638,1837537373954220104),(642,76171477229674282825007164),(648,9335178530960275210428),(649,138553297805468),(650,38689205310397983312052246),(651,58491143595836943550005854831098126368),(652,12987052816778052313120),(653,114363102224523),(654,12765561273608269152262),(655,38689574294818503111663663),(658,71334888489514972053102721),(661,12987084341976316444752),(662,1121528812326559913),(663,12987084341976316444704),(664,12987084341976316379168),(665,12987084341976047943712),(687,74660061741312600339505294),(688,128106460790951),(703,86322065784966),(704,1058448728716075162),(705,7627077366491404415415201427030088),(706,1139543212648169648),(709,9335137998013806002377),(712,777497072587320667857341505563),(715,190221350682650),(719,74962477695182193261084838),(734,9335178537559492665549),(745,13577366650333038387277),(746,123617277286611945135743031),(747,63140926257732844179407098236942032968),(757,9187564032779745624237),(764,75264524664632913168072911),(765,1108003719927218265),(769,96768433111086),(782,1558374127755739162),(803,9224489064268377325748),(819,316949224343182217754622492704),(826,5132066196709814515039994125975737),(843,75564800543959784178663558),(844,114852675792886373519163437),(861,75264524642109967430238414),(863,1121514516997619865),(864,28455206974),(873,213856219643910),(874,8486466158039661658246),(875,216055242899462),(877,213308745809960),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,316950433453469273120892747808),(882,79172421165135),(883,616568497357498781399420412104),(884,2810167),(885,3547451),(886,5071070398771801870292816705536134),(887,216057524879400),(890,3514641),(892,1504261104783187982),(896,3318049),(897,218256548134952),(898,220455571390504),(899,28992077886),(900,916110691831119367050493263912),(901,3187015),(902,229255959691314),(903,11745280135),(904,594254744909323559267631226918),(907,38689426536200734379425806),(909,69521167552049472674644102),(911,94018647244934),(912,609136019462941474394674978950),(914,74357424232830200660017286),(916,3449175),(917,3547447),(918,135254359793799),(919,563016477834625053),(920,3416379),(921,5132066197616804036663893900624056),(923,14429569159),(926,129207046201527),(928,3099395317538511470598),(929,218258695880776),(931,222656742391880),(932,224306009833544),(933,130307833077937),(935,3023183),(937,579420925823140137023766388902),(938,3481935),(939,3514703),(940,203417436479538),(941,1666390692912095282),(943,114860719424489438734409757),(945,3514711),(948,73752592532275843088703636),(949,3416411),(952,3514715),(953,8486322025807343861928),(954,111227595520068409375907920),(956,114852675792881974466011165),(957,9076766471994505019527),(958,3023201),(959,576493741612089370),(961,64685206127272410331078795),(962,222108463186019),(964,129204361674891),(967,9076834012796386697350),(970,563003285641347104),(973,3416427),(975,76473745654659174557671600),(980,3911169165215450349574),(982,74659803369777787093278863),(984,1630361895557521450),(985,3481969),(987,74357461319992925412966534),(988,17833685210871661313736710),(989,3383667),(990,4280113056093288677446),(995,12322906983028797079631),(1001,118210855911559),(1002,3449191),(1003,1414199006430904349),(1006,563016480049315900),(1007,4722929496601989447742),(1008,4169401060405654708286),(1009,9335169523759611076788),(1010,15200693646216236204092),(1011,28186771518),(1012,70730646913613844503167147),(1013,4722830402015615115326),(1014,1121528812863414441),(1015,7140032177226189380179675566579744),(1016,1630416321987272746),(1017,8486322008206566809616),(1020,1080977169931051089),(1029,12618581870388051640342),(1034,1117015867252736089),(1047,1035913683047768091),(1049,13892821131),(1051,138548934877277),(1052,1117015863091470423),(1054,12282183818),(1056,8265136755452319170704),(1057,136345415245849),(1061,9150548930945954291766),(1065,8855473083357954695207),(1070,8265105217604838694970),(1095,75566756119528323721527425),(1096,1135035757279961163),(1111,8634112124783807676454),(1113,95667176218673),(1114,100949475365906288218857546),(1115,14832836817),(1116,113813011112078),(1117,1108004270019067975),(1118,36573880323514957748928556),(1119,32342603061380007003308111),(1120,93469629595694),(1121,9150621011627119288416),(1122,3449209),(1123,9335178533709792256157),(1124,119311441690777),(1126,13577312604388730871887),(1127,129205167079563),(1128,27717009470),(1129,316949223900415307494430392345),(1130,9224435015574619799756),(1131,4722911482202137542712),(1132,85771571437601),(1133,4722803380417380991008),(1134,8117414168678488023180),(1135,3481959),(1136,4722848424659320815654),(1137,4464634545523806371902),(1138,74962477695182193261469903),(1139,9076770979996071747719),(1143,38689795660246588066226193),(1144,61147003124512628533347499552801423432),(1145,111526358554691710335696904),(1146,1058448728514674830),(1147,91277699689437103546294314),(1148,28723642430),(1149,626468388938756412872705859722),(1150,9335178537559492362413),(1151,1013431426757615773),(1153,11142315338119512449038),(1154,118209782169742),(1155,9076834028190153687187),(1157,1108003719860527254),(1158,132506252378321),(1160,1139543212648366288),(1161,1044962122311065775),(1163,74357239909520596572225683),(1164,9335178533710799323338),(1165,123709018415257),(1167,132506252411087),(1168,138553566240924),(1169,14429667481),(1170,14429659278),(1171,13892968602),(1172,1013428123927216264),(1173,8707800048275861135377),(1175,9224425995178608017555),(1176,968384431072116872),(1177,3514721),(1178,132506252411081),(1179,3449143),(1182,2842939),(1183,4722929496600244346909),(1184,8486466158035635101830),(1185,10537361542),(1186,3099395317540793450536),(1187,139103322177743),(1188,1040449725382910154),(1189,1139547610023665871),(1190,139103322103961),(1191,139103322218696),(1192,3481903),(1193,113809252540550),(1194,10335953035),(1195,74357424376960780288016518),(1197,968375087236792470),(1198,3088727),(1199,4722830383871055749134),(1200,3547439),(1202,9076838516396282732694),(1203,9150593984536427307062),(1204,38689205287875036433350678),(1205,3416445),(1206,9187586568370538348697),(1207,13892796555),(1208,113811266068650),(1209,213310893555784),(1210,8265069165717538734161),(1211,16980558011),(1212,11745312907),(1213,10335903790),(1214,6862977020473640075402),(1215,10537345171),(1216,12550611091),(1218,84121901645882),(1219,1139514072368496794),(1220,842269349062525062),(1221,1058448728581857446),(1222,96217603424395),(1223,9113533846159560491159),(1224,9799065678),(1225,12215238719),(1226,100065155334207),(1227,102814740201606),(1228,12550627462),(1229,113811198787734),(1231,309502843506551433487194472470),(1232,1414163272303042586),(1233,76473708761182573218447534),(1234,76473561182725831608721580),(1235,2842967),(1236,38690238458669948404441110),(1240,16644833409),(1241,85768416796697),(1242,11745337483),(1244,8855450582408893153424),(1245,9187577559523358728417),(1246,1044962120432017583),(1247,1040432130981970062),(1248,4612194984014522073136),(1249,13208413754460270542886),(1250,1108003719121911954),(1251,68010047157495888950247560),(1252,1053965465020031072),(1254,13872496542762679066649),(1255,9076770979996407095443),(1256,1108003720128569491),(1257,9150670557827942449320),(1258,132505715417264),(1259,76473782561672416254722220),(1261,3449203),(1262,127007553347719),(1263,8634008583232654786698),(1265,102265051635847),(1266,833263249520951440),(1268,41377211416037468693662091008738115606),(1269,14429692051),(1270,4722911475605067776056),(1271,14429642890),(1272,1126002723596443802),(1273,75566497644411818020651146),(1274,623994626140594960057253593254),(1275,129206576603275),(1276,1918659564040838266886),(1277,32340684347767820887670790),(1278,1121523315976364201),(1279,3416435),(1280,91277847263391892178780174),(1281,74962293200719307437891782),(1282,15101264077),(1284,936862532081139847),(1285,1666400589724663858),(1286,8633913992245169733770),(1287,1396148323836420118),(1288,75564763627951440673325202),(1289,93695551328666912121282582),(1290,132505379938511),(1291,321265438430319699119964784956359499186314),(1292,10335928343),(1293,13208332681418425950255),(1294,13892763783),(1296,1126029114626760843),(1297,74355911599817805744226438),(1298,72846488503903778604712080),(1299,1126029114626752651),(1300,111225640025575111036100625),(1301,1108004270019067927),(1302,1139543212648317098),(1303,1058448728581857422),(1304,1139548159443116093),(1305,1139543212648267957),(1306,1112512261316673590),(1307,16712130787),(1308,16577749175),(1309,136355885293748),(1310,3481963),(1311,1139548160517701813),(1312,103915594293390),(1313,96218677321870),(1314,9150670557827942711496),(1315,8486322025257252348046),(1316,8633913992245169840270),(1317,9335178537559157080276),(1318,1085481323139809415),(1320,4280131072690821414986),(1321,1040445325188653191),(1323,4722848401019082522671),(1324,626473226634521953468650070161),(1325,14429937811),(1326,12550586502),(1327,9335169526511208620205),(1329,13892788359),(1330,127557308907632),(1331,14020088508102268911676),(1332,134704738697416),(1333,136349642858551),(1334,113810661916807),(1335,9224214306203972616334),(1336,85221950218374),(1337,9334894774494990540970),(1338,74357424376962983069401222),(1339,1117016417008984216),(1340,85770296074299),(1341,8671005660219421343883),(1343,13577366650333239574576),(1344,14429905050),(1345,11476779147),(1346,128657693171867),(1347,1040449725315760270),(1348,121510599164104),(1349,114363102478511),(1350,11745280145),(1351,1108013066178502773),(1353,123709622509772),(1354,135252279746707),(1355,9224214310052397531275),(1356,1040455772025577647),(1357,136904298930380),(1358,123709488234700),(1359,15101296841),(1360,136351858401432),(1361,102261762416683),(1362,1126029662772084842),(1363,121510196510920),(1364,9298280544712330510548),(1365,1107986124788383891),(1366,113643749955257344492765209),(1367,1139548160517677269),(1369,119310837670039),(1370,12987016787981636993041),(1371,16509796458),(1372,1121531563521802409),(1373,9076626847213997465747),(1374,123709823754385),(1375,563016479780880440),(1376,4722803382616941117472),(1378,4722848418612812308542),(1379,563003285238792254),(1380,16577749207),(1381,3099408829990284967942),(1382,9076883581533171556518),(1383,9187586557925178097814),(1384,9076838540035648512135),(1385,916185040805901156987932467227),(1386,1130531065322496166),(1387,1121528813870252208),(1390,132502963167313),(1391,9298244509318241820880),(1392,8523206506205483950226),(1393,8892375597952793968813),(1394,1040449725517127830),(1395,114363102093451),(1396,76473782476093027077775569),(1397,522471439019425866),(1398,9335178530411660304589),(1400,1040455771220271273),(1401,1085494518957400233),(1402,12987070839973862440977),(1403,1035925232752582790),(1404,27918336062),(1405,75264709168105747360973009),(1406,576493191252230170),(1407,38690090731581227435180057),(1408,1108004270019068039),(1409,114363102478471),(1410,76473450479738993235148974),(1411,932356183876026503),(1412,74357424381469331744735432),(1413,8486466158589753508040),(1414,1121520017039089872),(1416,137451571470475),(1417,130307229155533),(1418,13208413754460270772294),(1419,9076622340315030012054),(1420,1108001519159402643),(1421,1126029114626883659),(1422,1121523315976634537),(1423,1040455771153162409),(1425,74357498236005668575887560),(1426,9076838540037728886919),(1427,1121530463808970968),(1430,1080992019110232231),(1432,1053956675907190982),(1433,1040450275608510671),(1434,1121528814205984976),(1436,827018303150502121761732689999),(1437,9298244509316563935374),(1439,1126003273486450845),(1440,26297235985448724523532298),(1441,609136020348398705681028530310),(1442,8117522241875204046988),(1444,123708816728209),(1445,1053937981860438159),(1446,614091105937163543278098448591),(1448,76171514199766513923891408),(1449,1878060425422848074),(1450,968374535333232778),(1451,74357424237336549335113902),(1452,14429905038),(1454,12322888955985366491143),(1455,9150666051479267893455),(1456,1135030815652741276),(1457,126458199138375),(1458,9224218816401273946282),(1459,16779256039),(1460,264950604278852041717978906703),(1461,16779256023),(1462,8486466158589753491595),(1463,69521130771167260804972683),(1466,1558366972944015389),(1468,100615448510598),(1469,12282159242),(1470,1126029114627145837),(1471,12618009843415447429145),(1472,792729753094414482),(1473,1163287),(1474,26297235985448174767718406),(1475,3210111814629904146450),(1476,4464548965584470523936),(1478,1121528813467541680),(1479,76473782548158868056817868),(1480,16779108535),(1481,14429593735),(1482,139103993389271),(1483,1121523862846480534),(1484,554653358258817627955743113248),(1485,1261591),(1488,616568497394396775895111680200),(1489,1108004270018576467),(1490,114912791191690),(1492,1121528814205984944),(1495,9224435015574619922637),(1496,215426957192795951850089234442),(1497,1108004270019068057),(1498,139103053611165),(1499,4722848424659589251114),(1500,37480832969660159670714408),(1501,16779108567),(1502,9335178537559157080281),(1503,14020088512500718198876),(1504,14228807831),(1505,1108004270019084486),(1506,9076883578784056942790),(1507,203424885801010),(1508,16510705851),(1509,132505044328583),(1510,1121523315976626377),(1511,132506990485703),(1512,132506990485680),(1513,123624987840968476690931730),(1515,1108003715900186695),(1516,198465338834984),(1517,1108012517094400166),(1518,76473192009122789901680778),(1519,132506990739537),(1520,9224214310052061986962),(1521,76473634974206277642240201),(1522,1139543212648243401),(1523,1139548159443640499),(1524,118207768879242),(1525,100615649910926),(1526,132506252443860),(1528,76171182131347189529133243),(1529,132506252443863),(1530,135254360334537),(1531,127008090284233),(1532,1108009217888542921),(1533,9298244509318174744777),(1534,203426094538802),(1535,65289816507438526236926088),(1537,1108004270019043463),(1538,4722803382616404246560),(1539,297137346941367964621597106216),(1540,1261583),(1541,74357498236005666428141736),(1543,9076635854412245549202),(1544,74357461139831894129655943),(1545,127006076756103),(1546,9187586561223712907414),(1547,1121531563520761913),(1548,9224457533572756660429),(1549,132505379938449),(1550,136903762043084),(1551,1121523315976560841),(1552,12987070831177098764368),(1554,9298280541963484373208),(1555,9298280544712934490313),(1556,8892389116998885998797),(1558,1139547610493149365),(1559,9224214311701665120426),(1561,1135044011805515977),(1562,576524530555174974),(1563,7464535870466947643140128429957191),(1564,123155504037921),(1565,126458200178759),(1566,138554908508349),(1567,1139539913106366621),(1568,139104932946151),(1569,76473745677192017913512105),(1570,1139547611365474472),(1572,623997044508981743849286828232),(1574,139103322177736),(1575,16980558059),(1576,1228827),(1578,1812127759),(1580,8892393620597372199057),(1582,1121530462130856089),(1583,9335178535360469106861),(1584,13892796561),(1585,1044962122311327951),(1587,71335294344907842708373691),(1588,75566534713553545852207242),(1589,1612347497450889286),(1590,1085484072322023622),(1591,76473745677191467822153941),(1592,626472924587552504399085011144),(1594,9187564044322335940742),(1596,1139547611365736648),(1597,1085497266528428177),(1598,626472924587538988652400615625),(1599,1842002487586930694),(1600,9224218816399394660499),(1601,1666400588180938805),(1602,9335169523212338495688),(1603,1139544862318485724),(1604,623997044508981743849622405320),(1605,118209245290641),(1606,1040449725517127863),(1607,123160135016604),(1608,13208413748962376736809),(1609,819750800968704143),(1610,121510599155912),(1611,4722780854721253335069),(1612,7600743172038122463310),(1613,9076770979996205768851),(1614,9298244509318241714379),(1615,9187564043225576104141),(1616,1058460275534569670),(1617,1139543212648243404),(1618,1085495067505270953),(1619,13624262795),(1620,13893157003),(1621,9187586552975228051622),(1622,7708187196958688130282974519984208),(1623,1040445326933483655),(1624,13355924648406880313355),(1625,114363102445713),(1626,75264155684704447117074579),(1627,118210050474118),(1628,74962477695182193261486278),(1629,1121528812594897041),(1630,114363102478481),(1631,9335178537559492624589),(1632,1139543212782157992),(1633,1121523315305160857),(1634,130306356682952),(1635,626472622134709627167821955244),(1637,188022394642454),(1638,188022394642502),(1639,111225898316026437949849648),(1641,12282183827),(1642,3394592767815082098710),(1645,139104932864208),(1647,1139543211440201929),(1648,136903627759817),(1649,9335174032858675601589),(1650,134705007132872),(1652,32342566118349514568499279),(1654,626472622134709627167821955249),(1655,8892375600151817486536),(1656,1139513522210095258),(1657,1121520016837714127),(1659,9187582063123053093072),(1661,76171514222283411609288884),(1662,16779255991),(1663,9076635854963142459558),(1664,12282175630),(1665,1116992771535577142),(1666,123709890822301),(1667,123709286916241),(1668,1126002723327918234),(1669,74357424376960782502609030),(1670,1058449279075868826),(1671,121509860958346),(1672,932356186829086859),(1673,1085463729074946190),(1674,8486322025257252274310),(1675,76171588022775454071480489),(1676,1139540462862303419),(1677,9187564045425740357849),(1678,9076843046387410395305),(1679,74962293209700666021634215),(1680,9076883580981872033963),(1681,12550643854),(1682,114363102445743),(1684,8670987641421523443850),(1685,9113750042583590322314),(1686,123709823770769),(1687,100615649837190),(1688,1112498521582665895),(1689,990895282651816076),(1690,1049465169229701254),(1691,1040432681274704047),(1692,1040428282691272873),(1693,1126003273486385299),(1694,1085497266528559277),(1695,9076635854963142418601),(1696,9187586561773535690869),(1697,5111783788617615357124150902046894),(1698,137451571470490),(1699,136904970133691),(1700,15975159617400802197518),(1701,1135011021960085660),(1702,75564763632450092297044119),(1703,98416425255046),(1705,8634008580482332213386),(1706,1040432681274695830),(1707,7933036814229268979851),(1708,74357461319984127709397126),(1709,1396148323836420134),(1710,1630427866859126826),(1711,1040455773166624934),(1712,7969961830873688096915),(1713,69823804979453883109982342),(1714,609136019426047986247255867526),(1715,1666395639640449079),(1716,1126029113016270957),(1717,1126029110868287563),(1718,1062978720112394410),(1719,4722645732437975711782),(1720,1108013615867830422),(1721,16443482301),(1722,74357424376962983069401231),(1723,609136019426047986247255867535),(1724,1108012517093924999),(1725,1107986675685179530),(1726,8486511180284925698087),(1727,9187586566722344992934),(1728,12282208403),(1729,123709555335325),(1730,11208343687),(1731,69520134529876093897367686),(1732,74357572027488309672788136),(1733,101716571013289),(1736,1049465171377447046),(1737,71333560143779537324466315),(1739,10537255051),(1740,1121528814205796553),(1741,1126029114627170474),(1742,12322888959833724805134),(1743,111225898279992691517685777),(1744,12550643862),(1745,9224457533572756398253),(1746,113257281757265),(1747,13577731441903123890273),(1748,11745304711),(1749,3948017608024908226574),(1750,842273747646120104),(1751,56826413423925238221193362),(1752,1126003273486385291),(1753,1058449279075877039),(1754,9224218816400871252141),(1755,138554908500148),(1756,1116978477884440669),(1757,1126029664987168938),(1758,842272098110234792),(1759,96217066496138),(1760,118209782104209),(1761,9298244509318241452204),(1762,102814606057614),(1763,11745247375),(1764,194069708595270),(1765,12282183833),(1766,1080981022584717456),(1767,8634008583782410600586),(1768,4722722307926835838990),(1769,1085463729074913426),(1770,113809789468807),(1771,123153423212631),(1772,11745280146),(1773,135801967747161),(1774,96768768565387),(1775,1058470170803527819),(1776,1753171),(1777,118211392782471),(1778,1058444880224018600),(1779,1040455772025577638),(1780,13872496542763753201720),(1781,74355800919350063341387911),(1782,96768768532615),(1783,12282388627),(1784,1666385743230418971),(1785,12483739711),(1787,579425459516324627911827079302),(1788,1008908581582118970),(1789,1139543212648366256),(1791,1504261104783188038),(1793,56826413423925238221193367),(1794,1035927977034801206),(1795,3210107311030276784134),(1796,7932924208295196278922),(1797,11437526291494759424041),(1798,14429937839),(1799,188030850367510),(1800,75264709154589447296557222),(1801,65289816381322892860866696),(1802,84122774159498),(1803,9076640353613826408590),(1804,579425459516324614717687545990),(1805,9335178504020361101482),(1806,12550791307),(1807,833262699832221838),(1808,1008923428546789520),(1809,9224430507025579335855),(1810,1053969871657287846),(1811,1085497268139139241),(1812,12987016787981905813536),(1813,8633913992795529773222),(1816,4722848412015541075982),(1817,1139547610761617589),(1818,1085491220020134100),(1819,1121523865061089449),(1820,9335178535360469491900),(1821,76473782561672965943689425),(1822,9335174027362191507637),(1823,1558304301116940314),(1824,255041945181199821217651351566),(1826,1117024664621359272),(1827,136351656902713),(1828,13355929156955920621615),(1829,9187586561224450891945),(1830,130304208887976),(1831,1121524415823773900),(1832,1013423729169260689),(1833,579425459774610575093317304454),(1834,9335151509361906786461),(1835,96768768655499),(1836,74355837817346209910939783),(1837,135252212498579),(1838,74357535124984718876623054),(1839,132506252288153),(1840,626471413208890032881357258924),(1841,128104850071694),(1842,576949579437753854169768378502),(1845,74357498204473872100819033),(1846,1139514072368496787),(1847,8523238031402606968974),(1848,75564800543955386132258950),(1849,1008925627905581208),(1850,1121528814205788361),(1851,10268844167),(1853,1053956125547159690),(1854,1080994218401956011),(1855,100949106403997718168330257),(1856,1139544861982556347),(1857,1612347497450889254),(1859,8486186877131357364311),(1860,7600761199081552486428),(1862,130305752514731),(1864,76473450479738993033724076),(1866,108202698242195238399959087),(1867,111225787599529898527817745),(1868,9076626847213594755210),(1869,136904298856652),(1870,1540297598852866070),(1871,194069708595222),(1872,1711436585998180381),(1873,623997346519062210572633743530),(1874,1103508916796055759),(1875,9224218816401475289258),(1876,9076635854412245516423),(1879,76171551088751611135533226),(1880,968375087236817043),(1881,1040432681274720431),(1882,9187564043226247192749),(1883,136904298914000),(1884,8486430115490425069607),(1885,12987156414964926521376),(1886,75264524642109965081100456),(1887,1008919573410086987),(1888,264943349838328490673727463438),(1889,702645114417979425),(1890,4464548963385447268384),(1891,1085495067438088337),(1892,233104854622267),(1894,1130540410768654489),(1895,827014676889547567651753648142),(1896,131951059410991),(1897,747786514375139103323181146126),(1898,109412398870107956040917039),(1899,132502896590993),(1900,37783101309046415067316241),(1901,16912425077),(1902,1396207697665654839),(1903,1842038771873669164),(1904,113812004118673),(1905,11745312913),(1906,1058442681200550027),(1907,9076635854963142344851),(1908,1914089222441812010),(1909,139103993389239),(1910,74357461319992925412966543),(1911,10537279627),(1912,1121530463808970936),(1913,623997044324487282614945054891),(1915,132503232192687),(1916,1950091078002991142),(1918,136904298438801),(1919,123709554925713),(1921,86321730314382),(1922,86321931640974),(1923,7708172342585058639872488351555610),(1924,9335137998015349260457),(1925,8597218666330316988586),(1926,27717009467),(1927,1558298802887548957),(1928,112443752373287389384572978),(1929,136905372737756),(1930,123709823328401),(1931,576493741612130330),(1932,1139547611097473245),(1933,14314948153214964662301),(1935,4722803376017924947997),(1936,891425031574052344718489354278),(1937,1139543210835968173),(1938,136904298856605),(1940,9335174032310597722319),(1941,132506252443793),(1942,1085495068646301872),(1943,1126029113016328365),(1944,15975362285431414972443),(1945,1139548160517415093),(1949,123709555286161),(1950,139104932946103),(1952,136904298954897),(1953,1139534415615631505),(1954,1121528813467705501),(1955,123708548259985),(1956,1134960438317400096),(1957,1666400589724704818),(1958,1108013067185471559),(1959,842269349196734606),(1960,96768164479022),(1961,932341341543014539),(1962,108202661326189092844003375),(1963,1121528813870096557),(1964,932341341542989959),(1965,609136625549358419379538477223),(1966,74960116115567355374223382),(1967,38689795628726339617931296),(1968,9335178533709792370861),(1969,113259361722383),(1970,11142617080943813640206),(1972,9039296442274570231834),(1973,9187586566722344911032),(1974,139100906021032),(1975,1139543212648112304),(1976,86321730297995),(1977,1666385744035799095),(1978,1666456662535790647),(1979,222655064268806),(1980,1121498023584923801),(1981,10469777501),(1982,9335174030110903509197),(1983,98967926169768),(1984,128105185681579),(1985,13208350699117684908079),(1986,12282110087),(1987,203426093522994),(1988,1139514622124327080),(1989,9298122867041077305433),(1990,1126003273486385309),(1991,129208119943351),(1993,1053939631262097546),(1994,9076838534540707881110),(1996,38690090848697359949873208),(1998,9298244509318174343337),(1999,72846414748457629229113520),(2001,1040455771018895529),(2002,7896044216647773003834),(2003,614085966194320428728758779936),(2004,10537320587),(2005,113809789468811),(2006,1085497266528452713),(2007,2596428235152164041324071425015822),(2008,127005942538378),(2009,86321461862534),(2010,9150598488137800417432),(2011,13893034119),(2012,837755300987248698),(2014,1085491220020142233),(2015,132506252443801),(2016,1228815),(2017,100949475365900790123339790),(2018,842273747645841542),(2019,74962256293718160435437736),(2020,8486466127797655748697),(2021,1040455771018616967),(2022,8671005660219421614219),(2023,9298167937122211668057),(2026,1139534415615697111),(2027,968376736571383955),(2029,100949475365906288218857486),(2030,102816082444422),(2031,80274080784518),(2032,79171347030041),(2033,118210050629785),(2034,123709488234649),(2035,69521167570066619963170950),(2036,9076748446053338235030),(2037,1558298803223093277),(2038,113809789468817),(2040,1108004270019067928),(2041,1121528814205796521),(2042,74357424403987879972946120),(2043,23287824446),(2044,94909975052706117683920943),(2045,1085495618402189489),(2048,1418684465659994141),(2049,76171514222288360351400147),(2050,827018303740869996306848407566),(2051,124524082295749764014538784),(2052,12987084341975443939360),(2053,74357793392920246273507478),(2054,9076635854412983951529),(2055,1139543210836074669),(2056,9335174030110903435477),(2057,1121528813870252205),(2058,609136020496062730263252353171),(2059,9187564045425672847533),(2060,4464548965584940433470),(2061,1085463729074946187),(2062,9224430497679931949226),(2063,4722848400468722704410),(2064,611607669334282866655577161862),(2065,534855084482648927517243785350),(2067,123155503587415),(2068,188431),(2070,10470006877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521614 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac1a48363088d 0xdf443890110c9a 0x177443983b30a96 0x4842e485e90bce) (w 0xad4076801703c2 0x1a7c36241219362 0x5b21b1c64d164e 0x15ac60584eb0752)) (q (w 0x21cc2a58dab1d82 0x8e41fa82b5002a 0x62c122883b01c2 0x16243268683038a) (w 0x1af45d48b270c82 0x40441b18b351836 0x3b400b81e11362 0x5b64d881e11882))) (q (q (w 0xf1c1e48ff3111d 0x78434385bf171e 0x1ef21b1c9b1002a 0x62c1a8820f1f5a) (w 0x1ac451f886d0c5a 0xad40f08b6b0d6e 0x15241b188730a86 0x3b44d8816d10e2)) (q (w 0x2a45a9878a8753 0xd445b483c10aa6 0x397405e886d0f8e 0x184430b88590aea) (w 0x7841d486c30d12 0xe8c15a8017002a 0x15241b188730a86 0x3b4090816d10e2)))) (q (q (q (w 0x2f43e3886c8153 0x5c00a85751cba 0x38408140bd90e2 0x62c31f883b1976) (w 0x38f433d82390a4a 0x1a2442c80bd0c26 0x3b400b81e10d86 0x6d205ec3f51362)) (q (w 0x2dac358886d0c5a 0x2a41fa80bd01c3 0x21cc43882b503c2 0x4840b6854906c6) (w 0x782054c0ed1362 0xd8c439887101c2 0x3b44d8816d0a92 0x1a241298682817b))) (q (q (w 0x196c00b81e10d86 0x2f7c05e40e19362 0x2a42ca87ed01c2 0x15241b185f7002e) (w 0x2a607689b102da 0x14a433d829d1469 0x33342ba85590c56 0x335446f872913b6)) (q (w 0x18b41a88ce9117e 0x2bac436876f0eda 0x2a4275813709c6 0xd8c43983a30a86) (w 0x21c432d82b5002e 0x26c4090816d0a92 0x193c0ad40a981da 0x1f542a9835110da))))) (q (q (q (q (w 0x169c2ba862d0f3a 0xe8c2a1837d14a2 0x2a42e485dd10e6 0x26c4090816d10e2) (w 0x3b400b801503c2 0xfc3694015856a 0x3b41a68014807f 0x2cd200ac1e1002e)) (q (w 0x13e44b94017921a 0x2f63268ba08153 0x152a070ce1f0315 0x3b63268b1d1886) (w 0x3954081c63f1975 0x193c5e141218bd2 0x5e8088016826f 0x1ae435a86c315f5))) (q (q (w 0x1a143618e3a82b7 0x5600a805882db 0x21ac50a90130315 0x2c9c80880ed0c82) (w 0x17a42968c4480b3 0x6d630886830cf6 0x7860da85951981 0x94e0da85950315)) (q (w 0x2eca14ec14f0581 0x19fc35c82e308b2 0xebc48283490c7e 0x23457383ef16de) (w 0x6d42ca85930012 0xad60f08253201e 0x33fc4838c9b0ce9 0xb0630b8af71cda)))) (q (q (q (w 0x3ec24680c70251 0x3ee2ca82e30cea 0x12341f380d102e9 0x257c42243639786) (w 0xd8a1beced310c2 0xf541f88d910212 0x19fc31f86a10692 0x165401b821101f6)) (q (w 0x25441be806d0b26 0xb044c9883b0d82 0x6d41268245056a 0x8248078549145a) (w 0x78430b823904a6 0xf241f74037802a 0x1acc35b863f0692 0x25441be806d006e))) (q (q (w 0x8e42c980150d82 0xad416089931076 0x15245168245036a 0x185c1298209201e) (w 0xad41608a7303c2 0x185c1228209036a 0xde0f08253201e 0xc4c35b8a851605)) (q (w 0x3ee00282770d12 0x155c0cb8c6b10a1 0xfc40128a1c856b 0x1b044a8837d00da) (w 0x544c9883b01f6 0x152451682450472 0x403c01b86170412 0x2d5a07dc1e104a6)))))) (q (q (q (q (q (w 0x239c122900f0cea 0x25dc13c42c18c2e 0xdc00280fb0582 0xde0da81e104a6) (w 0x3eaa07dc43d09c9 0x1da4222800915ce 0x1a8c3cf8b3108d6 0xd24305828d0d8a)) (q (w 0x19fc2ee85930bce 0x7860da80370c82 0x21c41a587d50569 0x20ec04383f10fce) (w 0x185c343875304a2 0x239c0d881e11e66 0x16542ba80150cea 0xa2c16b8df30312))) (q (q (w 0x6d401b86410cfe 0x278c4cd403792ee 0x8ac1f88d91004a 0x28b40c58e33160a) (w 0xf245da900f076e 0x2c2c35886b316de 0x164c2ca866b0c16 0x193c3cf8a370d86)) (q (w 0x25441be41b5806e 0x2436086ab1a76 0x21c41d89e50d0a 0x265404b808d0126) (w 0x78611c801500da 0xfbc1db8ae702e1 0x17a42f3830303c2 0x1e7c0da89110c22)))) (q (q (q (w 0xdc32786510d86 0x3014437403780b2 0x2ed431f815a836b 0x6d20f0c41b142a) (w 0x5b433f4253802a 0x1654713868482db 0xb0600a8c04856b 0x4c2181cdf307ea)) (q (w 0x10841818ec314c6 0xa44195886f0836 0x33f40c5828b0666 0x1abc35682b5083a) (w 0x217c09e8f168263 0xad600a884d105a 0x37cc15a88d91809 0xc5c0988335065e))) (q (q (w 0x108420e8cfd002a 0x34ec15d413187ea 0x1e6c04680930012 0x2c1a15ac01515f2) (w 0xc0e1db800902a2 0x1b52189c0031281 0xc4c1db8303000a 0x2bec32782b51d4e)) (q (w 0x2ed428887330b92 0x106c4c9883b1e52 0x15245168cfd082e 0x183428842b58262) (w 0x4c415a841b12e2 0xc0e2ee8510856b 0xc4c0e08d311aa5 0x3ca41f48733046a))))) (q (q (q (q (w 0x33f436280970c9e 0x1fa21b1c41b0606 0x144462f8afb0c9e 0xad418183631e52) (w 0x56a098c41b0262 0xb8461c42b59e52 0x86c4c982530316 0x5b414583f5083a)) (q (w 0x3ca435885e9056a 0x94e098842119fa 0x1ac42f4860d01c1 0x5b414586c50cde) (w 0x20ea070c0971e52 0x4c415a80e104a6 0x3dec19882ba8263 0x172457c879b10de))) (q (q (w 0x20ec7948c870d62 0x13ac15a80e11326 0x107400a8cfd0262 0x234492831281c3) (w 0x2ac53180090263 0xb8a055c28b05c6 0x4c60c48a170262 0x62c16f8ec310dd)) (q (w 0x78427581b50262 0x2ae430780ab02b6 0x3ca457d867b0cfe 0x10841fa80150436) (w 0x1a1c3618417083a 0x2ae07086891be6 0x1584098c0031aa5 0x19ec30782351a6a)))) (q (q (q (w 0x2ac41d80971e52 0x2ae07086870d86 0x36e04b80db0469 0x31d401380031b9d) (w 0x5b60028ea882b7 0xedc36a89cf0011 0x35940888940836b 0x56c0b681b5000e)) (q (w 0x1e3c6bb415b8cf6 0x56c046809316f2 0x1a2420b8a1501b6 0x19fc33d860f0d0e) (w 0x3ca405580e10d86 0x235201bc059006e 0x338a02cc5bf078e 0x9146da40ab8ca2))) (q (q (w 0xf3410586b681b7 0x1f9a070c5e9145a 0x21aa0adc62713b6 0x23443d74037806e) (w 0xe142b541b58c0e 0x10f41ac41e19646 0xad627d87dc84a7 0xf6a15dc76308f5)) (q (w 0x1c3457c43139d9e 0x1b021b1c43d06b3 0x108430b43a98eaa 0xece1f586c0875f) (w 0x3efa1dccdcd1689 0x14ba1e6ce5f1a0a 0xcb419443d589e2 0xfa62c686188653))))))) (q (q (q (q (q (q (w 0x3961a2838d01c9 0x1a0a158c28b0561 0x1b021f5c67b095a 0x23443f24401947a) (w 0x257a20dc5cb0d92 0x104c2984423802a 0x3c547a3894e8893 0x12062018532889b)) (q (w 0x13a2256c01511a1 0x13e61d187b10c46 0x275a288c1a91eb1 0x235a292c1890c82) (w 0xe8c1d9452985a2 0x14b621e861c8767 0x2c2a2accb1510e1 0x28dc2a38a450b62))) (q (q (w 0x12743a445479592 0xea43e345a3892e 0x16040118d4e8b7f 0x5456045d991ea) (w 0x128474f85328bc7 0x183c731833c8c13 0x19ae3618b670ade 0x25c68a8569046d)) (q (w 0x19b606481728ad3 0x23e2337c62f127d 0x19c61a883fb87f6 0x23e233ac3210fb9) (w 0x19e63b18677802a 0x5ba342c0150fcd 0x18bc3ef46a79286 0x1abe3278ff48d57)))) (q (q (q (w 0x14f235acb0d0976 0x2e8c27246bd8996 0x19544b246d98d86 0x1c366bc89be8def) (w 0x395c11b807f04ad 0xc9667d832480ff 0x32f2200c4010b59 0x19347b545ad883e)) (q (w 0x233c0f98a108e27 0x1c6600a84008e2b 0x295a391c01515f1 0x17a44e94727802a) (w 0x99457e4733830a 0x1b2636488f88e7f 0xda3a2c2491a71 0x3c4304474d9946))) (q (q (w 0x2492304c85f101e 0x177c2fc4751810e 0x1d4e0648c808bf3 0x1d762c281c91221) (w 0x23d23b0c6531f29 0x8ce0f78233037e 0x2a223b4c3311f19 0x49e093812b072a)) (q (w 0xe5626384cd1909 0x36c2263c331167d 0x22dc1e9476d83e6 0xc96328832487a7) (w 0x27020adc54302b5 0x1d6c43d476f8806 0x22523c5c88110fe 0xd44077478d9392))))) (q (q (q (q (w 0x1e764a589468f23 0x1e862418cf318dd 0x383a3d1c3c72039 0x2743f387b58e52) (w 0x3a43dec495002a 0x1d6443647bf8222 0x27400a87e713b6 0x19fc316811104b2)) (q (w 0xaa632882a90f7e 0x1d6600a809d11f1 0x22623dfc14f12dd 0x2b23e0c7f912ea) (w 0x21ca056c00300b6 0x542ff88790b96 0x1f3620383dc8f97 0x11844ea890d09a9))) (q (q (w 0x1186778871315ae 0x906377871d0481 0x135625080f108f1 0x19b604b866d124d) (w 0x105c63685630a8d 0xd0c1a38c19075a 0x3f340f889be8a8f 0x158e04b811116f6)) (q (w 0xfc210fc003043d 0x253a1e3c3f3078e 0x10744a3853b19be 0x1f3e15482c28e3b) (w 0x21cc438875b10d9 0x21cc0ad88708fb3 0x624539415b802a 0x17c673e85f10fbf)))) (q (q (q (w 0xaf23f2c49f0a5d 0x392a15ec6510f9e 0x193c4b647cf8c9a 0x1ff66e28e148ff3) (w 0xb6c15e480382ea 0x1d4c0ba482d8342 0x20fe1a38c289063 0x1af23b4c6890ed1)) (q (w 0x1a1c71c44198832 0x131e34484c68d7b 0x388a3b6c68b0ed9 0xb5455d48838d16) (w 0x22860028fe6911f 0x406a453c50b0a75 0x195c4e748bf83ca 0x235619f88f69197))) (q (q (w 0x1c32224c6d10891 0x1b2c1ea470d8caa 0x1206368848087ab 0x1c820bcc6cf02f1) (w 0x193480146cb800a 0x239e3288caa8e43 0x345a474c6d1200d 0x194470848eb8d12)) (q (w 0x23de00388fa91db 0x2b2337c6c70cdd 0x27445740ad830a 0x1e3e002878e915f) (w 0x199a47dc41d1699 0x1a1c5c746678d9e 0x67600a819c8d9f 0x392480c6c71351)))))) (q (q (q (q (q (w 0x133c1ca40e58722 0x17b62f885ec872b 0x1b8a2f8c0971c31 0x19346a146e38d8e) (w 0x24260809022920f 0x1c52487c6572029 0x2740ad4715800e 0x245600a8f5c82b7)) (q (w 0x5e2388c09d0e21 0x1a1c07041798cb6 0x1b363668f9881c3 0x1c5a457c015115d) (w 0x1b1c355433f867e 0x1b1e3688f5e8d57 0xc0a085c10b121d 0x1a2c38a43038d0e))) (q (q (w 0x14d629a8ae88da3 0x199a38ac09d1229 0x33141f74667893e 0xc7c34c47179172) (w 0x22e61d48fc28d33 0x14cc29884f11f15 0x2f9c0c5490f88da 0x185c7c08610922b)) (q (w 0x1666cd85df00b2 0xdac2b98023091d 0x6b40df8f9c891f 0x34740e48d38923b) (w 0x24e60df8b16925b 0x221a49dc0590d9d 0x6a4506493f89e2 0xeae1dd83aa9283)))) (q (q (q (w 0x36044c88d970011 0x107428d494787ae 0x391c0748a129297 0x2744828175108e) (w 0x13a449e82f692b3 0x74442c843d04ca 0x43c11b88f510da 0x32a41cc80090046)) (q (w 0x5c4099866d090e 0x25c0b98563108e 0x9944cf8878927b 0x209c0c6856704d6) (w 0x51c3c488591a2a 0x244cc805500a6 0x158c423893d004a 0x3a40b881330cda))) (q (q (w 0x14da02ac09702e6 0x26ec68d841919ca 0x9ae2c4841d107e 0x13ac2788c8710f1) (w 0x20fe7db89468833 0x21bc3fb817b104e 0x25c47468612927b 0x19aa4b1c097145e)) (q (w 0x1702335c5bb0452 0x183433582370aca 0x157c24386c312c6 0x23022afc0971a4a) (w 0x33ba306c18d032e 0x21ba335c45f116e 0x369443a48d991b2 0x1b9e22f86e692c7))))) (q (q (q (q (w 0x5ca201c40310c9 0x1fa4b2c0fd0036 0xff427e407f83e2 0x27e24b6c52f0a66) (w 0x25be16780f501e6 0x106a23ac34b08e9 0x3a415049758c5e 0x1cc54f8a689307)) (q (w 0x1a8c56f49938a16 0x99439749958c22 0x26762bb8fae8e5f 0x10f4666811d08f5) (w 0x26ae10788fc9353 0x8f603a823d1c81 0x166e1c7860f0b35 0x26b64088e9d10ed))) (q (q (w 0x21d44388ccf10ed 0x140c72749af802a 0x14f24d8c5390a0e 0x166e0c289b10b36) (w 0x4cc09e898710c5 0x212421e8200930f 0x209a100c85b1052 0x142c57c876b16ea)) (q (w 0x19ea414c0150032 0x14e24d8c6b30d86 0x1a8467e48299052 0x83c10985391362) (w 0x17144c349b78b36 0x139427183990746 0x20963ef882489cb 0x8024c3c2090fbd)))) (q (q (q (w 0x2be43b584e50f3a 0x26c4350862d09d6 0x166c412843d130e 0x82429c850b0426) (w 0x37cc00a89b7041e 0x21b441489b7130e 0x253c1c2853c8403 0x14e42818201026e)) (q (w 0x1b0c32486b28403 0x21ac20389ae89cb 0x253a2cdc8750fee 0x140c10084e517f2) (w 0x624109820f0a72 0x84e7fb8e3e8403 0xa36097828d0251 0x139600a8ff70a59))) (q (q (w 0x359a296c1db040d 0x27fc39889a11462 0x261e066844a904b 0x169a4d7c2491e11) (w 0x21cc1d186c1147a 0x276c3ec49b7802a 0x5432b87e78fce 0x3edc00449bb813a)) (q (w 0x17940f58dba9393 0x1f8a2f2c6891dd6 0xcbc344818919fa 0x27400a87e69397) (w 0x9644dd86c48fcf 0x1a244e5820d061a 0x2e422f2c5e5065e 0x17962f289bb8d12)))))))) (q (q (q (q (q (q (q (w 0x272e722833d0a79 0x3a5a4e7c3971bcd 0x274e43a87f71da2 0x10f466589a70645) (w 0x236c2798e888647 0x1dc19f49a79582 0x3cc13149d583b2 0xeec1e185a684c7)) (q (w 0x6f40db85548777 0x2ea41e78ad6836f 0xf0e1a385f8837b 0xe041c188f30c0d) (w 0x20444d9886e8707 0x17e670288508aab 0x4c2479c49f11b5 0x25c11b8d15004e))) (q (q (w 0x23560ed88d48263 0x2744d9c0150e0d 0x10d420c84e293b3 0x23e4245845b0ee2) (w 0xfcc46483490732 0x27400a8a4d078e 0x7d220cc09306ce 0x319c30b82090456)) (q (w 0x25246b6851b0a92 0x177c1d6841707de 0x4b20fac343068e 0x18642ce81cd0396) (w 0xf9419f883b0456 0x364423864f0916 0x2446589d1088a 0x7440278be90832)))) (q (q (q (w 0xd24438806d002a 0x2b242e340d983ea 0x27444c8412d8d86 0x3640fa8349025a) (w 0x358400440d990d6 0x106406c805107ce 0x40443581f50692 0x36a407b871e81b3)) (q (w 0x4b65468ee31dae 0x21644c2899912a9 0x7d63ab83de839b 0xf9e2c2875d04a1) (w 0x27400a8b631ba1 0x167643983a30833 0x1a1c2ee8baf0d9d 0x10c1aa87408bbf))) (q (q (w 0xddc22184390f62 0x150c71f83df0776 0x1d541d186f9158a 0x23e43b886c1147a) (w 0x2ea40df8ebc8887 0x2c6c45741bf9afe 0x1b0c23683510832 0x4ea20cc54d0a92)) (q (w 0x152436183990b8e 0x5419f81d10a9a 0x15dc532446d90d6 0x2a7443745c78aea) (w 0x12238fc3f512c6 0x13ac33184950a46 0x28b443c86ab0c5e 0x17046cd85c90e3e))))) (q (q (q (q (w 0xfd42e38f8310e6 0x193c43b846d07b6 0x8e42a4841910da 0x1b0c19f895f03a2) (w 0x1b0446f875510d6 0x5404e88d10fa2 0x21ba024c1970a9a 0x1074768441991f6)) (q (w 0x15fc0b7446d883e 0x9945c182a48aff 0x1b4c27b80a88b8f 0x524133851d104e) (w 0x29ac4ac829f0266 0x1e42e38859124a 0x21ac024806d00ee 0x195c42381970c9e))) (q (q (w 0x1c1c39588f90ee2 0x27400a865310e2 0x26640748a1c8093 0x65c04e89590546) (w 0x1d44535865310e2 0x2a632b88470c9e 0x193c0ba810112b1 0x21d227bc65310e2)) (q (w 0x1dd42758f7b0832 0xedc1cc83f509ce 0xfcc1f887710f66 0xd9c47c86c1078e) (w 0x4cc0a789990292 0x276439580a909ee 0x193c43b809d002a 0x2a632988710436)))) (q (q (q (w 0x2a40468093196d 0x10662bb8f828153 0x237c1a7857b0aad 0x27400a86c10092) (w 0x21c40cb864f10ee 0x21ac32b88470ca6 0x13de04385c68093 0x21cc0ad865f1f05)) (q (w 0x3640b9451d90e2 0x10d4437848b06ba 0x21e44648a0b123e 0x2b2436189a31832) (w 0x2be44ff83d70436 0x147415280e91c8e 0x65c383872b1ab6 0x27400a86c111be))) (q (q (w 0x2a442c826510e2 0x21dc32b88470092 0x249206cc6530c9e 0x364768895f00da) (w 0x1cac6ad8e4709ee 0x12405488590e0e 0x193c04e8015032e 0x195c423865310e2)) (q (w 0x2a61d88d108093 0x8d206cc3031221 0x5f446d435d9a3e 0x3b4453f417d880a) (w 0x72c6d644f790ea 0x11da28ec2c3058a 0x146f5457b8ec6 0x197e00e8a088b8f)))))) (q (q (q (q (q (w 0x280a06ec2d501b9 0x2ad443a46ab942a 0x25238fc86f0fee 0x23c6c340958006) (w 0x72c2cf408f8006 0x3a8c2e047518ada 0x23ee03a86f891a3 0x358c64980230ef5)) (q (w 0xf1c1a449599abe 0x1654652868292bf 0x257e1b2895e93a3 0x9460783070589) (w 0xe5c4e787b7000a 0x3a1c44a43978d86 0x9470b8c12939f 0x69c54c87b70042))) (q (q (w 0x8b480249e18caa 0x1d3c6cf422d80da 0x82c7ab8f0a8e9f 0x225c109887c93cf) (w 0x280e09e88348427 0x264c23180611cc1 0x142c29d8b491a0e 0x13d421b8ac488c7)) (q (w 0x3abc6d94437813a 0x13d634581ef11a2 0x236c27683fd0e91 0x24cc80484a91582) (w 0x127c23c48f991f2 0x403c47e447986a2 0x8a46e143e787ce 0x8c00e88f49327)))) (q (q (q (w 0x281e16882a28047 0x1b12504c68b16c9 0xc0a508cda30aca 0x194415f43039ede) (w 0x190c2354a1385ba 0x404c2c481e088d7 0x285e14286f68c87 0x354a50ec0ff1aa9)) (q (w 0x3bca50fc3f300ae 0x15841f84a2f8b12 0xc0c2c24561846a 0x15862b086188607) (w 0x2b5c2c483e50ad5 0x182c2b7456b8c9a 0x186620a8ca08b0b 0x782518c20f185d))) (q (q (w 0x19342c48ad71e5a 0x28fe4cc8a80946b 0x8c47598a310619 0x9cc6e3430d834e) (w 0x1a2c18681a711ea 0x15d4116427383de 0x41c6e389be845b 0x7c45bd430d8dee)) (q (w 0x1f32186c6f7061a 0xe1430a88750752 0x2141a5836f0fee 0x16cc11a89bd00da) (w 0x24e40e58d8b10d6 0x33c175899b163e 0x353c6bd8009050a 0x5432d8c130f12))))) (q (q (q (q (w 0xc340d38655013a 0x181a2d9c11704e6 0x1b043d78755045a 0x8b611c84071e1a) (w 0x8b430ac09710d5 0x90c43a89398fee 0x79c4be82311dee 0x9bc67f82db0316)) (q (w 0x195404e8015000e 0x9cc1868859034e 0x3a624bec5b310ee 0x62416b88ed00fe) (w 0x21dc4be8279030e 0xc340d386550b66 0x90c49c45b384e6 0x3dfc0c58875137e))) (q (q (w 0x27400a826f1dee 0x9cc806830d10b2 0x303a476c83b0caa 0x20440d388ed01fe) (w 0x195441d82730b66 0xa1416c8de491db 0x20444768d370462 0x20ec18681a70b66)) (q (w 0x62c1378dc68b67 0x8b443548ed861a 0x1fdc13a80d315ca 0x90c67f827910ea) (w 0x26fc4768189048a 0x21640d3809d002a 0x1954139900d061a 0x9bc5aa8c0e845b)))) (q (q (q (w 0x403411681f11efe 0xc3413981a70caa 0x37444ff8df0845b 0x26f41a58af915fa) (w 0x2c7c0e5886b0a82 0x1b47f4818b15ca 0x9d414281d103ce 0x8b469b8231046a)) (q (w 0x216418682590b66 0x195404e801504e6 0xf7a0e5c83b034e 0x72c439886b0746) (w 0x25c41d8a990696 0x27400a86c10eaa 0x20ec0e5854b00da 0x69c55988e683cf))) (q (q (w 0x1254473422d9532 0x8b46af886d07f6 0x2a641a5809d002a 0x20ec0d381cb0a96) (w 0x24143db422d81d2 0x167c307826f9516 0x14c02b8c0f045a 0x28347bf8003000e)) (q (w 0x195457881e7046a 0x72c2a58913034e 0x3e8c6f641e79076 0xc146d6851d1ce2) (w 0x79c0f1830705f2 0x152c48981a70caa 0x21e20f3c83b0396 0x204467884a505d2))))))) (q (q (q (q (q (q (w 0xb5443680c910ee 0x36f4704800905ae 0x2a82116c2c703da 0x3e60fd800901f2) (w 0x15c307804f04dd 0x244c3a880f91cae 0x3acc0128b1f045a 0x2a641a581e70dee)) (q (w 0x20ec0d381cb0a96 0x395c5bd426f8caa 0x1bdc0d382d71efe 0x152c0f38eb3163e) (w 0x9ba139c83b0396 0x8b413980f900a6 0x1bdc7598025163e 0x2a641a581a703ce))) (q (q (w 0x3e641d81cb0a96 0x20ec07c808b137d 0x72c2a5870d16f2 0x1f320f3c83b01f2) (w 0x21d43fb86150e9e 0xa140c58ef70486 0x8e40f38d550dee 0x26fc118892d00da)) (q (w 0x2a642ba834b01f2 0x195400a854b1226 0x3e60e5883b034e 0x2b1c275853910dd) (w 0x10f443c83a3158a 0x27400a86c50d12 0x72e4358655092a 0x26640e58b9b1c1d)))) (q (q (q (w 0x1d8c439886d0006 0x4f441341cb8eb2 0x3d8c2728eef03cf 0xc3db818d044e) (w 0x1c1c4b0886d0a96 0x21cc0ed809d002a 0x90e7688902845b 0x19540e5822d10b1)) (q (w 0x10ec31541cb81f2 0x1e9c369874304c2 0x17f42ed8bb90f4a 0x10400882050376) (w 0x3a0c1138d6f06f6 0x1b0446f870712c2 0x10041df8af913fe 0x27447140118a86))) (q (q (w 0x98611c8f2c845b 0x135a137c3a91bfd 0x1a1c2ee8be5155e 0x38fc3b5872284e7) (w 0x3c5c26e835884eb 0xa1631782650fba 0x25ca16ac24b1d8d 0x3512174c4ed09de)) (q (w 0xbe60a483310d12 0x15b2182c0fd01c9 0x7445b2430d8c9a 0x205c078880a86f7) (w 0xd347ea8bf28753 0xd344a78fbc87f7 0xd2c23444019cbe 0xcee19d848c8877))))) (q (q (q (q (w 0xc32234c41d07dd 0x3d0226bc64d1eb6 0x2092276ccdb1e86 0x12ec70744ef89d6) (w 0x101c11e451d892a 0x8cc537818a847b 0x16ce0f7868b1a12 0x21e4439897510e9)) (q (w 0xd7e283835e8bb7 0x21d20dac0150369 0x2e1c1ed45598ab2 0xabe12282ae8c2b) (w 0x3ae237bc0151305 0x21b2383c7f300ea 0x1a1c6c4470d821e 0x5429947438d86))) (q (q (w 0x14be00a852e8a67 0x198a334c0150cd1 0x543324663802a 0x181600a86048ccb) (w 0x1a722ffc0150bfd 0x54300469d802a 0x14c600a85308c03 0x1a6a295c0150a55)) (q (w 0x54303469b802a 0xa8600a82a08c0f 0x235a3a7c01515fd 0x542c14751802a) (w 0x1b0600a86c08b07 0x1d7a3d2c0151589 0x543f5475f802a 0x1fae00a8f0c8f4f)))) (q (q (q (w 0x325a412c01511b5 0x5471848d7802a 0x238600a88e091b7 0x367a471c0151869) (w 0x5446948e7802a 0x23b600a8aac91a7 0x3c1a3bfc0150efd 0x5478f492d802a)) (q (w 0x60600a81809273 0x35ba4bac015176d 0x542eb497d802a 0x81e00a82068baf) (w 0x25a228ac0150a29 0x5428b4969802a 0x147e00a851e8a2f 0x23ba4c1c0151e2d))) (q (q (w 0x543f748ef802a 0x26f600a89ec8fdf 0x2023bcc0150ef1 0x5419f4081802a) (w 0x1c4600a8710867f 0xdf208cc0150231 0x5439f437d802a 0x182600a86088e7f)) (q (w 0xeca338c0150ce1 0x542df43b3802a 0x1f9600a87e48b7f 0xd62487c015121d) (w 0x5445c4359802a 0x1a6600a86989173 0x26724d3c015134d 0x5480f499d802a)))))) (q (q (q (q (q (w 0x14a600a852893db 0xe0a4b6c01512d9 0x544ea4383802a 0x14b600a852c93ab) (w 0x110a109c0150425 0x541b14443802a 0x23e600a88f886c7 0x10da0bec01502f9)) (q (w 0x544794437802a 0x4600a801091e7 0xa12137c01504dd 0x22cc7b24015802a) (w 0x32c062812a850b 0x130c19d40c5854e 0x19443fc86bf020a 0x31413c410585ba))) (q (q (w 0x51446c40c58156 0xa9e0b9816f010e 0x1a1219dc0910e6d 0x13cc44d46bf926e) (w 0x1fc63f888708e6f 0x14123fccf7b1c7d 0x13c41604505813a 0x27427d82749463)) (q (w 0x2936317866484eb 0xbd2527c6bf0549 0x4f427d8321125a 0xbd44da882685eb) (w 0x1c8c3ed87710e62 0x21646f984ad0cee 0x24b643988791c1a 0x25060048dc71281)))) (q (q (q (w 0x209a528c4050581 0x12b43ed82f513d6 0x1c8c39886770ee2 0x24b44a08e0d10b2) (w 0x383443c8df310e6 0x250680087d6925b 0x24cc56783d510dd 0x1cbc24a873510ee)) (q (w 0x209c132848d0fae 0x21e40b7814501a2 0x27bc3298e0d10b2 0x260a39ac9ef1bb2) (w 0x4cc0a388270642 0x29567068859131a 0x26d4099899f104d 0x99452a80e912f2))) (q (q (w 0x634706885910f2 0x1cd649687350f12 0xc04581f11a29 0x25e6528886a925b) (w 0x209a4c6c1471319 0x1afc6ad499f85ea 0x2a1c1d9884894a3 0x21243a58d5694ab)) (q (w 0x29540d883b3046a 0x214400185c9030e 0x11a4279884c8363 0x21b41d988490232) (w 0x214400c813d0362 0x6c62e488451046 0x3ba21cbc1a7072d 0x2204411c6c10a86))))) (q (q (q (q (w 0xeca428c09d10fe 0x21440e885c9013a 0x21462e481d10b6a 0x2956361814b1611) (w 0x21462da885110e5 0xe5e0d38e09072d 0x1b0c6bf8229145d 0x1b0c4c9856c8453)) (q (w 0x37e06f81669327 0x19a20b3c04f1505 0x8bc43b87b70bf6 0x31c06081750d86) (w 0xc1c1738e47052a 0xc2418086c315a2 0x371411787b68603 0x1a1446283011c1a))) (q (q (w 0xe5c11483470c8a 0x2b440048575060e 0x163472686c30c16 0x21442a581f91326) (w 0x7ec34485f30bde 0x1a410685b502ce 0x7ec0fc8307072e 0x8342da885102ce)) (q (w 0xfbc04b81f880d3 0x17cc20b83cb0a36 0x59e034820d0b6a 0x13cc24f8dc90fc9) (w 0xc0643b882710de 0x6c43b28ef90c11 0x125426482c7199a 0x236418080371de2)))) (q (q (q (w 0x69c570886d01be 0x1a941eb81d1150e 0x1c2f3869f0d46 0x1c5c4a5804b00a6) (w 0xfcc1a5842107ea 0x395c0c68e8d009e 0x7ec034851b0e96 0x8340b3868903ee)) (q (w 0x395c0c688af0b6a 0x146c1f9874b0696 0x7ec0fb8e8d009e 0x8342da81670d12) (w 0x146c0fd404b80d2 0x39f42f783cf0d12 0x16d410680690096 0x226c78788348097))) (q (q (w 0x1a1c3448e2a81bf 0x6c62bb8e8282cf 0x1ae20fbc0ff1425 0x3e0c422420d916e) (w 0x56a180c86310c2 0x3eca183c84704ca 0x3e0c42343099726 0x27b21cbc87110e6)) (q (w 0x141c26943cb84ca 0x105e09e8118879f 0x134e1a483d11689 0x21b428dc6791995) (w 0x16d667b86b88b1b 0x24c424580c71c25 0x253c28183850722 0x31e08088b700e6))))))))) (q (q (q (q (q (q (q (q (w 0x119e1a38467024d 0x360a2f7cf050011 0xb022f9cf2519e6 0x40622fdc85f1bf2) (w 0x17a46cc460987ea 0x20ec03a84228c17 0x316203ac239048a 0x21743a8469f885a)) (q (w 0x1a8e150826510ce 0x462352c6891ec1 0x1ae40af84eb0266 0x934107821111b2) (w 0x57e43685e917a2 0x23f45258335191d 0x31ea3a5c3450bd2 0xd2472a88d9084e))) (q (q (w 0x1d962f481890c92 0x11bc422c26506b1 0x21dc3a886a310ba 0x1a8e1a6809d10da) (w 0x184c2ba8dd71379 0x17a4126809d10da 0x17a472a88d910ee 0x2146351862d069a)) (q (w 0x10f435587a510fd 0x324c2118acd113e 0x13ac0ae817100da 0x83c46c883b0d72) (w 0x57c11c824d048a 0x1d2c3618bd1179e 0x1a8c3168851068a 0x21b42f48185069a)))) (q (q (q (w 0x1ae20aec09d052e 0xe4c1c688fd132a 0x28ec2f48e55066a 0x26ac30d415f8312) (w 0xf3c1a48393132a 0xe362f488b708be 0x83c30985751379 0x28ec43b838d0d72)) (q (w 0x17a40c4815d092a 0xcbc3f1415d813a 0x156c362438d8312 0x82c6fd87330b82) (w 0x57434388fd041e 0xd220aec5e9071a 0x259448443938a0e 0x2324095812f08ba))) (q (q (w 0x10b42aa8c1b0202 0x23641d78d3d084e 0xb9410783350bd2 0xa5c1fd81850312) (w 0xb961fd815c8257 0x14345da8bcf1785 0x2364627815f02d2 0x17a40c4824d0422)) (q (w 0x246c980ac82d3 0x6140c489090212 0x3a942478e21015b 0x1ae451d845b016a) (w 0x2ccc05640b58312 0x116446c848f091a 0x1d9405a850d07a6 0x1a1c5e887330a96))))) (q (q (q (q (w 0x17a447e81691e46 0x2d636188fc815b 0x57409582e5015a 0x2d41fd80ac82bb) (w 0x5fc7bd8322815b 0x45c04d8f71039a 0x25bc37e8fa911b2 0xb3c165849f0e06)) (q (w 0x7fc004803b10ee 0x21bc056886d14d6 0xe8c46b40b582ba 0x18443988271ef6) (w 0x21ac41d81fd0432 0x9341d7812d0606 0x260442c80070bd2 0x58a030c15d14d6))) (q (q (w 0x35c0a28065024e 0x29ac163806111b2 0x1ae2030c15d10de 0x4062032c5e91ed2) (w 0x2ed45e5886b080a 0x3ddc193806509d6 0x216438181830e72 0x5ec17c82cf0596)) (q (w 0x1a3c3fb88d910ee 0x2b4436809d03fe 0x39dc0ae800b10de 0x5745358061016a) (w 0x16c54182188017 0x16e2f4824d00fa 0x3a443b849f0a35 0x2b4436809d0016)))) (q (q (q (w 0x574535840110de 0x34f47bd86088017 0x17a4200887710de 0x574535809d066a) (w 0x2e005812b10da 0x1642030cfeb104d 0x15241328983160a 0x20ec4d986eb10b2)) (q (w 0xc5c04e88d91dae 0xcbc10583351eae 0x3c6478940658016 0x1960058065015b) (w 0x260405ace770011 0x21b446486ae81af 0x186647886f00c2 0x18c03081030d71))) (q (q (w 0x35c42c81fd0432 0x1c8c3b5812d00b6 0xebc5d48555013a 0x19446c824d0606) (w 0x1a7a02dc5e90016 0x1862f481210b26 0x2406bcda91075 0x594099814713da)) (q (w 0x39d451241039a66 0xd645fb8de08243 0x18b4090807510e2 0x13242c980371362) (w 0x20443fb850f176a 0xbe442c82651fc2 0x19404e805b00c2 0x2ea203ac00b0bd2)))))) (q (q (q (q (q (w 0x21cc18381030422 0x1d435c8c3f0c5a 0x3f8442c881104ca 0x18417c85e9052e) (w 0x21bc005806500b6 0x38d2005c00b015a 0x1ae431f890d0b6a 0x16e19a85e90a16)) (q (w 0x217c44b88d51129 0x1d0c4d9882512c2 0xfd411c82451076 0x125433985b515c6) (w 0x2740058185052e 0x17a435286b90c7e 0x1b0c5fa8a5480c3 0x218c2df886080cb))) (q (q (w 0x194436836304ca 0x3af2032c3f507ae 0x1d60c28ba9048a 0x21b441d8d670601) (w 0x276c52a82450aea 0x366430b86110faa 0xf5c03a80650d0a 0x18fc2a58061006e)) (q (w 0x1ae44638c3f0c5a 0x17a404e82970d4a 0x2ed2030c05b066a 0x21b2032c0610c16) (w 0x9bc3e3834b026e 0xb043aa8897112a 0x13ac2a485df0d82 0x2b601b83d70a1a)))) (q (q (q (w 0x3cbc0d680031749 0x914350854b159a 0x19345938075176a 0x1941fa80ad1752) (w 0x61414b803707ae 0x16c04e85e90016 0x1ca41d4406580c2 0x132443686850bc6)) (q (w 0x143c0328495183a 0x27402d806109d6 0x1a1c0af405b8016 0x18602d833511fa) (w 0x152c5da8bcf1789 0xcd447e86c30d0e 0x29aa032c5e900b6 0x99404e82a11766))) (q (q (w 0x2b6246885901d2 0xe3421e884510b1 0x1ae402d862d013a 0x40e2f4833500ca) (w 0xe3408180ad10d9 0x116c03088fd0d86 0x1ae402d81890c92 0x1862f4833500ca)) (q (w 0x21cc42c88d510e1 0x20ec11c89b312c2 0x2740308a5f0e66 0x17a41c688fd0d0e) (w 0x20d202dc05b066a 0xb0447980618e6e 0x216409e83ca80cb 0x2b6122883b104e))))) (q (q (q (q (w 0x6342b9834b04dd 0x27437b816e8207 0x8c40c68a508243 0xbdc41d81d1048a) (w 0x27409081330796 0x486132868710e6 0x27409087310e45 0x21b2090c2971c8e)) (q (w 0x17ec08188d307f6 0x185c30983f50aea 0x17a442d80ad0e66 0x21cc2a586c3013a) (w 0x219c005805b0d0e 0x2b63448121101e 0x2b438e8df91731 0x16c005812110ce))) (q (q (w 0x2162056c689013a 0x24e443741038d12 0x16c00588270802 0x26ca005c103015a) (w 0x91441d83cb1e62 0x2a056c09d0472 0x40c056861707ea 0x2e34388730bd2)) (q (w 0x1fc2056c68710e5 0x2741eb86c1147a 0xdc339820c8207 0x1dcc4f381d10206) (w 0x152c0058075030a 0x185c05682970d0e 0x3e0a081c5e90c26 0xf2c342882f0faa)))) (q (q (q (w 0x184c2ba81031076 0x2c03a809d00b6 0xa5c2f486870a96 0x65c4be4103815a) (w 0x20ec1e581db105e 0x16c0818239048a 0x152c0058075013a 0x2b414b85e90d0e)) (q (w 0x1d32005c68910b2 0x2b607086cf07ae 0x386439837b0f61 0x38401b88b70c21) (w 0x36c41d83970aea 0x21cc1978d190a86 0x62414b80ad10b2 0x1f542a4800b0bd2))) (q (q (w 0x2743608a3d0d0a 0x17a41c68858815b 0x36c056887081b7 0x1acc3168306815b) (w 0x260c0e88317145a 0x17a414b813d0e7e 0x209c05685490016 0x2f1c03a40ad80b6)) (q (w 0x17a435988fd0c5a 0xc5c0f389a081b7 0x16c14b826501b6 0x26cc37580ad0016) (w 0x36e04e868513b6 0x36435b8429191d 0x162459a8f570a96 0x216206cc5e900ea))))))) (q (q (q (q (q (q (w 0x2b406c838d01b6 0x2c02d85e9052e 0x16e49985308017 0x2b64358f630b39) (w 0x1b3206cc4090a55 0x47c28d40db893e 0x9fc35f8019141e 0x38600c886d052e)) (q (w 0x1634285902710d9 0x306c2c541038032 0x1f843d2887510e6 0x3dc4004411f90d6) (w 0xd2408f8fb7054e 0x46c4378fe1087a 0x384423810301d2 0x21b440888590032))) (q (q (w 0x142c275850d0a1e 0x27ac184401985f2 0x20444378fe101c3 0x6600c850b0207) (w 0x1e944388eeb10e5 0x46e21e809d0f4e 0x13ac08d8cb310d5 0x46c13f851a8237)) (q (w 0x12541c38a9310da 0x5dc3fb8f3b1a0e 0x2744138811129e 0x642aa85070a06) (w 0x46e078851a8033 0x233c5f08b4b02e1 0x2208fc14f152e 0x140c1c9891b060a)))) (q (q (q (w 0x372c13b811e8243 0x1a244c08121029e 0x219208fc8d90032 0xa843d782650c0a) (w 0x172441d8ed1095a 0x49e4eb86b30f12 0x4cc7688c0906f9 0x26cc08c883b12c2)) (q (w 0x1b0c34381670ae2 0x49c07480e48257 0x49e19b83f5000e 0x4de07b89c702dd) (w 0x192409581270242 0x714155886d108e 0xb1c16c81c105c2 0xe145ff811f018e))) (q (q (w 0x246c72f8035071e 0x13ac0c58393099a 0xd646c85030032 0x13ac42c8417104d) (w 0x246c063886d013a 0x6446c85030726 0x1a241958b10818f 0x3f407b8009018e)) (q (w 0x133448d8391051a 0x140c00c80350726 0x7a470a403591b2 0x17944c087df01ca) (w 0x22063c91b0312 0xc1208fc189026e 0x99442c4121800a 0x3a407f88470542))))) (q (q (q (q (w 0x48408f800701ca 0x2ffc16382ab018e 0xe4c266891b0722 0x140c00c80350312) (w 0x2d4459403591b2 0x19542b840b58436 0xa143e6855110e2 0x6d44b087570aea)) (q (w 0x3b4404e89b30cee 0x1fdc203883b0bee 0x371c00f802100da 0x3892063c9910106) (w 0x7442e483990b8a 0x88c30283db15aa 0x25843d787570aea 0x26cc2568677036a))) (q (q (w 0x274423842310e2 0x3b4400f802100da 0x101c6e3883b0bee 0x31c4c880830fee) (w 0x18143458d68803f 0x12b443887af0396 0x27451f886d1172 0x2a92063c40707ae)) (q (w 0x6342e485a515aa 0xa14111860507b6 0x25843d787570aea 0x26cc2568677036a) (w 0x20ec2fb8ed1013a 0x13c03e87f7080e 0x371c00f800900a2 0x21c2072c06d1322)))) (q (q (q (w 0x31c42380e50846 0x14402787f71da2 0x20ec00f800900fa 0x1b42fb8dc71322) (w 0xc546a7816e803f 0x1c0028689018f 0x2ec2072c01f029a 0x20ec43681dd086e)) (q (w 0x16ac3fb808514b6 0xf7c20383ff07f2 0x1b41d186f90b96 0x19dc3ab801f0172) (w 0x47e04e86c1147a 0x47c439868b018d 0x1c00280e510f2 0x18f2072c01f029a))) (q (q (w 0x4fc314877f0506 0x27ac004411f84d2 0x49e0a0873e8243 0x111a095ce630315) (w 0xa6c1ac413788ae 0x10f428d862f157e 0x5764068821103e 0x5760ae811b108d)) (q (w 0x205c40784f3082d 0x7bc2a5415f9012 0x59e04e84ac82cb 0x2a5a0b4c52f0eee) (w 0x6a46e9417b829e 0x152a0d6c0050316 0x16c3e141cb91ea 0x2440d4823680b7)))))) (q (q (q (q (q (w 0x77604e8824839b 0x1c4c593828f0315 0x21ba0fec249048a 0x7fe408843d16fe) (w 0x82e3ac8763108e 0x22106c8150a35 0x8bc4184211839a 0x3e24134c14d1a76)) (q (w 0x6a4344817b0012 0x21d2146c9bb033e 0x3db4124886b01ca 0x25c0f786891a76) (w 0x7bc47a81cd0012 0x26ec344817b1316 0x53406340e5851a 0x1a240bd822b1b7e))) (q (q (w 0xfd449540c78122 0x21cc1d988db0b92 0x22147c86b0fee 0x1a24187829b84e2) (w 0x2444c442a78656 0x8c40e8828e8557 0x25c042806d018e 0x11d2063c9bb013a)) (q (w 0x389425288ed0c42 0x4ac72388110e2a 0x3a446287291006 0xcac17f81750d0a) (w 0x274326868902f6 0xa3411b80e51376 0xa3e1b68cec8257 0xa9c35980250b09)))) (q (q (q (w 0x1a240ba830f0512 0x4cc27242a78a96 0xa9e04e82a705b3 0x269414482d9061d) (w 0x5ec095828f054e 0x31c11a809d0d12 0x21b4146864d01ca 0x4ae32688771376)) (q (w 0x15bc30781c90679 0x3ba0e4c9dd06d2 0xa2673d834b0cf2 0x26240a6817501d2) (w 0x8dc11a812b0392 0xa34072854b018e 0x5ec4bb864d013a 0x1a2441d89bb10da))) (q (q (w 0x294c0d481c8818f 0x19342a5866d0012 0x396361865502f6 0x15a42b2855f09e9) (w 0x25c0f788f5039a 0x22072c0e50caa 0xaec33b412b8cda 0x3a404e828882f7)) (q (w 0x5340ba80070bb2 0x2c920e4c86d012e 0x7247ee851102ca 0x265c6a240e581ca) (w 0x7bc2a587b70d86 0x24406380e50462 0x266418841658116 0x34320e4c0910d86))))) (q (q (q (q (w 0x1edc2a58009029a 0x3940b2822b0392 0x5960458091018e 0x3943db8bc90a95) (w 0x5845f041c98122 0x1b0c32a8999062a 0x58604880c70392 0x15d433289811c8d)) (q (w 0x1a1431789f5118a 0xaac18b88790bb6 0x1edc3268877013a 0x7bc115854b13c2) (w 0x31c072816502c2 0x34240c541618122 0x22c04886c3132e 0xc2a0b2c22f033e))) (q (q (w 0x22c04889970536 0x3a428d41c9845e 0x125409b800901aa 0xa4443689970cfe) (w 0xa2c1498287013a 0x21e415a882681ab 0x27406a8877026f 0x62c0e483170652)) (q (w 0x22c0b0819f02ca 0x2206ac0c70122 0x8420b0ce471b8a 0x5960a6814f05fe) (w 0x176c43b41c982e2 0x8c64cb81708457 0x842020c04112dd 0x7bc47a876d04d2)))) (q (q (q (w 0xa8c42a42118d16 0x1a1446289370cca 0x19141a28b230aea 0xb9c36182950c5a) (w 0x371413482710182 0x39bc0b080e90012 0x634108854b013a 0x8320b0ce1d0352)) (q (w 0x7b404e886d0ffa 0x3fec4e5420d846e 0x1254077834b0ade 0x21b434287290a36) (w 0x8442a5809d041a 0x5cc0748235030e 0x94004416182c2 0x7b436181730ea6))) (q (q (w 0x398c521856f1a3a 0x152c0b0818b033e 0x35407281c90422 0x945464161818e) (w 0x35fc3db857304ae 0x1f3c32680e5046a 0x1aec613419f8a96 0x8c20e4c64d017a)) (q (w 0x67e0cf81a91c3a 0x8440c581651a11 0x67c34581ef0466 0x59606a80c702c2) (w 0x5940d381cb13c1 0x20ec06380e501aa 0x35653c8878818f 0xd62072c4fb01f5)))))))) (q (q (q (q (q (q (q (w 0x10f44c181190d2a 0x25ac39140fb84ca 0x172c411416594ce 0x6a625e8bb2833f) (w 0x19a2089c1130b8d 0x261a0e5c47712ba 0x3f3c45841ed890a 0x21bc479887683df)) (q (w 0x35606a8858841b 0x95a108ca1f046d 0x1df457a4231a01a 0x37c433423394fe) (w 0xedc0468ca681bf 0x261c26d8bc1068e 0x43c4a983f284d3 0x33413481ed0896))) (q (q (w 0x8ce209823283db 0x352202ccc1900b1 0x9a64be89b30e0e 0x2fb20aec09d02b9) (w 0x9c61a383431a0a 0x1c9c36983191e35 0xf2c1328139026a 0x281a09cc18f032a)) (q (w 0x744103418f81e2 0xa2630a83dc850f 0x194416b8e590579 0x7b43b0428b8312) (w 0x327c60e828d9666 0x328c64f8bbc851f 0x2912148c28d0bba 0x12ec1464293979e)))) (q (q (q (w 0xa6e30c8a92852b 0xa9e14688b71291 0xa2e145882d0315 0x383a155c6a90a6d) (w 0x18b460b42b58942 0xaee1ac82a10a36 0x1c6216cc68b0a95 0xb862d0809d08fe)) (q (w 0xb966c08f851f65 0x178a173c4e510d9 0x2af45494301895e 0x1e403b86d2860b) (w 0x9f4141836280ef 0x9f62ef8a3280f3 0xa0e32882db1a7d 0x28b2184ce0d1075))) (q (q (w 0x1a24110430f83e6 0x13a401f87668443 0xfe56584b107be 0x14ca191c9cf1115) (w 0xcd6202832f8942 0xcde28083210dc5 0x24ea19ec4971595 0x36b470d427d84fa)) (q (w 0x27415043458316 0xdb604e87228543 0x2de1fa8239016d 0x24a4484838b0915) (w 0x27408c437b897a 0xdf604e851a8233 0x63e04e8197031d 0x8921c3c44f1539))))) (q (q (q (q (w 0x2741114225813a 0x89e04e82268447 0xa7a151c09d0545 0x274152429f813a) (w 0xe2e04e8ac6854b 0x1e521c6c09d157d 0x2743a7438f813a 0xe4e04e87508723)) (q (w 0x1b021d4c09d0d09 0x2743d343af813a 0xf3e04e89e88767 0x238a1e9c09d11c1) (w 0x27416043df813a 0xfe604e87dc8583 0x3b121ffc09d1db1 0x2745c44409813a))) (q (q (w 0x10a604e89c0884f 0x25f2216c09d12e9 0x2743664437813a 0x112e04e88ee888f) (w 0x1b1a227c09d1379 0x2747a44457813a 0x116e04e901888b3 0x106a22ec09d0ce1)) (q (w 0x274364441b813a 0xd6604e835888bf 0x269a23ac09d1171 0x2744db4477813a) (w 0x123e04e8528890b 0x3e9a131c09d04c5 0x27410944ad813a 0x110e04e84428427)))) (q (q (q (w 0x23e21b1c09d06c5 0x2740da44b1813a 0x5f604e817c836b 0x52266c09d0edd) (w 0x2740084015813a 0x9be04e826e8023 0x23ca142c09d0509 0x2742ed44db813a)) (q (w 0x4de04e813689cb 0x832032c09d00c9 0x274134420d813a 0x36e04e80da84d3) (w 0x67a274c09d12f1 0x27433a419f813a 0x5ee04e817a89eb 0x105a281c09d1461))) (q (q (w 0x2740b24417813a 0x57e04e815e82cb 0x2802283c09d1045 0x274527450d813a) (w 0x8ae04e822a8a1f 0x3ea08dc09d0235 0x27415d40fb813a 0xb9e04e82e68577)) (q (w 0x1e2180c09d0601 0x193c5674079813a 0x14463268d7e813b 0x246228dc6c30a8d) (w 0x194c60a45298d0e 0x6fe32681be8a57 0xd12299cf451e25 0x10743d043458d12)))))) (q (q (q (q (q (w 0x6ce48e81b28a8f 0xaba13ec68704f9 0xa5c39a42af9422 0x58670681608abf) (w 0x30421f3c68707cd 0x260c42345658caa 0xfd4160456990b2 0x16164b089d88ae3)) (q (w 0x1d622c5c9ff06d9 0x2f5c4e1458d8eae 0x220c4484591888e 0x39fc1ec883b0732) (w 0x153420285490b1a 0x47a2c9c89306a2 0x11bc5e983410f92 0x168c4ed849d092e))) (q (q (w 0xe6c1d484db03ba 0x164c434858d07b2 0x47e4498351080a 0x5ec5ae8e0707b1) (w 0xd4408f89690b1a 0x168a08fc4051126 0x3cc2388bd3077a 0x1d64310857a8683)) (q (w 0xb44078848f0542 0xb46086870e8543 0xbca1cdc3a71961 0x21ca021c2f10086) (w 0x361400443a79546 0x20cc531812a88df 0x11c66d4857e8257 0x1452247c0f71519)))) (q (q (q (w 0x44283451589e2 0x15fe07487908af7 0x1d622c6c5c90a0d 0x27620fac35103ea) (w 0x153c31345938e56 0x6f460e8b268a9f 0x16d650b8d548b4b 0xfa22dfc49502d1)) (q (w 0x13e417b43e9849e 0x13e609b887685ef 0x356a2ecc4f107f1 0x3f5418245938b26) (w 0x23fc5a2430586c2 0x7643dc44b38966 0x1bac179820703a6 0x1cbc41345db93b2))) (q (q (w 0x143e6be850e8bbf 0x283a2c9c1970b25 0x1c22123c38d048e 0x18bc33145e39c16) (w 0x20ec024872c8bf7 0x5dc41346058122 0x18140b941778fee 0x283441d4605821e)) (q (w 0x8dc0e28f7e8c13 0x194c55b41c5846a 0x8d40248a74846b 0x8d6347883b0c0a) (w 0x181409480331211 0x8d406a40338202 0x4cc08083cb1306 0x4a641d815101a2))))) (q (q (q (q (w 0x25841ee80b70449 0x18c3ac89d90eae 0x68c092834b0316 0x2a543c784d9031a) (w 0x211c32b888f1cb6 0x2a3441d88590252 0x130c435806d0202 0xcc26088c9096e)) (q (w 0x54406180d1010e 0x4040b9855511b2 0x1554080816f0aaa 0xcc03e81728067) (w 0xce2aa88d90202 0xca031c4950519 0x181435340b781c2 0x2cc0e38038824b))) (q (q (w 0x18140904039815e 0x30e40808124815f 0x3b42019c033016e 0x3412059c2390c2e) (w 0x2de549853917ea 0x4040d4890b154d 0x4a60bb8810824b 0x2a4c29c80b7024a)) (q (w 0x51c02f84b2824b 0x27ac29f8009097a 0x4a202fc6050a12 0x6a629e8177897a) (w 0x17e0d4805f1539 0x6a64918bf30771 0x6a428480490249 0x20cc6cb883b008e)))) (q (q (q (w 0x17c05789b5028e 0x122c1f2837a815f 0x1340a880d10186 0x4a4080892502de) (w 0x181402f80af02ee 0x3b5c41d405f8066 0x21dc27a8878815f 0x23fc061c859104e)) (q (w 0x12ec1c3853b09d6 0x408424641258a7a 0x341c0048109088a 0x2a4c215841f0c0a) (w 0x17c0198125084a 0x5de0f38568824b 0x370477780d510b2 0x10945498361000e))) (q (q (w 0x6a6019805f024a 0x12e4549805d0071 0x1f43028fe50a7a 0xcc02f81250352) (w 0xe6044883a8067 0x341a02ec24b1075 0x7c43a405f88ce 0xcc52d814f02e2)) (q (w 0x181465b8032824b 0x2a72092c1250353 0x2f8413886c3016e 0x13c08081110252) (w 0x53c4aa817102de 0xcc52d81250352 0x15540808a5c816f 0x49605b80330c0a))))))) (q (q (q (q (q (w 0x2dc0928fe30205 0x1dc36d40338066 0x2de1b589c480ef 0x258c22b8bd707b9) (w 0x1d5c019886f10d6 0x11f424941038eb2 0x80c34e41258922 0x17fc30081830a4e)) (q (w 0x18e42e982990e8e 0x116c34885fe8353 0xb2c33181a9081e 0x25ac3d787d1059e) (w 0x127c1b68167089e 0x1ab434d88aa8353 0x71e18b84eb0c5a 0x20ea0a8c0f702a1))) (q (q (w 0x2b7422742038cda 0x2fec591423583ba 0x916122883a846f 0xa920f1c1e31075) (w 0x92e0cb8f550c46 0x9c642483b3109d 0x21a214cc5b31075 0x1d140c5436b8a2a)) (q (w 0x94c38582e886f7 0x7743b18ccd06ee 0x9c2129c75902d2 0xdac42f411b8236) (w 0xba6689883a84e3 0xb521b5caf11f8d 0x103c0ee42d58b12 0xee60e28d54870f)))) (q (q (q (w 0x28720d4c5770351 0x133443543e585ba 0x69c2da83b8881f 0x191c0c382508773) (w 0x23f418186bd14b2 0xd3220fc5dd0d0e 0x109634385bd1946 0xa445f28c95054d)) (q (w 0x21b2148c687051a 0x1b4286406380c6 0xa9e6f383f1031a 0x127c215c28d10d9) (w 0xd9414d4467892a 0x1b842d1429b851a 0xfdc27f853088fb 0xdae1b5883a87ef))) (q (q (w 0x2832249c44d0fed 0x25b2259c9bf00ae 0x30dc1de44b78b46 0x129c4b643bd878a) (w 0xf161fb85190e92 0x19540d38ee70011 0xd761ae883a8973 0x20ea25ecebf0b2d)) (q (w 0x152413e44c18b8e 0x44e32b811289b3 0xb1c2c844f582f2 0x255c7f48b19031a) (w 0x142632b811314ea 0x23c228ac68715d9 0x14663d784a70956 0x201a108c2111075))))) (q (q (w 0x12ac2eb4527823e 0x13c4281838f094e 0x16a2253c1670fb6 0xc1a29fc1d70ba2) (w 0x1f94330886d09ea 0x59c3bb885902d2 0x1646372886a89eb 0x177448883891489)) (q (w 0x25604a883a8713 0x109a2d1c495071d 0x14660b384570a32 0x1a722d4c7911145) (w 0x2792273c4e71ad6 0x1aec56b871303fa 0x162432681e10c86 0x3c3)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(5,139104395567159),(8,307042076919425948391274004518),(10,563016477901807671),(11,76473745654671270729228504),(12,139103053217825),(15,102814136262769),(17,1058448728514551943),(20,1121531562246471833),(25,1761313),(26,1139532212229767201),(27,1139547611097399374),(28,113809185431598),(31,31608697295080418883561655862828633407093441970182),(32,2454386986278150071790719528525839),(33,1414163272303001611),(36,16577650735),(37,16846266539),(42,15772278959),(44,9224457533572756644020),(45,1670888794243072032),(46,132503030603822),(47,68010231755556958158110865),(48,1117015863360159837),(49,127007485272150),(50,74961665660066904733777952),(52,138004615774379),(56,826976288808729852949821980689),(57,139103322177693),(58,75264524664630714949877933),(59,23878203610465966420541455),(60,5838970933),(63,72544219934816898037104779),(64,9150666050926625734753),(71,8486434621845811880075),(74,8634008573885799260206),(78,1121520016703504534),(84,1058459725174530187),(85,1139547609419407541),(86,8634112172071935148079),(87,132502560841774),(89,1062963870932803631),(90,5645361287974604906543),(91,9076838533986589491335),(94,75264524642109967228846280),(97,1135043458022735964),(98,626472923480504639755627323545),(99,1040449174217523246),(106,138550948626493),(107,10268762158),(108,12987016787981905887309),(109,4464621029226963460152),(110,6752323568832181616776),(111,104581233990634565132025938),(112,14429692049),(113,4462655056206179551408873255616652),(114,1558314196385636378),(115,4340960596166344098156036932944019),(118,9335174030110903435433),(119,188022327394326),(124,15503646766),(125,562997786136993818),(129,609139043142693705202380185614),(130,1121514517198987417),(133,8486470661088258408595),(137,968376186748395655),(140,6174728218),(141,8486430115491096485913),(143,623986461906437495583209160721),(144,118208037208198),(146,9076766471997726310542),(147,32439284350987),(148,85772108693537),(149,113811198812313),(150,132502896451729),(152,8634112168222034092202),(155,138548935073852),(156,3947868974391583105053),(157,15704121419),(161,616568497505072731240250622158),(165,75264118746178654425432264),(168,6862891442184243044490),(173,128658296438834),(174,9298276005922961293399),(175,8264979100324678262808),(176,74961924054142260266500142),(178,563012083009683516),(179,413),(180,53332488683552),(181,84672462856327),(182,1107987775196807303),(187,837769596718514235),(188,1035928528602734689),(189,47834259308566),(190,436897547668365329),(192,111234457600773039487164461),(193,222104838832168),(199,93696215596118192817561625),(200,31131758528153741401669642),(206,1117019163707097185),(207,563012083009773610),(212,309521583996816496009446613025),(213,1630431723405295658),(214,8892371074009718390919),(216,13208413754460539248678),(217,76171219020307546051502214),(218,62129386946608),(219,1612345298024603689),(222,1121528813870227632),(223,75264524664630714949877934),(226,833264898855452814),(227,14020629006585658056810),(228,76171514199764864320848078),(229,36573843362474465589395478),(230,127005338452103),(231,138553498763357),(238,53332220182560),(240,75264524642109967228846224),(241,102815948431406),(243,10469466139),(246,14161666199),(247,9298276029016866521177),(250,463918595677175822),(251,136901480038553),(254,9187564043225642967215),(255,1540354228064280631),(256,9335065929974877135021),(257,13892739118),(259,32989308600346),(261,123157517369431),(262,1117015858729320480),(264,8634008580481728233518),(265,8634085146068742012954),(266,1663115),(270,3288653839),(271,1035945575932190859),(272,1139513521673158810),(273,1360113478899417102),(274,1360113478899384334),(275,1360112928808026126),(276,5111788741284466863356222379516075),(277,1135043461647253564),(278,544999334170386520),(280,609139041740597024471138009232),(281,37783101309056309732311057),(282,72844274430684240670031904),(283,41875671936745177963724667705815122126),(286,34155954825249060334985233),(288,4132304886632685076520),(289,91282754466637057448337422),(290,132503030833198),(291,6288156108618857238332652254593079),(293,7261870192064704909931283600498710),(297,3763572688584954200096),(298,190225914150986),(301,11585118260682304167978),(304,1085495068646301745),(305,11437373171306787553299),(308,69520835506133846121111594),(309,9187564045425673248975),(311,58829241442374),(312,623989486508315237802752344086),(313,76473708761182572614697112),(314,563008782595235866),(318,1139543212648317134),(319,100065759387671),(321,1121498574078992553),(322,11142617126028152455182),(323,94012271190042),(324,100948516049636716015927310),(325,1121499123834781831),(326,127008090284239),(327,1121528813870309583),(328,9335137998015349579983),(329,9150670557827942711495),(330,1121523315909517519),(332,1058448727105191982),(333,1058472921126330575),(334,1139513522344231051),(335,1396146674501828646),(336,544983939262373913),(337,1396146674501730326),(338,1396146124410372118),(339,50183042637110787275442353166587748399),(340,136901480046743),(341,9335156013512968044752),(343,9224457533573091942573),(344,1121531562716274869),(345,1121496924475957398),(346,12618536770069743214614),(347,74357424232830200660017295),(349,75264708460953182474223638),(350,136901547188390),(352,53332488618016),(360,12282355847),(361,4427475311459307946008),(362,9187564043225038971025),(364,16846184635),(368,126451018448938),(370,12282208401),(371,128657223434266),(372,1085462629361762350),(376,1414163272303001642),(377,1414163272303001626),(378,114860719424487788259008541),(379,896373172111049191334974144538),(380,16980074653),(384,544988887400054809),(385,1139543212648005808),(386,139103322169489),(387,1053968768856653883),(388,14429937710),(390,1121523866068074662),(391,9335137998015013806219),(393,100953940049993599566864398),(401,8486511197880870289497),(402,9298280537012527620276),(404,103916399558813),(407,12986944724889504055321),(410,106389051186294267465375761),(411,37783396411920545747304477),(412,76171550850030591093735578),(413,14429839495),(414,240187269430939493262109589510),(415,463901001343385614),(416,6774564996098088503714114320130071),(418,9334894775044209459368),(422,139104395993304),(428,7785300018),(429,827042477460455760500823244872),(430,74962293209700666021363758),(431,76473192207307015183794383),(432,139103322177681),(433,7785340978),(437,74962256293718160636829742),(438,416),(445,8892371074009718423722),(446,5906292758),(449,279801350429790208583092281358),(451,508960090112991264),(452,76473708761182573487063239),(453,68725986967626),(454,68727597629496),(455,68725987016736),(456,544983387359035417),(457,66528238829624),(458,1139539913442271385),(459,13208922725544895512623),(461,13355924648407215857675),(463,901257829322032526695904673803),(467,128655343083563),(468,420),(469,32039633637626512138633226),(471,424),(473,56630755123279),(476,1040432130981806222),(477,1630361895557537869),(478,61151262740050072944423844647199694925),(481,9187564045424532250829),(482,123323420671536547729367072),(483,113813212414094),(485,481917599413035034),(486,132506251927705),(487,5050929127934261315144297748938774),(489,58830784872486),(490,1585335794821431328),(492,1504246261309063238),(493,1504246261309063182),(494,1504246261309030414),(495,7785431122),(496,75264266383184387462783180),(498,1121523313090617497),(499,76473708761182572010389648),(500,1085494517749325969),(501,75264709114048804245799064),(507,12987070831176561827872),(508,68727597662268),(509,139104395993303),(511,4612194984014454849553),(512,139104395993241),(513,8855274878243026100282),(516,544988887132012576),(519,7600621570451344990256),(523,50583373832221),(524,108203325476540737525309487),(525,563013732679901244),(527,626472622171607642554435485853),(529,463901001410535438),(530,1139547061341741281),(531,544988887400448032),(532,563012083009585200),(533,127008090218582),(534,58830784905258),(539,26391433527334),(541,936862531476611143),(543,3210107309380807507974),(545,481941791152136206),(547,544997684231733304),(548,12987016787981905428497),(549,508963937799495697),(550,139103321661585),(551,66527433523256),(555,508960090113040416),(556,138544975380512),(557,544988887400505424),(558,463919145969901590),(559,28723617905),(560,75264524642103368145567896),(561,76473413581746696365514897),(563,1040445321497026649),(564,1085491219147604110),(565,75263749811297729922900116),(566,1013424829015400495),(567,91819019976842),(568,788216256721502346),(570,4169428079254035374094),(571,7600761199081552543776),(572,103367622153040725921095702),(573,1540278906820018198),(574,29319735037954830299922472),(575,15705358435),(576,12987016787981637378080),(577,123709286916303),(578,128650109009999),(579,113813011087535),(583,96217536290961),(585,139103321661456),(593,100954161410852665025503246),(595,37783396497502135961526304),(596,1837521980254421017),(598,74961665795205130460020768),(600,1837521979582971929),(601,579425761341856577561457639566),(603,1010265462141119307110360383520),(604,69822329100303203287777414),(606,104580348465810799044780058),(608,9076635854411171684398),(611,139100771729565),(612,136903761952921),(614,4612194984015663063088),(616,9298280544712330551512),(617,66498742439654141279289496),(618,12618009843414642122777),(619,75264192600716638309195950),(620,1139543212648349902),(621,544988887064903712),(625,190221686292554),(626,1135039063197163580),(627,7708172379461354705559814895271962),(628,927794855726546961),(630,139104932864145),(631,1032518466545888694014006714394),(634,4746653355894069671625052765233184),(635,111230030490288337657135151),(636,138555109376060),(638,1837537373954220104),(641,68725986951200),(642,9298276029012973977660),(643,59380809392170),(644,487322569096890848313996048740833207132263),(646,11142315338119445266446),(647,569520124632220564321810636822),(648,1121528813870399654),(649,138553297805468),(650,1139539913509298381),(651,7140032177226189398194071995605024),(652,2515318406498379772376978660384800),(653,1112521614883938509),(654,1540367976859639830),(655,3948067150369521066031),(658,76473782584190414391574709),(659,623986462644401837423509233696),(660,1139543212648317130),(661,1121523315238314134),(662,481918149437284378),(663,1585320401323098144),(664,1585320401323032608),(665,136905372737693),(666,9335178524913498251473),(671,13356005718149585920045),(675,76473745677185969928413391),(679,13651113089833116254247),(682,123155772538913),(684,13208949747138566045766),(687,9298199462872781086752),(688,72845455409661261185933454),(689,1058459724167897239),(690,8523233532199885226119),(692,102266795687962),(693,75264524642109966758838415),(696,114905475416096),(701,37480648475195075696345126),(703,1540314092601532495),(704,1058448728716075162),(705,931039717331005828323848421448),(706,303),(709,371),(710,130299309383722),(712,113259362263121),(713,463903200970727471),(715,190221350682650),(717,111230326070596812242288688),(718,1053968771003834382),(719,74962477695182193261084838),(721,119305401016352),(722,9187577559523090161840),(724,103372308198005245206978582),(726,123708951314577),(734,9335178537559492665549),(735,119303521927200),(746,123617277286611945135743031),(748,68727597703228),(749,18136064257743956060880902),(751,702630269467189303),(753,503669413082284387587133374349276860506156),(754,139100771770541),(757,9187564032779745624237),(758,8855504637148823773366),(759,707149263667282054),(760,70730646913613844569997446),(761,136904298848413),(764,1053968768856514614),(765,1693422187489067096),(767,1657386792527921232),(768,1657386792527921200),(769,96768433111086),(771,1657386792259289136),(772,8633913987295756763182),(774,765690008891220007),(782,1558374127755739162),(815,114363102060679),(817,1693419988130267224),(818,1693419988130267192),(819,36574286124867380379582496),(821,1085495068377948360),(822,13892968595),(823,563016479378202653),(843,75564800543959784178663558),(844,14020088509751536082989),(845,1711436585662906428),(846,1711436585126035516),(850,1139543211641364653),(851,10537320582),(858,75264118786712700137881800),(862,1139544862318485692),(869,74357424250847347948568723),(872,1058448728984338571),(873,213856219643910),(874,8486466158039661658246),(875,216055242899462),(876,104581344635086152886091802),(877,213308745809960),(878,222652312666118),(879,224851335921670),(880,224853617901608),(883,75264709150085300463771848),(884,2810167),(885,3547451),(886,5071070398771801870292816705536134),(887,216057524879400),(890,3514641),(892,1504261104783187982),(896,3318049),(898,220455571390504),(901,3187015),(902,10134544470),(904,8855085730906832756774),(905,1121528813870317752),(906,1116992773346967574),(907,1067469673812541582),(909,69521167552049472674644102),(910,139104395993295),(911,12987588814957059964960),(912,9298280541963484332243),(914,74357424232830200660017286),(915,481918149437308975),(917,3547447),(918,135254359793799),(919,563016477834666013),(920,3416379),(926,129207046201527),(927,32439284351002),(928,3099395317538511470598),(932,224306009833544),(934,9335174030111171772494),(938,3481935),(939,3514703),(940,428),(941,1666390692912095282),(942,1139543212648169641),(943,14021083914122044071965),(945,3514711),(948,139100771664029),(950,129205234262155),(952,3514715),(954,111227595520068409375907920),(956,14020088505352482938909),(957,9076766471994505019527),(959,32989308665882),(961,64685206127272410331078795),(962,222108463186019),(964,129204361674891),(965,111834272426525270594928690),(966,1053968771675086944),(967,1108011964452683923),(968,1540287703248658454),(973,3416427),(974,139104932864207),(975,76473745654659174557671600),(977,1126029113486319786),(980,3911169165215450349574),(982,74659803369777787093278863),(985,3481969),(986,231461559664662),(987,74357461319992925412966534),(989,3383667),(990,14564376598),(991,13893066891),(992,1080987069696835665),(997,13577938674006771957840),(998,12322933991431280402446),(999,1121523315976298665),(1001,118210855911559),(1002,3449191),(1003,1414199006430904349),(1004,1666460520424325170),(1007,1139513522277163178),(1010,12987052816778924843040),(1011,128658297241650),(1012,70730646913613844503167147),(1013,3383355),(1014,1121528812863414441),(1015,871585959134056320822714048544),(1017,8486322008206566809616),(1020,12765849519379261808666),(1029,12618581870388051640342),(1034,1117015867252736089),(1044,1139534415279087675),(1048,9224218816399394627726),(1051,138548934877277),(1052,1117015863091470423),(1054,12282183818),(1055,13893034141),(1056,8265136755452319170704),(1057,136345415245849),(1061,9150548930945954291766),(1065,8855473083357954695207),(1104,8486470650642897944723),(1107,139103322112157),(1111,128658296061990),(1114,100949475365906288218857546),(1117,1108004270019067975),(1118,36573880323514957748928556),(1119,132502896615563),(1120,93469629595694),(1121,9150621011627119288416),(1125,972895731307700371),(1126,13577312604388730871887),(1127,129205167079563),(1128,76171551088751611135631530),(1130,91277847448039477437923375),(1131,414371851608121373),(1132,123155772473377),(1134,8117414168678488023180),(1135,3481959),(1138,74962477695182193261469903),(1139,13577312602188029493265),(1140,15200626076826045120544),(1141,9261387053816064991401),(1147,76473192009125538680750227),(1149,12322906970383876218897),(1151,1013431426757615773),(1152,4612231001814813843478),(1153,11142315338119512449038),(1154,118209782169742),(1155,623997044324487282064853745838),(1158,132506252378321),(1159,106394769969700992501547040),(1160,1139543212648366288),(1161,1044962122311065775),(1162,9335178522162168692904),(1163,74357239909520596572225683),(1167,132506252411087),(1168,138553566240924),(1169,14429667481),(1171,13892968602),(1174,1058472368484507787),(1175,9224425995178608017555),(1177,3514721),(1178,132506252411081),(1179,3449143),(1180,436893148279734301),(1182,1008920128266567713),(1183,1135020362305347662),(1184,4612100394677042561053),(1185,10537361542),(1186,3099395317540793450536),(1187,113811735683206),(1188,1040449725382910154),(1190,139103322103961),(1191,139103322218696),(1192,3481903),(1194,10335953035),(1195,74357424376960780288016518),(1196,609136323133386549133479100584),(1197,968375087236792470),(1199,8523364152535823220878),(1200,3547439),(1201,131955220553809),(1203,9150593984536427307062),(1205,3416445),(1208,113811266068650),(1209,213310893555784),(1211,16980558011),(1213,10335903790),(1215,10537345171),(1216,12550611091),(1217,32989308706842),(1218,84121901645882),(1222,96217804750987),(1223,9113533846159560491159),(1224,9799065678),(1226,9261351021170822717648),(1228,12550627462),(1229,113811198787734),(1230,299615645461887276137289482254),(1231,114860719424504831897591867),(1233,76473708761182573218447534),(1236,1540278906014605337),(1238,1540367422203813910),(1239,9335137998015349252265),(1242,11745337483),(1244,8855450582408893153424),(1245,139103724593335),(1247,1040432130981970062),(1249,13208413754460270542886),(1250,1108003719121911954),(1252,113811735593098),(1254,13872496542762679066649),(1255,8486511163792654278743),(1256,9187586566721338212521),(1257,111230030490288337657126959),(1258,3800385095994014294027),(1260,432),(1261,3449203),(1262,127007553347719),(1263,8634008583232654786698),(1265,102265051635847),(1266,833263249520951440),(1270,481917599077490714),(1271,14429642890),(1272,1126002723596443802),(1273,75566497644411818020651146),(1275,129206576603275),(1276,1918659564040838266886),(1277,32340684347767820887670790),(1278,1121523315976364201),(1281,1116978477548396571),(1282,15101264077),(1284,8670816494189987397802),(1285,1666400589724663858),(1287,1396148323836420118),(1289,1121496924475826326),(1290,132505379938511),(1292,10335928343),(1293,13208332681418425950255),(1296,1126029114626760843),(1297,74355911599817805744226438),(1299,1126029114626752651),(1300,111225640025575111036100625),(1301,1108004270019067927),(1302,1139543212648317098),(1305,1139543212648267957),(1306,75264524642109967967109296),(1307,16712130787),(1308,16577749175),(1310,3481963),(1311,118210050842758),(1312,103915594293390),(1315,8486322025257252348046),(1316,8633913992245169840270),(1318,1693422187489067064),(1325,14429937811),(1327,9335169526511208620205),(1329,13892788359),(1334,113810661916807),(1336,85221950218374),(1338,74357424376962983069401222),(1339,1117016417008984216),(1341,8671005660219421343883),(1344,14429905050),(1350,11745280145),(1351,1108013066178502773),(1353,123709622509772),(1354,135252279746707),(1355,9224214310052397531275),(1357,136904298930380),(1359,15101296841),(1360,136351858401432),(1364,9298280544712330510548),(1365,1107986124788383891),(1367,1139548160517677269),(1370,12987016787981636993041),(1380,16577749207),(1383,9187586557925178097814),(1384,9076838540035648512135),(1385,916185040805901156987932467227),(1387,1121528813870252208),(1400,1040455771220271273),(1401,1085494518957400233),(1402,12987070839973862440977),(1403,1035925232752582790),(1408,1108004270019068039),(1410,76473450479738993235148974),(1412,74357424381469331744735432),(1413,8486466158589753508040),(1414,1121520017039089872),(1417,130307229155533),(1418,13208413754460270772294),(1420,1108001519159402643),(1425,74357498236005668575887560),(1430,1080992019110232231),(1434,1121528814205984976),(1436,827018303150502121761732689999),(1437,9298244509316563935374),(1440,26297235985448724523532298),(1441,609136020348398705681028530310),(1448,76171514199766513923891408),(1452,14429905038),(1454,12322888955985366491143),(1455,9150666051479267893455),(1456,1135030815652741276),(1459,16779256039),(1461,16779256023),(1462,8486466158589753491595),(1469,12282159242),(1470,1126029114627145837),(1471,12618009843415447429145),(1472,792729753094414482),(1474,26297235985448174767718406),(1478,1121528813467541680),(1480,16779108535),(1481,14429593735),(1482,139103993389271),(1483,1121523862846480534),(1489,1108004270018576467),(1490,114912791191690),(1492,1121528814205984944),(1498,139103053611165),(1501,16779108567),(1502,9335178537559157080281),(1503,14020088512500718198876),(1508,16510705851),(1510,1121523315976626377),(1511,132506990485703),(1516,198465338834984),(1517,1108012517094400166),(1518,76473192009122789901680778),(1519,132506990739537),(1520,9224214310052061986962),(1521,76473634974206277642240201),(1525,100615649910926),(1528,76171182131347189529133243),(1529,132506252443863),(1533,9298244509318174744777),(1534,203426094538802),(1537,1108004270019043463),(1539,297137346941367964621597106216),(1543,9076635854412245549202),(1545,127006076756103),(1550,136903762043084),(1551,1121523315976560841),(1552,12987070831177098764368),(1554,9298280541963484373208),(1555,9298280544712934490313),(1558,1139547610493149365),(1561,1135044011805515977),(1564,123155504037921),(1565,126458200178759),(1566,138554908508349),(1568,139104932946151),(1572,623997044508981743849286828232),(1574,139103322177736),(1575,16980558059),(1576,1228827),(1578,1812127759),(1582,1121530462130856089),(1584,13892796561),(1585,1044962122311327951),(1588,75566534713553545852207242),(1592,626472924587552504399085011144),(1594,9187564044322335940742),(1596,1139547611365736648),(1598,626472924587538988652400615625),(1599,1842002487586930694),(1601,1666400588180938805),(1603,1139544862318485724),(1604,623997044508981743849622405320),(1605,118209245290641),(1606,1040449725517127863),(1608,13208413748962376736809),(1612,7600743172038122463310),(1614,9298244509318241714379),(1622,7708187196958688130282974519984208),(1623,1040445326933483655),(1625,114363102445713),(1626,75264155684704447117074579),(1628,74962477695182193261486278),(1631,9335178537559492624589),(1632,1139543212782157992),(1633,1121523315305160857),(1635,626472622134709627167821955244),(1637,188022394642454),(1638,188022394642502),(1641,12282183827),(1645,139104932864208),(1647,1139543211440201929),(1648,136903627759817),(1662,16779255991),(1664,12282175630),(1665,1116992771535577142),(1666,123709890822301),(1668,1126002723327918234),(1669,74357424376960782502609030),(1671,121509860958346),(1674,8486322025257252274310),(1677,9187564045425740357849),(1680,9076883580981872033963),(1681,12550643854),(1682,114363102445743),(1684,8670987641421523443850),(1685,9113750042583590322314),(1686,123709823770769),(1687,100615649837190),(1696,9187586561773535690869),(1698,137451571470490),(1699,136904970133691),(1701,1135011021960085660),(1702,75564763632450092297044119),(1703,98416425255046),(1705,8634008580482332213386),(1708,74357461319984127709397126),(1709,1396148323836420134),(1710,1630427866859126826),(1711,1040455773166624934),(1713,69823804979453883109982342),(1714,609136019426047986247255867526),(1715,1666395639640449079),(1720,1108013615867830422),(1721,16443482301),(1722,74357424376962983069401231),(1723,609136019426047986247255867535),(1725,1107986675685179530),(1726,8486511180284925698087),(1728,12282208403),(1742,12322888959833724805134),(1744,12550643862),(1747,13577731441903123890273),(1751,56826413423925238221193362),(1755,138554908500148),(1756,1116978477884440669),(1763,11745247375),(1765,12282183833),(1766,1080981022584717456),(1770,113809789468807),(1773,135801967747161),(1774,96768768565387),(1775,1058470170803527819),(1776,1753171),(1777,118211392782471),(1780,13872496542763753201720),(1782,96768768532615),(1783,12282388627),(1787,579425459516324627911827079302),(1793,56826413423925238221193367),(1797,11437526291494759424041),(1799,188030850367510),(1801,65289816381322892860866696),(1808,1008923428546789520),(1812,12987016787981905813536),(1813,8633913992795529773222),(1818,1085491220020134100),(1819,1121523865061089449),(1823,1558304301116940314),(1827,136351656902713),(1828,13355929156955920621615),(1832,1013423729169260689),(1833,579425459774610575093317304454),(1835,96768768655499),(1837,135252212498579),(1838,74357535124984718876623054),(1842,576949579437753854169768378502),(1845,74357498204473872100819033),(1849,1008925627905581208),(1850,1121528814205788361),(1851,10268844167),(1853,1053956125547159690),(1855,100949106403997718168330257),(1856,1139544861982556347),(1864,76473450479738993033724076),(1866,108202698242195238399959087),(1868,9076626847213594755210),(1869,136904298856652),(1870,1540297598852866070),(1872,1711436585998180381),(1880,968375087236817043),(1882,9187564043226247192749),(1883,136904298914000),(1884,8486430115490425069607),(1885,12987156414964926521376),(1886,75264524642109965081100456),(1891,1085495067438088337),(1892,233104854622267),(1894,1130540410768654489),(1896,131951059410991),(1898,109412398870107956040917039),(1901,16912425077),(1902,1396207697665654839),(1903,1842038771873669164),(1904,113812004118673),(1905,11745312913),(1906,1058442681200550027),(1909,139103993389239),(1910,74357461319992925412966543),(1911,10537279627),(1912,1121530463808970936),(1918,136904298438801),(1919,123709554925713),(1921,86321730314382),(1927,1558298802887548957),(1928,112443752373287389384572978),(1929,136905372737756),(1936,891425031574052344718489354278),(1937,1139543210835968173),(1938,136904298856605),(1940,9335174032310597722319),(1941,132506252443793),(1950,139104932946103),(1957,1666400589724704818),(1958,1108013067185471559),(1959,842269349196734606),(1960,96768164479022),(1961,932341341543014539),(1963,1121528813870096557),(1969,113259361722383),(1976,86321730297995),(1977,1666385744035799095),(1978,1666456662535790647),(1979,222655064268806),(1980,1121498023584923801),(1981,10469777501),(1982,9335174030110903509197),(1983,98967926169768),(1986,12282110087),(1987,203426093522994),(1991,129208119943351),(1993,1053939631262097546),(1999,72846414748457629229113520),(2002,7896044216647773003834),(2005,113809789468811),(2008,127005942538378),(2009,86321461862534),(2010,9150598488137800417432),(2011,13893034119),(2012,837755300987248698),(2016,1228815),(2018,842273747645841542),(2020,8486466127797655748697),(2021,1040455771018616967),(2027,968376736571383955),(2029,100949475365906288218857486),(2031,80274080784518),(2036,9076748446053338235030),(2038,113809789468817),(2040,1108004270019067928),(2042,74357424403987879972946120),(2044,94909975052706117683920943),(2053,74357793392920246273507478),(2057,1121528813870252205),(2059,9187564045425672847533),(2068,188431),(2070,10470006877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521614 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a2d9c50310d1 0xb5c75844038806 0x30746db848c8b6b 0xc0a0dec1bd0b4a) (w 0x2c145168e910412 0x12fe25f8c268b4b 0x12d614684b512bd 0x25022e3cc991109)) (q (w 0x15d47a645d189f6 0x239c3e685d3831a 0x2a7c21945d7844a 0x12ac1c3453b8a76) (w 0xcc0d4886c870f 0x108404485608353 0x97c18d87268113 0x99c12e89fa8637))) (q (q (w 0x21843c8885a84bb 0x1ec36b86f084cf 0x1ea47b9400f801e 0x1f94031407b81ea) (w 0x18e3ac893302d2 0x25c336846f1491 0x172435c446f924e 0x460088a1a8957)) (q (w 0xd642d5862d0955 0x1e6c27584dd09be 0x18bc25344ab86da 0x3dcc7bb8784894f) (w 0x14c23744dd81f6 0x22029c9270262 0x115a098c66d125a 0x28845134561893e)))) (q (q (q (w 0x100e20185b28c0b 0xe2c07a80f30679 0x21a413383fd071e 0x1d643b1885b0b66) (w 0x1014281460b887a 0xcde24f83368c23 0x194c3c38edf048d 0xc7c21a886d0a8a)) (q (w 0x5450583630c4e 0x1cac132854d0c5e 0x91e1d489db13b2 0x39220a1c64f0285) (w 0x1dc28640118022 0x4e418c831d026a 0x258413287270796 0x24fc3f2407793b2))) (q (q (w 0x338425a4135910a 0x172c28087788633 0x151621a81428a03 0x18bc6ad854f0cc9) (w 0x1294150454f84ca 0x1c603888048543 0x99a277c4ef0231 0x3412309c80f01e2)) (q (w 0x18565f988ff126a 0x186620e83c31d35 0x384a30dccb90911 0x5ca018c0fd0062) (w 0x7c441d4621804a 0x6960d2883a83e3 0x262048c0911075 0x92441d40998436))))) (q (q (q (q (w 0x7e610d81f88493 0x20ea128c21b04a1 0x22c41d41a7834e 0x216042883a8117) (w 0x20ea117c22f1075 0x86c3ba4097812e 0x7960f2883a8c47 0x20ea0d7c21b035d)) (q (w 0x292441d463f8f06 0x1916523883a8c87 0x20ea323c21b13c9 0x290441d4487890e) (w 0x19863c4883a8c93 0x20ea332c21b125d 0x86c63446699a2a 0x19c610d8d648cdb))) (q (q (w 0x20ea339c21b0e35 0x2a5c41d46759cf6 0x19e610d8bdc8cef 0x35da342c21b1ab1) (w 0x86c6b146918436 0x1a8652f883a8d3f 0x20ea351cb811075 0x34a441d46a99b8e)) (q (w 0x1ab6728883a8d57 0x20ea357ce571075 0x3a6441d46bb9336 0x1b0610d8c748d7f) (w 0x20ea363cded1075 0x26fc41d46c99a4a 0x1b3e546883a8d9b 0x20ea2f8c5f11075)))) (q (q (q (w 0x244c41d46d79cca 0x1b9610d8ebc8dc7 0x20ea378cf531075 0x86c39246f79e9e) (w 0x1c0e10d88a08dfb 0x1e3a383c21b1685 0x86c4d147098436 0x1b2e10d86ca8e1f)) (q (w 0x1bb22d2c21b0b49 0x86c51146ed8436 0x1c6e772883a8e33 0x241a391c21b15ed) (w 0x1f3c41d47258436 0x1cce10d89f28e53 0x1fa239acee31075 0x86c15b47378436))) (q (q (w 0x42e10d810a856f 0x20ea39ccddd1075 0x354c41d45818b02 0x1d1645f883a8e87) (w 0x23da3a3c9711075 0x249c41d474b8436 0x1d46645883a8e9f 0x20ea3a9c21b1f25)) (q (w 0x86c0d945638ac6 0x15602a883a8367 0x6fa03fc07f1075 0x86c4ac41bf8436) (w 0xabe157883a8ec3 0x20ea1f3c21b07cd 0x4b441d476595a2 0x23e047883a825b)))))) (q (q (q (q (q (w 0x20ea3b3c9b51075 0x86c26b40238046 0xa1610d828489af 0x20ea0fec1fd1075) (w 0x8a441d40a98152 0x157e2af883a8453 0x20ea3b5c92d1075 0x73441d41ad835a)) (q (w 0x5860b0883a839b 0x20ea3b7c98d1075 0x8c441d47739c56 0xf961f2883a8463) (w 0x20ea16ac2d51075 0x71441d447188e2 0xb46168883a838b 0x20ea095c12b1075))) (q (q (w 0x123c41d437b86f6 0xcee19d883a891f 0x20ea3bac9af1075 0xa0c41d40898112) (w 0x86e10d841e8507 0x20ea20fc5091075 0x12cc41d44f589ea 0xee61dc883a8967)) (q (w 0x20ea25cc4b91075 0x4c441d446f88de 0x1426657883a8263 0x20ea029c0531075) (w 0xcc43641138226 0x28404f82248ef3 0x2360468a7a813f 0x2422e80fd1071)))) (q (q (q (w 0x5c40b980e90192 0x2863bc8d9d00da 0x1dfa15dc43d0575 0xbc20abc15702aa) (w 0xb2c2f181d3063e 0xe3439586eb13b6 0x178e13289d90752 0x163e2c78c790cfd)) (q (w 0x54e4f681530e4d 0x19343bec68d0d89 0x1254250842a8eff 0x1e0e321874e8857) (w 0x14623c2c40711f5 0x270a06dc0db0ef2 0x1d1c65981970696 0xfd420982390fee))) (q (q (w 0x17042e485ff0c02 0x3c15246018aee 0x1540cb8a29067e 0x74439f8141027e) (w 0x1ebc39587d50c02 0x9943f589d90752 0x2164438886f10ea 0x21dc34383d70a92)) (q (w 0x11e40208fda801f 0x1de41658205116a 0x1ebc3ab8763119a 0x15dc28c81b501b6) (w 0x258c43587eb0eb2 0x2164438886f10ea 0x21dc007868f0b42 0x15243878054801f))))) (q (q (q (q (w 0x1524007827d001e 0x10606b8130801f 0x2863ac87570141 0x116a06dc3890d91) (w 0x321c48884eb07ea 0xe4c227862d0aea 0xe241f84205893e 0x20421c4c421010e)) (q (w 0x12bc3fb886d0ea2 0x21e422c8af5093e 0x14661fa850288f3 0x155c3fb834b1966) (w 0x1ddc23c81971452 0x15dc3d988df02ce 0x21bc43a88791d92 0x11e6007885910e2))) (q (q (w 0x13f42ff85d50a9d 0x1ecc3e8872b13b6 0x27641d48387084e 0x21e42bb8ec902ce) (w 0x21c4437887512c6 0xe1e23c800f10b2 0x21bc43a81a910f1 0x21dc1c3800f10e2)) (q (w 0x21e42d084a68353 0x3c43781a90bee 0x101436787f68353 0x21ac22e80a101d2) (w 0x1de414b876b00aa 0x1b419f40a190e2 0xbbe09982ef02ea 0x32b437d840b02fd)))) (q (q (q (w 0x1a4c34a88bd0dde 0xbbc2ed831f0642 0x18e431d80e901ea 0xe4c151829f0afa) (w 0x1ddc0cb849f089e 0x1cac0c781670fb6 0x2162151c77913b2 0x22f43314015802a)) (q (w 0x116c61084ff0d2a 0x1bbc37d817f013e 0x1de424f831f0642 0x25840b387d10eee) (w 0xb3c165801513b2 0x2764395818f0546 0x21c443c80a1032e 0x1de424f800f10b2))) (q (q (w 0x25fc46c400f8352 0x21dc007886e802b 0x27e20e80da801f 0x356c39f81d10c19) (w 0x1254039809703ce 0x4f414385c48143 0x1ac43598d0f062e 0x21ac20385ff0b92)) (q (w 0xd8441387f70142 0x37a424a862d00e6 0x1f443d78687088e 0x15dc4ec872b02ce) (w 0x1b741cf83da8143 0x3b7c0c1806d0f56 0x17fc5ae823f02e6 0x101c47380b901ee))))))) (q (q (q (q (q (q (w 0x35c43587f70012 0xb3c165894d089a 0x21d42bb80a11c8e 0x1dac34785a110e2) (w 0x1d5c0b387af052e 0x28642c800f0eb2 0x1cc30a83cd04e5 0x28404f84d881b7)) (q (w 0x16dc243409f801e 0x120c0128645155e 0x1a1c03988a702e6 0x21aa050c131012e) (w 0x391c4a6844d0e22 0x21d40cb85770b26 0x16920c7c29710e2 0x3c42c818f0a92))) (q (q (w 0x3dc004409f813e 0x6a606b8471031f 0x79c27d828709cd 0x1d643b881670fb6) (w 0x1f442a7423f904e 0x276c4ec872b02ce 0x21e4139c8590752 0x391c0d485de850f)) (q (w 0x21644388879050e 0xa1e04f82970ed6 0x11cc24a848b10d9 0xa94116843501d2) (w 0x1cac132862f1416 0x270c1a589db13b2 0x21e40cb83a90faa 0xa1c04f885910e2)))) (q (q (q (w 0xf3413f886c845b 0x9cc43842878c2a 0xf342ef427390f2 0x216443c82731c8e) (w 0x8b443a800f052e 0x3972007c877013e 0x193c341867f17fa 0x8b63278c4e813f)) (q (w 0x79c5bf812b1021 0x13ba139c4ef087a 0x21ac71488b509be 0x21c4437887504e6) (w 0x59c3bb836d10b2 0x9ce3ac87630eae 0x21b20c7c18f0d4d 0x1a1c362864f04e6))) (q (q (w 0x1b3c46c4273801e 0x35c00480f70352 0x1dac3ac876303fe 0x1a1c362864f10da) (w 0x7fe1398297001e 0x193c6708c1d18e1 0x1b4c3e2863c84e7 0x138c22a828101ea)) (q (w 0xa7c15282630282 0x65c277843d1ace 0x1a3c42c887104ca 0x1dc44ec872b06da) (w 0xe641d489db0eb2 0x9cc436808d0cda 0x3c32d85490a2a 0xa8e0ff82738d0e))))) (q (q (q (q (w 0xd04163809f10d9 0x38a414f82a5092a 0x258c132819708ae 0x21c4437887510d6) (w 0x1cac0b3877710b2 0x276c3ac875713b2 0x3c0ff82a30752 0x3f6c81482a485df)) (q (w 0x21d44358265032e 0x1cac42c887110de 0x7fc3ac875713b2 0x7fe15182ef0ef2) (w 0x216405081e709dd 0x21b41b68687052e 0x2860ff800f045a 0xa8e2758417104d))) (q (q (w 0x283c13f84cf1051 0x6a415142ef852e 0x2042151c4cf0a72 0xbbc3b582a31352) (w 0x2164116886d1876 0x276439581ff052e 0x28400787590ec6 0x27e25d809e8143)) (q (w 0x21b411e849304fd 0x356c15282c7013e 0x21c443a886b032e 0x276c4ec872b052e) (w 0x9cc42c82650752 0x28600780a103fe 0x155c1ac85751a81 0x1244246834b086a)))) (q (q (q (w 0x276439582a501d2 0x7fe32783a90faa 0x9ce43c89630a05 0x28402a82a390de) (w 0x4bc01680088643 0x21c7b88f031022 0x1fdc16380e9023a 0x2bd46ad82a5104e)) (q (w 0x11640cb875f092a 0x994438887510f2 0x4760998fec805b 0x1ddc42c80a10059) (w 0x1bac39581670fb6 0x9cc3ac877113b2 0xb6050832110de 0x5cc0b881a902a1))) (q (q (w 0x3f6c26a806d1022 0x30ec22f87570ec6 0x21d443c805510d6 0x1dac050887110de) (w 0xb43bc8033052e 0x3a462880fa825f 0x9944388197054a 0x5464ec872b10b2)) (q (w 0xb43bc80a110f2 0x35c4554402d825e 0x1b3c04e89b90296 0x4be32784bb13de) (w 0x1e4441381a904fd 0x21ac097886d0ebe 0xb414b876b00aa 0x117c3b8876310b2)))))) (q (q (q (q (q (w 0x28443c887110ea 0x276437581670fb6 0x30cc644412f801e 0x12ec3278eb70a72) (w 0x1f5c2f9882684e7 0x17c29e432190f2 0x8f426785390fee 0x21ac04f886d04fe)) (q (w 0xa9416380e90642 0x21c443a81971ab6 0x28414b885904ca 0x2764375872b005a) (w 0x3c09783a913b6 0x17e11f8878805b 0xb1c0ff815110d9 0x21e422c8d5b092a))) (q (q (w 0x99402a85a5032e 0xb442c887110de 0x152400789d90e56 0xf5c28a874c8143) (w 0x49e0ec8126825f 0x9c211ec5b107dd 0x21b44078fa501e2 0x10461c423f90be)) (q (w 0x10402e80888083 0x21e40a887788083 0x2840208549025e 0x1060078297005a) (w 0x260a044c0330c31 0x17cc06a885903ce 0xb40208549025e 0x34840574041801e)))) (q (q (q (w 0x21b43fa864f00ba 0x16cc30583f5080a 0x9f4007885f10b6 0x286020802d0a92) (w 0x2140b986c71285 0x209c3fb873500ba 0x21e4278875f09d2 0x1bac0b387db10de)) (q (w 0x2843ac877113b2 0xb42a4804104fa 0x4b40d488d88143 0x21bc61d84d51022) (w 0x1d643b187790066 0xb414b876b0142 0x1b7c25b40a18082 0x4be1fb826301ea))) (q (q (w 0x7fc0a8c49508b1 0x356c163812f10da 0x9940cb89d5054a 0x21c4437886b10f2) (w 0x1cac0b3877710b2 0x1694007804113b2 0x4be050802d0a92 0x437f87d702fd)) (q (w 0x1354152826301ea 0x9940cb89d51cfe 0x21bc43588791876 0x1bac395885910e2) (w 0x1d643b1875713b2 0x169409787790066 0x104050802d0a92 0x1aa43078f508003))))) (q (q (q (q (w 0xd640c68445151e 0x1ad421a8d5b1c6a 0x2c2443c82c71fea 0x12ec116809f097e) (w 0x994000802d0c9e 0x276c4ec872b10b2 0x28600780410752 0x1d7c3c88287104d)) (q (w 0x284436827d10f2 0x1f6c37587630ee2 0x21ac0b389d90eb2 0xb414b885910e2) (w 0x2862a480010082 0x9f425f8ff51e25 0x4be2a4864f0976 0x3ee401f86350d35))) (q (q (w 0x3cc1e6838101aa 0x10f41d980f101ea 0x3a541a882670c26 0x216c097886910da) (w 0x4290865b10c2 0x1f6c2a4802d0b4a 0x1dc43b1875702ce 0x2841d487d50eb2)) (q (w 0x17a01fc00f0082 0x9fc1438ecd01aa 0xa94163809f10da 0xa5c43881971ab6) (w 0x152401685a50002 0xea44ed89d90e56 0xfc132800f0082 0x127c12940018142)))) (q (q (q (w 0x1534007c87710de 0xfe3b381a8805b 0x17e41380419022 0x21ac22b8939095e) (w 0x21dc437887512c6 0x2863b38120813f 0x21bc43a856110d5 0xcec050412190ee)) (q (w 0x45ca855e8143 0xf6c1d2807a825f 0x5cc3fb806d080e 0x6a607480f30d9e) (w 0x101c03684990511 0x3dc3fb81730f6a 0x198400480b9091e 0x21ac0d482a5031a))) (q (q (w 0x276c40880d700aa 0xea41c8872b0eae 0x15342d089d90eb2 0x21d443b826510da) (w 0x4bc00088590353 0x7fe01f8826825f 0x2116c39500e5 0x216409780330352)) (q (w 0x113401a8538825f 0x35c4a14035872a 0x1af4316866681af 0x21b4519833309d6) (w 0x2c3ba8b950316 0x18bc27886668353 0x6a42af887910da 0x6a401f8e468353)))))))) (q (q (q (q (q (q (q (w 0xbca0d4c877052e 0x1af2131c31703ce 0x1bac3dd82631f0e 0x13ac29787810eee) (w 0x62c4368a33093e 0x40058775172a 0xcdc436426384ca 0x209c131855f10f2)) (q (w 0x443b886f0352 0x1c520d4c859025e 0xa5c01f826384fe 0x4b42aa42678ef2) (w 0x2164132826711b2 0x20420d4c12f0352 0x21dc14388791202 0xf3430a886d1c8e))) (q (q (w 0x21e206dc29701b6 0x1094133c8270e5e 0x4bc0d4885901b6 0x40408140db90ee) (w 0x119c2578f631022 0x21bc32980e10e3e 0x115c007412f90ea 0x21bc43b81a9893e)) (q (w 0x18c4b1427190ea 0x4bc4138f7b1272 0x1fac3bb827110da 0x36c2a6887710de) (w 0x229a138c8590002 0xbce34380730a6a 0xbcc190c24710f1 0x442c88770b42)))) (q (q (q (w 0x8b419042f384e2 0xbcc43683911022 0x21dc13882650b42 0x99a179c00110b2) (w 0x442c8877172a 0x13ac20b433385e6 0x99c19bc3950a72 0xccc43683911022)) (q (w 0x99443b82f3104e 0x1ea138c27110b2 0xcc70780f3024e 0x18bc2f1407b8ef2) (w 0x1ea093c87901e7 0x1de42d0886f093e 0xea44ed87590ec6 0xc84116803480f7))) (q (q (w 0x9941c8881100f6 0x15342d0885910ee 0x9c43bc800101b6 0x2ed418b8176806b) (w 0x18b45f18c870d7a 0x15043158627086a 0xea44ed88590b4a 0x10d424a8ff080f7)) (q (w 0x18bc50585e3139a 0xa5c329807b10f2 0x994000854d0b42 0x276c42c87eb0fa2) (w 0x28cc0c541778752 0x13ac093800b0eba 0x83424f87e507ea 0x1fac3bb817710da))))) (q (q (q (q (w 0xd406d854d0b42 0x21bc000887710b2 0x194c03d8320824f 0x99400085a1052e) (w 0xcdc43c407b90b2 0x20441e68827048e 0x168403d886d0722 0x443b803501b6)) (q (w 0x49c03dc85904ca 0x3d40ca82a4824f 0xea44ed8f7482ef 0x216406d85a50ef2) (w 0x3ca01ac035024e 0x16844378879093e 0x216401a88770ef2 0x49c06d80010a9a))) (q (q (w 0x163c341403580f6 0x216203dc64d0992 0x253c29b40db9eea 0xd4620800081e7) (w 0x1a042ae8488824f 0x18ac163862d086a 0x19341328a0f0c4e 0x276c4ec872b0a82)) (q (w 0x17421841958752 0x193459a8ba91866 0x80e1018008845b 0x2a403f85670b85) (w 0x1fe0f886f10762 0x652054c40310bd 0x10d43268c1d1456 0x276c13285410c56)))) (q (q (q (w 0x15043158de10752 0x9941d489db0002 0x8541da4195806a 0x8bc50c82a4842b) (w 0x95c3b287b7031a 0x74439f81330e6a 0x1ca42af82150b86 0x19344ec872b032a)) (q (w 0x49c2fa8001006a 0x15409380a904ca 0x5c41178eec8153 0x170c0e8873f0266) (w 0x276c7ba864d042a 0x17d401a80010752 0x21643bc8033024e 0x80a02ac0550152))) (q (q (w 0xd1c04b871700fe 0x402a83ad0a12 0x30e409588d880ab 0x2a609382a280ff) (w 0x10f40f38b7f0081 0x1d8c437887901f6 0x21643bc80fb8eb2 0x49c02a80a90257)) (q (w 0x277404385ee80ab 0xfd43fb881113ee 0x140c57a842b104e 0x21e443a84590fae) (w 0x59c4ec87770dd6 0x4437885904ca 0x137443c4195824e 0x1cac4ed81770407)))))) (q (q (q (q (q (w 0x9943bc89d90752 0x16840ca821590b2 0x2a409380010a9a 0x15342d08055042a) (w 0x3de202ac1270002 0x91e26487131986 0xa3c1e18127047e 0x8fe000803500aa)) (q (w 0x21b411f812701f5 0x402a8035051e 0x15400082d500fe 0x7f45d4407f806a) (w 0x7241c785af092a 0x1b1443788790abe 0xac446e41fd8c9a 0x49c0fe8000847f))) (q (q (w 0x7f603f803500aa 0xf4461c823f11b1 0x2bc1bd8c331082 0x16bc2dc8b35045a) (w 0x7f401981c90d8a 0x1624093864d00fe 0x1fe01a800100aa 0xfaa0fec12710f1)) (q (w 0x2744389818b05be 0x140c1c783f5092a 0x7f42c4864d10de 0x15401a8001052e) (w 0x135c11e8b3483fb 0x30e47638421010e 0xcc2c483c3048e 0x7242c580da845b)))) (q (q (q (w 0x7f40198779045a 0x414b805500fe 0x16a02ac127006a 0x21bc43c80db09e2) (w 0xfd403a805b90da 0x65480985e1051e 0x49c0008035052e 0x2a6054807f80aa)) (q (w 0x3bc417184c300b5 0x9347108aa90c96 0x178480b83f500ea 0x1fc05485892026) (w 0x401a864d052e 0x1540c28189024e 0x49c07d885880ab 0x168410a80550ef2))) (q (q (w 0x15409380010a9a 0x10f42e8882680ab 0x216413285f310f2 0x15414a886d024e) (w 0xaea02dc001006a 0x21b403ac20301ea 0x19342a685a10abe 0x1fe1d489db04ca)) (q (w 0x181c11285d307b9 0x3bf41fa8ed11ec6 0x1fc3eb88271e4a 0x1ebc4b086eb0eae) (w 0x9940b389d90eb2 0x216443c887510d6 0x15409380010c9a 0x3c4a02dc05b006a))))) (q (q (q (q (w 0x16c2c48d1b09a2 0x15409380010c9a 0x99403a4055806a 0x15342d083a913b6) (w 0x15442c87790c9a 0x60008035024e 0xd6000829700a5 0x18ac31684950a89)) (q (w 0x11fc18387d90902 0x21bc04f887510d6 0xea44ed81670eee 0x9940008297006a) (w 0xcc3f3405590b2 0x402a885904ca 0x16e25d814280ab 0x3244319834f1289))) (q (q (w 0x114402d8877162a 0x18b42e785cd086a 0xc1c24287d90c56 0x21d4435887308fe) (w 0x9943ea829710e2 0x15400083a913b6 0x27e201ac03510b2 0x154c22081b90336)) (q (w 0xe6c315863707a6 0x11fc1838c3b0a7e 0x21c443c886b10e6 0xdb43cd87d5052e) (w 0x1561d489db04ca 0xe5c46a85fd1c91 0x21c443a887308fe 0x27644b08859052e)))) (q (q (q (w 0xdb43cd83a90faa 0x21b201ac0350002 0x15341eb8b5f001e 0x21b203ac09f001f) (w 0x1fe5af894d04c6 0x18741a584350c35 0xe8c09e840707b2 0x28418288270fee)) (q (w 0x21ac43a88730ca6 0x2860f382e6813f 0x21b41c88811007e 0x21dc03a807f013e) (w 0x99401a854b052e 0x1d643b8875710b2 0xe438f40758002 0xe614684b5092a))) (q (q (w 0xaec78781ff04fd 0x307c01c886d087a 0x59c3bb8265052e 0x21bc32687590ee2) (w 0x27e1bc826e8073 0x2a62a683a306b5 0x1c2c05483410575 0x114c1de809f12e6)) (q (w 0x21ac4b184811c52 0x1ddc132886f0072 0x1d643ab81670f5e 0xaea01cc64d10ea) (w 0x12ec626409f84fe 0x27a054c039179a 0xb1c5b3809f9d9a 0xe4054886d05de))))))) (q (q (q (q (q (q (w 0x152c14b80750c9a 0x1cac42c8265006a 0xe6000887313b2 0xfc4138157082d) (w 0x99443b83911022 0xaea03ac77910b2 0x25c0b980a981d2 0x36e326877904ca)) (q (w 0xb9c15d8c550df1 0x21bc06d886b12c6 0x21cc3ac875704ca 0x36e32687790066) (w 0xbbc163809f0d89 0x1de403a864d01b6 0x9944ec872b0072 0xd4000829710b2))) (q (q (w 0x1aa400a8c388073 0x10406a4015810a 0x443b822b0722 0x21b4020c77f0072) (w 0xe401a80010abe 0x10203ac85904ca 0x1de401a885904ca 0xe601c80750002)) (q (w 0x1dc436812f104d 0x382c007886b0242 0x1ddc01a854b10ee 0x21cc4ec872b02ce) (w 0xe442c82650002 0x21b40548fec801f 0x112424a87f7051a 0x59c3bb84ab02d2)))) (q (q (q (w 0x1934099887310ea 0x21ac2558e288083 0xd4437800f0082 0x76c43a81670eee) (w 0x21cc39383170796 0xe442c82650002 0x5bc09184d2801f 0x118c6e68a9f02c6)) (q (w 0x209c453850b00e6 0x1fc705886b00ee 0x1cac2a5829710ee 0xc5c1e5813313b2) (w 0x10613288730e4e 0x1fda039c5f303cd 0x21ac0f3878508c6 0xc5c007804100e6))) (q (q (w 0x21d443983cb0e4e 0xe43ac8757006a 0x3e42c82650002 0x21d43fb841309ed) (w 0x120411d847c80e7 0x3184435840f07ee 0x21bc03980e110da 0x3fe40b387af0eee)) (q (w 0x4cc18d89d90dd6 0x21e41328727063e 0x21cc1e58875001e 0x1d601c800110b2) (w 0x21aa03bc4df177d 0x1fe2f98efd13a6 0x16ac03a807710ee 0x3fe40ed83cb0b96))))) (q (q (q (q (w 0x1ebc43a887310f2 0x276437581670fb6 0x401c836d0f36 0x3e007885904ca) (w 0x1b4c318837712e5 0x359c666845b01b2 0x127c0a084ab027e 0x1d643b181670eee)) (q (w 0x1d613283a913b6 0x1cec3cb8181064d 0x1e63478f7700f2 0x196c03a804110dd) (w 0x54c0bb831700f2 0x9940ed83cb0e4e 0x153442c887510e6 0x1cac0b387af006a))) (q (q (w 0x1de4000803913b2 0x1c040bf4035801e 0x6ec603818309aa 0x369c266839d1842) (w 0x172c3bc886b12c6 0x3184039809b10ea 0x59c3d7877700e6 0x21ba020c7590ec6)) (q (w 0x1dc43b804100fe 0x3fe4099831f0b56 0x1c9c0a9831b0b96 0x21e413281db0796) (w 0x1ebc42c887510e6 0x276437581670fb6 0x401c836d0f36 0x267a007c035001e)))) (q (q (q (w 0x5540b240358be6 0x21e406a88270a5a 0x1dcc7238edc8073 0x414b805d025a) (w 0xbc2020c00f10b2 0x209c03ac1d7063a 0xb3c165803f0482 0x1dcc0c68d5b1c8e)) (q (w 0x21cc2fb82970472 0x99400788770002 0x1de375872b10b2 0x1e604b86430d75) (w 0x21ac2028f7b0581 0x634074807900ff 0x1cac42c8d5b141e 0x13d204dc00113b2))) (q (q (w 0x26c03f8f7b00c6 0x1cac02087f710ee 0x3c005800113b2 0x5f403c886a80c7) (w 0x356c25780e9031a 0xfc72388110e2a 0x1cac02087f700c6 0x4005829713b2)) (q (w 0x2164132800f10ee 0xa943748e0e80c7 0x127c0748643031a 0x1de400a817302e2) (w 0x413280630066 0x18e437887710b2 0x25340f383fb05cd 0xac051407f879a)))))) (q (q (q (q (q (w 0x2304369806d0db6 0xc740ac81d103be 0x79c4c1873f1c7e 0x924435818b04f6) (w 0x1de4413877300f2 0xa1c00980eb031a 0x1c546ad839101d2 0x1dc3b880410fee)) (q (w 0x27643ac86f30e56 0x21dc439800b0fd6 0x204414b8e4704ca 0x3c42c806300fe) (w 0x12ac3f240138002 0x24cc0ed892310da 0xf2c09988770eb2 0x21641328727062e))) (q (q (w 0xae00088730026 0x1b7c1bb83a10e91 0x3334271863108b6 0x359c255813f0282) (w 0x1de424f8177087a 0x1d8c0ed88770056 0x276439587590ee2 0xc5c1e583a913b6)) (q (w 0x4c42c82650e4e 0x15b2015c00110e6 0x21b443885750092 0xe440c68197089e) (w 0x391c4088d5b095e 0xa5c2a582650056 0x2764395887710b2 0x21b2015c0010026)))) (q (q (q (w 0xac43740418092 0xa1c09c88268057 0x1cac14b8a0f1ab6 0x1004723806393b2) (w 0x216443980130056 0x4e0078001052e 0x1182015cbd90b0d 0x3b40e0807b183a)) (q (w 0x6fc37284d70bce 0x152c03bc589061a 0x18243278d7480f7 0x9fc03c876f10da) (w 0x356c507818d01d2 0x1fe01f8001052e 0x75c17084e10e7d 0xb3478887c90e0a))) (q (q (w 0xfc408807f0592 0x2764395865b0d1e 0x11fc315843510e6 0xea44ed82650002) (w 0x1f14788407f8026 0x62c1cd827b0da6 0x1dcc03c824910d6 0x6340cd80e90176)) (q (w 0x2c3478d5b141e 0x1e6c4ec872b0cb6 0x18ac000887306da 0x3c1d489db04ca) (w 0x1d4382409b8026 0xa040db8f110f92 0x11fc03f88270136 0x4439815b10e2))))) (q (q (q (q (w 0x2764375865b0d1e 0xea44ed82650faa 0x3bc203ac8590026 0x6343208d5b058e) (w 0x152c394830d0316 0x403a85890016 0x3c42c89d90e56 0x65c008400b8026)) (q (w 0x21cc438847f03b6 0xea41b6879b0faa 0x216434780010023 0xa5c005807b0016) (w 0x2e009800f0002 0x283c0c680e900f1 0x56a009c0011ab6 0x99403ac8771db6))) (q (q (w 0x1ee000800b10b2 0x64c05d839b13f1 0x356c507886b0336 0x21cc43c853f0026) (w 0x1b72009c0010016 0xa5c2b48043017e 0xeec254404384ca 0x10c34a81690a62)) (q (w 0x1b843c98f210336 0x6dc16981830dde 0x18dc29f862b0026 0x56c438847f10f2) (w 0x1ddc2fb887310de 0x2764375872b02ce 0x196c1b6879b0faa 0x21641d489db04ca)))) (q (q (q (w 0x4007800b00f6 0x1c9c3498e488027 0x21cc0ad847f0022 0x46132836d0f36) (w 0x4ac000801310b2 0x442c80110016 0x16c02a886c8023 0xd414b83070c5a)) (q (w 0x9943158075086a 0x2164439847f10f2 0x1bac0b387db0022 0x276c3ac877113b2) (w 0x46000800b0752 0x17a009c2450bd5 0x21e422c84af05ea 0x1bac0b387db10de))) (q (q (w 0x21dc3ac877113b2 0xa1c01f8714806b 0x21dc14b826704ca 0x3c4398859006a) (w 0x160a01ac0010016 0x119c204866306fe 0x1b843cc83c510d6 0x9943178e0b0d32)) (q (w 0x442a6800f0bee 0x59c3ed87d10eee 0x1bac0ed825b0e56 0x2c43c885913b2) (w 0x391c1e68ff8807f 0x2c14b806304ca 0x21bc42c800f0002 0x27643758877007e))))))))) (q (q (q (q (q (q (q (q (w 0x3e01a800110e6 0x21dc132862f06c5 0x1de4005885910f2 0x3ee41fc400f801e) (w 0x4005877e806b 0x5ca000c00f0022 0x44238563012e 0x3e00088468017)) (q (w 0x154c0c6834b0421 0x1e3444b88c30362 0x20444c88951136 0x1f5404b800f012a) (w 0xee2008c00b0752 0x4404b800f0ac6 0x21b44b38252807f 0x152c1b58b5f109a))) (q (q (w 0x15341eb8001007e 0x158c0b940118022 0x10e0058052807f 0x1d643b88ad30b2d) (w 0xdb43cd83a913b6 0xd2c4574053887a 0x44403c8125031a 0xe640294055812e)) (q (w 0x11fc02a886d0daa 0x2d62029c09710e6 0x39ac1be405b812e 0x1b5c07480ff055a) (w 0x87c02b86bb1182 0x16c43685f10daa 0x2c04b86511f6e 0x1fda021c0430022)))) (q (q (q (w 0x12e202dc8730466 0x3d440f88f7f05ae 0x1e0c0d382830d9a 0x25c0078fb7034e) (w 0xfa008c0110086 0x44423803f802a 0x87c4bd40438002 0x44021803308de)) (q (w 0xfc00a87828087 0x444238043034e 0x151c07940118002 0x15201fc4bb19c2) (w 0x10e007800b0cae 0x230442c82b900a5 0x17c410f80570d76 0x25c04a80430daa))) (q (q (w 0x1d0a021c00b001e 0x1ab411840539bee 0x18247a884b303ca 0x69c00580971182) (w 0x10c008800f0caa 0x169c2e482928023 0x107423483f10732 0x1abc307863e80ab)) (q (w 0x15c04b860880af 0x152c3718d5f17b6 0x69c32a80110016 0x19c2005c00f0086) (w 0x44448286fd019e 0x9545f540118cae 0x1b5421e80090732 0x2c008886d011a))))) (q (q (q (q (w 0x1d2421c86288087 0x64436f863304be 0x103420881d903a6 0x188c05c81990446) (w 0x26441428ed10fee 0x3edc021806d010e 0x216443a887110ee 0x1ebc3ac877107ae)) (q (w 0x276c4ec896102ce 0x15e005800f0752 0x188a02fc3f50875 0xd2c2d683ed07ea) (w 0x76c21685590732 0x21cc438887708fe 0x1ebc02b885910ea 0x2c1d487d502ce))) (q (q (w 0x18e007808110de 0x21c76883a70445 0x258402b806300da 0x3a02bc00b13b2) (w 0x15e02b80639f6e 0x1d6099825913d9 0x1e608889050ce6 0x1d60ba80750df9)) (q (w 0x1ee03680870485 0x21e43af8d81104d 0xf5c021871d1322 0x674437805710b2) (w 0x59c3ed87590ee2 0x1fe00789d90dd6 0xdb43cd847f00a9 0x1634059405590e6)))) (q (q (q (w 0x15403680871206 0x258403f8873074e 0x67443789d9083a 0x15c005885910e2) (w 0x357202ac063001e 0xd944a482a70732 0x313c22c405783b6 0x18e02a84670caa)) (q (w 0x3a03fc0d102dd 0x18e43b886f00c6 0x25843cd83f500ad 0x27641b681dd10da) (w 0xf5c42c887304a6 0x3c233854d0016 0x21bc43b806300aa 0x19bc4a3882680af))) (q (q (w 0x1546098879087a 0xa6c436885900c7 0x15432a8057189e 0xd7c696408d801e) (w 0x18c21b8ed108da 0x2394436800b074e 0x152c578859f031a 0x25642c80550caa)) (q (w 0x26e007808d00ae 0x1b14046871d0d19 0x3c32a80570136 0x155202bc87700aa) (w 0x24f404382e51a02 0x35401a8868811b 0x313c41f877900c6 0x402b88470caa)))))) (q (q (q (q (q (w 0x36e408c403580aa 0xd443388b11406 0x19546278779107e 0x15402b8001108e) (w 0xd404a808c806b 0x21dc0008057108e 0x18c38e877c80c7 0x211c32a808d006a)) (q (w 0xd6000805500ae 0x1561eb83c30e99 0x404c7ab8f290d71 0xfba02bc18b0bd2) (w 0x39d45854063993a 0x141c21685c90732 0x21e40438eba812b 0x313c7db88750086))) (q (q (w 0x1dc449980350ca2 0x10e007875910de 0x3a407f82b51021 0x1ec03c807510da) (w 0x19447db887310de 0x27644b087590ec6 0x10c00780350016 0xb94413404390b2)) (q (w 0x24c087877a80f3 0x140403c80728137 0x216443a887310f2 0x14644fb40738016) (w 0x21bc7db88790012 0x10c01a800f1882 0x27e0a8828c80f3 0x2bd408c811d0fed)))) (q (q (q (w 0x21e404f886d09e2 0xd43ac89331882 0x21bc03c810710ea 0x7da03cc043001e) (w 0x1284055881104f2 0xc644368253092a 0x15341eb886f1322 0x27e01a8043001e)) (q (w 0x59c3d787db00e5 0x1e4007809f10de 0x27e7bd811880e7 0xc64099814510da) (w 0x1ea051c03517d6 0x216443980a30b0a 0x1e4021886f0016 0x2c62021c073001e))) (q (q (w 0x1934646854b196a 0x1c1c2d1848c80e7 0x10c005828f0222 0xd400786511f6e) (w 0x127424b83aa80f3 0xe3c281838b0282 0x21b421e84f10232 0xf5c42c887900f2)) (q (w 0x3c3288c4f0b42 0x19c203cc86f006a 0x3edc00581110e12 0x35ea051c0350ca2) (w 0x2db43918e7305ba 0x7741fa879f07c2 0x1e47db800b0146 0xf5c01b8cdf092a))))) (q (q (q (q (w 0x10c01a800f0ca2 0x30b433580568147 0x152c051858913fa 0x10c1eb803719be) (w 0xde03c8035001e 0xd4007868d19f9 0xde437803700f2 0x1bac43c87710ebd)) (q (w 0x209c62787db0eb2 0x17cc32887eb13b2 0x442c88470087 0x1e601b8057806a) (w 0x1bc0bd8375087d 0xdcc43680e90332 0x1d421b89030696 0x3b443fb83ed0022))) (q (q (w 0x25842d6854700f6 0x27641cc83bf10f2 0x1944170819f0a0e 0x21cc1d388711f6e) (w 0x442c8875108e 0xdc03c800b006a 0xe9c01f80948023 0x21c402b868d10e6)) (q (w 0x33f420e80350016 0x4401a800f0ca2 0x1d7c43c4011806e 0xda01fc64d189e) (w 0x3b5202bc0350f3a 0x21e47fc841b0c3e 0xfc439805701aa 0x1f6c3b886eb0f36)))) (q (q (q (w 0x1d644ec836d104e 0x216443a85f302ce 0xd401b80110016 0x9444ca8f2a807f) (w 0x152c42389fd19fa 0x3ad42c4800b0002 0xdc20e8ad704d6 0x4601f80350022)) (q (w 0x232014c2dd0051 0x1e7401c40378086 0xdc43a88730be6 0x4423808d10b2) (w 0x2e00580350022 0x3c4c2658b511ca5 0x22420e871d123e 0x211c7db808d0016))) (q (q (w 0x401a80110066 0x3fc36788068017 0x464528821023e 0x44460781a712ad) (w 0x40a01ac00b0226 0x44432b800b1f82 0x3141514037801e 0xb7407f8a130586)) (q (w 0x12546ed84a11022 0x2c43584570242 0x21d401b886d001e 0xb5c0e2403790de) (w 0x2435f81a50122 0xd632b80348073 0x237c303821d0aad 0x15dc20384750f5e))))))) (q (q (q (q (q (q (w 0x1fdc61d87eb075e 0x2164435887110ee 0x21da01fc86d0016 0x4440058871083e) (w 0x10e1d788df001e 0x21c401f857f0d9d 0x1d643b1800b10d6 0x3f0423a403f90da)) (q (w 0x1be2e38cca80af 0xd442d48fc91995 0xfa03ac0ef00de 0x21aa021c8750086) (w 0x1ee00580798f22 0x1b3c074811110da 0x862044c7590ec6 0xf4c1178067038e))) (q (q (w 0x24141a18b0d0556 0xe1479e8201031a 0x3440a5867b0696 0x402c2488aa91fd2) (w 0x16d40c588cb159e 0xd408880071b02 0x2c0b387db0976 0x15a033c2830ca2)) (q (w 0x21ac03d87f701d2 0x43426040578016 0x36043b3800880f7 0x19c02b886c811b) (w 0x1d643b1800f0112 0x21d443880370086 0x15e16880088087 0x15443e640678ece)))) (q (q (q (w 0x1fdc7b1844b050a 0x21b424a83b28113 0x1d7c43c830506c2 0x209c005886b10b2) (w 0x25ac3fb82e5012b 0xdb422587710e62 0x21c443b85770eb2 0x28e005887510d6)) (q (w 0x27144ab8027181d 0x2c08886570216 0x10c0518036804f 0x25443840a9801e) (w 0x25ac39887590ee2 0xdc04acefd06da 0x22443840a98152 0x226005887510d6))) (q (q (w 0xebc4a887550152 0x5b404640438086 0x3e4007408d834e 0xb9a055c0430153) (w 0x21e477580bb860a 0xb9441381e71d42 0x2fe43b88590016 0x33e3fb8f630bad)) (q (w 0xdc05f80d19da2 0x21ac021800f0caa 0x25443d987590eae 0x2ac1b6896b075e) (w 0x2ea06cc8750016 0x79c3af8879189e 0x19540058efd104e 0xdc06880bb90b2))))) (q (q (q (q (w 0x1d5c021800f0caa 0x25443d987590ee2 0xdb44b58731075e 0x2c43580ab01b2) (w 0x204437403790ea 0x2d44ce40439f0a 0x34040a3806d002a 0x21c43e08d811b96)) (q (w 0x21ac46c8c3910ee 0xdc42387790016 0x442380430002 0xdc019803e802b) (w 0x40518846807f 0x21ba00ac03f002a 0x246c0803f813e 0x372c6808133009a))) (q (q (w 0xdc3bc8001108e 0x2066c08fb28087 0x3e1404080430aa9 0x10e0008037108e) (w 0x10c1b6896b017d 0x10e0008847002a 0x1d5400580cf10d5 0xebc3d9809f92a2)) (q (w 0x5407c8ed10caa 0x21d40218001108e 0x340454a8a70802b 0x10e32882dd1b96) (w 0x3e1402182e50aa9 0x1afc7d886908147 0x51c16e80ff1a02 0x236461c8d811b96)))) (q (q (q (w 0x442386510146 0xdc00a80950147 0x1cc44b580ba812b 0x211c3ac836d0ee2) (w 0x5404a80a30002 0x19440144095806e 0x19443b380388053 0xe600088471b02)) (q (w 0x1d544a880950111 0xe600a8039075e 0x1fac1d787af013d 0x21d4328808d1da2) (w 0x211c00a809510b2 0xa409480390002 0x211c00a80a3012a 0x5a00ac001006e))) (q (q (w 0x3df454d87ed1982 0x8d200bc589185a 0x2154723880d095e 0xa600a8001109a) (w 0x73c06a82070959 0x3c0c0ba813304fa 0x2c38d8b7b0012 0x69405781d10a92)) (q (w 0x2147a8812d0052 0x5d201bc01500ba 0x12c39c86c50572 0x3d44350835d03f6) (w 0x250c39a4039802a 0x3540ce85048113 0x69401b80390112 0x4b402e8f510052)))))) (q (q (q (q (q (w 0xa600a80af010a 0xde00a800b04f9 0x59c3bb851710dd 0x35c6e540398016) (w 0x236089819c8113 0x35401c850510da 0x21ba01cc00f0112 0x25600587770fde)) (q (w 0x152401b803902ce 0x101426d40378052 0xe645488811002 0x2214451807101bd) (w 0x21b401c849f093a 0xebc3aa8477011a 0x1c600587590ee2 0x69404881fb1181))) (q (q (w 0x674437408d8006 0x54350808d013f 0x1412055c037001e 0x25404480d500e2) (w 0x3c01b81670156 0x3e140bc40298052 0xed201bc00f10ee 0x1b0c06e866d00b2)) (q (w 0x340404c86910036 0x3fc6e58d81028e 0x542d280950a2e 0x3c013886d0a92) (w 0x2c3ac893302ce 0x2b200dc86f006e 0xdc00d80598016 0xa4007802710de)))) (q (q (q (w 0x30a014c0a90037 0x4ea01bc86f106e 0xdc41388d71dd6 0x2c42c886b1ef6) (w 0x3c6098081006f 0x1c6437801b0052 0x12540a381111671 0x10243aa800910da)) (q (w 0x10141d78d81041a 0x21ac43b87f7006e 0x304c32a80290016 0x21bc038801b001e) (w 0xc1421282e68037 0x216417280c303ce 0x211c79584eb0016 0xa600d8001002a))) (q (q (w 0x29d201bcd8100cd 0x187432b8111086a 0x1a8413e808d05ce 0x209c0f38ea110f2) (w 0x152400a800b10b2 0x1c625283b280cf 0x1f6c007803700cd 0x3e43ac877102ce)) (q (w 0x2042033c877001e 0x2c435887100e2 0x21b400a83cd00e3 0x19c00d800f004e) (w 0x3a8413e88788103 0x2c42c882700b2 0x9c0408549002a 0x1f6c00780670052))))) (q (q (q (q (w 0x3a74408402982ce 0x51c0b780e900b3 0x18546c0886d0012 0x1d643b18015079a) (w 0x6c00780291826 0xe9c17b88728037 0x79c75088791dd6 0x2c42c886b104e)) (q (w 0x28f43b880290036 0xebc3ac87db0dd6 0x3c033816713b2 0xdc423401b90ee) (w 0x51c04c40298002 0x372c68088710aca 0x21bc61c8e7f01fe 0x2c4358d810ef2))) (q (q (w 0x442382e50fee 0x5cc538816e806f 0x16403880e91826 0x1d5c3b18037079a) (w 0x1de400a88770eb2 0x6c42380671b02 0x159400440378002 0x3f2202cc001108e)) (q (w 0x1bc0778ccb06a2 0x21cc361866c80df 0x7d425e87090732 0x152443881790012) (w 0x3e14005886b0ef2 0x134036813311b2 0x211c2aa8dcb1a02 0x73c08c40718002)))) (q (q (q (w 0x6342868873189e 0x1de432a80591cb6 0x134036813301fe 0x211c2aa8dcb1a02) (w 0x19c4ec89610002 0x16601b801b10b2 0x1640ce80711135 0x23647c287590ee2)) (q (w 0x19c00d8001108e 0x13ac08c4059806e 0x13404c8f2b00e3 0x2c6e58d010266) (w 0x6c4238779002a 0x13602c80670002 0x10bc00c89211f69 0x4a400a80331e56))) (q (q (w 0x16401b801b009a 0x4344f1816e8033 0xdc00c8001108e 0x204419a87f68033) (w 0x6e005886b10de 0xde40987911031 0x3d5c710884101c5 0x2e5c023818b2026)) (q (w 0x162429581a302ea 0x243388c0f028e 0x194400a80e10222 0x6a023c00b1b02) (w 0x3bbc43681670eee 0x10c0238d810012 0x6400a85330146 0x5ca00dc029001e)))))))) (q (q (q (q (q (q (w 0x6c609810d0d22 0xa400786511b02 0x2c435401b8032 0x35434d80108053) (w 0x3174062862d039e 0x59c3ed8477092a 0xb0c09681170016 0x3fc50980290ca2)) (q (w 0x3b341f281050146 0x3c16e801519fa 0x3b3443780190036 0x640078cfd05ba) (w 0xd403f8a748023 0xa603d800b0222 0x2bc02e80690c2d 0x1284197847707ea))) (q (q (w 0x148400a800b02be 0x3c67e81670eee 0x1484051802910da 0x6400d800f0ca2) (w 0x4a008c86f0022 0x16d4465818b121a 0xa0c00a80350976 0x21e2009c019001e)) (q (w 0x209c0f3802981ca 0x21b400d803590b2 0x4400987590ee2 0x2c05088588087) (w 0x3c0218f3d008f 0x4400980190036 0xd443640118152 0x152400a85a5004e)))) (q (q (q (w 0x6aa009c7590ee2 0x2c1d78a3d074e 0x3c008801b0026 0x3dec2df86d88017) (w 0x1dc442c886f03ce 0x3c5c881110eb2 0x11a008c01b0016 0x1dc443680351882)) (q (w 0x12ec39040138eb2 0x4440088017013a 0x2c00780150026 0x19aa007c0190036) (w 0x3c4c00b8c250a26 0x162400788470146 0x400c801b0016 0x149c4524001802a))) (q (q (w 0x3e17680008017 0x2008c26d0001 0x1a2c00040138656 0x5e0f58000802b) (w 0x200cc1f30001 0xbec000401b829e 0xd60a48000804f 0x2021c14d0001)) (q (w 0x1a2400040478622 0x1661988000809b 0x202ec3150001 0x78c00040678616) (w 0x1ee17e800080d3 0x203fc1e90001 0xbfc0004081865a 0x2364c080008113))))) (q (q (q (q (w 0x2007c00f1309 0x25dc00040958f5a 0x28e33280008143 0x2054c9990001) (w 0x2f2400040ab9a46 0x2d65f88000815f 0x205dc6770001 0x351400040bf8cf2)) (q (w 0x31670180008187 0x2067cdaf0001 0x296c00040d18d56 0x35e4f8800081ab) (w 0x206cc73d0001 0x331c00040db9d02 0x37e37b800081bb 0x2071cf8f0001))) (q (q (w 0x3f5c00040e58e06 0x3b6365800081d7 0x2077c6ed0001 0xce400040f38d2e) (w 0x40e399800081f7 0x2082cddf0001 0x233c000410b9376 0x45e2c080008227)) (q (w 0x208ec8eb0001 0x1d2c000411f931e 0x48e14e80008243 0x2092c3290001) (w 0x1b4400041278ed2 0x4b66a380008257 0x2097c5ed0001 0x20c400041398eda)))) (q (q (q (w 0x4f65f080008277 0x209fc4c70001 0x179400041418fbe 0x51650480008287) (w 0x2047c08f0001 0x8c00041478d4a 0x52651f80008047 0x20a5cd090001)) (q (w 0x3b84000414d85f2 0x5461848000829f 0x20a9c1610001 0x31c00041558f7e) (w 0x55e6d08000818f 0x200fc01f0001 0xa2c00041599f8a 0x57e16c800082b7))) (q (q (w 0x20b0cd4d0001 0xc3c00041638532 0x5b6110800082cb 0x1892000c3450001) (w 0x5de2fc88571a06 0x2e44e800b110d 0x5e600a8a2101a1 0x15240bc80bb01a1)) (q (w 0xe444640bb802a 0x34632880a08073 0x5e645484a71155 0x23c33a862100a5) (w 0x38fa0bec151012e 0x8c098417f89e6 0x8e04b817302fa 0x246086809102e9)))))) (w 0x223443d817f1055 0x263 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139511322582794408),(5,623991301299564728328202977312),(7,10268786822),(8,12282405043),(9,16980091061),(10,2056427),(11,15772000427),(12,15771984011),(13,1269899),(15,9799065713),(17,126457730220078),(19,12685041819),(20,1558384015374000154),(21,36271907132028932963270696),(22,9150625515225001607200),(24,65289816583986525561307271),(25,1761313),(26,1286299),(27,103371644007149792791822358),(28,614088989542130356399563874336),(31,123155772006426),(32,16576593967),(33,1269907),(35,137451571331226),(36,16577650735),(37,16846266539),(38,2072827),(41,579425459516324596575477219374),(42,9335174030111171854543),(43,100615112966190),(44,16980091037),(45,70727473672761117409411104),(46,137450900242586),(47,932323193627697223),(48,1117015863360159837),(49,76171219020335036124225678),(50,74961665660066904733777952),(51,103366039781530),(52,11611234350),(55,6937198172229487595736129382047766),(56,14831771674),(57,75264266387686887511220371),(58,846825948758482372526382702614),(59,76473745654668521614262319),(60,1540344329171296278),(61,16845873331),(63,11611234443),(64,12684992669),(66,9731956782),(68,12684976283),(69,9597706286),(70,1253523),(71,1035941725963640878),(72,100615649812526),(74,9113745528537058795663),(75,13892706350),(76,7600707155339020124207),(77,135254360318087),(78,1121520016703504534),(79,1117019166458962054),(80,2072822),(81,1126028563864248367),(84,1269894),(85,1286286),(86,8634112172071935148079),(87,2015467),(89,1062963870932803631),(90,9298240006267967471818),(91,9076838533986589491335),(93,1058472370095177774),(94,75264524642109967228846280),(95,9335106441476708581423),(97,16778756250),(98,6936795525814429106327),(99,127007955714094),(103,6936795525814429106322),(104,16980582583),(106,1761427),(107,137451370094746),(108,15772344503),(109,139104597409980),(110,76473708756678421285077164),(111,95117487751214),(112,14429692049),(113,15772475575),(114,1035946124077326383),(115,4340960596166344098156036932944019),(117,118209849516179),(118,9076834012794776084527),(119,619027148139990495860779696175),(121,9224218814200371298438),(124,15503646766),(125,9298285012024449794202),(129,9224425977034451271727),(130,129207784521867),(133,16980435127),(137,15772041355),(139,129204562903086),(140,6174728218),(141,8486430115491096485913),(142,1130540411842781353),(143,1112489724684222615),(144,9335106444225487724591),(145,139100503212171),(146,12684951709),(147,16979935389),(148,85772108693537),(149,129204831338635),(150,16712032487),(151,1080994218401956022),(152,856725237242064896876257919002),(154,871585959134056290582318923808),(155,138548935073852),(156,15772123275),(157,1126003271271604366),(158,1125999973810520210),(159,16980000925),(160,139100436144298),(161,16980041901),(162,1058449278740365482),(163,139104395952301),(164,14429905030),(165,137451101569178),(166,2072733),(167,13892821137),(168,1761326),(169,1117019713396113454),(170,1695883),(171,1286294),(172,100617327558790),(173,136901479989383),(174,9298276005922961293399),(175,2056419),(176,9224196289056281411735),(177,129202952192046),(178,1139543212648317067),(179,413),(180,53332488683552),(181,84672462856327),(182,139099832139930),(187,916151800548456154392152391734),(188,76171477274686090514276384),(189,47834259308566),(199,86321931567238),(206,1117019163707097185),(207,563012083009773610),(212,614085963796068064260956807200),(213,1630431723405295658),(214,8892371074009248358446),(215,1035920284480225327),(217,76171219020307545581469743),(218,62129386946608),(222,5111783788617615343604552839856278),(228,76171514199764864320848078),(229,36573843362474465589395478),(230,127005002620974),(231,138553498763357),(238,53332220182560),(240,75264524642109967228846224),(246,14161666199),(247,9298276029016866521177),(252,1053936882281431087),(258,76473450479681262699864120),(261,123157517369431),(265,8634085146068742012954),(269,626472622171607642554435346479),(273,1360113478899417102),(275,1360112928808026126),(276,5111788741284466863356222379483182),(283,41875671936745177963724667705815122126),(290,132503030833198),(293,7261870192064704909931283600498710),(296,797231703320035375),(302,32340795046248860879224838),(304,1085495068646301745),(308,69520835506133846121111594),(313,9298280541413661483223),(314,563008782595235866),(318,1139543212648317134),(319,100065759387671),(322,11142482000992471924750),(324,100948516049636716015927310),(328,9335137998015349579983),(333,1058472921126330575),(335,1396146674501828646),(336,66526292402201),(337,1135039062526771232),(338,1396146124410372118),(340,136901480046743),(343,9224457533573091926062),(345,1121496924475957398),(346,12618536770069743214614),(347,74357424232830199049347119),(349,9187586482048137052182),(350,136901547188390),(371,128657223434266),(372,1085462629361762350),(384,544988887400054809),(385,1139543212648005808),(386,139103322169489),(393,100953940049993599566864398),(401,8486511197880870289497),(402,9298280537012527620276),(414,240187269430939493262109589510),(415,463901001343385614),(422,139104395993304),(432,139103322177681),(433,7785340978),(438,416),(446,5906292758),(449,279801350429790208583092281358),(452,76473708761182573487054993),(453,68725986967626),(454,68727597629496),(458,1139539913442271385),(459,13208922725544895512623),(468,420),(471,424),(473,56630755123279),(483,113813212414094),(487,5050929127934261315144297748938774),(489,58830784872486),(490,1585335794821431328),(495,7785431122),(499,76473708761182572010143791),(500,1085494517749325969),(511,4612194984014454849553),(512,139104395993241),(524,108203325476540737525309487),(529,463901001410535438),(530,1139547061341741281),(532,563012083009585200),(533,1040445319886348313),(539,26391433527334),(545,481941791152136206),(548,12987016787981905428497),(550,139103321661585),(551,66527433523256),(556,138544975380512),(565,75263749811297729922900116),(566,1013424829015400495),(571,7600761199081552543776),(573,1540278906820018198),(575,15705358435),(593,100954161410852665025503246),(595,4612231015562065223712),(600,1837521979582971929),(606,104580348465810799044780058),(616,9298280544712330551512),(625,190221686292554),(626,1135039063197163580),(630,139104932864145),(636,138555109376060),(647,569520124632220564321810636822),(648,1121528813870399654),(653,1112521614883938509),(654,1540367976859639830),(655,3948067150369521066031),(658,76473782584190414391574709),(660,1139543212648317130),(664,1585320401323032608),(669,8855450586256848289936),(682,123155772538913),(693,75264524642109966758838415),(696,114905475416096),(701,37480648475195075696345126),(706,303),(712,113259362263121),(717,111230326070596812242288688),(718,1053968771003834382),(734,9335178537559492665549),(748,68727597703228),(760,70730646913613842086936622),(761,136904298848413),(765,1693422187489067096),(769,96768433111086),(770,137454725906571),(771,1657386792259289136),(776,563003285037121553),(778,132506252402845),(782,1558374127755739162),(803,833263249386504239),(804,103915459821614),(815,114363102060679),(820,8486322022506594091054),(826,1053956125546856494),(834,74357461319984127709069359),(846,1711436585126035516),(847,69823804979453883109654575),(849,792727003308638254),(852,9799065646),(861,113809789468718),(864,9187564044321865908271),(883,75264709150085300463771848),(890,3514641),(894,74357424232830199049273391),(902,10134544470),(908,74355911599817804133482543),(910,139104395993295),(911,12987588814957059964960),(914,623997044324487282064853745711),(917,3547447),(918,135254359793799),(923,70730646913613844368941103),(928,3099395317538511470598),(930,132502762119214),(934,9335174030111171772494),(935,13892796462),(937,1053939631060500527),(939,3514703),(940,428),(941,1666390692912095282),(944,609136323133386549133479051311),(945,3514711),(952,3514715),(956,704545),(965,111834272426525270594928690),(968,1540287703248658454),(973,3416427),(974,139104932864207),(977,1126029113486319786),(986,231461559664662),(987,74357461319992925412966534),(990,14564376598),(997,13577938674006771957840),(1001,118210855911559),(1002,3449191),(1004,1666460520424325170),(1011,128658297241650),(1014,1121528812863414441),(1015,871585959134056320822714048544),(1017,8486322008206566809616),(1020,12765849519379261808666),(1029,12618581870388051640342),(1034,1117015867252736089),(1051,138548934877277),(1052,1117015863091470423),(1054,12282183818),(1057,136345415245849),(1061,9150548930945954291766),(1065,8855473083357954695207),(1111,128658296061990),(1117,1108004270019067975),(1128,76171551088751611135631530),(1132,123155772473377),(1135,3481959),(1140,15200626076826045120544),(1152,4612231001814813843478),(1159,106394769969700992501547040),(1162,9335178522162168692904),(1163,74357239909520596572225683),(1168,138553566240924),(1169,14429667481),(1177,3514721),(1179,3449143),(1192,3481903),(1194,10335953035),(1195,74357424376960780288016518),(1197,968375087236792470),(1200,3547439),(1213,10335903790),(1224,9799065678),(1238,1540367422203813910),(1250,1108003719121911954),(1252,113811735593098),(1255,8486511163792654278743),(1256,9187586566721338212521),(1257,111230030490288337657126959),(1260,432),(1261,3449203),(1263,8634008583232654786698),(1271,14429642890),(1282,15101264077),(1290,132505379938511),(1293,13208332681418425950255),(1302,1139543212648317098),(1306,75264524642109967967109296),(1307,16712130787),(1308,16577749175),(1310,3481963),(1318,1693422187489067064),(1329,13892788359),(1334,113810661916807),(1339,1117016417008984216),(1344,14429905050),(1353,123709622509772),(1357,136904298930380),(1360,136351858401432),(1364,9298280544712330510548),(1365,1107986124788383891),(1370,12987016787981636993041),(1380,16577749207),(1401,1085494518957400233),(1408,1108004270019068039),(1412,74357424381469331744735432),(1413,8486466158589753508040),(1414,1121520017039089872),(1417,130307229155533),(1425,74357498236005668575887560),(1430,1080992019110232231),(1437,9298244509316563935374),(1440,26297235985448724523532298),(1455,9150666051479267893455),(1456,1135030815652741276),(1459,16779256039),(1461,16779256023),(1462,8486466158589753491595),(1469,12282159242),(1470,1126029114627145837),(1474,26297235985448174767718406),(1478,1121528813467541680),(1480,16779108535),(1481,14429593735),(1489,1108004270018576467),(1490,114912791191690),(1501,16779108567),(1502,9335178537559157080281),(1511,132506990485703),(1519,132506990739537),(1525,100615649910926),(1533,9298244509318174744777),(1537,1108004270019043463),(1555,9298280544712934490313),(1561,1135044011805515977),(1564,123155504037921),(1566,138554908508349),(1568,139104932946151),(1572,623997044508981743849286828232),(1575,16980558059),(1584,13892796561),(1585,1044962122311327951),(1598,626472924587538988652400615625),(1599,1842002487586930694),(1601,1666400588180938805),(1631,9335178537559492624589),(1637,188022394642454),(1641,12282183827),(1645,139104932864208),(1648,136903627759817),(1662,16779255991),(1669,74357424376960782502609030),(1671,121509860958346),(1680,9076883580981872033963),(1685,9113750042583590322314),(1687,100615649837190),(1701,1135011021960085660),(1703,98416425255046),(1711,1040455773166624934),(1721,16443482301),(1726,8486511180284925698087),(1728,12282208403),(1765,12282183833),(1766,1080981022584717456),(1770,113809789468807),(1777,118211392782471),(1783,12282388627),(1799,188030850367510),(1812,12987016787981905813536),(1818,1085491220020134100),(1819,1121523865061089449),(1827,136351656902713),(1851,10268844167),(1882,9187564043226247192749),(1884,8486430115490425069607),(1885,12987156414964926521376),(1896,131951059410991),(1909,139103993389239),(1918,136904298438801),(1919,123709554925713),(1929,136905372737756),(1937,1139543210835968173),(1941,132506252443793),(1957,1666400589724704818),(1963,1121528813870096557),(1969,113259361722383),(1981,10469777501),(1986,12282110087),(1999,72846414748457629229113520),(2005,113809789468811),(2011,13893034119),(2021,1040455771018616967),(2031,80274080784518),(2038,113809789468817),(2057,1121528813870252205),(2070,10470006877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521614 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15e00d804300ad 0xecc2a9865d07bd 0xebc2a188df087a 0x222444a8351112e) (w 0x19d4012805282fb 0x25c04786bb02c6 0x128408d405382a2 0x58e2ce886a811f)) (q (w 0x2ea0bfc08f006d 0x3f40bf40bb8046 0x3edc2f8418181d2 0x4cc173418382a2) (w 0x23435481708323 0x21dc3ac876300de 0x21b43a7816f01d2 0x7440d5406f82a2))) (q (q (w 0x58a0cac13d0327 0x1e4438419980da 0x1d8c436817501d2 0x1aa40a880530eb2) (w 0x28f40c9866880f3 0x1e40028199075e 0x14e05d815100a6 0x2ec02980230321)) (q (w 0x9d443c402382a2 0x14e439886b104e 0x46008802701b9 0x1ba013c01b0305) (w 0x34ba02bc02300ae 0x1be4bd80230122 0x1bc099802705cd 0x54402b8651015e)))) (q (q (q (w 0x176443740238046 0x125445d402790f2 0x1be7a5887880af 0x1a8a03cc04d16cd) (w 0x2f40de80c50192 0x9141748c330ad6 0x4740c590131eae 0x1b1403c854b0452)) (q (w 0x246011812d0c9a 0x2ee011806902a5 0x31205ec18902a5 0x25e04b86bb0c92) (w 0x21dc18b811709c9 0x5bc4bd80c51a9e 0x7340a880c70282 0x8c05e80230176))) (q (q (w 0x1a40e680088177 0x2f6021801b0046 0x2ee01180bb02a6 0x55a042c08501bd) (w 0x14da064c125018a 0x3734262867f1ae6 0x19fc074851c81bb 0xb8c06e8c3d01ce)) (q (w 0x19240458009011a 0x1d643b1864d00f6 0x25c15180c916ce 0x21405d8079039a) (w 0x6240c28069017a 0x1e60118151018e 0x1ee423827f0549 0x19c0678259011a))))) (q (q (q (q (w 0xea40c6893700f2 0x1934096854b0f6e 0x25c0e6886d0176 0x31c0c48069017a) (w 0x4a203cc02302a2 0x3140048081011a 0x21403c816f12f6 0x62403480bd039a)) (q (w 0x1e60a88023018e 0x5440638015055d 0x9e18b8026810b 0x9c033825900dd) (w 0x21b41d489db0282 0xc5c0408136804f 0x15d4425844e80df 0x1b0c12c8b23053e))) (q (q (w 0x391c037804700ce 0x1cac0138bfb011a 0x2142a5814113b2 0x63443b8189012e) (w 0x31c03482450c06 0x2440d6800902a2 0x6240c28745017a 0x1e40a88023018e)) (q (w 0x21ca011c02301f2 0x21c443b88470832 0x9640e8805c804f 0xa941ab825c808f) (w 0x65c0cf83d30af2 0x21c443c8873072e 0x6ec0ea802a80d3 0x10da015c423067e)))) (q (q (q (w 0x2544111406f832e 0x23440a24079875e 0x92c23d4085802a 0x24600a8b6a8117) (w 0x2f3c1f8806d00f1 0x119411c8349142a 0x36c18183c91a1e 0x14a40e880890d6e)) (q (w 0x8c51685dd02ca 0xf4a044c0150a92 0x7bc66540978af6 0x318c0e187608177) (w 0x62a05ec6531abe 0x17406b81a3002e 0x195400a895b058a 0xaf42cc8b2c818b))) (q (q (w 0x1492063c2db1c6e 0x61c19240138026 0x32615e86c1035e 0x22c2067c3b10209) (w 0x21e206bc89b07aa 0x138a06dc8770bf6 0x2d045c282890782 0x16410d40dd86a6)) (q (w 0x5bc00e809880b3 0x3f7c0b840df82e2 0x21bc7bd8e2881cf 0x4044ab40f990d6) (w 0x45e06f8022820b 0x6c004872d02e5 0x24cc07c8874823b 0x4960a680f98eb2)))))) (q (q (q (q (q (w 0x8c04c8d4f02e9 0x49609282a28253 0x4f413b818903f1 0x4a408141378206) (w 0x13c0b841418046 0x54e041817082a3 0x21d20b2c51f112d 0x4340ba8183803e)) (q (w 0x61e0aa8008830b 0x24cc75d4189824a 0x10ac0b441918eb2 0x53c04688371022) (w 0x21d443c886f0322 0x193409280a10312 0x152c2dd813c829f 0x24c1f9857302be))) (q (q (w 0x53c002836914da 0x11220a7c1250c9a 0x1fdc43a886f1ef6 0x9dc499813f01ce) (w 0x13462780130eb2 0x7b402b84588027 0x65c7d5812b115e 0x21bc43888470012)) (q (w 0x2554768805a80af 0x21e443780090256 0x4e011801310ea 0x4f4095807f0e6d) (w 0x4c361864f0012 0x4e0a781250046 0x114c006803d0e81 0x2ad405380a50706)))) (q (q (q (w 0x1fcc47484130892 0x24cc4b082851afa 0x27640b380790dea 0x1b40438ed10eb2) (w 0x21d405c810902ea 0x2fc12c87e6801b 0xf60038023189e 0x234057827f00d1)) (q (w 0x27643958875108e 0x21b401e83a90faa 0x53c0928023001a 0x234105400d8026) (w 0x4c006864f10da 0x544ef83f2801b 0xf604981708027 0x21b2006c125001a))) (q (q (w 0x49404d805b807e 0x3405480350266 0x1a4327805a80d3 0x360068133006a) (w 0x56407280c500e5 0x8c0888fab0012 0x125470740699f6e 0x48c3b180e9018e)) (q (w 0x48400487591f56 0x8c0268c4f1722 0x3403486511f6e 0x372c4084073824a) (w 0x21b443784590942 0x34092807300d2 0x4940068fb70152 0x15544aa800e801b))))) (q (q (q (q (w 0x5c400e814d11b2 0x7c0b8400f82de 0xad4437401f90ea 0x23440887790066) (w 0x3a43ac8763003e 0x1ce006801f82de 0x23642aa8e770151 0x3403980a5806a)) (q (w 0x152c34f8026801b 0xea43ea80af004f 0x49400680230092 0x3fb438f407390ea) (w 0x1d641be893301d2 0x21dc039886d093e 0x1ce092800d10de 0x3f4436883906f9))) (q (q (w 0x1cc6ea8de301d2 0x26a039c00d024a 0x2a401f886d0092 0x1cc099803501f2) (w 0x15340d4403f8046 0x27c437887710da 0xfc006814910ea 0x340028184801b)) (q (w 0x3edc092400d807e 0x3400d80430012 0x29400f400d807e 0x15d41e7400d801a) (w 0x21c423f8397032e 0x1dc392401f908e 0x31fc258403f8046 0x286c40882a506aa)))) (q (q (q (w 0x1f54438847f032e 0x21ac4ec83a90e56 0x3a4080886f108e 0x4ac2a5803f12ae) (w 0x8c32780090076 0x784056403b801a 0x2409589550a96 0xee00680230076)) (q (w 0x10f4278833d09c5 0x208407a83fd0766 0x243c40688131032 0x1dc43b1808f02fe) (w 0x1e42039c7591266 0x213440b889501e2 0x28dc13e807310fa 0x1d8c00a86c516ce))) (q (q (w 0x147c40d40778eb2 0x143a04fc80d1032 0x27c047884d01e2 0x21b41d489db0f16) (w 0x21340b28894814f 0x96405f807310fa 0x1dc2a5803f014e 0x2e404680d510da)) (q (w 0x34011803b000e 0x1ce09580088077 0x73c43b83011021 0x1d6449987ef01c2) (w 0x2eec026892300ef 0x652053c86f0076 0x41403b40c580e6 0x1e6c062804d0d86))))))) (q (q (q (q (q (q (w 0x21bc053803b06da 0x4f40a8800880ef 0x1b0c0d987b6814f 0x147c45240c5809a) (w 0x5e41d181770716 0x1d644998135087a 0x31443783a913b6 0x1dc43680a7009a)) (q (w 0x17dc01180730a96 0x18203bc03b001a 0x5740b4820500b2 0x35440a886d1c8e) (w 0x1dc046803b001a 0xfa448a40618046 0x5041fa84eb028e 0x7740b4815d0206))) (q (q (w 0x1c030854b018a 0x3406a881510da 0x8c03b808d0076 0x23c04f881280c3) (w 0x21b40308659015e 0x1dc046803b01aa 0xa8440b40618046 0x21b4030889b109a)) (q (w 0xec03b808d01aa 0x3ae430887f28077 0x5ac036800b044e 0x1d8c4b0818102ea) (w 0x21b413e875913b2 0x1b145b3864f146e 0x4f40e8800d0046 0x2e01d8005002a)))) (q (q (q (w 0x43c3e980491389 0x2f7c0324061800a 0x177462780590ab6 0x166006802304fa) (w 0x1de436881502b9 0xc03b8e7701bd 0x9f402c8548811f 0x2c030886d011e)) (q (w 0x2e01d800d0046 0x1408787d31389 0x6040b7409f8d86 0x3401f87590ec6) (w 0x4dc04f886d0a96 0x8c00180050016 0x13404f808f0076 0xc011800b026e))) (q (q (w 0x2e437803b000a 0x67201dcdcb0fdd 0x2c00a8cfd01c6 0x27e32b89c4811f) (w 0x29e0508a3904f9 0x5ac3ac89330076 0x5467e808f021a 0x23e437800b001a)) (q (w 0x222a063c6571a15 0xdf40e8888d012e 0x25e0c680e902c2 0x49c1b184771111) (w 0xacc03e804f04b2 0x19f4316809702ea 0x1fb416d8495057a 0x13434786510b2a))))) (q (q (q (q (w 0x226a04bc10b0246 0x39643e80e182fa 0x240638097033a 0x25e08580230242) (w 0x56c0b682091e45 0x1ffc3ad87fa818f 0x276c3c58039080a 0xfd406380e10752)) (q (w 0x1d5c4ed878b0626 0x8404f87590752 0x40c0ba825900da 0x25c001810d02d6) (w 0x8c02681210216 0x25e38c80668073 0x21ba063ca810015 0x85c0e786170ae2))) (q (q (w 0x1fc0338081041e 0x1fe1548b7b0316 0x1fc37e82590fb1 0xb5c16d83a913b6) (w 0x8c32881c90192 0x2c04780390a96 0x1fba03fc0c7001a 0x2054004880b12aa)) (q (w 0x1d8c07480ff020e 0x1fc0b787591266 0x2c0478039018e 0x7240b1407f801a) (w 0x24cc01d40818a96 0x2047e580e50eb2 0x5d40368021013e 0x1fc002810d02d6)))) (q (q (q (w 0x2c047854b0072 0xf8c1f3400b801a 0x2b241c481750a52 0x8662782910212) (w 0x84436802d0cb1 0x8c627851b0e9a 0x34005807307ae 0x21dc25388788043)) (q (w 0x17dc048802d90de 0x86010800d0b42 0x5bc43680f70415 0x2c01e802100e6) (w 0xe602480a08043 0xe4084804900ad 0x84011854b0d3e 0xe04015403b8016))) (q (q (w 0xe5c43c84591906 0x211c438887308fe 0xea44ed87d510de 0xee01d816e8057) (w 0xf60118d4f017d 0x5bc010800b02aa 0xf5c4c8817080af 0x2cec1b9801280ff)) (q (w 0x94410780668103 0x204036802a80cf 0x1fc00380cb0206 0x17dc011865b007e) (w 0x3401d80570a96 0x2a015c00b0042 0xe3406b407f80fe 0x1fc07b88151c8e)))))) (q (q (q (q (q (w 0x1d8c074802b0176 0xec43687591266 0x1d4c30b402b80ae 0xac0b7403b8096) (w 0x4e01280128057 0x140498dd5026e 0x8c010802b0006 0x5545bd40218016)) (q (w 0x2e0b780210016 0x205403b80591015 0x3f4074801516ce 0x43c43687590ec6) (w 0x22a010c00b0152 0xc8c43e884d06a2 0x1f54010817f06fa 0x27641d487630e56))) (q (q (w 0x43c07e886d0eb2 0x2c054802301d2 0x10c32980b68043 0xac044802c8057) (w 0x2c05485f70122 0x16c01085a1001a 0x8600580350266 0x21ca015c10f0055)) (q (w 0x1dc4437886b0ff2 0xd409980210eb2 0x33f401640218016 0x17dc2d08015014e) (w 0x472016c021001a 0x2c08886570086 0x464098404b8042 0x15e3ac87710426)))) (q (q (q (w 0x20c017824f0161 0x1941fa852308ee 0xbe3ac87710262 0x16644b84bd1111) (w 0x465f806b005d 0x51c026815b03f2 0x15c2758059106e 0x12c3ac87710152)) (q (w 0x340118021005a 0x2c01a801b0266 0xb6054800a8043 0x2240e7853110dd) (w 0x1d641db83f51266 0xd9c1e383f307e2 0x6c01680930056 0x34010800b006a))) (q (q (w 0xd4099805a8043 0x1da005c0210016 0xcc0078073011a 0x2c0b78171003a) (w 0x30e2010c01516ce 0x334c6e5800900fa 0x5c400e8021005b 0x273a010c00b02de)) (q (w 0x234408811b067e 0x7445bd8009108e 0x15243028d4f00ba 0x1de401180150042) (w 0x5bc0b8801d00da 0x13c09e40218016 0x1dc07b8009005f 0x3400780c5007e))))) (q (q (q (q (w 0x842a5816f003a 0x8c005803302e2 0x5bc0b8801d005a 0x1b401081630016) (w 0x294005803302e2 0x63c61c400d8016 0x5c400e808711b2 0x34052815502de)) (q (w 0x354039400b8016 0xc0a980de801b 0x7632682ba801f 0x32010c02f026d) (w 0x1ef41b0402d9502 0x2c0b780e9005f 0xfe81688788067 0x138c0bd804501b9))) (q (q (w 0x3ae424d843d0232 0x13e4096837d006e 0x1dc44b08227007e 0x1d644ec87570ec6) (w 0xcc074886d0172 0x1b418b805d03a2 0x5bc0b880c31a9e 0x1cc01680150046)) (q (w 0x210c70740338256 0x1d643b180e91022 0x9f4768403790da 0xda01fc54904d2) (w 0xde011803f025a 0x1a72022c46b1c69 0x1142758d0f16fa 0xdf413484951da2)))) (q (q (q (w 0x13e43ed8b670a92 0x3a400a800b02ce 0x8c43c80c1019a 0xc5c0e8803701f6) (w 0x4a40ba813b00ba 0x4ac43680330132 0xb400a802300e6 0xde4aa883c8067)) (q (w 0x21b43fb8f630945 0x1d643ab804590d6 0x12e01180a71dd6 0x5d4027c11f015d) (w 0x352c10b85c500a2 0x2400c81130272 0x5401b802d0096 0x41c04c8174805b))) (q (q (w 0xcc01b802d000e 0xa8443b402d8046 0x26477e80339022 0x4ac006886d108e) (w 0xb400580ab0046 0x2400c804e801b 0xb40ab800d1b02 0x8c0248c4e801b)) (q (w 0x2142f08d4a8033 0x52c02e81450b82 0x124690402d802a 0x1e411c8ed108da) (w 0x8c00c802d03a2 0x2c14d854918c2 0x66084817500da 0x1ea01bc27f1359)))))))) (q (q (q (q (q (q (w 0x21c40cb806f008e 0x310402a8ed1108e 0x27643b1872b006e 0x318400a80230eb2) (w 0x4b401b404790da 0x21c201bc7590ec6 0x2c2a025c84700de 0x8e40598b8d0b6e)) (q (w 0x13e011846d1da2 0x12c0278659015d 0xdc2a4802d03a2 0x2c6308023008e) (w 0x34039801910da 0x9fc48088768033 0xb6723881110f2 0x21b201bc4950f69))) (q (q (w 0x17cc42380d50066 0x2c00680730032 0x33c07185488033 0x1c747688078808f) (w 0x74403680ef01f6 0x1745f58d81020e 0x11c0ac80f30012 0x540068c610032)) (q (w 0x6aa006c00b0046 0x7441b6879b1776 0x66006804d027a 0x13445548dcd1619) (w 0x1f2a023c4bb0c9e 0x59c3d788750b22 0x11e00580470aea 0x10d43ea80e9003d)))) (q (q (q (w 0xdc458483a90922 0x11c0d98511184e 0x152c005864f0976 0x640738023001a) (w 0x21ac4e98878808f 0x293443b404b90e6 0x15b4438405190f2 0x14427d85750886)) (q (w 0x12443c8f6310e6 0x12c0d9886b104e 0x391c0b387af0fa2 0x342a580e7008e) (w 0x60a00cc0190046 0x2c00c80ab0c2a 0x6408a816e8033 0x14e421786e68033))) (q (q (w 0xdf424a853d16c2 0x24841b7868500ea 0x11e43687590ec6 0x1b0c02380371dfd) (w 0x3a401e80cb0206 0xea4003854b02de 0x37c011800b01aa 0x8c0068019000e)) (q (w 0x8c08580ac8033 0xffc43a403792aa 0x21ac43c87f710e6 0x724056403d9da2) (w 0x11e011854b007a 0x8da01ec9550079 0x36c2ba80ad0caa 0x20444368877094a))))) (q (q (q (q (w 0xf40b387d10a96 0x244aa8037008e 0x2c00680190292 0x6600c8cd30046) (w 0x19c30b4037830e 0x2c4c62489d10076 0x111406980a3082a 0x12ec04e8ce1122e)) (q (w 0x108a01dc0070c9e 0x21c42ba887504c2 0x391c0288847004e 0x1f443ea80390076) (w 0x5d403681670752 0x152c0118109017a 0x2c00c8c61001a 0x743ec4027806e))) (q (q (w 0xea44ed884704fe 0x1a1400f401d90da 0x40c0bd86c30696 0x7412c843d0a3a) (w 0x1c2a5802304fe 0xea43ea87590ec6 0x3401b800b10da 0xcc423401d804e)) (q (w 0x9c436801d003f 0x2a843238f9e803b 0x3b4075841516be 0x1a47d58009122e) (w 0x152c01181110cae 0x138a013c00b18c2 0x3a43b8817b00be 0x1d6421e84fb0852)))) (q (q (q (w 0x21cc41388751f56 0x272443c886d0306 0x16245b640339da2 0x27244c88b3b00c6) (w 0x2bcc128403987ae 0xe201dca351d6a 0xce6308033083a 0xec43a85850509)) (q (w 0x2aac03682b7031a 0xcc6f78beb020e 0x31842a5802301a2 0xce00585f30ca2) (w 0x2a8417581f9012d 0x2aac15f82b70346 0x37bc5f58107012a 0x9c0198037000e))) (q (q (w 0x8c0068019003a 0x1c0308022800f 0x54c0018116801b 0x15444384019800e) (w 0x214c303843d08f6 0x59c21b87630f5e 0x197c1fa841d0eb2 0x646ea804f01d2)) (q (w 0x545b3813d03a2 0x1c0a980050046 0x76005800d10da 0x4e04980131ba9) (w 0x8c00e813701be 0x1c0a980050006 0x10f425281ca803b 0x15d40da88ad103a)))))) (q (q (q (q (q (w 0x16ec05786590ade 0xfcc1fa841d08da 0x375407480250cbe 0x4f400c809314da) (w 0x140058023002a 0x391c006886d000e 0x4c007400d803a 0xc011800d026e)) (q (w 0x3a001c007000a 0x1c001810d1baa 0x3f407340038046 0x2b2002c08d02de) (w 0x152c0808183018a 0x5bc07e80730042 0x8c6e58171011a 0x3f40c38003000a))) (q (q (w 0xe001808d02de 0x2e9405a40058152 0x125429e8a05085e 0x5cc43680e906fa) (w 0x152400280831726 0xc00d8b6709da 0xba003c00b002a 0x20c0b980e91726)) (q (w 0x2e4c436802d0016 0x1e00380051f0a 0x2a6c2198c7d0a75 0x9f469587a30b8a) (w 0x2e9400a8b670a92 0xc00d800b19b6 0x5c0ad803e801b 0x2d9c011800d03a2)))) (q (q (q (w 0x9cc022400d802a 0x3c4c038886c801f 0x1d643ab800f0122 0x2c00a8b670266) (w 0xc002800d0046 0x1c340b9400d800e 0x2c2128183003e 0x3400180050086)) (q (w 0x21b40158870801f 0x211c00f8f630846 0x1ebc2cd40139da2 0x38c0538ed102ce) (w 0x340038023001e 0x1b140168040800f 0xa4413400f802a 0x21b43ac8771002f))) (q (q (w 0x34003800f01b2 0xc01a81330046 0xd40998052800f 0x3e7c28008801b) (w 0xb9c02484bb1601 0x1dc4004861d086a 0x6c099800b0eb2 0xc01180070086)) (q (w 0x3cac0978bbc8013 0x134436811909d6 0xc141b0800f14ee 0xc021801b0266) (w 0x340058009000e 0x2e8a007c0070006 0x187402489ef1526 0x4cc005802305ce))))) (q (q (q (q (w 0x16f400cc0030036 0x1d643b880a90026 0x3c0048023000e 0x3e005804d0006) (w 0x44162865705cd 0x62008c1430266 0x442de87590ee2 0x1408680010342)) (q (w 0x134007814303f2 0x8c003801b0016 0x1c00680030012 0xc421940018006) (w 0x281429e80051b9a 0xd42268395069a 0x2c00080030086 0x21b402486c4800f))) (q (q (w 0x1d643b88015002e 0x3e00b886c8013 0x4cc01180070011 0x60a003c003006a) (w 0x1407e81730802 0x400580030086 0x60018007001a 0x1e000879d0015)) (q (w 0x26024801f10d9 0x1c02680230d8a 0x167db8004800f 0x300a003c001000e) (w 0x1dc400784bb0c9e 0xd409980a90eb2 0xc0058001000e 0x2404d800e8017)))) (q (w 0x4cc05487590ee2 0xc0118005006a 0x1600580070002 0x40028a630151) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h32 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h111 h119 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2521614 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3913,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1083 18),Z2018,(R Z2881 u55 55)⟩,⟨⟨Z330,Z4109,Z330,Z330⟩,(R u18 Z1303 18),Z2205,Z3121⟩,⟨(R u79 Z545 79),Z1482,Z2345,Z3473⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),Z2665,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3939,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1151 u55 55),Z2047,(R u57 Z2922 57)⟩,⟨⟨Z373,Z4154,Z373,Z373⟩,(R Z1364 u59 59),Z2230,Z3209⟩,⟨Z594,Z1510,Z2435,Z3572⟩,⟨Z951,(R u45 Z1860 45),Z2700,Z3808⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4028,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1204 u32 32),(R u57 Z2080 57),Z3004⟩,⟨(R u65 Z434 65),Z1391,Z2258,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u45 Z638 45),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2488,Z3632⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R Z2748 u119 119),Z3839⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,(R u57 Z1245 57),(R u98 Z2157 98),Z3087⟩,⟨(R Z506 u66 66),Z1440,(R u45 Z2294 45),Z3328⟩,⟨(R Z719 u80 80),Z1779,Z2630,Z3721⟩,⟨(R Z1044 u17 17),Z1985,Z2783,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3918,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1103 82),Z2025,Z2897⟩,⟨⟨Z336,Z4115,Z336,Z336⟩,(R u82 Z1323 82),(R Z2217 u111 111),(R u127 Z3154 127)⟩,⟨(R u79 Z551 79),Z1493,Z2370,Z3493⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2678,Z3784⟩⟩,⟨⟨⟨Z146,Z3949,Z146,Z146⟩,Z1156,Z2054,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z382,Z4160,Z382,Z382⟩,Z1370,Z2236,Z3220⟩,⟨(R Z613 u80 80),Z1532,Z2452,Z3578⟩,⟨Z962,(R u45 Z1872 45),(R (R Z2722 u55 55) u61 61),Z3816⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4038,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1215,(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R Z3015 u114 114) u121 121)⟩,⟨(R u65 Z443 65),Z1397,Z2265,(R u63 Z3266 63)⟩,⟨(R u79 Z647 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3641⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2753,Z3847⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4064,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u57 Z1254 57),(R u98 Z2163 98),(R Z3096 u59 59)⟩,⟨Z512,(R Z1445 u96 96),(R (R u45 Z2302 45) u61 61),Z3337⟩,⟨(R Z723 u80 80),Z1791,Z2640,Z3733⟩,⟨Z1057,(R (R Z2005 u111 111) u119 119),Z2794,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3925 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1114 82),Z2030,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u79 Z343 79),Z4122,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1331 82),(R Z2221 u111 111),Z3194⟩,⟨(R u79 Z557 79),(R Z1497 u95 95),(R Z2377 u109 109),Z3536⟩,⟨Z924,(R u98 Z1838 98),Z2682,Z3791⟩⟩,⟨⟨⟨Z176,Z3956,Z176,Z176⟩,(R (R Z1177 u95 95) u119 119),Z2059,(R u57 Z2968 57)⟩,⟨⟨Z402,Z4167,Z402,Z402⟩,Z1377,Z2249,(R Z3224 u128 128)⟩,⟨(R Z617 u80 80),Z1536,Z2459,Z3591⟩,⟨(R Z967 u81 81),Z1894,Z2732,Z3828⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1229 u96 96),(R u34 Z2125 34),(R u127 Z3051 127)⟩,⟨(R u65 Z450 65),Z1404,Z2269,(R u63 Z3272 63)⟩,⟨(R Z669 u109 109),Z1763,Z2604,Z3682⟩,⟨Z1023,(R u98 Z1944 98),Z2762,Z3858⟩⟩,⟨⟨⟨Z304,(R (R Z4073 u32 32) u96 96),Z304,Z304⟩,Z1267,Z2179,Z3105⟩,⟨Z522,(R Z1469 u61 61),(R u45 Z2332 45),Z3384⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z1795 u97 97),(R Z2645 u119 119),Z3739⟩,⟨Z1065,(R (R Z2009 u111 111) u119 119),(R Z2802 u114 114),Z3896⟩⟩⟩,⟨⟨⟨⟨Z113,Z3934,Z113,Z113⟩,Z1126,Z2042,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z349,Z4137,Z349,Z349⟩,Z1342,Z2226,(R Z3199 u61 61)⟩,⟨Z569,Z1506,(R u63 Z2390 63),Z3542⟩,⟨Z936,Z1852,Z2693,Z3800⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4017,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,(R u57 (R u45 Z2070 45) 57),Z2977⟩,⟨Z406,Z1387,Z2254,(R Z3229 u128 128)⟩,⟨Z626,(R Z1552 u96 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3601⟩,⟨(R u18 Z974 18),Z1905,Z2744,Z3832⟩⟩,⟨⟨⟨Z244,(R (R Z4050 u32 32) u96 96),Z244,Z244⟩,Z1235,(R u98 Z2148 98),(R Z3068 u121 121)⟩,⟨Z489,Z1428,Z2275,Z3321⟩,⟨Z691,(R Z1769 u33 33),(R (R Z2620 u55 55) u59 59),Z3688⟩,⟨Z1037,(R Z1979 u55 55),(R Z2778 u50 50),Z3868⟩⟩,⟨⟨⟨Z319,(R (R Z4078 u32 32) u96 96),Z319,Z319⟩,(R (R Z1286 u81 81) u121 121),(R Z2195 u59 59),Z3117⟩,⟨Z541,Z1478,(R u45 Z2338 45),Z3458⟩,⟨Z790,(R u34 Z1801 34),Z2654,Z3759⟩,⟨(R Z1072 u81 81),Z2014,Z2870,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3914,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z2019,(R Z2882 u55 55)⟩,⟨⟨(R u79 Z331 79),Z4110,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1306 18),Z2206,(R Z3122 u128 128)⟩,⟨Z547,Z1483,Z2367,Z3488⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1814 34),(R Z2670 u50 50),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1153 u55 55),Z2051,(R u57 Z2932 57)⟩,⟨⟨Z374,Z4156,Z374,Z374⟩,(R Z1366 u59 59),Z2232,Z3211⟩,⟨Z595,Z1519,Z2446,Z3574⟩,⟨Z952,(R u45 Z1866 45),Z2707,Z3809⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4032,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1211,(R u57 (R u45 Z2083 45) 57),Z3007⟩,⟨(R u65 Z437 65),(R Z1392 u95 95),Z2259,(R u127 Z3253 127)⟩,⟨(R Z639 u15 15),(R u98 Z1735 98),(R u57 Z2499 57),Z3635⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R Z2749 u119 119),Z3840⟩⟩,⟨⟨⟨Z289,Z4060,Z289,Z289⟩,Z1247,(R u98 Z2158 98),(R Z3092 u59 59)⟩,⟨(R Z509 u66 66),(R Z1441 u96 96),(R (R u45 Z2297 45) u61 61),Z3331⟩,⟨(R Z720 u80 80),Z1780,Z2634,Z3722⟩,⟨Z1051,Z1988,Z2787,Z3881⟩⟩⟩,⟨⟨⟨⟨Z88,Z3922,Z88,Z88⟩,(R u82 Z1107 82),Z2026,Z2898⟩,⟨⟨(R u79 Z340 79),Z4118,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1325 82),(R Z2218 u111 111),(R u127 Z3165 127)⟩,⟨Z554,(R Z1494 u95 95),Z2371,Z3495⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),Z2679,Z3786⟩⟩,⟨⟨⟨Z158,Z3950,Z158,Z158⟩,Z1158,Z2055,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,Z1371,Z2240,Z3221⟩,⟨(R Z614 u80 80),Z1533,Z2456,Z3579⟩,⟨Z963,(R Z1875 u33 33),(R (R Z2724 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4039,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R Z3016 u114 114) u121 121)⟩,⟨(R u65 Z446 65),Z1398,Z2266,(R u63 Z3267 63)⟩,⟨Z652,Z1746,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3642⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),Z2755,Z3848⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4067 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1256 u17 17),Z2166,Z3099⟩,⟨Z515,(R Z1446 u96 96),Z2329,Z3339⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1792,(R Z2641 u119 119),Z3735⟩,⟨Z1058,(R Z2006 u111 111),Z2795,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3928,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),Z2031,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u79 Z344 79),Z4123,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1332 82),(R Z2222 u111 111),Z3195⟩,⟨Z558,Z1498,(R Z2380 u109 109),Z3538⟩,⟨Z926,(R u98 Z1839 98),Z2690,Z3794⟩⟩,⟨⟨⟨Z185,Z3957,Z185,Z185⟩,(R (R Z1179 u95 95) u119 119),Z2060,(R u57 Z2969 57)⟩,⟨(R Z403 u80 80),Z1381,Z2250,(R Z3225 u128 128)⟩,⟨Z618,Z1545,Z2460,Z3593⟩,⟨(R Z969 u81 81),(R (R Z1899 u97 97) u109 109),Z2733,Z3829⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1232 u96 96),(R u34 Z2128 34),(R u127 Z3061 127)⟩,⟨(R u65 Z452 65),(R Z1420 u32 32),Z2270,Z3317⟩,⟨Z674,Z1764,(R (R Z2615 u55 55) u59 59),Z3683⟩,⟨Z1025,(R u98 Z1948 98),Z2767,Z3860⟩⟩,⟨⟨⟨Z307,(R (R Z4074 u32 32) u96 96),Z307,Z307⟩,Z1273,Z2185,Z3111⟩,⟨Z528,(R Z1470 u61 61),(R u45 Z2333 45),Z3392⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z1796 u97 97),(R Z2646 u119 119),Z3741⟩,⟨Z1069,(R (R Z2010 u111 111) u119 119),(R Z2804 u114 114),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3935,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z2043,(R Z2911 u128 128)⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,Z1344,Z2227,(R Z3200 u61 61)⟩,⟨Z572,Z1507,(R u63 (R u45 Z2394 45) 63),Z3543⟩,⟨Z937,(R u45 Z1854 45),(R Z2696 u114 114),Z3803⟩⟩,⟨⟨⟨Z194,(R (R Z4019 u32 32) u96 96),Z194,Z194⟩,Z1189,(R u57 Z2074 57),Z2978⟩,⟨(R u1 Z421 1),(R Z1388 u95 95),Z2255,(R u63 Z3235 63)⟩,⟨(R u45 Z627 45),(R u63 Z1566 63),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3603⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),Z2745,Z3833⟩⟩,⟨⟨⟨Z276,Z4053,Z276,Z276⟩,Z1236,(R u98 Z2151 98),Z3071⟩,⟨Z491,Z1429,(R u45 Z2277 45),Z3323⟩,⟨Z693,(R Z1770 u33 33),Z2622,Z3716⟩,⟨Z1038,(R Z1982 u55 55),(R Z2779 u50 50),Z3873⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4103,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1288,(R Z2196 u59 59),(R Z3118 u128 128)⟩,⟨Z542,Z1479,(R u45 Z2339 45),Z3470⟩,⟨Z792,(R u34 Z1802 34),Z2655,Z3760⟩,⟨(R Z1074 u81 81),Z2015,Z2871,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z2020,(R Z2883 u55 55)⟩,⟨⟨(R u79 Z334 79),Z4112,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1316 82),Z2211,(R Z3123 u128 128)⟩,⟨Z548,Z1490,Z2368,Z3489⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R Z2671 u50 50),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u55 55),Z2052,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z377,Z4157,Z377,Z377⟩,(R Z1367 u59 59),Z2233,Z3212⟩,⟨Z611,Z1520,Z2449,Z3575⟩,⟨Z960,(R u45 Z1867 45),Z2710,Z3810⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,Z2094,(R (R Z3012 u114 114) u121 121)⟩,⟨(R u65 Z440 65),(R Z1393 u95 95),Z2261,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨(R u79 Z645 79),(R u98 Z1736 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3637⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),(R Z2750 u119 119),Z3842⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,(R u57 Z1248 57),(R u98 Z2160 98),(R Z3093 u59 59)⟩,⟨(R Z510 u66 66),(R Z1442 u96 96),(R (R u45 Z2299 45) u61 61),Z3333⟩,⟨(R Z721 u80 80),Z1789,Z2635,Z3724⟩,⟨Z1052,Z1991,Z2788,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3923,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),Z2027,Z2901⟩,⟨⟨(R u79 Z341 79),Z4119,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1328 82),(R Z2219 u111 111),(R (R Z3175 u109 109) u121 121)⟩,⟨(R u79 Z555 79),(R Z1495 u95 95),Z2374,Z3496⟩,⟨Z917,(R u98 Z1836 98),Z2680,Z3787⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,Z1161,Z2056,Z2965⟩,⟨⟨(R Z400 u80 80),Z4163,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1375,Z2241,Z3222⟩,⟨Z615,Z1534,Z2457,Z3582⟩,⟨(R Z964 u81 81),Z1881,(R (R Z2726 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4041,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1224,Z2117,(R u127 Z3049 127)⟩,⟨(R u65 Z447 65),Z1402,Z2267,(R u63 Z3269 63)⟩,⟨(R u79 Z656 79),Z1751,Z2594,Z3661⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),Z2756,Z3849⟩⟩,⟨⟨⟨Z300,(R (R Z4068 u32 32) u96 96),Z300,Z300⟩,Z1262,Z2170,Z3100⟩,⟨Z516,Z1447,(R u45 Z2330 45),Z3341⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z1793 u97 97),(R Z2642 u119 119),Z3737⟩,⟨Z1063,(R Z2007 u119 119),(R Z2800 u114 114),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1119 82),Z2039,(R Z2908 u119 119)⟩,⟨⟨Z345,Z4135,Z345,Z345⟩,Z1337,Z2223,Z3196⟩,⟨Z562,(R Z1499 u95 95),(R u63 (R u45 Z2385 45) 63),Z3539⟩,⟨Z934,(R u98 Z1840 98),Z2691,Z3797⟩⟩,⟨⟨⟨Z187,Z3959,Z187,Z187⟩,(R (R Z1180 u95 95) u119 119),Z2064,(R u57 Z2971 57)⟩,⟨(R Z404 u80 80),Z1382,Z2252,(R Z3226 u128 128)⟩,⟨Z624,Z1546,Z2472,Z3595⟩,⟨Z970,(R (R Z1900 u97 97) u109 109),Z2735,Z3830⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1233 u96 96),(R u34 Z2134 34),(R u127 Z3062 127)⟩,⟨Z455,Z1423,Z2271,Z3318⟩,⟨Z675,Z1765,(R (R Z2616 u55 55) u59 59),Z3684⟩,⟨Z1027,Z1955,Z2768,Z3861⟩⟩,⟨⟨⟨Z310,(R (R Z4075 u32 32) u96 96),Z310,Z310⟩,(R Z1282 u81 81),(R Z2191 u59 59),Z3112⟩,⟨Z532,(R Z1471 u61 61),(R u45 Z2335 45),Z3397⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1799,Z2647,Z3756⟩,⟨(R Z1070 u81 81),Z2011,(R Z2805 u114 114),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3936,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,Z2045,(R u57 Z2920 57)⟩,⟨⟨Z357,Z4140,Z357,Z357⟩,Z1355,Z2228,(R Z3201 u61 61)⟩,⟨Z575,Z1508,(R u63 (R u45 Z2396 45) 63),Z3546⟩,⟨Z948,Z1855,(R Z2697 u114 114),Z3805⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4022,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1192,(R u57 (R u45 Z2076 45) 57),(R Z2991 u50 50)⟩,⟨(R u1 Z423 1),(R Z1389 u95 95),Z2256,(R u63 Z3236 63)⟩,⟨(R u45 Z628 45),(R u63 Z1568 63),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3613⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),Z2746,Z3835⟩⟩,⟨⟨⟨Z277,Z4054,Z277,Z277⟩,(R u57 Z1239 57),(R u98 Z2152 98),Z3085⟩,⟨Z497,Z1430,(R u45 Z2283 45),Z3325⟩,⟨Z704,Z1777,Z2623,Z3718⟩,⟨Z1039,(R Z1983 u55 55),Z2781,Z3874⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4105,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1293 18),Z2198,(R Z3119 u128 128)⟩,⟨(R u79 Z543 79),Z1480,Z2341,Z3471⟩,⟨Z795,(R u34 Z1810 34),Z2656,Z3762⟩,⟨(R Z1075 u81 81),Z2016,Z2872,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3917,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),Z2021,(R Z2884 u55 55)⟩,⟨⟨(R u79 Z335 79),Z4113,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1319 82),Z2216,(R u127 Z3152 127)⟩,⟨(R u79 Z550 79),Z1491,Z2369,Z3491⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R Z2673 u50 50),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3946 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1155 u55 55),Z2053,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z378,Z4158,Z378,Z378⟩,Z1369,Z2235,Z3213⟩,⟨(R Z612 u80 80),(R Z1526 u32 32),Z2450,Z3577⟩,⟨Z961,Z1868,(R (R Z2721 u55 55) u61 61),Z3813⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4035 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1214,(R (R (R Z2111 u97 97) u109 109) u121 121),(R (R Z3013 u114 114) u121 121)⟩,⟨(R u65 Z441 65),Z1394,Z2262,(R u63 Z3265 63)⟩,⟨(R u79 Z646 79),(R u98 Z1739 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3639⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),(R Z2752 u119 119),Z3845⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4063,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u57 Z1251 57),(R u98 Z2161 98),(R Z3094 u59 59)⟩,⟨(R Z511 u66 66),(R Z1443 u96 96),(R (R u45 Z2300 45) u61 61),Z3335⟩,⟨Z722,Z1790,Z2636,Z3725⟩,⟨Z1053,Z1997,Z2793,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),Z2028,Z2904⟩,⟨⟨Z342,Z4120,Z342,Z342⟩,(R u82 Z1329 82),Z2220,Z3177⟩,⟨(R u79 Z556 79),(R Z1496 u95 95),Z2375,Z3524⟩,⟨Z922,(R u98 Z1837 98),Z2681,Z3789⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,Z1167,Z2057,(R u57 Z2966 57)⟩,⟨⟨(R Z401 u80 80),Z4164,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1376,Z2242,Z3223⟩,⟨(R Z616 u80 80),Z1535,Z2458,Z3589⟩,⟨(R Z966 u81 81),Z1882,Z2731,Z3826⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1227,(R u34 Z2122 34),(R u127 Z3050 127)⟩,⟨(R u65 Z449 65),Z1403,Z2268,(R u63 Z3270 63)⟩,⟨(R u79 Z658 79),Z1752,Z2598,Z3680⟩,⟨Z1021,(R u98 Z1943 98),Z2757,Z3854⟩⟩,⟨⟨⟨Z303,(R (R Z4070 u32 32) u96 96),Z303,Z303⟩,Z1264,Z2174,Z3101⟩,⟨Z521,Z1464,(R u45 Z2331 45),Z3349⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z1794 u97 97),(R Z2643 u119 119),Z3738⟩,⟨Z1064,(R (R Z2008 u111 111) u119 119),(R Z2801 u114 114),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1120 82),Z2040,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u79 Z346 79),Z4136,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1341,Z2224,(R Z3198 u61 61)⟩,⟨Z565,Z1500,(R u63 Z2388 63),Z3540⟩,⟨Z935,(R u98 Z1841 98),Z2692,Z3799⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3960,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R u45 Z2065 45),(R u57 Z2972 57)⟩,⟨(R Z405 u80 80),Z1383,Z2253,(R Z3227 u128 128)⟩,⟨(R u45 Z625 45),(R Z1547 u96 96),(R (R Z2482 u111 111) u128 128),Z3596⟩,⟨(R u18 Z972 18),(R (R Z1903 u97 97) u109 109),Z2736,Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4049,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1234 u96 96),(R u98 Z2145 98),(R u127 Z3063 127)⟩,⟨Z486,Z1424,Z2273,Z3319⟩,⟨Z687,Z1766,(R (R Z2619 u55 55) u59 59),Z3686⟩,⟨Z1032,Z1958,(R Z2776 u50 50),Z3866⟩⟩,⟨⟨⟨Z316,(R (R Z4077 u32 32) u96 96),Z316,Z316⟩,(R (R Z1285 u81 81) u121 121),(R Z2193 u59 59),Z3113⟩,⟨(R u79 Z539 79),(R Z1473 u61 61),(R u45 Z2336 45),Z3445⟩,⟨Z788,(R u34 Z1800 34),Z2652,Z3758⟩,⟨(R Z1071 u81 81),Z2013,Z2859,(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1146,Z2046,(R u57 Z2921 57)⟩,⟨⟨Z362,Z4153,Z362,Z362⟩,(R Z1363 u59 59),Z2229,Z3208⟩,⟨Z584,Z1509,(R u63 Z2399 63),Z3553⟩,⟨Z950,Z1856,(R Z2699 u114 114),Z3806⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4023,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1198,(R u45 Z2077 45),Z3003⟩,⟨(R u1 Z424 1),(R Z1390 u95 95),Z2257,(R u63 Z3246 63)⟩,⟨(R u45 Z637 45),(R u63 Z1571 63),(R (R Z2487 u80 80) u128 128),Z3620⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R Z2747 u119 119),Z3837⟩⟩,⟨⟨⟨Z282,Z4056,Z282,Z282⟩,(R u57 Z1242 57),(R u98 Z2154 98),Z3086⟩,⟨Z504,Z1436,(R u45 Z2285 45),Z3327⟩,⟨(R Z718 u80 80),Z1778,Z2629,Z3719⟩,⟨Z1043,(R Z1984 u55 55),Z2782,Z3875⟩⟩,⟨⟨⟨Z329,Z4108,Z329,Z329⟩,(R u18 Z1297 18),Z2204,(R Z3120 u128 128)⟩,⟨(R u79 Z544 79),Z1481,Z2343,Z3472⟩,⟨(R (R Z798 u15 15) u32 32),(R u34 Z1811 34),Z2664,Z3763⟩,⟨Z1076,Z2017,(R Z2880 u55 55),Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

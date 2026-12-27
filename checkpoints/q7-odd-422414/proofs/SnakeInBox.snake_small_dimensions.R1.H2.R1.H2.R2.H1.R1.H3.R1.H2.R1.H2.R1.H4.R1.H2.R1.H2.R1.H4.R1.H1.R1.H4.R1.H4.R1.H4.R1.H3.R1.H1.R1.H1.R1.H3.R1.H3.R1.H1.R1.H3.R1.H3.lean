import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2577763 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1071953480082866342) (lf 66526426882073) (lf 3440961)) (node (lf 25840603750411) (lf 136351858475160) (lf 193520556802128) (lf 3187075)) (node (lf 118207768879239) (lf 14564335817) (lf 7181262891) (lf 12215148598)) (node (lf 434217) (lf 123709085573265) (lf 136905573990584) (lf 15435874371))) (node (node (lf 2617434119) (lf 132503030849705) (lf 123709622493337) (lf 3359055)) (node (lf 96217938911367) (lf 1663171) (lf 1876195) (lf 9664544784)) (node (lf 10330573028832560988180) (lf 1679437) (lf 1657386792527921200) (lf 16643981347)) (node (lf 127005338443943) (lf 12470512450370236071954) (lf 3293443) (lf 131955220676686))) (node (node (lf 110510650499207) (lf 1499191) (lf 14967005339) (lf 3440993)) (node (lf 3422773267) (lf 56630687899719) (lf 1044962122311188646) (lf 10201415704)) (node (lf 10671579275) (lf 1504246261309063238) (lf 7718330451) (lf 12214337590)) (node (lf 7046832169) (lf 7852499029) (lf 3522841) (lf 136354475212896))) (node (node (lf 13624254603) (lf 1515577) (lf 1810637) (lf 3285391)) (node (lf 17044108140563) (lf 7896134315035445444742) (lf 136904835915945) (lf 10603724830)) (node (lf 15100797081) (lf 53331750412361) (lf 136905641320661) (lf 14362001472)) (node (lf 11745452171) (lf 119311441748119) (lf 3359023) (lf 16643981418)))) (node (node (node (lf 1597575) (lf 1450033) (lf 53332287234073) (lf 3547567)) (node (lf 43433863667727) (lf 1400987) (lf 123710025179345) (lf 83572547584016)) (node (lf 118209782145171) (lf 14564270217) (lf 16175177933) (lf 1597603)) (node (lf 15302197410) (lf 132505178579089) (lf 16443613405) (lf 16107044931))) (node (node (lf 13355786375) (lf 1466419) (lf 136904298930329) (lf 3539279)) (node (lf 6420178585566483398790) (lf 11953940565911115726914) (lf 1892455) (lf 86871619387416)) (node (lf 14563877015) (lf 14027432139) (lf 132507192107217) (lf 11677491246)) (node (lf 100617059360903) (lf 14295916691) (lf 3482023) (lf 14362124374))) (node (node (lf 110511187435657) (lf 1396146674501828630) (lf 122060556353690) (lf 3539297)) (node (lf 14161191059) (lf 98531217785703672605851654) (lf 66528037642343) (lf 11677319196)) (node (lf 15944730714125) (lf 131405666967755) (lf 134706483585203) (lf 117659958689846)) (node (lf 11342766217) (lf 16443416787) (lf 3440927) (lf 16107044965))) (node (node (lf 11476885643) (lf 35737953558553) (lf 15101321431) (lf 3482023)) (node (lf 30238650327059) (lf 1646665) (lf 132506789159081) (lf 117658348077086)) (node (lf 15033680024) (lf 62128917192781) (lf 2039929) (lf 15435874368)) (node (lf 7315267629) (lf 999917878962176198) (lf 3522863) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 62126769446959) (lf 119311441764505) (lf 3260741)) (node (lf 87420906365063) (lf 21475369008) (lf 1859683) (lf 100065222246416)) (node (lf 118209782145159) (lf 58829174317131) (lf 16175194287) (lf 15033720928)) (node (lf 30239724199943) (lf 132506252353681) (lf 16376496348) (lf 16643981379))) (node (node (lf 11208417415) (lf 133602945163411) (lf 9150593986187843240088) (lf 3359063)) (node (lf 10035389090457605750796) (lf 1679561) (lf 1612345848116068390) (lf 10201071640)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 1085498367919587536) (lf 123156980039726)) (node (lf 6715398561535624495238) (lf 16309182611) (lf 3178761) (lf 131955757547606))) (node (node (lf 1138699) (lf 101717107957911) (lf 1810525) (lf 3457383)) (node (lf 12013756563) (lf 113812943986823) (lf 66528037642313) (lf 14362001436)) (node (lf 17044242358287) (lf 8191291231262545068174) (lf 134156727763122) (lf 126456051843126)) (node (lf 15637815465) (lf 14832803989) (lf 3178789) (lf 16643981413))) (node (node (lf 24740957888523) (lf 66524816023605) (lf 1827023) (lf 3309941)) (node (lf 47832447049751) (lf 7047094345) (lf 9150634525732254580904) (lf 126454441230366)) (node (lf 319523) (lf 62128917192721) (lf 1693419988130136120) (lf 16643981376)) (node (lf 1360113478899417102) (lf 999917328870719638) (lf 3424565) (lf 1360113478899417102)))) (node (node (node (lf 2617319431) (lf 35737416572945) (lf 136903762043081) (lf 3211591)) (node (lf 113810124972175) (lf 614467) (lf 827491) (lf 113259361976336)) (node (lf 7896026202252887867526) (lf 113813212455051) (lf 1080995317645164718) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 8855446076609906933904) (lf 3187075) (lf 13825253454))) (node (node (lf 1122313) (lf 7852171315) (lf 14967087315) (lf 3539287)) (node (lf 1812111379) (lf 1876181) (lf 131407143526567) (lf 117657945423896)) (node (lf 1270030489893355530) (lf 15906480269) (lf 1085497268139327664) (lf 11677810734)) (node (lf 8486322024707295297670) (lf 6241820755) (lf 3522833) (lf 126458870415456))) (node (node (lf 5033385995) (lf 101167352135846) (lf 15101305045) (lf 3309929)) (node (lf 46731190542357) (lf 127008023109831) (lf 136905372803303) (lf 16643981340)) (node (lf 157232243326990) (lf 8781650092016033906830) (lf 66528306159701) (lf 136351656640566)) (node (lf 8560118009301034123400) (lf 1540279456911474758) (lf 3326245) (lf 133056342933606))) (node (node (lf 1171471) (lf 136901614297257) (lf 14966972575) (lf 3424633)) (node (lf 87421443301511) (lf 14027399367) (lf 7315742763) (lf 136350046027806)) (node (lf 1368227) (lf 123709085573321) (lf 136905641107641) (lf 14362894422)) (node (lf 97318524510351) (lf 53332287348809) (lf 3522871) (lf 97318524510351))))) (node (node (node (node (lf 1138823) (lf 1071953480082866318) (lf 66526963769429) (lf 3473729)) (node (lf 43432789794827) (lf 136351858360472) (lf 193520556769360) (lf 3219847)) (node (lf 118209782161559) (lf 15638077641) (lf 1941613) (lf 524323)) (node (lf 10773348927599370633250) (lf 132505178595473) (lf 136904768684216) (lf 15436636262))) (node (node (lf 4764917767) (lf 132503030849681) (lf 136903762026649) (lf 3440975)) (node (lf 113810124955783) (lf 1728707) (lf 1908965) (lf 131951059927056)) (node (lf 10330573028832560988168) (lf 6241755211) (lf 1657386792527724592) (lf 16644333688)) (node (lf 100616656707719) (lf 14430150867) (lf 3326211) (lf 133054732320846))) (node (node (lf 92919001325703) (lf 31339772698647) (lf 14966939803) (lf 3473761)) (node (lf 5570256915) (lf 56630687948871) (lf 1071984270166769830) (lf 131951596797976)) (node (lf 1302683) (lf 1504246261309063182) (lf 7718199347) (lf 12214362166)) (node (lf 7046897705) (lf 7852433429) (lf 3326235) (lf 15436914790))) (node (node (lf 10403045515) (lf 35737953558581) (lf 15101305045) (lf 3375473)) (node (lf 30238650343447) (lf 8486430125394151096454) (lf 128108608430249) (lf 10603749406)) (node (lf 15100797073) (lf 62128917192783) (lf 16443662549) (lf 15033172032)) (node (lf 95668988559498) (lf 122610110881943) (lf 3440943) (lf 133057014022256)))) (node (node (node (lf 1204363) (lf 35737416622125) (lf 66526963769369) (lf 3178821)) (node (lf 87420906365067) (lf 11946770586) (lf 15101321433) (lf 86871082516496)) (node (lf 100615985488007) (lf 15638012041) (lf 131957302001868) (lf 13825761358)) (node (lf 1368103) (lf 132506252353737) (lf 2007277) (lf 16107724912))) (node (node (lf 10134610055) (lf 11289920812058490978322) (lf 136903761928345) (lf 3162451)) (node (lf 7600770206283894702214) (lf 1646787) (lf 57731273252903) (lf 10939990040)) (node (lf 119307280507017) (lf 14832738507) (lf 132507192107185) (lf 13087653934)) (node (lf 127005875364007) (lf 16309215443) (lf 3514795) (lf 15369683030))) (node (node (lf 110512261177481) (lf 1396146674501730326) (lf 122060556288154) (lf 3309923)) (node (lf 10403111059) (lf 98531217821732469624815622) (lf 62129454243913) (lf 12214255644)) (node (lf 51129237069845) (lf 131405532717199) (lf 133605898215603) (lf 123157516910646)) (node (lf 15637749927) (lf 14832836821) (lf 3473695) (lf 16108003440))) (node (node (lf 13624369291) (lf 66524816023607) (lf 15101321423) (lf 3506545)) (node (lf 47830836371475) (lf 5436416071) (lf 136904835670185) (lf 123155906297886)) (node (lf 15033680016) (lf 53331750395921) (lf 66527500640313) (lf 868416)) (node (lf 1433647) (lf 8191327264458147414166) (lf 3277107) (lf 1433647)))) (node (node (node (lf 1597587) (lf 62125695688721) (lf 123709622509769) (lf 3293509)) (node (lf 96216999387271) (lf 175926222979120) (lf 106994141370980030466244642) (lf 9664200720)) (node (lf 6715326495144419672198) (lf 58829174300683) (lf 16040911055) (lf 15436374118)) (node (lf 56628540203047) (lf 8855446076609906966728) (lf 1958111) (lf 16644595832))) (node (node (lf 13355901063) (lf 16308920467) (lf 9150562459341049888920) (lf 3424599)) (node (lf 10035389090457605750792) (lf 1745097) (lf 1612345298024710182) (lf 10201096216)) (node (lf 1269787) (lf 15906513101) (lf 1085498367919587504) (lf 11677769774)) (node (lf 8486322024707362447522) (lf 8929188018558074372242) (lf 3293449) (lf 133055269191766))) (node (node (lf 1812062219) (lf 101717107859607) (lf 53332555767837) (lf 3506535)) (node (lf 14161240211) (lf 127008023060679) (lf 66528037642281) (lf 868380)) (node (lf 1288046537603203086) (lf 8781587041621250719886) (lf 1099011914909499570) (lf 12214681654)) (node (lf 12416524425) (lf 16443416725) (lf 3195173) (lf 16644874360))) (node (node (lf 42333143965709) (lf 66524816023593) (lf 1826975) (lf 3342709)) (node (lf 87421443301523) (lf 7047159881) (lf 9150666052578913616040) (lf 10604068894)) (node (lf 352291) (lf 123709085573325) (lf 1693419987324829752) (lf 13825065027)) (node (lf 1360113478899384334) (lf 1777753) (lf 3359031) (lf 1360113478899384334)))) (node (node (node (lf 1543626759) (lf 62126769446953) (lf 119311441666201) (lf 3342663)) (node (lf 96217938911371) (lf 680003) (lf 860261) (lf 117657408552976)) (node (lf 7896026205551489900678) (lf 13758980235) (lf 1974385) (lf 16107462768)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3195139) (lf 15369617486))) (node (node (lf 9740205152083657170950) (lf 7852204085) (lf 14832787659) (lf 3244381)) (node (lf 3422724115) (lf 1026937276964864194) (lf 1071984270166999238) (lf 123155503644696)) (node (lf 10671579283) (lf 8707854109071898132620) (lf 1990771) (lf 131953073193006)) (node (lf 1384489) (lf 7852433491) (lf 3326229) (lf 15033253984))) (node (node (lf 5033517067) (lf 101167352135830) (lf 15101305037) (lf 3342697)) (node (lf 10182981059645284720658) (lf 118211393151111) (lf 132506789404873) (lf 10940039198)) (node (lf 10671546511) (lf 1712209) (lf 66528306159669) (lf 548928)) (node (lf 1400875) (lf 1540279456911474710) (lf 3211559) (lf 136354877866086))) (node (node (lf 25840603766799) (lf 136901614297241) (lf 1843297) (lf 3449251)) (node (lf 100615985504407) (lf 14564270279) (lf 59930564976683) (lf 11677319203)) (node (lf 1400995) (lf 132505178595529) (lf 136904835801273) (lf 15033172035)) (node (lf 131403519221931) (lf 66526963769431) (lf 3350935) (lf 131403519221931))))) (node (node (node (node (lf 1204359) (lf 1071953480082833550) (lf 53332287332377) (lf 3506497)) (node (lf 25840603750407) (lf 1466539) (lf 1585320401323098192) (lf 3416479)) (node (lf 100615985488019) (lf 14027399305) (lf 62129722712109) (lf 1335360)) (node (lf 1384611) (lf 132506252353741) (lf 1121530463204868280) (lf 868419))) (node (node (lf 10134560903) (lf 132503030800529) (lf 136904298930377) (lf 3457359)) (node (lf 113811198697607) (lf 1859779) (lf 1941733) (lf 133050571571216)) (node (lf 10268893321) (lf 6241787981) (lf 1657386792259289136) (lf 100067235512366)) (node (lf 127005875314855) (lf 133605092925651) (lf 3350935) (lf 136353267253326))) (node (node (lf 110511187370119) (lf 30239992635415) (lf 14161633435) (lf 3490145)) (node (lf 5570453523) (lf 47834057990151) (lf 1071983720075411622) (lf 133051108442136)) (node (lf 1269907) (lf 1504246261309030414) (lf 134706483716307) (lf 13087719478)) (node (lf 11879653543) (lf 14564368595) (lf 3391773) (lf 868453))) (node (node (lf 11476787339) (lf 66524279136309) (lf 15101305037) (lf 3441009)) (node (lf 47830836387863) (lf 8486466154191170060422) (lf 136905372803273) (lf 13087522846)) (node (lf 15100747921) (lf 53331750412305) (lf 16712114389) (lf 827456)) (node (lf 3020251149) (lf 119311441649815) (lf 3457327) (lf 136355548954736)))) (node (node (node (lf 1335435) (lf 35737416622121) (lf 123709622509781) (lf 3195205)) (node (lf 96216999387275) (lf 175926222979120) (lf 123709890961617) (lf 10939924496)) (node (lf 118208171532423) (lf 8560262142083443769480) (lf 16175194343) (lf 14362001443)) (node (lf 30239724216359) (lf 123709085524113) (lf 2007261) (lf 16241279043))) (node (node (lf 11208351879) (lf 12282388627) (lf 9150593986187843240136) (lf 3277139)) (node (lf 7600842271574581174410) (lf 1679555) (lf 1612345848116297798) (lf 95667712540696)) (node (lf 14563877001) (lf 15906480331) (lf 132507057856721) (lf 113261375242286)) (node (lf 127005338427527) (lf 14430134419) (lf 3547567) (lf 126458199326806))) (node (node (lf 110512261243017) (lf 1396146124410372118) (lf 120960373571738) (lf 3359079)) (node (lf 12013723795) (lf 118211393167559) (lf 66527500755017) (lf 524316)) (node (lf 1279038238836817932) (lf 122609439662223) (lf 134156727894226) (lf 12214640694)) (node (lf 12416589993) (lf 16443449557) (lf 3490079) (lf 16241279077))) (node (node (lf 13624500363) (lf 66524279136297) (lf 15101321375) (lf 3539313)) (node (lf 30238650327047) (lf 7047028807) (lf 9150666052579048063176) (lf 10604027934)) (node (lf 123155906756752) (lf 62128917192777) (lf 1693419988130267224) (lf 16107044928)) (node (lf 26941189316623) (lf 999917878962176150) (lf 3309875) (lf 26941189316623)))) (node (node (node (lf 873787397950750854) (lf 35737416605713) (lf 136904298930391) (lf 3342661)) (node (lf 113809185431687) (lf 1597507) (lf 1035953273856082082) (lf 9664225296)) (node (lf 7895918115861830975622) (lf 12175328511995280900106) (lf 16040911023) (lf 868387)) (node (lf 56628003266567) (lf 8855378520966094717072) (lf 1949918) (lf 117661569302606))) (node (node (lf 13356032135) (lf 1089971177395601554) (lf 9150593986187843141784) (lf 3473751)) (node (lf 7674638247921714299016) (lf 1876169) (lf 131407277777123) (lf 13087473688)) (node (lf 17044376608787) (lf 14027432077) (lf 1085498367919390896) (lf 15369355310)) (node (lf 8486285992611741450374) (lf 1744981) (lf 3326217) (lf 136353804124246))) (node (node (lf 5033287691) (lf 100617327796375) (lf 53332555702301) (lf 3539303)) (node (lf 14161436819) (lf 118210990497927) (lf 108807456308923179341512744) (lf 16107044892)) (node (lf 157232243359766) (lf 8781650092566125297806) (lf 133605831098546) (lf 131953610063926)) (node (lf 15637881001) (lf 1761367) (lf 3260709) (lf 15435907174))) (node (node (lf 9664831626) (lf 66524816023577) (lf 14967038159) (lf 3252619)) (node (lf 100615582834835) (lf 5973286921) (lf 7315742819) (lf 131951999451166)) (node (lf 417827) (lf 132505178595533) (lf 136905641238745) (lf 13826023502)) (node (lf 1360112928808026126) (lf 53332287348821) (lf 3424567) (lf 1360112928808026126)))) (node (node (node (lf 2617368583) (lf 62126769446929) (lf 136903762043033) (lf 3162443)) (node (lf 113810124955787) (lf 811075) (lf 893029) (lf 123154966773776)) (node (lf 7896026205551422750854) (lf 13893197963) (lf 62129454063665) (lf 16241279011)) (node (lf 100617059377319) (lf 63227757764691) (lf 3260675) (lf 126457662455886))) (node (node (lf 84122371432583) (lf 7852171285) (lf 14832787611) (lf 3318163)) (node (lf 1812127763) (lf 1630279) (lf 1071984270166999206) (lf 15369175064)) (node (lf 10671579283) (lf 1695823) (lf 7852679251) (lf 133052584837166)) (node (lf 2751782921) (lf 6241853525) (lf 3424537) (lf 131956428636256))) (node (node (lf 9597722763) (lf 101167352037526) (lf 1843421) (lf 3244397)) (node (lf 14228299922) (lf 127007486173319) (lf 132506789404841) (lf 95668115193886)) (node (lf 999886538786652302) (lf 53331750412365) (lf 13724904574675183108148) (lf 1597504)) (node (lf 58827026571307) (lf 1540279456911376406) (lf 3309863) (lf 16107044970))) (node (node (lf 43432789811215) (lf 136901614182553) (lf 1585320401323098192) (lf 3506553)) (node (lf 118208171548823) (lf 15638012103) (lf 7181459531) (lf 11678277678)) (node (lf 1466531) (lf 114912858284177) (lf 136905574121688) (lf 15033983072)) (node (lf 131403384971407) (lf 53332287348761) (lf 3375425) (lf 131403384971407))))) (node (node (node (node (lf 1335431) (lf 1071952929991475342) (lf 66526963769417) (lf 3522881)) (node (lf 43432789794823) (lf 1466523) (lf 123710025212121) (lf 3383707)) (node (lf 118208171532435) (lf 15638143177) (lf 13429720636300764741676) (lf 1335363)) (node (lf 1876137) (lf 123709085556881) (lf 942187) (lf 1597546))) (node (node (lf 11208302727) (lf 97318457376912) (lf 123709622395033) (lf 3490127)) (node (lf 113811198828687) (lf 696397) (lf 2007269) (lf 136349106503696)) (node (lf 12416393367) (lf 7315628109) (lf 132507192107241) (lf 11677466670)) (node (lf 127004935774343) (lf 16309199059) (lf 3449251) (lf 123159664394326))) (node (node (lf 92919001391241) (lf 1396146674501828646) (lf 122060556353738) (lf 3514795)) (node (lf 12013707411) (lf 98530627489893313900199942) (lf 1908841) (lf 136349643374616)) (node (lf 1269899) (lf 1504245711217672206) (lf 134706483716275) (lf 113261912113206)) (node (lf 12416524455) (lf 14832804051) (lf 3359007) (lf 1876074))) (node (node (lf 13624270987) (lf 35737953558569) (lf 1843423) (lf 3457393)) (node (lf 47832447000599) (lf 8486466157489704943750) (lf 136905372803241) (lf 113260301500446)) (node (lf 10604445840) (lf 62127843434513) (lf 1117027414004498644) (lf 1876032)) (node (lf 7315234859) (lf 118211661586583) (lf 3506479) (lf 136355683172466)))) (node (node (node (lf 1597579) (lf 35737416622097) (lf 136903762043093) (lf 3227973)) (node (lf 113809185431691) (lf 21475369016) (lf 1013431976714764496) (lf 95667175669776)) (node (lf 118209782210711) (lf 1663051) (lf 16175194319) (lf 14362632278)) (node (lf 56628003282983) (lf 132505178546321) (lf 1941725) (lf 16241942642))) (node (node (lf 13355835527) (lf 16308953267) (lf 8265118743802991411352) (lf 3342675)) (node (lf 7600842271574581174406) (lf 1745091) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 14564139161) (lf 13758980237) (lf 132507057660081) (lf 117659421818926)) (node (lf 127005875298439) (lf 133605092909203) (lf 3383707) (lf 14362165334))) (node (node (lf 900803498022609030) (lf 101717107957927) (lf 122059885199514) (lf 3424615)) (node (lf 14161207443) (lf 127007486189767) (lf 66527500754985) (lf 13825064988)) (node (lf 1302559) (lf 8781650092566125297862) (lf 134156727894194) (lf 15369420854)) (node (lf 11879653513) (lf 16443482325) (lf 3522847) (lf 16242221170))) (node (node (lf 7453250302387237781643) (lf 66524279136281) (lf 1827031) (lf 3277173)) (node (lf 47830836371463) (lf 4899528713) (lf 8855486620552901755048) (lf 15369224222)) (node (lf 15033630864) (lf 62127843385361) (lf 1693419988130267192) (lf 16241279040)) (node (lf 1360113478899417126) (lf 999917878962077846) (lf 3326259) (lf 1360113478899417126)))) (node (node (node (lf 1105927) (lf 62126769446957) (lf 123709622509721) (lf 3162439)) (node (lf 96217938927759) (lf 581699) (lf 1089996469384528034) (lf 13087408144)) (node (lf 7896026205551489900690) (lf 13893214411) (lf 16040714415) (lf 1335402)) (node (lf 56628540137479) (lf 8855446076609906966672) (lf 3162371) (lf 123159127523406))) (node (node (lf 7305658333200028598407) (lf 3825639475) (lf 9150593986187708924056) (lf 3490135)) (node (lf 1204243) (lf 1745101) (lf 131407143526599) (lf 113259898847256)) (node (lf 17044376608779) (lf 15906611405) (lf 1085498367650955440) (lf 126455514972206)) (node (lf 8486322021408760414342) (lf 5973385299) (lf 3457297) (lf 15369764960))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 1567303803253391388) (lf 3211625)) (node (lf 29139004497941) (lf 127007083520135) (lf 108807751456828358694338600) (lf 16241279004)) (node (lf 157232243359758) (lf 8781650092566125265038) (lf 2007157) (lf 133053121708086)) (node (lf 15637749897) (lf 48934106488855) (lf 3309861) (lf 131956831289446))) (node (node (lf 13691363466) (lf 101717107875993) (lf 14967038111) (lf 3375481)) (node (lf 118207768879251) (lf 7047028745) (lf 7315742795) (lf 133051511095326)) (node (lf 811043) (lf 114912858316945) (lf 136905641238713) (lf 14362001475)) (node (lf 97318524510375) (lf 66526426882133) (lf 3506487) (lf 97318524510375)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 136904298930389) (lf 3342667)) (node (lf 113811198697611) (lf 1630403) (lf 958565) (lf 126453501706256)) (node (lf 1253401) (lf 927853687049044106) (lf 1657386792527921232) (lf 16241680498)) (node (lf 96218610196615) (lf 63227757748243) (lf 3285391) (lf 13825294414))) (node (node (lf 92918464454791) (lf 11363716797751741530132) (lf 14832722075) (lf 3375457)) (node (lf 5570224147) (lf 47834058006599) (lf 8781695141208057757862) (lf 126454038577176)) (node (lf 10671579275) (lf 44535523106831) (lf 7852679219) (lf 136351119769646)) (node (lf 3825606697) (lf 7852466261) (lf 3490073) (lf 133055940280416))) (node (node (lf 11476770955) (lf 100617260679318) (lf 1810645) (lf 3342701)) (node (lf 1237015) (lf 127008023044231) (lf 136904835915977) (lf 100066161770526)) (node (lf 10671562897) (lf 62127843434573) (lf 16712114419) (lf 13825065024)) (node (lf 58827026554891) (lf 1540278906820018198) (lf 3326247) (lf 16241279082))) (node (node (lf 43433863553039) (lf 101717040758936) (lf 193520556802136) (lf 3539321)) (node (lf 100615582834823) (lf 13490512009) (lf 7181459499) (lf 12214255651)) (node (lf 1859747) (lf 132506252353743) (lf 136905574121656) (lf 1876163)) (node (lf 792729753094504590) (lf 66526426882121) (lf 3408193) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc23f4c3ab07d1 0x141a3f5c69d0426 0x87439347ed893a 0x84434947ef8426) (w 0xd023f8c7ef0d1e 0xc0415d47f386c6 0xd6417c83548feb 0x1fe610e86a68fef)) (q (w 0x19323fdc07b03e1 0x1a1c2e3464d8d0e 0x5543fec5fd0b8f 0x1ee426487c08fff) (w 0x200e34385fc9003 0xa4c402c5ad0c0d 0xa4c2d58604900f 0x19ec33c48098b9a))) (q (q (w 0x15bc406c6011017 0x19e433d8664901f 0x16b433f46658a4a 0xaea408c5cf0ae2) (w 0x1a1c2f048138836 0x205e2e38676902b 0x206633c867b0c81 0x20762b8881b8906)) (q (w 0x18fa40fc4c90ad9 0x208e0ac88218b8e 0x1a1c33b48258906 0x169c33c8570904f) (w 0x20a6405881e8cf3 0x19da415c8210905 0xdc434f482d8c9a 0x18f42eb482f8fae)))) (q (q (q (w 0x20c615481830c26 0x20ce2b8880d0525 0x552328c5a90ca1 0x200c2f048359056) (w 0x209e41385f28bc3 0x111a41bc1cb09e5 0xca43fa48398756 0x198a41ec3571077)) (q (w 0xdf415d483f8d0e 0x20642b8437786ee 0x173e2d685ce9083 0x141c30786750cb9) (w 0x64c0f745078552 0xdc4332881e8cbb 0x96a332c4c9043a 0x8441494843845e))) (q (q (w 0x179433485ca908b 0x21261b88482908f 0xd62425c10107dd 0x18c225483d907a) (w 0x120c2b58524909b 0x17f431f86630526 0x5f41198014909f 0x214e087815c90a3)) (q (w 0xfba42ac26b048d 0x55a42bc2f90602 0x38c0ac4859908e 0x217622e876290b7) (w 0x217e2d485e503e5 0x12f2430c1590b96 0x10742c148638356 0x219e2af855090cb))))) (q (q (q (q (w 0x21a614887fd02b1 0x21ae3bc870f0029 0x1814436c6470c89 0x21c6148848110df) (w 0x189a439c6690c49 0x21d62f386278c8e 0x12022fac5a70be9 0x1c1400a48779042)) (q (w 0x1df400a47058eba 0xb641a747118e22 0x119423182ba90f3 0x118418b844a90f7) (w 0x1046208881290fb 0x1792409c86f0521 0x217c30145e58b52 0x1d7c28b872690bf))) (q (q (w 0x22061b982ba90ff 0x220e15082a3088d 0x92a442c6870be5 0x20342b84887904e) (w 0x222e40282909113 0x92c446c8850bf9 0x22462d585f6911f 0x1642449c5cd0496)) (q (w 0x18ca44ac4a5094e 0x22662e488978cf6 0x1a1c318489b87ba 0x172244fc677113b) (w 0x16b433648a18bea 0x181e30388a38a4a 0x22962e688910499 0x1c063a287010029)))) (q (q (q (w 0x188a2d6c5ad0bd1 0x229e1a283dd112e 0x1d843a4826b0f69 0x22ae23082ba9153) (w 0x1d2c3a483fb0eb1 0x22be44e863e915b 0x16022d5c5ab0b99 0x200c31845cd883a)) (q (w 0x1d8c13587c08c63 0x17aa458c74b1007 0x167e2ea822b0b3e 0x1c3e3d5870f0311) (w 0x1762459c60b0551 0xd122d2c1830b4a 0x157c2c045d98c42 0x22de253854e916b))) (q (q (w 0x50c0ae48b98942 0x22f61d683ec9177 0x97a45fc09d0e09 0x572460c17902fa) (w 0x1d7a461c13f0136 0xa8c1f848bf917e 0x16bc2ec48c5853e 0x18fa463c5fd0bb3)) (q (w 0x11e40ae48c98bb2 0x145c2ca48cb814e 0x233e2af854e919b 0x1652468c85f0521) (w 0x1a1c31048d388d6 0x21ea46ac63f0d0f 0x235e37786f50716 0x21ec15d8385091d)))))) (q (q (q (q (q (w 0x16042c1856509ca 0x236e28a859491b3 0x172a46ec55f0af9 0x137426148df90e6) (w 0x194431a48e18342 0x239628b88d291c7 0x2a21e8c3d101b9 0x239e1ab834f00ce)) (q (w 0x562474c29f05c9 0x1bbc3d588eb9136 0x23be33d862291db 0x229e37488a70dcd) (w 0x562478c31d088d 0xd143ca48f39012 0x16a4319862507ba 0x5642e485cb0b4e))) (q (q (w 0x1cac00a45a7914e 0x230400a46338dfa 0x1c2c00a46fd918a 0x129c2a6470b8eea) (w 0x78410148a78942 0x6d60bc81b49183 0x23d625184a70afd 0x23de07a822d04b5)) (q (w 0x23e618083070a6d 0x1cfa47dc5a90ccd 0xd5a47ec72f07f6 0x83c14948ff85ba) (w 0x240e0e381b29203 0xaea482c2db006d 0x206424249078746 0x24261ad8356890b)))) (q (q (q (w 0x165a485c5fd051d 0x42e8890d8d02 0x7740ef890f8306 0x2446263856e83bf) (w 0xa42489c40b0ae1 0x9ac3b549158bfa 0x178414849178fc2 0x165c000491983e2)) (q (w 0xcc1ab45978b32 0x92c41385728b33 0x17cc2d7890a904f 0x9a413586c68b5f) (w 0x6ce0bc81b28be7 0x246e392826b0e4d 0xaea48ec1430891 0x9bc2b8491f86f6))) (q (q (w 0x244e13789129243 0x12ca242c40b090a 0x223442a49238326 0xa4a493c293124b) (w 0x84c292492984d6 0x13242b9492b86e2 0x188641f8620925b 0x16422d4c5a90c05)) (q (w 0x73c482483f8aae 0x16a433341cf838a 0x24be13586e08b53 0x24c63ae826b0f25) (w 0x111c455c45f1155 0x24d644682489267 0x140c41f4937851e 0x24e60a28448907f))))) (q (q (q (q (w 0x80a49dc2cd1155 0x159c2c8493d838a 0x25061e483b2927f 0x5ba4a1c37b06ad) (w 0x14bc285494586fa 0x251e10f82048a5f 0xa2a4a4c4db0a61 0xa8c227494b8286)) (q (w 0x1a04315494d8542 0x253e26384ac8c57 0x123a30ec6810c39 0x29c319495186fe) (w 0x83c35149538146 0x7ac10889558e76 0x25563f8895492af 0x113a4acc26f0ee1))) (q (q (w 0x19ec327495b8756 0x144c16c835892bb 0x21e6289887892bf 0x15ba4b0c45b0575) (w 0xd41f84887910e 0xf2c15d49638062 0x259e166834e92cb 0x22fe3af80a3117d)) (q (w 0x13c24b4c32b0891 0x13c6298853503a2 0x25ae1e683090575 0x25b620684130575) (w 0xaea4b7c2db07e1 0x10042b84971884a 0x25d6114828a92e7 0x13ba4bbc4c70b05)))) (q (q (q (w 0x25e62be858103aa 0xd62440c3791101 0x17a24bdc517014e 0x71c0da45e99146) (w 0x97c4bec25b1147 0x1ad4355801492ff 0x4486860a8d57 0x15443d1460b8552)) (q (w 0x260628a8494921b 0xaea0c2c1850029 0x12442a749838716 0x261e117825e930b) (w 0x262613084c70afd 0x16424c5c22f0515 0x14a415d898d879a 0x13ac2be498f870a))) (q (q (w 0x125625084949323 0x12e0c3804b0575 0x11fa4c9c2fb05c1 0x191c33549959026) (w 0x265e1d583ec8cd7 0x1532425c4111095 0xf3e1d38449079e 0x26662be81d50b01)) (q (w 0x266e1f882fb07d9 0x2676124888d0525 0x1c94393873f1236 0x268603d8690933f) (w 0x167c0c149a38e4a 0xf6a2cfc2390a7e 0x142a4d2c1551132 0x11fa4d3c591065a))))))) (q (q (q (q (q (q (w 0x11440aa88219042 0x11bc4ad84470266 0x25a422749a98756 0x26ae072815492d3) (w 0x130a4d6c22f0aa9 0xc7a4d7c30305f2 0x26c6224844700d6 0x26ce12488a102b1)) (q (w 0xa3a4dac5490acd 0x22bc24148899112 0x108415d48af87ba 0x131c29b49b7884e) (w 0x9d414985730412 0x25c620f89709373 0x55a4c1c3851305 0x26ee03e83651056))) (q (q (w 0x1324205881b0ae5 0x11d416c83f09037 0x24f649e8206937b 0x18c1aa49bf8a2e) (w 0x19ac32249c180d6 0x19ae117854e8c8b 0x132e265836d0a3d 0x270e24188d50681)) (q (w 0x924448c8910c6d 0x271e46f8158938b 0x9224e4c2290491 0x27360aa89cb9142) (w 0x273e1ed889902b1 0x5524e8c3630a3d 0x274e078889b9136 0x12f24eac4670e61)))) (q (q (q (w 0x120a4ebc1a509ba 0xd8c39d49d986c2 0x277613b825c93b7 0x191428f49df8346) (w 0x185415449e188fe 0x278e09981548c2b 0x15f24f2c45108fd 0x3c40ac49e78a5a)) (q (w 0x27ae07388ae93d3 0x46231bc6470c6d 0xd8c4e149ed82c2 0x17e24f8c2c313df) (w 0x3c449b45f98c12 0xfa401983ec93e7 0xd54017834e93eb 0x27e601f80b493ef))) (q (q (w 0x27ee3938955133d 0xfa24fec5f90499 0x12024ffc9f505c6 0x27dc1724a0186c6) (w 0xfcc23f42e5869e 0x28161b185229407 0x6d2503c415091d 0x282612c825b0062)) (q (w 0x120a505c3710901 0x199e33386690c86 0x3c40aa4a0d8a3e 0xcdc199848e941f) (w 0x284e1d382ba9423 0x1574309863d0ce1 0x13242564a158552 0x286644b83da942f))))) (q (q (q (q (w 0x183c1544a1b8c82 0x12f401a82e08c1f 0x20dc2624a1d8976 0x13642be48378976) (w 0x2886302828e943f 0x278a511c55f0b21 0x72c2774a2590ee 0x28a607286ac944f)) (q (w 0xfa41f88103086d 0x184e30982a89457 0xa3a516c275051d 0x7a42834a2f9236) (w 0x28c640c856c8a0f 0x102c1f680f70d59 0x28bc3934a3387e6 0x28d646a8480945f))) (q (q (w 0xd9403e8a378686 0x19a42e581569473 0x1f41a286258c4a 0x28f60a3844e9477) (w 0x22ba51fc4510901 0x3c41244a4181ca 0x291622f85909487 0x291e39b8a170e75)) (q (w 0x15cc524c80d051d 0x1fcc477864e9497 0x1642327c73b148e 0x96448d446388c6) (w 0x291e43d859091df 0x2542526c2c30fe5 0xd6c241495188d6 0x294616c83e8949f)))) (q (q (q (w 0x2222529c89f07b1 0x1f40ab4a5584ea 0x296615e834494af 0x96252dc2690525) (w 0x37252ec25b0062 0x5fc24a4a5f818e 0x6c60bc81b0892b 0x159a0dcc1790371)) (q (w 0x5fc24b4567894e 0xb9e14f82e6892f 0x8d2170c29f05c1 0x5ec0f1423582fa) (w 0xece15183b283c7 0xb8a0dbc179036d 0x129428542e3853e 0xc7e150831e8a17))) (q (q (w 0x13b241dc2a11075 0x128c27744ed8946 0x13ce25184f289df 0x256a43ec47110f9) (w 0x11d443c495b88de 0x254e04e895290f3 0x25aa481c1791205 0xa8c4a0496b894e)) (q (w 0x25ee23c897a9283 0x264a4c0c17f1301 0x129c4da4993853e 0x281e2348a06936b) (w 0x157226ac49b09a9 0xa5c165455d893e 0xc5614c83148597 0x8aa26bc49b09ad)))))) (q (q (q (q (q (w 0xa6c1d0422b82ea 0x66e0b8819a8743 0xb220ccc1710331 0xa5c16342c9852e) (w 0x5de0bb8492858f 0x25ba249c47111e1 0x129429748f188ea 0x25be07f89de8a5f)) (q (w 0x167a46bc6e511ad 0x5cc0ef459f893e 0x1236246898e83bf 0x27aa46cc8f511b1) (w 0x1684000498f87fa 0x168e2d180008b43 0x22cdc59b0001 0x17440c140018b3a))) (q (q (w 0x17462e981828b3b 0x60a2e9c5d50305 0x17c411f41838bae 0x175630682a8847f) (w 0x1712154c6110551 0x19ec2de45c58d0a 0x8fe33d823e8b7b 0x16fa2dbc6690b6d)) (q (w 0x18242dc45bf8c8e 0x170630485c08b73 0x166a2ebc6810c2d 0x1a0c2e8459b8d06) (w 0x175634185d48ba3 0x22f8c6750c1d 0x19842e940018cc2 0xaa633082a88ba7)))) (q (q (q (w 0x16822d9c63d0b65 0x18f430945a18c7a 0x16d62fd85b48c13 0x170a2ddc5fb0b75) (w 0x17ec2ef45c38bf6 0x17be2fd85ee8bbf 0x522d1c5fb0b45 0x5fc00a417982f2)) (q (w 0x5ee0bd801482ff 0x520bec17d0029 0x1b6c00a45fb8e0e 0x183e38980148c1b) (w 0x52308c71f0029 0x1c8c00a46138e36 0x18f638b80148c2f 0x62200ac68d0029))) (q (q (w 0x340c44007800e 0x460088188801b 0x5da0c4c7090311 0x12520bbc499053a) (w 0x128424b4499854a 0x191e2508980892f 0x5fa330c3c91369 0xa542fd417f854a)) (q (w 0x6263bf81888bf7 0x1832297c3330a5d 0x1e0c307460d8dca 0x18463c786108c1f) (w 0x185a309c78b0c25 0x1e1c31e46178f26 0x5634b80148c7b 0x12322cfc1750b3d))))) (q (q (q (q (w 0xfdc304448d8716 0x294c40f43f787fe 0xe9c2b1854c87ff 0x1cac24a87350576) (w 0x9e01381b48cd3 0x19d6006800702f9 0x19ee1c283730a31 0x133626684cf1061)) (q (w 0x133e00280cf12fd 0x34c340c1e30515 0x16a429146838016 0x16842f645a98522) (w 0x1a1614385548bdb 0x1a36395849512d2 0x165234bc31b0895 0x27141ed467b8cf6))) (q (q (w 0x10cc0b086dd01e2 0x19ec247891b07e6 0xadc114822f0e4a 0x1cbc1cd866908b6) (w 0xf6a36dc73f0756 0x3c4383c571113e 0x1b7412d87251236 0x10cc09781610252)) (q (w 0x155c33d848f07e6 0x1cac24a86db0a9e 0x1cbc1cd845b056e 0x1cfc334868d0756) (w 0x116c33d848e8db7 0x92413487268cf7 0x39c1ed86390bf2 0x1c26114822f0e4a)))) (q (q (q (w 0x10a4356855f0a9e 0x1cbc36d867b07e6 0x1254346839b0756 0xb92334c6690e56) (w 0x142427842e5862e 0x153c1e485548cf7 0x1b6e31283468d1b 0x1652334c4670cd1)) (q (w 0xcf44d847138a1a 0x1cac39a82bb08b2 0x1c6e28985948e2f 0x19a438b871f8e5a) (w 0x1cac39a82bb074e 0x1c8e28584628e2f 0x56407780eb0b45 0x1c5e23387168eff))) (q (q (w 0x78a418c8fb0a45 0x824148498180ca 0xa4c4068572936b 0x14c410484c7101b) (w 0x1c31949df8a6a 0x15424f5c00d0022 0xd0a529c2290736 0x1f41b386258c4a)) (q (w 0x2616114898494c3 0x1ab42e484011431 0x261c06f80ff02a6 0x1b74319807d035e) (w 0x54e0998143028e 0x51c12c81af0c65 0x3c44794a19845e 0x1b74392891b00fa)))))))) (q (q (q (q (q (q (q (w 0x1fc4393814302a6 0xec4397868f0cd2 0x1cec396839b0756 0xe141b984470896) (w 0x116c23383870652 0x89a0a9c73f0e2e 0x1424298853509ba 0x13dc29142278a1a)) (q (w 0x1f41b3834314c7 0x180c47d85fd0d0e 0x27dc0a380a894cb 0x144c18b887d06aa) (w 0xa4c421891a94cf 0x2554533872d14ca 0x1b7434782270e76 0x584097812902ca))) (q (q (w 0xadc33487390866 0x119c22d848f0e7e 0x19a638b81530e4e 0x210e08481110c65) (w 0x2222533c50d0a61 0xcb45238a698aae 0xeac356844704ea 0xfcc3938669082e)) (q (w 0x119c39a872b091e 0x54c39f871708b6 0x19a60e2825882a7 0x111a535c1e31315) (w 0x119c50383ab0652 0x3944d24a6d88b6 0x29bc0a186dc94df 0xfcc21486ad0266)))) (q (q (q (w 0x111c225848f0736 0x1cbc511832d0666 0x119c22d815314da 0x201414741538e2e) (w 0x1c1e07387068e2f 0xd02536c7fd051d 0x1cda538c51f0c42 0x39c1ed4a73906e)) (q (w 0x1644281851e94eb 0x29e6016817894ef 0x1962383c26f0e0d 0x1c5c31c4a7b8c12) (w 0x174432b84d494fb 0x29fe0a1844a8ba3 0x18ca540c5870e71 0x1ac1f689f50196))) (q (q (w 0x29ca541c4470892 0x29ce39a82bd0586 0x171c40585fd1371 0x142c2c84a858b92) (w 0x112a544c565150f 0x1cf2545c30f0266 0x2a360a98a819502 0x111a547c5650b21)) (q (w 0xa4a548c39b061e 0x35426746078c0e 0x2a4e01783f0899f 0xb2a54ac5670b21) (w 0x120a54bc5d50c32 0x2a6e3028a9990da 0xb2a4f5c73513d5 0x70c26a401f803e))))) (q (q (q (q (w 0x2a7640286288387 0xf2c4c64a9f851e 0x6fc2b7498d952a 0x14ca269c4d30a4a) (w 0xd02550c5350606 0xd1a00fc343003e 0x2a8e16283dd0036 0x2a962b9823b0ab9)) (q (w 0x2a9e2b183a50a99 0xd02552caa50ad9 0x168a191c3250646 0xd141a080550036) (w 0xf7405f83a08037 0x70c2b840bf87b2 0x175432b81c38ada 0x17c431d84569553))) (q (q (w 0xb7c08083f088af 0xd0402a83148be3 0xd8c2414055868a 0x149419385068c77) (w 0x2a0a283c4c90a3e 0x11fa541c46f0756 0x2ab61478aab90de 0x4c2557c7170c91)) (q (w 0x246c4444ab194be 0x283c36e4ab38e4e 0x2ade1878342956b 0xf6a55cc5dd0331) (w 0x5042254abb8a7a 0x131417e84bc957b 0x1c940d78986957f 0x222413088ee9583)))) (q (q (q (w 0xa1c4f58727034e 0xcb431985910aae 0x111c4d88147028a 0x23be19e872b0892) (w 0x552221c4430d01 0x261c33f80df0b9e 0x18cc13081af0ae2 0x113409981451432)) (q (w 0x8bc2a885570886 0x267a50cc4730dba 0xca411485350412 0x164c18f832d0886) (w 0x155c1438550933f 0xd841ae83b91552 0x18fc4d2883508fe 0x278c2e485c71016))) (q (q (w 0x3c44cf844d0266 0x1ca43998a190e4a 0x11cc36e84a9067a 0x1cbc47e8a8111de) (w 0x27ca4cfc51b0e7e 0x8bc39287271236 0x1134036828b0452 0x11cc36e899f028e)) (q (w 0x1cbc47e8a8111de 0x29cc4e1499f8e7e 0x110c4d382b10a8e 0xcf439a830f063e) (w 0xd8c2c988fd0e5e 0x4cc41a44438e76 0x1c940788443089a 0x23bc23986dd1432)))))) (q (q (q (q (q (w 0x1cfc39788fd1502 0x110e4cf873b06c6 0xa2c2ab822f1565 0x51c226806d134e) (w 0x1cfc39a899f0886 0x1a02221ca8111fa 0x111419685910a92 0x3c456048ef863e)) (q (w 0x50c36e89a501be 0x18cc477844b0266 0x27ea4cfc3b10736 0x4640af850d0452) (w 0x5742ca828b01be 0x1c9c48d8a7c934f 0x27ee07883db13e7 0x262c39289a70dba))) (q (q (w 0x51c225806d00ce 0x1cbc39f899f0006 0xcf41d8839b11fa 0x4524cfca810886) (w 0x6944c3825904ee 0xa2c0f189eb0006 0x27ec3924a19845e 0x11cc22086dd1432)) (q (w 0x110c1cd83b1133e 0x2a0447e872f0e7e 0x984420847c8887 0x1cec2ab825906c6) (w 0x26b438985510972 0x283a420c595045e 0x4cc0a186dd1042 0x664115824c9043)))) (q (q (q (w 0x70c2b884d304ca 0x17ac2ee83a10776 0x42d0862f0cb6 0xf7409a833f0b46) (w 0x5540ac83db1546 0x1a1c44e88fb1016 0x190c32085cf0bf2 0x3c423f86490c7e)) (q (w 0x14403389a70dba 0xc7c03680030016 0x1c94410844f061e 0xcf437d87291082) (w 0x14ec47e872f0e7e 0x11842288a810952 0x1cac39a88ab05d2 0xc7a000c4430d92))) (q (q (w 0x16342a844d380da 0x21c2d08ab88bd7 0x93409b813504da 0x3c4507824902b2) (w 0x17ac114822f0e4a 0x11fc32485cf0bf2 0x1ca400084730dba 0x23f4397873f0df6)) (q (w 0x1b242288a810952 0x98451040018886 0x12e41b182591532 0x1c4c2a787270e76) (w 0x2086117858d0b2a 0xa4a4cfca1b08fd 0x57c393891b12aa 0x39c07886ad0dba))))) (q (q (q (q (w 0x18fc402889d07b6 0x1cec1b1847d0c92 0x10e441087130e4a 0x110c22880010736) (w 0x2a0447e872f0e7e 0x1cac24a89ac8003 0x110c4e987248887 0x112409981430dba)) (q (w 0x2a0400087370586 0x110a410c72f11fa 0xf72221ca810002 0x110c39280f113e6) (w 0x1cfc41084730dba 0x439b82c311fa 0x16342a644438e5e 0x110c3958821892a))) (q (q (w 0x28ba221ca810002 0x112c477806d1316 0x23be31c8805067a 0x114c1b080830c15) (w 0x11fc24181570646 0x1b7400b89e301d6 0x51c0a186330d92 0x1ca439988ef0266)) (q (w 0x18e42e783b10df6 0x225c320863510e6 0x1cdc161839b07b2 0x13c427485308647) (w 0x120c2c5835b13d6 0x276c39a822f0a9e 0x164c24a89f30906 0x2a0439f872b0646)))) (q (q (q (w 0xe6c1ec88970c82 0x1cdc16188fd0886 0x19044f2872f0002 0x110c1cd83d9112e) (w 0x1cbc00087370586 0xb7c1f7400191fa 0x110e11a828a8647 0x1a12278c2d507dd)) (q (w 0x4041f882df092a 0x26c415882b7086e 0x111c03581450c66 0x2a041d58a830892) (w 0x11bc23d833d0e56 0xa9c55246858002 0x169432f86730fda 0x15cc0f481bf0476))) (q (q (w 0x23ec4058525103e 0x11f44f086430c82 0x21dc0aa41e98992 0xa9e23785948477) (w 0x272232fca350fe5 0x9bc12446c98bf2 0x1fb6114822f0e4a 0x15542c48a670929)) (q (w 0x19242fc87ed0aa2 0xc1c06f86ad08fe 0xfa41f8841b0602 0x2082477c4510e56) (w 0x23ba410c3ab05a6 0x22ac41083e907e6 0x11bc39f87350e56 0x210439248218756))))))) (q (q (q (q (q (q (w 0x155c40f84850e6e 0x17e440587ed0aa2 0x11f435686490c82 0xfc41f9841b01be) (w 0x11f61b1845107d2 0x278427b84f50c9d 0xd8c37d873303d2 0x7a639d87370992)) (q (w 0x193c53884f50e71 0x18cc0a3895b061e 0x1cdc26481e91466 0x11f415e82d505a6) (w 0x208439d83631156 0x1144540853b0756 0x1cd4395846f0d0a 0xeca000c0010e7e))) (q (q (w 0xf620f4c44b01a6 0xe6c1ec447d8586 0x13d606a8682890b 0x119c2ca464f8766) (w 0x123c1c58a8c8d07 0x1bee2848a948d0b 0x34c399c31f0895 0x1fb64d883b30016)) (q (w 0xfcc2138a2907b5 0x210611782589043 0x1c22477c00113a9 0x134c14547098736) (w 0x50c4aac44b09a7 0x29bc0998954934f 0xe6c38489a70dba 0x109c39786ad1362)))) (q (q (q (w 0x23bc34283f30826 0x54c158833d0e56 0x1a1600087311502 0x269c35684010e11) (w 0xac423389b102c2 0xa42384c72b02a6 0x1fc438486dd14ca 0xe3434787390e4e)) (q (w 0x1cfc19e8467091e 0x43988a8102a6 0x1cba384c6850e76 0x1c2654087091506) (w 0x23ec2b8883f0a45 0xa4c30086031016 0x1c9c3f8836704ea 0x27ca41fc1630d1e))) (q (q (w 0x112c18f806d1316 0xe6c4108a6f0266 0xfcc158872b1362 0x1ab4209872f0916) (w 0x20fc36e8153084e 0x1c241f984270d5a 0x1cfc19e86850e76 0x43988a8102a6)) (q (w 0x6000873108ba 0x15602a861d1165 0x1642245ca7b09ad 0x1e452c461d8a12) (w 0xaea342c15d07de 0xc8a207c419081e 0xbec50e44198222 0x108c15d47098976))))) (q (q (q (q (w 0xcc43fa483f8856 0x7a422347f58796 0x131c2ba8a7683d3 0x255603b80b491df) (w 0x160a4d3c22d04bd 0x275627089c984f2 0x281a4edc2b31519 0x1c924f1c3290656)) (q (w 0x9e413e86ad01ce 0x27ee1d8855493e7 0x111a50cc0e302a9 0x288a50ec337065a) (w 0x140c4f04a2188c2 0x22ac39d8a2306c6 0x1cac263830709b2 0x103a4f0c3f30e6a))) (q (q (w 0x28a61d5846f143a 0x1cec1b1866711dd 0xaea333c3f309b2 0x28a451043318662) (w 0x27cc4f548ef881e 0x8bc39282491443 0xf6a514c2610452 0x28a42a8839b1442)) (q (w 0x192431f85f9113a 0x23bc397855f07e6 0x15fc23f872b0e6a 0x157c1f9873113c2) (w 0xf6a4f0c0011502 0x221444e824914a6 0x9e4392828f0bfa 0x9844f5872713e6)))) (q (q (q (w 0x278422886670afe 0x1cbc2af83f30e62 0x1cd40008a8111de 0x1fcc39d46678e56) (w 0xaec27e8a230a12 0x131c18384ad1156 0x21cc3288a290afe 0xf6431c86350bf2)) (q (w 0x15342a7839b078a 0x199c39b84950586 0x157c39c88ef0e5e 0x2a0439a872b07e6) (w 0x197a333c7310002 0x26644f5465f86c6 0x199c4f0c55f0e73 0x288a333c0011502))) (q (q (w 0xe9c45582bb0a12 0x27ce001811293d7 0xc0c510c45d091d 0x54c212855f0afa) (w 0x60008a810cce 0x600084670ccd 0x12ea277c1d109dd 0x7a2333c51305b2)) (q (w 0x15944bc4a29862e 0x23c3194a338566 0x438f4a35812a 0x294e1fe8a748e3f) (w 0x28a252cca890575 0x2a3c15d4a65856e 0x4dc3bf4a679156 0xa4098477f82ae)))))) (q (q (q (q (q (w 0x148a538c8e90066 0x8c1644a738c8a 0x11fa011c3db07b2 0x86c2d248199032) (w 0x4cc0ab4a75842e 0x29ee01681b094ef 0x1254544c3ab0a99 0x4396872b0e36)) (q (w 0x2a36540873f0abe 0x1b744a9c9531175 0x37c117872501e2 0x153c1cd80d507b6) (w 0x227438f84950a9a 0x4396872b0c7e 0xcac4b24a8f8abe 0x1cbc547847e9533))) (q (q (w 0x2a04398873f151a 0xc744d486dc951b 0x43968843021e 0x8bc48d484381be) (w 0x207c2b985570a9e 0x246e26486411016 0x1c7c39b849508fe 0x2a04398872b151a)) (q (w 0x15842a6471f8e76 0xec40a2844e8ac3 0x1c7c1f987389353 0x1ce639f8a810abe) (w 0x1cac3f4893b1505 0x1ce42b488fd0e6a 0x4396871f07e6 0x247a38fca810e62)))) (q (q (q (w 0xdec4b3437586ea 0x247e1d783ec8e73 0x24ee2bf81cd0a6d 0x16524b3c2330515) (w 0x1c7c000872d0a1e 0x2a3614384488e3f 0x154e2b183a70aa6 0x1c7a547c6090ce1)) (q (w 0x1c7e000872d08e2 0x2422554c3fb0905 0x32c4de4909857a 0xc1c41b4ab381a6) (w 0x28c42414ab98976 0x1bee15b86fa9463 0x1384560c27d0b05 0x2b1623885949587))) (q (q (w 0x20d2563c0010e5a 0x1b741ab8ac986b6 0x37c319810d0056 0x144c16c89bd1566) (w 0x205c4894acb8266 0x210c36e872502aa 0x18cc1f8810d01be 0x10dc2ab80d1059a)) (q (w 0x1254553854d0aaa 0x4cc20886ad1596 0x124c224873f062e 0xeac1f988ef088e) (w 0x1cc439a872b1506 0x11c4540871f08a2 0x2b12319c0010e5a 0x439688438a26))))) (q (q (q (q (w 0x191632285249507 0x23f2565c3711092 0x21f247ec3f313c2 0x153c28589e1850e) (w 0x2b36000872d0b22 0x4cc0a18ab50e49 0x28ba55ac449135a 0xd4418e844514d6)) (q (w 0xec41ff8a35057a 0x20142e78ab50736 0x212433f835b0d1e 0x1cfc48d881f0906) (w 0x1cec56685570abe 0x23f456384950a1e 0x18cc3978a830e6e 0x1cb43958a8108e2))) (q (q (w 0x1c7c22887310002 0x18ce22d8a2887ff 0x7a2347c0e70495 0x1c7e4b8841508b6) (w 0xf6c36e80df12a5 0x2ad41cd83b11042 0x19fc33b85cf113a 0x1cec5668557103e)) (q (w 0x144c2878737092a 0x104c39f872f158e 0xfcc5408153084a 0x11ac440845d091e) (w 0x439683ff13b6 0x26ca000c7350e56 0x15d42c8415381c6 0x1cae284853107ff)))) (q (q (q (w 0x25c2396c32903d1 0x11744a8473586e6 0xdc453988488e6f 0x191632284828e77) (w 0x1cfe01880cf02f1 0x125610281ad0929 0x1d62410c10d02b9 0xf1441e48fd84ea)) (q (w 0x246e47882db07de 0x2ab24a9c31d06a9 0x7c24edc40b04ea 0x8340c14a298bc2) (w 0x50c227420d8416 0x440068700945f 0x59a51ac0070e9e 0xf142a64a73936e))) (q (q (w 0x24c1024a81879a 0x2ad60d084c29507 0x2b1e4df81b7040d 0x23aa4b0c3cb12c1) (w 0x23541a148eb81ca 0x10c41598434959b 0x10d65478aa48863 0x203251ac74f1469)) (q (w 0x12c2406c2110992 0x6da416c573105a 0x23c3804a8f8396 0x21444fd4aa5812a) (w 0x8024fdc7450e02 0x19c42ae4acf8342 0x22ac2244ad18472 0x2b560c581f295a7))))))))) (q (q (q (q (q (q (q (q (w 0x1314263818b104d 0x17a40f94ad78976 0x2b6609e815c8bd3 0x9a449b4adb820e) (w 0x2b7e036844a95bb 0xa4a570c2550515 0x3340be488f911e 0x112c1e3833095c7)) (q (w 0x2b9617c8331889e 0xfb4171c2fb05c5 0xeac2aa4ae787e2 0x2bae0f0844295d3) (w 0x81a576c1ab04b9 0x25ea577c17b02f2 0x223a4bdc29f0542 0x72c0d8488f84d2))) (q (q (w 0xfba0d8c4bb098a 0x2bc616d88f1078a 0x130a47fc51311fd 0x41c3554af3860e) (w 0xb642624af58d72 0xd64572835495ef 0x2be616982ba95cb 0x243a57dc2d90361)) (q (w 0x25d20cac195031e 0x243e0f7824d03b6 0x1f0a4bac8f50fa5 0x2bf625084a30cce) (w 0x7ba52dc21114b5 0xbf41f745e18bc2 0x22141234aff860e 0x266413f4b018bfa)))) (q (q (q (w 0xbc1714b038b02 0x1312171c3f107da 0x2a52582c02d005e 0x22ac225832d07fe) (w 0x125c2608aff0576 0xc8c017802d118a 0xffe57f84ec8647 0x2c1e09e80cf02b9)) (q (w 0x2c26085810510d5 0x28f41d983c70895 0x462586c31d1617 0x207a587c0030016) (w 0x12642a74b118aae 0xecc58ac58d1627 0x2b9422583c70a26 0x78c005831d147a))) (q (q (w 0x1ee258bc1430516 0xb444a14b198326 0xe9c56949438a1e 0x62c0f74b1b8576) (w 0x144c1678af2963b 0x2c7e17e88e895e7 0x19aa590c2fb11d1 0xd9c51d4b238abe)) (q (w 0x1fc044868a9477 0x1b9c03d8698964b 0xb0c1a24b25964a 0x2ca61b38524964f) (w 0x1d2a506c3631419 0x2b342414b199632 0x23aa595c363159b 0x3c41ed4b2d8586))))) (q (q (q (q (w 0x2cc607889b2965f 0x1b9c3708a9f1499 0x2a7e37486f50de2 0x1d7a599c3630685) (w 0x147c29083630422 0x1d7c04486e08a3f 0xf642a084ac966b 0x1506161889d0c9a)) (q (w 0x1f3c00680070c21 0x5ec0bc8200966f 0x2ce60c4800d000e 0x2cee2c985171361) (w 0x80c100806314f1 0x2ce60088b3894f3 0x1bbc003800d0c19 0x1c1259ec6ef0022))) (q (q (w 0x7840038b3f8022 0x3459f4b418ece 0x97a59fc767000e 0x1c125a1c1a901fe) (w 0x14441004b458142 0x2b660798ad8968f 0x15c25a2c09b1689 0x4fc38248199032)) (q (w 0x2afc1704b498276 0x1da416187609697 0x7340e38200969b 0x2d4615e84c4969f) (w 0xc7a46ac8d50905 0x2d4e2278969014e 0x2d560e681c703fd 0x2d5e1b283710f41)))) (q (q (q (w 0x14da5acc6470a9d 0xdc440d4b5b9306 0x2d7e343834296bb 0x2d862278969063d) (w 0x4345b1c0a102b9 0x2b6a5b3c47716cb 0x2d9c0bd83ad16a6 0x78423b8143129a)) (q (w 0x2d4e0d4825e95b7 0x1bf25b3c32d12d9 0x43c23b808b0122 0x2dae286849896d3) (w 0x256a5b6c2c30e8d 0x27d40894b6f80ce 0x6b41024b7187da 0x67c5414b73960a))) (q (q (w 0x67c04981fe96eb 0xe3415d4b77843e 0x14b41c94b79870e 0x8121c9c3330606) (w 0x164c296c02b0062 0x97412c8ae316f7 0x16041838a2696fb 0x6401d4a278afe)) (q (w 0x16cc0c1401985ea 0x2c405981e50032 0xe5c158839883cb 0xe5e0e6853285eb) (w 0xe6604780950c19 0x16ce10884c90a41 0x120a5bfc2251679 0x14344a44b819026)))))) (q (q (q (q (q (w 0x2e0e23389b09293 0x14e25c2c5870ded 0x26442c18589039a 0x1b9443d88d7084a) (w 0x235e273851b0dde 0x1bcc5c2c55f1709 0x1a3a5c4c999170f 0x192437481930bf2)) (q (w 0x11fc20786dd0de2 0x14dc28485110a1a 0x73435486df0a72 0x139c130827d04f2) (w 0xfcc46b86eb08a2 0x1a3e37286ef0fea 0x1bcc3478b850afd 0x1bca347c4e71712))) (q (q (w 0x260c24746dd8b0e 0x164c28789b091af 0x120c1cd835b0a6e 0x181444e886d14a6) (w 0x1b7c374828f0bfa 0x73420786e10d52 0x1424130827d04f2 0x1bbc37285910afe)) (q (w 0x1bda5c2c3f309ce 0x2e1c5c246dd8dba 0x2dfc0b3468f8d1e 0x10a41c285090a72) (w 0x1b9434786eb12e2 0x2d6a347c4e70dde 0x2e225c2c8d70b26 0xaea347cb3d0d1e)))) (q (q (q (w 0x8244034b87871e 0x75418384f2900f 0x138425e457b8af6 0x2e2e43a81f29713) (w 0xd4a383c4010e0d 0x1be21a8c3510b26 0xd4e1f983fb0b06 0x1aba5c6c50f0a6d)) (q (w 0x13ca5c7c7590802 0xfec4ba4b918606 0x100435d4b938f6e 0xff43e04b9587f6) (w 0x1ae25cacb950d8e 0x1aa25cbc7a70816 0xadc1ca4b998816 0x2e5c3da43958566))) (q (q (w 0xff43ca4b97972a 0x1bf44354b9b8d6e 0xfa417e89fe973b 0x1eec1fe86c0973f) (w 0x1b141fe87be9743 0x81403282009747 0x7440e58204974b 0x4fc09d8b9c974f)) (q (w 0x5625d4c10f10a6 0x26c4604bab8b9e 0x2ebe16188ae975b 0x128424c81a11671) (w 0x2ece22884489763 0x126c14b82bf0915 0x1d541b187468917 0x2ede0308076976b))))) (q (q (q (q (w 0x25825dcc0890e8d 0xadc21749618826 0xa9424b4bbb8562 0x191e1528646892f) (w 0x1fa239fc2a30e7d 0x43c58447e988de 0x214e23b88529613 0x2a624afc47512bd)) (q (w 0x6f400c4a998542 0x6f604c83988033 0x29121ccc47514a1 0x14344704a458ac6) (w 0x1ce623a873891c3 0x2b4233ac0110ce9 0x11cc5834a518a7e 0x2bc623a8af095a3))) (q (q (w 0x2bda567c515159d 0x4445a94af78a26 0x212e004884a960f 0x28ca4d8c8831361) (w 0xa8c4f54a338572 0x2b1e28b8ac693d7 0x2bea198c94d0661 0x23d45134afb8a26)) (q (w 0x122e161848a944f 0x1252172c2b105c9 0x117c2a944958c8e 0x246e004891a8aa7) (w 0x652572c47115c9 0x126c266419582e2 0x1fb644187ec899b 0x1a1238fc41f0e3d)))) (q (q (q (w 0xac191468588ee 0x2c5e2388b168647 0x2b60568003015d 0x2be08b80050235) (w 0x19d208bc50f0e71 0x2c575411b8312 0x1ce623b8ba88ceb 0x1252172c47105c9)) (q (w 0x11d448d44958012 0x1c7e233871e9237 0xd12191c46f0645 0x2bae161836500fe) (w 0x165a549c02b1525 0x12942994b538626 0xac12e4ba98946 0x9740d58a26977b))) (q (q (w 0x12f455f84f2977f 0x2f06239859489e7 0x3c58d88ab0d2d 0x1a741b387968d2f) (w 0x145c05285989787 0x1f6426487e6978b 0x2f260088aee978f 0x1c00680110c2d)) (q (w 0x2d2c2624bcb8fa6 0x18fc16185d89697 0x2f36233844a8bb3 0x96a5e7c33900ed) (w 0x440bf4bd18206 0x2f4e2508007001a 0x1e8a5eac01102f1 0x1d225ebc6a506ce))))))) (q (q (q (q (q (q (w 0x11c42274bd9971e 0x2f761d589f497b7 0x2f7e09b81350b45 0x80a5f0c1a304ad) (w 0xa2a5f1c5110446 0xc412d4be58196 0x96a5f3c22f1082 0x2fa601881a30236)) (q (w 0xfc446282fb12c9 0x144c4d8496587da 0x2fb607f813097d7 0x2ef25f7c2c307bd) (w 0x10a408a4bbd805a 0x81a5f9c41517e3 0xe6c5d94bf58352 0x9740d2811a97ef))) (q (q (w 0x6945a54bf984b6 0x2ff60a28a7897f7 0x209a5ffc2c30dcd 0x209e137840101ce) (w 0xb82469c51311a5 0x256a600c46f08e2 0x2bd2034c06900da 0xa3257ac3d5021a)) (q (w 0x13d42a84c0390be 0x2dce2c98b72980b 0x4400680070c79 0x1c0bd4c078f8e) (w 0x1c2a605c0111813 0x1e6c008800d000e 0x1e740c98746981b 0x161c23f87be981f)))) (q (q (q (w 0x2cdc2c38c069823 0x157c2bf4c138022 0x46c4678c12982b 0x30662888000982f) (w 0x1ae260dc07f0f45 0x1c4260ec0f101c6 0x307e0068011000e 0x307435780e50e91)) (q (w 0x307e3db8c1e983b 0xd0a610c011166d 0x1f6a43ac1f110ea 0x12f2611c7590326) (w 0x25942244c258a1a 0x309e23783ab12d2 0x30a617e83070fd1 0x30ae17c83010fd1))) (q (q (w 0x208e50080891045 0xb0c616c089068d 0x30c6078824a985f 0x1eea619c0f11149) (w 0x261261ac7bf0b0e 0x15bc42a84af0aae 0x261640585f512ba 0x27a261bc2751019)) (q (w 0x22461786290b9e 0x30e61088290985f 0x9a41474c3b8bfa 0x30fe5f4825c987b) (w 0x310607b810102f5 0x562621c08910c1 0x1ec4794c458112 0x3c43d34c47841e))))) (q (q (q (q (w 0x3126239846f0dd6 0x15f22f7c5ef0ce5 0x1db2339c4a70946 0x30323f8c9570fe2) (w 0x8bc2a8495784fa 0x9a449a8a5a9897 0x313606683ec926b 0x812627c64703c5)) (q (w 0x1ec0ab4c51833e 0x315603d86e898a7 0x1ae261fc0ff187d 0x87c3874c5782ca) (w 0x276620389d898b3 0x66a62dc0ff04b9 0x66e0f781f1003a 0x317613682650b49))) (q (q (w 0x261a62fc8a91089 0x37c0aa4c6181be 0x31961d8893898c7 0x1a02633c09511fd) (w 0x32c3404c69828a 0x230604688c098d7 0x27da636cb051695 0xc7439f4c6f86ea)) (q (w 0x254e047895298e3 0x2e22639c4290b01 0x8843874b898342 0x2ca610e8b2898eb) (w 0x81263bc1630d35 0xdcc1724c7980f2 0x119c15b863285cb 0x31ee07685968c67)))) (q (q (q (w 0x22aa63ec4030c29 0x154263fc58f1542 0xb45474c818872 0x171c2fe8c3c951f) (w 0x22042474c839432 0x321e2848970990b 0x322613e84e70b09 0x1424273883f0b05)) (q (w 0x138424c4c8b84fa 0x323e2338448991b 0x1e52648c5110b29 0xd8c40d4c93919a) (w 0x325623986e89037 0x244264bc4e11829 0x3a463d4c999016 0x326e2b2837498f7))) (q (q (w 0x252264ec47302b9 0x157264fc50d135e 0x2042d04ca18cde 0x30743744ca3810a) (w 0x329e24b84c0994b 0x2e1a654c84703e1 0x2b5412e4b878712 0x21a42fe80df102a)) (q (w 0x14b45714ad58522 0x6ac5768259174a 0x2bb65d28b7c8a5b 0x13ba5bec0f510d5) (w 0x13be45a8c15060e 0x25224bbc3f312ed 0xefc2ae4cab871e 0x14da1dfc56f0ae6)))))) (q (q (q (q (q (w 0x32be26d8cad871e 0x148422885031445 0x30541f984c7132a 0x10ac2c14cb1916a) (w 0x123a659c27b09be 0x328c1064cb5936e 0x32e64a08590996f 0x31da65dc3c91705)) (q (w 0x1fc0f84c7786ce 0x9ac1474cbd841e 0x330613586ca997f 0x8aa661c47302d5) (w 0x11c43d245ed8bda 0x24a61078928998b 0x331e00481a915d9 0x1c006817904bd))) (q (q (w 0x332608d81890022 0x3312665c08d0e01 0xa2a662c9e90112 0x211c0fa4ccd828e) (w 0x37c0ed884782b2 0x96412d828b0316 0x33461cd8c4a999f 0xafc4ec83611191)) (q (w 0x334e1ad80b49193 0x1f8266ac14702f1 0x1ec4304cd78b0e 0x1ff63fe815699b3) (w 0xe8409c85c30c5d 0xa6c1ef41398186 0x81400045c3852e 0x82403c818b03da)))) (q (q (q (w 0x5d406085ec8c5f 0x2274242844c8bdb 0x120c4e1863f061e 0x3c44e58a0e890b) (w 0x337604f89be99b7 0x83266fc07b10d1 0x173c5074ce184c6 0x339602480b499c7)) (q (w 0x4c2673c2c31245 0x98c2ce4ce9808e 0x33b6275858299d7 0x2dd2677c4730dbd) (w 0xd844574cf1843e 0x2fb2679c2bf07f2 0x2941034bed807a 0x33de017899299eb))) (q (q (w 0x1a8a67cc20f19bd 0x2d5e5ab869906c6 0x11fc1b883fb0fc9 0x138460f4cfb8902) (w 0x33fe27084c299fb 0x1602680c62f13d1 0x39c49b4d038b1a 0xc1c2174d0584d2)) (q (w 0x341e2c0857f0796 0xe0c27382250a6d 0x2ee65dc86de9a13 0x1e843eb8c2f0ea9) (w 0x17cc47e86ae985f 0x17cc4ac86b091fb 0x307407386a892b3 0x3946224d0b87aa))))) (q (q (q (q (w 0x87c0ce82049a1b 0x6240068c0a9a1f 0x34460428bde9817 0x8d452f80cd0261) (w 0x9f44cc88b50aca 0x344e339811b008e 0x3456023827d0261 0x233c68bc99917a5)) (q (w 0x8444ca4d198abe 0x3476112811a9a37 0xa4a68fc2390bd9 0x164c40285cf1a02) (w 0x348645387ce9a03 0x131c290888b0cd9 0x8442af85030afe 0x2cbc44c89e89a47))) (q (q (w 0x1e469187551a4b 0x153419c839b016a 0x139c0e884990a16 0x4bc2bf839309c2) (w 0x344c08d83f3025a 0x113219cc4a50abe 0x142c11a832d01aa 0x18421c9c2870b1e)) (q (w 0x3c00987870b0e 0x344c41f8d238012 0x419c83930a12 0xa9441f4339894a) (w 0x118468988a70a9a 0xe4e2af8a230872 0x229e3cf85870f45 0x8246178b8106c6)))) (q (q (q (w 0x125c0d881b903b2 0x14c400280010b26 0x11342ba830f1076 0x23d408d88ab0b22) (w 0x108c096812f1326 0x35468983f30856 0x8d40028013028a 0xf540b583390726)) (q (w 0x1262096c4710b26 0x34645e9812f192e 0x255c2bf41b9919e 0x148c28f8363098e) (w 0x844148860311f6 0xe4e2c387e28673 0x139c0c4451f8fba 0x30be2c0857f107e))) (q (q (w 0x1424617827d1825 0x42c583390a3e 0x11c40dc8503094a 0x32045114339825a) (w 0x13dc3a94c138abe 0xd8c4f48b330a46 0x1a1c47d88a70112 0xa442fe86030b8e)) (q (w 0x8942994c2f8422 0x3082640c59309ce 0x301c2c38c218f9e 0x30bc28f8c81192f) (w 0x303464087a0985f 0xce46098c2e9a27 0x11c4000816b025a 0x30542708b3e825b)))))))) (q (q (q (q (q (q (q (w 0x304e2c3876a8673 0x1da419c8c2f8ede 0x2cc412682610326 0x17242fa80f10452) (w 0x30ba19cc74113d2 0x4b459a83390372 0x3052096c4710002 0x64c3dc8c3519fa)) (q (w 0x8a4598824d04c2 0x27a42e485f51892 0xce63cb80890e96 0x4b419c81b91869) (w 0x2e02096c4710002 0x16a20dcc21106c6 0xd4a19cc21106c6 0x21b42928483098e))) (q (q (w 0xa44301860511f6 0x1bd413e821106c6 0x1b84373868f167a 0x4238812d0dd6) (w 0x83c03f8918825b 0x4b6239812c86a7 0x1a42645cc8b1901 0x24a267ec6a704d6)) (q (w 0x83c67e4d2790de 0x2432694c291051e 0x15c41cd85430aae 0x8a431c867f165e) (w 0x16bc12582491a02 0x1e94078826b07f6 0x1be2486c6e70e8e 0x172a662c759198a)))) (q (q (q (w 0x331410883631062 0x6e43aa48318fca 0x34ae04489e89a03 0x17f42e381b90dea) (w 0x34041fd826b051e 0x11cc4188d0187f6 0x13740ec48318a06 0x62c6118047044a)) (q (w 0x9241268bcb04c2 0xaea696c7590452 0x8241d38499195e 0x162c43485510a9e) (w 0x17d42c387e71a5a 0x331404480f10b92 0x1e4c3ac86f90fc2 0x129423980010b26))) (q (q (w 0x34ac5bf4d2d8a12 0x120c263835b0a6e 0x171c405886d0ae6 0xa3c2fe86010c0a) (w 0x2dfe1fd859304d6 0xa1c2a885870ead 0xa8c5094d2b8882 0x13a426e84990a9a)) (q (w 0x4dc09a85a09427 0xa440ab8271041a 0xb1440285cf051e 0xd6c24184850c92) (w 0x161c3ab8a130a6e 0x28d404482251a56 0x1d0c36f86cb0ea6 0x163c5bf874d0dfe))))) (q (q (q (q (w 0x142469683fb0b16 0x164c252890d1062 0x21a2418c4730002 0x224509c0f10422) (w 0x1d6437c87e51a57 0xa3c2288aaa9a5b 0x24346808d2c9a5f 0x2c9c3ed4d0188e6)) (q (w 0x14d4299835b09ba 0x21cc4348bcb0412 0x331404480f10b96 0x11cc2c987590df2) (w 0x120c2ec8750998b 0x14d4299835b09ba 0x1b7c0448a35044a 0x243466283fb16fe))) (q (q (w 0x42c988311a02 0x60426a45d988e6 0x70c29e855d086a 0xaa42ea866f0cae) (w 0xee4161836306ba 0x2cbc1ee848308fe 0x171c40588970c7e 0x27a446483fb0b92)) (q (w 0x2cd43b8874101e2 0x1d943ad86e10ebe 0x70e23980010bb2 0x17660448a6d13d1) (w 0x1d8c3cb874b1162 0x11cc0b581c30dd6 0x4b60008471025a 0x33220e1c2111409)))) (q (q (q (w 0x15fc094825d0396 0x9ec47a858b0b02 0x18442c3863c8caf 0x23ec65888a69063) (w 0x344c10882910c06 0x25dc24148c984f6 0x181447d886d0a4a 0x8441b182910c06)) (q (w 0xa1c52e8612921b 0x8bc28f4977828e 0x2244bb8ccf140b 0x25de13d88f70dea) (w 0x345bfc17904b1 0x320408d8189000e 0x195c464890d12ee 0x413d88f711ea))) (q (q (w 0x23261178c2e8caf 0x243613d88f5187d 0x1c140a388c9199d 0x195c3708b35121a) (w 0x195e000827b11ee 0x2b52486c22f1869 0x307c64587bd0422 0x1bac3b187970112)) (q (w 0x5ac47a86570efa 0x11c4000812d04f6 0x1d7c03f86928caf 0x195e239865692ef) (w 0x29740bf89ad1061 0x29762208147050e 0x26b4241839b1435 0x19405a849906b6)))))) (q (q (q (q (q (w 0xfec0e281a500be 0x286e3d28c0d0e16 0x2eba56ac089199d 0x69405a86f106b6) (w 0xfec02f8065038a 0x2b5437c860d167a 0xa2c06f81251436 0x8bc4208be704b6)) (q (w 0x161c3e3405f91ee 0x286e6648b370f8f 0x1f5259bccd70fcd 0xb0c5d7c7d90b0e) (w 0x14dc1ad8485186b 0xce459b83fb0a3e 0x30fe2c785030b26 0x2cdc1fd81b90a3d))) (q (q (w 0x72c2c98c3f0a66 0x97450d81c5034a 0xb0c3e141b991ee 0x2245c988ed1696) (w 0x164c59e811b17a6 0x14f43ec48ed87aa 0x15b41ee83db0586 0x7642638b3707f6)) (q (w 0x1724104880b112e 0x1b74044815910d2 0xf542c9849717f6 0x49407f825511da) (w 0x11cc45381b901be 0x1b72092c8f714ba 0x17c09288a715aa 0x23dc239800114ba)))) (q (q (q (w 0x297402f8c2e824b 0x5ac0008471024a 0x4b447b84730cae 0x29744868ad480bf) (w 0x23dc02f86eb0f2e 0x11cc096800108e2 0x22541fd8d2e80bf 0x307c6648bcb167e)) (q (w 0x17c130812704ee 0x1e9a02fc12d0cae 0x21bc422412588de 0x302c145412d9402) (w 0x322c38741b98236 0x1eb232bc7ab0ef2 0x64c15e84c70986 0x7cc1a285250316))) (q (q (w 0x180c40a868711f6 0xd8c10882910bfa 0x1ba404486570f62 0x164c3b087950e92) (w 0x496092815f08de 0x185232bc35d18f9 0x11fa437c45508a6 0x21bc32bc4810cae)) (q (w 0x55c4ec80ed17be 0x18142e3886d02b2 0x1b44044828f0bfa 0x1d243da88a90dd2) (w 0x1c343d387610f2a 0x11bc00087770f52 0x4661815f024a 0x1eba092c05f08e2))))) (q (q (q (q (w 0x24363d988ed8b0e 0x21ac0a38ccf045e 0x1c3c13b896f11ee 0x40af86e90112) (w 0x49423887951986 0x2c9a02fc46f00be 0x2ab2092c1931716 0x15b250dc3fb04d6)) (q (w 0x1b9a52ec49f0936 0x98412e4ad588e6 0x2d2e0f982930316 0x2e2e152829f0975) (w 0xa4c446c88d1861 0x30fe2b285809727 0x2dfa63ec4e70b05 0xbac1654b7f82fa))) (q (q (w 0xbae670828e8597 0x12f24f2c86d13c9 0x32062c981d5038e 0x31b256ac47115a9) (w 0x14041a14c6d8b26 0x12640d7817e9963 0x31f613e8c7c9987 0x331613583fb0ae5)) (q (w 0x1e92660ccc10db1 0x15fa667c74704d6 0x184a66bc27d09c2 0x4600680070022) (w 0x2d42013c1c9004d 0xe743054b518316 0x1a1c65881f0873b 0x182e324863f0b5a)))) (q (q (q (w 0x2ac60818ab117a1 0x1e92008c7cb0021 0x2b2a5e8c6b70816 0x13243b44ce18992) (w 0x344e03d81589a03 0x314e34d8c530dd1 0x10ba696c11b119d 0x305445a8a8109d6)) (q (w 0x34c601589869a5f 0x2cb2699c5130931 0xd45734d358112 0xfba69bc25d07e2) (w 0xadc21b4d399572 0x34f625c84989a77 0x34fe3d183650d49 0x34e616c8afd1a71))) (q (q (w 0x2e441cc8c7110f1 0xb6457e86671572 0x34e243cc4f30952 0xcb42254ab98952) (w 0x2241b1882495fb 0x15ee2bd84c0904b 0x1462638c5190b29 0xd945af4d3983d6)) (q (w 0x2adc2254b5f8c7e 0x350616c83ee956f 0x340c4800717a9 0xfc417d843697ab) (w 0x157c5134d4387da 0x20f6150883c944f 0x257e16c851312be 0x18fa6a2c4c90f39))))))) (q (q (q (q (q (q (w 0x15061b184830a82 0x24aa41ec83d06b1 0xfec46a492b8992 0x2b2e1098aca91ab) (w 0x7c2495c92b0df1 0x161c360485990b2 0xc745bf4d478d8a 0xff43d84d498542)) (q (w 0x2e843d74d4b8d86 0x306e60d86a49a9b 0x2f726a7c09d02b9 0x7ac3f84bdd88de) (w 0x2bd607e8af48fe3 0x275a624c4671891 0x90468549d78a1a 0x1ce61ea87389a17))) (q (q (w 0x32ba431c51510c5 0x145c67a4caf8a1a 0x34262878d0899eb 0x14b2663c593198d) (w 0xab4172452d8a2a 0x2bb62c98aec85cb 0x2ec24afc47512bd 0x8cc6024bb18c8e)) (q (w 0x322e0c38c8a980b 0x10d255cc4751571 0x5cc0f2443594ba 0x1c8e2b1872283cb) (w 0x2c9a6a8c3650685 0x19c5854d5386ca 0xf1c15b87329aab 0x33821e3cb610766)))) (q (q (q (w 0x352422547338426 0x14943108b2699c3 0x2ffe5ff86f09aaf 0x15326acc873164d) (w 0x170c3bb4d5b8546 0x1ebc20086c09abb 0x358622e88949abf 0x1afa6b1c22d02f9)) (q (w 0x28aa6b2c7ad0802 0x112a515c29f055e 0xdc43444d67850e 0x72c43c4d698816) (w 0x144c3338af71572 0x2ae60998bcc90f3 0x3c15080a906b1 0x2822054c009053e))) (q (q (w 0xfec3de46698cd2 0x28aa6b5c7e50f62 0x2dba155c2ab0546 0x28ae034820314f2) (w 0x1aaa45ec1091179 0x183c3828613186e 0x7260e481b494f3 0x15ca55ec31d1579)) (q (w 0x201440588451a02 0x2dbe24186490c82 0x25f6117897d130d 0x25fa680c31d0a31) (w 0x269a4bfc22d0212 0x228e07a88f71146 0x112a6b6c1031739 0x1264036866b0b1a))))) (q (q (q (q (w 0x2d041454d6f8516 0x25ee4bd8aee9ae3 0x8bc666c1e11999 0x35be1178d6e9ae7) (w 0x4143828d75985e 0xdf41a84b499692 0x2f6c22583e71156 0xa2a5edc08f063a)) (q (w 0x304c3b7822f00d2 0x304e3828115028e 0x2c635c22d18d5 0x30ba5a4cb491826) (w 0x2d265a48c1392fa 0x2c634c22d18d1 0x1c140a38d749aef 0xf440984d7581ea))) (q (q (w 0xc7443e844b0822 0x304e6ba8c1287a3 0x2d22674c27719d1 0x9d43444b499826) (w 0x304e264880d1596 0x1afc417827516dd 0x2c3435b482f9826 0x1ae400586c50a82)) (q (w 0x1506264880d04ea 0x2c36585831d0f39 0x1afc13a8b6f06c6 0x2c0878d6f0a82) (w 0x574045882e8a83 0x15065a480010a82 0x1a7c3788275188d 0x2f6a417cc130d7e)))) (q (q (q (w 0x171c0ac4b6f801e 0xd8c044884f17b7 0x2dbc35b4c138422 0x9d435e86a91826) (w 0x1e726bac0df101a 0x1f0c3788c1316de 0x37c08a882f1aea 0x9d46a3479d8016)) (q (w 0x1e744be8baf101a 0x15065a480010a82 0x1e7623d810502d1 0x1e43ce815d02d1) (w 0x8b414581db1232 0x84423d854114f2 0x29e22a0c0011692 0x42a08147028a))) (q (q (w 0x213c03d8bda8a83 0x102c1088d690d12 0x2f4435e8b6e8f3b 0x43c354879d1826) (w 0x37c205847b172e 0x22c0b7479d828e 0x21f415d47c382ba 0x1a1c427482f859a)) (q (w 0x2f441b18089068a 0x1f0c35483a3105e 0x102c35e86b50422 0x2e5c1f782bd07da) (w 0x1e740a383f308f6 0x102c5cb897f0d56 0x2d24000847b0a82 0x2745ab8b808a83)))))) (q (q (q (q (q (w 0xa2c0ed89188f3b 0x183c3998014909f 0x1e43ce884f045a 0x84407d815d02be) (w 0x27c445347338002 0x2c2c187831d121a 0x40c6b7879d8016 0x304c58649f18a82)) (q (w 0x40c6b789f10de2 0x1504399800101be 0x1042399c00b1692 0xe8c2258ab10636) (w 0xf444ca8d3708a2 0x9740da81c9030e 0x84440682610f3a 0x25f4005800f0002))) (q (q (w 0x2ebc5a485410e66 0x2dfa0dac73312fa 0x72640682611146 0x11240e484f50c1d) (w 0x6d44a6899508a2 0x15040008b490422 0x30ea0e4c147036b 0x183e0aa83d18b8e)) (q (w 0x183c06f897d1061 0x7240a281430c1a 0x45a481b50266 0x304c18e8794836b) (w 0x3ec6b786e91616 0x72600580df0206 0x1cce0ae809d18e1 0x2ac23cec7c70f9d)))) (q (q (q (w 0x22ac3e3c277009a 0x112c1d1879d001a 0x3c0368b0b147a 0x33a40b549f18016) (w 0x2c343ce800c961b 0x24341f683a314be 0x25f439989f10516 0x2d24000847b0392)) (q (w 0x6d41fd83f30a82 0x1cce0818b7c8393 0x17f412b88151639 0x76c605829104ee) (w 0x8b44bf828b0f56 0x8440e48733173a 0xfec2a080011692 0x5145ce41c9836a))) (q (q (w 0xfec0e481470e66 0x147a0dac541036a 0x11220e4c1b51ade 0x15064ed8451099e) (w 0x1b0a2f0c5e10521 0x72430985411146 0x184a0e4c1b50eda 0x7242a0c147028a)) (q (w 0x11444cf41b5836a 0x726227844b0736 0x1bf2399c8051089 0xa2a451c13d1612) (w 0x1a22464c1e11192 0x2346aa825d0206 0x984104821d03fe 0x2c516828f0522))))) (q (q (q (q (w 0x25fe0f0828b045e 0xe8c49fc50b127d 0x243422584490636 0x120c50083fb08a2) (w 0xd8c4bf860510da 0x340ce8cdd114e 0xa2c11788c90f3a 0xd62464c1b503c2)) (q (w 0xe942a843598a2e 0x23260a388c892ff 0x1aaa4cfc109134d 0x5ec14549f19ada) (w 0x2c264a6817d145b 0x2dfc0c2811f0505 0xa0e1ea82ab13e2 0x129c4d3819d1815))) (q (q (w 0xaae4d6866b019e 0x24e422889db1a8d 0x292a4f8c0f5019e 0x8b44f8825704c2) (w 0x302c0ce8c2f07f6 0x1264155890d0f3a 0x27c6264822d0516 0x67460582ab0f39)) (q (w 0x8b44d3828b0932 0xaac3ec49a78212 0xa2c24c87d50b0e 0x2c244d389f1045a) (w 0x26923eac8c9036a 0xa8c1cd817918c2 0x20c44d3c17f135a 0x21ac1fd81430c1a)))) (q (q (q (w 0x51423d82830266 0xa2a3eac8c90faa 0xe4a464c1e1140a 0xa2c24c87dd0556) (w 0x6d44648613045a 0x6d63ea85410faa 0x2cda3eac09b10a5 0xaac3f348c99ade)) (q (w 0x1a0424c87e10b0e 0x232430b822d0516 0x4fc30b42ab836a 0x51c30b48c98276) (w 0x6d615581b5028a 0xaea155c0470169 0x133c2aa467b8cf6 0x67410042318462))) (q (q (w 0x1a02267c5110442 0xaac36249f182fa 0xed445942ab8d4a 0x2c02883b30b2e) (w 0xbec17f81309497 0x2c765a6875e85ff 0x2cde1178d6f0d01 0x2d2635285870d41)) (q (w 0x8241078539071e 0x34274858f132a 0x2c225bec79d08a2 0x351a584c681045a) (w 0x102c48683ed0206 0x2c245be83f307f6 0x43ce8c2f0576 0x2534224896908be)))))))))) (q (q (q (q (q (w 0x1e142664b7d836a 0xaac2c384b10e2a 0xd1c104820b03da 0x194413882750522) (w 0x18d453e880510e6 0xd6c1b2835d0c72 0xb0c1da848507b2 0x7b61cd890d0766)) (q (w 0xed63798cf90d41 0x161c37b8cf90d49 0xf84186804b076a 0x2c321dac0df07ce) (w 0xed40b484858822 0xaec52f85290a4e 0x7b41d188530b2a 0xc3c44a894d08f6))) (q (q (w 0x7b64538c2f0896 0x149c1da84851a8d 0x165415d8a5f0a52 0x102c48683a310a6) (w 0x16445d781ed07f6 0xc74006828b0cc2 0x13d4033806d00c2 0x253423d8c2f1612)) (q (w 0x1bec2258b7d0002 0x1a220f6c1b5112a 0xc041c783051562 0x82410782610a72) (w 0x163c4ed8995051e 0x114423f8649100a 0x1e7400684e9185e 0x102c3e38d468603)))) (q (q (q (w 0x2c2c006830107e6 0x1e7458484f51156 0x117c000894d036a 0x32445be81ed0876) (w 0x12c18641ed836a 0x2cdc0f6404b89d2 0x21aa0f6c1b51922 0x51c41842838506)) (q (w 0x23a2180c1ed028a 0x50445142ff85fe 0x34c2aa430587aa 0xfec4d340d381a2) (w 0x50c0a382830c1a 0xc040f6813308f6 0x7b4180849901a6 0xa0e1e282ba83db))) (q (q (w 0x254a180c39f0739 0x123a1c7c50f0706 0xc5c4b8439d86f2 0x81c0e68c0a873f) (w 0x5046a743b5840a 0x145c053897a8283 0x12c60f0828a890b 0x2a1a266c56312fd)) (q (w 0x51c58547c79282 0xc6c22348a38016 0x25ee1d189fe92a7 0x25fe14f82a1069d) (w 0x269e151829f07d1 0x2ac615b832d03d1 0x112c1d680670df9 0x43c1828ae702ba))))) (q (q (q (w 0x128c2528530860b 0xc6c0a3844a894b 0xc744e0844a8dfb 0x2114108885e95cf) (w 0xe7e150839e9613 0x26c2585c3ad1271 0x844290495392a6 0xa8418b896c961b)) (q (w 0x2df618e88a2966f 0x32925c0c21d0c0d 0x1c8c4404b9d9a16 0x2f6e1bf8bd186e6) (w 0x104c3e987930575 0x2b6c1454c13882a 0xadc1d389b098c3 0x247e083891e994b))) (q (q (w 0x13ca674cb0f02b9 0x123a69bc179030a 0x269c57c4d4f8876 0x2ca43504af98fd2) (w 0x1a4459487549ad3 0x13643844b298e8e 0x35b62af8b0289b3 0x4ee09d813f0c25)) (w 0xfa2563c1e1158d 0xd7585f2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,15302197383),(6,15302197387),(8,16107503728),(10,657604719695413264),(12,1188999232510689289),(13,8296332496021207130562548075782162),(15,827042477460455760500823244872),(17,846849518089030855946956030024),(19,126455515504777),(37,40047374898444427758836872034806734993),(42,55497419007051623021921723318199173186),(47,123160269013145),(52,133605092581515),(84,71939277553791499863572624),(86,927837191354318991),(87,963870386419859607),(95,103375628089503363965288518),(105,133605830647955),(139,1085485721589465289),(141,15302287528),(146,255041945181199821217651351566),(150,34155733486838174628380719),(156,4206235996806088712202),(157,1080951332146298992),(160,999912927401263243),(169,2066283061724846432270),(187,194621209395299),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(193,14905419600110310195234),(194,873791246241448070),(196,1597608),(202,2089335797133173826439968242941962),(204,10847144907794660253702),(205,747804643539490373091471999016),(216,71939609680754869359984774),(217,1035927981531660455),(218,74962256289212361784475745),(219,1035927981128999046),(220,15302197402),(222,932325396946477086),(225,111225344855148633803726895),(228,67102836166825372690341910),(231,64987400553562886739443847),(239,2170465435547780508135207559380998),(241,11678343306),(242,3033037474736217297269997036726999103628779534),(244,8929224051753341321418),(246,74961887318280646809296993),(262,122105197422654854925770786),(275,8892371089404894494864),(277,1378164161628233746),(280,8966153571994233585811),(282,133053122240658),(285,3579082725447916797974),(287,15532680958410100195348),(321,8412692694742863511746),(339,1949911),(340,14794739153262386675778),(341,4908858160339018662918310913572880),(355,12027664488512367419398),(356,12027736546106405347334),(357,12027736550505055838214),(368,963883583378350214),(369,69521425950599287017750671),(370,8781686130709462900941),(371,1035945575865442438),(373,1000352269497798011410016755746),(378,1080987069898670224),(383,569517102945257196904988704902),(384,19109680895795185690677187267669344262),(386,569519521571799317986860589190),(394,1486246156249423882),(399,113263389532298),(401,599232802892890485976024080519),(408,8412715211641354518682),(412,4169450602749730758703),(424,936862535504150670),(425,355820107844632593),(428,8191286724913870004366),(442,8892357580805304344770),(443,8412670175645416308881),(455,1085489569879695499),(457,133057014005867),(458,1080981022584717456),(459,8892402629997260906665),(460,1040450275608510671),(462,8302034753247350743241),(463,9187505493132019622091),(464,1522279351851835410),(473,1089988771796639890),(474,8781677101517358022798),(479,113652751966364216383176756),(483,73148203404937372401549450),(487,1094498969164882074),(488,157787502420015),(507,122408203798455938494070850),(511,74962256302727561331007638),(519,9187505488733838868674),(520,8412692696941886718105),(524,8523395679932774801543),(536,1117015867454570648),(538,7626485626920758319577906935300162),(545,1089971176791556242),(555,30226576963107594317611036),(561,134156258123989),(574,12618036865563303231567),(578,7637740263871517638790),(581,297137346941367964621597106216),(582,72846599202393065604653250),(585,120960373612683),(586,1022413884181561479),(587,1982691),(588,1884387),(594,132507124932816),(600,97868280184971),(613,13577312604388663763017),(614,133605092925618),(615,1085468127255675049),(617,927853687048913050),(618,13282160193960348811304),(619,13282196222757367775272),(620,5050916750347811169620683816288450),(630,1117024664621465800),(631,9187573055373639614641),(632,8191327264457543041159),(633,74962256325246109491724454),(634,14161395859),(643,500915750973232424705161973518060919259202),(645,16108069068),(655,16242311280),(662,8523269561548874842287),(663,15906513073),(672,131951798304880),(681,133605831196885),(686,1675403390463148084),(688,1121529913046376658),(691,136355885498580),(701,72544072590572630381633702),(715,14351864145614343323654),(716,71939277558301695017074823),(717,14499438098204019736582),(718,14315123789751604543522),(719,526949196901974034),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,529900602323420399103912361998),(724,508966136890007600),(725,3514655),(726,3547439),(727,20871389240),(729,111225640025577860217970735),(730,3350793),(731,3481873),(732,3547409),(733,3350805),(734,3449113),(735,3514649),(736,3547417),(737,188022327369750),(738,3416349),(739,3383583),(742,1121530462063755417),(743,3547423),(744,2271889873848535090615370251567138),(745,14794739135668052885538),(746,14499591248083033849922),(747,3187015),(748,26297051454946596455047199),(751,3350823),(752,292760367212609574),(754,3481903),(756,34155991687194967395319822),(757,133605495554226),(758,34456821063449881121734662),(759,3055923),(760,8523395679382683197575),(761,1116976274834137143),(762,3449143),(764,3547447),(765,80273610948675),(771,4169432579004432842800),(772,14942313105852063088706),(773,106691651544554202632413198),(774,711649014735487006),(775,4169256920474741587990),(776,1089951383434608754),(777,1080944184179867760),(778,15052993570294320398402),(779,1116972981198831736),(782,134156593627341),(784,3023183),(786,2951834876848101343246),(787,3514703),(789,3187027),(791,130845172359183),(792,2810177),(793,1089994819244777677),(795,3514711),(797,1585329197751664719),(798,80273610948714),(802,4169432588351825379376),(803,16040878255),(806,3383655),(807,1089988771796639918),(808,3481959),(811,8276094664651234269741028645339202),(814,11142297321521979711530),(815,4169401060405050687558),(816,136355885244595),(818,299616552525258935523852427281),(819,1044962122311327951),(820,8486331036855090684078),(821,134156727894199),(825,16711983320),(826,1089971177127100555),(828,1896081971361808440),(829,5030634340744122614713039218868418),(832,97868213076106),(833,1949921),(834,827009236169709322316370542671),(835,3383631),(838,133605831123122),(839,136905372188702),(843,8966144562597096276107),(853,684627416971264024),(868,1950157048700657686),(877,2914918868503522131982),(878,16241639454),(893,1117025764669882573),(894,122060556312715),(896,819735405792378934),(898,80273610948672),(899,4464634531228745654297),(900,589329584920792354225089265858),(901,927821796849270862),(903,14362673238),(904,1008886590141939808),(905,16175128798),(907,29058670648),(909,15503966415),(911,75264561522086766211317954),(913,1094506665947603148),(917,75264524673631866286899405),(918,73148203431963372105113805),(921,1950120765420929071),(922,75264044999737504878420162),(923,132506252411087),(924,968374535870070918),(925,4169450602750334599185),(927,116009685147786),(959,1012721393541574235948121825294),(974,1982693),(993,67708036968944974173487243),(995,73148867514750025581822098),(1002,7932924206644854997131),(1012,133605160050886),(1013,8264925050529462878257),(1014,73148203431963372105089228),(1015,95665095319569),(1016,131951059410991),(1017,12322934001327489499206),(1018,1026942225639678146),(1019,8781650092016033931406),(1020,9150233644884560453681),(1021,11142049619144025038865),(1022,176473696845838),(1023,176473696845846),(1024,9150621011627119288416),(1025,1117015859333111863),(1026,3547457),(1027,238056146214968),(1028,157784281120816),(1029,3449209),(1030,36574175471422335386845231),(1031,1445722008624889912),(1032,1292599621294161976),(1033,23689961520),(1034,3383599),(1035,3088671),(1036,4464634536726975152184),(1037,36574175471427284128694297),(1038,4464634536726706651192),(1039,13872496542763753201752),(1040,8191322730068435910791),(1041,34155733486838173420216342),(1042,34155733468823774910734358),(1043,4464580488031405129753),(1044,15532703509397612847192),(1045,157786428866640),(1046,36573843430029008950460454),(1047,68916704772862491877720218),(1048,133050705985670),(1049,4464634531777360625712),(1050,3579064711049407315990),(1051,614090803816416130059610947782),(1052,1094496770007425226),(1053,1026940026280878283),(1054,589328375662890811123247399054),(1055,9187505488733100589209),(1056,133603012305062),(1057,1892559),(1058,1441214007528063023),(1059,1734183115005848895502),(1060,1585329197751664657),(1061,68916963040788673358667911),(1062,999920077112467595),(1063,6567734480320564944910),(1064,1094481374092542086),(1065,968374535870169230),(1066,11437526296992653131814),(1067,999917328803635350),(1068,1771099123350428139534),(1069,1288059732078305294),(1070,14831845440),(1071,1445681871819423758),(1072,1771099121151404851214),(1073,1044962122311065775),(1074,1121523864993988761),(1075,136905506832562),(1076,292760366138703886),(1077,963850593868234838),(1078,3514721),(1079,123314123386407213708361757),(1080,436899746759057456),(1081,3481935),(1082,24181431311148993462222862),(1083,157786428899408),(1084,9150666051479267893455),(1085,1026944424931295426),(1086,13893214362),(1087,131396874534958),(1088,8412728724089973891266),(1089,14899970243),(1090,3383607),(1091,36574286156372784414244886),(1092,544999332492353592),(1093,29058670640),(1094,11843201539279130247199),(1095,2398324453952576495638),(1096,2810167),(1097,1292563883072208918),(1098,1876188),(1099,3449175),(1100,2810143),(1101,3247018808625449877526),(1102,3383639),(1103,3088727),(1104,2547999),(1105,1089993169977294987),(1106,1292563332980850710),(1107,16242032718),(1108,1117010367546572857),(1109,125359158264002),(1110,9150593984536427307062),(1111,3579064714900986707990),(1112,1117015865104793657),(1113,14315123807345938333762),(1114,136905506881720),(1115,133606032556210),(1116,16309330098),(1117,122056462221454),(1118,999917878961954963),(1119,716152614697943104),(1120,1071953480082661515),(1121,999895335215218827),(1122,122060220686486),(1123,1445699466153213966),(1124,1116980129165262968),(1125,932341340804694166),(1126,14899863727),(1127,136905506963634),(1128,292760367212576782),(1129,15503990991),(1130,1508772402132869200),(1131,596756016009306079611686912194),(1132,75264524615086170575487160),(1133,15503966383),(1134,136905507012824),(1135,2744607),(1136,1085494517078286505),(1137,2941271),(1138,15101190319),(1139,4827763193918320733557128191672454),(1140,1035945575462789254),(1141,3247018808625449869326),(1142,14362239062),(1143,9187573048775697686722),(1144,968389382498336903),(1145,2398328957551734079502),(1146,16711983288),(1147,101167351931027),(1148,1085498366644265136),(1149,3481969),(1150,1116992773347090489),(1151,8523395675534191083655),(1152,1441187618644942865),(1153,1035929631336022183),(1154,64987400504012844940984455),(1155,8412683687543608770754),(1156,8781650092012006416455),(1157,27649384504),(1158,16242098262),(1159,767614103938161574013628104726),(1160,1693481561117065272),(1161,13872496542762679066649),(1162,27649384496),(1163,136346555850807),(1164,292760367212609550),(1165,71939498950755776856178823),(1166,122060556353695),(1167,8966117537701803843731),(1168,13872496542762075086873),(1169,13208332681418425950255),(1170,11843354666614263267366),(1171,36572404372303933834919974),(1172,11806461178466844139537),(1173,7464540800160039567491540285898769),(1174,13872496541113814548536),(1175,711635265403674654),(1176,136352528539703),(1177,8412715212191110332610),(1178,34154552728568326877552662),(1179,292764765796057110),(1180,122060556353683),(1181,75264635367617004037603497),(1182,1071952929991499918),(1183,74962330121227953914937548),(1184,1103514963975757970),(1185,8892330556458223648903),(1186,1008921229389275288),(1187,8781438401940410212494),(1188,1085497268072218825),(1189,11946770591),(1190,14899765402),(1191,1612416766616289350),(1192,1085491220020134095),(1193,999920077649854603),(1194,62871669684256049122590856),(1195,1121509569329307726),(1196,136349642858551),(1197,133605092835482),(1198,3449191),(1199,69823878775441777262977166),(1200,8412728729038313152706),(1201,999917328870465671),(1202,68916963067816319242567830),(1203,133602072543379),(1204,122059885224090),(1205,1103501219409182857),(1206,8412728726839155589314),(1207,100616656593031),(1208,9187505493132019597506),(1209,13872496542762007986201),(1210,15369437304),(1211,927820692370874383),(1212,75264635363109006095352008),(1213,569519521424225369247018713282),(1214,8966153548354129412230),(1215,1071978771065200835),(1216,11678343311),(1217,8892357587952331268290),(1218,8539496118570289373311757392994342),(1219,133602945056918),(1220,136905573081145),(1221,133602945089690),(1222,1117025764334338265),(1223,3579060207452397428761),(1224,1121530462131003561),(1225,977398780709625990),(1226,436899747295928368),(1227,1094496769738989718),(1228,136905573990569),(1229,999917328870744214),(1230,2398328961401300058134),(1231,118209782268051),(1232,6715263390866586460175),(1233,6715398548333900587023),(1234,3247018815222519644182),(1235,122060287959235),(1236,133605562597523),(1237,1288077324264357913),(1238,133605831098551),(1239,1071983718934585510),(1240,999920077649854668),(1241,2066283061724846407694),(1242,21476286529),(1243,8412728726838417309849),(1244,7626978365444732941555844298317849),(1245,3579064710499651502097),(1246,1040449725517127830),(1247,932341341543014542),(1248,8781650092566124912779),(1249,3579064711052628934726),(1250,1544765462205054998),(1251,184170278207502),(1252,1121523865061089449),(1253,1292563883072307222),(1254,2066283061724846440470),(1255,3247018815222519611406),(1256,13577312604388730871887),(1257,3247018808627060531226),(1258,1121523315305275561),(1259,1085494518957400233),(1260,1585333595798102089),(1261,544988887400325145),(1262,824251651682672790),(1263,596759038729620380977033912376),(1264,13893214387),(1265,1121520016703463627),(1266,235860076011608),(1267,9187577559523492823249),(1268,1288077325875011598),(1269,9187573055923261432008),(1270,68009973379528992255787142),(1271,4169401058206027432006),(1272,7158120411606662856838),(1273,6715326495144419672203),(1274,999917878962176135),(1275,8781650092566125297799),(1276,62870636635062723996123271),(1277,8966135533403448066102),(1278,1950088878576943126),(1279,569519521424225367597751271618),(1280,1585329197751697487),(1281,193528609906780),(1282,131953677721712),(1283,1121520017039089872),(1284,8486331036855090659496),(1285,1585329197751697425),(1286,4169450606599229603919),(1287,1288077325875011610),(1288,1067476821644869837),(1289,34155364430346315150647310),(1290,289712427268365160154757873716),(1291,13208413754460270772294),(1292,1288059732078313497),(1293,4464548965584940310583),(1294,130307027779789),(1295,1121530463808970968),(1296,123709958062288),(1297,136905507045596),(1298,5718927562596719779862),(1299,9187573055373639614631),(1300,1445681871819456526),(1301,601710798111935630828454953099),(1302,7158138426005172338822),(1303,122059885199519),(1304,4464634540575601393744),(1305,1121528264047395029),(1306,12215189558),(1307,3579082725451138416654),(1308,3579082724901046706193),(1309,4169319983513908494353),(1310,122059885199499),(1311,193528878342224),(1312,29319698144468883111927833),(1313,11437373169657520209951),(1314,16309387477),(1315,9003074082841747325122),(1316,25300574264),(1317,329428892308288283059520311762498661531654),(1318,100949475365906288218857546),(1319,193528073035864),(1320,222109201236019),(1321,12618009843415447429145),(1322,544999332492353561),(1323,1288072926217846801),(1324,75264487735107721721610434),(1325,11806425149669825175577),(1326,206716307021912),(1327,14228545685),(1328,4169319985712931749905),(1329,13577312603837364265008),(1330,8929224051753341280461),(1331,9187541523577433555138),(1332,1103448435065364536),(1333,1094475326443176074),(1334,19260776504),(1335,3247018815222519644185),(1336,569517707961641409315949715604),(1337,68917073730260314602324112),(1338,123616834470152191827386402),(1339,157240564899854),(1340,4868347803239040392869649710776367),(1341,819750800968704143),(1342,23018872888),(1343,122060556288159),(1344,133605831155925),(1345,8781442908838572466311),(1346,710650429112027053534472577049),(1347,134156526518476),(1348,134156727894231),(1349,122060555247643),(1350,122060556353715),(1351,1049465169229701263),(1352,122060555313227),(1353,999917328870269063),(1354,1117025764334338260),(1355,2069053393575331976329668780900358),(1356,1026942225639629000),(1357,176478126538832),(1358,2744641),(1359,4868347821979604296236895492833310),(1360,1085498367919333552),(1361,103375480398456633684475911),(1362,7637771781922016583734),(1363,133605831139541),(1364,1585333595798167632),(1365,176478126571608),(1366,436899747295928376),(1367,23689961528),(1368,8929291606847666176205),(1369,1040449725315375251),(1370,8781695141206178521257),(1371,100953497283066848915087374),(1372,123709823729691),(1373,12618099930801560543254),(1374,999920077448142987),(1375,1071983720075436198),(1376,1121523865060974745),(1377,1121523315305160857),(1378,1949903),(1379,69520872399639042279432326),(1380,7711175920355039723542),(1381,4169432588351825109009),(1382,3579064711052628934670),(1383,1040428282691272873),(1384,116009148244110),(1385,8412715212190976065690),(1386,14965915678),(1387,4827785482278861670450123736801302),(1388,999886538719518862),(1389,118209245438111),(1390,292764215704494102),(1391,999920075032182923),(1392,824252201505603735),(1393,873796744135131270),(1394,71939498914724234011033742),(1395,8781650099163262214283),(1396,133605831139506),(1397,100949106403997718168330257),(1398,67404772608979124358602918),(1399,71938244391981243870298246),(1400,968391031765778567),(1401,1040450824827379878),(1402,968361341193633816),(1403,1040455773166624934),(1404,601708682971492773926331384012),(1405,69823804979453883109982342),(1406,1067475172243120282),(1407,1049460773398061206),(1408,1445686270402904102),(1409,1121530462130847896),(1410,1071983720074961031),(1411,968374537145409671),(1412,4169256925423617753102),(1413,122060556394643),(1414,13577312604388730609711),(1415,963870386017198219),(1416,13873054991866326212696),(1417,134156727926962),(1418,133606099624114),(1419,564565343083308630726524788878),(1420,8486511180284925698087),(1421,73450656256797614804582554),(1422,1035945575864393792),(1423,1049465171377447046),(1424,1035947225669755014),(1425,136905506963639),(1426,927828394320977935),(1427,12322888959833724805134),(1428,911196412064095052748571549750),(1429,4169401058206027431950),(1430,31133086873890274500878350),(1431,12617969311018801094687),(1432,3209985700644520189966),(1433,12322934001327489499150),(1434,927828388952268815),(1435,8412728726839155613899),(1436,1071982067452338344),(1437,8818534574613599895727),(1438,11275583518),(1439,1376320),(1440,96218744422464),(1441,824256600088977543),(1442,788217355763310656),(1443,1085464278964977830),(1444,16241524752),(1445,792372905794208187097280798734),(1446,1035945567341568064),(1447,1071958427885191337),(1448,1071983720074371111),(1449,963149692244623915106269544454),(1450,833262149740863630),(1451,1080977169931051089),(1452,9003105614084372316335),(1453,596759038582136557562832109744),(1454,36574175471427282584936465),(1455,13023838208638473871374),(1456,999914579822854282),(1457,8191142586083341156487),(1458,8191322738864864575623),(1459,71637267540893617756922050),(1460,7932924197847889485967),(1461,16175194339),(1462,7600878270131204579382),(1463,564567761230154298763699691659),(1464,549710667370013839713662861458),(1465,8523413698176957669511),(1466,8781442908838773792903),(1467,788223404620783751),(1468,8412728724089973784721),(1469,1004399485672153223),(1470,1089993169977335947),(1471,7158165463545855164550),(1472,4169432579004432842769),(1473,8302025740549866750146),(1474,4888635187575354732396552516026544),(1475,8892357580805304238225),(1476,9187550532427431927977),(1477,130857454854339),(1478,1085495067505451184),(1479,9150404799260976144438),(1480,1117024664621293736),(1481,26296534905579585715617823),(1482,1117015863091470423),(1483,1117015867252736089),(1484,5829855740962542395422),(1485,7896134288640320413774),(1486,7896026205551489114135),(1487,576949579732942313738684973250),(1488,1008889886528970839),(1489,8929233021562488823895),(1490,1071953480082833547),(1491,1071984816164249742),(1492,132507124932784),(1493,238046347968526),(1494,1071953480082776203),(1495,16242229350),(1496,124806382346407),(1497,122059884806237),(1498,8855364996965891448886),(1499,13691871373),(1500,7600878300365559554063),(1501,1008925627905581208),(1502,101167351849095),(1503,75264635363083714307678358),(1504,1949855),(1505,8265069165717538734161),(1506,8191291231260732743815),(1507,9150675058121249792105),(1508,589328374629683967617544568966),(1509,16644374648),(1510,123709823729818),(1511,15905955978),(1512,73451099005688527074222274),(1513,1859752),(1514,15302197415),(1515,8929151952371149840465),(1516,9150548930945954291766),(1517,8966144564246968131778),(1518,133605160050823),(1519,123615100178952994481725446),(1520,6789226075724801294471),(1521,1085463728873414798),(1522,97867944616083),(1523,133603012305031),(1524,1026921882392518791),(1525,8818584120807644610764),(1526,65288783485251954930753671),(1527,12618036865013211848726),(1528,616562149648323484972597002374),(1529,75263934283211826116313222),(1530,8781474434036232470663),(1531,122056126210131),(1532,1040456870597681302),(1533,589329282504815960585776996486),(1534,8781523974182225133723),(1535,8486430102296889712670),(1536,122608969900166),(1537,2398328957552807952398),(1538,134156727468179),(1539,1376362),(1540,8412589089958785073290),(1541,15302221992),(1542,13825802318),(1543,8486430115490425069607),(1544,12987597822153831710808),(1545,8302012232500166361208),(1546,136905507012792),(1547,136904500330664),(1548,16175194158),(1549,8929151952371149299727),(1550,963870386016215063),(1551,15033761888),(1552,16241721458),(1553,9150620988537844391975),(1554,1085495069049110694),(1555,1094500068206264470),(1556,133606300901577),(1557,133605092892873),(1558,12322780866295170981919),(1559,1982528),(1560,11437373169657520111647),(1561,10588822941716789379103),(1562,1089997559499972679),(1563,36574175471422335386771481),(1564,175929444278319),(1565,226506979156015),(1566,175926222970905),(1567,136903694917816),(1568,7932973744041330139274),(1569,2914801762269296582678),(1570,1288072927291629590),(1571,2398328957001978265617),(1572,122601989398551),(1573,134156727763127),(1574,8191327264458147258515),(1575,131406874632330),(1576,8781442908838773768327),(1577,86446092020557445413068826),(1578,7895918079570966880271),(1579,1013427573634023448),(1580,963867638781583446),(1581,828762947891437703),(1582,123617129618052973334986786),(1583,792356586439485663752319672367),(1584,968371788164882586),(1585,157240296464410),(1586,133605562744979),(1587,8523395675534191108231),(1588,100616992088202),(1589,824254399455060106),(1590,69823805015486530030190735),(1591,4888650042855715440461663555829895),(1592,1080990369305968814),(1593,1121530462734844057),(1594,1085485169820164182),(1595,68009973275920907696218191),(1596,1071953480082833423),(1597,117570471175457090184601610),(1598,1121528812863299737),(1599,8892402625598476271792),(1600,1040455773703315625),(1601,292764214429433881),(1602,564568668182832007651624870082),(1603,75264524669132665242984642),(1604,9187577559522083152025),(1605,75264524606063575003504785),(1606,136904835883177),(1607,123709823795354),(1608,16175055023),(1609,999916776765177934),(1610,122609908498462),(1611,1982632),(1612,1896143544348737592),(1613,75264672261099652355055810),(1614,87421510402190),(1615,1085497268072161446),(1616,1801504180029521972),(1617,122406174417886809864421391),(1618,1094496770007408846),(1619,1089998668676251814),(1620,1292559484488859662),(1621,1085497268072161425),(1622,8892402627796157202577),(1623,1085494517279621265),(1624,12322906970383876186126),(1625,1121523314298642585),(1626,564568668182832003253041381529),(1627,16616688747293212372292601788047179791),(1628,8929287102148124500114),(1629,74055008477138236084945090),(1630,11142189240628413808657),(1631,175929981149239),(1632,1116992767508553756),(1633,1022417731935420554),(1634,113643491624268673533354039),(1635,8228076619823022727303),(1636,125356607864982),(1637,55012581810496695578968118),(1638,11946811531),(1639,9150512902143969075257),(1640,134156727541843),(1641,6493907013966452818001),(1642,873790147333865606),(1643,1121530463137374361),(1644,1771099121151404851217),(1645,3209985700644520189978),(1646,932341341543014539),(1647,2398292928204959301649),(1648,549711876000568456122660438150),(1649,1950106471098474522),(1650,62871559003796005113151628),(1651,108202661326189092844003375),(1652,549710061689389224559683682443),(1653,960671696029278924051612762146),(1654,1121515067961442473),(1655,122607760752670),(1656,1071952929924194439),(1657,436896997912944662),(1658,932341341542989959),(1659,977398780709625999),(1660,292759816382890001),(1661,106394622792065170369339409),(1662,9150404794861318774800),(1663,9187550532425552830630),(1664,8855513642148988043403),(1665,136904030486712),(1666,391848905400533017),(1667,75264635291046463315312792),(1668,1121528812259319953),(1669,711652309847171095),(1670,10551929466763308425241),(1671,8781474434036165386382),(1672,1012654901145611788609271324687),(1673,1288055334031769617),(1674,75263602025642968384438417),(1675,136905574080728),(1676,136905506881714),(1677,4169401060405654593583),(1678,1085492866535792785),(1679,35365286378642323902906374),(1680,15369650290),(1681,1982659),(1682,3247018815224130297870),(1683,13023946287331674546193),(1684,11807033199946923253807),(1685,34155364493402208028975135),(1686,1121529913180700840),(1687,616567590146598210915469172888),(1688,1094475325906215047),(1689,16040878287),(1690,31133086873890275574669337),(1691,5030631864864080928423537819074694),(1692,1080995317645164591),(1693,9150593986187239162008),(1694,16040878247),(1695,8929151952371149709393),(1696,8523395679932774998166),(1697,614085967522769794793001386134),(1698,8486430081957669707854),(1699,16241590296),(1700,7637866378407462453382),(1701,8855401009271242760281),(1702,1008923974476578905),(1703,8302034751047991951563),(1704,12322861933837510909966),(1705,100949106403997718168084494),(1706,73148203404908784562331787),(1707,279805884750227058823260405774),(1708,15680196381248863199246),(1709,134156727894211),(1710,188030850195478),(1711,963853891262038105),(1712,1876193),(1713,873798945037435014),(1714,8486466127797655748697),(1715,122060556288179),(1716,111226488575804151412940865),(1717,9150666047630171045977),(1718,1121529912375034008),(1719,8966153569795210166411),(1720,801736952214929472),(1721,133602945130635),(1722,8191327264458147504329),(1723,12282347667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577763,get4 s2577763 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577763 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d026bcc37914b1 0xac1f74d7b92b2 0x2d7c2404d7d805e 0x295a5afc36500fe) (w 0x272243bc36510ee 0x19cc4bc4d7f89ce 0x360628a84ba92f3 0x8126c1c2d51095)) (q (w 0x224c0aa4d858446 0x1b9c1b186f49b0f 0x1676138859c9b13 0x17a278c11109e1) (w 0x23f41494d8b8402 0x363e142854e9b1b 0x1a426c8c19311a1 0x2dc26c9c69f0326))) (q (q (w 0x6b45414c4d989a 0x365642886809507 0x33fe28a81a119fd 0x145416f81ad0989) (w 0x2e2628a8b889b2f 0x1d1c35b8aab14b5 0x296e3cb875f0f42 0x5ea555c0e31889)) (q (w 0x9ac4c24d9983c2 0x366e59281f0930b 0x36763eb81930ea9 0x1c5a6cfc0e3111d) (w 0x224c6224da184d2 0x1f410e88f29127 0x36962de86009b47 0x1fc41b3807f0bd1)))) (q (q (q (w 0x224a2f4c76d0d26 0x1a426d3c19301c6 0x28ee36f87551476 0x34b26d4c1cd09dd) (w 0x2d3c12e4dab97a6 0x33262c98cc9033a 0x6744e481d11749 0x2fd25d2c593001a)) (q (w 0x1cac4b84bf58056 0x36b60e68c208e57 0xaec2b289991841 0x36be3c787cf0a12) (w 0x16426d8c3b50001 0x27a437b4db393ce 0x2e1464385389b6b 0xa946ad4c879306))) (q (q (w 0x288c2af85090576 0x2e7436f4d5b912a 0x2244754b9d983a 0x36e644c83de9b6f) (w 0x1eb43788b310ea1 0x36f65928b309b77 0x224a6dfc8730685 0x1e45934dc18326)) (q (w 0x2d1c54782029b87 0x340e681848e951f 0x2c9a62acc550d35 0x1f645eb807d138e) (w 0x1a943d987e30f46 0x1f40ac49c78dee 0x37160c5886097af 0x371e03e821d10d1))))) (q (q (q (q (w 0x101620284090c29 0x159413f81cd16b5 0x82429680008813 0xa4461c828f04c2) (w 0x27544c984c08a5b 0x125c262499389c2 0x3726047835696b7 0x1842185c30b0b05)) (q (w 0x144c1aa88ff063a 0x2241a24dcb88e2 0x373e1b880b29b9b 0x7fa084c1090c21) (w 0x2b860f0814715c2 0x4226e8c8df1665 0x87435241098222 0x32a665481589ba7))) (q (q (w 0x3756001800b0229 0x36964228da50241 0x2f401080570b45 0x31140ab81f303e2) (w 0x8604485c7102a 0x35023e1c13f0f85 0x2e40aa4d4188ea 0x2d2a05cc0e10242)) (q (w 0x3312070c8050b5a 0x3cc3084b4b898e 0xd8c54d4cc581f2 0x375e13a8a6c9537) (w 0x102c6ecc15f0d89 0x377613a8dd89bb7 0x23fc4e0813d0c21 0x144c436848306b6)))) (q (q (q (w 0x30dc42287d90c0a 0x5740af86c504ea 0xda450a40998132 0x11fc26883c1047a) (w 0x21b42b985710906 0x369430086051016 0x376411ec275108a 0x1e343e6809901be)) (q (w 0x377442240998e7a 0xd8c2418649100a 0x1cf43f380990f46 0x8aa04cc7e71bb6) (w 0x2a1a115c55d0bde 0xf341e582b70a36 0x4cc4d586f689a3 0x29b42338ad3123a))) (q (q (w 0x1b1413a878f0f9e 0x107c21087b30fce 0xacc3c787cf12da 0x10861e583c5056e) (w 0x26c42f7c50f054d 0xadc08f843108de 0xf2c26887e3078a 0x21ba218c5690842)) (q (w 0x120c23f85a305e2 0x21b407580810ae6 0x18140aa81571016 0x28561478a6d0c02) (w 0x9ac3ab80ff17c1 0x184400b8a1504c2 0x30842498133050e 0x24e44d88ad30dae)))))) (q (q (q (q (q (w 0xfcc38e878d0f9a 0x1efc1e583c50566 0x1ecc0f5842100be 0xadc21886c50822) (w 0x1bda50ac78f0f9e 0x1b1402f8a15123a 0xf2c0f583c50862 0x39467c44218842)) (q (w 0x247468486f70d4a 0x37043ab44319362 0x98413c87d901ca 0x15fc26c86f70f46) (w 0x10c42c9847308e2 0x125c1e28c2109ce 0xf341e584d10fc6 0xadc3e7840f0f66))) (q (q (w 0x1f9c21186c50f1e 0x84c3fd44218842 0x2bb410f89c68863 0x6745a784cf17f6) (w 0x332461080df17ea 0x125c2c9878f0f9e 0x133e239846f08e2 0x7dc1428dad04b1)) (q (w 0xb0c52041f7899e 0x1f643628ba31a7e 0x8145b9896f0126 0x46c116819d02f6) (w 0x7842c9878f0f9e 0x13463df86f70f46 0xb0c3628ba311d5 0x31b430887d901ea)))) (q (q (q (w 0x81412f80790056 0x1ecc23887a30b26 0x119c23986f708de 0x13640ce8c2089b3) (w 0x119c3d981f709a2 0x784238846f08e6 0x30820fbc4cf092e 0xb0c3ec849713ae)) (q (w 0x39441288eb0fc6 0x17c04486c51746 0x1e8c3d986f70f7e 0x11c4237847308ce) (w 0x2ca267c1f70e7a 0x2f92268c6290b72 0x33c5b044d9845a 0x8b40bc45b9828a))) (q (q (w 0x1e8e12e825b0352 0xf723e7c89f12e5 0x191c2ca47fb913a 0x145426249c78aaa) (w 0x78449e800c93af 0x2906294848e942b 0x254a5b9c3c50b22 0xd0a5f0c45d0f8e)) (q (w 0x155c66846218c42 0x96a664c3db17cb 0xcb42994cd184f2 0x31fc2738a7f0fda) (w 0x10fc1a84c7f88e6 0x36964658b609a13 0x225c1268b5107bd 0x36c26d6c5930bea))))) (q (q (q (q (w 0x36c62c980790112 0x24ee2c984e71275 0x160a6e0c83f18f9 0x139c4e4857d0812) (w 0x121c244872a8813 0x31f2204c5930812 0x2f2a204c4090852 0x121e298853503a2)) (q (w 0x4cc1a088df141d 0x12262238449061e 0x1cae00680071791 0x272627381cd1719) (w 0x228a5e4cb9d02a9 0x1d0263ec1e300da 0x35ea6edc6b101ce 0x11743f64d7b91fa))) (q (q (w 0x377e23286fa9bbb 0x112c1cd81331349 0x26f0c32d143a 0x269c3bc4d819b02) (w 0x287c5cf857c9bc7 0x379628489b0943f 0x2c6f3c06d0885 0x37ae2c6857c9bd3)) (q (w 0x52231c56508c5 0x279a00ac00f0026 0xe2c4c18a670aca 0x123c4418895070a) (w 0x2a441a3438b88ba 0x172c44b887307be 0x279e4f480f10b92 0x2b4c18781330db5)))) (q (q (q (w 0x325a548c883088e 0x272646e85831392 0x143c2528bd3182d 0x326a252c9c909ce) (w 0x9f464b49c9894e 0x21b424183fd1a8e 0x30bc486828f0c0a 0x27246d94c9784c2)) (q (w 0x114410488709393 0x1d9c44a87b71752 0x139c1cb858490e3 0xdec0c488aa872f) (w 0xe5c1ad837f10e2 0xdfe287858f0b1a 0x27241578d5b1a45 0xabe252837f06f6))) (q (q (w 0x28221bdcd7f1819 0xabc1bd437f8aee 0xe5e6f2859086f7 0x22d42af89571605) (w 0xabc45382af06f6 0x20463d8154855f 0x9e40ce8aec86f7 0x15de667875e894b)) (q (w 0x21c620080e507b5 0x12f24abc21d0a45 0x164c2798c6d174e 0x2afc1278582897b) (w 0x18a2127c59309be 0x12043d344f39116 0x202640481569393 0x282626e850d0a6d))))))) (q (q (q (q (q (q (w 0x15cc149851d0905 0x171c40585fd0c7e 0xcc186451d8b92 0x17f417588689607) (w 0x33a2175c1590b8e 0x1ec25d4c1e31302 0xfcc5274c6d98ee 0x157c38788dd1276)) (q (w 0x293e01782e09277 0x17c217434d869a 0xbec1a683b49937 0x68467f88dd182a) (w 0x14543d5870f09c2 0x138446e434d91b6 0x196c01086e899d3 0x1e9c17884d718da))) (q (q (w 0x1c340e185210a46 0x8442b4851b0eee 0x11744ca87a689af 0x135c2818a2308a2) (w 0x180c47d88430f2a 0x1d841088c390bfa 0x1c3c0dd8ce907e6 0xd36254834d0e5e)) (q (w 0x179429184f90861 0x135e10985cb11f6 0x28a232dc1a10409 0x28a610888450112) (w 0x3b41a382cb0685 0x8462285010c36 0x171c10880891452 0x316410242cb8d0e)))) (q (q (q (w 0x56412580790316 0x17f2636c5c7110a 0x6a165c8450596 0x3a422a886f152e) (w 0x1ea463686d101da 0x5ac34387770e1a 0x28044ec8483077a 0x242c147860510da)) (q (w 0x145423387a706c6 0x1e54165800111b6 0x1ed43d787610dd2 0x210c38687770952) (w 0xb2e1a688a90e92 0x354254bc5151781 0x1a6c0e1807f09ee 0x33a60b0815f0f4e))) (q (q (w 0x2ccc1a18c770f4d 0x1a0263bc1f10a02 0x37c58789350452 0x1ae463b807902ba) (w 0x50c239879519d2 0x205434388fb1086 0x84442285fd0c06 0x22a41658a970e5e)) (q (w 0xd343a487af0ec2 0xd3623387a68597 0x22a4264860706e2 0x1a6c27787610f6a) (w 0x146c1048c59039a 0x314457744ef8f5a 0x155c6c78200952f 0x202c4c2856f0316))))) (q (q (q (q (w 0x22a4264828f0c02 0x1d842c987490f6a 0x261616587ad09de 0xa145a78a270401) (w 0x164c2778985119e 0x1264387851b0596 0x8446cf44ef8596 0x1ae43b08c95130b)) (q (w 0x1d240c9846700be 0x37c45d4a278e5e 0x84403c86b9111e 0x22d44028c5e95df) (w 0x2af422884810c92 0x3e4094886b16fa 0x1fc3ca814302ba 0x2b640af869b06e2))) (q (q (w 0x1cbc3a4819315de 0x243a435ca2700f2 0x1d82487c5ad0bf2 0x20fc45a486b90d6) (w 0x12cc26582c6957b 0x1ebc27f84f9058f 0x92c074859b0c32 0x221432688fb03de)) (q (w 0x21142fe8603102a 0x2040c987770e1a 0x132e1088089010a 0x193447d8177058d) (w 0x17f430181dd03ce 0x60c30c8c390bc2 0x224651859b0c96 0x5de10880850102)))) (q (q (q (w 0x9341148499119d 0x3a40aa85c90bea 0x23b43d98177026a 0x132c454826704c6) (w 0x1c343d487610da2 0x1d240c984a90eee 0x5de397886b0dd2 0x37c0b0888f0d71)) (q (w 0x1e462a814302ba 0x315a0c1c7610422 0x60c0b186e9130a 0x289c0bb87a70ec2) (w 0x5de39787490326 0x64c3b0821111a1 0x5dc0f3c72f0e92 0xee17b803a82ef))) (q (q (w 0xb1e3d682cb1219 0x2af435c417782ee 0x1d243bc88a904d2 0x1e9a325c7610f56) (w 0x1ebe228845d1402 0x1ae45ce826911e5 0x373a435c6e90e92 0x123a447c8490032)) (q (w 0x23b61ad8467025e 0xee292803b0165 0x1e9c01d845d11d9 0x63463d85b1111e) (w 0x2c2402b80ed01c6 0x314c623843110d6 0x1ddc38686e918aa 0x20542e382110e92)))))) (q (q (q (q (q (w 0x180c2db88fb0bfa 0x984422860510da 0xee34d872f02ee 0x1eb40c9818303e5) (w 0x1d24236890d0596 0x21142fe88150422 0xec397817704c2 0x198403c884e80af)) (q (w 0x5bc093827d02ba 0x1c3c23981430892 0x148c22885030b22 0x15c3d383711416) (w 0x23ec108869b0076 0x2114302886d0c06 0xee397817704c2 0x91c0ed82291295))) (q (q (w 0x1d24163819303de 0x17f444288150422 0x1cbc0bb8261108a 0x92c0b28b9c80af) (w 0x17f444287490326 0x1cbc0bb8261108a 0xee16380570076 0x9843a484cb03cd)) (q (w 0x1e9c163872f02ee 0x1d8402b86e90076 0x167c524856e8077 0x299202bc21b042e) (w 0xa3c3b0417788e2 0x28444e887a68307 0x1ebc2c88a870a06 0x155c1f98c930a36)))) (q (q (q (w 0x202c47d856f0ae6 0x13bc0c186010c06 0x243416587ad0992 0x60e3b08aaf0076) (w 0x2a1c0f3c28715f9 0x1eba163c55f1446 0x145c3ca82c7155e 0x60c3da88cf0b2a)) (q (w 0x126427787610a36 0x60e01d890d0596 0x192c4678461058d 0x12640c182611152) (w 0x146c48684ef0596 0x7042e8403b8076 0x12fc17c8a4e8307 0x13740d08a09040a))) (q (q (w 0x326430041c18a22 0x112c53b86e88597 0x2abc49d443194fe 0x305420482610f4e) (w 0x1eac3bc84e71922 0x3b45ef44098ec2 0x31b2236c15702b2 0x1f4041869b18f6)) (q (w 0x11c4374879508da 0x101c30a88b31782 0x1204241845508a6 0x171c3bb870d0f52) (w 0xaec142868c897f 0x28242748a8f0932 0xd32265c5110a6e 0x1de4265835b097e))))) (q (q (q (q (w 0x144448687ab0e92 0xec3d88c750da2 0x181443685fd0f6a 0xd363b088a9051e) (w 0x29fa25fc07d08d9 0x12fc3748bad063e 0x12043ca869b10de 0x1e9c1ad8375170e)) (q (w 0x23e42748b850a6e 0x12642a982bb05d2 0x1ea430e834d0e26 0x1d243bb87790e1a) (w 0x31d436885110f56 0x181443685fd0b8e 0x243420488a9051e 0xd363b0803b0f62))) (q (q (w 0x2a841ad8a471391 0xd34228858f0a6a 0x22a4147860510da 0x24343d587790812) (w 0x1ec463a85110ec2 0xb2c147434d8076 0x162c3da88a90a66 0x31d41a685570abe)) (q (w 0xec3d885110e1e 0x21ba165c761121a 0x17c2ca434d8b6a 0x22442d86b88813) (w 0x119c3ca86e900be 0x1cbc2ca847108e6 0x1d2414785fd0b8e 0x139c60a44bf8ec2)))) (q (q (q (w 0x12fc277c2611152 0x243401d87b10e1e 0x13bc3d844bf8596 0x10c2277c90d0076) (w 0x50c22286e90112 0xa2c56f86808863 0x153c2aa858d0862 0x171c44282470452)) (q (w 0x1c3c277828f0bfa 0x2dac3d687950326 0x12fc2c9850d0a1e 0x1ec43a482cb0e5e) (w 0xee3b0890d0076 0x238410289af149d 0x1d02165cb391762 0x1e40ab44319652))) (q (q (w 0x13be0ac86de897f 0x167e1fa83f90c29 0x2a522d8c9611319 0x112c1d1831f065a) (w 0x16d6233845d16c2 0x17463ac892d0ea1 0x26e2325c4690b29 0x8d234dc5fd0cee)) (q (w 0x120a35cc3ad0756 0x8642ce46d187fa 0x856148828f042a 0xd541ab82fb1531) (w 0xd560a386128433 0x147a2cec19d0021 0x4228fc59d130e 0x4ec258459d84ee)))))))) (q (q (q (q (q (q (q (w 0x147c082810b0c26 0x2d54031828a8963 0x1f3c438470d83c2 0x2ba41cd85570f62) (w 0x161c3f185550a9e 0x1f743f282610c8e 0x147c12884b10dea 0x1e453681588e5f)) (q (w 0x37c3e5872f076a 0x1b0c25886f504c2 0x147c12982510eda 0x9e400844b18b3a) (w 0x1ffc14744b18962 0x1cbe25882588b3b 0xa2c39781a906a9 0xd56502851f09b2))) (q (q (w 0x6ac39f84991359 0x12c41c981e11082 0xd561aa87dd0a3e 0x21121c9cdb50ead) (w 0x1d5c3b787e704d6 0x147e2c684488963 0xe820f7c21103dd 0xede1ee83df076e)) (q (w 0xa42397c3a31361 0xbcc30a47498ffa 0x149424183bd064e 0x1efc1b184810a46) (w 0x3a435285a302ca 0x55452b8083010e 0x171c47d886d02ae 0x17f430186050d8a)))) (q (q (q (w 0x1e3438e82911906 0x188429147a98f9a 0x1eae0a386108c43 0x2c0a284f516c1) (w 0x1f2e02281308f5b 0xecc06780c90261 0x13441f827d10ca 0x1f3e27582b30562)) (q (w 0x28023fec1010261 0x23ca3ffc2111026 0x249a42dc26901c6 0x2dc2d1486b84d6) (w 0x22a65e38524911f 0x181a04cc0990ded 0x90c46848ed8992 0xf440ab424390d2))) (q (q (w 0x84442783d18266 0xbbc1a6801891f3 0xd1405984810906 0x1a1c2db886d03e6) (w 0x17f43018605102a 0x150c383401986ca 0x2274529434d8a7e 0x249e07189348e0f)) (q (w 0x28a430f805b0629 0x16e0108c2d06be 0x38c18ac2690495 0x1ec42f890086bf) (w 0x16c6e6461f841e 0x84414985fd0d0e 0x222c336852480b7 0x61242fc21106c6))))) (q (q (q (q (w 0x36e44f4492d875a 0x8bc418493b81e2 0x2fc464d498d845a 0x11bc08a43e387c6) (w 0x11cc51749af80be 0x2726233842e9373 0xf344e4842502d9 0x343c0e885830afe)) (q (w 0x42c6638bf51816 0x263408880ff177a 0x5b612888f50b26 0x366a4e4cd351a8d) (w 0x2e8c69a49d18fe2 0x1bdc36287b30e7a 0x2e8469a473d8fb2 0x1b745d7890d1a8e))) (q (q (w 0x5b439e80010b0e 0x44408580ff08ce 0x229a0b6c22f131a 0x5b411787b388e2) (w 0x954117859316b6 0x5a20b6c98d0066 0x1f664c6810b01fe 0x2eda15fc2bf0601)) (q (w 0x1cd45194a05865e 0x18cc4b847359102 0x146439a845d091e 0x1384003463391ea) (w 0xa1c5b04735994e 0x3772513c2b70766 0x239451389711466 0x8bc2ca87350c66)))) (q (q (q (w 0x4440048255045a 0x1f6447a816d0066 0xf1a319c98d04a2 0x8940b347358266) (w 0x15d408d8539144f 0x123443d85090c3a 0x23642ca842512e2 0x5b43ec863311ea)) (q (w 0x2634004810b01fe 0x2454617416d84a2 0x2d22246c1590b8e 0x824112848d00f6) (w 0x14241c485388aeb 0xc24095896b009e 0x15d4000404f83b2 0x35fc2bf804f0442))) (q (q (w 0x37c117811b09ce 0x5b4007800304aa 0x13e347825111ea 0x4ae207883f0229) (w 0x16341c4c4731239 0x139c2bf89410aeb 0x23d4027810f001a 0x5b4128822d045e)) (q (w 0x18ce6a587bc809f 0x323ecc21f02dd 0x23d42ca8d011326 0x13c001825504a2) (w 0x11cc5be88a3092e 0x23660b6822f021e 0x2b8408d8be10fb1 0x2df418d88f511b2)))))) (q (q (q (q (q (w 0x4fc2398d551146 0x8b4117810f01f6 0x1f66027816d04a2 0x22ac2c683e11321) (w 0x19c2258a3d001a 0x5b40a3800f08de 0x4ac2c686fc91b3 0x46c0e885830afe)) (q (w 0x8b423788d915c2 0x1f640b6800f0006 0xc08a825111ea 0x411687d902da) (w 0x81c2c9896891b3 0x9540b6828703c2 0x19c02e833a922b 0x25042c6858b122a))) (q (q (w 0x160c2bf82f50256 0x8b411781d1043e 0x40c027800f0006 0x94447a800d11b2) (w 0x1763ec800102da 0x1742528d5503fd 0x8b41178287001a 0x94447a800f04aa)) (q (w 0x5b40f088d90206 0x13ac569405d8002 0x3c143800d174a 0x250400088f502da) (w 0x8bc116810318e6 0x236402e84290b06 0xf8451e405d84a2 0xc1c19583e31146)))) (q (q (q (w 0x16042bf812b0796 0x23d400780030b1a 0x4ac4ea800c84ab 0x26bc2ca86fd0a32) (w 0x95447a800f0006 0x13c3ec805d03d6 0x944117822d02da 0x171c61d876284ab)) (q (w 0x30fa17acc45104a 0x14643414307883e 0x9540068bf313aa 0x8b447a805d03d6) (w 0x13c0b6800304a2 0x3114370405d8fb2 0x95640285cf0522 0xf8e62288df1859))) (q (q (w 0x12965ab8bc30f79 0x2fcc18388811a05 0x23d4007800308d6 0x17c23a8114860f) (w 0xc0a38ce091b3 0x23a61f288e891bf 0x23a4037833506a1 0xc09582b10632)) (q (w 0x163446f406f801e 0x23d438d806f0b02 0xa1c0068cdd11b2 0xc1c47a8003050a) (w 0x9440b687d900ba 0x123436e406f845a 0x23c04f80010fe2 0x37c117806f00f2))))) (q (q (q (q (w 0x1f6402e804f02da 0x1be21c854c809f 0x2102095c97f0ee9 0x1bd20b6c279034a) (w 0x20142e7884502aa 0xc662e38c62860f 0xf7219ac1c71815 0x1f661fe848d81ce)) (q (w 0x1ef43f588610dd5 0x2366027825c8fd7 0x754474c58b0a71 0x23a247ac54f039a) (w 0x23d442086690396 0x153c6488713181a 0x8bc5b5868d1306 0x165428787750f36))) (q (q (w 0x2c8c52a87a48cd3 0x1e5c08f8ae91736 0x153c2ab875f0cd2 0x8bc2ca850f16d6) (w 0x2dfc0a38d6e8cd3 0x19a435b827712de 0x2dac1188775181a 0x165464887130a1e)) (q (w 0xd401989868463 0x1e6e0168d308cd3 0x3752474c4011111 0x2f4c45b48f580d2) (w 0x8bc4c58335116f 0xa8c4d64335838e 0x1ac248ac17b02fe 0x17f4147877112e6)))) (q (q (q (w 0x24762e485c71016 0x13640678c4f1359 0xcd412f496b8016 0x25f219ac22f04b6) (w 0xcd406986470972 0x8bc002896b04be 0x97c69e859481a7 0x129c003496b845e)) (q (w 0x97c12d81c70a9e 0x16540698cd5045e 0x26b4151825f066a 0x1e5a4b5c22f12d6) (w 0x1b411e844b08ba 0x4fc3d2898b0802 0x1c2c3ca86b702da 0x1dcc3d0875f181a))) (q (q (w 0x145428980010f32 0x8c406f80d30a76 0x25ac08580fb021e 0x35bc48a416d8b2a) (w 0x5b40a1897d9316 0x16544b580d30216 0xa8c0938b7e82db 0x34c08a817f135a)) (q (w 0x16540b6896b028e 0x1bac66f8762822b 0xddc44087f10d3a 0x35cc000851906a2) (w 0x2c8c1f384a7036a 0x133424c89ad0a9e 0x37c007806b00c6 0x8bc2ca816d0462))))))) (q (q (q (q (q (q (w 0x208ac96b022a 0x183438585170c1e 0x4cc08a87050c26 0x37c2ca80d30462) (w 0x34c4be816d12d6 0x23d44c541158b2a 0x17f42e381550266 0x21041308277051a)) (q (w 0x1b9c3858211034a 0x43d0875f181a 0x34c08a85150a26 0x8c42ca896b01be) (w 0x2f94438411582da 0x100444e88890c1f 0x9e414687a50bfa 0x1b9c35b87950422))) (q (q (w 0x9843d0875f181a 0x18e41ed87b4851b 0x1d82183c3071112 0xc1c37086b114de) (w 0xd4413c8881172e 0x155c2538445000e 0x153c34681330736 0x144c24c8a6b135a)) (q (w 0xc1178001051a 0x9843cd86690012 0x23a43d2428d97ce 0x1adc3ca855704f2) (w 0x145c5ac887f181a 0x444130828d03d6 0x4540048be701fe 0x1654118822f02da)))) (q (q (q (w 0x1b8208ac96b01be 0x2ecc4ca416d82aa 0x143c3f18211050e 0x229c3d98c2f0b2a) (w 0x24343df8ba30e7a 0x8c6000822d0766 0x11744b8839d1bb9 0x4c2146c2bb08ce)) (q (w 0x20fc12e8a5f004e 0x572013c04f04f6 0x1f0c2ca831f0696 0x8c42398a2f0286) (w 0x13c3ce828d004e 0x2d52013c22d0766 0xf1c08d8bbf1aaa 0x2cec14382850b1a))) (q (q (w 0x7dc64885950a2e 0x8b41d9804f0f3a 0x1f8c2288d1a845b 0x2e8c42187130fda) (w 0xaec0138cb3121a 0x1efc1168001185e 0x93a118c79d051a 0x137c11885930e12)) (q (w 0x125c11680271086 0x1ffa013c79d0576 0x1c4c3f687e308a2 0x229c0008c2f099e) (w 0x125c42184df10c6 0x1e7414687bf0576 0x9e42dc8c08845b 0x62c12c825f03fe))))) (q (q (q (q (w 0x228c29184b30412 0x1e418784f709fa 0x193447d8b27149a 0x280431f86430d0e) (w 0x1e743f1851906c6 0x229c16185950fbe 0x15fa118c90d175e 0x93e610858d04f2)) (q (w 0x114412784e50461 0xa343df82bb0fda 0x8c611680270f3a 0x5a2127c4eb06fd) (w 0x2a1c127830d107e 0x1a941bb80411a12 0xb4447c807b00f2 0x5140a186110dba))) (q (q (w 0x434087e3185e 0x8c428b8b7d0a1e 0x1e7414682bb0b2a 0x36da013c22d004e) (w 0x4118cd471746 0x7dc02f82c30dba 0x2ebc01387b308e6 0x1e74146890d045a)) (q (w 0xb0c11886dc804f 0x43d9847300be 0x17d41af876e845b 0xd7a118c1590b92) (w 0x64c61782690b5e 0x436e8d470eae 0x9ee2308176849f 0xacc22f850f14b1)))) (q (q (q (w 0x1e3c3ce80270b2a 0x2fb2183c27b08e2 0x203436286a504c2 0x1efc1fd8c370cca) (w 0x145c1a48001091e 0xdfe40788448693 0x24e430883490b29 0xf4c1e483cd1266)) (q (w 0x1e743f18a870aae 0x30bc13d8b7d0f1e 0xacc1ea83070fce 0xc1e238871b175e) (w 0x1bec4d883c90fd9 0xe761448bfc8693 0xb0c6e0898f1a8d 0x14cc5d7835b0666))) (q (q (w 0x8845c484e70a6e 0x24343df87571842 0x1ecc237846703ee 0x1e3c3ce84971922) (w 0x29f41ee43c98a22 0x3c413582c3079b 0x1b743ab83fb175e 0x11cc0fb890d0382)) (q (w 0x125c3d9846f08e2 0x308411083c90fce 0x50c63043c9985e 0x119c1e487be87a7) (w 0x29b450743c99922 0x762385c26b0ccb 0x9dc021895d129e 0x55c36284fd0b92)))))) (q (q (q (q (q (w 0x1b740448d350db6 0xf1c16181330286 0x1400187df114e 0x133e26785948e7b) (w 0x1b43cac2350d01 0x29fc27a84430f87 0x1f0a407c3890286 0x1f0e224844b09ea)) (q (w 0x2d44475487f8512 0x8b40448231175e 0x1b745d18d47173a 0x11cc233805f121a) (w 0x1d5c2ca87b308de 0xf240008497099e 0x23ac5a88c42899f 0x8b404480e5175e))) (q (q (w 0x243436e8ba31a8e 0x11bc239846700be 0x8b600084970f66 0xabc41f841d04f5) (w 0x3042474c79d114e 0xe4c1fd85c70c7e 0xfec3df43938f7e 0x253e228845d1822)) (q (w 0x25ae3d68de7063d 0x25f6272840f1bd5 0x12042058dd91a7d 0x92a4c6c7bf1822) (w 0x5740af80df12b2 0x17e40fa80791836 0x1f9c4c686490b5a 0x25ac517864f12fa)))) (q (q (q (w 0x22ac22f845d03b6 0x110c0c9845108c2 0x1e3c3ce8757101e 0x14345d780010fbe) (w 0x164c1e4850f0f5a 0x235a4acc143099e 0x11746ef896b92da 0x14043148d510f7e)) (q (w 0xe8c107835301c2 0x1e45b482e30d4a 0xb8e3c7810f10a6 0xd242c884211481) (w 0xc6c3df845d1bba 0xf1c00188a303da 0x1f7c3ce87e705c6 0x1eb4453850d0002))) (q (q (w 0x30bc2c983c90a1e 0xb8e0a184cf12b2 0x193c4298bbd0609 0x10842bf858d0712) (w 0xb8c2738d7f04f2 0x50c4ac8c2f1842 0x14342c983c90002 0x1842171c4cf0a1e)) (q (w 0xf8437e825d17d2 0x30846bf8279081e 0x143c3d6878f0f3a 0x133c2c984490792) (w 0xc143e18442860b 0x164c1e4850f0f5a 0x34546104305899e 0x83c20e81010d4a))))) (q (q (q (q (w 0x64c1af81f30d8a 0x35fc61045018eae 0xa1c5f4825690a7 0x214c207861d0af2) (w 0x17d42f285010212 0x37430885c90b96 0xc14099814702ae 0x14345d7878f0f3a)) (q (w 0x1b7404485930f5a 0x133c28788a705c6 0x42661783c90002 0x424230897d1155) (w 0x25ea084c78f0f3a 0x1e3c08482b30842 0x14342c983c90002 0x42661784cf0a1e))) (q (q (w 0x22ac6d78cb91521 0x3c444942578f1e 0x160c3ab82610326 0xac415984e5004e) (w 0x1eb43c7879d04ae 0xb8c36e80890b26 0x243416183c90002 0x2ebc28788a70212)) (q (w 0x2a4212bc4cf0a1a 0x1b1441f842b08c2 0xfcc2108d350c9e 0x42448682c304ae) (w 0x164c3c7879d185e 0x1b74044850d175e 0x133c28788a705c6 0x2a42084c3c90002)))) (q (q (q (w 0x95e45586fb0506 0x173c001873502ad 0x253c1c9864903da 0xa0e3f687bf08a2) (w 0x95c15882b3084e 0x1e741f98d350d8a 0x164c3d687df0f1e 0x417186dd0112)) (q (w 0xb0c08487e70792 0x2ebc28788a7121a 0xa0a12bc4cf0a1a 0x1f7c15882b31bba) (w 0x2242c987ad0a1a 0x143c45382e30dba 0x1f9c1e48001099e 0x1cf2141c90d0212))) (q (q (w 0x1efc1fd81ed0346 0x14a42958c21091e 0xd244f385910eae 0xb0c12b82831156) (w 0x164c3c7879d121a 0x1b74044850d175e 0x133c28788a705c6 0x4243f383c90002)) (q (w 0x1bec48389b084af 0x25bc0b442839156 0xb8c278896d1842 0x143c12b82830562) (w 0x164c084879d0f1e 0x11744b54305899e 0x143418281ec8727 0xacc1c987bf0fce))))))))) (q (q (q (q (q (q (q (q (w 0x143c08482830562 0x1e3c267859304ae 0x360c36243058f3a 0x4cc0a38c830c22) (w 0x1eb443f8443185e 0xac417186dd0792 0x143c08482570506 0x1e743c784cf0b26)) (q (w 0x195a272c3050eae 0x3b4074886d0b46 0x76c0fa88470bce 0x1c7402881470886) (w 0x1d5c04487cd0f1a 0x351c07182308a03 0x140430882d51096 0x1d5c0c984e508a2))) (q (q (w 0xba41c987bf060a 0x95c14182b10566 0x1b7404481090fce 0x2ebc45387ad05c6) (w 0x133c2c9850d0a1e 0x1e3c3ce83c90002 0x2184108876e8213 0x1b146c1803a8463)) (q (w 0x90415880e301e2 0x130426f84b084af 0x90408487e3092e 0x64c2fe8baf05ae) (w 0x56411885c70316 0x1e7408482570fc6 0xb8e1fd881e8463 0x12bc61784ff03dd)))) (q (q (q (w 0x1f9c2158583098e 0x172c2ab85e505c6 0x17b421f8a0f150e 0x98411482370d02) (w 0x17d44ae824b049a 0x4243f187df0f1a 0x7ac15880170006 0xc3ca43058326)) (q (w 0xc12257c0050793 0x4cc25743059016 0x1efc18285c9141e 0x9040a7824f02ca) (w 0xd4404081eb04ae 0xddc0028dcb175e 0x1e3c3ce807b0d4a 0x22445382d10566))) (q (q (w 0x1dba040c23100f2 0xec6c18d47130a 0x372c5d781930102 0x1ec45386a506ee) (w 0x1e7411880790112 0x1408487e30f1e 0x20612082b30562 0x3082118c1fb12a9)) (q (w 0xe340b4424f96ee 0x10412782b10462 0x145c453807d0d4a 0x40a780030b2a) (w 0x30ba020c0790102 0x5642e385fd187a 0x360c0208d4701c6 0x90401d82b10f3a))))) (q (q (q (q (w 0x1efc1b1823a8083 0xf1c6ee84510266 0x1e3c28b8b3b114e 0xac400181090fc6) (w 0xecc07880810002 0xacc002804107aa 0x28941e340418b2a 0x14001833d06c6)) (q (w 0x2ebc27e8a168103 0xdc15e82d71386 0x1b140d48079008a 0x37c072800102ae) (w 0xd8c04087ff0266 0x4243f188a7078e 0x114461780050006 0x173c22e87bf07f6))) (q (q (w 0x253c31f864d0c92 0xac401387e7121a 0x1043ab82b30f1e 0xd6c45440818fbe) (w 0x8141ab84c50412 0x8c60d480a50a2e 0xb441188c390001 0x190c40288fb0102)) (q (w 0x1f7c24b894f0c92 0x1f9c48681090fc6 0x1e3c1588027185e 0x20602087570566) (w 0x7bc5d784f90b65 0x1f8c3ef818b035e 0x95e2f288fb0212 0x98413a8c5b0d89)))) (q (q (q (w 0x11401b43058fce 0x55c36280df00f2 0x17f42e389ab02aa 0x4243f18305108a) (w 0x95c3018c38899f 0x1f9c08487e3099e 0x814403866c84af 0x29428b8231060a)) (q (w 0x4cc12b80010352 0x2043f6844905a2 0x24341d98027185e 0x4243f1878f092e) (w 0x1d5c15982b1000a 0x2d7435240278082 0x365c01b8baf0126 0x4243f184970352))) (q (q (w 0x6bc26040818222 0x2040008c37175e 0x1f9c3df8c2f04ea 0xfcc207896d0612) (w 0x360c2788aff1a8e 0x1d5c01382d50222 0x1e3c3ce84970082 0x9e15881090fc6)) (q (w 0x2841e3832318e1 0xc085815d0146 0x78a020c143000a 0x22044a240818006) (w 0x5741e38cc5178a 0x110c04080a115b6 0x9c37b81430082 0x4243c7879d0566)))))) (q (q (q (q (q (w 0x2b4a013c0050006 0x9c45580051972 0x1b72020c78f0f3a 0x10409981430cca) (w 0x142c3f38c2f04d6 0x9c455810914b2 0x24343ab878f0f3a 0x206144824e8083)) (q (w 0x6a636e8a610d4a 0xf1c1c4830f0266 0x5dc1d981e9114e 0x4243f18041056e) (w 0x9c45580050006 0x1b72020c78f0f3a 0x229c1c48c2f1a56 0x1f8c15b81770766))) (q (q (w 0x9c45580050212 0x8c6486878f0f3a 0x93e00281430791 0x283c2e385fd0961) (w 0x93c36e84af0266 0x104000823114b2 0x22ac08487e3121a 0x1d5c3c7879d004e)) (q (w 0x17f418c83ea8083 0x30bc25882db0842 0xaec52c83a31362 0x9c45581090fc6) (w 0x4020878f0f3a 0xd42118c24f0dba 0x1a941bb82db062e 0x1e4044807b114e)))) (q (q (q (w 0x95e15b878f0f3a 0x95c617823511f1 0x4243f18231060b 0x1b740008041000a) (w 0xaea118c133049e 0x8c456983a3060a 0x1f8c000824f0dba 0x1e7401380050212)) (q (w 0xaaa118c0410f1e 0x20142028291043a 0x2ccc312862917be 0x1f343c6871d1656) (w 0x27e4352430586c6 0x7f40fd830500fa 0x278c36b85950f7e 0xadc00b85671842))) (q (q (w 0xcbc194830f0642 0x30bc2c880050886 0xcb456d88a70dba 0x1f8c225844310fa) (w 0x9c45580050212 0x8c4020878f0f3a 0x2046e987a8860b 0x1d5c08487e30266)) (q (w 0x30bc0a186dd0462 0xd62040c305114e 0xc1605282db062e 0x20611880410102) (w 0x181c1048c511671 0x9ac1ab8bc706b6 0x30bc05282db10f2 0xe8c3f389b11676))))) (q (q (q (q (w 0x8c404082bb14b2 0x1f8c24b87570082 0x1e7401388ab0212 0x44457840418f1e) (w 0x204183890c8103 0x22ac08482bb0103 0x5da118c78f0f3a 0x9c4558231060a)) (q (w 0x8c6020878f0f3a 0xadc45581e71529 0x30820f3cb070f1e 0x4443d181e704f2) (w 0x1e3c3ce80270006 0xc3c0d441e78082 0xf1c0f481330286 0x4243f182b703ce))) (q (q (w 0x9c45580050006 0x8c4453878f0f3a 0x26c41d187c68353 0x22ac00281090576) (w 0x8c43c7879d004e 0x15ec12e41a98352 0x146420c81af05be 0x23e20d7c1110b2a)) (q (w 0x1b7414381e78112 0x229c0d783c70286 0xc08487e3092e 0x6a40008041000a) (w 0x95c1e841af985e 0x5dc43e81430dba 0x22ac08487e3035e 0x43c7879d004e)))) (q (q (q (w 0x6ba0d4cc2f0352 0x1040d482bb0102 0x1e3c3ce80271156 0x31a430840278212) (w 0x2a1c330828a8083 0x323c5e686fd00da 0x66a040c14708ba 0x276427c886f0bbe)) (q (w 0x144c45383391402 0x2043df81b50952 0x17f4302881510da 0x1e343f385951872) (w 0x1f8c10887df0f9a 0x6ec36b82410212 0x7ac020879d001a 0xf94653419b804e))) (q (q (w 0x13840d2899317f2 0x6a613c89d50a26 0x237c207858d1331 0x6a428c8b7d10fa) (w 0x340cd82790b2a 0x125c020800b028e 0x9c084878f0f3a 0x16344c8404183d6)) (q (w 0x1184455840f1842 0x2c2218c7d0f86 0xc2c098419b8f1e 0x2e4c36282610856) (w 0x24340ae86dd124e 0x2ebc4b2834b0326 0x144c49c8ad3089e 0x33427a822910fa))))))) (q (q (q (q (q (q (w 0x184434087ad018e 0x9c3c7879d0336 0x4243f1821103d6 0x1eaa063c0410eae) (w 0x2c0442240cd828a 0x33406385948337 0x1bf452c40c7804e 0x13e432e41a99156)) (q (w 0x2df20d7c2110b66 0x1bf4483423190f2 0x95e16988ab15a6 0x22460d80990f7d) (w 0x9c066884f0102 0x844005823503d6 0x6bc5d78231114e 0x17f440a860311f6))) (q (q (w 0x1043ab87e70962 0x42406387df0fc6 0x144c3d64099892e 0x13d41678ad28463) (w 0x184411881b10f5a 0x23ec0d78baf0132 0x12c42fe8603102a 0x1043ab80c70fce)) (q (w 0x1f7c3c7879d092e 0x9c06681090fc6 0x2efa020c76f03d6 0x14b413081b5009e) (w 0x28043248805051e 0x114422e858d0f7e 0x2a1a04cc78f0fc6 0x2d5412e805d0cc2)))) (q (q (q (w 0x254c37e844b00ce 0x337461788a70132 0x784006828b033a 0x334084879d0cea) (w 0x1760208001004e 0x371c31c8da10555 0x2b4436e80f107be 0x2ebc0fe81fb0586)) (q (w 0x1f8c24b8b890b2a 0x2c2c486839b0212 0x33c66887570516 0x35402080011842) (w 0xca445386110892 0x112c02e831f065e 0xea42b38027019a 0x33402e86110892))) (q (q (w 0x18c461e4099804e 0x1f3c3df8d4714a6 0x26443e82bb051a 0x1e742b38cd10eae) (w 0x33c1d4839b0f1e 0x3546108b0b121a 0x33402e86110892 0x2ac42c84099804e)) (q (w 0x2c2c0848099150e 0x266013805d0c22 0xf7c188801b0b3d 0x1a1c44e834107b2) (w 0xd8c500839b0c7e 0x2ebc4538b610586 0x1e3438e85150a2e 0x4243f187df0f9a))))) (q (q (q (q (w 0x2dc0208001019a 0x1144013805d0c22 0x24342ca845d0f7e 0x2d8200dcc2f0132) (w 0x33400d83ad119a 0x17430880410002 0x844116401b804e 0x164c08487e30002)) (q (w 0x30c2013cc2f0036 0x18bc061859719d6 0x22744f48b2f0106 0x18fc16285cf0bf2) (w 0x120c45788350c92 0x3c43e6878d0e3a 0x93413185ec8083 0x20c043862f1862))) (q (q (w 0x3c42e785f913d2 0x2ebc6e18ba680bb 0x308413e8b890b06 0x2e8c1f984970c52) (w 0x85c02083fb0fce 0x9c0fb87570436 0x4243f18363185e 0x164c3d984730dba)) (q (w 0x119c3df846f121a 0x17450740418036 0x164c3c680410b9e 0x30bc237890d0f66) (w 0x7dc3ab84730dba 0x30ba013c01b004e 0x160a020c0271116 0xfec26387e7192e)))) (q (q (q (w 0x19b4241852507e6 0xd8c01380410c92 0x11bc233890d0f7e 0x4243f1801b0f66) (w 0xfe424580548037 0x120c29283bd08aa 0x192431483631402 0x1cb43f640278cda)) (q (w 0xd6c291850308c6 0x10622e8467091e 0xf741ed8137057d 0x351c55180e51356) (w 0x1c7c2148321061e 0x1eec02083f312e2 0x1b4c2fe85c7004e 0x1c543e2879d0522))) (q (q (w 0x6c2c387870f0a 0x18e4314833d07aa 0x161c3ee85690cda 0x2b046a640278036) (w 0x14da020c4e707e6 0x89400080558a22 0xd9443786a10042 0x120c4ca835b06c2)) (q (w 0xa4436985fd0082 0x1e1438a87c508f6 0x19241ea801b0b0e 0x289c643402189ce) (w 0x139c247841f0852 0xe144b8838a8083 0x6c2c387870f3a 0x119c22e804108ce)))))) (q (q (q (q (q (w 0x6ec01380210f76 0x161c3c3879d180e 0x11fa010c14f0036 0x88c29b402787f6) (w 0xd242c9805f0083 0x131c3ee86a10d82 0xd8c1b2845104ea 0x11fc2b8856d06b6)) (q (w 0xf5423d83fb0906 0x1f8433f8649067a 0x1762ab801b0b0e 0x159c3dd82b71975) (w 0x161c3c3858d00ba 0xf1a02ec33d0036 0x3bc17780731496 0x2c409980bd068a))) (q (q (w 0x295c03e8bd70166 0x123c1ad83910d42 0x2a1c5c183a9078a 0x11742c88ab11bba) (w 0x1e1438a87c508ce 0xf5400d85870f0e 0xc041ec4073867a 0x1dfc0418087067e)) (q (w 0x120c23f835d10de 0x1cc3dd89d907f6 0x180c2e385b700ba 0x1f1414886d30bfa) (w 0x18e431487850e2a 0x161c01087e10c92 0x1ffc00040218036 0x86445802080bb)))) (q (q (q (w 0x2ebc1f98ac31a99 0x21cc31f8b270906 0xf544f485cb0b8e 0x1ce00d85870f76) (w 0x237a04cc8d904b1 0x103c4a040b388e2 0x1b7205ec9530dfa 0x119c02f890d1392)) (q (w 0x229c05e846f08e6 0x16346bb8b7f0166 0x2ebc2c1857f07e6 0x6945f481cb0002) (w 0x1e7413c8099033a 0x6c2c38c070f0e 0x357c69a8bae817b 0x24345fd86dd1a8e))) (q (q (w 0x11bc239846700be 0x1f8460384970b26 0x400d8587017a 0xd245b940c3914e) (w 0x2046ee8c8f0b2a 0x228c18d814708ba 0x1f7454d852c818f 0x1eec1fd81ed0e26)) (q (w 0x1f843c3890d018e 0x161c4538003017a 0x217a063cc2f0036 0x6943ee8ca7098e) (w 0x1e740f6871304ae 0x2f43f08c070f0e 0x51c00d85870006 0xe8c1c940cd985e))))) (q (q (q (q (w 0x11740408c8f1bbe 0x30c06380cd0f76 0x161c3c3879d114e 0xc00080bd0036) (w 0x1c6c0da40cd828e 0x22ac22e81170f76 0x11c46a48b7d0166 0x1e1c3ce8003019a)) (q (w 0x35dc05e801b0b0e 0x222444e8aba8167 0xa3c4868d5f0bfa 0x97413a80df0222) (w 0x6144b781a31a8e 0x301c61787870166 0x6c2c380bd0fc2 0x28c0ae40b39aee))) (q (q (w 0x31e5be80c6819b 0x39615983a315a5 0x114422e89db0f75 0x25b40f687ba8213) (w 0x215c15e830d0982 0x229c12886dd185a 0x19c18e828b0e72 0x112c15d830f00da)) (q (w 0x125c06380e50dfa 0x75400087870f3a 0x17f434381c703a6 0x351c0848261051e) (w 0x1f8460380b304ee 0x6c2c38c2f017a 0x30a08bc1470006 0x30e001811708e2)))) (q (q (q (w 0x11cc4868d0d0db9 0xf1a08bc7b308de 0x1b7406f8143019a 0x25cc29e887107b6) (w 0x6c2c3890d1abe 0x16d40b741a39a8e 0x6be0ae80cd0122 0x1eec37d8b330fb9)) (q (w 0x229c2da831f0112 0x6d6187801b0b0e 0x6d4482834b0b29 0xa1c22581af0dba) (w 0x45c0d1811104be 0x202c08480c3030a 0x18042e38687113a 0x71c6a3828f0bfa))) (q (q (w 0x2cc130827703a6 0x30bc3c380011aee 0x161c05e87e1180e 0x35a445340b38036) (w 0x2ebc67a8b770992 0x125c5838d97050a 0x67405e87e1185e 0x6c2c38c070166)) (q (w 0x1bf4072893e8187 0x23ec061863d028e 0x9d4084828f0c06 0x1f8461787870f3a) (w 0x301c0ce899f017a 0x161c0598c910fba 0x40c4ee40c38036 0x2cc0ce80c30d82)))))))) (q (q (q (q (w 0x30e00d8587180e 0x31c4b788f70309 0x301c13b80c30f0e 0x229a063c01b0b0e) (w 0x50c4658863186a 0x15cc06f86dd098e 0x202c1ec83db10e2 0x14f42fe8601113a)) (q (w 0x357c13a8889051e 0x30c48680c71a8e 0x2f43f08c2f092e 0x30e059801b0b0e) (w 0x36c46a38b2d175d 0x82457682771902 0x1b743dd802107f6 0x11bc2398467121a))) (q (q (w 0x2cc0ce80c30f66 0x1e7424b80bd0fc2 0x161c6038c2f0f0e 0x5dc6bc40218036) (w 0x123c3c3879f055e 0x2eba059c45d08ce 0x353405982c31712 0xf6c1ef87e107e6)) (q (w 0x34140738543069a 0x301c3ce8497121a 0xa3c2fe889d023e 0x161c010875304d2) (w 0x1eea05ecc2f0036 0xc7c19089e3080a 0x4cc5ef86750896 0x1b741af8c83032e)))) (q (q (q (w 0x1634585823507a6 0x1c543e283f31332 0x17f44428c070f0a 0x843a98269051e) (w 0x30bc00d85870da6 0x165428b88db175e 0x59a061c0bd08de 0x28cc11a8b7907a6)) (q (w 0x117450384151616 0x229c061863b0f76 0x165464885170fba 0x47c3c3879d11b6) (w 0x9a4147860510da 0x6c2c380210ea6 0x30e05e846f185e 0x13243dd88d70fb9))) (q (q (w 0x15bc489819907e6 0x166c29f85db1112 0x4d449b801d01ca 0x38c0ac8133026e) (w 0xf4c36e835f1906 0x1f840848b0b046a 0x7ac05e846f0186 0x1e1c3c287150f3a)) (w 0x22142e38c070376 0xa3c300880b0bfa 0x1b4c010875304d2 0x2f6617801b0b0e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(3,15302197383),(6,15302197387),(8,16107503728),(10,107212048482320),(12,436939176444021644564850537494545839562766),(13,1982578),(15,827042477460455760500823244872),(16,1982647),(17,846849518089030855946956030024),(19,1585333595798208599),(29,14362787926),(32,8892402627796626956433),(37,40047374898444427758836872034806734993),(39,136901480046743),(42,1085495067505197231),(43,299615645498681671896887861266),(45,18777495571495608626027535074635038751),(46,6419975897741305438273),(47,123160269013145),(52,133605092581515),(55,1099011914909606109),(57,41377130266577808174196471453528088590),(64,1117024664084529291),(76,136901547188390),(84,71939277553791499863572624),(86,927837191354318991),(87,963870386419859607),(89,616567287988934788254165450830),(92,86448526675474818955157523),(94,16241778713),(95,103375628089503363965288518),(102,8191286701271417012359),(105,133606703292563),(112,130872972157190267312922638),(114,8412715214940627550362),(132,995362045216432153),(138,133605562441806),(139,1288162549300584473),(141,15302287528),(146,255041945181199821217651351566),(149,1071978771065102414),(150,34155733486838174628380719),(156,4206235996806088712202),(157,1080951332146298992),(160,999912927401263243),(169,2066283061724846432270),(182,1288116359141736470),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(193,2271889873848535090615370587144226),(194,873791246241448070),(196,1597608),(202,2089335797133173826439968242941962),(204,10847144907794660253702),(205,34154552733074675485499430),(212,75264487735108820964753547),(216,71939609680754869359984774),(217,1035927981531660455),(219,1035927981128999046),(220,15302197402),(222,932325396946477086),(224,596756922740528242234702028969),(225,111225344855148633803726895),(228,67102836166825372690341910),(231,64987400553562886739443847),(239,2170465435547780508135207559380998),(241,11678343306),(242,3033037474736217297269997036726999103628779534),(243,6567549840433564999711),(244,8929224051753341321418),(247,11142342363015744405542),(262,122105197422654854925770786),(266,117277610963816738915106833),(268,589328375662908828270603133070),(275,8892371089404894494864),(277,4317051569788533760018),(280,1076487319434150035),(285,3579082725447916797974),(286,164715609380834053907656073093647085805590),(287,15532680958410100195348),(289,19647147745286497916674062),(295,1089971177060032647),(298,15975591980007527145494),(317,133055269953741),(321,5030636817530821736188317428940994),(339,1949911),(340,14794739153262386675778),(343,136905372663886),(355,9187573055373103038643),(356,12027736546106405347334),(357,40047821158503475066137502700289786031),(368,963883583378350214),(369,113643491678320666228826199),(370,8781686130709462900941),(371,1035945575865442438),(373,8194341087530205849603377748688910),(378,67704015258940093214482454),(383,569517102945257196904988704902),(394,11437274089914821189654),(399,113263389532298),(408,8412715211641354518682),(410,133602944958614),(412,4169450602749730758703),(424,936862535504150670),(425,355820107844632593),(426,131953677688944),(431,11437274089914821238809),(442,8892357580805304344770),(443,8412670175645416308881),(445,7890565457472276409610088747319311),(447,36574286196931570010882095),(452,14765670559),(455,1085489569879695499),(457,596756016009306076862639341762),(458,1080981022584717456),(459,9003096597541013831886),(460,1040450275608510671),(462,1071963375754666139),(463,9187505493132019622091),(464,1522279351851835410),(473,1089988771796639890),(474,8781677101517358022798),(475,103375628089502813068115986),(479,113652751966364216383176756),(486,3247018808627731824662),(487,1094498969164882074),(497,2914918868504595914774),(507,122408203798455938494070850),(511,74962256302727561331007638),(516,130856917516441),(519,9187505488733838868674),(520,8412692696941886718105),(536,111230030769542853118722102),(538,7626485626920758319577906935300162),(545,1089971176791556242),(555,30226576963107594317611036),(566,1012721392766761445256419581966),(574,12618036865563303231567),(578,7637740263871517638790),(579,9150670558927856992376),(580,4503239689099772025005508131217439),(582,12617969311017995788313),(585,120960373612683),(586,1022413884181561479),(587,1982691),(588,1884387),(594,1080987069696835665),(606,5030631862748276263157399928823974),(607,157239759593498),(613,40380188997244829275924057283238420649),(614,133605092925618),(616,12359678843745009254408),(617,927853687048913050),(618,13282160193960348811304),(619,86744597003439445391958033),(620,100616723685523),(630,1117024664621465800),(631,10552357352159087607822),(633,22482001968),(634,14161395859),(643,500915750973232424705161973518060919259202),(645,16108069068),(654,86744892178375571109584952),(655,134705074290842),(663,15906513073),(672,131951798304880),(681,133605831196885),(686,1675403390463148084),(688,1121529913046376658),(691,136355885498580),(698,16443392159),(699,1117005969499996217),(715,14351864145614343323654),(716,71939277558301695017074823),(718,292764764185247766),(719,123314123386405015691821122),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,529900602323420399103912361998),(724,508966136890007600),(725,3514655),(726,3547439),(727,20871389240),(728,614091408205525448630606684354),(729,111225640025577860217970735),(731,3481873),(732,999912377108553866),(733,3350805),(734,3449113),(735,3514649),(736,3547417),(737,188022327369750),(738,3416349),(739,3383583),(742,1121530462063755417),(743,3547423),(744,931005871429744064899861381174),(745,14794739135668052885538),(746,14499591248083033849922),(747,3187015),(748,26297051454946596455047199),(751,3350823),(752,292760367212609574),(754,3481903),(756,72540862307588775084417062),(757,133605495554226),(758,34456821063449881121734662),(759,16174997711),(760,8523395679382683197575),(761,1116976274834137143),(762,3449143),(764,3547447),(765,80273610948675),(771,4169432579004432842800),(772,14942313105852063088706),(773,106691651544554202632413198),(774,711649014735487006),(775,846824435866795027613241040921),(777,1080944184179867760),(778,15052993570294320398402),(779,1116972981198831736),(782,134156593627341),(783,2398328957002448101393),(784,34156139261164601313984526),(786,2951834876848101343246),(787,3514703),(789,3187027),(793,8855446079355061403737),(795,3514711),(797,1585329197751664719),(798,80273610948714),(802,4169432588351825379376),(803,16040878255),(805,15973753047),(806,3383655),(808,3481959),(813,8781690607368437833870),(814,11142297321521979711530),(815,4169401060405050687558),(816,136355885244595),(818,3210026233591257882650),(819,1044962122311327951),(820,133604018937991),(821,134156727894199),(825,16711983320),(826,1089971177127100555),(828,1896081971361808440),(829,5030634340744122614713039218868418),(832,97868213076106),(833,1949921),(834,827009236169709322316370542671),(835,3383631),(838,133605831123122),(839,136905372188702),(843,8966144562597096276107),(845,1020135438933372122259253633049),(853,684627416971264024),(860,118211661447347),(868,1950157048700657686),(872,1585320400987488281),(877,2914918868503522131982),(878,16241639454),(894,122060556312715),(896,819735405792378934),(898,80273610948672),(899,15237447501882203758617),(900,589329584920792354225089265858),(901,4464503914743111868442),(902,833263799343849611),(903,14362673238),(904,1008886590141939808),(905,16175128798),(907,29058670648),(909,15503966415),(911,75264561522086766211317954),(913,1094506665947603148),(917,8781677106465160364174),(919,8191345278856858288332),(921,1950120765420929071),(923,132506252411087),(924,968374535870070918),(925,4169450602750334599185),(927,116009685147786),(932,292760366138736654),(973,133602944868487),(974,1982693),(983,12987503241064501395535),(985,16242171982),(997,65289410679054060817121415),(999,616567287988871729611703394457),(1002,7932924206644854997131),(1004,12618009843414642122777),(1012,133605160050886),(1013,39881383564149585715570954143646531598),(1014,73148203431963372105089228),(1015,95665095319569),(1016,131951059410991),(1017,12322934001327489499206),(1018,1026942225639678146),(1019,8781650092016033931406),(1020,9150233644884560453681),(1021,1860035030454681622),(1022,65289927187888124550250631),(1023,4169401060405050613807),(1024,9150621011627119288416),(1025,1117015859333111863),(1026,3547457),(1028,2398328957551734112270),(1029,3449209),(1030,36574175471422335386845231),(1031,8929224051751193526431),(1032,1292599621294161976),(1033,23689961520),(1034,3383599),(1035,3088671),(1036,4464634536726975152184),(1037,36574175471427284128694297),(1038,4464634536726706651192),(1040,8191322730068435910791),(1041,34155733486838173420216342),(1042,34155733468823774910734358),(1043,4464580488031405129753),(1044,15532703509397612847192),(1045,157786428866640),(1046,36573843430029008950460454),(1047,68916704772862491877720218),(1048,133050705985670),(1049,4464634531777360625712),(1050,3579064711049407315990),(1051,614090803816416130059610947782),(1052,1094496770007425226),(1053,1026940026280878283),(1054,589328375662890811123247399054),(1055,9187505488733100589209),(1056,133603012305062),(1057,1892559),(1058,1441214007528063023),(1060,1585329197751664657),(1062,999920077112467595),(1064,1094481374092542086),(1066,11437526296992653131814),(1068,1771099123350428139534),(1069,2398324453952106733582),(1070,14831845440),(1072,1771099121151404851214),(1074,1121523864993988761),(1075,136905506832562),(1076,292760366138703886),(1077,4464404830053416173606),(1078,3514721),(1079,123314123386407213708361757),(1081,3481935),(1082,24181431311148993462222862),(1083,3579082724898160984081),(1085,1026944424931295426),(1086,13893214362),(1088,8412728724089973891266),(1089,14899970243),(1090,3383607),(1091,36574286156372784414244886),(1092,544999332492353592),(1093,29058670640),(1094,11843201539279130247199),(1095,15090098717725802184710),(1096,2810167),(1097,23878351220449002249248790),(1098,1876188),(1099,3449175),(1100,2810143),(1101,3247018808625449877526),(1102,3383639),(1103,3088727),(1104,2547999),(1106,1292563332980850710),(1107,16242032718),(1109,125359158264002),(1110,9150593984536427307062),(1111,3579064714900986707990),(1112,1117015865104793657),(1113,14315123807345938333762),(1114,136905506881720),(1115,133606032162984),(1116,16309330098),(1117,122056462221454),(1118,999917878961954963),(1119,716152614697943104),(1120,1071953480082661515),(1121,999895335215218827),(1122,122060220686486),(1123,1445699466153213966),(1124,1116980129165262968),(1125,932341340804694166),(1126,14899863727),(1127,136905506963634),(1128,292760367212576782),(1129,15503990991),(1130,1508772402132869200),(1131,596756016009306079611686912194),(1133,15503966383),(1134,136905507012824),(1136,1085494517078286505),(1137,2941271),(1138,15101190319),(1139,4827763193918320733557128191672454),(1140,9187568552321351884878),(1141,3247018808625449869326),(1142,36574175471417937340334128),(1143,9187573048775697686722),(1144,968389382498336903),(1145,2398328957551734079502),(1146,8965887822230742818955),(1148,6567549832735775514638),(1149,3481969),(1150,1116992773347090489),(1151,8523395675534191083655),(1152,1441187618644942865),(1153,1035929631336022183),(1156,8781650092012006416455),(1157,27649384504),(1158,16242098262),(1159,130871901818182681642713110),(1160,1693481561117065272),(1162,8965941872572694085766),(1163,136346555850807),(1164,292760367212609550),(1165,71939498950755776856178823),(1166,10589548074587539562552),(1167,8966117537701803843731),(1168,13872496542762075086873),(1169,13208332681418425950255),(1170,11843354666614263267366),(1172,11806461178466844139537),(1173,7464540800160039567491540285898769),(1174,7933050317880452792454),(1175,711635265403674654),(1176,136352528539703),(1177,8412715212191110332610),(1178,34154552728568326877552662),(1179,292764765796057110),(1180,122060556353683),(1181,3210102802481504575502),(1182,1071952929991499918),(1185,8892330556458223648903),(1187,8781438401940410212494),(1188,1085497268072218825),(1189,11946770591),(1190,14899765402),(1192,1085491220020134095),(1193,999920077649854603),(1195,13577312604387119996945),(1197,133605092835482),(1198,3449191),(1199,69823878775441777262977166),(1200,8412728729038313152706),(1201,999917328870465671),(1203,133602072543379),(1204,122059885224090),(1206,8412728726839155589314),(1208,9187505493132019597506),(1210,15369437304),(1211,927820692370874383),(1212,9187577558973267247304),(1215,1071978771065200835),(1216,11678343311),(1217,8892357587952331268290),(1218,34154552728566677006180377),(1219,133602945056918),(1220,136905573081145),(1221,133602945089690),(1223,3579060207452397428761),(1226,436899747295928368),(1227,1094496769738989718),(1228,136905573990569),(1229,999917328870744214),(1230,2398328961401300058134),(1232,6715263390866586460175),(1233,6715398548333900587023),(1234,3247018815222519644182),(1235,122060287959235),(1236,133605562597523),(1238,133605831098551),(1239,67708073929989314959261830),(1240,999920077649854668),(1241,2066283061724846407694),(1242,21476286529),(1243,8412728726838417309849),(1244,14094516383),(1245,3579064710499651502097),(1246,1040449725517127830),(1247,932341341543014542),(1248,8781650092566124912779),(1249,3579064711052628934726),(1250,1544765462205054998),(1251,1094496769336033455),(1253,1292563883072307222),(1254,2066283061724846440470),(1255,3247018815222519611406),(1256,91282754745888277596069930),(1257,3247018808627060531226),(1259,1040455772025512102),(1261,544988887400325145),(1263,596759038729620380977033912376),(1264,13893214387),(1266,235860076011608),(1267,549711871572876938342442459150),(1268,1288077325875011598),(1269,9187573055923261432008),(1270,68009973379528992255787142),(1271,4169401058206027432006),(1272,7158120411606662856838),(1273,6715326495144419672203),(1274,999917878962176135),(1275,8781650092566125297799),(1277,8966135533403448066102),(1278,1950088878576943126),(1279,569519521424225367597751271618),(1280,1585329197751697487),(1281,193528609906780),(1282,1663117),(1284,1085494517749383337),(1285,1585329197751697425),(1286,4169450606599229603919),(1287,1288077325875011610),(1288,1067476821644869837),(1289,34155364430346315150647310),(1290,1071982067384959115),(1291,13208413754460270772294),(1292,1288059732078313497),(1293,4464548965584940310583),(1294,130307027779789),(1295,5050924178894409160182882266366146),(1296,123709958062288),(1297,136905507045596),(1301,601710798111935630828454953099),(1302,7158138426005172338822),(1303,122059885199519),(1304,4464634540575601393744),(1305,1121528264047395029),(1306,12215189558),(1307,3579082725451138416654),(1308,3579082724901046706193),(1309,594266230811594686652995780634),(1310,122059885199499),(1311,193528878342224),(1313,11437373169657520209951),(1314,16309387477),(1315,9003074082841747325122),(1316,25300574264),(1318,100949475365906288218857546),(1320,222109201236019),(1321,12618009843415447429145),(1323,1288072926217846801),(1324,75264487735107721721610434),(1325,4868332964280395761704454691864623),(1326,206716307021912),(1327,14228545685),(1329,13577312603837364265008),(1331,9187541523577433555138),(1332,1103448435065364536),(1334,19260776504),(1336,569517707961641409315949715604),(1337,68917073730260314602324112),(1338,123616834470152191827386402),(1340,4868347803239040392869649710776367),(1341,819750800968704143),(1342,23018872888),(1343,122060556288159),(1344,133605831155925),(1345,8781690607368437637255),(1346,710650429112027053534472577049),(1347,134156526518476),(1348,134156727894231),(1349,122060555247643),(1350,122060556353715),(1352,4624939101508692177580952006156302),(1353,999917328870269063),(1355,589318098096134457166039990410),(1357,1445717609303179343),(1358,2744641),(1359,4868347821979604296236895492833310),(1360,1085498367919333552),(1362,7637771781922016583734),(1363,133605831139541),(1364,1585333595798167632),(1365,10551893424772149927961),(1366,436899747295928376),(1367,23689961528),(1369,1040449725315375251),(1370,8781695141206178521257),(1371,100953497283066848915087374),(1372,123709823729691),(1374,75264598415563367214678169),(1375,1071983720075436198),(1376,1121523865060974745),(1377,1121523315305160857),(1378,1949903),(1379,69520872399639042279432326),(1380,7711175920355039723542),(1381,4169432588351825109009),(1382,3579064711052628934670),(1383,1040428282691272873),(1385,8412715212190976065690),(1386,14965915678),(1387,4827785482278861670450123736801302),(1388,999886538719518862),(1390,292764215704494102),(1393,873796744135131270),(1394,71939498914724234011033742),(1395,8781650099163262214283),(1396,133605831139506),(1397,100949106403997718168330257),(1401,1040450824827379878),(1402,968361341193633816),(1403,1040455773166624934),(1404,601708682971492773926331384012),(1405,69823804979453883109982342),(1409,70125667467947568205463687),(1410,1071983720074961031),(1413,122060556394643),(1414,13577312604388730609711),(1415,963870386017198219),(1416,13873054991866326212696),(1417,134156727926962),(1418,133606099624114),(1419,564565343083308630726524788878),(1420,8486511180284925698087),(1421,73450656256797614804582554),(1422,1035945575864393792),(1423,1049465171377447046),(1424,1035947225669755014),(1426,927828394320977935),(1427,12322888959833724805134),(1429,4169401058206027431950),(1431,12617969311018801094687),(1432,3209985700644520189966),(1433,12322934001327489499150),(1434,927828388952268815),(1435,8412728726839155613899),(1436,1071982067452338344),(1438,11275583518),(1439,1376320),(1440,96218744422464),(1441,824256600088977543),(1442,788217355763310656),(1443,1085464278964977830),(1445,113647623771502378138214455),(1446,1035945567341568064),(1449,963149692244623915106269544454),(1450,833262149740863630),(1451,1080977169931051089),(1452,9003105614084372316335),(1455,3579082724901046837265),(1456,999914579822854282),(1457,8191142586083341156487),(1458,8191322738864864575623),(1459,71637267540893617756922050),(1461,16175194339),(1462,7600878270131204579382),(1463,564567761230154298763699691659),(1464,549710667370013839713662861458),(1466,8781442908838773792903),(1467,788223404620783751),(1468,8412728724089973784721),(1469,1004399485672153223),(1472,4169432579004432842769),(1473,8302025740549866750146),(1475,8892357580805304238225),(1476,1121523315976298665),(1477,130857454854339),(1478,1085495067505451184),(1479,9150404799260976144438),(1480,1117024664621293736),(1481,26296534905579585715617823),(1482,1117015863091470423),(1483,1117015867252736089),(1484,5829855740962542395422),(1486,963870386419859479),(1487,576949579732942313738684973250),(1491,1071984816164249742),(1492,549710061689456787900412936344),(1493,238046347968526),(1495,16242229350),(1496,124806382346407),(1498,8855364996965891448886),(1500,7600878300365559554063),(1501,1008925627905581208),(1504,1949855),(1505,8265069165717538734161),(1506,8191291231260732743815),(1508,86446092128651537480409114),(1509,16644374648),(1510,123709823729818),(1511,15905955978),(1512,73451099005688527074222274),(1513,1859752),(1514,15302197415),(1515,1288072926217814033),(1516,9150548930945954291766),(1517,8966144564246968131778),(1518,133605160050823),(1519,123615100178952994481725446),(1521,1085463728873414798),(1523,133603012305031),(1525,8818584120807644610764),(1527,12618036865013211848726),(1531,122056126210131),(1535,8486430102296889712670),(1536,122608969900166),(1537,2398328957552807952398),(1538,134156727468179),(1539,1376362),(1541,15302221992),(1543,8486430115490425069607),(1545,8302012232500166361208),(1546,136905507012792),(1547,136904500330664),(1548,16175194158),(1550,963870386016215063),(1551,15033761888),(1553,9150620988537844391975),(1554,1085495069049110694),(1555,1094500068206264470),(1556,133606300901577),(1557,133605092892873),(1558,12322780866295170981919),(1559,1982528),(1560,11437373169657520111647),(1561,10588822941716789379103),(1564,175929444278319),(1565,226506979156015),(1568,7932973744041330139274),(1570,1288072927291629590),(1571,2398328957001978265617),(1572,122601989398551),(1573,134156727763127),(1574,549710667370013839715072196760),(1575,131406874632330),(1576,8781442908838773768327),(1582,123617129618052973334986786),(1586,133605562744979),(1587,8523395675534191108231),(1589,824254399455060106),(1591,4888650042855715440461663555829895),(1596,1071953480082833423),(1599,2776772210596063200625432508182925551250776223),(1601,292764214429433881),(1602,564568668182832007651624870082),(1604,9187577559522083152025),(1605,75264524606063575003504785),(1606,136904835883177),(1607,123709823795354),(1608,16175055023),(1614,87421510402190),(1615,1085497268072161446),(1616,1801504180029521972),(1617,122406174417886809864421391),(1618,1094496770007408846),(1619,1089998668676251814),(1620,1771099123350428106766),(1621,1085497268072161425),(1622,8892402627796157202577),(1623,1085494517279621265),(1624,12322906970383876186126),(1626,564568668182832003253041381529),(1627,16616688747293212372292601788047179791),(1630,11142189240628413808657),(1631,175929981149239),(1632,1116992767508553756),(1633,1022417731935420554),(1636,103372123518893676424781846),(1637,55012581810496695578968118),(1638,11946811531),(1639,9150512902143969075257),(1641,6493907013966452818001),(1643,1121530463137374361),(1644,1771099121151404851217),(1645,3209985700644520189978),(1646,932341341543014539),(1649,1950106471098474522),(1650,62871559003796005113151628),(1651,108202661326189092844003375),(1653,960671696029278924051612762146),(1654,1121515067961442473),(1655,122607760752670),(1656,1071952929924194439),(1657,436896997912944662),(1659,977398780709625999),(1660,292759816382890001),(1661,106394622792065170369339409),(1662,9150404794861318774800),(1663,1121523314097250473),(1666,391848905400533017),(1667,75264635291046463315312792),(1669,711652309847171095),(1670,10551929466763308425241),(1672,1012654901145611788609271324687),(1673,1288055334031769617),(1674,75263602025642968384438417),(1675,136905574080728),(1676,136905506881714),(1677,4169401060405654593583),(1678,1085492866535792785),(1679,35365286378642323902906374),(1680,15369650290),(1682,3247018815224130297870),(1683,13023946287331674546193),(1684,11807033199946923253807),(1685,34155364493402208028975135),(1686,1121529913180700840),(1687,616567590146598210915469172888),(1689,16040878287),(1690,31133086873890275574669337),(1691,5030631864864080928423537819074694),(1692,1080995317645164591),(1693,9150593986187239162008),(1696,1040450275608486038),(1697,614085967522769794793001386134),(1698,8486430081957669707854),(1703,8302034751047991951563),(1704,12322861933837510909966),(1705,100949106403997718168084494),(1707,279805884750227058823260405774),(1708,15680196381248863199246),(1710,188030850195478),(1711,963853891262038105),(1712,1876193),(1713,873798945037435014),(1714,8486466127797655748697),(1715,122060556288179),(1717,9150666047630171045977),(1718,1121529912375034008),(1720,801736952214929472),(1722,8191327264458147504329),(1725,136351656902713),(1726,999917878961627271),(1728,1044962122311188526),(1729,68916963040788673559994503),(1730,8892402596457726746766),(1731,2066283055127776673814),(1732,8855364983771751915550),(1733,71939351412814943110873241),(1734,11807033199947460124720),(1736,3800322043399738089486),(1737,8486322008206566809616),(1738,8965991413818399473798),(1740,873794546454118534),(1742,8855473083357954695207),(1745,34155069282441684479819793),(1746,67103131409340233508110474),(1747,31132754692872166214721561),(1748,9187573055373639557289),(1749,136905506980008),(1750,8539466439748039542110470267093014),(1756,1292580927314640918),(1757,569517102317950776764696772622),(1758,4178567610929197779327296697917471),(1759,1914073827399778318),(1762,6161428719241707831310),(1763,4169319980765129392145),(1764,71939277558301698171216011),(1766,12322785372643577421855),(1768,10588940058398791647246),(1771,157788039290905),(1773,819738700904136727),(1776,586850682121749540961545084950),(1777,122060287795286),(1778,8892398118700247040206),(1780,1089982722468954251)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577763 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe045bc83870e5d 0x1eec247880f02ce 0x1e740848d5f0816 0x408b811f0f0e) (w 0xa3c2fe85c7017a 0x30bc010875304d2 0x30e1f9801b0b0e 0xe441c6838714b1)) (q (w 0x1174247880f02ce 0x2ebc421879e818f 0xd7c0718193188a 0x26642c6880f0dba) (w 0x301c1f980c30fc2 0x2f40008117110a 0x9a414785fd0b8e 0x161c61780210ea6))) (q (q (w 0x52c09040c38036 0x203c36e8c8301c6 0x45c30085bd08a2 0x17f42e380bd0002) (w 0x843a98269051e 0x6c2c386d3185e 0x343445341038186 0x1c7c36e8317121a)) (q (w 0x31c4078971082a 0x40c23f87bb08ba 0x21b408f87870f3a 0x2f400081170c0a) (w 0x9a414785fd0b8e 0x161c61780210ea6 0x1b72063c0c30036 0x14fc49b80e3101e)))) (q (q (q (w 0x31c3f081091112 0x2f400081170186 0x9a414785fd0b8e 0x161c0108753185e) (w 0x37a44f840bd8036 0x93c1c48a7f09ea 0xaf402d40c38286 0x309465388a70fba)) (q (w 0x64c2638baf15ee 0x21542b9803b0316 0x24dc442880b01e2 0xa3c29f85fd0c02) (w 0x1e1438a84971112 0x161c010875304d6 0x1eea02dcc2f0036 0x30bc228845d155a))) (q (q (w 0x30a063c01b0b0e 0x402d86dd08e6 0x1d4c13580c70f0e 0x30bc00d85870042) (w 0x229c6a887ba80b7 0x232c03c86a102c2 0x1a1c06f815d02be 0xa3c29f85fd126e)) (q (w 0x16c05e86c11112 0x11cc53f830f0286 0x843a9826b018e 0x40e617801b0b0e) (w 0x14441c9839d01c9 0x123c508852f0a16 0x42623784170b22 0x168c06d80710299))))) (q (q (q (q (w 0x21bc2dd85a517be 0x1eec241847f05e2 0x3c42b9803b0212 0x202c43680ed01d2) (w 0x181436e89370b8a 0x156c2ac85ff0c02 0xa3c08185570a7e 0x9ac063805b1112)) (q (w 0x1c543e2879d0fc2 0x1b4c61787870f0a 0x843a98c070376 0x6c2c380bd0d82) (w 0x18f406e87fc80b7 0x75c2c681a91616 0x17346488a3309d6 0x11bc20e886511b6))) (q (q (w 0x1c6603827d0f0e 0xf6436e839b145d 0x270c44e80f1061e 0x18ec1b1863f115e) (w 0x1f7428b88a70586 0x2e246488595175e 0x843a98c07092e 0x1b0402d8071121a)) (q (w 0x1e7400d8587017a 0x1f7464586a0818f 0xb0c457836306ca 0x2e2436e8baf01e2) (w 0x243406387b308e6 0x1e1c3ce849700e2 0x1b040108753180e 0x6c2c3805b017a)))) (q (q (q (w 0x2241048868818f 0xca436e853901e2 0x16342c581e90186 0x160c2bf883f0846) (w 0x843a98c2f0f3a 0x24343c388e90002 0x301c13e84e710ca 0x6c2c380bd0d82)) (q (w 0x31c02f805b01b7 0x6c2c380bd0d82 0x34441bd40e988f6 0xdb443788b308da) (w 0x21b406184830dba 0x114422984550b8e 0x30e44ca85fd0c0a 0x17c07487dd0422))) (q (q (w 0x1f1423d80c70002 0x30bc3c387850e2a 0x1b0401087530da6 0x31e00d8587017a) (w 0x3a6107807b1b21 0xcf4161807d0b4d 0x1c448680b301e2 0xd6c36e80e90002)) (q (w 0x123c3508baf02c2 0x117421481651586 0x16c06387bb08ce 0x1d4c6038c2f0f3a) (w 0x161c05e86c10042 0xb0c4f3405b8036 0xacc14183948167 0xec08480710ace)))))) (q (q (q (q (q (w 0x1e1c3ce833d0166 0x2f436080210ea6 0xfcc247801b0b0e 0x2ce233845d00b6) (w 0x8743f0826b11d9 0xde43ee850b14ce 0x2cc3cf873706e6 0x119c22e848f06b6)) (q (w 0x1d4c61787870f3a 0x1a8402d83f30042 0x1202059c01b0b0e 0x11b4437861506d6) (w 0x17f430285c710da 0x9ac2038403051e 0x23a41b28072818f 0x3c4434821d0fba))) (q (q (w 0x31c3f08071121a 0x1e7435080b30f76 0x1e1c3c287150f8a 0x1d4c3698c07185e) (w 0x161c05e86c10042 0x152059c05b0036 0xda42cf405589ce 0xd6c02a87dd14ea)) (q (w 0x1563c287150f8a 0x21bc1578a750fb9 0x98c02a848100e6 0x171c2fe863f051e) (w 0xfe407889e910d2 0x1f143ce8071121a 0x301c61787850e2a 0x1b0401087530da6)))) (q (q (q (w 0x1eec02d83f3017a 0x12a02ac01b0b0e 0xd6c3cf87dd059a 0xc841ae83690576) (w 0x21bc30a80e50902 0x21b40ab846d0266 0x17f4302846f0b8e 0x101c201828f0076)) (q (w 0x1543f0826b07f6 0x1c543e2879d0f76 0x1b4c61787870f0a 0x16c1f980210ea6) (w 0x6c2c38c07043e 0x161c05e86c102ca 0x119c46d404b8036 0x15602580b3175e))) (q (q (w 0x1eec0638ac30fc1 0x1a840598baf00aa 0x1e1438a87c50096 0x1d4c3698c07185e) (w 0x161c05e86c10042 0x12e02d83f30036 0x161c3cf87b31199 0x223c2cf40558036)) (q (w 0x122415b83210766 0x22ac52c859306c6 0x139c2758ba70fba 0x1c448682c31582) (w 0x1e1438a87c50f3a 0x843a98c070f0e 0x16c1f980bd0d82 0x1e402a8083010e))))) (q (q (q (q (w 0x1c600d85870096 0x14440f08c4107fd 0x1ce0e58ba703fe 0x2ce1b185071401) (w 0x1f742888cad0505 0x23ec43680730166 0xec301860508de 0xfec2038403051e)) (q (w 0x2ebc03887e104d6 0x1e1c3c287c50f3a 0x1b040108753185e 0x87c19e805b017a) (w 0x1e402a807d0d42 0x6c2c38c070096 0x1c428a865a80e3 0x15403e86a1043e))) (q (q (w 0x1e400d8587180e 0x23943cf40558096 0x1eec0b286a100fa 0x2f4360804b00aa) (w 0x612025c01b0b0e 0x1560ae8ad901f2 0x1f74593821d09a1 0x1e745618c7f175e)) (q (w 0x1b046038c2f0f0e 0xfcc00d8587017a 0xe448688a700b6 0xfec3f0827d0262) (w 0x24341b281fd03f2 0xeb41d487bb0516 0x16e40b080c901aa 0x18f44538b610d42)))) (q (q (q (w 0x1e405080a7012e 0x11cc0a1867500aa 0x301c3c3804b0dba 0x161c05e86c10042) (w 0xe602d83f30036 0x7940a4855b047d 0x16dc3f081570162 0x18043018ac30b8e)) (q (w 0x90c1228baf0bfa 0x3a414888d11232 0x1b741078cf900f6 0x594061835b0d42) (w 0x1f14233845d091e 0x1d4c0dd86d30f0e 0xfcc01c80010042 0x301c05e86c100b6))) (q (q (w 0x12e00d8587185e 0x2eba02ac07b018d 0x1f7460189490326 0x1204505807906b6) (w 0x1144455858f02ba 0x1b740a1880f01fa 0x1c543e2820f00aa 0x436987870f0a)) (q (w 0xfec01d803900be 0x1814436804b0f76 0x843a9826b051e 0x161c05e86c100b6) (w 0x156617879d0036 0x73c03b8cd30901 0x22cc3cf832108aa 0x18f403c808901be))))))) (q (q (q (q (q (q (w 0x51c0ab815506f6 0x1c543e28133028a 0x843a986d30f0a 0x301c02380390002) (w 0x6c2c380bd0d82 0xd742368614808f 0x20bc45380891b9a 0x1e1438a87c5057a)) (q (w 0x843a986d30f0e 0x6c2c380390002 0x2dbc49640718f3a 0x37c0808c450f3e) (w 0x39403883e907de 0x1a840af86dd008e 0x171c343886d00aa 0xa3c01d85fd0c0a))) (q (q (w 0x9ac1fd84070806 0x401087530f0e 0xe4025805f0f76 0x2f4360805b07e6) (w 0x6c2c38c2f180e 0x40468a40478f3a 0x2c2c31e816b01ba 0x13ac2c681a90186)) (q (w 0x21942e680db1466 0x12c02f80210f0e 0x2b0c13e879d0072 0x1b0460380470fc2) (w 0xfcc00d8587017a 0x33b4569405580b6 0x1c606e81450192 0x117c2b28c8914b1)))) (q (q (q (w 0x203a039c2b3056e 0x4c40b5804d1156 0x1de13e805f1a2a 0x1824453808905d5) (w 0x30c190827b0dba 0x1c543e288ab0576 0xfe400087530f0a 0x37c3dd890d07ea)) (q (w 0x154039807100ee 0x11c3f0805f04fa 0xfcc61780390096 0x8405e86c100b6) (w 0x6c2c38787180e 0x2c0c41840978f3a 0x24e40b5831d06ee 0x163406181e90fda))) (q (q (w 0x13ac3e7804d0b0a 0x1c403b80970562 0x1f8413e805500e6 0x1e1c025805f008e) (w 0x16c1f980390042 0x161c60380bd0d82 0x57200dc79d0036 0x860a180a10216)) (q (w 0xe605a803d02d1 0x26ba023c0951285 0x12e5e6844b08e6 0x126402ac54f0b1a) (w 0x5fc0d58c6a80b7 0x6c39f89ad0932 0x1ce0d28bd280e3 0x1cc2a784a71815))))) (q (q (q (q (w 0x16c00d8841034a 0x2c14481e100da 0x2f9c420825b00e2 0x51c4c5405b8036) (w 0x210412d807100b6 0x1c1202dc01b17ce 0x50c0a3860d0b3a 0x183c3b840718266)) (q (w 0x1ac43b08279123a 0x225c2fe828f167e 0x9840aa85c90b8e 0x202c664857080e7) (w 0x17f43008401113a 0x1b8413c828f0df2 0x1cc3548b3d0dd2 0x42c02d801b04c2))) (q (q (w 0x4cc038811101fe 0x98400d898b09b2 0xed2038c0df00b6 0x1ce0fd81cd116e) (w 0x1baa03bc28900e1 0x1f43534097953e 0x2c61b18b2b103a 0x2c43b188890f81)) (q (w 0x123c01c8b97012e 0xac419783290866 0x112c1aa830f063e 0x144408a85570b1a) (w 0x1a3446789d70a2e 0x12541028b7b0a9e 0x42c03b868100e6 0x19a43cd811101fe)))) (q (q (q (w 0x94c130801b0006 0x1652039c07100b6 0x1de0f0891501a6 0x6c14488f50d01) (w 0x119c03b409780e2 0x1cc0388169012e 0x22dc60540778036 0x6c2a28574812f)) (q (w 0xf6c3d787b08163 0x17f4302889d10da 0x1d840e487628167 0x11745cb80b3051e) (w 0x11cc02581150e26 0x12640588c4b0736 0x2454386806d00aa 0x98403b810f020a))) (q (q (w 0x9dc13c828901be 0x6c0388073012e 0x1c0bc405580b6 0x26b42a782a3094e) (w 0xcd40a381451986 0x6c02a8987038e 0xe9c2a8405580b6 0x3724473405b8ac6)) (q (w 0x55c545834680e3 0x18e431a85cf10e6 0x4a4247407387b2 0x16c00d407788ba) (w 0x25e2068c1280b7 0x20e2058c471071d 0x11dc48f40b388de 0x30e2af854c817b)))))) (q (q (q (q (q (w 0x2c2a063c47314fd 0xadc39140c988de 0x36e238814081a7 0x332074c5151505) (w 0x119c03b40cd88f2 0x3b62388ae680ef 0x26c207fc49312a5 0xac46c141038926)) (q (w 0x42600585b8820b 0x27fa072c2b901c9 0x2e2c384410b934e 0x5064d38b9e822f) (w 0x60a0a4c1890e55 0xc038414d8936 0x5de0078a2a80e3 0x37820c1c2210381))) (q (q (w 0x1fc00c4185866e 0x626205823c8033 0x392082c2b50209 0x2c0bb40e588de) (w 0x65e2378af882ef 0x2f720d1c09b1429 0x83c3a441a5882e 0xb7c24c41a980f6)) (q (w 0xeac57483f10357 0x55401d80df08de 0x6be02a801b141e 0xb220dac47111fd) (w 0x12ac0cc84d5104a 0x175c1d080c5049a 0x22cc2ef86590c5a 0xee443786090552)))) (q (q (q (w 0x316176847f08aa 0x290c2b8801d1a3d 0x200ec0531862 0x82410f88690112) (w 0x7362898ae48383 0x24ea0e7c5171589 0x2d8a0eac2c300fa 0x236c3b441d781f2)) (q (w 0x8842b9876d0992 0x19dc1478b410ee2 0xf6c31c889d100a 0x1644297848e83cb) (w 0x7941f98b9708ba 0xf5400d8b59040a 0x79602a8d7b0516 0xc7c0ec82b109d9))) (q (q (w 0x31c5e0851703f6 0x163460588db1922 0x7920f4c1e1094e 0xa040f485510736) (w 0x37c14580550036 0x57401280310012 0x233c6278bc0804b 0xa2c0f0801b004a)) (q (w 0x57402a83d50232 0x9406789c6804b 0x5ea012c01b02ba 0x2844a68b610762) (w 0x78400d8025014e 0x8aa012c4730516 0x92411c83c30176 0x39c13789210242))))) (q (q (q (q (w 0x18e42fc85c10802 0x9205dc89d0cee 0x2ea414540258286 0x15401284730286) (w 0x1c4c67d402587aa 0x7961fd86a71846 0x1ee41a988430f2d 0xf6c0c981e50d3a)) (q (w 0x221444e886d0496 0x7a614785fd0c0a 0x1dc442e83fb0391 0x83c0f285e083db) (w 0x7a44018cfd0392 0x34a4302886d08e6 0x79445683da83cb 0x7b469485fd113a))) (q (q (w 0x49c1cd8451116a 0x37c0b0815f0252 0x1b40ae89b90096 0x1a044c080030016) (w 0xf5402a801b0002 0xa2c0ed8473004a 0xec46d2404b8286 0x7840eb817b01e6)) (q (w 0x50c4a6828b0096 0x96012801b08e6 0xf6a025c86d0c75 0x1324413406d94fa) (w 0xfec40c40f38326 0x79668c801a83b7 0x17c11082cb0995 0x210c2ca8467172e)))) (q (q (q (w 0x2a1c5b584990546 0x1e920f4cbd30fa6 0x148c099833f10fa 0x227447d8a0f07be) (w 0x21a42fe86030b8e 0x5ea0fbc0f10522 0x2b3c0f082050126 0x435386470342)) (q (w 0x7dc1048211043a 0x163c0f4861d0fca 0xe6c15183d50a06 0x2f4c24c83b10eb2) (w 0x1e9403c81cc83d3 0x1f4c411821110d2 0x7346558d6a839b 0x236c0008cf90d4e))) (q (q (w 0x10ec21c88ab0f82 0x1644228845d087a 0x6c2a7849903d2 0x1dc43e982a307aa) (w 0x1d6401286f901e2 0x73602a83f303ca 0x24ec3538079128d 0x12f20f4c2c303aa)) (q (w 0x67c0f487db0306 0xf542ca84410372 0x60e19e87d30736 0xa3c0df821719d5) (w 0x283c09a85970522 0x18e404188050b9e 0x1f6c16183df1276 0x60c28885150fca)))))))) (q (q (q (q (q (q (q (w 0x1f4439087910736 0x185c00b86d901e2 0x1e92041c3b1199a 0x20e2a28083039e) (w 0x4c4222803306a1 0x60e001803d0d02 0x185c17f831d06a1 0x2e4c1308183023a)) (q (w 0x1ec36386a706ee 0x84447c898500f2 0x1654611850f0fca 0x1f4c15183d51086) (w 0x1d643b880830002 0x37401286f900aa 0x7941d383b108e2 0x60e00d81cd07e6))) (q (q (w 0x1f9435384d71a25 0x1f4c1ad837506ee 0x7de0d38bd483d3 0x7e628688f90fc9) (w 0x7e426281f70361 0x24ec15e82c30fb6 0x1dc43e9839b0112 0x1e920d8c0010eb2)) (q (w 0x151404181b10306 0x1be43ac8771039a 0x15400d83f303ca 0xb4430b4183804a) (w 0x2b941ab82bb063a 0x1e9423881e910fa 0x31420d8c7d3188a 0x333430b8bcb136a)))) (q (q (q (w 0x2d620d8c1b10002 0x2041c2a30106 0xa3c1318083196e 0x6c436c81350522) (w 0x20142e789e900f2 0xe9c4d286390266 0x1f440788b2f0762 0x1dc43f087910e42)) (q (w 0x15400d86f90eb2 0x60c1cd82a3004a 0x6c653e8b2e8107 0x6c43aa81e70e8d) (w 0x1d0459a8d24839b 0x10a437541cd839a 0x21b41ed863b1a16 0x21142fe8605113a))) (q (q (w 0x1b7c37086e70dea 0x460a8261039a 0x191c5b584b50a26 0x9f45e941e9919e) (w 0x7dc5ce806c83ef 0x2f4a0fbc3d504c2 0x7dc60a81f989c2 0xe6c01280550dc2)) (q (w 0x20c46784990306 0xcb45e641f78036 0x10bc0998465148e 0x2e7417d89a50576) (w 0x2f4c0e3827d0986 0x7a40fb81f9182a 0x79445c8499078a 0x60c04188cf0abe))))) (q (q (q (q (w 0x15400d82a30736 0x2faa041c02507aa 0x10c0ec41838b26 0x1b1c1048261096a) (w 0xa441478595034e 0x171c2fe8bd31906 0x3194099817f141e 0x9437c844901fe)) (q (w 0x12643b880550eb2 0x1f4c3c988ab0aaa 0x79600d808310ce 0x17c14882090739) (w 0x320c2e386c70bfa 0x164c3c98133141e 0x37440ac41e988ce 0x78c5d88c7883ef))) (q (q (w 0x1a9c0e081f70636 0xca424387e51b8e 0x7a4226828b061e 0x3c43b88bd30b16) (w 0x9437c80550eb2 0x119c3e085930aa2 0x20c43384710f4a 0xaec45581e50036)) (q (w 0x15442b187930fa6 0x6c041855510ce 0x78e269844c8383 0x1be42c681e583d2) (w 0x1dc402a8759004a 0x6c04188670aa2 0x236c02e87c083d3 0x7a44d8845108ba)))) (q (q (q (w 0x126443387710fca 0xac400d80830aaa 0x371202ec33d0382 0x2a8464f80890412) (w 0x26c464885890002 0x7920f4c33d0562 0x1745b581e90bd6 0x1d640788771067a)) (q (w 0x154401286f900aa 0x20c2aa849910ce 0x1760e082b10036 0x7062aa88430931) (w 0x219c02e87a50036 0xda02ec01b0106 0x59403b8043015a 0x69c25b848f0866))) (q (q (w 0x2f4c0bf85950652 0x51c0a282b1088e 0x323c5c1846711b6 0x5b2021c499054a) (w 0x2e546bd891d1112 0x20e2b483d5173a 0x1d043b680f105e9 0x1baa056c8890dc2)) (q (w 0xfec6b5876303ce 0xbaa0b6c56907aa 0x1d543b687190c12 0x29741dc833f1b12) (w 0xf6c23f84830c76 0x192433f8d5d07ba 0x37c12a8cf30c72 0x22c40ec81310412)))))) (q (q (q (q (q (w 0x20c0b680ad04c2 0x4cc5e9816b007e 0x3fc00080dd02fe 0x12e425a823112d2) (w 0x1542c9864716d6 0x10c21684990aae 0xaec1908025067a 0xf542a884a70ac6)) (q (w 0x1554152805d0ad2 0x2ec4261403f8036 0x87434880e905c2 0x201426382910412) (w 0x18ec1b186491462 0x15442ab833d00aa 0x6c2aa849907aa 0x20e02e83fb007e))) (q (q (w 0x2f4c26e82210a65 0x20c3aa80ad8a12 0xaec24c826b0812 0x22c46bd803f054a) (w 0x129c2b185550086 0xf54012833d0aa2 0x1742b480550036 0xaf455a8d708107)) (q (w 0x20d445784c70266 0x2b43b683631462 0x3c4204816d87f6 0x12642ab80830e82) (w 0x35ec01f82a50576 0x158c2aa80431162 0x9419e8551094e 0x15a402a801b07aa)))) (q (q (q (w 0x24bc36f408380ba 0x9402a808303cb 0x173c622408380ba 0x5b42b880010cfe) (w 0x1d043b180f107f6 0x2dc263805682db 0x5fc4798b310986 0x814074807905c2)) (q (w 0x1a745e981a1043e 0xf541fd8d6b1b46 0x2224078833d0ad2 0x17640008ccd015a) (w 0x2b628489de80af 0x20741ad83630eaa 0x5b402b88ad0e96 0x362202bc56907aa))) (q (q (w 0xfec40e835b015a 0x20c02b86e10dd6 0x155c02a82bb007e 0x15540218499054a) (w 0xcf42a884a70ac6 0xf54012805d0ad2 0xfec444403f8036 0x17401286e10dd6)) (q (w 0x20e534855080af 0x130a056c05d0036 0x17240d6880b1222 0x22b45cb8a0f00be) (w 0x1d0205bc56907aa 0x15c4056867f19c6 0x155c02a8057016e 0x15a42a885630086))))) (q (q (q (q (w 0x60c1ea802500ba 0x5140bf82d70266 0xcf44d881e3028e 0x6c2aa84990562) (w 0x138c5e94057807e 0x35ec02f81ad0986 0x5140bf82d700ae 0x26c40c181e3028e)) (q (w 0x154021803f0562 0x15442b1833d004a 0x126402e856907aa 0x6c2f5801b0aaa) (w 0x76c2ec874a807f 0x82465786908087 0x1924402888b1202 0x1d2c3ff80270eaa))) (q (q (w 0x53433783be80af 0x82c108880b0ba6 0x17240ba8239031a 0x27a4598889311e6) (w 0x10c24f805701e2 0x10e04484a905d2 0x15e3a080f103d9 0x117422885690086)) (q (w 0x2b655780268087 0x10c05bc6e10dd6 0x2021c45d08a2 0x10e29d804311b6) (w 0x1ee4074c0f117dd 0x227443680270e96 0x15a0a6c5fd0c0a 0x15a405b814d051e)))) (q (q (q (w 0x15400d804308a2 0x10f41cd805d004a 0xfc21c843b08ba 0x13425c81d88087) (w 0x28d42a7859509c6 0x1d4414882090b1a 0x22743a083d90586 0x192431f80f1100a)) (q (w 0x7941fd80270392 0x10c1308d7b1162 0x15a401280550036 0x10f4228839b00ba) (w 0xfc21c843b08ba 0x10c45c82ba8087 0xfc1d382a308c2 0x6ec0cc40438036))) (q (q (w 0x2f5c0ea84d71b0e 0x1a4c0998007002e 0xca4198876d0e0a 0x235c040816506b6) (w 0x1d8c2ee8467091e 0x10041fd83f70d62 0x1dac078856907e6 0xaec19087650eb6)) (q (w 0x744f440578ece 0x173c2fc8677029b 0xf6c4d28639113a 0x6c29d875b00ae) (w 0xb0c0cc405781e2 0x60461883df0bba 0x17b4442889d0b42 0x24dc2fe81750182))))))) (q (q (q (q (q (q (w 0x283c0298087051e 0x3060788c4513d2 0x59434a416d94da 0x1acc3bd893b00fa) (w 0x10041fd816d052e 0x17429d80570362 0xe9c1d8839b0546 0x15e021801b007e)) (q (w 0x5941948ab91475 0x2e3c233848f11ae 0x1d3c1ea83f3115a 0x5b453e83d882db) (w 0x2abc31d416d8ad2 0x155c1ad881c82eb 0x1874286850913be 0x6063a081750eaa))) (q (q (w 0x1c4c46d81cd0001 0x6043a584670307 0x368c3aa4181867a 0x119c0b287130d22) (w 0x6044568b8f07ae 0x1d443a0856907aa 0x1d0415d816d0586 0x9402a80570e9e)) (q (w 0xe9c1cd82a300ba 0x15e021801b007e 0x6e40ba88e10ea9 0x119c220805f0e96) (w 0xaf416187510306 0x1b453e8c1d07b2 0xe6c19e802507aa 0x1d0402b82b5007e)))) (q (q (q (w 0xf5c463416d80aa 0x8746d1807d0526 0x235c348835b0eaa 0x2e3c2338165091e) (w 0x1d040b683f3115a 0x1742b483d500aa 0x6c01f83a70546 0x5b602b82b50086)) (q (w 0x2f3425e88011ad5 0xc7c099818b0896 0x33345078c310ade 0x42e785f90cee) (w 0xf7c0448639113a 0xcf42b483d51276 0xac4021803f0736 0xfec0b680f100ae))) (q (q (w 0x17646c0418180ba 0xf543b18d6b1002 0x60e26383fb0ad2 0x236c0c588930001) (w 0x368c3eb41998982 0xe340cc8b4d0d3e 0x131c0c18467091e 0xaf41f980f107aa)) (q (w 0x3045a641838586 0x173c622800113ae 0x15bc443867f0316 0x60414b82bd0306) (w 0x14ec54385570a8a 0xe6c02e83d50036 0x15c1588043007e 0x235a0c0c16d01e2))))) (q (q (q (q (w 0x2384000418388ce 0x130c0c58893183e 0xb0c3dc850d09b6 0x3020ccc0f1057a) (w 0x1dec1ef86390b9e 0x6040c187630332 0xe9c1cd82a30a76 0xad4021801b007e)) (q (w 0xfcc0b680f100ae 0x1d6a02bc05d07f6 0x19dc4f4801d0362 0x18e444e85cf0bf2) (w 0x3c402b8b2f134a 0x17400d853b02da 0x274200ec03f0736 0x41b38b251962))) (q (q (w 0x31240b288db0d16 0xcf437a81750dd6 0x1b844858687102a 0x324411389b680af) (w 0x260c0c181650183 0x8945e9416d88ce 0xaec26d8caf0976 0xa8c5c389df0a12)) (q (w 0x2abc24141758a1a 0x1bac0ba868b06ca 0xaf45ff805702da 0x342c485889d07b2) (w 0xe6c151833d00da 0x15e37086ef074e 0x236c27c89d10001 0x205447d86f10a46)))) (q (q (q (w 0x181c2fe86030992 0x1a2c1ad821d0526 0x60c0b2848f0dea 0xfec35486eb08ce) (w 0x1bcc02b83f30802 0x7436f86ef0dc2 0xcf402e802500aa 0x6c01f83a70546)) (q (w 0x874445401d8086 0x60c21887550cda 0xf541f988ad0ad6 0x33f4135874f067a) (w 0x4cc55b40578ad2 0x135c4458a570c52 0xb0c3a888db0002 0xd9c10e807d00e6))) (q (q (w 0x2cac27b873a82db 0x8740b684670e96 0x3ac5a9416d80fa 0x2f5c10a834301de) (w 0x18fc40285cf0d0e 0x1f41b284830c92 0x60c4c180c082eb 0x1d443a7816d0eaa)) (q (w 0x1f423380730586 0x33f402b81750e96 0x1bfc3a185691af6 0xe202bc26b0e9a) (w 0x88c3808535179e 0x2240008ccd0a22 0x1d44161807300f2 0xe6c1518b870e26)))))) (q (q (q (q (q (w 0x1ce3a783a70762 0x404482110c15 0xf64161875111b6 0xd8c31d863f113a) (w 0x5943a580730eaa 0x940f2875300ae 0x6c1cd83a70086 0xfc15185691af6)) (q (w 0x15402e801d04d6 0x6e4678817a80e7 0x110402f828b199a 0x5941d880730b26) (w 0x940f2875300ae 0x6c1cd83a70086 0xa8c2b48d7b0e9e 0x17400e826b007e))) (q (q (w 0x15c0b288ad00aa 0xa8c1ea826b0ea6 0x6c01f83a70736 0x7942b48d7b0086) (w 0x154012805d003a 0x35c41118a9680af 0x43b68ccd0a22 0x27a4622863b00f2)) (q (w 0x227409985cf0c7e 0xfec59789a50c72 0x1ce07881650ec6 0xd6c3b684d70001) (w 0x119c247818311b6 0x2cbc1f983fb1162 0x2f5c3b485c9112e 0x3c4039869303aa)))) (q (q (q (w 0x15c3a0876b0ece 0x10c00e8d7b03ca 0xa8c1cd83b1074e 0x9402a801b007e) (w 0x123a00ec05d0ad2 0x26da01fc95117a2 0x2ec09986b110fa 0x1d743b38b2f134a)) (q (w 0x29ca021c3f301e2 0x10c1cd8447062e 0x6c29d845d007e 0x1543a0805d004a) (w 0x1d7c238875d0ece 0x9b40624043803a 0x17d431f85710ada 0x5c2e485c71016))) (q (q (w 0x4cc3828a0f13a6 0x112407f85570d9a 0x1d6c29d839b0aa2 0x1543a080f10eca) (w 0x11c4632805d07f6 0x15e00d801d0ebe 0x1c144a1887d1635 0x212418e80790eda)) (q (w 0x173c31f844b13d2 0x269431c889d0266 0x6c6328057165e 0x1d04078875d0ece) (w 0x743af847100aa 0x10c3b183fb0d26 0xe6c0e0407380ba 0x9c31f889d165e))))) (q (q (q (q (w 0x1d8c1fd807308a2 0x1d0402e801b0086 0x10e00e875f00aa 0xaf41ab8d330aa9) (w 0x2cbc1ee80790736 0x18fc2e7889d13d2 0x9c1bb83fb0c92 0x6c228845f10ba)) (q (w 0x3c43ae876700ba 0x1d7c23880550e82 0x2042039c043003a 0xfc5078d7b07e6) (w 0x1d8c2ab813302ca 0xe6c02b85510892 0x1d0402e85690036 0x11c43ae876700aa))) (q (q (w 0x1cc021801d0ebe 0xd5c28b868080af 0x1e438280c185a2 0x2c6c4f4831d06fa) (w 0x4cc2e7887d0896 0x1d9c59789a50c72 0x1543a080f10eba 0x11c40398c650086)) (q (w 0x15c00d801d0ebe 0xfec01f87628087 0x11c4039804307e6 0x6c3b3875d0ebe) (w 0x2002021c01d00ba 0x874000860711b6 0xd6c1bb869d1a26 0x1e44a18d6b0182)))) (q (q (q (w 0x3c41fd88b113d2 0x1742b48055115a 0xc743888a6d07aa 0x11242258b1b074e) (w 0x22c4632804310fa 0x11c444183f3007e 0x15a402a83fb0036 0x4cc332405780ba)) (q (w 0xfc45688b100ae 0x10c2b483d500aa 0x220c02e83fb07e6 0x351202bc01b08e2) (w 0x874000860711b6 0x260c34c87a1188e 0x5940788ca506b6 0x1d1c6678467091e))) (q (q (w 0x15c3ba87970d6e 0xfcc20083fb112a 0x1742b480550036 0x20a02bc043003a) (w 0x17400d806d0736 0x1d1c667806d81e2 0x7402e856900aa 0x283a039c0570086)) (q (w 0x155c0998571102e 0x6c41cd85510892 0x15c021805d0036 0x153a041c07308e2) (w 0x222c33f40c19622 0xdb430a843514ea 0x9c241832508a6 0x190440580c0818b))))))))) (q (q (q (q (q (q (q (q (w 0x12643a884c9018a 0x3304138801b0a76 0x1d3437f87430ad2 0x17413580550eaa) (w 0x1cc23880570e36 0x144c58940c58086 0x6c2c8833313ee 0x15c062888882db)) (q (w 0x1c2c380816d0aae 0x174021887d0266 0x15400d8c650dfa 0x5d60398471062e) (w 0x1c040ba850f18dd 0x1bf443e81330e16 0x16c02e8055062e 0x11c463288830086))) (q (q (w 0x5d644a801b00e6 0x9c4378bdf0351 0x4107888b0c92 0x11c4a18691014a) (w 0xdd40768701002e 0x225423888830a1e 0x1d3437f874305d2 0x3145348a8681db)) (q (w 0x17402a86cb01da 0x6c63280570086 0x225402d81750576 0x31603984711106) (w 0x174062826b00d9 0x20a036c0570086 0x20e021805d04d6 0xc5c09989b71791)))) (q (q (q (w 0x11c444184470892 0xd4409984be818b 0x30744db831710fa 0xe6c1ec83db057a) (w 0xf5453e8a6d018a 0xcea062c4711106 0x1c0403a816d0b16 0x5944db83170dfa)) (q (w 0xfc44080c51af6 0x1b444a80830e96 0x1cc238888318ca 0x9402a801b00ae) (w 0x10c02d805d0ad2 0x1d44060875480af 0x6c289850f0932 0x10ec2f5406d80aa))) (q (q (w 0x1d602b801b00e7 0x3ac09b85970429 0x5640ab869101de 0x1fdc4d48079154a) (w 0x11c43a686ff0e86 0x173c405806d00ea 0x9c3248641100a 0x22b43a586cb1156)) (q (w 0x6c3a787450e8e 0x1742b483d500aa 0x11742288043003a 0x17e40a6406d80ae) (w 0x72431c877b0b9e 0x10f421d8b2f134a 0x15c42ab85510736 0x15c22e801b0a76))))) (q (q (q (q (w 0x10c036826b01e2 0x1b41358a4900ba 0x1fda03ac05d0086 0x6c4f4807900e6) (w 0x1df43db88ab00da 0x174238807507f6 0x29b2039c05708ba 0x144c58a407584d6)) (q (w 0x15c00d807500e6 0x1ce02e804300da 0x9ac03980ad0f2d 0x15c228845d00da) (w 0x10e00e805d0086 0x8e42558925051d 0xe6c05f855d0046 0x15442eb862b0ce2))) (q (q (w 0xbc42ab88b30c12 0x15cc2b883250782 0x192433f80270906 0x7400d853b0c72) (w 0x1bb437186e10dbe 0x154012804303ca 0x1b8438b805d07f6 0x9402e804303ca)) (q (w 0x6f441e402380aa 0x26dc15d816705f6 0x15e37286ef05ca 0x143c000880d0de9) (w 0x234c37880570a2e 0x117401f8c6507e6 0x1b9c56a80230dd6 0x1bbc37286e103ca)))) (q (q (q (w 0x6c00e805b0086 0x17401283d500aa 0xc6c065817e803b 0xb4c0cb8ad31266) (w 0x1fa44d383ed0932 0x11bc1d58ae917ba 0x7401d88b9099a 0x31e2011c01b00aa)) (q (w 0x17c40bf40258412 0x104445586fd0192 0x2ba401184990836 0x9ac3a2846f0756) (w 0x7401d88b91af6 0x10e2b4801b00aa 0x8c2a883f314d1 0x15400e803b0756))) (q (q (w 0x19e2021c0430036 0x6bc08085c91af6 0x12dc370870507e2 0xa9c1c480ff0192) (w 0x2ba424c846f0b1a 0x15442ab802307e6 0x6c00e803b0756 0x10c02a85690e82)) (q (w 0x1e940f387e48087 0x210c38980010df2 0x1dc42c688db0712 0x2ba443385510932) (w 0x7401d846f0756 0x10c02bc01b00aa 0x201414787628087 0x15c2b888190cfe)))))) (q (q (q (q (q (w 0x112422e845107e6 0x8c021813308de 0xec1d585510aae 0x35ec00d8055003a) (w 0x25a44a688670822 0x4cc23783ab0046 0x7401d88b90086 0x2f32011c01b00aa)) (q (w 0x10e22e85b116ce 0x155202ac8a51889 0x17b202bc3af0466 0x16e126824b046e) (w 0x1f9202ec1e50df1 0x1b63aa876d04d6 0x1d043588b3502a5 0x1ac440d876c80e7))) (q (q (w 0x1d8c3af87690ee2 0x1ce03986e080eb 0x20e1a18b331785 0x2dd2056c85b0d75) (w 0x14c205fc21f0b26 0x1d2a060c53503a2 0x2243d040ad815a 0x2f5c34e40c58dea)) (q (w 0x3b6110811a8193 0x4c209bc26b126d 0x145c000413196aa 0x215413585ae829b) (w 0x5b628b8bc082a7 0x5d6126889107bd 0x5ee3a880f10de1 0xf6c3a880e70d7d)))) (q (q (q (w 0xd8c3af418188fa 0x4943eb41998eda 0x2db40bd41a98f42 0x2ffc1ed83d9165e) (w 0x13246ab417b87b2 0x6be5ec85d0835b 0x49603f82130249 0x6c63bc84691bc5)) (q (w 0x26620dccb790d11 0x8a401141bb8abe 0x70616283b6837b 0x21ba0e6c36712ad) (w 0x746240848307f2 0x7560dd86731b55 0xd9403e8d590b95 0x119c01f41d997ae))) (q (q (w 0x3dc0808704807f 0x78e19a801a81ef 0x25740fa84ff19cd 0x64c31486230b5a) (w 0x79e42e80c683cb 0x7941a38aeb061e 0x182c24041e58586 0x1c120f4c1eb0fde)) (q (w 0x7a434980910116 0x1c4c0cc84510eda 0x1e423981e7018e 0x8c119830f067a) (w 0x22d43b841e78036 0x18fc23f802707e6 0x27a459885c704c2 0x7b6546802283d3))))) (q (q (q (q (w 0x142c2ca850f063d 0x15246b38591065a 0x19c42641f78046 0x2c720f6c1ed03ee) (w 0x27a449d85c91b5a 0x31c23886e101e2 0x1d04114807903da 0x256c3b08023045e)) (q (w 0x1b820f6c06700c6 0x79c3b441f783d2 0x22fc03c8b5f03ca 0x2d1404580010d26) (w 0x7b4228885d03ee 0x152c4ad87410ec2 0x1dac0118229045e 0x18c033800b00f2))) (q (q (w 0xeac54940638736 0x25c4683408b88de 0x7b62af8abd116a 0x6c5ea8b7510a1) (w 0x7de46082050046 0x6a0fdc1d50ee1 0xcf423881fd822a 0x85e107888a8427)) (q (w 0x6a10dc02b0b31 0x143c56242218756 0x29141ba80c08447 0x2060c1870a1e) (w 0x8bc0114225937e 0x84432242278036 0xc04f8ac68457 0x8c654d8844845b)))) (q (q (q (w 0x309a11ac3f3165d 0x163454442398286 0x8f61d5846f0892 0x2bec53d80311235) (w 0x35d4085423f95ee 0x1aec41387c08217 0x9bc4e542438e96 0x17a122c0e31432)) (q (w 0xfec1ee424f88ce 0x114451b42518586 0x94e2278449061e 0xc3c31f8a3f088d) (w 0x4cc0ab86250b8e 0x9bc125425384a6 0x95e200848c84ab 0x18fc1ee89090905))) (q (q (w 0x9662e485c7112e 0x2b4a12dc45d1799 0x105423480430756 0x8c021c2870826) (w 0x1c4a12ec6bd0d6a 0x32c355426d88d2 0x39408183ed13ea 0x123c46b83850746)) (q (w 0x11a435a86bd08ba 0x8435540cb84ba 0x1abc08784691186 0x11a412e86af117a) (w 0xeac22e83888207 0x6a087c13f0cea 0x2d9435580bd817a 0x904087825d08d2))))))) (q (q (q (q (q (q (w 0x2f2081c1430206 0x35f435540bd84ba 0x11a40a1815d017a 0x110a05ecaf504ba) (w 0x18a4342410f92b6 0x1adc1b3810f01c2 0x19c0ad809d00ca 0x2c358821100f2)) (q (w 0x2c0874065827e 0x1fc279834281c3 0xc3c18e86b706ce 0x1b0c358821101c2) (w 0x1a400d40e18196 0x19439c80e100d3 0xc09f81630d12 0x97408186ad017a))) (q (q (w 0x3132032c0cb0d86 0x220408a84cd074a 0x19435a86bd067a 0x974234845d091e) (w 0x13346d181b8817b 0x1af41f68c4d01be 0x1ac406586c30d6a 0x11a424780650d52)) (q (w 0x7546bd80bd0d6e 0x59a05ec25d08ba 0x2f41d280cb96f2 0x123c03286b50d7a) (w 0x2f612e845d08d2 0x2f411784cd0195 0x123c03286b50d7a 0x6c234845d04ba)))) (q (q (q (w 0x2f63238a8880cb 0x1d1a065cae90035 0x1e92070c69100fa 0x1f02081c6a700fa) (w 0x1e5a087c6a719f6 0x1d2c34e87bd024a 0x45625287310f72 0x1ee43de84c90485)) (q (w 0x1d52092c7c11632 0x1faa09fc6c301ce 0x2c6434e80f100f6 0x6fc0f941678e96) (w 0x17242fa818d1862 0x6a20c6c5cb0bca 0xcf43aa86a300fe 0x2e7407180648353))) (q (q (w 0x2c9428783568373 0x117464741bf80f2 0x9762388ad28487 0x220a13ac5550035) (w 0x9d213bc46708ba 0x27f213dc39b0922 0x6a43d0427d8452 0xa064b3801a8353)) (q (w 0x33740528617028a 0x1ed2141cbcb137e 0x371c144c0f112b6 0x3b435387710fca) (w 0x81c100808d00ce 0x1be414582830f4a 0x262c3ac87d30346 0xa364528bd68403))))) (q (q (q (q (w 0xa2c11487a50512 0x1d643e981a30df2 0x1a9c10180670316 0xc0db81c51182) (w 0x6de14182011316 0x164c54486b90a3d 0xfcc09842018c8e 0x22bc363808d0092)) (q (w 0x371c1b1898f0d4e 0x297c3b88bcb0f82 0xb0c1e786970102 0x8043da811d01e2) (w 0x1f6c3d287d3029e 0x1d6414589670506 0x191c2c980031316 0x1260db85110fca))) (q (q (w 0x17f427b86871499 0x1dc410e82910b52 0x57c3e086a716ae 0x1e943da8b0f02c2) (w 0xa0c11e87e50fb6 0x1f8432385111316 0x164c02486f91186 0x35ec49b4049836e)) (q (w 0x24c3fc87e48103 0x4c610481ff168e 0x1ed20cfc19f1795 0x21a407881b7984e) (w 0x7fc09880790056 0x262c3ac87d3033e 0x27a406f81b68263 0x2ddc2e3810302b2)))) (q (q (q (w 0x8241488bcb0bfa 0x1be414187d30262 0x40e3b8898b0eb2 0x5740eb80df0101) (w 0x1dc4050893d0b26 0x21440818bcb0eb2 0x262c14582290092 0x27a2024c01b0f26)) (q (w 0x28446440819866 0x4c614280228207 0x11cc5b080d51295 0x185c05381030262) (w 0x6a04dc09b0142 0x1401180a790a2 0x2e3c980058016 0x356049808d0c2d))) (q (q (w 0xeac05580671479 0x354237801b0116 0x5aa055c09b0016 0x371c3f2410388ce) (w 0x8bc3ac80f11922 0x6c08187a50046 0x1a9c3b880ab0f6a 0x26c37c800b01aa)) (q (w 0x29400286168017 0x2e3c9800b013e 0x1a4c0fb821f167d 0x1e459a807d0002) (w 0x8a4117874103d2 0x1d9c3ae86e10046 0x33cc437409b8ebe 0x21e043815117be)))))) (q (q (q (q (q (w 0x27e09a81c117bd 0x2ae1f983fb03f5 0x2c7468e8a090235 0x226c3b6869306b6) (w 0x27c31d89bb0906 0x17242e388970c7e 0x1d843b3875b0e06 0x27a204fc4710ebe)) (q (w 0x2ac04f8a0f010e 0x33cc43788b30c56 0x8c117874101e2 0x1d7c04d845308aa) (w 0x1b842c9853b08e2 0x1d943ad87030d9a 0x119c3b1846f0ec2 0x34b42708116810f))) (q (q (w 0x157c037889503aa 0x26e238846f0b26 0x1cc26182bd0799 0x17c5ce827f038e) (w 0x11cc01d85930002 0x9841f9847108ce 0x33dc1da40738afe 0x1cc5e981a119fe)) (q (w 0x8a423785930afe 0x26c2a384a1045e 0x26c0fc84710046 0x27e0a5813880e7) (w 0x26c2a380731a2d 0x72c6c540738046 0x9841048c151a5e 0x18e4402828f0522)))) (q (q (q (w 0xa141f9808702f6 0xe6c44a81d51a5a 0x164c2af80c300de 0x11cc237822f0076) (w 0x1cc24c847108ce 0xfcc1ed406f8046 0x164c10f814880e7 0x1b940448774810f)) (q (w 0x2ae5cc86f88137 0x6a06ac54d0035 0x152c00d41038aa2 0x4e62af801a822f) (w 0x6a0a5c5630035 0x14ec1d94151874e 0x6de1d8801a833f 0x6a0e0c5490035))) (q (q (w 0x8cc00d41c7845e 0x7e64ad801a83d3 0x6a0fdc9ad0035 0x34c00d42019446) (w 0x80e553801a81a7 0x6a10ec7e90035 0x27ac00d422f91de 0x8f64d4801a8467)) (q (w 0x6a141ca810035 0x2c6c00d42898aa6 0xabe29d86748557 0x6a15ac9fb0035) (w 0x2f7400d42b9919e 0xb16544801a857f 0x6a165c66b0035 0x30ac00d42cd982a))))) (q (q (q (q (w 0xb86613801a85af 0x6a175cc050035 0x22d400d42ed9852 0xbc6632801a85df) (w 0x6a17acd2f0035 0x2cc00d417782ee 0x65e0cb801a8167 0x6a17dcd6d0035)) (q (w 0x36a400d43019b2a 0xc1e4c5801a860b 0x6a061c0c30035 0xb1c00d430991ba) (w 0xfe01f801a858f 0x6a185c9150035 0x1e6c00d43118a76 0xc6e45c801a8633))) (q (q (w 0x6a190c5610035 0x15c00d41bb8376 0x306060801a80af 0x6a0f6c1ed0035) (w 0x18c00d42398472 0x6960d2801a80c7 0x6a0eac1d50035 0x2f6c00d4323932e)) (q (w 0x22e045801a8667 0x6a05ec0bd0035 0x33f4349401b80de 0x11dc0a18b6480df) (w 0xcde1108b60866b 0xcda009c0130009 0xcd423b8013090a 0x163405e43358286)))) (q (q (q (w 0xe2469081a3017b 0xcd43ea82af0442 0x87c00641a38286 0xabe1588d3a801b) (w 0x85c3a383770d21 0x120c3a086490ffe 0x117c45582d7115a 0x11ec1ad87450e9e)) (q (w 0x85c3a042d788a2 0x1d143a78b870d22 0xcd416b8754866b 0xd6c22f84810c92) (w 0xc0c18442d788a2 0x1d143fa82d71156 0x11743a542d78e9e 0xff441542d785ae))) (q (q (w 0xca44d843359a1a 0x352194c0b30442 0x35ec147433b8736 0x11bc1f4433f8e82) (w 0x21d427c8620868b 0xec0f2876903ce 0x1fc403c808b0ed6 0xd9c5a287270a36)) (q (w 0x1d0445f80910d26 0x18c4dc40918632 0x18e048870500ce 0x1d543488d1d0169) (w 0x2463a7836306ca 0x1d52021c0430195 0x55428785c91052 0x13043a885951362)))))))) (q (q (q (w 0x1d64157843705da 0xfcc06f85570186 0x1d1410e80430506 0xe2436f8133058a) (w 0x51c15a81010062 0x11bc1f8874f0892 0x163416240318442 0xcbc04889c283cb)) (q (w 0x20ec15d87470e96 0xa41f982830086 0x22c15f82d505b6 0xc3c0a382bd056a) (w 0x79405984490062 0x11bc3a787450196 0x80421b40298442 0x17f419f403188f6))) (q (q (w 0x1d2c20a81550b8e 0xfc406f81010062 0xadc50e849905be 0x112409980290562) (w 0xe2436f846f057e 0x2b2447f40318442 0x126422481331362 0xfcc045802901be)) (w 0x8841c486df08de 0x1d3c018896d0e96 0x48c2bf0e8a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(2,1589395),(3,15302197383),(5,136351187067000),(6,1026918033564770443),(8,16107503728),(9,147),(10,107212048482320),(12,53337301812014360908795231627752177681),(13,2040031),(14,1458263),(15,827042477460455760500823244872),(16,999899734335545479),(17,178),(18,1071952929722081295),(19,1585333595798208599),(20,124259243835446),(24,8117535779064244133942),(28,554660008236435886282902700167),(29,14362787926),(31,8412728728488490164418),(32,8892402627796626956433),(33,8412733234836963778754),(35,8892330556458223673479),(36,9150620984692910014584),(37,1932106369059192911),(39,136901480046743),(42,23878314304442856693293078),(43,15168364691),(45,6287829247410280234767445055848454),(46,1116992773749678110),(47,123160269013145),(49,716152614698229824),(50,123709487775768),(52,14429806731),(54,1117024661197946937),(55,1116992772810154000),(56,589326561757607511420547874955),(57,1540350375411466262),(58,614090803521236687583271452728),(59,123709018022039),(64,3209981194295308443662),(65,827011653689239581708784320526),(67,8412719697646983454862),(69,14429577351),(72,8117535766417780039734),(75,1013429227600052344),(76,136901547188390),(77,927848736225615887),(79,34457817331762641699512330),(83,106664641511558),(84,71939277553791499863572624),(85,9150296712870456139806),(86,554652149332885408491537424398),(87,963870386419859607),(88,132505043869835),(89,14765711562),(91,67705675614532664287494174),(92,86448526675474818955157523),(93,12655011432797665943577),(94,131406472339631),(95,1004398935513636999),(96,1085497266461491369),(97,16711958738),(98,8855364983772758269967),(99,14765605023),(100,86446460892362136071954454),(101,15168364722),(102,932332544376094855),(105,16107970773),(106,16376414418),(109,113810125013131),(112,7600878292668978028559),(114,118211795763354),(116,103366957998188231465033759),(118,1085492866535792815),(121,36574175471421784959868953),(123,968358042658750528),(127,122060556353675),(129,16376283314),(130,999917328266371207),(132,122059616346259),(133,69521425955105635693109454),(135,871584749913169861407822020695),(138,4868347825001918953402195382108247),(139,15235440819),(141,15302287528),(146,5030631862445970836595770831593519),(149,1071978771065102414),(150,34155733486838174628380719),(152,171),(155,544971292731129878),(156,2040053),(157,1080951332146298992),(159,8855256894083166822423),(160,70428415494743934782554318),(164,1071982067385172110),(165,2007253),(166,16040714286),(168,1745107),(169,544971292731129894),(179,326709292092690155242562633906518168559647),(182,13892968607),(186,26297162157928486757777430),(187,1071974920626757771),(188,873790146729820294),(189,846820507706706249576388157522),(190,873796743799586950),(191,124804368777350),(192,846820506821127387566534443087),(193,72846193360509896266252482),(194,71637046089821813603557398),(196,20106885910746344471050343242298236950),(198,86743637538542289527496718),(202,2089335797133173826439968242941962),(203,8523422701530539262156),(204,1080977166776803392),(205,34154552733074675485499430),(207,963886882650996851),(209,14429839519),(210,123709487784071),(212,39881505337842623694847602782835703855),(213,124808999788679),(214,299615645461887276137289482254),(215,7626800098753644282063944331755574),(216,123709555236950),(217,1035927981531660455),(218,1040445877024571527),(219,1728659),(220,68008792679818029053501463),(221,16711876777),(222,51),(223,596754201993279238681049554959),(224,16443400371),(225,111225344855148633803726895),(227,1499315),(228,67102836166825372690341910),(230,13577312604387052888081),(231,1695919),(232,1010265461218782103424949829661),(234,2040024),(235,8191142586083341181063),(236,31133418915283601272782865),(237,4464634536726975143992),(239,2170465435547780508135207559380998),(241,12282183830),(244,1466515),(246,75264044981721456765845688),(247,11142342363015744405542),(251,71939498856163143928914062),(252,14430060698),(253,15168323767),(254,14899667022),(256,16712040668),(257,15168364757),(262,122105197422654854925770786),(265,1695927),(266,117277610963816738915106833),(267,238048629874705),(268,589328375662908828270603133070),(269,8781650092566124880007),(270,14497276102),(272,1761491),(273,1974479),(274,932338592696614958),(275,183),(277,34155991763778153507987503),(278,1035941725963935883),(279,1121521666105204930),(280,34155733468823776118898735),(281,1121528813668950216),(282,12618550275370731888671),(284,125358755274902),(285,3579082725447916797974),(286,14899822739),(287,4827785482884358021329360430416040),(289,15101214874),(290,4464359791307088150553),(295,14966702233),(296,103367622153040725921095702),(297,67103131058016026829774862),(298,11437526291493953937430),(299,12618117929805699014681),(300,5821640882809749832906627359629334),(301,15101149338),(302,8412661167346180178074),(310,132506655138007),(314,15168323762),(315,1843395),(317,11946188883),(318,1950157048633409558),(320,11409768595),(321,15168381141),(324,15168422101),(326,23878314304437908421132305),(339,1949911),(340,14794739153262386675778),(341,8412715208892441182362),(346,1017913580605980726),(348,16711958706),(351,14497276039),(354,16376414423),(355,1121528263510556851),(356,12027736546106405347334),(357,16376414391),(358,16712007864),(363,995410428828237871),(368,125358755233942),(369,113643491678320666228826199),(370,8781686130709462900941),(371,1035945575865442438),(373,16375988371),(375,16711876792),(376,14899970195),(378,75263971208255959467368600),(381,136903694663832),(383,569517102945257196904988704902),(384,873793995557388422),(386,1121528264047075497),(387,12282314906),(388,16712007896),(389,824252749852000390),(392,115),(394,11437274089914821189654),(397,1876146),(399,113263389532298),(400,136904366006482),(401,122060287959190),(404,999920077985423566),(408,8412715211641354518682),(409,1026944424126046402),(410,29319661219454987001913369),(411,999917328601923722),(412,4169450602749730758703),(413,16376414291),(415,1441288232415461430),(418,118761685926086),(424,936862535504150670),(442,8892357580805304344770),(443,8412670175645416308881),(447,36574286196931570010882095),(452,14765670559),(459,9003096597541013831886),(460,1040450275608510671),(463,9187505493132019622091),(497,2914918868504595914774),(519,9187505488733838868674),(520,8412692696941886718105),(555,30226576963107594317611036),(588,1884387),(594,1080987069696835665),(619,86744597003439445391958033),(631,10552357352159087607822),(654,86744892178375571109584952),(672,131951798304880),(698,16443392159),(699,1117005969499996217),(715,14351864145614343323654),(720,14942159955973048975366),(722,15089887040847405711394),(724,508966136890007600),(725,3514655),(726,3547439),(727,20871389240),(729,111225640025577860217970735),(734,3449113),(735,3514649),(737,188022327369750),(739,3383583),(743,3547423),(746,14499591248083033849922),(756,72540862307588775084417062),(758,34456821063449881121734662),(759,16174997711),(761,1116976274834137143),(762,3449143),(764,3547447),(765,80273610948675),(771,4169432579004432842800),(773,106691651544554202632413198),(774,711649014735487006),(777,1080944184179867760),(778,15052993570294320398402),(779,1116972981198831736),(782,134156593627341),(783,2398328957002448101393),(787,3514703),(793,8855446079355061403737),(795,3514711),(797,1585329197751664719),(803,16040878255),(805,15973753047),(806,3383655),(808,3481959),(814,11142297321521979711530),(815,4169401060405050687558),(816,136355885244595),(819,1044962122311327951),(829,5030634340744122614713039218868418),(832,97868213076106),(833,1949921),(835,3383631),(839,136905372188702),(845,1020135438933372122259253633049),(860,118211661447347),(868,1950157048700657686),(872,1585320400987488281),(877,2914918868503522131982),(894,122060556312715),(896,819735405792378934),(898,80273610948672),(899,15237447501882203758617),(903,14362673238),(905,16175128798),(921,1950120765420929071),(997,65289410679054060817121415),(1004,12618009843414642122777),(1016,131951059410991),(1017,12322934001327489499206),(1018,1026942225639678146),(1021,1860035030454681622),(1024,9150621011627119288416),(1026,3547457),(1028,2398328957551734112270),(1029,3449209),(1030,36574175471422335386845231),(1033,23689961520),(1034,3383599),(1040,8191322730068435910791),(1042,34155733468823774910734358),(1045,157786428866640),(1046,36573843430029008950460454),(1049,4464634531777360625712),(1050,3579064711049407315990),(1051,614090803816416130059610947782),(1054,589328375662890811123247399054),(1057,1892559),(1058,1441214007528063023),(1060,1585329197751664657),(1068,1771099123350428139534),(1069,2398324453952106733582),(1072,1771099121151404851214),(1077,4464404830053416173606),(1078,3514721),(1081,3481935),(1083,3579082724898160984081),(1085,1026944424931295426),(1086,13893214362),(1088,8412728724089973891266),(1089,14899970243),(1090,3383607),(1091,36574286156372784414244886),(1092,544999332492353592),(1093,29058670640),(1094,11843201539279130247199),(1098,1876188),(1099,3449175),(1100,2810143),(1102,3383639),(1103,3088727),(1104,2547999),(1109,125359158264002),(1110,9150593984536427307062),(1111,3579064714900986707990),(1112,1117015865104793657),(1117,122056462221454),(1120,1071953480082661515),(1121,999895335215218827),(1122,122060220686486),(1125,932341340804694166),(1126,14899863727),(1128,292760367212576782),(1129,15503990991),(1130,1508772402132869200),(1133,15503966383),(1136,1085494517078286505),(1137,2941271),(1141,3247018808625449869326),(1144,968389382498336903),(1145,2398328957551734079502),(1149,3481969),(1150,1116992773347090489),(1153,1035929631336022183),(1159,130871901818182681642713110),(1163,136346555850807),(1164,292760367212609550),(1168,13872496542762075086873),(1169,13208332681418425950255),(1172,11806461178466844139537),(1173,7464540800160039567491540285898769),(1176,136352528539703),(1177,8412715212191110332610),(1178,34154552728568326877552662),(1179,292764765796057110),(1181,3210102802481504575502),(1189,11946770591),(1198,3449191),(1199,69823878775441777262977166),(1200,8412728729038313152706),(1201,999917328870465671),(1204,122059885224090),(1208,9187505493132019597506),(1210,15369437304),(1211,927820692370874383),(1212,9187577558973267247304),(1215,1071978771065200835),(1220,136905573081145),(1226,436899747295928368),(1229,999917328870744214),(1230,2398328961401300058134),(1232,6715263390866586460175),(1233,6715398548333900587023),(1234,3247018815222519644182),(1240,999920077649854668),(1241,2066283061724846407694),(1243,8412728726838417309849),(1244,14094516383),(1245,3579064710499651502097),(1246,1040449725517127830),(1248,8781650092566124912779),(1249,3579064711052628934726),(1250,1544765462205054998),(1254,2066283061724846440470),(1255,3247018815222519611406),(1257,3247018808627060531226),(1261,544988887400325145),(1264,13893214387),(1266,235860076011608),(1268,1288077325875011598),(1270,68009973379528992255787142),(1271,4169401058206027432006),(1272,7158120411606662856838),(1273,6715326495144419672203),(1280,1585329197751697487),(1281,193528609906780),(1282,1663117),(1284,1085494517749383337),(1286,4169450606599229603919),(1287,1288077325875011610),(1289,34155364430346315150647310),(1291,13208413754460270772294),(1293,4464548965584940310583),(1295,5050924178894409160182882266366146),(1296,123709958062288),(1302,7158138426005172338822),(1306,12215189558),(1308,3579082724901046706193),(1310,122059885199499),(1313,11437373169657520209951),(1315,9003074082841747325122),(1318,100949475365906288218857546),(1320,222109201236019),(1321,12618009843415447429145),(1324,75264487735107721721610434),(1325,4868332964280395761704454691864623),(1327,14228545685),(1329,13577312603837364265008),(1336,569517707961641409315949715604),(1340,4868347803239040392869649710776367),(1342,23018872888),(1346,710650429112027053534472577049),(1347,134156526518476),(1352,4624939101508692177580952006156302),(1358,2744641),(1362,7637771781922016583734),(1364,1585333595798167632),(1365,10551893424772149927961),(1367,23689961528),(1369,1040449725315375251),(1375,1071983720075436198),(1378,1949903),(1381,4169432588351825109009),(1382,3579064711052628934670),(1385,8412715212190976065690),(1386,14965915678),(1387,4827785482278861670450123736801302),(1390,292764215704494102),(1393,873796744135131270),(1394,71939498914724234011033742),(1397,100949106403997718168330257),(1401,1040450824827379878),(1403,1040455773166624934),(1410,1071983720074961031),(1414,13577312604388730609711),(1415,963870386017198219),(1419,564565343083308630726524788878),(1420,8486511180284925698087),(1422,1035945575864393792),(1423,1049465171377447046),(1424,1035947225669755014),(1426,927828394320977935),(1431,12617969311018801094687),(1432,3209985700644520189966),(1434,927828388952268815),(1435,8412728726839155613899),(1436,1071982067452338344),(1439,1376320),(1441,824256600088977543),(1445,113647623771502378138214455),(1456,999914579822854282),(1461,16175194339),(1464,549710667370013839713662861458),(1467,788223404620783751),(1472,4169432579004432842769),(1475,8892357580805304238225),(1478,1085495067505451184),(1480,1117024664621293736),(1483,1117015867252736089),(1486,963870386419859479),(1493,238046347968526),(1498,8855364996965891448886),(1500,7600878300365559554063),(1501,1008925627905581208),(1504,1949855),(1506,8191291231260732743815),(1510,123709823729818),(1513,1859752),(1515,1288072926217814033),(1516,9150548930945954291766),(1519,123615100178952994481725446),(1521,1085463728873414798),(1531,122056126210131),(1535,8486430102296889712670),(1536,122608969900166),(1541,15302221992),(1543,8486430115490425069607),(1547,136904500330664),(1548,16175194158),(1551,15033761888),(1553,9150620988537844391975),(1558,12322780866295170981919),(1564,175929444278319),(1565,226506979156015),(1570,1288072927291629590),(1571,2398328957001978265617),(1572,122601989398551),(1574,549710667370013839715072196760),(1576,8781442908838773768327),(1582,123617129618052973334986786),(1587,8523395675534191108231),(1601,292764214429433881),(1602,564568668182832007651624870082),(1606,136904835883177),(1607,123709823795354),(1608,16175055023),(1614,87421510402190),(1616,1801504180029521972),(1617,122406174417886809864421391),(1620,1771099123350428106766),(1626,564568668182832003253041381529),(1630,11142189240628413808657),(1631,175929981149239),(1637,55012581810496695578968118),(1638,11946811531),(1643,1121530463137374361),(1644,1771099121151404851217),(1645,3209985700644520189978),(1650,62871559003796005113151628),(1651,108202661326189092844003375),(1655,122607760752670),(1662,9150404794861318774800),(1666,391848905400533017),(1670,10551929466763308425241),(1677,4169401060405654593583),(1678,1085492866535792785),(1683,13023946287331674546193),(1684,11807033199946923253807),(1685,34155364493402208028975135),(1689,16040878287),(1690,31133086873890275574669337),(1691,5030631864864080928423537819074694),(1692,1080995317645164591),(1696,1040450275608486038),(1697,614085967522769794793001386134),(1703,8302034751047991951563),(1705,100949106403997718168084494),(1710,188030850195478),(1712,1876193),(1713,873798945037435014),(1714,8486466127797655748697),(1725,136351656902713),(1730,8892402596457726746766),(1731,2066283055127776673814),(1734,11807033199947460124720),(1737,8486322008206566809616),(1740,873794546454118534),(1742,8855473083357954695207),(1745,34155069282441684479819793),(1747,31132754692872166214721561),(1756,1292580927314640918),(1757,569517102317950776764696772622),(1758,4178567610929197779327296697917471),(1759,1914073827399778318),(1771,157788039290905),(1773,819738700904136727),(1777,122060287795286),(1778,8892398118700247040206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577763 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc404888f11361 0x1c02018c46f0442 0x1124035803105e2 0xc6110846f0166) (w 0x236c3a08c390e49 0x192440280290932 0x1d144b0874b0c76 0x11bc01883f30e8e)) (q (w 0xcfa048c7550e9e 0x2014195840f0822 0x25843a5847f0c92 0x11441f987450e9e) (w 0x361439241e58062 0x22c4b186911772 0x4cc0bf887702ae 0x7940fc823d147a))) (q (q (w 0x2445b58bc10dbe 0xa4110846f0e8e 0x1d2c23f86490b9e 0xfcc3a2874f12c2) (w 0x13ba048c03108a2 0xb840bf80df020e 0x173c014843f063a 0x25843a5847f0c92)) (q (w 0x11441f987450e9e 0x22c03c80910062 0x5fc09e86de820f 0x7e409989c102ae) (w 0x86403c808b020e 0x173c3fa802908de 0x25843a5847f0c92 0x11441f987450e9e)))) (q (q (q (w 0x24469980910062 0xb4c45540918052 0x24410e80290932 0xa63a280310e9e) (w 0xc22018c4731175 0x1f4c4ba86bd025e 0xb143878a1b1a0a 0x2cfc25182cb0e9e)) (q (w 0x8a40c38d610f6e 0x128444a84510636 0x11445004091894e 0x2745718a2c820f) (w 0x4be06782a30056 0xd4209ec89f0ae5 0x61e048808f06ee 0x24415181511101))) (q (q (w 0x10ec18b8cb483cb 0x2bc15181e506a2 0x474015803308e2 0x79e0488213019e) (w 0x2a1a10cc15106ed 0xc5c11ec0230382 0x86428783510876 0x47401580330546)) (q (w 0x2441098ac5019e 0xac0f3816a8057 0x364c02d402b8442 0x268c03d80850d2a) (w 0x146028822d0002 0x24428783750435 0x476571802280b7 0x22040f3cd4f06a1))))) (q (q (q (q (w 0x24423a82a30746 0xabe06789ec8433 0xf841f3815b0431 0x2ec3b8415b8056) (w 0x1fc46c686b10e82 0x58c0cf8639100a 0xfcc1e2839f07b6 0xd44000850f03ce)) (q (w 0xcc07c8bc50436 0x56c01d82af0146 0x11e4067839b01be 0x84c04881e50056) (w 0x56e1968a868147 0x6f4124419f8b22 0x54402d823c83cb 0xa8c08c843b062e))) (q (q (w 0xac1098479019e 0xc7408e41e78442 0xac0f382a301f2 0x2e5c0e48124823b) (w 0xcc43fa83030afa 0xec01980f906a2 0x1a0411083010382 0x11e422580a301be)) (q (w 0x145c000850f0056 0xa8c08e8ae50a26 0x1922019c0910426 0xfec611810f121e) (w 0x112c22881c9115a 0x66c3b141e78076 0x1d2c58c88b10f7a 0x7043f8858103ce)))) (q (q (q (w 0x57c09481270452 0x33c06f8119162e 0x143c01584790146 0x2b9428985170002) (w 0xc10982a3023a 0x4bc11080910066 0x50c01540338056 0x103c5b8402b8066)) (q (w 0x24415d40338122 0x33e048887a8147 0x22aa08cc0910821 0x244440411d8122) (w 0x79e0488836825f 0x25c210cc0911079 0x2444db423d8122 0x1e0488006855f))) (q (q (w 0x296215dc091148d 0x24411742cb8122 0xb4e04887f4845f 0xcc2119c0910465) (w 0x24457242d58122 0x46e048811a85db 0x24ca155c0910555 0x24456943198122)) (q (w 0xcae04883748637 0xb82198c0911671 0x24460542e18122 0xd26048895e867f) (w 0x2cda1a5c0910cf5 0x24468e434d8122 0x65e048819686a7 0x2a421aac091170d)))))) (q (q (q (q (q (w 0x2440a443598122 0xfe048803e8293 0x305a0c1c0910305 0x244076435d8122) (w 0x7b604881ec81db 0x8fa11cc0910471 0x244642423f8122 0xcce048833286bf)) (q (w 0x21a0fbc09103ed 0x24412e40878122 0x36048800c84bb 0x2582021c0910085) (w 0x39c12a40918122 0xd862ab80d484ab 0x1dda1b4c8b11485 0x84c3a182e11276))) (q (q (w 0x30b406f81330ee6 0x16ac313815902ae 0xa6c14c82970bce 0xdb6143802286d7) (w 0x3944b48119032d 0x1e04359846f0d72 0x24ec0c9885b0eee 0x1d6c01181c70e86)) (q (w 0xa6c14a829706da 0x3572072c36b03e6 0x35020f9c77701e2 0x30021b5c3990056) (w 0x2824102802f05f2 0x3b419881a111c2 0xbe46d850d0046 0x35ec5ce80891365)))) (q (q (q (w 0x6c239824f0dc6 0x8c114871308de 0x9043b9802f0002 0x5843bd402f9086) (w 0x10434a41a18d66 0x12b403e835b098e 0x21cc32883470682 0xa5c0788d5d0c6a)) (q (w 0x1e043bb829d0532 0x2f043714041805e 0x1acc134875a80fb 0x1fc371869502be) (w 0x189c14c8347185a 0x1ca40c984b30ca6 0xbc3c08297053a 0xa9c020807c840b))) (q (q (w 0x314400340418a22 0x8c05380ed014a 0x9041168511052a 0x1e01780410ee6) (w 0xb343c8826b0eb5 0xa2428480a309d2 0x8143b984710182 0x8a4123811b04c2)) (q (w 0x12cc32a85f90046 0x126400387290326 0xa5414b802f0f02 0x285c3c84007853a) (w 0x1fcc5628772805f 0x1dec14885fd0d0e 0x1e2414c82970d06 0x1c3c48211000e))))) (q (q (q (q (w 0xa5c49140418eb6 0x104394407d853a 0x285c39986548083 0x1c3c4829d052e) (w 0x262412340c184d6 0x13e411485210272 0x17e4331865d0046 0x195432687910b5a)) (q (w 0x8440c9807d0182 0x1f63c280070f12 0x37c0af89350d65 0x1e403f815d0d2a) (w 0x1dea060c0070f12 0x7340e1869502c6 0x16b433181f109f2 0x3041a386290d0e))) (q (q (w 0x84414c82970286 0x392060c0070f12 0x8a406086e30112 0x1c3c482110046) (w 0x1e0428987730f0a 0x1ca43ad859300fa 0x68437140418082 0xf640f9825707f6)) (q (w 0x1f63bb829b052e 0x8b402b82bf0bf5 0x30624c80410482 0x17ec05282db0431) (w 0x126411680570506 0x11d402085170482 0x30c01740c18182 0x12642e186350ca2)))) (q (q (q (w 0xa5c46580df0056 0x1c3c48781053a 0xbe02080c10eee 0x1e4450b88e300f9) (w 0xbe0a1802e80fb 0x1e4400d88cd0081 0x7cc31a8651142e 0xa5c060802f0dc6)) (q (w 0x1c3c48781053a 0xc8c0858076805f 0x8c0218221189a 0x68c12082950932) (w 0xb1203bc4690082 0x1e44060c4990272 0x1fcc311895d142e 0xa6414b80770ef6))) (q (q (w 0x1c3c48781053a 0x1dea03bc02f0ee6 0xa5c228845d0cbe 0x6c16340e58532) (w 0xa5c072807d0046 0x1e040038789053a 0xbe03b802f0ee6 0x9ac1478a9d0fe5)) (q (w 0xa5c341875b0ef6 0x1e4400387890532 0x10442187730a2a 0x1de00d8594800f) (w 0x1040178515000e 0x1c1138742800f 0xbe22f82ca800f 0x562020c46b1441))))))) (q (q (q (q (q (q (w 0x20142e78293004a 0x1f60a18820804b 0xb32072c10d0199 0x7920aec2f5191a) (w 0x1ac18c41a18bea 0xfc406882df02fa 0x8c11082e11336 0x9d2035c46f118a)) (q (w 0x9c3de40d1836e 0x11fa0dbc45108ba 0x1ef20f2c7bd0c66 0x7c61ad812f0902) (w 0x77a0f9c19304a9 0x1c2d041df800e 0x8660038456840b 0x1852116c0070551))) (q (q (w 0x1c2ea4241800e 0x93e0038596848f 0x2f7a0cac0070329 0x1c6514255800e) (w 0xa0e00385ec84eb 0x620c4c0070311 0x1c0e84019800e 0x7462a082e0800f)) (q (w 0x155c32486c90205 0x11fc2f98aae8207 0x40422880330eaa 0xb8422489690222) (w 0x4c110846f0f16 0xce0a782bf07e6 0x97e0e3811104bd 0xe4000821f0021)))) (q (q (q (w 0x1a8c1ac832f018a 0x26ec23083290632 0x23c41f887a1057a 0x1b0c08281010232) (w 0x53c01981331906 0x22c3de876d0f16 0x97c3aa82bf07e6 0x46237822112c6)) (q (w 0x22c008807d0de9 0x8a456e401188de 0x1db407e894b0d86 0xc1c3aa81d101be) (w 0x1504009861300d2 0x2f40bb40338022 0xaf41f18001001a 0x28e408c86a3068a))) (q (q (w 0x1e8401986f50226 0xc3c18e8451060e 0x11244b480df00d2 0x15040e88613089e) (w 0x11bc3c587bd0022 0x90c006c0130442 0x17cc0d040118442 0x4442e484150eaa)) (q (w 0x15040aa82bf034a 0x343b680110266 0x4ec121401181be 0x88400886f5021a) (w 0x6ac0214011801a 0x440e8832307e2 0x11bc3c58221001a 0xd40168350801b))))) (q (q (q (q (w 0xce235835e8023 0x20a01ac14f0371 0xff469a4039867a 0x1a623783368087) (w 0x1f60788db9141d 0x20e02e80b70df1 0xc74238845d0895 0x2c841698350816f)) (q (w 0x40b386ea817b 0x25e417e857c818b 0x9c1ad810f06a2 0x3c437c41058902) (w 0xf7c2be88ad07f6 0xec15e8b1f07b2 0x1a2c49586f0821b 0x1444f4410f8dea))) (q (q (w 0x15f408780f1141e 0xd4416a82d70606 0x17e444e88fb021a 0x192431f86430b9e) (w 0x31400e81c1020a 0xc44110803b017a 0x143c0e780010006 0x144c22584510736)) (q (w 0x36c109800f05da 0xc74238844f0056 0xc74238844b08ba 0xa3c124874080a3) (w 0xf7c31c88050bf2 0x22b468d8754820b 0x41407887410e96 0x297c17f82610106)))) (q (q (q (w 0xaf401d839b0452 0x54401d8169003a 0x11740fc8451089e 0x61c58f83090896) (w 0xac0a880bd01b6 0xbb4227844b0a26 0x11c402880b103f2 0x84c18e800f0006)) (q (w 0x5aa028c1cf0002 0x2dc028809d011e 0x6843204051828e 0x23e11084488107) (w 0x11fa04ec5570675 0x227443683db17ee 0x94a058c5fd0c0a 0xfec41540b786c6))) (q (q (w 0x36e1ad8a84817b 0xab41ea80970361 0x4160c581fe812f 0x1aa086c10111e1) (w 0x40c0ed410f81be 0x8b4650410388fe 0x36406b82f7064a 0x120c23f89210ae6)) (q (w 0x21b433b81210246 0x9242fb88850b7e 0x9bc01183110452 0x201465f40d78816) (w 0x2e5a06cc4830c92 0x9ea088c46f0036 0x64c673824d0452 0x44623381108227)))))) (q (q (q (q (q (w 0x36e68680db0669 0x40c31f839b0e0d 0xd6c34d410388fe 0x944457889d0233) (w 0x28d2091c2c30b26 0x164c06d413b91c2 0x1e40fb80e081b7 0x3b409d82bd11d6)) (q (w 0xec2c980db0002 0x11bc3a087470e8a 0x21e04381f681b7 0x1a44076c00100f2) (w 0x14746d1818902b2 0x4ee3a2874d0b26 0x1d5409180db0ea1 0x8c3a08d7b0276))) (q (q (w 0x4443ac8cef0e8e 0x2e74238803b0622 0x36e113846f08e6 0x8c1148d050ee1) (w 0xf0c04f41238076 0x19dc0908a531242 0x17dc44285bf0c6e 0x9144d9824900a6)) (q (w 0x9bc08180230452 0xec18881110246 0x89c2378473173a 0x16bc370409f81b6) (w 0x9bc01182290492 0x2e7406d809f0df2 0x27e113846f08e6 0x3b206dc26f0341)))) (q (q (q (w 0x172406489e9188a 0x1e5c3be859301b6 0x1f0423986eb08e2 0x11cc5ce809f0e96) (w 0x119c23782270076 0x35ec5ce8936813f 0x8c11481c70d5e 0x11cc04f86b108de)) (q (w 0x544190409f8036 0x940c5824a81b7 0x1a440708d52804b 0x7840a3804881db) (w 0x81410641038c2e 0x164c2fc80248223 0x4860ec86a6804b 0x1be436f83fb01b1))) (q (q (w 0x9c3d240d98dc2 0x18e412841239402 0x1104183413b804a 0x51e0bf830b03f6) (w 0x51c07a814503c5 0x17c0e38ccd1686 0xa1410340f5813e 0x8a42c9828d0316)) (q (w 0x21e2c98086828b 0x21c0a2c1450d4d 0x22b41fd87930016 0x11bc01d809f00be) (w 0x2f5a0a3c02301ea 0x1a4405ec365017a 0x2c0a2414f8eb2 0x33f449b41458046))))) (q (q (q (q (w 0x2f401182290d26 0x27c02f814f028a 0x51607a846f0076 0x1d1404380931995) (w 0x1e4c0058086829f 0x24c04680a68017 0x24c456b4087810e 0x2c04382a5053e)) (q (w 0x164c0a38145029e 0x7a407a809f00be 0x15dc49b408d8046 0x11c4046875f0e8e) (w 0x236011822901ea 0xc4c402824f0429 0xd945548acd0c92 0x1d4c0a7869101c2))) (q (q (w 0x1d3437f88ad0eb2 0x3c407787410e8e 0x8c0f4808d01d6 0xec238809f00be) (w 0x362046c46f01ea 0x8c043868b06ca 0x234049c6e515aa 0xec239809f00be)) (q (w 0x322046c0f508de 0x68401185c9010e 0x1e5c3a588b11892 0x234064c77d0dd6) (w 0x11cc238809f00be 0x2aa2046c01b01ea 0x1a4434383650c7e 0x230415a40d981da)))) (q (q (q (w 0x126451a821f017e 0x164c3ac875101b2 0xec238809f00be 0x2fe046846f01ea) (w 0x4ea06cc1210fb5 0x2f434f869319fa 0x11bc01d80f101b2 0x1e0c498813a817b)) (q (w 0x2f400580870eba 0x17c05f80f10046 0x11bc046803b013e 0x2742b8400b81ea) (w 0x126431c867f07b6 0x15dc1fd80f1004a 0x2c3af87a50e8e 0xec238809f00be))) (q (q (w 0x24c07a846f011a 0xec239809f00be 0x17c06480f508de 0x3d42398471013e) (w 0x2bda005c4670036 0xe0c054401b82f2 0x1ac2012c00b12fe 0x2c2ca405f84ae)) (q (w 0x2360058712810f 0x682049c00b11b5 0x18ec035864101be 0x5c40f78718813b) (w 0x5fc1ad821a813f 0x144c0998ab3106a 0x2c06f836b07e6 0x116c0488196817b)))))))) (q (q (q (q (q (q (q (w 0xd34059409188b2 0x2461b580910167 0x324205fc1050001 0x7040cf40c98016) (w 0x3865da8aa881b3 0x27ba05bc00b016d 0x1f5a076ca0d09ee 0x3d61fd82510c76)) (q (w 0x2462064c0c90001 0x8bc0ea41058422 0x4e41178a1e8243 0x15f209dc00b0442) (w 0x88409c822f0282 0x5fc00d41418016 0x192403c8baa8037 0x11441e5847f0692))) (q (q (w 0xfcc02880bd011e 0x8844de80df06d6 0x8dc14140bd8016 0x64c042824d0496) (w 0x17e40aa815900a6 0x4f412b40538b9e 0x18e42fc81f2810b 0x51600583f0827b)) (q (w 0xd3a0a3c00b091d 0x2c1ab414f8016 0x59e005844a82b3 0x111a0b4c00b089d) (w 0x2c22441718016 0x5e6005888282ef 0xa220c3c00b1189 0x2c15541978016)))) (q (q (q (w 0x6960058318833f 0x2dc20d5c00b0635 0x2c5b041b18016 0x71e0058c668373) (w 0x350a0e7c00b05e1 0x2c0e441d18016 0x3fe00580fe8393 0x230a0ecc00b0df9)) (q (w 0x2c62641db8016 0x7ce005839683df 0x4220fbc00b1bc9 0x2c6f141098016) (w 0x616005818483f7 0x11a0fec00b03f9 0x2c01040478016 0x1c600580708043))) (q (q (w 0x75a095c00b0255 0x2c08541d78016 0x7fe00582528217 0x9620dfc00b037d) (w 0x2c05442058016 0x16e005805a8153 0x23a103c00b0651 0x2c058408f8016)) (q (w 0x294c0c086b68017 0x8361cd81808163 0x20bfc17f1a6d 0x7ac0d9419d833a) (w 0x29605280008367 0x2050c0a10001 0x7ac48141e183c2 0x86e3238000842b))))) (q (q (q (q (w 0x210fc1eb0d01 0x7ac175422d97c6 0x9160f589f0846f 0x20edc1db0001) (w 0x7ac18040938126 0x5260a48000849f 0x2129cb770001 0x7ac03840218042)) (q (w 0x75e0eb800080e3 0x8fa0b6c16d0001 0x7ac08a423f83d6 0x1260248000822b) (w 0x2054c1eb0151 0x68c00042599b32 0x3160f580c48347 0x92000c1030001))) (q (q (w 0x12c33e402583d6 0x1a72025c4c90ae6 0x212081c4a51702 0x57c3d386bb172e) (w 0x2c7402f40858206 0x40e1cd817080bf 0xba0b8c39b02ed 0x21f4165402f8566)) (q (w 0x41c100411d823a 0xce4302850310da 0x13ec1a141079872 0x32f40e6807f06ce) (w 0x1bd408386e6839b 0xba0f5c6e10dd6 0xe04095402f856e 0x752054c33d0152)))) (q (q (q (w 0x8a415c412b8852 0x9be314834284bf 0x5260a682250291 0x34612c80a701a1) (w 0x522112c2850571 0x8c0538149814a 0x1a212cc0510262 0x163407f427b850e)) (q (w 0x126411082c504f6 0x40a07fc02304b2 0xb0c526807d061e 0x48c07a84510fb6) (w 0x15dc44b88730c7e 0x17242e585c700da 0x1f60788a0f19b6 0x22b426482c301d9))) (q (q (w 0x1d643a887470ea6 0x12a076c03b0eaa 0x1bc437c805d07f6 0x270a025c6f50dce) (w 0xc3c3af8199163a 0x1241fd81c9026e 0x12c03e80f10266 0xec011822901da)) (q (w 0x1d8c07881368093 0x1243a586eb0f82 0x12601d80230452 0x1144100815b02cd) (w 0x5ec44e863f08fe 0xe6c09c81d507e6 0x2fa025c4990186 0xfcc4e7817500f2)))))) (q (q (q (q (q (w 0x75418280f10586 0x1d2c37587b90f2e 0xe6c143804b183e 0x3fc01d80490186) (w 0x4c424c80230452 0x262024c22704b2 0x1e92025c279033a 0xfec37c87db01d2)) (q (w 0x1f601d817b115a 0x5f2024c0c90091 0x266140828b0292 0x122025c04b067d) (w 0x75c00040bf82da 0x50c0d183fb172e 0x2c406f89c481d3 0x2840eb80311af6))) (q (q (w 0xec0dc80a70736 0x28611481430346 0x129465f8b1d115d 0x406f815f0016) (w 0x28400181db161e 0x8c05f80c901da 0xec0a1800501d2 0x212000c0490346)) (q (w 0xb0c06487bd1002 0x1f043b188b10f2e 0x2fc000874b0f72 0x602481a30076) (w 0x2042c0bb04ad 0x49c1774001844e 0x29c0ed8b0f0252 0x12400081a30046)))) (q (q (q (w 0x894129811a8143 0x8c0a181d702de 0x12400084990142 0x13c0ed8d628143) (w 0x284010804b1296 0x562000c0490002 0x8609780a305a2 0x12622c8151191d)) (q (w 0x34417280a50041 0x14404c84990c96 0x860008049029a 0x342025c2210485) (w 0x3064543404f83c2 0x90c34181d90cc2 0xa04145817d08ba 0x13e24c8001009e))) (q (q (w 0x2662c8815b1799 0x1984050c45d0192 0xc0dc81310516 0xdb40008021009e) (w 0x13e14382b88043 0x21c10d81390142 0x1d52000c0210002 0x17c3b84021835e)) (q (w 0x2861b4874a80bf 0x2052c0cf02ed 0x223414740018126 0x2c606f89b28127) (w 0x17d444b807d0141 0x44c1ef40bf8076 0x5cc04f87028193 0x3460cc8aa8813f))))) (q (q (q (q (w 0x2bdc33381cb047d 0x9c414740e98a26 0x311444c825081eb 0x127458687c881ff) (w 0x2e440da41038936 0x18e031876c8227 0x1ada091c8051871 0x87a093cc0f062a)) (q (w 0x4be000805115c6 0x1aba064c2c30191 0x26cc6dd874b0086 0x1be405d87d8826f) (w 0x1aa437586df17fe 0x1d7c6d387688177 0x52635886e10e82 0x2ae37580ab0461))) (q (q (w 0x1d7c35881990669 0x9a43a3415b8ec6 0x6843aa41678d6e 0x311447985c90422) (w 0x1afa0b6c0010112 0x17d400082690192 0x1d42064c95d112e 0x3243a586af0086)) (q (w 0x10e0008c450b92 0x1ac43b4813d00bd 0x6c41178d7a80bf 0x1411486b90492) (w 0x17d407180c98046 0x1d043708aab0b92 0x4f600086b10ebe 0x4f401d808d02b5)))) (q (q (q (w 0x93209ec0010dc2 0x5240c98d7b04be 0x17d409e84990ed2 0x1ac455580e30b92) (w 0x437087410ebe 0x84408380ac827b 0x4044813b001a 0x8a40588028815b)) (q (w 0x2b46bd802300d6 0x24d2058c0010112 0x35c3674149837a 0x5243d0813b0f4a) (w 0x1e5c35b874701c6 0x2c600080b10f32 0x56e52188450ea9 0x5740b7cbd306b9))) (q (q (w 0x984046815a82bb 0x56e01d800102ba 0x143435781190eb1 0x2840b68a430906) (w 0x18fc0ad8d7b172e 0x171c11485f50bfa 0x4622801d0b92 0x2343d040a18076)) (q (w 0x28435b87470292 0x4f400080b1173a 0x1a408489f28143 0x2284064406985c2) (w 0x742058c001188a 0x80c05880df0442 0x4f405680a10932 0x4cc03440ad8052))))))) (q (q (q (q (q (q (w 0x59c07180c99b0e 0x2b435b8747181e 0x2b6050813d0002 0x10c00e8229026d) (w 0x2e7401d80010112 0x4262d781268087 0x2e74021874702ce 0x4f400080a1015a)) (q (w 0x7ac055800c8087 0x9a43738001011a 0x10c354813d0dbe 0x9a42d7824a8143) (w 0x5040e840ab8d52 0x126410180230d72 0x64c05580df015b 0x1b7c00080a10de2))) (q (q (w 0x2ea050c043027a 0x52437a868f011a 0x1b7c050803b173a 0xc4409e80430d52) (w 0xd405840438002 0x10c3a0875f0143 0x28605080288157 0x341368c0f0191)) (q (w 0x1d1c0b380350292 0x10c03280010142 0x8d417d40358156 0x26cc6478d7b0736) (w 0x8a422e8287112e 0x2cd4555801d0b92 0x43a0875f0d62 0xd45ce803b0086)))) (q (q (q (w 0xfcc0c2823c80cb 0x23f422e82ef0402 0x8a404489b304c2 0xbea050c001003a) (w 0x323c3ac839b00e6 0x1abc22e82871bae 0x742e488970142 0x24da039c001188a)) (q (w 0x1d1c0b3801d0452 0xec021806500e6 0x1a201ac035173a 0x212021c023050e) (w 0x1a3c37c808d17fe 0xec5ce81490dea 0x1aa400083110086 0x89c01a86e10dbe))) (q (q (w 0x3404e8074806b 0x1d8c3b8840b0ebe 0x35c36640438d62 0x23405680df00cb) (w 0x4846bd87710086 0x1d8c3a086b10eca 0x924130815c8087 0x192400e85f90452)) (q (w 0x1a635887630da2 0x1f6400e827d0c71 0x2343b48b1d0326 0x1d0400080690332) (w 0x1d8c021803b1bb6 0x20c06840698d62 0x17c04687710ec6 0x376c0348d7b0ee2))))) (q (q (q (q (w 0x1d0400080430076 0xaec19680c68087 0x754212823d019e 0x8f40ea40698272) (w 0x1ce09c845d0c3a 0x1a602180690069 0x12a02fc05f0075 0x36fc31a404b8286)) (q (w 0x1a4c4bb83db06ce 0x90c0b1830f0736 0x1db43af814304b6 0xec6ed84010002) (w 0x10c35880350096 0x17a03ac0690ee2 0x1dc403a808d0096 0x43a0804300d2))) (q (q (w 0x50c0f14043806a 0x1a622880c680bf 0x1da021c2270085 0x39c0a440759a72) (w 0x21635d874b0107 0x296c43681e51402 0x2a1c14784510c0a 0x9fc0dd83f31776)) (q (w 0x409c815d04c2 0x276090803b0086 0x186400f830f018d 0xc9c1de82f3048e) (w 0x70c31d860708a2 0x8441ea8363025a 0x181443685fd0d0e 0x211430188fb0206)))) (q (q (q (w 0x2860878148803f 0x2ae00086bb0e96 0x7c35b80a10e8d 0x10c01a84a90156) (w 0x3404e8d7b0002 0x7c69c8086803f 0x20c3a3401f8002 0x20e04282310d6e)) (q (w 0x1f943e480d70da9 0x1d543de86c3027e 0x7c01d8b970106 0x10c000809d1af6) (w 0xfcc53e8180803f 0x98413f839b0376 0x2dac01d815d0186 0x234021813b010e))) (q (q (w 0x39c0844083803e 0x20c35b874702ce 0x10c09d803b0002 0x7a041c01f011a) (w 0x15d41624085811a 0x126404ec0230d72 0x21601a80850143 0x2b600e82291a09)) (q (w 0x1afc058c19302a5 0x8a400080ad0d8e 0x214046803b003a 0x2b6021801f0106) (w 0x114444e820d03e5 0x22244ed85fd0aae 0x1d2c3ac808d051e 0x10c05687470d5e)))))) (q (q (q (q (q (w 0x2e5c01d8d7b003e 0x26200fc0850106 0xd40a1813908ba 0x10e00f8073003e) (w 0x90c01d80d90039 0x7c025845d04b6 0xc2039c0350286 0xac418f8b0f00ce)) (q (w 0x117412d81830866 0x1cc0a180490096 0x89c00f80350086 0x1da40798770803f) (w 0xd635887410eda 0x23cc05c827514a1 0x1bc435f83db0776 0x308c0c98d651066))) (q (q (w 0x27c01082490496 0x221444e880b0b7a 0x17f430085c7102a 0xd45ce8211108a) (w 0x1da010c03b1af6 0x2f43b140438a26 0x22c00d40498dc2 0x11440388159039e)) (q (w 0x21b4241847f06b6 0x12442280ab0c0a 0x40748513001a 0x35ec1b583f305b2) (w 0x24400f833d03fa 0x30400dc01f0086 0x102c33f85728093 0x1dc407180530992)))) (q (q (q (w 0x1ac43a087630ed2 0x7f46bd80010dc2 0x12e188801f067a 0x22140e880df0491) (w 0x17f411480290442 0x402588450046 0x7c19e81fd1af6 0x117405981ee8097)) (q (w 0x12402580230442 0x3400d84990406 0x6e00f833d03fa 0x6e00d85ef003d) (w 0x1dc2021c043003d 0x1ac43a0876300ca 0x12619e81fd0eca 0x114422f884503e1))) (q (q (w 0x5dc43685fd02b2 0x4cc2fb888500f2 0x273412489b305ba 0x7411480a7022e) (w 0x12e02885130002 0x1d543a581890eb1 0xc44000874d0d5e 0x1aa40a486f480cb)) (q (w 0x5642718b9080e7 0xb7458284bb03ce 0x144c028804b014e 0x194039801d803a) (w 0x45ce803b0092 0x7f400d80431af6 0x5fa024c01f067a 0x1c40ac81cf005a))))) (q (q (q (q (w 0x10421982cf15e6 0x12419980d308ba 0x7c00085130086 0x724062402d8036) (w 0x6ec01b83f3012a 0x10ec10a827f03a6 0xb44543845d03da 0x13c053887d023a)) (q (w 0x4e415c80c300a2 0x2bc5ce803b0002 0xcf40fe802d0932 0x24a020c01b003e) (w 0x8437a87551b3a 0xb40208d7b006a 0x7f400d803b0002 0x7a00dc01f067a))) (q (q (w 0x6e00d80218446 0xb61ad81c70d21 0x912020c843003d 0x40a18051019a) (w 0x30c11b802b0087 0x10424c80010272 0x29a024c01f0036 0x8c0a1805101ca)) (q (w 0x6c01a803b0097 0x12400f833d03fa 0x1d8a01ac0010082 0x376c36680d70d06) (w 0xd428782a70076 0x7f43a086b10eca 0x1243b8801f067a 0x2e5c4f28124806b)))) (q (q (q (w 0x92412183890bee 0x50c02180df0056 0xec01180050452 0x35ec00d80010096) (w 0xcf40fe80410092 0x16c1274065803e 0x50c0288043032e 0x86010806480b7)) (q (w 0x1d540258bd91019 0xd46bd801b0002 0x843ac80410ea2 0x7c19e81fd0092) (w 0x4002805a8043 0x10400d84990042 0x22405b401b803e 0x98403c89b2803f))) (q (q (w 0x70421d858106a2 0x3fc3b440218452 0x6b201ac75f0ee2 0x1d445dc8211176a) (w 0x1d2c3ac87550e8e 0x13242f440418e82 0x9ac61140498eda 0x16e47988610097)) (q (w 0x6c09c8cd702dd 0xc24181802080cb 0x75421582328043 0xea038c01b0186) (w 0x1ce06f80f105c2 0x1a00fc01f0001 0x98c282886d0b4a 0x24dc2d4860504ce))))))))) (q (q (q (q (q (q (q (w 0x2003c0f10522 0xb44010407580ea 0x21f4053842b150e 0x4e400d8051023a) (w 0x30c027807300ea 0x1c403284990572 0x5aa010c0650932 0x11410a8037154a)) (q (w 0xad421587cb05a2 0x1d1c028811d0056 0x13c08381e914be 0x6c00082b90186) (w 0x126406d874b0e82 0x19424c80710eaa 0x9840cd40218042 0x37408e842b0f96))) (q (q (w 0x8a40f4802b0c1a 0x30c028802f009e 0x1b8400d81eb0572 0x437881930932) (w 0x1b7c032868f0dea 0x1443af40218042 0x1ac11080f7003e 0x254349402f8036)) (q (w 0x283c41a820506e2 0xb243fd404581e2 0x954013861b0c7e 0x5dc36682e908a2) (w 0x1d7c1fd870304ba 0x69c089404f8266 0x45c55f8b050976 0x4cc43e804f033e)))) (q (q (q (w 0x1c1400b82dd008a 0x20943af851300a2 0xbc01d80f107f6 0x42548023000a) (w 0xbe3b1876d0ee2 0x267405380510aed 0x84406f8101003e 0x4006806b0442)) (q (w 0x15da022c2290036 0x8a4108899d1a56 0x5b2027c0f10046 0x402787a100da) (w 0x1c36c404f81e2 0x84403c81b506b6 0x1b43e887211426 0x740bf891704d6))) (q (q (w 0x3c4027851300a2 0x1400080450076 0xea003c0230452 0x267406f80f100d6) (w 0x1c3de88b10422 0xbc00080230452 0x204c07040078042 0xb200ec7550422)) (q (w 0x5fc4098aa91092 0x144c3aa8211000a 0xa401d801d00a2 0xa445680010eb2) (w 0x1c010874b0e82 0x76108899c800f 0x1a016c5771b79 0xa1c0394007811a))))) (q (q (q (q (w 0x8a40008055005f 0x3dc4788704808b 0x64c022875f00a2 0x88400d80010ed2) (w 0x15dc607819a808b 0x26ca00fc001003e 0x12e04480550096 0xd5404785890a71)) (q (w 0x2c940998209098e 0x26cc4e6899d110e 0x12c2bb8c0f0f4a 0xb142ab82030002) (w 0xbc24c80cb0452 0xdfa017c4990196 0x7c40087c11162 0x155c110802f001a))) (q (q (w 0x32c0228229058a 0x4010849900ae 0x434053400d800e 0x884065800d00a2) (w 0x3600384990036 0x9042d58255141d 0xb0419285f70432 0x2aa412680170772)) (q (w 0x1c1459783dd004e 0x14431c86490452 0x64c0298023000a 0x1dc43b4803507f6) (w 0x438187650ec6 0x1e9200bc0f10622 0x8a40258c0f02a6 0x7e07880010046)))) (q (q (q (w 0x308c12688851875 0x8a407880010fca 0x6dc0b840278046 0x84431b886d165e) (w 0x336c4ce85f70266 0x9c13583fb1486 0x8c11480f10002 0x6fc104805a804f)) (q (w 0x13a41688047171a 0x65c08d832b0696 0x8c05380270a1e 0x14407880010932) (w 0x67c02387bc804f 0x8a4053887d0336 0x361c011869d0266 0x9c58c88b1188e))) (q (q (w 0x3c400b801f00a2 0x1c000800d0076 0x29f403e400d8042 0x17f407a8194802f) (w 0x1b6c2e3820b0626 0x1d3409981571012 0x19c0308ce4803f 0x9e0dc81ab02d2)) (q (w 0xd94348801f06a6 0x5c1cd81ff06b6 0x2ee43a987410036 0x3fc07580410586) (w 0x843ac874b0e8e 0xec00080070ea2 0x7e011800d0052 0xd1c10580590329)))))) (q (q (q (q (q (w 0x1724311888b02ae 0xb0c03e80bf0c72 0xc4c088402f8076 0x9a01ac6db10b2) (w 0x1a441a980350266 0xe6c0ff835b06ca 0x7c13881df005e 0x1d3437f801b031e)) (q (w 0x1045dc87530e82 0x3fc07580ef0586 0x843ac874b0e8e 0xec00080070ea2) (w 0x8c114800d0052 0x7dc2c480d4803f 0x131c1a983550a72 0x5c41686910736))) (q (q (w 0x1d643a587410c3e 0x1d443a382c3115a 0xec0108041032e 0x1264000800d0052) (w 0x5e00f8023000e 0x189c25984fd068d 0x7d42f185e712ba 0x5c139827103be)) (q (w 0x1d4c3a0874d003e 0x3ac07782c31772 0x1d643a5874701fe 0x400387510042) (w 0x5e00680290076 0x4cc168887d033d 0xe6c01589a5006e 0x40058c38803f)))) (q (q (q (w 0x202c1b082e28017 0x2c09981550b92 0x71450280b48017 0xf400081b30022) (w 0x7c00540118036 0x10b406e8a708017 0x35200fc01b02a2 0x69418b80a30296)) (q (w 0x37c01b82d1003e 0x2a9401e80110016 0x2b2c130835b0d22 0x4264880d0456) (w 0x1d643a584990036 0xa4456803b0ea2 0x14401180a7000a 0x2c11187548017))) (q (q (w 0x340108741000e 0x37c00e4007802e 0x4046806b0dea 0x23437a400b8dbe) (w 0xfec00086e70462 0x202c5a584c2801b 0x21140cd86010316 0x4411186f48023)) (q (w 0x144c028860d05ba 0x4005803b001a 0x1bc2005c2290dbe 0x14114800b0162) (w 0x1b8436f80010046 0x1c37586f900ba 0x6a003c2270042 0x81c0a3400b8256))))) (q (q (q (q (w 0x117400d84170122 0x186c16489d2801b 0x148462e81350ad6 0x23ec1b7836703be) (w 0x9940c884f903ba 0x32a42e5818d09ae 0x3c44f48b3119b2 0x1db43f8800d0076)) (q (w 0x1b343b8808d00f6 0x1d943a0876b0d26 0x8c11480010e06 0x2c254801b02ca) (w 0xd9c1374011800e 0x1a443a3888b061e 0x13c3aa87f104b6 0x234c0468b25050e))) (q (q (w 0x8c000800d0076 0x1c005801b02ca 0x42c0a3400d8022 0x6c20b82210066) (w 0x44040803a8023 0x11740cb819300f6 0x43a087690d26 0x6c0b280230452)) (q (w 0x5e003800d0932 0xb401f89e1055d 0x8a400080f10096 0x5c00d81650046) (w 0x12640cb80110076 0x1c22e800b001a 0x16cc27c81048023 0xa1c052401d8002)))) (q (q (q (w 0xabc213861d0382 0x19b400e87550306 0x26843ac8751042e 0x2c00887530d22) (w 0x8c000845d032e 0x3424c801b02ca 0x1bd2006c017000e 0x234c04686e7039a)) (q (w 0x1bc440a868711f6 0x24a40c985fd0c06 0x2c10786f910d6 0x1b7c37981650d16) (w 0x8c114800d0dc2 0x89c003801b0002 0x12041878068800f 0x48c31486490072))) (q (q (w 0x3607c80cc8017 0x3443af89770c15 0x1a4c01d812f06e2 0x57c07e80f90fe2) (w 0x1db403181430062 0x43b1876b0ee2 0x4600280070036 0x5e00d80fd0471)) (q (w 0x19b43dd8a630071 0x844091800b0c52 0x1bc06f899c8017 0x1e403f80310d22) (w 0x84401182290016 0x1d1c6938aa88017 0x2c3cb86990f4a 0x6c000815f094a))))))) (q (q (q (q (q (w 0x5c01d80650022 0x641494017800e 0x1e840af87f10d46 0x1b43de87c90daa) (w 0x6c08f8001002e 0x4600380650022 0x4402180f9025d 0x14003801b0286)) (q (w 0x341274005811a 0x57c00d400d80a2 0x50c0064011800e 0x34e4006c01b0002) (w 0x14003800100ee 0x1d7c0c98048802f 0x663a087690ee2 0x2c3d28c0f10d5))) (q (q (w 0xec08a81a901da 0x64011809d0452 0x1424c8007094a 0x400b80110fe2) (w 0x1c2005c007001a 0x5e002800b0932 0x6600380050141 0x1dc41b288d515d5)) (q (w 0x1d8c3b486930ebe 0x1a9c6c98152803b 0x6401d801d0d22 0x40028011002e) (w 0xc3200fc0230452 0x19c1738c9d0252 0x67c18f804d0006 0x164430e85290a4e)))) (q (q (q (w 0xe2406381c10236 0xe0a180230036 0xfec4428c230499 0x34a44ca85fd115a) (w 0x8a400080df0076 0x8600184510046 0x265446883fb1845 0x4010803100f2)) (q (w 0xe00184510076 0x1d2c3e08b1910d5 0x21c00f820f0006 0xec00e800b000e) (w 0x1400880170032 0x3401182290002 0x1c00d8161000e 0x407d805e8003))) (q (q (w 0xa94000c01b000e 0x1600480008007 0x2003c2a30001 0x3c0004009853e) (w 0x3615080008017 0x37c07881450ef1 0x1d1409984510476 0x1df4113816902f2)) (q (w 0x340008009000e 0x1dd43be8363001f 0x2c00086e50c26 0x2008c013000a) (w 0x26e4008801784ee 0x872008c007001a 0x55c2e3863f1406 0x5a40bc813308a2))))) (q (q (q (q (w 0x400487790efa 0x273200cc007001a 0x6400dc0f11262 0x8a411387450186) (w 0x1b940b481330046 0xc00680070002 0x26c1168014803b 0x1b9400e887700f2)) (q (w 0x11440b481330eea 0x4413b877d02f2 0x1c00280010262 0x340b48143001a) (w 0x143c0124011800e 0x1b9200ec0110002 0x29e200cc0010032 0x144c0fd83f3082e))) (q (q (w 0x1de400c80a9012e 0x140058013003a 0x6a005c0110002 0x5a406182290266) (w 0x410987450046 0x4400680070006 0x400586e50007 0x20d409981f88017)) (q (w 0x7ec0c383f301be 0xc000800d0ef2 0x1ec00a83810efa 0x2c03c835106b6) (w 0x4400280010dca 0x26e2001c00d0012 0xa002c007001a 0xe003800d1372)))) (q (w 0xe001814d0021 0x340088009029d 0x1b9400040038006 0xd6c0014001800a) (w 0xc00b800e8007 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h55 h59 h61 h80 h93 h94 h95 h109 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577763 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1177 u95 95),Z2233,Z3616⟩,⟨Z314,(R (R Z1443 u90 90) u96 96),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3866⟩,⟨Z547,(R u98 Z1836 98),(R u61 Z2720 61),Z3984⟩,⟨(R u18 Z891 18),Z2046,(R (R Z3120 u123 123) u128 128),Z4091⟩⟩,⟨⟨(R u1 Z102 1),Z1215,Z2262,Z3680⟩,⟨Z343,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2577 82) 98),(R Z3913 u117 117)⟩,⟨(R Z588 u16 16),Z1905,(R (R Z2881 u55 55) u64 64),Z4013⟩,⟨Z950,(R Z2089 u45 45),Z3325,Z4110⟩⟩,⟨⟨Z174,Z1341,(R u109 Z2315 109),Z3760⟩,⟨(R u1 Z423 1),Z1754,(R Z2644 u123 123),(R Z3935 u117 117)⟩,⟨(R u109 Z659 109),(R (R Z1979 u47 47) u55 55),(R u61 Z2929 61),(R Z4035 u96 96)⟩,⟨(R u18 Z983 18),(R u34 Z2134 34),Z3439,Z4139⟩⟩,⟨⟨(R u65 Z227 65),Z1394,(R u126 (R u109 Z2363 109) 126),Z3823⟩,⟨Z513,Z1794,Z2682,(R Z3966 u96 96)⟩,⟨(R u80 Z810 80),Z2016,Z2994,(R Z4068 u96 96)⟩,⟨(R u93 Z1063 93),Z2200,Z3536,(R Z4160 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,Z2241,Z3620⟩,⟨Z320,(R u94 (R u93 Z1481 93) 94),Z2466,Z3895⟩,⟨Z554,(R u98 Z1840 98),(R u126 Z2793 126),Z3992⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2053,(R u126 Z3220 126),Z4095⟩⟩,⟨⟨(R u65 Z118 65),Z1235,Z2268,Z3688⟩,⟨Z347,(R u34 (R Z1729 u2 2) 34),Z2594,Z3919⟩,⟨(R u80 Z598 80),(R u98 Z1932 98),Z2888,Z4020⟩,⟨Z960,(R u109 Z2097 109),Z3335,Z4116⟩⟩,⟨⟨Z185,(R (R Z1364 u31 31) u59 59),(R (R u109 Z2325 109) u125 125),Z3764⟩,⟨(R u65 Z441 65),Z1769,Z2652,(R Z3943 u78 78)⟩,⟨Z676,Z1987,Z2948,Z4039⟩,⟨(R u82 Z999 82),(R u98 Z2151 98),Z3463,Z4145⟩⟩,⟨⟨(R u65 Z237 65),Z1400,(R u127 Z2414 127),Z3830⟩,⟨Z524,Z1799,Z2692,Z3970⟩,⟨(R (R u80 (R Z826 u78 78) 80) u96 96),Z2025,Z3071,(R Z4073 u96 96)⟩,⟨(R u18 Z1089 18),(R Z2217 u123 123),Z3543,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,Z2253,Z3637⟩,⟨Z331,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z2488,Z3901⟩,⟨Z558,Z1855,(R u127 Z2841 127),Z4000⟩,⟨Z934,Z2057,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4099⟩⟩,⟨⟨(R u65 Z128 65),Z1277,Z2272,Z3716⟩,⟨(R Z377 u16 16),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),(R Z3925 u96 96)⟩,⟨Z615,(R u98 Z1942 98),(R Z2906 u128 128),Z4025⟩,⟨Z964,(R u109 Z2109 109),Z3351,Z4120⟩⟩,⟨⟨Z194,Z1370,Z2329,Z3789⟩,⟨(R u65 Z449 65),Z1779,Z2664,(R Z3950 u78 78)⟩,⟨Z735,Z2006,(R (R Z2961 u123 123) u125 125),Z4044⟩,⟨(R u82 Z1009 82),(R u98 Z2161 98),Z3488,Z4149⟩⟩,⟨⟨Z255,Z1407,(R u127 (R u109 Z2422 109) 127),Z3848⟩,⟨Z531,(R u34 Z1811 34),Z2697,Z3975⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,(R (R Z3094 u59 59) u64 64),(R Z4077 u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2222 u123 123),Z3566,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1199,Z2257,Z3644⟩,⟨Z335,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨Z562,Z1882,(R Z2855 u117 117),Z4009⟩,⟨Z940,Z2062,Z3318,Z4106⟩⟩,⟨⟨Z141,(R u18 Z1297 18),(R u109 Z2303 109),Z3724⟩,⟨(R u1 Z411 1),(R u98 Z1742 98),Z2633,Z3929⟩,⟨(R (R Z643 u29 29) u45 45),(R u98 Z1950 98),(R Z2911 u128 128),(R Z4029 u117 117)⟩,⟨Z969,(R u34 Z2122 34),Z3399,Z4135⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1389 u95 95) u123 123),(R u109 Z2356 109),Z3799⟩,⟨Z472,Z1789,Z2678,(R Z3959 u78 78)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2010,Z2968,Z4048⟩,⟨Z1021,(R (R Z2191 u47 47) u59 59),Z3496,Z4155⟩⟩,⟨⟨Z300,Z1429,(R u127 Z2428 127),Z3860⟩,⟨Z543,(R u98 Z1826 98),(R u61 Z2709 61),Z3979⟩,⟨(R u82 (R u65 Z859 65) 82),Z2042,Z3113,Z4082⟩,⟨Z1158,Z2228,Z3579,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1179 u95 95),Z2235,Z3617⟩,⟨Z315,(R (R Z1446 u90 90) u96 96),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3868⟩,⟨Z548,(R u98 Z1837 98),Z2753,(R Z3987 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2047,(R (R Z3122 u123 123) u128 128),Z4092⟩⟩,⟨⟨(R u1 Z103 1),Z1218,Z2265,Z3683⟩,⟨Z344,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨(R Z590 u16 16),(R u34 Z1910 34),(R (R Z2883 u55 55) u64 64),Z4014⟩,⟨Z951,(R u109 Z2091 109),Z3327,Z4111⟩⟩,⟨⟨Z175,Z1349,(R u109 Z2317 109),Z3761⟩,⟨(R u1 Z424 1),Z1763,(R Z2645 u123 123),Z3936⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z1982 u47 47) u55 55),(R u61 Z2931 61),Z4036⟩,⟨(R u18 Z985 18),(R u34 Z2137 34),Z3449,Z4142⟩⟩,⟨⟨(R u65 Z231 65),Z1395,(R u126 Z2367 126),Z3826⟩,⟨Z518,Z1795,Z2683,Z3967⟩,⟨(R u80 Z812 80),Z2019,(R u126 Z2997 126),(R Z4070 u96 96)⟩,⟨(R (R Z1072 u86 86) u117 117),Z2203,Z3539,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1184,Z2242,Z3632⟩,⟨Z328,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u80 Z2468 80),Z3897⟩,⟨Z555,(R u98 Z1841 98),(R (R Z2802 u86 86) u117 117),Z3994⟩,⟨Z917,Z2054,(R u126 (R u94 Z3221 94) 126),Z4096⟩⟩,⟨⟨(R u65 Z125 65),(R Z1260 u29 29),Z2269,Z3697⟩,⟨Z348,(R u98 Z1730 98),Z2604,Z3921⟩,⟨Z600,(R u98 Z1936 98),Z2889,Z4021⟩,⟨Z961,(R u109 Z2102 109),Z3337,Z4117⟩⟩,⟨⟨Z186,(R (R Z1366 u31 31) u59 59),(R (R u109 Z2326 109) u125 125),Z3773⟩,⟨(R u65 Z443 65),Z1770,Z2653,(R Z3944 u78 78)⟩,⟨Z678,Z2000,Z2958,Z4041⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3464,Z4146⟩⟩,⟨⟨(R u65 Z238 65),Z1401,(R u127 Z2416 127),Z3831⟩,⟨Z525,(R u34 Z1800 34),Z2693,Z3972⟩,⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z2026,Z3091,(R (R Z4074 u96 96) u117 117)⟩,⟨Z1129,Z2218,Z3559,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1192,Z2254,Z3639⟩,⟨Z332,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2513,(R Z3903 u96 96)⟩,⟨Z559,Z1868,(R u127 Z2849 127),Z4006⟩,⟨Z935,Z2058,(R u127 Z3260 127),Z4100⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1280 93),Z2273,Z3719⟩,⟨(R Z378 u16 16),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3926⟩,⟨Z618,(R u98 Z1943 98),(R Z2907 u128 128),Z4026⟩,⟨Z965,Z2114,Z3357,Z4121⟩⟩,⟨⟨(R u1 Z205 1),Z1375,Z2342,Z3791⟩,⟨(R u65 Z450 65),Z1780,Z2665,(R (R Z3956 u78 78) u117 117)⟩,⟨(R (R Z746 u16 16) u47 47),Z2007,(R Z2963 u125 125),(R Z4045 u117 117)⟩,⟨(R u82 Z1010 82),(R u98 Z2163 98),Z3489,Z4150⟩⟩,⟨⟨Z262,Z1412,(R u127 (R u109 Z2424 109) 127),Z3849⟩,⟨Z539,(R u34 Z1813 34),Z2699,(R Z3976 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2039,(R (R Z3096 u59 59) u64 64),Z4079⟩,⟨(R (R Z1154 u31 31) u55 55),Z2223,Z3572,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1200,Z2258,Z3651⟩,⟨Z340,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨Z563,(R u109 Z1887 109),Z2859,Z4010⟩,⟨Z941,Z2064,Z3319,Z4107⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1303 18),(R u109 Z2307 109),Z3745⟩,⟨(R u1 Z414 1),(R u98 (R Z1745 u66 66) 98),(R Z2641 u123 123),Z3931⟩,⟨(R u93 Z656 93),Z1955,Z2912,Z4030⟩,⟨Z970,(R u34 Z2125 34),Z3420,(R Z4136 u117 117)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1390 u95 95) u123 123),(R u109 Z2357 109),Z3800⟩,⟨(R Z483 u2 2),Z1790,Z2679,Z3962⟩,⟨(R u80 Z755 80),Z2011,Z2969,(R Z4065 u96 96)⟩,⟨Z1023,(R (R Z2193 u47 47) u59 59),Z3500,Z4156⟩⟩,⟨⟨Z308,Z1430,Z2435,Z3861⟩,⟨Z544,(R u98 Z1827 98),Z2710,Z3981⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,Z3117,Z4085⟩,⟨Z1159,Z2229,Z3613,Z1159⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1180 u95 95),Z2236,Z3618⟩,⟨Z317,(R u94 (R u93 Z1478 93) 94),(R (R Z2461 u16 16) u64 64),Z3875⟩,⟨Z550,(R u98 Z1838 98),Z2757,(R Z3988 u96 96)⟩,⟨(R u82 Z901 82),Z2051,(R Z3123 u128 128),(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z116 65),Z1227,Z2266,Z3684⟩,⟨Z345,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R u80 Z596 80),(R u34 Z1916 34),(R (R Z2884 u55 55) u64 64),Z4017⟩,⟨Z952,Z2093,Z3328,Z4112⟩⟩,⟨⟨Z176,Z1355,(R u109 Z2320 109),Z3762⟩,⟨(R u1 Z426 1),Z1764,(R Z2646 u123 123),Z3937⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z1983 u47 47) u55 55),Z2946,Z4037⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),Z3452,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1398,(R u126 Z2369 126),Z3828⟩,⟨Z519,Z1796,Z2690,Z3968⟩,⟨(R u80 Z821 80),Z2020,(R u126 Z3003 126),(R Z4071 u96 96)⟩,⟨(R u18 Z1082 18),Z2205,Z3540,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1187,Z2250,Z3633⟩,⟨Z329,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2472,Z3899⟩,⟨Z556,Z1850,(R u127 Z2837 127),Z3995⟩,⟨Z922,Z2055,(R u126 (R u94 Z3222 94) 126),Z4097⟩⟩,⟨⟨(R u65 Z126 65),(R u93 Z1273 93),Z2270,Z3703⟩,⟨Z350,(R u98 Z1731 98),(R (R Z2615 u55 55) u59 59),Z3922⟩,⟨(R u80 Z609 80),(R u98 Z1937 98),Z2897,Z4022⟩,⟨Z962,(R u109 Z2103 109),Z3339,Z4118⟩⟩,⟨⟨Z187,(R (R Z1367 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3784⟩,⟨(R u65 Z446 65),Z1777,Z2655,(R (R Z3946 u78 78) u96 96)⟩,⟨(R (R Z692 u16 16) u30 30),Z2002,(R (R Z2959 u123 123) u125 125),Z4042⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3465,Z4147⟩⟩,⟨⟨(R u65 Z239 65),Z1403,(R u127 Z2418 127),Z3832⟩,⟨Z529,(R u34 Z1802 34),Z2694,Z3973⟩,⟨(R (R u80 Z828 80) u96 96),Z2028,(R (R Z3092 u59 59) u64 64),(R Z4075 u96 96)⟩,⟨Z1135,(R Z2219 u123 123),Z3560,Z1135⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1196,Z2255,Z3641⟩,⟨Z333,Z1659,(R Z2537 u117 117),Z3904⟩,⟨Z560,(R Z1877 u45 45),(R u127 Z2850 127),(R Z4007 u117 117)⟩,⟨Z936,Z2060,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4103⟩⟩,⟨⟨(R u65 Z130 65),(R Z1285 u90 90),Z2274,Z3721⟩,⟨Z402,(R u98 Z1737 98),Z2621,Z3927⟩,⟨Z619,(R u98 Z1944 98),(R Z2909 u128 128),Z4027⟩,⟨Z966,Z2117,Z3359,Z4122⟩⟩,⟨⟨(R u1 Z207 1),Z1381,Z2344,Z3792⟩,⟨(R u65 Z452 65),Z1781,Z2670,(R Z3957 u78 78)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2008,(R (R Z2964 u123 123) u125 125),Z4046⟩,⟨(R u82 Z1011 82),Z2170,Z3493,(R Z4153 u117 117)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),Z1413,(R u127 Z2425 127),Z3854⟩,⟨Z541,(R u34 Z1814 34),(R u61 Z2705 61),Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),Z2040,Z3111,Z4080⟩,⟨(R (R Z1155 u31 31) u55 55),Z2224,Z3575,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1202,Z2259,Z3661⟩,⟨Z341,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z564,(R u109 Z1893 109),Z2878,Z4011⟩,⟨Z948,Z2067,Z3323,Z4108⟩⟩,⟨⟨Z172,(R u18 Z1308 18),(R u109 Z2309 109),Z3756⟩,⟨(R u1 Z417 1),Z1746,(R Z2642 u123 123),Z3933⟩,⟨(R u109 Z657 109),Z1958,(R u61 Z2918 61),Z4031⟩,⟨(R u18 Z973 18),(R u34 Z2128 34),Z3434,Z4137⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1392 u95 95) u123 123),(R u126 (R u109 Z2358 109) 126),Z3813⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z1791,Z2680,Z3963⟩,⟨(R Z776 u95 95),Z2013,(R Z2990 u62 62),(R Z4066 u96 96)⟩,⟨Z1027,(R (R Z2195 u47 47) u59 59),Z3505,(R Z4158 u117 117)⟩⟩,⟨⟨Z309,Z1440,(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨Z545,(R u98 Z1828 98),(R u61 Z2717 61),Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),Z2044,(R (R Z3118 u123 123) u128 128),Z4086⟩,⟨Z1171,Z2230,Z3614,Z1171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1181 u95 95),Z2240,Z3619⟩,⟨Z318,(R u94 (R u93 Z1479 93) 94),Z2462,Z3881⟩,⟨Z551,(R u98 Z1839 98),(R Z2778 u62 62),Z3991⟩,⟨(R u82 Z909 82),Z2052,(R u63 (R u61 Z3135 61) 63),(R Z4094 u117 117)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1229 u86 86) u96 96),Z2267,Z3686⟩,⟨Z346,(R u34 Z1723 34),(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨(R u80 Z597 80),(R u34 Z1922 34),Z2886,(R Z4019 u96 96)⟩,⟨Z953,(R u109 Z2096 109),Z3333,Z4115⟩⟩,⟨⟨Z184,(R (R Z1363 u31 31) u59 59),(R (R u109 Z2323 109) u125 125),Z3763⟩,⟨(R u65 Z440 65),Z1768,Z2647,Z3938⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z1984 u47 47) u55 55),Z2947,Z4038⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),Z3460,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1399,(R u127 (R u109 Z2411 109) 127),Z3829⟩,⟨Z522,Z1798,Z2691,Z3969⟩,⟨(R (R u80 (R Z824 u78 78) 80) u96 96),Z2021,(R Z3015 u90 90),(R Z4072 u96 96)⟩,⟨(R u18 Z1083 18),Z2211,Z3542,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1190,Z2252,Z3635⟩,⟨Z330,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R Z2482 u128 128),Z3900⟩,⟨Z557,Z1852,(R u127 Z2840 127),Z3996⟩,⟨Z924,Z2056,(R u126 (R u94 Z3223 94) 126),Z4098⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1274 93),Z2271,Z3706⟩,⟨Z351,(R u98 Z1732 98),(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨(R u80 Z610 80),(R u98 Z1938 98),Z2901,Z4023⟩,⟨Z963,Z2106,Z3341,(R Z4119 u117 117)⟩⟩,⟨⟨(R Z189 u66 66),Z1369,(R (R u109 Z2328 109) u125 125),Z3787⟩,⟨(R u65 Z447 65),Z1778,Z2656,(R Z3949 u78 78)⟩,⟨Z724,Z2005,(R (R Z2960 u123 123) u125 125),Z4043⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),Z3467,Z4148⟩⟩,⟨⟨Z244,Z1404,(R u127 (R u109 Z2420 109) 127),Z3847⟩,⟨Z530,(R u34 Z1803 34),Z2696,Z3974⟩,⟨(R (R u80 (R Z829 u78 78) 80) u96 96),Z2030,(R (R Z3093 u59 59) u64 64),(R Z4076 u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2221 u123 123),Z3561,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1197,Z2256,Z3642⟩,⟨Z334,(R u34 (R u1 Z1663 1) 34),(R Z2539 u117 117),Z3905⟩,⟨Z561,(R u109 Z1880 109),(R u127 Z2852 127),(R Z4008 u117 117)⟩,⟨Z937,Z2061,Z3317,Z4105⟩⟩,⟨⟨Z139,(R u18 Z1290 18),Z2275,Z3722⟩,⟨Z406,(R u98 Z1739 98),Z2632,Z3928⟩,⟨Z620,(R u98 Z1948 98),(R Z2910 u128 128),Z4028⟩,⟨Z967,(R u34 Z2119 34),Z3395,Z4134⟩⟩,⟨⟨(R u1 Z211 1),(R Z1388 u95 95),(R (R Z2354 u45 45) u62 62),Z3794⟩,⟨Z471,Z1782,Z2671,(R Z3958 u78 78)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2009,Z2965,Z4047⟩,⟨(R u82 Z1012 82),Z2179,Z3495,Z4154⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z1428,(R u127 Z2427 127),Z3858⟩,⟨Z542,(R u34 Z1815 34),(R u61 Z2708 61),Z3978⟩,⟨(R u18 (R u1 Z840 1) 18),Z2041,Z3112,Z4081⟩,⟨Z1156,Z2226,Z3578,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,Z2261,Z3670⟩,⟨Z342,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z565,(R Z1901 u117 117),(R (R Z2880 u55 55) u64 64),Z4012⟩,⟨Z949,Z2080,Z3324,(R Z4109 u117 117)⟩⟩,⟨⟨Z173,(R Z1311 u30 30),(R u109 Z2311 109),Z3758⟩,⟨(R u1 Z421 1),Z1751,Z2643,Z3934⟩,⟨(R u93 Z658 93),Z1965,(R u61 Z2919 61),Z4032⟩,⟨(R u18 Z981 18),(R u34 Z2131 34),Z3437,Z4138⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1393 u95 95) u123 123),(R u126 (R u109 Z2361 109) 126),Z3817⟩,⟨Z512,Z1792,Z2681,Z3964⟩,⟨(R u80 Z808 80),Z2014,(R u126 Z2992 126),(R Z4067 u96 96)⟩,⟨Z1039,(R (R Z2196 u47 47) u59 59),Z3506,(R Z4159 u117 117)⟩⟩,⟨⟨Z310,(R (R Z1441 u90 90) u96 96),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3864⟩,⟨Z546,(R u98 Z1829 98),(R u61 Z2718 61),Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),Z2045,(R (R Z3119 u123 123) u128 128),Z4090⟩,⟨(R Z1176 u95 95),Z2231,Z3615,(R Z1176 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

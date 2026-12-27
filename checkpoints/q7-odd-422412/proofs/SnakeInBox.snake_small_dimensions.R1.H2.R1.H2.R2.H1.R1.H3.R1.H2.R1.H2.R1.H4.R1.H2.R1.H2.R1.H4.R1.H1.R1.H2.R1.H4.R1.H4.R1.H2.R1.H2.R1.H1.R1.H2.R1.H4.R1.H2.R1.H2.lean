import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030833297) (lf 133606435250403) (lf 95667712540696)) (node (lf 14161240211) (lf 12550758555) (lf 876647) (lf 105564793733166)) (node (lf 103914386186389) (lf 1646791) (lf 139104597410012) (lf 136355146301546)) (node (lf 1035920284480454790) (lf 14832803989) (lf 3359067) (lf 1035920284480454790))) (node (node (lf 13356032135) (lf 1482805) (lf 127558852821158) (lf 102265050841116)) (node (lf 10671562903) (lf 139100906021021) (lf 1666395641519685682) (lf 16107044918)) (node (lf 2214846493) (lf 15772377291) (lf 3383707) (lf 2214846493)) (node (lf 90068884478223274941366282) (lf 16711885013) (lf 3211625) (lf 90068884478223274941366282))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 1117020816129196200) (lf 10603749406)) (node (lf 7969822190145161576596) (lf 105565599940766) (lf 136905641320629) (lf 12885729344)) (node (lf 106113677893785) (lf 1654982) (lf 3309861) (lf 106113677893785)) (node (lf 11611234445) (lf 990912328639266970) (lf 3424633) (lf 11611234445))) (node (node (lf 11879456905) (lf 106115288703129) (lf 1941613) (lf 14630469667)) (node (lf 120407194837147) (lf 1679561) (lf 136905641238745) (lf 133055537627226)) (node (lf 1482915) (lf 16309248211) (lf 3440955) (lf 1482915)) (node (lf 1450033) (lf 121510733389981) (lf 10939924496) (lf 1450033)))) (node (node (node (lf 1204363) (lf 132504104607889) (lf 827491) (lf 10201096216)) (node (lf 86321931657363) (lf 35738222026797) (lf 1974385) (lf 128654538260526)) (node (lf 8117288054694580748428) (lf 1908937) (lf 1139544861982818492) (lf 138554572243056)) (node (lf 3288670217) (lf 14564352151) (lf 3539291) (lf 3288670217))) (node (node (lf 92919001391241) (lf 4094074901) (lf 66527500755017) (lf 126454307012636)) (node (lf 711652314142883974) (lf 139101174472877) (lf 134156727894226) (lf 105565599039546)) (node (lf 4362346527) (lf 1053962173263995018) (lf 3424537) (lf 4362346527)) (node (lf 129204361715851) (lf 16711884953) (lf 3162479) (lf 129204361715851))) (node (node (lf 86321394720907) (lf 1515577) (lf 7315742763) (lf 128653464518686)) (node (lf 32437673631771) (lf 1441187618913386528) (lf 139104933028053) (lf 133053792796736)) (node (lf 1335331) (lf 1646737) (lf 3326251) (lf 1335331)) (node (lf 15906349229) (lf 1810525) (lf 3187075) (lf 15906349229))) (node (node (lf 1812111379) (lf 136902151184553) (lf 132507057873069) (lf 15704342563)) (node (lf 120407060603019) (lf 1630279) (lf 136905573990584) (lf 15704342629)) (node (lf 98967590600866) (lf 1089990970819895442) (lf 3375425) (lf 98967590600866)) (node (lf 62126769446957) (lf 995415378645057692) (lf 105562780467216) (lf 62126769446957)))) (node (node (node (lf 73735) (lf 32439284424723) (lf 1892455) (lf 131951596797976)) (node (lf 1237015) (lf 68723570860077) (lf 16175177961) (lf 138550143057966)) (node (lf 8117414157133615890572) (lf 1663051) (lf 3227907) (lf 8117414157133615890572)) (node (lf 12416524455) (lf 118761350283414) (lf 3440993) (lf 12416524455))) (node (node (lf 2885787659) (lf 16443154611) (lf 136905372803303) (lf 136349911810076)) (node (lf 84122774184073) (lf 7084401006900703232156) (lf 133605831098546) (lf 126456320278586)) (node (lf 4362346525) (lf 1679563) (lf 3408159) (lf 4362346525)) (node (lf 3288703019) (lf 1794139) (lf 3391859) (lf 3288703019))) (node (node (lf 918828892453707914) (lf 35737953558553) (lf 130307900334251) (lf 138549069316126)) (node (lf 50029859659795) (lf 12953526449) (lf 1117027414004367540) (lf 15435874371)) (node (lf 811043) (lf 131955087179920) (lf 3309875) (lf 811043)) (node (lf 401455) (lf 6241869853) (lf 3416479) (lf 401455))) (node (node (lf 5570453523) (lf 1414163272303001642) (lf 139104396091597) (lf 16241279011)) (node (lf 120409073868939) (lf 13490512007) (lf 1711436585663037532) (lf 16912449637)) (node (lf 30239724199943) (lf 14564368595) (lf 3522881) (lf 30239724199943)) (node (lf 91882494582086001678942224) (lf 6241853473) (lf 128652524994576) (lf 91882494582086001678942224)))) (node (node (node (lf 10134560903) (lf 133603213615283) (lf 6913024039) (lf 86871887822876)) (node (lf 30238650327047) (lf 68723839311901) (lf 1990771) (lf 14630469686)) (node (lf 10671579287) (lf 15772262603) (lf 3350935) (lf 10671579287)) (node (lf 15637881001) (lf 14094483606) (lf 3162467) (lf 15637881001))) (node (node (lf 5033517067) (lf 12685058197) (lf 136904835915945) (lf 95668115193886)) (node (lf 119309428007061) (lf 1581215) (lf 112434676543674628493180980) (lf 136351925076026)) (node (lf 88521357631641) (lf 1941709) (lf 3178789) (lf 88521357631641)) (node (lf 4094042157) (lf 1558295504352788506) (lf 3342709) (lf 4094042157))) (node (node (lf 1215997189231296518) (lf 35737953542169) (lf 1062978719843958954) (lf 12483584058)) (node (lf 50031738707987) (lf 680003) (lf 1693419988130267224) (lf 16912449603)) (node (lf 1859747) (lf 16309199059) (lf 3506487) (lf 1859747)) (node (lf 11879702699) (lf 8389369885) (lf 3383707) (lf 11879702699))) (node (node (lf 10403111059) (lf 12685107371) (lf 1135039063399170220) (lf 16912449571)) (node (lf 8043618172539877081226) (lf 15503777927) (lf 139104664527069) (lf 136354877866086)) (node (lf 127005338443943) (lf 14832836821) (lf 3293509) (lf 127005338443943)) (node (lf 132503030849705) (lf 23623041056) (lf 138548129792016) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 106114751733905) (lf 128658297348258) (lf 10200989720)) (node (lf 14161436819) (lf 846779546229620890) (lf 876591) (lf 11677491246)) (node (lf 103914386186381) (lf 14564270279) (lf 139104597409980) (lf 138554169589866)) (node (lf 1035923583015338118) (lf 16443416725) (lf 3391835) (lf 1035923583015338118))) (node (node (lf 891803995751907463) (lf 4094074931) (lf 127558852591782) (lf 105563585773596)) (node (lf 10268893319) (lf 106115557138589) (lf 1666395090623021106) (lf 16241279030)) (node (lf 35736342749209) (lf 14698504331) (lf 3244303) (lf 35736342749209)) (node (lf 129204361732267) (lf 14564368537) (lf 3178861) (lf 129204361732267))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 1117024664621220008) (lf 119857371365406)) (node (lf 7969822190145161576584) (lf 1581121) (lf 139104664576213) (lf 126456722931776)) (node (lf 106113677893777) (lf 1974477) (lf 3326245) (lf 106113677893777)) (node (lf 15906218155) (lf 120960977617050) (lf 3449251) (lf 15906218155))) (node (node (lf 11879587985) (lf 136902151184565) (lf 110016382146554406048989228) (lf 14631067738)) (node (lf 102814874558611) (lf 1745097) (lf 136905641238713) (lf 136354072559706)) (node (lf 1417385) (lf 14698569875) (lf 3506491) (lf 1417385)) (node (lf 35737416622097) (lf 139103053766813) (lf 95667175669776) (lf 35737416622097)))) (node (node (node (lf 1335435) (lf 7084346957107568115856) (lf 860261) (lf 119856968712216)) (node (lf 99516339658901) (lf 35738222026781) (lf 7584194665) (lf 131953073193006)) (node (lf 8117414157133615939732) (lf 1646729) (lf 1139544861982818492) (lf 136355683172466)) (node (lf 7046832169) (lf 14564253847) (lf 3318163) (lf 7046832169))) (node (node (lf 110511187435657) (lf 12416622771) (lf 66527500754985) (lf 128653330300956)) (node (lf 1253401) (lf 139101174472861) (lf 134156727894194) (lf 12482797626)) (node (lf 2214830105) (lf 1679437) (lf 3522841) (lf 2214830105)) (node (lf 129205167022219) (lf 136903762026649) (lf 3211631) (lf 129205167022219))) (node (node (lf 95118293082253) (lf 35737953558581) (lf 7181459499) (lf 131951999451166)) (node (lf 50029859676187) (lf 1441187618644951072) (lf 139104933028021) (lf 136352327729216)) (node (lf 319523) (lf 1974417) (lf 3211569) (lf 319523)) (node (lf 15906218125) (lf 6241869909) (lf 3219847) (lf 15906218125))) (node (node (lf 3422724115) (lf 136902151184537) (lf 139104127639757) (lf 15704809578)) (node (lf 120409073885339) (lf 1646791) (lf 136904768684216) (lf 16107044965)) (node (lf 1368103) (lf 7852433491) (lf 3408193) (lf 1368103)) (node (lf 35737416572945) (lf 1135028616763703452) (lf 9664225296) (lf 35737416572945)))) (node (node (node (lf 2617319431) (lf 63225878470707) (lf 7047274595) (lf 133051108442136)) (node (lf 17044108140563) (lf 68723570860061) (lf 16175177905) (lf 12482723894)) (node (lf 1302559) (lf 58829979607051) (lf 3285391) (lf 1302559)) (node (lf 15637749927) (lf 14497235094) (lf 3490145) (lf 15637749927))) (node (node (lf 352267) (lf 12685090997) (lf 132506789404873) (lf 138548935098396)) (node (lf 101715094462613) (lf 9298023808194401697964) (lf 2007157) (lf 128655343566906)) (node (lf 2214797329) (lf 14832738507) (lf 3440927) (lf 2214797329)) (node (lf 4094009387) (lf 1558296054712647754) (lf 3424627) (lf 4094009387))) (node (node (lf 2080514059) (lf 66524816023607) (lf 129207851638955) (lf 11678277678)) (node (lf 32437673615371) (lf 12953460897) (lf 1135041812513849524) (lf 15704342595)) (node (lf 1368227) (lf 1728595) (lf 3359031) (lf 1368227)) (node (lf 3154468903) (lf 68725718605853) (lf 3441021) (lf 3154468903))) (node (node (lf 10403094675) (lf 1414163272303001626) (lf 139104396091565) (lf 16241680498)) (node (lf 6862900449933387776138) (lf 1892551) (lf 1711436585663037500) (lf 128658296356966)) (node (lf 56628540203047) (lf 14832804051) (lf 3547567) (lf 56628540203047)) (node (lf 97318524526737) (lf 23623073880) (lf 131951059927056) (lf 97318524526737)))) (node (node (node (lf 11208302727) (lf 133602810945683) (lf 128108608643271) (lf 10940022812)) (node (lf 87421443301523) (lf 106115557187741) (lf 64329148424243) (lf 827446)) (node (lf 87971601793174) (lf 13758980235) (lf 3449251) (lf 87971601793174)) (node (lf 15637749897) (lf 1777753) (lf 3195235) (lf 15637749897))) (node (node (lf 10403029131) (lf 16443220149) (lf 136905372803273) (lf 10603642910)) (node (lf 119309428007049) (lf 1532079) (lf 112434676557187076642734132) (lf 138550948364346)) (node (lf 88521357631633) (lf 1679501) (lf 3195173) (lf 88521357631633)) (node (lf 7315365933) (lf 121510733439131) (lf 3252619) (lf 7315365933))) (node (node (lf 1187857) (lf 66524816023605) (lf 129758144315562) (lf 12885426211)) (node (lf 50031738707979) (lf 811075) (lf 1693419988130267192) (lf 126458467762266)) (node (lf 10773348927599370633250) (lf 14295916691) (lf 3522871) (lf 10773348927599370633250)) (node (lf 11879702695) (lf 139103053766869) (lf 83572547584016) (lf 11879702695))) (node (node (lf 12013723795) (lf 103916399648939) (lf 925803) (lf 16912769148)) (node (lf 51131384569877) (lf 7047159881) (lf 139104664527037) (lf 138553901154406)) (node (lf 127004935774343) (lf 16443449557) (lf 3342661) (lf 127004935774343)) (node (lf 106114751783057) (lf 193520221224992) (lf 85772107743256) (lf 106114751783057))))) (node (node (node (node (lf 1204359) (lf 132504104607913) (lf 133056343859362) (lf 102264782405656)) (node (lf 7748434236364146507923) (lf 1548349) (lf 843823) (lf 119858445107246)) (node (lf 103914386137229) (lf 15638012103) (lf 139104597278908) (lf 133057014022256)) (node (lf 3288670247) (lf 9003002018649834406036) (lf 3440987) (lf 3288670247))) (node (node (lf 40134926016521) (lf 7852171315) (lf 127008761233574) (lf 10469531676)) (node (lf 10671546515) (lf 139101174472885) (lf 134706483716307) (lf 16643981366)) (node (lf 2214846489) (lf 15772246155) (lf 3178773) (lf 2214846489)) (node (lf 129205167038635) (lf 16711885001) (lf 3244397) (lf 129205167038635))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 1925227) (lf 10604027934)) (node (lf 7969822190145161560200) (lf 35738222010417) (lf 139104664576181) (lf 128655746220096)) (node (lf 106113677861009) (lf 1679505) (lf 3162407) (lf 106113677861009)) (node (lf 12685025453) (lf 120960977551514) (lf 3506553) (lf 12685025453))) (node (node (lf 792721505079361672) (lf 136901614280857) (lf 139104396091627) (lf 15435874339)) (node (lf 120407060603027) (lf 1745101) (lf 136905574121688) (lf 138553095848026)) (node (lf 1482921) (lf 16309182611) (lf 3522875) (lf 1482921)) (node (lf 62126769446959) (lf 139103053717661) (lf 9664118800) (lf 62126769446959)))) (node (node (node (lf 1335443) (lf 1466419) (lf 893029) (lf 126454038577176)) (node (lf 117108525703317) (lf 68723839311931) (lf 7584194609) (lf 133052584837166)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 3162371) (lf 138554706460786)) (node (lf 7046897705) (lf 14161600663) (lf 3375457) (lf 7046897705))) (node (node (lf 900812294115631238) (lf 12685058227) (lf 66527500509225) (lf 131951865233436)) (node (lf 84628054252200188107210772) (lf 139100905971869) (lf 134156727763122) (lf 119859250413626)) (node (lf 35736342732817) (lf 6241755211) (lf 3391773) (lf 35736342732817)) (node (lf 6862972516324592599178) (lf 136903761928345) (lf 3285391) (lf 6862972516324592599178))) (node (node (lf 112710479126669) (lf 66524279136309) (lf 7181262891) (lf 133051511095326)) (node (lf 50031738724379) (lf 12953559225) (lf 139104664330421) (lf 138551351017536)) (node (lf 352291) (lf 16174915729) (lf 3162419) (lf 352291)) (node (lf 1433647) (lf 6241869901) (lf 3375485) (lf 1433647))) (node (node (lf 5570224147) (lf 136901614182553) (lf 139104127639725) (lf 16107044899)) (node (lf 120407194820747) (lf 15503794375) (lf 1121530463204868280) (lf 16241279077)) (node (lf 30239724216359) (lf 7852466261) (lf 3440961) (lf 30239724216359)) (node (lf 62126769446953) (lf 1135028616763637916) (lf 119856431841296) (lf 62126769446953)))) (node (node (node (lf 188423) (lf 92487031301390908245950482) (lf 57731273482279) (lf 136349643374616)) (node (lf 30238650343447) (lf 68723839311925) (lf 16175145137) (lf 12885426230)) (node (lf 18144022454295) (lf 12175328511995280900106) (lf 3293443) (lf 18144022454295)) (node (lf 12416589993) (lf 118761350283414) (lf 3514795) (lf 12416589993))) (node (node (lf 614411) (lf 12416622741) (lf 132506789404841) (lf 10603487262)) (node (lf 101715094462601) (lf 1581243) (lf 68727597867123) (lf 131953878499386)) (node (lf 4362346521) (lf 15906480331) (lf 3490079) (lf 4362346521)) (node (lf 3020251149) (lf 1558296054712647706) (lf 3506547) (lf 3020251149))) (node (node (lf 2080514055) (lf 66524279136297) (lf 129758144512202) (lf 1335350)) (node (lf 50029859659787) (lf 869298094524989600) (lf 1135043461982617780) (lf 16107044931)) (node (lf 1400995) (lf 63228026183699) (lf 3408183) (lf 1400995)) (node (lf 385067) (lf 8389369941) (lf 3506557) (lf 385067))) (node (node (lf 12013707411) (lf 1414163272302936090) (lf 1080994218401956012) (lf 16643981347)) (node (lf 8043618172539944263826) (lf 1630343) (lf 1711436585662906428) (lf 131956831289446)) (node (lf 56628540137479) (lf 16443416787) (lf 3178821) (lf 56628540137479)) (node (lf 132503030849709) (lf 193520221224992) (lf 133050571571216) (lf 132503030849709)))) (node (node (node (lf 11208417415) (lf 133603213598867) (lf 127008828350631) (lf 95667980976156)) (node (lf 10268893331) (lf 139100906021045) (lf 1666395641519816786) (lf 15435874358)) (node (lf 1318945) (lf 129207314784459) (lf 3514795) (lf 1318945)) (node (lf 1400875) (lf 8120901705) (lf 3309923) (lf 1400875))) (node (node (lf 11476770955) (lf 9002857885867424759956) (lf 136905372803241) (lf 102265185058846)) (node (lf 6789122479188201341064) (lf 1532063) (lf 139104933028083) (lf 12885450816)) (node (lf 88521357598865) (lf 15906611405) (lf 3227941) (lf 88521357598865)) (node (lf 11879686315) (lf 120410684874907) (lf 3375481) (lf 11879686315))) (node (node (lf 97316510998665) (lf 66524816023593) (lf 1062978719843958954) (lf 12886237248)) (node (lf 87421711769747) (lf 630857) (lf 1693419988130136120) (lf 128657491050586)) (node (lf 1384611) (lf 133605361361107) (lf 3359035) (lf 1384611)) (node (lf 11745452199) (lf 121510733455517) (lf 85771570872336) (lf 11745452199))) (node (node (lf 14161207443) (lf 12550824107) (lf 925799) (lf 11677384750)) (node (lf 85837127663781805736280076) (lf 7047028745) (lf 139104664395965) (lf 131957099724906)) (node (lf 127005338427527) (lf 14564368533) (lf 3424585) (lf 127005338427527)) (node (lf 106114751766673) (lf 1859683) (lf 86871619387416) (lf 106114751766673))))) (node (node (node (node (lf 1335431) (lf 132503030800529) (lf 133056612294818) (lf 105563317338136)) (node (lf 10182981059645553156114) (lf 35738222026805) (lf 1648379043383132206) (lf 126455514972206)) (node (lf 6936696433977169445004) (lf 1777865) (lf 139104060407996) (lf 136355548954736)) (node (lf 3825606697) (lf 14564352199) (lf 3490139) (lf 3825606697))) (node (node (lf 84122371432583) (lf 7852204085) (lf 1908841) (lf 119857237147676)) (node (lf 10671546503) (lf 106115557073053) (lf 134706483585203) (lf 16912449590)) (node (lf 2214846481) (lf 129207314768011) (lf 3277077) (lf 2214846481)) (node (lf 129204227498123) (lf 14564270233) (lf 3342701) (lf 129204227498123))) (node (node (lf 42333143965709) (lf 1396146124410372118) (lf 7315742795) (lf 126454441230366)) (node (lf 1269787) (lf 1441187618913452064) (lf 134706483601589) (lf 131954281152576)) (node (lf 864779649745617040) (lf 1974473) (lf 3244331) (lf 864779649745617040)) (node (lf 12684992653) (lf 120410617757850) (lf 3539321) (lf 12684992653))) (node (node (lf 1204243) (lf 106115288604825) (lf 132507057873101) (lf 15436374118)) (node (lf 102814874558603) (lf 14228750536) (lf 136905574121656) (lf 15435874405)) (node (lf 1482925) (lf 133605361344659) (lf 3350935) (lf 1482925)) (node (lf 35737416605713) (lf 139103053652125) (lf 102264245534736) (lf 35737416605713)))) (node (node (node (lf 89070240874630) (lf 32439284441139) (lf 958565) (lf 128653061865496)) (node (lf 954862087250813074) (lf 68723570860085) (lf 7584161841) (lf 136351119769646)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 3187075) (lf 138555109113976)) (node (lf 11879653543) (lf 14497235142) (lf 3408225) (lf 11879653543))) (node (node (lf 1138699) (lf 12148170901) (lf 108807456308923179341512744) (lf 133051376877596)) (node (lf 84628054252200188107210760) (lf 139100905906333) (lf 1099011914909499570) (lf 12483076154)) (node (lf 2214830097) (lf 7315497035) (lf 3359007) (lf 2214830097)) (node (lf 1417261) (lf 1117012018828214424) (lf 3359091) (lf 1417261))) (node (node (lf 918828891648401546) (lf 35737953558569) (lf 130307900334283) (lf 136350046027806)) (node (lf 32437673615379) (lf 12953559217) (lf 1135043461982863540) (lf 14630469699)) (node (lf 417827) (lf 16174882961) (lf 3277107) (lf 417827)) (node (lf 3288719403) (lf 8389369947) (lf 3391869) (lf 3288719403))) (node (node (lf 3422773267) (lf 1116998273120764072) (lf 130307900154029) (lf 16107462768)) (node (lf 120409073901723) (lf 15503794375) (lf 2072701) (lf 16643981413)) (node (lf 56628540153895) (lf 7852433429) (lf 3506497) (lf 56628540153895)) (node (lf 62126769446929) (lf 1135028616360984732) (lf 126453501706256) (lf 62126769446929)))) (node (node (node (lf 319495) (lf 92487031319405306755432466) (lf 7047274535) (lf 138548666662936)) (node (lf 30238650327059) (lf 68723839311917) (lf 132506990739632) (lf 548918)) (node (lf 1288047087694594070) (lf 14698520779) (lf 3326211) (lf 1288047087694594070)) (node (lf 15637815465) (lf 14497136790) (lf 3539297) (lf 15637815465))) (node (node (lf 2885902347) (lf 16443187381) (lf 136904835915977) (lf 10940039198)) (node (lf 101715094446217) (lf 1581231) (lf 66528306159669) (lf 133053390143546)) (node (lf 4362346513) (lf 1810637) (lf 3522847) (lf 4362346513)) (node (lf 7315234859) (lf 1558296054712582170) (lf 3539315) (lf 7315234859))) (node (node (lf 3154370577) (lf 66524279136281) (lf 129758144512170) (lf 12482723875)) (node (lf 50031738740763) (lf 614467) (lf 2039929) (lf 16241279043)) (node (lf 1466531) (lf 14698586323) (lf 3424567) (lf 1466531)) (node (lf 385063) (lf 8389369933) (lf 3539325) (lf 385063))) (node (node (lf 14161191059) (lf 1414162721943142426) (lf 1135037413930401964) (lf 16644333688)) (node (lf 8043618172539944263818) (lf 15503777927) (lf 1711436585126035516) (lf 133056342933606)) (node (lf 88859811084653856798556166) (lf 14295916693) (lf 3260741) (lf 88859811084653856798556166)) (node (lf 97318524493969) (lf 23623073824) (lf 136349106503696) (lf 97318524493969)))) (node (node (node (lf 13355901063) (lf 837768498751226002) (lf 127558852821190) (lf 10469425180)) (node (lf 87421443301511) (lf 139100906021037) (lf 1666395641519816754) (lf 15704342582)) (node (lf 18144022470681) (lf 129206375243915) (lf 3547567) (lf 18144022470681)) (node (lf 58827831877675) (lf 8120901657) (lf 3178857) (lf 58827831877675))) (node (node (lf 13624254603) (lf 31339772796951) (lf 1080992019110232232) (lf 105563719991326)) (node (lf 7969714099905612644488) (lf 1433759) (lf 136905641320661) (lf 119859653066816)) (node (lf 88521223381137) (lf 1663175) (lf 3260709) (lf 88521223381137)) (node (lf 12684992683) (lf 120960977617098) (lf 3408249) (lf 12684992683))) (node (node (lf 11879456909) (lf 66524816023577) (lf 129207784521898) (lf 1335363)) (node (lf 87421711769739) (lf 11953940565911115726914) (lf 1693419987324829752) (lf 131956025983066)) (node (lf 1417379) (lf 133604958691475) (lf 3391803) (lf 1417379)) (node (lf 96768768688294) (lf 139103053766861) (lf 86871082516496) (lf 96768768688294))) (node (node (lf 12013756563) (lf 12550824091) (lf 925743) (lf 102266258800686)) (node (lf 86322065875085) (lf 12101532535098123534344) (lf 139104127525053) (lf 133056611369066)) (node (lf 783718705347707014) (lf 16443482325) (lf 3342667) (lf 783718705347707014)) (node (lf 132504104607917) (lf 106993846205060452603936802) (lf 10939990040) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb9a388c361071d 0xc041a04713860e 0x1bd423f86868e2b 0x11f4242868a8e2f) (w 0x176429747178e2e 0x45c38dc5690e33 0x1c7e1cf860c8e3b 0x1c86383839f0c21)) (q (w 0x4a4391c0d7022d 0x1c96371864f0d72 0x1be22b8c51f0ae1 0x170c2e0471f8e3e) (w 0xeba394c56d0e4f 0x100420f472b860e 0x1cbe1d382e68e5b 0x1642398c7190b79))) (q (q (w 0xfe42e0c5c10b86 0xfe239ac4dd0e67 0x35c35847378252 0x1c642c647398db6) (w 0x1cf62ec85bc8e77 0x157239fc5d90b19 0x1d0e2c687418bb2 0x56c2bc858b0a81)) (q (w 0x4dc1fc474585be 0x1cf639e85528e8f 0xd023a4c321077d 0x64c221474b871a) (w 0x1d3e17a83408e9b 0xb9a3a8c3310e25 0x14da3a9c3450692 0xa2c31647558a3e)))) (q (q (q (w 0x1d6605183968eaf 0x1d6e23d84810de9 0xd023aec7510681 0xbcc2f7475f8646) (w 0x55c10e800e8ec3 0x15362e4854c8ec7 0x8560ad82150a72 0xe5a3b2c2530481)) (q (w 0x87a3b3c301060e 0x70c28147698456 0x1d042b4476b837e 0xb1c3b7c2710edb) (w 0x11523b8c129051a 0xa6c35d477388ca 0x9840b4429b8d9a 0xaac15086a88eeb))) (q (q (w 0x17442c7429b8536 0xadc31c47778b9e 0x14842e647798572 0x1df62ca85928ef7) (w 0x1e061fb877f8ade 0xfda28dc51b0aad 0x17442b545578e76 0x3a400747838b9e)) (q (w 0x17642c0478581ca 0x158a3c4c58d0f0f 0x17442af478b8a3a 0x1e2e3c585868abf) (w 0x1e3632c87850d59 0x39c331c663001d 0x38e3c680eb01c6 0x3a073c67b001d))))) (q (q (q (q (w 0x1964007465d8cba 0x1dd613387748cb3 0xb22397c3a30e5d 0x2407a478d8efe) (w 0x17642a940f581ee 0x1e3e39e824481ef 0x15a23c8c72909b9 0x1e56122879381ee)) (q (w 0x15623cbc20d04e5 0x1e6629a82450a3a 0x3a3cdc51b0a65 0xf7c17346558caa) (w 0x1e7e2e885ce8f3b 0x13a228ec51d0a69 0x144c2a745358752 0xb7a289c53f042e))) (q (q (w 0x19ec0b4453f8aea 0x56c28c85428a9f 0x150e03e83c28a33 0x3a2bac4bd09d1) (w 0x157c2aa467b80fe 0x12aa3d0c24704e6 0x100422b47a3897a 0x1e9e2e885828f4b)) (q (w 0x1ea60bc84350845 0x19223d5c323077d 0x18ca3d6c64b08f6 0x18a23d7c28d0516) (w 0x1ada3d8c6b10516 0x3a3d9c62f0516 0xd6c1c947b58ca6 0xc2422047b78746)))) (q (q (q (w 0x11f437e4441892e 0xcc41a847b98902 0x1a2a3ddc341060e 0x1a223dec6fd0906) (w 0x1ef63de847f08f6 0x1efe0df81c908b5 0xd423e0c33908f1 0xb2a3e1c2e305ca)) (q (w 0x170c2d947c583c6 0x16ba3e3c5610b67 0x118424b47c98bb2 0x58c0b3826e8f97) (w 0x1f363c182c684df 0x17442aa47cf89ea 0x1dec2d747d18b62 0xfee2e083fa8b5f))) (q (q (w 0x170605380a5001d 0x429c85c90a19 0xe7c26e477b82b6 0x1f5625a864e8fa7) (w 0x16f22d8c5d10b61 0xc3c01647d78f92 0x1c0412986c48fb3 0x1f563ea86508fb7)) (q (w 0x1436287850d0001 0x137a287c4b50941 0xfba3eec2450e7a 0x94c30a47df86e6) (w 0x1db413a47e184a2 0x19f412986808fc7 0x1f9e18b83408fcb 0x15923f4c34705cd)))))) (q (q (q (q (q (w 0x95c3e9451f8a3e 0x1f4e190874e8acb 0xe7c3f5c3fb0ac9 0x10160ac84048fdb) (w 0xd023f7c7410b99 0x10c22f47f1864a 0xc841a047f38082 0x1fde23284568feb)) (q (w 0x18fa3fcc4650a01 0x84c25147fb84a6 0x1e761ed879c8ffb 0x2741c847ff877e) (w 0x8ec28043918e5e 0x84c13948018a0e 0x201628f82709007 0xf1a403c37f0a0d))) (q (q (w 0x132428248098642 0x203612b86ca9017 0xf1a407c2eb072d 0xbcc1a0481186c2) (w 0x205614986229027 0xe623c7c78f09b5 0xb9a40bc01d0042 0x1d9c1c9881986f2)) (q (w 0xb9a40ec3371037 0xbd41cc481f86f6 0xef61de83929043 0x208e17383790785) (w 0x134a412c37305cd 0x209e27284eb046e 0x13942748199087d 0x17fe2ff800e887f)))) (q (q (q (w 0x148629085cd09ed 0x84610782110ef5 0x14020aec15d001d 0x1e341fa482986f6) (w 0xfac17283ec9057 0x46c021834087d7 0x20be1b08392905b 0x12a2418c72f0eb1)) (q (w 0xd741e1883386fe 0x13940cc84e8906b 0xe6418183928333 0x19f402b85e4906f) (w 0x144e289815a9073 0xfd213cc2790a05 0xccc1e1483b8e76 0x1744298483d878e))) (q (q (w 0x21061808422907f 0x100425448438612 0x211e14c82c6908b 0x11da3c8c791058d) (w 0x14842c04849867a 0x81424b45218766 0x160e41f85829097 0x20fe06b83b70e46)) (q (w 0x1d44173833908b1 0x1cec1fc4459860e 0x1d4606481168e77 0xeda426c2f30731) (w 0x1e241fa484f879e 0x16542da4851876a 0x15fa429c587093a 0x418a85170ace))))) (q (q (q (q (w 0x215e235845490ab 0x11a422148598632 0x216e26384bf02d2 0x187242ec20d0959) (w 0x47409080c5011a 0x45c3cd824290bf 0x218e232869090c3 0x45a432c46902d1)) (q (w 0x10d4210473b8e76 0x21a6092860090cf 0xf4c142810f0c39 0x1c5a435c4f109e6) (w 0x16341fa83cf10c6 0x19fc391852f0bb2 0xa8430e452f8c72 0xf3c1e8869110c7))) (q (q (w 0x15ee2bd82de90db 0x219a437c0270179 0x5ee0b4847902f6 0x216c20f80210841) (w 0x131c261817b02c6 0x219e17284010952 0x8640cc8865087d 0x21c63b484e890cb)) (q (w 0x12b41c9807b10ca 0x912432c4bf0742 0x178a439c4db082e 0x1c8c093885f0052) (w 0x9243f282b50cfe 0x1c5c234816910e6 0x159430080a10c72 0x17442df85310aaa)))) (q (q (q (w 0x194c1e784f10b9e 0x12cc343867d08c2 0x1a44048837b098e 0x217e1bd83930986) (w 0xfd439fc73f0aa5 0x25409288738486 0x21de3c184f690eb 0x21e61468135058e)) (q (w 0x21e443dc7790d01 0x21d431c82bd0cfe 0x1c5c2328691079e 0x180412b820d08c2) (w 0x12b433e839b0746 0x4a4439487590be 0xad433e86810fca 0x119434883cf10e7))) (q (q (w 0xd2c23c487d8e2e 0x178c30e838507ca 0x49c0908167045e 0x18e443e852f043e) (w 0x14be10682e50ca6 0xaf434088790cfd 0x119434883cf0572 0x28430082570e2e)) (q (w 0x24433e84610a5e 0xfda297c39300f6 0x90c2a985d90b1a 0x19f434087e50252) (w 0xb54104802c8aa7 0xe141f58141018a 0x87c0b2822f045a 0xf3c2a98775056a))))))) (q (q (q (q (q (q (w 0x1c5c23284690d22 0xe7c30080a10c72 0xe4c048807b0a5e 0x217c256820d10ea) (w 0x1a1432988650d1e 0x14be24884e487d7 0x19fa2a9c77709e1 0x1d8a3bac681051a)) (q (w 0x240d6485f8356 0x1fbc27b4865843e 0x3c433f829304e6 0x31c106807f001e) (w 0x12b432987850c3a 0xf241ed837f0d22 0x11841f583c7077e 0x1ec192800e87d7))) (q (q (w 0xaf431c47858726 0x12c41bd878490eb 0xfac22786530952 0x165c2b8884687d7) (w 0x156e2b9855a908f 0x21e61c7801f0725 0x18e43bc82bd0ee9 0x21f63a783ea8eeb)) (q (w 0x113c254837b10f1 0x9ca1f5c3eb10fa 0x217c10f487d8526 0x2206123867c90ff) (w 0x100442d817f0841 0x10840b5888090b7 0x216c0b18479086a 0x21ac2e785d10aaa)))) (q (q (q (w 0x21fc22f803f0086 0xe4c048807b001e 0x194c43382e508c2 0xe0c1bd84c70966) (w 0x1a44258820d06fe 0xfac20084a90986 0x10c33d45cf8d0a 0xdfc2e78835077e)) (q (w 0x100443384a90962 0x1c5a1f5c65307d6 0x173e1f582e708ce 0x1084010885f10c9) (w 0x5a426a8439083e 0x12a4258845f0462 0x11ac23785cf0802 0x194c1f582e7066a))) (q (q (w 0x11be3c483f687d7 0xd642e7c33905cd 0x10840c884ea8cf7 0x19ec1f5485b8872) (w 0x19ee17b842487d7 0x1d3620f874d0849 0x1dd242fc43109c9 0x9c413b886581ae)) (q (w 0x21ae25e850090cf 0x274434c8690c71 0x1706329800f0b82 0x21fe093813710f5) (w 0x35c13b48818bc6 0x4dc2f148838cfe 0x221e06b83b6910b 0xefa2bcc57905bd))))) (q (q (q (q (w 0x8c426a4889863a 0xb1a445c4a90962 0x4d443d488d8fca 0xd0c173488f824a) (w 0x19fa449c7171123 0x218e06b80cb10c6 0x3c22d81ab10e1 0xe4c43c807b0f0a)) (q (w 0x19fa438c6530742 0x8340ce827d10ce 0x22562ca858690cf 0x12fc25683eb10e1) (w 0x3c41e348719126 0x1874027810e912f 0x31c06581a50356 0x1c8c08b82850cfe))) (q (q (w 0x15cc2ea853709ea 0xfdc2c985970b2a 0x14de2f183cf024e 0x19f430081370fd9) (w 0x18e43bc80a10d02 0xd2c22d85e30a6e 0xe3c0488717067e 0xfac1e7868f0726)) (q (w 0xdec259887105ca 0x130c348837f0706 0x1d2434243839126 0x224c1bf83830a6f) (w 0x67413e88828707 0x21cc33f4883841a 0x213c1cc80d70122 0x220c22d8311067e)))) (q (q (q (w 0x1a02439c3cf041a 0x21cc3bc8775111a 0x17642b785630b02 0xfd42c9858d0b2a) (w 0x223c29b868f079e 0x21c4172872f0c02 0x1404348839b095a 0xfac1c1889306f2)) (q (w 0x160604683848a6f 0xfb410582d3020d 0x11041c285030696 0x594117822d0e2e) (w 0x10401e81a7043e 0x1e14007845b0356 0xec41c9887900f6 0x224c17283eb0ca6))) (q (q (w 0x14dc1c184ad10e2 0x6b40b3821e807b 0xf1c13e804100fe 0x14020d3c32108b6) (w 0x69c342422f87b6 0x12b41f58653007a 0x1d0c139403d8706 0x69e09480d707ea)) (q (w 0xb1a169c84707e9 0xfb626f83838e52 0xf3c29bc5010d21 0x109c24b45938792) (w 0x9ec0df81ac8e53 0x13d4432884e8e87 0x17642ca85cd0b0e 0x219c33f855d0ac6)))))) (q (q (q (q (q (w 0xe3a2aec3cf04fa 0x1574342458785e6 0x1e9426186910642 0xc4425484b10966) (w 0xf41f5840108aa 0x15762ae86908b2b 0x15722ecc7ef09e9 0xc7419986850a0e)) (q (w 0x12a4259859505ce 0x115402287430622 0xf43d284010962 0x100a01ec65307d6) (w 0x54c0bf440382b2 0x60e0a9818282ff 0x6b2203c159080d 0x54c0c041ad82aa))) (q (q (w 0x87e0ab821e8303 0x6822aec1570ed1 0x102c21741a1829a 0x12e620784b8885f) (w 0x12ea18ac2d70629 0x53c10b44bb881e 0x118e2068462842f 0xffa0a5c14b02ed)) (q (w 0x2743db415182a2 0x8560a7821482ef 0x5ea1ffc2d710a9 0x1454000417b800e) (w 0x145e28b80008a2b 0x56a000c5110001 0x14ec0ad45118a72 0x14ee29e815a8a73)))) (q (q (q (w 0xb7a0adc54102b5 0x15f417f42df8aee 0x14f62d5848685ff 0x14b2243c5a9090d) (w 0x170c294452d8ba2 0xbfe2e182fe8a53 0x1662295c5730a55 0x17242a245418b92)) (q (w 0x121e2e484868a8b 0x14e22b9c5cb0b35 0x16ec00045398b96 0x14ee2dd853a8003) (w 0x145216fc5ad05bd 0x162c2bc45158b16 0x15262b385488aef 0x3a28bc5670a2d))) (q (q (w 0x584007415382a6 0x5660ac800e82c3 0x3a0a4c149001d 0x55c007415582aa) (w 0x57e0af800e82af 0x3a2b3c65f001d 0x199c00745798c6e 0x162e339800e8afb)) (q (w 0x3a2cac66f001d 0x19dc00745998c36 0x16a6335800e8b37 0x5a2007c5e1001d) (w 0x2c0b44007800e 0x3600681688017 0x54620482db02a1 0x1a1a0b4c0cd10f9))))) (q (q (q (q (w 0x16ae34484098902 0x55a2d6c4810d11 0xb1a2ddc00b000e 0x10ac3a245c38516) (w 0x14542a844298852 0x154614682728857 0x12c22e4c3731065 0x161a2e5c4ab06ea)) (q (w 0x1c3da45d186b2 0x12b22f0c00b001a 0x18de106861b86a6 0x194e213816b0845) (w 0xb1a32fc5830769 0x84c43046678e36 0x19be0e184788cd7 0x1a42339c45508be))) (q (q (w 0x168421746778ff2 0x1e43da45a18a72 0xf0c021839310f2 0x1d0e1ab871b877e) (w 0x17823b4c32f07fd 0x1404282846d0466 0x1dd6264819909d2 0x14023c2c0c70789)) (q (w 0xc8433947b78992 0x20ce1a983928ce7 0x211e12484b309d1 0x14de25984b50a6d) (w 0x161242ac23b09a1 0x214c1d945858b66 0x140442a850690a7 0xd3444282c890ab)))) (q (q (q (w 0x1152432c49703c2 0x1df43a348678662 0x21941a6856f0bc6 0xabc34085e1086a) (w 0x141c26282850556 0x18741e484710b26 0x21b4283459387a2 0x5ac21047478792)) (q (w 0x84c26f8765084e 0x19f43f286810cfe 0x1f9631c8779057a 0x19f20c6c18d085d) (w 0xe4a217c67f0426 0xf9c173467f8142 0x21b6283886587ca 0x4a430e86810556))) (q (q (w 0x21b430e48718242 0x128a439c0cb10c6 0xd642c0487d87fa 0xde441445818986) (w 0x13c2441c8551053 0x1f41b448858f3e 0xbbc446c397071e 0x13d40dd84629127)) (q (w 0x1694231489989e2 0xbbc219841e8b4b 0x224e17188929137 0xe5a44ec2ef083d) (w 0xc2424b489f85de 0x228e05083969143 0x222a3acc2f90eb1 0x100422a48a58802)))))))) (q (q (q (q (q (q (q (w 0x22a61ac84a8914f 0x4c443d48ab8986 0x38408d487b8242 0x22be19383c4915b) (w 0x63626c818d09b9 0x22c6233831d08a9 0xf141b180e90f69 0xa8c00548b3877e)) (q (w 0x29c0518868916b 0xd8438d45c18b82 0x226416e818c8e37 0xb763bb83f4831b) (w 0x1dfe163877f07e9 0x11e2434c1bf0359 0x117c1f581c305c2 0x22b245bc401114e))) (q (q (w 0x4c4300861d013e 0x1a0431c811d111e 0xbe41cb48ad8ef2 0x22ee2ab81169173) (w 0x90a45ec2b50d01 0x1ed245fc67d04ae 0x2232460c0a3013a 0x20ca461c2e30602)) (q (w 0x11c442a48c58122 0x232646283b4918f 0xf64465c77d07ed 0x7843e548cd8ac6) (w 0x15c43cf82c909ee 0x1f2e1fb85970b1e 0xf761f083dd05cd 0x115422f833d0cdd)))) (q (q (q (w 0x14ec2a381a087c3 0x19be21887ca8a8f 0x1dde1fb877709ed 0x10ba010c02102fd) (w 0x8420f442f857a 0x9ac30040218842 0xe5a3e5c4eb0d02 0x13a2467c2ef074a)) (q (w 0xdd441348d18736 0x82469c43110be 0x92427348d590b6 0x2366233845491af) (w 0x236e1d283a105cd 0x227246ec0410359 0xeac173489d886e 0xdfc41343ab875a))) (q (q (w 0x237e218885f075b 0x23861bc83370e25 0xa0446e48e391be 0xb8c21d88268503) (w 0x13d442382c691bb 0x1efc2834847851a 0xa0422f48e588da 0xb1a140c3c511ca)) (q (w 0xa3416448e7851a 0x23ae18e885691d3 0x23b6265829d0a09 0x209e1718309104d) (w 0x45a477c8cb0ba9 0x8ec26948c99192 0x23c615785068477 0x65427548f388da))))) (q (q (q (q (w 0x23d6232843d092e 0x178247bc1bd0415 0x20aa47cc2ad055e 0x23e4282482b851a) (w 0x23ee1e483d10c3a 0xf241e888f30c39 0x23fe144851091fb 0x2352480c3670961)) (q (w 0x72428248d58802 0x241604a81169207 0xcf619e8335077d 0x236a483c3df10d5) (w 0xb9a19ec361067a 0xf243c24909866e 0x236c19e89068f0b 0x241e0258064867b))) (q (q (w 0x140a43ac12910e9 0x100444e490b88e6 0x243e179875c921b 0x236c1d083430e2e) (w 0x1ef421886869223 0xb9a489c6890902 0xbcc20f491588ce 0x24662408687122f)) (q (w 0x140248dc3710e91 0xe1c3ae491d91c2 0x248618c82e6923f 0x152a491c1c30359) (w 0x10fa0f8c1f10a72 0xf943ba45398992 0x14e617185388a97 0x1a2420389131231)))) (q (q (q (w 0x246618883409227 0x1dd2492c37505cd 0x161c179888d06e6 0xb9c19f8856924f) (w 0x11ba42bc8c3111a 0xc4419283b30b82 0xbcc1a983970682 0x24641d945c18b0e)) (q (w 0x115248cc38f06a6 0x1e1c48cc919067e 0x21fc494c3f70b1a 0x24ae1a585e30922) (w 0x24a42c784611109 0x4dc3e5488587ee 0x13942598885111e 0x1c5c1a585e31256))) (q (q (w 0x1f2e48885c1080a 0x9e411982cd0561 0x140c274876b07ca 0x1194264877508ae) (w 0x101438b869110ae 0xec448985c10f96 0x11b428142799222 0xbcc3fa89128b83)) (q (w 0xdfc1ba87488ed7 0x9e43b586848eeb 0xb9c1bf87428ed7 0xce43e088270a5e) (w 0x13e418484e48e87 0x70c3a182810f3a 0x244c190845508be 0x1edc17347438d0a)))))) (q (q (q (q (q (w 0x10143a147b78f3a 0x9e648882790ed6 0x13c23a1c3dd0789 0x1dae25a84d90916) (w 0x1f2e173846b10a9 0xbcc3a6844f0681 0x1dac34887cb1052 0x163c2c8879f0e4e)) (q (w 0xe6c18388e107e6 0x1a2e345868d0d1e 0xc44227853710a5 0x1d341b983fd0682) (w 0xbcc4498353111a 0x1a14346868f0b0e 0x14de38b82790d16 0x168c33b84b50319))) (q (q (w 0x1e7c39384870b3e 0xb9c2c7859106f6 0xc1c470834307e6 0x104424484450736) (w 0x13c41978898831b 0x127442985b30ba6 0x14f42d1857302a2 0x1fe434884b5090e)) (q (w 0x22341a9837306ea 0x1044179818d0b0e 0x12243468685088a 0x12d43f6867c831b) (w 0x18043fc888f0d22 0xd0c173872f06f6 0x1a34347830711c2 0x14f625a8884890f)))) (q (q (q (w 0x14f434884651231 0x21fc1fb858d0f0e 0x1014243834b0bc6 0x1a34342868f031a) (w 0x1fd20c6c2790a6e 0x14de38b848785e6 0x63229ec3791235 0x22041fb45378a6e)) (q (w 0x13c42ea877d0696 0x11842328691096a 0x1a3c243840508aa 0x634190868d04f2) (w 0x2304300418d8a6e 0x14de1cd839f072e 0x15ce26f848f0595 0x23222cfc31911b1))) (q (q (w 0x1f94414887f10e6 0x109c26c84b50d22 0x156c3c38727122e 0x165c2c685910eaa) (w 0x1a14346868f07e6 0xb9c1a585e30922 0x9e4179874d0686 0x63420389170612)) (q (w 0x14dc001817e8b47 0x161c41486908ba7 0xb9c26c8357096a 0x164424883430e4e) (w 0x168c18483f30e9a 0x109421381930ba6 0x9e434782f3122e 0x9e60c684070d1a))))) (q (q (q (q (w 0x1d322d1c4b509e9 0x9e42d545d58612 0xb8c1f4418d831a 0x7a40f6851884f3) (w 0x7b6155850483d3 0xf22d5c61d07c6 0x1a141d98353121a 0x19de45b83110642)) (q (w 0x16343c3818d0e2e 0x1dae43a88bc8d17 0xfca3e5c2eb0079 0x1a2e34787bd0d16) (w 0xfac1738319114d 0xfae200890d1156 0xe843ae47e58e2e 0x209e17985870fdb))) (q (q (w 0xd241d485d105cd 0x223c2f18601068a 0xccc40c485390fe 0x4842d582c090af) (w 0x1f943de45ab8226 0x1a2e0c6868f0d16 0xbcc20085d50e59 0x1f9626b87bd0bab)) (q (w 0x137a345c18d0d16 0x1a2c38b46538ca6 0x1e1c33b87bc8d17 0xfda33bc68f0b1a) (w 0x19de347867710a6 0xd64429c4bf0951 0x1f2e3e5838e90e7 0x19de0c686770e2d)))) (q (q (q (w 0x13941f58309087d 0xe6c0c68677097a 0x10fe3de868f0d16 0x10fc0c687e50e2d) (w 0x19de1a188da887f 0x10fa345c34b0bc5 0x21fc34547e58cee 0x1fa61a187e88d17)) (q (w 0x217c2c384a5122d 0xd6444848758862 0x1a1c2d683470f96 0x10fc0c688750f97) (w 0x10c446a47e58fca 0x22161ac87e890eb 0xb9a3f2c7e50d1d 0x224623283071052))) (q (q (w 0x226617383590079 0x19f412b86530489 0x194e179884d0122 0x8344268091117d) (w 0x156c25484ad0806 0x165c300835906f6 0xfcc39782e71132 0x10fc0c68343068e)) (q (w 0x161a1f9c39b0fca 0x1f2e3e587e5910a 0x212a442c22d043d 0xfcc3e54899886a) (w 0x20920c6c43f031a 0x10c448b43f38666 0x1cce39984d8887f 0x245c21284350ba5))))))) (q (q (q (q (q (q (w 0x1d3c45945d385e6 0xf6430e83c90642 0x1ef40c683cf0d0a 0xbdc1a047cb8d22) (w 0x22de1ab82e69167 0xf243a48343068e 0x22f60c683cf0d0a 0x109c34784b50e65)) (q (w 0x1a442048917087e 0x174c34747338d12 0x1a243998409087e 0x1cce3be83f88ba7) (w 0x1f2c45e84070ba5 0x1cea2e9c6910d1a 0x18e43da88210122 0xf0c06380e101ca))) (q (q (w 0x1c6c1b0839b0f56 0x174c1ec861d0792 0x63434883cf0d0a 0x209c1d083688ba7) (w 0xbcc3f84691924e 0x1d741b88652904f 0x164439385970ab6 0x142245ec2f30d1e)) (q (w 0xdd4227811710c6 0x21e4446874d0122 0x180445e88c3072e 0x1a441a083191062) (w 0xf2417985970eaa 0x1ed42e98685031a 0xdc43954509904e 0x29c418884d1172)))) (q (q (q (w 0xd0418c83250f6a 0xbcc34885090c72 0x1fb449345098ba6 0x1cbc300469185e6) (w 0xbcc1a08319117a 0xe5c03e85868e57 0x1a44395886385e6 0x1ef41fc85d30a12)) (q (w 0x1a460c784228a13 0x141c47c8435092e 0xdec2c3472b88ca 0xb9c28588bd86ea) (w 0x64c47c83430922 0x101c212841f1136 0x174c1e485090e56 0x63434283d10c3a))) (q (q (w 0x1e4426450985e6 0xe842a5450b8102 0x115c19281ac8a97 0x23f43a3872b88aa) (w 0x1c5c2d6874788ca 0x1a142848687080a 0x14da284c18d0ba6 0x152c1a0868f064a)) (q (w 0x14de1cd82f3111a 0x14dc20287470e2d 0x63434283d10c3a 0x64c00e817e8a6f) (w 0xbcc212841f072e 0x1a2420384090736 0x14262e985090a6e 0x14de20f830d0e99))))) (q (q (q (q (w 0x13aa2a5c2e5118d 0x5fa136c43904da 0x1f9c1734817902e 0xc24179881706ae) (w 0x101c48b84250326 0x1f9e28482f3090e 0x14241e483210501 0x6343f384050ba6)) (q (w 0xa063f386870b5a 0x1d1c1f5c3eb0ba9 0xa04342818d0802 0xd1c01e45098ba6) (w 0xf243a387f9094a 0xf42848716807b 0x6342e982810d0a 0x156c3938652807b))) (q (q (w 0x1a3c2cb859106b2 0x236c1fc82e70c02 0x164c3f283470e5e 0xa040c6803d0f7a) (w 0x1a2420486850ba6 0x58c23a403d807a 0x245c252817f0a02 0xb9c00183091086)) (q (w 0xd041ac83310652 0xfac1cd82f30b0e 0xf242e98281007a 0x66447d43eb831a) (w 0x1f941f54409897a 0xfae01e82810736 0x18042c087e90e2d 0x1024347839f07d6)))) (q (q (q (w 0x187414085d30792 0xe6c0c6868507a2 0x1cec31c403d807a 0x142c04887b5014e) (w 0x15921f5c0c7109a 0x18e433e81170e62 0x1ed41cc80a70122 0xebc259807f05d6)) (q (w 0x100c45584a90962 0x31c397860107d6 0xf0c3a4868f062e 0xe6c19e83bf0f56) (w 0x6341e4871b06c2 0xf601e85d30502 0x21fc2f1834b0f95 0x12407c4281807a))) (q (q (w 0x234155810b0222 0x49409486010d02 0x228a19ec11d0226 0x18e417983af8e5e) (w 0x223c3b58601067a 0xd141a482e70792 0x63434283d10c3a 0x46a19ec03d0502)) (q (w 0x5dc30043eb81ba 0xd24173833d111e 0xf4440803d068a 0xcf601e868b0e2e) (w 0x4443ba81cb08e9 0x1de415588710b56 0x1804173808d023a 0xc8c3da41cb911e)))))) (q (q (q (q (q (w 0x46c45683c50136 0x1a04160812901c2 0x4741a283490396 0xcf444786010ed6) (w 0xf40c683c90502 0xd2c01e887b0c3a 0x1e4201ec03d1102 0xd941c7418d896a)) (q (w 0x1e2c13a41cb85d6 0xcf647084e48503 0x134a204c26909d5 0xed223ac4e706f6) (w 0x10043a644a5819a 0x7403e81528a13 0x16ae1e7882a8b27 0x19522d6c1a908b5))) (q (q (w 0xf6416940dd81ba 0x174e12f86a485a7 0x23a22eac0a10c05 0x17522f1c3cf0f02) (w 0x117a2eac6a5073e 0xd14194461d8802 0xa4c27b46538682 0xe5c1b8875c8d03)) (q (w 0x1a1e41082f50d0b 0x37210ac49b0429 0x21dc47440dd81be 0xe7c12f877e8d13) (w 0x33c06985168d17 0x96c14a82c68d1f 0xb1c11384f484b7 0x1f8c4744227852a)))) (q (q (q (w 0x35428a471b851a 0x964163473181a2 0x2c32a4259850e 0x12a23a3c007001a) (w 0x18ea3a6c37b06e2 0x78c2f1476b857e 0x1a4c34a86a7026e 0xaf415c87f90cfa)) (q (w 0xdec29e8699057e 0xd2c1a185e505ce 0x19f20f1c8e1060e 0x1a8423f877f857e) (w 0x10043a641e383c6 0x1ed629e875c8f17 0x1f2e39d80911099 0x1a54349812901ae))) (q (q (w 0x1a7433e82b70576 0xe6c350847d08fe 0x1ed434c875d06e2 0x8523f1c1e30c76) (w 0x21440d384f500da 0xa3439181e703d6 0x1a4c474822701ae 0x1a6c15b82bb0d2a)) (q (w 0x20e40d3c3cf024e 0x163c2b887550f3e 0x1a9c09383f90b2e 0x1f8c1a587f90bca) (w 0x1ed434c875d06f6 0x23841cd81e30c76 0x9cc42e840683c7 0x14142488285083e))))) (q (q (q (q (w 0x1a4c35380d71052 0x19f447082bb034e 0xdec240869d0906 0xc1c1a182e706e2) (w 0x165c28f87550ae2 0x49c1fc858f0f3e 0x1a841cd834b0bca 0x69e0f1869f08f6)) (q (w 0x10c435284b509b1 0x1a8c203841f084e 0x120434e847b0d42 0x69c3b542158d3e) (w 0x78c34f84830cfa 0x1a7c241877e834f 0x9dc34947b583c6 0x12540ef82bb033a))) (q (q (w 0x83432a817d0846 0xf0c25680c700fe 0x1a9c2488828892b 0x12542038215083e) (w 0x165c28f84830cfa 0x49c1fc85910e4e 0xd2c2f287b50c76 0xdc40d386990736)) (q (w 0xc1c1a182e706f6 0x11ec35084810d3a 0x1d7c47081e30d3e 0x1a720d3c1a70d32) (w 0xae434a41e385e6 0x49c09b82158c76 0x11f41a186a0892b 0x1ed60d382f30d3a)))) (q (q (q (w 0x1a4c1e7828d0d15 0xadc15d86a70d2a 0x494350867d1122 0x180c352847d090a) (w 0xbcc39788db0d3a 0xb9c29e8699034e 0x1dfa3dac3070f6a 0x69c179869d090a)) (q (w 0x13ca3bfc7b50c76 0x2041df47b58892 0xab428247e3878a 0x1f9e15c863a8fcb) (w 0x1dfc34f848103c5 0xa340c641a7834e 0x1dfe198832883c7 0xfd43c4c7890765))) (q (q (w 0xa9c1518746902f 0x43403981109057 0x217618682e680e7 0x1d8e32a87631201) (w 0x21c610c84c10955 0x42408581c7009d 0x9841338746838f 0x21ee097861890ef)) (q (w 0x21fe0b581e103bd 0x1392440c79d0785 0x1f4412243ad875a 0x13ac2598249093a) (w 0x6040ef449d89ca 0x1f461588163038a 0x223e1c78593072d 0x1094213816b0fb9))))))))) (q (q (q (q (q (q (q (q (w 0x7d422047dd883e 0x1e5416548a382c6 0x22b603d81568f2b 0xf1c1e283731211) (w 0x12a4118821e917f 0xbcc3dd48c18962 0x23261b084b0918f 0xd8425482310961)) (q (w 0x235410f84b091ab 0x20f441148d586c2 0x1e5612887949047 0x107c212819302fd) (w 0x1a16342884c91b3 0x182a47cc0df0235 0xdc41cb48fb826a 0x115247ec2f51042))) (q (q (w 0x208a480c45f1246 0x17fa411c393106e 0xbcc21245ff814a 0xd0418088be906f) (w 0x244617782e6921b 0x117a489c2f311b1 0x1f1c25049198642 0x1f1e230845a8943)) (q (w 0xd4248dc1e50f29 0x84c1204923866e 0x1a161798684924f 0x108a48fc371123d) (w 0xc141cb492985e6 0x6743e3492b861a 0x24b621884208f8f 0x16ea48ac3071229)))) (q (q (q (w 0x8ac13e845708da 0x24be27481990aba 0x21762ae885d09cd 0x12a404188db125d) (w 0x87a497c4bd0956 0xccc116845d04f6 0x24bc23585010a06 0x12f425584a90106)) (q (w 0x217413e845884f7 0x1d3425584a90106 0x115c19a845e84fb 0x9f419c88668667) (w 0x18fc09385e884fb 0x192c064862c866b 0x11a422b44598d6a 0xccc43982e688bb))) (q (q (w 0x8ac2dd855d034a 0x20c13e819909d2 0x139418484ab0952 0x1c2c5422b84fa) (w 0x1c32c427d8016 0xda242ec00d0016 0x15e21ddc3bb06e6 0x219e00680070016)) (q (w 0x1c005800d0cb9 0x125c19c847690e7 0xfee1fd84dc88ef 0x1082497c4010849) (w 0x201c26849318802 0x201e481850089a3 0x115a481c4731145 0x1344267493388da))))) (q (q (q (q (w 0xf3c1e88632899f 0x18c41cf85fa89a3 0x1b8c1cf860a8bf7 0x24d61e886208c67) (w 0x1b9249bc465092d 0x1346268862707b2 0x24e62fc84b50be9 0x146032833b00a1)) (q (w 0x2a230dc4b30c35 0x219a49dc39310f2 0xfa249ec1f903ea 0xdfc43283370f3a) (w 0x25060d1845c927f 0x125a4a1c47f0c71 0x81c4334945832a 0xac05f42018402))) (q (q (w 0x22f43f44207828a 0x140c49f8506917b 0x251e2188496927f 0x1edc28088bd0881) (w 0x22f63f4834307b6 0xc4422687bf0c91 0x147c3c38275076e 0x3341fb85970b1a)) (q (w 0x4b445e864307a2 0x71414281630bbe 0x18f431f82af0c32 0xd1c49f82a9053e) (w 0x140a096c34b08e6 0x192214ec4cb053a 0x22f632387bf8902 0x23b414e84910679)))) (q (q (q (w 0x13e44a2433d8996 0x238421e819909d6 0x23b6399856e89f3 0x125a4a4c47111b5) (w 0x4c447682c903c2 0x141c14282a10c32 0x13e421e839b1292 0xa8415a863e8543)) (q (w 0x13e626487e88543 0x219c15089498332 0x120432342a1867a 0x192420381910842) (w 0x12f421e88f509d6 0x132c27241918332 0x23d63c082c6867b 0xf2443286190516))) (q (q (w 0x18fc2fe81350a0a 0x924119826304ca 0x140a4a5c43b0996 0x252c274494d88ca) (w 0x64443384cb067a 0x1efa0c8c2a10c7a 0x10c432384e10ff2 0x642150c19111c2)) (q (w 0x1e341fc433d91c2 0xe6c49f8285026e 0x124c2ef863f060e 0x8060f08201040a) (w 0x165c2b888d7058d 0x139a3c6c13507f2 0xa143c6863f04d2 0xb9c2fe84c90a0a)))))) (q (q (q (q (q (w 0x80424b84710756 0x64443383070736 0x139a0c8c33d0542 0x64426585050466) (w 0xb9a0c8c2a1067a 0xf3c3214201869e 0xc34181872c8543 0xcf623f864a8607)) (q (w 0x10ce233843305cd 0x100400181a911b1 0x5f42bc478d85e6 0x12a425581ad0106) (w 0x6b23dfc4c110e2 0x20c10c857902fa 0x192a10cc4a90956 0x131c31c847f0fd2))) (q (q (w 0x10943c681670432 0x15e2438c40105e6 0x222c438817d06ca 0x1efc10c84c7098a) (w 0xbcc200842502ce 0x1446c42198f1a 0x21c6041821e8f7f 0x172c26a84e1111d)) (q (w 0x6943c688710956 0x64c10c886709de 0xbcc3968401084a 0x1efe3df821e8f1b) (w 0x1e34328812d0679 0x69431c87bf0962 0x64c10c88670346 0xbcc3968401084a)))) (q (q (q (w 0x5f41928578825b 0x1194325847f0c72 0x115c22f82f3084a 0x87a10cc401025a) (w 0x12ac4a181670576 0x64c22182e309aa 0x192c179872d084a 0x864199847902ce)) (q (w 0x866200812d08ae 0x10dc17384bf0455 0x4b419982f30e5a 0x22a210cc2190802) (w 0x11742198867098e 0x1cb421281930432 0x1004096845705e6 0x219c10d85ca8433))) (q (q (w 0x10940c9845d0866 0x4b422b82f30e5a 0x1422219c2190802 0xb9a22ec2e3097e) (w 0x11b422e888b086e 0x20c10d84a910ce 0xbcc39684250326 0x1004096833308ae)) (q (w 0x135210cc4330432 0x11e222ec86708da 0x10dc22e8167098a 0x86425585cb05ce) (w 0x4b422b83330866 0xbcc39684250326 0xc24221412d8802 0xc261cf85fc8433))))) (q (q (q (q (w 0xb2219c5af09e5 0xa8c43344438616 0x7fc433445d854e 0x4b432644c7840a) (w 0x139c1bd89148a13 0x241223bc4eb08ee 0x15242bf411f823e 0x4a409b85de8aff)) (q (w 0x18e623585068b5f 0x1a823c6c2091071 0x18ec3c687bf88fe 0x1e3615b867d0572) (w 0x21c60fe82030e8d 0xadc15c88390c75 0xb600c802c9073 0x207a454c08b0189))) (q (q (w 0x238449f85050672 0x464083481f860e 0x22c45480bf0466 0x26c04f86548233) (w 0xeee04083ba91af 0xcd2217c2bf085d 0x130c11743358b5e 0x16ee00685ba845f)) (q (w 0x4622c0c3a30b01 0x102c21441198272 0x10a61f285808273 0x1a2a2c0c3a51185) (w 0x148c02c468b826a 0x135425540018002 0x1407940598b96 0xf241e145238006)))) (q (q (q (w 0x2456190890c920b 0x168a095c12b0c45 0xc8438a49438526 0x115c19984789297) (w 0x2c006859a929f 0xdd41c94951800e 0x2556228849692a7 0x255e23984cf1215)) (q (w 0x166c07384b504f9 0x166e003800b001a 0x1c005800d02b1 0x256e006815292b3) (w 0x1a92269c37509a5 0xd84254495d896a 0x25861b0887892bf 0x225a4b1c32508bd))) (q (q (w 0x133c2814897864e 0x13241bc84e892cb 0xed430d84f492cf 0x25a623e86468c37) (w 0x25ae326812d0c91 0x127a4b6c2130485 0x29c2ff44338866 0xd4c25082768bff)) (q (w 0x12861e283bf018e 0x3400580070b51 0x34003815492df 0x139c27d849692e3) (w 0x25ce40f84ea89cf 0x13241738471127d 0x11c44b382e692eb 0x10ec4ba85030a0a))))))) (q (q (q (q (q (q (w 0x120c379447192e6 0x3243134967890a 0x25d6218802092e7 0x120c2f0c2b70bc1) (w 0x25640aa87f712de 0xaa4006800b000e 0x25ca152c471054a 0x10f4273497381ae)) (q (w 0xa9623882a5040a 0x9a413184730bc1 0x11cc4b78483054a 0xa94134826308ca) (w 0x139e242857c88e3 0xa941348263000e 0xa9413182690016 0xa941348263001a))) (q (q (w 0x9a44ac81cd12ea 0x98c2f082a504c6 0x242a131c2a504d2 0x7fc152849709c6) (w 0x98e23882630552 0x13a152c0910725 0x11c6088810b0076 0x138e06680d70c31)) (q (w 0x3a2f0c0cb0c41 0x1c2be496f8016 0x9f24bbc00b001a 0x15c324427d801a) (w 0x15c32649798be2 0xd84411497b8bea 0xc14186871092fb 0xc041838710860b)))) (q (q (q (w 0x1ec1918156861b 0x215c1bf8961095a 0x25f4408830505ce 0xc161b083c3107a) (w 0x24ca42bc8ad0725 0x48c16341a5834a 0x28c0aa493384a2 0x12cc468497f813a)) (q (w 0x2606004821e91a3 0xeda4c1c07b0725 0xf542bd42818502 0x5f433d43d587ae) (w 0x19ee02481068af7 0x1f8a4c2c3cf07ed 0x232c2b149878642 0x262e069850c9313))) (q (q (w 0x116a29dc53b0b49 0x263623385a58632 0x263e233831d08b5 0x186e3cf87a70c35) (w 0x233606488cd04e5 0x26463a4834707b9 0x14324c9c0e51011 0xa4c46649958132)) (q (w 0x35c1e788ba919b 0x24de21a8936932f 0xfda4ccc8a10f39 0x112c24f499b8792) (w 0xdae1b584ba8897 0x141225dc39b07f1 0x22ea116c22d0462 0x12cc3fc423181ae))))) (q (q (q (q (w 0x267e25e8504933b 0x26862b487411005 0x200a491c7151245 0xfaa4d1c5970a3e) (w 0x5b4120409b8136 0x33c4c5416d84aa 0x262e04b89948483 0x2656288854102a1)) (q (w 0x54424f836b0945 0x144428c85410b72 0x9ee200827a86d7 0x127a2a0c3e50fd1) (w 0x16740ad8151096e 0x12de3ce850482a3 0x186a2cec4c30a09 0x243230dc3cf01ae))) (q (q (w 0x24044d2c45f0082 0x1e5c30d49a78642 0xd34100461b81ae 0x137c1b684b88403) (w 0x2194405436d89b6 0x1e5e1a7886c8973 0x2fa405c04b0221 0x11dc24b486d8616)) (q (w 0x1d6c3dc86f288ef 0x26a6129861e8eb7 0x1b8a215c42b042d 0x10aa4d5c70f079e) (w 0xb2a037c14f00de 0x26b6127842b83d6 0x1eb4325812d12d1 0x13d61e784f4825b)))) (q (q (q (w 0x25a60e481c5128d 0x1b7a4d7c0570bf1 0x10e421149b188f6 0x1f842e986028873) (w 0x1f8440686068ba7 0x25c60058970901b 0x996265826509d1 0x11522d2c46b0b49)) (q (w 0xcb41ff49219242 0x17dc12985e487ff 0x26d6193845a9367 0x17b2150c2a10ca1) (w 0x74c13b49b780ae 0x25ac32349b9848e 0x7440ea871a9377 0x10c427541d581ae))) (q (q (w 0x26f6025810c8e37 0x25be003800d12dd 0x26fe38b84010f79 0x13a24e0c0d70d25) (w 0xabc4de49c38992 0x22c156810a937b 0x4c409b85dc938b 0xde41c080be938f)) (q (w 0x26a64d486308703 0x2c003800d0b29 0x1bac36a87449393 0xf3c36e47458cda) (w 0x36c28a49cb8e06 0xa6c31140d981b2 0xa6e090862281b7 0x25c24e6c3d10c45)))))) (q (q (q (q (q (w 0x15c2f841bd837a 0x48409385dc939f 0x177443d85de8bbb 0x157c28d89b88bbb) (w 0x265a43dc5310a66 0x49430349b9824e 0x4d42fe49d18252 0x1c33149d38252)) (q (w 0x1ae24eac00d0016 0xe7c38749d7873e 0x275c30249d98c2e 0x7f410489c893af) (w 0x49c09985fc83fb 0x177c09285da8413 0xa8c4ea42098412 0x16ec3d149c9854e))) (q (q (w 0x276e232872a8f47 0x277635d80d70dc9 0x245a45ac2a71169 0xdd444642198432) (w 0xe5a4efc2f30b0e 0x1c4ad49e185e6 0xaa42e0495b8016 0x24d649a86ac8b83)) (q (w 0x189a0a1c1430215 0x117a313c7510e46 0x2842ff49e382aa 0x7f610181fc8bff) (w 0x14ea4abc16712ad 0x484466453b881a 0x53e0a78210919b 0x25c2108c13105a5)))) (q (q (q (w 0x33436d41c38386 0x120437b42d38c52 0x120437d49e58dfe 0x120435849e78e06) (w 0x120431549e98d66 0x120436e49eb8c52 0x18dc25249ed8db6 0x12963a0878704e6)) (q (w 0x245c41b81930431 0x8661b083be8327 0x1ac24a1c3d31285 0x1b8a4f7c6b508fa) (w 0x25cc32149f187a2 0x11f437c49f389c6 0x5544a749f58e0e 0x27444e9863e929f))) (q (q (w 0x4ce09985e893ef 0x27e62ca847d0af9 0x13d24fdc37f0959 0x1f8a16ec3cf05ba) (w 0x19ea1f0c32107c2 0x4cc303467b827e 0x22409f80bc93fb 0xa6e14d863e93ff)) (q (w 0x12b24b1c9630eb5 0x4fc0834a0186b2 0x15c439385729407 0x15ce1fc85970b22) (w 0x18624e6c9cd0d7d 0xa6e14d81310252 0x191a502c3e30785 0x2f2503c6c30252))))) (q (q (q (q (w 0x15e23ecc0c10fb2 0x1b12504c65d0252 0x28363618a0b8902 0x283e2be84810b51) (w 0x10aa508c9670079 0x1214358442b84ba 0x285624286fa9427 0x276c3fb81bf12ad)) (q (w 0x55c3fb8058942f 0x55e0ac815502c2 0xf250cc4691145 0x6fc4ed4a1b890a) (w 0x13fc4cc49db8fee 0x287624286c29333 0xac250fc2bf0079 0x20425842b18466))) (q (q (w 0x4d42ed4a2180fe 0x4a443945db826e 0x28961b882e69447 0x271c311812f0bd1) (w 0x1be42408700825f 0x289e24286f8938f 0x1fd448082f70809 0x2082514c0030642)) (q (w 0x208600288fd06d2 0x20da47ec4c31401 0xbcc431888f02b2 0x1f363e684f290c7) (w 0x253a500c73d12d9 0x12d43e7494f82be 0x5644a74a2b8532 0x22be07688ae929f)))) (q (q (q (w 0x244a388c9110e21 0xca41a04911857e 0x20364068694945b 0x160c517c0d70769) (w 0x4a43624a318e46 0xa4c1404a338c92 0x23ec35f4a35819a 0x24cc04a871c91f7)) (q (w 0x28de2c783f68e3b 0x28e612a816f0489 0x186a2aec07b0ab9 0x11bc443461b8abe) (w 0x76401e446f8252 0x1bec23e87089477 0xbc61788830947b 0xa06066828b0501))) (q (q (w 0xe4c460807b0961 0x1e663cc8116947f 0xdb2520c4651141 0xb8413c4a438b72) (w 0x291619b83e884f3 0x9ca4fec5db13f9 0x1d5c3634a4789c6 0x29262e982ca8eaf)) (q (w 0x138c52386370769 0x16343c385970a3e 0x1acc23d86b48c6f 0x24ee4c1893a948f) (w 0x10e24c1c37313f5 0x4c4316443982f2 0x292e094864e93f7 0x24fa526c1290c75)))))))) (q (q (q (q (q (q (q (w 0x25643d14a4f88ca 0x250c3f781688f47 0x9cc3f785a282d3 0xb2c43f82449287) (w 0x140243fc5710ab6 0x10f42044a518a5e 0x59421e826908ea 0xf4c51a426984c6)) (q (w 0x45c39185e087a7 0x101c44788368813 0xbcc18b832111b6 0x239c38644758646) (w 0x12408445e18ae2 0x294e15d803c946b 0x2492462c8c50771 0x10ee27584e90876))) (q (q (w 0x217a275c3631099 0x23b43e249258992 0x90428e811694ab 0x2b4034811694af) (w 0x238405f40698126 0x296623f87048127 0xafc52dc68d0696 0x4a432681370bea)) (q (w 0x297e52c868c94bb 0x1bda530c3e50401 0xadc52d4a6388fa 0x297436481270bea) (w 0x299415c864c94cb 0x44252eca5d0d92 0x11fc3464a6580be 0x29a638282b714cf)))) (q (q (q (w 0x29ae02480df0211 0x10e2536c4830dfd 0x132c13e8a6705e6 0x239446d846b0a02) (w 0x29be1a1889094cf 0x29bc38288e114cd 0x197218cc8db0632 0x36a533c0a7014a)) (q (w 0x141206dc0d70196 0x132c2748a718466 0x160e2c183b894e7 0x1fe22e9c5d31019) (w 0x14ba406c38f06ea 0x11cc4784a758992 0x249649287e891e3 0x1c4b887f7141d))) (q (q (w 0x29de4ac800d0016 0x282a53cc2bf1421 0x129401e84051282 0xfdc35480570b1a) (w 0x188c2f4829f01b6 0x18fc43986c30d7e 0x23d4142833509de 0x1edc2648285066a)) (q (w 0xd2c1a183470fd2 0x13ec27240db924a 0x23d443944a58922 0x129414280db055e) (w 0x1fa206dc34b066a 0x36e06d82491386 0xd1c49f8a750fd1 0xd1c25c87e8894b))))) (q (q (q (q (w 0x252406d84a48973 0x102620486ac81b7 0x132c27dc23309d1 0x1026313840890e7) (w 0x132c204852f0539 0xa761fb85970eaa 0xdcc14e80911039 0x21cc25c84b70a0a)) (q (w 0x59c26581910fd2 0xd2c19a834701b6 0x64627c8a5081b7 0x36e06d829d8792) (w 0x10f621e894509d9 0x13f421e84fb14ed 0xb1c50e443d89fe 0x4741fb85970ae2))) (q (q (w 0x87c03f855d0236 0x1fa401e8373095a 0x59c2ba8249057e 0xa1427e843d053e) (w 0x10143fb8a788973 0x129421e81bf0972 0x249406d829d0322 0x646091871c81b7)) (q (w 0x68211ec2ad0479 0xcb414ec3150afe 0x28bc1dc81b30072 0x147c44a827704e6) (w 0x35c25185b70b6a 0xc561e783f48367 0xb2a196c0911175 0x75c122443d8f02)))) (q (q (q (w 0x129620d84e48947 0x1682111c2230a25 0x9fc1e1418b8316 0x111c1db427f894e) (w 0x1f1c13a444789ee 0x1dea149c2930d02 0x62400881b90452 0x2bc1658069015a)) (q (w 0x94c3544011858e 0x35c35a40698d72 0x13fc42441898dbe 0x1ed413841b98392) (w 0x1102114c55f0f3e 0x36a220c16308e6 0x1e4c47344a79122 0xd4c2c344b992da))) (q (q (w 0x35c2b983b90736 0xc8443f86e10b12 0x101c18884530122 0x1bdc0c988130d0a) (w 0x2974385825308fa 0x1adc35182b70d92 0x122415f864d0576 0x1e9c1a983b888a7)) (q (w 0x35c46d85310b0e 0x24437083450e46 0x204c342831108ea 0x193415d86b714ba) (w 0x35c4624475857e 0x11d453144e58e46 0xd2c382445388a6 0xf2229c45308eb)))))) (q (q (q (q (q (w 0x13e615b84ed88fe 0x184a27dc2bf14bd 0x1e441cf84fd8cfe 0x2154259828506ea) (w 0x135c52e87f90a0e 0xae436486a304a6 0x13f226bc4fb08ca 0xf941b987b30d16)) (q (w 0xf2415c86c9057a 0x13fe180890889fb 0xf8c30987b30d15 0x1b241cb888d0142) (w 0x13f427f83c90572 0xf453682bd09ae 0xc843a144d7857e 0x18bc37080e109fb))) (q (q (w 0xfda070c3d9079e 0xd1c07044ff94ba 0x1df437f84ff01c3 0x1c34473856f0906) (w 0xafc01e8a5d09ae 0x1a8c12982bd0d6e 0x135e27d82b90d92 0x13fe15f8a6d0079)) (q (w 0x12cc2cb87f90bc1 0xe6c470873507f2 0x94c15e86b714ba 0x13ec15c86c90d46) (w 0x1bfa26bc4ff09ae 0x120c06d86f70632 0x3843374319890a 0x121424186f70dfe)))) (q (q (q (w 0xf452e870d051a 0x1b2415e86b7057e 0xc6426b870b0572 0xafc01e84d70e16) (w 0xafc01e8a590572 0x184c1d3839681c3 0x1a8c1188091012a 0x1b8423e86f705da)) (q (w 0xa34386886507c6 0x3843268a5d0f66 0x1a12118c3c90d6e 0xc6639182ed8122) (w 0x135e070864d14ba 0x1c6426b84870dc1 0x11f42b486ff0dee 0x297411882c908f6))) (q (q (w 0x121c37b42318d6e 0x13ee23d847d0dfe 0xeac132826d04f9 0x184c385863911e6) (w 0x94412982850f66 0x23a416582c90e1a 0x1a8c26b87190ad2 0x11ec23e86ff0dee)) (q (w 0x13ec37086b714ba 0x245437042318462 0x38432680c701ae 0x1a3422985f484cb) (w 0x79611881e503de 0xeac38d423188ea 0x94412986130e16 0x9f61a1826d8492))))) (q (q (q (q (w 0x20da229ca5d0596 0xc5c136824502d6 0x45c37080c7121a 0x297438c80f709ae) (w 0x9b6070864d05da 0xa1c2ac8a570a21 0x9f40a782c70486 0x15a44d6845303ce)) (q (w 0x14c4f282ed04da 0x19c437686d700aa 0x1c14070864d14ba 0x79435b86a3080e) (w 0x28ba0a7c2310bea 0xd5c37084e507fe 0xe4c175835305ce 0x10142cf872f072e))) (q (q (w 0x25404b82ed0c26 0x99408b80910d46 0x1c643c3805500a6 0x193452e86710ad2) (w 0x117a136c44501c2 0x162c13ec3250352 0xe5c17582e702ee 0x1014343859f0e5e)) (q (w 0x24404a82ed0c26 0x3843268a5d022e 0x96447f43178d46 0x5dc28686130322) (w 0x1b5c17a858b00ce 0x193452e86710dda 0x167c173827d01c2 0x77a033c2650d46)))) (q (q (q (w 0x106c22981e112aa 0x9663518405083a 0x19e12c834700cd 0xd4c39b839b071d) (w 0xd0437083110772 0x1e9c2c680670fea 0x26b418b85310e32 0x15c029868d0d46)) (q (w 0x3843268a5d00aa 0x17d40a7826504da 0x1adc0f287050462 0x19c53486c880cf) (w 0x15c1a585f4829f 0xadc01e80e10c9a 0x19e0a780670d92 0x1fa43ce87750ff1))) (q (q (w 0xc844d2414f868e 0x1d54048811683cb 0x96603c85428463 0x293a132c2e105e1) (w 0xc3c40c426d9482 0x2992170c0bd0182 0x1f7c1e3406380c6 0x1e0c27a42f1878a)) (q (w 0xdd41b4430f8592 0xda61728a2c862f 0xb9c1ffc3310681 0x114e24d84f4883b) (w 0x11d617184c9096d 0x12de17183571101 0x135e101826705a9 0x274206dc26301b5))))))) (q (q (q (q (q (q (w 0x51426b44e58156 0x135e1ef854a828b 0x151a27dc13b14d5 0x102c0c5414d829a) (w 0x102e13184a68317 0x129e1338261000d 0x223a27fc7fb0c75 0x20dc1798003121e)) (q (w 0x1c542e745139226 0xf1407186208a5f 0x38e1d883c907b2 0x16ea1d8c55d0959) (w 0x25434c43d9845a 0xec08845438c16 0x1ae201dc0f901ea 0x6b207ac60504be))) (q (q (w 0x87425845479302 0x292c365454b86ca 0x15fe27f864e8abb 0x1c1a034c0690d25) (w 0x162e35086c704a6 0x21aa26ac37b09a9 0x239a2d0c99f0392 0x2744ff45e184a6)) (q (w 0x188414c86ba8beb 0x13143f242998f5e 0xee01d810a8c27 0x117a313c28d0d11) (w 0x1b120e1c4550386 0x11f4361462f8906 0x11f437d464d8d8e 0x19c615f87168cdf)))) (q (q (q (w 0x9dc14682130e19 0x21a422d467f84ea 0x100442d81c28d03 0x1a2615b83348387) (w 0x2fa260c4c10455 0x12b209ec027027a 0x8b6262822d144a 0x16ec4ac85cb05cd)) (q (w 0x6c40a6422d845a 0xde1398271006e 0x16ee0f981f710cd 0x241a345c2b713ed) (w 0x120c01e46a3804e 0x13b615d84ec8d6f 0x192a0b4c21302d1 0x1de2364c64708fa))) (q (q (w 0x27a236bc647090a 0x8d405f46e18576 0x138c31042358186 0x32e4b986ad0196) (w 0x662271c65f022d 0x24cc30a4199897a 0x94435f44bd8d96 0x270434c465f8c16)) (q (w 0x1bde0fc89368ddb 0x29c237fc39b0629 0x126446e4705846e 0x1c3619c89468e17) (w 0x1e8a38ec2e50fd1 0x267c2ba81990466 0xd641d183928333 0x172c3a688568467))))) (q (q (q (q (w 0xf942ce457586b2 0x167629e871287cb 0xfe22e5c2bb0d51 0x25b42e547138b2e) (w 0xe7c38980950ab6 0x13942e986950d96 0xe7c1fc45cb8c0e 0x156c25144e589ca)) (q (w 0x172c01e84e50b2e 0x1a543658607012a 0x28c32e44a38ba6 0x176413a44e5813a) (w 0x6662d081988b97 0x24b44a3818f12e9 0x17664138862831f 0xc0e3c5830305cd))) (q (q (w 0x46a39bc8050b2d 0x8e4086409f813e 0x23e0048049011e 0xd7429183dd0e91) (w 0xee211cc2e3122a 0x11fc35a452381ae 0x191c0ea86da8ef7 0xc942d64783942a)) (q (w 0x1f403c88088b5b 0xe3c1ba87e88f23 0x123624687768f47 0x1dde46c838d1181) (w 0x1ebe4ad89591259 0x1a1a3d9c19d04ed 0x1ed641b8913003a 0x17463f488e10ba1)))) (q (q (q (w 0x12fc1c983b109d1 0x25439143b186b2 0x1f7e09d88f88f8f 0xe3a20ec2f30839) (w 0xa9c00644a5894a 0x106c51f47e58546 0x1ec1cc47fb871e 0x12a625484ad0836)) (q (w 0xe3c3fd841b0a95 0x902254c4a909c2 0x19a120c11700aa 0x11cc28340678576) (w 0x3844bd47fb853e 0xe7c52a40e18d1a 0x38212fc13504be 0x169a033c06714b6))) (q (q (w 0x3860d084630a92 0x6d401880470539 0x1e9c07e8275076e 0x23a2018c52d0abe) (w 0x65c348404791da 0xe419780e081fb 0x1e1c31383b7036e 0x188a070c8e90ad2)) (q (w 0xb8c3f44197819a 0x183c2ec860c8343 0x6ca0dac47b08fa 0x180c1fe860b0426) (w 0x21e42bd87d306a6 0x6d4307860d007a 0x6d623d847d08fe 0x180423f834b0c21)))))) (q (q (q (q (q (w 0x19a171c2bf053b 0xf3429f432f925e 0xdf404744638796 0x274a047c0df09f6) (w 0xa72171c5db05c6 0x2324033429d856e 0xa7614e82088a5b 0x17da29fc61b00cd)) (q (w 0x18122a4c64f024e 0x12c403345a7812a 0x176e450893e8963 0x111a300c2b50e55) (w 0x181a223c7a70f3e 0x4dc00742e385c6 0x288c2dd461b8cba 0x3020f9c1f303ee))) (q (q (w 0x22a4045830b005a 0x35c2a8402d82ca 0x84c125803683ef 0x1e940334037830e) (w 0xc26184864e830f 0x19a185c36100cd 0x1314033421b8436 0x12ae255806686c3)) (q (w 0x19a256c4ad00cd 0x100403344af895e 0x101e24c84068803 0x19a261c4c300cd) (w 0xd74033435986b2 0xd7e1af806686bb 0x19a1b3c36700cd 0x12fc033436586ca)))) (q (q (q (w 0x87610e8066897f 0x1012262c81100cd 0x20d403344058932 0x16ee44580668aa3) (w 0x19a313c86b00cd 0x1264446468d914a 0x1e9645580668d23 0x19a396c72d00cd)) (q (w 0x172403344298852 0x8be11780668b93 0x19a3d3c49911bd 0x229c033480590ea) (w 0x206624c88929023 0x220a41ac4991185 0x1d3403348498932 0x72e0e580668e9b))) (q (q (w 0x19a2c0c4990b01 0x2354033478b8f16 0x8ae115806690ab 0x19a11dc4990475) (w 0x12641d647638ec6 0x133e24c84ce875b 0x24e21ddc4990775 0x16403348578932)) (q (w 0x216e4b0806680b3 0x255a434c95f00cd 0x12642cd486b8932 0x21ce24c89648b37) (w 0x19a43ac8c100cd 0xc340334305860a 0x21e64be8066861b 0x19a13dc27b00cd))))) (q (q (q (q (w 0x4b4033461d8c3a 0x21fe4df8066825b 0x277a422c84500cd 0x23f403348838932) (w 0x223624c8a169117 0x19a26bc49909ad 0x1264410415782ae 0x224e24c8a289043)) (q (w 0x19a452ca2100cd 0x18dc03342198432 0x1c4638880668c6f 0x234a134c49904d1) (w 0x126426948a78932 0x22a6498806689a7 0xc5a13fc27f00cd 0x214c03343178932))) (q (q (w 0x16862d0806690a7 0x19a0e1c1c300cd 0x130403346138c26 0x19fe24c867e8983) (w 0x19a2a5c54b00cd 0x1744033422d845a 0xf961f280668ba3 0x19a24cc49911c5)) (q (w 0x1ddc03343038606 0x6660cc80668eef 0x19a1d8c3b100cd 0x20bc03345758aea) (w 0x8ce1198066905f 0x19a11cc23900cd 0x260c03344a98952 0x17a64d985e880cf)))) (q (q (q (w 0x4ca455c7570d69 0x236c4314133826a 0x28aa460c009000a 0x3dc4b648c384a6) (w 0x1fbc27948c58ad2 0x26c436e47ef84e2 0x1cc07c810c8dbb 0x151400b814a9193)) (q (w 0x202c43b40178a22 0x4843f3414b8556 0x1e363c682d48a8b 0x852405c10500c9) (w 0x8563018125026a 0x151609885450d29 0xafc33e8a610f7d 0x21dc43889068f7f))) (q (q (w 0x1a54155878d04c2 0x179401587bf149a 0x151430f8865092a 0x241a015c11d042a) (w 0x52c43b8871016e 0x1a54155878d04c2 0x52e015811d149a 0x2f224ac08d0ea5)) (q (w 0xabc46b8747032a 0x125408884fb055a 0x207c09e47bf80ca 0x46c06e80ff0206) (w 0x40e3df804911ae 0x3744de89c50e8d 0x52c08180270052 0x187a015c02b023a)))))))))) (q (q (q (q (q (w 0xae01581038a8a 0x180c15c81350d29 0x49431d413d8056 0xae0158603027a) (w 0xac2f281270c75 0x4dc34a413d8572 0xac2f2813d0297 0x1a5404f8a4c8057)) (q (w 0x3fc04482d50caa 0x40c024811d020a 0x4140d380c4820b 0x21c202fc05f023a) (w 0x13ec46b41058546 0x18c0828695149a 0x47406280bd11c2 0x17c03284950206))) (q (q (w 0x12b202fc103023a 0x27c32a410580fe 0x235c05f808901fe 0x40c02481a7023a) (w 0x12c43b8695149a 0xaca04fc05f0206 0xaf408c8a03038a 0x293446b80df00ca)) (q (w 0x40c015811d0586 0x17c059809f034e 0x98443880648057 0xac34a40df823a) (w 0xae04f805f01be 0x4740158495017d 0x46a015c103034e 0x1a5452680dd0142)))) (q (q (q (w 0x9c081811d1056 0x235a02fc02b0052 0x37408d80b10cf6 0xac0138103023a) (w 0x2d43c6409f80be 0x47404f8a4d0d2a 0xe4a058c02b00be 0x41c05881a70776)) (q (w 0x2d608e805f0206 0x2c405a82330ea5 0x12c43b82e0816b 0x40c08e80b5009a) (w 0x2c404f8a4d0d2a 0x2dc43882d48163 0x2d6081811d0116 0x12c02e887705a9))) (q (q (w 0x1a5405a80b10222 0xac02f809f149a 0x20e4015c103023a 0x85401585e50296) (w 0x1763b5867c8057 0x17e34e847d0d41 0x27e239822f0fd1 0x36a058c1c50881)) (q (w 0x138406d40b591c2 0x141c0e280dd892e 0x37e05a880708e6 0x27c06f80b110d5) (w 0x21241ba858681ff 0x135c4cc82e7100e 0x3fc0e284731142 0x27e04f80df10d6))))) (q (q (q (w 0x21aa06fc34b025d 0xa7c43940ff855e 0x7fc2ed410382ce 0xaa406f411988e6) (w 0x130c3f4413d855e 0x4f4239886b0a06 0x52e1a58334827b 0x37e09e826301bd)) (q (w 0x8561a7886511e1 0x36a117c483143d 0x23c4159c3e70756 0x98c06f813505c6) (w 0xacc17142e1827a 0x98c06f82150266 0x8bc3624133827a 0xb8409988f3045f))) (w 0x98c06f8215066a 0x7d44ba40df827a 0x99c163128e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19948973277228446670471174),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,239478555724302879372056982676053456799775627191435274),(11,252569993078376515249381892130),(16,1044962122310992040),(21,442401),(22,65288783476248604570755216),(24,567608602161276513951392656056229189337105),(27,427413762655321143917864083924467887513646),(29,4462669911486872350414054800654482),(30,1425454),(35,4612082370932684226592),(40,53199082463666751790989448),(44,9298276030114096889970),(46,3624255518),(47,16108011574),(49,8117414166479464726673),(51,121510330515570),(52,1116998273186873401),(55,282270278373146871828672757766),(57,8117414157133615882380),(71,544759207414955676838015410315),(73,8154181540642708160648),(77,720663362091032723),(79,139104395944109),(88,9335169526511208734893),(90,139104932995293),(101,8043618172539943247899),(108,122407096840672632358789126),(109,139104932995288),(110,9335174032310597943472),(111,139104395567137),(112,1393949039022681677936019624959045249339228186),(113,66196141946249932333359162),(115,1134987379708313724),(122,9150422813657874776121),(123,3383607),(126,127006882013353),(127,9335169526507383267443),(129,9335169523759543853171),(130,1098993768202395762),(140,1139543209829433517),(143,10551785325185745502233),(149,864776894657339417),(150,131951999467550),(151,105563586428961),(153,9187564045975429071021),(156,2454431560583041301546289728946210),(161,66498041368780108440174737),(162,869298093518168209),(164,80273610948643),(165,132504037343265),(166,262473513392659557448776220682),(167,139104396075227),(168,549957784193497929607120731413282958934050),(169,91819019944070),(170,94018043199622),(171,74962293205176722878677106),(172,124804368777350),(173,14905419600110310195234),(174,92918531571846),(175,95117554827398),(176,99515601338502),(180,37783396492986988307603485),(182,11437526291494759424041),(187,14295441555),(189,623993417178057513059625566343),(191,95668787273862),(192,126455112851590),(193,126455515504774),(195,1062978720179241074),(196,8855419042361449373723),(197,277330306866150144393750085666),(198,309521584070535900715876286496),(199,9187564045975429071022),(200,2398346975798534291481),(201,136355549864162),(203,7084252335878412132379),(204,1139547609688113266),(208,1974473),(210,1139539913509134509),(211,1777718),(214,837765199746654346),(217,2332739577330310856679650824142879),(218,65287602587364466652078104),(220,130307833176253),(222,98967926169768),(225,75264303281175584350568562),(227,544755278406032920444406988938),(229,118760745885810),(234,37782289463144991374442527),(241,309521584070535900715809177632),(242,129207784661131),(244,123616834470152191827386402),(246,1139544860908855453),(248,2271877479334687806636249575604240),(249,58035080966602087740874785),(251,94905288935630121780789279),(254,869293696008462448),(256,16174973073),(259,65289410719586457463455889),(260,86871620321313),(264,562998336295469085),(267,11289920815357093109778),(268,120960977551474),(269,99517816004722),(270,102816350888050),(271,102266662445202),(273,2312442301262406305528384630046738),(275,114859759342597481028821024),(276,126035128903319903525101618),(277,1121530463406276722),(278,626464158805286995980201558130),(279,128655746654272),(280,1950141653927059482),(281,117108257243250),(282,7969808679346279465096),(284,71032472535632734613201010),(285,1135041810500395123),(286,76473560930495114746503316),(288,7890565457472423925014783756255249),(300,120960977133715),(301,11806479223652350337056),(303,544971292194054161),(306,13490135175),(308,1121528811319795827),(310,1139543212648005808),(311,136352328261805),(316,121510666248348),(317,1139547610694869106),(318,129207784300683),(319,9039895508444775866482),(320,27808651491859996669722653),(329,7708093146764150929878369727389722),(332,1135009371148263485),(333,105563720744993),(334,869281599701917720),(336,1135026963468754974),(338,14497234967),(344,7084401006901038776476),(361,8486484144393913065499),(366,4612208486017848016928),(367,14794739153262386675778),(369,105563317084184),(374,1892375),(376,9298145413631751454874),(383,15532626932808100134920),(385,1058472920589369458),(386,128107802738802),(388,1116979579207753758),(389,14698569842),(390,14698487922),(391,37783211917445566571085856),(394,1585335794418778144),(395,1103501769634365555),(396,10552577991707524857887),(406,680094123415560218),(407,1058472919313989746),(409,129207784546474),(410,105563720646689),(414,131951998918686),(428,14295916658),(430,120410819158130),(431,117112149532786),(432,139104664068210),(434,14161174642),(435,120410684416114),(436,1053962173867933834),(437,4125806661722910743014263376384913609589063714),(438,931043344219167655751412285492),(448,8154420235271450837128),(449,1697892797673570336),(456,945868085222645907),(470,9298280537015010918515),(471,112163474890905),(472,1121515068766765170),(478,986407079274307734),(489,4612095886679368613917),(490,15053106169082238533698),(492,1139531664017686696),(494,121510733349021),(496,9298240006267967594643),(498,1139527816330846322),(501,720663362091008147),(502,36573843362462369485094944),(505,121510196502728),(509,4464634533977927385120),(511,1679558),(512,129208120270962),(513,15705358563),(514,15436898419),(515,15705333875),(516,86446239720617418101612566),(517,1139547611097555148),(526,15503884488),(532,1139527814250438770),(533,11806461178465904492561),(535,87418892345390),(537,37783212025555599678210098),(540,1121523314097250473),(541,9187564034978970435768),(542,414366903604477984),(543,136905372786914),(544,9335169526511208628397),(545,92368641532038),(547,126035128862779262621941786),(549,13651113095330942828587),(553,114852565067372189482188851),(556,8855274911783164182555),(558,7121294485151041167390),(561,14315123812294747291714),(567,3394610777814940999711),(568,544755279439118145865691332752),(570,1139547609620979900),(571,76171514199765411257778348),(579,15772475611),(582,4612194975766842581024),(586,86321931657361),(588,9298280541963484373107),(590,5050894460773731803735194545209366),(592,544759813427198308464242081834),(593,9150449835258994491423),(594,9187577554025263595730),(595,869296444452053127),(596,9187528014428221104242),(597,134155586650226),(598,134154512908402),(599,1099002567986659442),(600,124258908258418),(603,139102919499930),(604,309519768837001462063827255318),(605,23624097824),(606,792356585627693820366824071199),(607,136905641074802),(608,1121525514999603314),(609,139104664330354),(610,120410080493682),(611,8892199937224012447774),(615,9150688572223633391731),(616,138553096110173),(617,1135041810433212531),(618,1135043461982658740),(619,9335169526510470668403),(625,27808651527870649867649046),(626,864775251229229120),(627,1035908187906162735),(629,127008291078291),(630,1532017),(634,1711436585662898236),(636,1581169),(638,1058466322378367130),(639,864777997994369054),(644,1058472916629209118),(645,15503417491),(646,14351864145614343323654),(647,13651153631026661179442),(648,14315123789751604543522),(649,127008761348270),(650,14942159955973048975366),(651,15089733908562725388294),(652,15089887040847405711394),(653,3449143),(654,3514655),(655,3547451),(656,37782916774058281973399612),(657,12765556771658043711519),(660,3449113),(661,3547417),(662,124259512238194),(663,15906537674),(666,136905573728409),(667,9150666051479267909830),(668,9335174029561080512725),(669,277331515939561726010775109666),(670,129207314882773),(671,126035128894303908177338399),(672,139104395960477),(673,981868287690530839),(675,6862999541770848927915),(676,1116979578671136801),(677,124257364500594),(678,3186995),(679,1135006073687965820),(680,1017933926604423282),(681,1589839395724034140),(683,19260997664),(685,3547447),(686,1116998271308333089),(687,3416379),(690,1693419988129865753),(691,80273610948675),(696,3547457),(697,4464621020978478514208),(698,1017930623036211314),(699,14942313105852063088706),(700,711649014735487006),(701,127008761045127),(702,1035908187906162790),(703,1116998271307816990),(704,136903829037171),(705,1292583126337929242),(706,3039579),(707,15503917266),(709,1117024661869035577),(713,116009685147786),(714,1080944184179867760),(716,702641815480746012),(717,76171477031524700146016371),(718,129207314882764),(719,132506923581645),(720,1139547609687761010),(721,14020088512500852293692),(722,139103993176234),(723,6862873374452841963543),(724,1053922586415644778),(725,37782289566731082144284704),(726,129758144094347),(727,86871082803233),(728,3416435),(729,3449203),(733,9298276030116244635762),(736,1139544861915488429),(737,11806208973589243494429),(740,124259646742642),(741,37783211921946417352228890),(743,15906537672),(744,132506655105138),(745,136352327991353),(746,1116980128896458806),(748,129208120180870),(749,1139543212715114672),(750,86871888756769),(752,96718677800160054364004384),(753,4612095881731566338080),(756,1116998270368292880),(762,6789108968389117878408),(765,1116978479696125980),(767,87421308977176),(768,8707921672961107804332),(777,1139531664151781490),(781,7084207329024163233825),(782,1058472919582457970),(787,1139547610761887858),(791,128655745876015),(793,1117012564556595289),(795,7160294752586536697617321420095547),(796,1139539913106628796),(806,131956831944768),(809,1053962172860866698),(810,80273610948662),(812,837749804301860922),(814,864771402066083904),(815,8043645190834743615543),(817,981864992377716826),(819,1292568831210225696),(821,284744042757759830836367278102),(823,138553901154417),(824,16108011679),(825,9298240006267967594700),(827,16712081625),(831,777502511240898437642916806682),(832,71335294236808805858263178),(834,1892502),(835,1228935),(836,96217871810593),(837,96217871876129),(838,76171477279255118197964914),(839,123615100291544634567647238),(840,981903480251269235),(849,53199119357155449502834823),(859,1425515),(868,131956831666206),(875,126456790499358),(878,131957100593242),(880,128658296922170),(886,981886976972283931),(891,9335137998015349252265),(895,1585386374235381792),(898,139102986379445),(901,9298280541962477576307),(902,1121528813870227632),(904,8523382169133691535474),(905,28991750176),(906,1654985),(907,16108011694),(908,3383583),(909,1121528813870317752),(910,1974477),(911,1117019161626460249),(912,1117024659184681049),(913,10551947470165694996502),(914,708176663915671796788658446358),(915,3449209),(916,132506990280809),(917,8707921672960638042284),(918,1058473471284658290),(919,14564294809),(920,122407096840658888262115334),(921,28790423584),(922,544999332492279840),(923,1589803657770450986),(924,8486484160886587252763),(925,396334361475235862),(926,3088695),(927,2892087),(928,3383611),(929,986399382491603098),(930,594245071879327059109264850984),(932,129207382008018),(933,14161625239),(934,124259378307186),(935,1654919),(936,10551803340134145040406),(937,1736849),(938,3547423),(939,8855301932278463569979),(940,127008089776263),(941,16108044518),(942,14564360390),(943,14698463371),(944,109411071475728),(945,68312389324379838768627766),(946,11437526296992653131814),(947,1646742),(948,32947139632030936394186758),(950,2629947),(951,1445688469694595114),(952,37781330205429911647502367),(953,1139543212648317130),(954,134705946779861),(955,571996609321626418329808846962),(956,12952387614),(957,131953878057007),(958,3514721),(959,128657491845258),(960,21542699040),(961,5111736738430579021288643240517664),(962,120410079993883),(963,3383643),(964,1589821252104241226),(965,1058472920589443186),(967,36574286156372784414244886),(968,129207314342035),(969,2629943),(970,19647073926779507122053142),(971,9335137998562219237521),(972,16926990787607296603275286),(973,2547999),(974,139103053766856),(975,3416445),(976,18136064257745605194104854),(977,134706349408454),(978,139103389261938),(979,76171514199764863985320051),(980,1085494517078286505),(981,120960977617035),(982,131957100101662),(983,9187564043223227007144),(984,8486340029205837258813),(985,1414224295198343194),(986,15503999150),(987,9335174027361318961352),(988,16108044391),(989,131955959578768),(990,16108044462),(992,138554573168812),(993,16107872400),(994,11806208971939372072977),(995,86441553675610017862246425),(996,3383667),(997,8523341566356220010522),(998,37783211994006760236449824),(999,37783211921949166198521888),(1000,4665429634943577759864229121458310),(1001,15772377223),(1002,9298275992726473170974),(1003,3088755),(1004,455612715245090992391564951686),(1005,9150639008432972570679),(1006,571996609764109550677930729494),(1007,716158662482206859),(1008,1116976274834137143),(1009,120960977551507),(1010,869298643206906003),(1011,12952453150),(1012,1974484),(1013,36574286102347181071794201),(1014,16711884998),(1015,37783211994004011390222378),(1016,15772205195),(1017,129207784136843),(1018,15772377286),(1019,1139543212648317098),(1020,1139544862318485724),(1021,1139543211641364653),(1022,13651108582383788974135),(1023,1139531116342493384),(1024,139104060407989),(1025,11585073225236054728730),(1026,75264524660127114651353202),(1027,139104597278893),(1028,129207314825370),(1029,57128238951367436309504136),(1030,76473450479735696512426182),(1031,14497161366),(1032,1062978720179503218),(1033,1892554),(1034,7084252354570109820987),(1035,3394610785512663367712),(1036,1040451375187173491),(1037,121510129402006),(1038,14832779414),(1039,16980320444),(1040,119856834863219),(1041,120410617364630),(1042,121510196510920),(1043,15772475531),(1044,139104060383445),(1046,891800697821118603),(1047,120411019985010),(1048,112163474841735),(1049,14496743507),(1050,119861264588915),(1051,15503999142),(1053,157786093322272),(1054,120410617782426),(1055,27808651491856696322809878),(1056,127558852616358),(1057,15503794342),(1058,1099007517198532722),(1059,7708108006276379231926934898696224),(1060,9335169523761758806131),(1061,1085497268139204777),(1062,15503868054),(1063,1558314196654440474),(1064,3394610785512663023642),(1065,1121520566325100658),(1066,1017933924792418418),(1067,9297807598024261525520),(1068,139103993348301),(1069,120411019862130),(1070,837768498281513018),(1071,1121530463808970968),(1072,16926990841650492131721238),(1073,127008089653382),(1074,139103053611165),(1075,810742502202261534),(1076,134155586986098),(1077,9335169526508390031475),(1078,7969898751338826875028),(1079,55616491349509745386070151),(1082,1017928976990093426),(1084,120406859235442),(1085,86742604520875811462660118),(1086,1666456664415027250),(1087,131956630470770),(1088,1139531116342476954),(1089,1103508916930281587),(1090,103916332540050),(1091,12765561280205473407007),(1092,1058466873409683661),(1093,139102516559986),(1094,626472622171607639805522198643),(1095,118760544723082),(1096,1139543212648243404),(1097,8670956105228142829683),(1098,3514715),(1099,1058466323049701515),(1100,1085497268072095913),(1101,132506655146185),(1102,136904701657289),(1103,127008090169494),(1105,9150670557827942441133),(1106,124255217016946),(1107,76171514199764863649734771),(1108,1058473471284396146),(1109,8855301948774091194429),(1110,98416425255046),(1111,1058466873409265803),(1112,1085496717980950733),(1113,15503802503),(1114,869298643206905995),(1115,120410684883144),(1116,127008089751687),(1117,414348759984717846),(1118,128658296782878),(1119,120410080870554),(1120,136904701477011),(1121,309521584070553915114050027549),(1122,11843327641718031310870),(1123,131956899258512),(1124,4462669911486872350414054800588938),(1125,28790456352),(1126,562982392370028573),(1127,136904701452438),(1128,136901546647641),(1132,1040455772025503878),(1133,16711885004),(1136,1810649),(1138,1139539913106604205),(1139,11806479192865622130720),(1140,11806479192865622065184),(1141,1139539913509396685),(1142,21542666272),(1143,25569230880),(1144,1139543211641249949),(1145,1139539913106366621),(1147,7084346957107501006992),(1148,720663362091008139),(1149,981890282084319265),(1152,8670987639222433071242),(1153,9335169526511208620205),(1154,120410617364573),(1157,1139544862318100653),(1158,14698496154),(1159,15503925460),(1160,127008760914054),(1161,127008761036934),(1162,15772377242),(1163,15571149026),(1164,129207784661162),(1165,279794095952418218034696757270),(1166,139104597410009),(1167,1777875),(1168,1062978719844040904),(1169,131956228046992),(1171,11437499272096421175334),(1172,15571148966),(1173,15638012054),(1177,11806208974138932191257),(1178,981886983817895994),(1179,9335137998015349260457),(1181,972892980246724760),(1182,8892141388779454971934),(1184,1085496717980590253),(1185,309521584070553912365539541018),(1187,1121528814205984944),(1189,15772377289),(1190,1139544862318485692),(1191,9298240006262598221958),(1192,1116991675178483832),(1193,134704671662230),(1196,124806650757288),(1197,98967590600871),(1198,1116961434917298230),(1201,1080990369574109323),(1203,15705358383),(1204,1121528813870096557),(1205,1040418382992457758),(1206,11437499272096421175318),(1207,810742502202146832),(1208,98967590625448),(1211,1035926881885814886),(1212,1053929183887835183),(1215,94018513068170),(1218,193522435842080),(1219,129207382007955),(1220,21140045856),(1221,117570471175457090184601610),(1222,132506923409578),(1223,1085496717511073962),(1224,1085496717511114909),(1225,1058466323049455763),(1226,262474119626695491017844785186),(1227,4612095878431219376150),(1229,23624130592),(1230,1139543212648267893),(1232,11843327642267988451354),(1233,13023919262985399754778),(1235,1058470171944370350),(1236,1116978473857392668),(1237,1135043460169924701),(1238,11806208971389213605905),(1239,1134986279256449055),(1242,1062978719373934731),(1243,981863889644150815),(1244,4612095878431152193553),(1245,711631420401696798),(1251,136355147202680),(1252,8043649714780571410522),(1253,1135035763588415581),(1254,981890282352779328),(1255,1053921484755820575),(1258,981883686357368922),(1259,1116994972370542650),(1260,1135043455740772441),(1261,76473450479738993235148974),(1262,9298140900131283918875),(1264,15503917206),(1265,8670987639219748421766),(1267,138554170458236),(1268,128658297012282),(1269,128658296766492),(1270,128658297274458),(1271,131956831895610),(1272,1117012562409136157),(1273,981871590654828571),(1274,136355549855864),(1275,105563720712225),(1276,1080990364205138054),(1277,1080949679992610849),(1278,105563317993505),(1280,13909362977973501091862),(1281,56825306493165181198278796),(1282,1139531116342124698),(1283,1035933478015516705),(1284,7084261373319203307553),(1286,128658297061440),(1287,1053968766440915078),(1288,15705358510),(1289,126456319918127),(1290,138553901154351),(1292,9150670557278186627245),(1293,1425511),(1294,126456722620463),(1295,1302574),(1299,136354877866031),(1303,12765561280206010277919),(1304,27808651527885493341773846),(1305,1053947876525031457),(1306,66496823744058005491163275),(1307,27918041120),(1308,11437526317883373985814),(1309,11879669806),(1310,138554573111420),(1312,1139543212648112304),(1313,1010272715659251607974130942004),(1314,121510666338460),(1315,131957100331066),(1316,11807033183448947097632),(1319,1139543212648104124),(1321,1531950),(1331,864778549764112448),(1335,139104396075225),(1337,1139547609688113333),(1340,15705358495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fe07f80b511e1 0xabc07f83e50fd1 0x466154811881ff 0x294a09ec1f50d6d) (w 0x1ac40d2821592ce 0xf44a086e0834b 0x69620281a5090a 0x228c06e891d01b5)) (q (w 0x11cc242803d03ea 0x36c41487e881bb 0x15a42e182530df2 0x1b0c14588030e82) (w 0x11cc06e82d30c52 0x27c08c80ff01be 0x65c35f40dd834a 0x293c13c8506832f))) (q (q (w 0x11cc0998969080e 0x12cc4cd85008267 0x15bc393877d09b6 0x1a435482c70ada) (w 0x69624b84270d72 0x188c1fb80cd1345 0x98e3c082c70d7e 0x26a412980cd0dc5)) (q (w 0x165c28f8803032e 0x6941e4826307ee 0x40c4358285038a 0x37404f80ff0266) (w 0x33623980df0232 0x201a081c38309b5 0x4cc06688491106 0x3fc04f847301ba)))) (q (q (q (w 0x3761298102819b 0x18da05ac0b50b41 0x1fa41fb82bf0986 0x1c044f881038d6e) (w 0x40a099c6310dc6 0x37435f86c5139a 0x3fc06f809f0266 0x61c24b84270232)) (q (w 0x11cc22085db037e 0x40e06680b5019a 0x4ce281837f1489 0x71428380ff013e) (w 0x372081c4730206 0x141c35c81c50e52 0x65e06f84730ff6 0x1acc06e813d0e51))) (q (q (w 0xa7c099413d8d72 0x37c04f8473027a 0x37e081819701fe 0xdcc4a688450161) (w 0x37c19b83e90986 0x33407f809f032e 0x4cc28340b18206 0x2c4354829f01bf)) (q (w 0x46407f809f08e6 0x2c606680b50206 0x242c0e285d10881 0x2c425984730a02) (w 0x2c606680b5019a 0x3fc058828501bd 0x36a04fc473013e 0x2a058c75b0cee))))) (q (q (q (q (w 0x31205ac26104ce 0x4842cc40c58336 0x37e093800e819b 0x197207fc33d0ef1) (w 0x4d4095410391f2 0x4c4314411985c6 0xc343ce412b8d86 0x229403d88788263)) (q (w 0x1a72099c8550a5a 0x21a209ec69f0902 0x65e099852d04fe 0x1c4432a88970279) (w 0xc2c41e88db10b6 0x66e099852d043a 0x66c075833707dd 0x1724099830b0b76))) (q (q (w 0x165c118881a81d7 0xe6c07583f507be 0x3bc3b1863b10b6 0x4cc185802b01e2) (w 0x4c42dd40eb8792 0x3be18585c90336 0x65c07780c701d5 0x3be063873a81d7)) (q (w 0x20ba098c1a710b5 0x4c432a8079034e 0xc2c10c83c30086 0x3b445d863a8263) (w 0x20243c880c70caa 0xc2c01585870806 0x216c09883c901d6 0x3ae0d3882f0122)))) (q (q (q (w 0x1c6c42f82370f5d 0x1b92098c1f903ea 0x1afc47d865f0972 0x66e12982c6832f) (w 0x69614c88150d99 0x249a0e2c5cd108d 0xadc30041f581ee 0x8c63c483f6843b)) (q (w 0x15f211bc0d70b05 0x98e2428967064a 0xf211bc2370e45 0x10c084427989ce) (w 0x1adc4e7427f807e 0x4fc51a429f807a 0x69414c86a88553 0xa660e385dc834b))) (q (q (w 0xace36f847d0db5 0x1c9436542d3846e 0xa6608e829885c3 0x7c1a083110461) (w 0x8c61ac8752803f 0xd0419287e913f1 0xe2403e80a30bb2 0x7a186c359071a)) (q (w 0xcbc38b434f879e 0xd641c687e9003a 0xe0e03e830d0152 0xaec09682d313dd) (w 0xd043f483110706 0x2a4104801d065e 0x2441ac8231061a 0x8c61c6807d06a6)))))) (q (q (q (q (q (w 0x12e2169c0cb1175 0x19442fe863d04a2 0x1344169863f0c76 0x3e415b8147038e) (w 0xc10480910576 0x1f418b87f90152 0x190c150801e81f3 0x26dc1a789ae803f)) (q (w 0x1fe407c803d003e 0xd4c05482090f86 0xddc172807d062e 0xe34118869106e6) (w 0x1fc400740f98712 0xb9615d803d00ae 0x1962084c1410211 0xb943f880e7132e))) (q (q (w 0xb943f8866285cb 0xb943f8857885cb 0x1fc406f857885cb 0xb943fc87c281bf) (w 0x24407c80a301be 0x1a441b9807d062e 0x37e1c4838d0462 0x148207cc7f913f1)) (q (w 0xa0c2308311050a 0x31c32c845708be 0x39c1e784e31462 0x22b4431866301f2) (w 0x28c4bf857902b2 0x1f418b83530122 0xe34118869106e6 0x13b435d40f98712)))) (q (q (q (w 0x24411b834f0e12 0xadc0cb86ac8507 0x1b7c23f803d0576 0x24400f82830d32) (w 0x37c1a5823106a6 0x3e405483410622 0x140200fc38d00fa 0x1b6c0cbc837089e)) (q (w 0x14e2141c34108fa 0xa0c36f42e5832e 0xc36251863e8507 0xadc2e982e10ae6) (w 0x24423f803d0576 0x95c00886c685c3 0x62438380d5056a 0x1bac36a866d0c22))) (q (q (w 0xee4170864b0d42 0x15c43aa852b0f0e 0x2441fc85970b1a 0x11f40cb871e8023) (w 0xc4400887210682 0x7c17282830682 0xd4c07c834b0682 0x1a441b9807d062e)) (q (w 0x37c1c4838d0462 0xaac02840118b26 0x642e08505059e 0x6608e80a913ee) (w 0x15e406681ed1411 0x253a00cc0190146 0x4400c80a30696 0xe34348837301be))))) (q (q (q (q (w 0x1f411883170712 0x18f409286048033 0x4940da8610803f 0x7a028c9f701fe) (w 0xd2c4fb8051056a 0xe2400880df0032 0x1fd41c687f10462 0xaec3554011871a)) (q (w 0x164c41b875a8033 0x44203874b0646 0x7e1ab87e90616 0x1eb2028c0111179) (w 0x33600883590fd2 0x18fc2bf84b90ca1 0x1de431e8501066a 0x10fc1a584910576))) (q (q (w 0x7448981cd0f5a 0x101c1b98837083e 0x1440668691062e 0xe2403e80910c76) (w 0x14600f8011071a 0x1b8c35f82530971 0x12d43c740cd846e 0x33606686b900d2)) (q (w 0x37e37282370d75 0x33434c82370d25 0xadc280833501be 0x12441a082bb0622) (w 0x107c489843f084e 0x27b2066c34b080e 0x1a2406fc9e9046e 0x60c15d83410622)))) (q (q (q (w 0x3360b5834b019a 0xb4c49a82370db9 0x60e489818281f3 0xa6a0cbc01d0576) (w 0x60c0cb80f9056e 0xd0418880430552 0x7405480cd0f86 0x1441a98091111e)) (q (w 0x44203807d062e 0xe34348837306ee 0xa6a066c01f0712 0xc4406f811d04fe) (w 0x2445088341056e 0xdcc1bb805106a6 0x7c1c4838d0d22 0x4420380cd106e))) (q (q (w 0xe341b4869081bf 0x7c06f80110712 0x101c0668837042a 0xaec3de40cd8022) (w 0x3341ac87e90022 0x1b7411b8a4681bf 0x1fa41a983410622 0x7c04880df06b2)) (q (w 0xe3406680510022 0xcd415b829e803f 0xd6402880110ea6 0x287a008c01f019a) (w 0x121450f401f88fe 0x33615f88d880a3 0x37e00880a71221 0x18cc1e8810f0bf5))))))) (q (q (q (q (q (q (w 0xb1c1fc83f7050a 0x10ba07cc5690b1a 0x3e407b824304c6 0xd5c1948043007e) (w 0x1fa41a1837706e6 0x1f4048840701be 0x1fa206fc011014e 0x29e206fc0df06b2)) (q (w 0x1fa41b8837510be 0x1a9a06fc01101be 0xfe41e785d501b6 0x3e644a877d0766) (w 0x3e42b787c5143d 0xc8c34c834b0bca 0xd4c05383890caa 0x37c188801100fa))) (q (q (w 0xe343d184e881bf 0x37c12485d30712 0x92421d85d281bf 0x60e42f8a0c81f3) (w 0x1b2c1cf87dd1419 0xd6420380f90306 0xe341ff87e906ea 0x1a5430380910712)) (q (w 0xafc13c40df81be 0xe24053886301f3 0x4403e80df064a 0xf40b9891a81bf) (w 0x17fc15f86550afa 0x2442ca8a6710c6 0xe2400880a700fa 0x101c15f887e82e7)))) (q (q (q (w 0x44053875b1222 0xae406f8173064a 0x1d2c00880a10022 0x5ce028801081bf) (w 0xafc0b989130af9 0x29c03e81590022 0xddc13f407d8022 0x4641a4875307e6)) (q (w 0xe341a082b913fa 0x4403e80df023a 0x1d72008c0110142 0x37e1c5807d8746) (w 0x5ce19180e9078d 0x1ac42f789b90df5 0x12140c1c6470db6 0x65e15a803d0852))) (q (q (w 0x259c24287730305 0x1fa41a58197080a 0x161c0b9803d056a 0x60e15b871682e7) (w 0x1c5a0cbc0110b0e 0x161c15b809102e6 0x5ce00180a90022 0x2d400580c51095)) (q (w 0x42415182a70372 0x684173808d020e 0x10c18d803f032e 0x2a40a08173064a) (w 0xc05480df0006 0x20dc24289768017 0x316130895b12b2 0xf406280a302bd))))) (q (q (q (q (w 0x26ea062c00b056e 0x42601e86b7090a 0x5062c3801113c1 0x19020b9c2b70d6d) (w 0x236c0a04197857a 0x1ada0dac3430343 0xafc32041b98576 0x504179807c83db)) (q (w 0x3240e3862480fb 0xd2c39d8147018e 0xffc3af837906fa 0x5041cd82f30eba) (w 0x25411b86cf0226 0x182409182d905ae 0x1af40dc86ab00fa 0x51e35b81ed02e6))) (q (q (w 0x42e1ee80e50215 0x22ea0dcc3570785 0xa1413641c78792 0xb2c0cd821583c2) (w 0x267406e423184a6 0x2904213828510ca 0x98e232849704da 0x9e616c82db0ff9)) (q (w 0x9fe200859f0605 0x1b3c141c53d0fd1 0x50413f82130366 0x51c36982d905b6) (w 0x148a0d9c019039a 0x50213fc2d905ae 0xd2c2f542838506 0x6ce0d9868300ae)))) (q (q (q (w 0x1b644fb83cf102d 0xb6416b88910e5e 0x6cc0cb42a98736 0x1b3c1e98624832f) (w 0x1fc2e48551021e 0x1b64173821f00ea 0x6fc0e0859f00b2 0x1cac0ce8167013e)) (q (w 0xb5c0c3889b031e 0xafc0cb86ab0802 0x6cc32081470da6 0x236419f861c80eb) (w 0x100402c817b0a8e 0x166234846708ca 0x1640b284910041 0x1d42338303100a))) (q (q (w 0x10040d98641057e 0x860cb81470da6 0x1b6203aca6f0281 0x1b3c1d98075079e) (w 0x1b4c16c82d70506 0x9e42da8895028e 0xaf435540218042 0x860d986410042)) (q (w 0x8da0a3c30b1321 0xb6416b82a9054a 0xcb440e417b8c82 0x16bc06381878792) (w 0x19041a588090e92 0x63e15b86bd0616 0xd0c2d7835902f5 0x63c367834b0fd2)))))) (q (q (q (q (q (w 0xaec35582b70d7a 0x9fc0f6417b857e 0x1eca0cbc6cf031f 0xc8445f845f018e) (w 0x22541a3818f0d9e 0x9e42db85b50a3e 0x101415d86ab0426 0x1a0a0bdc02102f6)) (q (w 0x84368817b090a 0x5ec24086d282f7 0x1152010c0210da2 0x5ee19086730672) (w 0xc2c190894b0ffd 0x50417987ec8367 0x5043a68512837f 0x11fc34141c18802))) (q (q (w 0xaec0f6c0210daa 0x1b5423e86d0846f 0x1ec426427f8042 0x15ec2b383650962) (w 0x7b413c840104fa 0x11ec36985b504fe 0x7b400c80210daa 0xbdc3fa81968033)) (q (w 0x209c2b341978da6 0x1aac23d86d3032e 0x7b401086d5046e 0x65e00c889504fe) (w 0x1aac32081250f8d 0xaec05286090d9e 0x7b434280df0fea 0xbcc0a080190a3a)))) (q (q (q (w 0xffc46040df84fe 0xbcc06f84070a6e 0x9fc01081970282 0x63c09986ce81bf) (w 0x1aac2008019112a 0x7b413f80df0576 0x6423d86d28033 0x6634b80210daa)) (q (w 0x211a010c35d10a5 0x23840a040df8dfe 0x65e1af8852831f 0x45a0f6c30105cd) (w 0x1f8c07942378cce 0xc842624279878a 0xa9645b881a84ff 0xaa61e785530629))) (q (q (w 0x227a167c1370879 0x243a169c2e70606 0x204216bc8b90f16 0x1e94169846b0662) (w 0x15d434642d98802 0xb6e200800906ca 0xb4c170c3590725 0xce440842d38606)) (q (w 0xb5c16d8155008a 0x11620082d30666 0x21d41c384c10385 0xc7c0d481ab11b2) (w 0xb4c19982d70012 0x6ae16c80450802 0x7740bf81630a8d 0x12a425888a90436))))) (q (q (q (q (w 0x6ac0aa83650a96 0xb4c19982d7008a 0x1c5a022c2d90802 0xbb4122417f839a) (w 0x744165856901ee 0xb0c2c586a103ae 0x4ec1f541ab82fe 0x86e25984aa8387)) (q (w 0x1bec32388cd0c51 0xb66495884085a7 0xb5c00e82f9065d 0xb5e3bf8812803b) (w 0xb6e0a083a90325 0xadc36388ab0321 0x14bc22a42e58c96 0xf84190874907b6))) (q (q (w 0xc0620280810eb6 0x100c2ce83370e91 0x1fc03c852d105e 0xc06180807f8102) (w 0xc06180807909d5 0xfea181c3a9105d 0xe943838257024a 0xb9c0e583c90736)) (q (w 0x184425684b306fe 0x29404e807b0c96 0xc041e1883d10f2 0x208a03dc6a106ce) (w 0x20c0028009115a 0xbac1c840058602 0xc0448a87bc8107 0x96218bc2bf0397)))) (q (q (q (w 0x1d6c2c5889d07ba 0x158428d825992da 0xc041b18809080e 0xc6e048807b0d6a) (w 0x2024203855504b1 0x1ec35a830106c6 0x241427b42598122 0x1c24363828d0892)) (q (w 0x1ad440486fd140a 0xc6c13882590f3e 0x1b1c146807b0426 0xc041b18a050e12) (w 0x48c25c42598d6a 0x1844091c251012a 0x1b1c12c80850112 0xc5c32586b500f6))) (q (q (w 0xd8c5028709000a 0x160e582b70602 0x1d6a042c45905c9 0x14042861105b6) (w 0xd8c4048407062e 0x1a840e5807b0602 0xd8c40487bd0576 0x23142e140058602)) (q (w 0x216052804480f7 0x72e1e7878111cd 0x29415f86850e2d 0x1ad40c4866a84b3) (w 0xb9604e839285b7 0x145a180c0190a29 0x6416f43178032 0xc6e00c857685bf)))))))) (q (q (q (q (q (q (q (w 0x1cc218fc0190a19 0x6434743258032 0x4e600c8138865b 0x262a197c01907a9) (w 0x6403743338032 0x36600c80d880df 0x902000c0190001 0x6423142418032)) (q (w 0xd3e0a087168033 0x163405680fb07e9 0x47c29987190a52 0x4a412880950322) (w 0x32e08980ca81f7 0x2432005c0090015 0x1f44283411f8646 0x1e741ab852f1002))) (q (q (w 0x3a415d87150ffe 0xc8c4098041056e 0x61c3d541918006 0x258c45e87e906ae) (w 0xa6c063840503ca 0xc8c4098041056e 0x77a1aec0e901da 0x59c0c084790926)) (q (w 0x116c033821f02ca 0x4cc19b840307de 0x3a40c8835d0432 0xaec00480030082) (w 0xc8c48683231026 0x1acc2f087008303 0x646381869f0d8a 0xd2c2ee81870211)))) (q (q (q (w 0x19c10f81670f82 0x14bc10c830b07b6 0x240f2845b080a 0x10406381810646) (w 0x47c07680f101d2 0x1060c0803d12ce 0x10602083231025 0x19e01e89a712cd)) (q (w 0x564020898713c5 0xf0a076c7e30082 0x1fcc08d40f18616 0x185c0fb860a8237) (w 0x59e3b788e8823f 0x60636381290c95 0x30c04480270b29 0xb2209fc13f0182))) (q (q (w 0x25416d41e59342 0xbb416d421f84a2 0xb6e019814c8577 0xc8e22281cd0dd6) (w 0x45c04883a9027d 0xc8c13b85630a3a 0x84c14488ab04fa 0x184420281890d6a)) (q (w 0x162c1278249043e 0x1652191c24b0586 0xe4c173802f06b6 0x16043438001068a) (w 0x5404880970752 0x200c2b1851d022e 0x62435a866d0646 0x16c0e6821f0c22))))) (q (q (q (q (w 0x1bd43dc82c30b16 0x2440f385f30d0a 0x1d042b482c7022e 0x158c28e81d1007a) (w 0x62435a81e51006 0x16e0298332802b 0x92c00a851103e2 0x45c16381d1049e)) (q (w 0x158c3a0851d0ad2 0x19b4375880303ca 0x17ca00ac1890d6a 0xea40178053027e) (w 0x19b408b80910666 0x111424282da827f 0x16c413b836b0dd6 0x144409f85310abe))) (q (q (w 0x924127858b04a6 0x624109866d0dd6 0xa24143821f0c22 0x5414682c31156) (w 0x156209fc6b5088a 0x25409282430e66 0x87e092873283e3 0x3541e6849b10a1)) (q (w 0x153418f82df042e 0xdbc04385250a4e 0x2b417e801300d6 0x4e1128125015e) (w 0x914009852b0e25 0x17142ac856509be 0x49404a81f1043e 0xc7c2884013873e)))) (q (q (q (w 0x2ac15f868a80d7 0x2b61a5864a810f 0xf423f80ab0412 0x49404382b9015f) (w 0x7c41a586c683e3 0x21c01e847f026a 0x4d415c89fc826b 0x2ac0928087015e)) (q (w 0x17cc093864a810f 0x984133896e8157 0xbc0638298815f 0x5c4180838104ee) (w 0x544048806d03a6 0x5b44b689270a1e 0x16f42ad851f0f92 0x109c04684db0b8e))) (q (q (w 0x1f5424b83430fd2 0x9b40d784690ca2 0xb44433864f0886 0x474124826104d6) (w 0x18d432284850412 0x84c35b8649007a 0x42401582b50c7a 0xbe15c845d056e)) (q (w 0x263403c804f020d 0x1f6400581ad0af2 0xb540ff84c70116 0x82415a811d005e) (w 0x117415b86b70c92 0xd0c418402f8572 0x824017804f85ee 0xae401e84850c8e)))))) (q (q (q (q (q (w 0xff448b402f856e 0x118416a82850866 0x99c13486510faa 0x81421a89371132) (w 0x191c31e8213005e 0xac08e81090c92 0xae410486b7056a 0xbe15b803d090a)) (q (w 0x10cc1fe8761083d 0x12142f78213096a 0x1642fc85e7007a 0x118416a8549050a) (w 0x24dc44c826708ee 0x5940b18205086a 0x82415a802b023a 0x17bc35b85f10572))) (q (q (w 0x16615b803d090a 0x1b615382a312dd 0xd0c01688e108e1 0xb540ff896f0116) (w 0xb60368209023a 0x215c24f87d709b5 0x1ed41fe84010426 0x9b42348497084e)) (q (w 0x9ac16880af0a92 0x164036802d0492 0x49c2f885ef0bce 0x11fc24280ab005e) (w 0xad401e86b70412 0xb601582b70572 0xbe13881d30079 0xb601682b90bb9)))) (q (q (q (w 0x17ca02cc01f0d8d 0xcd402c8137003e 0xafc19a406d805a 0x3e04d800e8157) (w 0x17bc35b88270be1 0xb4055803d090a 0x2f4137872a8137 0x107c00d84310922)) (q (w 0x13c007401b884a 0xf424285ef0136 0x21c171811d0156 0x1b4016812f066a) (w 0x1a1c1f58158801f 0x4bc19a811d105a 0xcd41f5812e809f 0x13c17b8103023a))) (q (q (w 0x13e0978335023a 0xbdc08d83eb0cb9 0x23400d409b823a 0x33415f82bd0fd2) (w 0xcd408e804f0136 0x144361401b825e 0x8bc050801a809f 0x1b40078137009e)) (q (w 0x21c01682e3066a 0x6e05087de801f 0x6c2ca82f7075d 0xafc01e847f04b2) (w 0x7c4fd401b868a 0x21c17180590036 0x6e007834b001e 0x9c0be80a30045))))) (q (q (q (q (w 0xb8c17987f11412 0x60423f803d010e 0x7e00d800f0696 0xf6438284cd0479) (w 0x18a011c17912b6 0x13e14d81f3055a 0x234011847d140d 0x8e14d88f313ee)) (q (w 0x114423e8837140d 0x16615f81dd0a02 0x25c4014897f017d 0x23408e837b099a) (w 0x6a402c829b13ee 0x16615f829b11e6 0x13c02c802303bd 0xa6c3a98865011a))) (q (q (w 0xd2c15f818113ee 0xabc08840238692 0x6a44da404f8096 0x18e20a849e80b3) (w 0x95c036c09510c1 0x1db40cd409b8426 0xccc00c40ab9006 0x275c3f58604815f)) (q (w 0x35c35440cd8d72 0x9c11a41038d7e 0xd8c4c941078146 0x4961d083b08237) (w 0x121430781c10c19 0xa72097c03d0d6e 0x57209ac2b9010e 0x2f20a8c0a30016)))) (q (q (q (w 0x99c2fa81511016 0x4d410181450052 0x1d9c1734029823a 0x2cc032804d017b) (w 0xb5401d808d016e 0x224027800c816f 0xaac16a8261016e 0xa8c153854e809f)) (q (w 0x12c03980b6828b 0xb54130854f00e7 0x4d4014804f028a 0x1cc4ea404f823a) (w 0xf3c4e482d504c2 0xa408e8135009e 0x1cbc1de404f8792 0x16a4062898f1202))) (q (q (w 0xf423f84830b2a 0x25642538971056e 0x3a4072813504c2 0x2de351815e80e7) (w 0xa407280e900e6 0x4d408e82d5009e 0x2cc40782e680e7 0x50c026808d0172)) (q (w 0x4d416a8073021a 0x14ea026c3c9023a 0x954224848b036e 0x137426c84f3049a) (w 0x147c2de85cd04e2 0x166c28785b70f92 0x134c29a821312a2 0x1dd411d407386a6))))))) (q (q (q (q (q (q (w 0x2ce35b85350b52 0x25da05cc2ab056e 0x127c21384130842 0x2e44a8859b09b2) (w 0x200c2b087270b66 0xb3403983c3018e 0x4cc109814907e2 0x2174003895b07ae)) (q (w 0x22d43f2814512b2 0xa1415582a3054e 0xac1e4804f009a 0xba026c029026a) (w 0x156c28f8247056e 0x168c4a185d7022a 0x13e0158213005f 0x1c15b826b0165))) (q (q (w 0x1cc017895080e7 0x256442e81330426 0x117445a87e5028a 0xa1415582a3054e) (w 0x134014802b026a 0x120c4d385a8805f 0xadc01e800712b2 0xb541308029016a)) (q (w 0x1e09a811d005e 0x3a4086876707b9 0x1c02580b70016 0x1e08e802f026a) (w 0x22408583a7040d 0x4d40178007013a 0x2ec1c94007823a 0x232450180930102)))) (q (q (q (w 0x274044800d0096 0xdcc3a9400d8012 0xec470803b0726 0xb54130800d092a) (w 0xb54130800d018a 0x1c014811d026a 0xadc0eb803c801b 0xbe06b82130f42)) (q (w 0x244017801110e9 0x13d2017c85d12b2 0x147c2e688030436 0x256451785890f0e) (w 0x12ba01dc85d01ae 0xea426a8951009e 0xbc01d83530726 0x22140a2895910ba))) (q (q (w 0xa9c22e87e51392 0x3414282ab0546 0x4d4015804d000e 0x21ba003c2b50052) (w 0x1842fa400d8146 0x30447081108053 0xa40b0800b0092 0x36130808b001a)) (q (w 0x34014c47f03f9 0x7ec01e811d026a 0xa8c014400d800e 0x1c0fd803d001a) (w 0x11fc1a5862c800f 0x1c09082b7007a 0xf423f80ac800f 0x422003c007056e))))) (q (q (q (q (w 0x265424f400d856e 0x1c016402982da 0xb61b28104800f 0xbe1da85850a1d) (w 0x17ba003c2b9000d 0x1a1a01dc6c3026e 0xcec0324049814e 0x12400383348097)) (q (w 0x13401389f6809b 0x28ca013c049000e 0xce4198847b08b6 0x41c0618195037a) (w 0x60413282e70096 0x28c05f808d0402 0xcd414d89f7004e 0x9e024811d000e))) (q (q (w 0xcd401383a30ea5 0x9e003804913ee 0x12e1b180e50781 0xf424286850255) (w 0x1c08c80a1057e 0x13e1cd8140809b 0x1c050808705c5 0x1a140e180f880c3)) (q (w 0x13401380610fbe 0x23e41f5861a80c3 0x27f40508027023a 0x9e0268061000e) (w 0x136503847d0301 0x12b2030c0070282 0x182032c359097e 0xcd41a2834b0e5e)))) (q (q (q (w 0x1e013800713ee 0xf40ac891309cd 0x11ac3134027857e 0x9e024802680c3) (w 0x9e01380a50385 0x28409d88e1011d 0x9c1a5834f0fbe 0x247c1cc4027857e)) (q (w 0xbdc3294049872e 0xadc50d40038006 0x2061a1872e80e7 0xbd42d440878282) (w 0x1041c9839706c6 0xd2c15c89788113 0x22e15b803d0f7a 0x15c428282850335))) (q (q (w 0xfe439a85970966 0x22c3628007011f 0x29625a87348127 0x1c1e480930e06) (w 0x29e21c803c8127 0x249a01bc2c5006d 0x2b621384df0e7a 0x192a059c0050b29)) (q (w 0x18fc327857f0ae6 0xd84156894c816b 0x133c0b2820a816f 0x21ac136894d0f2e) (w 0xa3440140b988ca 0x2ee36586a50e1e 0x1cea05fc28d0155 0x3064ec8617012a)))))) (q (q (q (q (q (w 0x2192061c34b053d 0x2e428381db1086 0x181205cc46504c6 0x254062c3430e5e) (w 0x504179839b0fba 0x1852074c6930d72 0xe6c39d872f012a 0x256c470880081f3)) (q (w 0x69c21a809f0922 0x101c0a08837122e 0xcac29d410580ea 0xa5407a825d0e5e) (w 0xf3c16e81bb07f6 0x12240a0839b0552 0x12d422286b90cae 0x101c07440f58d72))) (q (q (w 0x1aa403486bb01ea 0x147418c40e9820a 0x3d606b80bb0ac6 0x181a083c0810c2d) (w 0x26c08380bf0102 0x35c07a8141034e 0x2562040c10501d2 0x293a074c8f10c26)) (q (w 0x724414410593b6 0xd0c3f4881f045a 0x4360a988368217 0x42a082c3470209) (w 0xbcc2e883070f52 0x42e08982c10282 0x4c06241118102 0x195c357839b0422)))) (q (q (q (w 0x1ae435d869300d2 0xd643e540c58d52 0x35c0a0839b0fd2 0x4440408141018a) (w 0xe6c0b580ac8103 0x2b60a08837122e 0x1b8c1298075080e 0x20435686990d7e)) (q (w 0xa34027818c818b 0x94c35680c50dca 0x20435f86e30d32 0x12ec0a040c58216) (w 0x1784085c56f0efa 0x1b8c34c80c50dca 0x20604086ad0d7e 0x20604081130295))) (q (q (w 0xaea057c053015d 0x31604086a10b16 0x13c35c80690ae5 0x1d5402d87228223) (w 0x84c288836b0b6e 0x93c1768860822b 0x7941448287022a 0x84c06b841103de)) (q (w 0xd1407c8140822b 0x3d427781150bee 0x11ec37786750d4a 0x3d6062811101ae) (w 0x94c07cc1a70281 0x45602785728223 0x31606280f50222 0x1b7c34c82530229))))) (q (q (q (q (w 0x4a404080c50dc6 0x26c03e8606818b 0x1c35481030d2a 0x2a2062c0c50d96) (w 0x1a1403e82d70012 0x10040c940038006 0x1eea004c0c50102 0x50417980038006)) (q (w 0x2600480810226 0x144428e83330481 0x79c01b824b0ac6 0xcbc1fb408183d6) (w 0x31618b832e8153 0x22059c8930165 0x19a406240f5890e 0x94c05640c58dd2))) (q (q (w 0x1c3a088c141034e 0x27444085d30972 0x13ac1b1850b0122 0x226c41b857b02a6) (w 0x1c0435b86a50082 0x2407a84070d72 0x1cbc2d387dc822b 0x101c26b814105e6)) (q (w 0x29435d4119809e 0x1a4c0348119014b 0x45400480f5009e 0x3d420381150222) (w 0x1c0423d87068223 0x101c0888192822b 0x174a088c12901ea 0x10405684eb09ca)))) (q (q (q (w 0x1cea056c6950d96 0x2b432e40c98192 0x10420386b70af6 0x3d436286a90012) (w 0xe6c06440ad8222 0x1ea407440c98282 0x12f2074c3e30582 0xfd41d385970ae2)) (q (w 0x4461cd83c907ba 0xa3408880ef01e1 0x32431880e90e1e 0xc2c1cd884d0122) (w 0x44c099814105e6 0x45435280090d72 0x2b407a81130aba 0x5041cd80ee8193))) (q (q (w 0x238407840e98122 0x504185884d01d2 0x44600480ad01df 0x5ac1fa873f0489) (w 0xc1407889290792 0x94c426809101d2 0x504075830b0736 0x4a400480ad0192)) (q (w 0x11ec1a581808013 0x243628111066a 0xeda004c0f50226 0x2b635680cb126a) (w 0x2b4064c1d904c5 0x1a4c11885690f0e 0xc4444687f70d72 0x2420287730642))))))))) (q (q (q (q (q (q (q (q (w 0x3a61e88280815b 0xb9c432833f1019 0x22443b98321106a 0x3a430f84050b3e) (w 0xc443fb819d0d32 0x3c620287730642 0x8c437180e90c61 0x32c13b87410ad2)) (q (w 0xd4c19f83948223 0x225408b83b90122 0x35c13b85630a3a 0x224418887f7033a) (w 0x84c20287730b3e 0x45406486e2822b 0x2b407882130222 0x1dcc0ce83110642))) (q (q (w 0x24202888d0fee 0x2b400489e8815b 0x3c600489c68193 0x44605680090279) (w 0x17c4049839d015d 0x94c430834b08de 0x35c33486e90426 0x9dc0b782da8127)) (q (w 0x2be07b87410eca 0xfc021808d021d 0xd0c432832905ce 0xbfc2b6403f868e) (w 0xe74012842b085a 0x14c19980190a22 0xd2c174846f0ec2 0x1b9c332803f0682)))) (q (q (q (w 0x26c04984810c1a 0xa14109825310c2 0xa2c4f58289050e 0x664f680d70156) (w 0x15a4199842b0a21 0xd2c2f880af006a 0x84c37486690de6 0x35c0558289050e)) (q (w 0x42b4842a804b 0x9dc19987410a22 0x113418986e70cca 0x25c00c80250902) (w 0x218414382890132 0x27b44b380d70156 0x2b400480f104a6 0x606481110426))) (q (q (w 0x6606384b70fd1 0x183c048872f0111 0x84c00c809b10c2 0x9da012c13d04a6) (w 0xd62af85b10896 0x137426d839d0315 0xd42b585bf0596 0x1ec41f185050966)) (q (w 0x2ac14282870512 0x120433282530426 0x2409e80250032 0x407884d70912) (w 0x27ba000c0ad0192 0xb9a00cc0010012 0x20d41c989f906b6 0x184439780258d0e))))) (q (q (q (q (w 0x101442c871704fa 0x94c43080910136 0xd610982b301ae 0xd42b9839b0049) (w 0x84c12988610122 0x35c38b827d00be 0x27d420288590566 0x6600080090032)) (q (w 0x1652012c1ef059d 0xc8402080050e9e 0xd8c041879c806b 0x1c7c3e989f901da) (w 0x94c01a847d0ae6 0x101447589f500be 0x2400c83210082 0x24000875b0002))) (q (q (w 0x7dc2298a2e8003 0x15ac3a087870f3e 0x2ea00cc28d0ad2 0x1b8c4d580d71312) (w 0x1e1427b40358d72 0x15ac3a0879f04ea 0x1f4c076403f8ad2 0x1d042e684f70792)) (q (w 0x239c47486a5006e 0x117c230819d007e 0xa3401a832108aa 0x1be435c870f090a) (w 0x111400484050dde 0x1c9c39484da806b 0x13c423083f70b22 0xf3c0f088ef079e)))) (q (q (q (w 0x12d41e78069087a 0x46c3e98658806f 0x230c310403f8082 0x1a4c3e9803f01c6) (w 0x1aec01b86ad0642 0xb9a01bc001006a 0x10e2cf834702ee 0x117c021874f02a9)) (q (w 0x61416d404384fa 0x156c28f87650cfe 0x2ac14482870426 0x221c18880428107) (w 0xf422280830b12 0xb2c05785688087 0xd2c2fc408d84a6 0xc6c0ad81eb0127))) (q (q (w 0xf2c09c84df073a 0x20c02185c7079a 0xa1c1448617011a 0x84c12980ab0136) (w 0x1bc433c84850d4e 0x101437286fb13ba 0x401a84450012 0x9740a64043806e)) (q (w 0x1a6c01981b104b6 0x2fc2e580190f9e 0x12d406b83cf061e 0x105c0fa4019851a) (w 0x94c2f080dd0ad2 0xa3425a86db0d32 0x660ea80188107 0x111400480430106)))))) (q (q (q (q (q (w 0x10e01b8001006a 0x20240d280c70155 0x1f4c0aa83630236 0xd1c3a140838082) (w 0x147c13a80c705e2 0x257414684f30bae 0x11840ce80830d4e 0x22c4190845508be)) (q (w 0x101401a80370086 0xaca01ac0010012 0x6600489f50032 0x28f400c840502f5) (w 0x111401a800913de 0x44f380198002 0x644e340018012 0x8a406240358012))) (q (q (w 0x34c06782fb0132 0x78c25c87cf0ad6 0x94c2f080bf01ba 0xd425a813d0426) (w 0x644f48001051a 0x14c0a640018012 0xd623087cc8033 0xc8435f81150d29)) (q (w 0x242028a0d0ee6 0xde00086cd0d52 0x10e06389150205 0x2400080370c99) (w 0x240218a0c806f 0xcc3b440438002 0x9dc42784f10132 0x147c44a85cd022e)))) (q (q (q (w 0x16dc2da87c90eaa 0x9540a64033879e 0x249c13b884f0072 0x16342ad851f0f0e) (w 0x250c148828f0b2e 0x10641fb83cf0426 0xbc1aa8033093e 0x196c1e786950426)) (q (w 0x120425a86a90d82 0x13c2019c6c3090a 0x9dc1e487410b9a 0x118434a82130942) (w 0xc8422f8455033a 0x101402180330d7e 0x1b2c01b84b50d52 0x60048001141a))) (q (q (w 0x2f2019c16f0ec9 0x181401bc2330686 0x1c6408b8091012a 0xe634982310ad2) (w 0x18144eb80fb0025 0x4e35c86570d5e 0x10e20187a50fd1 0xbac44882e105cd)) (q (w 0x20e02180490686 0x23651c82230485 0xccc03780330a21 0x354068808d0132) (w 0x103c20684f28067 0x98c0fc885c80df 0x32a04bc693016e 0x240c01c8097029e))))) (q (q (q (q (w 0x27a44f786b90002 0x243588485007a 0x25e1e788ca8073 0xb1c12d82970065) (w 0x1ab404b856f0ab2 0x1ac434986570d5e 0x27a406389150d72 0x1c428d808c8067)) (q (w 0x21842718533052e 0xda038c117046e 0xf3c038808d8122 0x1ae432b86af0026) (w 0x1ac403480330d26 0x401c86bb13de 0x12cc01640138012 0x3cc07180338f9e))) (q (q (w 0x51c13f87d3034a 0x44c19080410d76 0xe403480130d5a 0x400489ef13d2) (w 0xe604880828027 0x1c64f885570ea2 0x25e4d484290fd1 0x219404cc4c30ff1)) (q (w 0x25440fc8a410fd2 0x53c03840ad816e 0xf450c80ad0c62 0x1c3c4fa89c7090a) (w 0xd2c2f740718df2 0x15e2428057015b 0xa2c1e88031146d 0x17a43768699012e)))) (q (q (q (w 0xd2c0e685d304a6 0x40098043088a 0x7e44ea40978012 0x32c37680b704c6) (w 0xe408b40af81ae 0xb1c10a82ca8073 0x2bc01c87190ad2 0x40098043012e)) (q (w 0x44c16080091206 0x1d5c23e87b08073 0x222c2d281ec8087 0x9d4106819d0092) (w 0x15a4048874104e6 0x290a04bc2c7046e 0x199437a81e9091e 0x26b43a240af8dce))) (q (q (w 0xf2c1e685f3073a 0x11f41fb875307f2 0x15a42c682cb015e 0x94c29987190e4e) (w 0xb9c4328638815f 0x45c048804905d6 0x10c3ad83e5015e 0x25c14282870512)) (q (w 0x17c12980d70eb6 0x4c004800100e2 0x4c03880390566 0x1e6201cc0090002) (w 0x16e41b68417011a 0x1c9c2b489ad0a32 0x10e12985330e32 0x236024823303d9))))))) (q (q (q (q (q (q (w 0x25e4ee81170122 0xb1c14382890085 0x17e404b87190ad2 0x19e437883430696) (w 0x1c24353825313ba 0x277406086fb08fa 0x4c01c80710d4e 0x4ca01cc0090002)) (q (w 0x240a780438806 0x1d6a038c0010072 0xe400480710366 0x1fc07940718002) (w 0x104089814704fe 0x279c23e8709012f 0x2401c80710df6 0x14fc51b40398002))) (q (q (w 0x4c01c828d00e3 0x13bc4d586e30002 0xf3c03840af8072 0xa34129869900e3) (w 0xfb41ce80a88177 0x91402a8417065a 0x15bc3be856901ee 0x239c2b5879f00de)) (q (w 0x2342a1406f851a 0xd2c2f6806f0122 0x1a6433086db0686 0x2ec473856b0a7e) (w 0x26340f6406f851a 0x150c0ce82330092 0x1bc11b82750122 0x15a42b587410a7e)))) (q (q (q (w 0x2bc14680bb11ce 0x400480130072 0x178429f856a8093 0x271c4f6813d00df) (w 0xa3400080090092 0x17a024c0130072 0x4c01c828d00de 0x2402489f50566)) (q (w 0x25c4e340498002 0x94c1e4803280df 0x1f4c075821902ae 0xce190804104fe) (w 0xe4024806f051a 0x10c00480010026 0x4e00080490012 0x9fc3e9807f129d))) (q (q (w 0x1d6c000803909de 0x12400480130082 0x181c1cf873a8027 0x16b4041809109ca) (w 0xf423286cb0206 0x400486c3090a 0xe600986cd0026 0x24404a80370c0d)) (q (w 0x1afc3548695132e 0x193400080130072 0x4c50680130012 0xb432e40378012) (w 0x245402082390eea 0x1d4c4918218805b 0x44c190802d0fd2 0x283401b80130002))))) (q (q (q (q (w 0x4a4000c0090026 0x4c0a5864c8027 0x608980090002 0x4e03088db0331) (w 0x251a016c3a50e15 0xa3412484b3006a 0x1a9c38d885f0262 0xd4c24e4035834e)) (q (w 0x108c1c7809102d6 0xde21b82ef119e 0x11b427481010561 0x11d425b8357070a) (w 0x1e7417387b70992 0x236c475889d0073 0x564086404391d6 0x5041d0841c8093))) (q (q (w 0x1be0b9808a80c3 0x1fd420382b70f69 0x184203fc0ef05e6 0x624383809b00fa) (w 0x2740518048812f 0x69c27c80968093 0x1ad204bc07f0282 0x12c204bc09709f2)) (q (w 0x20ea04dc011115a 0xa04ec40909a2 0x50417981930802 0xe04b807f0226) (w 0x12d412b8a010ac9 0x1b8c30586e5012f 0xf3c12b81068147 0x35c41f88611356)))) (q (q (q (w 0x204c02483110146 0x1a14048809d0016 0x1bc03a839b0226 0x1fc0a081a70426) (w 0x2c02440a38006 0x12d41e7809d019a 0x1d434286bb0122 0xc08986b70116)) (q (w 0x1ae40a081a70736 0xadc03f80a30d5a 0x1adc0e0808a8007 0xe00182b700ff) (w 0xf43de847f0165 0x182045c2b70082 0xc04580618b02 0x167445387488117))) (q (q (w 0x22a04ec71d0932 0xadc03f8003036a 0x1dc4364003800e 0xc1c1a488090412) (w 0x1e4408e83dd01ca 0x1fe1a5800e80ef 0x1d22045c095132d 0xc0c140a3830e)) (q (w 0x12144d387388153 0x14d2057c405007a 0x236c173826b12a6 0xb4242859f0c1a) (w 0x101408280950122 0xadc0378003007a 0x20cc01740b38152 0x1bec37c83cf0e5e)))))) (q (q (q (q (q (w 0x269c2cf86db0c1a 0x24404a80b3090a 0x10140828213007a 0x1bc15b80af0152) (w 0x21ec08b402f8006 0x1bc10980af005e 0xbe00182b7007a 0x2541a1808d025d)) (q (w 0x245439c40af8122 0xc01e80c7090a 0x28a059c06f056e 0x4943f440a38616) (w 0x28c4cb86da8177 0xf405780b3090a 0x2a4037802f056e 0x61c04c40a38006))) (q (q (w 0x1bec04180110fd2 0xf405984850146 0x2a40378003056e 0x121434e402f805e) (w 0xadc01e802f0133 0x1214056402f8006 0xc09382b7007a 0x1ac2017c02f0152)) (q (w 0xe017800300e6 0xbe35689850d75 0x3fa039c92301d9 0xc36b40a38006) (w 0xae403780a30506 0x2b6232821c8153 0x3405680750809 0x28e00180a3013e)))) (q (q (q (w 0x2c04b80490bf9 0x5a430c86850122 0x2e001863d0c86 0x1b5c00581b50c9d) (w 0x3400180ff0ca2 0x1bc00180a90146 0xe00187e70572 0x1fca005c36305c9)) (q (w 0xefc1e2835310fa 0x2e0058579064e 0x1ca006c8c70281 0x1d6400540499166) (w 0x249c03184da8017 0x9e2031c213096a 0xf2037c3210082 0x73416040738346))) (q (q (w 0x28e0e687bc812f 0x2232054c93d0079 0x73447b40ad839a 0x2ce13e803c815f) (w 0xf205ec1cd0eed 0x73408440bf8af6 0x3160e681c08183 0xf2033c1cd00cd)) (q (w 0x734340405980b2 0x8e011803c8193 0x30a065c6f70079 0xd401e40c3839a) (w 0xc00086c8806b 0xa2406c815a807b 0x9dc110817502de 0x1d04054892704e2))))) (q (q (q (q (w 0x18642b4826301ee 0x190c19a80e90462 0x191431a814f0696 0xc440ce82130c7e) (w 0x1014056877308ae 0x15fc323864f0c7a 0xf423280030002 0x2dc0548262819b)) (q (w 0xf4414580308153 0x177c054861913e6 0x8c42b584850696 0x11140a786430296) (w 0x334001863f0c7a 0x4323864f007a 0x11843f740318006 0xc8422f8455033a))) (q (q (w 0xa8400387ce807b 0xf4054c651051a 0xa3410984050faa 0xc431f863d0ca2) (w 0x2de00180010afe 0x18f414680330c9d 0x52c00180010c7e 0x15fc0e540338006)) (q (w 0xcc0a5863f0c86 0x4325863d0ca2 0xc423e80b70006 0xc600180010c8e) (w 0xc2019c0030c99 0x2b450f40b78ce2 0x2b60188405016e 0x2872066ca1f0061)))) (q (q (q (w 0x1fa2067c0cd0006 0x244121820d1116 0x3dc12980ad0106 0x2dc06782310ad2) (w 0xea041c0cd144e 0x334001834b090a 0xc201dc0b70106 0x13d436d405180a2)) (q (w 0x84c25a8063007a 0xf24149403d880a 0x9fc10c8629018e 0x232031c321028e) (w 0x1b6c18a871f0142 0x121401e834300c6 0x1f243cf87270efa 0x15b42b780f70e82))) (q (q (w 0x178414685690ad6 0xc40668a151426 0x33c12980b70076 0x1be2018c0b700fe) (w 0x1602018c03100a2 0x236c29c82e71296 0xee018840510b2 0x1d4c1a880110ecd)) (q (w 0xacc06b8187066e 0x27bc0d98013024a 0x13436480310076 0x460bf8a1f0006) (w 0x18f2009ca1f0c7d 0x31c27e403b943e 0x7dc40182eb0566 0x2441d48741072e)))))))) (q (q (q (q (q (w 0x239c25c860d0ad2 0xb4c37d828d0246 0x193410980110062 0x246201ec6c90006) (w 0xa343b88015033a 0x4401e847d0e12 0x19344f78213080a 0x79200ac6c90006)) (q (w 0xacc39c83cf091a 0xc326828d08fa 0x540bd813f0cde 0x44001864d0d92) (w 0x5fc50f89ef080a 0x54001804c802b 0x183200ac17f143e 0xf604880950606))) (q (q (w 0x9fc10c80c7038d 0xf623e803d0642 0xf400287d313f1 0x5409680310082) (w 0x1403882b2800b 0xcc0968a3d051a 0x1600a801113de 0x4623f81d50dbd)) (q (w 0x160bf8a1f0009 0x193409486710d91 0x102a002c0050006 0x1e4152401590b2) (w 0x1f4c03782f10cb2 0x22c40208321007e 0xf617a88308067 0x1aa01fc1770cb2)))) (q (q (q (w 0x26b4113829700aa 0x3442b8879f1266 0x22ec2cb858f01aa 0x181404a83cf07ee) (w 0xb9c1a585e7007e 0x1abc32b859f0166 0x18f435d80030d52 0x1ac424280330d5a)) (q (w 0xb40028031002a 0xc40028405002a 0x5543c883928067 0xc843e9835708be) (w 0xf4073403f8082 0x944036404d82ee 0x194402689dd0c2e 0x1a1a026c0030d9a))) (q (q (w 0x11ba028c65d09ca 0x117c1888579079e 0x14401e81550cc6 0x22c303403d82ee) (w 0x15a40e240518d7e 0x47c3058741079e 0x14610980510246 0x190c2fe82510395)) (q (w 0xfc01e80510c7e 0x236c00a802d05ce 0x236c173803f009a 0x84c00a8003005a) (w 0xc400283430066 0x37a016c4050166 0x1d043be85690b9a 0x1e0c361403d8ac6))))) (q (q (q (q (w 0xcc016848500ce 0x1420280150006 0x178a016ca1f0062 0xf3c01e8271039e) (w 0x1bec36d8213051a 0x121403386b10d86 0xc2028015005a 0x1405d8031000a)) (q (w 0x287c19a40158062 0x1fc002402d8696 0x287c05a4005802a 0x1407a81410736) (w 0x1dc4c340158006 0xce3ea80a88063 0xa6c00f80310046 0x193c27f8015066a))) (q (q (w 0x1407a863f0c7a 0x219a00aca1f0006 0x27c06580b9055a 0x2a00fc63f0c9e) (w 0xe6c18487c90792 0xa340f185690f9e 0x19443ea80330bc2 0x18fc32784ff003e)) (q (w 0x6e4173400b8426 0x67416c898f054a 0x1d043b2827102d6 0x24406389f301ee) (w 0x170c03d80ab0ad2 0x13fc00586190516 0x52c109863f0c9e 0xc00280f50c7a)))) (q (q (q (w 0x1dec005ca1f002a 0x7e23f86c6802b 0x1ea011c0030016 0x34013862d05da) (w 0xc00280f5067a 0x8c00a847f04a6 0x11fc383400d8016 0xcf2006c00b001a)) (q (w 0x1407a800b0036 0xa2006c00d0006 0x165c2c6855b0f92 0xb7418a828f0522) (w 0xa0c36686bf096a 0x196c208844500ea 0x2c02782130d82 0x1436586a9001a))) (q (q (w 0x1d405240158006 0xc35c8069009e 0x1403a800c8047 0x41c12f8092804f) (w 0x94c0a0839b03c6 0x1cda014c00b000a 0x1b8c2d58315039e 0xa340a082830736)) (q (w 0x84c01380290e1e 0x5400680050046 0x6c0a5400b8016 0x14001800d0016) (w 0x3d450f85088017 0x3600580050006 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(1,1581242),(2,129208052826167),(3,33),(4,1117019714067316767),(5,1117021912687337527),(6,1117021912686845998),(7,1179681),(8,594277109926130314083515498527),(9,105557411610654),(11,252569993078376515249381892130),(12,2150183021712667094620374799998993),(14,129208119517298),(15,131954280759343),(16,1121520566727778418),(18,508957339790278673),(21,442401),(22,132504036425761),(23,12987642854856871854112),(26,5111783787106088386521483673190432),(27,75264155639660748087246903),(28,5132066194895909285788986258227386),(29,102258474074142),(30,779977484994160983477821333536),(31,1058470171944616149),(32,1794187),(33,626472924181683600182006513850),(34,129208119640178),(35,4612082370932684226592),(36,8855495628301308346512),(37,990912328102027411),(39,1892441),(43,132506586570783),(44,1062978719373680686),(45,14351814606019314769937),(46,3624255518),(47,16108011574),(48,136904701591667),(50,136903493304434),(57,129204227498030),(62,1892505),(64,86062899969516624201809365889015948418143135778086922),(66,1058472916696588402),(67,16175128729),(68,1053962723824681066),(71,626464155262989642046372241440),(75,105565599809583),(76,15435481135),(77,1017896538175750258),(78,76171514199767063679688819),(81,16108044335),(83,1121523314097201198),(87,7084346955458032042031),(88,139104932937958),(89,129207784005678),(93,136905372418162),(94,571996609321522832788794785839),(95,127008760717358),(96,86869069389854),(97,132506855006239),(98,129208119345199),(100,71335294236808805857968175),(109,139104932995288),(112,1393949039022681677936019624959045249339228186),(118,1058466873409618054),(122,9150643533478849101855),(123,3383607),(124,1892406),(126,127006882013353),(133,21543837728),(158,15705358390),(165,132504037343265),(172,124804368777350),(173,14905419600110310195234),(179,309504657079788835163043348512),(189,1135039063265132763),(191,16108011567),(192,1080969474289303585),(199,1892573),(200,792357796619918106011787673632),(203,1121520566324584562),(208,16711999692),(211,1777718),(213,9150665986047520137248),(218,16712081639),(223,2040039),(242,284745856294081232413839851546),(246,14228750535),(251,94905288935630121780789279),(277,1121530463406276722),(288,963203790936997240536834424849),(316,66499000662538279307149450),(317,1139547610694869106),(374,1892375),(390,9150449838560012820544),(402,14942272545964605792262),(410,105563720646689),(428,14295916658),(470,9298280537015010918515),(512,129208120270962),(513,15705358563),(514,15436898419),(517,1139547611097555148),(547,126035128862779262621941786),(588,9298280541963484373107),(594,9187577554025263595730),(604,309519768837001462063827255318),(607,136905641074802),(644,1058472916629209118),(648,14315123789751604543522),(672,139104395960477),(696,3547457),(703,1116998271307816990),(718,129207314882764),(719,132506923581645),(722,139103993176234),(737,11806208973589243494429),(743,15906537672),(791,128655745876015),(810,80273610948662),(812,837749804301860922),(835,1228935),(901,9298280541962477576307),(902,1121528813870227632),(910,1974477),(913,10551947470165694996502),(918,1058473471284658290),(924,8486484160886587252763),(928,3383611),(941,16108044518),(969,2629943),(970,19647073926779507122053142),(973,2547999),(979,76171514199764863985320051),(982,131957100101662),(996,3383667),(1005,9150639008432972570679),(1008,1116976274834137143),(1012,1974484),(1018,15772377286),(1024,139104060407989),(1025,11585073225236054728730),(1027,139104597278893),(1036,1040451375187173491),(1040,119856834863219),(1041,120410617364630),(1042,121510196510920),(1068,139103993348301),(1092,1058466873409683661),(1102,136904701657289),(1107,76171514199764863649734771),(1111,1058466873409265803),(1113,15503802503),(1117,414348759984717846),(1118,128658296782878),(1128,136901546647641),(1133,16711885004),(1138,1139539913106604205),(1139,11806479192865622130720),(1140,11806479192865622065184),(1142,21542666272),(1168,1062978719844040904),(1181,972892980246724760),(1196,124806650757288),(1203,15705358383),(1205,1040418382992457758),(1223,1085496717511073962),(1227,4612095878431219376150),(1253,1135035763588415581),(1267,138554170458236),(1268,128658297012282),(1270,128658297274458),(1275,105563720712225),(1286,128658297061440),(1287,1053968766440915078),(1294,126456722620463),(1295,1302574),(1309,11879669806),(1316,11807033183448947097632),(1321,1531950),(1337,1139547609688113333),(1340,15705358495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x7402280850179 0x3d428480158802 0x14005800d0006 0x3600a8a1e8017) (w 0x1400588590341 0x236c01b8038802b 0x6e002800b0006 0x5644ac82f9014d)) (q (w 0x200413c804b11ca 0x11ac1ef831d00b2 0x2c00280970036 0x7600a83fd0006) (w 0x206453988250949 0x2002011c4cb11b6 0x2c011846b031e 0xdcc2524023800a))) (q (q (w 0x206417384c9100e 0x2c03985a511b6 0xbcc0534027800a 0x2562014c00b000a) (w 0x25c0118029004e 0x5600e80150006 0x32200ec003003d 0xf7c18e8507115e)) (q (w 0xff400d402388d6 0x1400580030086 0x5600a8a1f0046 0x6e00580610009) (w 0x2740bd8015802a 0x8e00280150016 0x3b43fa841b0759 0x8c190859d1166)))) (q (q (q (w 0x8e002800b002a 0x9e45387a7077d 0x8c18e83450091 0xe1c07e4029800a) (w 0x9c51d80af1112 0x263c386834d0932 0xc011831d0052 0x5600a80050016)) (q (w 0xbb445d80550649 0xa5c50f815b0c7a 0x92c12785710592 0xbc01281ef0b2e) (w 0x1aec35685e7079e 0x195c35786a90d6a 0x6a011c0050006 0x11fc0c04015802a))) (q (q (w 0xd140cb82e68037 0x2fc05980230cb2 0x2c44e827b02f6 0x11fc00280150802) (w 0x26c02240238d6a 0x9620080bf0166 0x760028015003a 0x74008847f0e11)) (q (w 0x9ec0bd8023004a 0x11144b5800b0802 0x12008c005002a 0x1c0088015001a) (w 0x167c25f81ec801b 0x34218822b0e5a 0x1400580150802 0x141b18a0e800b))))) (q (q (q (q (w 0x36002875a8017 0xc0048a1f0f59 0xea004c005001a 0x4a008c0030002) (w 0x22009c0030002 0x1942004c0050146 0x6fc0064015943e 0x120c00940098012)) (q (w 0x3600180050d8a 0x170a00ec541011d 0x7430c802391da 0x15fc32788bd009e) (w 0xc00080050c7a 0xb450f8009001a 0x72012c0090006 0x18aa00ec7010fb6))) (q (q (w 0x1f6c027801d0046 0xc4b384830d66 0x940068009000a 0x14058400d800e) (w 0x3400481b5001a 0x7650f88bc801b 0x144b380030002 0x10400588228047)) (q (w 0x200c4f68687018e 0x24445e874103ee 0x239c25c8a1f0ad2 0x344f3828d12ce) (w 0x27a41098003141a 0xe6c044400b800a 0x27b412380470122 0x7942b480d701ee)))) (q (q (q (w 0x96109828d11d2 0x11a013c0530101 0x10643e4849f11a2 0x9c47480250ad2) (w 0x1ba433486f30be2 0x96124821312ce 0xa340cf81e702cd 0x91c3cd8240804f)) (q (w 0x9c288801700b6 0x120433286e70bde 0x92c1098967004a 0xd2c005801d049e) (w 0x28344f480230012 0x259c00689e70006 0x1fa2005c007000a 0x2c20180090042))) (q (q (w 0x62005c023000a 0x9d407081b103d6 0xf40fb80d7041e 0x17c400589ed1396) (w 0x279c14684890dd2 0xc50689e9001a 0x144b380230696 0x8fc39140178012)) (q (w 0x15ac29881f711ce 0x1ce41e78447007a 0x5c240800b13da 0x27a400689e7051a) (w 0x8c0018005141a 0x22f40028a788017 0xd2c00780050016 0x3400a400b8012)))))) (q (q (q (q (q (w 0x239a007c0030002 0x4005857f0216 0x4c008800f0006 0x42c0c8400f943e) (w 0x34002800f0906 0x6d4003800b0006 0x17c002c00b0012 0x1952003c00501f2)) (q (w 0x244410839306b6 0x69c01f8699132e 0x101405986930d4e 0x102c0d3870b05ce) (w 0xc0008343000a 0x2ec002863b000e 0x1c001863b0002 0xd2004ca1f000a))) (q (q (w 0x1a54003871d0816 0x2400286930006 0x6000805c8013 0x2600280030012) (w 0x2600480050279 0x40d380db0069 0x1a4c0018695000e 0x140158009000a)) (q (w 0xe24286468003 0x3e400080050131 0x165298001800a 0x2003c2bd0001) (w 0x5fc0024001856a 0x2e02b80048013 0xe00280030012 0x6aa006c01f0009)))) (q (q (q (w 0x1e4c524400f88fe 0x1f840eb81d1048a 0x140df807d061a 0x400182ed0006) (w 0x12001c00301f2 0x400180118036 0x1c00080030296 0x4e05180048007)) (q (w 0x2200ac62f0009 0xe8449d4009837e 0xc3f4835900ca 0x75c3ca40098012) (w 0x31400a401783a2 0x1450e8003000a 0xc06280c2802b 0x1423f81ab000a))) (q (q (w 0x1406080150012 0x25400b40098006 0x14242869d0c1a 0x12004c009002a) (w 0x2400ac0030182 0x26000800713ee 0x12fc44e85cf1241 0x5fc00184010456)) (q (w 0x3c0064017800a 0x12006c017000a 0x32001c003018a 0xe00a80030016) (w 0xc19a834b0022 0x22005c0130007 0x144b3800b010e 0x80070006))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h48 h55 h59 h61 h91 h95 h97 h103 h104 h107 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u112 := (R u48 Z2435 48)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1224,Z2525,Z3922⟩,⟨(R u65 Z450 65),(R u95 Z1487 95),(R u63 (R u55 Z2817 55) 63),Z4019⟩,⟨Z703,(R u104 (R u98 Z1826 98) 104),(R (R Z3224 u125 125) u128 128),Z4160⟩,⟨(R Z967 u91 91),(R u98 Z2161 98),Z3733,(R Z967 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨(R u107 Z545 107),Z1536,(R (R Z2935 u59 59) u61 61),(R Z4046 u91 91)⟩,⟨(R u48 Z781 48),(R u103 Z1892 103),Z3341,(R u48 Z781 48)⟩,⟨Z1046,(R u107 Z2252 107),Z3794,Z1046⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),(R Z2697 u114 114),Z3967⟩,⟨Z614,(R u95 (R Z1600 u91 91) 95),Z2995,Z4071⟩,⟨Z815,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3495,Z815⟩,⟨(R u82 Z1108 82),(R Z2324 u111 111),Z3860,(R u82 Z1108 82)⟩⟩,⟨⟨(R u104 Z398 104),Z1432,Z2753,Z3997⟩,⟨Z648,(R u98 Z1735 98),Z3111,Z4130⟩,⟨(R u82 Z903 82),(R u107 Z2102 107),Z3593,(R u82 Z903 82)⟩,⟨Z1182,Z2364,Z3899,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1228,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z486,Z1502,Z2859,Z4029⟩,⟨Z719,(R u104 (R u98 Z1837 98) 104),(R Z3228 u125 125),Z4164⟩,⟨(R u18 Z982 18),(R u107 Z2200 107),Z3741,(R u18 Z982 18)⟩⟩,⟨⟨Z184,(R u18 Z1305 18),Z2655,Z3955⟩,⟨(R Z559 u91 91),Z1541,(R (R Z2959 u123 123) u125 125),Z4050⟩,⟨(R u48 Z787 48),(R Z1903 u97 97),Z3434,(R u48 Z787 48)⟩,⟨Z1065,(R u107 Z2259 107),Z3818,Z1065⟩⟩,⟨⟨Z275,Z1394,(R u55 Z2704 55),Z3976⟩,⟨Z621,(R (R Z1630 u31 31) u64 64),Z3003,Z4076⟩,⟨Z830,(R u104 (R u103 Z2044 103) 104),Z3525,Z830⟩,⟨(R u82 Z1120 82),Z2329,Z3866,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1438,Z2783,Z4007⟩,⟨Z653,Z1746,(R (R Z3120 u123 123) u128 128),Z4143⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2115 u97 97),Z3614,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1197,(R Z2377 u112 112),Z3903,Z1197⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1247,Z2594,Z3936⟩,⟨Z512,Z1509,(R u104 Z2897 104),Z4033⟩,⟨Z723,Z1852,Z3321,Z723⟩,⟨(R u82 Z998 82),(R (R u107 Z2218 107) u111 111),Z3760,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1323 82),Z2678,Z3959⟩,⟨Z593,Z1547,(R (R Z2964 u123 123) u125 125),Z4059⟩,⟨(R u48 Z793 48),(R u104 (R u98 Z1932 98) 104),Z3462,(R u48 Z793 48)⟩,⟨(R u18 Z1077 18),Z2276,Z3835,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1400,Z2733,Z3980⟩,⟨Z631,(R u95 Z1637 95),(R Z3015 u114 114),Z4091⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u104 Z2063 104) u112 112),Z3560,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R u48 Z2333 48),Z3875,(R u55 (R u7 Z1139 7) 55)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),Z2793,Z4011⟩,⟨Z664,(R u107 Z1781 107),(R (R Z3198 u61 61) u64 64),Z4151⟩,⟨Z934,(R u98 Z2145 98),Z3619,Z934⟩,⟨Z1205,(R u48 Z2448 48),Z3913,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1268,(R u55 Z2607 55),Z3940⟩,⟨Z529,Z1516,Z2912,(R Z4040 u91 91)⟩,⟨(R u95 Z762 95),(R u103 Z1881 103),Z3328,(R u95 Z762 95)⟩,⟨(R u82 Z1011 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3765,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1331 82),Z2682,Z3963⟩,⟨Z607,(R u127 (R u95 Z1589 95) 127),Z2990,Z4063⟩,⟨Z804,(R u104 (R u98 Z1943 98) 104),Z3488,Z804⟩,⟨(R u18 Z1087 18),(R (R Z2302 u47 47) u61 61),Z3849,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1406,(R Z2749 u119 119),Z3986⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),(R (R Z3092 u59 59) u64 64),Z4101⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2093 107),Z3578,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u95 Z1157 95),(R u48 Z2345 48),Z3881,(R u95 Z1157 95)⟩⟩,⟨⟨(R u65 Z443 65),(R u95 Z1475 95),(R Z2805 u114 114),Z4015⟩,⟨Z670,(R u107 Z1792 107),Z3220,Z4156⟩,⟨Z950,(R u98 Z2154 98),Z3639,Z950⟩,⟨Z1215,(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z3917,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1225,(R (R Z2537 u97 97) u114 114),(R Z3923 u91 91)⟩,⟨(R u65 Z452 65),(R Z1498 u125 125),(R u63 (R u55 Z2821 55) 63),Z4020⟩,⟨Z705,(R u98 Z1827 98),(R (R Z3225 u125 125) u128 128),Z4161⟩,⟨(R Z969 u91 91),(R u98 Z2163 98),Z3735,(R Z969 u91 91)⟩⟩,⟨⟨(R Z139 u71 71),(R u18 Z1293 18),(R (R Z2645 u119 119) u123 123),Z3946⟩,⟨(R u107 Z547 107),Z1538,(R (R Z2938 u59 59) u61 61),(R Z4047 u91 91)⟩,⟨Z783,(R u103 Z1893 103),Z3385,Z783⟩,⟨Z1053,(R u107 Z2253 107),Z3810,Z1053⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),(R Z2699 u114 114),Z3971⟩,⟨Z616,Z1606,Z2997,Z4073⟩,⟨Z817,(R u104 (R u103 Z2040 103) 104),Z3496,Z817⟩,⟨(R u82 Z1109 82),(R (R Z2325 u111 111) u125 125),Z3861,(R u82 Z1109 82)⟩⟩,⟨⟨(R u104 Z399 104),Z1433,Z2776,Z3998⟩,⟨Z650,(R u98 Z1736 98),Z3112,Z4131⟩,⟨(R u82 Z906 82),(R u107 Z2103 107),Z3595,(R u82 Z906 82)⟩,⟨Z1190,Z2365,Z3900,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1229,(R u34 (R u18 Z2557 18) 34),Z3930⟩,⟨Z497,Z1503,(R u55 Z2860 55),Z4030⟩,⟨Z720,(R u104 (R u98 Z1838 98) 104),(R Z3229 u128 128),Z4165⟩,⟨(R u18 Z983 18),(R u107 Z2205 107),Z3756,(R u18 Z983 18)⟩⟩,⟨⟨Z185,(R u82 Z1316 82),Z2656,Z3956⟩,⟨Z565,Z1542,(R (R Z2960 u123 123) u125 125),Z4051⟩,⟨(R u48 Z790 48),Z1905,Z3439,(R u48 Z790 48)⟩,⟨Z1069,Z2265,Z3820,Z1069⟩⟩,⟨⟨Z287,Z1395,(R u55 Z2713 55),Z3977⟩,⟨Z622,(R (R Z1631 u31 31) u64 64),Z3004,Z4077⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 (R u103 Z2047 103) 104),Z3546,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1121 82),(R u48 Z2330 48),Z3868,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1439,Z2787,Z4008⟩,⟨Z654,(R u107 (R u103 Z1777 103) 107),(R (R Z3122 u123 123) u128 128),Z4145⟩,⟨Z917,(R u34 Z2125 34),Z3615,Z917⟩,⟨Z1199,(R Z2378 u112 112),Z3904,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1248,(R u55 Z2595 55),Z3937⟩,⟨Z513,Z1510,(R u104 Z2901 104),(R Z4034 u91 91)⟩,⟨Z724,Z1872,Z3324,Z724⟩,⟨(R u82 Z1000 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3762,(R u82 Z1000 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u82 Z1325 82),Z2679,Z3960⟩,⟨Z594,Z1548,Z2965,Z4060⟩,⟨(R u48 Z795 48),(R u98 Z1936 98),Z3463,(R u48 Z795 48)⟩,⟨(R u18 Z1081 18),(R (R Z2297 u47 47) u61 61),Z3837,(R u18 Z1081 18)⟩⟩,⟨⟨(R u7 Z302 7),Z1401,Z2745,Z3982⟩,⟨Z632,(R u95 Z1640 95),(R Z3016 u114 114),Z4093⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z3572,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u55 Z1142 55),Z2339,Z3876,(R u55 Z1142 55)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),Z2794,Z4012⟩,⟨Z665,(R u107 (R u103 Z1789 103) 107),(R (R Z3199 u61 61) u64 64),Z4153⟩,⟨Z935,(R u98 Z2148 98),Z3620,Z935⟩,⟨Z1211,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3914,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1271,Z2623,Z3942⟩,⟨Z539,Z1529,Z2922,(R Z4042 u91 91)⟩,⟨(R (R Z772 u71 71) u111 111),(R u103 Z1882 103),Z3333,(R (R Z772 u71 71) u111 111)⟩,⟨(R u82 Z1012 82),Z2223,Z3767,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),Z2690,(R Z3964 u91 91)⟩,⟨Z611,(R u127 (R u95 Z1594 95) 127),Z2991,Z4064⟩,⟨Z805,(R u104 (R u98 Z1944 98) 104),Z3489,Z805⟩,⟨(R u18 Z1094 18),Z2309,Z3854,(R u18 Z1094 18)⟩⟩,⟨⟨Z353,Z1407,(R (R Z2750 u119 119) u125 125),Z3987⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),(R (R Z3093 u59 59) u64 64),Z4127⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z2094 107),Z3579,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u95 Z1160 95),Z2361,Z3895,(R u95 Z1160 95)⟩⟩,⟨⟨(R u65 Z446 65),Z1478,(R u63 (R u55 Z2808 55) 63),Z4016⟩,⟨Z690,(R u34 Z1813 34),Z3221,Z4157⟩,⟨Z953,(R u98 Z2157 98),Z3641,Z953⟩,⟨Z1216,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3918,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1226,(R (R Z2538 u97 97) u114 114),Z3924⟩,⟨Z455,Z1500,(R u63 (R u55 Z2824 55) 63),Z4024⟩,⟨Z714,(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),Z4162⟩,⟨(R u18 Z971 18),Z2166,Z3737,(R u18 Z971 18)⟩⟩,⟨⟨Z160,(R u18 Z1297 18),(R (R Z2646 u119 119) u123 123),Z3947⟩,⟨(R u107 Z551 107),Z1539,Z2946,(R Z4048 u91 91)⟩,⟨(R u48 Z784 48),(R u103 Z1894 103),Z3412,(R u48 Z784 48)⟩,⟨Z1058,(R u107 Z2257 107),Z3813,Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),Z2700,Z3973⟩,⟨Z617,Z1617,Z2998,Z4074⟩,⟨Z820,(R u104 (R u103 Z2041 103) 104),Z3498,Z820⟩,⟨(R u82 Z1113 82),(R (R Z2326 u111 111) u125 125),Z3863,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z400 u71 71),Z1436,Z2781,Z4005⟩,⟨Z651,(R u98 Z1739 98),(R (R Z3118 u123 123) u128 128),Z4132⟩,⟨(R u82 Z907 82),(R u107 Z2106 107),Z3596,(R u82 Z907 82)⟩,⟨Z1191,Z2374,(R Z3901 u91 91),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1235,(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨Z498,Z1504,(R u55 Z2863 55),Z4031⟩,⟨Z721,(R u98 Z1839 98),Z3317,Z4166⟩,⟨(R u18 Z985 18),(R u107 Z2211 107),Z3758,(R u18 Z985 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1319 82),Z2667,Z3957⟩,⟨Z588,Z1545,(R (R Z2961 u123 123) u125 125),Z4055⟩,⟨Z791,(R u34 Z1910 34),Z3452,Z791⟩,⟨Z1070,Z2269,Z3823,Z1070⟩⟩,⟨⟨Z288,Z1398,(R u55 Z2716 55),Z3978⟩,⟨Z628,(R u95 Z1633 95),Z3010,Z4078⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 Z2053 104),Z3553,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1129,(R u48 Z2331 48),Z3873,Z1129⟩⟩,⟨⟨(R u1 Z421 1),Z1440,Z2788,Z4009⟩,⟨Z659,(R u103 Z1778 103),(R Z3123 u128 128),Z4147⟩,⟨Z922,(R u34 Z2131 34),Z3616,Z922⟩,⟨Z1200,(R Z2379 u112 112),Z3908,Z1200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1259,Z2598,Z3938⟩,⟨Z518,Z1513,(R u104 Z2904 104),(R Z4035 u91 91)⟩,⟨Z725,(R Z1875 u39 39),Z3325,Z725⟩,⟨(R u82 Z1007 82),(R (R u107 Z2220 107) u123 123),Z3763,(R u82 Z1007 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u82 Z1328 82),Z2680,Z3961⟩,⟨Z599,(R u127 (R u95 Z1583 95) 127),Z2966,Z4061⟩,⟨(R u48 Z796 48),(R u98 Z1937 98),Z3465,(R u48 Z796 48)⟩,⟨(R u18 Z1082 18),(R (R Z2299 u47 47) u61 61),Z3840,(R u18 Z1082 18)⟩⟩,⟨⟨(R u7 Z305 7),Z1403,(R (R Z2747 u119 119) u125 125),(R Z3984 u91 91)⟩,⟨Z633,(R Z1658 u128 128),(R Z3017 u114 114),Z4095⟩,⟨(R u82 (R u65 Z862 65) 82),Z2083,Z3574,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R u48 Z2341 48),Z3878,(R u55 (R u7 Z1145 7) 55)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),(R Z2802 u114 114),Z4013⟩,⟨Z667,(R u107 (R u103 Z1790 103) 107),(R (R Z3200 u61 61) u64 64),Z4154⟩,⟨Z937,(R u98 Z2151 98),Z3632,Z937⟩,⟨Z1212,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3915,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1280,Z2636,Z3943⟩,⟨(R u107 Z542 107),Z1533,(R (R Z2933 u59 59) u61 61),(R Z4044 u91 91)⟩,⟨Z777,Z1886,Z3337,Z777⟩,⟨Z1023,(R u48 Z2240 48),Z3773,Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1337,Z2691,Z3965⟩,⟨Z612,(R u127 (R u95 Z1595 95) 127),Z2992,Z4065⟩,⟨Z808,(R u98 Z1948 98),Z3491,Z808⟩,⟨(R u82 Z1103 82),Z2320,Z3858,(R u82 Z1103 82)⟩⟩,⟨⟨Z391,Z1412,(R Z2751 u125 125),Z3988⟩,⟨Z645,(R u34 Z1719 34),(R (R Z3094 u59 59) u64 64),Z4128⟩,⟨(R u82 Z901 82),Z2096,Z3589,(R u82 Z901 82)⟩,⟨(R u95 Z1166 95),Z2362,Z3896,(R u95 Z1166 95)⟩⟩,⟨⟨(R u65 Z447 65),(R u95 Z1484 95),(R u63 (R u55 Z2811 55) 63),(R Z4017 u91 91)⟩,⟨Z695,(R u34 Z1815 34),Z3222,Z4158⟩,⟨Z962,(R u98 Z2158 98),Z3654,Z962⟩,⟨Z1222,Z2488,Z3919,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1227,(R (R Z2539 u97 97) u114 114),Z3925⟩,⟨(R Z484 u2 2),Z1501,(R u55 (R Z2829 u39 39) 55),Z4028⟩,⟨Z718,(R u104 (R u98 Z1836 98) 104),(R (R Z3227 u125 125) u128 128),Z4163⟩,⟨(R u18 Z981 18),(R u107 Z2198 107),Z3739,(R u18 Z981 18)⟩⟩,⟨⟨Z172,(R u18 Z1303 18),Z2647,Z3951⟩,⟨(R u107 Z556 107),Z1540,Z2948,(R Z4049 u91 91)⟩,⟨(R u48 Z786 48),Z1898,Z3417,(R u48 Z786 48)⟩,⟨Z1059,(R u107 Z2258 107),Z3817,Z1059⟩⟩,⟨⟨Z262,(R (R Z1367 u31 31) u59 59),(R u55 Z2703 55),Z3975⟩,⟨Z618,(R (R Z1629 u31 31) u64 64),Z3001,Z4075⟩,⟨(R Z828 u112 112),(R u104 (R u103 Z2043 103) 104),Z3521,(R Z828 u112 112)⟩,⟨(R u82 Z1119 82),(R (R Z2328 u111 111) u125 125),Z3864,(R u82 Z1119 82)⟩⟩,⟨⟨Z406,Z1437,Z2782,Z4006⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3119 u123 123) u128 128),Z4141⟩,⟨(R u82 Z910 82),Z2109,Z3613,(R u82 Z910 82)⟩,⟨Z1196,Z2375,Z3902,Z1196⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1236,(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨(R Z509 u66 66),Z1507,(R u55 Z2866 55),Z4032⟩,⟨Z722,(R u98 Z1840 98),Z3318,Z4167⟩,⟨(R u82 Z997 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3759,(R u82 Z997 82)⟩⟩,⟨⟨Z194,(R u82 Z1322 82),Z2670,Z3958⟩,⟨Z590,Z1546,(R Z2963 u125 125),Z4057⟩,⟨(R u48 Z792 48),(R u34 Z1911 34),Z3460,(R u48 Z792 48)⟩,⟨Z1076,(R Z2275 u112 112),Z3833,Z1076⟩⟩,⟨⟨(R Z296 u66 66),Z1399,Z2732,Z3979⟩,⟨Z630,(R u95 Z1634 95),(R Z3013 u114 114),Z4083⟩,⟨(R u18 (R u1 Z838 1) 18),(R u104 Z2056 104),Z3559,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u55 Z1133 55),(R u48 Z2332 48),Z3874,(R u55 Z1133 55)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1442 u91 91),Z2789,Z4010⟩,⟨Z660,(R u107 Z1780 107),Z3177,Z4149⟩,⟨Z926,(R u34 Z2137 34),Z3618,Z926⟩,⟨Z1202,(R Z2381 u112 112),Z3912,Z1202⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1260,(R u55 Z2601 55),Z3939⟩,⟨Z524,Z1515,(R (R Z2907 u119 119) u128 128),(R Z4036 u91 91)⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z1880 103),Z3327,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3764,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1329 82),Z2681,Z3962⟩,⟨Z605,(R u127 (R u95 Z1588 95) 127),Z2969,Z4062⟩,⟨(R u48 Z797 48),(R u104 (R u98 Z1942 98) 104),Z3467,(R u48 Z797 48)⟩,⟨(R u18 Z1083 18),(R (R Z2300 u47 47) u61 61),Z3841,(R u18 Z1083 18)⟩⟩,⟨⟨(R u7 Z308 7),Z1404,(R (R Z2748 u119 119) u125 125),Z3985⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),Z3071,Z4097⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2091 107),Z3575,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R u48 Z2343 48),Z3879,(R u55 (R u7 Z1148 7) 55)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1473 u31 31) u61 61),(R Z2804 u114 114),Z4014⟩,⟨Z668,(R u103 Z1791 103),(R (R Z3201 u61 61) u64 64),Z4155⟩,⟨Z940,(R u98 Z2152 98),Z3637,Z940⟩,⟨Z1214,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3916,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1282 u91 91),(R (R Z2641 u119 119) u123 123),(R Z3944 u91 91)⟩,⟨Z543,Z1535,(R (R Z2934 u59 59) u61 61),(R Z4045 u91 91)⟩,⟨Z778,Z1888,Z3339,Z778⟩,⟨Z1032,(R u48 Z2242 48),Z3793,Z1032⟩⟩,⟨⟨(R u65 Z227 65),Z1344,(R Z2696 u114 114),Z3966⟩,⟨Z613,(R u127 (R u95 Z1599 95) 127),Z2994,Z4069⟩,⟨Z814,(R u104 (R u103 Z1985 103) 104),Z3493,Z814⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z3859,(R u82 Z1107 82)⟩⟩,⟨⟨(R u104 Z395 104),Z1413,(R (R Z2752 u119 119) u125 125),Z3991⟩,⟨Z646,(R u34 (R Z1729 u2 2) 34),(R (R Z3096 u59 59) u64 64),Z4129⟩,⟨(R u82 Z902 82),Z2100,Z3591,(R u82 Z902 82)⟩,⟨(R (R Z1178 u71 71) u119 119),Z2363,Z3897,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u65 Z449 65),(R u95 Z1485 95),(R u63 (R u55 Z2815 55) 63),Z4018⟩,⟨Z702,(R Z1824 u40 40),Z3223,Z4159⟩,⟨(R Z964 u91 91),(R u98 Z2160 98),Z3670,(R Z964 u91 91)⟩,⟨Z1223,Z2511,Z3921,Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

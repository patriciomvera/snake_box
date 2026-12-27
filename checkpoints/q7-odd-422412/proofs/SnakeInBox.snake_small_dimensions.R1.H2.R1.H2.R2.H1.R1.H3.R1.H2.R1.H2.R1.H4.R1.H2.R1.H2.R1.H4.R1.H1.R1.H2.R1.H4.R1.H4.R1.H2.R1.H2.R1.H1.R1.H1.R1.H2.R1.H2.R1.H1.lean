import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138548666662936) (lf 90119) (lf 90119)) (lf 102816082649227) (lf 7315628109) (lf 1974385)) (node (node (lf 936845490254913676) (lf 16912859260) (lf 936845490254913676) (lf 936845490254913676)) (lf 8929043885775664726162) (lf 133605361377491) (lf 2072701)) (node (lf 50029859659795) (lf 12685107371) (lf 6241869909) (lf 3162419)) (node (lf 88521223381137) (lf 56630687948871) (lf 127558852821158) (lf 3539303))) (node (node (node (lf 10134560903) (lf 12483543070) (lf 10134560903) (lf 10134560903)) (lf 12684992683) (lf 5302214727) (lf 1990771)) (node (node (lf 14161240211) (lf 14631256154) (lf 14161240211) (lf 14161240211)) (lf 16443220149) (lf 16443416787) (lf 25636634718)) (node (lf 6862900449933387776138) (lf 139100906021045) (lf 139103053717661) (lf 3547567)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 132506789404873) (lf 3482023))) (node (node (node (lf 352267) (lf 12214255651) (lf 352267) (lf 352267)) (lf 62126769446953) (lf 7583965261) (lf 66528306159669)) (node (node (lf 47830836371463) (lf 131954281152576) (lf 47830836371463) (lf 47830836371463)) (lf 101717107859607) (lf 14430027926) (lf 3293443)) (node (lf 6936696433977169445004) (lf 1581215) (lf 6375989279) (lf 3440975)) (node (lf 127005338443943) (lf 1663051) (lf 1630361895557480490) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 16912449571) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497320592) (lf 1728595) (lf 9298276040563618513076)) (node (node (lf 7896026205551489900678) (lf 138553095848026) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297269) (lf 51133398278219) (lf 3440927)) (node (lf 18144022470681) (lf 869298094524989600) (lf 958565) (lf 3539291)) (node (lf 7046897705) (lf 129206375243915) (lf 68727060930605) (lf 12483428368)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 15906480331) (lf 13577380161132188991536)) (node (node (lf 1812127763) (lf 113261912113206) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 1089990970954121427) (lf 14020102025498824769596)) (node (lf 87421711769747) (lf 12550758555) (lf 68725718605853) (lf 3359031)) (node (lf 864779649745649816) (lf 98530627489893313900199942) (lf 1908841) (lf 3342697))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 114363102478534) (lf 1666395641519816786)) (node (node (lf 117108257235091) (lf 15704997994) (lf 117108257235091) (lf 117108257235091)) (lf 31339772796967) (lf 16443416725) (lf 8658067521)) (node (lf 1286173) (lf 106115557138589) (lf 1135028616763703452) (lf 3260741)) (node (lf 1417385) (lf 1646665) (lf 136905372803273) (lf 3424627))) (node (node (node (lf 5033517067) (lf 12886237248) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 7583965201) (lf 112434528969722038816768052)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 712777) (lf 3482023)) (node (lf 8117414155484147122316) (lf 1499311) (lf 12987084340327048937504) (lf 3162451)) (node (lf 127005338427527) (lf 58829979639883) (lf 129758144512202) (lf 3383707))) (node (node (node (lf 2080514055) (lf 12886327360) (lf 2080514055) (lf 2080514055)) (lf 63225610018867) (lf 63228026216531) (lf 2039929)) (node (node (lf 101715631349911) (lf 16241279077) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703129) (lf 12765570287955625000986) (lf 3195173)) (node (lf 2214846481) (lf 811075) (lf 2007269) (lf 3408225)) (node (lf 12416589993) (lf 129207314768011) (lf 139104396091627) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 15369207836) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 14027432077) (lf 132507057856689)) (node (node (lf 5570256915) (lf 128655075131446) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 1089990970954113170) (lf 139104664395965)) (node (lf 120407060603027) (lf 35738221977629) (lf 6241755165) (lf 3522871)) (node (lf 352291) (lf 127007486189767) (lf 66527500755017) (lf 3506539))) (node (node (node (lf 92919001391241) (lf 126454441230366) (lf 92919001391241) (lf 92919001391241)) (lf 11879702699) (lf 13893189830) (lf 134706483716307)) (node (node (lf 954862087519248530) (lf 16912957564) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828630) (lf 5839151127) (lf 1056881)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 778327) (lf 3211591)) (node (lf 1876141) (lf 7047094345) (lf 8855486620552901755048) (lf 3342709))) (node (node (node (lf 11476885643) (lf 15435874339) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 132505178595529) (lf 136905641320661)) (node (node (lf 118207768879239) (lf 119860592590926) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558569) (lf 8120885273) (lf 3211535)) (node (lf 2214846487) (lf 1581121) (lf 106994141370980030466244642) (lf 3359063)) (node (lf 8486322021408760414342) (lf 99739700883462732043010058) (lf 129207784521898) (lf 3506559))) (node (node (node (lf 5301854215) (lf 14631157850) (lf 5301854215) (lf 5301854215)) (lf 133602945179827) (lf 102157552558725185994768402) (lf 13872528070710125199416)) (node (node (lf 828750302635278484) (lf 16912449637) (lf 828750302635278484) (lf 828750302635278484)) (lf 136902151184553) (lf 120410684874907) (lf 3326245)) (node (lf 4362346525) (lf 1745097) (lf 1612345848116297798) (lf 3514795)) (node (lf 15637749897) (lf 1053962173263995018) (lf 139104127639725) (lf 86871619387416)))) (node (node (node (node (lf 319495) (lf 10603487262) (lf 319495) (lf 319495)) (lf 3288702989) (lf 8707854109071898132620) (lf 132506990739632)) (node (node (lf 10403111059) (lf 12886425664) (lf 10403111059) (lf 10403111059)) (lf 12685090997) (lf 958549) (lf 139104597278908)) (node (lf 120407194820755) (lf 68723839311901) (lf 121510733455517) (lf 3408193)) (node (lf 1400995) (lf 127007083520135) (lf 108807456308923179341512744) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 136350046027806) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 5436465225) (lf 134156727763122)) (node (node (lf 30238650327059) (lf 12885729344) (lf 30238650327059) (lf 30238650327059)) (lf 101717107957927) (lf 14430126278) (lf 3195139)) (node (lf 121506572230805) (lf 9298023808194401697964) (lf 6376087631) (lf 3244363)) (node (lf 56628540153895) (lf 13490512009) (lf 59930565173323) (lf 3449251))) (node (node (node (lf 86321394720907) (lf 16107462768) (lf 86321394720907) (lf 86321394720907)) (lf 132503030800529) (lf 132505178546321) (lf 134706483601589)) (node (node (lf 118208171532423) (lf 136353804124246) (lf 118208171532423) (lf 118208171532423)) (lf 66524279136281) (lf 598041) (lf 3293467)) (node (lf 10805829783) (lf 11806492703664302850080) (lf 1089999767986790562) (lf 3211609)) (node (lf 3825541159) (lf 129206509478091) (lf 62129722712109) (lf 86871082516496))) (node (node (node (lf 114910844690577) (lf 15704899690) (lf 114910844690577) (lf 114910844690577)) (lf 133603213631667) (lf 133605092925651) (lf 16712106168)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 9150449853405433594024) (lf 120960977551514) (lf 3195179)) (node (lf 88521357631641) (lf 125358554317000) (lf 128108608643271) (lf 3359079)) (node (lf 129204361732267) (lf 7315497035) (lf 132507057627309) (lf 105563317338136))))) (node (node (node (node (node (lf 155659) (lf 86871887822876) (lf 155659) (lf 155659)) (lf 129205167055019) (lf 100344827939109294114947084) (lf 62129722695761)) (node (node (lf 936845490254913672) (lf 12483739702) (lf 936845490254913672) (lf 936845490254913672)) (lf 1482805) (lf 120410953375891) (lf 68727329366109)) (node (lf 50029859659787) (lf 12685107355) (lf 6241869901) (lf 3277107)) (node (lf 106113677893785) (lf 47834057990151) (lf 1044962122311188646) (lf 3178857))) (node (node (node (lf 13355786375) (lf 105563719991326) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 12322848423588720623686) (lf 64329148555347)) (node (node (lf 14161436819) (lf 1523813) (lf 14161436819) (lf 14161436819)) (lf 16443154581) (lf 14295916693) (lf 8658067577)) (node (lf 8043618172539944263826) (lf 103916399599773) (lf 139103053652125) (lf 3178821)) (node (lf 1384611) (lf 963883583378350214) (lf 132506789404841) (lf 3506545))) (node (node (node (lf 614411) (lf 12215148598) (lf 614411) (lf 614411)) (lf 62126769446929) (lf 5436448785) (lf 68727329415253)) (node (node (lf 47832447049751) (lf 133053792796736) (lf 47832447049751) (lf 47832447049751)) (lf 12282388631) (lf 118211594469526) (lf 3326211)) (node (lf 8117288054694580748428) (lf 1532087) (lf 761937) (lf 3457359)) (node (lf 127005875314855) (lf 50033081294923) (lf 130307900334283) (lf 3416479))) (node (node (node (lf 918828891648401546) (lf 16912769148) (lf 918828891648401546) (lf 918828891648401546)) (lf 8855301943827497287824) (lf 50033618231379) (lf 9150688575524852891828)) (node (node (lf 7896026205551422750854) (lf 15436914790) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 51133398278171) (lf 3490079)) (node (lf 2214846493) (lf 581699) (lf 1876195) (lf 3244381)) (node (lf 11879653543) (lf 129207314800843) (lf 110016382146554406048989228) (lf 105562780467216)))) (node (node (node (node (lf 1335431) (lf 12483526684) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 13758980237) (lf 13577380161132188794928)) (node (node (lf 3422740499) (lf 117659958689846) (lf 3422740499) (lf 3422740499)) (lf 3825639445) (lf 981902380739747986) (lf 14020102025498287898684)) (node (lf 87421711769739) (lf 102816351084699) (lf 8389369941) (lf 3408183)) (node (lf 864779649745649808) (lf 98531217785703672605851654) (lf 66528037642343) (lf 3359083))) (node (node (node (lf 84122371432583) (lf 119857371365406) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 114363102478534) (lf 1666395641519816754)) (node (node (lf 99516339658901) (lf 16107651184) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796951) (lf 1098999269653364884) (lf 8658034801)) (node (lf 33537319477275) (lf 139101174472885) (lf 1135028616763637916) (lf 3293509)) (node (lf 1482921) (lf 598087) (lf 136905372803241) (lf 3506547))) (node (node (node (lf 10403029131) (lf 13825761358) (lf 10403029131) (lf 10403029131)) (lf 106114751783057) (lf 101553901283135817486237712) (lf 112434676543674628493180980)) (node (node (lf 87421443301511) (lf 15704342595) (lf 87421443301511) (lf 87421443301511)) (lf 1515577) (lf 991319) (lf 3514795)) (node (lf 8117414157133615890572) (lf 1499295) (lf 1859683) (lf 3277139)) (node (lf 127005875298439) (lf 50033081278475) (lf 129758144512170) (lf 3408255))) (node (node (node (lf 5301739527) (lf 1425475) (lf 5301739527) (lf 5301739527)) (lf 63225610002451) (lf 50033618214931) (lf 8121131113)) (node (node (lf 101715094462601) (lf 16242221170) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184565) (lf 12765570287955624935450) (lf 3227941)) (node (lf 4362346527) (lf 696393) (lf 1892455) (lf 3440993)) (node (lf 15637815465) (lf 1053962173398221003) (lf 132507057873101) (lf 136349106503696)))) (node (node (node (node (lf 89070240874630) (lf 128653330300956) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 15906611405) (lf 132507057660081)) (node (node (lf 5570453523) (lf 131953610063926) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 1744981) (lf 139104127525053)) (node (lf 102814874558603) (lf 68723839311925) (lf 8389369885) (lf 3277117)) (node (lf 417827) (lf 113812943986823) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 128653464518686) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 1712209) (lf 134706483716275)) (node (node (lf 1237015) (lf 113262583201856) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 5839052823) (lf 1056833)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 778319) (lf 3342663)) (node (lf 1876149) (lf 860233) (lf 9150634525732254580904) (lf 3252619))) (node (node (node (lf 13624369291) (lf 15436374118) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 114912858284177) (lf 136905641320629)) (node (node (lf 118209782161559) (lf 15369617486) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558553) (lf 991317) (lf 3244303)) (node (lf 2080595991) (lf 35738221944865) (lf 133606435250403) (lf 3424599)) (node (lf 8486322024707295297670) (lf 99740291179273090748661770) (lf 1941613) (lf 3539327))) (node (node (node (lf 1216014781417340934) (lf 1425509) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 102816485367955) (lf 102158438002440724053245970) (lf 136905641238713)) (node (node (lf 828746454143238280) (lf 16913309820) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184537) (lf 120960977617098) (lf 3211559)) (node (lf 2214797329) (lf 1876169) (lf 1612345848116297766) (lf 3539297)) (node (lf 8560118009301034123400) (lf 1679437) (lf 130307900154029) (lf 11678187544)))) (node (node (node (node (lf 581639) (lf 10940039198) (lf 581639) (lf 581639)) (lf 7315267629) (lf 1695823) (lf 132506990543024)) (node (node (lf 12013723795) (lf 1523779) (lf 12013723795) (lf 12013723795)) (lf 12416622741) (lf 696341) (lf 139104060407996)) (node (lf 120407194820747) (lf 11658900734476825231388) (lf 139103053766861) (lf 3440961)) (node (lf 1466531) (lf 127008023109831) (lf 108807751456828358694338600) (lf 3375473))) (node (node (node (lf 900812294652502150) (lf 138549069316126) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416605713) (lf 7583965263) (lf 133605831098546)) (node (node (lf 47830836371475) (lf 15369502784) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957911) (lf 118211594469526) (lf 3227907)) (node (lf 103914386186381) (lf 1581243) (lf 6376087583) (lf 3375437)) (node (lf 56628540137479) (lf 15638077641) (lf 1630362445917470794) (lf 3187075))) (node (node (node (lf 112710479093899) (lf 16241680498) (lf 112710479093899) (lf 112710479093899)) (lf 132504104607889) (lf 1080978823360118984) (lf 139104933028053)) (node (node (lf 118209782145159) (lf 138552827412566) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023605) (lf 991257) (lf 3490077)) (node (lf 10671579287) (lf 12953559217) (lf 827491) (lf 3359067)) (node (lf 7046766631) (lf 113813212455051) (lf 68726792478797) (lf 10939924496))) (node (node (node (lf 792721505079361672) (lf 16107552880) (lf 792721505079361672) (lf 792721505079361672)) (lf 133602945163411) (lf 118211795902611) (lf 136905574121656)) (node (node (lf 17044376608787) (lf 138554572243056) (lf 17044376608787) (lf 17044376608787)) (lf 9150449853405433594008) (lf 990912328639266970) (lf 3309867)) (node (lf 88521357631633) (lf 1630279) (lf 128108608413863) (lf 3424615)) (node (lf 102815948431499) (lf 6241787981) (lf 8855504637150434525356) (lf 117657945423896))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940022812) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 14027432139) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074931) (lf 133605092909203) (lf 14020102025498824900700)) (node (lf 10404098780955983101962) (lf 103916399583387) (lf 8389369947) (lf 3309875)) (node (lf 106113677893777) (lf 56630151012359) (lf 127558852591782) (lf 3211625))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 114912858300615) (lf 64329148424243)) (node (node (lf 7748434236364146507923) (lf 1876154) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857885867424759956) (lf 16443482325) (lf 8658067569)) (node (lf 8043618172539944263818) (lf 139100906021037) (lf 1135028616763703500) (lf 3195205)) (node (lf 1417379) (lf 1035941177416278150) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 2885902347) (lf 1523747) (lf 2885902347) (lf 2885902347)) (lf 11216124826914660876304) (lf 7583965257) (lf 68727329415221)) (node (node (lf 47832446984199) (lf 136352327729216) (lf 47832446984199) (lf 47832446984199)) (lf 100617327796375) (lf 712789) (lf 3350935)) (node (lf 8117414157133615939732) (lf 1532079) (lf 761889) (lf 3490127)) (node (lf 127004935774343) (lf 58829174317131) (lf 130307900137643) (lf 3506557))) (node (node (node (lf 918828892453707914) (lf 12215238710) (lf 918828892453707914) (lf 918828892453707914)) (lf 8855301943827363070096) (lf 63227757764691) (lf 9298262528114529304756)) (node (node (lf 84122774184073) (lf 15705350250) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297257) (lf 51133398212635) (lf 3522847)) (node (lf 2214846489) (lf 614467) (lf 1908965) (lf 3318163)) (node (lf 12416524455) (lf 120410416439435) (lf 110016824868412175078228012) (lf 15369109520)))) (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (lf 8633913990596238000266) (lf 14832771277) (lf 13577380161131920359472)) (node (node (lf 5570224147) (lf 15369420854) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 1089988771796639890) (lf 139104664527069)) (node (lf 120407194837147) (lf 846779546229620890) (lf 6241820701) (lf 3424567)) (node (lf 864779649745617040) (lf 98531217821732469624815622) (lf 62129454243913) (lf 3391851))) (node (node (node (lf 92918464454791) (lf 10604027934) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 13960339658) (lf 1666395641519685682)) (node (node (lf 117108525703317) (lf 16241868914) (lf 117108525703317) (lf 117108525703317)) (lf 31339772698647) (lf 1761367) (lf 1056889)) (node (lf 51131384569883) (lf 106115557073053) (lf 1135028616360984732) (lf 3342661)) (node (lf 1876137) (lf 7047028807) (lf 132506789159081) (lf 3277173))) (node (node (node (lf 11476770955) (lf 14631067738) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 132505178595533) (lf 112434676557187076642734132)) (node (node (lf 100615985504407) (lf 16912449603) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 712729) (lf 3547567)) (node (lf 1302559) (lf 1433759) (lf 63229100089443) (lf 3293523)) (node (lf 6715398561535624495238) (lf 58829174300683) (lf 1062978719843958954) (lf 3441023))) (node (node (node (lf 5301854225) (lf 13825851470) (lf 5301854225) (lf 5301854225)) (lf 11289650596080848748562) (lf 63227757748243) (lf 8121131065)) (node (node (lf 6789122479188201341064) (lf 16643981413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 12765570287405265141786) (lf 3260709)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 57731273482311) (lf 3473761)) (node (lf 12416524425) (lf 981897982156300426) (lf 132507057873069) (lf 138548129792016)))) (node (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 14832738445) (lf 132506789224625)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 696403) (lf 139104597410012)) (node (lf 120407060603019) (lf 35738221912093) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 811043) (lf 127008023060679) (lf 66528037642313) (lf 3244397))) (node (node (node (lf 110512261177481) (lf 131951999451166) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 5436465229) (lf 134156727894226)) (node (node (lf 30238650343447) (lf 117660629778496) (lf 30238650343447) (lf 30238650343447)) (lf 1396146124410372118) (lf 12617996332616565440534) (lf 3162371)) (node (lf 103914654638235) (lf 139100905906333) (lf 778271) (lf 3162443)) (node (lf 1026919682631073954) (lf 14027399367) (lf 9150666052578913616040) (lf 3375481))) (node (node (node (lf 13624500363) (lf 15704342563) (lf 13624500363) (lf 13624500363)) (lf 106114751733905) (lf 132505178595473) (lf 139104664576213)) (node (node (lf 118208171532435) (lf 14362124374) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023607) (lf 696345) (lf 3326223)) (node (lf 10551960966121102983190) (lf 11806492703664571351072) (lf 1053968771944571042) (lf 3490135)) (node (lf 1384489) (lf 99740291233316286277107722) (lf 68727060930667) (lf 83572547584016))) (node (node (node (lf 114909770817677) (lf 1876142) (lf 114909770817677) (lf 114909770817677)) (lf 133603213615283) (lf 102158438020455122562727954) (lf 16712106216)) (node (node (lf 828750302635278472) (lf 131957099724906) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614182553) (lf 990912328639266970) (lf 3309863)) (node (lf 4362346521) (lf 1745101) (lf 1612345848116068390) (lf 3162467)) (node (lf 1400875) (lf 5436448843) (lf 139104396091597) (lf 100065759117336)))) (node (node (node (node (lf 2617434119) (lf 11678236702) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 44535523139655) (lf 132506722107568)) (node (node (lf 14161207443) (lf 13825949774) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 7852499029) (lf 1139544861982818492)) (node (lf 120409073868947) (lf 139101174472891) (lf 121510733389981) (lf 3506497)) (node (lf 1859747) (lf 118211393151111) (lf 108807751488355205353373736) (lf 3408241))) (node (node (node (lf 1138699) (lf 1425443) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 5436465169) (lf 2007157)) (node (node (lf 47832446984211) (lf 126456722931776) (lf 47832446984211) (lf 47832446984211)) (lf 12416639143) (lf 14430126230) (lf 3260675)) (node (lf 103914386137229) (lf 1581239) (lf 6376054863) (lf 3359055)) (node (lf 10846928731713944436742) (lf 15638012041) (lf 1630362445917470762) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 7084346957107568115856) (lf 941365585509941392) (lf 139104933028021)) (node (node (lf 6715326495144419672198) (lf 14630559834) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023593) (lf 12691900401952093700120) (lf 3359007)) (node (lf 87971601793174) (lf 12953526449) (lf 860261) (lf 3391835)) (node (lf 3825606697) (lf 129207314784459) (lf 59930564993069) (lf 11678122000))) (node (node (node (lf 936836693155217544) (lf 16241770610) (lf 936836693155217544) (lf 936836693155217544)) (lf 133603213598867) (lf 133605361361107) (lf 16712007864)) (node (node (lf 17044376608779) (lf 138555109113976) (lf 17044376608779) (lf 17044376608779)) (lf 9150449853405433495704) (lf 120410617757850) (lf 3326251)) (node (lf 88521357598865) (lf 47834058006599) (lf 127008828350631) (lf 3457383)) (node (lf 129205167038635) (lf 7315529805) (lf 9298226494919463764140) (lf 128653061865496))))) (node (node (node (node (node (lf 1138823) (lf 11678220316) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 14832738507) (lf 13577380161132188991568)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 133605361344659) (lf 14020102025498824900668)) (node (lf 10404368996933625331722) (lf 12550824107) (lf 6241869853) (lf 3326259)) (node (lf 106113677861009) (lf 56630687883271) (lf 127008761233574) (lf 3309929))) (node (node (node (lf 13355901063) (lf 113260301500446) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 114363102478534) (lf 63228563054643)) (node (node (lf 86321931657363) (lf 15436562534) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 14832803989) (lf 1056893)) (node (lf 8043618172539877081226) (lf 139100906021021) (lf 995415378645057692) (lf 3227973)) (node (lf 1482915) (lf 1035945575462789254) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 5033385995) (lf 1523875) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 5436416017) (lf 68727597867061)) (node (node (lf 87421443301523) (lf 138551351017536) (lf 87421443301523) (lf 87421443301523)) (lf 12282290327) (lf 8120885333) (lf 3449251)) (node (lf 8117414157133615939724) (lf 1532063) (lf 663585) (lf 3260753)) (node (lf 127005875364007) (lf 58829979623499) (lf 129207851638955) (lf 3359103))) (node (node (node (lf 2080514059) (lf 1523886) (lf 2080514059) (lf 2080514059)) (lf 1466419) (lf 63228026200147) (lf 9298276040562678857908)) (node (node (lf 101715094462613) (lf 16107044965) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297241) (lf 12765570287955625001034) (lf 3178789)) (node (lf 35736342749201) (lf 680003) (lf 1941733) (lf 3375457)) (node (lf 15637749927) (lf 129206509461643) (lf 110016824881924623227781164) (lf 128652524994576)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 15906513101) (lf 132507057856721)) (node (node (lf 3422773267) (lf 126456051843126) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 1089990970819895442) (lf 139104664527037)) (node (lf 102814874558611) (lf 1548349) (lf 8389369933) (lf 3506487)) (node (lf 319523) (lf 118211393167559) (lf 62129454243881) (lf 3457387))) (node (node (node (lf 110511187370119) (lf 15369224222) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 13960339654) (lf 1666395090623021106)) (node (node (lf 117110136348821) (lf 16644522104) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674501828646) (lf 5839151175) (lf 8658034753)) (node (lf 33537319477261) (lf 139101174472877) (lf 778331) (lf 3162439)) (node (lf 1482925) (lf 663625) (lf 136904835670185) (lf 3309941))) (node (node (node (lf 13624254603) (lf 1876131) (lf 13624254603) (lf 13624254603)) (lf 106114751766673) (lf 114912858316945) (lf 139104933028083)) (node (node (lf 118208171548823) (lf 117661569302606) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136309) (lf 8120885321) (lf 3383707)) (node (lf 2214846491) (lf 864793395251757214) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 8486285992611741450374) (lf 58829979607051) (lf 129758144315562) (lf 3473791))) (node (node (node (lf 5301854219) (lf 14362722390) (lf 5301854219) (lf 5301854219)) (lf 11289920812058490978322) (lf 63228026183699) (lf 8121032761)) (node (node (lf 720660063086346376) (lf 16644874360) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115288604825) (lf 121510733439179) (lf 3309861)) (node (lf 2214830097) (lf 1679561) (lf 57731273482279) (lf 3490145)) (node (lf 15637881001) (lf 1053955576194228362) (lf 139104127639757) (lf 85772107743256)))) (node (node (node (node (lf 188423) (lf 138548935098396) (lf 188423) (lf 188423)) (lf 4094042157) (lf 15906480269) (lf 132506990739664)) (node (node (lf 14161191059) (lf 138550679928886) (lf 14161191059) (lf 14161191059)) (lf 16443154611) (lf 761941) (lf 139104597409980)) (node (lf 120409073885339) (lf 68723839311917) (lf 139103053766869) (lf 3375425)) (node (lf 1368227) (lf 118210990497927) (lf 66528037642281) (lf 3309933))) (node (node (node (lf 110512261243017) (lf 133051511095326) (lf 110512261243017) (lf 110512261243017)) (lf 96768768688294) (lf 62127843434573) (lf 134156727894194)) (node (node (lf 47830836387863) (lf 119859653066816) (lf 47830836387863) (lf 47830836387863)) (lf 12416639155) (lf 118211661586583) (lf 3187075)) (node (lf 86322065875085) (lf 7084401006900703232156) (lf 6376087639) (lf 3195211)) (node (lf 1368103) (lf 15638012103) (lf 1925227) (lf 3424633))) (node (node (node (lf 909820593553113227) (lf 15704809578) (lf 909820593553113227) (lf 909820593553113227)) (lf 132504104607913) (lf 132505178579089) (lf 139104664576181)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136297) (lf 991305) (lf 3244315)) (node (lf 10805829787) (lf 11806492703664571285536) (lf 1089997568963535010) (lf 3178841)) (node (lf 3288670247) (lf 120410416455883) (lf 62129722712141) (lf 85771570872336))) (node (node (node (lf 114910844559501) (lf 15436464230) (lf 114910844559501) (lf 114910844559501)) (lf 133602810945683) (lf 120410953392339) (lf 136905574121656)) (node (node (lf 828750302635262088) (lf 136355146301546) (lf 828750302635262088) (lf 828750302635262088)) (lf 7084382990303170461848) (lf 120960977617050) (lf 3162411)) (node (lf 4362346513) (lf 1876181) (lf 1612345298024710182) (lf 3309923)) (node (lf 1342096881098178570) (lf 6241755211) (lf 139104396091565) (lf 12483493912)))) (node (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 5436465227) (lf 1085497268139327664)) (node (node (lf 12013756563) (lf 14362820694) (lf 12013756563) (lf 12013756563)) (lf 12685058197) (lf 14832804051) (lf 1056863)) (node (lf 120409073868939) (lf 103916399665309) (lf 139103053766813) (lf 3522881)) (node (lf 368681) (lf 127007486173319) (lf 136905372803303) (lf 3457393))) (node (node (node (lf 221195) (lf 1425571) (lf 221195) (lf 221195)) (lf 35737416572945) (lf 62127843434513) (lf 68727597867123)) (node (node (lf 30238650327047) (lf 128655746220096) (lf 30238650327047) (lf 30238650327047)) (lf 12416639127) (lf 118211594469526) (lf 3285391)) (node (lf 121508719730837) (lf 1581231) (lf 6376054815) (lf 3408207)) (node (lf 10847144904496058220550) (lf 1044949476249747592) (lf 1630362445917274154) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 16644333688) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497320616) (lf 1080978823225868432) (lf 136905641074869)) (node (node (lf 7896026205551489900690) (lf 136354072559706) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 66524816023577) (lf 1794139) (lf 3408159)) (node (lf 1318945) (lf 12953460897) (lf 893029) (lf 3490139)) (node (lf 7046832169) (lf 120410282221707) (lf 68727060930637) (lf 100065222246416))) (node (node (node (lf 936845489248239752) (lf 16644423800) (lf 936845489248239752) (lf 936845489248239752)) (lf 6863008549520194945170) (lf 133604958691475) (lf 136905574121656)) (node (lf 50029859676187) (lf 12685107379) (lf 1810525) (lf 3211569)) (node (lf 106113677910169) (lf 56630151028807) (lf 127558852821190) (lf 3506535)) (node (lf 129204227498123) (lf 5436448781) (lf 9298240007367613317292) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179247fc4810971 0x90c43449018abe 0x14cc21149038fba 0x10b2483c43b120b) (w 0xed421649098866 0x1f243bc490b8862 0x1b763e486dc921b 0x1f2438b490f8e2e)) (q (w 0x244e227842c9223 0x1eda38fc6cd0e3d 0x1c6e38d87b78f72 0x15fa48ac24306b1) (w 0xeec21749178aa6 0x1b7636e87669233 0x246e36787c70d41 0x1f1a48ec7c90f69))) (q (q (w 0x1a8448fc7670f92 0x1cac3b286ee9243 0x24961b689238342 0x15dc493c6c90ef9) (w 0x247648e87089253 0x10c2495c3e309e5 0x12dc218492d86f6 0x24c60f385b4925f)) (q (w 0x4a499c39d0861 0xe3c1ce837907b6 0x24de202842e926b 0xde249cc7c90f35) (w 0x1b9249dc44f08a6 0x1ecc3ca493d8d9a 0x17961b685e50e4e 0x1a8249fc433085d)))) (q (q (q (w 0x1b343e947d18fa2 0x10ba366c6e50d42 0x24ec213494186f6 0x251606884c09287) (w 0x251e29785351055 0x227c4a4c4cb115d 0x2536337860c9297 0x253e38b879b06b2)) (q (w 0x25460cd827d0025 0xaba380c7bb0e01 0xa74333495385aa 0x255e1da84c092ab) (w 0x24e630389390ef1 0xed41d2844d06f1 0x256e148827e92b3 0x257611082230d2d))) (q (q (w 0x17224afc5e90c2d 0xba40da49618bd2 0x25962d4867492c7 0x259e1a0833f1039) (w 0x1dba4b4c6cf0f7d 0x25b638e896b8ee2 0x208a4b7c7a10e85 0x1dc43a249718d66)) (q (w 0x1b1e363870c8e8b 0x4a36ec6dd0a91 0x1d6a386c111022a 0x25d63b389738f92) (w 0x22da4bbc6b31131 0x1c3445049798d66 0x2134009470d908e 0x45c0878113109b))))) (q (q (q (q (w 0x218c009470d8e1a 0x25f6424801292f7 0x109a423c8470025 0x1f34350497f8736) (w 0x258e17789629303 0x13e24c1c3e51165 0xd5a4c2c51b07ae 0x14c445a498792da)) (q (w 0x49400681229313 0x209c29f88ce8247 0x150429e8828824b 0x213c0094125824a) (w 0x4a467c379109f 0xaca4c5c1190236 0x15a434a491d923a 0x1ee43a9498d8ace))) (q (q (w 0x1d42370c6e1131f 0x210c00947518f92 0x264628d83789087 0x222e44584cb1129) (w 0x1b8a4c9c7c30f81 0x1dbc2a446e38d96 0x1afc38146cb8d96 0xdb235fc6ed04de)) (q (w 0x15a434b49958e46 0x218c0da49978ace 0x1b14378486391e6 0xa2c49146c58342) (w 0x193c33c428b86da 0x80e10185ce8de3 0x18da479c09f0025 0x154c2e549238c9e)))) (q (q (q (w 0x266e29885489333 0x1d7239ec7c90e79 0xe6c217475d8f86 0x267e1c7842e933b) (w 0x186a4d0c64f0ce9 0x1ab446249a38bea 0x4fc05849a58d66 0x15a058c29f094e)) (q (w 0x150440e429f87c2 0xf94279454190da 0xd5c48887c6934f 0xc6444049118d42) (w 0x20fc00949a9900e 0x212e42580129357 0x26b629885351051 0x20ca4d7c5351061))) (q (q (w 0x26ce41b89b18a9a 0x14d441749b58a6a 0x26e629a881a936f 0x17324ddc9590c39) (w 0x17361ec81f90be6 0x73a4dec47b0979 0x79c30e41cf832e 0xeec2d949bf83c6)) (q (w 0x19da4e0c61b0c32 0x1e7a4e1c5650ad2 0x132c43f46c98d92 0x16841df49c590de) (w 0x8b42e749c788a2 0x103c2ff49c98442 0xdd422f49cb8ace 0x1f243c549cd86e2)))))) (q (q (q (q (q (w 0xbf40d582fa8f17 0xbf63dc87a885f7 0x10ba3d4c7c90f49 0x6bc17c49cf873a) (w 0x7a412e49d18352 0x16ec3c587be93a7 0x1ea63d4879a93ab 0x275e3d387c30e15)) (q (w 0xefa3d2c9690f49 0x354009496983de 0x159c2fe49d981b2 0x27763dd86b493b7) (w 0x277e0d080050dce 0x1e9a4f0c63f1071 0xb5445f47a78f86 0x278441d49e391ee))) (q (q (w 0x1adc35a800493c3 0x1ade1da83a68d6b 0x10ba3cec9930f39 0x1adc21649e5804e) (w 0xb543ff46b78862 0xb5443449e785a6 0xf5c21849e990ca 0x27b6228837893d7)) (q (w 0x155a4f7c3e31265 0x10c22abc19d0ac6 0x15bc15749f187ce 0x27ce1f184308adf) (w 0x209a4fac5e90b95 0xf8c4fbc5330a6a 0x18f434a49f9928e 0x27f62f4869493f7)))) (q (q (q (w 0x207a4ffc5350fe1 0x145c4c84a018a6a 0x4a501c4f31323 0x32425d49b99372) (w 0x18a42e989fa940b 0x281e29a881c93f7 0x20ca504c38f1321 0x1e843c74a0b8a6a)) (q (w 0x1a6c15086948f1f 0x1e363e1878c941b 0x1ea507c4a10919 0x11442174a1184aa) (w 0x32c06380129427 0x285e2e9869a942b 0x1a6a50cc5a10c2d 0x1eec3a44a1b894a))) (q (q (w 0x1cd250ec7230e93 0xf4439187358f76 0xf8c27e43d186da 0x245634f8914943f) (w 0x2312510c5d50d15 0xe3c26042d985b2 0x289624084fc9447 0x1dea513c5d50c15)) (q (w 0xe6c2184a298f72 0x247648e86709457 0x22da516c38f084d 0x260c45b4a2f8a5e) (w 0x9924c1c52f0a66 0x13044c44a31835e 0x186c0f585b29467 0xe742614a358c2e))))) (q (q (q (q (w 0x120c49a84c08987 0x12f442488bb08ee 0x28bc4c485331166 0x28de24f8378926b) (w 0x19d433e829d0cc9 0x98c0d482609473 0x103451b84bc84c3 0x10b4131c38f09f2)) (q (w 0x22cc411839d1316 0x14bc2998535116e 0x22ec49a8a331312 0x260c49749359092) (w 0x14d4411884913b2 0x13f449a85331166 0x208c4ec89830236 0x212649a88490a6a))) (q (q (w 0x12e249ac3d70851 0x27ec2dd4983884a 0x28ce029842c93f7 0x162451dc63d0ce9) (w 0x19e40f785b0947b 0x21245174a3f8cea 0x1a7c4ea868a9093 0x2126424898893ab)) (q (w 0x1b3e36787bf0d15 0xdb400289dd0e45 0x1a4415086668e47 0x68e0d180129313) (w 0x277633a85691471 0x21ba517c30f0d35 0x21c2520c86d0a7a 0x1fca29bc86f0a6e)))) (q (q (q (w 0x1552521c86505a6 0xd41bc45558ac6 0x14cc4364035835a 0x1a9c35988c6948b) (w 0x14a41ba852a948f 0x1e8e3b887a28a53 0x13e2524c4810979 0x18d2525c51b07ba)) (q (w 0x11f427b8a4d894a 0x29461f18426949f 0x19e2529c5af0ce9 0x220252ac67503de) (w 0x1afc0d04a578d32 0x13f420384f68d7f 0x14fc05b815494b3 0x15f62be8556816f))) (q (q (w 0x139c52dc75d0f95 0x1a9c2828a5d8d42 0xf2c3914a5f8a5e 0xed42c24a618786) (w 0x154c31a4a638776 0x13cc02983ee94cb 0x8b40da4a6789ee 0x19e452a86950532)) (q (w 0x1aa418c835494d3 0x17f620985fc94d7 0x1b3e27386cf0eb5 0x16ea536c2570c31) (w 0xee401d4a6f8baa 0x29ce0f68a718046 0x1c8a53ac59f0c39 0x6f253bc46b08c6))))))) (q (q (q (q (q (q (w 0x29e62bb85710b1e 0x1e8453dc7cf0d41 0x13aa3bec77d14fb 0x17f253fc3c901fe) (w 0x17f630e86170452 0x2a061bc847707d9 0x10b2541c50509d5 0x1dc43d54a858782)) (q (w 0xe2543c75f0c52 0x17bc2e441ed83da 0x1dba545c3d91513 0x111430347a38f46) (w 0x1204438458d8b1a 0x6d42f685b4951b 0x2202547c6590ca2 0x17b40da4a918bd2))) (q (q (w 0x295451f82911527 0x2a4443d4a958cf2 0x181a548c6ab0d46 0x168c2c04a978876) (w 0x201a54dc1c31533 0x5943f94a9d82c6 0xc3c0a48806953f 0x2a8634286870a12)) (q (w 0x201a551c7cb0d41 0x141c4408aa5864e 0x141452b8aa78a0a 0x1f0c3e54a5789fe) (w 0x2aa635087cb8f82 0x22042828aab8d0a 0xdb2556c63d0caa 0x3c43f9472d8e5a)))) (q (q (q (w 0x45c54e8154955f 0x1efc3434a9d81f2 0x17fc0e28a989563 0xa42c04a99836a) (w 0x2a640d48a8f0afe 0x154c31a86590caa 0xb0c25e4ab386ea 0x55255ac6510c72)) (q (w 0x1df42b846cd8d9a 0x1fca55bc87b0b16 0x136c25e8ab981a6 0x28fa55acab510fe) (w 0x9d4549ca551526 0x2af64ad86789577 0x12f404d8abb9576 0x2ab255fc6510c72))) (q (q (w 0x21a2556c5d30a5e 0x24243034ac192ce 0x15c43bc87c90f36 0x21dc2e9887b0b16) (w 0x2b0e21985488ef3 0x1c243e4842d0ece 0x21a44f4816b0562 0x96c01c4ac590ca)) (q (w 0x14a40c180f706c2 0x6ac14a82930956 0x2b144b1833b04fe 0x17a42f688810a0a) (w 0x1fcc067881d0ef2 0xdec059809b09b6 0x152c29784b9097a 0x2ab431c82670c6a))))) (q (q (q (q (w 0x20fc43a8abf10fe 0x15c23bcc871156a 0x183c33a49399272 0x1de41d3843092c7) (w 0x15c42c486748ef3 0x1f343dc877b155b 0xe0429c8ab58d42 0x28fa55fc65110ee)) (q (w 0x152c55f4ac590ea 0x24e255fc6510c6a 0x1d5249cc58b0876 0xd1c43347558ee2) (w 0x1a2a564c81d158f 0x25423e5c6a10f96 0x2adc43b4acb840e 0x21bc55f89c4956f))) (q (q (w 0x1de443683a50972 0x34104477990e2 0x10cc2114abf84fe 0x1f74036881c959b) (w 0x2b4608f8866959f 0x18e441f809f0026 0x1de427e84f3094a 0x26c1f380128ef3)) (q (w 0x2b4e25c84bd074a 0x170c31a86511389 0x170c41f863b15a6 0x1c8438847798ef2) (w 0x1a8415887d30e23 0x12e401384bc95ab 0x21d441f8aba95af 0xb9c33c4abb8ca2)))) (q (q (q (w 0x19443f986391576 0x21bc00489c5099a 0x19c23bcc77915ae 0xd0c4334abb8596) (w 0x2b6e216886c95b3 0x822496c92d0ae1 0x2a6c13f430b8616 0x88c56585ff036a)) (q (w 0x33c40e4a9b8aa6 0x2b7e15a886495bb 0x2a3c2c082c50399 0x6dc56f42c58aa6) (w 0x17fc2d185810586 0x1f0c38582c50352 0x13c0298aa10f82 0x26c0098a9b0ba2))) (q (q (w 0xdd42e984bd0166 0x18f441f88751566 0x99c25284a90cb2 0x18d432a88810c76) (w 0x21c44e287790aa6 0x1de42a986350ca2 0x13cc02988f2858b 0x18ec25282c5149e)) (q (w 0x1de42a98ab30c6a 0x21ea162c875107e 0x1a9c440470b8d62 0xb1438585e90ef3) (w 0x2b5c1d284b8858b 0x23ce31e8aaa8e17 0x2a3e44086a50c6a 0x24e454dc37b0971)))))) (q (q (q (q (q (w 0x10b44368ac510fe 0x2a8643b887b0d4a 0xe0449c8ac510fd 0x2a84437842d10da) (w 0x18cc43b887b0d4a 0x23cc31c49398a96 0x10242e98a8f1272 0x17ac43d86a5081e)) (q (w 0x17bc44085050a5e 0x24e643a82c506f2 0x21c2185c0510615 0x104c204893909e6) (w 0x24e643a82c506f2 0xa40e18acb157d 0x199c2d3857f0b02 0x18ec2e88297036a))) (q (q (w 0x17cc49c85530c6a 0xb141bc84090bde 0x23ca162c875107e 0x21ec2e98ac50d62) (w 0x24e617387f291e7 0x17bc440850511e5 0x128451f4a8f8a5e 0x21d45478aa186f2)) (q (w 0x103c2164a8f858a 0x1e7e53e879e9567 0x21b421d8a7d8c0e 0x1ac429785d31566) (w 0x2a3c43b887f0b16 0x11e44e24ab390f6 0x2a3c5598379157f 0x1fca547c2c510ea)))) (q (q (q (w 0x2a4c1768ab3899a 0x21bc43a883f0cf2 0xde423c84a1138a 0xb1443a8a8f0bd6) (w 0x2a4e0b4881c951f 0x271256fc42f10d9 0x11e42508637152a 0x2a3c2e1840906f2)) (q (w 0x2a3e1628875107e 0x45c403851311e5 0x18c42e880510412 0x104c27c8531107e) (w 0x17bc44084090be6 0x21d423e83790bd6 0x2a3c438848110de 0x30c0aa48f3858a))) (q (q (w 0x17ac4798a3e952b 0x2a3c438847d06f2 0x12044e28875058a 0x23ce1628a8f10e2) (w 0x19e2547c58b0ae1 0x79433e4ae1856e 0x256a571c5a70b02 0x194c31b8679060e)) (q (w 0x20fc56c8ae3036a 0x10242f985d110ea 0xde42f981b495cb 0x1602573c4a10ca6) (w 0x1a62574c5a70386 0x193c1bc849f14d2 0x24e44324a698bde 0x174418584f89273))))) (q (q (q (q (w 0xde420484130be6 0xdb2185c55308fa 0x2b8c57347278e4e 0x21d416288f30aa6) (w 0x2b941bc4aeb907e 0x28c43a88f30aa6 0x52c4034ae5858a 0x100c2a4812f02be)) (q (w 0x1e64394836d0882 0x1a1414786490f5a 0x1f2439d87670f7e 0xf0427386cf0eb6) (w 0x8b411784c90ba2 0x127c2ff886f0446 0xdd424984790946 0x1414575863715ca))) (q (q (w 0x1884439886b0a5e 0x23cc2a984610ba6 0x29a4440866910f6 0x4be41f8875058a) (w 0x1442c081c50025 0x2b9c2e884f90b4e 0xde431b84090826 0x21c423e84870616)) (q (w 0xb1443a883f025e 0x3c2097c8f30aa6 0x1da425b854902be 0x1f042da87c30afe) (w 0x199c15186850356 0x1a120e2c63d12aa 0x732185c6070f3a 0x15fc2c082710742)))) (q (q (q (w 0x9fa201c5b5036a 0x6ac41f8ad9060e 0x10ec0e286370806 0x12144bf87f310da) (w 0x220428289c509b6 0x17bc20785f30ba2 0x21d441f83790812 0x23cc2a982c50ba6)) (q (w 0x14bc097887f10f6 0x160401483a2838b 0x161a39dc57f0807 0x2afc0e2479d873e) (w 0x161a0e2c12f058a 0x181a3e0c57f1262 0x12044e247c38b12 0x4bc16281c510e2))) (q (q (w 0x7162cf8674825f 0x2712498c3e70859 0xde423c84a1038a 0xb1443a812f0bd6) (w 0x29a43bc412f91e6 0x20fc0978a9110fe 0x2a12097c2c510ea 0x193c34a42c58866)) (q (w 0x23ce54f881c8ef3 0x20fc00989d90192 0x5a40bb8ac093b3 0x113c548c7dd14d3) (w 0x1d9c4848549085a 0x141435087c70f92 0x28fa484c3d90a5e 0x242454fc8810c9e)))))))) (q (q (q (q (q (q (q (w 0xf042e7490990ea 0xde4484870a957f 0x10b4385490990ea 0x21c41ee84f3081a) (w 0x242643a83791212 0x1f72572c3d90859 0x2f425a4ae782ee 0x15dc0dd8a7714c2)) (q (w 0x1cac3b287770aa2 0x132426283cb06da 0x1d4c3bd8743120e 0x1f343e787b90f42) (w 0x266a3a9c3810a62 0x10b4219844f1522 0x1f24436876707b2 0x141435087c70ea6))) (q (q (w 0x16dc439883d10d6 0x21ec43a837907e6 0x21bc298886510ee 0x262c015807c95d7) (w 0x5bc3f9881d0fba 0x266c266815f02c6 0x20fc3e387c90ece 0x10b4436843b0d42)) (q (w 0x147420a840d100e 0x29641ee84f309fe 0xde42988aeb10e2 0x1056437887b10ea) (w 0x10524c5c9a910d1 0x21ec35889090c42 0x21b43a986a0882b 0x264421688710a6e)))) (q (q (q (w 0x22043bc8407081a 0x20f44358865082a 0xfcc2db862110e6 0x2424437887506f2) (w 0x21dc097887b0d62 0x29e400c8576882b 0x1d943bb86f50aa2 0x1324262836d0e56)) (q (w 0x21ac3e687b90ef6 0x1d4e1c08873107a 0xf6421684331335 0x5ac3e4886d0ece) (w 0x207443487c70ea6 0x14141a5833d0d42 0x1ac41f985b70c42 0x14c4153887710f6))) (q (q (w 0x1d4c35047c790de 0x13cc206842d10da 0x14c43e3887107ba 0xde41f985b70c42) (w 0x1ac4484886f10ea 0x1054153887710f6 0x10aa20ac875153e 0x152c2b8442b86f6)) (q (w 0x1dec54d85708ea7 0x152c35087cd0f72 0x21d41bc83d90b92 0x162c355852f025e) (w 0x6bc33347c790fe 0x47404f82090c72 0x21c452c80510026 0xf6449985cf0f8e))))) (q (q (q (q (w 0x21d41bc812f107e 0x1cac1b6411d8d02 0x21dc08e870a8f8f 0x1a8208ec41510f6) (w 0x152c31a453b8a76 0x18ec14b86669213 0x10544e2499b8c6a 0x1df4496411d823a)) (q (w 0x4bc1ec85c90a96 0x1c2c297887506f2 0x105443f858b0d56 0x280a3bec87710f6) (w 0x1df44e2492d87ba 0x474440892d10e2 0x47620a887506f2 0x10b220ac21b0bc9))) (q (q (w 0x24b61ec877d889a 0x26a60b281751581 0x15c42bb81db0b39 0x1ddc3c3855114f3) (w 0x13141b6872b0eca 0x1f343dc877b0992 0x1c2c43783810d42 0x21cc41e886b0d4e)) (q (w 0x18041f985b70c42 0x21b429c88770cd2 0x21d41bc811d125a 0x12f406487f28e57) (w 0x24b41bc4a9b89b6 0x2a7e08e8875125b 0x2a7c575c70b1389 0x16ac0da472b8e56)))) (q (q (q (w 0x103414989c90c2e 0x1de431c8697080e 0xc044334a9f8c9e 0x101420685cf0d36) (w 0x1cac4408a9f146a 0x21d41bc812f107e 0x2a944334301823a 0x87c30d472b81fe)) (q (w 0xc24028840d0412 0x173c41f8a5909e6 0x28741b64a9f87ba 0xc0454f8870943b) (w 0x4bc43a8379023a 0x81c1618abc823b 0x26c56980130b9e 0xc0641f84bd15ae))) (q (q (w 0x21a254fc6511589 0x96c3ee4ac586ae 0x2bb60b5816910d2 0x2b41d3802301dd) (w 0x1fcc403842f142a 0x259c434817502e2 0x20fc0af8aed103a 0xac425884e6942b)) (q (w 0x1c5c3e487090eb6 0xd74432886906b2 0x285433c82cb056e 0x10b411c83c107ce) (w 0x2a7c13386510c36 0x4bc26f853710de 0xc1c433435d8a0a 0xadc15888648e13)))))) (q (q (q (q (q (w 0x139c25886790596 0x1d6c38485cf0782 0x1d9c3b887c90e1e 0x1f7453485490ede) (w 0x19441ae843308aa 0x14dc4378a9f04ce 0xade282812f09be 0x16241e08acd0c2d)) (q (w 0x1d0c38485710b9e 0x1f3c3dc87a10ef6 0x21b41c086a10f9a 0x21dc4378a9f056e) (w 0xade09784df0a6e 0x219a1aec7710ebd 0x1c3e328869705fe 0x1c3c44086a7056d))) (q (q (w 0x152c0978301025e 0x47432886390c6a 0x2af408f84fc856f 0x26c15f8ad30026) (w 0xc0625e8ad70cf2 0xc1c04f8ae11579 0x1de2387c5cf09fa 0x1a9c55a47438a2e)) (q (w 0xf8c43683811482 0x20fc180886f0e1e 0x21c43a1888110ee 0x152c31c812f056e) (w 0xade08e86510c6a 0x1722180c0c30561 0x18cc4e28ad715a6 0x18ce15b812f107e)))) (q (q (q (w 0x81c40380630291 0x219c07c80ff03fa 0x1b943448155061e 0x1dcc3b887210f8a) (w 0x14140b485490ede 0x136c3f946e58fba 0x173c372881d019e 0x28d4219842508aa)) (q (w 0x12e4059837b156e 0x271443f8875097a 0x18f415b8375025e 0x195444084a50952) (w 0x18cc31d854b023a 0x2baa319c2b715d6 0x18cc43884f307c6 0x18ce08e84a5056e))) (q (q (w 0x281c438815b09ed 0x2902372c4bd0a5e 0x18cc37285371256 0x2b2229bc11d094a) (w 0x2b4255463381fe 0x1c3e15b89c48dcb 0x14ac12e835f0281 0x2704255869708aa)) (q (w 0x6ac14a8293156e 0x1340ff827f085a 0x4c2e7820700a2 0x26c161837b15a6) (w 0x12f425c8ad70e16 0x21d441f84df0e1e 0x21fc08e8375025e 0x18d42a58639056e))))) (q (q (q (q (w 0x6bc13f404d8a6e 0x27c09082090696 0x173c27e830700a2 0xa5649583e30a32) (w 0x2baa161c5170d29 0x20fc0268871052a 0x18e415b811d025e 0x14bc438404d8a6e)) (q (w 0x18e40268a45052a 0x474097883f0a6e 0x172402a83ec809b 0xb7c55c411d8b96) (w 0x220214ac86913d2 0x13fc282835f8d2a 0x14ec48f85488957 0x1ab4026452b8a0a))) (q (q (w 0x13a2026c2b710fe 0x186215bc6a114b6 0x108a29bc2390b12 0xe04483453b8702) (w 0x1c861cd84b88e1f 0x154c31d87091331 0x185a026c04d025e 0x6742aa47098b3e)) (q (w 0x7360cb81cc8aab 0x198a0e9c19703a5 0x15a433246638ad2 0x15660ce85588ccb) (w 0x822140c19b0501 0x66410642098332 0x82e0cc820a841b 0x19820e8c19703a1)))) (q (q (q (w 0x66c13f46618ad2 0x1d0e2b4895484ff 0x17ea333c5690ccd 0x15942d845fb8ace) (w 0x16d62b285b48b63 0x16ca2ffc5670bfd 0x66c4ad45b38aca 0x1d7e25289888eb7)) (q (w 0x192a2ccc55d0b31 0xd8c1c6464b8ac2 0xf561b283d4871b 0x166a1e9c36507a5) (w 0x15742ce459b8aba 0x19362b0864c8b3b 0x9ba324c5610c91 0x64c136426f8326))) (q (q (w 0x6f60c781bc84db 0x178a2f3c55f0bcd 0xd9c23a45e38abe 0x11c61b3847088eb) (w 0x7da239c36708e5 0x63c0df41f78322 0xe2e1b1838a837f 0x153a1c4c3630711)) (q (w 0x6542a8454f832a 0x1dbe06489bc8aa3 0x2a0a3bdc391138d 0xd9453047a18a5e) (w 0x1f261b38a768f73 0x2a72295c5350a55 0x1abc4a747cd8a6a 0x20fe0058a988f9f))))))) (q (q (q (q (q (q (w 0x12360c6c10009 0x1ae400246c38d86 0x1aee35d80048d73 0x682002c6bd0009) (w 0x1ba40d046bd8dce 0x1ba637581a08dcf 0x682375c6ed0341 0x1c941b641a18dde)) (q (w 0xdb6394836c8ddb 0x1b6a350c7d30d41 0x1eec3ba46db8ee2 0x1c963dd872e8ddf) (w 0x1be237bc7bb0ded 0x1ef439b46f98f7a 0x1ae63de86b88e53 0x1bb2373c7bd0dcd))) (q (q (w 0x1ecc35d46ed8f7a 0x1ba63d986e88d77 0x1d1a393c7b30e4d 0x1e64002472f8f32) (w 0x1bae3cc86ea800b 0x1b621b6c79906d9 0x1d943a646d98eca 0x1b063b286c08e6f)) (q (w 0x1b523a3c7650f8d 0x1c5437e46d58e2a 0x1c1e38a87068dfb 0x4a361c7150d85) (w 0x69c0094197832e 0x6760ce8012834f 0x4a0ccc1990025 0x694009419b8336)))) (q (q (q (w 0x1c5640d8012834b 0x4a3a6c8530025 0x2164009476590b6 0x1dd640280128ee3) (w 0x4a3ccc85f0025 0x1f6c00947b390ae 0x2e00581b48027 0x6d2007c00f0369)) (q (w 0xda42a740118022 0xda61b48550836b 0xda20dac55b0369 0x158c2ac43698ab6) (w 0x15462b4875e8a9f 0x14aa2acc53f1529 0x159c41f452b8d4e 0x14ee1e4853a8ebf))) (q (q (w 0x18723ddc75d0e7d 0x276c11481a90b66 0x1f1e15d875a8f7b 0x1f4e007800b0335) (w 0x10b23edc3db0859 0x28c31b4805880e 0x104c30d481b8916 0x214e1d78924907f)) (q (w 0x215e2c885931249 0x2166434833b10cd 0x182a42dc91b0e2d 0x1b04382485f8f3e) (w 0x253e1eb842c923f 0x18ea4aac49f1499 0x276a4adc6370942 0x262630b861d0452))))) (q (q (q (q (w 0x21ec537878f14f5 0x8b42fd49bd90f2 0x1b124e3c6991383 0x19440e24a15862e) (w 0x293623c87209483 0xd62484c4611211 0x1b0c3a74a5b90b6 0x4400589aa8e9f)) (q (w 0x17543e54a61801e 0x17f23e5c87910f6 0x175443d4a778b3e 0x217e2ea885e9507) (w 0x13ac54ac46f0f71 0x108a54cc53909d2 0x174c3424a9d86f6 0x2ad6366881c953f))) (q (q (w 0x15c4273835d0efd 0x29823bfc3c90702 0x2ae643a82eb05e2 0x10ba55ec85b06a9) (w 0xfc4569c007074e 0x174c1854aeb885a 0x201c254814495df 0x3e439580ff0d32)) (q (w 0x10c41bd84b495e3 0x2bd60aa881c95e7 0x174457bc2230bfd 0x155c57dc5c915f3) (w 0x2bf625c8721084a 0xb2c14a82df155d 0x18f43144aaf90d2 0x1e1a580c54b15ff)))) (q (q (q (w 0x17a408e4b038e8e 0x2c1e3a38796960b 0x1662584c21d0bc6 0x26aa2ccc6e70f0a) (w 0x2c2e25e8ad70132 0x2c3627984f700a6 0x13c42164b0f88ee 0x281406889aa9623)) (q (w 0x17842ef8924940b 0x46c08c89aa9627 0x2c5e2ea8606962b 0x1a642f8829914c1) (w 0x196c52a86790d2a 0x1ccc1c54b1990ea 0x271c34a438b8d86 0x24e258ec65b1637))) (q (q (w 0x196c34a49398ab2 0x2c861e084f2963f 0x1d1425a842308c2 0x2c8e4c087d1131e) (w 0x82257dc3e315f5 0x118425e4b25860a 0x2ca631e8678964f 0xc2a595c2c10979)) (q (w 0x18fc1af4b2d8c7a 0xa8434d435f8c7a 0x2cc61508662965f 0x1a6a543ca8709cd) (w 0x2702598c6951662 0x13fc2558699025e 0x270643a83790caa 0xdec599c4610971)))))) (q (q (q (q (q (w 0x172259ac90709ce 0x2b9c1ab4b37880e 0x186430b823908ae 0x2b9e187833110d2) (w 0x2a9c19a82090b95 0x12ac34d88070c62 0x179a59cc4ff0a0e 0x17042f3c5bb042a)) (q (w 0x17d4573869a9677 0x2b9e283880709fe 0x11ca530c87514c1 0xf842e44b3d943a) (w 0x2ce62558b390c62 0x2a9e27f8aa70d35 0xe3252ec3c914b9 0x2d064838b3f8036))) (q (q (w 0x295e31e8a5710cd 0x6d452b84e10c51 0x1cc43bb8b410792 0x162c2ca86ed0e8e) (w 0x140c43588730c0e 0x260417e843b0a02 0x246c3cd87d10e8a 0x295e03887228b2b)) (q (w 0x21e41e4854d0b75 0x21a25a1c5d30bd2 0xc3c1988aaf06aa 0x12ac598869b0952) (w 0x141c40384ff10fe 0x108c2a68b3e968b 0x17a443c83c90b76 0x2d142e9859510f6)))) (q (q (q (w 0x1f4438f878d0e8a 0x21fc31086a11546 0x15142a186ed0e62 0x271443588730a06) (w 0x21fc26984cb09ae 0x6c36187328b2b 0x2d042378045168f 0x29742df84eb120e)) (q (w 0x2a8c3c6875d0792 0x2d1a5a4c7d10e8a 0x241c5a0846f007e 0x12f25a3c4e709d6) (w 0x1c440e4b4b819e 0x118423787b91696 0x1d1c3bb81b50c52 0x162c5a48b470786))) (q (q (w 0x21ac43986070cd6 0x134c26584d7107a 0x260417e84db0fe6 0x1f443a28aa30eba) (w 0x2d2621d891b0f36 0x2d36290852306f1 0x201c43483310d36 0x2d3e43a816302d6)) (q (w 0x118427480f902b9 0x2d3c40e80cf1696 0x15245a485d316a3 0x1d7426d87f30876) (w 0x2d4e3e8896b1546 0x29fc5788521100d 0x11845a5881d15e3 0x21e41e48a5d09d6))))) (q (q (q (q (w 0x21d42fa85e906f2 0x2abc151869696ab 0x21a41ab8359061e 0x96412d825314c2) (w 0x10f430d87dd0472 0x2d44151c5490866 0x21b45a9887b16aa 0x1a8438f84db0fe6)) (q (w 0x1f444b58aa30eba 0x2d4e291811c955f 0x21c44368595155d 0x2072557c87f138a) (w 0x13ac2a48b4b029e 0x29743ae896b08c2 0x53e1e48aa30fa2 0x136c3f9812f10f2))) (q (q (w 0x2d442a44b558876 0x2a8c3e8875d12d6 0x17241e084e696a3 0x1342a9846116af) (w 0x10ec5aa8b5096b3 0x2d6e26d87f310e2 0x1e441ae8af109d5 0x2d2c2a5881d0b76)) (q (w 0xf2432a84790c6a 0x4bc2fa887906f2 0xa8a3c8c8750ba6 0x2d4438f896b0a8e) (w 0x1fcc3c886a10fa2 0x2d6c43d886d09b6 0x21fc4e2887110da 0x1e464408aaf10fa)))) (q (q (q (w 0x2d04483856d0c0d 0x1e343a2879b0b76 0x2bc655187d11236 0x174c09788790792) (w 0x1325a0c4cb09ae 0x270643e89c11672 0x17641aa82db0341 0xf243508af10e3e)) (q (w 0x21a40ea89c110f2 0xc3c198833514c2 0x2d04255869b0cae 0x21f4265883d10f6) (w 0x201c2a1854509fe 0x1d1c37687310a0e 0x134c43588730a06 0x11e437249c189ae))) (q (q (w 0x7c407a46e58caa 0xd541658ae7052a 0x12ac32b8a61061e 0x1a6c1988869066a) (w 0x141c40384ff0bea 0x2704372837910b6 0x13fc2a28507100e 0x1fcc557887d0f22)) (q (w 0x21fc43a89c509b6 0xa56440887110da 0x12ae43a8b591469 0x2cfa3c8c25314c1) (w 0x150c37684230e62 0x5d43f9485b89ae 0x2abe4c986849383 0x4bc43e863f1555))))))))) (q (q (q (q (q (q (q (q (w 0x7743384ae78ba6 0x6d22cbc5970c1a 0xa2431586710b16 0x1ddc2cb81a1050a) (w 0x1a242f085df0e8e 0x1b2426b84d30d0a 0x29ec17e87b71326 0x10ec31f89811546)) (q (w 0x23c16782b08b2f 0x6f43dc81a10112 0x15cc2f0838503ae 0xda4303860d156e) (w 0x21dc37987770b16 0x2d6427486ed0e8e 0x1b2426b84d30786 0x297c3888a290eba))) (q (q (w 0x1a844c08aa314f6 0x1342308ae70876 0x141443d859710fa 0x21e4439886b107a) (w 0x17543424af190fe 0x141431f85971673 0xa525adcaa31326 0x21fc5ad84df0836)) (q (w 0x2d76439886b107a 0x60443489030f9d 0x136c40387f30306 0x60e0af85490a0e) (w 0x6d41ca8b330c51 0x18342c5866b10ee 0x1e543bb89010436 0x21ac43987270e8e)))) (q (q (q (w 0xf0c59a4b5f8752 0x2714269843b16be 0xd743a2814f10fe 0x20f45ad898105fa) (w 0x60c5ae887310d6 0x10ec3e8896b1236 0x27145a484db0fe6 0x2d2643f8a7b0d92)) (q (w 0x20f45ad85951101 0x25ac0c1887310d6 0x21fc21d891b0fa2 0x75c0d045959692) (w 0x12e404e848e9693 0x2d761ca8b5b8982 0xdbc1b8811d0aae 0x271444082950bd2))) (q (q (w 0xd842c48aba96bf 0x5ac57688690c32 0x174c1878ac91577 0x2d7c31f86850d12) (w 0x264c4c087b70c42 0xa8a5afc87f1546 0x8742f14b618bd2 0x18fc5b1c6850d12)) (q (w 0x1c9c3ca8b611102 0x21cc5af8549086a 0x1c7c43d841b10d6 0x271455189930d42) (w 0x21e443f84d309ae 0x1b3400b8a9896bf 0x5f4403881d01fe 0x152421e87dd0302))))) (q (q (q (q (w 0x2a6641e887302be 0x15fa2f1c7950bc5 0x1b0a3cac3950b42 0x2d2c40e810300e2) (w 0xf24275883d10d6 0x11bc23087d106ba 0x53c21a872d14ba 0x136c3f98a9916be)) (q (w 0x21cc4e284d709a6 0xd742ca84df10d6 0x2a6643f87d112d6 0xd625aec37116b9) (w 0xd0c4f486710a6e 0x262a29bc86910ce 0x7320bfc17902fe 0x27a6012898b81a6))) (q (q (w 0x2d0c43c83c910b5 0x140c43588730bd2 0x132c28288810a02 0x6040bc8ace9687) (w 0x201c2828881168a 0x1fcc2a289c50a0e 0x1e345a1887f09b6 0x1a8455187450e3e)) (q (w 0x2a6443f86210fa2 0x15fa2cac59510f6 0x21dc2a98a99872a 0x21e430385890b16) (w 0x10ec53d814f0d92 0x1fcc2e98b55159f 0x1cac40e4b4389b6 0x18c406784e90d2e)))) (q (q (q (w 0x2d1625c84c108c2 0x152c2a98ab706f6 0x21e4551875d1102 0x47443d843b029e) (w 0x60c43c829506de 0x1f4448d814f12d6 0x136c3f984df0836 0x271443d8b430876)) (q (w 0x60e43f859510fa 0x19c25a1c3950981 0x6f40d08647059e 0xe142b9860d03ae) (w 0x21cc43b8ab70b16 0x26043db8a29107a 0x6f643d8a7b0d92 0xda40de85530239))) (q (q (w 0x1bb43a386f30eee 0x2b3c2e985e10bbe 0x53c43c8af106de 0x137c20d886b10e6) (w 0x21f44e284d309ae 0x21fc26d87f30b2a 0x60e0c1887b0876 0x11ca0dec36f0239)) (q (w 0xdb440e81010e96 0x1d7421a8b4b09d6 0x2974551814f08c2 0x53e43588730792) (w 0x2982167c5530f29 0x21a41b082ef05d2 0x57c5648aed02d6 0x1e8404884728bc3)))))) (q (q (q (q (q (w 0xda42b8841d14be 0xdb43a3874b0eee 0xc3c2f08549086a 0x25ac342868b0cd6) (w 0x1f44514875d1326 0x21ac43989811546 0x17a444085ed0ba6 0x21e409782cf10ee)) (q (w 0x134c26d87f3029e 0x178643e84d70996 0x2b3e1db83b50c2d 0xa541b7811d168a) (w 0xa5644084df02be 0x298429386570d29 0xdc40f582530302 0x186c30b87dd06de))) (q (q (w 0xa8c219843d0956 0x1d744b582950a92 0x1a8455187d10e3e 0x21e443e84df0836) (w 0x134c26d87f3029e 0x60c2f084d70996 0x220443f8595138a 0xde422b8a90852b)) (q (w 0x21d402684ab08f2 0x186c1dd86188547 0x207406784c095e3 0xa8c5678af115da) (w 0x76418b81a08547 0xa0c2b9835906ae 0x21dc530836910d2 0x16b43bb825304b6)))) (q (q (q (w 0x1f7416782390b12 0x12ac30d86170e8e 0x15242198435087a 0x28a43ae896b0546) (w 0x260455187d10e3e 0x20f443588730d42 0x1fcc0a7887910fa 0x135c26584d309b6)) (q (w 0x16544e281830bc2 0x21a20a7c29510fe 0x60e11c825b06b2 0x25120eccb3f0845) (w 0x6f45ac42958742 0x1872151c4df0aa6 0x154c4cd44ab84b6 0xf2448b88788bc3))) (q (q (w 0x162c43b885b072a 0x1d1436486070b12 0x132c5a087d114f6 0x135c37687310a86) (w 0x1404281886b10e6 0x2d2c55a4b3f8ba6 0x138e23084e3011a 0x20740bc80cf02b9)) (q (w 0x138c27680f90202 0x108c1c280410d86 0x1e343a285bf10b6 0xf2455187d10eba) (w 0x2cfc43d85e910f2 0x1414440883d0ba6 0x15142658507100e 0x21cc26b872d0a86))))) (q (q (q (q (w 0x1fcc280850310d6 0x154c2e444e389b6 0x2cfe5538866956b 0x2714282888109c6) (w 0x53c43f859510fa 0x195423c8634829f 0x165632b863689c7 0x2d062f485f514cd)) (q (w 0x2d161fd83f70845 0x108c02180170d85 0xc5416e81a096ab 0x29841ab83590506) (w 0x8e412d825910d2 0x2b0218ac83d10e6 0x2b22560c16302e2 0xfa427c4b5995da))) (q (q (w 0x11f40264b5f822a 0xc525b0c87506f2 0x298218ac7dd04a6 0x4444d54b658666) (w 0x1c9c3b1851496cf 0x1d8e23086348a2b 0x18ac314809308e1 0x13dc1f48b0a96d3)) (q (w 0xf742e44b6b89e6 0x2c3c5984b6d8bd6 0x4544d54b6f8bd2 0x2dc627984f90906) (w 0x10e211804307a9 0x23ca205c40b00f9 0x23ce4ec80d901a2 0xde44d583951289)))) (q (q (q (w 0x276643a83dd07d2 0x216c1e0829516e1 0x12b4435887310ee 0x13fc26d87f309a6) (w 0x2dce24189aa852b 0x2dd61f48b6b128a 0x13045ba80d116e1 0x153443c804306f6)) (q (w 0x1c9c39c8543052a 0x135c269886b10e6 0x21c427f84db0fe6 0x2da428988070a1e) (w 0x26043e882fd0e8a 0x143c31f89950e92 0x135c256886b10e6 0x1e541bc429589a6))) (q (q (w 0x2dbc598854f0bea 0x41c64b7790ea 0x1cc439c83d50086 0x135c376872710b6) (w 0x2dc2000c54309a6 0x2d14403837b128a 0x120c4ec80010a22 0x21ac43985b716d6)) (q (w 0x2c3c26d87f3095a 0x627f887110ee 0xe3605980cf15e9 0x13041d08ad11355) (w 0x13e424180f9071a 0x21cc42d83c109e6 0x134c25684ff10d6 0x24f426d87f30a8a))))))) (q (q (q (q (q (q (w 0x21dc3e887450d42 0x84437c81f687ab 0x7642df87310082 0xf5420083f70c16) (w 0x2ddc43d800110f2 0x135c2568877161e 0x1d14551878d0a86 0x220453d86c90fa2)) (q (w 0x2714310887f052a 0x60a7887109fe 0x181c30684010829 0x13da1eac58b0083) (w 0x128411083e9164a 0x2cc434d85c90b96 0xf5443d85e913fa 0x21fc43588730b6e))) (q (q (w 0x15ac2ab888109fe 0x1be61bd84c0882b 0x3e4335838d0ae2 0xf0423084f90c52) (w 0x174c2fa85bb14ce 0x188443f8b0f1662 0x16ea42dc8790a9a 0x21c257ac40107ee)) (q (w 0x28a4350893d10b6 0x2a8c3c6898105fa 0x18342ec8b4890b7 0x15cc42d887b0c0e) (w 0x1d245b486410cd6 0x153457a8747132a 0x1b24000841510f2 0x29ec51482fd0f1a)))) (q (q (q (w 0xa5444089811546 0x20f443588730c42 0x271425684ff0836 0x134c26b814f10e2) (w 0x136c3f985430a8a 0x1204586400190fe 0xa54000887c852b 0x53c43884ff138a)) (q (w 0x105656088068003 0x2d8242dc6c50f11 0x4542964b0d87ba 0x58c56e4b25944a) (w 0x1341ca84b895bb 0xfa456884fc9693 0x2b4654d8ad71356 0x6d45b187a516d1))) (q (q (w 0x26543bb87970e92 0x5a43ee47a58e8e 0xefc2a4881d08b2 0x1eac01b896b019e) (w 0x161431480d3039a 0x16842a589450982 0x10d41bc8795072a 0x118423b87a507e6)) (q (w 0x21cc43a85b715a2 0x134c26584d710d6 0x180426d87f310e2 0x201a01bc56b0c7e) (w 0xde435a851901f6 0xf427b8a5900e2 0xe344d5881d01f2 0x2a6c25e8ad71696))))) (q (q (q (q (w 0x1fcc41e886b10ea 0x96c29b47a589b6 0x1a8438f863f0c36 0x10f43ee89810f6e) (w 0x16e40ec84330a8e 0x2654398874916d2 0x1a142e985db0dda 0x1f4417e89930e8a)) (q (w 0xdc43c89811546 0x135c43588730ad6 0x21f431f84d30996 0x26ac1cb8b74806f) (w 0x2b4424184ef1502 0xf7426d87f310ea 0x174c20d85c907d2 0x2da20ecc63f0d0a))) (q (q (w 0x15342ed8537943a 0x264c34281d910f2 0x155c4c08aa305fa 0x21f431f803710ee) (w 0x135c438886b10e6 0x2c9201bc4d30996 0x1341f4836f06e2 0x57c55d41d98902)) (q (w 0x176c18789950f4a 0x21cc34286890ba6 0x207426984d710d6 0x24f426d87f31696) (w 0x264c4c087b70d42 0x1d2625c83951546 0x19b431c826715a9 0x25544cd47a58c7a)))) (q (q (q (w 0x21e43d287490aaa 0x34c4d5886503b2 0x2a6c25e8ad70166 0x1a0401b8481052a) (w 0x21c44e2800110ea 0x21fc26d87f3029e 0x16140f1898a806f 0x168457889450982)) (q (w 0x21d45b78991072a 0x88410447498bd2 0xc1627b869b060a 0x26445678a050975) (w 0x2cc2182c875060a 0xfa4182847709de 0x1d242ab85c90b96 0x2c3c5bb43058bd2))) (q (q (w 0x12ee43a87951322 0x18ac5b480930e9d 0xf433581bb0c52 0x26ac43285710aee) (w 0x12e456b80d306f6 0x20f44358a9b097a 0x136c3f984d30996 0xf142ee85ba8e93)) (q (w 0x1b0c35a872d0d7a 0x26ac13581b9007a 0x130406980d110ca 0x15c42b9837b070a) (w 0x18a4317866b0c82 0x21cc3a484610906 0x134c26b883d10d6 0x153426d87f310e2)))))) (q (q (q (q (q (w 0x1e3425d85dd90ee 0x26045518a2905fa 0x21f418288790a9e 0x21fc26d87f3138a) (w 0xdc440814f10e2 0x187c3608314860b 0x3ec03680710e3e 0x18d436686a10d1a)) (q (w 0x257c01e855502c6 0x26ac40e8395100e 0x147c05983b5076e 0x12e456b8b4b1322) (w 0x120414a8a9b097a 0x21d401b8881060a 0x21c44e2883d10d6 0x21fc26d87f3029e))) (q (q (w 0x2dac1ca8990806f 0x2a62182c8750972 0x17bc30383790b12 0x130218ac5c90ba6) (w 0x147c1ca880715ba 0x181c2e98b311322 0xc542a586290cd6 0x1184241847713b2)) (q (w 0x136c3f98875060a 0xc164e2887d10fe 0xfa448388f30df1 0x181c2e985c90782) (w 0xc1443b85570b16 0x21cc2db85971102 0x21c44e2883d10d6 0x260417e887f029e)))) (q (q (q (w 0x152453d86c90e8a 0x10ec00087d112d6 0xc1643e803710f6 0x2c8225dc63f1671) (w 0xdec1ca89071322 0x1640a345978972 0x1f7408f831d0a3e 0x5a44338869100e)) (q (w 0x23cc40e816b02c6 0x105218ec15f019e 0x241c4c883c116e2 0x21d41bd83a1072a) (w 0x105418e84c0882b 0x1fcc0a78871138a 0x25ac2a4874509b6 0x12ec440843b0fa2))) (q (q (w 0x264c43e830510f2 0x401b887b1546 0xc1443c85dd10fe 0x21fc0a789c510fa) (w 0x1e344c082fd1452 0x45451243059546 0x241c0b183c1100e 0x2d2c479837b103a)) (q (w 0xc1424084bd0972 0x1f443a2896b0a92 0x401b887b0876 0x1fcc0a78871138a) (w 0x17fa000c87f09b6 0x1744097822306de 0x160201bc553156a 0x1a6a0a7c587076e))))) (q (q (q (q (w 0x101c08e43038606 0x1302182c553156a 0x2b3c25c431d8742 0x12ee36e8154882b) (w 0x1a5a20ac5e90829 0x1c5c1ac45dd8c62 0x34406489aa8dbb 0x17762ee811c8df3)) (q (w 0x1e9627c80a10919 0x1eae1f6800d0915 0x139c08080c10f71 0x21da060c4e9096a) (w 0x177c30349d9922e 0xed45ad4437886e 0x2cc5934a0586e2 0x2aee2fa8b30943b))) (q (q (w 0x201a567c32514c1 0x1524289815d021a 0x1f44591896b0166 0x14641bc4ad18702) (w 0x169451c4add8a3a 0x2c86403851915ba 0x21d44b3886902e2 0x17442098af6964b)) (q (w 0x18f433b4af78b92 0x2da606c831c9673 0x19f25b5c9210a91 0x8945308b6f83d2) (w 0x167c34d86190cba 0x2b125bbc5e913fa 0x16a45788a6d0472 0xf74110837914c2)))) (q (q (q (w 0x172c32d865d061e 0x17a44fe869b0b92 0x1cd44ca4b7990ea 0xe041fb8b7b8086) (w 0x125c21d870f0992 0x2b04552820887ef 0x17242e583e90442 0x1862387c5e90d36)) (q (w 0x78c4df840513b6 0x2c540e684f90352 0x15fc2c0834b0052 0x2c0c2cd4aa58b3e) (w 0xecc285850f1583 0x181c305854903be 0x29ec3e886c912d6 0x16ea58ac5d51607))) (q (q (w 0x8ac0404b7d8d06 0xf045be862896ff 0x43427b84f908c2 0x7325bec513100e) (w 0xf044fd4b818052 0x27ee27b84f908c2 0x2e062c08b810afd 0x19da5c1c3b31249)) (q (w 0x21ea5c2c5ab05ea 0x21d4219843b14ee 0x2e265718b80970f 0x2e2e43482f30fe5) (w 0x15240b8816d0cfa 0x10ec00087d112d6 0x2e3e1658678971b 0x1a3416581830c3d)))))))) (q (q (q (q (q (q (q (w 0x1f742d486750cfa 0x10cc21d843d10f6 0x25ac00084ff0a92 0x60e350871f0fa2) (w 0x167c0e284a11471 0x19f415e8b809723 0x117215ec58115c6 0x186430b81e90f22)) (q (w 0x197c27985c31727 0x19f45c8837106ea 0x167c15e81c51472 0x115c30b4b9590ea) (w 0x106c5ca4b978bd6 0x9ac4324b958002 0x11b44d5862f0396 0x1bbc35a81b5010e))) (q (q (w 0x161c437837d132a 0x6c0378493161e 0xfa4483837906f6 0x174c2e483c107ba) (w 0x16242d28607086e 0x21ac4398875057a 0x10ec2b585b7107a 0x2ec3e688668397)) (q (w 0x1bc24989950d6a 0x241c1bc837d0036 0x12e41e083dd10de 0x21cc43a84f309ee) (w 0x21a21bec83d10d6 0x5ac5c547cd85e6 0x1a0c33c854902ca 0xdf423086290c7a)))) (q (q (q (w 0x16942bc8607086e 0x260417e80010b12 0x1b8c53d86c912de 0x152c21d87d112d6) (w 0xf04257890686fb 0x1284437862909e6 0x28e433a8b0f0c7a 0x21d40e5854b06fa)) (q (w 0xbf4440887d0002 0x29ec364896f1302 0x12d20e5cb9510f6 0x2d8a1bec46d0176) (w 0x1e5c4ca850b0c86 0x1c41be86c10d6a 0x108c21c843500de 0xfa4585886f0702))) (q (q (w 0x21cc27984f70782 0x2d8e2db883d10d6 0xa5c00481cf0591 0x12843328a0f0b56) (w 0x219417386790cfa 0x133405980c30fe6 0x21dc4378381096a 0x17ac2e441cf88c2)) (q (w 0x2e2e2d483788593 0x2d8c0e78b0f1472 0x21dc440887d10ea 0x73e2ab8b6d0c02) (w 0x2c8c0a883f70a91 0x29ec4b785b70702 0x54621d87d112d6 0x2654316826b0d69))))) (q (q (q (q (w 0x36c26a868310ca 0x120c47989ab0a92 0x12e426087f308c2 0xe141bf806f16ea) (w 0xf041f4890706f6 0x181c21b85d30b92 0x21d45878a390b12 0x21f441e886b10e6)) (q (w 0x544437843b1102 0x21dc2ab81cf10f6 0x25bc364896b0396 0x1f444c782fd1326) (w 0x21cc4c08aa314f6 0x21c4564800110d6 0x73e02882088397 0x2a62341c5a50afd))) (q (q (w 0x120c25c4a998b4a 0xfa41bc89ab072a 0x295a591c87507ba 0xe041be84c500de) (w 0x28e252bc4350872 0x167c0e28b63894a 0x2e660008875172b 0x21ba0e7c309039d)) (q (w 0x20f4435887314ae 0x28e2184c87710fa 0x1c2a5cdc3710b52 0x21d41848b9b146e) (w 0x42ab8b6d0836 0xc265cc8981131e 0xbcc1b0813f01ed 0x1fcc4348add0066)))) (q (q (q (w 0x5ac57688070fba 0x57c0b1816902ca 0x13fc43a83090a92 0x4fe3e8896b0002) (w 0xc2643a81631641 0x3dc05586650cf1 0x146456e803305e6 0x201c3ee87f310d2)) (q (w 0x58c0b4816502d6 0x1f444b5854902be 0x21d409f887b0876 0x2b240e584ff0002) (w 0x7a4530413f90e2 0x146658086748397 0xde425785a5057a 0x28de1e083dd0846))) (q (q (w 0x28dc3d2c7a509e5 0x28de43e887510de 0xe842d280250b09 0xf745918379063a) (w 0xa645304b0190ea 0x19e452a89c91643 0x152c314863d0d32 0x165c2308b01062a)) (q (w 0x2c6443e8875146e 0xc565bb887b0876 0x165e2f889c90d35 0x19f432e82f514c1) (w 0x1fcc02085890cea 0x152424b84cd0992 0x28de340886b10e6 0xbf44b786c90629)))))) (q (q (q (q (q (w 0xc56000898114f6 0x2de2580c5ef06f1 0x2bfc33a470f8e1e 0x135402085890ada) (w 0x1fcc23088f30a92 0xdfc5ba84b90982 0xf041f4842306f6 0x10ec2db886b10e6)) (q (w 0x165c0e785d08083 0x21bc02081cf89f2 0x1a04435887302a2 0x1b244b7898105fa) (w 0x21ec3e8896b14f6 0x21c4350871f0e1e 0xbcc33e40418002 0x21dc2ab804082a3))) (q (q (w 0x21c4564887d062a 0x9444344041827e 0x8e40f4835914c2 0x60a18ac2cb15e2) (w 0x264428f880702c6 0x21d409f80410307 0x2caa020cac910e2 0x19f42c08b8108ee)) (q (w 0x2e6c5718a390e76 0x16240a8413f8b3e 0x5ac30387f310d2 0x246c581879b02ca) (w 0x15ac334886b10e6 0x1c3e5b984b88adb 0xecc4b7c1df1581 0x15b2560c6070c16)))) (q (q (q (w 0x106c09f887b0876 0x2c0e000888110ea 0x120c591c11109ed 0x2cae5b883df1356) (w 0x4fc43d85d51605 0x4440841b10ea 0x2dce59588069607 0x2c0e43c854f1605)) (q (w 0x19d41ba84a114cd 0x1ad25bac8751472 0x2de6366808f00de 0x23cc0b1800716e5) (w 0xfcc321899516f2 0xde405986290c5e 0x12e458784c108c2 0xe041c2837f10de))) (q (q (w 0x2dd42c4857106f6 0x21ac43988751736 0x2204000841b107a 0x260417e8a290a9a) (w 0x21e443e8b0310ee 0x1bf637e81f696e7 0x1cb428586430d09 0x16f430582110dfa)) (q (w 0x17541e683c50b1a 0x21cc43d89bd0876 0x1efc3cd854d10d6 0x21e4551878d1236) (w 0x2c0c43b8b730dfb 0x2b24438887d1102 0x167c15e4b038082 0x1d1452b842296e7))))) (q (q (q (q (w 0x24e252bc3810eaa 0xf0427d80f9016e 0x18f4314846114ae 0x15c42c4867d0cea) (w 0x20f443588730702 0x28f42b840b78dc6 0x1304230837b0c52 0x3e436680b3097a)) (q (w 0x405b886f13f6 0x260417e8a290fa2 0x2de2a68aa30f1a 0x21a419882f306c1) (w 0x5ac57688070fe6 0x2dc0af816302ca 0x24e60008b7310ee 0x1974530832510cd))) (q (q (w 0x181c2e986950d36 0xd5251ec5890b4e 0x28f415e4a2f945e 0x21ec21d891b0f36) (w 0x21e42a78b031272 0x21f44388ac90082 0x174c3e14a3d8002 0xcc4179869b0cfa)) (q (w 0x5ac40387f310d2 0x21dc05b816302ca 0x24e443d843b147a 0x2b2443e891b0f36) (w 0x402088790a9e 0x2c2a05bc8711606 0x1f0e27984f707be 0x24e632e82e10ced)))) (q (q (q (w 0x4fc43d85d50ad9 0x420d8875170e 0x4fe44088790a9e 0x13143a3878714f1) (w 0xe0452b83c50992 0x153441e886b10e6 0x13040598b78878b 0x15c44ca837b070a)) (q (w 0x190c2c483f30872 0x18bc51c83790a92 0x118424f81630c52 0x2e6c56e870b100e) (w 0x28a417e83c510de 0x1f444c086010ece 0x21dc2a686fd1236 0x21ac4398875027e))) (q (q (w 0x4334841b107a 0x220427f887910fa 0x21d402080b70306 0x2a22020cac910e2) (w 0xc8434c40b787ba 0x181c43d413f8cba 0x28e20c1c5890b52 0x7da1e2c3710776)) (q (w 0x1bf635e86f78dee 0x28f64c082fd0c51 0x13a41c181010f71 0x2b243aa835d0182) (w 0x20f443987d114be 0x141426284c908d2 0x30643e80411102 0x197c1ba8a9f1725))))))) (q (w 0x71451c867d0c7a 0x295e44088750b3e 0x21662a4816b10b1 0x295c54fc87b0876) (w 0x1d9c564841b16ba 0x304437891b0f7e 0x10426f88810a0a 0xa578002)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116988373690204239),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(26,954875282531164297),(27,76171292834334579537559726),(32,8929007828385638596687),(33,6775141880085588885621298107613254),(38,1094503916161794222),(88,121508719665298),(91,1139539913509396685),(96,76171255643550023645061199),(142,8707921672962785788108),(145,981886983952629915),(146,117661569892447),(151,1094505017351143598),(159,1139547609687875765),(167,127008761258150),(168,136904768495769),(191,9297942728006134079549),(193,911199133143398950531735846992),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194620672491619),(222,8707921672962785788105),(223,1324114368224616454),(226,136905574195431),(229,833264898989736108),(230,819750800968704134),(231,76473229078274415552708782),(232,1035927981128999046),(233,1035927981531652230),(236,623995230714338377843613221003),(246,900821639964467334),(251,163830185680906),(257,1062978718233223343),(260,837765199746654346),(261,1053937981860438154),(262,1053944578930204810),(304,1080969475564880016),(305,4624931672357262328885694738677910),(310,1378131176279400466),(311,1378164161628233746),(319,837769598330101906),(320,1089971177462849682),(325,16617053857906804222971012032785301525),(330,1094495670428688558),(335,8670893046035924484235),(337,57494040027610030316928122996459798619),(347,4722789871818260496410),(350,1121523866068074670),(353,1139544861982810325),(354,13892198475),(356,1085496717980836042),(359,8966203116541158547657),(364,9150449786876590481433),(381,1116998273120780440),(382,3449203),(384,11437373169657520209951),(385,1139540462862295195),(386,73450951463264434129682638),(388,5111783787408320544074651819843615),(389,316950433269073898775002185808),(394,6490967831601509870601273124847648),(398,127008022642823),(430,3514715),(431,8707854090374562619507),(436,194621209395299),(438,14794739153262386675778),(446,103367400751573946060759059),(452,12027664488512367419398),(453,2068998919981883390543564107759622),(454,708166688654197874973787553818),(482,9298280542513038762185),(488,2028463814962558657141726528421898),(489,12175328513094859710474),(490,33615965075103633936962293803352315611877976113218),(507,454636019702004712985556992214442617462850),(513,70126220951341723301773511),(517,7674768884197953249416),(522,9335137998014275797193),(533,114363102478407),(539,111225898334040836526432333),(568,12470404365078758055954),(569,12470512451469814947858),(570,12470512453668838203410),(597,1085495067505336465),(605,316941063208379509286795165718),(609,968389382498336903),(625,1139544311555875029),(650,2515266406971510306941989988876316),(652,13651712138410866925650),(660,138553297944732),(661,562999986569347103),(667,503637179181652529255754080857739783372866),(669,826976288808761382545797021775),(672,113261375897695),(679,16242262243),(680,136355885326525),(682,15705358563),(683,16242229475),(684,10551929453568162258970),(694,41376907036265773989733914929976180767),(695,93695625300314431248850994),(702,133056142303399),(710,13577380161132188983369),(714,1139544311555596466),(715,1139539913106604205),(716,2271889873848535090615370251567138),(717,13282196222757367775272),(718,13282196226605859799080),(728,1080992019110232232),(729,1117020816129196200),(730,1117024664621220008),(742,8670987641972487217325),(750,5132051339918259620950751416254652),(752,623996742166823858302160109778),(753,14610325769466728251436),(754,2515288693821595292415957181939756),(755,7383693401798483610300883088785451),(765,1080994218401956012),(766,76171219020335037466517712),(767,1135039063399170220),(793,95663618760731),(804,13724918087124272185396),(805,13724936101522781667380),(806,13724936103172250435636),(816,1135043461982863540),(817,1117027414004367540),(818,1135041812513849524),(819,1135043461982617780),(833,1121523315976511686),(848,28992077918),(858,14351864145614343323654),(859,1035945575932575878),(860,14499438098204019736582),(861,14647012050793696149510),(862,14315123789751604543522),(863,282280554021248159845097685010),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,3481969),(869,15827882927678319886368),(870,4722789838828884672534),(871,2596457946921700691196017059119164),(874,3350799),(876,3318043),(877,3514653),(878,15200693613226860347424),(880,2810143),(881,3514655),(882,76473524199155247959220377),(883,14499591230488700059682),(884,14647165183078376472610),(885,14794739135668052885538),(886,14499591248083033849922),(887,3187043),(888,139104933011640),(891,213857964744714),(892,968369587665166474),(894,30225064149931420949954570),(896,3186995),(899,3350835),(900,1121528814205984976),(901,1035946125889749192),(902,86322065752154),(903,8080642287067997487238),(904,3547447),(906,711649014735487006),(909,3088705),(911,3547457),(912,127008023134415),(913,2028448957264014187361744988487686),(914,3187015),(915,14647165200672710262850),(916,3219787),(917,9334903777290224918555),(918,15052993570294320398402),(919,3285329),(922,3187019),(923,3318099),(925,8560329705974331457736),(926,3383631),(929,1135043461982617785),(930,3514703),(931,14942313105852063088706),(932,61484056440068158338068072326889226330),(934,1035908187906162790),(935,12507189738243388162054),(936,3383639),(937,1612413468148555846),(938,3514711),(941,837771247731761298),(942,3416411),(943,623993417178057513059625566343),(945,134156727894099),(946,1089951383434608754),(951,118211795427475),(952,1080944184179867760),(954,702641815480746012),(956,1139547611231781084),(957,1085494517682479240),(958,132505044361418),(959,17780534069267299817583672046115242063),(965,3383659),(966,3416427),(967,3481963),(968,8892141388779387945105),(970,1085494518957662409),(972,1116972981198831736),(974,1040455772629418119),(975,24764219486),(976,1558314196654440474),(977,3023201),(978,8929215044004330766538),(979,3416435),(980,3039601),(981,65894353330339971014951115),(985,1053922586415644778),(987,3449209),(988,2028466290842674116885172300431366),(989,2842959),(990,5111781311226231937892173995409608),(992,74962256293719262832951494),(993,8117553798962191376558),(995,837771247530205330),(996,2028466291749516060052333485178886),(997,594281947437473454887313047612),(998,1121498023719018560),(999,124523824041323385426673696),(1000,28723642462),(1001,8412526043962317013138),(1005,114363102503051),(1026,121509995208909),(1037,73753441132045579415355603),(1055,1085489020191482032),(1057,819735405792378934),(1059,102264380407942),(1060,12885680192),(1061,927821796849270862),(1062,981864992377716826),(1063,125903880405126),(1065,2028448958775319035842518483009570),(1067,20106703344301110340738612848971055138),(1068,106391892169537453822705695),(1069,13318999609771288756258),(1071,38690238422652149052342320),(1073,1135006073687965820),(1093,136353804632118),(1127,7822338331537795268742),(1145,968369587530842145),(1151,133605361377478),(1152,13429788191944845393964),(1153,864786795631353905),(1154,1504246261309063238),(1155,1504264403250921542),(1156,134156726853715),(1157,13893189833),(1158,3383655),(1159,2629919),(1160,4722789856972772868128),(1161,113813212446865),(1162,96718234961208694821617681),(1163,1094503917638443206),(1164,128106997817542),(1165,27717009502),(1166,316949224343213723158590046230),(1167,11326598117525976858630),(1168,23690477662),(1169,1139547611231699122),(1170,2028448957264014187371642338213922),(1171,3481959),(1172,1914086473058533414),(1173,1058466873409683663),(1174,8892389114798990287048),(1175,968389932254576791),(1176,129206576603275),(1177,118211393175687),(1178,986402681496641734),(1179,113813212455110),(1180,1139547610493149365),(1181,1026937277300465809),(1182,3547423),(1183,13893156945),(1184,13960339527),(1185,8412670174545569169553),(1186,118210788794503),(1187,14631026783),(1188,16644522071),(1189,16644751546),(1190,111225898316026436406157360),(1191,120410483581133),(1192,1094477525801844870),(1193,11437526296992653131814),(1194,133605831188693),(1195,118211527385238),(1196,72846267160992591470190726),(1197,133605831123122),(1198,139104596893867),(1199,1139543212648366288),(1200,1139543212648317130),(1201,1121530463809020113),(1202,136905574195401),(1203,1581086),(1204,7674750867052342616200),(1205,3514721),(1206,2892097),(1207,2434149150677748508063339809095729),(1208,105563720523806),(1209,3383643),(1210,2892123),(1211,12886425729),(1212,119859653386330),(1213,1134987379708313724),(1214,864771402066083904),(1215,1040449725382910154),(1216,28186771550),(1217,968389382633021643),(1218,1139531116141191322),(1219,13023977812529401692192),(1220,9298244509318241714380),(1221,64986183027920525952475270),(1222,16980418780),(1223,3449175),(1224,1139536064883155144),(1225,3416445),(1226,14315123807345938333762),(1227,16980418748),(1228,1094504467595583658),(1229,76171477315282266889027794),(1230,127008023118031),(1231,118211460325577),(1232,139104933011688),(1233,1139543210836205744),(1234,16644571265),(1235,990912328639307915),(1236,11677212697),(1237,95667310641286),(1238,14362591327),(1239,126454441230431),(1240,8633787858466026315806),(1241,8929278060856559296542),(1242,8929278060856559296607),(1243,15369224287),(1244,711649014735487071),(1245,596757225119620152176533700742),(1246,594281947437473454887581499466),(1247,132505111175335),(1248,95667712696353),(1249,16711983288),(1250,16644751534),(1251,76473561182727483963441356),(1252,129206173802669),(1253,1135039063399211180),(1254,131955691233424),(1255,118211460325511),(1256,1116998273120780461),(1257,7084382987553988771984),(1258,309517654766519300482801418300),(1259,3039543),(1260,8966176093291911954534),(1261,1135037413930401964),(1262,1135044011537268948),(1263,2028404384168011861222355525255174),(1264,9298275992726473170974),(1265,9150639008432972570679),(1266,114363102060679),(1267,1116976274834137143),(1268,7932883670400454828183),(1269,120410416455878),(1270,8892357580805304344780),(1271,1058466323385409671),(1272,129206509420683),(1273,129207314800838),(1274,1139543212648317098),(1275,13825720415),(1276,129206240657503),(1277,7505387898412236316570225952514146),(1278,1139544862318485724),(1279,86871619919896),(1280,100066162106422),(1281,9335079442422691348680),(1282,1089990971021205705),(1283,11678236767),(1284,76472970801338835457925319),(1285,128653464518751),(1286,139104060407989),(1287,1103514963975757970),(1288,7121204408759574691976),(1289,132505044328646),(1290,1012672734756945604285477224482),(1291,139102986403949),(1292,1085497268072218825),(1293,1139545411738575036),(1294,14429085719),(1295,1058466323049865370),(1296,114852675792884724251983932),(1297,118211393167510),(1298,1094495120404332698),(1299,111225898334040836727767088),(1300,3449191),(1301,127008023109834),(1302,968388282987135177),(1303,792358098408588066312776253472),(1304,8855301946026721869968),(1305,114363102093451),(1306,74962293209726508034818248),(1307,33618462934172839583281353069070223122834515427360),(1308,9298280542513307353300),(1309,16712007797),(1310,4722888963654916227154),(1311,9187577558973267345608),(1312,1121529914053157077),(1313,819750799894126649),(1314,13825851487),(1315,16913006721),(1316,133605361377430),(1317,1139539913039519898),(1318,1094501717474189519),(1319,1094498968963555482),(1320,1058466322915647686),(1321,136905573867689),(1322,16712106153),(1323,76171255900280493454377039),(1324,120410617782426),(1325,4722789856972504432672),(1326,38689574254288856049926223),(1327,68725584314442),(1328,98967724851368),(1329,127007620407462),(1330,1099011915513651410),(1331,8634067138824709456076),(1332,11677212689),(1333,11806479192865420607517),(1334,1085497268139204777),(1335,13356005721448725102666),(1336,109412682498185),(1337,109413823348873),(1338,1121528813870252208),(1339,623997044324487282064988283088),(1340,7302553858654636807934968194465862),(1341,28455207006),(1342,4722875449008146071632),(1343,856686849419560108616812060701),(1344,564565645462391544464620978314),(1345,1080959576470036587),(1346,13960339531),(1347,287236849347507371761057022026),(1348,1139539913509281994),(1349,1139539913509298381),(1350,1094492921112412250),(1351,13208413754460270772294),(1352,11678122017),(1353,95668115087377),(1354,19109680905699008494701080303833989126),(1355,13577380161132188991567),(1356,1121523315976626377),(1357,968389380283719801),(1358,12323321309246243070026),(1359,871582329626128041365914378271),(1360,75264487744119319492657352),(1361,27918336094),(1362,41875732783973988881819930103075160223),(1363,9335115453625107456091),(1364,25569525854),(1365,4722929496601989464156),(1366,13208990287230585815110),(1367,15385161086953331720284),(1368,15200693646216236204092),(1369,11678187607),(1370,1094504467595583690),(1371,594280738511653838059383537734),(1372,1121502422503899308),(1373,76473708765689470978261197),(1374,4722789856972772933664),(1375,129758144053323),(1376,500916914189722936403893545660496709517378),(1377,12987449150588697935904),(1378,96721149902591346377883680),(1379,1425567),(1380,1425438),(1381,8966176068551625236614),(1382,12323366345242449625158),(1383,9334903784443024359592),(1384,20098089681762269390643610912371519810102364856352),(1385,8486466158589753491595),(1386,4722789852024635015190),(1387,14430126215),(1388,1499310),(1389,114362766704718),(1390,1026942225773822109),(1391,114362498269262),(1392,136905573720243),(1393,136904701657257),(1394,129206576603341),(1395,4807512968336621043403290703544412),(1396,1121523315976364201),(1397,579425459663930110651060027592),(1399,586822268859706416549325406288),(1400,132506990485680),(1401,103370795438876117806235670),(1402,1630361895557636173),(1403,9298240006267967611082),(1404,76171182140359338062610634),(1405,76171182131347190535807180),(1406,5111766455643455185869535104852172),(1407,1666466560019808338),(1408,9335119983616638746824),(1410,76473450479738995181469900),(1411,13466573579955298959426),(1412,2271899778577775247328590166507581),(1413,968389380283785354),(1414,8966176086145422131374),(1415,990912328974901422),(1416,986404330831208603),(1417,20771479616325677961960456857401491490),(1418,174245343485123591833370128700191885770784),(1419,111225898334040836727963728),(1420,9335174026811630330030),(1421,9335151511563212128460),(1422,76473745650166570851934412),(1423,1139547610761887957),(1424,851282046076944552),(1425,990912328638898323),(1426,5111783787408320544074651819843614),(1427,14429634643),(1428,16711614581),(1429,66499000721095520897179782),(1430,606629309488258987400050212944),(1431,1139545411738632373),(1432,9335169527061367455956),(1433,14430027859),(1434,7018540731793652792545306674323530),(1435,1062978719844114637),(1436,136904768422005),(1437,901329760961728956335557017674),(1438,2312442308819152052944432278290450),(1439,1139540459774517339),(1440,76473450488742895968469198),(1441,127008023060630),(1442,12322848430735546228806),(1443,258938448185570069858959492798921268551363215997026338),(1444,8966176092743297286318),(1445,118211594150041),(1446,1139536064882999453),(1447,9335115460771932545055),(1448,2821365529895556492805618554871157337520562256),(1449,626468995172747331890205802653),(1450,67963555842068352477073370509482319890),(1451,856725842479827993193997885522),(1452,132503030841377),(1453,1089990971021230278),(1454,1089998118048161993),(1455,1058466873409249419),(1456,8966176086145489240238),(1457,76171514217785310547050717),(1458,9334903777295661858973),(1459,8080457616942011859078),(1460,127008022716551),(1461,576512435524599840),(1462,1085496717980950733),(1463,136904768364713),(1464,66499000721093871629738118),(1465,1121528813870399662),(1467,76473745654670720973373614),(1468,529500632483654925021599204688152859164678),(1469,3724368744495445259213762556098501381221564482),(1470,503678055072470576503757586962286996373597),(1471,7674696811761380884625),(1472,8560329705972183711912),(1473,2129900621781528884842023392444450),(1474,1121530463808463001),(1475,623997044066219348732989284431),(1476,9187523510829667762350),(1477,9187564044325960188108),(1478,574456771224445125233052606493),(1479,16712106041),(1480,76171514204273961842016467),(1481,4888645092303893786712187977760942),(1482,76171514204273961842016477),(1483,1085496718383489169),(1485,9298280542513911333065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ac00a84390f71 0x190c23d816b1356 0xcec342837910d2 0x219c2e985eb040e) (w 0xf0408085c90ba2 0x1c2c2308a5f09d2 0x20f443988751736 0x444085050836)) (q (w 0x1f441ae891b0f7e 0x2a7c2ab887d0082 0x2b2448d876714ae 0x220428280c110de) (w 0x2d5425a40c18082 0x1ee443d83830876 0x18bc31e808f038a 0x20f42b581b50c52))) (q (q (w 0x1d1c3bb872d08d2 0xe0e43588730786 0x2982321c2a10cc9 0x87c55f4a5795c6) (w 0x152c5308a87153f 0xaf431e865d03d2 0x71430c84ff0cfa 0x11a42f48b770b3e)) (q (w 0x2bb619a869a957f 0xf045434b038be2 0x47410f854b0b9e 0x19740f4840d14c2) (w 0x13fc33e895f0c7a 0x2ddc2cf81c50c32 0x2dd623484df0bd2 0x201c5818545146d)))) (q (q (q (w 0x10ec2db84ff0a0e 0x2dd620d8b7510f6 0x139c26484c50705 0xd7417e8b7509d2) (w 0x1d9c3cd87450eaa 0x11a448d87d11302 0x16dc43e80410002 0x25b418a43838182)) (q (w 0x1f7443481770a92 0x2e4c530845904a2 0x19740f48433081a 0x186430b84ff0cfa) (w 0x17a45bb859f038a 0x2d924b6c0010836 0x28ba5b2c69914aa 0x246c1bc87170bde))) (q (q (w 0x1fcc2c28175072a 0x2ae417a81e510d2 0x29842d3867d0596 0x201c5818b650cba) (w 0x21d427f85071632 0x2dd632d8674945f 0x17bc30383790b12 0x26a43f98b510ba6)) (q (w 0x1e6c26f887516ba 0x246c3b3854902be 0x1041c1886f145e 0x25b443d843b0002) (w 0xb9453043838182 0x181c2c4867d1272 0x1862172c5d30be2 0x25b62f485ab16de))))) (q (q (q (q (w 0x684142856f0c55 0x21a40ba823d06aa 0xb2c17a82f10fe6 0x21943a385890cfa) (w 0xb942c6860b0c0e 0x20f443588730ba6 0x2cfc4b6887b03aa 0x29844b6887b0876)) (q (w 0x2c0c5b2863d0cba 0x140c2808507100e 0x1c5c060800109fe 0xbf4363891b0f36) (w 0x21dc43e80411302 0x16244af42e58706 0x10cc21d857510f6 0x1cb43dc8b55003a))) (q (q (w 0x132426280890786 0xe0427484e7096a 0x20f4435887308d2 0x1f441ae87550e8a) (w 0x21f402089811452 0x15be32e8a608113 0x101c30d89fd043e 0x172408e85cb080a)) (q (w 0x27023dcc5e912da 0x2984517c86905ea 0x19f432e8b659572 0x17c430385890cea) (w 0x13645834b6f8ba6 0x1fcc1f9890109aa 0x181c5a883790436 0x21d42c485af0c1a)))) (q (q (q (w 0x1e6c340886b10e6 0x10ec2a4815f0002 0x2406020891b0ece 0x28ba4e0c9c110d1) (w 0x2984480867d1572 0x246c3b3843b0a92 0x2406000865d0cb6 0x6f62ab81bd0b61)) (q (w 0x2e344038b531605 0x16dc48081a9037a 0x10ec3b3854916de 0x137c2ab87b910f6) (w 0xb94044886f0836 0x21dc020891b0f36 0x22600080c10706 0x22433a8a550379))) (q (q (w 0x21ec21d854916de 0x1d9c3cd82e50f72 0x3041c185571236 0x10426f80010836) (w 0x3062ab85c88113 0x6f62d881ab0cc9 0x10ec2ea86230615 0x29741e4887b137a)) (q (w 0x21e443e80410a0a 0x1142ed872285cb 0x17042dd838506fe 0x167c43b854d0ae2) (w 0x28a43c687a105ca 0x2a8c233846f06ba 0x21cc52e87d11302 0x21f4000883d10d6)))))) (q (q (q (q (q (w 0x10428288790792 0x2e4c43d42e58b12 0x197c34285d30baa 0x19f41b883750c7a) (w 0x246c3df8a390cea 0x21e4000841b10ea 0x220417280410a0a 0x10cc36542e58112)) (q (w 0xccc19a8a608617 0x141c403869b06ff 0xeac5a3438389fe 0x174c1c18a5d08d2) (w 0x21ec21d89070c0e 0x21ac2b5859f0b4e 0xb941e48001107a 0x1d1448d879b0b12))) (q (q (w 0x22443c87d106ba 0x2cfa1c2c87d0082 0x2972311c5bb0ba6 0xe0443786231666) (w 0x21dc2a6857106f6 0x2a8c514878d070a 0x21e41e4887d1302 0x162417280410112)) (q (w 0x1b2e5a7881c870b 0x25ba3dcc5f714ad 0x241c3058607075a 0x174c3dc887b0876) (w 0x15ac334886b10e6 0x15fc2198a9c8f73 0x7942c149018c2e 0x21ec483837b0706)))) (q (q (q (w 0x19f432e87b91202 0xe0e28085030cea 0xe0c43b854d0c45 0x2a8c3cd87450f1a) (w 0x153c43e891b0fa2 0x10404488790792 0xe0e1c2800105ca 0x1ee459a890110f5)) (q (w 0x21bc5ae837907e6 0x1d141ae846908ce 0x246c3e88a5d0f36 0x153c43e84df10ea) (w 0x10404488790792 0x19d432e865b0706 0x160e1728001070a 0x1b6439586330209))) (q (q (w 0x219c0fb86fb061a 0x19d431e862b04ce 0x3e40fa8215008a 0x11bc27585bb0b82) (w 0x29741ae82fd0f1a 0x15343e889811546 0xe141c1858310ee 0xf2443e800105ca)) (q (w 0x106020808910f2 0x1f2022c4671529 0xdfc34c408982be 0xb9627f8507100e) (w 0x13fc2838b03100d 0xe161bf869c8707 0x12fe02683b7097d 0x160e02683b70971))))) (q (q (q (q (w 0x10f430d82530fb9 0x12042c146d98866 0x169458680368b07 0x1ee64c887788e57) (w 0x1a62480c2530c3d 0x17e45304907845a 0x28be2e9869692df 0x201c197817110d1)) (q (w 0x295e14c837f14c2 0xdae324836b0b35 0x13ca54ac0b502a9 0x2cb254ec4130812) (w 0x15e443d86350baa 0xedc3858b870b3e 0x220443c841b0b12 0xde2581c4b909fe))) (q (q (w 0xe5453b8b07881a 0x2cb61738ab2961b 0xa8a59ac43b162d 0x2cd430388790ba6) (w 0x21ec3cd835d0876 0x16242cf891b0fa2 0x141402080010836 0x10e41d58422967f)) (q (w 0x1e8424a8091167a 0x21e41e48a5d0bb6 0x18f434285d30546 0x1efc3a2835d0cea) (w 0x21ac439891b0fa2 0x402086210836 0x29725a3cb3f0a0a 0x2d3e43c85550ec6)))) (q (q (q (w 0xaee15d8ad510c9 0x18e425f82670166 0x270225fc0410596 0x27065308ab905da) (w 0x2d462e781fd10cd 0x139c1e08b539382 0x21e42e984bf08c2 0x10ec59a81830a92)) (q (w 0x21bc282887b0b62 0xd7448d879b0ece 0x16244408b470fa2 0x12fe0008a550cf2) (w 0x15c420e8b530a91 0x139c1e085c90a96 0x2d3c026812f08c2 0x19e452a84bf0b52))) (q (q (w 0x1d9c28280010082 0x28a43e8835d1236 0x22045a388771302 0xd84434441d8b12) (w 0x152411c835302be 0x12fe187843b0c1a 0x16c6230863116ad 0x11843854b53809a)) (q (w 0x16a45a9887914ba 0x1a242e984bf10f6 0x107431e86730d0a 0x141400080410836) (w 0x1efc3cd876710de 0x2d1c3e8835d1236 0x16c220ec8810b12 0x21e42e987d106ba))))))) (q (q (q (q (q (q (w 0x1efc31e86850baa 0x16c602085051236 0x2cf4049808d15a9 0x2d445b24b47892a) (w 0xea45a384e70782 0x2b6443285b1009a 0x17542ef854910f2 0x188443588730876)) (q (w 0xb2c32987d106ba 0x18f434285d30cfa 0x1d9c020841d0cea 0x246c3df85050002) (w 0x2d6457845b19102 0x194c2828b53062a 0x2cf218ac0410002 0x2d1e21184950756))) (q (q (w 0x187c3ee81e90f21 0x2d1c30fc433087a 0x29742ed87a10122 0x21ec18a88790792) (w 0x194c34285d30b62 0x107433a867d0c7a 0x1c5c3df874506ba 0x21ac439891b0fa2)) (q (w 0x141400080410c42 0xf0c3a3441d9102 0x118427384c9098a 0x16dc1b486350eee) (w 0x1c8a2d8c54b0c42 0x10e421a803f0032 0x14ec3d0846308d6 0x1d1428283c914ba)))) (q (q (q (w 0x2d4a231c7d106ba 0x12fc43d47918b52 0x1a1434485d30f22 0x21e42d8863d0ce6) (w 0xe042b8857508c6 0x1e6c3df835d1452 0x1f444c088770ece 0x21cc2c48b3f1236)) (q (w 0x4020883d10d6 0x19d400044638a0a 0xc4c2c78b12897f 0xbcc1b488690ae2) (w 0x13343a387f30eee 0x21ec2ef84c50992 0x21ac439867d062a 0x1c5c0008621107a))) (q (q (w 0x16dc34489811452 0x10415188770702 0x12fc31e86850ba6 0x141448d87bf08c6) (w 0xa8e20d87d106ba 0x174c30b84af1599 0x21ec28287bf0d0a 0x21e41e48a5d0baa)) (q (w 0x12fc31e86850546 0x246c3e887bf0e8a 0x220420e84630a0a 0xa542c18b028547) (w 0x2de44ca43158902 0x10d440e84d50376 0x3543f982b10566 0xea443b88650a92))))) (q (q (q (q (w 0x2b6447989ab0df2 0x21cc0ec804d1692 0x2604363883d10d6 0x12f40598ad7052a) (w 0xc5433e82cb0902 0x246c3b382a310e2 0xaea20ec0010082 0x2c342aa863b04ce)) (q (w 0x107443c85d510f6 0x18f432882cb0d0a 0x2cc18a86750cfa 0xa5424084b9097a) (w 0x21c4440800110ea 0x246c3df80410546 0xe043a98b6c8577 0x167c2d4887716c2))) (q (q (w 0x1cac43b43158b12 0x1c9c39c80430702 0x10ec21b84c50992 0x21cc2db831510f6) (w 0x21c4440800110d6 0x246c3cd80410546 0x260451487d10e8a 0x10762c482bb10de)) (q (w 0x2d54189854706a9 0x21940dc80bd0d8a 0x1fcc17982e710d2 0x13341f9820f0e5a) (w 0xde453084c9098a 0x118423e8291096a 0x19e431a86370596 0x20f4435887310ea)))) (q (q (q (w 0xa8c43888810002 0x108a21bc3810082 0x29842e985b90db2 0x10dc31e86530d0a) (w 0x15541c085710aea 0x167c2d585a910ee 0x107443c8b3510f6 0x220402080010b12)) (q (w 0x246c3df879b0e2e 0x28a43e887550e8a 0x107615d886f1302 0x118e1bd838113b1) (w 0x18f434285df16f5 0x10ec26284c90cea 0x2204000886b10e6 0x1d1448d87bf0546))) (q (q (w 0x107423185b70fa2 0x12fe02082bb10de 0x15242118a9f1381 0x185c30c843303d2) (w 0x19f431e86850ba6 0x118c25f887b0cea 0x1d9c02088810002 0x1f443a2891b0f7e)) (q (w 0x118e20e82bb10de 0x42ea8a3b0d09 0x107448d87bf1102 0x2b22231c46310f2) (w 0xbcc25fc86902d6 0x152426687f309ab 0x194c34285d30c3e 0x21ec33a867d0c7a)))))) (q (q (q (q (q (w 0xaec437841d08c6 0x10448d87670f7e 0x21da15dc8810002 0x2cd443c872b07ee) (w 0x220443588730c02 0x1f443a2891b0f36 0xaec27f829510de 0x10415188710002)) (q (w 0x5fc56843f78b12 0x115c3ee806d103a 0x16e43f984190d0e 0x108c26685450782) (w 0x18f42b888790f7e 0x2204289880700c2 0xde43298a610bf2 0xe042ba84370ca2))) (q (q (w 0x28a418a85550b12 0x16ac2cf88771302 0xaec27f829510de 0x1c5c3e887450eaa) (w 0x10415188711236 0x41fb887b0b52 0x18615d854310ea 0xabc15980bd04dd)) (q (w 0xd5418986c503ae 0x2984434820f06b2 0x1fcc38382f505e6 0x132426685450e5a) (w 0x21ac4398b2d10ca 0x246c38b8621107a 0x19d432989810d8e 0x21bc030867d0596)))) (q (q (q (w 0x142c28784ff052a 0x443882bb1102 0x72a030c0410546 0x2f630b861d0bda) (w 0x28ba0bfc2cb0cf9 0x1e6c2a4860714ae 0x10ec48d81cb8ece 0x19d42c4867914aa)) (q (w 0x403080410c9e 0xaee2fb86968547 0x2b3a18ac9c114ae 0x167c5a743f78532) (w 0x193c33a82a310f6 0x106600080610082 0x17a434b86d91641 0xde42fa8778883b))) (q (q (w 0x118e23e8991086f 0x18d4231841910e1 0x24842a4841d0aaa 0x21ec2cf85a9062a) (w 0x19d452a88750546 0x104030864f0cf2 0x8b459042a38002 0xa8c27f87790d32)) (q (w 0x1843278a550cf2 0x18d2000c0010082 0x154c54c40419036 0xa8e1e0842a80c3) (w 0x1e9220cc7db06f1 0x107657d8af706ea 0x2b6a215c3e30859 0xe6c2bf44638002))))) (q (q (q (q (w 0x12602483d08b07 0x1e921e8c3c1084d 0x88c10445b187ae 0x297c4798b268bbf) (w 0x187e21683c107ce 0xdec43b854d0ae1 0x1cae213897f0db3 0x118439086d90971)) (q (w 0x1cac1e08a5f0db3 0x290c3138ad48f23 0xdec05986f90ae2 0x1c8425c84bd10ee) (w 0xf041f38a5f08c2 0xcec4328869085a 0x1e4443c88670686 0x28a42c4800110da))) (q (q (w 0x24923c8c87d1302 0x197c33c47db83ae 0x206e1288ab914c2 0x91612286e70dfd) (w 0x15c2373c7911101 0x180c52f8ad50c4e 0xafc29583c110ca 0x21e456485c90c3e)) (q (w 0xb2c30b887b0baa 0x1c842ab88770cfa 0x12e41bd800110da 0x28e425084bd0166) (w 0x174c4c08a2910ea 0x21f448d87bf0d0a 0x220437386750c7a 0x187e32d8a3e8a57)))) (q (q (q (w 0x17242f785e906f2 0x109c4bf838f0aae 0x1b9e2908b188c4f 0x12e4403838f06f2) (w 0x139c27584610c66 0x21d431383c107b2 0xf0436c84e68c67 0x85c5c146d98e56)) (q (w 0x21a40b5835506b2 0x219413488670676 0x12f456382bf103a 0x76c230846707e6) (w 0x15dc314862b06f2 0x2d6c2a6837b071e 0x18f432d82cb10ee 0x162433a867d0b06))) (q (q (w 0x18cc43c854f0db2 0x20f4435887310ea 0x14ac26f800110da 0x1f441ae891b0e2e) (w 0x21f44c082fd1452 0x14ae1b8861e83b7 0x297c30fc3c10861 0x18ce390839b08c2)) (q (w 0x2bf237fc4a106f1 0x1f7422a844f1542 0x21b443a8ac902d2 0x246c3b385490002) (w 0x76c50286330866 0x2204000886d09be 0x1c943ab84dc8f23 0xeac5ad83890926)))))))) (q (q (q (q (q (q (q (w 0x15cc2b8801f06f6 0x18cc43b854d0eaf 0x19a443e886d0b12 0x12fa319c4ad09be) (w 0x18cc43c44bf82a2 0x12fc4c08a290f22 0x15244d487f31102 0x246c0ed84330ece)) (q (w 0x127c58c46338002 0x1e46390839b16b6 0x2d6c1bc84251511 0x295418a4925940a) (w 0x249432d852b0cf2 0xc5643a87910aae 0x169c26089e90b0d 0x1d5a3c8c39b0b06))) (q (q (w 0x162425f4757895a 0x21dc2a68757097f 0xc5443c854f0f22 0x26a43f9866910fa) (w 0x28a42a4863310da 0x10cc48d89810ece 0x76e00084df03b6 0x118418ac61f09cd)) (q (w 0x10942e4461f8972 0x1d9c4b986338c3e 0x10cc000886d0a92 0x1da42e98aae8eaf) (w 0x1d5e21985490eae 0x1cd64ca873507a5 0x5040bb805d0fb9 0xbcc4e080ad10d2)))) (q (q (q (w 0x4ac33c8a55100e 0x1a2c1bc863d061e 0x21d444083c50d0a 0x1462095c15f01f2) (w 0x2dbc30385c90b12 0x2afc2f480c08a33 0x10b4095851910f6 0xfcc1fc83f50a92)) (q (w 0x21ac43985b70e6a 0xf0443e846910da 0x2c5c43d40c1808e 0x2e22095c5890b3e) (w 0x4ae095867d165a 0x1ad42c483870ae1 0x18bc31e808f0cea 0x193228cc54d0c52))) (q (q (w 0x25fe314862f050e 0x11444e0c65b06f1 0x2b0443d844d038a 0x4ac440897f0b72) (w 0x118c219851910ee 0xf1c4ca836d0f5a 0x21d406088790a9e 0x21b441e886b10e6)) (q (w 0x131426486690002 0x246c3df879b0ece 0x1fcc4c082fd1452 0x13a402383c1099a) (w 0x11a43e8835d09ce 0x135433c40c190fa 0x139a1b6c6290c7a 0x17c434b43c7950a))))) (q (q (q (q (w 0x14661c8843089ab 0x3060ed80c110dd 0x76e00089f310d9 0x26a41eb8ac30e55) (w 0xde42c487671452 0x160c48d89810fe6 0x21e42a787911532 0x1c841cd847703b6)) (q (w 0x21b443e887510de 0x2c643d247918002 0x24aa4ecc8751322 0x2b224f4c4a50942) (w 0xf8c27e80f90ab2 0x2b240618af2940b 0x2b644328a0508c2 0x24f4000886d07c6))) (q (q (w 0x1d463b387510ee6 0x10c2184c3091649 0x128457d86750af2 0x24ac3d28b9106ea) (w 0x21d43a883098612 0x21b43c883e3095a 0x1d4606088710002 0x27643a883090a91)) (q (w 0xf8c21584330a32 0x12b4000886d10ea 0xc2606088710f22 0x146633e82e71711) (w 0x1b1433c82410f99 0x1cb410b863d0c8a 0x175422086090d0a 0x16242cf887b0f96)))) (q (q (q (w 0x131426687f30a32 0x20f443588730992 0x246c3cd812b0f7e 0x2c741bc412b90f2) (w 0x16c61ba85b08c8b 0x16942cf89910c8a 0x220215ec54f057a 0xc242a782bd0256)) (q (w 0x21b443a8791095a 0x304438887d0002 0xde42528b0e8257 0x21d44e583c512c6) (w 0xeec33a4309881e 0x73c4c887518d1a 0x1744111842d0612 0xc2643a83e30b92))) (q (q (w 0xdd434289891505 0x21d433a8a390c7a 0x1c3a3c8c88110f2 0x1cac2b883e506f6) (w 0xde2387c9cf0a9a 0x12e41c789910f86 0x18f432d862908c2 0x1c3c2c486750f22)) (q (w 0x21f443c854d10ea 0xf413586c28e57 0x23cc399862f10ca 0x13041c4846101a6) (w 0xdec1d5801f0972 0x20f443585710ae6 0x1fcc25f873390de 0x1caa3e1c5491352)))))) (q (q (q (q (q (w 0x28a417e87c30866 0x246c4c087670f7e 0x21bc18488790a9a 0x21f4438800110da) (w 0xde44f489628613 0x1cae20783c51396 0x1cac0e7875113b1 0x17242e882230856)) (q (w 0x1cae2ab887507c6 0x16243a8c9410ae1 0x443687910f87 0x28a448d87bf0a9a) (w 0x1e4643e88791302 0x1f364c88b1f06f1 0x18141878a571589 0x19e40e5869705e6))) (q (q (w 0x21b2302c5d30e2e 0x28a42a680010f86 0xfc4ef47c39302 0x1b3415981bb0372) (w 0x9a440e80c302d6 0x21942368ac7041e 0x21a4314862b14c2 0x197416582e705ea)) (q (w 0x19d433e81510c7a 0x1e4426687f30f86 0x153441e886b10e6 0x21e44c082fd0d8e) (w 0x1814559479190fa 0x1cac3c846059236 0x21dc2ab8309095a 0x1e46000886d10e2)))) (q (q (q (w 0xdb425784bf0ae1 0x10cc2a489a90fe6 0x1d9c51482fd0f22 0x21e42a6891b1302) (w 0x155c18484ad0e56 0x304438812b10ee 0x30643e800110da 0x1cd2095ca8514bd)) (q (w 0xf8c20e4047808e 0xdb656e84f88613 0xf042e1835f150d 0x1f0424f854b0862) (w 0xe6c5ae846116b6 0x21f443f88750e42 0x443689c510e2 0x118454d435f8182))) (q (q (w 0xf041f384e71356 0x443689cf08c6 0x130220ec7d106ba 0x172421283e711e6) (w 0x10cc2a486070ba6 0x25ac000886d083a 0x271453d86c90fa2 0xd7c43b85570b16)) (q (w 0x21c4060887f10f6 0x1f441ae861e86bf 0x21b41cd800110da 0x2d6a20ec8710002) (w 0x2a6a231c371071e 0xde449889ab08f6 0x21d44e78a350bd6 0x12fe000886d10fe))))) (q (q (q (q (w 0x18ca30fc63f0ead 0x25cc30f88810bd2 0x1f7453485490ece 0x118c25f843308aa) (w 0x21b443f841d0aae 0x271443e88710002 0x17221afc0c106be 0x109c2ab838f15ce)) (q (w 0x443683e3133a 0x21b41cd81da883b 0x2bbc2e444bf8002 0x12fc43b85570b16) (w 0x21f431f841d0866 0x443683e310fe 0xe3c0ed441d90f6 0x12fc2ab81cf1322))) (q (q (w 0xf8c43a841d1102 0x27120edc00110da 0xd7c06081db0182 0x1154548854883b7) (w 0x1f144b5842b0866 0x17a4440863f0d0a 0x12fc2ab85c90ba6 0xf8c43e80c110fe)) (q (w 0x76c000886d06be 0x1fca0edc0c1138a 0xd7e26d84c10df2 0x26aa164c3d90591) (w 0x13e220ec931139e 0x187e1f1892b1622 0x13043f980071315 0x79c319c4db06be)))) (q (q (q (w 0x21fc1cd85830b0e 0x21b40ed854f0182 0x2a4052472b8002 0x1e460008ade8eaf) (w 0x27123e1c63f0d11 0x16ea395c0c10e56 0xe3c51a85d3150a 0x1b623e2c875085e)) (q (w 0x4436887b0b16 0x260451487d106ba 0x1f14438887d10ee 0x1e342a6800110da) (w 0x21f443f88771546 0x18a4335870e8db3 0x1b6426f874908c2 0x28a42a6800110da))) (q (q (w 0x21fc43b898105fa 0x2d2c54946d990fa 0x18a422a84610fba 0x1ccc2c5866b10f6) (w 0x10cc2a484db0fe6 0x443684ad0db2 0x28a448d87670a9a 0x21fc43b898105fa)) (q (w 0x1cac43c89c510fa 0x2982060c0c103b6 0x149a0edc32f0656 0x90436246d986e2) (w 0x6e42b9470f847a 0xcc434c472b8b26 0x134230812a8e67 0x132095c42f071e))))))) (q (q (q (q (q (q (w 0x11fc1bc4749871e 0xe444d5804d0f8b 0x10ba4a0c875073e 0x26a60a8898b876e) (w 0x1b143c487b106d5 0x181c30581df042e 0x1ebc324436b851e 0xf6455a49d98e8e)) (q (w 0x184271812f06f2 0xc524efc55310ea 0x2a341cd876712e6 0xde218ac72108c2) (w 0x1f742278453149a 0x281643a8a69133a 0xf5c27789c70ef1 0xf8c01b49c78c9e))) (q (q (w 0x7645b3852c945f 0x24cc27e836f06e2 0x12041f1804d1256 0x12141dd841c83b3) (w 0x154c5a489170f82 0x109a51dc39b10ea 0x2d841c889170776 0x290e2a983e3016e)) (q (w 0xdac147844113b1 0x28142a4436b8d0a 0x297a502c99d0866 0x16940268a5788c2) (w 0xf9c4388941122e 0xdc51783c107b2 0x1efc1b540379102 0x17543e5891b0f36)))) (q (q (q (w 0x21ac439803710f2 0x15ac43d8621107a 0x281443784c50992 0x21b443f88811242) (w 0x12644ec40378002 0x24c44d5436b851e 0x1076219841c9283 0x11e44ecc6510c69)) (q (w 0x1a2c1b58684945f 0x1d263a484b886d7 0x2a4443a893b0255 0x121423c841d0a92) (w 0x21bc0ec88710e92 0x2204060800110da 0xf8c52f88708257 0xdec25784270782))) (q (q (w 0x180c3bb83690ae2 0x10cc220836b0e8e 0x13242db886b10e6 0xe4c4a041d9898a) (w 0x28fa301c453085e 0x180c026848b0ca2 0x137c000886d10ea 0x29c06380ee9283)) (q (w 0x5c40b58807103a 0xcc22989a910d2 0x26a653487dd02be 0x297c1bc83c11225) (w 0x26a4026846108fe 0x29a43ee88751282 0x2d824a0c00110da 0xf8c301842d089e))))) (q (q (q (q (w 0x121c4d4804c8c07 0x1f744a088710c06 0x28a40ec854914d2 0x188448d89810f7e) (w 0x21b443b887f10f6 0x13343f984ad0002 0x220401b89210256 0x85c37541d98182)) (q (w 0x181c30587ad0b1e 0x126414784410c92 0x1efc2c6868506d6 0x175448d87cb0f36) (w 0xdc43b81d910f2 0x20f443588731102 0xde43d80c10c42 0x4bc020849f0ef1))) (q (q (w 0x154c4ef8a4314ca 0x24620ecc64f0b4a 0x21d40ec8a3f076e 0x193c33a800110da) (w 0x76643f80c1006e 0x443683151409 0x3140df43158182 0x1bd414282b1055e)) (q (w 0xd543a3872d0d8a 0x18242a384410482 0x1c5c3cd81cb0d8e 0x21cc48d89810c0a) (w 0x1624165883d10d6 0x21a426284c90cea 0x83c173886505e6 0x13343f982ed14c2)))) (q (q (q (w 0xc544378a550cf2 0xdc327887b0ad6 0x21c2062c87f0182 0x10a41e089c709ce) (w 0x443687d106ba 0xedc1dd863508c2 0x7640628a3f0aaa 0x21fc01b864f0cea)) (q (w 0x181a01bc0c110ea 0x246c342879b0cd6 0x2162062c5d51552 0x33c40e891b0ece) (w 0xe6c4ce84c10866 0x19a44e284db0fe6 0x4aa0e5c00110da 0x4ae01b84cb1242))) (q (q (w 0x75c2ba801b0711 0x1d1c37681a10e62 0x1a1422082170c8e 0x1efc51486070c12) (w 0x246c4c087cb0f36 0x220409588790baa 0x135c41e886b10e6 0x162c00084d30996)) (q (w 0xdc43d81cb10ee 0x139c1fc80468257 0x1e6c1ae860709d2 0x244a023c91b0fa2) (w 0x107402341d987b2 0x1184240848510e2 0x21ac43985b70e92 0x11e2c5800110da)))))) (q (q (q (q (q (w 0x12e45a5838f0d95 0x15cc00f8388862b 0x139c2dc8ab7083b 0x1bb4398831508c2) (w 0x152430385d30bae 0x21dc2c5886b10e6 0x246c3cd876710f6 0x260451487d106ba)) (q (w 0x1ca18ac00110da 0x219401e85750376 0x12e406986f906f6 0x11841e340d3897a) (w 0x110439686d501a6 0x21cc18a84330892 0x21e42c584cb10d6 0x135c2698877008e))) (q (q (w 0x28a43e8835d10f6 0x271426d87f31302 0x72c000886d0cd2 0x23fc5048294808f) (w 0x11c43840d390ea 0x19a44e2812b01a6 0x304000886d006e 0x11e22689ec806f)) (q (w 0x71439086310b05 0x16a44c440d38b3e 0xde2095c37908a2 0x1d2423c88750efa) (w 0xc562288a2c8397 0x23cc4d584850979 0x2f21e3c42d07b6 0x2f633a867d0ca6)))) (q (q (q (w 0x262432981e912dd 0x71433e86170c3a 0x11f431a44298b3e 0x19442168ad307e2) (w 0x72a2c7c12b06e2 0x2f44d585a907ce 0x11c3a48485139e 0x16e643a874908f2)) (q (w 0x139c04384951679 0xf5c1ed88711356 0x15241d7842d0782 0x12b4310886b10e6) (w 0xd7448d8767139e 0xfcc000886d0fa2 0x443689cf078e 0x175e517812a878f))) (q (q (w 0x16e42aa8875078e 0x4436887f01a6 0xf1c22685d6878f 0x21d406985b90aaa) (w 0x34e43f800110da 0xb2c38f8b5906b1 0x139c33c88690ec2 0x19441e082391036)) (q (w 0x10b4230861b10e2 0x1340978b6106f2 0x2b9405e85a90b56 0x2f6000886d10ea) (w 0x219408181bb0d85 0x16242ba8ad91592 0x13ac30b846b095e 0x21c41e0840909ce))))) (q (q (q (q (w 0xfcc4a7842d0e5a 0x132441e886b10e6 0x163c43b886f098a 0x1f444c0835d1452) (w 0x21d405e84290aaa 0x4436887f01a6 0xf1e04786b4817b 0xac401f80690d7a)) (q (w 0x30c2ac8313047e 0x2b241aa8359041e 0x1c44432886914c2 0xbcc176871f127a) (w 0x29543b982cb05ce 0x29a432885490cf2 0x113422887dd06f2 0x1fcc05e843308aa))) (q (q (w 0x2204069886f099a 0x20f4435887310ea 0x21fc000886d0182 0x7a430e40bd806e) (w 0x27f424f804c81a7 0x10a42aa89548853 0x11344b183790ef2 0x19d42d481c510ea)) (q (w 0x89434b44298c9e 0x17d4530858f8c36 0x138c31b83790522 0x19e443a85b90aaa) (w 0x19d42d481c514aa 0x163a2dcc4290c9e 0x1fcc1768a610bee 0x10a42dc886f099a)))) (q (q (q (w 0x2f4327867914aa 0x21b401b80c110fe 0x11e402640bd8002 0x11a214c87506f2) (w 0x21d4390899d08f2 0x72c1ec84288b1f 0x16e6228899e8397 0xfcc39141cb8396)) (q (w 0xde400e80b9007a 0x11e415782b11356 0x18d443282670146 0x18f43368ad90c6e) (w 0x28d42e98ac90d0a 0x20f4435887310ea 0x264c4c086c70cd2 0x134c21989cf1546))) (q (q (w 0x1d9c2aa854909ae 0x21b42c781cb1236 0x10243de403d8002 0x115451a842d04cf) (w 0x21d401e8a690fba 0x21b40e5858f0cd2 0x21b42dc88810002 0xa4c13f403d8002)) (q (w 0x99e1338a348397 0x30401e86691389 0xde201ec0bd006e 0x4bc2fa855509c6) (w 0x21d43c8839b146a 0x175e334800110da 0x11e427187210aa9 0x175c22683790852))))))))) (q (q (q (q (q (q (q (q (w 0x2714000886d10ea 0x115421744298cd2 0x21b42dc84288baf 0xf433489c50002) (w 0xde0608037017a 0x4aa01ec70304d9 0x169433a40bd889a 0x16f42c680488183)) (q (w 0x29ec4de878d0d92 0x21ac439854d1546 0x21e443d85d50002 0x10a62cf85828093) (w 0xf5c2b885891311 0x1636217842d06f6 0x160c2c385a30c65 0x24cc5b846038736))) (q (q (w 0x2cac1bc460587c6 0x13042c383bb004a 0xe6c2c18b0f133a 0x18142a7804910ee) (w 0x143c28584ff10ea 0x14144388513100e 0x443680371102 0xe7c218460590fa)) (q (w 0x155c05081151356 0x24ac1f1830909f2 0x150c2b689c48613 0x21e402485d510ee) (w 0x21b443d86050612 0x143c28584ff0002 0x144c403850510e2 0x126440887d006e)))) (q (q (q (w 0x17242e885ed0411 0x27a44e281c50aae 0xde408b811508ee 0xf8c226845109f2) (w 0x13fc43a861f1256 0x14144388513100e 0xc26000886d006e 0x15b6214860310fd)) (q (w 0x21d42c68b0f0179 0x18fc26b8536817b 0x1e9c51480bd10fe 0x21dc2a68aa31302) (w 0x21ac439886f0ada 0x21c4287850b09fe 0x443680370a0a 0xf1a05ec8791102))) (q (q (w 0xe1c31786cd007e 0x28a453c84af0966 0x153455189810f4e 0x1d1c3c38b7310ee) (w 0x132c4e284c9132a 0x21e42a780bd095a 0x21cc02486010612 0x143c285883d10d6)) (q (w 0x126440887d006e 0x181423b85b906f1 0x13e41eb84f710ea 0x201c024881d021a) (w 0x443684ff0a26 0xdc440850510e2 0x1e343d38b7c817b 0xf8c43c854d1546))))) (q (q (q (q (w 0x144c403810d09f2 0xdc282887109fe 0x21ea184c00110da 0x132c4e28aa5162a) (w 0x21bc18488770a86 0xf8c43c854f017a 0x12440e810d09f2 0x13fc435887310fa)) (q (w 0x14144388513100e 0x443680371102 0x2f627f82948093 0x220428288710092) (w 0x121c591410d806e 0xefc2298902852b 0x1e6c0c1860b02a2 0xe4c017891b0baa))) (q (q (w 0x26ac095837910f6 0xf941eb847d10f2 0x21d427c84f707c6 0xbe000886d1102) (w 0x1fcc017811710cd 0xa542a189c5099a 0x201c024810d10de 0x2204282851310e2)) (q (w 0x1c82017c03709fe 0x1261cd84c1013a 0x17242e583e70411 0x4362f48383154e) (w 0x10c443f83e706bd 0x4ae1cd8b5b0dce 0x60e2a184d707a9 0xde449283d90c4d)))) (q (q (q (w 0x60c43f86e708c6 0x43443d891b0f36 0x16dc09588770aae 0x1a04435887310ea) (w 0x21c428388070a02 0x4ae000886d006e 0x940e682c10cf1 0x130425087c103ce)) (q (w 0x161c2bf856d16b6 0x21d41cd872116ba 0x18a427086228583 0x21fc2c486750c7a) (w 0xbc01b8ab70ae2 0x2a8c3d3878d0a9a 0xc2643b89811452 0x15cc2c58b3312fd))) (q (q (w 0x1c943d78389003e 0xdec1d589950e8e 0x21ac439887b0612 0x1404281802f0d02) (w 0x1534000886f006e 0x26045148aa30f4e 0x258c1c2430990ee 0x188a1afc65b14aa)) (q (w 0x1fcc260838d09ca 0xde41af887f09b6 0x21d4217844d08a2 0x21c4283880709fe) (w 0x2cea1afc8790a9a 0x29e4335862909c2 0xecc3a387870f2e 0x18041af837b0ae2)))))) (q (q (q (q (q (w 0x1e343d38a290612 0x1f4455189810dc6 0x153c16088770a9a 0x21cc437812b10f2) (w 0x1a04000886d10d6 0x21f42808503005e 0x2aea095c03710e2 0xbd433e42c186ea)) (q (w 0x15bc17243098b4e 0x285c303435f8706 0x13fc43d891b0f36 0x14642cf8589006e) (w 0xc241bf835f0a9e 0xd7e01b8507100e 0x246c3b3879b146d 0x16dc1c1810d10f6))) (q (q (w 0xdc017800110da 0x2a8c3d3897e8707 0x155c1c188790a9a 0x1fcc3d7835f10ee) (w 0x271426484cd0e8e 0x12b423485430996 0x21c428185010256 0x1a0401b886b10e6)) (q (w 0xde2095c87d005e 0x26741dd8b0f13d6 0xe6c25f854f0b06 0x4ac01b84ff10ea) (w 0x27121afc00110da 0x13fc1f187a51632 0x4ac000886d006e 0x1a0a1c1c35f005e)))) (q (q (q (w 0xaf44e243858722 0xbc43a835f0706 0xaf6000886d0256 0x21b427f83e3039d) (w 0x155c017812b0002 0xd3a0e7c037057a 0x19f4563815105ce 0x174c2c487f30606)) (q (w 0x27142dd8571099a 0x2c2c1e0837b10de 0x2c44519842d085e 0x2c2a173c54d09fe) (w 0x103c1bc4303934e 0x18f41da869506bf 0x118427886290862 0xc0e43a8b0f0606))) (q (q (w 0x25fc40e84b10d99 0x13243a387af158e 0xb9c181886f0996 0x125c340886b10e6) (w 0x3e457a89811452 0xbc2a6878d13f6 0xdc27f8aa30f4e 0xaf443b81cf10f2)) (q (w 0x4436812b10fa 0x73e4ef8a3a8257 0x154c3bc8385025d 0x16b4228895e825f) (w 0x1a6c318837f009a 0x13fc08685e913fa 0x28d2026c507100e 0x267c1bc85f50ef2))))) (q (q (q (q (w 0x2712086c55509c6 0x17ea097c12f039e 0x18c40e686950352 0xeec5318583058e) (w 0x10141f88379000e 0x1c84260843108f2 0x4bc43a839b133a 0xdc27f802f0256)) (q (w 0xb92097c00110da 0x4ba0e7c64f14aa 0x21c40e789c50b1e 0x21b401b802f0256) (w 0x10742b8412f8002 0x60c1b4879b121a 0x60e2c584d70996 0x21a433882db0d89))) (q (q (w 0xdfc198863d03aa 0x174c2ec869b0d2a 0x246c3db879b0c0e 0x21ec2c581831302) (w 0x1a0427f8001107a 0x201c017812b0c42 0x21dc39685430a0e 0x135c4ca87250dde)) (q (w 0x140c280887310d6 0x11c0864183806e 0x1fcc3728183009a 0x21fc4e284db025e) (w 0x44368875039e 0x201c095802f09fe 0x601b88710a0e 0x409580bd006d)))) (q (q (q (w 0x1363d1860c8003 0xbcc1fb822d066d 0x1fcc34c837f05da 0x193c3bc8a550cf2) (w 0x443789c5099a 0xdc27f802f0256 0x42a280368003 0xbe1f289aa8003)) (q (w 0x19d201bc38f0971 0x17d44e040bd8d1a 0x16ac0ed869b0d32 0x19fa086c8750b52) (w 0x95c55c8a610cba 0x4ae30b861d0bee 0x1a5c097c2510add 0x19e20c1c1db0c36))) (q (q (w 0x60c34685f71572 0x21a409585ab021a 0x21ec356887f0d66 0x4ae35388810d62) (w 0x103434b84a506f1 0x183c2d5810d03b6 0x1a5a086c8750776 0x9440ed8a610cba)) (q (w 0x19f20c1c61914da 0x4340c185f71572 0x21fc35988690256 0x2204358887b0d5a) (w 0x195c34b410d8d4e 0x608680008257 0x1f02086c80506f1 0x2740cb41838aa6))))))) (q (q (q (q (q (q (w 0x126c14541cf804a 0x4c40ee821907fe 0x42442141318266 0x4ce16f88948213) (w 0x222c26d80cf0fe9 0x154c2e841d5912a 0xe74278843083b7 0xe7426042198986)) (q (w 0x42608581088517 0xaf616d831306a9 0xc4c1aa828d0d11 0x40408186c0858f) (w 0xb9622b89a285bf 0x29c453981f10cf9 0x44007884285cf 0x2222181c00b111a))) (q (q (w 0xd04442436980da 0x5a40bb837f903e 0xe1e310857c8707 0xe3627c80a109e5) (w 0x1a621e3c3f10859 0x10141f843f78666 0xc0e446830287ff 0xc0a20ec6b30fa1)) (q (w 0x52a24dc32d0652 0x1a6a04ac147012a 0x742257c2250452 0x154c57c44b183ce) (w 0x194c31b44bf956a 0x242453744c384ea 0x1466112861a89c3 0x50c0a2822b00c5)))) (q (q (q (w 0xba417783028a6f 0x15be21689f68adb 0x200a2bec9671091 0x8e411b458382de) (w 0x47c410458f836e 0x2b5c301c9b90b73 0x11dc25e84fd0132 0x26dc4d6894706f2)) (q (w 0xde423b89f71306 0x114c4a389ad136e 0x15bc227c9f7089e 0x15be04c84bc88a7) (w 0x273c4dc86058906 0x114c1f289ad089e 0x13da30fc9f7128e 0x29ac2be46239322))) (q (q (w 0x19e43c082cb0e3e 0x5b4133c2670b1a 0x13dc56e84a51006 0x293c4da876f13fe) (w 0x27e42aa83d706f2 0x188c41d839b135e 0x120c217838f0c3e 0xf9422789cf1372)) (q (w 0x251c4d689f708a6 0x113c217457d936e 0x36c4dc458d93ee 0x163206bc9ad01ae) (w 0x36e4d689f7071e 0x16363c687a713f5 0x26b230fc589077d 0x15bc4dc46278972))))) (q (q (q (q (w 0x18ce27b8627073a 0x36c1bc899108ee 0xf941eb89ad136e 0x36e4fb894708a6) (w 0x21244ea83191005 0x13dc4b384ff15ba 0x120c3028a4f136a 0x26bc2aa89b906f2)) (q (w 0x26dc1cd839d071e 0xf941eb83c1135a 0x20ec2ea89f7128e 0x282c2be883501b6) (w 0x20e206dc45313f2 0x10bc4fb445389b6 0x36e22780db0afb 0x26e425e809909f9))) (q (q (w 0x27dc313839d128e 0x2d8c33a444f935a 0x16e427e89468c0b 0x114a227c44f128e) (w 0x26d4133856b147e 0x2b744aa84a51006 0x10942b585551076 0xde43b789ff02e6)) (q (w 0x26e44db838f07ae 0xe744a3844f07ca 0x1f644fb89ad0c4e 0x15bc27b426781b6) (w 0xf944dc826708a7 0x189c1ce8947089e 0x28fa133c9f7135a 0x181a0deca39037a)))) (q (q (q (w 0x27842c586290f52 0x1062227c69f1072 0xe741c789b912b2 0x11dc241856b136e) (w 0x27dc4d6894704ce 0x1064023857c8833 0x99c23b89f7136e 0xde220cc9ad128e)) (q (w 0xdbc0de43c5878a 0x120423b89b7078a 0x27da1e2c9ad128e 0x29ba2b7c947126a) (w 0x181c3cd878b07a2 0x1f6422489f70d3e 0x26e21e8c5d501b6 0x187c010842707ca))) (q (q (w 0x15bc1bc84c107a2 0x15ac4fb89b7078a 0x112422784770906 0x20ec2ea80db0fb2) (w 0x26d420c88351416 0x26b44a38481106e 0x6f21e2c26708c2 0x175422783c5071e)) (q (w 0x26d420c88350892 0x11842408477106e 0x26b44db8a0b04ce 0x36c3ec894713ee) (w 0x24c2133c83b0ad6 0x26e41bc83c5881e 0x26b44db839d071e 0xf464fc89f70b92)))))) (q (q (q (q (q (w 0x103c4e5831506f1 0x174411183d114a2 0x120423b85570b92 0x27dc4d689b70906) (w 0x180a20cc9f9128e 0x13f449984bd0132 0x251c4fb89ad13f2 0x99e2b582670832)) (q (w 0x106625c838f1405 0x11dc2ab83d10861 0x27e420c84830902 0x251c4fb89ad136e) (w 0x106621889f687a3 0xb2c31489d70565 0x109e33a867d0c7a 0x6a411281d1046d))) (q (q (w 0xcfc32e844f866e 0x1a54598869b0692 0x4545038a33081e 0xde427c8051023e) (w 0xe741c789b91322 0x15ac4fb89b70832 0x11dc240848304ce 0x245220cc947135a)) (q (w 0xcfc38c884905a6 0x20d406b8a010b1a 0x282c217845112ae 0xf4424089b5106e) (w 0x13bc278856b04ce 0x26e44a289ff02e6 0xde41c7848307ca 0x10641eb89b708ee)))) (q (q (q (w 0x1f644d6894713ee 0x18ca06bca0701b6 0x251c4fb89ad134e 0x36c01b899081b7) (w 0x26b44db826701ae 0x20c201bc94713ee 0x26b44fb80370e42 0xdc515883081af)) (q (w 0x53a06dc9ad13ee 0xf942a78379039e 0x130406d89f907ae 0x26dc06b848108ee) (w 0xdc418839b128e 0x130201bc9ad13ee 0xda06bc4b9039e 0x101422e40378a6a))) (q (q (w 0x99e04d819a81b7 0x13f427c849f160d 0x18d414b827e87a3 0xffc21744198c76) (w 0x120431d43ff8862 0x18d414b863a8adf 0x9fc31d457d8902 0xda2bec4810afa)) (q (w 0x79c0e6458d869a 0x21c22dcc57f0b0e 0x42c0ae46038b1a 0x2d2c25180f08c3f) (w 0x180e29786028c4f 0x16e2319c2590105 0x104c2ff4647872a 0x17442ef85c88cdb))))) (q (q (q (q (w 0x1a0e1cd85868bbf 0x1634423821910d9 0x57408d83470a66 0x163443780370c06) (w 0x163443742198a62 0xed41e8469f8a62 0x46c1e8c431085a 0x1b2e06c89ab07ca)) (q (w 0xf9408d892f09f9 0x13f442786ca89fb 0xe541bc44fd81b2 0x1a7c27e886c8d97) (w 0x180c2c680370432 0x35443742198a66 0xdc10c811902ba 0x46629886030b1a))) (q (q (w 0x149a10cc39b0b71 0x13f634c86970826 0x55e08c8157006d 0xde08c8159006d) (w 0x46621682630861 0x18b20acc9c311dd 0x120c01742638f4e 0xa2c43884bd0232)) (q (w 0x163401b88750a5e 0xe6c260402f82ae 0x4661db84c0806f 0xbe2c6802f1489) (w 0x1a7a0abc6910c85 0xe4c509402f805e 0x14c62cf85808727 0x1a5a2c6c5a90c2d)))) (q (q (q (w 0x15943e985f1064a 0x295433a875b0522 0x18dc31a80a30cf2 0x10242e846038c9e) (w 0x150400044098b96 0x208c0b487e28a83 0x1a7e2f685ca8c87 0xd1436ac02f0001)) (q (w 0x28c33c875b0dcf 0x181a377c6370c6a 0x1ac454b46f98d4a 0x7dc36086fa8e33) (w 0x3c005876483ef 0x2c42346fb91d6 0x1cc600888a5001e 0x20bc005800f0e29))) (q (q (w 0x25f23a4c82f0022 0x22ec005800f0022 0x1d9620789da8ec3 0xbe23bec6190c3a) (w 0x1e060f282910572 0x16023c5c5530b0d 0x127c24547918aa6 0x198e50d86628f2f)) (q (w 0x172a3d4c9070d29 0x19823d6c1f90be2 0x141c40b46618cc6 0x141c40546638a0a) (w 0x1f062f486188f7b 0x2382211c3c90845 0x198e331880f0a26 0x223a3e5c64f0d2d)))))))) (q (q (q (q (w 0x104403247dd8a9a 0x1f22403c07b0106 0x17ea1e1c3cb0786 0x175441943cb8826) (w 0x1a5c1e586988bf7 0x12f456b80dc8797 0x203e11187488f93 0x2d3420689910a4d)) (q (w 0x17b42e7481b894a 0x21260fc869e907b 0x77414483fb10a5 0x1a1c3428607042e) (w 0x11721fdc6a50c12 0x7a430c445d86ea 0x214e21d8548909f 0x1af242cc03301dd))) (q (q (w 0x2cbc4fe47258e4a 0x206c34d48678bd2 0x167c30c481b8d2e 0x14662fb851890d3) (w 0x17dc57882471039 0x21d6265882890e7 0x208243bc0530241 0x20bc439881b064a)) (q (w 0xc8434b48738bee 0xfd43ed43218cba 0x15242b985bb042e 0x249c3c7835906aa) (w 0x29ec26c871f0ece 0x5c435986a11236 0xbac17688230fe2 0x130c33c89b30596)))) (q (q (q (w 0xa0c41688251032 0x19d42c48833005e 0x124c0e288310aaa 0x4a427f84df0a4e) (w 0x26445a6882b1006 0x1974417861d0b52 0x17a42e9813f0826 0x197433a44d98642)) (q (w 0xc844b184d90c22 0x16ac06944d98cba 0x118425c882881a7 0x26cc1da84cd147a) (w 0x16042fa883106f2 0xbc35986190c3a 0x20dc2a788230fe2 0x79417882f503d2))) (w 0x19f431e864f0cb6 0x1d242d5896d14aa 0x1366410882f09b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(23,95),(26,954875282531164297),(27,127008023109782),(30,1801469541252227090),(32,9003105606939157643476),(33,6775141880085588885621298107613254),(34,2332724719933924086383570313297926),(35,1085492868750647503),(36,127008023109779),(38,13023977838920633810992),(48,9187573052624927908041),(68,936828446482432033),(74,8117414157133615882380),(88,121508719665298),(91,1139539913509396685),(94,1139547610829095133),(96,136905574113481),(98,316950433453541338961670799440),(105,1121528812326559913),(107,118210788909194),(109,941365585442832528),(132,6715331001493094449206),(134,8412710709691397300424),(140,128107534688406),(142,8707921672962785788108),(145,981886983952629915),(146,117661569892447),(149,1139544312226742453),(151,626472924550663499507710673064),(152,25942769225120824250132077078459047057749014978586),(153,9150404751430072582169),(159,1139547609687875765),(167,127008761258150),(168,136904768495769),(171,1103514964445528253),(172,15369437304),(191,16712007737),(193,614091710584585833374241325254),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194620672491619),(222,623997044361407791260415721672),(223,1324114368224616454),(226,136905574195431),(229,851282596369686674),(230,819750800968704134),(231,116009685147786),(232,1035927981128999046),(233,1035927981531652230),(234,1116992773817557046),(236,129206509478033),(237,1094503917571096746),(246,900821639964467334),(251,19948899530793344705839110),(257,1062978718233223343),(260,837765199746654346),(261,1053937981860438154),(262,1053944578930204810),(268,69823804979453883109982342),(290,277328793864097631546246447120),(304,1080969475564880016),(305,1878064824006098994),(307,98416425255046),(310,1378131176279400466),(311,1378164161628233746),(319,837769598330101906),(320,1089971177462849682),(325,118211392749703),(330,1094495670428213395),(335,8670893046035924484235),(337,114363101438023),(347,4722789871818260496410),(349,1139544862318100653),(350,96718788498669681859010592),(352,9335169527061703000269),(353,1139544861982810325),(354,13892198475),(355,940931148645387662662274818080),(356,1085496717980852429),(359,8966203116541158547657),(364,9150449786876590481433),(367,122407096840658888262115334),(370,1139543210634641553),(371,136902553567369),(381,1116998273120780440),(382,3449203),(384,11437373169657520209951),(385,819754099772031030),(386,73450951463264434129682638),(388,136904701190297),(389,15828247737939968884768),(394,1085485721589465289),(398,127008022642823),(400,1139547610761617589),(430,3514715),(431,1067478470241165512),(436,927841582420582417),(437,517250467903357363642553964616032482558018),(438,8412701696994047139994),(446,103367400751573946060759059),(447,100059853537310),(449,100059182276625),(450,1121523315976560841),(451,124807925784691),(452,12027664488512367419398),(453,2068998919981883390543564107759622),(454,120960977551507),(457,132505044328583),(481,2028466291749516073564784185065478),(482,1067482318196285579),(483,8634058125577939419274),(485,9335151511563211866284),(488,1026941125456904346),(489,12175328513094859710474),(490,33615965075103633936962293803352315611877976113218),(507,1139544860908757149),(509,4237642504136466491770432380115202040134049826),(511,1053962173465280650),(513,70126220951341723301773511),(516,129207784546474),(517,7674768884197953249416),(522,9335137998014275797193),(524,8966135548799832473746),(526,28723363905),(529,100949253964441708053258310),(531,616564261504849560192244039702),(532,9187564043226314367183),(533,129207314809039),(539,626472924476876542457211945160),(551,38219199569457789082617262005680308358),(553,990912328974876819),(558,959381633421082768),(561,1089990971021189321),(568,12470404365078758055954),(569,12470512451469814947858),(570,12470512453668838203410),(589,7121294492848293650486),(597,1085495067505336465),(599,139102986313901),(600,1049465169229701254),(605,316941063208379509286795165718),(607,76171292834334579537576138),(609,1121529913046163637),(618,1139544861915447469),(620,9335174030106943537182),(624,896342341883292443312474710090),(625,1139544311555875029),(638,9335151499467107565724),(650,2515266406971510306941989988876316),(652,1139543210836074669),(660,138553297944732),(661,9335174029561080611029),(664,1121528813870399654),(667,544755278406032920444406988938),(669,826976288808761382545797021775),(672,13825851550),(679,16242262243),(680,136355885326525),(682,15705358563),(683,16242229475),(684,10551929453568162258970),(694,7121276478450052571190),(695,1094498968963571890),(702,73450582456316567458594962),(705,711654505246343185),(710,1121528814205796553),(711,96218676338727),(714,1139544311555596466),(715,1139539913106604205),(716,2271889873848535090615370251567138),(717,13282196222757367775272),(718,13282196226605859799080),(728,8929215044004330725581),(729,1117020816129196200),(730,1117024664621220008),(732,8523413684433464967302),(742,8670987641972487217325),(747,132505044304017),(750,5132051339918259620950751416254652),(751,8670987639222433071242),(752,623996742166823858302160109778),(753,14610325769466728251436),(754,2515288693821595292415957181939756),(755,7383693401798483610300883088785451),(765,8633787863964255625246),(766,76171219020335037466517712),(767,1135039063399170220),(769,9335174031210683580598),(770,9298280542513307353309),(783,720663362091008139),(785,9335079442422691332250),(787,64987621946012021447401622),(793,8892267485169968095368),(801,864777999537930273),(802,626472924366164552817562976456),(803,69823804979450584575099014),(804,13724918087124272185396),(805,13724936101522781667380),(806,13724936103172250435636),(816,9150688575525389566132),(817,138553096110173),(818,1135041812513849524),(819,1135043461982617780),(822,1135039063399309484),(833,1040455773166624934),(847,1085496717980573866),(848,28992077918),(858,14351864145614343323654),(859,1035945575932575878),(860,14499438098204019736582),(861,14647012050793696149510),(862,14315123789751604543522),(863,282280554021248159845097685010),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,3481969),(869,8523422700980582056135),(870,4722789838828884672534),(871,2596457946921700691196017059119164),(874,174),(876,995415378108162204),(877,3514653),(878,15200693613226860347424),(880,2810143),(881,3514655),(882,76473524199155247959220377),(883,187),(884,14647165183078376472610),(885,14794739135668052885538),(886,14499591248083033849922),(887,1121530463943147702),(888,139104933011640),(891,213857964744714),(892,13577366650333306880080),(893,8929034874177625145458),(894,30225064149931420949954570),(895,1103507267192979656),(896,3186995),(899,3350835),(900,1121528814205984976),(901,1035946125889749192),(902,86322065752154),(903,123616834470152191827386402),(904,3547447),(906,711649014735487006),(908,1657386792527921231),(909,3088705),(911,3547457),(912,127008023134415),(913,2028448957264014187361744988487686),(914,12064621012759039246370),(915,14647165200672710262850),(916,3219787),(917,13208413748962376736809),(918,15052993570294320398402),(919,3285329),(920,1026922981702860968),(921,1139544860908855453),(922,2150183031385254387290908018622474),(923,3318099),(925,8560329705974331457736),(926,3383631),(929,1135043461982617785),(930,3514703),(931,14942313105852063088706),(932,810742502202261534),(934,1035908187906162790),(935,12507189738243388162054),(936,13208805619304965660770),(937,1612413468148555846),(938,3514711),(939,64383048328715367900954771),(941,837771247731761298),(942,3416411),(943,623993417178057513059625566343),(944,864790096045736000),(945,134156727894099),(946,1135037413930442924),(951,118211795427475),(952,1080944184179867760),(954,702641815480746012),(956,1139547611231781084),(957,1085494517682479240),(958,9298244509318241452204),(959,17780534069267299817583672046115242063),(960,1116998273120755879),(965,1094503917571063974),(966,3416427),(967,3481963),(968,1094503917638443174),(970,1085494518957662409),(971,995415378779332754),(972,1116972981198831736),(974,1040455772629418119),(975,24764219486),(976,1558314196654440474),(977,3023201),(978,8929215044004330766538),(979,3416435),(980,139104597278893),(981,65894353330339971014951115),(982,1139539913509036205),(985,1053922586415644778),(987,3449209),(988,76473745663678469782593736),(989,2842959),(990,102265051127899),(992,1139543212648366256),(993,114852675792889122835365948),(994,8966144556550051135635),(995,837771247530205330),(996,7933045807683017572498),(997,1139547611231781052),(998,76473745632148873740386504),(999,124523824041323385426673696),(1000,28723642462),(1001,8412526043962317013138),(1006,8486321992267675230262),(1026,121509995208909),(1027,53199082463666751790989448),(1031,8744567432890773913630),(1037,9335115476167445512380),(1054,1085496716369961130),(1055,1085489020191482032),(1057,819735405792378934),(1059,102264380407942),(1060,1085496717980590253),(1061,927821796849270862),(1062,981864992377716826),(1063,1085497268139139241),(1065,106390195001528678133391392),(1067,20106703344301110340738612848971055138),(1068,7416311777694326096017),(1069,13318999609771288756258),(1071,38690238422652149052342320),(1073,1135006073687965820),(1075,1139543212648267957),(1076,1121528814205984944),(1081,9335137983717805637662),(1082,117658348363806),(1083,7490215850328657715346),(1093,136353804632118),(1127,7822338331537795268742),(1151,133605361377478),(1152,8892393620597372199057),(1154,1504246261309063238),(1157,13893189833),(1159,2629919),(1160,4722789856972772868128),(1163,1094503917638443206),(1165,27717009502),(1166,316949224343213723158590046230),(1167,11326598117525976858630),(1169,1139547611231699122),(1171,3481959),(1172,1914086473058533414),(1174,8892389114798990287048),(1175,968389932254576791),(1176,129206576603275),(1179,113813212455110),(1180,1139547610493149365),(1181,1026937277300465809),(1182,3547423),(1183,13893156945),(1185,8412670174545569169553),(1186,118210788794503),(1188,16644522071),(1189,16644751546),(1190,111225898316026436406157360),(1192,1094477525801844870),(1193,11437526296992653131814),(1194,133605831188693),(1197,133605831123122),(1198,139104596893867),(1199,1139543212648366288),(1200,1139543212648317130),(1201,1121530463809020113),(1202,136905574195401),(1204,7674750867052342616200),(1205,3514721),(1206,1139547611097555113),(1208,105563720523806),(1209,3383643),(1210,2892123),(1211,12886425729),(1212,119859653386330),(1213,1134987379708313724),(1214,864771402066083904),(1216,28186771550),(1218,1139531116141191322),(1219,13023977812529401692192),(1220,9298244509318241714380),(1221,128107064975561),(1222,16980418780),(1223,3449175),(1224,1139536064883155144),(1225,3416445),(1226,14315123807345938333762),(1227,16980418748),(1228,1094504467595583658),(1229,76171477315282266889027794),(1230,127008023118031),(1231,118211460325577),(1232,139104933011688),(1234,16644571265),(1235,990912328639307915),(1240,8633787858466026315806),(1245,596757225119620152176533700742),(1247,132505111175335),(1249,16711983288),(1252,129206173802669),(1254,131955691233424),(1255,118211460325511),(1256,1116998273120780461),(1257,7084382987553988771984),(1259,3039543),(1260,1121529913046376658),(1261,1135037413930401964),(1262,1135044011537268948),(1265,9150639008432972570679),(1266,114363102060679),(1267,1116976274834137143),(1268,1103511116020621519),(1271,1058466323385409671),(1272,129206509420683),(1273,129207314800838),(1274,1139543212648317098),(1278,1139544862318485724),(1281,9335079442422691348680),(1286,139104060407989),(1287,1103514963975757970),(1288,7121204408759574691976),(1290,1012672734756945604285477224482),(1292,1085497268072218825),(1294,14429085719),(1295,1058466323049865370),(1296,114852675792884724251983932),(1297,118211393167510),(1298,1094495120404332698),(1299,111225898334040836727767088),(1300,3449191),(1301,127008023109834),(1304,8855301946026721869968),(1306,74962293209726508034818248),(1310,4722888963654916227154),(1311,9187577558973267345608),(1312,1121529914053157077),(1315,16913006721),(1316,133605361377430),(1317,1139539913039519898),(1318,1094501717474189519),(1321,136905573867689),(1322,16712106153),(1323,116006866083914),(1324,120410617782426),(1325,4722789856972504432672),(1326,38689574254288856049926223),(1327,68725584314442),(1328,98967724851368),(1329,127007620407462),(1331,8634067138824709456076),(1333,11806479192865420607517),(1335,13356005721448725102666),(1338,1121528813870252208),(1339,623997044324487282064988283088),(1341,28455207006),(1342,4722875449008146071632),(1343,856686849419560108616812060701),(1344,564565645462391544464620978314),(1349,1139539913509298381),(1351,13208413754460270772294),(1354,86441664338047417159204889),(1356,1121523315976626377),(1358,130306826453197),(1361,27918336094),(1364,25569525854),(1365,4722929496601989464156),(1366,13208990287230585815110),(1368,15200693646216236204092),(1370,1094504467595583690),(1374,4722789856972772933664),(1381,8966176068551625236614),(1385,8486466158589753491595),(1386,4722789852024635015190),(1387,14430126215),(1390,1026942225773822109),(1392,136905573720243),(1393,136904701657257),(1396,1121523315976364201),(1397,579425459663930110651060027592),(1398,1139540462862180509),(1400,132506990485680),(1402,1630361895557636173),(1405,76171182131347190535807180),(1407,1666466560019808338),(1408,9335119983616638746824),(1410,76473450479738995181469900),(1412,2271899778577775247328590166507581),(1417,20771479616325677961960456857401491490),(1421,9335151511563212128460),(1428,16711614581),(1435,1062978719844114637),(1436,136904768422005),(1438,2312442308819152052944432278290450),(1440,76473450488742895968469198),(1441,127008023060630),(1442,12322848430735546228806),(1445,118211594150041),(1446,1139536064882999453),(1450,67963555842068352477073370509482319890),(1453,1089990971021230278),(1454,1089998118048161993),(1455,1058466873409249419),(1460,127008022716551),(1461,576512435524599840),(1462,1085496717980950733),(1466,139104932921557),(1469,3724368744495445259213762556098501381221564482),(1471,7674696811761380884625),(1472,8560329705972183711912),(1474,1121530463808463001),(1476,9187523510829667762350),(1477,9187564044325960188108),(1479,16712106041),(1482,76171514204273961842016477),(1483,1085496718383489169),(1485,9298280542513911333065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa3edc65d0d29 0x11641bc48198792 0x2d6c00483a490f3 0x175453e43a5891e) (w 0x2b8431b487b8d4a 0x1f6243fc5c30dde 0x342ef488182ee 0x70e0e181c104fe)) (q (w 0x18ec3298acb0e92 0x1d22444c5530c6a 0x154c329888f95c6 0xf9c1e28ab491c3) (w 0x9c45748748878b 0xf9c1e284bf0c06 0x18dc0e280a30e2a 0xf161cf855311c2))) (q (q (w 0x2ad438a83d90f89 0x20bc1e2822303fe 0x1c521e2c391073e 0x10241f3837908fe) (w 0x154c41783c50ba2 0x16021e2c391073e 0x22243a487c58b4e 0x10241ec8ab50be6)) (q (w 0x18d4328865306f2 0xe7c2a9882f078a 0xc3c0a443918722 0x70c2c0439f9006) (w 0x88c56587490b46 0x154c55a85d1097e 0xf1626588388387 0xe461cd88290722)))) (q (q (q (w 0x20821ecc4bd0745 0x242454307860e 0x121438a45f38746 0xf742f948898742) (w 0x121c38a48e186f2 0x23841b78399023a 0xc1c31d895b1112 0x154c41785c500aa)) (q (w 0xfa438a43078722 0x1eae3d588ef890e 0x17c43a481c11039 0x18d431d899b052e) (w 0xe541cc814f0f56 0x172c1c8882f06e2 0xa5e2a983070812 0xf66004809b07b1))) (q (q (w 0x1cec0d4869f0b69 0xf6438a83a10ebe 0x11f431a86590caa 0x256c2e5839107d2) (w 0xc1c204829706f2 0xe7a1ecc553105e 0x1efc34286870a12 0x18f425486a31236)) (q (w 0x11e427186351076 0x1c02780530746 0xf6441583ed0a72 0x174c14b837912aa) (w 0x20bc18385cb0812 0x20e41c888270aa6 0x18d432c81c2852f 0xdd44ad847909c6))))) (q (q (q (q (w 0x81440e41c38aa6 0x154c14b85d1060f 0x70c580899a873f 0x154c41783a11112) (w 0x266a0e1c297156a 0x154c1bc85f30bde 0x1d7c13a882087b3 0xdd42e88ab50446)) (q (w 0x1fc21f6c55312b6 0x128c079c0f309a2 0x19542da863503de 0x9c1ec83ed0bd2) (w 0x20a439d83a30046 0x154c417839f0386 0xa5c55a88390722 0x196432a875e83df))) (q (q (w 0xf661ba847d0c6a 0x1ce426384cf0e4d 0x181c3cd873d0086 0x7ac03f87d9087e) (w 0x103c41a85b50d56 0xde41f98b6d082e 0xe8c2c4802307b2 0x20bc41481250e76)) (q (w 0xdec2db882d104a 0x174c41c8391104e 0xa5c2e88ab50446 0x4960f784df0aa6) (w 0x49451280510385 0x154c14b85d103de 0x27c34684fa824b 0x121c31a863b1336)))) (q (q (q (w 0x73c04b80f2813f 0x177c13e863b01e7 0x195c3a481e50382 0x154c2e88ab50446) (w 0x266c3a180f28387 0x1c5404f80410386 0xee40a78829073e 0x4941b883950732)) (q (w 0x20bc41c8297156a 0x88c447409f8aa6 0xe643d58ab50ba2 0x19441c8855306de) (w 0x203a079c09f0ca6 0x1cec2048ab50b4e 0x2224079837911c2 0x19441c88553105e))) (q (q (w 0x822079c09f0ca6 0x160401481c11596 0x27c2a987490b4e 0x70e0fe8820824b) (w 0x20bc1bc8409024a 0x18ec04f86530ca2 0x254441041258aa6 0x3cc31d81250732)) (q (w 0x9c437740f38aa6 0x7962a981258c6e 0x18dc0518ae104fd 0x1bba0f7c5530c6a) (w 0x18dc0f281ef04f2 0x3ce04f855301e6 0x1d242f8895d1331 0x180c31b827115d2)))))) (q (q (q (q (q (w 0x17420f2c5530c9e 0x3cc0ff85cb10fe 0x19f20f7c553013e 0xde42d2814f0572) (w 0x7fc20481ef0ca2 0x20bc1388ae90e92 0x53e2a9809f01e6 0xde42d283451711)) (q (w 0x194c13f8acb0812 0x1c2a9882f0ca2 0x53c04f80f3001a 0x27c2a9814f0dde) (w 0xde41ca87aa813f 0xe4441785d10812 0x256c31d80f3000e 0x3cc1838553013e))) (q (q (w 0x17ac2d08378813f 0x16d41b784be81e7 0x256c329865701e6 0x16e43a482710c6e) (w 0x15410281ff156a 0x161c0f3882f000e 0x53e04f89170aa6 0x82405181c90e29)) (q (w 0x194c26186350c6e 0x1c540e4820883df 0x18d431b80a304ea 0x1c54242887483fb) (w 0x195c4cd881d0392 0x7bc0fe88390cb2 0x154c2c3882f035e 0x186a0a7c14f013e)))) (q (q (q (w 0x70c3a441ef90e6 0x154c2c381e7029e 0x192a0a7c09f122e 0x1fc3ec41c38f62) (w 0x18243038239087e 0x209c29c891b0f36 0x23bc1f3804f1056 0x18d440e81c90e2a)) (q (w 0x1aac1dd83bd0cae 0x20e441a85b50e92 0x16240f285e90be2 0x27c48b858703ce) (w 0x53c2e585d30ba2 0xd1413f41e58aa6 0x18dc40e81af038e 0x79c2da83710cce))) (q (q (w 0x6bc04f89170b0e 0x172c0f284090bfe 0x1bba0e3c553029e 0x245c2d283790ca2) (w 0x154c0a78409013e 0x9e441041e5905e 0x16941bc895b03ca 0x27c48b882f038e)) (q (w 0x71e2a9814f0812 0x196431a847910e9 0x1a7c07988390e92 0x79c41781c70b3e) (w 0x172c04f89170b0e 0x256a0e3c553029e 0x1a7c079874904ee 0x245c2c381e7105e))))) (q (q (q (q (w 0x154c0a785cb013e 0x19440c140f3838e 0x16941bc418386e2 0x1d242f881831336) (w 0x20bc05182770c6a 0x27c48b858703ce 0x154c0a784090b96 0x199a0c1c0f3038e)) (q (w 0x17fa0e3c7490be2 0x16940e381af0cae 0x60c31b895b06f2 0x53c2e5840901e6) (w 0x27c48b858703ce 0x29ea04fc82f0aa6 0x1ffa079c54d1252 0x1fea0a7c4cb099a))) (q (q (w 0x60e0a788d909b6 0x71e25c83b70e15 0x22020b0c1611529 0x17bc34d41e582d6) (w 0x7fe19f886483fb 0x9c612782550605 0x1f7a13ac0ab01ed 0x56c0a0427986d2)) (q (w 0x2ac13a80ef0532 0x31c065884282b7 0x16cc1de80f6852f 0x55e25281568573) (w 0x15b20ffc33d03fd 0x79432142e385c6 0x336066829683cb 0x289a14bc6550585)))) (q (q (q (w 0x443e942c38d4a 0xda6228858c860f 0x28821c8c6a30f85 0x7e441e43998d4a) (w 0xe7e29c8a7e83f3 0x2e6a1d1c5390a75 0x14fc1be43b786e6 0xaf635182bc86fb)) (q (w 0x214a1dcc5350839 0xd9c59e43d98d62 0x10761bb852a87db 0x7da1b2c3650e69) (w 0x5e40ad41f78322 0x5e62af8b1282b7 0x215a163c6a9058d 0x14f43bf443f8aba))) (q (q (w 0x37c00480e0897f 0x38629086e481bf 0x29721ecc53307b1 0x1aac1ea44c38a72) (w 0x1aec369807287ab 0x133e0b18816898f 0x18da268c8a50e61 0x100a27dc95b0cce)) (q (w 0x15ca201c9170aa6 0xf8c1e845098a9a 0xa42bd84b08a57 0x154111820c8053) (w 0x159c08e44b18b8a 0x15942b386188a67 0x14f602a86b68a77 0x172c2e480550411))))))) (q (q (q (q (q (q (w 0x15b642d859a8a7f 0x17fa2bdc3e31215 0x1a622c0c5cb0812 0xf242e045b3866e) (w 0x7be2fb81ee8b6b 0x18a220bc41700c9 0x198415d45b988d2 0x440ce45f38bee)) (q (w 0x190e2b1800b001e 0x19920cbc011032d 0x84c37e464b8942 0x196637587128427) (w 0x19c2333c4a50379 0x120456b469f8b16 0x3f407d86c28da7 0x3f633685ce81f7))) (q (q (w 0x1a5a336c70f0e59 0x196c33c46618cc2 0x1bae1dd867c8dcb 0xe4225fc469097d) (w 0x20ca1c8c6a31552 0x1fca04fc837013e 0x2c3d94713869a 0x1c9e4728011001e)) (q (w 0x1cc6008800b0331 0x44007800b1095 0x1a3c30c473591a6 0x16ac33e468f8cee) (w 0x17d440d861a8e73 0xde239ec65b06f2 0x1cf434b85f50dca 0x19a40ac867d0b52)))) (q (q (q (w 0x1a5c308867682b3 0x12fe2a684be8cef 0x2e0233bc67702b1 0x4bc33b46e58b3e) (w 0x4be0ac8739067e 0xcbc0acc33f14c1 0x1a3a33bc12f0656 0x4bc33b82570b56)) (q (w 0x95e3398696825f 0xbc417585f702b1 0xbac0ac4677825e 0xaea0acc12f05e2) (w 0x94409786190ce6 0x4be33b8159065e 0x1fda0acc6ad16d5 0x5bc00942f189b6))) (q (q (w 0x3c008800b0eea 0x1a3e07f880a8cef 0x3c008800b0e99 0x4437d473991c6) (w 0x1cf622a861c8df7 0xaca3a1c3b511fd 0x99c25e474d8186 0x32406881988ebf)) (q (w 0x291c32e89a48eff 0x15a42b286748f57 0x1f4e0f4825e8f87 0x296a3f9c00d04fd) (w 0x8a404047fb85aa 0x142c3a347ff845e 0x205e219842a901f 0x1ec240ec3131429))))) (q (q (q (q (w 0x142c39648258e1e 0x2094324482d8a1e 0xfa42e8428d851a 0x203e287880e904b) (w 0x6fa3cec1c90f39 0x22c137401d803a 0x20de02c8140837f 0x16f22f2c4010bc9)) (q (w 0x14142a4483d8f1e 0xef61de80829097 0x11ca429c3e50859 0x7043e24473892a) (w 0x178a3e2c5530383 0x88c3be45e38dd2 0x5ac55e46e990d2 0xeac2b8477d8a6a))) (q (q (w 0x18ec4ad848a90af 0x1a94224884a90b7 0x4460888a1e9097 0x1a82432c40f0855) (w 0xd5c38f86a1805e 0x21d605f86b490e7 0x2d3243fc5a30f81 0x22062fb869b15e2)) (q (w 0x20a336c4410cd9 0x1acc55e48898066 0x1acc488488f805e 0xbc55148d3805e) (w 0x238631e89fc91b3 0x1672471c64f0d31 0xeb62b98577075a 0x11c22b9c0b910e9)))) (q (q (q (w 0x17d41bc44718e6e 0x1cde32d80468b3b 0x18aa43ac5530c05 0x1ddc0d081b50c82) (w 0x1dde4c88698836b 0x1a62472c0a304fd 0xec42cd48ef8caa 0x85c10e860b0c12)) (q (w 0x18262f4861a8763 0x70e36284990385 0xf423bec6b30ef9 0x177c479c5d100a2) (w 0x1d6426e45df87c6 0x8a42e744dd8dda 0x17e45c54759843e 0x21e22fcc61b0c3a))) (q (q (w 0x240e2fc887988ae 0x241e14e82990d2d 0x2862484c54d0c5d 0x116430e490d88b2) (w 0x19741e545a18b42 0x9be48f826e9223 0x244e47e850511bd 0x245618f83230605)) (q (w 0x41e35d86d7020d 0xd8e1b183670969 0x9be0c9808f04dd 0xb4411fc23f06b1) (w 0xc6e32c831a9233 0x19660378071020d 0x247e1bc85af0cf9 0x2486116822510d1)))))) (q (q (q (q (q (w 0x11542d582590c39 0x279c09987f4924b 0x279c16c87f88267 0x1cc6007873085b3) (w 0x24a632e82ed0cf1 0x1bea3cfc79f0c19 0xfa42e746fb91d6 0xf643d1871891d7)) (q (w 0x10ec02683d88f47 0x1e861e487a0809b 0x1436288850d0e59 0xd5439683110d89) (w 0x24ae35988b48a23 0x20e440f82d51579 0x24d62cf867c9267 0x1a1434483fd1611))) (q (q (w 0x250617686428d13 0x2dac3ae83f509d5 0x51a4a3c5031546 0x2074416494f80ba) (w 0x2566019807c92af 0x253a4b3c05f0285 0x2ac076494f866a 0x2ac199814492df)) (q (w 0x168e2d1861c92ff 0x260e2f883350f95 0x266612c85ad0e79 0x4124cdc05900f9) (w 0x41604886bb0dae 0x1aee0b881770fad 0x116275804509d1 0x1b5e17686530cf1)))) (q (q (q (w 0x15da4d1c4a701dd 0xccc26845778702 0x42c3d949a9866a 0xce411581429357) (w 0x18dc051875a8457 0x36c38440a38c6a 0x247e20e891e935b 0x2032232c4650e45)) (q (w 0x17d4384472382c6 0xe7e283839e935f 0x7ac4d9c21f0e61 0x26de19785f2936b) (w 0x216e183801110b5 0x229c455869f115d 0x58c0b487d69373 0x133e267883a8faf))) (q (q (w 0x160e3eb85830fb1 0x1f5e0b581650ff1 0x26f60b581750fe1 0x1fbe0b281630fdd) (w 0x1fbc3f8816d1005 0x1fdc26d88ae82db 0x5a40b987f08fdf 0x1f640b287d482e7)) (q (w 0x93c1b0417382e6 0xc1c4914185830a 0x1fc60d789b68fab 0x15a29fc5e90a7d) (w 0xcb40c249b7880e 0x27062068524830b 0x65e007800b032d 0x228226ac32f09a9))))) (q (q (q (q (w 0xc450849c58f7a 0x1e7e2c5879e938f 0x2aaa161c4490585 0x133444f49cb8baa) (w 0x8bc20b44cd8fee 0x105e19389a8845f 0x1fc2211c5390845 0x14bc42547f1825e)) (q (w 0x15b62ae856c8a5f 0x1bf22f9c1af0be5 0x64410946fd8322 0x178e2af85e28427) (w 0x26ea2f2c55f0bc9 0x14d425d484b8a76 0x67e0cf83b08977 0x240a1d8c1b10bf1))) (q (q (w 0x6c444045358362 0x206629c88188bf3 0x1fea026c6b10099 0x1a9442f47fb8d5e) (w 0x14d6129853490bf 0x1122fcc3350bf1 0xdc422e40458a72 0x14e6111873088bb)) (q (w 0x227a1b1c3631191 0x1401e48818996 0x232626588da807b 0xfea46dc3490001) (w 0x120427943fb82f2 0x159c18386369207 0x26a626a86970c86 0x235e47c84cb11ad)))) (q (q (q (w 0x26ee44e806d0fc1 0x208a2c0c1990b01 0x1fda3ebc7d7137a 0x18e24eac89902ea) (w 0xaf438744a5894a 0x278602a842c93bf 0xde241bc181106d 0x424c2c38f130a)) (q (w 0x2d344a781450666 0x279e05380310066 0x3a391c7231045 0x6044a749eb8062) (w 0x2096102882493db 0x200a4fbc1810281 0x1c8e391817102d6 0x200e459816b104d))) (q (q (w 0x27e645e816b1061 0x25f64be816b0e29 0x27ee0c981950c5d 0x8fa484c4691211) (w 0x8842f9423f85ba 0x10ba29fc53f13ea 0xd41df49ff808e 0x144c40640358b5a)) (q (w 0xd3400043bf918e 0x280614c83368b5b 0x1492502c4551261 0x5bc3f14a0792aa) (w 0x22ea0b7c6bb101a 0x119235dc82f02d6 0x1154429446588da 0x16ce3d485b288db)))))))) (q (q (q (q (q (q (q (w 0x9ee13d84850c75 0x15a406c3df09e5 0x159c30b40578226 0x67434145658aca) (w 0x1261cd804901ae 0x28fa1cdc80d14cd 0x6942c046678cce 0x89c0324581833a)) (q (w 0x23fa113c07d0106 0xfc421846cb8d96 0xb6616c8884901b 0x20ca429c02f1265) (w 0x209e41588270986 0x22da499c16b117d 0x20ca45bc82b02d6 0x158c2994a099266))) (q (q (w 0x158e01785ac8a67 0x16b61b783710a49 0x236a505c6530389 0x104c50348db805e) (w 0x1c2a503c3050aa6 0x103441f4a11893e 0x29dc52089c0907f 0x284e19f80009383)) (q (w 0x104c51a4a15805e 0x10ec0624a17881a 0x6e415940c5805e 0x26c3e342d785ae) (w 0x28663e18a3e8f8f 0x286e33a85790c69 0x130a2fdc5fb1069 0xe5c4a247638ec6)))) (q (q (q (w 0x287e017891a928b 0x12f420c809b0c75 0x288612685a08833 0x289e05380c901dd) (w 0xd341bc834b0c8d 0x2da42b3841309c6 0x2bc21a5c3050aa6 0x138c29346478bd2)) (q (w 0x28b618285530826 0x9d236cc36f0db1 0x79c3c083070066 0x18dc0f287d7122e) (w 0xe542c385f10d1a 0x57c18285530696 0x1acc46041e786e6 0x10541bc434b8d62))) (q (q (w 0xdce2f485330bba 0x105636c8a2d142d 0x1382299c02f1579 0x272c261878d0c7a) (w 0x138601783c91546 0x12922eec3451141 0xbc5b544a5893e 0xfc03581048f03)) (q (w 0x1d9c4b984e71032 0xbc1e4843d0a92 0xfb4080881880d7 0x134c26b835d086a) (w 0xbc1dc8b6b0986 0x4144e088ae820b 0x13fc256834d1042 0x228c4528a470c42))))) (q (q (q (q (w 0x2082082c8a91132 0x2264082816b069a 0x4162ee8345113a 0x10f6129825909a1) (w 0x41601781050001 0x1aa1f6c4d307d9 0x9343f0817700da 0x22643548525107e)) (q (w 0x2274454889b1162 0x14a409484ff108a 0xd14082855512aa 0x21c2035c02f0002) (w 0x284c03588a1068a 0x7242c3406b805e 0x1a9427041058742 0x22ac44e88a909fe))) (q (q (w 0x1b5403583451162 0x1ac43885dd00d7 0x104c203820280d7 0xe861ec88aa8407) (w 0x2084118816b107e 0x104c27f834d0b9e 0x226444e8001080e 0x149448d8767005e)) (q (w 0x16b40358a071422 0x1b52209c02f148e 0x284429284130406 0x285403585ad140e) (w 0x152421a83ec80d7 0x2445a5882102d6 0x1d9c1ae84d71032 0x246c3e882f108c2)))) (q (q (q (w 0x13fc25688af0986 0x226444e88a91146 0x22aa101c02f12ee 0x25cc3b383d9038a) (w 0xbc61a68821073e 0xe7e45485550ec5 0x202c0b882f10001 0x193c44c88a109fe)) (q (w 0x3045a642f1805e 0x80c327839f05e2 0x1ac31084ff12ee 0x22a444e88a1114a) (w 0x1c7c28840c1942a 0x8f412084d309ae 0x162c1ec804d0ee6 0x13fc1f984151156))) (q (q (w 0x228c44e8845114a 0x5c445786ad1136 0x1ac51688a71016 0x80c50885268407) (w 0x30403586d9145a 0x22bc441889905aa 0x22ac2c487a28407 0xb3c2e981e7122e)) (q (w 0x227427f8305072a 0x79e03588a5169a 0x191c1a78249082d 0xa3c18d42cf86e6) (w 0x1c7c3db83551372 0x1dcc3b5823d0482 0x22ac2c583d9009a 0x1a04410816b059e)))))) (q (q (q (q (q (w 0x1ab4451889d108a 0x22bc441889905aa 0x13fc2b188a70252 0x148c4528b4d0a42) (w 0x30410181e700d6 0x39c0a0404d942a 0x1c74185860883cf 0xc3c19b8355044a)) (q (w 0xb2c2f487cb120e 0x202c0b886f11432 0x226432784ff0db2 0x22aa101c02f12ee) (w 0x16a42e989d50f46 0x19d448382ed0b12 0x260c52986430de2 0x229427f8203169a))) (q (q (w 0x80e43a86030c9e 0x4bc32786d91431 0x1bc417589a8859f 0xb3c5a6833114a6) (w 0x13432788750406 0x1ac452889d0182 0x1ae01787fa809b 0x2060c34510d9)) (q (w 0x6017804d068a 0x207a026c16b1071 0xbc15b420382d6 0xb3e32187d4856f) (w 0xaca000c8db0001 0x1c7c38883590b1e 0x556017815485d7 0x13a2178c02f09d5)))) (q (q (q (w 0xbc2734305805e 0xdce01785488617 0x13b21cfc02f0969 0xbc36743ed805e) (w 0x10560178ad48827 0x1f4225ac02f1301 0xbc53d44e1805e 0x10e017804289cf)) (q (w 0x1b32274c02f16a9 0xbc5a244eb805e 0x14460178b7a89db 0x3ca292c02f10f5) (w 0xbc51e40f3805e 0x58601781608a4f 0xe42294c02f1555 0xbc0ac4391805e))) (q (q (w 0x1526017885e82b3 0x272a2c7c02f128d 0xbc1b145ad805e 0xbe017879e86c7) (w 0x196c2eec9630d29 0x10de4c684368d53 0x106020865310b5 0x10de3278965086d)) (q (w 0x1d044aa8a290ea5 0xe7a366c3c1120a 0x343e446cf8dc2 0x1b7c3ae83048db3) (w 0xe9c36c83f0860b 0x5521d3c42f085a 0x261c1b946d98d1e 0x24d414e864a8dbf))))) (q (q (q (q (w 0x1640a146e1838a 0xdcc200860a8e3b 0x100622087670f36 0x19f433c85a90dfd) (w 0x10d428183728dff 0x1d8e32d81c48ea7 0x8a6384822914e9 0x50a0f0c1e10ad9)) (q (w 0xada2b6c0590216 0x1b342ab476b88d2 0x116422b87cc8d9b 0x1e8e14c86988f3f) (w 0x19e23dbc65d0cf2 0x136441c47c9920e 0x1fc027822e89b3 0x1acc3b0407f885a))) (q (q (w 0x1f4612386d4845f 0x19e42d587ab045e 0x1eac11747d58cfa 0x16a43fdc5f70cea) (w 0x8ba40cca4706d2 0x20641bc85f5120e 0x1f543e18a4703d2 0x201434e4839934a)) (q (w 0x185c33988390a32 0x7a440c83790bea 0x1f543e18047148e 0x16a42ce4673934a) (w 0x11c339861d0c36 0xd2c52389a50f86 0x146421289c88b3b 0x127c34b822f0972)))) (q (q (q (w 0x29542f489fd120e 0x2694523865b0cf2 0x2d2c1a746738696 0xafc01482f7046e) (w 0x19d424f84bd0972 0x8bc1108225064a 0x196c52a86790532 0x17dc34a8a47134a)) (q (w 0x19e452a8299045e 0x16741a589a50cb6 0x127c34c42f7948e 0x1a7652389a50cb6) (w 0x26441178929074d 0x1a6415d860f068e 0x295452389770d2e 0x12f456b82bf0cea))) (q (q (w 0x19e433982f70d3a 0xd2c4d2865b0ec6 0x16741b8837706ea 0x6c411742bb948e) (w 0x8ba0d6c1b3035a 0x291c1908697064a 0x18545ba80468367 0x8341a2820a857f)) (q (w 0xafa105c21f13c2 0x98210fca47035a 0x2694105821f0462 0x295411087308417) (w 0x2572130c6790532 0x14f215fca470cb6 0x6ca17bc20d000e 0x258c0d9c6190b56))))))) (q (q (q (q (q (q (w 0x196c15d82bf05ee 0x82c29d80470ec6 0xafe4d2834b148e 0xf1a17bc6b31179) (w 0xd2c30d89e10bea 0x82e523820b057e 0x295433c82990e61 0xc864ae82bf8d2e)) (q (w 0xc821e3c3691259 0x17a44d283c70cb6 0x82e1058a470696 0x82c29d821f0ac9) (w 0x19d2105c9a50696 0x1acc45f421f8c2a 0x196c0d989768643 0xde432d821f148e))) (q (q (w 0x6b42288a47089a 0xde432d8963134a 0x26940d68451089a 0x16a457541b3948e) (w 0x186c53a861d0bea 0xa64117421f8c12 0x11365238519078f 0x95e10f861104ad)) (q (w 0x113412b87fb0c2d 0x6cc0698a470576 0x16a405e453d934a 0x184433e40bd86d2) (w 0x283428c822e8b3b 0x101c339ca470d36 0x16ac56989f507e2 0x1c2430b842d0aae)))) (q (q (q (w 0x14f4378859d06d2 0xaec52381b3043e 0x6ce1a5820b134a 0x295433c87a9078d) (w 0x291c32d85170d32 0x1f0c05e89908417 0x87e069867c817b 0xf5c1bc85a91032)) (q (w 0x11c05e84370f4a 0xd2c10587c3148e 0xf1e35988c28417 0xaec4d2820b0365) (w 0x2694069844c8367 0x8bc3d586990cf2 0xd2c49286730bee 0x82e52381b3134a))) (q (q (w 0xaee0d984550695 0x94c11787ab0f91 0x249415d8a470c36 0x101e4d281b30696) (w 0x24a4173861100fd 0x1a34117842f0cea 0x20645a684070bee 0x6b415d820b148e)) (q (w 0x26940d9834b124a 0x1fc35988b280ff 0x4ce09982d88367 0xc2a022c0710089) (w 0xe0423489050f76 0xaee0e386748417 0x122216cc7d115e1 0x4fc4bb42e7874a))))) (q (q (q (q (w 0xde4117849f027f 0xd2c52385a90b56 0xe7a1d2c9a5035a 0x1d744c783ed02a6) (w 0xe041d1873f0e82 0x167c39d44078792 0x113635987e2886f 0x17a42e781f9057d)) (q (w 0x2c142c486cc83f3 0x1d8c32d87c103f2 0x18d410583c683f3 0x7e419085550792) (w 0x1d8c24f82f70702 0x10cc20688790cb6 0x6b44d2807f148e 0x13fc1a5824d12f2))) (q (q (w 0x18d425f83c683f3 0xc842aa8379093e 0xbdc2c485a90d1a 0x187441f861b0c12) (w 0x291c27f81f914ea 0x9344bc81ad134a 0x4fc11741f98696 0x187430d85ab0bee)) (q (w 0x4fe4d2834b148e 0x11842348635078d 0xbdc1908555080e 0x21e432d876313fa) (w 0x9340fc813f0866 0x25e403686d5089a 0xd2c52381ad12e2 0x21e209fc9a50ac6)))) (q (q (q (w 0x26940d68a470d52 0x17d41d241f98696 0x187430d81c70bee 0xd2c03f8a4714ea) (w 0x1d8c508420b934a 0x82c22c887903f2 0x1b436a844d049a 0x291c0d689711256)) (q (w 0x26942b1834b00fe 0x196c4b1413f827e 0x12843d186fe83f3 0x17dc5a08379045e) (w 0x187430d85a90b56 0x93417281ad00fe 0x25c436a806d089a 0xd2c2b189a5027e))) (q (q (w 0x7e443c407f948e 0x11340d6807f0f3e 0x269409f897100da 0x1fe523834b0ac6) (w 0x21e4105c5a90c39 0x93403f85171322 0x25c403686d5089a 0xd2c523813f035a)) (q (w 0x2bb203fc9a50ac6 0x25b42a7413f8bee 0x6b62d589a115c6 0x21b203fc07f0365) (w 0x1cd42fb8869048e 0x6ce0e2865d035a 0x2c2fa8385119d 0x1c243218011001e)))))) (q (q (q (q (q (w 0x19740d980470452 0x7143b181ad0ad2 0x6ce50f86dc835b 0x2984126801302ee) (w 0x44007800b0ec2 0x17dc16580d30cba 0x185c33e86750472 0x4e2b2807f0c3a)) (q (w 0x1e342b882a30b75 0x153425a88d91452 0x1c9c39c89230df6 0x17dc2f48643060e) (w 0x16242b2807f0ba6 0x1d42069c0130b56 0x162403f84b51452 0xc1c49186fb0a9a))) (q (q (w 0x1ce44fa87b30c86 0x44007800b0e62 0x4c2d585650c86 0x1a6c32d810c845f) (w 0x4c2d485650d2e 0x34e069822f0a32 0x2f424f8563074d 0x19e417082990d32)) (q (w 0x16a42fa83790cba 0x34c49485e90aca 0x95c4e789070026 0x197433c82990eee) (w 0x159400985a901a6 0x2f6234839e8027 0x1e02009c1ad0025 0x115421981e500fe)))) (q (q (q (w 0x7e402340d38026 0x1b64450410d9036 0x7e614c8678835b 0x8be2ee85690e6d) (w 0x4c069825789fe 0x5dc11c86de81a7 0x1f9429d84ff061e 0x1fc45d898d132e)) (q (w 0x16ac427867e8547 0x2d3433b8780857f 0xa8c22881f900fe 0x1a4415f843308aa) (w 0x5bc3c041f98d26 0x115403f81f9066a 0x114408641f98866 0x7e421984550546))) (q (q (w 0x7e62f4881a821b 0x43612b810d045d 0x4a117c0071019 0x101408e4013821a) (w 0x30444e410d8b92 0xed42bf40138026 0x1b244a640c18e76 0xe7a08ec4e70366)) (q (w 0x98c46c42578eaa 0x6440ca85c084c7 0xfb4210839e8547 0xb8622a861a857f) (w 0x20a217bc02b0105 0xc1e0b5889f068e 0xc1c45a833b113d 0x2260158088860f))))) (q (q (q (q (w 0xc8602f84570109 0x2ac21a5c78f09cd 0xe962ea86a5143e 0x1afa1d3c44906e5) (w 0xabc15982850116 0x8f438f871106aa 0x22e0d986a10482 0x24421e3c2850d7d)) (q (w 0x90c1614407835e 0x77e0ef85988587 0x21ba210c74509c1 0x1cb2226c89f068a) (w 0xe8a22bc4c50992 0x144c3c043a38842 0x18fc29444898d4e 0x13cc43b84f6897f))) (q (q (w 0x14f603f88d88a53 0x22621a5c34b0b81 0x13822b4c8af05aa 0x171410645998d4a) (w 0xa411b89e10446 0x1cf4170842d085e 0x83622a8349049a 0x88e1f382050ba1)) (q (w 0x11c4c889e913f9 0xf8c479445188a2 0x102e202840a8b3b 0x1ea2e2c18110b1) (w 0x191c0fc402d805a 0x43c0a045dd8c12 0x18460c380848c13 0x2f232ec6c308ad)))) (q (q (q (w 0x128424740bd8702 0x19de1f085ce8ce7 0x1c8c0f281130e39 0x1ec0f2467f82be) (w 0x290429a469d82be 0x1aa61ba880c8d4f 0x16c2359c9370861 0x24ec21745b18a36)) (q (w 0xdc432d87768d9b 0xdc423b86228db3 0x1b7e2d5861c8dbb 0x14e237dc24d0da9) (w 0xbbc1b045398ace 0x193c31a456784aa 0x4e09780128c6b 0xb020c3c1870acd))) (q (q (w 0x5ec2b642c18a36 0xe9e35883a682f7 0xe6a28dc3770db1 0x1ac4200439b934e) (w 0x8fe357823e8803 0x17f21bbc3770db9 0x159451a45678aca 0x15b63e186048acb)) (q (w 0x28422fec9971035 0x15740ef460586e2 0x16b635285ac83bf 0xd2017c6ab005d) (w 0x17d434d403586e2 0xd9e1b384648d4b 0x199a0dec7c30379 0x1ab406244658f86))))))))) (q (q (q (q (q (q (q (q (w 0xd4403f8356818b 0x9863e182608ccf 0xd225fc6a3097d 0xba4005403588b2) (w 0x1a9c3b246a385de 0x2d32353c86914ea 0x273a355c0011216 0xd7c21646ad9276)) (q (w 0x18c425c435f9216 0x13e4386880a8d5f 0x1ac626f84ff0a26 0x18e21f5c40507d5) (w 0x194450d44058f8e 0x1b761a288a88db3 0x43430d89b50c2d 0x52a086c4090bd6))) (q (q (w 0x12e09381230096 0x822091c22b0289 0x9f431d42098fe6 0x134462422b890a) (w 0x9f62b48882809b 0x224c46082d511f1 0x1c260868b048ad3 0x8b6471822d0ef1)) (q (w 0x1f6239ac2cd0e1d 0x289a39bc8350486 0x62c07a473b8302 0x29606480a48e7f) (w 0xc6640583191161 0x5121fbc65707ed 0xfd41b2404b8096 0x172429c85d0828b)))) (q (q (q (w 0x14e621d88aa86cb 0xd962a98ae306c9 0x1b7a32bc33f03c9 0x194c09246df8492) (w 0x2640ce863a824b 0xfa425e84f704ce 0xfa6481848115ae 0x5f6015817d01dd)) (q (w 0x1a2c163821b0d79 0x7761ab835503ba 0xde2098c3af0261 0x227a1abcb4d0d4a) (w 0x1822329c4cb0da6 0x1cdc4394609814e 0x22f434f88c48d4b 0x287c3da81b31182))) (q (q (w 0x262c2b2469f80fe 0x175437c45658c2e 0x3d414d80ee8df3 0x1a3e34788a08537) (w 0x2952182c30502a9 0x92443f47378c9e 0x1fc35288228e83 0x1d46264850c8d4b)) (q (w 0x5dc3f5476586e6 0xede31083b68eef 0xfd61fa83fd0b75 0xff6434840f14e9) (w 0x1cdc3e18299059d 0x12f2167c8e30de2 0x1d7c4ad473788f2 0x1484477475f88f2))))) (q (q (q (q (w 0x1e3e4ce80008ef3 0x19e2086cb6d0219 0x153445340a38146 0x1f74448479f9152) (w 0x8b611682ce8f47 0xb3e2f48b371609 0x5720fcc1f912bd 0x16e446a47a58196)) (q (w 0x15842ad88dd11d2 0xbe01789f88ab7 0xde22dcc16b1069 0x1eae37586790952) (w 0x28c23d9c4a301dd 0x11544f247bb8356 0xb7433783fa8f87 0x154431c42db85b6))) (q (q (w 0x1abc3ca43fb8396 0x1844c48379076a 0x29040e289a106f2 0x1862cf853b07fa) (w 0x15460cb86430a61 0x43c78a4d008d 0x12f420286788cdf 0xde4357c4790ca2)) (q (w 0x87e2d5821e8f1f 0x16ae1b884790e15 0x36406a811b0339 0x3562408a4914b2) (w 0x19ea06cc9750615 0x3542944405880a 0x4206ac4810afa 0x12e23e3c329065a)))) (q (q (q (w 0x10623e4c3790db2 0x8aa3eac4b90af2 0x1f5625c87d50af2 0x6440ca85b510a9) (w 0x1f661a288ac8323 0x1f7619285f70d35 0x404275808d07d9 0x21f23f1c4e106ba)) (q (w 0x10ec24447d98fb2 0xa9617682a48fcb 0xafe23580bb057d 0xbb6114859f0181) (w 0x156218805507fd 0x14ca1ffc59f0dd1 0x1d1a235c81d05aa 0x111c22181a109a6))) (q (q (w 0x1c5c15e823f0476 0x248419c423b943e 0x111e31f83a4847f 0x2c6a210c4210845) (w 0x93439e44238942 0x1ba63c587d88a67 0x13242a383c31209 0x1d543a28381073e)) (q (w 0x140c4ca439f89c2 0x1c4c4de43c38a02 0x24ec4cf83788a03 0x180e30187d88e27) (w 0x20ca2b7c56f0fb1 0x17f430d473d8682 0x1f623c5c36f0bea 0x2bc42fe463b8c76)))))) (q (q (q (q (q (w 0x270c48f45fd8c36 0x1fe50a807e8fd7 0x1fce1148a0b0aa1 0x1d4603880fb0ea1) (w 0xafa280c5010ff1 0x2a3c45342bf8202 0x154c09247f99156 0x120624087d88ff7)) (q (w 0x1f6213bc2770fb1 0x18e43ec46378c6e 0x154e2a987d88c73 0x1f62332c6210cc9) (w 0x18842a7480592a2 0x18c631887d88a9f 0xa021acc07f06b1 0x188424742818c42))) (q (q (w 0x193e32787d8891f 0x19c232ac6550fb1 0x11e43ec467180fe 0x11f623e87d888f3) (w 0x123223fc47f0fb1 0x1884248448d8c42 0x121e24387d88923 0x182a242c4850fb1)) (q (w 0x1fc303460b80fe 0x1a1603f86848c0f 0x1a1a345c07f0d15 0x1fc1b9468780fe) (w 0x194632887d886e7 0x18321aac07f06a9 0x28943ec460d80fe 0x20663108a0e901b)))) (q (q (q (w 0x27722abc6210aad 0x1fc209481b8c42 0x105603f84148827 0x2d6a2f0c5e10fb1) (w 0x138c3ec48398c42 0x20fe48b87d889c7 0x1f62427c07f143d 0x1fc35040e181c2)) (q (w 0x12d603f84b48d43 0x138242ac07f11b1 0x1fc27344e180fe 0x130e03f84c289cf) (w 0x13aa14bc2970fb1 0x18845ca44eb80fe 0x216e55a87d890b3 0xdaa42fc62116b9))) (q (q (w 0x23fc3ec436b80fe 0x118e310846290db 0x1f6214ac2950fb1 0x1bbc3ec457d8afa) (w 0x6f631081bc8ddf 0x55a2b6c6210ad9 0x1fc07941578c42 0x149e03f852681e7)) (q (w 0x1f62437c9230fb1 0x100c3ec44fb89f6 0x1b4e36987d88807 0x12ea3c0c07f0f01) (w 0x18842f944bb80fe 0x1f2e3e587d88be7 0x19822cac5950fb1 0x1ee43ec46618c42))))) (q (q (q (q (w 0x1d0e3a187d88f73 0x1f62438ca490fb1 0x21d43ec46f18de2 0x67e03f819e90e7) (w 0x1f620edc1db0fb1 0x1fc42947c58f8a 0x1a2603f868890a7 0x24622c7c07f0b1d)) (q (w 0x1fc4dc487580fe 0x1fc631087f090ef 0x14fa13dc27b0fb1 0x1884160453f8c42) (w 0x600087d88583 0x1f6220cc4190fb1 0x1fc175487b9206 0x1b2e36587d885d7))) (q (q (w 0x209a15bc07f056d 0x1884232482780fe 0x1b8631086e088cb 0x1daa3a9c07f0ea5) (w 0x1fc0d9476b80fe 0xb9e31082e68367 0x1f62020c0410fb1 0x26843ec46358c6a)) (q (w 0x192e310864a90fb 0x1f62045c07f0115 0x1fc08e47918f22 0x22b603f891c823b) (w 0xe8a1a5c07f0695 0x1a9c3ec43a380fe 0x16c631085b08d4f 0x19ca131c07f04c5)))) (q (q (q (w 0x1aac3ec46738c42 0x1b6636c87d88d57 0x1f62459c9d90fb1 0xd943ec43e987d2) (w 0xfde1fb87d886cb 0x1f62092c1250fb1 0x1fc3b246538ca6 0x8ae11587d88ecb)) (q (w 0x1f620eec07f03b9 0x3543ec466f8cde 0x1de63bc87d881ab 0x1f621fdc3fb0fb1) (w 0x18842ad47c98f92 0x101620287d88ab7 0x1f62116c22d0fb1 0x1d7c3ec46218d5e))) (q (q (w 0x1cde39b87d88d5f 0x1f62030c0610fb1 0x16ac3ec40a38146 0x1d7e3ea87d88b57) (w 0x11aa3eac07f0fc5 0x1fc11d446b80fe 0x129625287d88477 0xe7a210c07f0841)) (q (w 0x1e3c3ec407f80fe 0x4ae09587d8873f 0x1f623c7c7f30fb1 0x1fec3ec46d78dae) (w 0x1f8e169888e8fb3 0x1536273854d1079 0x229a3f9c4cb11bd 0x14223fdc8a901e6))))))) (q (q (q (q (q (q (w 0x1114336483d8b16 0x204c0b188328cdb 0x58c0b8837e9027 0x22ee0b8888e916b) (w 0xdfa0ffc1ff1109 0xdfe3fa816502ea 0x1cec30f89451085 0x210a39dc033019e)) (q (w 0x187e30f85c5014e 0x19d4375869103cd 0x1f41dd84cb112a 0x42430f80cd00b2) (w 0x2d3439d844d0066 0x4e42e241e7911a 0x2d340f387a50196 0x16406640cb911a))) (q (q (w 0x7fa09cc15d00fa 0x1f7c06581e78406 0xdfc45a88090706 0x19f444540cb82be) (w 0x97c3e980cf03d6 0xd041a6894f02ba 0x7ae44680ad10f2 0xd3425787d301e9)) (q (w 0x21e40f5810b019a 0x7ae1a0888d015a 0x33418181e901d9 0x52c0bd8333066a) (w 0x5f20a5c07b03d6 0x3340ae8109026e 0x5f20a5c14b00b2 0x1640848137019a)))) (q (q (q (w 0x52e0a5807d0272 0x4244a7897f0605 0x79c0a5802b0062 0x2022065c0cb02be) (w 0x32e065814b916a 0x1fd41a081751109 0x59440f41758196 0x32e06587f502ea)) (q (w 0x32c3ef8169103d 0x5dc44241758682 0x32e06587df02ea 0x3c20bac84f0e2d) (w 0x3340f34177894e 0x2212076c15f01da 0x4dc13881390406 0x20c02c80ed0156))) (q (q (w 0x3b60a5815f00fa 0x210c44287a50405 0x4f409b80a706c2 0x3dc0a5805902be) (w 0x3da03bc07702be 0xd1c19c413982be 0x1eac445417d844a 0x51c0ae840d019e)) (q (w 0x7ae0a5815f111a 0x7ac08580cd01e9 0x9c4442820302fa 0x1dc03d81390156) (w 0x52c065815f01da 0x1f443c87d280ef 0x1e9442140ed80f6 0x33407780a7026e))))) (q (q (q (q (w 0x80c0a5805902be 0x52c02e82e3110a 0x89419c413780ee 0x1ec1a3815b13ee) (w 0xd4410180cd0216 0x4dc0a580cb02be 0x1ea073c07701ce 0x57c174810b84e2)) (q (w 0x4e407388848273 0x220a03bc13700ee 0x2212073c203068e 0x1dc14d80e70216) (w 0x20203bc15f026e 0xc0c1bc8225081a 0x18e41fd82a10ca2 0x752073c1cb111a))) (q (q (w 0x1e5c07381570cf2 0x31c0bd805915ba 0x3ac07280cf019a 0x2214101810902ba) (w 0x57c446849b122a 0xc401580330296 0x20dc06640c780ee 0x57c084815d01ca)) (q (w 0x31c03b802b0296 0xe0c3ef407783ce 0x82a03bc37f00ee 0x24f435040c7849a) (w 0x39e2828780819b 0x6c44c885f705b1 0x15642b181ee81d7 0x4fc0b784f901f2)))) (q (q (q (w 0x36c43d844d065e 0x6c428c804710f2 0x3ac34d822515e2 0x1a8449e85f7052e) (w 0x1e04219858c81b7 0x17dc0d884ff1322 0x42622c890081d7 0x16a4084816f01d5)) (q (w 0x147c2fb81b11322 0x18aa075c0db0fe2 0x1e7c284888f0552 0x28a445388991152) (w 0x14d40b784b505fa 0x16243f8863d027e 0x2484110855713ea 0x1f742fb869b061e))) (q (q (w 0x3ac3d4865b01b6 0x3ac34d82250c32 0x9f445d40eb8bee 0x1fc415388991016) (w 0x17cc19a8325061e 0x205206dc0db01d6 0x1982075c8c502e2 0x17dc4a581af064a)) (q (w 0x42e3bb88c48213 0x94408584cb0899 0x4de2fb85fc8217 0x94c09b410b8216) (w 0x8945bf410b8216 0x26c0bb8182826f 0x1a5424f83fb0c72 0x5bc09b88790caa)))))) (q (q (q (q (q (w 0xc9419a832f05f2 0x6bc15381090216 0x57c2fb81b10352 0x42e26d85008213) (w 0x21e4067815f0c4d 0x1c8c09b80eb0216 0xcd40af81b102de 0x6a40d7832f05f2)) (q (w 0x11c2b240cf854e 0x1a5c000866f0caa 0x17dc0d885f30d36 0x33e06d8109019e) (w 0x1134075c4cb0099 0x42e2b181e48213 0x139a09bc4ff0f01 0x106c0094139924e))) (q (q (w 0x56e44788988297 0xd5209bc1370d29 0x57616a86710e36 0x268a0b7c4330f01) (w 0x5c625380f103da 0x76158801d055d 0xcc0af890704e9 0x209c261893282ef)) (q (w 0x9dc31c417b9006 0x1a340bd846108d2 0x22dc27f81770bd2 0xcc51383070a3e) (w 0x57c0f286bb169a 0x1dec35b41778fae 0x3400485e907e2 0x148c0198a270a3e)))) (q (q (q (w 0x241c008417b969a 0x185c1b482530572 0x26640bd890d05c2 0x1aec43c8b4d02be) (w 0x1f5c053852103ca 0x174042417782ee 0x18cc008417b84a6 0x21e4019817702f6)) (q (w 0x79435d87d7169a 0x12aa0bbc52102be 0x14ec1ab8879077a 0x420bdc33104b6) (w 0x5f607882e905de 0x29c0a08099132e 0x33c0bd817300c6 0xcf409783310196))) (q (q (w 0x57c290852302ee 0x58c4084177801a 0xcc308417b905e 0x60e12d887906f2) (w 0xb920d8c33b1015 0x58c0d841cb84b6 0xc1a0d8c1770e46 0x5f406481d58996)) (q (w 0x13640b681830152 0x5ec0e580650362 0xcf409780cb019e 0x340bb87230b06) (w 0xac07b406582be 0xbbc00740a98d46 0xcac4f5417785d2 0x1c540bb836101ee))))) (q (q (q (q (w 0xde20bec4a70152 0x5b40be88791112 0x72c12d817b00ca 0x4bc067815f0b06) (w 0x5f6391833d0196 0x186400781f101ed 0xd8434980b10656 0x58c3ba417782ee)) (q (w 0x58c015880682c7 0x33c0be816d02ee 0xcf4097825b0196 0x57c391858302f6) (w 0x57c041406580ca 0x1bec0f287d70066 0x7941bc887903ca 0x1942918521142a))) (q (q (w 0x1aec19889968197 0x1f5a032c0650196 0x26c43840cb942a 0x2ab204dc57d0ade) (w 0x9341fe40cf8a96 0x5b617e84b4825f 0x24d40e2829d0aa1 0xd520bbc249048e)) (q (w 0x95c270417b85aa 0x60e1db843682fb 0xe640d8c99310a9 0x79e2c986708397) (w 0x1e020f5c6e71149 0xf1441441ef8cda 0x36606c837283e3 0x153c531847d06f1)))) (q (q (q (w 0x161c4f989e50d66 0x14c0a141ff83d6 0x7ac4a14143809e 0x82e0c0871c8407) (w 0xdcc1df8319111d 0xa9416580e90246 0xd1413086790eb6 0x1b5433a8615046e)) (q (w 0x38c01280df03ca 0x13844b580130866 0xbcc37f40e98836 0x10c427784f101d2) (w 0x117c251881901be 0x1acc4f2848d06e2 0x236c04e80e3004e 0x115450c40e983d6))) (q (q (w 0x123440c837101d2 0x236c04e80e313ca 0x21d44ab878081d3 0x239c46087e911a6) (w 0x1a8438f85491126 0x16fc2ea88aa8443 0x8e411b834503ea 0x1e341b182a30442)) (q (w 0x2cc27088550eaa 0x7941d48433004a 0x125c09685148443 0x1e0427588d30802) (w 0x23c446684df109e 0x231c3f688fb0486 0x1b5436e82211076 0xea41dd815103ca)))))))) (q (q (q (q (q (q (q (w 0x8b41bc893b008e 0x37c05980e908fa 0x279421986b313e6 0x9c21884ef0782) (w 0x7ac46d809d01c6 0x3a646488fc81bf 0x4b636a83451295 0x4b20a8c4cb1189)) (q (w 0xc6444c40df81be 0x88626588f6825b 0x9c01281ff01bd 0x37e46d809d01c6) (w 0x236c071845f13c9 0x37c245837506e2 0x171c11b41ff813a 0x252433a80a30c2a))) (q (q (w 0x941a289e50862 0x7fc22686d5004e 0x37c248848b0942 0x28e46d809d01c6) (w 0x3620ffc027045d 0x279421884330782 0x28c0ff40d9804e 0x122c1ba88db01c6)) (q (w 0x7c2051c09d01be 0x20ac52f883b045a 0x2174476865c83e3 0x132c28181030202) (w 0xd741b1830b07da 0x5405984e10eaa 0x9c21883c103e2 0x118446d80e3089a)))) (q (q (q (w 0x37c3cb8491045a 0x124411687f3013a 0x27422680df0f2e 0x1fcc52f80e883e3) (w 0x1ba40f88a19089a 0x118421883c107e2 0x12440138025000e 0x122c250837506e2)) (q (w 0x38c06f80a30f86 0x1b32013c8db013a 0x7ac0138479096e 0xf9c37388468147) (w 0x27406fc0d10862 0x3620f8c027096e 0x170c09b40d98a0a 0x18f434f41378c62))) (q (q (w 0x8e43dd827f0c6e 0x4aa099c133046e 0x7cc39885950526 0x1eb409984b10462) (w 0x21f419f82fb026e 0x11e44e780470866 0x1414450412b83d6 0x4ac099c7811162)) (q (w 0x1ba401080a302e6 0xeec2198431004a 0x11e425b86b306f2 0x1b541a28027139e) (w 0x27446d81f101ba 0x1a3c25d40a383d6 0x63429b86631042 0x2cc1a28127067e))))) (q (q (q (q (w 0x27f406e800702e6 0x273436a809d0ce6 0x236c06e89cf0866 0x127c2518375013a) (w 0x9c25b80a31072 0x9c25b809d01be 0x1e6c49f860681bf 0x1e6442785d30b16)) (q (w 0x27f420e87710b96 0xc3c2094127833a 0x174418685d30782 0xc1407c88470b96) (w 0x1ce4093897b0a0a 0x6940d38049109a 0x1c540d1819d04ce 0x118405980d10efe))) (q (q (w 0x20e424f809d0ce6 0x12601384b70146 0x1b9c45880d91141 0x27446d804901ba) (w 0x170c34a40d988c2 0x1fba093c41d0d06 0x36409386d5068a 0x3744e784550862)) (q (w 0x27433988db0092 0x12dc0518839093e 0x1260e780df004e 0x1a641ad8331100d) (w 0x3743eb802109aa 0x1ccc4be402182be 0x84068871502c6 0x3442eb85808043)))) (q (q (q (w 0x127c06f80490042 0x28c33984b71072 0x32c04e88db004e 0x9c25b89f10092) (w 0x8601384b713e6 0xf2024c92f004d 0x18bc01f8287011e 0x1e8c00a84eb0a4e)) (q (w 0x2104443884300ee 0x226a01ec4b505fa 0x8540fb8077868a 0xe9a051c5c10b76) (w 0x23d408386c30a1a 0x9ac05188cb0fce 0x149c31785610326 0x12d417e884f0ece))) (q (q (w 0x1e7a051c8550f1a 0x13ac01f80a3068a 0x2cc00a80d102e6 0x8da00ac54f0d06) (w 0x68c0d2833f04ca 0x1b5401e80150332 0x137c04e84610166 0xf5c1bc83a90782)) (q (w 0xf940e7868308ee 0x236c010854f0092 0x27fc0f580270902 0x7ac0138477096e) (w 0x9c23b84b70d9a 0x2c6c41d401583d6 0x149c2dd863d0bf6 0x21544d8878d0726)))))) (q (q (q (q (q (w 0x5441987151062 0xf941bc81cf0d06 0x1241e084ef07ae 0x118424084770a9e) (w 0x7ac0108027013a 0xf63738820802b 0x22bc13e863f1159 0xcfc34a88b11106)) (q (w 0x10a42c4860f068a 0x1262a7857f0432 0x9f444c82eb0d41 0xcfc32b80a39106) (w 0x7441a28055170a 0x6dc22a804903a6 0x1a3c2754049885e 0x37e10c81d281b3))) (q (q (w 0x1c8a083c025068a 0x37c08380d9067e 0x273421880530416 0x9406e842f0092) (w 0xf446d80b301ae 0x842a7809d0ce6 0x12dc41c849f0946 0x1c8a012c015004e)) (q (w 0x286201ec15f0286 0xf405186750c2a 0x15411b833f085e 0x118c05986d50862) (w 0x127c251809d0ce6 0x1a0c00a84b71072 0x842a78027004a 0x1aa441c402591b6)))) (q (q (q (w 0x940108027096e 0x10ba012c6e7002a 0x266a01ec4ff02de 0x8b4099404981ca) (w 0x1b5402a833f0146 0x1b9c01e842f0866 0x9401080150166 0x5646d8027096e)) (q (w 0x24ec010ca1503c9 0x54013802508f2 0x25641bc401583d6 0x9610183db009e) (w 0x9c25b8015085d 0x7ac49d8024802b 0x562b18014804b 0x12e2013c8531045))) (q (q (w 0x123c000403d802a 0x16c4db8146809f 0xdd428e804e80a7 0xb240f5810c809f) (w 0x16e0f5837880ab 0x2a0204ec1eb1321 0x7ac2f040a383d6 0x460f5801081af)) (q (w 0x2a007c1eb001d 0x7ac42c400b83d6 0x3760f587cc81b3 0x2b7206fc1eb0c89) (w 0x7ac5a640e583d6 0x4360f583d0820f 0x188a093c1eb1405 0x7ac023412b83d6))))) (q (q (q (q (w 0x4de0f587b8808f 0xdb20a1c1eb0e61 0x7ac4c2416383d6 0x5ce0f586ca82df) (w 0x1020c9c1eb10f1 0x7ac37f404183d6 0x6960f589b28347 0x11420d3c1eb1275)) (q (w 0x7ac2ce41cf83d6 0x7c60f586ac83a7 0x1aaa0cbc1eb032d 0x7ac1af41f383d6) (w 0x7fe0f586a283ef 0x1c22101c1eb0a55 0x7ac0fc420b83d6 0x8660f587c883f3))) (q (q (w 0x1f1a117c1eb0aa1 0x7ac2ef425183d6 0x95e0f587aa84a7 0x177212dc1eb073d) (w 0x7ac3c7425f83d6 0x9960f5871284c3 0x3b2138c1eb13cd 0x7ac05440ed83d6)) (q (w 0x5de0f581768153 0x11d20f5c40d0acd 0x5f424a80910e9e 0x13ac01f80710702) (w 0x234c24e828c8123 0x9d61d281cb111e 0xda143c4ff0459 0x97a01bc721002a)))) (q (q (q (w 0xd640bd8239061e 0x23840ae428d85aa 0x191c2c4830f020e 0x5762f4861904be) (w 0x21aa12fc0c302f9 0x73c215407780ee 0x2bec43285c8839f 0x15ec093429787c6)) (q (w 0x26a150c48107c6 0x37a151c553068a 0x11f445942a58a2e 0xf7405184f68573) (w 0xb6623f88b28147 0x186a170c0010459 0x243c1aa42e38326 0x59c0d942f982aa))) (q (q (w 0x10d41b941678486 0x11dc30284f685f7 0xc1623b805a8607 0x49a0c4c189044d) (w 0x662113c05b08ee 0xf8c4064319890a 0xcae23d8756864b 0x141c03b835303dd)) (q (w 0x7be11e82410636 0x20ea197c55309f5 0x2d0c02d433182ca 0x12f418e83188667) (w 0x10242f7885b07c2 0xc662a984e30666 0x3424286af01ad 0x1cdc19940d78aa6))))))) (q (q (q (q (q (q (w 0x66410286d48667 0xccc204831d01ae 0x4941b240d78aa6 0x35c2a9833307c2) (w 0x6a410440d78632 0x1e4413b8235039a 0x8ac13d875f0c76 0xc7406b8199090a)) (q (w 0x35e2a983330812 0xfc080801b0715 0x11a4275817d0992 0x164442b419980ee) (w 0x8261678866839b 0x63c0ca857710a1 0x8ae22e881a832b 0x150c1e183ab0841))) (q (q (w 0x824105423580ee 0x82e0d389308413 0x20d213bc4950615 0x30c275427b868e) (w 0x92e12586d4859f 0x5ac13d430b86c2 0xc6606484bc84f7 0x16d2199c0c305f1)) (q (w 0xcca19ac3c90bce 0xcce46088930ad2 0x12052c4850149 0x1dc360400580ee) (w 0xcee03b86c28673 0x14521a6c07707a9 0x1dc3a3435180ee 0xd5e03b899486a7)))) (q (q (q (w 0x1bb21adc0770e59 0x1dc35a435f80ee 0xd8e03b86b886c3 0xdaa1b2c07709d1) (w 0x1dc288436980ee 0x5e603b817886d7 0x10fa16fc07705bd 0x1dc07d436d80ee)) (q (w 0xde603b880e81f7 0x15ca1bfc0771059 0x1dc2f2438380ee 0xe4e03b850c8717) (w 0x9ba1ccc0770d11 0x1dc32c426f80ee 0xeee03b84dc873f 0x131a1dec07708ad))) (q (q (w 0x1dc33643bf80ee 0x4c603b813087a3 0xb6a1eac0770ec9 0x1dc11d42db80ee) (w 0xf6e03b89568477 0x1d421e1c0770785 0x1dc04843e180ee 0x2460df82b280ef)) (q (w 0x8320dfc27b1181 0x113c34d420d868a 0x27423b81f7141a 0x4541a2890b024e) (w 0x28ac46d8051067e 0x1fea13dc00707ca 0x22621f6c37b036e 0xfc611b823911a6))))) (q (q (q (q (w 0x10c42ab81d307da 0x1c8c1a2827b025a 0xf945158051067e 0x8da1f6c1150236) (w 0x6bc0e885ff0c26 0x173c252827f0356 0x26c20685550a5a 0x45413d83ed10f6)) (q (w 0x10b4006800700a2 0x236c1f28a2b068a 0x53a0d5c3e5021a 0xa41f841d18e7e) (w 0x9ee40c86750053 0x9ec1cd80290ad9 0x4540968051001a 0x11f436c4029823e))) (q (q (w 0x1562014c02904f7 0x1a9444180c30d9e 0x69c20684f308c2 0xdec485802900b6) (w 0x236c226842d0862 0xf9400381ab0d6e 0x4b408d872301f2 0xa619f811f022a)) (q (w 0x9ec06c86e109e5 0x10b42188029008e 0xf9400381ab0d6e 0x34e20d80d28053) (w 0x37c20785b1026d 0x242c014809d01a6 0x46c0d583e5085a 0xe40e84029867e)))) (q (q (q (w 0x1a6c19b81a913a2 0x242c0fb81a7141a 0xe622680e3085a 0xe601c83750845) (w 0xa6409bc0f1029d 0x128425186990b66 0xe423680470316 0x10b44858127013a)) (q (w 0x34071811f07ca 0x45408d833f000e 0x236c0d5844d0052 0x1ecc0f680f08073) (w 0x62c226814f0946 0xe6c0b8814e8353 0x11b4023818b0352 0x38c1f2842d1216))) (q (q (w 0xa408d8007001a 0x45446d81ab089a 0xbe4419414f867e 0x3a40e589e3117e) (w 0x225a074c88b11ae 0xccc06188910396 0x3a622680e9078a 0x1184013825f1105)) (q (w 0x53c07484ff09e6 0xdec0148039025a 0x6ac22683e50862 0x1c8c08f80f911b6) (w 0x9e08a811b067e 0xa643dd8079026d 0x27434c85b30946 0x1d6433a85ff024e)))))) (q (q (q (q (q (w 0x7dc11b89e90c26 0x76c2bc8387081e 0xcfc01381d30b9e 0x113421684311216) (w 0x45402883e50d6e 0x3408d80e3023e 0x4340d588db000e 0x13da013c6d507ca)) (q (w 0xd841ab40298902 0x218c0ff896e8073 0x17c03d8255049e 0x5ac3f688c70056) (w 0x20ec0af84cf02d2 0xc4128809480a3 0x57c028807b12f6 0x594400816b118e))) (q (q (w 0x20ec0b487ed00be 0x57c040840d099e 0x20ec0b487ed00be 0x92c4634051899e) (w 0x5a43f6816b00a2 0xe5c4bd40519076 0x1e6056809700b6 0x16c011876f12f5)) (q (w 0x12f403c85c501de 0x1440af84cf0982 0x1fb2011c3311002 0x8e41d802302d2) (w 0xef2028c1390a11 0xb7435e407989da 0xaf446981b3062e 0xe7a04ac84f0e2e)))) (q (q (q (w 0x25e05e838106fa 0x2082074c5b91181 0x231a08dc89902d6 0x3da08fc83b02d6) (w 0x1644be413785ea 0x2b409b80ea8273 0x1f5c0f280310e46 0x1ea09bc30702be)) (q (w 0x289c07780d10272 0x1f5c01880ad026e 0x57c0f282490e46 0x4dc0c98082826f) (w 0x9240f287d70062 0x814475413782be 0xa241d981e08273 0x53e38b866706b2))) (q (q (w 0x5c649a829d0389 0x1bc26b83830785 0x62e282886111e2 0x4c20d4c1df0ce1) (w 0x1e043be88d30db6 0xf3c19d41318772 0xbc400b846f06b6 0x3fc27582b70b1e)) (q (w 0x168a00bc4e106ba 0x8740a740ff84b2 0xd820a7c60d0c16 0xd841e141ab80e2) (w 0x1394482801b0756 0xd5a0e5c06f0202 0x746037838309a6 0x74e068802b0535))))) (q (q (q (w 0x14a2088c4830221 0x21c41ca80c9013a 0x16a0edc48110da 0xf7c0b141df872a) (w 0x20c208807a83c3 0x2c1cb89688107 0x7b602f805d00b6 0x158c50a808903c9)) (q (w 0x2262b18a150fae 0x7b2065c5630195 0x74c07a80ef015a 0x32c06881e50056) (w 0x158c50a815f0112 0x2262b18a150e46 0x1f5a010c5630041 0x158c50a80210056))) (q (q (w 0x15242e78a088043 0x10cc003869b0046 0x69411c840f0816 0x3d40f4800b044a) (w 0x251402d808303a6 0x3bc056819301d2 0x1c8c3eb802101a2 0x57c50a81e50112)) (q (w 0x2b5c02d804f0ac6 0x2b40d38009128a 0x840af80d101de 0x158c0f287230fae) (w 0x3c089142a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(2,1805962143481282566),(3,14429511713),(7,98967590600843),(8,98967590600851),(9,139104932995150),(10,14161666199),(11,156547669236544085281509733718415139659805),(14,93702598165047054264844328),(18,64080706283422559432220811),(19,14698537099),(20,990912328974418034),(22,6494015110253449937031),(23,569510452340332553628889251873),(26,8892249488366194991249),(27,15503909071),(28,247613398103517339262421909510),(30,118211393142935),(32,616562451916671906465533198450),(33,827043686533867342118183862342),(34,57491443542417847953778846112267100186),(35,132505379938511),(36,515031419168469552435939123339),(37,4462669911486872350414054800654482),(38,1116998271308333089),(40,517972787999858726),(41,61964384996721368115658891),(42,1085496717980836020),(43,7453326872378002735243),(45,14228750536),(48,9187564043225575850098),(50,1139543211708235809),(53,544971292731113504),(59,2312449737668424247267662166745110),(60,123322756476144509667369030),(63,2089335804690251615226250368565254),(69,2312474499490712743599243710971936),(72,767615311388246170194292400166),(74,960679253881880512021227913248),(75,56826829551951518652840163652401324054),(77,8338914727845095194738),(78,139103053766856),(79,1040418382992457758),(81,4766911016672049768654339180806282),(82,64986330538815023928729714),(84,58337017197027276717432967),(88,121508719665298),(91,1139539913509396685),(94,103367400792108542871592982),(96,8560329705974331482318),(98,4612231016111888105551),(99,9187564030580252598417),(102,287),(103,13208990287238907355206),(105,9335174030109292626078),(106,4462672395527901296954936875171954),(107,1058472920454709362),(108,9298280541963484373107),(109,1139543211574140983),(110,9335174027361318961352),(111,76473745650166570851860680),(112,9335020892325443477618),(114,121510733349021),(115,68725584298016),(116,1080969474289303585),(117,1116998271308062753),(118,4300346260868479114723735360340104),(121,517972787932479526),(125,15089589791726120427526),(126,76171182131344440615600298),(127,1085494517749325969),(130,1040455773166362759),(131,139103053611165),(132,1117010368218251297),(133,12886081569),(134,120410416431258),(136,8670956121173276205203),(140,128107534688406),(141,105565599809569),(142,4464621016580431937568),(143,1135012669817847841),(145,5111711971772808855189187672096916),(146,136904365744242),(147,1139531116342493384),(149,1139531116342476954),(150,1135012671697158205),(151,9187564043224904753297),(152,2028468760979653883531857399881754),(153,1135026965347696672),(155,8892195430875069136929),(156,1062978719373975691),(159,1139543211641249949),(161,98967590625448),(162,262473514573408822846990909450),(165,139104932995279),(167,560846487607681651635434046980475853226016),(168,136352327458880),(170,1288047087694594070),(171,134705007009907),(172,66526628151328),(173,864793387063509024),(174,5132046387853694033956232042569760),(176,10551785325185745502233),(177,986399382491603098),(179,508942495779119121),(182,371),(183,76472638732920062094139546),(184,136905372786869),(185,8523382168583935721586),(186,321),(187,1121528813869998255),(188,309519165997517732022256468002),(189,11806461178467179749408),(190,47834259308566),(191,16712007737),(193,623997044324473768516387455091),(194,869295894763380881),(195,869298093518168209),(196,4219246335129845098607794199806088),(197,623958353237379269792161325079),(200,1630431714076123171),(201,132505379938449),(202,1612415116274950179),(203,98967590600871),(204,2332729671694228797331117286088726),(205,98416089710726),(206,124804368777350),(207,111234457600773039487164461),(208,14905419600110310195234),(209,1121528812528042168),(211,116562259992721),(212,511804786775564539324151757568452537450530),(213,14351922692410371620874),(214,86446239720617418101612566),(216,381),(217,35737886392352),(218,549957784193497929607120731413282958934050),(222,76171514195260713998024819),(223,1080969476235460641),(224,1121523315976298665),(225,307044495029306073437113221154),(226,136905574195431),(227,1049465171444646094),(229,6774572423738397971446308385579035),(230,1612355193965133897),(231,1139543212648259791),(232,2454419173928798364130139305140247),(234,14362288161),(236,129206509478033),(237,5132021624218644024554702972854386),(238,64475265903537215234865257122017591328),(239,1040449725651321031),(240,8080597252170094690443),(242,105563720646689),(243,13872496542763081728041),(245,9298244509318241820877),(247,20605326094566922687584975164868534306),(248,968390482009923719),(249,76472712533408804746010738),(252,9335137998015416565948),(254,1139539913106628796),(257,129207314800794),(260,9335137998015014060238),(261,1058462474557333643),(262,132505044115601),(265,3689623562909368254474),(268,75264155635162102235725938),(271,136905372598441),(272,136355146186839),(273,1058470171138973835),(275,9335038907826619105480),(276,1121528813870252205),(277,76171514159220371703857267),(278,139104932823154),(279,9187564043223227007144),(282,14315155341340563955791),(285,2535600812172100020686518409756689),(287,623997044324473749823011897524),(290,277328793864097631546246447120),(297,8670987648569691291822),(299,1121511219872071829),(301,9187446934790850691186),(304,9187564043225106022514),(305,63779392602162),(306,968390482010407057),(307,98416425255046),(310,1378131176279400466),(311,4206091864025759563782),(312,626446022704158281875865084041),(314,20771621605576233774097302412956287008),(315,1558296054712672330),(316,927841588460568607),(318,1116998273187889209),(320,819754100241612915),(323,139104931954781),(325,118211392749703),(326,792358098593123057195991621664),(330,990912325082046578),(331,9298240006267967594703),(335,8670893046035924484235),(336,9335110967620418527346),(337,71032915284528045936205938),(338,626472924366164547869290889416),(347,50583642456090),(348,1121520566727778418),(349,9187577553474702426318),(350,11806479223652350337056),(351,104584701379487241093767187),(352,9335169526510470668403),(353,13577366650333239451665),(354,13892198475),(355,114859759342597481028821024),(356,1085496717980852429),(359,391843406298734618),(363,11437526317883373985814),(364,1121520566324584562),(365,4237642504136567911247601883808104931402391586),(367,14942272545964605792262),(368,9335174017465445892210),(369,1085497266796888209),(370,1139543210634641553),(371,69521278363136448215449715),(373,1072108970797933207916078432278),(374,75264524642109967228846253),(376,1558296054712582170),(379,7674638256168789745799),(381,1585317651671523360),(382,3449203),(384,11437373169657520209951),(385,8486488680436583743642),(386,986406530055766216),(387,14362001441),(388,136904701190297),(389,869298094524858513),(394,1085485721589465289),(396,118211594100883),(397,307039355139001662269479469084),(398,127008022642823),(400,72845344589573134576918664),(402,8670956121173276180594),(405,64987621918987124745617555),(407,76171477279255116050219122),(410,7383693401798483610300884095459404),(412,1823976541990764550),(413,1841990940500246534),(421,58830449360938),(422,500916249596007452945182747866694723174472),(424,307039356319764441765379637276),(425,1824012830304206920),(426,1441187618913452064),(428,1441187618644951072),(429,1837523629186318408),(430,3514715),(431,1769969634775760968),(432,1751918947952836614),(433,1769933346462318598),(434,1012735900393213761052850970642),(435,2332724718724998253256490438705158),(436,7707625170669437038700102800736328),(437,55497419007053436558229603100800909382),(438,299613227610234533879222730786),(441,193520221159456),(443,1139531116678127770),(444,1824026575273435208),(446,12618090908207934595091),(447,1837537374155546696),(449,14351814606019314769930),(450,1121523315976560841),(452,12027664488512367419398),(453,37480722275694266527842348),(454,120960977551507),(456,563016481593065532),(457,1837523629790265373),(460,63140865388219903370051416335550390344),(461,1053963273782313099),(463,27203745680032234180141074),(464,12987588794062849302560),(465,3948067152569081397327),(466,563013732679901244),(467,1585329197415661585),(470,891425031574052344718489354278),(472,9187564032779745624237),(475,1135044011469906035),(476,28723126303),(477,36271464324609369694601240),(478,224307083665484),(479,2877845207782699122694),(481,1747451637243011144),(483,282280554353289553171869614098),(485,9335151511563211866284),(488,279804675123404139547209375778),(489,12175328513094859710474),(490,123323420558927864206196765),(492,1585329197416046624),(493,309515236398254127075517857826),(496,247616118592471366997939298331),(500,1058466873409724530),(501,1053962173599563979),(506,1630361895557537869),(507,1139531664151781490),(510,1121528813870227632),(511,76171514199766513923522731),(513,71032952232058840738758770),(514,75264635327069211141005426),(515,9335174029561348718773),(522,30790016974870),(523,139100905865373),(524,8338896710697806643314),(526,1139547611030405333),(531,616564261504849560192244039702),(542,1085469776858718353),(547,4612231017211802509372),(550,1753174),(553,990912328974876819),(561,981902930159935603),(562,76171514195260714602004595),(565,8295815049477050233384640035700768),(568,14942268070955837972498),(569,1522279351986053138),(576,120410953375858),(579,120410684416114),(580,68724845707293),(583,981901281160478835),(602,420),(605,3394561215127013769238),(607,563016481593196636),(614,14362820760),(616,102266662387880),(624,428),(629,17594266632214),(638,9335151499467107565724),(653,1139547609620979900),(658,563012083009781840),(659,63779392733266),(663,12987070839973459787793),(664,1121528813870399654),(665,1085495067438080145),(666,1121528812594897041),(668,131953878245455),(670,3408064),(671,626472622171607639805522198643),(672,13825851550),(678,517973337956999210),(679,15705333875),(681,129208120270962),(682,15705358563),(683,15436898419),(684,10551929453568162258970),(685,1666451723256750181),(689,159),(695,1017933926738837618),(701,129207314800841),(704,9298240006262598221958),(715,1139539913106604205),(716,28723617905),(717,13282196222757367775272),(720,1085494517279621265),(725,1035946126091075698),(726,563013732679901276),(728,9335038907277064642675),(738,7416298266895443984529),(742,8670987641972487217325),(753,277331515939561726010775109666),(764,1139543208688459933),(766,1139543212715114672),(769,9335174026812032729202),(771,1657386792527921232),(772,56826413324833400894414988),(784,1121514519010951282),(794,1139547610090717298),(797,124258908258418),(801,124806650757288),(804,13724918087124272185396),(805,1135041810433212531),(806,13724936103172250435636),(807,139104933027954),(808,136905641074802),(809,986390582036209778),(818,1135041810500321395),(824,1693419988130267192),(827,1062978718434410635),(831,66498004470788910746787873),(834,1711436585663037532),(835,1711436585663037500),(837,1711436585126035516),(839,981886983817388059),(846,7084342444709699977249),(848,432),(851,623997044324487282061497999474),(856,8080583733673087443037),(862,14315123789751604543522),(863,282280554021248159845097685010),(866,15089887040847405711394),(867,3449143),(868,3481969),(873,120410952753266),(874,174),(875,136901345615986),(879,1121528812326477993),(880,9298280541963484291187),(881,3514655),(882,75264524642109965081100456),(883,187),(885,136903225057464),(887,1121530462801936498),(888,139104932528242),(891,213857964744714),(892,13577366650333239771216),(893,16174686353),(894,3689583026114675408906),(896,3186995),(899,3350835),(901,1035946125889749192),(902,86322065752154),(903,123616834470152191827386402),(904,3547447),(908,1657386792527921231),(911,3547457),(913,105563720744993),(914,12064621012759039246370),(915,1053941280395296874),(916,3219787),(917,13208413748962376736809),(919,3285329),(922,1012669107979486758199131250722),(923,118211795402866),(926,128655813328926),(928,9335137998015349252265),(929,986406529921523826),(930,3514703),(932,810742502202261534),(934,11437373169657520111647),(937,1585317101915709472),(938,3514711),(942,3416411),(944,864790096045736000),(945,1139547611097522389),(949,517964540790104090),(951,118211795427475),(956,1139527816330846322),(958,35738154893343),(960,6174670880),(965,1139543210634739888),(966,3416427),(970,1085494518957662409),(974,1040455772629491847),(975,1053968769125081187),(976,12765709907790410670106),(979,3416435),(982,1139539913509036205),(987,139104932823221),(990,102265051127899),(992,1139543212648366256),(994,9187537021625127215218),(997,1139547610761625714),(999,124523824041323385426673696),(1000,16174686381),(1002,409868250168680467),(1003,105563720712225),(1004,1121525515335147634),(1005,1139547610761887925),(1009,292766964819165209),(1010,563012081130143773),(1013,76473745650164370754699433),(1015,16644522136),(1020,108207716328594868718551110),(1023,1067467472507240593),(1025,927847086958428193),(1026,842271545871089778),(1033,1053929184693141537),(1035,129207314800721),(1038,123617277192009961460531234),(1042,1058470171944280203),(1052,981902930495455347),(1054,108203325485551235583762470),(1055,1058473471284658290),(1059,102264380407942),(1060,1085496717980590253),(1061,72846340956976084891861126),(1063,413),(1066,416),(1071,1040451375120064627),(1075,1139543212648267957),(1076,1121528814205984944),(1078,120410953269362),(1079,1139547610090455154),(1080,120410952876146),(1081,9335174026812368273522),(1082,11806208971389213605905),(1083,113648177709826069249294392),(1085,990912328974811250),(1086,139104932921458),(1087,9335137998015349260457),(1088,14362820729),(1095,35738154893344),(1115,981890282486972449),(1129,35738154827808),(1133,183),(1138,950361788171845811),(1154,1504246261309063238),(1156,111829881547431942942285874),(1157,13893189833),(1158,1085497268072161425),(1161,1135043460169924701),(1172,139104932503705),(1178,136905372786872),(1180,1139547610493149365),(1182,3547423),(1184,9187500967539139477657),(1186,118210990121095),(1189,16644751546),(1193,11437526296992653131814),(1199,1139543212648366288),(1200,1139543212648317130),(1203,66498483964537087903039633),(1205,3514721),(1209,3383643),(1214,7084261373319203307553),(1225,3416445),(1229,7674566196924947456136),(1237,70728027219221609805037674),(1238,616566986052654805875693256848),(1239,9335174030110903369933),(1245,113262181089311),(1247,132505111175335),(1250,119859250954333),(1251,7121204408760111603852),(1255,118211460325511),(1257,7084382987553988771984),(1259,3039543),(1261,1135037413930401964),(1263,67963271965098576533545766693072289824),(1270,76472675437226785036771473),(1271,1058466323385409671),(1274,1139543212648317098),(1275,56825306493165181198278796),(1276,1035933478015516705),(1277,203417369329699),(1280,7084401006901038776476),(1282,1085496716705276043),(1284,1053947876525031457),(1286,139104060407989),(1290,193),(1292,1121530463741853896),(1294,14429085719),(1296,1085494517279613073),(1297,118211393167510),(1299,7932820613957418115208),(1300,3449191),(1317,1139539913039519898),(1322,16712106153),(1323,116006866083914),(1324,120410617782426),(1327,68725584314442),(1331,8634067138824709456076),(1333,11806479192865420607517),(1335,13356005721448725102666),(1338,1121528813870252208),(1349,1139539913509298381),(1356,1121523315976626377),(1358,130306826453197),(1402,1630361895557636173),(1407,1666466560019808338),(1428,16711614581),(1436,136904768422005),(1441,127008023060630),(1455,1058466873409249419),(1462,1085496717980950733),(1479,16712106041),(1483,1085496718383489169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28240a3830f088d 0x57c02c8b5f022a 0x46a004c1e50e46 0x862b1800b942a) (w 0x1b52011ca151131 0x2844b3402b841a 0x29c3b784bd00b6 0x7a407a404f8192)) (q (w 0x266a041c031010a 0x3944be80330e86 0x45c24080290632 0x1c8c3eb800702be) (w 0xce0108a1503ca 0x82c02c8001028d 0x216010815f0226 0x201408780a70149))) (q (q (w 0x1f5c010800712fa 0x3a2044ca150e46 0x8e4026832f005e 0x1ec21982570326) (w 0x7940af807d01da 0x82c000867f00b2 0xc7c0078031064e 0x1f5c01980850646)) (q (w 0x2854391834503ca 0x16414f80210112 0x1c8c0448113040e 0xbfc50a81e50042) (w 0x2240f28033010a 0xbe0108a150e46 0xc8c1f38a0501f9 0x38433f81410002)))) (q (q (q (w 0x57c103802f015a 0x8408980330fae 0x794391808900b2 0x15c010402f942a) (w 0x794391808900b2 0xc7c0a04057942a 0x80436a40858156 0x29601080890143)) (q (w 0x7a40d380ad01ed 0xc403e807b07d6 0x1f61c7805a80f7 0x14c00080ad004a) (w 0x3c19181470282 0x214052805700f6 0x2240898059005e 0x1f5c010815f0066))) (q (q (w 0x9650a81e50e46 0xbe1a182810619 0x18244be811303f6 0x57c0d7805d0646) (w 0x1c8c3eb8021000e 0xce0128a1503ca 0x57c0108085005d 0x14e12c8320805f)) (q (w 0x19dc2e981b10d0d 0x15e31f84471412 0x9402b8a550099 0x1f5c0188053037e) (w 0x1c8c0f28033001e 0x19940108a1502be 0x2854012811f06ea 0x1994056867e80a7))))) (q (q (q (q (w 0x1c8c19387d702ae 0x3dc0f4869c80af 0x7943eb803102be 0xed4024808280f7) (w 0x14c03d80ad00b6 0x3c017830f064e 0x794012800d0066 0x1f5c3918113010a)) (q (w 0x12650a815f0042 0x241c88505116d 0x8450a81bf004a 0xbd42d7867a8013) (w 0x12401a8009009a 0x1ec05680b100b6 0xc9c08f805300ae 0x940f2802f061e))) (q (q (w 0x44c042800f001a 0x8450a87d70e46 0x84050803302be 0x4401880ee8013) (w 0x43c06480a7010a 0x1c0af800912fa 0x79439187d70042 0xcaa004c033142a)) (q (w 0xc402d801104e6 0x43c06480a70b8a 0x16402f897d144e 0x1c8c0f280330012) (w 0x1c50a815f0fae 0x1e01083470042 0x1c9a004c5631411 0x241968329138e)))) (q (q (q (w 0x4f407b400d82be 0x1c9c1778031001a 0x240af8329065a 0x1c9c174830a801b) (w 0x340c3815f00ba 0x26ac071400f8012 0x61419e80a901e2 0x61439380ab13ee)) (q (w 0x340c3800702be 0x882008c00f0012 0x44003830705e6 0x182445440118012) (w 0x57c006800f0022 0x1ff40b2873c801b 0x1cf2006c009001a 0x2400687e702d2))) (q (q (w 0x341a08812801b 0x287415b40098012 0xcec1de400d89d6 0x460598870801f) (w 0x9636283930635 0x3ca017c10109d5 0xd92018c0190036 0x272019c0bb0966)) (q (w 0xd6116887d0b4a 0x1f8a024c5530411 0x11a4450404d87b6 0x15e2cf853280a7) (w 0xd841df83c3074d 0xcc03c83d880bb 0x1e61b087828067 0x27ec44180c30331)))))) (q (q (q (q (q (w 0x113423488550f4e 0x20e061888280f7 0xbc2042c24d05c5 0x2714044c781083e) (w 0x1c8c29e875d1142 0xe2050c68f029a 0x22bc26b84d300e2 0x4043a988a3108a)) (q (w 0xe6270806f12d6 0x29609f8a0d0c85 0x41c3b5885f113d 0x8243a080a509fe) (w 0x135c0e840a58bd2 0x1d4c45188af1106 0x13ac053c4e112d6 0xe405281910153))) (q (q (w 0xd2429e878d0836 0xc5c0d440a18142 0xaf40d984d7014b 0x9f4457817b0c7e) (w 0x226444188b1108a 0x213c3da86a10e3e 0x14140c588968157 0x22627580891226)) (q (w 0x18042b580a10155 0x53408d88a10692 0x1e8445440a18daa 0xd2401c80a88157) (w 0x12429e878d0322 0x12636a841b0142 0x1d741a480390111 0x12636a80490a7a)))) (q (q (q (w 0x1c183814d01d5 0x227a024c8a10092 0x22605980c301ae 0x12601b80491139) (w 0x19c034828504dd 0x1a644784eb082a 0x12645780491101 0x752050c0371101)) (q (w 0x422054c8c5000e 0x128c02540ad800e 0x12f442f804f091e 0x11243e7404b8302) (w 0xdc4a5404f8486 0x12602488aa8163 0x1054269828503dd 0x228c053806b111e))) (q (q (w 0x39c44188af108a 0x12446d827d0876 0x226405888a1113a 0x124054816b0093) (w 0x5341a485408093 0x10d428783728177 0x4b428983908197 0x72068c8b11016)) (q (w 0x38e37a81b513ae 0x219c21e887f09a1 0x17a406d890d013a 0x3a603588ae81b7) (w 0x1ed426b83130149 0x9f4422884f111e 0x29645788b10c7e 0x15ac44180db01d2))))) (q (q (q (q (w 0x26ec05d86010092 0x2d7c05181628177 0x38c04684708147 0x94142862d0562) (w 0x9041c587190cd6 0x1e6c38887a7047a 0x1ac44784d709a6 0x1a8429e81590996)) (q (w 0x22bc42288a3109e 0x236c13e88830876 0x12426f856b0d02 0x2ec455889d0b6e) (w 0x1c5c4ef837e804b 0x213c0ac84d7023a 0x22ac21d80251162 0x228c422889d115e))) (q (q (w 0xa8c4a540258176 0x9402486d50692 0x23607c8202804b 0x9644c80b10049) (w 0x9601280a902d6 0x274054c7951295 0x2ee2a788af01a2 0x22bc455843b02b1)) (q (w 0x9405d40d1913a 0x2ee27f80d10092 0x2a6012854f0151 0x213c3b383a11139) (w 0x12405d80e50152 0x299a054c16b09fe 0x153c3ca82c1060a 0x220c052806a8177)))) (q (q (q (w 0x1242b580bb115e 0x9446d86010152 0xc4438740a59296 0x1641f740bb8726) (w 0x1c341f9814709f2 0x2ec40583510302 0x90418783db020a 0x252c24b86d50fc2)) (q (w 0x1fbc027806b02f6 0x22ac44180d109ae 0x153c26f88a3108a 0x1c6202cc84f0e2e) (w 0x22ba06dc55d0abe 0x12405288db00b2 0x1660b580a9004a 0x32c26b84d306b5))) (q (q (w 0x2c402c8898814b 0x66c0ce856e80b3 0x120428f82950736 0x168404e8a668153) (w 0x1b411c87e105ca 0x220c240889d00d6 0x1c1c04889528163 0x1b1c12280a503ae)) (q (w 0x1b4189821712d6 0x1ac3be83b9096a 0x228c30080b11162 0x252c441889d108a) (w 0x236c457802504fa 0x76a048c0590092 0x252c32987ef0152 0x1640128049029a))))))) (q (q (q (q (q (q (w 0x135c1ed4049915e 0x1ac3be80c503ae 0x9f445888ab0116 0x211444e88a91106) (w 0x22bc02c80491146 0x5ac012809111b6 0x1d82024c8af0142 0x1c8c03283f70bf2)) (q (w 0x126024889880b3 0xefa032c029113d 0x220a048c03f011e 0xd2429f40a191b6) (w 0x5d414640a98aae 0xbea058c0a1115e 0x68436283530726 0xa1431540c58622))) (q (q (w 0x314071c31b0c82 0x135c395821709a6 0x229c3cf806b02f6 0x228c422889d115e) (w 0x213c3b387170d02 0x2c425a82fd1452 0xbc2058c0490142 0x3a6450868f138a)) (q (w 0x25cc074823102b9 0x2a4441828d0e2e 0xf0429f89f5115e 0x1242ab896107c6) (w 0x5c40540a98162 0x228442288a3138a 0x5c09480e2802f 0x5ec10b84d309ae)))) (q (q (q (w 0x236c441806b0e56 0x22a442288a30d02 0x1a8438f879f114e 0x12d417e8a29115e) (w 0x89a00bc0490152 0x174c2dd83c1062a 0x8e4187894b0bfa 0x236c441806b02f6)) (q (w 0x1c7c3c680170582 0x22a43cf86a10a7a 0x2a40588049115e 0x134c32081ee802f) (w 0x9f4035817b10ee 0x1c5c3da88db1106 0x22bc45588a1109e 0x1a0402488a3108a))) (q (q (w 0x10ec1a640a9802e 0x2c61ec84d709a6 0x1f54368872907a5 0xd32039c3bf00e6) (w 0x3443cd84d309ae 0x227421d88a3109e 0x22bc2db86811156 0x38e02488a7002e)) (q (w 0x213c3cd88170c0d 0x38c1f185c90ba6 0x155c45588a70b16 0x12400b80a9115e) (w 0x2c606d80b081c7 0x36e2ab834904a5 0x134c11e80c506a1 0x2bd4035817b0e56))))) (q (q (q (q (w 0x2274068888309ae 0x22a445588a70f3e 0x1c5c4518845115e 0x12d4514884f0ece) (w 0x14f43c6868111b6 0x137c024801701c6 0x1c941c440a98152 0x135c00f823d051e)) (q (w 0x1ac0bd84cb10ee 0x9f43fc883d0e56 0x22ac453879f1106 0x228c42288af1152) (w 0x28a442787b50e2e 0x2a420d88db096a 0x5e024801701c6 0x220c13e81e708d5))) (q (q (w 0x227431f80a511b6 0x211445788b1114e 0x213c3da87671146 0xe6200fc049002e) (w 0x141407384d309ae 0xf6a054c84f0f7e 0x5ec33884bf0b26 0x220c13e85d309ae)) (q (w 0x22841f180db0b92 0x22c4453863f0152 0x16dc2ab88a3108a 0x22bc42787b50e2e) (w 0x7c30080170092 0x4444f78846803f 0xb6c33840a9804e 0x1ed43df84d309ae)))) (q (q (q (w 0x162c31f884f0f36 0x22bc45588b1114e 0x124062c8a3108a 0x112a00fc01f002e) (w 0x12fc3c085db0476 0x1cbc1bc80a5012a 0x1c0c38287070e02 0xdb41fa8780812b)) (q (w 0x19c418b83db09a6 0x9b416a817b0e56 0x7343158093012a 0x28a417e878d057a) (w 0x180438f896b0f6a 0x149c42784b50a7a 0x314350863f09c2 0x22a445888a70f3e))) (q (q (w 0x1244518845115e 0x5e44c801f002e 0x213c38b828d0141 0x211c1388a26803f) (w 0x3840c0820b03e2 0x252c3f787e1113a 0x7c455804f0162 0x22bc34788b101f2)) (q (w 0x213c3cd8767114e 0xe444e401f8b6e 0x5451140399142 0x1e2c3bc841900b6) (w 0x5ec11c830f1296 0xe446d888300d6 0x1c5c45780170d1e 0xe60248555109e)))))) (q (q (q (q (q (w 0x13e21d81cb07b1 0x5ec43b828f03dd 0x236c441827d00d6 0x22c401c88ab09a6) (w 0x228445788451146 0x7c42787b50e2e 0x254a00fc049002e 0x26c4a540398372)) (q (w 0x236c441828d0aaa 0x213c38b88af002e 0xf6444e40938092 0x21b41bb84ff02de) (w 0x22ac458894b0052 0x22c442787670126 0x54c03b4093802e 0x3e4049801e812b))) (q (q (w 0x46442584c0803f 0x1cdc3c5805b128a 0x8e444f830f0fee 0x1ac2ac817b016a) (w 0x22c436a83491106 0x1384371884f0e2e 0x70a049c4eb0166 0x21dc120823d051e)) (q (w 0x220c13e806b02b6 0x1ed404988ab11b6 0x228c00f8017109e 0x7e02488af108a) (w 0xfa2035c0850da9 0x9ba042c3d909fe 0x1d3418081030376 0x2284441827d0ab2)))) (q (q (q (w 0x24e00b8049114e 0x29616b83c70561 0xe0c13780390d79 0x40c08080a5017e) (w 0x36282800c8073 0xaf40bd83170072 0x229c450888304fa 0x1b1c4518845115e)) (q (w 0x1244278717096a 0xe600b88db003e 0x227c45782bd0125 0x1c5c37186c70072) (w 0x236c42784e1096a 0x137c04a4039803e 0x1054047839e8127 0x1a042968129012b))) (q (q (w 0x22740598883108a 0x29642aa83250606 0x120404d88710052 0xe426f801f0092) (w 0x3e446d827d002e 0x23c16b83c68053 0x223c20a86c7062e 0xa444f80c3096a)) (q (w 0x21144518017003e 0x220c02488a7115e 0x13ac00fc8db04fa 0x4601c80170022) (w 0x7c00882cf113d 0x1562008c8db1106 0x4444c4017811a 0x1dc46d80828023))))) (q (q (q (q (w 0x5ac008401f89be 0x44003830702a2 0xc3c37581f88023 0x8e40d988d30596) (w 0x8aa014c95f0f82 0x5fc0d940398b3e 0xa401c8a750472 0x64a041c0110b3e)) (q (w 0x2364af86750cb6 0x522047c6fb14e9 0x8fc07c812300ea 0xa7425484eb035a) (w 0x12f449a81c50166 0x64c27086e30dc2 0x18a203ac01101b2 0xbf40e2863d00a6))) (q (q (w 0x227c060854b096a 0x20c046808f00ea 0x16a041c0110b3e 0x91c2a040a58ec6) (w 0x10340f187db032e 0x2941fe89af0bea 0x44298814d1532 0x24d40bb89d2814b)) (q (w 0x167c06082ed14ea 0x26fc119825c8163 0x29401c822914ea 0x20c2a785310162) (w 0x24e437240398022 0x29d407f822f049a 0x64a052c59f0452 0xe2052c0a50ec6)))) (q (q (q (w 0x60c03a8011011e 0x20c2a78039014a 0x167c43e40398022 0x20e10f826080eb) (w 0x5dc36a408f8022 0x10cc03a8132818b 0xe60088039011e 0x23e455843b1139)) (q (w 0x12c3fb40d18072 0x55420b80b3016a 0x1d1427f87bd0396 0x220c27087810dc6) (w 0x53445188451142 0x36e46d85a70097 0x153c27f830f03f9 0x12c0e08781111e))) (q (q (w 0xb2c32d805b11b6 0x217c06d867d0cea 0x227400889bb01a2 0x12e46d814d069e) (w 0x22ac441804f0ab1 0x213c3b388451142 0x34627087450dc6 0x156c068807b11a1)) (q (w 0x12c44f84b505fa 0x12e01c856b11b6 0x4ca068c24106b1 0x12e01c804b011e) (w 0x1e0411a806f0355 0xb8444f80c3005e 0x228444e88831152 0x21cc04788a3108a)))))))) (q (q (q (q (q (q (q (w 0x1be4021402f91b6 0x1ca41af83ab0766 0x34616880d08087 0x1e1c0d0819f03b9) (w 0x40416382df06c2 0x2ac04484ba81b7 0x1bc068807101b6 0x1c7c4b986c91326)) (q (w 0x1dcc3b3876d0ed2 0x22ac441850506e6 0x228c42288b1113a 0xbc04786690ad6) (w 0x4401c804b1142 0x1bdc3c9402f91b6 0x1bc2dd8335042a 0x1d9c1a5878d0ea6))) (q (q (w 0x22a442783c90a7a 0x1c2a01cc89d0f3e 0x2f444f841f14ae 0x54c270875501ce) (w 0xd7421c8045076e 0x227428284e101ce 0x228c42288a71162 0x17ac2d4825a808b)) (q (w 0x12e0c9861b0c3a 0x824022c0451141 0xea417340898aae 0x2d425e83bb083a) (w 0x4cc275889f0166 0x1d4c1ec8559092e 0x22ac441808f009e 0x228c42288a1113a)))) (q (q (q (w 0x1b8c42787670cd2 0x224055c4e10e8a 0x22646d802f0022 0x1b43f0824d0095) (w 0x3a025c89d0b56 0x1c4025889f057e 0x1d541ae875300de 0x227442784e10ece)) (q (w 0xd3c45188451142 0x4446d802f029a 0xa1c458400f8112 0x228404780e70f02) (w 0x44044800f017b 0xe43408044801f 0x2ac30080111142 0x3c46d802f0022))) (q (q (w 0x22c42398a5e805f 0x227a01cc4ad05c2 0xcec3a58039077a 0x1d4c0378071000a) (w 0x213c1e487670faa 0x228c422889d1152 0xbc01cc8a1000b 0x13da007c011001e)) (q (w 0x12f2017c0d90dc2 0x2c2022c1c50c96 0x167c014854f014a 0x22616589348053) (w 0x2ae1b7837102e5 0x1c2a06dc11503c1 0xcc03b40e188ee 0x229c455808f0702))))) (q (q (q (q (w 0x1d1442787671146 0x12d4514819509c2 0x120432782ba8067 0x2342a780a480ef) (w 0x254275408d8b3e 0xb2c0598489012b 0x24d40b880450866 0x23445886fb14ea)) (q (w 0x2274422806d0fc2 0x3e401740459106 0x11444f80290ab2 0x137c44184e10dc6) (w 0x68c0e340298022 0x31c02d402f8cfa 0x223c187851b0326 0x934172802f0596))) (q (q (w 0x227403687e10a82 0x10d41ea402f829a 0x1bc04b833b06ce 0x1c4264837d02fa) (w 0x220c1c080c30ab2 0x228c42288a7113a 0x1d54371884f0ece 0xbc022c89f09c2)) (q (w 0x4400788db0052 0x1bf410888d2805f 0x1441e681b90426 0x1624141854d0b76) (w 0x14d430e84d10ba6 0x228c12686df05c6 0x22a43cf85410326 0x16c0368b6d0fc2)))) (q (q (q (w 0x534453889d1106 0x1141db80e10aae 0xa429e878d005e 0xa646d800f0022) (w 0x213c3cd814f11a5 0x6dc2308426805f 0x2d0c2c284b90166 0x2802028c5a5072a)) (q (w 0x17c433c8a55082e 0x16c06e865b0a36 0x211c0168142811b 0x165c090813b026a) (w 0x4e450685cf071a 0x17bc1ee8a4b03fa 0x152c2a78051011a 0x23605b808c805b))) (q (q (w 0x13e424183df108d 0xb3400e40978256 0xd8c35e86f304d2 0x13ac03780b90706) (w 0x23406f809701f2 0x8f401681051532 0x344038802f0472 0x1f8438b86c70daa)) (q (w 0x1b442784b509fe 0x220c455808f0f02 0x19a44518845113a 0x534007802911b6) (w 0x202a00ec0110ad6 0x13fc1f084d113da 0xf6418489290fc2 0x227445584cd00da)))))) (q (q (q (q (q (w 0x213c3b388a3108a 0x156444f801101f2 0x227c27086e31106 0x7601488db003a) (w 0x1c2c50c846115fd 0x2ec05a8094805b 0xbd444781b30fee 0xea426887eb0596)) (q (w 0x137c04687ad016e 0x13fc3db88451146 0x213c3b388ab07b2 0x3ec0b0406f8022) (w 0xea41ad83510776 0x22a43cf8af5005a 0xf6436a849700de 0x211444e88ab00e2))) (q (q (w 0x1a0426f86691146 0x1384371884f0ece 0x220c25684b505fa 0x742ab853d0f1a) (w 0x4400788db0052 0x7646d801d008a 0xec072845b0311 0x26406484f714b2)) (q (w 0x20942c08483097a 0x2cc18e402d829a 0x28c07c870d09d6 0xf6440584ff00a2) (w 0x137c45888ab0fca 0x153c2a5884f0ece 0xecc2cd403b913a 0x1e1401688a90a4a)))) (q (q (q (w 0x70408280431532 0x3441ec86d50a16 0x22ac04787e10196 0x137c33488a31162) (w 0x1e6c3b387170ad6 0xec2708745109e 0x1b40078029003a 0xb644e80a10022)) (q (w 0xbc04a87350779 0x22ac04787e50196 0x1d9c45188451162 0xbe44e80c3109e) (w 0x15ac016889f1106 0x3c26f80110cd2 0xb600e802911b6 0xee24b804d0775))) (q (q (w 0xec1d480e10379 0x22ac06580d107b2 0x19a445188451162 0x12b442787670e2e) (w 0xb4022889d1106 0x3c0088029003a 0x4bc4d6402d91b6 0x7ac1a78a9d10f6)) (q (w 0xd4240859f0432 0xee04d85530156 0x26425d84ff01a9 0x5cc52c80f90e1a) (w 0x2cc2bc84050ca2 0x137c43886d310da 0xec047809b0902 0xb446d800f029a))))) (q (q (q (q (w 0x100c353403b8022 0x10e2cf824d1442 0x5dc16583ff05d5 0x154c06186a1126a) (w 0x1d402180b104f2 0xb446d814d069e 0x11601d889f0022 0x1144418035005d)) (q (w 0x19a42b5803b113e 0xb446d800f09be 0x11dc0ef402f8022 0x19e201ac4bd0982) (w 0x99c31d403b8ca2 0xb2c1804015802a 0x136038807e808b 0x13fc450803300c9))) (q (q (w 0x228c44e83d9009e 0x1d144278767108a 0xce07c88ab09c2 0x211444e8005014d) (w 0x30c44f809b1142 0x22aa002c5551106 0x22843f088b10a5e 0x1462418452809f)) (q (w 0x19643788e50c69 0x1b52036c1c90da9 0x212436a406f8b9a 0x1d63e286d480e3) (w 0x1b5203fc2eb0da9 0x1e7436a408d8446 0x25606386d4811f 0x1b5202bc0570da9)))) (q (q (q (w 0x10c36a4097826e 0x12e02586d48087 0x16a04cc007060d 0x4441040a18b52) (w 0x2962b180a3942a 0x107402d857b08c5 0x242053c5571516 0x59c2ac83010376)) (q (w 0x24f441088a71156 0x2460c786a10e22 0x11a40be801b00b9 0x80c45084c90202) (w 0x156406180f9007e 0x211445188211156 0x1a8449e884f0ece 0x29c02ec44d0836))) (q (q (w 0x170c0f940a7814a 0xa8432787cb09fa 0x1bc2055c621045a 0xc3c44780b18596) (w 0x22a055c6030156 0x211445188ab0122 0x2ac22680b10117 0x8c153841b014e)) (q (w 0x744104091814a 0x8c048801d942a 0x8b403b8000814f 0x22c29c87808003) (w 0x1bc411682cb09fe 0x2440538001089a 0x285408d8023014a 0x107402d40018ac6))))))) (q (q (q (q (q (q (w 0x158c410407788c6 0x99424983d08117 0x1f8405481d90266 0x6cc0b3880b0626) (w 0x228c4228a6b0efa 0x1c5c50a88991162 0x11040394091909e 0x80c09988a10892)) (q (w 0x6ec27580f9007e 0x229c42285b7055a 0x162459c40738836 0xdec230857504c6) (w 0xad405984c1097a 0x12d451486a10e22 0x99424983ba814f 0x13c222844103b2))) (q (q (w 0x13ac07c82030266 0xb4c03980a70556 0x17425680910596 0x228c3348821005a) (w 0x16644b58a151132 0x229c05280011162 0x158c00585631156 0x3e43588130809f)) (q (w 0xc944f7812d1016 0x22c445188450152 0x1761f18a151132 0x17602e80170899) (w 0x22c42cc86e3009e 0x9da039c8ab0002 0x10b41b481790782 0x10cc2228441058e)))) (q (q (q (w 0x1cc45080e70a0a 0x228c422804f0cd2 0x4458859906ba 0x213c38b80d10f7e) (w 0x285444c88ab014a 0x1564042844c80e7 0x1cc44e8033017a 0x20842cc86e312d6)) (q (w 0x29400088b11156 0x158c0058563009e 0x2e06786ee8003 0x27bc09686b10d15) (w 0x174c00b844d0152 0x73c1f188b10b92 0x213c3df8001142a 0x502019c6a1127a))) (q (q (w 0x63403186790532 0xac32f80af0ede 0x23402d84d1108e 0x273c50a82c900e2) (w 0x118c00680f90d1e 0x10cc10f88a11162 0x2084019814b0266 0x13e00080a50aae)) (q (w 0x131452f81030289 0x13c22684690ab2 0x52c4588133075e 0x228c41080331142) (w 0x24f420d80010b6e 0x158c2ab80a50d42 0x1a8449e805c8067 0x294000841b0026))))) (q (q (q (q (w 0x86c469404f9042 0x110c1b485e3062e 0x141407382c7075e 0x1f8443a804f1142) (w 0x180433485b70056 0x211442787bf0e2e 0x22c450a88991146 0x106c00080a50026)) (q (w 0x19f2009c0330ac6 0x42a019c03b0142 0x450a80130056 0x226401488208027) (w 0x40098029942a 0x13e2b18a150236 0x2084025801f0899 0x158c42288a7113a))) (q (q (w 0x13c05280010026 0x8c0078820803f 0x158c0098a15003e 0x18f41fc8684801f) (w 0x1324005890506d6 0x22e42a38545098a 0x2641c085b7054e 0x13843a2884f0f7e)) (q (w 0x1d22005c4b51452 0x7e2b1812500e2 0x186401985ed1281 0x152c2b88589172e) (w 0x158c0b58097003e 0x134005401f8df6 0x22e441188c70186 0x65404b801f00b2)))) (q (q (q (w 0xe0437d84b51452 0x27e40f287d71006 0x13c2b1800f0132 0x4c0528001142a) (w 0x2854012808a8003 0x2ca4315400b8002 0x14c293400f82da 0x226401688208027)) (q (w 0x46c00b401f942a 0x7a00bca151042 0x7a012ca150236 0x31453a402d8ac6) (w 0x5a019c1330866 0xdc2b1844d019a 0x1ec41040178002 0xa9c4508563006e))) (q (q (w 0x5c20d80010ad6 0x16a00bc021005a 0x35c16c804100de 0x23c0468581002a) (w 0x154c1c2829700ea 0x5c153800b10e6 0xbc44c40158002 0x27c00a802d942a)) (q (w 0x158c00080170b6e 0xed404140158042 0x20fc02a865100b6 0x542cf87d90dde) (w 0x400580170aa6 0xdc41524001854e 0xa2c1ce803c8017 0x2c03e84b8802b)))))) (q (q (q (q (q (w 0xdbc1eb81268017 0x1194028400b8016 0x22c453783c11216 0x22ac42384830016) (w 0x21543c6879f1152 0x28c00a80270002 0x1fc16686fc8017 0xd2c2dd81f50bb2)) (q (w 0x3e401f810d0782 0x208406880c30ab2 0x1e7c45488991156 0x213c38b8a151146) (w 0x21543c686a1127a 0x94005844d0002 0x56c0f781b28017 0x149c154826908ce))) (q (q (w 0xdec31e80f30c56 0x118c1ba88391432 0x211425a82fd00ee 0x22a43cf88a71146) (w 0x22ac50a88990002 0x193200ac6811142 0x126401882df0f5e 0x2424009855904d2)) (q (w 0x24f43408015089a 0x19a425a82fd0d42 0x22a43cf88a7108a 0x29ba009c8a10002) (w 0x4c4588133058a 0x1e7c45488ab1042 0x28c00088550f1a 0x158c01080250016)))) (q (q (q (w 0x2854024808a8017 0xdc00f40138016 0x5e2b180158016 0x22842d8809d01bd) (w 0x30c20d83850332 0x42a78821003e 0x1134422800b0ad6 0x8400980170ac6)) (q (w 0x16b41ed83a48027 0x6c15a817d0c4a 0x211c04383bf0032 0xfc45084c9004e) (w 0x113406185590332 0xb0c20d808f002a 0x1e6c2b5854f004a 0x21143508711127a))) (q (q (w 0x4c45888a91146 0x213c38b88ab01a2 0x285441088990002 0x2e01085630016) (w 0x21bc0328293080d 0x4e0058001054e 0x285444c8b8f111d 0x11422640158c9e)) (q (w 0x1bf200bc0370de2 0xa141e385bd0006 0xf2c00b85d3041e 0xb400a830f0f96) (w 0x1c4445488a3108a 0x34442a878d0d42 0x285444c884f0e2e 0x4c2aa854b0c9e))))) (q (q (q (q (w 0x2c00088ab014a 0x126432440038116 0xecc29240138b5a 0x1ec400983db088a) (w 0x19a413a8313103a 0x22644518845014a 0x213c38b80d1142a 0x22c450a88990016)) (q (w 0x445488ab0006 0x158c05640038042 0x2084069802e8017 0x285444c80a50006) (w 0x34c00e40138ac6 0x2940018a151132 0x19414886f0802b 0x158c00a401790de))) (q (q (w 0x41538555002e 0x4e0108013014a 0xce41c1826b0829 0x1af43c483ad0376) (w 0xc4c18b881d0342 0x28a4427871706aa 0xc403c4015896a 0x3c13582a9075a)) (q (w 0x21d403380150596 0x2084014802b0fc2 0x28a442787170c02 0xc0528669096a) (w 0x226445488a3108a 0x229c000879f142a 0x842b180131162 0x228416f800c801f)))) (q (q (q (w 0x11340eb809b0342 0x105418082af017e 0x1a843888555054e 0x6cc00788a3108a) (w 0x1c5c1aa83170626 0x4c4588001109e 0x1afa006ca151132 0x1c5c43a80690172)) (q (w 0x141594015909e 0x1f84122802b0372 0xc4c18b800d002a 0x180415383550366) (w 0x1c444278717001e 0x228c42280010d42 0x4c45888a71132 0xec2006c003142a))) (q (q (w 0x1b5c26840158fa2 0xec023821f002a 0xb2c44c82d30fee 0x44001800f001a) (w 0x24c226400d942a 0xe444e84eb0136 0xa9c008800d000a 0x211400780010aaa)) (q (w 0x1604588a7142a 0x25f2005ca150016 0x276c54e80db090e 0x1ac29a809505ee) (w 0x1c8c0af82b90326 0x360f286fb0fae 0x1ffc040805f13b5 0x22dc1d184330c36))))))))) (q (q (q (q (w 0xac37d8803001a 0x155439181e513f2 0x158c004809902be 0x4c0078003142a) (w 0x1600580050002 0x2608580570085 0xd427a84250181 0x3643868a7507fa)) (q (w 0x4b411c80b30dc2 0x285444781b30566 0x1c442cf857f0046 0x14c40db80130d42) (w 0x1400180010a9e 0xcc04484df014a 0x153c298806d0026 0x1405280030002))) (q (q (w 0x60c02b81e48017 0x153c00580070ac6 0x140098001142a 0xf6a005c003014a) (w 0x174c34284c910ea 0x21a431e844d0fc2 0x8e40e280610d4e 0x14001888f0366)) (q (w 0x1efc38b8023014a 0x228c4228001109e 0x29404480131162 0x60058003000a) (w 0x2c00080070011 0xc0028013142a 0x1b9c46d8883014a 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h29 h44 h48 h55 h59 h61 h95 h97 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3939,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1063,(R u34 Z1922 34),Z2859⟩,⟨⟨(R Z403 u71 71),(R Z4033 u23 23),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1285,Z2102,Z3177⟩,⟨Z631,(R u95 Z1475 95),(R u48 Z2330 48),Z3553⟩,⟨Z814,Z1763,(R (R Z2642 u119 119) u123 123),Z3792⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3965 u29 29),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1107 82),(R u7 Z1971 7),Z2912⟩,⟨⟨(R u65 Z450 65),(R Z4055 u29 29),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1332 82),(R u98 Z2151 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z665,Z1533,Z2374,Z3620⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,Z2679,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3983,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1200,(R u48 Z2025 48),Z2969⟩,⟨⟨Z530,Z4075,Z530,Z530⟩,Z1375,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3325⟩,⟨Z718,(R u127 (R u95 Z1589 95) 127),(R u63 Z2402 63),Z3683⟩,⟨Z950,Z1852,(R (R Z2726 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨Z293,Z4015,Z293,Z293⟩,Z1232,Z2064,Z3013⟩,⟨⟨Z563,Z4132,Z563,Z563⟩,Z1424,Z2281,Z3463⟩,⟨Z778,(R Z1658 u128 128),(R u34 (R u18 Z2561 18) 34),Z3741⟩,⟨(R u18 Z985 18),Z1888,Z2768,(R Z3902 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,(R u98 Z1937 98),(R Z2881 u55 55)⟩,⟨⟨(R u1 Z417 1),Z4038,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),(R Z2111 u97 97),(R Z3200 u61 61)⟩,⟨Z645,(R u95 Z1487 95),Z2339,Z3572⟩,⟨(R Z826 u112 112),Z1768,Z2647,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3970,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),(R (R Z2006 u71 71) u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z489,(R Z4060 u29 29),Z489,Z489⟩,Z1343,(R u98 Z2163 98),(R u63 Z3268 63)⟩,⟨Z671,Z1538,(R Z2378 u112 112),Z3637⟩,⟨(R u82 Z906 82),Z1799,Z2690,Z3837⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3988,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,(R u48 Z2031 48),Z2989⟩,⟨⟨Z542,Z4081,Z542,Z542⟩,(R Z1391 u123 123),(R u48 (R u44 Z2228 44) 48),Z3335⟩,⟨Z722,(R u127 (R u95 Z1597 95) 127),(R u48 Z2459 48),Z3697⟩,⟨Z962,Z1866,(R (R Z2747 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4019 u23 23),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1239,Z2076,Z3071⟩,⟨⟨Z597,Z4147,Z597,Z597⟩,Z1432,(R Z2299 u61 61),Z3489⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3759⟩,⟨(R u82 Z1007 82),Z1898,Z2781,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),(R u98 Z1944 98),Z2898⟩,⟨⟨(R u1 Z424 1),Z4045,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R Z2116 u97 97),Z3222⟩,⟨Z651,Z1512,(R u48 Z2344 48),Z3579⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,Z2655,Z3808⟩⟩,⟨⟨⟨Z184,Z3975,Z184,Z184⟩,(R u95 Z1157 95),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2946⟩,⟨⟨(R Z510 u66 66),(R Z4064 u29 29),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1364 u31 31) u59 59),(R u44 Z2174 44),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z694,Z1542,(R u63 (R u48 Z2388 48) 63),Z3644⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),Z2696,Z3849⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4005,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,Z2043,Z2994⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,Z1399,(R u44 Z2233 44),Z3384⟩,⟨(R u7 Z729 7),Z1606,Z2513,Z3716⟩,⟨Z967,Z1874,(R (R Z2752 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u7 Z318 7),(R Z4024 u23 23),(R u7 Z318 7),(R u7 Z318 7)⟩,Z1265,Z2086,(R Z3093 u59 59)⟩,⟨⟨(R Z614 u108 108),Z4151,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1438,Z2320,Z3496⟩,⟨(R u48 Z793 48),(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R u82 Z1012 82),(R Z1903 u97 97),Z2788,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3961,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1088 18),Z1955,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4050 u29 29),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1325 82),(R u44 (R u34 Z2131 34) 44),(R (R Z3226 u125 125) u128 128)⟩,⟨Z657,Z1516,Z2362,Z3615⟩,⟨(R u82 (R u65 Z862 65) 82),Z1782,Z2670,Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3979,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,(R u48 Z2016 48),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z524,Z4071,Z524,Z524⟩,Z1369,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3319⟩,⟨Z704,Z1548,(R u63 Z2396 63),Z3665⟩,⟨Z926,(R u98 Z1829 98),Z2706,Z3861⟩⟩,⟨⟨⟨Z275,Z4010,Z275,Z275⟩,Z1227,Z2056,Z3001⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,Z1404,(R u48 (R u44 Z2241 44) 48),Z3447⟩,⟨(R u95 Z756 95),(R Z1631 u31 31),(R Z2539 u97 97),Z3726⟩,⟨(R u18 Z972 18),Z1881,Z2757,Z3897⟩⟩,⟨⟨⟨Z399,(R Z4029 u23 23),Z399,Z399⟩,Z1274,Z2093,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1442,(R (R Z2326 u111 111) u125 125),Z3519⟩,⟨Z804,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2623,Z3784⟩,⟨Z1053,(R u34 Z1911 34),Z2795,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3940,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1064,Z1929,Z2871⟩,⟨⟨(R Z404 u71 71),(R Z4034 u29 29),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1288,Z2103,Z3194⟩,⟨Z633,(R u95 Z1476 95),(R u48 Z2331 48),Z3559⟩,⟨Z815,Z1764,(R Z2644 u123 123),Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3966,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),(R Z1979 u55 55),Z2920⟩,⟨⟨(R u65 Z452 65),(R Z4057 u29 29),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1334 82),(R u98 Z2152 98),(R u63 Z3265 63)⟩,⟨Z667,Z1534,Z2375,Z3632⟩,⟨(R u82 Z901 82),(R Z1794 u97 97),Z2680,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3984,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1202,(R u48 Z2026 48),Z2971⟩,⟨⟨Z531,Z4076,Z531,Z531⟩,(R u95 Z1379 95),(R (R Z2222 u111 111) u123 123),Z3327⟩,⟨Z719,(R u127 (R u95 Z1592 95) 127),(R u48 (R u44 Z2446 44) 48),Z3684⟩,⟨Z952,Z1854,Z2732,Z3875⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4016,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1233,Z2065,Z3015⟩,⟨⟨Z564,Z4142,Z564,Z564⟩,Z1426,Z2283,Z3465⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3745⟩,⟨(R u82 Z997 82),Z1892,Z2776,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3945 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,(R u98 Z1938 98),(R Z2883 u55 55)⟩,⟨⟨(R u1 Z420 1),Z4039,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1302 18),(R Z2112 u97 97),(R Z3201 u61 61)⟩,⟨Z646,Z1490,(R u48 Z2341 48),Z3574⟩,⟨(R Z827 u112 112),Z1769,Z2652,Z3801⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,(R u82 Z1119 82),(R (R Z2007 u71 71) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z497,(R Z4061 u29 29),Z497,Z497⟩,Z1344,(R Z2166 u108 108),(R u63 Z3269 63)⟩,⟨Z674,Z1539,(R Z2379 u112 112),Z3639⟩,⟨(R u82 Z907 82),(R u44 (R u34 Z1801 34) 44),Z2691,Z3840⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3994,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1216,Z2034,Z2990⟩,⟨⟨Z543,Z4093,Z543,Z543⟩,Z1394,(R u48 (R u44 Z2229 44) 48),Z3337⟩,⟨Z723,(R u127 (R u95 Z1598 95) 127),Z2488,Z3703⟩,⟨Z963,Z1867,(R (R Z2748 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4020 u23 23),(R u7 Z307 7),(R u7 Z307 7)⟩,Z1251,Z2077,(R u44 Z3085 44)⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,Z1433,(R Z2300 u61 61),Z3491⟩,⟨(R u48 Z787 48),(R u34 Z1720 34),Z2594,Z3760⟩,⟨(R u82 Z1009 82),(R Z1899 u97 97),Z2782,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3956,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z2901⟩,⟨⟨(R u1 Z426 1),Z4046,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),Z2117,Z3223⟩,⟨Z652,Z1513,(R u48 Z2345 48),Z3602⟩,⟨(R u18 (R u1 Z838 1) 18),Z1779,Z2656,Z3810⟩⟩,⟨⟨⟨Z185,Z3976,Z185,Z185⟩,(R u95 Z1160 95),Z2011,Z2947⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,(R (R Z1366 u31 31) u59 59),(R u44 Z2179 44),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z695,Z1545,(R u63 (R u48 Z2390 48) 63),Z3651⟩,⟨(R u82 Z914 82),(R u44 (R u34 Z1813 34) 44),Z2697,Z3854⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2044,Z2995⟩,⟨⟨Z548,Z4107,Z548,Z548⟩,Z1400,(R u48 (R u44 Z2235 44) 48),Z3385⟩,⟨(R u7 Z735 7),Z1620,Z2525,Z3719⟩,⟨Z969,Z1875,Z2753,Z3886⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u23 23),(R Z4026 u23 23),(R (R u7 Z323 7) u23 23),(R (R u7 Z323 7) u23 23)⟩,Z1267,Z2088,Z3112⟩,⟨⟨(R Z615 u108 108),Z4152,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1439,(R (R Z2323 u111 111) u125 125),Z3500⟩,⟨(R u48 Z795 48),(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨Z1021,Z1905,Z2789,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3962,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1089 18),Z1958,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4051 u29 29),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1328 82),(R u44 (R u34 Z2132 34) 44),(R (R Z3227 u125 125) u128 128)⟩,⟨Z659,(R Z1525 u29 29),Z2363,Z3616⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,Z2671,Z3826⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3980,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1196,(R u48 Z2019 48),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z525,Z4072,Z525,Z525⟩,Z1370,(R (R Z2218 u108 108) u111 111),Z3321⟩,⟨Z705,(R u127 (R u95 Z1583 95) 127),(R u63 Z2398 63),Z3671⟩,⟨Z937,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z282,Z4012,Z282,Z282⟩,Z1228,(R Z2058 u112 112),Z3003⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,Z1407,(R u48 (R u44 Z2242 44) 48),Z3456⟩,⟨(R u95 Z762 95),(R u95 Z1634 95),(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨(R u18 Z974 18),Z1882,Z2761,Z3899⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4030 u23 23),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1277,Z2094,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,Z1443,(R Z2327 u125 125),Z3524⟩,⟨Z805,Z1746,Z2630,Z3787⟩,⟨Z1057,(R u34 Z1916 34),Z2802,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3942,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,(R u98 Z1932 98),Z2875⟩,⟨⟨Z405,Z4035,Z405,Z405⟩,(R u18 Z1293 18),Z2106,(R Z3198 u61 61)⟩,⟨(R Z639 u29 29),Z1481,(R u48 Z2332 48),Z3560⟩,⟨Z817,Z1765,(R (R Z2645 u119 119) u123 123),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),Z1985,Z2922⟩,⟨⟨Z455,(R Z4058 u29 29),Z455,Z455⟩,Z1337,(R u98 Z2160 98),(R u63 Z3266 63)⟩,⟨Z668,Z1535,(R Z2376 u112 112),Z3633⟩,⟨(R u82 Z902 82),(R Z1795 u97 97),Z2681,Z3833⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3985 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1205 u23 23),(R u48 Z2028 48),Z2972⟩,⟨⟨Z532,Z4077,Z532,Z532⟩,Z1381,(R u48 (R u44 Z2224 44) 48),Z3328⟩,⟨Z720,(R u127 (R u95 Z1594 95) 127),(R u48 (R u44 Z2448 44) 48),Z3686⟩,⟨Z953,Z1855,Z2736,Z3878⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4017 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1234,Z2067,Z3016⟩,⟨⟨Z593,Z4144,Z593,Z593⟩,Z1429,Z2285,Z3467⟩,⟨(R u48 Z784 48),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3756⟩,⟨(R u82 Z998 82),Z1893,Z2778,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3946,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1074,(R u98 Z1942 98),(R Z2884 u55 55)⟩,⟨⟨(R u1 Z421 1),Z4043,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),(R Z2114 u97 97),Z3220⟩,⟨Z648,(R Z1498 u125 125),(R u48 Z2342 48),Z3575⟩,⟨(R Z828 u112 112),Z1770,Z2653,Z3803⟩⟩,⟨⟨⟨Z173,Z3973,Z173,Z173⟩,(R u82 Z1120 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z498,(R Z4062 u29 29),Z498,Z498⟩,Z1349,Z2170,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z681,Z1540,(R Z2381 u112 112),Z3641⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z2692,Z3847⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,Z2040,Z2991⟩,⟨⟨Z544,Z4101,Z544,Z544⟩,Z1395,(R u48 (R u44 Z2230 44) 48),Z3339⟩,⟨Z724,(R u127 (R u95 Z1599 95) 127),Z2499,Z3704⟩,⟨Z964,Z1868,(R Z2749 u119 119),Z3883⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4022 u23 23),(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1256 u29 29),Z2080,(R u44 Z3087 44)⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,Z1436,(R Z2302 u61 61),Z3493⟩,⟨(R u48 Z790 48),(R u34 (R Z1729 u2 2) 34),Z2597,Z3761⟩,⟨(R u82 Z1010 82),(R Z1900 u97 97),Z2783,Z3917⟩⟩⟩,⟨⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R u18 Z1083 18),(R u98 Z1949 98),Z2904⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),(R u44 (R u34 Z2119 34) 44),(R (R Z3224 u125 125) u128 128)⟩,⟨Z653,Z1514,Z2354,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,Z2664,Z3813⟩⟩,⟨⟨⟨Z186,Z3977,Z186,Z186⟩,(R u95 Z1166 95),(R u48 Z2013 48),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z518,Z4068,Z518,Z518⟩,(R (R Z1367 u31 31) u59 59),(R Z2196 u59 59),Z3317⟩,⟨Z700,Z1546,(R u63 (R u48 Z2392 48) 63),Z3661⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z2699,Z3858⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4007,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1225,Z2047,Z2997⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1401,(R u48 (R u44 Z2236 44) 48),Z3390⟩,⟨(R Z747 u31 31),(R Z1629 u31 31),(R Z2537 u97 97),Z3722⟩,⟨Z970,Z1877,Z2755,Z3895⟩⟩,⟨⟨⟨Z394,(R Z4027 u23 23),Z394,Z394⟩,Z1268,Z2089,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z616 u108 108),Z4158,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1440,(R Z2324 u111 111),Z3505⟩,⟨(R u48 Z796 48),(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z1023,(R u34 Z1906 34),Z2793,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3963 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),Z1959,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4053 u29 29),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨Z663,Z1530,Z2364,Z3618⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,Z2673,Z3827⟩⟩,⟨⟨⟨Z194,(R Z3981 u23 23),Z194,Z194⟩,Z1197,(R u48 Z2020 48),Z2965⟩,⟨⟨Z528,Z4073,Z528,Z528⟩,(R u95 Z1372 95),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3323⟩,⟨Z714,(R u127 (R u95 Z1586 95) 127),(R u63 Z2399 63),Z3680⟩,⟨(R Z938 u23 23),(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,Z1229,(R Z2059 u112 112),Z3004⟩,⟨⟨Z559,Z4125,Z559,Z559⟩,Z1412,(R u44 Z2247 44),Z3460⟩,⟨(R (R Z772 u71 71) u111 111),(R u95 Z1637 95),(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨(R u18 Z981 18),Z1886,Z2763,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R Z401 u71 71),(R Z4031 u23 23),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1280,Z2096,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z620,Z4167,Z620,Z620⟩,Z1445,(R (R Z2328 u111 111) u125 125),Z3525⟩,⟨Z808,Z1751,Z2636,Z3789⟩,⟨Z1058,(R u34 Z1917 34),Z2804,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3943 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,(R u98 Z1936 98),(R Z2880 u55 55)⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,(R u18 Z1297 18),Z2109,(R Z3199 u61 61)⟩,⟨(R Z643 u29 29),(R u95 Z1484 95),(R u48 Z2333 48),Z3561⟩,⟨Z820,Z1766,(R (R Z2646 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3969,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),Z2932⟩,⟨⟨Z486,(R Z4059 u29 29),Z486,Z486⟩,Z1341,(R u98 Z2161 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z670,Z1536,(R Z2377 u112 112),Z3635⟩,⟨(R u82 Z903 82),(R Z1796 u97 97),Z2682,Z3835⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3986 u29 29),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,(R u48 Z2029 48),Z2978⟩,⟨⟨Z539,Z4078,Z539,Z539⟩,(R u95 Z1384 95),(R u44 Z2226 44),Z3333⟩,⟨Z721,(R u127 (R u95 Z1595 95) 127),(R u48 (R u44 Z2453 44) 48),Z3692⟩,⟨Z961,Z1860,Z2745,Z3880⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4018 u23 23) u29 29),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1235,Z2070,Z3017⟩,⟨⟨Z594,Z4145,Z594,Z594⟩,Z1430,(R Z2297 u61 61),Z3488⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3758⟩,⟨(R u82 Z1000 82),Z1894,Z2779,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3951,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,(R u98 Z1943 98),Z2897⟩,⟨⟨(R u1 Z423 1),Z4044,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),(R Z2115 u97 97),Z3221⟩,⟨Z650,Z1500,(R u48 Z2343 48),Z3578⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,Z2654,Z3806⟩⟩,⟨⟨⟨Z176,Z3974,Z176,Z176⟩,(R u82 Z1121 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z504,(R Z4063 u29 29),Z504,Z504⟩,(R (R Z1363 u31 31) u59 59),(R u44 Z2172 44),(R u63 Z3271 63)⟩,⟨Z685,Z1541,(R u63 (R u48 Z2385 48) 63),Z3642⟩,⟨(R u82 Z910 82),(R u44 (R u34 Z1810 34) 44),Z2693,Z3848⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4004,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1222,Z2041,Z2992⟩,⟨⟨Z545,Z4103,Z545,Z545⟩,Z1398,(R u44 Z2231 44),Z3341⟩,⟨(R u7 Z726 7),(R u95 Z1600 95),Z2511,Z3706⟩,⟨Z966,Z1872,(R (R Z2750 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4023 u23 23),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1260 u29 29),Z2083,(R u44 Z3091 44)⟩,⟨⟨(R Z613 u108 108),Z4150,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1437,Z2307,Z3495⟩,⟨(R u48 Z792 48),(R u98 Z1735 98),Z2598,Z3762⟩,⟨(R u82 Z1011 82),(R Z1901 u97 97),Z2787,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3960,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1087 18),(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4049,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1323 82),(R u44 (R u34 Z2128 34) 44),(R (R Z3225 u125 125) u128 128)⟩,⟨Z654,Z1515,Z2361,Z3614⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,Z2665,Z3816⟩⟩,⟨⟨⟨Z187,Z3978,Z187,Z187⟩,(R (R Z1178 u71 71) u119 119),Z2014,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z519,Z4069,Z519,Z519⟩,(R u95 Z1368 95),Z2211,Z3318⟩,⟨Z702,Z1547,(R u63 Z2394 63),Z3663⟩,⟨Z917,(R u98 Z1828 98),Z2700,Z3860⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4008,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1226,Z2053,Z2998⟩,⟨⟨Z554,Z4120,Z554,Z554⟩,Z1403,(R u48 (R u44 Z2240 44) 48),Z3445⟩,⟨(R u95 Z753 95),(R Z1630 u31 31),(R Z2538 u97 97),Z3725⟩,⟨(R u18 Z971 18),Z1880,Z2756,Z3896⟩⟩,⟨⟨⟨Z395,(R Z4028 u23 23),Z395,Z395⟩,Z1271,Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z617 u108 108),Z4160,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1441,(R (R Z2325 u111 111) u125 125),Z3517⟩,⟨(R u48 Z797 48),(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨(R (R Z1044 u23 23) u29 29),(R u34 Z1910 34),Z2794,(R Z3924 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3964,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),(R u7 Z1962 7),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4054 u29 29),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1331 82),(R u98 Z2148 98),(R u63 Z3235 63)⟩,⟨Z664,Z1532,Z2365,Z3619⟩,⟨(R u18 Z890 18),Z1791,Z2678,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3982 u23 23),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1199,Z2021,Z2966⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,(R u95 Z1373 95),(R (R Z2220 u108 108) u123 123),Z3324⟩,⟨Z716,(R u127 (R u95 Z1588 95) 127),(R u63 Z2401 63),Z3682⟩,⟨(R Z940 u23 23),(R Z1850 u108 108),(R (R Z2724 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨Z288,Z4014,Z288,Z288⟩,Z1230,(R Z2063 u112 112),Z3007⟩,⟨⟨Z561,Z4131,Z561,Z561⟩,Z1413,Z2276,Z3462⟩,⟨Z777,(R u95 Z1640 95),(R u34 (R u18 Z2560 18) 34),Z3739⟩,⟨(R u18 Z983 18),Z1887,Z2767,Z3901⟩⟩,⟨⟨⟨(R Z402 u71 71),(R Z4032 u23 23),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1282,Z2100,(R (R Z3123 u108 108) u128 128)⟩,⟨Z622,(R u95 Z1474 95),Z2329,Z3546⟩,⟨Z809,Z1752,(R (R Z2641 u119 119) u123 123),Z3791⟩,⟨Z1059,(R u34 Z1918 34),Z2805,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

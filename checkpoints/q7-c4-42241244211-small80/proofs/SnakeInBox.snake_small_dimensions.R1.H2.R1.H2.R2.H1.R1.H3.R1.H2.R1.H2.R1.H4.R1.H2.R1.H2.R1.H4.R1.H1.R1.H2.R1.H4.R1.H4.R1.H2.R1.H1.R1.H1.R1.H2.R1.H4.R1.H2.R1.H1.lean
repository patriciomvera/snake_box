import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2577098 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685090997) (lf 123709823844560) (lf 16241680498)) (node (lf 117108525703317) (lf 139101174472861) (lf 66528306159701) (lf 868453)) (node (lf 8043618171440365453450) (lf 14027432139) (lf 3490079) (lf 8043618171440365453450)) (node (lf 12416589993) (lf 1777753) (lf 3449251) (lf 12416589993))) (node (node (lf 11208302727) (lf 1515577) (lf 66527500754985) (lf 119858981978166)) (node (lf 118208171548823) (lf 614467) (lf 1693419988130136120) (lf 138555109113976)) (node (lf 12953313425) (lf 15101206733) (lf 3359035) (lf 12953313425)) (node (lf 7315267629) (lf 123709622493337) (lf 9664512016) (lf 7315267629))) (node (node (lf 11476885643) (lf 106115288703129) (lf 139104396091565) (lf 12885737536)) (node (lf 10330573028832560988180) (lf 1026937276964864194) (lf 1990843) (lf 10330573028832560988180)) (node (lf 1368227) (lf 133605361361107) (lf 3424585) (lf 1368227)) (node (lf 1450033) (lf 120410684874907) (lf 138548666662936) (lf 1450033))) (node (node (lf 3422773267) (lf 1548349) (lf 132507057856689) (lf 15369683030)) (node (lf 87421711769747) (lf 14564335817) (lf 3260675) (lf 87421711769747)) (node (lf 56628540203047) (lf 16443482325) (lf 3490145) (lf 56628540203047)) (node (lf 92484965266054652776169490) (lf 121510733455517) (lf 117658348077086) (lf 92484965266054652776169490)))) (node (node (node (lf 1597575) (lf 1499191) (lf 827491) (lf 119858445107246)) (node (lf 47830836387863) (lf 9298010295745849426076) (lf 136905641320629) (lf 16644874360)) (node (lf 10478164998020038606868) (lf 14832771277) (lf 3162407) (lf 10478164998020038606868)) (node (lf 1400875) (lf 66526963769429) (lf 3391869) (lf 1400875))) (node (node (lf 40134926016521) (lf 66524816023607) (lf 136905372803241) (lf 136351656640566)) (node (lf 100615985488019) (lf 1728707) (lf 136905641107641) (lf 100615985488019)) (node (lf 15100780697) (lf 16175079633) (lf 3350935) (lf 15100780697)) (node (lf 15906218155) (lf 136904298930329) (lf 10939990040) (lf 15906218155))) (node (node (lf 918828892453707914) (lf 136902151184537) (lf 1135037413527748780) (lf 138551351017536)) (node (lf 119309428007061) (lf 14430036103) (lf 1711436585663037532) (lf 119309428007061)) (node (lf 10773348927599370633250) (lf 8929188018558074372242) (lf 3424599) (lf 10773348927599370633250)) (node (lf 106114751783085) (lf 53332555817045) (lf 100066027552796) (lf 106114751783085))) (node (node (lf 12013756563) (lf 68723839311931) (lf 132506990739632) (lf 123159932829786)) (node (lf 102814874558603) (lf 1663051) (lf 3514795) (lf 102814874558603)) (node (lf 100616656707719) (lf 1540279456911474710) (lf 3309929) (lf 100616656707719)) (node (lf 100617462112403) (lf 139103322218701) (lf 10604068894) (lf 100617462112403)))) (node (node (node (lf 1335443) (lf 1396146674501730326) (lf 1876195) (lf 11677810734)) (node (lf 30238650327047) (lf 175926223011888) (lf 136905641074869) (lf 16241279078)) (node (lf 157232243359766) (lf 13960298694) (lf 3162419) (lf 157232243359766)) (node (lf 90068884478223274941366282) (lf 136903762043093) (lf 3383707) (lf 90068884478223274941366282))) (node (node (lf 221195) (lf 66524816023577) (lf 7315742763) (lf 123157785346106)) (node (lf 118208171532423) (lf 1646787) (lf 136905573990584) (lf 118208171532423)) (node (lf 1008893188419813520) (lf 8855446076609772716176) (lf 3506497) (lf 1008893188419813520)) (node (lf 15906218125) (lf 1558296054712647754) (lf 13087473688) (lf 15906218125))) (node (node (lf 1215997189231296518) (lf 1531963) (lf 876647) (lf 1876163)) (node (lf 32437673631771) (lf 7047094345) (lf 14020088509751603462204) (lf 32437673631771)) (node (lf 1482921) (lf 7852433429) (lf 3391835) (lf 1482921)) (node (lf 132504104607919) (lf 68725718605853) (lf 123155772080156) (lf 132504104607919))) (node (node (lf 1220629) (lf 106115557187765) (lf 1990771) (lf 136354072559706)) (node (lf 102815008776331) (lf 13758980235) (lf 3277077) (lf 102815008776331)) (node (lf 819750800901554310) (lf 119311441748119) (lf 3359091) (lf 819750800901554310)) (node (lf 8929061900174174208146) (lf 8265136760400524181660) (lf 1597603) (lf 8929061900174174208146)))) (node (node (node (lf 2617319431) (lf 101167352135846) (lf 7047274595) (lf 102266795671606)) (node (lf 100615582834835) (lf 12953559217) (lf 9298276040562678857908) (lf 16241279082)) (node (lf 12953313437) (lf 1712209) (lf 3408183) (lf 12953313437)) (node (lf 837765199746654370) (lf 136903762043081) (lf 102264245534736) (lf 837765199746654370))) (node (node (lf 5033385995) (lf 106115288719529) (lf 7181262891) (lf 136351925076026)) (node (lf 7895918115861830975622) (lf 1745097) (lf 2072819) (lf 7895918115861830975622)) (node (lf 319523) (lf 63228026183699) (lf 3260741) (lf 319523)) (node (lf 96768768688294) (lf 121510733439179) (lf 10201382936) (lf 96768768688294))) (node (node (lf 1543675923) (lf 1414162721943142426) (lf 7584161873) (lf 1597546)) (node (lf 32437673615371) (lf 99135754527527676485877768) (lf 1139544861982818492) (lf 32437673615371)) (node (lf 1876149) (lf 14295916693) (lf 3318163) (lf 1876149)) (node (lf 1466419) (lf 53332555702301) (lf 138548935098396) (lf 1466419))) (node (node (lf 117108257235091) (lf 106115557138589) (lf 1666395090623021106) (lf 136354475212896)) (node (lf 120409073868939) (lf 7315497035) (lf 3490077) (lf 120409073868939)) (node (lf 7046766601) (lf 972895731106496662) (lf 3309941) (lf 7046766601)) (node (lf 12416622771) (lf 193520556802136) (lf 835619) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 12416622741) (lf 63229100089443) (lf 16912769148)) (node (lf 117110136348821) (lf 139100905971869) (lf 112434676543674628493180980) (lf 1876074)) (node (lf 8043618172539877081226) (lf 14832738507) (lf 3522847) (lf 8043618172539877081226)) (node (lf 15637815465) (lf 66526963769431) (lf 3506553) (lf 15637815465))) (node (node (lf 11208417415) (lf 35737953558581) (lf 66527500509225) (lf 123157516910646)) (node (lf 100615582834823) (lf 811075) (lf 1693419987324829752) (lf 100615582834823)) (node (lf 15101075615) (lf 16174948557) (lf 3391803) (lf 15101075615)) (node (lf 7315365933) (lf 136903762026649) (lf 9664544784) (lf 7315365933))) (node (node (lf 13624369291) (lf 136902151184565) (lf 132507057627309) (lf 12885770304)) (node (lf 10330573028832560988168) (lf 1630279) (lf 1794235) (lf 10330573028832560988168)) (node (lf 1400995) (lf 120410953375891) (lf 3342667) (lf 1400995)) (node (lf 35737416622097) (lf 14698504347) (lf 86871887822876) (lf 35737416622097))) (node (node (lf 10403111059) (lf 35738222026805) (lf 132507057660081) (lf 14362132566)) (node (lf 87421711769739) (lf 15638077641) (lf 3293443) (lf 87421711769739)) (node (lf 88859811084653856798556166) (lf 1761367) (lf 3514795) (lf 88859811084653856798556166)) (node (lf 92487031301390908245950482) (lf 121510733389981) (lf 119857371365406) (lf 92487031301390908245950482)))) (node (node (node (lf 1204363) (lf 31339772796951) (lf 860261) (lf 123156980039726)) (node (lf 47832447000599) (lf 1581121) (lf 134706483601589) (lf 16913309820)) (node (lf 10478164998020038606860) (lf 15906513101) (lf 3309863) (lf 10478164998020038606860)) (node (lf 58827831877675) (lf 66526963769417) (lf 3416479) (lf 58827831877675))) (node (node (lf 900812294115631238) (lf 66524279136281) (lf 1080992018976014504) (lf 138550679928886)) (node (lf 118208171532435) (lf 1859779) (lf 136904835801273) (lf 118208171532435)) (node (lf 12953264273) (lf 16174948497) (lf 3375425) (lf 12953264273)) (node (lf 12685025453) (lf 136903761928345) (lf 100065759117336) (lf 12685025453))) (node (node (lf 2080514059) (lf 7084382990303170461848) (lf 925803) (lf 14362894422)) (node (lf 14564139161) (lf 963880284776317062) (lf 1711436585663037500) (lf 14564139161)) (node (lf 1384611) (lf 8929206032956583854226) (lf 3490135) (lf 1384611)) (node (lf 132503030849709) (lf 53332555817037) (lf 102265050841116) (lf 132503030849709))) (node (node (lf 14161240211) (lf 68723570860061) (lf 1085497268139327664) (lf 15369715802)) (node (lf 120407060603019) (lf 58829979607051) (lf 3547567) (lf 120407060603019)) (node (lf 100617059360903) (lf 1540279456911376406) (lf 3309933) (lf 100617059360903)) (node (lf 133602945179827) (lf 123709890863261) (lf 136350046027806) (lf 133602945179827)))) (node (node (node (lf 1597587) (lf 1396146124410372118) (lf 1908965) (lf 131953073193006)) (node (lf 47830836371463) (lf 175926222979120) (lf 139104664330421) (lf 16643981414)) (node (lf 10671571094) (lf 1704138) (lf 3277107) (lf 10671571094)) (node (lf 102816082665643) (lf 119311441764505) (lf 83572547584016) (lf 102816082665643))) (node (node (lf 352267) (lf 106115288719541) (lf 59930565173323) (lf 12483084346)) (node (lf 118209782210711) (lf 1679555) (lf 1121530463204868280) (lf 118209782210711)) (node (lf 1008911880251736208) (lf 1728595) (lf 3522881) (lf 1008911880251736208)) (node (lf 1433647) (lf 1558296054712647706) (lf 117657945423896) (lf 1433647))) (node (node (lf 1187857) (lf 1414163272303001642) (lf 876591) (lf 835651)) (node (lf 50029859676187) (lf 5436416009) (lf 16980484317) (lf 50029859676187)) (node (lf 1876137) (lf 14564368595) (lf 3440987) (lf 1876137)) (node (lf 132503030849681) (lf 68725987057749) (lf 10469818396) (lf 132503030849681))) (node (node (lf 10182981059645553156114) (lf 106115557187757) (lf 64329148424243) (lf 138553095848026)) (node (lf 120407194820747) (lf 14698504331) (lf 3375385) (lf 120407194820747)) (node (lf 3825541159) (lf 119311441649815) (lf 3391859) (lf 3825541159)) (node (lf 3825639475) (lf 1843297) (lf 14362632278) (lf 3825639475)))) (node (node (node (lf 188423) (lf 101167352135830) (lf 7047274535) (lf 105565330604086)) (node (lf 118207768879251) (lf 12953526449) (lf 2039929) (lf 16643981418)) (node (lf 15100797085) (lf 53331750395921) (lf 3424567) (lf 15100797085)) (node (lf 837764100167843978) (lf 119311441666201) (lf 13087408144) (lf 837764100167843978))) (node (node (lf 5033517067) (lf 136902151184567) (lf 1941613) (lf 138550948364346)) (node (lf 7896026202252887867526) (lf 1876169) (lf 2072795) (lf 7896026202252887867526)) (node (lf 352291) (lf 120410953392339) (lf 3293509) (lf 352291)) (node (lf 11812593834) (lf 14832853203) (lf 10201415704) (lf 11812593834))) (node (node (lf 1812111379) (lf 12550824107) (lf 7584161841) (lf 16107724912)) (node (lf 50029859659787) (lf 14027399367) (lf 3162371) (lf 50029859659787)) (node (lf 1026919682631073954) (lf 14832836821) (lf 3375457) (lf 1026919682631073954)) (node (lf 32439284441139) (lf 68725987057693) (lf 100066161770526) (lf 32439284441139))) (node (node (lf 99516339626131) (lf 139101174472885) (lf 1099011914909499570) (lf 138553498501216)) (node (lf 8043492070650799079562) (lf 6241787981) (lf 3359007) (lf 8043492070650799079562)) (node (lf 11879653543) (lf 118761685926038) (lf 3252619) (lf 11879653543)) (node (lf 12685058227) (lf 193520556802128) (lf 1335398) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 106993846205060452603936802) (lf 13087653934)) (node (lf 1237015) (lf 139100905906333) (lf 139104933028083) (lf 16108003440)) (node (lf 1286173) (lf 15906480331) (lf 3178789) (lf 1286173)) (node (lf 15637881001) (lf 53332287348761) (lf 3187075) (lf 15637881001))) (node (node (lf 13355901063) (lf 35737953558569) (lf 108807456308923179341512744) (lf 12214648886)) (node (lf 118207768879239) (lf 1630403) (lf 136905641238745) (lf 118207768879239)) (node (lf 10537345169) (lf 15101206729) (lf 3506491) (lf 10537345169)) (node (lf 11879686315) (lf 136904298930377) (lf 85772107743256) (lf 11879686315))) (node (node (lf 13624500363) (lf 136901614280857) (lf 1135039063399366828) (lf 133053792796736)) (node (lf 12416393367) (lf 12027736542807803314182) (lf 138554707230906) (lf 12416393367)) (node (lf 1466531) (lf 133605092909203) (lf 3359063) (lf 1466531)) (node (lf 35737416605713) (lf 990912328639266970) (lf 10940022812) (lf 35737416605713))) (node (node (lf 12013723795) (lf 35738222026797) (lf 132506789224625) (lf 14362165334)) (node (lf 102814874558611) (lf 15638143177) (lf 3326211) (lf 102814874558611)) (node (lf 100617059377319) (lf 1540279456911474758) (lf 3539297) (lf 100617059377319)) (node (lf 92487031319405306755432466) (lf 139103322218709) (lf 123155906297886) (lf 92487031319405306755432466)))) (node (node (node (lf 1335435) (lf 1396146674501828646) (lf 893029) (lf 15369355310)) (node (lf 30238650327059) (lf 35738222010417) (lf 139104933028053) (lf 868454)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 3244331) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 66526963769369) (lf 3441021) (lf 58827831894059))) (node (node (lf 1138699) (lf 66524816023605) (lf 1117020815994978472) (lf 117660227125306)) (node (lf 118209782145171) (lf 630857) (lf 136905574121688) (lf 118209782145171)) (node (lf 15101075609) (lf 132506252353741) (lf 3408193) (lf 15101075609)) (node (lf 15906250925) (lf 9150593986187708924056) (lf 102264782405656) (lf 15906250925))) (node (node (lf 2080514055) (lf 9150418326558640242840) (lf 925799) (lf 14631329882)) (node (lf 7969822186296669536392) (lf 5436416071) (lf 1711436585662906428) (lf 7969822186296669536392)) (node (lf 1482915) (lf 8929206034056095482002) (lf 3539287) (lf 1482915)) (node (lf 106114751783081) (lf 68725987057755) (lf 13087506460) (lf 106114751783081))) (node (node (lf 14161436819) (lf 68723839311925) (lf 132506990543024) (lf 14630568026)) (node (lf 102815008776339) (lf 12175328511995280900106) (lf 3244303) (lf 102815008776339)) (node (lf 783718705347707014) (lf 1540278906820018198) (lf 3342701) (lf 783718705347707014)) (node (lf 102816619585683) (lf 139103053717661) (lf 11678277678) (lf 102816619585683)))) (node (node (node (lf 873787397950750854) (lf 101717107859607) (lf 1941733) (lf 133052584837166)) (node (lf 47832447049751) (lf 106115557171377) (lf 9150688575524852891828) (lf 16912449638)) (node (lf 10671595673) (lf 1704134) (lf 3309875) (lf 10671595673)) (node (lf 96218878664843) (lf 123709622509769) (lf 10939924496) (lf 96218878664843))) (node (node (lf 614411) (lf 101717107974297) (lf 59930564976683) (lf 12483117114)) (node (lf 118209782145159) (lf 1745091) (lf 136904768684216) (lf 118209782145159)) (node (lf 1008911880251703440) (lf 63228026200147) (lf 3547567) (lf 1008911880251703440)) (node (lf 3288719399) (lf 1558296054712582170) (lf 119856968712216) (lf 3288719399))) (node (node (lf 5436219409) (lf 1414163272303001626) (lf 843823) (lf 1597542)) (node (lf 50031738724379) (lf 7047159881) (lf 16980484285) (lf 50031738724379)) (node (lf 1482925) (lf 14832804051) (lf 3490139) (lf 1482925)) (node (lf 132504104607917) (lf 53332555767837) (lf 10469851164) (lf 132504104607917))) (node (node (lf 86321931657363) (lf 103916399665309) (lf 1666395641519816786) (lf 15033221216)) (node (lf 120409073901723) (lf 981896882577490058) (lf 3490073) (lf 120409073901723)) (node (lf 7046766631) (lf 118211661586583) (lf 3424627) (lf 7046766631)) (node (lf 7852171315) (lf 1585320401323098192) (lf 14631067738) (lf 7852171315)))) (node (node (node (lf 319495) (lf 101167352037526) (lf 6913024071) (lf 13087719478)) (node (lf 87421443301511) (lf 106115490054320) (lf 1693419988130267224) (lf 16912449642)) (node (lf 12953313433) (lf 62128917192777) (lf 3506487) (lf 12953313433)) (node (lf 3288703019) (lf 136903762043033) (lf 119856431841296) (lf 3288703019))) (node (node (lf 11476770955) (lf 136901614297257) (lf 110016382146554406048989228) (lf 119859653066816)) (node (lf 7896026205551422750854) (lf 1745101) (lf 2072763) (lf 7896026205551422750854)) (node (lf 417827) (lf 133605092925651) (lf 3342661) (lf 417827)) (node (lf 11812593830) (lf 121510733439131) (lf 133051108442136) (lf 11812593830))) (node (node (lf 3422724115) (lf 12550758555) (lf 7583965233) (lf 16241942642)) (node (lf 50031738740763) (lf 14564270279) (lf 3187075) (lf 50031738740763)) (node (lf 1368103) (lf 16443449557) (lf 3408225) (lf 1368103)) (node (lf 63225878470707) (lf 123709890978005) (lf 102265185058846) (lf 63225878470707))) (node (node (lf 117108525670547) (lf 106115557073053) (lf 2007157) (lf 835685)) (node (lf 8043618172539944263826) (lf 7315529805) (lf 3408159) (lf 8043618172539944263826)) (node (lf 12416524455) (lf 118761685827734) (lf 3375481) (lf 12416524455)) (node (lf 12148170901) (lf 193520556769360) (lf 868387) (lf 12148170901))))) (node (node (node (node (lf 1335431) (lf 16443220149) (lf 125359560868002) (lf 117659421818926)) (node (lf 30238650343447) (lf 7084401006900703232156) (lf 136905641320661) (lf 16242221170)) (node (lf 51131384569877) (lf 13758980237) (lf 3227941) (lf 51131384569877)) (node (lf 15637749897) (lf 66526426882073) (lf 3375485) (lf 15637749897))) (node (node (lf 13356032135) (lf 35737953558553) (lf 136905372803273) (lf 12214681654)) (node (lf 118209782161559) (lf 1663171) (lf 136905641238713) (lf 118209782161559)) (node (lf 12953297049) (lf 16174948553) (lf 3522875) (lf 12953297049)) (node (lf 12684992683) (lf 123709622395033) (lf 86871619387416) (lf 12684992683))) (node (node (lf 918828891648401546) (lf 136902151184553) (lf 1080994217999302828) (lf 136352327729216)) (node (lf 14563877015) (lf 14430052551) (lf 2072701) (lf 14563877015)) (node (lf 1859747) (lf 8043744303020015894674) (lf 3408215) (lf 1859747)) (node (lf 35737416572945) (lf 1810525) (lf 95667980976156) (lf 35737416572945))) (node (node (lf 14161207443) (lf 35738222026781) (lf 132506990739664) (lf 136353804124246)) (node (lf 120407060603027) (lf 15638012041) (lf 3449251) (lf 120407060603027)) (node (lf 96218610196615) (lf 12617969311018801217558) (lf 3162467) (lf 96218610196615)) (node (lf 102816619602099) (lf 123709890928797) (lf 10604036126) (lf 102816619602099)))) (node (node (node (lf 1597579) (lf 1396146674501828630) (lf 958565) (lf 11677777966)) (node (lf 47830836371475) (lf 175926223011896) (lf 139104933028021) (lf 16107044966)) (node (lf 1302559) (lf 14027415751) (lf 3326251) (lf 1302559)) (node (lf 58827831861259) (lf 123709622509781) (lf 3539325) (lf 58827831861259))) (node (node (lf 106507) (lf 66524816023593) (lf 7315742795) (lf 119859250413626)) (node (lf 100615985488007) (lf 11953940565911115726914) (lf 136905574121656) (lf 100615985488007)) (node (lf 864778000343957648) (lf 132506252353737) (lf 3440961) (lf 864778000343957648)) (node (lf 15906349229) (lf 1794139) (lf 105563317338136) (lf 15906349229))) (node (node (lf 3154370577) (lf 9150449853405299277976) (lf 925743) (lf 15033983072)) (node (lf 1269787) (lf 5973352521) (lf 1711436585126035516) (lf 1269787)) (node (lf 1417385) (lf 6241820693) (lf 3359067) (lf 1417385)) (node (lf 132503030849705) (lf 53332555816989) (lf 119857237147676) (lf 132503030849705))) (node (node (lf 7748434236364146507923) (lf 68723839311901) (lf 132506722107568) (lf 14630600794)) (node (lf 120407194820755) (lf 14698520779) (lf 3178773) (lf 120407194820755)) (node (lf 819747502366670982) (lf 119311441748167) (lf 3285391) (lf 819747502366670982)) (node (lf 133602945163411) (lf 139103053652125) (lf 12215148598) (lf 133602945163411)))) (node (node (node (lf 73735) (lf 100617327796375) (lf 2007269) (lf 138550143057966)) (node (lf 87421443301523) (lf 12953559225) (lf 9298262528114529304756) (lf 16107044970)) (node (lf 10671595665) (lf 1654982) (lf 3359031) (lf 10671595665)) (node (lf 102816082649227) (lf 136904298930391) (lf 100065222246416) (lf 102816082649227))) (node (node (lf 2885902347) (lf 136901614297269) (lf 7181459531) (lf 133053390143546)) (node (lf 6715326495144419672198) (lf 1679561) (lf 1121530463204868280) (lf 6715326495144419672198)) (node (lf 1008911880117485712) (lf 63228026216531) (lf 3178821) (lf 1008911880117485712)) (node (lf 97318524510375) (lf 1558295504352788506) (lf 123155503644696) (lf 97318524510375))) (node (node (lf 14027202705) (lf 1414163272302936090) (lf 1974385) (lf 868419)) (node (lf 32437673615379) (lf 7047028745) (lf 139104664527037) (lf 32437673615379)) (node (lf 1876141) (lf 16443416787) (lf 3539291) (lf 1876141)) (node (lf 132504104607913) (lf 68725987057741) (lf 136349911810076) (lf 132504104607913))) (node (node (lf 99516071190675) (lf 139100906021021) (lf 1666395641519816754) (lf 15033253984)) (node (lf 120409073868947) (lf 5436448843) (lf 3522841) (lf 120409073868947)) (node (lf 3825606697) (lf 118761685926086) (lf 3506547) (lf 3825606697)) (node (lf 7852204085) (lf 1585320401323098192) (lf 15033720928) (lf 7852204085)))) (node (node (node (lf 4764917767) (lf 100617260679318) (lf 1908841) (lf 117659958689846)) (node (lf 100615985504407) (lf 581699) (lf 1693419988130267192) (lf 138554706460786)) (node (lf 15100797081) (lf 53331750363153) (lf 3522871) (lf 15100797081)) (node (lf 7315234859) (lf 136904298930389) (lf 123154966773776) (lf 7315234859))) (node (node (lf 13624254603) (lf 136901614297241) (lf 139104396091597) (lf 123158187999296)) (node (lf 1253401) (lf 1876181) (lf 1990875) (lf 1253401)) (node (lf 811043) (lf 118211795902611) (lf 3342663) (lf 811043)) (node (lf 11745444006) (lf 14698569931) (lf 136349643374616) (lf 11745444006))) (node (node (lf 1812127763) (lf 846779546229620890) (lf 132507057856721) (lf 123159664394326)) (node (lf 50031738707979) (lf 15638012103) (lf 3227907) (lf 50031738707979)) (node (lf 56628540153895) (lf 14564368533) (lf 3440993) (lf 56628540153895)) (node (lf 63225610002451) (lf 123709890977997) (lf 105563719991326) (lf 63225610002451))) (node (node (lf 99516339658901) (lf 139101174472877) (lf 68727597867123) (lf 1876070)) (node (lf 8043618172539944263818) (lf 5436448781) (lf 3440927) (lf 8043618172539944263818)) (node (lf 15637749927) (lf 118211594469526) (lf 3424633) (lf 15637749927)) (node (lf 16443154611) (lf 15101272273) (lf 1335402) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a351c2e10581 0x183a352c31705b6 0x184a227c68f089e 0x113e227844d08aa) (w 0x14ac27dc59109f5 0x16e2353c1110c27 0x164429546a9871a 0x1ab606e81108d57)) (q (w 0xa4c299c4eb0a65 0x1a4c35486748d5f 0x1ac62c0857e8d53 0xa4c24f86b38a5e) (w 0xe6e1cd82c08d6b 0x15fc35bc5810abd 0x1ae625083fd0aff 0x1aee33680dd0c65))) (q (q (w 0x148235ec4fb0ab5 0x1afe2ad85218b22 0xb0c18b46c184ae 0x1b1618086a28d87) (w 0xc0418a46c7862a 0x140e27585028d93 0x1ab2365c3190629 0xb0c18a46cd812a)) (q (w 0x1b46042821a8d9f 0x1a3e22584510d1d 0xc5a363c6c7062d 0x161428846d385e6) (w 0x5240f185050a23 0x1b56059811283c7 0x10b236bc2290419 0x81424c46d985be)))) (q (q (q (w 0x11bc18584688933 0xb6c170837c8db7 0xb6c19182c08dbb 0x1b860e581ba8dbf) (w 0x94c371c5210a55 0x1b9e134828f0dcb 0x1ba62c4858b0ab9 0x192e32585f30029)) (q (w 0x14c42b0c5630ac1 0x146a376c3fb0dd7 0x1af41fd44e789ce 0x16242c5852c8a37) (w 0x153a378c2910ddf 0x1bce2ad854f8b22 0x13f4291c58b0a45 0x19342fa80148deb))) (q (q (w 0x19362a785868beb 0x5237bc6ed0521 0xb022fbc5f70c9e 0xe6a327c3e907ca) (w 0x1bac148439b8726 0x3fc00580fc8df3 0x3fe19082c081fb 0x1282190c5910a2d)) (q (w 0x14cc14845178d66 0x1bf6190852a8df7 0x152237fc4e90a39 0xdac380c4ff0b02) (w 0x1c162c885448e07 0x52383c4e709fd 0x6ea2f7c61d0bde 0xe0c314461d832a))))) (q (q (q (q (w 0x156a384c6230c3e 0x162c2c4470b8e0a 0x13a627485008b13 0x56a280c6ab0a89) (w 0xaba2a2c6610be6 0x180c0ad45f38a6e 0x198625e86038d16 0x12c2345c197037d)) (q (w 0xd0c1bd4485890a 0x5040a2821e8d57 0xa94154837e8e1b 0x1c460e8829c8e1f) (w 0x1542389c5230a31 0x151e2a387158b16 0x11b238bc2c70629 0xa941654719887e))) (q (q (w 0x1954226865a8e37 0xb2e16583148e3b 0x1c7e13482670bb1 0x1c8631982670ba5) (w 0x17b62f686050029 0x1816387870d0029 0x1c362e880d30cd1 0x11ba391c1970375)) (q (w 0xcfc1bd47258dbe 0x5b21c9c3930e4f 0xb8c216416d8282 0x1a5a394c46d08d2) (w 0x6f2395c451089a 0x12ba0e6c165039a 0x86a396c413082e 0x11ba397c09903da)))) (q (q (q (w 0x19da170c2e105ca 0xcc2305c60b08a6 0x932398c2b9057a 0xa4a399c14f02aa) (w 0x16042ba47358386 0x15c62c885708aeb 0x11bc234830b0891 0xc522c8c153030a)) (q (w 0xaa41bc47378592 0x1bbc1474379854a 0x162c28c4739899a 0x1cee20a84488a33) (w 0x136a361c2e90d85 0x4282873d8b0a 0x1204250473f8292 0x1d061c684a08903))) (q (q (w 0x190a2b9c58b0ae5 0x23a1c69b0452 0x1c6a26dc4dd09b6 0x9418a44dd85b6) (w 0xc5c26e83128e8b 0x6f40d2819a89bb 0x50c0df41a5837e 0x16fa0d2c1a50282)) (q (w 0xa723a3c2270452 0x53c0a881d70512 0x1d2619382c08513 0x1332275c4eb0a4d) (w 0x8ac3a0452788fe 0x1d2e05581128e83 0x44a3a6c0850225 0x8a4149474f8152)))))) (q (q (q (q (q (w 0x5740c481be8ea3 0x1c4e389820c8ea7 0x83a3aac35d0929 0x6ea37ec28f0dfa) (w 0x6ea3abc1a70356 0x1040df417b82f6 0x77412a4759834a 0x118e23184468eb7)) (q (w 0x86a3aec3290801 0x8ac323475f83b2 0x1d8601181128c8f 0xb021efc3df0581) (w 0x1b741bd876386b6 0xb1c18847658612 0x1da602081ba8ecf 0x10b2077c0ef0225))) (q (q (w 0x60e233846d0306 0xb023b5c2c906fd 0x14642a843a5874a 0x1db61aa82c08a33) (w 0x12b425a8205092d 0xf761ee83de8edf 0x3fa1efc0430625 0xca418840ff864a)) (q (w 0x86c0be816c8ee3 0x16a400a4773843e 0x1cf429b45a98b62 0x5229bc2af0002) (w 0xcbc160414b8296 0x101e2088406865f 0x12c2208c6f907f1 0xfe20c2c4ad030a)))) (q (q (q (w 0x22408845b18d7a 0x1cf60f4821a8df3 0x83a2c5c58b09f9 0xcdc0ee83b30a32) (w 0x1dd61cb837a8a33 0x112228bc517051d 0x75c2344449861a 0x1dde38583fc83af)) (q (w 0x162c2a8477986d6 0xe9c1d082c08aa3 0x70420f846e8743 0xa4c2c5c4a3074f) (w 0xe7c1d2477b8462 0xcb6196832e873f 0x11bc23381ad0891 0xe9635e83fc865f))) (q (q (w 0xed2224c0d10221 0x5ec0df46bd879a 0x1df6174831282f7 0x1dfe1d986f307f1) (w 0xbb427285290a85 0x1bfc2a542ed8002 0x1bfe383820e8a87 0x1adc1fc47818222)) (q (w 0xe9408845498a92 0x2543818110874b 0x185c13b85c68d6f 0xaba13bc3cd079e) (w 0x1bbc267453d8a7a 0x156c18c83fa8b8f 0xca418946178626 0x1c0e22f84ac8ddf))))) (q (q (q (q (w 0x147a2a5c5630a95 0xca418a451f8a6a 0xddc012837a8f07 0x1e1e11f84b08f0b) (w 0xfea3c4c3970801 0x254088478b8de6 0x1e3e38184008f1b 0x120c29d85590af1)) (q (w 0x3741da4483855e 0xfd638583f48af3 0xddc1bf80a70759 0x14ee29d82ae875b) (w 0x15523c8c3a30961 0x25410745558ac6 0x1e56359828e8f27 0xff23cbc2610539))) (q (q (w 0x8ec25847998632 0x51e0a384068f37 0x5c20f8c14503e1 0xaa41a341718282) (w 0x101e20b8494868f 0xd2a24ac417092d 0x50c0cc434b8552 0x66e0a1819a8333)) (q (w 0xd321a4c2a90691 0x5040b7434d8552 0x125e20986d882df 0xbd224cc4170931) (w 0x105422342f5854e 0x1b1615386c4888f 0x1112215c4130855 0x104c2164445882a)))) (q (q (q (w 0x1b6620b8754885b 0x10920c8c13b0321 0x4f40f244258816 0x78609e81e083cb) (w 0x58a206c40d0879 0xa7c16241638272 0x4fe09f8404853f 0x118a162c09b0725)) (q (w 0xa9436f4393882a 0x78e09e81e2880b 0xbb221ec70f0ec9 0x3c16542a18542) (w 0xbb615287248597 0x2231c4e30001 0x137c00044e389ca 0x6270800089bf))) (q (q (w 0x522270c5050291 0x14e415741498a0e 0x16042a082d8855f 0x13962b184f485b3) (w 0x13da27ac56309f1 0x16142b344f78a6a 0x14162c2850889f3 0x52226fc57b09bd)) (q (w 0x15bc00041498af6 0xabe2b782ae8003 0x14ea231c55908c5 0x14a428745078ab2) (w 0x138e29484e28a13 0x520a0c1410029 0x50c00a414d829a 0x5160a280148287))))))) (q (q (q (q (q (q (w 0x52287c5fb0029 0x171400a45298c02 0x14e62ff80148a6b 0x56a00ac5950029) (w 0x340ad4007800e 0x46008815a801b 0x4fa0adc5f102b5 0x51a09fc4090546)) (q (w 0x5fc24b41478556 0x56e328815a8547 0x143a155c30b0725 0x197429443938caa) (w 0x125e2e685348813 0x52287c6590a71 0xc16540158b36 0x14a616183108597))) (q (q (w 0x6b40a7842d08dd 0x14e60c185358e76 0x14ee30884510c1d 0x150600680070289) (w 0xa3a2acc2f10625 0xc34236456384ce 0xed421a84d08acf 0x148c38a858904ae)) (q (w 0x1456231851489a3 0x1e322b7c2ef0625 0x10fc0c1457b81a6 0x11bc0d6873a8b03) (w 0x19341da458588ce 0x9ac1e880d5099e 0x166e03383468b2b 0x171614986b30945)))) (q (q (q (w 0x11b423381c1083e 0x4400385ec8b9b 0x1408045f1801a 0x155c0e086fa8bf7) (w 0x17fe1da843b08da 0xec2300c2210f2d 0x91c2f8464d8efa 0xeca328c60d0486)) (q (w 0x10cc264465d8aa2 0x10ce2c483b108ea 0xbd236fc71b0629 0xa4a37dc3130596) (w 0x1bc426645018a02 0x1bc623f83d104de 0x1b42392c08b06d1 0x141c2b546d183b2))) (q (q (w 0x3320d1c1a3081a 0x14ac3bd456b8056 0x1d5627f84fb0d62 0xdea3b2c329089d) (w 0x11f4258477d8666 0x154a3cbc4cd0442 0x18342f845538aea 0xfb41f782c08aeb)) (q (w 0xddc033834a87df 0xb6c23345f186fa 0xb8c23442db85be 0x1ba41fc460d88da) (w 0xfe23cfc4cd0f3b 0x10423d0c28f0dd6 0x146c08847a384ce 0x1e96034821a8a37))))) (q (q (q (q (w 0xf861f183e10581 0x5260a4850d0321 0x87c10e81f903e1 0x14361a986c487c7) (w 0xb02362c4270581 0xb023d3c3990722 0x1a8a3d4c3ab0746 0x1dba351c35b0612)) (q (w 0xa3a3b7c2b9084e 0x9a414847ab84d2 0x123c11b84ae8f5b 0x1ec60f6821e8f5f) (w 0x10423d9c2370961 0x12243d947b584d2 0x1ede04381108f67 0x14a23dcc2730539))) (q (q (w 0x153c1b283b105d2 0xc1418945298e0a 0xdbe1b786c68f77 0xa8429f82ad053d) (w 0x7c01c805f09c6 0xda41b283b10766 0xe624884b0803f 0x5b202fc3570581)) (q (w 0xe14392429f8852 0x7e19b801e855b 0x14fe15c82c70be1 0x116e251845b0525) (w 0xec223bc75f08ed 0x15fc1fc45f18d86 0x14a619b85288aff 0xdea0f1c1f303c5)))) (q (q (q (w 0x119a0f9c345015a 0xc8c3a446c3860a 0x1c9619387668d8f 0x11ba3a4c34506f5) (w 0x10ec235475f8302 0xc1429a446b899e 0x14d63618584860b 0x1612182c3050305)) (q (w 0xc9c15b831505be 0x1b0e181876c8b0b 0x7a3b3c3230add 0xfe42ad87050a9e) (w 0x78628981e0803f 0x144e13481dd0df9 0x1b2e2ad86cb07f9 0x15da37ec3530695))) (q (q (w 0xc2c16045778a96 0x1efe19b83688f7b 0x145a3e0c33706c9 0x151c1b6451788fe) (w 0x1bcc1fb47c38762 0x1f1e04585188f8b 0x119a3e4c2470969 0xd7424a47cb894a)) (q (w 0x1e7a3e7c4af0f9b 0xc1c023479f87b6 0x1f4606a83b2808f 0x1f4e01180670281) (w 0x1ed23eac2c906f9 0xf6c20847b5879a 0x8c431447d784de 0x1f6e05085aa8fb3)))))) (q (q (q (q (q (w 0x1f761e686ed0f59 0x18a4384838d0fb5 0x6240dd462987e6 0x171c3d6470984ae) (w 0xe3411887a08b8f 0x8b4136828e8fb7 0xa3c0fb84cc845b 0xf9c16041f784da)) (q (w 0xf9e200826d87d6 0x18921f5c3cf0f45 0x6e23d1c62708a2 0xf3400f47df83a2) (w 0x1f8e13485268fc3 0x6f23f2c1d30375 0xd4c1a347e788ca 0x5ec0b781be8fd3))) (q (q (w 0x1fb621884ca8fd7 0x1c6a3f7c1d30379 0xd4c2cd47f1804a 0xc0618082f48b37) (w 0x1bce1fc86f30761 0xd961db854706c9 0x5ba2a3c0430225 0x5740df47f382fe)) (q (w 0xddc3e9837c8feb 0x1fe60d481ba8fef 0x1fee0a781cb0e51 0x51237ec6fd06f9) (w 0x53c0cd47fd80ca 0x1040d287eb02de 0xc0418a47ff8fd6 0x14341be4301862e)))) (q (q (q (w 0xb243b58317062a 0x20060b581a48a1b 0x6fa401c1d10375 0xc5a402c1430282) (w 0x1432403c2a5054e 0x74409b48098162 0x203602287ea9017 0x108439f480f8626)) (q (w 0x1dac1a9837c8843 0x1c4c12a473f8592 0x5f40f8821a8e27 0x5b61f1816d02a2) (w 0x1a2237ec6fd06fd 0x77410646898e5a 0xdbe1a9836e9023 0xb9617282df06f9))) (q (q (w 0x2ea36ec6dd0e2d 0x1ff238bc0030016 0x204e10e8219015e 0xbd240ac3270e35) (w 0xb7c38d48178606 0x206e16e871a9033 0x19fa40ec42708cd 0x1c204481f889a)) (q (w 0x6e2204c687001a 0x3400381430282 0xcdc3bf482182b6 0x208600888209047) (w 0xd541a548258eae 0xc2c39d43bd877a 0x6f2413c46908de 0x15fc25048298396))))) (q (q (q (q (w 0x20ae1aa83468aff 0x6f2416c4410ff5 0x17620c0c18102fa 0x16922ecc3cd079e) (w 0x16d2417c5d7071a 0x10b2338c671071a 0xcb423742e585ca 0x20c623f857e865b)) (q (w 0x4da419c0b30c09 0xf6c3394835821a 0x1bf22ecc5d90b9e 0x15243df46738982) (w 0x97612e81be8a93 0x2da37ec1670379 0x179a05bc37b0f0a 0x69c0dd483788a2))) (q (q (w 0x1d7e214875e9073 0x17a241dc48d0d8d 0x8f425a4837906e 0x193c3c784d8907b) (w 0x1abe0e086ae8f1f 0x136241fc0430205 0x1f0a420c3ef050a 0x9c3fb47c3866e)) (q (w 0xe0c1c385b68fef 0x16fc1c286789087 0xe342d945bf9086 0x11940dd465f8cbe) (w 0x199a171c2e30856 0x192a215c5bf0cbe 0xe142dd465f8c0a 0x1940f846678cee)))) (q (q (q (w 0x11e2421c21d0432 0x15de19b87bf0aee 0xc520bfc17f0379 0x1a92422c81905c6) (w 0x209a423c2b705ea 0xfc02448498852 0x1bde13386f68093 0x1f4a0d6c1ad0555)) (q (w 0xdc42cd42ab8552 0xef603583bc8b37 0x1b0a023c03f008d 0x442a046c38552) (w 0x1f4e193881c8a83 0x1dba40ec1571059 0xc40742bb8576 0xdbe154836e8edf))) (q (q (w 0x2122407c1571081 0x56c2a0482d829e 0x21061cc853e8a83 0x1fea339c4c30ce5) (w 0x5ec42247fb82ae 0x111e0d48446908b 0x14626f84ed00a1 0x137e1e780d51045)) (q (w 0xa72276c0030bf5 0x9c3f945fb8e66 0x8cc13d829c8e67 0x66a424c1cd1042) (w 0x2082425c0450352 0x1cea119c2390466 0x5944104239856e 0x66c0dd484d837a)))))))) (q (q (q (q (q (q (q (w 0xc4c40a8316909f 0x104c20a8468902b 0x11f4199847a90a3 0x8e611c842c90a7) (w 0x215618088470e35 0x50242bc04509b9 0x2012409c81302d6 0x12ba42cc0a9015e)) (q (w 0x44402485b840e 0x2a43d2485d801a 0x201c40988590226 0x14e618c85388f4b) (w 0x1922245c48b08f5 0x64c3704813879a 0x21861ab837a90bf 0x4c207dc06301f5))) (q (q (w 0x2082098c32b0652 0x86a138c27304e2 0x79c2a04273814e 0x2196008814090c7) (w 0x97a1ffc3ff0625 0x86a0f3c27503ce 0x218e011816910c6 0x1d8a433c16b0379)) (q (w 0xdec1bf870f05ba 0x79e07481e685bb 0x209a387c1650379 0x2b410d42398472) (w 0xfe437485268ec7 0x12bc3e684b48dd3 0x21a60ee820e8f9b 0x21ae05480af0b51)))) (q (q (q (w 0x4400680070a1d 0x1c0a1486d8d06 0x114c287486f8022 0x1a322f6c5ed10e3) (w 0x14ec439c45508a6 0x21de06885ce90eb 0x21b243cc71110e9 0x15d243dc57508a6)) (q (w 0x50c43684530fbe 0x4400680070282 0x9fc0ad849b0d12 0x21b213dc87904f6) (w 0x135c0eb468988a2 0x9ec43c8429095e 0x135e26a846884f7 0x18ca43bc0dd10ed))) (q (q (w 0x114c328487988a2 0x56c0a081430fbe 0x34008800710da 0x91c12184150882) (w 0xa5c13d465184f6 0x12ac403878e8fbf 0x21f620984a7084e 0x1f7c43e829b08d1)) (q (w 0xa6c19647df84f6 0x10fc1cf84ad091a 0x1f7c220815b082a 0xa6e13d8243048e) (w 0x129c21382970f1d 0x10fc0ad839f0536 0x90c3ef84150882 0x19fa14bc27b048e))))) (q (q (q (q (w 0x21c4003829b88aa 0xcb613d82470486 0x91c196829b0019 0x42196c27b0486) (w 0x91c121832d0536 0x2144410429b84f6 0x90c14d857503a2 0x6f214dc27b048e)) (q (w 0x15d6002832d82de 0xcb43c287c70cc5 0x174c1f880d506aa 0xfc63368625078e) (w 0x203c004800f0725 0xfc634885b907e2 0x3542a582ad0ba1 0xcdc43485190a3a))) (q (q (w 0x114433242ad8116 0xe142b083f68a33 0xab443486690a3a 0xeca156c5190116) (w 0xcdc06a83850f8a 0x18842e4861f0c46 0x154c23c42ad855a 0x77420180d50766)) (q (w 0x16ec2d285b3066e 0xab615685b50b56 0x1e1415684510d31 0x2440782c106aa) (w 0x18340ab83f1065a 0x11b418483c70632 0xe141fa87be855b 0x1db43c243f18116)))) (q (q (q (w 0xfc4316832d0012 0x18c42d686190c5e 0xc242ba82ad0c6e 0x136425d853b078e) (w 0x129c2558319097a 0x884234860d08da 0x9ec12382490476 0x12e40ea8157052e)) (q (w 0x9ee328829b04fe 0xa5e04a80870b65 0x9ea14dc4550b71 0x81443d427b90e6) (w 0x11a426c81d103aa 0xf3c2fa41d783ae 0x4400384970bee 0x74443a42ad801a))) (q (q (w 0xfd606e87b687e3 0x1a421fbc8790c69 0x16e228cc69908a2 0x1fda2a5c5bb08a2) (w 0x213a004c0030012 0x6f40b785538006 0x21d411985758302 0x3742e14233882a)) (q (w 0x34c2e545a581aa 0x16ac044861e8b5b 0xfc41194297852e 0x75e25e81d70882) (w 0xe4a119c29509ad 0x19fc0068011000e 0x134c1f88468852b 0xa720ebc23303ae)))))) (q (q (q (q (q (w 0x10220ebc1d709ae 0x13c2f442338022 0xfc40eb44098b46 0xfc6229840883af) (w 0xa3a1aec35d0931 0x2940a14409844e 0x104c25640a58136 0x6ec29d44d7882e)) (q (w 0xf5c1e9853c8b93 0x1866282816287af 0x136a30fc2f30625 0x1144331465181b2) (w 0x1db60e081ba8d33 0x44a34cc6990cc9 0x9543c2c085019e 0x774190852110d2))) (q (q (w 0x1f1601383008f1f 0x1f1e0df87eb0006 0x10d626784350769 0x9a4147878f0a55) (w 0x1c2627587088f1f 0x1f7e24482430961 0x136a3fbc045062d 0xb3c29b484f8122)) (q (w 0xbc1a880590036 0xfe41fd84cd05fe 0x161c08581090222 0x148427a84e90ac2) (w 0x3441ed82550a4a 0xf3428d402f84d6 0x7e4388405981ba 0x1c242b2410b83f6)))) (q (q (q (w 0xb3e07f840083f3 0x1dea17fc3cf0fa1 0x14843ad47098632 0xc3416047d18a56) (w 0x1942186c46d05c2 0x234427465181ae 0x4fe27c813e909f 0xc3227cc2970bc1)) (q (w 0xe04200430d86b6 0x1786134873886b7 0x1b1221ac43504ad 0x110e236846f0886) (w 0x95c129806103c5 0x1ab4368825483c7 0xa4429584fb0a42 0x26432546c581ba))) (q (q (w 0x7ec10082188da3 0x210e0b2884290e3 0x21e6347872b0d19 0x8a4147487b904e) (w 0x145628a81e490fb 0x14ac1fe80550525 0x15628e83210ac2 0x143a43fc193104d)) (q (w 0x1a6a440c39308a2 0x6f429d488388a2 0x6d60ae81b5110b 0x18609e80610a29) (w 0xa4a09ec42908dd 0x114c29d4515838e 0x25437f878c910f 0x22261e684cc8dff))))) (q (q (q (q (w 0xfe2445c7110a75 0xb9c015488d8706 0x1d1c3ec85aa85cf 0x1d1c32385ae8fb3) (w 0xa5c04585a68c8f 0x3443745a786c6 0x914258474782b6 0x15ec1e785b090df)) (q (w 0x8ce34382328af7 0x14f20a0c1410431 0x1e821eac3d907aa 0x12721ecc3830452) (w 0x68a205c40f0816 0x68e26484cd05fa 0x50217ec0850a35 0x7ac1394141828a))) (q (q (w 0x1224258440f846a 0x6bc41344cd848a 0xf34337451b88d2 0xcac236453d8d3a) (w 0x12be24484ae8b63 0x1e8606d82eb076d 0x1a7434b827b0d35 0x2246191846c911f)) (q (w 0x17d2449c1d50539 0x19ac008800d000e 0x17041c686a08beb 0x19ae1c285b88b83) (w 0x1a863df87010d59 0x17e432987e10d21 0x1662348c66d0d2a 0x444027859d01ba)))) (q (q (q (w 0x1f8607583c48e03 0x2192449c27f1125 0x2196006815b000e 0x1b6636c8861080d) (w 0xc5239ec0990e79 0x1ab42e747318e62 0xbcc0a044498892 0x199c3324861854e)) (q (w 0x225602184dc8ccf 0x21aa44bc4b90b09 0x8242d3486b813e 0x1ca642887288b4f) (w 0x110a176c85105d9 0x2144186444382ae 0x2bc0548142861b 0x226e0d487469133))) (q (q (w 0x10ca16ec3bd05b9 0x97a219c7150ae6 0x354336457383b2 0x7b40a2489d8ba6) (w 0x18b41c18630828b 0x600081e08c5b 0x78634e84510d29 0x209c0bf82390e51)) (q (w 0x174c22885d48473 0x19b4228866e913f 0x8e43fc87fa9143 0x21e4439853b03a2) (w 0xa9415a83ac8473 0xeb641785d0856b 0xa723fcc1511085 0x178a0e4c27d0392))))))) (q (q (q (q (q (q (w 0x212213ec5a510ee 0x21d40e8881d10a2 0x1d8a11cc23910f2 0xaa415a484383da) (w 0x7bc3b142b18562 0x1aae05686aa856b 0x7b60f680ad0ee5 0x197a424c0450625)) (q (w 0x1e74444465f814e 0x1b41f1479d879a 0x201c4024889843e 0x1b4605386d09147) (w 0xe041c1837b0d31 0x18c36885a8914b 0x197e32f85a88da3 0xedc161854f0d95))) (q (q (w 0x1374174836586ca 0x14cc358845a8d97 0x171222dc5650abe 0x116c1fe845d08b2) (w 0x53405f824e88b3 0xac432f81410296 0x7040fc40bf86c6 0x6c01a84208297)) (q (w 0x1ac435683b50946 0x99413185030a9e 0x1f6c2b2855b0abe 0x6e11880dd07f2) (w 0xe6c16081f30a7d 0x185a009c2c50026 0xecc160854f05e2 0xdf4199833d058e)))) (q (q (q (w 0x324127414d86f6 0x87c03781650406 0x7bc1a282b503e6 0x12e41ae40c9815a) (w 0x114432141f988f6 0x1dec2d942038c82 0x1c1435882c306d6 0x156c2af83150a66)) (q (w 0x4dc1fc832b0aca 0x44c042809f0856 0x227a127c3f30472 0x93e12788a1079e) (w 0x15242bb82770ae5 0x185430886070806 0x21421588730c1e 0x13740898045022a))) (q (q (w 0xf34330427787e6 0x79c2a282330a92 0x1140bd81cb010a 0x137413b87230226) (w 0x80c12781150856 0xfcc43c82390982 0x79c0e585f484ef 0xb160cb872302f6)) (q (w 0x19b416284550c11 0x8e4101824f04ee 0x20da127c83710f2 0x1f02127c24f0daa) (w 0x156c382854f0be2 0x78213bc33707f2 0xe0c13b83cd097a 0x4ca162c5190d32))))) (q (q (q (q (w 0x21d40cb835d8fca 0x43c43c83f30472 0x72c006424f849e 0x1144341872302f6) (w 0x72c14a4403832e 0x79c201872302f6 0x93c43c8875032e 0x7b60f680be83cf)) (q (w 0x198c1c184bd0d21 0x14ec0f6845508a6 0x7b60f383f30472 0x1f0423a841d0d19) (w 0x157438285710866 0x11fc19b83f90ab6 0x1a640f08519079a 0x100e1c18698849f))) (q (q (w 0xf34418424f849e 0xbb220ec1e10a32 0x68a176c2930382 0x10cc1fd86810cae) (w 0x78428c83cd08fe 0x14b429885890ac2 0xccc19f820305da 0xe241c5837b06fa)) (q (w 0x2b422b841d0702 0xb9425e88430442 0x2fc05687b102ca 0xfcc11c81ed058a) (w 0x228426081e710f2 0x17a408a85ba8347 0x179c08a85b883cf 0xc643bd81e708a2)))) (q (q (q (w 0x156c2be86ad07fa 0x153438285330a06 0xd920f3c3830f7e 0x24c04780dd0542) (w 0xb422885fd0bd2 0xa8606e86ca83db 0x44c0f682c58bce 0xf2c44f81e7010a)) (q (w 0x146413b8337079e 0x1a641c183f70406 0x7b6117851483cf 0xe94358852b0e11) (w 0x1ab406e84ff09f6 0xb962f485bb04ef 0x11442f382770b71 0x80c04280a705ca))) (q (q (w 0x20c1f6810c84ef 0x3444f81e10506 0x72c16083eb0f6a 0x6ec01f82f10382) (w 0xb9600788490626 0xbb634e853d0fc5 0xdec00d839b0b75 0x3743bf83330672)) (q (w 0x195c34186810bfa 0xf40d681ba8037 0x20c141810d09b2 0xce61e383cf113e) (w 0x207400684930036 0xff42ae858905da 0xb9418c83230d8e 0x1b7400784510d06)))))) (q (q (q (q (q (w 0xf3423f84d085db 0xe6c09a436584d2 0xfcc3bf833306f6 0x124c19c867f01ba) (w 0xd940f0881d001a 0xc8c36383fd0aba 0x1a3417283190656 0x20dc06e82ed0cfe)) (q (w 0x9dc1f186dd02ca 0x79c36a800b001e 0x68c1fb887510f2 0xb9628c82390406) (w 0x72c06682350019 0xae3f281bb0056 0x1d1c19582350ad5 0x59401581951092))) (q (q (w 0x22941f1834b06b2 0x16ec176c0a70dba 0xe0400584510d06 0xbb43544339871a) (w 0xb941c083390cfe 0x2c1f9823903ce 0x79e43c88750346 0x522172c5810581)) (q (w 0x6840f1813b0862 0x133c116840b045e 0x13ac2c486b1051e 0x157c3da82690a66) (w 0xfe410185650aba 0x78e0f081a1879a 0x78a116c2090706 0x16ea0f1c1b3005a)))) (q (q (q (w 0xbb6354822f88a2 0x179c0a6c0dd0299 0xd9600784510cfe 0xd94341814d0bd1) (w 0xfcc1e682ed014e 0xe341c086d5001e 0x8b434c81e303c2 0xb411c820907ee)) (q (w 0x21d425c81b308e2 0x1c3a0a6c1e70346 0x9a43ce41e3839e 0x17a20f3c1e108fe) (w 0xe0c228874f0542 0xcdc0a6888107ee 0xb12150c1a30d32 0x220419b82a10e9e))) (q (q (w 0xe0c0a683f70a32 0x11da150c1a30d32 0x127425084190442 0x156c2af85710d62) (w 0x18ec1e6847f07f2 0x80a162c6330c6e 0x2b411c82c503ce 0xc8c17241e78a32)) (q (w 0x7a42a042c5857a 0x227c03e806f02f6 0x6c16083cf067e 0x1d3c36e85e9058a) (w 0xfcc15884510d06 0x8e4101881d015a 0xa540c087f88037 0xdec1af806f03d2))))) (q (q (q (q (w 0x1b7416282c1067e 0xfdc28c801b0cfe 0x68c0f3881d0336 0x2fc05682b110f2) (w 0x8e41f98875029a 0x11fc2f0401b8542 0x8e40f08203079a 0x1624235407d8442)) (q (w 0xa3c119852d0396 0x10141e68269046a 0x1914343869f0b7a 0xe3443c823900fa) (w 0x884056838106fa 0x79e344829480fb 0x1f440e82ed046a 0x1d8c0b282a307ee))) (q (q (w 0xdf419f806d1112 0x6c1c0838d114a 0x8e415080bf015a 0x21d40a681a307e6) (w 0xba426e401b90f2 0x156c2ef854f0af2 0x19241e683f90e9e 0x1e74429877e80fb)) (q (w 0x8b429e826901be 0x8ce238814703c2 0x1f434c81b308a2 0x5341fb888103de) (w 0x21d400d84b90346 0x63c12b42a18472 0x8b411984eb01be 0xf3413483f90aca)))) (q (q (q (w 0x7bc03e82a10d2a 0x6cc11c86991102 0x6c1fb84b908e2 0x1f60d1814d10ea) (w 0x1f2064c0c9017d 0x6c06486990706 0xfcc11c814d10ea 0x7fc0fd84d88037)) (q (w 0x6c450407d83e2 0x146437481e08037 0x37e261801a8193 0x1374189833b0d8d) (w 0x1144341814d8552 0x63c33f814c831f 0x6bc086414d878a 0x21b40c7c7fb0362))) (q (q (w 0x16ec43080750e7a 0x63c00841a388a2 0x16e443080750e7a 0x1fe40a681a30cfe) (w 0xf6c1108231113e 0x9a40648517078e 0x21d410183f70a32 0x8e443c801b01be)) (q (w 0xeec0a6407583c2 0xbb405388a505e6 0xe3434c86ab017e 0x8e403a83810706) (w 0x1d600d887907e6 0x95a06fc6c70629 0x12ec03a414d84ce 0x6e00d84bf0036))))))))) (q (q (q (q (q (q (q (q (w 0x227a03ac6c70621 0x3240f0820304de 0x6c11c80e90bb2 0x63e12788a08193) (w 0x210c110841d1141 0x8e4064818f017e 0x1bc42d740c987e6 0x16d42e085bd075a)) (q (w 0x704201837b014e 0x8e402080e90376 0xe0443a801b07e6 0xdea0d1c0c9071a) (w 0x6c0d1818f0da2 0x3241c683830702 0x784378889e831f 0x70410188a10a32))) (q (q (w 0x197c02080e90376 0xe340c7806b069a 0x6c11c80c90706 0x2202064c4c510ea) (w 0xf7a074c0f701f2 0x1f5c44f40f78632 0x6ec0e081e10406 0x10407588730a76)) (q (w 0x11fc38f879e81f3 0x7841fb8203113e 0x3e444080e70a32 0xd7429d40e981d2) (w 0x10407980eb10e6 0x1aac440823907e6 0x3a41c083830d32 0x6c43c82390192)))) (q (q (q (w 0x3a619b86ca8193 0x192a075c4bd0191 0x1db41f540f3817e 0x21cc1fb889f0a76) (w 0x40402082031142 0x3e6075801b0472 0x6c07c80e31101 0x1f40ac82dc81f3)) (q (w 0xa4c110821b03e2 0x9dc1fe85650a66 0x137418c8323035a 0x14ec0dd81c107be) (w 0x228443983f70406 0x3e441f81030082 0x21e4064801b0472 0xac09b407d81d6))) (q (q (w 0x1a943f282bf06b2 0x104071834b02ca 0x22941f1816d0086 0xe041f980b301e6) (w 0xaa079c3830d32 0xce433f829500fe 0x1a94053881d03c6 0x10443982ed0a76)) (q (w 0x3cc07e883f0206 0xe041c1838d0d32 0x21e41f9823900fa 0xae07580c90036) (w 0x32c0cd87e5026d 0x1d8c3b9837b103a 0x1ac03180690016 0x137c44f407d81c2))))) (q (q (q (q (w 0x1a64450851907ee 0x21e41f980e100fa 0x18c03588a50192 0x8e4075801b0056) (w 0x2284074851880fb 0x1ac45280cf0d32 0x1fe00d802b00c6 0x10fc0e980130269)) (q (w 0x4e2e6846f082a 0xff40dd86af0ac9 0x88415180130632 0x20743b1821f0336) (w 0xdfc43982030a76 0x1ac452807d00fe 0xac005806900c6 0x6c43c83f30472))) (q (q (w 0x32425d80eb0192 0x2202015c4c10027 0xaf429c407d912a 0x88424c86b90572) (w 0x11ec10d847d082e 0x1f4034806300d6 0x21e434c83830972 0x18e0a380130036)) (q (w 0x22840f081a107ed 0x103c2e0402d805a 0x3dc3ee407d8c06 0x1f445083f70406) (w 0x6ec37081c1005a 0x82405f804103c6 0xfcc03184710036 0x4c43a84b90366)))) (q (q (q (w 0xae11c802b10f2 0x7cc016c1f90ec5 0x18c015806900d6 0x12fc0a380130036) (w 0x220c34940138026 0x44a015c0130037 0xbbc1cf4063815e 0x1cfc1a5876a80d3)) (q (w 0x7ac245406b800a 0xa94153831080fb 0xe3c1ca82e480ff 0xc142098534814f) (w 0xca41cb80a6817f 0x104c20a8466814f 0x1a615380688193 0x1d22070c5a709f1))) (q (q (w 0xc17a40e98156 0x240d240eb8626 0xd8423d40098006 0x65c3f540f386aa) (w 0x3e617a831681ef 0x3f6342865b0581 0x14ea080c6470c35 0x3741d94103834a)) (q (w 0x1a9a0b6c6ad0aa2 0x159a0c7c409010e 0x10a441e41a18612 0x6be11f82728347) (w 0x1eda0d8c78b0af1 0x73c37e41f181a6 0x7ee003885c83f3 0x86a0ffc1970285)))))) (q (q (q (q (q (w 0x10a43e4422d8b36 0x54421482470f9e 0x3842ed423384f6 0x32403440e1852e) (w 0x11ea034c3290626 0x74429d422d845a 0xc4c0018816849f 0xf7420042738dbe)) (q (w 0x91c121882084ef 0x44435685ac848f 0x816102824a852f 0x1c9a0f4c1e90ec5) (w 0x2d43ea40ad815a 0x12c4213805e816b 0x2c05c405f896a 0x16c29b400b8006))) (q (q (w 0x974089405b869e 0xac602b83308543 0xafe0ee80d10dfd 0x14ea16ec337076d) (w 0x15441db42e5839e 0xc263b781a4860b 0xc460cd800310ad 0x11bc21f84270df5)) (q (w 0x9cc26c433188da 0xcc42138461094e 0xcc60df853a84e7 0xc543d380eb1035) (w 0x129436d40eb80fe 0x1f64080433989b2 0xd2e0ee87128203 0x13621a7c1dd0425)))) (q (q (q (w 0x1c440435d8e06 0x123c003c011001a 0x12d425684410ebe 0x1a008c0c908ce) (w 0x4421480c90882 0x10a4064800686c3 0x72c43a40078022 0x1e1b0800708da)) (q (w 0x21d21b0c1bd10e9 0xc2443a43658376 0x10a4139873702de 0x12c410084bb046e) (w 0x12f40088007091e 0x19d42288676800f 0x14c42b083fb0023 0xc2614281e684e7))) (q (q (w 0xd92143c4bd050d 0xa1c0d5c1a70356 0x99c44f42878612 0xa3c10143658406) (w 0x9cc11083f706ca 0x1b1c24684bd0962 0x201c194831902ae 0x12341ae41e783ce)) (q (w 0x9ce19386c707de 0x201c14381e709ae 0x60443a41e7800e 0x1b1c2468429096e) (w 0x1c0f3880702a6 0x60614b862e82a7 0x79e24782010961 0x12f40c0c4490301))))) (q (q (q (q (w 0xc641fd85650a06 0x21421e80e0850f 0x99c25e8630852f 0x188c2db870d031e) (w 0xa5c143863f0ba2 0x12c41aa8245046e 0x79c13984bb06ba 0x56424788370d8e)) (q (w 0x1c403832902a6 0x56620b883a82a7 0x61418481ab0559 0x12c419484bb0402) (w 0xf1c403815906ba 0x79e1e785e28357 0x1c0a984d70355 0x1ccc001830082a7))) (q (q (w 0x12b423281bd0fe6 0x21cc29d880702b2 0x203c09b41ab8976 0x3e2139c821048b) (w 0xa7c01380f98006 0x1405783e2850f 0x13740568832852f 0x914006429f85ea)) (q (w 0x68c1438297053e 0x12c411f8237095a 0xca419586c704e6 0x12ec25e8323064e) (w 0x1c0c0d184d70972 0x8fc11b84ad08ca 0x68e40381ab0962 0x54c0d1880702b1)))) (q (q (q (w 0x1d4c12c4007800e 0x68e1e683f882b3 0x216a0d5c1d30b61 0x90c25742018402) (w 0x12b410284b48487 0xc0415181bc840b 0x70420f86b4848b 0xed2139c46d08ce)) (q (w 0x6ea143c4cf085e 0x904388429790fe 0xff438587be8483 0xc7c2f9429f870a) (w 0x1df41d942a38636 0x16243f68252855b 0x150c43443098a46 0xb8a18fc36b0637))) (q (q (w 0xc42193c3df0082 0xc9c36a8845032e 0x54411b87a50006 0x1fcc3f3432782aa) (w 0xa821aec0031092 0xc5440c819b0156 0x1fcc0a181bd08ca 0x66a0a1c35d100e)) (q (w 0xc543a287330542 0xc5c1e182f486cb 0x11940de87330ec2 0xd740a183650646) (w 0xd7639983148287 0xc9c0a181bf05c6 0xc320a1c15502a2 0x72c2a041518d46))))))) (q (q (q (q (q (q (w 0xd9612d81be861b 0x14ea1bfc3850b25 0x85e10b887306ca 0x1c6a024c3070091) (w 0x8b43d9430786e6 0x7ae11b81eb0912 0xe14116c08b06d5 0xe26001889486d7)) (q (w 0x15e3b4805707bd 0xc5a1b9c3731035 0x8ec11c438f8d92 0xc1c09883148477) (w 0x109c193879b018e 0x81c13c816b0436 0x1c44438810b0402 0x214441282390476))) (q (q (w 0x7340e8823b0e22 0x872063c87910ea 0x8f4085c219042e 0x1e9c003413182d2) (w 0x73620a889a82d3 0x1cf2103c27b000d 0x654370421b846a 0x5464288150843b)) (q (w 0x60a11ac0c9065d 0x56c0fd41838192 0x4ee09d814882b7 0x17a036c06d06f5) (w 0x10fc19c405f8552 0x7ee01283728293 0x1b2009c49b0025 0xacc162406580ca)))) (q (q (q (w 0x8e60e085c880db 0xc4a11dc3830afd 0x1c4213cc6a50f7a 0x7340dd42b38eae) (w 0xb1611487aa839b 0xc32037c09b00dd 0x9a42e3409b839e 0xc9e1948848861b)) (q (w 0x692197c4bf0691 0x1b041fd43398986 0x5740b0833086e7 0x4f60e7813c82c3) (w 0x94c01b819d0275 0xb1c06f403784aa 0x6be0d7812e872b 0x9da135c26b0869))) (q (q (w 0x12a423d427780d2 0xb40f981ef056a 0x7cc0f78345028e 0x7be1ae81bc805b) (w 0xf94327881f01f9 0xb6a07ec71d07d2 0xca4064864f09a6 0x1e0c064c879054a)) (q (w 0x3f4192831483e7 0x1a6a064c1f30192 0x3f632186270ea2 0x18bc06985a50b95) (w 0x197408841f390ee 0x21a4300875a856b 0x13fc27384fd0a46 0xc963fa853a85b7))))) (q (q (q (q (w 0xe040d143458312 0xaee23882ba86bb 0xe6e31186ff0bc9 0x44a1d6c2d300b5) (w 0x61c17343b387be 0xb9e0638202830f 0x87a05fc0bf0ddd 0x5ac180802506ca)) (q (w 0x694261800310ea 0x1ab20b5c00302d6 0x200210fc7ab0c26 0x5ac43a43658006) (w 0xeee362866c82d7 0xa6e34c83850535 0x1d207bc00301ed 0xddc02f835705e2))) (q (q (w 0x6f203ac00f0e5a 0x66c41380030fe6 0x1c440e881bb034e 0x2a4057849687c7) (w 0xf9637587aa8153 0x19d2071c0e30225 0xe1437943ed8cd6 0xa6614c82708807)) (q (w 0x2c4089811909d9 0xa641208820880b 0x1c8c122424190a2 0xa5e26383af052e) (w 0x6ec3888193048d 0x214414b882d0532 0x1fdc0cd4297898e 0xacc0de81bb0e66)))) (q (q (q (w 0x1c4406382970a36 0x1ccc1804299898e 0x31c0dd8195075e 0x69414c8851048e) (w 0x214412381bb032a 0x194214cc299052e 0x202a159c111009a 0xa5a1d7c1bd0fde)) (q (w 0x8ac108429783a2 0x1034284856c8813 0xe1c11641918322 0xe1e1f784d8845b) (w 0x102e18b80450601 0x1c6c26e8045108d 0x7be0f7846e881b 0x15841e982a307f9))) (q (q (w 0x1eb413485310822 0xec17c81908547 0x153c18683b5033e 0x7ba01dc7ad0a56) (w 0x10fc0c1419183a2 0x3542ff4183856e 0x67e13483d10b2a 0x209a15bc2b90729)) (q (w 0x31c0e8851b0bf6 0x3ce0a380f285f3 0xc3613487970f55 0xe561e483cb0be5) (w 0x14621dac4b90a31 0xc8427943d3897e 0x105e26085188827 0xfa61f4843f09b1)))))) (q (q (q (q (q (w 0xa9615282a70ee1 0x37a153c2db0221 0xb6e21682b905be 0xe041cb87bf0d31) (w 0x1c542c4828685bf 0x4f609e853a850f 0x95220cc32d0a75 0xda12ac0dd04d2)) (q (w 0xde0bb81dd0446 0x5de17983e10fc1 0x101a20ec47b0a31 0x11c424a440788e2) (w 0xcf619e85188843 0xd221a0c3410a31 0x11c41a6434988e2 0x10a623884c4869b))) (q (q (w 0x2102217c4870a31 0x225c28c443188e2 0xef623883bc8867 0x146221ac4850a31) (w 0x11c436c440f881e 0x114e23887f88893 0x1462035c47100d5 0x3a428c407d80fa)) (q (w 0x8ce238823281d3 0x146222ac7df0a31 0x11c43e642438486 0x7ae0f5851888b7) (w 0x1462016c02d0a31 0x133428c40f381e6 0xa84013867288bb 0x1642150c0b1000a)))) (q (q (q (w 0x3c4451446b829e 0x228a076c0ed0542 0x11be076874b0542 0x11bc0cb86d50fd5) (w 0x9aa076c2a101da 0xfe2135c0d507a2 0x209a0a5c4110296 0x31c0e881bd0fe6)) (q (w 0x1ec08642a18006 0x20e041810c80f7 0x1eea1e8c14703d5 0x11be0d4873b0646) (w 0x35413383cf06e5 0x80c008889f07ee 0x104e20980c086e7 0x19dc2dd8211071a))) (q (q (w 0x842238c69b0c4e 0x18942dc86a90826 0x404042847108a2 0xd7c1ac808106f6) (w 0x20c086884d00e2 0x20c1b988a08107 0x6f40ae84dd02d2 0xc6422f81ad03ae)) (q (w 0xf4424832704f2 0x212c001800f0082 0x134c21f819b0332 0x11bc25e84bb09aa) (w 0xf60d48189082a 0xc2c25e88490335 0x6a401e8447088a 0x141400e8162807b))))) (q (q (q (q (w 0x1f2c26c408389c2 0x6a61d4845c8333 0x12340ab86c70331 0x81c22084d9100e) (w 0x201c3514199850a 0x201c3e983ee835b 0x66622081570332 0x72c234821d0489)) (q (w 0x207443a41d7910e 0x72c29d41998332 0xb040d084d8848b 0x18340ab8155080e) (w 0xafc2eb41a18882 0x178a13cc5eb0c72 0xe6c37f83831046 0xa1610481dd04fa))) (q (q (w 0x18c4316857b0bb9 0xafe34c85cb0c5e 0xe6c37f81e70b85 0xafc0ee827d050a) (w 0x79e104869904f2 0xdec26c83550341 0x3140f3844906f2 0x93409680cb023a)) (q (w 0x12f41da88930442 0x82413d827f03aa 0x12ec220814f02aa 0x99c3e840c58332) (w 0x190c31a80d50ac6 0x75a065c66f0baa 0x72c443412d8882 0x4b625d812c8343)))) (q (q (q (w 0x12ec09687430195 0xed425e80c50332 0x5440d38148825b 0x81c0e581bb0f52) (w 0x89c2dd88730a76 0x55c32c86430196 0x12f406281990976 0x1362062c3b5025a)) (q (w 0x20e410384a5035a 0x11a4236812d02ae 0x68406288870882 0x217c29d40c5818a) (w 0x8a43ca849e8197 0x1ea43638718825b 0x1a4c2dc82070746 0x195433f8229044e))) (q (q (w 0x1da418381128293 0x6ec3d284bb0816 0x22420a8c2e110ce 0x22414f4157887e) (w 0x19b407586990632 0x19543d383b50976 0x5442f381570cfe 0x2241cf86748113)) (q (w 0x8c4349800702ae 0x88414586550cfe 0x11a2075c1490c4a 0x8dc25582950882) (w 0x1ea42dc8089047a 0x19540ab839f0cea 0x12ec33640898cfe 0x1b3c18f4149853e)))))))) (q (q (q (q (q (q (q (w 0x52418c84bd0c66 0xed404486250116 0x16e4331867501d6 0x55c3d487a7073e) (w 0xe0444386550cfe 0x1d32044c68d040e 0x1a642f388090ffe 0x82433f808b010e)) (q (w 0x3ac43483b481d7 0x3ae319868d110e 0x52625d82610775 0x11840a184d90bce) (w 0x3ac31287af046e 0xfe41e384bd0c66 0x14ac29883210ac2 0x70410383810526))) (q (q (w 0x72c0e78295091e 0x221c13d86410112 0x52426c40eb8d1a 0x19d439084108293) (w 0x5241e380c907de 0x50c25e85e70c66 0x18943d78461084e 0x195433f8221044e)) (q (w 0x123c0e082070702 0x2240e581cf052a 0x221c43c827b0c82 0x227416e41498d1a) (w 0xed417486330506 0x12f41f4866d0cc6 0xe7c034839707fe 0x3ac29586750a9e)))) (q (q (q (w 0x195433f81490526 0xa5424781c1040e 0x190404481cb039e 0x1a34443887904f6) (w 0x174c141838681d7 0x15bc319866d07d6 0x12f43638675087e 0xe8c1d483ab0f52)) (q (w 0xa5424780eb0b72 0x2240e081cf0396 0x9ec10386410702 0x221c43c86550cfe) (w 0x187429d40898d1a 0x5261bf859e81d7 0x54633f84510d05 0xd320ccc3650025))) (q (q (w 0xc120d0c4170986 0x166438081a781ba 0x69c35641ad8b3a 0x72e0158010834f) (w 0x85443c832900be 0x14ec4028045037e 0xaa418a838f07e2 0x19c1b880b5062e)) (q (w 0xcac43c40b582a2 0x21d205ac0b5062a 0x5ac05c41cf86ca 0x17b205cc0b500ce) (w 0xaa405c80a3100a 0x69c31840a380ce 0x1d7443c40b98cd2 0x854259802b0172))))) (q (q (q (q (w 0xb2c0df817b05c6 0x20dc0018333010a 0xd5c15c882b0fd2 0x19c05a81a1068e) (w 0x2e6051804505d2 0x18bc2e7818d0299 0x1c541db863d0cde 0x6040f984fd0a46)) (q (w 0x49402781ac829b 0xba405c853b029a 0x2c0638333010a 0x2d405181a1106e) (w 0x28c369831700ce 0x13e15c871a8017 0x19c01283d30692 0xd1a051c00b06ea))) (q (q (w 0x19c01280a3009e 0xc5a005c00b06ea 0x19c05e8025077e 0x1ddc1b4404f8016) (w 0x2f401280f88147 0x13c1a382bd0016 0x37c43c404f80ce 0xcec05ac3750552)) (q (w 0x6fa05cc151009e 0x102c3f540bd8816 0xdd4005802302e2 0x21d2005c0b9009e) (w 0x2c05c8375017a 0x1b1c3a2400b809e 0xdd418a404f82a2 0x201440683168173)))) (q (q (q (w 0xaa403380b106ea 0x8c19c40df8016 0x2c08f80bb0e2e 0x37e03380df069a) (w 0x2ec38b80250601 0x37c19e8341023e 0xaa407f800b00ce 0x2ea06fc76502a2)) (q (w 0x2e207cc067023e 0x1d1407c40b981be 0x2e606f800b0172 0x10041aa832f1055) (w 0x2c05c80b300ce 0x1fa41a9832e81bf 0x2e4059806701be 0x2cc34c40b98016))) (q (q (w 0x187418840df8016 0x2e4194887881f3 0x3e607c81ba8173 0xb2a08fc32f068d) (w 0x47c15c82bd0562 0xaa440281a101f2 0x2cc05780b900ce 0xd9a07cc44f0016)) (q (w 0x11a092c3fd0e16 0x862024c049022e 0x45c054414d8442 0x1cd40608015020e) (w 0x13dc2ad83f9051e 0xd9c2a687050a66 0x14ec19980850586 0x53406f83851146)))))) (q (q (q (q (q (w 0x21ac17382a90ffa 0x19c00580af0556 0x14cc39a40a9862a 0xcac1fe80150aca) (w 0xe140a680a90632 0x21ac17387fd0a76 0x19c15488a30556 0x3e406f800b015e)) (q (w 0xc6414d83fc802b 0xd1c15c82ca8153 0x2a408bc61f020f 0x20d20a6c5310ac2) (w 0xd1c415803f06b2 0x5c630f83df0626 0xccc02f85bf06d1 0x156c38281510442))) (q (q (w 0x1b1c19180a906a6 0xa4c148826102e2 0xaa402981c3029a 0x28a029c151018e) (w 0xccc18c832b0292 0x2e40338085022e 0x3e406f80b3013e 0x7aa051c00b002a)) (q (w 0xbcc0a3802b069a 0x47c15c871b062e 0x14ec0f1821d02b6 0x27c05c808500a6) (w 0x5407c80df015e 0x28c033800b0166 0x204c201402b82a2 0xbcc1a6863d076a)))) (q (q (q (w 0x14e063833305d2 0xc5c18c82c30249 0x16bc1c280530626 0xccc04280150056) (w 0x2cc04f80c700ce 0x137200ac0df0016 0xae00580b3015e 0x2cc18782f3020d)) (q (w 0x2bc03380150bee 0xae01580b90016 0x14e25688450c15 0x8c42a685330f55) (w 0x14c2df867906d2 0xd5c1a683b50cf6 0x1b1c179804506a6 0x18c40158315062e))) (q (q (w 0x18fc2db85f70342 0x2cc06f80f9002a 0x214063809f015e 0x2c03383330552) (w 0x20aa00ac1510172 0x2e4008402b8772 0xda418c877680a7 0x2ec215809f8e8a)) (q (w 0x19c19980850d32 0x20ba051c0150172 0x98433883cf021a 0x156c14783fd07f6) (w 0x21cc19240a98a56 0x11405483210422 0xcec17a8043007e 0x1b1c191835906aa))))) (q (q (q (q (w 0xc540a882a90632 0x28e0518375010a 0x614125814310e9 0xc8c1ab805f095a) (w 0xdc41ba83150d8e 0x28c00a800b0552 0x43202fc15100a6 0x1d1c02483af04ea)) (q (w 0x6940df882903f2 0xbd41e088730a76 0x94027838f06b2 0x2ec38b802b0046) (w 0x2c03382a900be 0xae0a880150172 0xf3431482070c55 0x15542b083b107fa))) (q (q (w 0xa4c39a82388093 0xcac2cb80490a62 0x11418a86210632 0xdc41ba85ef05e6) (w 0x2c03383330162 0x27a024c2e9002a 0x12434c80bb070a 0xccc042802b0b56)) (q (w 0xae029801500ce 0xd5c25b846506c1 0x8c027874506a6 0x5403382a90176) (w 0x17bc11385a88093 0xdc41ba84b100ea 0x88408080490162 0x5400580670056)))) (q (q (q (w 0xd1a015c8790406 0x21d2024c2bd05de 0x2ec01180b9075e 0x2e43988067002a) (w 0x19c00a80bb004a 0xbd408c8121065e 0x5403387170092 0x2202011c00b0056)) (q (w 0x2c4033802b85e6 0x54405a404f8016 0x1fac43a40538046 0xaf402fc2f5008a) (w 0x2c400a804f00a6 0x17a011c0230016 0x2840248015013a 0xac033800b0046))) (q (q (w 0x2c0118067013a 0x1a941ba87f08017 0x1a52005c00b062e 0x19d4336863300b2) (w 0x51c20e40158bce 0x5443d380b68047 0x17f429e801e8057 0xb0200fc66f0cae)) (q (w 0x54421e404982a2 0x14e0a880fe809f 0x3202cc1510741 0x5443d3400d82a2) (w 0x19e0a883e080bf 0xf9a03ac1510f51 0x544404409f82a2 0x2a60a883ee8147))))))) (q (q (q (q (q (q (w 0xdba057c1510a19 0x54436340b182a2 0x2de0a886c2816b 0x9c205cc15110c5) (w 0x5443a340bb82a2 0x29e0a880a681bf 0xf72036c15100d9 0x54413640f982a2)) (q (w 0x4060a8815a81ff 0x2132083c151048d 0x544432411782a2 0x4860a88168823f) (w 0x26a092c15104ed 0x544167409b82a2 0x5360a882da8293 0xada0adc15102ed))) (q (q (w 0x22c204415182a2 0x9ec416816e82d3 0x74443c4171818e 0x3041d680c282ef) (w 0x2e4085417b85f6 0x7ba05cc155046e 0xbf402741818632 0x11b401e81ba809f)) (q (w 0x194c2288656830b 0xf1c18c804e831b 0x6861ae830c809f 0x2e605c813101bd) (w 0x6341e583c90905 0x69e1f686628263 0x1eaa0d6c38507f9 0x4c20dfc3cd0dda)))) (q (q (q (w 0x12841fc81a303ea 0x13ec16686b10ab6 0x1adc1d286ff09fe 0x118a098c0950f1a) (w 0x63427141c3831a 0x75e0c682ae83ab 0x17ca0f3c18d0a0d 0x63426d41eb831a)) (q (w 0x7e60c683d683e7 0x213a017c18d005d 0x6341ea4219831a 0x1860c680608463) (w 0x14202dc18d00b5 0x6340004051831a 0x8e60c682b28003 0xe52123c18d0545))) (q (q (w 0x6340bd424b831a 0x1e063800682f7 0x4820c6c0ed0809 0x31c1f1412184f6) (w 0xc1b184dc84db 0x344027427185e6 0x1da436a83c5106e 0x441ed86f70382)) (q (w 0x21cc0f0889f0a76 0xcec0ad83f70406 0x1bbc1898319016a 0x1a6439280c7001e) (w 0x21e426182f304e2 0x9c600184dc809f 0x5ba027c4bb009d 0x1043f5414f829e))))) (q (q (q (q (w 0x42020c04f0006 0xfdc101889f0dee 0xcec0ad83c5078e 0xc6435280b50542) (w 0x65425d80f70626 0x13c00780410fd6 0x21e40e0800305e6 0x14c19d83c482b7)) (q (w 0xc4c352800f01f2 0x1ccc43d400f85e6 0x654007815b037a 0xc02084bb0fd6) (w 0x9c402782f3062e 0xb1434d400385e6 0x1a7431386430c6a 0xe0018874801f))) (q (q (w 0x7aa020c46b0511 0x12040ef804f83e6 0x1b943d640f9841e 0x6563e8829082b7) (w 0x862019c0330275 0xf2c02d41df8096 0xfe41fe82d3002e 0x13942b080c30182)) (q (w 0x83c3c080310a3a 0x36c0bd4031810e 0x4441fc83fd002e 0x139427485610186) (w 0x11cc3bf4017810e 0x75c0f280db0796 0x13bc278851103e6 0x6402e835100e6)))) (q (q (q (w 0x7d406180c105ae 0xb4407c806080b7 0xff406d801d0796 0x13ec2b2811107f2) (w 0x7d402d84f309ee 0x14743a084a30422 0x21c01880170b06 0xa9432d401d871a)) (q (w 0x53c0d240318896 0x21c3c0405b8336 0x56436b405d8456 0x1760ee805c80c3) (w 0x1ce3ad86e310f9 0x13a060c2190495 0xbdc01a83350716 0x15e417f83f907f6))) (q (q (w 0x13e1e785550ac2 0x6e4110815d0419 0x9641308189053a 0x77428e85250eb6) (w 0x3e6120813281b7 0x39e1a180e70789 0x8e19e842f0045 0x143a088c1d30a75)) (q (w 0x9b429d41338006 0x10d44398879082e 0x9b20a7c249073a 0xa5c29d415984f6) (w 0x9b43dc80f882f7 0x9ec09581d1024e 0x21cc43c853b0466 0xfcc0a780f98492)))))) (q (q (q (q (q (w 0xa5c337412b823a 0x53e25e84c30d3a 0x23425d804f0cdd 0x36c153869d0122) (w 0x18d40ee80d1005e 0x74409385d5029e 0x17f443988790a76 0x17a406386270d02)) (q (w 0x13e095869b023a 0x1040dd803d0e51 0x14ec0e88417024e 0xed4027812b10e6) (w 0x13e346872b009e 0x562095c4170c69 0x15ec1c1869b0492 0x21e429d81270baa))) (q (q (w 0x13c332841710e6 0x4742f480c70c4e 0x49c2ea41598cde 0x14f415a80d3034b) (w 0x31c3138095097a 0x56419b811d0bd2 0x6e602786650cde 0x18d40b683cf0349)) (q (w 0x19bc0ac83370372 0x189c0278665012a 0x13e08e85e9018e 0xbc0d241598976) (w 0x1a042fe811d0bd2 0x31c313863503ba 0x13c26181590d3a 0xdea027c04f07a6)))) (q (q (q (w 0x7ba055c3430156 0x21e407381d1061e 0xd0c1bb82c700ce 0x17a401785d50266) (w 0x1a7432c86810bfa 0xf4c31a81dd0976 0x130c00480c70c4e 0xe041f9804f0cce)) (q (w 0xbc0558132805f 0xe0433384c30012 0x6b2017c04f07e6 0x19e28e83190ac2) (w 0x88401e820f08da 0x21e40e8826d0376 0x130c31a81dd0116 0x13c2dd86650976))) (q (q (w 0x2ae1e980c70c4e 0x11a4255800900b5 0x31c13681bb007a 0x21e40e884c30976) (w 0xbe2004c0ab0006 0x1a3422686970976 0xff2055c009009e 0x128c2c185610302)) (q (w 0x113434b80ab083e 0x1a6c115868d02ee 0x31c313804f0b76 0x11a2004c02f0012) (w 0x1524121802f839a 0x20b4447853d0532 0x19bc22b81d104f6 0x13c2dd808b0012))))) (q (q (q (q (w 0x2ae34d80c70c4e 0xc0418b87170a8d 0x17a41fa812a81cf 0x1c141b582c301ce) (w 0x7c2b2855b0a06 0x31c31384c70346 0x24337804f0b76 0x7e33280ab0e56)) (q (w 0xc742bb813f0495 0xed414f81dd0a92 0x7c34e84bd0c6a 0x1a0405586970e56) (w 0x199404580090cde 0x31c313804f0b76 0x92c20d8618803f 0x128c169801902f2))) (q (q (w 0x15f40618169111a 0x1c1427b851f0ab6 0x22c11687790a9a 0x37409840198456) (w 0x5c00e851d10d2 0xb0c07385e90af6 0x17f400f822b0032 0x2433781b30d02)) (q (w 0x13c2dd86650116 0x1c4200bc0c70c4e 0x5bc17c817d0502 0x102c164873302e2) (w 0x31c0e881bd0376 0x5c004804f10f2 0x36c1da82f88033 0x21e40de81710fe6)))) (q (q (w 0x3b431a80d502ee 0x140c0f885e9031a 0xf3c1fc85650ac2 0x31c31380190baa) (w 0x24337804f0b76 0x11540174017802e 0x53c44784290532 0x115c0e8827b105a)) (q (w 0xe3443c869b0cde 0x13c2dd80170702 0xb2428740098012 0xc1bd837d0686) (w 0x260048874802f 0x14ac2be858b01f9 0xcc49b0012 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,1794187),(3,1139547611097399479),(4,12952879201),(5,1728663),(6,98967590600843),(7,96723363845181756778397802),(8,1835104),(9,100614307520609),(10,623989487689348250319261925398),(11,986407080079573098),(12,8356949506674281547756151807606840),(13,2031736),(17,1121514519010885746),(21,5050852369002291324229571235217554),(22,118209782112370),(24,15101091947),(25,32040223802814887383883816),(27,427413762655321143917864083924467887513646),(28,1121515068766748853),(29,170159794802573447013674270624883453288474),(30,1941675),(32,76171218835662160486801564),(35,111611974123661),(36,116561924391106),(40,1697253587065287819270),(41,123709286916290),(42,11474311711394070200337),(43,96217670492299),(44,1013429226861772953),(45,6863008546770878808198),(46,36574249060222102396944409),(47,1121515618656944322),(48,6369444191265950461862153529212954),(49,100615985512583),(50,118761685672083),(51,1400734389587599385),(52,1121528813467689177),(53,981902926334189683),(54,1139547061341495496),(55,64987511238522682488291475),(57,36574249087246450819522586),(58,1121515617918664857),(61,66497856869814173953056908),(62,8338887703498350567538),(63,1704131),(65,252569993078376515249381892130),(68,16980582502),(77,1085466478256726191),(79,8302007725051442905245),(81,14429708423),(82,7932973744041330139274),(83,9335137992516851916994),(84,1139532215182966941),(86,972895731307700371),(87,14429634695),(88,14564384979),(90,132505379938498),(91,121510196502728),(92,9187320822454533054599),(93,7121294495597609738408),(94,119860056416422),(95,9298276038363454243016),(96,16617317571327355649384538369299767306),(98,139104395567159),(99,1581239),(100,16980386013),(101,132503701921838),(109,1059735010793124028277760385050),(111,98967590625448),(112,963870386419859479),(113,87421711728779),(116,972895727683526770),(117,96768634216494),(118,118210050777247),(119,120407194779795),(121,121510330515570),(123,102816552444043),(124,9187487461137364230259),(125,8043492070650799120522),(126,11807033205447031865392),(127,1013431425616593053),(128,98967791960232),(129,102265722585134),(131,9187347845152077373612),(133,102816686727334),(136,132503030603822),(139,824257699667894444),(143,98967590600871),(144,9335174030109829595330),(146,75264524615084520771223746),(150,4464634540573453680695),(157,262473513392659557448776220682),(158,1121528812326428718),(160,7158165463545855164550),(161,9187564044322805768351),(162,7158178974346951868550),(163,227),(164,1013430876934668482),(165,433308333595606013040101122074),(166,1117025214376984744),(168,132505581199554),(169,9335174030109896605854),(171,139104395829424),(173,37781330209935160542363690),(176,93465401024551),(177,10847144907794660253702),(181,1499271),(184,9187564022332237602950),(189,8892199941068812935214),(191,128104917229737),(193,1139547061341520077),(194,132505111232687),(195,128102769434758),(199,2398346975798534291481),(200,1085481872359080111),(202,34759015660898587941142554),(204,837770147749896289),(205,102266125508746),(207,596749967690269139898234003485),(208,63145470000320874737957369572219166779),(209,1585335794821455960),(211,1008923974476546137),(212,1121520014421336178),(213,132506990272657),(215,616559126411297644121320292496),(216,29319845736435871566487583),(218,11811561511),(223,37782510941179012280967224),(225,1823976541990764550),(228,869295894897729693),(229,136354475729030),(231,12483747975),(234,1841990940500246534),(239,14351814606019314769937),(240,2064508),(241,132503433502889),(243,1824012830304206920),(244,968375087236817043),(246,1441218405574451217),(247,1085481871620833455),(251,14020966716625669070901),(252,15053106169082507141192),(253,14564253847),(255,7158178969948368552070),(256,136904768463029),(257,1572928),(258,75264192533143952200892568),(259,139104932995288),(267,102816619585687),(268,14351814606019314769930),(269,100617461899411),(270,132502896615563),(271,37782289463144991978414102),(279,10201391128),(280,15052993577442286829597),(282,1135039612819579088),(284,117578587760863920896786449),(285,4464634536726975143992),(290,132503030833198),(291,7869884441453394024628792597020689),(293,14315123814493904920648),(295,132504104607790),(298,94905288935630121780789279),(302,102816082608283),(309,940939013525403961419945697309),(313,72846488431799449416114232),(317,139104932995265),(323,126035128862779262621941786),(330,98967590600806),(338,16175079619),(339,477898052143236709364611104790),(342,104580053358461655569883162),(346,3394610782210705539094),(349,9298280541962477576307),(354,11806479223652350386231),(357,117661704454283),(364,127243279833567804797796360),(367,103372345069028722682322966),(370,132503030800430),(374,1117015863091470360),(378,119860459298954),(380,76171477306277264442646680),(384,14631354506),(388,126035128903319903525101618),(390,940931153109909574209830920251),(392,117660227829931),(397,12654984380961251581974),(400,3383607),(406,819751900950102150),(408,11409866798),(418,3087360039),(421,34758831188952601950732314),(423,11437499272096353927190),(429,123709823778905),(434,102266863739015),(452,14362566795),(455,1679558),(457,80273610948710),(467,132505110650929),(471,8892339546062943649944),(473,114359880827019),(474,2072690),(478,121510196109427),(488,1121516166265086066),(489,1794162),(492,36573585126071831024336951),(498,1589839392301080632),(507,1523770),(517,14631354539),(518,981902379867005062),(519,968374537346556018),(523,1532018),(524,819751900480061486),(528,1135041810500321395),(530,13282160193960348811304),(532,138553096355955),(534,136355079848104),(535,136905641074802),(536,1121516168412733555),(537,16174882930),(545,75264524556531677361733805),(553,6863017558368448749683),(556,4464621025927824416824),(557,9298280537012527595635),(576,13872496542212319518776),(622,14362951814),(624,14315123789751604543522),(628,3514655),(630,981886983818403975),(634,3514653),(637,3383583),(640,188570606698544),(649,37783174906860530037088278),(651,37783396492985339442855992),(656,3383611),(659,14020088512500852293692),(660,124829265238709666251997271),(665,3547457),(666,1135039612819472587),(669,1425454),(670,1135026959979126877),(676,34760196396652087829258262),(677,1245208),(679,3383643),(681,837766299459616903),(684,13960323211),(688,3514721),(696,3383667),(698,6863022061418387464364),(703,4464634536726975152184),(706,16913408201),(708,3416445),(740,11812552750),(760,1558296054712647751),(770,7932924192900087103622),(783,14698545291),(806,1558359826454241362),(819,1008923974476578905),(837,102816082608267),(839,1966187),(844,1753174),(848,34759975017706603835285526),(852,1117015863091576921),(854,1288079525166702614),(856,3449209),(857,3088705),(861,981886980193509403),(862,12765709902292852490266),(863,2892091),(870,10551947485560669921311),(874,118209782210714),(875,11437526296992653131814),(880,132502896615594),(883,4611978784842518511658),(887,16175079626),(889,3579082731499056414794),(890,2580767),(891,29319845686888028321480733),(892,1288077324264357913),(898,3383639),(899,2547999),(904,1085473625686343855),(909,117661167575174),(919,842274297670213779),(921,128106460790951),(923,14430109831),(924,4612208486566060326968),(930,13959880839),(935,100615985512595),(938,86749319824808420141703193),(940,102266326794395),(941,11585073225236054728730),(942,132506252443864),(944,91819892490375),(947,16175030477),(951,114361424535691),(954,1121520016703504534),(960,2066283061724846440470),(962,10670530583),(963,1121530462130856089),(964,1121520017039089872),(967,48059413533649632317866039),(968,1121530461929537689),(969,11437373169657520209951),(972,193528073035864),(976,12765628834200420605963),(977,1490998),(981,1441220604597854264),(982,1441220604597854256),(983,1139547610493149365),(989,15906504909),(991,12618090910408166268950),(993,34760011924705551143452694),(994,119857975738503),(995,119858982674602),(1013,100067303571590),(1017,128105319817350),(1023,837769597994360966),(1025,132504104591530),(1026,873794544776331398),(1027,195),(1032,11437499272096421175334),(1034,132505514098822),(1035,121510666264714),(1037,119311374540934),(1046,1135044011469701289),(1051,1294366),(1058,1049456372666941574),(1066,119861129855110),(1068,7158160955549053804682),(1076,11437499272096421175318),(1078,98967590600810),(1079,1121530462130839705),(1081,47),(1082,174),(1084,240),(1088,9799024774),(1090,11812519982),(1091,1425515),(1093,1085473625686343726),(1094,1585333595798208599),(1100,7158160953350030549130),(1102,981870487519322139),(1103,1277980),(1104,1785946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577098,get4 s2577098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x20440ba841b0849 0x79c2b484bd0c6a 0x11fc16882fb0d3a 0x1284251848107fa) (w 0x14c419086b10ac2 0x1164340852b0a5e 0x6200ec0090c86 0x147419085610f32)) (q (w 0x7040da88108033 0x190c22c86970032 0x18d200cc2090012 0x3a00cc019097a) (w 0x3f400c853d0986 0x2424d8209003a 0x66064875c801f 0x145a00ec1930a75))) (q (q (w 0xc6c3df401f84d2 0x13e1f281a2805f 0x142a055c6e10a75 0xda061c1630386) (w 0x2541a74037851a 0x39e04a86a081ab 0x1ca07ec42701fd 0xe0c07340ff84d2)) (q (w 0x1eb4359849c8257 0x11b423381c1083e 0xe9c24e413188fe 0x163429986b10f5a) (w 0x4c421d84cb0b1e 0x302098c47f04d2 0x86411c40c18096 0x149427084e90267)))) (q (q (q (w 0x71c0e280370446 0x53e0ea81f8827f 0x53a0acc38b0461 0x4a0a7c6810bfa) (w 0x1e8c00d8013839e 0xe2c06041638022 0xcac0d885a3001e 0x8a43c083130632)) (q (w 0x3742fe868103ba 0x9640af8032801f 0xce19085210dae 0xfc02180810219) (w 0x1b405482f50092 0x16ec007803f82a2 0x1cc130805d0cb2 0xb64297400f81ba))) (q (q (w 0xe2c01481ed0846 0x12c10c824b09c2 0xcac16181b10b42 0xfc18983170632) (w 0x16e433e85f90caa 0x1e0402e800f08a2 0x98c13081dd0452 0x1cc133889f04ca)) (q (w 0x1382007c8a101ba 0xd4295821903da 0xc4c19585a30066 0x77434085fd0d1a) (w 0x374039826504c6 0x14ac0f6402985d2 0x86429084e100a2 0xbac33e85f904b2))))) (q (q (q (q (w 0x3c01484510872 0x98c1328091011a 0x4ac03987810d32 0x8a4450887301ba) (w 0xfdc0b181dd0036 0x182007c4bb0022 0x14ea014c3210a42 0x3c43c4033817a)) (q (w 0xd61c082ac801f 0x14ea007c00f03c1 0xc240a7403f8332 0x36406b82d50122) (w 0x7c28987390a5a 0x8a416280ff025a 0x11fc00987a303ba 0xfdc00782690036))) (q (q (w 0x4a42dc400f8022 0x12c09d401f8ba6 0x7e117801e8087 0x1be406e84bb1141) (w 0x1d741c083290eaa 0x16434c854b0192 0x1d741528183014e 0x3c1fb80c90652)) (q (w 0x14643c81e10036 0x53202cc35b0261 0x14cc3d681c102fe 0xf1c11a85270b1e) (w 0xca403f853b00b2 0x6c1fb826910e6 0x21e402884c7001e 0xd9429d400f8406)))) (q (q (q (w 0xca42c280be80a3 0x78400783b480b3 0x153c042803480bb 0x8a4295821f009e) (w 0xf3400987a3058a 0x6c450801101ba 0x1e8a01ac3f700ba 0x441e6801307b2)) (q (w 0xd434c801b1142 0x1641fb805d04d2 0xf4c43c805d098e 0x7a2007c203001e) (w 0xf42364013846e 0x13e1cc82ba806b 0x30a02ec23d08a5 0x35c10981730272))) (q (q (w 0x1e42030c1dd10d2 0x2433b406d885e 0x724015824c8013 0x140b3833b02aa) (w 0x16c19180b50336 0x1a640f781bb037a 0x195406381d1021e 0x49c06e88a10006)) (q (w 0x182002c0d1113e 0x6cc02681ef00ce 0x16e4002808701b2 0x114444f85a1024e) (w 0x21e40e8800901a2 0x5641fd4005818e 0x754349889f07fa 0x12c07c81270632)))))) (q (q (q (q (q (w 0x17e42d085b903de 0x21c2b084510cfa 0xa9c06d808d0122 0x744004810f000a) (w 0x31c3d180c710f2 0x49c020832c800b 0x1a642dc83b5015e 0x31c0428095010e)) (q (w 0xc640c2402b83a2 0xac1da83d3002a 0x744004810f08a2 0x31c3d1800510f2) (w 0x5619581ee800b 0x21e406381d1000a 0xfdc0088009110e 0xca40638190800b))) (q (q (w 0x1643c8875000a 0x20da015c68f0011 0x22741a54005800a 0x574388800304c2) (w 0x154c401822b00b6 0x16e40e883af0aea 0x1144443801b07ee 0x46408e8009018e)) (q (w 0xac13d80c5000a 0x1614216404d876a 0x1060e882f90082 0x9c27683c3062d) (w 0xebc02081710ec2 0x464026888703a2 0x240158005023a 0x100421382348013)))) (q (q (q (w 0xae1948069024a 0x14ea020c1650a75 0x6dc29d404d832e 0x19e3f5853a80c3) (w 0x14ea039c76f0a75 0x1ffc29d407f900a 0x23612e853a8103 0x14ea048c8590a75)) (q (w 0x211429d40a78176 0x2be2a9853a8153 0x14ea05dc1e30a75 0x41c29d40bd8202) (w 0x30610e853a817f 0x14ea061c1430a75 0x1a2c29d405780ae 0x34608b853a8193))) (q (q (w 0x14ea04dc09b0a75 0x3dc29d40d78f8e 0x3de0f7853a81b7 0x14ea07cc1ff0a75) (w 0x3b429d40ff8296 0x4063ac853a81db 0x14ea02dc05b0a75 0x17429d4015802a)) (q (w 0x41e0d5853a80bb 0x122014c0290a75 0x243d1410f884e 0x160028123018e) (w 0xa2004c0310cb1 0xdb2014c8690f0a 0x156c382854f0be2 0x1b3437a82548063))))) (q (q (q (q (w 0x14ac2c381a0822f 0x46629285210ac2 0xe0403a80e10a91 0x43c25a40e18d32) (w 0x52036c07500da 0x13b408940158222 0x3f4102410f8e8a 0x1afc01b40fd825e)) (q (w 0x21ba01bc6f707f6 0x22c017411d80ea 0x404089402f844e 0x40600282028117) (w 0x48e002800f106d 0x2bc3f9803d08d1 0x31410485c9110a 0xc8401440af90f2))) (q (q (w 0x2ba014c22903ba 0xa429582930382 0xfdc080801b0452 0xa643983b50246) (w 0x21c34c839d0b75 0x1540ee88690f26 0x168c1fb80050406 0x81c1c08873002a)) (q (w 0xa40448451076a 0x22a02ac20910f2 0x2044434815d010a 0xc640e080f6810f) (w 0x158429583fd0526 0x20dc043851d0642 0x21cc002820300aa 0xed4103838107ee)))) (q (q (q (w 0x15610488790052 0x21b407380c3106d 0x12ec17284670cde 0x1a6421f81570646) (w 0x89c2dd839d00ea 0x19641c083b500aa 0x441fb8451040e 0x1410188730112)) (q (w 0x1560148879018a 0x228434c802f0b75 0xe0403483970752 0x2241fb84510032) (w 0xa443c80050406 0x1e3a00cc3b500aa 0x3c00d88370452 0x14101801903c2))) (q (q (w 0xd14408402987ee 0x1eac29583210dce 0x80c00c81e110e6 0xbe1fb81dd000a) (w 0x1a640428381002d 0x228406a8213048e 0x37427d83210266 0x1eb40ca852b01b2)) (q (w 0x17f434081dd04d2 0x12e025813e802f 0x1484129818902c1 0x12c3d680170a56) (w 0x1a042fe868d0b46 0x5e0ee826910e6 0x9a40c581c502b5 0x84c38382388097))))))) (q (q (q (q (q (q (w 0x12c270808303be 0x11442fc867d0b42 0x88c0ee8873002e 0x187c4504017844a) (w 0x14d4399819f0206 0xc64189831505d2 0x45444f83db006e 0x20dc11386810b76)) (q (w 0x82400a802f002e 0x1410183f710f2 0xde439801903c2 0xcc405080c10621) (w 0x12e43c808b0206 0x33427a80710211 0x1d6c01083810a4a 0x44c067808101fe))) (q (q (w 0xe4a010c04b0412 0x25c40a8067008a 0xf6c01080a1013a 0x11442dc8115113e) (w 0x89c00b8837006e 0x9a400a802f0442 0x44101887307ee 0x21e4104800503c2)) (q (w 0xf1c18640178032 0x14ac2c383970f12 0x95408b85210d32 0x43c022805a8043) (w 0x20dc08d831301ae 0xa401588a10042 0x2400c81e10412 0x77443980050406)))) (q (q (q (w 0x21e400b832907ee 0xa61228442802f 0x11b2017c0350b91 0xd603683230f76) (w 0x220201bc01707a5 0x1a6407480730146 0x6fc44683810632 0xdc450853d0346)) (q (w 0x1640088229002e 0xb14298856110f2 0x824439800f106e 0x14101801903c2) (w 0x227a025c01b07ee 0x68c13586a9022a 0x12c22880371142 0x14842a785890ac2))) (q (q (w 0xb14295852d0a62 0x6c41b80590022 0x640f08879001e 0x12e1fb80050406) (w 0xec0ce81c70085 0x95406e81db04ae 0xdc450853d0232 0x9a422b86810b46)) (q (w 0x80c1fb801903c2 0x8240258015000a 0x1ab201dc87910e6 0x13f412a87ab0416) (w 0xf3414381190a5a 0x114401b88a10d76 0x640f082690076 0x12c002820307ee))))) (q (q (q (q (w 0x9140798442806f 0xea4436803b8802 0x10e09e85bb0352 0x6a41d4803b0529) (w 0x76402184510b72 0x228406e8021031e 0x24194802b027a 0x9a443980370022)) (q (w 0x80c1fb801903c2 0x5c0258879000a 0x8c05a80728013 0x44c012840d00b6) (w 0x95c12980cf03b2 0xfdc00c81e104d2 0x62440380050406 0xf4c10480d70816))) (q (q (w 0x5c025887910e6 0x70401a854a8043 0x1eac3d68221044e 0x201c01085210a56) (w 0x5c43c8009106e 0x80c1fb801903c2 0x1792004c04b000a 0x242ed85eb007e)) (q (w 0x1fa007c005001e 0x201c001809101de 0x6607580d0802f 0x8608180030065) (w 0x122004c0090f45 0x8e027805f0072 0x13c02f80ad0091 0x61c03c80cc8067)))) (q (q (q (w 0x86c04c845b0842 0xd611f80750f0e 0x2ac05487af023d 0x215440d80450042) (w 0x21e425d805109ba 0xbc400986048043 0xa418981fb017a 0x4841c88323071e)) (q (w 0x8602888790042 0x140a9800900ba 0xde403812310f2 0xc5419580350269) (w 0x161400280330e36 0xdc214800300fe 0x2402888790246 0x21e401b84290ece))) (q (q (w 0xa940154003900e 0x48c01b84290006 0x1440e5400390f2 0x119c269875c8057) (w 0x2ec1d9814d03f6 0x1bbc18a818305ea 0x14400b802b0652 0xc403800910f2)) (q (w 0x14400b84288057 0xae00180090056 0x5c2148021040d 0x201c015816b00ba) (w 0xe00488790006 0xc1da8059001d 0x91400c400f90f2 0x3643c80bb001a)))))) (q (q (q (q (q (w 0x201c42a802d00fd 0xf4c1e8800d0033 0xc007802182d6 0x15c09b400f8012) (w 0x2cc36a840f01c6 0x2c03e80488057 0x137408982f10866 0x64006802b0712)) (q (w 0x1440a38059002e 0x201c43c83b5000a 0x24001800f0042 0xc8c2ac400390e6) (w 0x49400382ba800b 0xa003c32900d2 0x130c001400984a2 0x3625e80028017))) (q (q (w 0xa007c2750005 0x3c4001401781ea 0x8607280028033 0xa015c25f0005) (w 0x74001402d882e 0xd60268002803b 0xa01bc25b0005 0x23400140398e5e)) (q (w 0xfe05380028077 0xa021c0c90005 0x85c00140458216 0x12e0bd80028093) (w 0x2026c0db0005 0x3e400140018012 0x13e06580028013 0xa028c0ed0005)))) (q (q (q (w 0x2e40014055828a 0x8f402080448007 0x1160b581ca8083 0x220202bc7c51109) (w 0xcfc05a405b8592 0x1ac1bd82730012 0x78423f80a5007a 0xc64139405d8036)) (q (w 0x158426483fb0876 0xa4c29685310b12 0xbb402e85c90382 0x15fc34c8381071a) (w 0xf3410182290476 0x22840f0804b08fe 0x3443c804d0036 0x6e01687a30016))) (q (q (w 0x20b405f803f1115 0x84015403f849e 0x20b402b84188043 0x1ec02d404b809a) (w 0xcdc44f8699001e 0xec418180cf01a6 0xba417a80470d7a 0xf3406f83010626)) (q (w 0x1cdc033400f9142 0xcdc32640578d32 0xc641e6802d00ae 0x2204032802080af) (w 0x3c02b40218e6e 0x153c2b083fb0632 0xb94149852b0a62 0x54026804b0382))))) (q (q (q (q (w 0x13c01f8203005a 0x16e45081e1079a 0x2d42328491096d 0xb9401680df001e) (w 0x25419b803080bb 0x12d423280210d32 0x984137889f00ba 0x156c299854f0522)) (q (w 0x13c00a804d0aca 0x22841e687a3005a 0x1ec440405d8382 0x1f0a032c2c90076) (w 0x227c0328699012a 0xc0c148826104de 0xba417a80470a66 0xc0418985570586))) (q (q (w 0x13406f8061001e 0x70445083cd0f46 0x14ac2a78056801f 0x7f404d40578522) (w 0xc0c067802b021a 0xcdc17a8047056a 0x8434c8313012a 0x15c130826f113e)) (q (w 0x1741fd8319001e 0x88402581c105ca 0x54026838100b6 0xfc10187a3005a) (w 0x22840f083cd009e 0x8602f80e0801f 0x14a434c839d0269 0x88402e80210646)))) (q (q (q (w 0x14cc02581c10526 0x3c0d185650ab6 0x22840f08203079a 0x6c01f802d106e) (w 0x3443c804f002a 0x2152007c0110016 0x114007401b82d6 0x41c01e85c88043)) (q (w 0xc8c014403d8222 0xcc4368029857a 0x11e00680410026 0x47c11b80050045) (w 0x3402083310156 0x8e4408009000b 0x199a023c16b008e 0x1bcc08f8491023a))) (q (q (w 0xbc419880ab016a 0x161401a82cb05d2 0x5ac020885509ba 0xcdc006853d10f2) (w 0x3c010866f0cca 0x8443c80470016 0x5ac0114047801e 0xcc01482948047)) (q (w 0x10422880230026 0x11e2011c879001a 0x1e841d88001086e 0x1624047809303ee) (w 0xc4299854f0ae2 0xcdc2b2855b0aba 0xb2c01c81408003 0x69c18c82bb047e)))))))) (q (q (q (q (w 0x40d183fb0702 0x114434c83cd0bf2 0x20dc45081e10406 0x31c10480470046) (w 0x8443c800d02d6 0x6008800b001e 0xe00e80030011 0x44a000c0010059)) (q (w 0x215401380250076 0x2c007c04d0602 0x114008c00100a2 0xc0401288548043) (w 0x8e028804d0226 0xac10a820108b5 0xc02480430152 0x1d3c089800d0122))) (q (q (w 0x44010802d02d6 0x44a001c00100a2 0x6a010c0351132 0xc00c802580a2) (w 0x600080110016 0x14c0a480b70625 0x162001c33f0162 0x443c8011801a)) (q (w 0x13c13d803e804f 0x1ba014c02710f2 0x2401b80770006 0xe00080d701be) (w 0xc1de80fb0ee9 0x1e2439b80fd013e 0x2c01483970862 0x4f400a804d009e)))) (q (q (q (w 0x21e401380010652 0x1d7440b83128007 0x89c280402b8652 0x2284101801f05be) (w 0x20dc1d48699012a 0x1e8c1d4812f020a 0xa401781c10056 0x9c00a804d0016)) (q (w 0xc43c80010652 0x1440074003805a 0xc0058022801f 0xc00b800e8017) (w 0x4400040038016 0x37c00988548017 0x5ac00e80350012 0x6ba004c0030082))) (q (q (w 0x10c4002809f00aa 0xca40b580c7072e 0x40038009007a 0x6a002c003005a) (w 0xc0168001000e 0x1c2c282ca800f 0xca4005800d000a 0x92002c00110f2)) (q (w 0x14d2003c019002e 0x14440a83290152 0x18c010800d10f2 0x1c00280030002) (w 0x201c4398003000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h80 h95 h103 h115 h117 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577098 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1325 82),(R (R Z2482 u111 111) u128 128),Z4012⟩,⟨Z498,Z1542,Z2968,(R Z4143 u117 117)⟩,⟨Z669,(R u98 Z1932 98),Z3465,Z669⟩,⟨(R u82 Z1007 82),Z2223,Z3861,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1394,Z2656,Z4040⟩,⟨Z545,(R u34 (R u1 Z1666 1) 34),(R (R Z3094 u59 59) u64 64),Z4167⟩,⟨(R u80 Z811 80),(R u103 Z2039 103),Z3589,(R u80 Z811 80)⟩,⟨(R u18 Z1089 18),Z2262,(R Z3912 u115 115),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1432,Z2794,(R Z4073 u115 115)⟩,⟨(R Z588 u16 16),(R u98 (R Z1745 u66 66) 98),(R u127 (R u125 Z3163 125) 127),(R Z588 u16 16)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2096,Z3654,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2320,Z3939,Z1182⟩⟩,⟨⟨(R u1 Z423 1),Z1500,Z2898,Z4117⟩,⟨Z645,(R u98 Z1836 98),Z3323,Z645⟩,⟨Z935,(R u98 Z2160 98),Z3762,Z935⟩,⟨Z1256,Z2362,Z3970,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1341,(R u34 (R u18 Z2551 18) 34),Z4024⟩,⟨Z519,Z1551,Z2995,Z4150⟩,⟨(R Z694 u16 16),(R u98 Z1942 98),Z3498,(R Z694 u16 16)⟩,⟨Z1023,Z2235,Z3874,Z1023⟩⟩,⟨⟨Z160,Z1401,Z2691,Z4048⟩,⟨Z550,(R u98 (R u65 Z1694 65) 98),Z3113,Z550⟩,⟨(R u80 Z816 80),(R u103 Z2045 103),Z3613,(R u80 Z816 80)⟩,⟨(R u82 Z1109 82),Z2268,Z3921,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1439,(R Z2804 u117 117),Z4078⟩,⟨Z607,(R u103 Z1790 103),(R (R Z3198 u61 61) u64 64),Z607⟩,⟨(R u18 (R Z900 u2 2) 18),Z2114,Z3719,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1210,Z2330,Z3944,Z1210⟩⟩,⟨⟨(R u65 Z449 65),Z1504,(R (R Z2907 u119 119) u128 128),Z4124⟩,⟨Z652,Z1852,Z3337,Z652⟩,⟨Z951,(R (R Z2193 u47 47) u59 59),Z3799,Z951⟩,⟨Z1264,Z2369,(R Z3976 u117 117),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),(R Z4029 u117 117)⟩,⟨Z529,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3007,(R Z4155 u115 115)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3553,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1046,Z2252,Z3881,Z1046⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1413,(R u55 Z2704 55),Z4056⟩,⟨Z556,(R u98 Z1730 98),(R (R Z3120 u123 123) u128 128),Z556⟩,⟨(R u80 Z825 80),Z2063,Z3618,(R u80 Z825 80)⟩,⟨(R u82 Z1121 82),(R (R Z2297 u47 47) u61 61),Z3927,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1447,(R u63 (R u55 Z2817 55) 63),Z4090⟩,⟨Z621,(R u34 Z1811 34),(R Z3202 u61 61),Z621⟩,⟨(R u82 Z907 82),(R u34 Z2137 34),Z3735,(R u82 Z907 82)⟩,⟨Z1217,Z2339,Z3952,Z1217⟩⟩,⟨⟨Z459,Z1527,Z2912,Z4131⟩,⟨Z658,(R u103 Z1882 103),Z3417,Z658⟩,⟨(R Z969 u115 115),Z2200,Z3833,(R Z969 u115 115)⟩,⟨Z1286,Z2377,Z3992,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1389 u95 95) u123 123),(R u55 Z2595 55),Z4034⟩,⟨Z541,(R u80 Z1646 80),Z3017,(R Z4159 u117 117)⟩,⟨(R u80 Z806 80),Z2011,Z3574,(R u80 Z806 80)⟩,⟨(R Z1071 u117 117),Z2257,Z3902,(R Z1071 u117 117)⟩⟩,⟨⟨(R u1 Z212 1),Z1425,(R u55 Z2716 55),Z4063⟩,⟨Z560,(R u98 Z1736 98),(R u127 (R u125 Z3151 125) 127),Z560⟩,⟨(R u18 (R u1 Z833 1) 18),Z2083,Z3637,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2307,(R Z3934 u115 115),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1473 u31 31) u61 61),(R u55 Z2865 55),(R Z4094 u117 117)⟩,⟨Z632,Z1824,(R Z3229 u128 128),Z632⟩,⟨(R u82 Z914 82),(R u98 Z2152 98),Z3756,(R u82 Z914 82)⟩,⟨Z1235,Z2344,Z3960,Z1235⟩⟩,⟨⟨Z489,Z1538,(R (R Z2938 u59 59) u61 61),Z4139⟩,⟨Z664,(R u34 Z1911 34),Z3456,Z664⟩,⟨(R u18 Z986 18),(R Z2218 u111 111),Z3848,(R u18 Z986 18)⟩,⟨(R u82 Z1316 82),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4005 u115 115),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1328 82),Z2499,Z4016⟩,⟨Z504,Z1545,Z2990,(R Z4144 u117 117)⟩,⟨Z670,(R u98 Z1936 98),Z3467,Z670⟩,⟨(R u82 Z1009 82),Z2229,Z3863,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1395,Z2667,Z4041⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),(R (R Z3096 u59 59) u64 64),Z546⟩,⟨(R u80 Z813 80),(R u103 Z2040 103),Z3591,(R u80 Z813 80)⟩,⟨(R u18 Z1094 18),Z2265,(R Z3913 u117 117),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1433,Z2795,(R Z4074 u117 117)⟩,⟨(R Z590 u16 16),Z1746,(R u127 (R u125 Z3166 125) 127),(R Z590 u16 16)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2103,Z3670,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,(R u125 Z2322 125),Z3940,Z1190⟩⟩,⟨⟨(R u65 Z443 65),Z1501,Z2901,(R Z4118 u115 115)⟩,⟨Z646,(R u98 Z1837 98),Z3325,Z646⟩,⟨Z940,Z2170,Z3763,Z940⟩,⟨Z1259,Z2364,Z3971,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1344,(R u34 (R u18 Z2557 18) 34),Z4025⟩,⟨Z522,Z1606,Z3001,Z4152⟩,⟨(R Z695 u16 16),(R u98 Z1943 98),Z3505,(R Z695 u16 16)⟩,⟨Z1032,Z2240,Z3875,Z1032⟩⟩,⟨⟨(R Z190 u66 66),Z1404,(R Z2696 u115 115),Z4049⟩,⟨Z551,(R u98 (R u65 Z1695 65) 98),Z3117,Z551⟩,⟨(R u80 Z820 80),(R u103 Z2047 103),Z3614,(R u80 Z820 80)⟩,⟨(R u82 Z1113 82),Z2269,Z3923,(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 Z302 7),Z1441,(R u63 (R u55 Z2808 55) 63),Z4082⟩,⟨(R u80 Z610 80),(R Z1796 u115 115),(R (R Z3199 u61 61) u64 64),(R u80 Z610 80)⟩,⟨(R u82 Z901 82),Z2115,Z3722,(R u82 Z901 82)⟩,⟨Z1212,Z2331,Z3945,Z1212⟩⟩,⟨⟨(R u65 Z450 65),Z1510,(R Z2908 u119 119),Z4126⟩,⟨Z653,Z1872,Z3339,Z653⟩,⟨Z960,(R (R Z2195 u47 47) u59 59),Z3816,Z960⟩,⟨Z1265,Z2370,Z3979,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z4030⟩,⟨Z530,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3010,(R Z4156 u115 115)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z3559,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨Z1051,Z2253,Z3895,Z1051⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1421,Z2706,(R Z4059 u115 115)⟩,⟨Z557,(R u98 Z1731 98),(R Z3121 u123 123),Z557⟩,⟨(R u80 Z827 80),Z2064,Z3619,(R u80 Z827 80)⟩,⟨Z1129,(R (R Z2299 u47 47) u61 61),Z3929,Z1129⟩⟩,⟨⟨Z353,(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2821 55) 63),(R Z4091 u115 115)⟩,⟨Z622,(R u34 Z1812 34),(R u125 Z3211 125),Z622⟩,⟨(R u82 Z909 82),(R u98 Z2145 98),Z3737,(R u82 Z909 82)⟩,⟨Z1218,Z2341,(R Z3955 u115 115),Z1218⟩⟩,⟨⟨(R Z484 u2 2),Z1528,Z2922,Z4132⟩,⟨Z659,(R u103 Z1893 103),Z3432,Z659⟩,⟨(R u18 Z972 18),Z2205,Z3835,(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),Z2435,Z3996,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1390 u95 95) u123 123),(R u55 Z2601 55),Z4035⟩,⟨Z542,(R u80 Z1649 80),Z3071,(R Z4160 u117 117)⟩,⟨(R u80 Z807 80),Z2026,Z3575,(R u80 Z807 80)⟩,⟨(R Z1074 u117 117),Z2258,Z3905,(R Z1074 u117 117)⟩⟩,⟨⟨(R u1 Z213 1),Z1427,Z2753,Z4064⟩,⟨Z562,(R u98 Z1737 98),(R u127 (R u125 Z3153 125) 127),Z562⟩,⟨(R u18 (R u1 Z836 1) 18),Z2091,Z3639,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u125 Z2308 125),(R Z3935 u117 117),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),(R u125 Z1491 125),(R u55 Z2866 55),Z4096⟩,⟨Z633,(R u98 Z1826 98),Z3317,Z633⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2154 98),Z3758,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1236,Z2345,Z3964,Z1236⟩⟩,⟨⟨Z491,Z1539,(R Z2962 u123 123),Z4140⟩,⟨Z666,(R u34 Z1916 34),Z3460,Z666⟩,⟨(R u82 Z997 82),(R (R Z2219 u111 111) u123 123),Z3854,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z4006 u115 115),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),Z2511,Z4021⟩,⟨Z512,Z1546,Z2992,Z4146⟩,⟨Z671,(R u98 Z1937 98),Z3488,Z671⟩,⟨(R u82 Z1011 82),Z2230,Z3866,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1399,Z2670,(R Z4044 u115 115)⟩,⟨Z547,(R u98 (R u65 Z1689 65) 98),Z3111,Z547⟩,⟨(R u80 Z814 80),(R u103 Z2042 103),Z3595,(R u80 Z814 80)⟩,⟨(R u82 Z1103 82),Z2266,Z3918,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1436,(R Z2801 u117 117),Z4076⟩,⟨(R u80 Z597 80),(R Z1769 u39 39),(R u125 (R Z3175 u117 117) 125),(R u80 Z597 80)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2106,Z3716,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1196,(R Z2324 u111 111),Z3942,Z1196⟩⟩,⟨⟨(R u65 Z446 65),Z1502,Z2904,(R Z4119 u117 117)⟩,⟨Z650,(R u98 Z1839 98),Z3327,Z650⟩,⟨Z948,(R (R Z2191 u47 47) u59 59),Z3764,Z948⟩,⟨Z1260,Z2367,Z3972,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z4027⟩,⟨Z524,Z1617,Z3003,(R (R Z4153 u115 115) u117 117)⟩,⟨Z722,(R u98 Z1948 98),Z3521,Z722⟩,⟨Z1038,Z2242,Z3876,Z1038⟩⟩,⟨⟨Z194,Z1407,(R Z2697 u115 115),Z4054⟩,⟨Z554,(R u34 Z1719 34),(R (R Z3118 u123 123) u128 128),Z554⟩,⟨(R u80 Z822 80),Z2051,Z3615,(R u80 Z822 80)⟩,⟨(R u82 Z1115 82),Z2275,Z3924,(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z305 7),Z1444,(R u63 (R u55 Z2811 55) 63),Z4084⟩,⟨Z615,(R u34 Z1800 34),(R (R Z3200 u61 61) u64 64),Z615⟩,⟨(R u82 Z903 82),Z2116,Z3724,(R u82 Z903 82)⟩,⟨Z1213,Z2332,Z3948,Z1213⟩⟩,⟨⟨(R u65 Z452 65),Z1513,(R (R Z2909 u119 119) u128 128),(R Z4127 u115 115)⟩,⟨Z656,(R Z1875 u39 39),Z3385,Z656⟩,⟨(R Z966 u115 115),(R (R Z2196 u47 47) u59 59),Z3817,(R Z966 u115 115)⟩,⟨Z1273,Z2374,Z3982,Z1273⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1375,(R u98 (R u82 Z2586 82) 98),Z4031⟩,⟨Z531,Z1643,Z3015,(R Z4157 u115 115)⟩,⟨(R u80 Z804 80),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z3560,(R u80 Z804 80)⟩,⟨Z1052,Z2254,Z3899,Z1052⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1423,Z2710,(R Z4060 u117 117)⟩,⟨Z558,(R u98 Z1732 98),(R (R Z3122 u123 123) u128 128),Z558⟩,⟨(R u80 Z828 80),Z2070,Z3620,(R u80 Z828 80)⟩,⟨(R u7 Z1135 7),(R (R Z2300 u47 47) u61 61),Z3930,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z363 7),(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2824 55) 63),(R Z4092 u115 115)⟩,⟨Z628,(R u34 Z1813 34),(R u125 Z3212 125),Z628⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3739,(R u82 Z910 82)⟩,⟨Z1223,Z2342,(R Z3956 u117 117),Z1223⟩⟩,⟨⟨Z486,Z1532,(R (R Z2933 u59 59) u61 61),(R Z4135 u115 115)⟩,⟨Z660,(R Z1903 u117 117),Z3437,Z660⟩,⟨(R u18 Z974 18),Z2211,Z3837,(R u18 Z974 18)⟩,⟨(R u18 Z1297 18),(R (R Z2456 u47 47) u64 64),Z3998,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1392 u95 95) u123 123),(R u55 Z2606 55),Z4037⟩,⟨Z543,(R (R Z1654 u95 95) u128 128),(R (R Z3092 u59 59) u64 64),(R Z4161 u117 117)⟩,⟨(R u80 Z809 80),Z2028,Z3578,(R u80 Z809 80)⟩,⟨(R u18 Z1077 18),Z2259,Z3908,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1429,Z2776,Z4069⟩,⟨Z564,(R u98 Z1739 98),(R u127 (R u125 Z3154 125) 127),Z564⟩,⟨(R u18 (R u1 Z838 1) 18),Z2093,Z3641,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2309,Z3937,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z414 1),(R u125 Z1493 125),(R u55 Z2869 55),Z4098⟩,⟨Z634,(R u98 Z1827 98),Z3318,Z634⟩,⟨Z917,(R u98 Z2157 98),Z3759,Z917⟩,⟨Z1248,Z2356,Z3965,Z1248⟩⟩,⟨⟨Z492,Z1540,Z2965,(R Z4141 u115 115)⟩,⟨Z667,(R u34 Z1917 34),Z3462,Z667⟩,⟨(R u82 Z998 82),(R (R Z2221 u111 111) u123 123),Z3858,(R u82 Z998 82)⟩,⟨(R u82 Z1322 82),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z4007 u117 117),(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1332 82),(R (R Z2537 u115 115) u117 117),Z4023⟩,⟨Z518,Z1547,Z2994,Z4148⟩,⟨Z690,(R u98 Z1938 98),Z3491,Z690⟩,⟨(R u82 Z1012 82),Z2233,Z3873,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1400,Z2690,(R Z4045 u117 117)⟩,⟨Z548,(R u98 (R u65 Z1692 65) 98),Z3112,Z548⟩,⟨(R u80 Z815 80),(R u103 Z2043 103),Z3596,(R u80 Z815 80)⟩,⟨(R u82 Z1107 82),Z2267,Z3919,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1438,(R Z2802 u117 117),Z4077⟩,⟨(R u80 Z598 80),(R u103 Z1777 103),Z3177,(R u80 Z598 80)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2112,Z3718,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1199,Z2329,Z3943,Z1199⟩⟩,⟨⟨(R u65 Z447 65),Z1503,(R (R Z2906 u119 119) u128 128),Z4122⟩,⟨Z651,(R u98 Z1841 98),Z3333,Z651⟩,⟨Z949,(R Z2192 u47 47),Z3765,Z949⟩,⟨Z1262,Z2368,(R Z3975 u115 115),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),(R Z4028 u115 115)⟩,⟨Z525,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3004,(R Z4154 u115 115)⟩,⟨Z724,(R u103 Z1985 103),Z3525,Z724⟩,⟨Z1043,Z2250,Z3879,Z1043⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1412,(R u55 Z2703 55),Z4055⟩,⟨Z555,(R u34 (R Z1729 u2 2) 34),(R (R Z3119 u123 123) u128 128),Z555⟩,⟨(R u80 Z824 80),Z2054,Z3616,(R u80 Z824 80)⟩,⟨(R u82 Z1120 82),Z2276,Z3925,(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 Z308 7),Z1446,(R u63 (R u55 Z2815 55) 63),Z4086⟩,⟨Z618,(R u34 Z1810 34),(R (R Z3201 u61 61) u64 64),Z618⟩,⟨(R u82 Z906 82),(R u34 Z2135 34),Z3733,(R u82 Z906 82)⟩,⟨Z1215,Z2333,Z3951,Z1215⟩⟩,⟨⟨Z455,Z1516,(R (R Z2910 u119 119) u128 128),(R Z4128 u117 117)⟩,⟨Z657,(R u103 Z1880 103),Z3412,Z657⟩,⟨(R Z967 u115 115),Z2198,Z3823,(R Z967 u115 115)⟩,⟨Z1277,Z2375,Z3984,Z1277⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1381,(R u98 (R u82 Z2587 82) 98),Z4033⟩,⟨Z539,(R u80 Z1644 80),Z3016,(R Z4158 u117 117)⟩,⟨(R u80 Z805 80),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3572,(R u80 Z805 80)⟩,⟨Z1063,Z2255,Z3901,Z1063⟩⟩,⟨⟨(R u1 Z211 1),Z1424,(R u55 Z2712 55),Z4062⟩,⟨Z559,(R u98 Z1735 98),(R Z3123 u128 128),Z559⟩,⟨(R u80 Z829 80),Z2076,Z3632,(R u80 Z829 80)⟩,⟨Z1156,(R (R Z2302 u47 47) u61 61),Z3931,Z1156⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z1471 u31 31) u61 61),Z2859,(R Z4093 u117 117)⟩,⟨Z630,(R u34 Z1815 34),Z3221,Z630⟩,⟨(R u82 Z912 82),(R u98 Z2151 98),Z3741,(R u82 Z912 82)⟩,⟨Z1226,Z2343,Z3959,Z1226⟩⟩,⟨⟨Z488,Z1536,(R (R Z2934 u59 59) u61 61),(R Z4136 u117 117)⟩,⟨Z663,(R u34 Z1906 34),Z3439,Z663⟩,⟨(R u18 Z981 18),(R (R Z2217 u111 111) u123 123),Z3840,(R u18 Z981 18)⟩,⟨(R u18 Z1303 18),(R (R Z2457 u16 16) u47 47),Z4000,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1393 u95 95) u123 123),Z2647,Z4039⟩,⟨Z544,(R u34 (R u1 Z1663 1) 34),(R (R Z3093 u59 59) u64 64),Z4166⟩,⟨(R u80 Z810 80),Z2029,Z3579,(R u80 Z810 80)⟩,⟨(R u18 Z1083 18),Z2261,Z3909,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1430,Z2793,Z4070⟩,⟨Z565,(R u98 Z1742 98),(R u127 (R u125 Z3162 125) 127),Z565⟩,⟨(R u18 (R u1 Z840 1) 18),Z2094,Z3651,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u125 Z2319 125),Z3938,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1494 u95 95),Z2897,Z4115⟩,⟨Z638,(R u98 Z1828 98),Z3321,Z638⟩,⟨Z926,(R u98 Z2158 98),Z3760,Z926⟩,⟨Z1251,Z2357,Z3966,Z1251⟩⟩,⟨⟨Z497,Z1541,Z2966,(R Z4142 u115 115)⟩,⟨Z668,(R u34 Z1918 34),Z3463,Z668⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3860,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R u80 Z2479 80),(R Z4008 u117 117),(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

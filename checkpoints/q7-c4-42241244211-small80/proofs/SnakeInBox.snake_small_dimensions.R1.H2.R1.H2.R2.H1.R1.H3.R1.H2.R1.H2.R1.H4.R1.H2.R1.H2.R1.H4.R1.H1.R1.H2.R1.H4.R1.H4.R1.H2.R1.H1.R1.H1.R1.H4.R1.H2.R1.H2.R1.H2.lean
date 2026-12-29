import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2577069 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100067235512366) (lf 90119) (lf 90119)) (lf 35737416622121) (lf 14430150867) (lf 139104933028083)) (node (node (lf 97317584773257) (lf 16644595832) (lf 97317584773257) (lf 97317584773257)) (lf 66524279136281) (lf 136904298930391) (lf 3326217)) (node (lf 7969714099905612644488) (lf 581699) (lf 1585320401323098192) (lf 3342667)) (node (lf 123705863938193) (lf 6241755211) (lf 130857723248842) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 5973385237) (lf 1693419987324829752)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 9150593986187843141784) (lf 3490079)) (node (lf 12550643867) (lf 116561924391106) (lf 133056343859394) (lf 3375457)) (node (lf 30239724199943) (lf 14832738445) (lf 1974511) (lf 136349106503696))) (node (node (node (lf 221195) (lf 123157785346106) (lf 221195) (lf 221195)) (lf 1515699) (lf 1540279456911474758) (lf 8389566525)) (node (node (lf 1677910023) (lf 133057014022256) (lf 1677910023) (lf 1677910023)) (lf 35738222026797) (lf 122059885199514) (lf 3522863)) (node (lf 6936696433977169445004) (lf 8486466157489772093634) (lf 1071984270166999206) (lf 3309929)) (node (lf 3825606697) (lf 62128917192783) (lf 13577312604388730732592) (lf 133051108442136))) (node (node (node (lf 139271) (lf 136352327729216) (lf 139271) (lf 139271)) (lf 1396146674501730326) (lf 66526426882133) (lf 1139544861982818492)) (node (lf 118209782145171) (lf 1581121) (lf 16980353181) (lf 3375425)) (node (lf 4362346513) (lf 15638077641) (lf 136904835915977) (lf 3309941)) (node (lf 3288702989) (lf 132506252353741) (lf 13651113095330339110962) (lf 133051376877596)))) (node (node (node (node (lf 1597575) (lf 13087653934) (lf 1597575) (lf 1597575)) (lf 62125695688721) (lf 14295916691) (lf 16980549875)) (node (node (lf 936845489248239752) (lf 123159127523406) (lf 936845489248239752) (lf 936845489248239752)) (lf 11511056563710617518104) (lf 136903762043033) (lf 3490073)) (node (lf 7969822190145161560200) (lf 1630403) (lf 12986944727638820388896) (lf 3457359)) (node (lf 123708011454617) (lf 5436448781) (lf 130857051963562) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 11289920813158002606098) (lf 14564368595) (lf 136905574121656)) (node (node (lf 14161240211) (lf 133055940280416) (lf 14161240211) (lf 14161240211)) (lf 3959840795) (lf 14967087259) (lf 3227941)) (node (lf 1286173) (lf 56630687948871) (lf 958565) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 5302214727) (lf 1958119) (lf 95667712540696))) (node (node (node (lf 11476770955) (lf 133053390143546) (lf 11476770955) (lf 11476770955)) (lf 1548473) (lf 122610110882003) (lf 68727329366109)) (node (node (lf 3691175955) (lf 138554706460786) (lf 3691175955) (lf 3691175955)) (lf 68723839311917) (lf 68725987057741) (lf 3326259)) (node (lf 8117414155484147122316) (lf 8486466157489704943750) (lf 1908841) (lf 3342701)) (node (lf 32438747504683) (lf 62128917192777) (lf 132507057856689) (lf 95667980976156))) (node (node (node (lf 385035) (lf 14362001475) (lf 385035) (lf 385035)) (lf 100617327796375) (lf 53332287348761) (lf 3187075)) (node (lf 963870386017198226) (lf 1441187618913452064) (lf 123709890863261) (lf 3506497)) (node (lf 35736342732825) (lf 15638012041) (lf 136355080093896) (lf 3424633)) (node (lf 1433647) (lf 123709085524113) (lf 133605898215603) (lf 12214255651)))) (node (node (node (node (lf 106662426919046) (lf 11677769774) (lf 106662426919046) (lf 106662426919046)) (lf 106114751783057) (lf 16309182611) (lf 16712114389)) (node (node (lf 1812111379) (lf 133054732320846) (lf 1812111379) (lf 1812111379)) (lf 16711622839) (lf 136904298930377) (lf 3326235)) (node (lf 3959660571) (lf 696397) (lf 1013431976714764496) (lf 3342675)) (node (lf 1008911880453062800) (lf 14027432139) (lf 62129722466349) (lf 13087408144))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 16308953267) (lf 16443449557) (lf 1121530463204868280)) (node (node (lf 86321931657363) (lf 16107044965) (lf 86321931657363) (lf 86321931657363)) (lf 102816351084699) (lf 14967005387) (lf 3211559)) (node (lf 85835946946058649289785356) (lf 118211393167559) (lf 1612345848116297766) (lf 3228003)) (node (lf 127005338427527) (lf 1071971074416656582) (lf 16040911023) (lf 10201096216))) (node (node (node (lf 13624500363) (lf 13087801408) (lf 13624500363) (lf 13624500363)) (lf 2007229) (lf 999917878962176198) (lf 139104664527037)) (node (lf 5838659591) (lf 139101174472891) (lf 15101305045) (lf 3506487)) (node (lf 1318945) (lf 4899528713) (lf 66527500755017) (lf 3441009)) (node (lf 12550791339) (lf 132505178595533) (lf 1085498367650955440) (lf 10469531676))) (node (node (node (lf 647175) (lf 1597541) (lf 647175) (lf 647175)) (lf 828762948696850582) (lf 53332287332377) (lf 3293443)) (node (lf 84628054252200188107210772) (lf 106115557105825) (lf 9298167940976408625308) (lf 3227973)) (node (lf 53330676293661) (lf 13893214411) (lf 16040960171) (lf 3187075)) (node (lf 1071953480082866342) (lf 8265082710607389065360) (lf 1099011914909499570) (lf 13825064995)))) (node (node (node (node (lf 4764803079) (lf 136351119769646) (lf 4764803079) (lf 4764803079)) (lf 105564995960976) (lf 6241820755) (lf 66527500640313)) (node (node (lf 3422773267) (lf 14362124374) (lf 3422773267) (lf 3422773267)) (lf 12953526425) (lf 9150593986187843240136) (lf 3359007)) (node (lf 102814874558611) (lf 1745091) (lf 1013430876934635680) (lf 3490135)) (node (lf 811043) (lf 14832771277) (lf 16175177933) (lf 9664503824))) (node (node (node (lf 109960827576454) (lf 12482797626) (lf 109960827576454) (lf 109960827576454)) (lf 102816619585683) (lf 16443416725) (lf 207816020082746)) (node (node (lf 954848893111279762) (lf 131956831289446) (lf 954848893111279762) (lf 954848893111279762)) (lf 103366643761306) (lf 122060556353738) (lf 3359023)) (node (lf 121506572230797) (lf 127008023109831) (lf 128108608643239) (lf 3424615)) (node (lf 126455515504774) (lf 1712209) (lf 62129722499121) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 12885729344) (lf 112710479126669) (lf 112710479126669)) (lf 31339772698647) (lf 999917878962077846) (lf 139104597409980)) (node (lf 118207768879251) (lf 12953559197) (lf 16980353237) (lf 3359035)) (node (lf 6509830173) (lf 14564270279) (lf 108807456308923179341512744) (lf 3539313)) (node (lf 4094009387) (lf 114912858284177) (lf 7852679219) (lf 123155772080156))) (node (node (node (lf 3288604689) (lf 16107724912) (lf 3288604689) (lf 3288604689)) (lf 35737953558569) (lf 123709622509781) (lf 3482023)) (node (lf 119307280507017) (lf 106115490054304) (lf 1827031) (lf 3162439)) (node (lf 88521223381137) (lf 13893197963) (lf 16040878283) (lf 3342715)) (node (lf 130853629149350) (lf 63227757764691) (lf 66528306159701) (lf 16107044899))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102266258800686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695688745) (lf 133605092925651) (lf 136905641320661)) (node (node (lf 114910844690577) (lf 16912449603) (lf 114910844690577) (lf 114910844690577)) (lf 35737953443865) (lf 123709622509721) (lf 3178773)) (node (lf 7969822190145161576596) (lf 614467) (lf 1585320401323098144) (lf 3391821)) (node (lf 123708011454621) (lf 7315497035) (lf 130857723248810) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (lf 32439284424723) (lf 7852499029) (lf 136905641238745)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 4094124083) (lf 9150593986187708924056) (lf 3522847)) (node (lf 12550627475) (lf 1630279) (lf 827491) (lf 3408225)) (node (lf 56628540203047) (lf 15906480269) (lf 16175194343) (lf 138548129792016))) (node (node (node (lf 352267) (lf 12483076154) (lf 352267) (lf 352267)) (lf 1548467) (lf 1540279456911474710) (lf 8389501021)) (node (node (lf 3691192343) (lf 136355548954736) (lf 3691192343) (lf 3691192343)) (lf 35738222026781) (lf 1810525) (lf 3162419)) (node (lf 8117288054694580748428) (lf 7896134315035445444742) (lf 8781695141208057757862) (lf 3342697)) (node (lf 3288670217) (lf 53331750412305) (lf 1657386792527724592) (lf 136349643374616))) (node (node (node (lf 385041) (lf 138551351017536) (lf 385041) (lf 385041)) (lf 1396146124410372118) (lf 48934106603545) (lf 1958111)) (node (lf 118209782145159) (lf 35738222010417) (lf 139103322218709) (lf 3408193)) (node (lf 6509830161) (lf 14027399305) (lf 136905372803273) (lf 3342709)) (node (lf 7315267629) (lf 123709085556881) (lf 134706483716307) (lf 136349911810076)))) (node (node (node (node (lf 1204363) (lf 113261375242286) (lf 1204363) (lf 1204363)) (lf 62126769446957) (lf 16309215443) (lf 16443662549)) (node (node (lf 936845490254913676) (lf 13825253454) (lf 936845490254913676) (lf 936845490254913676)) (lf 11511308769138242289688) (lf 136904298930389) (lf 3522841)) (node (lf 1269787) (lf 1663171) (lf 123710025179345) (lf 3490127)) (node (lf 123708011454609) (lf 7315628109) (lf 1941613) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 11289920815357025861650) (lf 14832804051) (lf 136905573990584)) (node (node (lf 14161436819) (lf 136354475212896) (lf 14161436819) (lf 14161436819)) (lf 11584825526706189451290) (lf 14832787659) (lf 3309861)) (node (lf 33537051025429) (lf 47834057990151) (lf 1892455) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 1504246261309063238) (lf 1958095) (lf 100065759117336))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 1515669) (lf 119311441748167) (lf 68727329235005)) (node (node (lf 5838659603) (lf 138555109113976) (lf 5838659603) (lf 5838659603)) (lf 68723839311901) (lf 53332555702301) (lf 3359031)) (node (lf 8117414157133615890572) (lf 1646665) (lf 66528037642343) (lf 3285391)) (node (lf 10994466657705893576714) (lf 53331750363153) (lf 1085498367919587536) (lf 100066027552796))) (node (node (node (lf 647179) (lf 14362894422) (lf 647179) (lf 647179)) (lf 828762948696850582) (lf 66526426882121) (lf 3195139)) (node (lf 963870386017198214) (lf 1441187618913386528) (lf 139103322218653) (lf 3522881)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 136355549880520) (lf 3449251)) (node (lf 3288719399) (lf 132505178546321) (lf 134156727894226) (lf 12482723875)))) (node (node (node (node (lf 1105927) (lf 126455514972206) (lf 1105927) (lf 1105927)) (lf 132504104607919) (lf 8929188018558074372242) (lf 16980549845)) (node (node (lf 3422724115) (lf 136353267253326) (lf 3422724115) (lf 3422724115)) (lf 106115288719513) (lf 123709622395033) (lf 3391773)) (node (lf 3959644179) (lf 11953940565911115726914) (lf 1013431976714764448) (lf 3359063)) (node (lf 319523) (lf 14832738507) (lf 13429734148748914294828) (lf 113259361976336))) (node (node (node (lf 110510650499207) (lf 136351656640566) (lf 110510650499207) (lf 110510650499207)) (lf 12550824083) (lf 14564368533) (lf 1024115)) (node (node (lf 117108257235091) (lf 16241279077) (lf 117108257235091) (lf 117108257235091)) (lf 846779546229620890) (lf 14967005339) (lf 3309863)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 1612345848116068390) (lf 3309923)) (node (lf 127005875298439) (lf 1071978771065200842) (lf 16040714415) (lf 13087473688))) (node (node (node (lf 909820593553113227) (lf 113262583201856) (lf 909820593553113227) (lf 909820593553113227)) (lf 2007189) (lf 8191327264458147414166) (lf 139104664395965)) (node (lf 5838921751) (lf 12685107357) (lf 15101305037) (lf 3522871)) (node (lf 2214830105) (lf 5973352521) (lf 66527500754985) (lf 3457393)) (node (lf 11745452171) (lf 114912858316945) (lf 1990771) (lf 13087506460))) (node (node (node (lf 5301985287) (lf 15435874371) (lf 5301985287) (lf 5301985287)) (lf 101167352037526) (lf 66526963769417) (lf 3326211)) (node (lf 84628054252200188107210760) (lf 106115288670369) (lf 1843423) (lf 3260741)) (node (lf 53328528744465) (lf 13893214411) (lf 15906660555) (lf 3219847)) (node (lf 1071953480082866342) (lf 8855378520966094717072) (lf 133605831098546) (lf 14362001443)))) (node (node (node (node (lf 188423) (lf 138550143057966) (lf 188423) (lf 188423)) (lf 131954281685166) (lf 7852433491) (lf 1693419988130267224)) (node (node (lf 5570256915) (lf 126458199326806) (lf 5570256915) (lf 5570256915)) (lf 16711688377) (lf 8265118743802991411352) (lf 3408159)) (node (lf 10537361555) (lf 1679561) (lf 1859683) (lf 3539287)) (node (lf 1315106069726691362) (lf 15906513101) (lf 16980484301) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (lf 133603213631667) (lf 9003002018649834406036) (lf 2072701)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 846779546229620890) (lf 122060556353690) (lf 3440943)) (node (lf 121506840682645) (lf 118211393151111) (lf 131407143526567) (lf 3457383)) (node (lf 126456052375686) (lf 53331750412365) (lf 62129454063665) (lf 10201374744))) (node (node (node (lf 112159850864778) (lf 126456722931776) (lf 112159850864778) (lf 112159850864778)) (lf 30239992635415) (lf 999917328870719638) (lf 139104597278908)) (node (lf 100615582834823) (lf 16980123837) (lf 14832803997) (lf 3391803)) (node (lf 2214797329) (lf 15638012103) (lf 108807751488355205353373736) (lf 3359091)) (node (lf 3020251149) (lf 132506252353743) (lf 64329148424243) (lf 10469810204))) (node (node (node (lf 97316510998665) (lf 16241279043) (lf 97316510998665) (lf 97316510998665)) (lf 35737953558553) (lf 136903762043093) (lf 3514795)) (node (lf 119309428007061) (lf 106115489988768) (lf 1827023) (lf 3162443)) (node (lf 106113677893785) (lf 13893197963) (lf 16040878251) (lf 3391869)) (node (lf 1450033) (lf 47834460741651) (lf 68727597867093) (lf 16241279011))))) (node (node (node (node (node (lf 1138823) (lf 105564793733166) (lf 1138823) (lf 1138823)) (lf 35737416622097) (lf 118211795902611) (lf 16712114419)) (node (node (lf 792721505079361672) (lf 16913031292) (lf 792721505079361672) (lf 792721505079361672)) (lf 66524816023593) (lf 136903762043081) (lf 3326229)) (node (lf 7969822186296669536392) (lf 680003) (lf 1585320401323032608) (lf 3359055)) (node (lf 106113677861009) (lf 6241787981) (lf 130857723052202) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 113261912113206) (lf 13355786375) (lf 13355786375)) (lf 63225878470707) (lf 6241820693) (lf 136904835801273)) (node (node (lf 14161207443) (lf 126458870415456) (lf 14161207443) (lf 14161207443)) (lf 4094124059) (lf 14967087315) (lf 3178789)) (node (lf 12550627467) (lf 47834058006599) (lf 860261) (lf 3440993)) (node (lf 56628003266567) (lf 1695823) (lf 16175194319) (lf 85772107743256))) (node (node (node (lf 614411) (lf 126456320278586) (lf 614411) (lf 614411)) (lf 1466517) (lf 1540279456911376406) (lf 8389500989)) (node (node (lf 5838675991) (lf 138554572243056) (lf 5838675991) (lf 5838675991)) (lf 68723839311931) (lf 68725987057749) (lf 3277107)) (node (lf 8117414157133615939732) (lf 8486430125394151096454) (lf 1071984270166769830) (lf 3244397)) (node (lf 7046897705) (lf 62127843434513) (lf 1657386792259289136) (lf 138548666662936))) (node (node (node (lf 647185) (lf 13825065027) (lf 647185) (lf 647185)) (lf 101717107957911) (lf 53332287348809) (lf 1949918)) (node (lf 819738705199775878) (lf 35737953509409) (lf 123709890928797) (lf 3440961)) (node (lf 6510092321) (lf 15638143177) (lf 136355549880550) (lf 3252619)) (node (lf 7315365933) (lf 132505178579089) (lf 134706483716275) (lf 138548935098396)))) (node (node (node (node (lf 1597579) (lf 117659421818926) (lf 1597579) (lf 1597579)) (lf 62126769446953) (lf 14430134419) (lf 139104933028053)) (node (node (lf 936845490254913672) (lf 126457662455886) (lf 936845490254913672) (lf 936845490254913672)) (lf 12953526455) (lf 123709622493337) (lf 3244315)) (node (lf 1946378259) (lf 1728707) (lf 123709890961617) (lf 3539279)) (node (lf 1008894837687255184) (lf 7315496973) (lf 68727060930637) (lf 105562780467216))) (node (node (node (lf 891803995751907463) (lf 126456051843126) (lf 891803995751907463) (lf 891803995751907463)) (lf 12550856883) (lf 16443416787) (lf 1121530463204868280)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916399648923) (lf 14832787611) (lf 3326245)) (node (lf 51131384569883) (lf 56630151012359) (lf 57731273252903) (lf 3539297)) (node (lf 100617059360903) (lf 8781650092566125297862) (lf 1958063) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 2007225) (lf 122610110881943) (lf 14020088509751603462204)) (node (lf 47832446984211) (lf 12953559227) (lf 68725987057693) (lf 3424567)) (node (lf 221207) (lf 5436416071) (lf 62129454243913) (lf 3375473)) (node (lf 10994520700901422022666) (lf 62128917192721) (lf 1085498367919587504) (lf 102265050841116))) (node (node (node (lf 5301985291) (lf 15033172035) (lf 5301985291) (lf 5301985291)) (lf 101167352135846) (lf 66526426882073) (lf 3227907)) (node (lf 1253401) (lf 1441187618644951072) (lf 139103053717661) (lf 3547567)) (node (lf 35736342732817) (lf 1663051) (lf 16040960227) (lf 3506553)) (node (lf 1360113478899417126) (lf 132506252353681) (lf 134156727894194) (lf 12885426211)))) (node (node (node (node (lf 73735) (lf 131953073193006) (lf 73735) (lf 73735)) (lf 132503030849681) (lf 1744981) (lf 2039929)) (node (node (lf 5570207763) (lf 138552290541646) (lf 5570207763) (lf 5570207763)) (lf 136902151184567) (lf 136904298930329) (lf 3440925)) (node (lf 3959644171) (lf 1646787) (lf 1013431976714698912) (lf 3424599)) (node (lf 352291) (lf 15906480331) (lf 13429788191944442740780) (lf 117657408552976))) (node (node (node (lf 110511187370119) (lf 138550679928886) (lf 110511187370119) (lf 110511187370119)) (lf 16308986035) (lf 16443482325) (lf 1024059)) (node (node (lf 10537345173) (lf 16643981413) (lf 10537345173) (lf 10537345173)) (lf 103366643826858) (lf 14966939803) (lf 3162411)) (node (lf 85837127663781805736280076) (lf 118210990497927) (lf 1612345298024710182) (lf 3342691)) (node (lf 100067236438150) (lf 1071978771065200838) (lf 1974385) (lf 113259898847256))) (node (node (node (lf 42334217805837) (lf 117660629778496) (lf 42334217805837) (lf 42334217805837)) (lf 1098981675520901268) (lf 999917878962176150) (lf 139104127525053)) (node (lf 47832446984199) (lf 16980091067) (lf 16980386013) (lf 3178809)) (node (lf 2214830097) (lf 5436416009) (lf 66528037642313) (lf 3482023)) (node (lf 12550758539) (lf 123709085573321) (lf 7852679267) (lf 113260167282716))) (node (node (node (lf 647215) (lf 15436636262) (lf 647215) (lf 647215)) (lf 100617260679318) (lf 53332287234073) (lf 3350935)) (node (lf 88520954929301) (lf 869298094524989600) (lf 15101321431) (lf 3293509)) (node (lf 53330676293657) (lf 1679563) (lf 15906660523) (lf 3244411)) (node (lf 130853696299178) (lf 8855446076609772716176) (lf 2007157) (lf 15033172003)))) (node (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (lf 131953275027600) (lf 6241853525) (lf 1693419988130267192)) (node (node (lf 10134659219) (lf 131955757547606) (lf 10134659219) (lf 10134659219)) (lf 16711622809) (lf 9150593986187843240088) (lf 3440927)) (node (lf 102814874558603) (lf 1745097) (lf 13060808269526108487714) (lf 3244381)) (node (lf 1368103) (lf 14027432077) (lf 139104396091597) (lf 131951059927056))) (node (node (node (lf 106507) (lf 113262180548666) (lf 106507) (lf 106507)) (lf 133602945163411) (lf 1761367) (lf 8389566573)) (node (node (lf 1677910035) (lf 136354877866086) (lf 1677910035) (lf 1677910035)) (lf 102816283967642) (lf 122060556288154) (lf 3457327)) (node (lf 121508719763613) (lf 127007486173319) (lf 127008828350631) (lf 3506535)) (node (lf 3825541159) (lf 62127843434573) (lf 1657386792527921232) (lf 126454038577176))) (node (node (node (lf 112160656171146) (lf 131954281152576) (lf 112160656171146) (lf 112160656171146)) (lf 1396146674501828646) (lf 1777753) (lf 139104060407996)) (node (lf 118207768879239) (lf 139101174472861) (lf 16980353229) (lf 3522875)) (node (lf 4362346521) (lf 13490512009) (lf 136905372803303) (lf 3178869)) (node (lf 7315234859) (lf 123709085573265) (lf 7718330451) (lf 126454307012636))) (node (node (node (lf 114908697043081) (lf 16241942642) (lf 114908697043081) (lf 114908697043081)) (lf 66524816023607) (lf 119311441764505) (lf 3547567)) (node (lf 119307817394313) (lf 106115221553312) (lf 14967038159) (lf 3244363)) (node (lf 123705863938201) (lf 1663115) (lf 16040681643) (lf 3416479)) (node (lf 35737416622125) (lf 63227757748243) (lf 13724918087124272316500) (lf 16643981347))))) (node (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 16309199059) (lf 139104664576213)) (node (node (lf 936836693155217544) (lf 117661569302606) (lf 936836693155217544) (lf 936836693155217544)) (lf 66524816023577) (lf 119311441666201) (lf 3424537)) (node (lf 7969822190145161576584) (lf 811075) (lf 1585320401054597152) (lf 3440975)) (node (lf 123705863905425) (lf 7315529805) (lf 129757540335786) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 63225610002451) (lf 7852433429) (lf 136905574121688)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 3959840811) (lf 14967087307) (lf 3195173)) (node (lf 837755303000948874) (lf 56630151028807) (lf 893029) (lf 3473761)) (node (lf 56628540137479) (lf 5436465223) (lf 16175194287) (lf 10200834072))) (node (node (node (lf 10403029131) (lf 131953878499386) (lf 10403029131) (lf 10403029131)) (lf 2007219) (lf 1540278906820018198) (lf 8389369917)) (node (node (lf 47832447000599) (lf 136355683172466) (lf 47832447000599) (lf 47832447000599)) (lf 35738221912093) (lf 53332555767837) (lf 3309875)) (node (lf 8117414157133615939724) (lf 8486466154191170060422) (lf 1071983720075411622) (lf 3309933)) (node (lf 1400875) (lf 62128917192781) (lf 132507057856721) (lf 10469269532))) (node (node (node (lf 5301985297) (lf 13826023502) (lf 5301985297) (lf 5301985297)) (lf 101717107859607) (lf 66526963769431) (lf 3162371)) (node (lf 963853893275631750) (lf 1441187618913452080) (lf 139103322218701) (lf 3473729)) (node (lf 18143888220177) (lf 14564270217) (lf 131957033582792) (lf 3375481)) (node (lf 7315234829) (lf 132506252353737) (lf 134706483585203) (lf 11677319203)))) (node (node (node (node (lf 1597587) (lf 123156980039726) (lf 1597587) (lf 1597587)) (lf 62126769446929) (lf 133605092909203) (lf 16980582645)) (node (node (lf 1204243) (lf 131955220676686) (lf 1204243) (lf 1204243)) (lf 12416639129) (lf 136903762026649) (lf 3277083)) (node (lf 1946378251) (lf 1859779) (lf 123709890896033) (lf 3277139)) (node (lf 1008911880453062808) (lf 100344827939109294114947084) (lf 68727060930605) (lf 9664225296))) (node (node (node (lf 9740205152083120300038) (lf 131953610063926) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12282388627) (lf 14832836821) (lf 136904768684216)) (node (node (lf 1243039678253408274) (lf 15435874405) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 103916399583387) (lf 14832722075) (lf 3162407)) (node (lf 51131384569877) (lf 98531217821732469624815622) (lf 1612345848116297798) (lf 3162467)) (node (lf 127005875364007) (lf 999913480378728646) (lf 16040911055) (lf 105563317338136))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 1548437) (lf 118211661586583) (lf 139104664527069)) (node (lf 3691175943) (lf 106115557187741) (lf 12839492372788570325020) (lf 3473719)) (node (lf 157232310468630) (lf 7047028807) (lf 62129454243881) (lf 3408241)) (node (lf 102816082649227) (lf 123709085573325) (lf 1085498367919390896) (lf 105563585773596))) (node (node (node (lf 385031) (lf 15033983072) (lf 385031) (lf 385031)) (lf 101167352135830) (lf 66526963769429) (lf 3260675)) (node (lf 31338296188951) (lf 106115557171377) (lf 139103053652125) (lf 3178821)) (node (lf 53328528777233) (lf 1486229663507824650) (lf 16040960203) (lf 3539321)) (node (lf 97318524510375) (lf 8855446076609906966728) (lf 134156727763122) (lf 1597475)))) (node (node (node (node (lf 2617319431) (lf 133052584837166) (lf 2617319431) (lf 2617319431)) (lf 132504104607889) (lf 5973385299) (lf 66528306077753)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 136901614297241) (lf 136903761928345) (lf 3522845)) (node (lf 10404224881745549475850) (lf 1679555) (lf 1013431976446263456) (lf 3473751)) (node (lf 417827) (lf 13758980237) (lf 16980517101) (lf 123154966773776))) (node (node (node (lf 110511187435657) (lf 105565599039546) (lf 110511187435657) (lf 110511187435657)) (lf 16308920467) (lf 14832803989) (lf 942139)) (node (node (lf 117108525703317) (lf 16912449637) (lf 117108525703317) (lf 117108525703317)) (lf 103366643826842) (lf 14161633435) (lf 3309867)) (node (lf 121506840682651) (lf 127007083520135) (lf 128108608643271) (lf 3359079)) (node (lf 126456052433063) (lf 1071978770998051014) (lf 62129722695761) (lf 117657945423896))) (node (node (node (lf 86321394720907) (lf 123158187999296) (lf 86321394720907) (lf 86321394720907)) (lf 1499191) (lf 972895731106496662) (lf 139104597410012)) (node (lf 100615582834835) (lf 139100906021021) (lf 15101304989) (lf 3211577)) (node (lf 4362346525) (lf 14027399367) (lf 66528037642281) (lf 3506545)) (node (lf 102266259726474) (lf 132505178595529) (lf 7852679251) (lf 117658213859356))) (node (node (node (lf 5435957261) (lf 16107044931) (lf 5435957261) (lf 5435957261)) (lf 1515577) (lf 66526963769369) (lf 3449251)) (node (lf 119307817394327) (lf 106115490054320) (lf 15101321423) (lf 3342661)) (node (lf 53330676293649) (lf 1695947) (lf 15906463915) (lf 3309947)) (node (lf 130853696299174) (lf 1728595) (lf 68727597867123) (lf 15435874339)))) (node (node (node (node (lf 581639) (lf 105565330604086) (lf 581639) (lf 581639)) (lf 131954281685136) (lf 7852466261) (lf 1693419988130136120)) (node (node (lf 10403094675) (lf 133055269191766) (lf 10403094675) (lf 10403094675)) (lf 136902151184537) (lf 9150562459341049888920) (lf 3473695)) (node (lf 10537361547) (lf 1745101) (lf 16309346531) (lf 3318163)) (node (lf 56628540153895) (lf 15906611405) (lf 138554573168844) (lf 133050571571216))) (node (node (node (lf 2885787659) (lf 117660227125306) (lf 2885787659) (lf 2885787659)) (lf 133603213598867) (lf 48934106488855) (lf 8389566557)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 120960373571738) (lf 3506479)) (node (lf 121506572181645) (lf 127008023044231) (lf 1071984270166999238) (lf 3539303)) (node (lf 7046766631) (lf 53331750412361) (lf 1657386792527921200) (lf 131951596797976))) (node (node (node (lf 139275) (lf 133053792796736) (lf 139275) (lf 139275)) (lf 1396146674501828630) (lf 53332287348821) (lf 1139544861982818492)) (node (lf 118209782161559) (lf 16980091037) (lf 14832738461) (lf 3350935)) (node (lf 6509830169) (lf 14564335817) (lf 132506789404873) (lf 3277173)) (node (lf 4094042157) (lf 132505178595473) (lf 7718199347) (lf 131951865233436))) (node (node (node (lf 114910844559501) (lf 16643981379) (lf 114910844559501) (lf 114910844559501)) (lf 31339772715033) (lf 123709622509769) (lf 3211529)) (node (lf 6789122479188201341064) (lf 1597507) (lf 1843297) (lf 3293515)) (node (lf 106113677893777) (lf 1679437) (lf 15235375275) (lf 3383707)) (node (lf 62125695688749) (lf 12470512450370236071954) (lf 13724936101522781798484) (lf 16912449571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1652466c40b08a1 0x83c40248cf8a4e 0x81c3c648d18412 0xeaa468c8d10f0e) (w 0xd7c19048d38782 0xedc1ab83b291ab 0x236646885c491af 0x1cda46dc0630f35)) (q (w 0x237e37088dd8efe 0x1b8434cc77f0d31 0x1aea471c14f11c3 0x152c45548e58ed6) (w 0x1dfc37048e7914a 0x229c23b87be91d3 0xf4c1d948eb9186 0x1bae33e86ea91db))) (q (q (w 0x42c15b48ef85da 0x23ce3b5876891e3 0x23de30e88f58dca 0x1da447cc76b0ea1) (w 0x23f628f853e91f7 0x1ae247fc4870641 0x1dac39249018efe 0x141c482c7691207)) (q (w 0x141a484c61f120f 0x152c30d490b82ca 0x243e34c8720921b 0x187a488c77f0ecd) (w 0x1c823b4c6770ed2 0x23743b349138efe 0x152c486852f122b 0x1b663bf86d8922f)))) (q (q (q (w 0x66c37a871f0d55 0x19e439d49198626 0x1ae647486b89237 0x12e2474c9110d95) (w 0xc3c2c0491d86ee 0xc8c1db491f8616 0x248e13b826e9243 0x2352492c33b076d)) (q (w 0x24a61da89278722 0xc82495c77f0e99 0x9ba496c3d307b2 0x241430f492f847a) (w 0x24ce33e86a29263 0x1aa43a2c7650e89 0x1bc249ac19b0b2a 0x165618985950e8a))) (q (q (w 0x7b23a2c1d103f1 0x6b413949378346 0x178c2c0493981b6 0x24f61dc83b49277) (w 0x1f7a49fc20705d9 0x37422c49418586 0x24a649483b69287 0x1e5a46cc54b11b1)) (q (w 0x17124a2c16502c2 0x1d3417685070c32 0x4230cc6e10e42 0x1dc43614947847e) (w 0x1b0e0cd82290d4a 0x11624a4c27d04b9 0x1cda4a5c35706be 0x23c24a6c5bd1256))))) (q (q (q (q (w 0x1b6437048f1857e 0x25462cb85ca929f 0x51a4a9c3770fa9 0x10a4493495585ba) (w 0x12f425d85130a2a 0x18042f7495789e6 0x256e2cb858092b3 0x424aec5630c4d)) (q (w 0x1cac394495f90d6 0x14144b1c6e912c3 0x259e3aa870892cb 0x1c2a4b4c3e70a2d) (w 0x19dc366470b8e56 0x25ae48785048cef 0x25b608d811f0021 0x25b236dc77d0db5))) (q (q (w 0xbaa4b7c1211076 0x2214008496592ca 0x25ce428801092e3 0x424bac86f0021) (w 0xf5419049779076 0x145c27384e312f3 0x134c4bc497b8a26 0x139c1e7851492f3)) (q (w 0x25ec249848d0642 0x138c190497b89ee 0xdc425e44e789ce 0x11f447f497d89ba) (w 0x1af633c86bc91ff 0x49a4bfc3cf0641 0x12e24c0c00d001e 0x1b2a4c1c30b061a)))) (q (q (q (w 0x23d430f49858efe 0x26264c286e0930f 0x19ec368498b84c2 0x263e3508261131b) (w 0x135428a89270971 0x1dac38a499189e6 0x11144cac69d1327 0x26663bf8712932f)) (q (w 0x2676222899b8ece 0x424cfc6770d39 0x19f436049a19046 0x268e4c987068d83) (w 0x2154413827d1141 0x269e0d78274934b 0x20ca4d4c4dd0641 0x26ae414882708ce))) (q (q (w 0x1dea4d6c9990e41 0x19ec350477b8efa 0x215c13e88aa8cf7 0x1bbc18946a19052) (w 0x66c33a86ac935f 0x1ab60e781f88ceb 0x19924d8c6010c55 0x181431549b389ea)) (q (w 0x26de16882b6936b 0x26e615b804d0569 0x11524ddc96305d5 0xc3422d49bd881a) (w 0x7442c249bf8612 0x270e10982f69383 0x19924e2c6010bd9 0x6bc0fb49c789ee)))))) (q (q (q (q (q (w 0x272e3bf87049393 0x157446249cd8e42 0x180431349cf917e 0x22742ae889a93a3) (w 0x275648d871693a7 0xd1a366c8e50d99 0x90c13643478612 0x275e3b5870691cb)) (q (w 0x1512472c1af11c9 0x7e24ecc1af0b62 0xb0c3ee49db835e 0xb0c42449dd908a) (w 0xb2c40d49df8fc2 0xc3c2a349e18f92 0x152c29949e38612 0x1ab633186ac93cb))) (q (q (w 0x424f3c8090021 0x219c00849e9937e 0x27b60e781f493d7 0x27be23e840508a9) (w 0x173c2e683610ad1 0x211408887dc93e3 0xb3411682b493e7 0x35c11c826e93eb)) (q (w 0xd7c1b285d093ef 0x27ee33c875293f3 0x27f640684671031 0x1d6a4ffc0490109) (w 0x88415a475b8efe 0x142648285089403 0x280e1208249056d 0x1a94502c7710ccd)))) (q (q (q (w 0x1872503c19b0006 0x17e430f4a098a92 0x282e23b861e8bf3 0x199e33486670005) (w 0x1882334c357068d 0xeca474c26111d2 0x1f0a334c3b70cd2 0x2012506c27b04fa)) (q (w 0x28464008a0f84fa 0x1b72509c3d70641 0xa0430f467d8cfa 0x28561bb85808dbb) (w 0x1424505c2811415 0x68c29a450988ee 0x286633c86ce942f 0x286e026804f0b11))) (q (q (w 0xfc250ec377076d 0x287e2e685cf06c2 0x160a510c54b0c41 0x24ac3824a238b2e) (w 0x19e633c86e69257 0x7d2512c5f50cad 0x19e43a94a2783a2 0x17d415f865a8cf3)) (q (w 0x28a62cb86568ea7 0x12e44d4c4d91351 0x48c20684c09457 0x28be4c4825e945b) (w 0x3642294a3185d2 0x196a519c00f11fe 0x162c5124a35848e 0x130c2fa865a946f))))) (q (q (q (q (w 0x28ee09184ba9473 0x28f632e82510cad 0x28da50cca190e75 0x157c2e54a3f8986) (w 0xc2c18684c09483 0x29162a4852e9487 0x225237dc7710df5 0x13444bc4a478bee)) (q (w 0x29261ed851092f3 0x1d32525c2d10cb5 0xa044304a4d9332 0x294620584c0949f) (w 0xeda529c76b0e71 0xc8252ac5af0672 0xac22d4a5789a6 0x10bc1904a59804e))) (q (q (w 0xe644a5845514b7 0x297e2d983b294bb 0x1c12530c3310759 0x15a42e549119222) (w 0x298e21883208ad3 0x299623c847f0641 0x116a533c5b303f1 0x12441904a698676)) (q (w 0x29b62688a5694d7 0x7da537c46d0c3d 0x13c1d94a71843e 0x14cc50c826094e7) (w 0x29de2b3862694eb 0x130253cc1d303f1 0xf544bf4a7b86fa 0x29f62d983b692ff)))) (q (q (q (w 0x4253fc1b904e9 0x19dc12f4a818f66 0xbf412482fa9507 0xc50286ee950b) (w 0x17bc4484a058626 0x2a2612182f8950f 0x88c5034a8b8482 0x11542158512951b)) (q (w 0x2a461f38320951f 0x144a549c23b04e9 0x18a254ac5170732 0x8ec15e4a978a92) (w 0x14541af85129533 0x2a7621886569537 0x140a54fc3590685 0xf3428349bb9376))) (q (q (w 0x2a8e39587569543 0x12f2552c40b08a9 0x250a553c4dd06ea 0x10d42f5494391fe) (w 0x2aae20384bb1553 0x2ab62d583770759 0x196a557c4690a05 0xd6422a4ab189aa)) (q (w 0x18c3c44ab388b6 0x230255bc801156b 0x22255cc6370816 0x110a55dc3990742) (w 0x140a55ec14f132a 0x130c0a78abf921e 0x13e452884b90216 0xe4c25d4ac18816))))))) (q (q (q (q (q (q (w 0xab40934ac38982 0x3140a74ac5814e 0x2b2611d85f2958f 0x1452565c22f04dd) (w 0x1512566c18b07c6 0x17aa567c36106ae 0x9243154ad18a3e 0x2b5616582e895a7)) (q (w 0xfca4c3c98705d1 0xc7428885130302 0x17d430d4ad7863e 0x2b6629f85eb0a92) (w 0x2b6e22289ad0a0d 0x6a256ec17b05f1 0x2b7e29a852f0a9e 0x2b86249848d0641))) (q (q (w 0x18840fd85490ba1 0x29aa571c28705da 0xf845484a6b8916 0x91c12882b487c3) (w 0x2b9648785069523 0x1882573c111029d 0x241e2a58477120e 0x2b1c0628469132d)) (q (w 0x1e040aa87a495d3 0x13f419c845a95d7 0x2bbe2cd858095db 0x16f2551caa30e51) (w 0x205a578c54d0792 0x1622579c6330816 0x182c2f54af586fa 0x167a57cc51f15ef)))) (q (q (q (w 0xbe417e821705b6 0x141c4e683aa95f7 0x26364c6871895fb 0x1943c34aff84be) (w 0x2c0e110825e9603 0x53c4cfc99f04bd 0x2c1e120862a960b 0x1524314827704bd)) (q (w 0x1cac368873d0a5e 0x2004584c4450e32 0x31c3d44b0b8442 0x20341948b0b091e) (w 0x146c583845d08f6 0x200430185eb0bde 0x240c2814b0b9026 0x1f2422281590e2a))) (q (q (w 0x136c19489fd01a6 0x12fc406880f0986 0x202c58584f909e6 0x240e4008af91026) (w 0x2c363968933158d 0x240a587c5f51415 0x2b940a7490389f6 0x2c4658385ee95cb)) (q (w 0x16f2589c60308f6 0x31c5844b158782 0x2c1c22e848f0f52 0x204c30185ef0442) (w 0x265c0a74b099002 0x42c58cc0d3162f 0x5644b687c89637 0x27f458d8b1d9012))))) (q (q (q (q (w 0x13cc4074b1b901a 0xca45848b1b163f 0x146c40084f9101a 0x198c481804d0b12) (w 0x2be440984fb1016 0x2c2602b80529207 0x141a54cc1d51531 0x18d440d4b1b877e)) (q (w 0x200c25f84d91643 0x2c960ac87c89647 0x2c9e4818a991645 0x1ea4594c15f15d1) (w 0x2c1c535848f101e 0xc7c40486030bde 0x2be440983290216 0x14bc0df81a89657))) (q (q (w 0x1c64395873d0a6a 0x1acc38883ff0882 0x19c4339871f0dbe 0x201c06880cb0006) (w 0x42c01d8b170fce 0x27f4406880b0652 0x95c20a85d3163e 0x198c02685890a36)) (q (w 0x2c7a01dcaf91026 0x202c595803b163a 0x13e44068b2709f6 0x57c3d4403b9206) (w 0x2c760a487c89207 0xaf201dc37d0075 0x2c8c4a385f30aea 0x18d44014b239012)))) (q (q (q (w 0x181c40d8123164f 0x4459180a70bde 0x2c9a591c8090076 0x181c40d85f3128e) (w 0x2c8c40485730bd6 0xa5457d403b8076 0x5cc0ba8787100a 0x42c574417382a2)) (q (w 0xca44078173097e 0x202c585880d1016 0x123c21787a909f6 0x2c4c2f78b0714d6) (w 0x204c18f88090c06 0x2bee044878682e7 0x2c2e11d860b0bdd 0x1ea237bc6f70625))) (q (q (w 0x181c5904b138206 0x2cae11885ee9647 0x200458588031646 0x484592814e9617) (w 0x2c942814b238216 0x2b72592c4c309b6 0x201440d829905ba 0x57c0b286350f52)) (q (w 0x2c8c0a78803024e 0x1a7459284bf0216 0x1c543bf876b0e42 0x2c2c06984450e26) (w 0xca4003800513fa 0x13e458f880b101a 0x204c01d817309f6 0xec2b98af68077)))))) (q (q (q (q (q (w 0x5ce01585408077 0x199201dcaf90075 0xa1c4024af78b56 0x2c2e06f87a895f3) (w 0x152c29789150c41 0x1b2a48ac813102a 0x97c28186cb9226 0x2c961ed83b29227)) (q (w 0x189a4a6c94d0a5d 0x15b433245c78b8e 0xf044a64b2d8bd6 0x1cac38c494d8a96) (w 0x144c0c383f2965f 0x145a598c5a10a22 0xa6417e4b33830e 0x2cde2b78664966b))) (q (q (w 0x152c48688fb0b79 0x2b5259cc813102a 0x1b4a59dc72d0dd6 0xa422a46d38dda) (w 0xca44054b3d88a2 0x12e421a8b2c967f 0xf0459c4b2d8076 0x2cdc5964b39902a)) (q (w 0x1d5438b403b8076 0x2a8c2804b2d888a 0x62417c4b378b7a 0x2d0e15881d69683) (w 0xeca5a2c6d304c5 0xd142284b478b56 0x22c3c34b49967a 0x170c03c815103f6)))) (q (q (q (w 0x2d2e1e085c280f3 0x14425a6c48114ed 0x9c0dc4b4f8902 0x1cea5a8c26d04de) (w 0x1345a14b2d965a 0x2d4e2f985891687 0x200c5aac1210f91 0x34c572863502b2)) (q (w 0x8ec5934b578216 0x29dc22e8b571002 0x1796406880f0bca 0x17945abc6050bdd) (w 0x2d4c28d894d1032 0x203c40583290782 0x13e427984fb101a 0x162c25c84bf0cc6))) (q (q (w 0x206c40a839f072a 0xc842cc88130b36 0x17ca01dc8090076 0x147c2f2c5eb048e) (w 0x29da01dc03b16a7 0x29342204b59885a 0x29361e083290b7a 0x1992077c0ef1625)) (q (w 0x1e42834b138b42 0x1c4c3bf87210e9a 0x29da03cc3c10882 0x2d7622e8b5b8c0a) (w 0x16ac405832900f2 0x204c01d83f70b16 0x34c0a74b5f902a 0x1cf43518adf16c3))))) (q (q (q (q (w 0x1ca4396872b0dda 0x4c26681590a0a 0x49409080110f92 0x1acc28e86351006) (w 0xc4c37a871f0e66 0xca403c846508be 0x2d7c1d9880b0782 0x174c40887e7100e)) (q (w 0x204c20883f70b16 0xe6c1bf840b101a 0x42c2cc88150746 0x206c1cf8395097a) (w 0xec20383210b36 0x202a351c80f1012 0x27f42a58a4d168e 0xe6c40a86a31032))) (q (q (w 0x203419083950b32 0x2024407840b080e 0x204c01d83f70b16 0xe7c1cd85108d47) (w 0x293620184810642 0x1a7425e810b158d 0x11043d487150ed6 0x14440a8845d092a)) (q (w 0xfdc1cf839b0a2a 0x2d6256fc56f101a 0x2b7a5acc32114d6 0x199440685ab167e) (w 0xec3518a4d16b2 0x1442526c8131012 0x29ac216842b0b8e 0x202452685990642)))) (q (q (q (w 0x206a2e3c6a30076 0x23e42e04a4d95e6 0x1e1c4688715078a 0xca40c481870882) (w 0x1174526880d093e 0x16ac28a85111016 0x152c01d83f70b16 0xe7c2cd831f1032)) (q (w 0x61c3d445c18736 0x1cbc3b886ee91f3 0x170433246ef8626 0x204c2e388150d46) (w 0x171e20383208b83 0x2c4c01d88090b82 0xc842cd8a4c8b83 0x1a8e01d88090806))) (q (q (w 0x27f2526c4fb0b81 0xca403c845d16b6 0xe6c1d18a4d1016 0x204c01d83f70b16) (w 0x171c351880d102a 0x14ba351c03b1012 0x1a8c58f4a4d8a96 0x85c59a45c18b82)) (q (w 0x57c40287870f52 0x1a8e0a8816502c6 0x2b7e39289930885 0x170459fc5990b8d) (w 0x19922e0c03b1012 0x2d7e2e08b5b8b52 0x2d8e30282310bd9 0x10ac569cad30cb5)))))))) (q (q (q (q (q (q (q (w 0x166c30083210852 0x16245a184bc96cb 0x101c1908395073e 0xc4a5a1c5a90a3e) (w 0x90c58e46f18de2 0x181426685ed048a 0xc8c29f8549166e 0x147c1fb858b00f2)) (q (w 0x2d9440d85c10b52 0x2c761e088090076 0x11a44da829d0f51 0xe6c1d18b1d08ba) (w 0x2034190880f1016 0x101c25284f309f6 0x20245af84b30816 0xd0a58ec8150076))) (q (q (w 0x2d7e29f85410056 0xcf42a34b658a92 0x2d9e2b5853e867b 0x17d430d83b316c9) (w 0xe6c2058b430bda 0x16a42038321072a 0x1e44054b438a3e 0x1dfc3b38b4309f6)) (q (w 0x11041cd83a30e26 0x101c40689fd0642 0xfdc2c588090816 0xc8c40c88150076) (w 0x147c2d48b1d16ce 0x15ac0b940798b82 0x162425e804d0022 0x13cc1908395073e)))) (q (q (q (w 0x1e440784070822 0xec4048b1d16ce 0x1e62e085a90a3e 0xeca2e0c55d0c4d) (w 0x2cfc03c4b1d86f6 0xba201dc03b1012 0x180432b407993c2 0x4406c8902967f)) (q (w 0x2ec5604b439012 0x2d2422e834508b6 0x2b544024b659012 0x30c549880096d3) (w 0x29644018ac10176 0x2d2422e8b650c6a 0x12243d4816b1012 0x206c5a388091692))) (q (q (w 0x137c1cc89a90f92 0x202419083750972 0x2d961b983b29583 0x12045a485ab12fe) (w 0x20241908ac1101e 0x5644b54ac189f2 0x18d440180d31646 0x1f245a3880b0782)) (q (w 0x12e426184df0732 0x20241908ac306ea 0x2dae400880d102a 0x2db61ba84d30971) (w 0xc845b58b6f901e 0x2cfa5b5cac11012 0x2dce40d8b719352 0x2dae01d880916d6))))) (q (q (q (q (w 0x1ea414b80db04dd 0x8ec008815915d2 0x18d440181250246 0xc84561810b101a) (w 0x2d1c40583291012 0x12e426f83990f92 0x2034404832106ea 0x2ba65b588131582)) (q (w 0x2dba595c6051655 0x2dcc404832115d2 0x1ea2574c03b1012 0x2dbe2228b6b818a) (w 0x2dd622289ad0a01 0x2d5425f4b5d96ba 0x200c5ae84c3099a 0x20541e080d30c6a))) (q (q (w 0x2d5a5aac8130652 0x2d544008b270476 0xdd427d880f1016 0x2034404832109e6) (w 0xec5b98ae91582 0x37c2514ac19012 0xc4a574c45108b6 0x1c7c19386f58dea)) (q (w 0x66c28d86ab0a5e 0x17d42fd81c10bd6 0x1d5c48686210b8a 0x1ca4395876d0e7a) (w 0x152c59b85010b1e 0xdd425c4b558782 0x11745aa84c316af 0x203c57b880b1692)))) (q (q (q (w 0x204c40887e7100e 0x2054404832106fe 0x1ea25aecac11032 0x2db45ae4b73850e) (w 0x2d525aec8090642 0x2d1c407880b13fa 0x12e4261839909a6 0x1f9c4038b5d06ea)) (q (w 0xc841bf88131022 0x2b0440c88151012 0x1404261865696bb 0x1cdc2fa877f0e42) (w 0x204c2a5852f122e 0x28925bbc8150782 0x1d9c280890d0986 0x5a41744a258e42))) (q (q (w 0xdd45154b79850e 0xc845ae881b16f7 0x78c2ca4b5d9012 0x1714239846f16fb) (w 0x201c3a68a250b7a 0x289640d854b1022 0x14045bfc9050c35 0x197432c84c30bea)) (q (w 0x2e0e0ac85029703 0x1c8451286490a01 0x253448b87370efe 0x146c19483c10a5e) (w 0x203c2c0880b13fa 0x2034279837509f6 0x152c5ae866309f2 0xec40a8ac11032)))))) (q (q (q (q (q (w 0x2024190837f1026 0x2b061f285ce944b 0x14bc29a81bf0ab5 0x2d765898a24837f) (w 0x11dc22a80d90f51 0x90c32c4b8588ba 0x2e2630085ef170f 0x2c9a5c5c3e51601)) (q (w 0x206c30285ef046a 0x2e2c4054b279712 0x2c9c5ae84fb0ad2 0x20241908a250b42) (w 0x2bdc5a44a258076 0x201410b8786964f 0x12e25aec16502c6 0x15e453b8b89885e))) (q (q (w 0x4942604b8b8b42 0x2e3e26c8b3e971b 0x180c2f58b8b0cc9 0x57c56d4b8b944a) (w 0x2e4e3d48b91818a 0x29dc1e0845d091e 0x2e564098329102a 0x1cac2e5873d1489)) (q (w 0x111456d87190772 0x123c3d480c502be 0x34c12f471988ba 0x200c11d8801148b) (w 0x1d5436782210c6a 0x152413b852f0e76 0x2e5438c86270c56 0x2034407880b0652)))) (q (q (q (w 0x13e427984fb1036 0x146c5c58663171e 0xec30185eb0bde 0x15a238cca251026) (w 0x24444864b8b8b42 0x2ec077491191a6 0x1c5c30f844504ee 0x5443bf87550ece)) (q (w 0xeac57e87050e12 0x20542d085690772 0x20344fe83291222 0xdb41bb880b1692) (w 0x206401d88090972 0x10c42fa88130e32 0x3be51284350872 0x186a21cc809164d))) (q (q (w 0x152c23680c5133a 0x202c40a87a90652 0x19942d585a11662 0x3bc4078439101a) (w 0x204c38c8819063e 0x289421a84310bea 0x10e62c68b3681df 0x17ac382c5790971)) (q (w 0x3bc5128665085e 0x27f41e085008e13 0x12e426184d1101e 0x14bc39b877f0e42) (w 0x2054406854b0652 0x16842bc880b1692 0x289440988090b56 0x17ac28d87191032))))) (q (q (q (q (w 0x195a077c70901de 0x3bc332470989b2 0x244659d850281df 0x26764098a4d1029) (w 0x152c5aa83c10871 0x28441438b0a8873 0x23d41744b0b900a 0x192448b4b278c42)) (q (w 0x10e61948439129a 0x267446989d70e71 0x138c32b4739902a 0xfb458044e38c0e) (w 0x10e45bb881a929b 0x20443f38807102a 0x204c19485eb0a36 0x8c406988008873))) (q (q (w 0xee44f88b5d15b6 0x203c4fe84390ad2 0x204c405832909e6 0x17bc40686631032) (w 0xec38c80ef09f6 0x3bc27c8a250c16 0x1454217851681df 0x1c66268891c8873)) (q (w 0x24324ebc2cf056d 0x1ca4395876d0c7a 0x195a31ecb370a02 0xe6425c472989ce) (w 0x2cc619488d2944b 0x292259dc4f30cc9 0xdd41904a4989ee 0x2dde051801096ab)))) (q (q (q (w 0x3ba5c7c33908a1 0x2e5620380ef96a6 0x23625cbc80914ae 0x1ea41dc83e30312) (w 0x117423685110a26 0x1d543a687170882 0x267439b873b0efe 0x2e5c205880d0652)) (q (w 0x204c1fb8b950642 0x146c2d5880b0cc6 0x168440a880901de 0x3140a9814e8e6f) (w 0x18d440181210f92 0x134c25e810b0e77 0x110438a876b0d3a 0x125440687a90652))) (q (q (w 0x29dc5a68b5908ba 0x1ca440d87371032 0xec40485e30af2 0x198c40980ef07ee) (w 0x1cde2d085ab1016 0xaf23aac99b0881 0xa1c4c34b4d8216 0x2e5613d82ec96b3)) (q (w 0xac43948b211005 0x9b2590c8090bce 0x2c025cbc26f004e 0x2e66269851107c6) (w 0x125440d873b0f51 0x1a7448688190c02 0x1c543bf876b0ece 0x2e6422e84410e26))))))) (q (q (q (q (q (q (w 0x42c59085ed0bea 0xdd42698587097a 0x101c40683210652 0xfdc01d88090816) (w 0x202c331881301de 0x1cdc2d088150b56 0x1c5614a862a8e27 0xd22290c30f0a41)) (q (w 0xc241a043498612 0xd0e18483428683 0xd12209c30d0825 0xc2c49343458612) (w 0x1cee27d897c8e6f 0x2a7a3bfc4f914a1 0x13d45a749278612 0x72e0ca81ca92fb))) (q (q (w 0x17fa2acc5250ab1 0xc0419745ff8a52 0xdbe181836e865f 0x156a0cac1950399) (w 0x14a42fe41cd8a4a 0x8ae0cb822a8ab7 0x6a2114c1970451 0x149c2c941a98326)) (q (w 0xffe18283fe8b27 0x14720d5c1930355 0x3644f7451d8332 0x27be27e8a688bfb) (w 0x2c92528c5b311d9 0x13ec48e4a6989ee 0x1b0e0cb86c2923b 0x2972177c2ef11c9)))) (q (q (q (w 0x139456b48e5937e 0x19c6338800294bb 0xa339c6730005 0x19b4001466b8cd6) (w 0xe33780028cdb 0x66a337c6a50335 0x1aa40cd46a58d4e 0x66e355819a8d4f)) (q (w 0xe3a189c6f30625 0x1dd431c438f8e06 0x1aae3bb86388d53 0x1a4a31cc7790c71) (w 0x1df41c746938efa 0x1a1e3b58686871f 0x1a2a344c72b0d11 0x1bb434b468b8dda))) (q (q (w 0x1bb63b8872e8d2f 0x1aba379c7710df1 0x1dc435a46af8ee2 0x19ae3b9866a8d6b) (w 0x1cc2352c7730d49 0x1d9433646f98eca 0x1a9e3b286a68cdb 0xa378c7650de1)) (q (w 0x1d2c18940038e96 0x1bfe38f86fe8627 0x1bd2338c71f0ce1 0x1b7c34046f58e3e) (w 0x1a1636f86848d03 0x1b22348c6df0d21 0x1b7c33946c98dbe 0x148c183851c8ce7))))) (q (q (q (q (w 0x148e18780108a3b 0x4236fc7ef0021 0x21c4008470385fe 0x1cae2d68a788e3f) (w 0x42397c5a514d1 0x21f4008473190ea 0x1d9643c80108e97 0x423b5c7d30021)) (q (w 0x1e4400847719102 0x1dd64ea852e8ee7 0x171e07788090b8d 0x118623584610de9) (w 0x2cea235c7551219 0xdd42c047138e26 0x13cc5ad87128eab 0x1dde171861c8e27))) (q (q (w 0xbb23bcc2c305d1 0x29453f477d850e 0x1bac17547ef800e 0xbac33c85c290e3) (w 0x29e60c58b0094d3 0x110a54fc6710d8d 0x97a56bc61f1336 0x16742b44b218da6)) (q (w 0x2aa62158aa8964b 0x19925a7c5af0cc9 0x23442e14b998b46 0x19d25cdc3b907ba) (w 0x278417542c98592 0x6cc1394b9d91a2 0x2e863398734973f 0xf8c5d1c1810a29)))) (q (q (q (w 0x23d43104ba589d2 0x15245d4c2ed174f 0x2eae2e785cb03f6 0x15125d6c6730e21) (w 0x6cc4f34baf833a 0x2ece168865c9763 0x110c08583f70975 0x2af25dbcac7176b)) (q (w 0xcfc22d4bb9818a 0x2ef619183aa9777 0x2b5a03cc6eb00f1 0x13441904ad7818e) (w 0x23841744bbf9012 0x16f449583aa91c3 0x51c03f82fa9257 0x162c2c04147859e))) (q (q (w 0x2f0e216865a9783 0x16025decbbd08a1 0x31c2214bc58b3e 0x2f262c585bc978f) (w 0x187a56bc28115ad 0x1d9c5e5c2e90ea6 0x2f3638d89990dd6 0x164e2c986f50e8d)) (q (w 0x2e6a3a3c3770979 0x162c17586e713f6 0x206c5588657057e 0xfcc48e842d0c66) (w 0x6240c3880511a2 0x2024190846d0f52 0x20543898817177e 0x2844f34b9b82a2)))))) (q (q (q (q (q (w 0x13c5e7c455167a 0x10045e8c4b90976 0x2efc27988090642 0x1a742eb876897a7) (w 0x1e23b4cac71772 0xfdc221871b179a 0xa1c3b4810b0976 0x61c40287a9018a)) (q (w 0xc841f98a5d0316 0x54438988171012 0x14445e9880d1736 0x1e65df84f30a26) (w 0x16ac4cc89210881 0xafc17586e106ee 0x2344319881b1562 0x5442798189100a))) (q (q (w 0x205448e83f707ba 0x2b1c08587469243 0x314221871b1266 0x2ee62d583b68e8f) (w 0x10b449087470f51 0x2e6c03c891d07ee 0x14440a88bd3101a 0x2efc40483210a26)) (q (w 0x20642798713102e 0x29244a6880a80f3 0x18dc40147478a22 0x2efc3a380789243) (w 0xb44490407989e6 0x2486319881b1562 0x42c143815d0ed1 0x25344908804929b)))) (q (q (q (w 0x248622e84f30976 0x1ea24a6c6331035 0x1234218880d1242 0xc8403c84790852) (w 0x205c40c8bbf1012 0x3744f340798e26 0x163448c49219466 0x7ec2e24a338b1e)) (q (w 0x188413b861705fa 0x1d9c30d874d0ece 0x2e6e15f82f89493 0x196a5e9c4f30a25) (w 0x18345694bd58492 0x2f66085814e97af 0x1e42458bd71299 0x205c4048321177e))) (q (q (w 0x183432b40798e26 0x25361bb8bc48917 0x1fba5dfc10b16c1 0x1df43d447ef8156) (w 0x60c0be880511a2 0x172a3bec18102a2 0xa4c17c48d18a92 0x57c40287a905ba)) (q (w 0x5c44dd4bc582ca 0x7e00f832e97af 0xc820e2c1c50ab1 0xbea2acc4ed09de) (w 0x5940fd880505b6 0xf042a585050b8a 0x2f7604d867297b7 0x187254ec42f1539))))) (q (q (q (q (w 0x155e2ab85c50382 0x14fa5efc2dd05f5 0x91c15b4be18abe 0x2f9610b82fa97c7) (w 0x5440ac8bc50f91 0xd6c1ab85ca978b 0x173c1b085cc97cf 0x7e00f83aa97d3)) (q (w 0x174247ec5a911f9 0x147c2c04beb842e 0x186a5f7c5a917db 0x18242f64bf18bfe) (w 0x1bdc035867297e7 0xe141c083aa97eb 0x2fe60d4853497ef 0xeac022801b0ce5))) (q (q (w 0x111404b83fe97f7 0x2fec3884bfd8882 0x1104222809707fe 0xec2af88fc812f) (w 0x30062cb8a3c97ff 0x1c3c077834b0625 0x20442208bfd07ee 0x279a387c817100e)) (q (w 0x23f42088c03866e 0x130c600881a980b 0x186c0e2861e980f 0x30260bf82fa838b) (w 0x19262de86490c35 0x2014605c2db05f1 0x133a606c15102e2 0x2f3a267c6f10e3a)))) (q (q (q (w 0x12ec1be837511fe 0x1bc627c88090972 0x199238ec5990ea9 0x85c17e475589f2) (w 0xeac022836e981f 0x304e1cb80869823 0x303440282990f51 0x2542606c17102d6)) (q (w 0x37448149518b42 0x38c5dd4b439686 0x17141c58b7c9777 0x20525bec54b0b7a) (w 0x201c4088b7d1802 0x305640d84c31032 0x2f4627c840b17a1 0xafc4dd82db1009))) (q (q (w 0xdd42e34c1783f6 0x2ffc2af8bed1833 0x21c3c34c1b91fa 0x279c1e181510092) (w 0xd5c19b85010a06 0x264c01d872506ba 0x12ac2208bed0b12 0xc8c28f83f70822)) (q (w 0x307e1d08086983b 0x30863bf811f09e1 0x308e17489630a05 0xccc47e836508a1) (w 0xc746104c2581de 0x102c077837d0636 0x248649084529843 0x114437883331351))))))))) (q (q (q (q (q (q (q (q (w 0x1f22378c4f91012 0x47c3bf4c0d981a 0x30a606f8aa4984f 0x2bf4065832517e9) (w 0x132c0ac801315ca 0x48c3e489e7098e 0xdb41be810b0242 0x204426184b90976)) (q (w 0x2ec2615c7e7100e 0x49453d4bb193ee 0x30b631b880314f7 0x9dc2a48bb10a89) (w 0x2522617c61f0c36 0x18842ec8549175e 0x2ebe4008a110c3e 0x494618c37d0979))) (q (q (w 0x20142d48bae9867 0x11042eb890c975f 0x1c84392899911e6 0x175448d899c986b) (w 0xfdc220846b0e2e 0xf0461a85011856 0x204c1948b13102a 0x27f4406881916b6)) (q (w 0x11ae40b86371006 0x301e40b8633180d 0x305c615cbe30cb1 0x26a42548be916ba) (w 0x20242cb8c07147a 0x200c319881b13fa 0x11ac33188170c6e 0xb4414c8adc980f)))) (q (q (q (w 0x242c0ac88050f92 0xb5432d4add8a0e 0x18cc40d85f5182f 0x12fa61bc6371006) (w 0x30ba61cc12506fa 0x30ee31b8803186e 0x197425f85770571 0x2ebc06982d11646)) (q (w 0x18cc40d8c3b1002 0x30ee31b88031872 0x304461ecbfb0e01 0x11145fb83fd187f) (w 0x23cc61d83230882 0x24cc36989cb1332 0x2b7439687210e4a 0x206c3f388070986))) (q (q (w 0xf0431b88030c66 0x9dc5d882729883 0x34c2eb88010c3e 0xc8c5ba84410176) (w 0x18dc4018c391876 0x266439686d31266 0x140439288f30e42 0x15242ba853e9763)) (q (w 0x162c32a85bd0572 0x310e16a86589877 0x18cc40d8c2f0bea 0x311631b880303aa) (w 0x31145d782d11855 0x206c40c8c3b0b0a 0x205c31b88030c66 0x9bc1228104975f))))) (q (q (q (q (w 0x175c400861f04ee 0x2dd422080bb01a6 0x2ebc191835906ba 0x2ec44d484a70952) (w 0x1b4c4cc89fb11e6 0x1cb439087270e4a 0x20644048c410a02 0x18cc40d89fd101a)) (q (w 0xf042358663102e 0xe3a1aecc07102a 0x19bc26580550b22 0x155c4d7868f022e) (w 0xff41fc86670006 0x110c1d480410bae 0x1c944cc89fb11e6 0xcac39087270e46))) (q (q (w 0x2b6c5728507064a 0xf0431b80c502be 0x146c11085e080ab 0x30bc0ea8589057a) (w 0x34c1918801186e 0x1d6c47984430882 0x2b7439087251332 0xfdc25284b10966)) (q (w 0xf0402a87a906ba 0x201c4088c07102a 0x27f440688190fce 0x18dc40186331036) (w 0xd762358663102e 0x165c2c084a71479 0x148433183c1102a 0x16041b68afc871f)))) (q (q (q (w 0x1ea21d4c5970d46 0x205402a8c3515ba 0x1484194838f0752 0x11ac331835d1026) (w 0x20643f388071022 0x18cc40d89fd101a 0x15640b86371006 0x110c1fb8b230975)) (q (w 0x1c84499899901a6 0x1acc0d5435d8e5a 0xea62eb8442871f 0x162401d81d51805) (w 0x11ae2d4851f17da 0xdd41be8c030b8d 0x18d4208880308d6 0x306c600881b16a6))) (q (q (w 0xc6c2cf446b8b52 0x155e2d48bed0076 0x18fc221899b0c35 0x20041ae850101a6) (w 0x23f42a385490366 0xdf42e389e7066e 0x200c2ab84b106ea 0x2d4c31a83f70822)) (q (w 0x27f440688191036 0x20541e085a90a3e 0x23f21aec05508d6 0x11042de83230a92) (w 0x1c84393899913f6 0x20144aa87c88b23 0x141c485815102b2 0x162c0eb80490b22)))))) (q (q (q (q (q (w 0x12c42598bed0b12 0x147c5ad8b5307ee 0x2d122f0c3c10b52 0x2b642a3876f033a) (w 0x251c400833701a6 0x17cc5648c390442 0x16a428f880901de 0x141c56e8902866f)) (q (w 0x12c45f6858b0b22 0x17845ad833707ee 0x20541ae83c10b52 0x27f4406881908d6) (w 0x2ffc2ab433780aa 0x2d4c2558c1d17da 0x130c2d489fd101a 0x151c1ad854086bb))) (q (q (w 0x2fb4253866488d7 0x147c2d485eb0c9e 0x20541e08b368b23 0x23f460d858b0a92) (w 0x16442558c1d17da 0x16a419b84c306ba 0xcde02a89fd101a 0x14021aec2d10571)) (q (w 0x9b41e082771262 0x17bc29d88150bea 0x199411d8ac91732 0x17bc32982b68bc3) (w 0x1a3e56f85028ca7 0xf0440a86091451 0x1ac188836e8e47 0x26645fd80970e02)))) (q (q (q (w 0x2b6c39080cb1396 0x29223adcafd0a0e 0x1a8c4cc88150a96 0x200440280d3088a) (w 0x1d6c0a88bc502ca 0x200c31a881b0e46 0xca42e987e7100e 0x15fc548475b9026)) (q (w 0x240e11d8ac90bde 0x5644818b191001 0x12e408581210f92 0x1d6c40983290976) (w 0x20344fe8055066e 0x9345a849039032 0x1d6c11d85ef1263 0x20344fe8055066e))) (q (q (w 0x234429749559032 0x23462f2851b0ae6 0x23424cdc5970cb9 0x2cc41d588150772) (w 0x246c59184bf06da 0x1c6c38b893312ce 0x255440080d3088a 0x20643ad89030cc6)) (q (w 0x204c194805513fa 0x24323adc80d066e 0x23cc04b84410836 0x1c8439289cb1332) (w 0x240e19483c10a02 0x13c41288121056d 0x8ec18d831d0bde 0x206c31a880301de))))) (q (q (q (q (w 0x240c589881492ab 0xcdc40984c31493 0x206440689fd0ba6 0x1d6c02a88070fce) (w 0x2b761618bd695b3 0x182456fc2db0cb1 0x2fa40fd8add100a 0x1742591c5a10b2e)) (q (w 0x14bc281854916ba 0x179448d87250a36 0x2dd438b89930772 0x255440080d3088a) (w 0x130c4fe880d09fe 0x2004069844496bb 0x194c390823b1332 0x2c8c0ac88030a06))) (q (q (w 0x2d744d484e10f92 0x205456c86630952 0x20243ad84c31206 0x27f440c87e7100e) (w 0x204c19480550ba6 0x17b2329c80d066e 0xaf42bf875b84a2 0x2b6611d84bd056e)) (q (w 0x4843e484cd1705 0x5440fd808c96bb 0x187c32082e905ce 0x1c6c37588051422) (w 0x172173c9990ece 0x85c046808902fe 0xf0c3c3803305ce 0xeac2e388150772)))) (q (q (q (w 0x2b641b683751662 0x206461989e7097a 0x1c5c4b380550822 0x206c31a880316ba) (w 0xfdc22089930e4a 0xcdc40983290ca6 0x172a046c9fd101a 0x1a8c2a485070772)) (q (w 0x146c2ba899d0a5e 0x8ec49882bd0bda 0xb9e33188131032 0x1e1c508854917d5) (w 0xee41e1861f0c36 0x1c9428185070c7e 0x1a8c4cc87671326 0x240a498c6631032))) (q (q (w 0x20541e0854b0c92 0x2d7404682e71262 0x201c40d86351006 0x1542e988190fce) (w 0x1c9438b89fb1236 0x11044cc87671326 0xca44fe865307ee 0x23640683371026)) (q (w 0x12f41b687230755 0x24ec51442e78652 0x3042324c5a10b2e 0x14745fb87330dfe) (w 0x20544ce83c11206 0x201c17384b70c92 0x246c4b385d30fce 0xca41fb84410e2e))))))) (q (q (q (q (q (q (w 0x2f042de42e79026 0x26741e0854b0a36 0x12c44098649102a 0x206404682e70cc6) (w 0x1c5c4fd891b00aa 0x27f432983f70882 0x203419b88130652 0x130c2528a48811b)) (q (w 0xcdc4098653011a 0x1f9c40380550ba6 0x1564fe880d1032 0x2b9419180bb08b5) (w 0xdb43e4815915fa 0x12ec25c810b0242 0x3034283408d89f2 0x1d5c32d896105ae))) (q (q (w 0x162c59c85bd0bea 0x204c2a583c1147a 0x30045ad8819102a 0x206c27c86371006) (w 0xb9e02a88170c66 0x1c9c3a68c150a09 0xc8c1d589671396 0x279c0ac80dd08a6)) (q (w 0x48c1b688130f92 0x12ec25c86f10242 0x30cc60088150782 0x116219bc81b09f2) (w 0x90c15c4453867e 0x1162329c2bd0c93 0x20242cd8321066a 0x279c22e86331036)))) (q (q (q (w 0x13e431b88031866 0x279c06e8a3d102e 0x1ea419b840d0802 0x1174239846f08ee) (w 0x206c4018c3305ce 0x206440b86330c6e 0x2b92173c05509f2 0x2ec5a188150782)) (q (w 0xd7c1b2845b12a2 0x18d440d80ef06b2 0x2d7219bc10b08ba 0x53c40d86990e42) (w 0x116c40a80bb12a2 0xd641af83650782 0x2f4422e80ef011a 0x4843e481590216))) (q (q (w 0x200c27c840b0976 0x12ec25c804f066e 0x13e4173840b17a2 0x2f9c228408d80aa) (w 0x2c8c2cb845d05cf 0x205c31a881b0b42 0xc445f843378c6e 0x19d43a48763119e)) (q (w 0x171431081e30382 0x1c9c39289fb11e6 0x1c8e2a58501166e 0x5643a4c96b029d) (w 0x117422a80bb0222 0xcdc40a83c10e46 0x26a427088130f92 0x205c40d840b0b22))))) (q (q (q (q (w 0x204440486370c6a 0xcde26184f90fce 0x16461af836512a1 0x154467c4f91625) (w 0xb4450781a89207 0xcb43378b810d5e 0x14c40f1858b0382 0x17142de8621133a)) (q (w 0x204c486854b0baa 0x206c3f3881116b6 0x23cc40a83c10c66 0x1c9c39288dd13f6) (w 0xf04196c5010e42 0x5445ed4931902a 0x272c393874d0a0a 0x13041b688d312ce))) (q (q (w 0xc8c19a89e70246 0x1ea437888131242 0x30b4498845d08ee 0xf04319881b09f2) (w 0x130c19646f1902a 0xcb640a83c1102e 0x279a490c6d31605 0x162c2c381d51286)) (q (w 0x204c290854b0b7a 0x1c9c4fd880916b6 0x24c626181590a0a 0x7542a58bc90b0d) (w 0xccc4f388130a42 0x1c9c4fd8931066a 0x11dc3d481590a0a 0x1bc420684ab065a)))) (q (q (q (w 0x1f2448188150782 0x206c4d484dd09c2 0x13e440488170c66 0x23419b88030986) (w 0xaf2196c81900aa 0x172a378c335128e 0x1bc4228835f06ca 0x4843bf857f0ae6)) (q (w 0xc6c18e85e509e2 0x202407785a11842 0x1bc620584f909fe 0x16842cb859105cd) (w 0x2004140825e85cf 0x26a2481c2210476 0x13e440486f105ce 0xa0448346f18816))) (q (q (w 0x116c2438b430f52 0xdb439c832308a2 0x13c428d81210efe 0xc6c18e88130bca) (w 0x20040778c251842 0x13e427f881912aa 0x1ce640a83c10816 0x142440985e11001)) (q (w 0x240c2f785f5121a 0x1c940b586d311e6 0x2ec28087a90e5a 0x114422d845d090e) (w 0x1c8a284c3c10986 0x204c1e087e71022 0xdf43bf45e1902a 0x2e144f381250e47)))))) (q (q (q (q (q (w 0x142419a83330bc2 0x18ec4d484e10f92 0x102c37888150e72 0xcdc401832d0ba6) (w 0x202427c808d0986 0x17b202ac0551032 0xae2046c609046a 0x2a4209432d823a)) (q (w 0xdd45b68337897a 0x1426279831f09a6 0x2dba2f0c3e10a29 0x1102378c45d0926) (w 0xfdc22047398652 0x24c65ce88049207 0x24ee3e489e116f1 0x1f24402816d1261))) (q (q (w 0x24ec47c49318f0e 0x204a47cc8051262 0xd5c46c895591fa 0x1c4c1dc83e906c2) (w 0x1df63be88f892d7 0x15440784f31625 0x155c2558b5291f3 0x1dbc375893a941f)) (q (w 0x117424986210f52 0x24c433c88d89277 0x24ea498c3b907d2 0x24c428b849316e6) (w 0x135c50788130a96 0x1c4c27988191536 0x2d4a498c805102a 0x26644814a11980a)))) (q (q (q (w 0x4843b384bb1207 0x1ea4143893b0c42 0x24ee279845d0926 0x146c3b389030bc9) (w 0x204c2a589150c42 0x205a48ac819102a 0x203c40d86331262 0x2c02498c8f900aa)) (q (w 0x13cc28b8a4987d2 0xbe256cc055101e 0x245413b8b01859a 0x204c1948ad908ba) (w 0x20344988a9b141e 0x1c4c27986351006 0x203c40d8633102e 0x144248ac8f900aa))) (q (q (w 0x2064508896b06ca 0x2362498c71309e6 0x24ec28883b907d2 0x24c440983290a96) (w 0x18cc40b8713101a 0x1df437389fb100a 0x206447c8815122a 0x15440784f31866)) (q (w 0x236640d86351006 0x24c61de858d0b79 0x118438785fb1219 0x267428e87331262) (w 0x283c40983290a96 0x237447989fb11b2 0x1b8437286e71332 0x206440388110efa))))) (q (q (q (q (w 0x206c3198817101a 0x23e440a8055101e 0x203c48a8a79122a 0x18cc40b446180aa) (w 0x11fc5e845fb9036 0x203c23085fb0e26 0x2bcc22848d980aa 0x1c4c23f84f506ae)) (q (w 0x11fc27a881b0a2e 0x203c23085fb0e26 0x4945e748f980aa 0x18d43bf8803122b) (w 0x1b842d088dd11a2 0xccc5858ad51026 0x114422a87c90646 0x206c40c840b09ae))) (q (q (w 0x1c4c23f880509ea 0x143c0a884610bf6 0x15440788d911f2 0xc8c199899c8a1f) (w 0x102c2f284510a36 0x1df437088dd1032 0x11fc47c850f102a 0x13d440c85fb0e26)) (q (w 0x118602a880f08c2 0x203c2308a7911f1 0xe6c51e446180aa 0x135454d851500f2) (w 0x143e02a880f08c2 0x11842fdc59b1479 0x1df602a880f00f2 0x203c468ca490a21)))) (q (q (q (w 0x1da246cc77d00aa 0xa1c5e680c5176a 0x1ea42308151100a 0x154407877d0926) (w 0x206428788d908ba 0x1544078a79102e 0x23423b4c80d0a1e 0x203c3be876908fe)) (q (w 0x203c23084d500aa 0x15440784f300aa 0x1df611d826c8ed3 0x143a46cc55f12a1) (w 0x143e02a880f09e6 0xba247cc055163d 0x16443a347538ea6 0x1da4389846111f2))) (q (q (w 0x1c4a3a3c055101e 0x15440787691492 0x15440784f30a22 0x18840c58af891f3) (w 0x266403287670f0e 0x11742a583290de2 0x20642878747102a 0x124c3d4847f101a)) (q (w 0x203c3b4871311f2 0xd641b2895500aa 0x203c3b4871311f2 0x15440784d500aa) (w 0x9dc174405588c2 0x137c26d832088c3 0x16041cf859e8a1f 0x1d1e37d89ae8de3)))))))) (q (q (q (q (q (q (q (w 0xca41c087699822 0x10741e08b3108ca 0x20542b1895091f3 0x173a49dc3b90782) (w 0xac0da496b842e 0x9ca4cec5410a7e 0xae2507c2750482 0x10a439b4a118caa)) (q (w 0xbb413b862895b3 0xff4065844695e7 0x121423d832095f3 0x2c0e02681d688f7) (w 0x117c2804b0b8b12 0xd645af4b1f898a 0x123c1904b238a7e 0xa7c17e4b39892e))) (q (q (w 0x2d76380836e9687 0x2356217839911a9 0x2dbe1b684ab1779 0x2d6a19bc3370971) (w 0x166c1904b7389f2 0xb141744b798cba 0x2e0e08d84ba9703 0x18a25c2c2dd0cb9)) (q (w 0x2bba5cec60f0522 0x183c60b4aef86ea 0x18bc1268626975f 0x2ec65d789a90ac2) (w 0x161a5dac0551012 0x2a9c2cd865d055e 0x2ebc02a4bbd86ea 0x206c31b8803178b)))) (q (q (q (w 0x20525e7c8170c66 0x2f5e2a485630b7a 0x2f5c5edc60f0c4d 0x19cc3808c110706) (w 0xeac57c806b00e2 0x204c3f388070652 0x1c844cc89cb176a 0x564282872713f6)) (q (w 0x26a449d84e10f92 0x2ffe26180551012 0x754032805d15f5 0x162c2e2858703f6) (w 0xda41b08bd7102a 0x2f6c02a85490ac6 0x2ffc40684f916de 0x1c8439389cb13f6))) (q (q (w 0x24ec3e481590a0a 0x130c4d484dd09c2 0x20245da8521179e 0x206c31b8803101e) (w 0x2bee02a88170c66 0x2ed657786631779 0x19945dec5a90a41 0x2e744004bcf976a)) (q (w 0x16a42a2819d04c6 0x110c19485df1026 0x3145c886d31332 0x1ea4406872d0e42) (w 0x125c1b284850a02 0x130c4d4893b06b2 0x200c57d845d178a 0x203c31986371036))))) (q (q (q (q (w 0x2bee40b80551012 0x1c45e2c6730e01 0xca457c8c1100d6 0x2f3c524807895f3) (w 0x206c40184d50a22 0x13cc40b86330c6e 0x1204284407995f6 0x202457d807914d6)) (q (w 0x8e413a407980aa 0x2bee148862a8903 0xb4c5ebc22d056d 0x2ffe1f0895097b7) (w 0x3ba601c151010d 0x16a41ac8b230896 0x301640488fd0a3e 0x3bc603c35b08a1))) (q (q (w 0x2bee3028afa981b 0x303620584f91819 0x155e2b08c190aad 0x2dc260ac4110be5) (w 0x141a60cc8090076 0x2a8c2824c1b92c6 0x3086061814e983b 0x30961cf83950971)) (q (w 0x2e7a615c4dd167d 0x309423d4b9f81b6 0xc82612c40b09f2 0x8ec15b4c2d8732) (w 0x13e460389a8985f 0x20264048bd10816 0x154205848501dd 0xf046084c0780f2)))) (q (q (q (w 0x1ccc2d086ff102a 0x14bc28d851d0b02 0x110438b89671236 0xdd45f788130652) (w 0xec2e383f706fe 0xd9461ac5d301de 0x1e422e880f0a92 0x2e4a61bcc07101a)) (q (w 0x2e4e22e80ef092e 0x190c6088af10e8d 0x2cc42808b1f0702 0x264c4b389fb0e4a) (w 0x2e4c1fb84410e2e 0x203c40388110782 0x3014409832908ba 0xe9403c8055186e))) (q (q (w 0x2daa3a3cc07101a 0x11141fb80ef092e 0x141a578c45d0882 0x8d42f746a38d46) (w 0x11743514b6b8c0a 0x18140ba8af28d47 0x2fac24b88050f52 0x17443c3803b03f6)) (q (w 0x1a8c1dc83c30b96 0x1c6c4c986eb0e4a 0x1d1c40a85a115e2 0xe9460288130652) (w 0x203403c880f00aa 0x25a01dcc37180e 0xec40d46a3963e 0x1542428c188077)))))) (q (q (q (q (q (w 0x30423a3c0790076 0x2fec04b87010622 0x1c8405f89cb1332 0x2f5205fc50116ea) (w 0xca405f8af18986 0x1ea43148c051026 0x306424b83651276 0x1f9c4038747101a)) (q (w 0x117440785d3074a 0x1e401d80550c02 0x11ec6128c2a8077 0xc8c1948954817f) (w 0x11041fd8c3c8e8f 0x272c4cc870f1822 0x2dd459b87210b1a 0xf043f388070a02))) (q (q (w 0x25840b285048e1f 0x20443b489310eae 0x117c23283c1100e 0x147249dc3290e1e) (w 0x1d3429789310dde 0x1bbe38389cb14a6 0x17d40a88b9b0c99 0x25843bd862b0a0a)) (q (w 0x20143ab874f053e 0x1da449d858d1262 0x117c23487a90dde 0x204c194870f08ca) (w 0x20442da83c10aae 0x152440d85d3100e 0x18aa377cc0d101a 0x178c3d4870f853a)))) (q (q (q (w 0x30d4077871d08d2 0x15242b185a10b8e 0x1a8a077cc0d101a 0x272c4cc896111f2) (w 0xca42de874d0eae 0xf0437788130c86 0x203407788150aae 0x201c4088549181a)) (q (w 0x3be40d85d30fce 0xc441fd8bc506dd 0x25c22080450036 0x1c844e5899911a6) (w 0x6e1e0850116ea 0x3bc2abc6050c4d 0x15403c803b101e 0x171e124865881df))) (q (q (w 0x3072351cb370b16 0x162c3e485bd02e2 0x92432d865909c2 0x11a43d4829f100a) (w 0xf04404880d0d46 0x189c2a4862b101e 0x3bc03c803b0c02 0x158c60c46a380aa)) (q (w 0x1e401d86010c4e 0x1a8c40a805501de 0x3bc300862b15e2 0xee02a80790076) (w 0x146c077c2410bd9 0x2b5437088dd0a5e 0x18ac13b8a79100a 0xec03c87130922))))) (q (q (q (q (w 0x2d42351c15100aa 0x181435146ef8476 0xca428b85491036 0x15844098c0d101a) (w 0x13cc28884d70f92 0x1e4389849106c2 0x2812351c03b00aa 0x104086801d08c6)) (q (w 0x237456384450a66 0x118e06286991332 0x272c5b789150efd 0x5444028ad50dc2) (w 0xd5c3e4851714f2 0x102c5e888cd09ae 0x13cc13b87130922 0x14bc2a786a68e9f))) (q (q (w 0x304437e86f90a3a 0x1dec326858d0b1e 0x20144f08ad50dc6 0x54426b87c914f2) (w 0x1f9c40885170a22 0x9dc31385f50ba6 0x23742798b5b1026 0x1d3c40687471396)) (q (w 0x124431786351006 0x206c02a803b0e26 0x1c4c52480790d46 0x2da22a7c0790076) (w 0x54426b87c914f2 0x13cc13b85170a22 0x18bc2a786e11492 0x1e438984910d46)))) (q (q (q (w 0x153e01d881b00aa 0x1474020810d1741 0x14cc297814f003a 0x233422a83230176) (w 0x118a2c6c5d30816 0x16dc2c6880d0e8e 0x1a6446e877b0c9a 0x278456a86e10dc6)) (q (w 0x62c3e487a9100a 0x1e1c0a884d7030e 0xef41e285170a22 0x2d6c409854f0772) (w 0x18bc2fa827709e6 0x201c40886a30c4e 0x1c4c248834b0fce 0x206c02a803b00f2))) (q (q (w 0x153e2b1855688c7 0x1c4c2488463102a 0x118e02a803b00f2 0x118c26184f311a1) (w 0x1e401d87130922 0x1bb4337446380aa 0x1354288458d8a3a 0x180431383610b1f)) (q (w 0x15403c87130922 0xea02ac4630076 0x2d1a01dc05509e6 0xc7c19b405586e6) (w 0x2d1a03cc94d0de2 0x1664190446386ee 0x1a8e214891c8b6f 0xc821b8c371066d))))))) (q (q (q (q (q (w 0x10b448e46a786e6 0x11a45e346fd886a 0xdc618f83708e27 0x1d1e01d8af71015) (w 0x122e4d4848b0641 0x170a03cc37700f1 0x1ea6282874f9546 0x2c723f3c5fb0641)) (q (w 0x2a7424c48038b56 0x1a8a404c5970b22 0x2cc05646a3885e 0x78401e8a06815b) (w 0x204648285028167 0x19d2409c5971429 0xad240ac20b041a 0x176c12f481b85a2))) (q (q (w 0x23460bf82f88bb7 0x23e637a87610ab5 0x296a482c40b0bd5 0x15242a249158726) (w 0x24c614c82f88a8b 0x49454c493b85a2 0x103c070845492ab 0x104409184c093c3)) (q (w 0x23b61b988ec942b 0x2982509c3d11425 0x2a741904a4987ae 0x1262530c5970b22) (w 0xaf224cc31b063e 0xab425d423f847e 0x181c203865b0be2 0x202c27d8746855b)))) (q (q (q (w 0x1bd43b0403b8076 0x29e655185068e8f 0x119c2834af18b7a 0x141c191893c95e7) (w 0x10445c1493d888a 0x11640528b8e963b 0x141a58fc33909fa 0x167451e4b3796fe)) (q (w 0x287627d8a1c96d3 0x19925a7c4fb169d 0x13f43324b6f89f6 0x2e0e55185c496ff) (w 0x261a5c7c3cd1542 0x103c2284b938bee 0xcc42284b9b8662 0x139c3f34ba18816))) (q (q (w 0x2f16307862a8fcf 0x19625e3c6090cb5 0x188c2e54bd18c12 0xbda311c59d0cae) (w 0x1d3c5504c0583f6 0x147c2f6474f879a 0xe5e1cb805a980f 0x425b3c51f16cd)) (q (w 0xae2606c027014a 0x74c2c24c1983aa 0x30960e782b8983b 0x7841c484211231) (w 0x70609a81330382 0x7861bb84110981 0x26ea1c4c4cd1221 0x20ca488c2cb099a))))) (q (q (w 0x74415e4919850e 0x30d628f85889857 0x209261bc6351039 0xa1c6114c3980ea) (w 0x1d44004c3b88ee 0x44c08a8672987b 0x31162bf81f89883 0x311e27484e50641)) (q (w 0x31260fe82010335 0xae2625c0650f11 0x15d40fa4c4d8242 0x10c421485ea989f) (w 0x18a3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(13,18943791092408439989870880025708347426),(15,827042477460455760500823244872),(29,1425454),(42,122059751022797),(60,623994928667427479965841146063),(70,139104530219195),(75,465561775529080436816030842123767861755938),(86,64383048328715367900954771),(89,247607956941060778262744113158),(95,9335174031209475530946),(119,134156727894201),(163,544756790780927658883665838225),(185,8781695141208057766023),(202,1342104577746755594),(205,1819509227992186914),(212,10846928735012546469894),(213,10847144907794660253702),(223,7302553858654636807934968194465862),(224,212523165492200682788326650029407069528578917757329434),(226,931039717331005828323848421448),(229,1342097980676988938),(230,13282196226605859799080),(240,1094496769134510227),(276,1378164161762451474),(277,1378164162030886930),(287,1094477525197996179),(342,76473524226180694484361403),(356,123617277192009961460531234),(371,9335137990867450216649),(375,8523265060698026549423),(393,14794739153262386675778),(406,846779545692643467),(407,12027736550504451858438),(411,8929224051753341321418),(414,8781690634858375987335),(416,1035945575865450695),(417,963883583378350214),(418,1035941177416278150),(419,1035945575462789254),(420,1035945575865442438),(430,1139516821147566234),(439,181424519471114),(440,8929224051753341280461),(452,37782510927659966457446429),(455,14905428604010761609222),(459,111610095050890),(468,12618099930801560543254),(496,1085491219483205826),(511,1522279351851835410),(521,1089988771796639890),(540,1013431976244936864),(553,8523395679932774531207),(560,1441253589946695712),(561,14899871951),(565,1071983720075436198),(573,1121515618656944322),(576,842273746773524627),(581,9335174027360312295618),(588,1117015867454570701),(615,307039356319737415769300418588),(625,1139544312227045589),(627,1139534415615557826),(644,133056008208589),(647,121509458231453),(654,23757471843),(656,16242229475),(657,124804368777350),(674,1071983718196101225),(679,1121529914053034185),(683,136905507012824),(684,1139532215182966941),(685,1675405039932162132),(692,74962293218737005958660296),(710,4206308063197293510690),(711,1139534415682797776),(712,139104395927753),(713,277331515718236839119298248748),(714,307042076661085965716877230124),(731,1085497816552898754),(736,1121530463808970968),(739,139104597409977),(749,93696068076206599713513494),(752,72846082666534654858248352),(754,16309305554),(764,13872496542212319518776),(765,16980345037),(766,999917329071677587),(767,1675407238955417684),(780,1020099166546597742856454406176),(785,626472924403076050965243756749),(796,224308694499386),(798,2535600816101957655824631878844496),(804,102816351076506),(809,12550750362),(819,14351864145614343323654),(820,71939572769261121202372742),(821,14499438098204019736582),(822,14647012050793696149510),(823,1747451633954258978),(824,14942159955973048975366),(825,15089733908562725388294),(826,1842027226129039394),(827,3449143),(828,3023169),(829,3514655),(830,3547451),(832,3350793),(834,3350805),(835,3449113),(836,3514649),(837,3547417),(839,29319845722928921511723030),(840,3350811),(841,3416349),(843,3547421),(844,3383583),(848,9150593972441799458873),(849,14564368591),(850,1769969632091111458),(851,954876934080757954),(852,217711624732730),(853,222109671243834),(854,1004405532986228875),(855,3186983),(858,3186987),(860,2629935),(862,3481903),(864,3547439),(865,34458075451054093767082002),(868,3350835),(869,2892087),(870,2548015),(873,3547447),(876,3383611),(877,3416379),(878,13872496542762075086873),(879,80273610948643),(885,3547457),(886,3187043),(887,8966153550553824026798),(888,9298240007917235052746),(889,3187015),(890,14942313105852063088706),(891,15052993570294320398402),(892,3252579),(893,3187019),(894,16443416783),(895,3318091),(897,80273610948675),(898,1076485120411271378),(900,139104597410005),(901,3514703),(903,136905573990553),(905,12618009843415447429145),(906,1121530462130938039),(908,1013431976244953295),(910,132507124908237),(911,80273610948709),(913,133605092442251),(916,9335151509363584729282),(917,11745411211),(919,132506252337354),(920,1035908187906162790),(923,119311240405195),(924,12618036865563303231567),(925,139102114128026),(930,130854434496678),(931,13761721485134651785282),(932,3579082725447983906838),(933,1089951383434608754),(935,34156139337730741036646417),(937,96723400612527874823880736),(938,1949911),(941,133605830926514),(946,1080944184179867760),(948,6774572421017909044438524787998786),(949,702641815480746012),(952,1116972981198831736),(953,657604719695413264),(954,1544791853705740358),(955,113643491678315715876069425),(956,11806208973589243494429),(957,3416445),(958,1094477526137757862),(959,133605092835482),(980,34156139337732942207516704),(1011,1139534415011578050),(1015,1035943925054292115),(1025,122059751022731),(1028,9335169526510806311126),(1032,1697910392007360544),(1033,1139543212849643727),(1034,15089945614032249954338),(1037,1139516821147631786),(1080,1950094376806252576),(1126,1094496769738989766),(1127,1974487),(1128,869298094524833937),(1129,12322934001327489499206),(1130,121510599205058),(1131,1071978770998051017),(1132,1139543212379734217),(1133,126453501706287),(1134,3383655),(1135,2941249),(1136,1292568831210225696),(1137,176473763954710),(1138,8191349782456284356758),(1139,9150621011627119288416),(1140,36573843362457421347078166),(1141,9150666047626010296409),(1142,1071978770998075537),(1143,1950094376537817120),(1144,102816283074587),(1145,3449209),(1146,3088705),(1147,1445722008624889912),(1148,297140974715023048832254017602),(1149,3088753),(1150,133606233923782),(1151,977399330331181209),(1152,3383599),(1153,1860102650487038022),(1154,134156727894231),(1155,299615645461932312132019552281),(1156,36574286124865180886564896),(1157,1585320401054597185),(1158,13872496542763753201752),(1159,2892063),(1160,37782510927659965920575517),(1161,240188176162094098593387642902),(1162,995414828285231298),(1163,36574286196931022469922886),(1164,9150404751430072582169),(1165,3481959),(1166,14765670607),(1167,15973843139),(1168,1950157048700657686),(1169,100617260548153),(1170,8781650096414415995015),(1171,977398780709625990),(1172,71939277598836844201033922),(1173,34156139369251542462447686),(1174,954878033860771985),(1175,1094475876802936979),(1176,106115489857689),(1177,3547423),(1178,37480722248663320230166562),(1179,11142297321521979711530),(1180,828762948495417479),(1181,1139516821147484313),(1182,58492968987947308999271067447413964822),(1183,11806425149669892284448),(1184,8855139778499468304443),(1185,67103316007406802958491783),(1186,123154966519841),(1187,8965991420966902775942),(1188,11437526296992653131814),(1189,999917328803635350),(1190,9298240007917234938060),(1191,2629947),(1192,139104396050640),(1193,111610899841052),(1194,133603213631627),(1195,1013430875457847450),(1196,1139547611231568050),(1197,1139543212849643722),(1198,1121530463808848073),(1199,963850593868234838),(1200,3514721),(1201,2892097),(1202,29319845686888028388589600),(1203,3481935),(1204,8892344075504450085024),(1205,8892402629995650359441),(1206,106663165255814),(1207,86322065752122),(1208,1134987379708313724),(1209,864771402066083904),(1210,1008886590141939808),(1211,837749804301860922),(1212,1013431426220679362),(1213,9335065925025665384601),(1214,1121520017039089872),(1215,1013426478418354370),(1216,107214867234971),(1217,14899970243),(1218,3383607),(1219,36574286084320138514333728),(1220,2629943),(1221,1445686270402805782),(1222,2810167),(1223,1292563883072208918),(1224,76472860102856146064785568),(1225,3449175),(1226,2810143),(1227,1292581477405999126),(1228,3383639),(1229,139104395952316),(1230,8781695141208057626798),(1231,1292563883072307222),(1232,819735405792378934),(1233,2810191),(1234,9150548936445525671993),(1235,1040432131183337622),(1236,139103053611202),(1237,9150593984536427307062),(1238,2892119),(1239,14315123807345938333762),(1240,1139547611231617208),(1241,15973753047),(1242,136905506881720),(1243,1139516821147631770),(1244,103366643826827),(1245,29319845722916825407553568),(1246,999917878961684627),(1247,122060220686486),(1248,1071986467243778223),(1249,1085473625686343855),(1250,1139547611231699122),(1251,15973753039),(1252,1071983717189550255),(1253,3383631),(1254,2892111),(1255,9298280537558256320614),(1256,1139547611231748312),(1257,9187528005075795230806),(1258,2941271),(1259,869297544366366874),(1260,1044962120432017583),(1261,1071983717189542058),(1262,8486340029205837258813),(1263,8929061886975671803965),(1264,8966117537701804040339),(1265,130857387450534),(1266,13208413754460270542886),(1267,783706608773414958),(1268,8191322725120096682118),(1269,927821796849270862),(1270,1071959527463968907),(1271,968389382498336903),(1272,9150670558927857172656),(1273,1035930179346415643),(1274,106115422937258),(1275,842274297670213779),(1276,1085498366644265136),(1277,3481969),(1278,9150548926544216793134),(1279,6494024117452704669832),(1280,103366643761203),(1281,12550873242),(1282,2028448957264014187361744988487686),(1283,247607956756593337525648572422),(1284,1693481561117065272),(1285,13872496542762679066649),(1286,1116976274834137143),(1287,12282282134),(1288,9335119975917305544858),(1289,1085484072456282306),(1290,1094496768799236243),(1291,13208332681418425950255),(1292,2941239),(1293,130857051578507),(1294,15973605574),(1295,596759038729692485308101558416),(1296,13872496541113814548536),(1297,1139543212849643690),(1298,999914580024598730),(1299,130854434504879),(1300,139104597450972),(1301,9335052415876587913410),(1302,999917328333758611),(1303,1445686270402904086),(1304,19647258430258388293386262),(1305,2535581007852255610590876081127458),(1306,139102986404019),(1307,139102985822317),(1308,139100838338653),(1309,999920077649698963),(1310,16980476124),(1311,139096073543773),(1312,8892402629997193986249),(1313,14899765402),(1314,1396163716999209010),(1315,9298086821201158496334),(1316,72846562281877822192042185),(1317,1139544860908855483),(1318,13208413754460270772294),(1319,9150449786876590481433),(1320,8191286726563405881489),(1321,3449191),(1322,1040453574143369418),(1323,1013431426421948610),(1324,999917328870465671),(1325,995414828352340162),(1326,72543851211628798608523421),(1327,999913480378728623),(1328,1139543211440177346),(1329,1103501219409232066),(1330,1013429227600052418),(1331,113811198918822),(1332,34156139261156903793066016),(1333,1121520016837673154),(1334,123709890822338),(1335,13872496542762007986201),(1336,8855509117656760631440),(1337,8781650092566124912779),(1338,31435871654542306642804758),(1339,9187577558973267247304),(1340,1661881594719895584),(1341,122059885076619),(1342,999912930287337647),(1343,8486326530506415587462),(1344,684627416971264024),(1345,1896046233139953686),(1346,12953452704),(1347,9002956977153652965454),(1348,106115221577888),(1349,12953477280),(1350,16616688732438838669006218255830958086),(1351,68010268680587349425651862),(1352,16443203754),(1353,1094477526070509718),(1354,1013431976446238880),(1355,136905573728361),(1356,1094477526070411403),(1357,1013431976714641568),(1358,139104060383445),(1359,11326598117525976858630),(1360,12987016787981636993041),(1361,3023201),(1362,1094496769738989718),(1363,139103120760986),(1364,133605831188693),(1365,1094498969164882074),(1366,122059751022790),(1367,12986944727638752886809),(1368,139104597319868),(1369,999917328870744214),(1370,100065222246447),(1371,100067236249654),(1372,1080982122229792827),(1373,995408229403074696),(1374,3247018815222586753046),(1375,1292586425544015904),(1376,8892402629995448893585),(1377,122059885224090),(1378,851278746333962378),(1379,1288077324331466777),(1380,1094498968359362743),(1381,101167351906451),(1382,8302034753246612430993),(1383,1071983718934585510),(1384,134156727935186),(1385,1139547611298758872),(1386,11806479192865420607517),(1387,36574286084332234618626073),(1388,119311173296331),(1389,29319698144468883111936022),(1390,29319845722916825340444701),(1391,139104597409985),(1392,1013429226861772953),(1393,62480206769723252257225476491819876377),(1394,3579064711049474424854),(1395,1288061931168702486),(1396,5030592245946530158944270576828599),(1397,702645114417455128),(1398,1040449725517127830),(1399,139104194674893),(1400,34156139369260888915312672),(1401,12987052816778589241376),(1402,130857051701387),(1403,1818831),(1404,56831271429370115310145690368423247906),(1405,136905506881719),(1406,29319698112943136233275424),(1407,1544765462205054998),(1408,106115422945440),(1409,102266259726491),(1410,2066283061724913549334),(1411,136905573990579),(1412,7453250304037310570635),(1413,8781668103664690380955),(1414,1589818499365290009),(1415,13873054991865252077593),(1416,1121530463943065810),(1417,1974494),(1418,13577312604388730871887),(1419,3247018808625516986390),(1420,3247018808627060539418),(1421,12986944725439193096224),(1422,1094496770006950035),(1423,1040450275608486035),(1424,1950089428668399638),(1425,589329584920792354225089265858),(1426,626472622171621152804904214728),(1427,36573843362462369485094944),(1428,436896997308579865),(1429,136905506832567),(1430,1616840650576674838),(1431,3514711),(1432,100949475365906288218857546),(1433,8302034751047790174353),(1434,106114684551321),(1435,36574286156395326617550880),(1436,1121515617918664857),(1437,1949921),(1438,999917878962176135),(1439,1139547611231781084),(1440,1013416031648415897),(1441,1121502421899804825),(1442,1950088878576943126),(1443,122059751022794),(1444,569519521424225367597751271618),(1445,13577312604388260962352),(1446,102816283967515),(1447,1892559),(1448,1035929081647349934),(1449,16309346514),(1450,116561857282242),(1451,122060556353741),(1452,36574286084320138514137113),(1453,1892574),(1454,224305472954378),(1455,589329584920792352575284904130),(1456,1288077325875019802),(1457,136905506963639),(1458,1071978771065200845),(1459,74962367014721599630278854),(1460,139104395952333),(1461,136905506832571),(1462,123709958013133),(1463,1949903),(1464,9335174031210750476482),(1465,1892567),(1466,29319845722928921377816598),(1467,873796744135131270),(1468,9335043409776710533308),(1469,9335052415876789240002),(1470,500916249596007452038377671161135122415682),(1471,15973671119),(1472,11806479192865622130720),(1473,1589832797848731696),(1474,1139540462862344349),(1475,139104597409971),(1476,999918428583772362),(1477,9150670557827942711496),(1478,999914579554689163),(1479,34155991763778151360233489),(1480,3579064714900986707993),(1481,309521584070535900715876286496),(1482,11806208971389683367961),(1483,101167352135815),(1484,16175128798),(1485,73450434868853180309512339),(1486,139104932921527),(1487,1040432681274515591),(1488,8966117537701804237001),(1489,8302034753246813462673),(1490,1013431975707648145),(1491,1445722007819452472),(1492,36573843362462369216593952),(1493,4888650045273050160963861810184224),(1494,12507189738243388162054),(1495,139104932823227),(1496,9335174024612338483387),(1497,1139540462862344379),(1498,1139534965304303803),(1499,6937292253254842474876151749877782),(1500,122059683872966),(1501,8523395679382683443335),(1502,16242303203),(1503,1288114711418036256),(1504,130857051963501),(1505,1139531666299707580),(1506,139104932790456),(1507,139104530170044),(1508,1657454962584387664),(1509,7626978369070845925781767211909152),(1510,849303339624973870246088081440),(1511,9335142494467413090491),(1512,139104530301116),(1513,123709823844512),(1514,139104597278905),(1515,103366643867802),(1516,157240564908054),(1517,102816619405466),(1518,123615727512368337815420934),(1519,1139516820409286813),(1520,8892402627248079315142),(1521,134702792401050),(1522,1085473625686147217),(1523,1085498367919333575),(1524,1085498367919333552),(1525,8892402627796627103889),(1526,1094505567174320330),(1527,133606502359242),(1528,931043344219167655751412547668),(1529,139104530219186),(1530,2028448958170856153064497570004998),(1531,1504253408134668358),(1532,7261830577983853547571568783458310),(1533,8296332496021207130562548075782162),(1534,103375628089503363965288518),(1535,9335137996365679460546),(1536,16980517084),(1537,936828446482432033),(1538,106115490054193),(1539,134156727935154),(1540,869298093987963025),(1541,139101174431904),(1542,950366185211486346),(1543,1085473625417711761),(1544,12323911273100780077126),(1545,7674768884197953249416),(1546,133605830836371),(1547,139104597278907),(1548,103366643630219),(1549,1445708812606111776),(1550,1071986467243679883),(1551,8154397742012795330696),(1552,1288059732145422361),(1553,29319845722916825407619104),(1554,846779546028163211),(1555,1094492920508293259),(1556,8966117537701804040345),(1557,102816284008602),(1558,995412079908815042),(1559,1094478076094898330),(1560,122060555894923),(1561,122060556165259),(1562,1094505566838538410),(1563,102266796220470),(1564,113261911916591),(1565,36573585126059736060657689),(1566,100067235717174),(1567,6774522901905032740218755923238930),(1568,15089733922307694616582),(1569,139104597409979),(1570,1071981519508463782),(1571,1013431425616593053),(1572,14905419607257471377442),(1573,100065222451254),(1574,103366643761309),(1575,1071987018677223599),(1576,133605831155925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577069,get4 s2577069 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577069 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7da629c0651049 0x8540fa4c558a72 0x31660e882b898af 0x196a62dc51f18a1) (w 0x26b44854c5d8486 0x295e2178a5698bf 0x318625e80a90971 0x140a631c21503ed)) (q (w 0x8d415a4c658986 0x127418e84a098cf 0x12863a38bf0893b 0x24c23a3c3dd0a29) (w 0xb6417c4bf185b2 0x81c2a58ba898d3 0x18f62a5863c9753 0x2fb2635c4fb08c5))) (q (q (w 0xd941904bed8b3e 0x16a462d8b2318db 0x18142f64c6f8a3e 0x29c15a4c71846a) (w 0x1c842814c738572 0x28453989a098eb 0x8ac31a85fe98ef 0x16f23b0c6c70ec2)) (q (w 0x1c2c1de83ab0706 0x31e646e874d0e7a 0x18cc420823b1151 0x7ec0f94c7b8c6a) (w 0x26a425d4c7d833a 0x112e225892898ff 0x24a62288c0d08b1 0x151c2a4819d11d1)))) (q (q (q (w 0xe441f84c818a7e 0xc8421784ba9907 0x262e4c582ec990b 0x130425e842b1859) (w 0xed456c8458985b 0x11541ac834495b3 0x321e206834588b6 0x1792644c40b0be5)) (q (w 0x7645034c8b8816 0x32165618c8483b3 0x9ca646c5a703e9 0xadc41f4c8f835e) (w 0x262a648c2bf058a 0x6d42a3498b84f6 0xf4e1e98796836b 0x1f52649c1d70b11))) (q (q (w 0xce42a34c9589c2 0x326627087d6992f 0xedc1d983571859 0x326e1998320985b) (w 0x283a64ec3770b11 0x1ad43374c9f8372 0xfd61cc83f48d6b 0x2bb25cac2071729)) (q (w 0x2b6619c8a5515b2 0x7b2225c4290895 0xd6c22c46b98d72 0x15e45c44aed86ca) (w 0x32862d08c929713 0xdd425e839f0b0d 0x11541998c849947 0x12f2199c9bf08b6))))) (q (q (q (q (w 0x32165c684130856 0x104a652c46d1219 0x68c452442b8856 0xc842038c7e994f) (w 0x13645e18c7e9953 0x25fa655ca43063a 0x16da656c51709ca 0x158c2e545b793f2)) (q (w 0x9046368628995f 0x2e1e2cd8b8698db 0x31b2658c2410c51 0x17b42f58b87061a) (w 0x17b45838c510c02 0xe542c44b878c02 0x1943c54cb38b06 0x1e4a65bc83d196b))) (q (q (w 0xb265cc07500c6 0xf142e24cbb8682 0x2bc61e08af0997b 0x110a653cca71051) (w 0xd942b34cbf81a6 0x215c0b1878c9983 0x17b46608cb09987 0x331603a880c9963)) (q (w 0x75c00289270369 0x1c9c4fd85be836b 0x20f408887d4924f 0x211c08887de998f) (w 0x210408887d89993 0x332e6638cc915e2 0x333642086351159 0x249c667c4cd0a05)))) (q (q (q (w 0x249e57888950faa 0x274c65f899516c1 0x15246658ccd124e 0x20bc5788828924f) (w 0x3fc0a88927104a 0x151c0fd8029004a 0x74c00881b103ee 0x8d41228149036a)) (q (w 0x1524312849b0486 0x2c8c2c583a30636 0x13ec5f78bed0b12 0x12c425984a509e6) (w 0x14ac5ad85a90892 0x2ac1fb830d170e 0x314422e85ed0bd6 0x1c7463641b59962))) (q (q (w 0xc3462881b50b42 0x17b458385ed0bd6 0x18961038852836b 0x14ba493c07510a5) (w 0x266446e84410bba 0x19c435b45dd8652 0x1e7c108885e93a7 0x2c8e0d681f8960f)) (q (w 0x7d2636c24d0bd9 0x204430f4cb18b5a 0x334628f85469023 0x334e42d832910a9) (w 0xad266ac51f0a81 0x23742984cd78492 0x336e01a810099b3 0x223a66bc24119ad)))))) (q (q (q (q (q (w 0x52a66ec3c3079a 0x337e2748515073a 0x141a670c40f0689 0x291c4484ce38786) (w 0x33963008658948f 0x20b2673c3291049 0x6c40fc4ce98652 0x1d162d6874499d7)) (q (w 0x1d12676c1d10b11 0x11a45ba4cef804e 0x33c62f7885e96eb 0x33ce22a8b3d01c9) (w 0xc8267ac1b103ed 0x197267bc3e307d2 0x33043154cf99352 0x12f267dc6291983))) (q (q (w 0xada67ec37d023e 0x91c1288a91009a 0x34061e0850499ff 0x81c681c54b0b7d) (w 0x341e01b81009a0b 0x268e22089a30755 0xbda626c2d71899 0x168c5204d0985a2)) (q (w 0x342e02781269483 0x26a2621c60f1885 0xf842884d0d8ac6 0x34464d4865a9a1f) (w 0x165c32c4d138492 0x345e1f583209a2b 0x12ea477c1fb11dd 0xb7c32d4d198242)))) (q (q (q (w 0xd941ac88fc9a37 0xcce27c83329a3b 0x6d256bc46d15ad 0x2e1a68fc5ed0462) (w 0x130c32e4d218a3e 0x32ce659859e9a47 0xebe1d786630761 0x203a1d8c5a50ba1)) (q (w 0x11b43d6480f93fa 0x11b43d549fd9096 0xd842b54d259066 0x119c23687b89a4f) (w 0x1f0c23488aa9a53 0x11dc3db4d2b9a52 0xc7c1f94d2d912e 0x34b44504d2f863a))) (q (q (w 0x11a44434d319a56 0x27a44af4d338f6a 0x276e2d889da9a6b 0x34de228835b1691) (w 0x34e63e084691151 0xe269dc5ad0cc9 0x74c0fa403986c6 0x34fe1d1805a9a7b)) (q (w 0x5140a5865d008e 0xc6c5708968808f 0xf6c1f68cb892d3 0x18a421885b687b7) (w 0x54c61045b78c5e 0x350611982b69843 0x2a426a1c4c30975 0x18441904d4583a2))))) (q (q (q (q (w 0x351e26b89568c23 0x352628a847912fd 0x4226a5ca650a2d 0x314c3c44d4d816a) (w 0x353e1e0850698a7 0x2596161817112c9 0x353659c829d1a99 0x42252bc47f14ad)) (q (w 0xc346064d5186d2 0x12e0258396981b 0x1c721cbc4f91199 0x16b44e0471d8b42) (w 0x270627e8a54919b 0x2fc24a2c9451985 0x34a46964a5582f6 0x2456185891497e3))) (q (q (w 0x2922384c6070e11 0x17643b04a4989fa 0x330e27d8af68ec3 0x2e8264bc5af192d) (w 0x16b469e4ba189fa 0x250e00489429a53 0x2e4247cc52911f1 0x13f456c4b9188d2)) (q (w 0x112e186844a95b3 0x28ca488c1711221 0x16ac03c4a338a4e 0xab626c82ac80f3) (w 0x3aa616c4fb1859 0x2db2074c0e9000e 0x13ec55640eb89e6 0x29262d28a48955b)))) (q (q (q (w 0x2e6a38cc4f70e31 0x16ac4a64b6d89fa 0x2e6e26e8bb4929b 0x2fb256cc5af15b1) (w 0x11242254bb58b52 0x112e27d8b648893 0x30ea0a3c17f028d 0x16a45b34b6582ea)) (q (w 0x1e627d807896cf 0x3a25e7c4dd179d 0x5643f240e9830a 0x1c0934bed915a) (w 0xfec37a4c3b800a 0x147c0b983429a5b 0xddc616417391fa 0x35564b085029aa7))) (q (q (w 0xbda6abc0210351 0x356e1468d5985b6 0x357644a83c30f45 0x357e3c183c30fa9) (w 0x7da6b0c28d05ed 0x35962998d63833a 0x359e44a8329117d 0x35a62d381af13e1)) (q (w 0x15062a0846b0ad5 0x232a4ecc32313b1 0x75a6b5c8bf0a96 0x160c6b6c58100a2) (w 0x35c612886289adf 0xf163cb83c51111 0x160a6b9c37711ad 0x152c4634cb39966))))))) (q (q (q (q (q (q (w 0xdec3344d759176 0x2840724d77800a 0x35ee05082b69af3 0x14526bec0df04dd) (w 0x7bc17b4d7f89ee 0x18c24fac2cd13ea 0x349441346318a92 0x36062a5861c9a4b)) (q (w 0x32c26c1c5b3138d 0xbc40fa4d8583a2 0x362627d84c09b0f 0x19ca6c5c40b1679) (w 0x19ca6c6c10f021a 0x48425e40c18182 0x36464fd85c49b1f 0x148262bc5a718ad))) (q (q (w 0x8b415e4d9393b6 0xb4c11682b29b2b 0x16145de85868567 0x365e11d82b4977b) (w 0x8ec3be802704dd 0x3666116826e8efb 0x6b40fb4d9b804e 0x26fc1ac8a5a9b3b)) (q (w 0x242252dc45508b6 0x4741594d9f879a 0x36862d685888567 0x9b26d1c5ab1971) (w 0xfdc6a14da5835e 0x369e0c28b009a87 0x23a204bc329012d 0x23a6140846d018e)))) (q (q (q (w 0x97a2d7c5af138d 0xb5415b49c7844a 0x13e427d83429b53 0x134028877e8687) (w 0x36b63318cf49b57 0x20926d7c24904dd 0x18a26d8c88d0346 0x9b26d9c6590b92)) (q (w 0x36cc17b4db5845e 0x18a26d9c2db0c1e 0xf941904db78c02 0x36ee31b89769b73) (w 0x16845114dbd8e96 0x36ce14d8db29b7f 0x21146e0c6371175 0x34c06187b69b87))) (q (q (w 0x29d60d18a749b8b 0x371e3d680c5107d 0x37143d580c5104d 0x56c0af87969b93) (w 0x20cc0d188bc9b97 0xec61ef83b09b9b 0x102c5618a5b0975 0xd941cb4dcf89f2)) (q (w 0xd7c1cb4dd186b6 0xde469b4dd386ae 0x17bc29b80a30022 0x10d45548d8b072e) (w 0x1dfc6e88321122a 0x12ec5618a431b9e 0x98229bc40b09f2 0x10c0ec4aa981a6))))) (q (q (q (q (w 0x44461041d983da 0x18742ea85309bab 0x375e03a88888bab 0xbaa50cca190a61) (w 0x5741744dd9840e 0xe8c2cf4ddb84f6 0x33fc6bd80108747 0x9b4137802704a2)) (q (w 0x22226eec247049a 0x378603a8ddf89f6 0x1d8a6f1c6331151 0x138432d46c98d92) (w 0x379e0ae87bc9bcb 0x17926f4c21105f5 0x2c0a6f5c30f061a 0x16042c38b9b0b5a))) (q (q (w 0x37b611d85ee9737 0x37be13d8a2f1729 0x127a6f8c0a308a9 0x165c4b54df38862) (w 0x18c3ca496b8b42 0x37de1dc8c6a9beb 0x16326fcc1d11899 0x14122c6c6370582)) (q (w 0x11cc37b83c716fa 0x20543b14dfb88de 0x2c6e2398b1a9bfb 0x150219ec1b10679) (w 0x6743a24dff835e 0x380e03a88869c03 0x1d12702c1a30a61 0x31ac4434e07835e)))) (q (q (q (w 0x14c2704c3b90782 0x355e2a58a4d1aae 0x1652705cd630a61 0x37ec283438b8716) (w 0x1cf446e89610e9a 0x205433786af1aae 0x165610682070416 0x17ba357c37718c1)) (q (w 0xddc3974dfb8822 0x38362ae86288e5f 0x30b2707c4950c55 0x1944434e118216) (w 0x16641b985849c27 0x385e0fd81f49c2b 0x38662cc83750b09 0x145c28984e519ed))) (q (q (w 0x386e5d28ae109cb 0x55c44b87950fae 0x21ac0a8816502c2 0x32f270ec15d0f6e) (w 0x6741314e1f841e 0x388e31a883e9c43 0x112a712c5a70cc9 0x29543db444b879e)) (q (w 0x389e0ac815f0fae 0x38a6302829b0c55 0x376a709c4fb1c25 0x1edc6e4827b145e) (w 0xe6c6354a2f904e 0x38b606786669c57 0x30221e7c3cf15c1 0x9044e14c098422)))))) (q (q (q (q (q (w 0xb7c4514e2f8486 0x38ce3048de49c63 0x170c282858b1a45 0x1b9c37489fb12c2) (w 0x38d61cf8b389a47 0x388c4518e311c65 0x28262fa8a089c67 0x226a71bcae10a25)) (q (w 0x38242de854b180e 0x269417486e713f6 0x38da603c8551142 0x2ac271bc59b09e6) (w 0x300271cc1910c12 0x8540c88e3b89aa 0x1174704890a9c7b 0x2b9c05d81051c7f))) (q (q (w 0x1b84374869912c2 0x61c04082eb112e 0x93c71e889d043e 0x1f5c42a82c30492) (w 0x38e271ec1fb107e 0x10845024e39842a 0x324067803d0792 0x2b9c69183c71376)) (q (w 0x1fcc44c8869112e 0x4cc09a86e10d32 0xbac37186930222 0x2f1c26184d50586) (w 0x38f471c8e41913a 0x215471188a3104e 0x7ec41f8e330fae 0x4d403b89649c73)))) (q (q (q (w 0xb0c17586e30d26 0x38f62618c0080ef 0x20fc088889700ee 0x1de10a879503f6) (w 0xf9c2498d510b95 0x1dc600865509ce 0x1de127824910d6 0x2b9c05d8e3f0205)) (q (w 0x25843708699112e 0xf9e16182eb0dd2 0x2b846a8c59b0e51 0x2b9c05d81030926) (w 0xbac370869907ce 0x18242d68077113a 0xb0c4358249049e 0x38cc3eb8e3903f6))) (q (q (w 0x20fc71188a310aa 0x39043048d1480ef 0x228c41381fb00ee 0x38cc3eb88551c46) (w 0x28a44514077907e 0x2fa44d441039c46 0x40c71cc65507cf 0x388c451886b0c12)) (q (w 0x31542b341038b4e 0xa746db862b06ca 0x195c2c58c07138a 0xb0c71188a30b5a) (w 0x227442a883f0fae 0x388c30488a2938b 0x31567048964980f 0x1a5c333803d0269))))) (q (q (q (q (w 0x1d2439680c9019e 0x82c3378e090a0a 0x22644348c55041a 0x209c08882c30fe6) (w 0xf660389c50986 0x20fc42a87d7112e 0x38cc03b8103113a 0x1946c188868207)) (q (w 0x40c4e2c1870f2a 0x266c2cb83e68207 0x17ba4cdc86b0b4e 0x2f1c3328c55894a) (w 0x258470485049c7f 0x18044d282e90dd2 0x2f1c26188971c7e 0x16b442a87d70586))) (q (q (w 0x40c4e2899b113a 0x20fc7198e231146 0xf9c600410380ee 0x228c43585a70b2e) (w 0xf444e43e79c46 0x1f5c42a889707ce 0x21ac71b403d907e 0x135471188a30cae)) (q (w 0xf471188a3180e 0xf608180771c66 0x152c30e8a370b7d 0x1a64154814e80ef) (w 0xba43708a2f0207 0x209c3db827b1b92 0x1a741518a8287cf 0xf9c152899b829e)))) (q (q (q (w 0x1edc6e4882704f6 0xf641f8855007a 0x227a1f3c39b15c1 0x28be41f89c58c6e) (w 0x28ba541cb390c5d 0x38c45e34c07807a 0xb7c5e34e319146 0x38c671889c49c67)) (q (w 0x4d40988425015d 0x1a0c35b81cb03b6 0x33c02186670ce2 0x4441558ae70192) (w 0x1b643498e310fae 0xbac37086e30d32 0x7a441387f310d2 0x8840fd80ed10aa))) (q (q (w 0x25242d68d628087 0x269417486e1130a 0x88442a88271142 0x1a0c3008d1a8d07) (w 0x301c02188a3145e 0x7ca341c83f1c46 0xaac0ce81c70b5a 0x1b844c286d91292)) (q (w 0x209c45089a505d2 0x31720f9c11110aa 0x1f5c4e281f30c02 0x10c11088a30d06) (w 0x10e41f8e23180e 0x301c02182bf1469 0x227a021ce231146 0x20fc1108225007a)))))))) (q (q (q (q (q (q (q (w 0x9ec51841f3904e 0x8963db88271b92 0xafc4518a350079 0x7cc0218855044a) (w 0x13cc25d403d9c46 0x20fc01e89c48087 0x32406789d2807b 0x76c01f8ae70396)) (q (w 0x1b6434982ab026a 0x44437086e30d32 0x33e26e8b38807f 0x271443586010c56) (w 0x21541748277134a 0x21a427087d7007e 0x130c0f488270fe6 0xfc1618c98807f))) (q (q (w 0xb0c518403f90aa 0x372413d84e10fae 0x7cc01e803f0f6e 0x388c4518827107e) (w 0x13cc44b403d90aa 0x215401e81651c3a 0xfe2fa8a28807b 0x144c28a848d19ed)) (q (w 0x76e300865a8397 0xb6c32d86091389 0x235c1fa83b283e7 0xfd614c8b40844b) (w 0x241a341c24d1561 0xee45e446b78782 0x11742fa85110cae 0x24cc6ea8c98920f)))) (q (q (q (w 0x1edc69885030e5a 0x252644b84c3104e 0x6144e9ce130f29 0x2f2616d88a29683) (w 0x388c45181f30079 0x8444e941f3907e 0xb6c5a082fa93a7 0x7cc4e98e271292)) (q (w 0x388c451803d1a76 0x34ec2798897107e 0xf47118bc89293 0x196471a862a93a7) (w 0xa6c17c84e1031a 0x21ac10882db0c1e 0x274c14d82f69683 0x7cc01e89491682))) (q (q (w 0x228c26a8e231146 0x380a01ec1f31c46 0xd3c0e641f39986 0xc820e6c5310a6a) (w 0xd3e2e789f9073e 0x98a1d8c2170761 0x3247164949829a 0x73628e81cc93a7)) (q (w 0x29aa4fcc29b05f1 0x2d0628a851709d2 0x2f2641f86351145 0xf40f9c1f31019) (w 0x168c5678a40807b 0x2b3e3848db89483 0x19c2603c5cf17d2 0x196a64cc06f00d2))))) (q (q (q (q (w 0x16842e74d1b8c0e 0x1e541f68e138b2e 0x7ec1038205113a 0x389e1f68ba29c47) (w 0xd3a3a3c18b0e8d 0xf9c51e434f885e 0xf9e26a85150a26 0x30b62c4804d1859)) (q (w 0x2d4268bc3e51a2d 0x18242e34e2d8462 0x171e12685c69c63 0x182462a4e358b2e) (w 0x30044e28c558462 0x227401e883f1626 0xa4401e4e379792 0x390638e848a9c7f))) (q (q (w 0x257a721c51f1389 0x1ac46ab495f81ae 0xa1416086a50b1a 0x1d6437582ed05d6) (w 0x382430c85c511ba 0x95c41f87f31132 0x1cd22c6c54b007a 0x38242ca851d102a)) (q (w 0x21a444d858d0c6e 0x95c41f87f31132 0x37fa2c6c8a1007a 0x225c41f858d1c86) (w 0x18ec2da803d101a 0x163671b8bc910aa 0x36dc0ed83650ab1 0x183c67d45599362)))) (q (q (q (w 0x34422cace3f0b6a 0x2e7430782430ac2 0x21ac71f85951b4a 0x183c6604595807a) (w 0x16542c646b1973a 0x16365e4880d1c6e 0x165c31b8e31113d 0x34c46324595907e)) (q (w 0x934124828f0cb6 0x227449f86e912c2 0x225c01e82770b2a 0x2266716803c8b2b) (w 0x22642908d6d1445 0x165c42a859503d2 0x2fca2cac58d1792 0x288e28f88998462))) (q (q (w 0x2f2401e883f138a 0x130c32d45958b2a 0x25841758505057e 0x17143ac87570dd6) (w 0x227c10386091c12 0x226c2a5883f0c6e 0x225c5e4889d1142 0x16562ca858d10aa)) (q (w 0xf25f9c19d0a65 0x20fc2ca89c51446 0x107c2ff45959792 0x1742660c61d0c42) (w 0x26c26abc55f07d6 0x130c4dd845d0522 0xf46728b3f057e 0x35b641f89c50b2e)))))) (q (q (q (q (q (w 0x2fa43ca83e50915 0x35b40fd82051c26 0xf9644b886b0b2e 0x16fc261858b167d) (w 0x36dc22e85491376 0x227c1488d6d9362 0x27ec44e803d0c6e 0x20fc15f82eb0dce)) (q (w 0xf9444e8207112e 0x2f242c688550b2a 0x27ec6b6889e9bff 0x382617586e70c6e) (w 0xb0c3eb85591389 0x20fc43582911c12 0x2274103803d112e 0x2f242ca8dff07ca))) (q (q (w 0x225a1f2c58d10aa 0x125c317455982ca 0xf922c6c2970ac2 0x33121f2c8550ab2) (w 0xf942d588870b5a 0x90c124826c87cb 0x2e8e26b8ba28b2b 0x386c2cb859b07e5)) (q (w 0x19744bd85151536 0x1f5c3db84eb02fa 0xbb415f82c3050e 0x3052662c86b05d6) (w 0x388c6624c15847a 0xa4453589b0998b 0x13cc1f24dff8b36 0x1ddc6814e098cca)))) (q (q (q (w 0x29ac28947778a96 0x14540c387b69c47 0x1dc3ca83b9050e 0x23cc4fd8cbd0b8a) (w 0x226c37286e70a96 0x16ac2d48cc5110e 0x16b440688a10cc6 0x382441f85a1113a)) (q (w 0x21545e483e509aa 0x61e0c381ca80ef 0x81c44e85a51c05 0x215403b85ad101a) (w 0x37fc59f40779c12 0x20fc4358637113e 0x2f2403b84d5007a 0x215470e807787ca))) (q (q (w 0x2036319889e8397 0x90c13780f9010d 0x16414780b50296 0xf4435851915c2) (w 0x55c3eb815107ca 0x5743db81610f2a 0x52a44dc85500ee 0xa3c084807d05be)) (q (w 0x21ac2858cf7016e 0x1f5c3ca87b71136 0x72c0ab816102ba 0x5441f28855007a) (w 0x1f5a03ecbc900ee 0x2f2403e84eb02ae 0x1de03b83e510aa 0x1da03ec5b70b99))))) (q (q (q (q (w 0x31a40e5c03d051a 0x72c60543e580ee 0x9f417441cb80ee 0x16de43188350a17) (w 0x8aa2e6c27d0f95 0x194429489b953e 0x32f631f8986953f 0x1d9c174864b0c3d)) (q (w 0x37fe27d8892998b 0x32e269fcd3f0291 0x38c601d8e0989f6 0xafc4384e37944e) (w 0x74428382b90e5a 0x7ec27d88250786 0x32fa438c81f0242 0x17c0308b6117ba))) (q (q (w 0xf2c43287f10dee 0x149421184c90786 0x188430f85030a0e 0x1a644cc88f312c2) (w 0xbb437086e50dd2 0x21c427d8a9f04fa 0x13ec44a405f83f6 0x17c718406180ca)) (q (w 0x1946ff405f80c2 0x18202fc05f00c3 0x54471b805f08ce 0x1944f5405f8322) (w 0x7dc0fa81ad039e 0x27dc27d8cb90076 0xf2e27d8a9e80c3 0xcb2159c1cf0565)))) (q (q (q (w 0x13ec4f5432d839e 0x24e44fb832d00ca 0x186030821905a6 0x17a10cc63310bd) (w 0x140a030c19100c2 0xcb630f82e90c96 0x1a6447986e10e42 0x1d9c196464b8d3a)) (q (w 0x1b444c289610dc2 0x21c66b18aa8865b 0xafc3628b930455 0x88404c82b70006) (w 0x97c0858041003a 0xcb40698b611552 0xa843c4827d0c96 0x1e8c3c2878f02a2))) (q (q (w 0x1dca54fc4670f1a 0x38243c342b38566 0x27dc49c82b28f0f 0x1e8454f81910f0e) (w 0x1a645df406180c2 0x7ec17686e11406 0x2a7c3d042b384ee 0xf0c449405f80be)) (q (w 0x1e1e281850508ce 0x17e030828f00bd 0x2d84281812d05d1 0x261433d89610dc2) (w 0x8d461540618da2 0x34406580b2953f 0x2a7c085814f026a 0x24cc34b86331062))))))) (q (q (q (q (q (q (w 0xb2c48885030e5a 0x1fa441087cb099a 0x119c13e82851056 0x2a7c5c988308167) (w 0x2aa234bc7cb0596 0x119c19686971c02 0x192c1c487cb177e 0x2312059c4670166)) (q (w 0x15242dd81fb0ba2 0x23cc370862105da 0x2b9434e86990772 0xe9c2834697829e) (w 0x1ba44cc8961088a 0x13ec2db88950dc2 0x1a5c08582b7057e 0x34c030825f0442))) (q (q (w 0x2cc41a87e504fa 0x7ec51340b388ce 0x2a7e46589110b6f 0x141431983c711f1) (w 0x28cc3bd89610c9a 0xbac46186e30dd2 0x1ff443f81fb042a 0x13344198279144e)) (q (w 0x117c23288cb0596 0x5e405987e3153e 0x224a47cc15100be 0x85446184fb1a02) (w 0x1ba44c2896110e2 0x133447c8ad50dc2 0x2cc46587e31066 0x23e602f817902a2)))) (q (q (q (w 0x334c3198b5310bd 0x11141fb84fb10a6 0x140c3908999197e 0x207c23384cd01a6) (w 0x10f443188610f9e 0x2a7e27d8c38944f 0x19b6336868d022d 0x684346c0690132)) (q (w 0x97c0a787d10f8e 0x192c19683891552 0x119c54f827d01a6 0x2a7e03a88948343) (w 0xa840d08b9389f6 0x2d840868c98977f 0x140c3968c491266 0x37fa5eec4cd1222))) (q (q (w 0x18cc2ad4dff80ea 0x1bd43b183870c9a 0x7f413c8c490cea 0xec5df8dfe8ab7) (w 0x5e40a88a2711f2 0x49415e467580be 0x38de0e7822d11f3 0x8b46154e3f8ed6)) (q (w 0x9bc15881f49c87 0x390c085814f0176 0x140c0fd872d1266 0x27dc71f84cd1222) (w 0x38dc4b84e3f9272 0x24e44fb84671c7e 0x390e05d8bd89c7f 0x1b8413782bd0d32))))) (q (q (q (q (w 0x7d40fd82eb045a 0x1f8c3b882cb039e 0x27dc49c8e3f1196 0x391603a87d49c7f) (w 0xec03a84fb0fa9 0x22cc5034e479c7e 0xfdc18285ef0ff6 0x110c034806f021a)) (q (w 0xadc05d8251029e 0x3122724c22d04de 0x1fec459887b0ce2 0x2ec065826f0476) (w 0x42c0a7806900de 0x24cc4cc86331c92 0x8040fe872d0e42 0x391c26689110a06))) (q (q (w 0x7f62338e3f0076 0xea624c3f71bd9 0x7f60fe8e3f1726 0x22043be8a990021) (w 0x38fe31988c69727 0x7f446589f71726 0x425c9c15102f2 0x38fc440877d024a)) (q (w 0x5440fe88cb1726 0x33c25c9c9f702f2 0x944221863307ee 0x218c13782b70176) (w 0x391e11d821899e3 0x391c1378e4319e1 0x1c844cc872d1266 0x1f3c26684670a06)))) (q (q (q (w 0x2e4e5c9886110c6 0x17c0bc81510cea 0x1f2415988708ceb 0xcb415081a10f96) (w 0xa3c13b84670712 0x1f241478a268f93 0x1a5c0858a028f93 0x218c233827701a6)) (q (w 0x1a5c14788348d2f 0x21c440746978f92 0x10f44198dff0566 0x2614147886104ee) (w 0x1f8c56a83890dc2 0x9dc34b88611196 0x54402f81790cea 0xace0328dde80bf))) (q (q (w 0x1e5a33ac0651111 0x1a5e02f82b38566 0xc36286330455 0x97c020801d021a) (w 0x1a644c28b611552 0x1a840698ad50dc2 0x21b43fa82a11052 0xe45688570fb2)) (q (w 0x9bc06d81d50021 0x31ec4fb886f057a 0x25d2362c28f115a 0x27dc13780db024a) (w 0x1b1414788ad18f6 0x17c34b81790006 0x1a44388400382a2 0x17e04d83ff022e)))))) (q (q (q (q (q (w 0x45e1808305088d 0xea348c1d10075 0x7ec0ce81eb03ee 0x65c04c889a83d7) (w 0x1a4670486908133 0x78c2dc83870b25 0xaf20f1c64d0a0a 0x104c25f45938d22)) (q (w 0x524315804b091e 0x2d411a82470466 0x1a4415c404b85a6 0x164c21e804a8b73) (w 0x12e090800302f2 0x164e069899f16c1 0x12e001829d0095 0x2f6a34bc0651129))) (q (q (w 0x2bc446046c58242 0x22445de858b0b32 0x2459c47c98c66 0x152431987c90e96) (w 0x1f26315862908ba 0x78a407c2cb0fa9 0xea0f1c64d0a4e 0x21c60e8864d80ea)) (q (w 0x1f2244dc329142d 0x117c2ad47c99522 0x1b845ee8ad505d6 0x1a6401d83bf0ef6) (w 0x2d840e887490d36 0x224426682cb01a6 0x20c443d87fb1166 0x2dac3e486330fc2)))) (q (q (q (w 0x49425a84b30246 0xc30a815109f6 0xea2adc04b0216 0xca44e747c9840e) (w 0x117457284450782 0x2a425edc62b0c52 0x13ec44a8bdb10e2 0x34c5b0869d1326)) (q (w 0xc0a8855b106a 0x156e001829d0216 0x18ac1fb845d0d1d 0x2d125edc60516d6) (w 0x140c4dd872d03d6 0x884123862b08ba 0xafc43882b8968b 0x18ac2fa81e297bb))) (q (q (w 0x140c22e846508be 0x1b84390811705d6 0x1a7434c877b1326 0x34c5ed41e38d36) (w 0x31ee0e886528ef7 0x377e03a8cf18076 0x13ec3bd86331122 0xd04016876a8ef7)) (q (w 0x3dc24b80fd036e 0x18ac28f81d103aa 0x181463882bd1bf6 0x133431987e1046a) (w 0x54421e84fb0ef6 0xd06001804b0ab6 0x179e2f385e90369 0x125c07e81b71975))))) (q (q (q (q (w 0x2ec0e881d50022 0x37ec315830d0a3e 0x2dac6388bdb057a 0x20c427d82350c0a) (w 0xd043e584cd0c66 0x156c0018151087a 0x6de001829d0096 0xaf21a0c0d31689)) (q (w 0x2f741a0877b90e2 0x2b6a1a0c4fb112a 0xc961928465077e 0x12fc18583751671) (w 0x8cc315848f0826 0x22543bd8235048e 0x6dc14e843d09f6 0x18aa0dbc0030ab6))) (q (q (w 0xadc137825101ee 0x1df43b5455b852e 0x13340f14b458fc2 0x8b413780bb029e) (w 0x42c0928b450596 0x18cc14b89f702a2 0x2d16116855a83c7 0x4944b841e383c6)) (q (w 0xa5c4fb826f01b6 0x2e7c2904c7183c6 0x49425a858912e2 0x27dc638823b0562) (w 0x6dc5a281e3052e 0x1e32025c0030096 0xea0dbc1790796 0x12cc5b541e3924e)))) (q (q (q (w 0xf2e14e8bda8563 0x1334069863310be 0x54440f81b70f9e 0x6de02588630006) (w 0x36c3158cff12e5 0xa5c4fb826f01ee 0x6dc43180031c8e 0x74462b404b8096)) (q (w 0x18cc11a88a8836f 0xac415e4b45915a 0x1d401d81d1168a 0x18cc45484fb1112) (w 0xe02588ad0006 0xae2025c0630f39 0x26c22142b19b0e 0x18ac36a845d0cce))) (q (q (w 0x6f400e82470516 0x97c08b80410326 0xb840698b6104c6 0x1e82145c6150442) (w 0x1b563c3850308ce 0x1e1e3f18d5f15e5 0x13344658d5d15e5 0x1f5236ac6d50f0e)) (q (w 0x1e8a3c3c78300ca 0x1e1c26686978d2e 0x1e4c1e0879c8f0f 0x14147178b9f99ba) (w 0x26641458c5297b7 0x1cb439089330da6 0x133411a87e08517 0x382401d828b17b6))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c14f80ed0c66 0xb344e1428b89f6 0x2f6e14f8505173e 0x314c5b086911699) (w 0xec5ed872d1266 0xa2c27d87871c12 0xa2e0c2817b02a2 0xea3c3c467157d)) (q (w 0x32e4348810b0562 0x24cc629815116c2 0x54427d86d50e5a 0xa2e0c2817b0516) (w 0x2244158c0650f3d 0x2d36319874a8d23 0x27d401d4bdb92e2 0x8b427d826d1972))) (q (q (w 0xc1458293030a 0xe00181850566 0x13ec4fac0651121 0x4f409b85b898e3) (w 0x97a2dcc0030322 0x9f448946cb8d96 0x20d446580d308ce 0x744324491390c6)) (q (w 0x32ee03a88908c93 0x13ec324803b046a 0x192600186330952 0xd0643183411069) (w 0x12a426181510c92 0x1d444946498006 0x684059803a99bb 0x231a0d0ca270542)))) (q (q (q (w 0x244c0d08633046a 0x5442dc81790c92 0x16e611080030986 0x4f609e8137056d) (w 0x2aec0fd89bb0431 0x13c41a084c302a2 0x18ac22e842f01fa 0x644261815116d6)) (q (w 0xadc12882bf094a 0xc2dc813d0952 0x6860d08e3e81fb 0x232c0598bbf0075) (w 0x54407e8a270342 0x12a415b82510bde 0xc2dc813d094a 0x3f62548a028167))) (q (q (w 0x8b4059c0030166 0x86671f88ca8343 0x644254855b1725 0x5440d0813d01fa) (w 0xa2a059c0b30006 0xada09ec0b3045a 0x2cc254813d059a 0x4f65a280b38006)) (q (w 0xadc12885ef1bc5 0x22b409e84a50952 0x28c2001c0030166 0x126a059c27b018e) (w 0x18a4217813d86ca 0x1d444741918c56 0x283448c87aa8343 0x283452787ae8517))))) (q (q (q (q (w 0x156e31987c48683 0x32ea2dcc6330f81 0xa0c0cd46498c66 0x244e03a87b48507) (w 0x1a9a387c60f0e1d 0x16fa353c5810616 0x28e428146798cf2 0x1ba447989610c3e)) (q (w 0xb1c0cd49198dca 0x81c49f82eb050a 0x28e62cb88c2944f 0x198c37581eb05d9) (w 0xb546ee8658949f 0x2d16147826e9577 0x2ce45c9c07510cd 0xc01d859b0e1e))) (q (q (w 0x198c0018c430cc6 0x12a415b4bbf89f6 0x33c3874cff8cba 0x9f43c440cf975e) (w 0x2f8c32d4d878f42 0x378e27082d70242 0xfdc2ef85f5150d 0x1c6c3b78cbf0c3e)) (q (w 0x98412f8a4f0442 0x34c13e846700c2 0x18641288930faa 0xec0a88a4f80ea) (w 0x375c01d89271bc6 0x198c00184fb177e 0x165c4474a878076 0x2d2e1038b4a977f)))) (q (q (q (w 0x27aa6fdc37d0b09 0x366406d8dff80ea 0xec5eb89f7024a 0x198c0018bd785aa) (w 0x2a1c1478a8709f6 0x34045518b148007 0x2c561038926950f 0x2e0e1e08b831a01)) (q (w 0x258e6808963127d 0x2f8a704c4f91c05 0x13ec7044be385a6 0xe01d80031c13) (w 0x38be26584c70ded 0x2d1271fc4c30a09 0x15247024e43845a 0x1d441e4e478a36))) (q (q (w 0x392e31a88949c93 0x393e7248e4d80ea 0x9dc3148e471119 0xba43008d21170e) (w 0x18dc52986e11122 0xb0c573869d0d32 0x391e06980750faa 0x5447278e491872)) (q (w 0x13ec71881790076 0x1e2a728c00300ee 0x9f46114e5380c6 0x293c6eb4c2388ce) (w 0x38c40bc84fb00ee 0xc01d81511ca2 0x394627d8926949f 0x394272ac4fb03c5)))))) (q (q (q (q (q (w 0x3922527c03b149e 0x395e001803b09f6 0x2dc2726ce4d0075 0x125c59c888f0b3a) (w 0x18dc44889b11ada 0xb0c17586e713f6 0x1d414b88670faa 0x165c24b8b708b3b)) (q (w 0x223c31b88911362 0x1674103807510ce 0x393471881790b3b 0xa5c01d815109f6) (w 0xea527ce57149e 0x293e5278d6d9bc2 0x2ff26f0ce530075 0x19cc3888e2f069a))) (q (q (w 0x39161618e449c9b 0x131c06586371c99 0x119c56e8ae71216 0x21943f8888b0faa) (w 0x1bc03a80691126 0x1ba434c899912c2 0x391672282eb0dc2 0x22544488597180d)) (q (w 0x219c44786350c6e 0x301e0fd866300ea 0x186a726ce13111d 0x301a292c5290a4a) (w 0x38c40bc8e45040e 0x1dc01d81511c92 0x375c27d8a4f0006 0x2b3a001c03b09f6)))) (q (q (q (w 0x39521f5c59707d6 0x14fa001c4f90006 0x2aa2294c30f0612 0xe8459c49899312) (w 0x2f8c0a281410c56 0xe8605a829d05a6 0xbb2527c059010d 0x32f2567c1651312)) (q (w 0x4841d04be38c8e 0xf2c44843a190ce 0x59444a84cd0c66 0x33c3ea882501a6) (w 0x221c00183a110ce 0x1bc34640cf89f6 0x192c1968b6104be 0x9f40948de3112a))) (q (q (w 0x33c449806108ce 0x21943f8882501a6 0x59401d84fb110e 0x8b45a840618542) (w 0xcb61168da8819f 0x27aa1d0c0db1c85 0x2121e5c1250246 0x383407c821b8436)) (q (w 0x1243158e4316a2 0x219c1168ddd057a 0xe844fb89eb0796 0x13ec0018e3100c2) (w 0x224c5eb81fc81f3 0x221c362866301f2 0xa3c27d816500c2 0x211a030c64d00c2))))) (q (q (q (q (w 0x20f207cc8c50c6a 0x18427d81fd9c96 0xdc308862a8743 0x196a308cd4d1672) (w 0x183c16f861109de 0x18dc44844ef853a 0x219c2778cb88c23 0xec00183a109f6)) (q (w 0x50a001c03b00ea 0x20f20a1c4db016e 0x2d407f43a18c6a 0x340078dbc89b7) (w 0x13ec72744ef8012 0x391c412464b8076 0x13ec03a8165107a 0x18403b803b0c96))) (q (q (w 0x392401d468d8006 0x192c27d859d17af 0xec001868d052e 0xbb2001c06102ca) (w 0x34b464c459d9232 0x2af457283c70792 0x1972325c2a502ca 0x1a3615f82c3192a)) (q (w 0x2efa48cccdd0075 0x219464c80cb0c96 0xa140cd888b0fe2 0xafc160868d0b3a) (w 0x222c3f8846702ca 0x192e47e888c8b3b 0x186c48683230a92 0x133c20c84230882)))) (q (q (q (w 0x222c43284670792 0x3004447461b870a 0x23cc4b0890b0c36 0x1b9437488911332) (w 0xbac4dd86370dc2 0x119c72584e10b3a 0xec72281290c6a 0x167601d807502ca)) (q (w 0x18dc44883eb1c99 0x223c3c98635112a 0x81410381fb10ce 0x392448c859d00ea) (w 0x18403b800309f6 0x25d2001c4f90076 0x35b2030c11d0232 0x15c04340038006))) (q (q (w 0xfae680882e840b 0x2b022cec29d1369 0x25a30dc6630b32 0x188204bc9cb1332) (w 0x14d2346c27d08ce 0x8d415b49198652 0xe260b88388936b 0x1f8a55dc5971575)) (q (w 0x9f444945cd8b9a 0x2dc0844ac1904a 0x2efe0b887d4816f 0x266404b84190881) (w 0x152c00d85c50e9a 0x6e19484670782 0xc3c006830b1941 0x1cd40368672980f))))))) (q (q (q (q (q (q (w 0x166c3534c958a3a 0xc72a46a78642 0x328630286288007 0x1f3a65ec3f91409) (w 0x18dc41b4cdd82b2 0x353631a88369a5b 0x1f326b6c1851971 0x36044254e3182b2)) (q (w 0x1e0a722c845108e 0x1d6a723c15902c6 0x18d4465475b8486 0x24c2729c84b1c9b) (w 0x315432d4e55859a 0x38fc32e4c558c12 0x303e0c28c0e9c7f 0xa72bc0670075))) (q (q (w 0x5645734e599816 0x397632681fc9cb7 0xc01d8d6d1cb2 0x18dc31a88c89adb) (w 0x213431988489cb3 0x1943d14e599cb2 0x32dc31a86969cbf 0xc14c8d6c8d2f)) (q (w 0x39560c28e549adb 0x5ee167817b05f5 0xc01d8e551971 0x5543ec40039ada) (w 0xf2c03a89e69adb 0x39565cb82b71372 0x196a001c4fb0005 0x398e3078e618322)))) (q (q (q (w 0x39963df817510b9 0x399e0b2815f0f5d 0x1e92734c0630f01 0x632735c15f02b2) (w 0x39b617c82f7042e 0x192a632c72118c9 0x131c25085490a96 0x23cc3908891155e)) (q (w 0xf241e386370646 0x2b94594869d0d32 0x1f544498cc71cb6 0x1d441e888b10ca) (w 0x244c325c1a1018a 0x9bc6bd8e549cdf 0x39bc5174e55845a 0xb6c7368c551caa))) (q (q (w 0x18ec0f480031a62 0xca445c4e6d89fe 0x39b416d8e629cdf 0xa3427f81e90006) (w 0x1ed423b88929cc7 0x398a738c0751cdb 0x7a40018e6b09f2 0x11dc4254e6389fe)) (q (w 0x1e8423b87809ce7 0x140c2828e6d0786 0xbe40bf8cb89ceb 0x398c16e8e77851a) (w 0x39e61488bc49cc7 0x398e27d8e63124d 0x232a73dc54b10b5 0x1eb273ec7c508ee))))) (q (q (q (q (w 0x13e44434e739ce6 0x13fc27c8d309cff 0x1ed46638ac69d03 0x24cc03a84fb1d07) (w 0x7a40018e090e5a 0x13343f14e8589fe 0x1f5426688949d0f 0x39da745c0751d13)) (q (w 0x3a2c2814e7789f6 0x3a2c03a8d329d17 0x10f427f81e90006 0x39dc74284fb1c12) (w 0x382614682f902a2 0x382670481e91ca9 0x39563e284691145 0x232a704c4fb1c11))) (q (q (w 0xa347044e779d0e 0xc7c2cf8d6e9c13 0x38342b0844d0936 0x2d4438a86290a72) (w 0x90c128859504de 0x13fc0f480030cc6 0x3a047454e879c12 0x3a1427f81e90006)) (q (w 0x13ec7438e0905b2 0x3a061468e09059a 0xc74082d91cd5 0x382670484ff03d2) (w 0x141473683c111d5 0x1e02740c4ff0a06 0x218a742c16302be 0x38247284e879a9a)))) (q (q (q (w 0x6cc0734e099cc6 0x6ce5a8826d04de 0x330c1d0c0750741 0x24cc0628bb69ca3) (w 0x141c39089990e5a 0x38425dbc15f1bee 0x2b1c708c3770b56 0x130c281872d1266)) (q (w 0x22140af8a9f176e 0x5fc5f24bb79ca2 0x234616e88d09ca3 0x2232731c2db03b5) (w 0x15ec5644e8b80ea 0x1fbc050823f1d1b 0x38245db423f81ce 0x398a3f7c46905c2))) (q (q (w 0x39225dbc6010322 0x2edc65d8e8f8c6e 0x10f407684ff0fde 0x192a5dbccc3052a) (w 0x57c5898cb911a2 0x382431d8bb708d2 0x2d6a325c7ef05c2 0x192a3f7c2e11c12)) (q (w 0xb847048af7051a 0x16842cb8d6e8c97 0x2d6c14686ee976f 0x19263248a9e9977) (w 0x36641668d7b0365 0x3b40f4828d045a 0x2ab20d9c64b087a 0x2d6c716464b8772)))))) (q (q (q (q (q (w 0x116c01583449c5b 0x243c7404e9184e6 0x12e408584c3029e 0x1d46634e818982) (w 0x17ba74ac14f1d27 0x1c146284e97849a 0x30ec19a84a30a1e 0x373c22d8455068a)) (q (w 0x37ac5ad8e9704ca 0x38b2382c40b0cca 0x38b60f482e11c12 0x2f2414a84ff0e09) (w 0x3b41708e091c5a 0x5fc1f247058366 0x382457b870487cb 0x12142b3470585c2))) (q (q (w 0x1c5614a87150c52 0x2f2641d86351109 0x1c12716c93317b1 0xb8470481e91976) (w 0x2d6c58987148e0b 0x39cc31a8e7c8e2b 0x22441e1879e9d2f 0x203640688a29d33)) (q (w 0x3a6e46286331181 0x140c28383c11d11 0x224431988949d3b 0x283c0158c9e9d3f) (w 0x1c163828648993f 0x3a861708e0915ed 0xf0474d47058e0a 0x18cc4514e9f9d3e)))) (q (q (q (w 0x3a9619c84589d47 0x2c4a753c40b1d21 0x2dda754c2e11c12 0x2d4474084bb009e) (w 0x2ec731840b1306 0x1c8428184c301c6 0x32e44688e950d32 0xb8470481e91c06)) (q (w 0xb847048af70176 0x32242bc8e809cc7 0x57c0768e030816 0xa541328af70176) (w 0x6cc0af80ed1cc6 0xb8470486651d52 0x380a132c7ef0e0a 0x380e1708e091d4e))) (q (q (w 0x380a55ccab9108d 0x99613287ef0366 0x115422d83590945 0x382457b82648947) (w 0x39c2132c28d05c2 0x26c47384e03852a 0x382457b8e0308ba 0x1c14076826505c2)) (q (w 0x2d44123871484cb 0x1c561708e0903d2 0x2d4451ac2db1469 0x1a6439085030986) (w 0x2ec65c88d11d2a 0x18dc6ba4e0383d2 0x2ae44fd85bf1c92 0x7ec281858b0e4e))))) (q (q (q (q (w 0xb6c6b084c30cb2 0x9bc7488247146a 0x1c541708e091c06 0x2f1238aca2f051a) (w 0x1c5422e8e71052a 0x1c140d9815f01da 0x6ce3f782651d52 0x6ca132c17f0289)) (q (w 0x7a406741b39d42 0x33e0d987ef051a 0xf0428385dd0e41 0x1eb431a87c48367) (w 0x1e2a382c0cf052b 0x35c56547158c6a 0x382457b8cb8946b 0x6c45f4acb85c2))) (q (q (w 0x220c46288cb112a 0x2d4200dc6350ffe 0x7a438281851512 0xa52382cacb0fde) (w 0x1c1606787050526 0xb847048af71225 0x1943d04a89819e 0x6146054b519126)) (q (w 0x1c1454482931972 0x1c161708e0915ee 0x16e2104c209171d 0x38240f487c51976) (w 0x2a2638280cf05c2 0x10ae619842b14f5 0xa4c3f781e90ddd 0x1922377c7051512)))) (q (q (q (w 0x1bbc1708e0915ee 0x1d466187b48c93 0x33c17c8acb030a 0xa34324870505a2) (w 0x35742668d5e819f 0x1efc234889c8c93 0x1eb4234883e8ddf 0x128c5c48c508e0b)) (q (w 0x362a3f7c40b1b16 0x16a461a4a8989f2 0xf961f280769597 0x1d1a5c4c5a31aad) (w 0x16ac476474789ee 0x30d62d58e1491db 0x5ca628c6631b39 0x28c6bd41738b52))) (q (q (w 0x355e2d58d769977 0x27224b4c31512d1 0x198c0fb49c98b62 0x10ae005842a9ac3) (w 0x386a1c5c5270715 0x65c546452782f2 0x2a3625782b8832f 0x12821f3c4f307cd)) (q (w 0x16ac50e44a18a4a 0x10ae2158e58943b 0x24325cdc59b1735 0x35de447888d148e) (w 0x2e3a6bdc5710cc9 0xa346054d8b8a96 0x102c3f783449b3b 0x380e31b88408fdf)))))))) (q (q (q (q (q (q (q (w 0x1e0270ac3231559 0x398e3d08e1b88da 0x3a4642283291079 0x28722d7c5af1971) (w 0x18dc3c54e958646 0x1eb2754c79f1d43 0x3ab63e08eab8c6e 0x2b9a757c0650f69)) (q (w 0xc342f54eb1818a 0x145c21c849e9d67 0x27f64fe883e8873 0x1f9275ac15b0f05) (w 0x54c3ef4eb782a6 0x3aee57085169d73 0x61c26884d319ee 0x2bac0a98eb489a7))) (q (q (w 0x144c24685e095d7 0x3ad670188a88bc3 0x1ed275ec11710d1 0x223c449888d194a) (w 0x3afe26a8514994b 0x23ee68188fb1219 0x2102760c2390021 0x3962761c83f08ce)) (q (w 0x34ec01d4ec59b0a 0x3b264e4803a9d8f 0x35b67238d6d0f2d 0x160a765c1530fb9) (w 0x84c5424ecd8b5a 0x18d44254ecf8076 0x22fc31a88449da3 0x22b423388a29da7)))) (q (q (q (w 0x20fc6e384429dab 0x3ae675c87be9daf 0x232a76cc6331189 0x62c65c4edb8c66) (w 0x3b760678af71bae 0x2c0276fc1530fb1 0x3b8601d828d1dba 0x2ba6184831915d1)) (q (w 0x3b82771c0650f35 0x29945a44ee19a76 0xea772c40b01d6 0x3b8469d8af70742) (w 0x34ec57b803b153e 0x3b8620584b88743 0x3b9e3e081530fc1 0x26fc67b8a65151d))) (q (q (w 0xa3463443e387c6 0xc2418583b6951f 0x367476e803a9dd3 0x18dc4224edd8742) (w 0x3bb631b88469dd7 0x119c4534eef9182 0x212a778c8c3113a 0x3bd64638ef38c6e)) (q (w 0x3bd423389c51d85 0x19d43cb49c59d6a 0x3bde761884a8ceb 0x3b72250c8f30941) (w 0x58c5504edd9a76 0x9b40f782b49543 0xc541868ae89df3 0x27b64f6801095d3))))) (q (q (q (q (w 0x3a0277cc22d1df1 0x4277dc40b06fa 0x10c42514efd8e56 0x278411e80e10bde) (w 0x3844de440f881e 0x3bfe1438ba8937b 0x1cc44b987651502 0x2a02781c42b1e03)) (q (w 0x2d32782c973050e 0x3c0c01d4b4d8856 0x399c76e84ff1a62 0x1d46bb4f039dba) (w 0x130c281872511e6 0x148403c80a51476 0x2c5658a81ec9477 0x23cc4b08d4f1aed))) (q (q (w 0x67458a86bb0d7e 0xaf40e38a3b04d6 0x3b7474d812300f2 0x3c0c01d82390a42) (w 0x3b7473384ff1a62 0x24fc73d862084d7 0x1cb439286eb11e6 0x3a7c73386bb8a0e)) (q (w 0x9dc01d8e9b00f2 0x34c476e8e5904d6 0x25c203cc52109fe 0x30aa135c42b169a) (w 0x1e413582390246 0x20dc0ba87ac80f3 0x1e603c8e5884d7 0x8fc215c1b91525)))) (q (q (q (w 0x8fe03c86650b5a 0x266457b8e4b1dad 0x130c281872100ea 0xdf426084bd07ee) (w 0x8fc01d84ff1a62 0x3a7458689129477 0x13fc698811f15ee 0x28ec085803b00ee)) (q (w 0x28ee76e823f01f2 0x1c9447980751949 0x130426183770a06 0x10442f785f50976) (w 0x6e41384a93847a 0x2a4c050824d04e3 0x3c0411e84110bde 0x3b7403b803b1476))) (q (q (w 0x13fc6988079047e 0x1e676e8e671a76 0x7545de8ca30b3d 0x8fe290812506fa) (w 0x167e11c80e114fd 0x28ee01d823f1e01 0x28ec23b85b91cf9 0x399c03c8edd0b3e)) (q (w 0x3c0251dcedd1a76 0x25545404a7f92aa 0x103c01d8a7f08ee 0x28ec3328e670b5a) (w 0x28ee03c8edd09fe 0x1fbc1be80bb1d01 0x102c2078af71e02 0x396476e84ff0eaa)))))) (q (q (q (q (q (w 0x399c51d803b00f2 0x28ec74b8d3b1dba 0x12060dc848080f3 0x120211fc23f17b5) (w 0x1e411f848181ae 0x14602883b2847f 0x26ea11fcd3b047d 0x423f7c6410c7e)) (q (w 0x16b424089551bd6 0x8fe03c823f0cca 0x190c4dd44819cb2 0x1fbc42288fb0c8a) (w 0x355c00d47ef8c6a 0x37c06b807712e2 0x1da51dc84d1dba 0x3b74661801b1d4e))) (q (q (w 0x2ea413b8a3b0ba6 0x174c3f788bf109a 0x3b7401d8e87040e 0x59411f80790902) (w 0x34ec76e823f1d0e 0x1da00dc23f01f2 0x6c22e84671852 0x3b7403c823f0902)) (q (w 0x1e60e788f88037 0xeba0e7c37d1909 0x12f422789a907b2 0x25ca11fc3791b12) (w 0x3b7419681250246 0xa1c3c0444f8036 0x236c2a58ba90412 0x8fe006823e8903)))) (q (q (q (w 0x2ea414380750f6a 0x1d411f888c8fdf 0x30ca240c4810fde 0x1fbe10389bb0986) (w 0xec3f782bf1831 0x8e46d447ef889e 0x6c76e87ef1e02 0x48c78048f98076)) (q (w 0xec76e88f9024a 0x28ee23b8e6891f3 0x28ec03a823f1cd9 0x49427f8d311477) (w 0xcc439d832094ff 0x11dc3d984011ce2 0x13fc698845908aa 0x2a0453f812508ba))) (q (q (w 0x23e423b8d310b3e 0x399c01d801b09fe 0x2c0e7473b9dba 0x28dc68241cf9532) (w 0x3b0415b48f9921a 0xf041bb888c946f 0x258425e88f90a0e 0x1ba426188f313f6)) (q (w 0xbac4dd86e50dce 0x1fbc5218a37057e 0xec22782070036 0x1bd247cc1250fdf) (w 0x243451385030846 0xf2447986e10e42 0x2b9434e8699078e 0x16ac3344423829e))))) (q (q (q (q (w 0x6cc4f58a2786ee 0x10ac69a89e90e96 0x1dac2a584230176 0x1cc438f86df0e06) (w 0x42c47c81230242 0x6ce01d844f0fde 0x257a196c32d0035 0x48c69a46df81be)) (q (w 0x119c19681250dbe 0x113c0b2873b0366 0x113e35c82ea8367 0x1ae609281230ec9) (w 0x249a0d9c1b3065a 0x11dc104878d047e 0x8fe42d87af0a96 0x39c11f8a3b0901))) (q (q (w 0x2c01d801b1dba 0xfdc261868e847f 0xdf4196c4c1097a 0x8fc06f807708ce) (w 0x8fe0d98edd0176 0x249a240ca790b89 0x18dc42f8dcf1aae 0x2b743ea468f906e)) (q (w 0xdf425e84c309c2 0xee41e08803107a 0x1c7e2a582070902 0x1162308c6111079) (w 0x119c03b873b993e 0x1c7e01d871f08ba 0x130c27089dd1375 0x12f41bc8e8a8fdf)))) (q (q (q (w 0x37021bcc2070fde 0x119c03b84550816 0x1c7c422837908ba 0x6c76e823f0d1e) (w 0x30c211fc1b30076 0x5940ac87cf09c2 0x8fe00d8edd047e 0x249c31b81e110bd)) (q (w 0x3b744b988370076 0x3fa1bcc23f0366 0x78475640ff82f2 0xcb20f0cf050f6a) (w 0x35c36f89eb06ee 0x16ac649468f8176 0x23e6290871f86ee 0x8f4138492f925e))) (q (q (w 0x24bc41e86371122 0x290c0f0868f0022 0x120413b82870782 0xec2a582071752) (w 0x2ba44de801083c3 0x78422e846700ee 0x1da0f0c4ff1dba 0x1fbc22e846713c2)) (q (w 0x18dc45d84110976 0x3b740f088450e62 0x81c11f81b30036 0xde40b2803b06f2) (w 0xf04401885283c3 0x2f4144423f8772 0x66c3528c990dae 0x1204572820303fe))))))) (q (q (q (q (q (q (w 0x2164427823f0d76 0x8fe42d854b0fda 0x11dc03b8c290f5d 0x217c11f845d08ce) (w 0x42c01d82570c6e 0x115403b423f906e 0x214a138c45d08ce 0xee41e08323155a)) (q (w 0x146c2fa8b37122e 0x18dc42f85f30bde 0x29c05080a904e2 0x152c41b823f12e6) (w 0x47c3e7423f90b6 0x3372144c23f02b2 0x8fc14489730236 0x1ec421187a4847f))) (q (q (w 0x2ea414387bb0f4e 0x1a6463284b88513 0x1dc55e814f07ee 0x3b7405d828901be) (w 0xa240dc82728513 0x13c0858ba904ee 0xec0d9823f023e 0x3a2a0dcc1e11dba)) (q (w 0x12e445d840b1aae 0x6e442287ef0c6e 0x6cc11f804f040e 0x78476e801b0076) (w 0x102c5d08a2a8373 0x2ec06f8ead1df6 0x11dc03b873b001a 0x13c0dc845d08ce)))) (q (q (q (w 0x3b7400d81b303c2 0x17d470a89168373 0x23e42f985ef0a36 0x131c25086e48513) (w 0x18dc1618add05d6 0xa2441e88650faa 0x152c09380a70152 0x13844c180108513)) (q (w 0xf1c1e482890236 0x152c24083b90782 0x3a2a144c2070c76 0x1cc43f780a9123a) (w 0xa2601d82070512 0xde605086df1501 0x9c4054840b1b79 0x119c23b807706f2))) (q (q (w 0x78411f81b90512 0x59476e801b0366 0x6cc76e81e1047e 0x355c194888e8373) (w 0x140c39089990882 0x1dc77883f70986 0xdf43bf84c1097a 0x3b7427f86371182)) (q (w 0x6e445c81b3108e 0x374c55c8a2a83c3 0x23040068c6b1aae 0x13c0d088470c6e) (w 0x6e401d801b03c2 0x15e4332401b8366 0x10442f984c103c3 0x211c31b88c1047a))))) (q (q (q (q (w 0x15cc32e423f8eca 0xb0c49189868513 0x46c2f787df0bea 0x2a413886371182) (w 0x1d9411f80a70142 0x211c76e885d0036 0x21740b281b90366 0x330200dcedd0372)) (q (w 0x74c57a41b39bfa 0x6a11fc5ad0373 0x8e415e401b9a76 0x18dc41e427183a2) (w 0xf1e661834486f3 0x12ea211c16519b9 0x5944b944a189c2 0x1a3e27087e28af3))) (q (q (w 0x7ec1038d291031 0x355c44983c112ca 0x12f426184e10fc6 0x212c31a837d1196) (w 0x2d720e7c861039e 0x3404598867317ee 0x289c449806d0652 0x1b8437489cb12c2)) (q (w 0x81c22782eb034a 0x22f443f87fd1032 0x71c3b8808f1142 0x8e415f8271057a) (w 0x73c3b88881146e 0x6c4618edd10c2 0x34044e68b30834b 0x130c1b683771126)))) (q (q (q (w 0x3bd420884bb0982 0x22840e78771034a 0x3b7400d88bd1186 0x73e69d8818834b) (w 0x1cb437582eb040e 0xafc61984c31a02 0x1a9657b88931832 0x1a9635287231de9)) (q (w 0x3bd22cfc2710b3d 0x1dc4070859f1b9e 0x218446181a50d4a 0x1dc20d2cedd0036) (w 0x69400d8123024a 0x14d446f82ea8b3f 0x7d428d819d03f6 0x20642d68da103f2))) (q (q (w 0x355c449832900ea 0x3bea352c8bd1142 0x296c63580bb01be 0x28ac25c831b1ba6) (w 0x1f8c16186a50816 0x2204027804d023e 0x224a06fcedd10c2 0x73e0e78075144e)) (q (w 0xd1447f84dd1239 0x2a40e789e1081e 0x232c06f87710142 0x167c4258ef50c6a) (w 0x6c44084ff034a 0x3b7400d886102ca 0x162418580108037 0xc8206fc27103a2)))))) (q (q (w 0x315c3cf41a5964a 0x9c66128a36839f 0x214a207c24718b9 0x284c1d6459f99a6) (w 0x359c31a8e90875b 0x29c05485f28d4b 0x1b5e589801a8d77 0x1c8e41b863710bd)) (w 0x50c04580371b71 0x3462b805713fe 0x8b842a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(13,74962256289212361784475745),(15,827042477460455760500823244872),(28,114908629901446),(29,1425454),(30,117660227911766),(31,139104395952245),(33,123709823795354),(35,76472675504782428916056208),(37,131951059927087),(40,8781650092566125043851),(42,122059751022797),(47,34457485285851971472023562),(48,8264983604474263158880),(59,117660630597718),(60,102816284008587),(62,75264524673638461812965552),(69,596739995343826685928989139083),(70,139104530219195),(75,68623707732133345900019043124610875426),(76,34456821090471478885957638),(86,64383048328715367900954771),(89,26296534923593984359268377),(91,65289853400915678606860424),(95,9335174031209475530946),(96,123615100178949695544115210),(103,106115153797167),(111,589327769908555775917138460806),(116,7896075758342134489233),(117,15101214925),(119,134156727894201),(124,138554572750960),(126,122610379088057),(127,55616380669045303128760456),(129,1860019085119848470),(139,188022327369750),(158,8597191663976556691608),(163,66498631687124958158471313),(185,8966162581944348033224),(189,869297544232149145),(195,8302034753245873905809),(200,75264635291046463315312792),(202,1342104577746755594),(203,2028404386284037923462673126735878),(205,1819509227992186914),(208,131955220676655),(210,5132063720829920483779974551634114),(212,10846928735012546469894),(213,10847144907794660253702),(217,511805285337479961771746383863414536937506),(218,1121530463943147702),(219,132503701938321),(220,130857051742347),(223,7302553858654636807934968194465862),(224,212523165492200682788326650029407069528578917757329434),(226,931039717331005828323848421448),(229,1139528365952467030),(230,7302553929377092452842147573727270),(231,8929309595404296142864),(236,411077715929231052346814897223242673700870),(237,1139547611231649980),(240,15235530955),(241,113262583988288),(245,15972311079),(249,14362722390),(254,138552291049550),(258,7674566196924947456136),(260,34155991763778151293124625),(268,138555110080632),(269,72542633510316360774811784),(274,594283158208390868036558078096),(276,1378164161762451474),(277,1378164162030886930),(287,15168037003),(306,66498041368780108440174737),(309,7084387477404552478753),(312,58639839069354977142194310),(321,122105197422657603369189401),(324,1139535515060101308),(325,1116992773347090489),(330,138550948593688),(342,9335147000266197999803),(344,133050571571279),(345,123160268767328),(356,123617277192009961460531234),(371,9335137990867450216649),(375,8523265060698026549423),(393,14794739153262386675778),(402,3579060206902842753046),(406,549706433878633453079281008662),(407,12027736550504451858438),(409,1040449725516693654),(411,8929224051753341321418),(414,8781690634858376061063),(416,1116998270905163831),(417,122608969900166),(418,69521425950599287017750662),(419,1035945575462789254),(420,1035945575865442438),(423,72846562277375322143342768),(430,1139516821147566234),(439,181424519471114),(440,8929224051753341280461),(444,113262180851790),(452,4612122915974116999197),(453,37480722217142522764345388),(455,14905428604010761609222),(459,133605160050886),(464,138553364848823),(465,138554573168781),(468,12618099930801560543254),(470,596759038213129608598327443650),(471,114363102478534),(472,1085495067438227601),(482,8265069165717538734161),(483,8486502191235264069766),(485,927844337978490958),(487,8302012229201295851673),(489,8265082711157211136016),(493,132506252353583),(496,1085491219483205826),(497,68010268676080447706546321),(498,963872585375948886),(499,1139534413803290777),(501,871582329921136333856434470944),(506,123708011675801),(511,1522279351851835410),(519,16980345011),(521,1089988771796639890),(529,105563586043937),(533,73450729886136376067539078),(540,614086269754220192650973413528),(548,1071976022755926223),(549,130856984895693),(551,19647258394225192691089440),(553,8523395679932774531207),(560,1441253589946695712),(561,14899871951),(565,1071983720075436198),(573,1121515618656944322),(576,34155991763778153507848224),(581,9335174027360312295618),(588,1117015867454570701),(590,1117015867454570648),(592,1139532765609566362),(593,614085967522769794793001386134),(615,307039356319737415769300418588),(617,8302034738949941043345),(621,6789122481387425939592),(625,1139544312227045589),(626,68010268680575800996765841),(627,1139534415615557826),(631,16241942714),(644,133056008208589),(645,11806461178467179749408),(647,121509458231453),(654,23757471843),(656,16242229475),(657,124804368777350),(658,206716307021912),(659,8302034738949739716753),(660,130857454854339),(667,133606300901530),(672,9150666055327894225062),(674,1071983718196101225),(679,1121529914053034185),(683,136905507012824),(684,1008923970047057953),(685,138548666589208),(692,74962293218737005958660296),(700,7084207325725359611937),(710,1121523314298642585),(711,1139534415682797776),(712,139104395927753),(713,3209985700644520198170),(714,12685074598),(718,136905506881689),(719,8486466157489234174016),(727,127008693682223),(731,130854434496561),(732,133051108532248),(736,1121530463808970968),(739,16980476089),(742,9150404801458388541468),(746,931039112868091513011654033446),(749,93696068076206599713513494),(750,124825834094778407486939215),(752,72846082666534653650010265),(754,16309305554),(755,1121529912039489715),(764,13872496542212319518776),(765,16980345037),(766,999917329071677587),(767,1675407238955417684),(776,133054732910670),(780,1020099166546597742856454406176),(781,1085490119501545617),(785,626472924403076050965243756749),(786,7600923311624432263215),(792,1121530462130864233),(796,224308694499386),(798,309521583996816496009782427728),(804,76169927396920719559073873),(805,13893156945),(806,1425487),(809,12550750362),(819,14351864145614343323654),(820,71939572769261121202372742),(821,14499438098204019736582),(822,163425615864559321056148537350),(823,1747451633954258978),(824,14942159955973048975366),(825,15089733908562725388294),(826,123159127916640),(827,3449143),(828,1445717610041507888),(829,3514655),(830,3547451),(832,3350793),(833,139103321948345),(834,3350805),(835,3449113),(836,3514649),(837,3547417),(838,113643491624268673533354039),(839,1139547059998621724),(840,133054732566642),(841,3416349),(843,138552291049616),(844,3383583),(848,9150593972441799458873),(849,14564368591),(850,9298194954326089850951),(851,76473339758734458958184642),(852,217711624732730),(853,222109671243834),(854,1004405532986228875),(855,122060556329107),(856,9335174029561080250551),(858,1346631267118284834),(859,299615645461932311582263738393),(860,1080966725309087856),(861,133605830647955),(862,3481903),(864,3547439),(865,34458075451054093767082002),(866,12550856861),(868,3055923),(869,1589801458478759958),(870,2548015),(873,3547447),(874,7140032177226189398194071995605024),(875,9150621010532305518689),(876,3383611),(877,3416379),(878,13872496542762075086873),(879,6752197464743073595478),(885,3547457),(886,3187043),(887,8855401009271242760281),(888,9298240007917235052746),(889,3187015),(890,14942313105852063088706),(891,15052993570294320398402),(892,3252579),(893,3187019),(894,16443416783),(895,3318091),(897,80273610948675),(898,7896044216647773003834),(900,139104530301141),(901,3514703),(903,139104932790425),(905,12618009843415447429145),(906,102264246083600),(908,123709354033359),(910,16175087821),(911,1017927327722881162),(913,133053793386560),(916,9335151509363584729282),(917,11745411211),(919,16175079631),(923,119311240405195),(924,12618036865563303231567),(930,12550791334),(931,1013430876330533009),(932,3579082725447983906838),(933,1089951383434608754),(935,34156139337730741036646417),(937,96723400612527874823880736),(938,1949911),(941,16309305533),(944,1819518576525467666),(946,1080944184179867760),(948,6774572421017909044438524787998786),(949,702641815480746012),(952,1116972981198831736),(953,657604719695413264),(954,1544791853705740358),(955,7627097171416228316220263823319101),(956,11806208973589243494429),(957,102816283836495),(958,1094477526137757831),(959,133605092835482),(963,10588976087196683132960),(980,34156139337732942207516704),(996,95665095450673),(1011,1139534415011578050),(1028,9335169526510806311126),(1030,138554707198038),(1031,7600761188634916823101),(1032,36574286124867380446691360),(1033,1139543212849643727),(1034,15089945614032249954338),(1037,1139516821147631786),(1080,12550758479),(1100,139104530219191),(1101,108202661326189092844003375),(1126,129755929600175),(1127,1974487),(1128,1139516820946133137),(1129,12322934001327489499206),(1130,121510599205058),(1131,1071978770998051017),(1132,1139543212379734217),(1133,126453501706287),(1134,3383655),(1136,1292568831210225696),(1137,176473763954710),(1138,8191349782456284356758),(1139,9150621011627119288416),(1140,4464580488031405129753),(1141,9150666047626010296409),(1142,122059683897489),(1143,1950155949793017888),(1144,102816283074587),(1145,3449209),(1146,3088705),(1147,1445722008624889912),(1149,36574286196933771584536624),(1150,133606233923782),(1151,977399330331181209),(1152,3383599),(1153,1860102650487038022),(1154,134156727894231),(1155,7464553199813961816979552584138841),(1156,36574286124865180886564896),(1157,1585320401054597185),(1158,13872496542763753201752),(1159,2892063),(1160,4612122915974116933661),(1161,113259898593304),(1162,121510599155912),(1164,13208332681419566997542),(1165,3481959),(1166,14765670607),(1167,15973843139),(1168,1950157048700657686),(1170,8781650096414415995015),(1171,113262583087151),(1172,67103352950434546278785162),(1173,34156139369251542462447686),(1174,954878033860771985),(1176,106115489857689),(1177,3547423),(1178,37480722248663320230166562),(1179,11142297321521979711530),(1180,828762948495417479),(1181,1139516821147484313),(1182,58492968987947308999271067447413964822),(1183,11806425149669892284448),(1184,8855139778499468304443),(1185,8191322754810400415879),(1186,123158188392481),(1187,8965991420966902775942),(1188,1396146124410372123),(1189,999917328803635350),(1190,1135039062660997324),(1191,2629947),(1192,139104396050640),(1193,111610899841052),(1194,133603213631627),(1195,1013430875457847450),(1196,1139547611231568050),(1197,1139543212849643722),(1198,1121530463808848073),(1200,3514721),(1201,279803768724178326555694850080),(1202,29319845686888028321480733),(1203,3481935),(1204,8892344075503443116185),(1205,1139543210836107409),(1206,106663165255814),(1207,86322065752122),(1208,1134987379708313724),(1209,864771402066083904),(1210,1008886590141939808),(1211,837749804301860922),(1212,1013431426220679362),(1213,9335065925025665384601),(1214,1121520017039089872),(1215,1013426478418354370),(1216,107214867234971),(1217,14899970243),(1218,3383607),(1220,1445703312900284454),(1221,19647073926779507122053142),(1222,2810167),(1223,1292563883072208918),(1224,76472860102856146064785568),(1225,3449175),(1226,2810143),(1227,1292581477405999126),(1228,3383639),(1229,18438295717155610491568150),(1230,8781695141208057626798),(1231,1292563883072307222),(1232,819735405792378934),(1233,26599578134329822517215302),(1234,9150548936445525671993),(1235,1040432131183337622),(1236,139103053611202),(1237,9150593984536427307062),(1238,2892119),(1239,14315123807345938333762),(1240,1139547611231617208),(1241,15973753047),(1242,133603280773274),(1243,1139516821147631770),(1244,103366643826827),(1245,29319845722916825407553568),(1247,122060220686486),(1248,127008023109834),(1249,1085473625686343855),(1250,9150675054829426393177),(1251,11437499272096421175318),(1252,127005875372207),(1253,3383631),(1255,9298280537558256320614),(1256,1139547611231748312),(1257,14351864157160289263626),(1258,2941271),(1259,869297544366366874),(1260,1044962119425318983),(1261,127005875364010),(1263,8929061886975671803965),(1264,8966117537701804040339),(1265,130857387450534),(1266,13208413754460270542886),(1267,783706608773414958),(1269,927821796849270862),(1270,71938244446040934287818886),(1271,968389382498336903),(1272,9150670558927857172656),(1273,1035930179346415643),(1274,133054732320785),(1275,842274297670213779),(1276,136902151209120),(1277,3481969),(1278,9150548933144977547322),(1280,103366643761203),(1281,12550873242),(1282,2028448957264014187361744988487686),(1283,247607956756593337525648572422),(1284,1693488165703065656),(1285,13872496542762679066649),(1286,1116976274834137143),(1287,12282282134),(1288,9335119975917305544858),(1289,1085484072456282306),(1290,1094496768799236243),(1291,13208332681418425950255),(1292,1400676665629884454),(1293,130857051578507),(1294,1695942),(1295,596759038729692485308101558416),(1296,13872496541113814548536),(1297,139104530260151),(1298,999914580024598730),(1300,139104597450972),(1301,9335052415876587913410),(1302,999917328333758611),(1303,133055269781590),(1304,19647258430258388293386262),(1305,309519165997517732023195992098),(1306,101167351931027),(1308,1139547061072363632),(1310,16980476124),(1311,139096073543773),(1312,1085497268072161446),(1313,14899765402),(1314,1396163716999209010),(1315,9298248997517256466510),(1316,1085485721589465289),(1317,1139544860908855483),(1318,13208413754460270772294),(1319,7674768860558251925640),(1320,8191286726563405881489),(1321,3449191),(1322,12953297049),(1323,1013431426757615810),(1324,999917328870465671),(1325,8191349782456284315798),(1326,72543851211628798608523421),(1327,999913480378728623),(1328,1139543211440177346),(1329,1103501219409232066),(1330,1013429227600052418),(1331,113811198918822),(1332,34156139261156903793066016),(1333,1121520016837673154),(1334,123709890822338),(1335,13872496542762007986201),(1336,8855509117656760631440),(1337,8781650092566124912779),(1338,31435871654542306642878486),(1339,9187577558973267247304),(1341,122059885076619),(1342,999912930287337647),(1344,684627416971264024),(1345,9187523495984113320089),(1346,12953452704),(1347,34156139369260889183739936),(1348,133605160050823),(1349,12953477280),(1350,995407130697097386),(1351,106115154313373),(1352,16443203754),(1354,1013431976446238880),(1355,136905573728361),(1356,1094477526070411403),(1357,1013431976714641568),(1358,139104060383445),(1359,138552290541615),(1360,1585329197751664657),(1361,3023201),(1362,1094496769738989718),(1363,139103120760986),(1364,1396163716999208998),(1365,1094498969164882074),(1366,13960339654),(1367,12986944727638752886809),(1368,139104597319868),(1369,999917328870744214),(1370,100065222246447),(1371,100067236249654),(1373,1139543209896534199),(1374,3247018815222586753046),(1375,1292586425544015904),(1376,9150512902143969075257),(1377,122059885224090),(1378,851278746333962378),(1379,1288077324331466777),(1380,1094498968359362743),(1381,133606166577322),(1382,8302034753246612430993),(1383,29319661151888348744646694),(1384,134156727935186),(1385,1139547611298758872),(1386,11806479192865420607517),(1387,4464634531228745654297),(1388,127008023109782),(1389,29319698144468883111936022),(1390,29319845722916825340444701),(1391,139104597409985),(1392,1013429226861772953),(1393,62480206769723252257225476491819876377),(1394,3579064711049474424854),(1395,1288061931168702486),(1397,85772108693537),(1398,1049460773398061206),(1399,139104194674893),(1400,34156139369260888915304480),(1401,12987052816778589241376),(1404,56831271429370115310145690368423247906),(1405,136905506881719),(1406,29319698112943136233275424),(1407,1544765462205054998),(1408,106115422945440),(1409,102266259726491),(1410,2066283061724913549334),(1411,8929021365024385925136),(1412,7453250304037310570635),(1413,8781668103664690380955),(1415,13873054991865252077593),(1416,1121530463943065810),(1417,1974494),(1418,91281500304216125042147366),(1419,3247018808625516986390),(1420,3247018808627060539418),(1421,12987052816778052313120),(1422,1094496770006950035),(1423,1040450275608486035),(1424,1950089428668399638),(1425,1071957328373563527),(1427,36573843362462369485094944),(1428,436896997308579865),(1429,136905506832567),(1430,1616840650576674838),(1431,3514711),(1432,100949475365906288218857546),(1433,8302034751047790174353),(1434,106114684551321),(1435,36574286156395326617550880),(1436,1121515617918664857),(1437,1949921),(1438,999917878962176135),(1439,1139547611231781084),(1440,75263934305757314929655965),(1441,1121502421899804825),(1442,100617260572822),(1443,122059751022794),(1444,569519521424225367597751271618),(1445,111225344855148633803726895),(1447,1892559),(1448,136353267449976),(1449,16309346514),(1450,116561857282242),(1451,122060556353741),(1452,36574286084320138514137113),(1453,1892574),(1455,589329584920792352575284904130),(1456,1288077325875019802),(1457,136905506963639),(1458,4464548965583463874585),(1459,9150679567226287751366),(1460,139104395952333),(1461,136905506832571),(1462,8966090515553747280019),(1463,1949903),(1464,9335174031210750476482),(1465,1892567),(1466,29319845718421472788291606),(1467,873796744135131270),(1468,9335043409776710533308),(1469,9335052415876789240002),(1470,500916249596007452038377671161135122415682),(1471,15973671119),(1472,11806479192865622130720),(1473,34155991763780352463994912),(1474,1139540462862344349),(1475,139104933011682),(1476,1085494517279621265),(1477,9150670557827942711496),(1478,999914579554689163),(1479,34155991763778151360233489),(1480,436896997980028953),(1481,13826023471),(1482,96718234826095207838384153),(1483,101167352135815),(1484,16175128798),(1485,1139534964297646235),(1486,139104932921527),(1487,1080977169931051089),(1488,1094493471136932041),(1489,1013431975908974737),(1490,1013431975707648145),(1491,1445722007819452472),(1492,299615645461891771489036132384),(1493,4888650045273050160963861810184224),(1494,12507189738243388162054),(1495,139104932823227),(1496,9335174024612338483387),(1497,1139540462862344379),(1498,9298253519815964197066),(1499,1139543212044009646),(1500,122059683872966),(1501,8523395679382683443335),(1502,133056746307754),(1503,7600761173241754034209),(1504,130857051963501),(1505,1139531666299707580),(1506,139104932790456),(1507,139104530170044),(1508,16913031354),(1509,7626978369070845925781767211909152),(1510,849303339624973870246088081440),(1511,1139543761531543739),(1512,139104530301116),(1513,123709823844512),(1514,139104597278905),(1515,113262181335098),(1516,157240564908054),(1518,102814672609341),(1519,1139516820409286813),(1520,8892402627248079315142),(1521,37783396393906147640672288),(1522,1085473625686147217),(1523,1085498367919333575),(1524,1085498367919333552),(1525,8892402627796627103889),(1526,1135030261869674529),(1527,133606502359242),(1528,1008923974476701785),(1529,1612380482799722566),(1530,2028448958170856153064497570004998),(1531,1504253408134668358),(1532,7261830577983853547571568783458310),(1533,8296332496021207130562548075782162),(1534,103375628089503363965288518),(1535,9335137996365679460546),(1536,16980517084),(1537,936828446482432033),(1538,106115490054193),(1539,132504238899374),(1540,869298093920854161),(1541,139101174431904),(1542,116009685147786),(1543,1085473625417654417),(1544,12323911273100780077126),(1545,7674768884197953249416),(1546,133605830877331),(1547,139104597278907),(1549,1445708812606111776),(1550,1071986467243679883),(1551,8154397742012795330696),(1552,1288059731944095769),(1553,299610809352780439751368302624),(1555,1094492920508293259),(1557,102816284008602),(1558,8781668106414543356043),(1559,1094478076094898330),(1561,122060556165259),(1562,132505044361386),(1563,102266796220470),(1564,113261911916591),(1565,102265051635847),(1566,100067235717174),(1567,6774522901905032740218755923238930),(1568,15089733922307694616582),(1569,139104932954299),(1570,1071981519508463782),(1571,1013431425616593053),(1572,1099011912292032595),(1573,100065222451254),(1574,139100771664029),(1575,1071987018677223599),(1576,1004403334030155911),(1577,113261912653878),(1578,1139544311354327223),(1580,103366643802266),(1581,133606166700245),(1583,1544788004408262721),(1584,122060556288147),(1585,1085498363825406097),(1587,133603280773290),(1588,106115221422237),(1589,1704143),(1590,133605830893746),(1591,73450766914749556885913794),(1592,133055873171473),(1593,103366643761299),(1594,1855536378965327904),(1595,4827763193918320661489088323436598),(1596,13245271208861257801798),(1597,12550791322),(1598,1071952929990516775),(1599,9335052415876453646490),(1600,4827785482278861670450123736801302),(1601,8265082710607321956496),(1602,599230082293228958457462407307),(1603,69521425950597084236374150),(1604,133605831139506),(1605,16309305559),(1606,132502963740842),(1607,1040432681274695830),(1608,64684099083895969310842941),(1610,282280252785984991811395010566),(1611,1040455773166624934),(1612,1823994136123162642),(1613,8523364152535621886146),(1614,130857052004522),(1616,136905507012792),(1619,8486511180284925698087),(1620,76473524208156399027896474),(1621,1139532765811146906),(1622,557140121215843507535409840285),(1623,9187564047075276095689),(1624,11812593834),(1625,1135039063466459306),(1626,102264245706810),(1627,113262181089338),(1628,13825605679),(1629,103366643605651),(1630,156546505898354161178027518096747805097990),(1631,1540279456911474743),(1632,113652751979878864227467320),(1633,207),(1634,8357145076113027251948350610014240),(1635,927843788289327131),(1636,1080966175620202523),(1637,39881383643386211153348526445408026651),(1638,138553499009120),(1639,12987070831177165439005),(1640,1094505566838505638),(1642,1094505566905884838),(1643,12550873258),(1644,1860043827621675046),(1645,65289410570967669760229511),(1647,68010268631032906560807060),(1648,601708380518645410685210747014),(1649,12986944725439192760337),(1650,1139547611231781052),(1651,7600878270131204579382),(1652,8486321976872633163830),(1653,1071983716652630151),(1654,1071980969685639343),(1655,102816082485383),(1656,12550619182),(1657,67103352950441142543122578),(1658,1071983716719779975),(1659,1013426478418247825),(1660,1139540461520175292),(1661,1121530463741853880),(1662,122060555919499),(1663,9335115473417257050290),(1664,12987016787981905813536),(1665,13577348635934797389872),(1667,65289410570967669760229521),(1668,1139516821147680944),(1669,914332989407846546),(1670,9335174030111037694146),(1671,72846082666534655126831298),(1672,1139544859566686396),(1673,1139544859566686393),(1674,139104597450940),(1675,1085484072456175761),(1676,999920077649698973),(1677,1139544311153205436),(1678,133606166700233),(1679,136905574211810),(1680,139104933011687),(1681,794833976715789493584905240608),(1682,9150548930945954291766),(1683,136355549880529),(1684,11812593803),(1685,1117015863091470423),(1686,105565599457344),(1687,1080981022584717456),(1688,1117015867252736089),(1689,7896134288640320413774),(1691,576949579732942313738684973250),(1692,8929233021562488823895),(1693,1818799),(1694,130853696299147),(1695,586850076478031976435410927754),(1696,103366643630227),(1697,122056126210131),(1698,16443203759),(1699,1013416579524960410),(1700,557140121178954527386537312416),(1701,68010268676079900903882912),(1702,105565599539264),(1703,12987016787981637378080),(1704,9335151503314928599234),(1705,130855776829594),(1706,1932097572630626336),(1708,139101174431920),(1709,139101174423728),(1710,9298086833846011830353),(1711,7600761199081552486428),(1712,122607359090854),(1713,130853696299047),(1714,108207642298418145547575366),(1715,9298194954321929101383),(1716,74962293209700666021634215),(1717,9298276032309361516649),(1718,123155772473377),(1719,1071986468854382766),(1720,136904768463032),(1721,130856783569097),(1722,9150675058121249792105),(1724,819740354534367366),(1725,15906619563),(1726,968375087236792473),(1727,1013430876397756576),(1728,13872496542763753201720),(1729,15101190319),(1730,12550799535),(1731,9150404794861318774800),(1732,115462614106266),(1733,299615645461932316529529192465),(1734,15089733908563463725062),(1735,999920077112828061),(1736,1914091971019407408),(1737,1089995916675768490),(1738,102816619511962),(1739,1094478076094898346),(1740,102816686727318),(1741,842274297670328455),(1742,139101174423712),(1743,299616552525231908976138125329),(1744,124258371362986),(1745,16040198191),(1746,1040432681274720431),(1747,869297544768987281),(1748,139100771729562),(1749,133605092581515),(1750,1040454121281675399),(1751,103916131205270),(1752,8486430115490425069607),(1753,139104932995265),(1754,101167352037523),(1755,1139547611231748280),(1757,837749804301860979),(1759,139104396001450),(1761,133056343523430),(1762,117657945169943),(1763,963872585039691799),(1764,117659959230487),(1765,123154966257689),(1766,9150620988537844391975),(1767,133605092442262),(1768,133606300901577),(1769,133605092892873),(1770,1288061932712206361),(1771,123159127523375),(1772,11806425149670160719904),(1773,1441187618913443865),(1774,134703195054263),(1775,12550619215),(1776,102266259505210),(1777,16980074653),(1778,139104597016733),(1779,1035911484024561697),(1780,869298093920878737),(1781,1990851),(1782,1099011913835569335),(1783,279794095952431733781381193750),(1784,8191327264458147258515),(1785,9150688561780017922200),(1786,117657408553007),(1787,1695825),(1788,139100771704989),(1789,130857722790027),(1791,927821796849270831),(1792,12550791207),(1793,123157785501792),(1794,13208337187768711438383),(1795,127006143865007),(1796,1004403328727646255),(1797,108207642298418145547575394),(1798,1121530463808970936),(1799,1121530462734844057),(1800,13893124123),(1801,139104395854000),(1803,130853629149233),(1804,132507124736170),(1805,5608458783280471924752),(1806,999916770792316961),(1807,13577312602188029632529),(1808,1396207697397170198),(1809,75263934305763912670789792),(1810,16175055023),(1811,8892344075504718160017),(1812,136905506881729),(1813,15906496717),(1814,238054669549590),(1815,123314123386407213708361757),(1816,837755299107913761),(1817,139104530170013),(1818,16980517049),(1819,102816619552907),(1820,76473450493247043673759920),(1821,16980517089),(1822,16980516957),(1823,106394807241541537069924384),(1824,76473745654671270393479362),(1825,102816619372694),(1826,931005871798895159290219675704),(1827,85771571437601),(1828,113262180384815),(1830,138555109081147),(1831,138552291049519),(1832,1085473625686122641),(1833,138555109621880),(1834,9298122867041077305433),(1835,11677589521),(1836,16913416378),(1837,1288082823701569558),(1838,138552291049646),(1839,138548129792079),(1840,626472924513693461712236642456),(1841,9150269686874108518416),(1842,8855301930079440609313),(1843,105563317608481),(1845,85772108308513),(1846,9150512885652569923662),(1847,8855473044873370263623),(1849,9150422813660022513722),(1850,871584748658467005220858331168),(1851,9298275991627162722397),(1852,139104932790455),(1855,122609371627598),(1857,708163969013839111175342243872),(1858,83572548182049),(1860,9298086840441269624910),(1861,126457662455855),(1862,8966194095595055407275),(1863,113262180851759),(1865,927843788289073179),(1866,1695815),(1868,8929151952371149709393),(1872,102264246001680),(1873,138552827338838),(1874,8523395679932774998166),(1876,133053390389264),(1877,102264782872600),(1878,133053390454808),(1879,113259898404881),(1880,10551929455767185498137),(1881,134156727894211),(1882,133055940870240),(1883,1134992876326101017),(1884,1080949682677350433),(1885,68010268644552503817666713),(1886,188030850195478),(1887,1139534415682732192),(1889,8265105217604838694970),(1890,138554706886831),(1891,1818670),(1892,127005875372078),(1893,1035913683047555097),(1894,129757540114602),(1895,132504104468526),(1896,136351925117048),(1897,138553901662310),(1898,9298167937122211668057),(1900,138554572169328),(1901,138555109081203),(1902,14899749047),(1903,1008892084880678937),(1904,1094496770007425226),(1905,126453501706319),(1906,601708380629357405276420505794),(1907,1089956881932107809),(1908,130856783569091),(1909,126456320385126),(1910,131953878524016),(1911,133057014612080),(1912,9150666047630171045977),(1913,136351925076083),(1914,136355683713144),(1915,9150593984536695742522),(1916,6936818046012461818031),(1918,873794546118574214),(1919,299615645461891771488432029721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577069 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed20a1c3fd1979 0xc6c6a843fd82ba 0x2c0928c848e63 0xc3418484508e77) (w 0xc7c1ca83368f77 0x1fbe0708c86872b 0x2c7c4948523192d 0xdf425c48038672)) (q (w 0x18c613b86309033 0x1ed246fc4790fcd 0x17404348f988da 0xe5c3dd8c9a922f) (w 0x24a61ab84509247 0x207a1d1c3a30b09 0x1943c1492f8682 0x261e31a886292bf))) (q (q (w 0x26f60b081570f05 0x27367428dcb0f71 0x222442981770f25 0x1f3c0a987ae82ef) (w 0x27a60ae87a493bb 0x21424ffc2811901 0x30c4714a2782ba 0x1943c64a379bb6)) (q (w 0x29e630285c09477 0x27a253fc3e90a2d 0xfa459949e982ae 0x214c0b087929527) (w 0x250e19a89429573 0x108c42b81570fb1 0x263e4c7814e8847 0x402574c2151711)))) (q (q (q (w 0x2fa257ac0b101b2 0x69257bc5970b42 0x238457341a58b42 0x5543b948e18586) (w 0x29fe0c58a7e961b 0x1c8458fc1031641 0x11fc2734b218e5a 0x2cce5df8852964b)) (q (w 0x39924a0c94110b9 0x27a44ee4b4d8782 0x203e407889493bb 0x27a63f2815710c5) (w 0x2d763cd81a30f11 0x34025c4cdf119e5 0x13d469d4bbf92c2 0x22e40d1882e97b7))) (q (q (w 0x306621a8a7697d3 0xbb2612c2151969 0x2ccc4444c299c2e 0x30c60b288289667) (w 0x315e617804d1b2d 0x982523ca471125 0x1bac36982ed18fa 0x8b466b826e98bb)) (q (w 0x31f603a881698cb 0xc3c7594c859122 0x324e5978444990f 0x111a3bac7750881) (w 0x26045214c97932a 0x11c423a86f69303 0x11d60388bac88e3 0xbac6ec81fb1d91))))) (q (q (q (q (w 0x326e0328b06975b 0xbb21a7c34f0a2d 0x13e43f74c9f9a46 0x328e0908d948fdf) (w 0x39a652cc6b1121 0x281265ec0050016 0x281204dc4190136 0x3a92212c4250122)) (q (w 0x2440a74a0589fa 0xbd2048c0bd01e2 0x29543f04cd38532 0x33760b2885f02b2) (w 0x337666e815f0f81 0x34162898a7f188d 0x4e62868139010d 0x1454286c07f0295))) (q (q (w 0x311c1b381389a47 0x22446f48c7c8273 0x54466e88a90e8e 0x22a4682813905b2) (w 0xd9e43e815119ba 0x10cc13282dd1cb1 0x341428a8cf7028e 0x3374454887d02a2)) (q (w 0x3374454836709ae 0x99626b8514828f 0x1f040a3815b0f3d 0xb6c72c41479dce) (w 0xa640a882f9059a 0xe6c5de4147828e 0x55c29387e086cf 0x217c66e88a910fa)))) (q (q (q (w 0x9f44184433828e 0x10cc0b0879e98fb 0x1f02219c14710be 0x51c42f843302ba) (w 0x10ce1e08c1a828f 0x23cc370875314dd 0x1d4e143869d0d32 0x1a6447986e11795)) (q (w 0xdd423d4bcb8d3a 0x141c1e088909837 0x10045cd83209a6b 0x26a427c84b9097a) (w 0x14444544d5190fa 0x184e30986569aaf 0x355e1dc83c11aad 0x8ae2ff86c90455))) (q (q (w 0xc82364c5ab1ae5 0xcda6b9c87d0d46 0xc6c26e8a2b0892 0x1a8c27d887d0b56) (w 0xd7c1ac8aac8893 0xddc2248d731aef 0x119c38788c68893 0x35ce454845d1a72)) (q (w 0x22ea6cac4f9113d 0x2664222832913b6 0x328c3f04db98e42 0x3146dc8dbd999e) (w 0x74445487c11a72 0x39640e88dbc9b83 0x2a443154dbd8c76 0x119c46382971b97)))))) (q (q (q (q (q (w 0x13e444f81d108ba 0x37c629081b89bd3 0x24e44fb8c8f0e96 0x2b5442f4dfd8cc6) (w 0x1f846fe82770526 0x36e437580bb1946 0x37046f48dbd0e5a 0x13e40e88891113e)) (q (w 0x13fc31d8e5909f6 0x328e0e88cd695ab 0x27dc3a58d930371 0x7443318ca31272) (w 0x132c26386f48373 0x3146dc8325155e 0x1f840dc87c11a72 0x13e462686ab113e))) (q (q (w 0x232427f887b1166 0x6e60e882a115aa 0x1f8442f8b0702f5 0x5640b281630f82) (w 0x224445481b902be 0x217a0bdc4fb09e6 0x5640b287e117be 0x27246ba41b982a2)) (q (w 0x23042c5860f15e2 0x35cc600865d0cb6 0x224427088a905be 0x6e427c889f09f6) (w 0x5ec72c84f31152 0x196c2618b648373 0x93412487c1118e 0x1f02355c28f0522)))) (q (q (q (w 0x22ec51a83291652 0x1aac62889c90e96 0x356c42f89df1a7a 0x227c27d88910cc6) (w 0x396427988a909f2 0x21240dc87e10222 0x2b7464d41b982f6 0x7ec26184e10fc2)) (q (w 0x242c5508b068d57 0xf042e1875712c2 0x300451e88c10b16 0x6e40fd8d730d56) (w 0x13cc448889f1152 0x212472c84fb09f2 0x2664221417b82f6 0x8e405082bc8373))) (q (q (w 0x1aae0ad87ae8473 0x11123abcb2301cd 0x17d46244aa1935a 0x2b76704885695ab) (w 0x2b4a2c9c1110b25 0x171c3154ad38c1e 0xd943144b238c1e 0x15742d1852897bf)) (q (w 0x1ebc063881e9893 0x24be145892e989b 0x144a628c0751d8d 0x2ac264dc4eb0302) (w 0x395a6c9c60f0492 0x1eec4354db99a76 0x37062d0891e9b7b 0x38fa6f4c5971c81))))) (q (q (q (q (w 0x183c2e04dfd92c2 0x382625486648b83 0x158c3078d130c55 0x102421d4d1392a2) (w 0xeba204c24f0022 0x10ee68983090616 0xc242d284fb076d 0xf5c24543098616)) (q (w 0x165c21d830907a2 0x21043bc87d88613 0x247c67c43b790ae 0x343432b443b8b2e) (w 0x219c6f4448b8c4e 0x1afc15f8dfc99f3 0x202c6d881ed089e 0x20f4444817703a2))) (q (q (w 0x2ffc0fd83b91a2e 0x158c57b8caf0c6e 0x33e444881c7063a 0x214c4338b871b7e) (w 0x122a0bbc5a10b2e 0x165c0bb85210c02 0x17041848e7910ce 0x18dc621883c82ef)) (q (w 0x18aa184cb871122 0x2ebc327848b99ae 0x30c0ae898a8b83 0x18dc2e0883c8d7f) (w 0x17061848b871122 0x224431b8baf1079 0xbb431885be9317 0x36c2318c6e10e9a)))) (q (q (q (w 0x18c448081ed1cf2 0x193c27084d51666 0x74440582071316 0xc242c585c1038e) (w 0x2e1c4488637107a 0x7b60bb888f10a6 0xa443a68db119b1 0x146c446858b0b7e)) (q (w 0x152442982070b8e 0x138459982ec8613 0x92437581db1b26 0x171c2c585bf0eb2) (w 0x17062a4827710a6 0x7ec2e385ad189d 0x2744184880b0b82 0x223c0f685211362))) (q (q (w 0x183c245417782ee 0x18dc5d8883c83db 0x219c0bb8d211122 0xc260ae8a3682ef) (w 0xd5e5af83570a7d 0x110a245cac110a5 0x150229fc46d018a 0x57456345c18cc6)) (q (w 0x24cc17488f10c63 0xbea405c15d0dd6 0x7d432648678306 0x90c2f748f18cc6) (w 0x3be417b498b84a2 0x62c4af4a37859a 0x81c6c2803a92bf 0xddc6c44ac183f6))))))) (q (q (q (q (q (q (w 0x225c27983a096bf 0x72c3eb803d02b2 0x34120e5c15107ca 0x13cc4358d230272) (w 0x92c0a987d71406 0xbe414c87b7150a 0x4e60a881cb059a 0x1edc09c815f112d)) (q (w 0x54416682f90532 0x13cc70e41398396 0x300a0e5c13910aa 0x72c2ac43a18062) (w 0x215209cc13910aa 0x4e43ca816114aa 0x72c0aa87d68397 0x1eda0e5c1390f2a))) (q (q (w 0x4e43ca81cb02b6 0x25a462385e08273 0xbb42dd85068397 0x23cc37087210c42) (w 0x35c21f2c69d0d32 0xa6c65045598492 0x2ec60c480028b77 0x1d6c15b84b30be5)) (q (w 0x13cc0014bff846a 0x30ac25985ee9807 0xf40e882351522 0x32be10386be9943) (w 0x141266cccc3110d 0x124c5494cf9879a 0x139e0c384e71527 0x7cc44f8ca11a75)))) (q (q (q (w 0x7442d68c289943 0x2332682c6e11853 0x7b2686c59b06ea 0x7b60e88d0d1672) (w 0x1edc4d281f310d6 0xf442a882704f6 0xdc24d2c5d3101a 0x2694650437189f6)) (q (w 0x9740e88a00934b 0x4e4682425d930a 0xf40f98855134a 0x280416a825c9403) (w 0x269401e81f3104e 0x209e0d88a6684bb 0x32842e9825d1019 0x1e540328cd884bb))) (q (q (w 0x16b40e881f50422 0x97612e803d03e6 0x1dde2fa858b0eed 0xf40f98e0104b9) (w 0xb545488658807b 0x9760e88dbe83e7 0x1e562d385c903e9 0x28a20e5c17d0395)) (q (w 0x12b42f746fd8dfa 0x8d43048da91496 0x26961ba8d8e901b 0x20b2500ca6d0a25) (w 0x2b8a533c8331442 0x2ff2571c6e10ece 0x1c44220841b0bae 0x328631b883097fb))))) (q (q (q (q (w 0x207266cc4690a0d 0xfec61f4d058c6e 0x266404b84410622 0xca428387211396) (w 0x540ef8a0687f7 0x3cc17680910386 0xed41ac891483bf 0x11fc46f4a078766)) (q (w 0x12e468584ba91bf 0x342e0928764987f 0x9c2689c22d1b5d 0x1ae468981ad10f2) (w 0xba2138c745035a 0x99c3a241df83be 0x238c174426784e2 0x99e133826c91c7))) (q (q (w 0xaf413381ad1a15 0x7e2133c2710472 0x9c413382690b5a 0x9f441b426783a2) (w 0xf746bf42699096 0x342e733885684e3 0x193c2708ab10319 0xa043d04d138caa)) (q (w 0x70c0174d238f02 0x28de1468a368387 0x1114223841707fd 0x35fe26a8e589ae3) (w 0x2ec0698ad9113d 0xdec0e98da095b3 0x36a608887e09b13 0xf5c50989a90df9)))) (q (q (q (w 0x1bf61bb8c2c87af 0xbe2609c3911825 0x34ec6424c2d849a 0x37a62708d8e9b5f) (w 0x16246d085ab1909 0x75a642cb5b0a42 0x412642cc851a76 0xddc6d74da1806a)) (q (w 0x5e46834c85990a 0x297652e83ee9a0f 0x3ab473982871211 0x37f6628883c9b5f) (w 0x13845e184e1123a 0x2de25e1cc850c6e 0xb7c5e184e11306 0x5e41e08dae96f3))) (q (q (w 0x5141bb805b107a 0x59477a84bd0292 0x36be6d78ef49787 0x385627082df0cb9) (w 0x2b9475480bb01fd 0x37408240ff80ca 0xeca082c45d138a 0x36841bb85ab06be)) (q (w 0x2b9407f80bb107a 0x118c41e40ff806a 0x41407f83b90782 0x2f0c085896f006a) (w 0xd618d84ff02ca 0x20da07fc17d1535 0x3fc75a803514aa 0x18dc2cb884709c2)))))) (q (q (q (q (q (w 0x385432885f5190a 0xd65bc8253049a 0xec03f8c6b1c91 0x20f207fcc0905ea) (w 0x4166d783c10d92 0x11c0a580ff106e 0x11e756815f09c2 0x3fe756815f0209)) (q (w 0x207475482811b3d 0x3fc41b8edd02fe 0x211c739815f008e 0x17d464286370b2e) (w 0x1944129824d1dea 0xd47568b791c2a 0x2ec22e8a04808f 0x187c722883d107e))) (q (q (w 0x23cc0328ac7029e 0x42c37086e50d32 0x83c0a4828705da 0x60c754805b106e) (w 0x3ad454d818102a2 0x94c01a8ead008e 0x13845bc831b1dea 0x321431b8597108e)) (q (w 0x183c70a86510bea 0xc6c4a140359bca 0xd616f8034808f 0x145207fc65518e5) (w 0x196a082c4eb02fa 0x36c36f42539522 0xd7e6ba85c485eb 0xece2d08af70875)))) (q (q (q (w 0xbe221dc5ad0b6d 0xea453744638482 0x17642ef8ad68b6f 0x177c4cc87128ca3) (w 0x1b7e5ca8def0dc2 0x982286c0830a19 0x16ac353471384f6 0x20fe01980868d4f)) (q (w 0x175639f876f0ba9 0x342a4a1c5ad19d9 0x399c3dc8a0582ba 0x2de6234878095af) (w 0x388a2dcc5b90f89 0x2e566238ba50302 0x229a1b3c39106cd 0x189444746ef8dde))) (q (q (w 0x2e7c1e288a68c4b 0x2f0e6f1818c878b 0x279a604c1d11d99 0x26e465d8975019e) (w 0xb341168b9704de 0x160a4dcc28d146e 0x9b46d281ef0a42 0x18242e38d5b048e)) (q (w 0x17aa2c1c6590cc6 0xb6c2c149e7894a 0x84406d8d128b07 0x160c6ce82731ab6) (w 0x3bf4146826d081e 0x8c4277828d1b6a 0x28de4dc828d04da 0x198c187830b0b11))))) (q (q (q (q (w 0x9543278d3e972f 0x9bc0c680a1013a 0x276008822f146a 0x198c32d86091be1) (w 0x4ec07a818c845f 0x9bc117864f04aa 0x36245cf87a881eb 0x8c420785210986)) (q (w 0x6bc0fd815101ea 0x270c0f78b97013a 0x356c1088a37035a 0xb6c2c58d9d051a) (w 0x18dc460413b8b06 0x4ec42380f50462 0x6bc0f78b97013a 0x270c1088a37035a))) (q (q (w 0xb6c6ce828d1ab6 0x393404ec9b90b06 0x391a07ac9b91096 0x54414982fd0422) (w 0x8c45a2413b9cd6 0x22b462a8eb4831b 0xb6c4dc88410c6a 0x26e44208635115a)) (q (w 0x12c460e8c0c83df 0x1caa117c6631316 0x27472c4293835e 0x7bc4dc826f0462) (w 0x362c3d14583851a 0x362a327ced5118a 0x18d4423878b1dee 0x3d427c8ed30c9e)))) (q (q (q (w 0x7ec0f789b9013a 0x4f204ec2110426 0x16ec27c840701ee 0x26e472c8b2b15f6) (w 0x3d60a88583013a 0x183c22680f71cc1 0xbc404e80f51cf2 0x3d60a88583051a)) (q (w 0x39643ad8c4f045d 0xbdc2ca89b90cc6 0xa342c180f51ab6 0x3de149801081eb) (w 0x4f64f18db51272 0xa3407a81af0cc6 0x15d432c8e58845f 0x39c3ab80290a8e))) (q (q (w 0x91c6da82ef1372 0x160c1178da50462 0x3d40d786631392 0x38c07b422f851a) (w 0x6bc4f18db5045e 0xa34331858301ea 0xbbc67d809c81eb 0xbf417c813b04a2)) (q (w 0xa3407a8a8f1d9e 0x7ba04ec1ef03d2 0x27604e803b019e 0x1112067c21105f9) (w 0x3de23480f5818e 0x103a09dca6b0c5d 0x7be168881b151a 0x8be0318e631be9)))))))) (q (q (q (q (q (q (q (w 0x27676e84f30139 0x2b22146c3f71579 0xa4e0088523061a 0x29474642ef9976) (w 0x92461742398472 0x10aa178c23b04de 0xbc435d85ad0a76 0x8ec003823904ea)) (q (w 0x19942bd8cd68473 0x9ba186c23b04de 0xc36186823b18da 0xa4a226ca990525) (w 0x113433281250472 0x1df2149c6650472 0x31b2149c2930492 0x365c177877d0af6))) (q (q (w 0x1994186829318ae 0x23dc49f42938476 0x1136233890c861b 0x14ee18e860d1a21) (w 0x17422bdc4670a05 0x8b41364583842a 0xea64cc83a884db 0x165618e840118fd)) (q (w 0xeb2273c4f309cd 0x358432643ad8b4a 0xbbe62b82ee8c1b 0x193e208840b01cd) (w 0x4ac3f588390cd9 0x3c41528041002a 0x1a2c174809101e6 0x110c38d86eb1266)))) (q (q (q (w 0x4ae062815d157a 0x17ba3abc5611351 0x14423d4c607080e 0xa40dc3610926) (w 0x108a47bc4f31b4a 0x5543c649b98942 0x3b824dec9bd0f9e 0x16a466a49c389f2)) (q (w 0x28160768a049393 0x3ac210cca390431 0xa3c51a4a3782a6 0x2a3626e8b68946b) (w 0x33d23f7c0070fdd 0x13cc75f4a8f8b62 0x2b262d08e189533 0x2d221cac39f0729))) (q (q (w 0x1eec69b4b458f76 0x2e5e1ba8b9a9693 0x37a27ec4fd1005 0x14a41ab40df8b5a) (w 0x200e27a8d4a86af 0xf8a37ec5ab0df9 0x94420443e389ea 0x26e182809a8813)) (q (w 0x29720a1c3050285 0x5e40454a5d863a 0x2e6e27a8ee48117 0x1b5a29dc3190a75) (w 0xc5c39846d78c2a 0x165627c8594862f 0x1ac237ec00d0df9 0x13e449146b18522))))) (q (q (q (q (w 0xc6618c84088e63 0x22a204c31f14b9 0x1224544408b823e 0x248e020866c823f) (w 0x8aa03ec55d00f9 0x3c412f84270126 0x11b406382810dba 0x1d9c38d86d30d16)) (q (w 0x11740dc422b9332 0x2f3422141b98dc2 0x29762a588e8884f 0x26a25cfc4671021) (w 0x11b40954c1d86d6 0x16ce2d98b7e8257 0x2f1a617c1830a25 0x25bc3e64bc785b6))) (q (q (w 0x133626184cd097a 0x1f662485a300f9 0x25be46e86a50a5d 0x1ee2624c26b1081) (w 0x212a627ce6b1dbe 0x207262ac7ad050e 0x9f4461426984d2 0x217262bc82f10ba)) (q (w 0x216c43087af0d6e 0x2e02642c85710a6 0x39b477f4b8184fa 0x223444787b51126) (w 0x335614086b69977 0x28c2676cc290c99 0x29546b64cf584fa 0x1d5c5694cfb939a)))) (q (q (q (w 0x324a3abc60f0c4e 0x111a649c6d10646 0x424c6c263131a 0x342e1478a351272) (w 0x20b2689ce6f111d 0x328440e4d3781a6 0x34fe1e08b909943 0x29ac59c8eb51d5a)) (q (w 0x137451e4d4b90fa 0x39646a58d5b8b36 0x35866ad8e589a97 0x98c338827f071d) (w 0x44c08a86d3148a 0x2b9403a872d0552 0x2ce4756815f1a9e 0x3ad406983c11ac2))) (q (q (w 0xcac45d8b5b09e6 0x21f422e8d4b0652 0x9fe42487fb10f6 0x121429083751aa1) (w 0x21f427c8b5b08f6 0x352e5468a60871f 0xa6a8ce5910fa 0x137424d833702f6)) (q (w 0xc6c18f850906ea 0x362e0bd864c9b13 0x370c19483fb15b5 0xf040ba8d8b16b6) (w 0x29ac59c8eb51d5a 0x20c404e885f1b12 0x354451788c104fe 0x21f443d87fb071e)))))) (q (q (q (q (q (w 0x50a13fc45d1cb2 0x1cc03683830a9a 0x2cc439c85dd1696 0x2d6c69d8dc30076) (w 0x18dc42187eb08ba 0x1c844cc89cb04fe 0x27441b872713f6 0x353a036c27f0c6e)) (q (w 0x117427f806d1892 0x358459c847b145e 0x9fc31b883b013a 0x29ac75a8a61108e) (w 0x18dc41d8e591ac2 0x1b7c763406d84fe 0x211c7568c49018e 0x298459c8a2f1d6a))) (q (q (w 0x20dc6b0847b14d6 0x9fc31b883b1cb2 0x2112039c06d1942 0xf0456d832916b6) (w 0xe0e72c8db3108e 0x39642708cfd0069 0x2ef42cd847a806b 0x12f4214804d066e)) (q (w 0x2ef21c7c37d0972 0x15361ba859b03ae 0x3ab4063816b0705 0x117423d8b39145e) (w 0x1cc0368ca11076 0x9fc31b80350f9a 0x13741c7854c80db 0x29ac0368eb480e7)))) (q (q (q (w 0x20ec72c8d3b00e6 0x3562036c27f0c6e 0x36921c1c2110536 0x9ec0c8881d081e) (w 0xe0c41b81df04ee 0x194035878b0c1e 0xec37589330d16 0x353c03a88450e5a)) (q (w 0xf045c8815f0652 0x2ce44238ead1b8e 0x20ec22e8e5914c2 0x18dc42188390fd6) (w 0x3ad427c8a2f04fe 0x39646ad806d09e6 0xc8469d807280db 0x112431b883b1aee))) (q (q (w 0x1b430884fb0d46 0x34ec2a6406d9cb2 0x166c5de8aa7009a 0x6aa039c3751cb2) (w 0x291413186b3037a 0xca419586d30ce2 0x1cb408a82a90226 0x34c2838ae515b6)) (q (w 0x6ae31b87fb10f6 0x6f60368ad31cb1 0x15241948ccb1651 0x313c3138dc308d2) (w 0x1d5c2c585971d5a 0x1384591870f0c1e 0x18445178eb5037a 0x396427d84f909e6))))) (q (q (q (q (w 0x9aa0dec4ef00da 0x3bbc54381470c6e 0xd841ad8aad0c22 0x34542c58eb50986) (w 0x364c2a4865b1a22 0x189c12485c70536 0x13bc036870f178a 0x1b672c860f037a)) (q (w 0x2dd20a3c5df0885 0x29844e841bd818e 0x158c18d831500da 0x9fe61b883484d7) (w 0x1dd2195c60500d9 0xf21c1ced30d4a 0x26a203bc077013a 0x159a1c7c601190e))) (q (q (w 0x1b2224c5591a42 0x9044ac454d871e 0x16fc69d87c88bbb 0x110422386ef189a) (w 0x1cf446e8b2f0e9a 0x2a1a36fc3290a5e 0x216c45287dd02e2 0x2e1c28d86df1172)) (q (w 0x38a4148829d02ee 0x177403b8aad07ee 0x37442b0836106b6 0x1b44e889b10a92) (w 0x1ed4063832c8dbf 0x1d5e5998889104a 0x14062818b4d0a01 0x215c3dc8169076d)))) (q (q (q (w 0x1bac39085010fb2 0x1ef21dbc71b1332 0x1ce4221882d018e 0x12ac2568757076e) (w 0x16ec5ce85dd07ee 0x135458984c300da 0x35dc03b819104ee 0x347424b848506ca)) (q (w 0x2c4c26186df08ba 0x162c2a6806d0c02 0xede0368ce509aa 0x3b1a36fc4970e1d) (w 0x13841db470f9136 0xedc32a85c6876f 0xd961b289b0876f 0x1b42a683b71b6e))) (q (q (w 0x26640628444876f 0x1c543d1454d8e42 0x1c5669d8e5c8cab 0xedc1ad8361155a) (w 0x22dc31a88428eaf 0x147c2978ed28eeb 0x5d44c347c98a36 0x214a0bac2951892)) (q (w 0xe5a3eec85d0782 0x23f43528077090a 0x309a4e8c06d0646 0x19142e14a2f86fa) (w 0x146c29a81eb05d6 0x27ec469836d0de2 0x1c9c37589cb11ba 0x594680872d0e42))))))) (q (q (q (q (q (q (w 0x213442388370782 0x1d5c31741eb8986 0x2cce1e080f89647 0xa546668077037a) (w 0x2c8c24b8491090a 0x1d5c4e88b130986 0x1da0dec3b703fa 0x121428082950a9a)) (q (w 0x18bc04e845d092e 0x274458984c3199a 0x6f413f81fd0eae 0x1d5c09d86c9076e) (w 0x18b209dc3150636 0x147c19084350ace 0x16ac1bb86f1061e 0x6f41cc8054837b))) (q (q (w 0x6f446a8a06837b 0xddc2d586f1061e 0xedc09d8b1300da 0x6f62178c188277) (w 0x4ee1db813b0e29 0x10bc21a8ad114ed 0x2c4c03684f1080e 0xedc5e48a6d0a1e)) (q (w 0x1de414d88628923 0x18d4680872d0dd6 0xa7c14a450184ee 0x14040b8816b10c6) (w 0x12441cc8c6b03fa 0x29b43f28ccd0276 0x2c4c07c84c30a1e 0x4ee1db86351792)))) (q (q (q (w 0x164a14fc3b70e29 0xe5c03b44918442 0xa7a280c3230d4a 0x6f209dc13b0d92) (w 0x235c378892d0a3e 0xddc2d58c6b044a 0xedc5e48b1300da 0x1c5209dc13b1bfa)) (q (w 0x2f2409d8a6d0d92 0x36e40fe413b876e 0x8962a7806c837b 0x14040f58e2900d9) (w 0x198c1128bb51da6 0x13cc666831b094e 0x1b409d84fb03fa 0xa7e5508aae83d7))) (q (q (w 0xa546e386a502be 0x7ac22e84971a3a 0x1b427c80770986 0x4ec2798ccd09f6) (w 0x34c139827e83d7 0x14d4222819d0176 0x146c76986a5053a 0x266446e858117de)) (q (w 0x140c1908721073e 0x130c22e842f0936 0x1b427c80770cc6 0x1f340ac84a709f6) (w 0x333441d81eb0a1e 0x9fa1dbc13b09e6 0x13e403b80d31656 0xcac315454d80da))))) (q (q (q (q (w 0x1c1414f432b876e 0xcac14e8077052a 0x1f340ac84f90986 0x333441d81eb0a1e) (w 0x4ec252854d09e6 0x147c2ae86f0853f 0x7ac14f86a502e6 0x1dc33184fb094e)) (q (w 0x5ce036813b09f2 0x5cc300851f13cd 0x20f20f5c06d0276 0x7ac422832909f6) (w 0x7ae09d84f900ee 0xf045c886df0f59 0x2104135883d108e 0x7ac26a838f09f6))) (q (q (w 0x5cc09d84f900ee 0x17744d8417380da 0x2ce42ee819083d7 0x180464384f903d6) (w 0x4ec25284dd09aa 0x9040c841eb80da 0x13e425285ef09e6 0x31d2135c13b00da)) (q (w 0x137c2a48bed12de 0x9ac14e8b390c52 0x13e403b84c308ba 0x13ec0b986351792) (w 0x279c28d84f3199a 0x12940368ad11da6 0x31d2135c1eb0276 0xa5472a896f02be)))) (q (q (q (w 0x18ac313829d0a92 0x2b4428d8ed304d6 0x13e403b84c313ce 0x13ec0b9863500da) (w 0x4ec2798ccd094a 0x4ee036860503d6 0x178c0b9ca970705 0x16142c385ab0a36)) (q (w 0x2c0c0368bef07ee 0x4ec00184b9097a 0x1b4302817283d7 0x16ec538426b853a) (w 0x294453e85670056 0xfdc291826b1426 0x2f2409d84b918c2 0x160428d806d17de))) (q (q (w 0x7ac2d6858503a6 0x9ae1ba829d0736 0x34c14fcb2d0f91 0x18a4352827f0a92) (w 0x74c13584fb1a16 0x7ac2d685810b0a 0xdd45e4839b17de 0x7ae14e806d0c0a)) (q (w 0x34c28f86a5053d 0x6d6036827f036a 0xfdc28d851f0705 0x15240da8b2b16c6) (w 0x1b430284fb0c52 0x159c3e4871c836b 0x246c314826b8a92 0x3b4c35287390e2e)))))) (q (q (q (q (q (w 0x12e41fb806d0c0a 0x7f409d8375036a 0x17b45b185e6853f 0x181424b829f0a3e) (w 0xa740da84b900da 0xdd422e848900ee 0x2d1c09d8bc91672 0xdd414e81eb036a)) (q (w 0x123c24a8b3900ee 0x11745e48489092e 0xc84225849a836b 0x7ae2d58d770d46) (w 0x9fa14ec6051a3d 0x1c5c148891b0e1e 0x3b4c2a487390c52 0xa7428d851f0706))) (q (q (w 0x126c27980eb07ee 0x181422e831b063e 0x6d421e81eb03fa 0x1d0a14fc06d1792) (w 0xf0c01781bf0d02 0x353c28380f3064a 0x18a42dd827702ea 0x14d42a4819f034e)) (q (w 0x1a2c48d87210f92 0x3dc38d87171332 0x11743ba8615018e 0x3b4c0fe8605052a) (w 0x10f40f58c6f0d4a 0xa7c5358ccd036a 0x1b414e851b1792 0xa441fb8172805f)))) (q (q (q (w 0x146c017827f1656 0x31bc302845d053a 0x1b40da81eb053e 0x2ca2017cbc9087a) (w 0x306c4e141738216 0x4ec036802f00ee 0x148c2f9402f9792 0x115425d8b770142)) (q (w 0x270c2058b3d06fa 0x894599417589f2 0xeac1dc8511199a 0x7f41b6802f0276) (w 0x15844e8419f86ee 0xbc0ba80770d4a 0x69e036813b1792 0x6d603681e10bc9))) (q (q (w 0x1c1c4c980c5088d 0xbc0ba8077033e 0xc840d383f70276 0x2f2403681b5080e) (w 0x6fe14a837706ea 0x3b4c0f0c54917e5 0xa5c2c6862f04e6 0xc1c64a41eb805e)) (q (w 0x2d6c769889b0332 0x33406a8d3b0076 0x111c05d81eb04fe 0x67c383899314a6) (w 0x101c19081a7037e 0x1dc2e981b507ee 0x4ec5e4802f02ea 0xddc0fe837500da))))) (q (q (q (q (w 0xbc2ab806c819b 0x294c3e4829c81ab 0x158c07c88d30e0e 0x1b40d380d50a92) (w 0x33341bb81fd06da 0x2c420cfc0cd09e6 0x12c40cf83210c06 0x2f240178375019a)) (q (w 0x9ac19040cd80da 0x12fc48d855d080e 0xf04085871701f2 0x3145c88b29088a) (w 0x11a406684fb03fa 0x2f24017817500ee 0x12f20cfc06d0276 0x3334066819f02e6))) (q (q (w 0x2f24017817500ee 0x5ce14a806d0276 0x3e45568d3f03f9 0x5cc2b1835b06c2) (w 0xbc0ba8077199a 0xa54036813b1792 0x1f3431a87e482e7 0x3560b980d4833f)) (q (w 0x33dc4bf81bd0ca9 0x13cc28884b9080e 0x4ec5e4802f01aa 0xa7206ac0cd00da) (w 0x6c400841738a3e 0x286c5858547034f 0x14020dac5a90a3e 0x12f463081b51772)))) (q (q (q (w 0xbc06a8323019a 0x336036813b1792 0x33427d81730d49 0xbc0ba807701aa) (w 0x336036813b1792 0xeac1c083030ed1 0xbc2ce806c81ab 0xd94224402f819a)) (q (w 0x76c2cb82490ab2 0x1b409d802f167e 0x32fc6738d36805f 0x224a036c4430882) (w 0x170c1e0888d1a06 0x353c4d68738819b 0x6d61a981c08277 0x1da0dec18907cd))) (q (q (w 0x6fe22e84671512 0x27720e0c4f31a75 0x351a0f5c2d105ae 0xfa45ca42258242) (w 0x29b428a426b9682 0x102214ec4f31526 0x298a14fccf707da 0xcae2758c9b1536)) (q (w 0x200c53283dd053d 0x2c343b5429f974a 0xd96004800d001e 0x29d21c7c2db07e9) (w 0x4021dbc32901a6 0x214a080c1070496 0x2142083c7d50586 0x2b8a1f3c7d302ae))))))))) (q (q (q (q (q (q (q (q (w 0x344c58c43e988da 0x207c0b0878887eb 0x11260ab87de8813 0x2f521fec3fd10a5) (w 0x6d4281448f849a 0x1c8417582e90a0a 0x1a6c34c86930dc2 0x13e467041b58586)) (q (w 0xa6c58042c3800e 0x26142ed8442892b 0x16ac6a944b19332 0x76c12489b0897f) (w 0x140628f86ba83b7 0x13e4201847d08a9 0x151e2768d1a8807 0xc822a6cdd50fc1))) (q (q (w 0x20da2a7c6a31aee 0x7449145579c02 0x53c0488261138e 0x1dbc499868b0da6) (w 0x218c2fb8ccf0c3e 0x213c28383b912a2 0x13fc50284770fda 0x271c2ab45598186)) (q (w 0x155e06186d304c2 0x15642aecc6b0fb9 0x141c31083b90a92 0x11dc2ab872d0ede) (w 0x2814497881f10c2 0x15722abc7af09fe 0x17dc2a4886312a2 0x11dc3b78a0b0c42)))) (q (q (q (w 0xd5421245598772 0x98400e806906ab 0x1b4c0a780f301e2 0xe142ac89330d16) (w 0x213c42c85070a06 0x13fc50284770fda 0x32643b0401d8186 0x24412f8a0b0bf2)) (q (w 0x24cc34586d311e6 0xec00e872d0e4a 0x213c50280c30aae 0x1ebc23b84ff0fda) (w 0x76497881f10c2 0x30aa212c5a919a1 0x2a4c5364557928e 0x15761668c668ab3))) (q (q (w 0x159e42e81610f39 0x21443c681cb0d55 0x1e043c881ca8b0f 0x161e2c3815d02c2) (w 0x13f419c837b14f9 0x316c68e83208673 0xfc46418a2489fb 0x24721f8cdd30816)) (q (w 0x12fc2038c3b0a1e 0x18c43e0458d863a 0x119c2204593913e 0x17760ae87c28b77) (w 0x2dba26dc28f09b5 0x13ec36445e78b4a 0x11b45d3893e8be7 0x23bc0fb45f7850e))))) (q (q (q (q (w 0x2d62316c76f0bf3 0x16ac64e468197e2 0x1aae4cc84408d47 0x16ac1bd80510b09) (w 0x25cc0ab876a80a3 0x13cc5498a0086f7 0x1b7e19180f68b0b 0x15aa2a0c1b10a81)) (q (w 0x1bac662436986d2 0x24fa378c71b1332 0xf3c28944338866 0x297c0eb43cf8a2a) (w 0x75e1e88c3506e6 0x14821b9c9291689 0x36141098cb30aba 0x22aa382c1d10b5a))) (q (q (w 0x1c3e41487b911d2 0xbda14fc181053d 0xb7443347578532 0x7442d68cb28ed7) (w 0x7442d68cea8f93 0x226e2338cce90cf 0x30c6108281133d 0x23be069889e91af)) (q (w 0x1d4494ccc31121 0x4844eb4817902e 0x267e616865a92df 0x13cc4b48a6d0bc1) (w 0x1bf637e871e8bc3 0x138416e817f133d 0xd3e1a785148e3f 0x142657084830a11)))) (q (q (q (w 0x11124b4c13f0211 0x205a4cfc32908ce 0x316442449b19a76 0x7440f78942938f) (w 0x1fec17181b293a3 0xe1c49a41b39166 0x16fc2e28285070f 0x1fec16081b305da)) (q (w 0x169c63141b39166 0x275e175885e926b 0x18a2502c28104c1 0x18a60e88cd71522) (w 0x275e0fd821313ad 0x28a207ac46d01e9 0x23c3a5446d9c72 0x9f441886c3035a))) (q (q (w 0x1bac33e82e90556 0x1cd428e85310e7e 0x1fec40a820b041a 0x19f60ce88171166) (w 0x53a361c4af0cb9 0x275c40b474b95b2 0x2bdc4d48c0093af 0x2ab474c4a1b90fa)) (q (w 0x1f845f389650772 0x135427089a91152 0x85442f8c010986 0x165c50d81fb0426) (w 0x232440b887d0b4e 0xf046524a1b8c6a 0x22a43f089650772 0x232426184d509c2)))))) (q (q (q (q (q (w 0x217c50d88c10c6a 0x5ec63e8c9e944b 0x231c40b82df006a 0x24c0574a51805e) (w 0x11dc0f386850262 0x2c6c6a7838b1c5e 0x1b8c374869312c2 0xbac53482ab098e)) (q (w 0x29443f089df12ca 0x22cc43d86190db2 0x232442f8a1b1182 0xa8401788c70c6a) (w 0x2be27989b08127 0x164a049c0931152 0x29943e0889f0ea6 0x13cc28884e700e6))) (q (q (w 0x224404983c11152 0x18d4464887d18d6 0x231c42f8a1b1182 0x1ce51282a1005e) (w 0x24a2098c4fb1361 0x87c03983b90126 0x26c2039c1fb1436 0x26c2049c83102f6)) (q (w 0x1d3c233889f09f2 0x2c1c50d88c103f6 0x231c51e858b05c2 0x1cc16d865b0c1e) (w 0x79e31a88c9102e 0x24cc04e874b1061 0x79c2618cf90e5a 0x2c1c50d88c11152)))) (q (q (q (w 0x27d440b807305c2 0xf340fd861506be 0x130c67c872713f6 0x286c46088a903ce) (w 0x205c03982e1160e 0x79e01788c680e7 0x1ce05782a100e6 0x1f02057c29704dd)) (q (w 0xa8401742e18a9a 0x335459d88a8879b 0x231c2d681311122 0x286c46088bb079a) (w 0x139c158454d902e 0x1d5444f42b190fa 0x164e40b85ad16c2 0x6cc15f875710bd))) (q (q (w 0x23cc4fd86e10556 0x1a7434f86990db6 0x15343e085930d36 0xf344638d7500e6) (w 0x6ce31a8a1b1182 0x1536175867d03ed 0x24e40b81b30125 0x35d445d80730a99)) (q (w 0x286c46083cd118e 0x8fc2d680930546 0x20c404e885f0a42 0x27146a741b3902e) (w 0x1f041588d7d1152 0x217c4638277050e 0x355c1af42b1813a 0x17fc3b18815144a))))) (q (q (q (q (w 0x188430e845d083e 0x23cc4fd89610562 0x6cc37286e70dd2 0x20c404e817b10be) (w 0x224415088b30ff6 0xf344638d750262 0x24c1108a1b1182 0x6ce40b86351192)) (q (w 0x29341de834d0625 0x1bb440a851d06be 0x107c3ae875f0ec6 0x27ec310861d1982) (w 0x1b9437388dd11e6 0x1fec13e82e90dc2 0x35d445d88b310f6 0x147470542b1918e))) (q (q (w 0x294c660875d0dda 0xd7e40b85ad11e6 0x2df43f0838d0269 0x13e41de80350b7a) (w 0xca4193889f0dea 0x1a543a888b310f6 0xc4c1a98c10826b 0x147409a8a4d18f2)) (q (w 0x1d743af86ff0dda 0x1874660841f0ec2 0xc4e38388b310f6 0x2b9a193cd65102d) (w 0x1ccc28e853104b6 0x18d415188c7026a 0x227c27c80350fc2 0x16b434e83270652)))) (q (q (q (w 0xf346ba8093102e 0x224450d88c100e6 0x4d615088bb0262 0x4d420e84210265) (w 0x227c27c80350fc2 0x1d9c46e83270652 0xa841af86950626 0x224445d80730c6a)) (q (w 0xf346ba88c70262 0x16b41518a1b1182 0x4ce0498223102e 0x22a40de876b05c1) (w 0x1db449989611a9e 0x21f409986210ede 0x231c6ba80731192 0x24c15182b110be))) (q (q (w 0x23040988891079a 0x1a42099c6351436 0xa0417e87c1030a 0xac442f813304ee) (w 0x1cc50d88c10c6a 0xf3446381311122 0x24e0d980930546 0x5ec27c88ef1061)) (q (w 0x6bc0494131902e 0x205c5b0883103ee 0x13ec69a407380e6 0x1a64390802f138a) (w 0x22a4331843d00e6 0x212450d88c109e6 0x205c0e381d11b2a 0x205c4eb81f480e7))))))) (q (q (q (q (q (q (w 0x35143154093857e 0x353c22e8467118e 0x383436a4133902e 0x85409084a9081e) (w 0x361415c82b51a8a 0x205c09988c10126 0x24e27d88910cc6 0x18bc47885c91181)) (q (w 0x2c641b6845d1662 0xca42c48c09118e 0x24c45d8521133e 0x259c370872119ae) (w 0x1a7434f86991326 0x13ec418814f1122 0x198c40b817b0262 0x365403984f31152))) (q (q (w 0x353c23381e68127 0x205c03281ce8267 0x24cc098814e826b 0x4cc46041318e5a) (w 0x13ec4484133826a 0x13e444f81310266 0x13cc45480730126 0xaa467a88c680e7)) (q (w 0x20c4424802f054a 0x217c40b817b1b0a 0x33740398179166a 0x1cc0a684f31152) (w 0x1e7c27988a919ba 0x4446c288488127 0x1cc40b80930fc2 0x31c427988a919ba)))) (q (q (q (w 0x1d1429c85208127 0x231c72c87c90c52 0x22a440b84671ae6 0x2122098c4f9113e) (w 0xf0409881ab18f6 0x1943cf82151182 0x13ec418889f1122 0x205c0f4817b09f2)) (q (w 0x22a466e80730216 0x24e049813189e6 0x42c40b82a5138d 0x10402f4133857e) (w 0x3374099807280bf 0x205a099c4f31152 0x2122098c1311d8a 0x4d616a82df1b52))) (q (q (w 0x2cc74c871f10bd 0x44415481ab0fc2 0x224469c8c591092 0x13e427d8831113e) (w 0x42c40b81e902f6 0x13cc4548cdd00e6 0x4cc09881350f82 0x13cc4548cdd00e6)) (q (w 0xdba039c9b10126 0x1bec197801f0002 0x2df44d787690de6 0x141458d846f0996) (w 0x272c4fd89610a0e 0xf0437086e70dd2 0x264c390893c8003 0x3aea00fc69d0d32))))) (q (q (q (q (w 0x27449340938312 0x93456887228167 0x276c0e98973014a 0x36944d3809d1c0e) (w 0xa42128722814b 0x6bc04e89a7014a 0x381c39140a59c0e 0x4c604e8805013a)) (q (w 0x201409882310149 0x8c46d240a5813a 0x4ce491814e8263 0x1ecc53284f500a9) (w 0x1ecc3da897f0f6a 0x11fc5cd405588f2 0x15602a83a50f66 0x1543d987e70b71))) (q (q (w 0x2d6a02ac47908fe 0x26ca02ac05509ea 0x374c53641358b42 0x6ae275851282f7) (w 0x6ce30e82e50b89 0x1ecc14a84d502e9 0xea0decead00aa 0x1b846ec82eb0876)) (q (w 0x2ec4ee814f0d32 0x15427a8aa509ae 0x6f43d781350f7e 0x1e454041358b72) (w 0x1e654489e10476 0xec03c8b891855 0x29b419887b500ea 0x6f43d983970816)))) (q (q (q (w 0x16e427a80550216 0x135c3d24079826a 0x1ebc3e280790596 0x31443da407989aa) (w 0x13d403c851107ba 0x18c763407980aa 0x1e627a80790f02 0x18c01d8d831d5d)) (q (w 0x62c53f8a00826b 0x15427a87b3037b 0x4d43c0405580f2 0x2a7424f405580aa) (w 0x31ba09ac5970b22 0x1ca0e7c51f0e3a 0x2e1c03941e7884a 0xa8e0b287b884b7))) (q (q (w 0x30b2158cc8900e5 0xb6415187af02a2 0x17ba15ac2a30f5e 0x16e2165c40b1516) (w 0xb2c15187af0e3e 0xa8c3d78151056a 0xad63dc8e6b139a 0x250a165c1d10ab9)) (q (w 0x316216fc30f0616 0x42170c2d1024a 0x148417082e590ce 0x74463982df13a2) (w 0x642165c2cb05a2 0x342417c821d0316 0xb4430782cb0482 0x27c05c421d9b66)))))) (q (q (q (q (q (w 0xa6c12a409f886e 0xadc4fc8137013e 0x2ebc168860f043a 0x2ecc2b88a90813f) (w 0x29743cd40b99496 0x18c3c087a116ba 0xec55b809d0096 0x27404f82cb007a)) (q (w 0x2741658ab68097 0xed46498260826f 0x32e403185a51a46 0x236c0d1822f07b6) (w 0x13cc04f803d026e 0x3724165803b0096 0x35ec66b404b813a 0x12c0c582f90b8e))) (q (q (w 0x3822025c2d109e6 0x335c5018a4b0ae2 0xb4417c824d0b8e 0x1ed46d88a5c826f) (w 0x223c412888d1126 0x8be27d8075043b 0x3ba400f8e11029d 0x152c387401f8b56)) (q (w 0x22ac65388a5114e 0x544698801e84ab 0x8746e48255026e 0x12c165803b00ea) (w 0x8bc04e803d013e 0xf404f82cb0076 0x2746e4401f813a 0x19fc0e18936843b)))) (q (q (q (w 0x18c1ae866b038e 0x644c7810b0082 0x1114221809506a2 0x1a2459780f101e6) (w 0x98436786d10d7a 0x21b441487b90502 0x22ac65388a50fea 0x34c409b803b02a2)) (q (w 0x27401e804b013e 0x7a04ac21d0596 0x38d417b41c38bce 0xb86168822f842e) (w 0x36344b08e2f0a05 0x1544130898f0da2 0x23a4140806f0faa 0x21943f8888b02fe))) (q (q (w 0x36c43c9888d1126 0x4dc01d81510386 0xf4025809f1a62 0x25410e82cb013a) (w 0x1934165803b00c6 0xb843c0404b8596 0x7c01d804b00c6 0x70c61c401f8596)) (q (w 0x27400f82cb0076 0xca41e18ada803f 0x20945a7801e8097 0x2744008075013a) (w 0xda404440958596 0x263c0ce85431a4e 0x166c02e8b190646 0x171c085804d0aea))))) (q (q (q (q (w 0x9dc1798a0319ae 0x1362d4817f02a2 0x224a09bc57703dd 0x1d40ce87b511d2) (w 0x70e2d4857508d6 0x70c15c84a904a5 0x20c5ad8137075e 0xec168804d1a12)) (q (w 0x37242b5835b0a92 0x7c04a818b1a62 0x27401e82cb013e 0x91c67f8b5a826f) (w 0x7c16881370cb2 0x2c5c1918c1c826f 0x247c12382b70216 0x27401e8bb30cb2))) (q (q (w 0x15d44ce41c385a2 0x16a4165809d06ba 0xb4291854283df 0x19dc2ef8263033a) (w 0x2c5c34e8323157a 0x42c0928123029e 0x27401e81c303de 0x1cc24e8d31012a)) (q (w 0x7c04f880d0b52 0x20404180e9026e 0x34c46e4804d1a12 0x27c00f809502a2) (w 0x8bc0c5809d007a 0x16bc00f402d85a2 0x2f0c165803b005a 0x1884455402d805a)))) (q (q (q (w 0x23cc39085490a06 0x1a7434c819d0a86 0x2c645b0898f0646 0xf46f18dc9189e) (w 0x42c13b8095003e 0x335c50185710aea 0x93452584c30b8e 0xbe404f809d1a62)) (q (w 0xbe200fc2d1005a 0x7c168802d0d06 0xbe45d88664803f 0x7c16582d10532) (w 0xb46d1803a805b 0xa6417c81850596 0x15200fc01f05a2 0x1366e4802d8186))) (q (q (w 0x260a040c4d50085 0x21d2041c4f309aa 0xfb41a740958a52 0x2564039409f842e) (w 0x4de5cb8aa681d3 0x2f12016c02d1b89 0x60c11241c388f6 0x876161807283df)) (q (w 0x134a117c4830b09 0x27744de815109e6 0x261a15bc42304a7 0x27744de885109ce) (w 0x36f411742c38846 0x1612117c43d09ea 0x26f44ee842307ce 0x33dc14e42e182a2)))))))) (q (q (q (q (q (q (q (w 0x544170848d07ce 0xb8621189dd137a 0x5346c683251c5d 0x6343d742f380e2) (w 0x13e442a80bb018a 0x1f740db88368627 0x19456d81110f1a 0x214c2cf8313162e)) (q (w 0x215c42a87cf1986 0x29401d82e109f2 0x2bec430431395ba 0x2154189845d08ce) (w 0xc9e27984f910ae 0x11a4430859d0f5d 0x215c197c45d08ce 0xcc627c885509e6))) (q (q (w 0x42c0888c7b106d 0x2b443058320869f 0x167c3ee83f715d2 0x2c5c5728abd0f1a) (w 0x214c428834f00ca 0x78c27c885509f6 0x207c069833109f6 0xb842798857064e)) (q (w 0xc9e27c88550f9e 0x1e343ee82150c35 0x78c1a7806515ca 0x207c06984fb10a6) (w 0xc9c42a87cf0626 0xcbc17084f910ae 0x13cc27c885510ae 0xc4e23a8d7083c7)))) (q (q (q (w 0x20da193c2111685 0x5743c042c38586 0x2b54537432f82c2 0x202c38d876f0a7e) (w 0xba198c0730476 0x166c0e1434f892a 0xbc14d8c43003e 0x2e4c03a8633112a)) (q (w 0x3a2440841c380e6 0x1b4c2ea429b948e 0x36c444682610a96 0x184400f84f916b6) (w 0x1ed406182810536 0x1cc44788931cda 0x27461c8075013a 0x5fc0c581851bae))) (q (q (w 0x32e410b81c302a2 0x70e205807282ff 0x1ca118c23100e5 0x8dc0394235846a) (w 0xa6e3028072846f 0x1ca1a8c60900e5 0x17ac03943538bda 0xd7e2f7807286bb)) (q (w 0x1ca1b4c5f100e5 0x251c039438d8a3e 0xed62f48072875f 0x1ca1dec5e300e5) (w 0x181c03943db8c02 0x101e203807287cf 0x1ca205c5d30825 0x8ec03944118822))))) (q (q (q (q (w 0x104e30180728477 0x1ca11ec23d00e5 0x174c290441d8efe 0x10865558072883f) (w 0x1ca212c5e500e5 0x138c03944379656 0x11be47e807288d7 0x1ca23ac70900e5)) (q (w 0xe5c039448d97de 0x2fe05f8072872f 0x2f3a19bc5d3066d 0x2bec039449d8ba6) (w 0x138e50a807289a7 0x1ca28fcb6700e5 0x2e84039452196da 0x150e62d80728a53))) (q (q (w 0x1ca156c2ad00e5 0x322c039454d963a 0x15c65da80728aa3 0x1ca2c4cca900e5) (w 0x31b4039459398de 0x16e654480728b5f 0x1ca2e4c90500e5 0x37ac03945d58efa)) (q (w 0x17966f680728bc7 0x1ca2f3cb6b00e5 0x2dc403945e99b56 0x14de29b80728bd7) (w 0x1ca2f6cdd300e5 0x23403945ef9b9e 0x17c62e98bbc811b 0x1ca2ffca2300e5)))) (q (q (q (w 0x348403946019132 0x181656580728c07 0x1ca10cc5d30431 0x1d6c03940ef81de) (w 0x182656880728c0f 0x1ca305c5d31cb1 0x10ac03946119736 0x185660a80728857)) (q (w 0x27121cac5d30729 0x174c39d46198ba6 0x187635d80728c37 0x1ca335c9c300e5) (w 0x29e4039467d936a 0x1a0e39880728cff 0x35fa342cbff00e5 0x272403946918ba6))) (q (q (w 0x1a564c580728d27 0x1ca1b8c5d306e1 0x279c03942938526 0xbc617880728d37) (w 0xd9a177c2ef00e5 0x47c03943678ba6 0x8e611c8072823f 0x1ca35dc7a900e5)) (q (w 0x5d4039464f8c9e 0x1b3e5e3807282eb 0xd236cce3300e5 0x6fc03940358ba6) (w 0x1b6e5178072837f 0x1ca277c5d309dd 0x157403945478a8e 0x140628080728abb)))))) (q (q (q (q (q (w 0x142227ec4fd00e5 0x76c03945098ba6 0x155e2ab807283b7 0x1ca371c95500e5) (w 0x100c03946ed954a 0xfc61f880728807 0x1ca2c6c58d00e5 0x5ec03941318262)) (q (w 0x73e0e7807282f7 0x1ca379cbd100e5 0x634039459d8b3a 0x78e0f18072831b) (w 0x1ca37dcb5300e5 0x174c0bf407382e6 0x5fe6c3878c82e7 0x211a2acc559030d))) (q (q (w 0x23ec41745d39282 0x1c2624185108dff 0x20d2067c185019d 0x11ec26e870f8c66) (w 0x30a401d47239046 0x1cc640f892f12c6 0x152c13b8c051705 0xb445ad882d14ce)) (q (w 0x35dc41788250e62 0x26a426e8a61090e 0x1c9427c86eb11e6 0x117426185030e5a) (w 0x208c59288291066 0x1eac49d881e8e63 0x1cc40a8816b02e2 0x1c3c4118b251052)))) (q (q (q (w 0x292a391c7cb0e46 0x1cc6391870f1a8a 0x20d44118d0d11fd 0x441247338c66) (w 0x30a441788290a9e 0x20ac6a588df1a1a 0x20cc21e88231042 0x1f2c0ab8633106a)) (q (w 0x1cc440f87330516 0x18cc68688348e63 0x1cc6411873108f6 0x208c23d84f90939) (w 0x1f9c38747338e1e 0x1cee411847f08f2 0x34240fd8a610dfd 0x17d42c5824d0b36))) (q (q (w 0x18cc41a8a4b1766 0x1bfe419845d1046 0x1eac77f8a61105d 0x20cc22e882311fe) (w 0x1a9c412474b903e 0x81c2a584810782 0xc6c18f8b69105e 0x5c431988350e96)) (q (w 0x1cec41486ff103e 0x20cc5b9882d083e 0x1c8c398803b0e66 0x34143e5845d1046) (w 0x120400f8d048903 0x13fc24088088d4f 0x29842d086228dff 0x130c411882f0dfe))))) (q (q (q (q (w 0x188e22e85070772 0x353c41283710a9d 0x120422e88230c46 0x15541c543718986) (w 0xbac2e285c3058e 0x20bc41283c11582 0x20cc24c88090a9e 0x13fc31d88231042)) (q (w 0x2ebc00f881f098e 0x1bac31b89fb103a 0x12041b8872d0e4e 0x1f2c0ac87cb0986) (w 0x20b409282e486e3 0xafc2a58c5918e6 0x27ec41189bb0b8a 0x74422e85030e4e))) (q (q (w 0xf0403a803b0876 0x298459c882f1066 0x207c0b88d051046 0xb963e583710d4e) (w 0xc7c1ba84dd066d 0x11145ad8ce8863f 0x1c844cc82e51b92 0xc7c2a788250a06)) (q (w 0x1f2c353881f02e2 0x1174240803d06e2 0xb5462c43379046 0x1eac563810b0717) (w 0xf46828d0d05ca 0x140c39689330902 0x1f2c353881f02e2 0x13ec412837108ba)))) (q (q (q (w 0x13ec412864d066e 0x139c3c44171866e 0x208c2848dc885cb 0xcde24081711052) (w 0x109c1fb8bd90085 0x207c49781690ea6 0x135401e8d05003e 0xe5457087ab1066)) (q (w 0x1f2c22e8823147a 0x5c441484f309aa 0x29aa0b4c3370902 0x20a42798169063e) (w 0x1c3c240882302e2 0x102c05582ba82d3 0x237c68c85771956 0x28f416b81211b1e))) (q (q (w 0x208c27984eb006a 0x2ae319883502d2 0xfba0b4cc390075 0xc840ba847914c2) (w 0x5c633585ed0722 0x5ac18fc4e10f95 0x5ac26a882882d7 0xb94414416b8f56)) (q (w 0xb96411815902aa 0x24c20b5c31f02d6 0x544618881f05ba 0x1f2a18fc82309ce) (w 0x1f2a172c31f05ca 0xc7e17287ab02a6 0x2e9416e832b0cb5 0x574414881f09e6))))))) (q (q (q (w 0xb943d5831f02be 0xb960b581511046 0x13cc57080fb19bd 0x1eac4148bd305f2) (w 0x10240ad816305ba 0x1e240b581511046 0xe3c40f40fb85ca 0x5bc0b687ab1052)) (q (w 0x1e2407d87cb02ce 0x13cc0c340fb85ca 0x5543d588290f12 0x1f2c411815302b2) (w 0x1f2c0ac882882cf 0x5b6411855882d7 0x54441188d50b09 0x54c3d581550f12))) (w 0x5543c48167053a 0x5ac41181530f56 0xb3c7cb02a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,436943164614871020000458168260601449807901),(1,123160269013145),(13,74962256289212361784475745),(14,74960485185570016083058752),(15,139102583791803),(22,123705259122711),(23,2039994),(26,122058274218099),(28,114908629901446),(29,1425454),(30,14362787926),(31,139104395952245),(33,123709823795354),(35,999917328266371207),(37,255044967790932804960025493521),(38,1013409981917487127),(40,1062971571810459787),(42,123709487775768),(47,4206235996808101986331),(48,8264983604474263158880),(54,103371644007166285533864018),(57,16711999602),(59,14362820694),(60,1013428126544494616),(62,1121528813870055600),(64,139103322128538),(65,16980385987),(69,8892118859784725340299),(70,139103389048946),(72,86448526675474819022266387),(73,68010268644552503817937049),(74,130857454559334),(75,68623707732133345900019043124610875426),(76,34456821090471478885957638),(77,2028471242300489109506482273075206),(78,1581239),(79,596759038323855101889428586641),(82,127005874454574),(85,1013429225384730678),(86,64383048328715367900954771),(87,1121496924475826326),(89,113261979107375),(91,65289853400915678606860424),(92,1139542112129786043),(95,9335174016915689980018),(96,123615100178949695544115210),(102,911198830801286066893874798640),(103,869295894897565841),(106,826974172819597133426425659462),(111,68311208714765065155330182),(116,1139547609016713330),(117,15101214925),(119,134155586707570),(122,12618117929805699014681),(123,12618009843414642122777),(124,138554572750960),(125,139100435169313),(126,122610379088057),(127,9335119975917305544851),(128,972865490711134344),(129,1860019085119848470),(130,9335065933272942092441),(131,7600923335263932358715),(139,188022327369750),(143,1121514514984001650),(149,56219515116004346255835161),(152,1040432681274695794),(153,5800932572260242318584918550134790),(154,9335169526510336524440),(155,139103389335757),(156,14362001441),(157,279805582297415733729571758112),(158,71939609491595438203388057),(161,2332724718724998253256490438705158),(163,12618090908758831423510),(179,100066027552801),(180,113261912899638),(182,8302034732352401449014),(184,76472675626406560178651250),(185,7600927850414002298927),(186,990910679707304050),(187,9335174016365330169934),(189,8302030246898474434674),(191,9150449851753615007760),(195,8302034753245873905809),(198,100615582826610),(200,75264635291046463315312792),(202,1342104577746755594),(203,2028404386284037923462673126735878),(205,1819509227992186914),(207,138550948626460),(208,131955220676655),(210,626472622171585114112280559810),(211,8523269556599998529674),(212,10846928735012546469894),(213,9335065933273478987933),(217,7627097171416228316218063256559649),(218,390660774542806199975480254115423709274138),(219,132503701938321),(220,1445774783236685846),(222,8302034751046850977937),(223,6862796847897752903769),(224,1843375),(225,14430134386),(226,931039717331005828323848421448),(229,8892344075502973329561),(230,7302553929377092452842147573727270),(231,72846304004942242298478706),(235,8892330556458492444810),(236,411077715929231052346814897223242673700870),(237,1139547609688113266),(239,29233222134314316329596799643072931738253458063370),(240,1612416770911297606),(241,1004408280489803840),(243,127006881923186),(245,1139514622124163105),(246,9335174004269427056793),(247,1013416581739798685),(249,139104060137642),(254,138552291049550),(258,7674566196924947456136),(260,34155991763778151293124625),(268,1117023007769780336),(269,72542633510316360774811784),(270,8486470661086043594866),(274,1013416581336924317),(276,1378164161762451474),(277,6957173539756478022558477596229657),(279,8302007728897048912017),(280,12282388594),(282,12550824050),(283,12013690994),(284,1076463127560872050),(285,102816619585650),(286,100617327632498),(287,15168037003),(297,1013416581672435745),(298,5030631862445970836595770831593519),(301,139104932872306),(302,1139543212044017839),(306,1013431975908999325),(307,1080966727188471920),(308,9150449853955188408377),(309,75263934305749616066535569),(310,102816686727334),(312,1013430876330262673),(319,138550948839478),(321,122105197422657603369189401),(324,1139535515060101308),(325,1116992773347090489),(326,7784922363703542890518),(329,122058341539954),(330,138550948593688),(333,16712114290),(335,8302034750497094869137),(337,1008889883777048600),(342,9335070436872905252978),(344,124259243802738),(345,123160268767328),(346,1008924524231794712),(347,106665514074145),(353,864793393506025505),(356,123617277192009961460531234),(357,139101174456495),(367,13087760559),(368,12886179873),(371,9335137990867450216649),(375,6936818045460558168178),(376,842273745968218226),(377,16617317571326146981868880368027017243),(378,824242854582894678),(388,292766964819116057),(390,299616552525263421529146122272),(393,56826809229925415560501065160197292042),(395,139104597319885),(396,8117540287062387802246),(402,3579060206902842753046),(403,9187347839653445312657),(406,549706433878633453079281008662),(407,83572547919905),(408,463044887513605116125365338137),(409,1040449725516693654),(412,571995401502796126497476567174),(414,8781690634858376061063),(416,1116998270905163831),(417,122608969900166),(418,69521425950599287017750662),(419,1035945575462789254),(420,1035945575865442438),(423,16711688352),(424,16980549746),(425,134155586650226),(426,136128400686889749762659555718424179056646),(427,71939646596776410226499790),(430,134155586912370),(431,134154512908402),(434,107212853870625),(435,114912723812467),(436,1099002567986659442),(439,181424519471114),(441,69521425955105635693109454),(444,113262180851790),(445,7084252366119948566561),(449,5111736734804834589138226594373714),(451,37480722248666069009236002),(452,4612122915974116999197),(453,139100771704986),(454,15504007282),(455,139103321989273),(459,118761685827698),(464,7674534665130150518817),(465,9298240007915624022157),(468,15237537589268316872726),(470,72845971941027068830597314),(471,7158178972145177116786),(472,1085495067438227601),(473,139104395690160),(474,124808731189362),(475,31435871731116144759070767),(478,134705409843314),(482,1080987069696835665),(483,8486502191235264069766),(485,927844337978490958),(486,2039867),(487,68010268698597348613554329),(489,8265082711157211136016),(491,1139543210903331010),(493,139104933027954),(496,1085491219483205826),(497,8302003221998886633617),(498,710614156725252678529719926816),(499,139104664330354),(500,8356949515742184425547256006180889),(501,871582329921136333856434470944),(504,67708037221176793499828338),(506,4868347819558284353864306998378522),(509,155185875094005305429377127046687840534551),(510,927847086555775009),(511,1522279351851835410),(513,968391028141899890),(515,14295916658),(516,864791193677381665),(519,16980345011),(520,14161174642),(521,136905641074802),(526,118211057238130),(527,15436898419),(528,1017935575871864946),(529,123158188490785),(530,15168323698),(533,69520134534379144305754226),(537,279803768576604373966018437152),(539,136903292018802),(540,614086269754220192650973413528),(548,1080949679992610849),(549,130856984895693),(550,113643491678320666228826199),(551,19647258394225192691089440),(553,8523395679932774531207),(560,1441253589946695712),(561,106115490013344),(565,1139540463198052466),(566,76473561187231630662017200),(567,127558852591730),(568,123314123386405014953541657),(570,139104060350578),(573,1121515618656944322),(581,9150512907648506642489),(582,129757875880050),(583,16980345017),(584,54102640426966649061769245),(586,136902151200928),(590,1139532765274267763),(592,1139532765609566362),(593,614085967522769794793001386134),(600,1022573837773095336522956595222),(607,13893124250),(614,549706435059391727324541722682),(615,307039356319737415769300418588),(617,136903694671986),(621,6752228993240006836360),(625,999910180501217394),(626,68010268680575800996765841),(627,1139534413803233425),(631,13087752307),(638,1040450824625995890),(640,127003996086386),(645,11806461178467179749408),(646,66498631664601462463430801),(647,121509458231453),(654,23757471843),(655,9150666051477522923634),(656,7969961827575354515570),(657,124804368777350),(658,206716307021912),(659,8302034738949739716753),(660,972895730905194610),(667,128107534303346),(669,139104932765884),(671,1540297598853333017),(672,74962256325246109491781767),(673,127008157376626),(674,1071983718196101225),(675,1139527816330846322),(678,999920074092601458),(679,119310904819906),(680,15168364658),(683,58639802121807688792850546),(684,1013431974969417873),(685,138548666589208),(686,106115422830706),(691,1080969473349779489),(692,74962293218737005958660296),(696,9298240004067467804786),(700,7084207325725359611937),(701,12987052816778924843040),(705,8892402627796626956433),(707,72846082666519258004062241),(708,76472749363838310507823218),(710,7859245327188245930098),(711,1139534415682797776),(712,139104395927753),(713,69823472933556408431427698),(714,1139528917520498842),(718,136903694426226),(719,8486466157489234174016),(727,124257230536818),(729,14430101679),(731,7627032798534148470356282938957846),(732,118761685311602),(733,12618117935304398225478),(736,9150666051479267958950),(739,16980476089),(740,134155586953330),(742,9150404801458388541468),(745,8855301948774091194429),(746,842274297670066290),(749,93696068076206599713513494),(750,1116976278525190177),(752,1085491218274844825),(753,1597554),(754,1098993770350174322),(755,136903292051570),(756,118208976740466),(757,9335174027360043810930),(758,118211527385202),(759,118207835979890),(760,129755929460851),(761,1695945),(763,299615645498780756036223762457),(764,130875001411683892525989920),(765,16980345037),(766,999917329071677587),(767,139103724560498),(768,139103389016178),(769,139104932913266),(770,127007150391410),(771,15168151666),(772,134155922456690),(773,16912957555),(774,122607359017039),(776,69521536631061529849512050),(777,139104060408021),(778,124257096065138),(780,9150593984536695955545),(781,8191318250110523105395),(782,124255217016946),(786,8855365002462174257199),(788,136904768446639),(790,113950039937079084080103456),(792,1288077326546059289),(796,224308694499386),(798,309521583996816496009782427728),(804,76169927396920719559073873),(805,13893156945),(806,1425487),(807,950343094393421938),(808,4464630027627306311705),(809,12550750362),(810,138550948528144),(819,14351864145614343323654),(820,71939572769261121202372742),(821,120960709116018),(822,163425615864559321056148537350),(823,1747451633954258978),(824,14942159955973048975366),(825,15089733908562725388294),(826,123159127916640),(827,3449143),(828,1445717610041507888),(829,3514655),(830,103366643630194),(831,1121528813870317682),(832,4543789635498434097596882393235481),(833,8523368657785053610098),(834,124259780747378),(835,3449113),(836,3514649),(837,3547417),(838,113643491624268673533354039),(839,1139547059998621724),(840,123709890707571),(841,127558852329586),(842,14094409842),(843,138552291049616),(844,3383583),(845,1099002568859426930),(848,9150593972441799458873),(849,15168299178),(850,9298194954326089850951),(852,217711624732730),(853,1860035030454779974),(854,1004405532986228875),(855,122060556329107),(856,1139547611030405303),(858,1346631267118284834),(859,299615645461932311582263738393),(860,1080966725309087856),(861,139102516559986),(862,3481903),(863,292764215570382873),(864,3547439),(865,1139540461721452699),(866,12550856861),(868,14899863753),(869,1589801458478759958),(870,2548015),(871,139102986444914),(873,3547447),(874,7140032177226189398194071995605024),(875,8486502173637977514081),(876,139102986150002),(877,118208037216370),(878,13872496542762075086873),(879,12618469216075332902937),(881,102816619257970),(885,3547457),(886,999917878961684594),(887,8855446079355061403737),(888,849264650346164774728439889952),(889,139104060145778),(890,14942313105852063088706),(891,15052993570294320398402),(892,3252579),(893,15503868018),(894,124258706997422),(897,80273610948675),(898,1135033562888102063),(900,8302034753247283642521),(901,3514703),(905,11437274089914821189654),(906,138553364955322),(908,123709354033359),(910,16175087821),(911,139101174210705),(916,9335151509363584729282),(917,11745411211),(919,16175079631),(923,119311240405195),(924,12618036865563303231567),(930,12550791334),(931,1013430876330533009),(932,3579082725447983906838),(937,710654055225011278907630157849),(938,1949911),(946,1080944184179867760),(952,1116972981198831736),(953,657604719695413264),(954,16912957541),(955,7627097208897392872371151748735037),(956,11806208973589243494429),(957,102816283836495),(963,10588976087196683132960),(970,1085497817961980074),(989,122060287959235),(996,1135039062660833455),(1006,8855365002463449587776),(1015,1035946125621125267),(1025,8302003221452083970208),(1031,9298086840439994327101),(1032,36574286124867380446691360),(1033,1139543212849643727),(1034,15089945614032249954338),(1036,122060556353675),(1037,8597196170325365694617),(1043,1040445325121503367),(1055,7674750846158937096327),(1080,12550758479),(1101,106390084357094681826557981),(1126,129755929600175),(1127,1974487),(1128,1139516820946133137),(1129,12322934001327489499206),(1130,121510599205058),(1131,4464359791306953932825),(1132,1139543212379734217),(1134,3383655),(1135,1139534415347245250),(1136,2398342472748729868310),(1137,2398346976348357214230),(1138,8191349782456284356758),(1139,9150621011627119288416),(1140,4464580488031405129753),(1141,9150666047626010296409),(1142,122059683897489),(1144,122607359049807),(1145,3449209),(1146,3088705),(1147,8523400165938068603033),(1148,7600743172038122463310),(1151,977399330331181209),(1152,3383599),(1153,1860102650487038022),(1155,7464553199813961816979552584138841),(1156,36574286124865180886564896),(1157,1585320401054597185),(1158,13872496542763753201752),(1159,2892063),(1160,4612122915974116933661),(1161,113259898593304),(1162,121510599155912),(1163,62871669612204502599942280),(1164,13208332681419566997542),(1165,3481959),(1166,14765670607),(1168,1950157048700657686),(1170,8781650096414415995015),(1171,113262583087151),(1173,34156139369251542462447686),(1174,954878033860771985),(1175,1116998272919207993),(1176,106115489857689),(1177,3547423),(1178,132502896558225),(1179,11142297321521979711530),(1180,828762948495417479),(1181,1139516821147484313),(1183,11806425149669892284448),(1185,124258371461295),(1186,123158188392481),(1188,1396146124410372123),(1189,999917328803635350),(1190,1135039062660997324),(1191,2629947),(1192,139104396050640),(1193,111610899841052),(1195,1013430875457847450),(1197,1139543212849643722),(1198,1121530463808848073),(1199,8301904116418536398876),(1200,3514721),(1203,3481935),(1204,547234786147519752868272906376),(1205,1139543210836107409),(1206,106663165255814),(1207,106115422896285),(1208,1134987379708313724),(1209,864771402066083904),(1210,1008886590141939808),(1211,837749804301860922),(1212,1013431426220679362),(1213,9335065925025665384601),(1214,1121520017039089872),(1215,1013426478418354370),(1216,122058878435484),(1217,14899970243),(1218,3383607),(1220,1445703312900284454),(1222,26297162157928486757777430),(1223,2066283055127843782678),(1224,76472860102856146064785568),(1225,3449175),(1226,2810143),(1227,1292581477405999126),(1228,3383639),(1229,18438295717155610491568150),(1231,103367622153040725921095702),(1232,819735405792378934),(1233,26599578134329822517215302),(1234,999920077314154653),(1236,139103053611202),(1237,9150593984536427307062),(1238,2892119),(1243,1139516821147631770),(1244,76472823231884896062619681),(1245,29319845722916825407553568),(1246,105563586428961),(1247,122060220686486),(1248,127008023109834),(1253,3383631),(1254,123155504037921),(1255,9298280537558256320614),(1257,14351864157160289263626),(1258,2941271),(1260,1044962119425318983),(1262,105563586494497),(1265,130857387450534),(1266,13208413754460270542886),(1268,1135012669683630113),(1269,927821796849270862),(1270,71938244446040934287818886),(1271,968389382498336903),(1272,9150670558927857172656),(1273,1035930179346415643),(1275,842274297670213779),(1277,3481969),(1278,9150548933144977547322),(1279,4827785482278861670450123669446678),(1281,12550873242),(1282,11437526291493953937430),(1283,8781650099713622016207),(1284,1693488165703065656),(1285,13872496542762679066649),(1286,1116976274834137143),(1287,12282282134),(1288,9335119975917305544858),(1289,1085484072456282306),(1291,13208332681418425950255),(1292,1400676665629884454),(1294,1695942),(1295,596759038729692485308101558416),(1296,13872496541113814548536),(1299,107215268880409),(1300,139104597450972),(1301,9335052415876587913410),(1302,999917328333758611),(1304,19647258430258388293386262),(1305,309519165997517732023195992098),(1306,12282175635),(1307,1288077326143430681),(1308,1139547061072363632),(1309,105562780590144),(1310,16980476124),(1311,139096073543773),(1312,1085497268072161446),(1313,14899765402),(1314,1396163716999209010),(1316,1085485721589465289),(1318,13208413754460270772294),(1319,7674768860558251925640),(1321,3449191),(1322,12953297049),(1323,1013431426757615810),(1324,999917328870465671),(1325,8191349782456284315798),(1328,1139543211440177346),(1330,1013429227600052418),(1331,931005871429744064899861381174),(1333,1121520016837673154),(1334,123709890822338),(1337,8781650092566124912779),(1341,122059885076619),(1343,8302034751047320739985),(1345,9187523495984113320089),(1346,12953452704),(1347,34156139369260889183739936),(1350,16980517069),(1351,127005405601927),(1352,16443203754),(1354,1013431976446238880),(1356,139103322112160),(1357,1013431976714641568),(1359,138552290541615),(1361,3023201),(1363,139103120760986),(1364,1396163716999208998),(1366,13960339654),(1367,12986944727638752886809),(1368,139104597319868),(1369,999917328870744214),(1370,100065222246447),(1371,100067236249654),(1372,927847086018904097),(1373,1139543209896534199),(1374,3247018815222586753046),(1375,1292586425544015904),(1377,122059885224090),(1378,851278746333962378),(1379,1288077324331466777),(1380,16174915754),(1382,8302034753246612430993),(1383,29319661151888348744646694),(1385,139104932823256),(1387,123158188458017),(1389,29319698144468883111936022),(1390,8265145753304180457519),(1391,139104597409985),(1392,1013429226861772953),(1394,3579064711049474424854),(1395,1288061931168702486),(1396,1085494517279613073),(1397,85772108693537),(1398,1049460773398061206),(1399,139104194674893),(1400,34156139369260888915304480),(1401,12987052816778589241376),(1402,65289927079803932852248712),(1403,139104395796656),(1404,56831271429370115310145690368423247906),(1406,29319698112943136233275424),(1407,1544765462205054998),(1408,106115422945440),(1410,2066283061724913549334),(1412,7453250304037310570635),(1415,13873054991865252077593),(1417,1974494),(1418,91281500304216125042147366),(1419,3247018808625516986390),(1420,3247018808627060539418),(1421,12987052816778052313120),(1423,130881457249631660283265046),(1424,13023667059206975127574),(1427,36573843362462369485094944),(1428,436896997308579865),(1431,3514711),(1432,100949475365906288218857546),(1434,106114684551321),(1435,36574286156395326617550880),(1436,1121515617918664857),(1438,999917878962176135),(1443,122059751022794),(1444,70428415494743934782554318),(1448,136353267449976),(1450,116561857282242),(1451,122060556353741),(1453,1892574),(1455,14094557338),(1456,1288077325875019802),(1458,4464548965583463874585),(1465,1892567),(1467,873796744135131270),(1468,5608458770086332391440),(1469,9335052415876789240002),(1471,15973671119),(1472,96718677800160054364004384),(1474,1139540462862344349),(1477,9150670557827942711496),(1478,999914579554689163),(1479,34155991763778151360233489),(1480,436896997980028953),(1481,13826023471),(1483,139103389196443),(1484,16175128798),(1487,36574286124867380379582496),(1489,1013431975908974737),(1492,299615645461891771489036132384),(1493,4888650045273050160963861810184224),(1494,96722588789153246367678496),(1495,139104932823227),(1499,1139543212044009646),(1501,8523395679382683443335),(1503,15827815375333176762400),(1504,130857051963501),(1506,139104932790456),(1508,16913031354),(1509,710654055225011279457386168352),(1510,849303339624973870246088081440),(1513,123709823844512),(1515,113262181335098),(1517,15101255855),(1518,102814672609341),(1519,1121530462198112440),(1520,8892402627248079315142),(1521,37783396393906147640672288),(1522,1085473625686147217),(1523,1085498367919333575),(1524,8855473083357954695207),(1525,8892402627796627103889),(1526,1135030261869674529),(1530,2028448958170856153064497570004998),(1531,1504253408134668358),(1532,7261830577983853547571568783458310),(1533,8296332496021207130562548075782162),(1534,15054083459546891345990),(1536,16980517084),(1537,14966702233),(1539,132504238899374),(1540,129757540212911),(1541,139101174431904),(1542,116009685147786),(1543,1085473625417654417),(1545,923349534779777160),(1547,139104597278907),(1551,8154397742012795330696),(1552,1288059731944095769),(1553,299610809352780439751368302624),(1554,8892168410377218547770),(1556,11806758476516061282336),(1557,102816284008602),(1559,8302034753247350628509),(1560,1008906376451637281),(1561,122060556165259),(1562,132505044361386),(1564,113261911916591),(1565,102265051635847),(1566,100067235717174),(1567,8191345276106266869906),(1568,15089733922307694616582),(1569,139104932954299),(1570,1071981519508463782),(1571,1013431425616593053),(1573,100065222451254),(1575,123155772538913),(1576,1818703),(1577,113261912653878),(1578,9150422813657874776121),(1579,9150666030035837517881),(1582,8782872670736649928469865226829846),(1583,1544788004408262721),(1584,122060556288147),(1585,1085498363825406097),(1586,102816619511958),(1588,106115221422237),(1589,1704143),(1595,4827763193918320661489088323436598),(1596,13245271208861257801798),(1597,12550791322),(1599,9335052415876453646490),(1600,4827785482278861670450123736801302),(1601,8265082710607321956496),(1602,41210936217157393979016444960349552672),(1606,132502963740842),(1607,1040432681274695830),(1608,64684099083895969310842941),(1611,1292580927314640918),(1612,1823994136123162642),(1617,12550873263),(1619,8486511180284925698087),(1622,557140121215843507535409840285),(1623,4169256924873861939225),(1624,11812593834),(1626,102264245706810),(1627,113262181089338),(1628,13825605679),(1629,41210936217151951820151936521968410656),(1630,117657945956491),(1631,1540279456911474743),(1633,207),(1635,927843788289327131),(1636,1080966175620202523),(1638,138553499009120),(1639,12987070831177165439005),(1641,869298093987987609),(1644,12986944724889504055321),(1645,65289410570967669760229511),(1649,12986944725439192760337),(1654,11806758423739503149088),(1655,102816082485383),(1656,12550619182),(1657,67103352950441142543122578),(1659,1013426478418247825),(1661,123158255501345),(1664,12987016787981905813536),(1665,13577348635934797389872),(1666,102266796138550),(1667,65289410557456870878118033),(1669,873798944769122442),(1670,139101979762863),(1671,72846082666534655126831298),(1673,8855473096552094556231),(1674,139104597450940),(1675,1085484072456175761),(1676,999920077649698973),(1682,9150548930945954291766),(1684,11812593803),(1685,1117015863091470423),(1686,105565599457344),(1687,1080981022584717456),(1688,1117015867252736089),(1689,7896134288640320413774),(1693,1818799),(1694,130853696299147),(1696,103366643630227),(1697,122056126210131),(1698,16443203759),(1699,1013416579524960410),(1700,557140121178954527386537312416),(1701,139104395927746),(1702,105565599539264),(1703,12987016787981637378080),(1706,1932097572630626336),(1708,139101174431920),(1710,9298086833846011830353),(1711,7600761199081552486428),(1713,130853696299047),(1715,9298194954321929101383),(1716,74962293209700666021634215),(1717,9298276032309361516649),(1718,123155772473377),(1719,1071986468854382766),(1724,819740354534367366),(1728,13872496542763753201720),(1729,15101190319),(1730,12550799535),(1731,9150404794861318774800),(1734,15089733908563463725062),(1735,999920077112828061),(1736,1914091971019407408),(1740,102816686727318),(1741,842274297670328455),(1744,65289410679054060817121415),(1746,1040432681274720431),(1747,869297544768987281),(1750,1040454121281675399),(1752,8486430115490425069607),(1757,837749804301860979),(1758,122060287795286),(1759,139104396001450),(1760,16175169731),(1763,963872585039691799),(1764,117659959230487),(1765,1121515067021918378),(1766,9150620988537844391975),(1771,123159127523375),(1772,11806425149670160719904),(1773,1441187618913443865),(1774,134703195054263),(1775,12550619215),(1776,102266259505210),(1777,16980074653),(1779,1035911484024561697),(1780,1139532765072941213),(1785,9150688561780017922200),(1787,1695825),(1788,139100771704989),(1789,130857722790027),(1790,122059616632890),(1791,927821796849270831),(1793,123157785501792),(1794,13208337187768711438383),(1795,127006143865007),(1799,1121530462734844057),(1801,139104395854000),(1805,5608458783280471924752),(1807,13577312602188029632529),(1808,1396207697397170198),(1810,16175055023),(1811,8892344075504718160017),(1813,15906496717),(1814,238054669549590),(1815,123314123386407213708361757),(1816,837755299107913761),(1818,16980517049),(1819,102816619552907),(1821,16980517089),(1822,16980516957),(1825,102816619372694),(1826,931005871798895159290219675704),(1828,113262180384815),(1831,138552291049519),(1832,1085473625686122641),(1833,138555109621880),(1834,9298122867041077305433),(1835,11677589521),(1837,1288082823701569558),(1839,138548129792079),(1850,871584748658467005220858331168),(1851,9298275991627162722397),(1855,122609371627598),(1857,708163969013839111175342243872),(1860,9298086840441269624910),(1861,126457662455855),(1863,113262180851759),(1865,927843788289073179),(1866,1695815),(1872,102264246001680),(1873,138552827338838),(1877,102264782872600),(1883,1134992876326101017),(1884,1080949682677350433),(1886,188030850195478),(1889,8265105217604838694970),(1893,1035913683047555097),(1896,136351925117048),(1897,138553901662310),(1898,9298167937122211668057),(1900,138554572169328),(1901,138555109081203),(1905,126453501706319),(1908,130856783569091),(1909,126456320385126),(1910,131953878524016),(1912,9150666047630171045977),(1913,136351925076083),(1915,9150593984536695742522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577069 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae57089690a31 0x59c6188a55103d 0xa76618881e82df 0x21c02c816b02dd) (w 0x21e0b381511046 0x54461882fd103d 0x2dc67b416b80fe 0x208c1ce816b15c2)) (q (w 0xa7205bc16702a2 0x2354286816b85b2 0x59c0a888230212 0x2dc0428527016a) (w 0x59c0a88823010e 0x207c2938c30810b 0x2140b388230532 0x5b40b58166810b))) (q (q (w 0xdc2878166810f 0x59a05bc823010a 0x1ec6694109816a 0x207c08480b70296) (w 0x2140b680871862 0x31a2042c16702a2 0x102414c816702a2 0x13cc0b74085810a)) (q (w 0x57440f4085810a 0x9fa043c0850f56 0x3ec411808703de 0x57c414408782ce) (w 0x21604380850f56 0x21e40f892f03bd 0x346205bc18109c9 0x2dc67b842911aa)))) (q (q (q (w 0x299a07dc82309e6 0x207c49782e911ea 0x151c15f82dd0a86 0x33dc41780fb04fe) (w 0x149c692808507da 0x2ac14f818104d6 0x99441184f3016e 0x30ba055c18109e6)) (q (w 0x200a07dc1831a92 0x3ec62384e907aa 0x32b45e940fb8306 0x4141cd865c8213) (w 0x2ada082c4f305ae 0x2ac62980ab1b06 0x52e1c687c88157 0x11420b3c2cf0cf9))) (q (q (w 0x2f9c5f0416b89f2 0x5be16d8d1482db 0x24006857910dd 0x85c59a8c4e84cb) (w 0xa760a884231ada 0xb964ba81630ee5 0xbe214ec4e10539 0x1354627424b8496)) (q (w 0x18dc3e642fd89c2 0x24ec0ac8e02863f 0x54449d831f02a2 0xc7e17e84d50846) (w 0x19e2195c0811371 0x172219bcdd9040e 0x2934486851b0bea 0xe5c3418323105a))))) (q (q (q (q (w 0x162c34a865886e3 0x152c4868af10bea 0x13f42a7882d104a 0x70c173882f06e2) (w 0x208c4d484d909ba 0x1c94479872111ba 0x20cc04284c30a06 0x25c20d873886e3)) (q (w 0x17ba1c8c9990782 0xac6158861d0146 0x19ac1bb8cef02d1 0x5a63a28168872b) (w 0x70c52c839513de 0x2e2c417439589f2 0x11ec57e83b90782 0x18441ba85731052))) (q (q (w 0xc8c19a833f104a 0x208c042845b13de 0xdb42a881c309f2 0xe6e2dc845d0cd6) (w 0x353c4178a6104fd 0x208c1bb8375104a 0x20a42dc845d0cd6 0x1c840038c3f0156)) (q (w 0x2141ca814f0d32 0x12ec085839b0176 0x2d521cac4f90386 0x1bb41af83590862) (w 0x268405080a708b6 0x19ac25d804f072a 0x13e0e184f91046 0x4942918a5902d1)))) (q (q (q (w 0x245420e827f09c6 0x15440e184f91352 0x13c20b4c823009e 0x20a4217812906e2) (w 0x121422e882314ae 0x13e402781690636 0x13f431e882c8253 0x4a43e584e1106a)) (q (w 0x295c41483c10986 0xc6c22e88251046 0x5a42428833009e 0x20a41b8827e8253) (w 0x121422e882314ae 0x5a627c804f02d2 0x21a094c129105d 0x194020878917d6))) (q (q (w 0x23fc05d87ab029e 0xe4c29b85ef08f6 0x20843f4882b095e 0x1a2c49986eb11aa) (w 0x295c41485030e5a 0x130c22e80851046 0x4a42d08825009e 0x30e46318800810f)) (q (w 0x148c0328a590f12 0x5a404384e3171a 0x13e441281290b42 0x281a043c5510386) (w 0x13c41188d509f2 0x21e04385ab010e 0x42c63b83b90e91 0x29b44148b5f0b56)))))) (q (q (q (q (q (w 0x70c41180850a52 0x2ec2dc804f0986 0x4a627c80870dda 0x13544a883eb1051) (w 0x1a643908635106a 0x1b6c40e87cb15ce 0x21405089a114f6 0x2ec2dc804f0986)) (q (w 0xdcc5a488250dda 0x21c0948551071a 0x11c20b4c1c309f2 0xeec038806b0ce6) (w 0x259c39083ab0a06 0x9fa18dc69f0d32 0x207457387cb09c2 0xc6c03a88010aae))) (q (q (w 0x21441087e91056 0x2ec191804f0986 0xdb40948397104a 0x148c06c87ab011e) (w 0x5a420e837d0aa2 0x16e427c86ed1046 0x155c13f431b810e 0x20a426a80751002)) (q (w 0x5a420e837d0636 0x21c2dc804f1046 0x312a027c129104a 0x26aa043c8230ab2) (w 0x1fa41fd8129805e 0x13c01e80851042 0x1aaa0b4c3c109fe 0x340412d87211356)))) (q (q (q (w 0xc441c0857107fe 0x1c04388836f06fe 0x234c5fd836d008a 0xf404288210fd2) (w 0xf042da84ff009e 0x4a46a74045871a 0x20b402289cb0e42 0x13fc027808502d2)) (q (w 0x32c0688bf4808b 0xc8446c88348253 0xee40948415098a 0x15ec58d8507070a) (w 0x21441087e91056 0x1c74027803d1046 0x5b41904129871a 0xe3438e859708ea))) (q (q (w 0x11041fb842482d3 0x26ac09487211332 0xe340e7867f1066 0xe94027803d1046) (w 0x16444ae412989fe 0x5b62cb85eb07b6 0x384c3c482151879 0x26ac1fd83b90786)) (q (w 0x4a4416827f02da 0x1fa427f8045105e 0x32c41180851042 0x21a022c04f007a) (w 0x3724022882909e6 0x135440d4045809e 0x90c330408789e6 0x123430483530956))))) (q (q (q (q (w 0x2bc459b858b0bea 0x147c04388290782 0x20bc13f86031066 0xe3421f8dc9010a) (w 0xca4416846f0a92 0x114191804f007a 0xc842038424810f 0x11bc043871d0abe)) (q (w 0xc8c194882d071a 0x13c01e8823008a 0xc542b58094808b 0x34cc44440878cc6) (w 0x4a656e80a4812b 0xcf20e7cb790f2d 0x7740ca42438b62 0xbee16782fa832b))) (q (q (w 0x2e8a188c08309cd 0x15e44ba431589e6 0xcf628b8ad68637 0x110a1acced51195) (w 0x57c3d6436f98be 0x2634110835286e3 0xdce0ce83230a7a 0xe8a1bfc9e51095)) (q (w 0x11ec67940498092 0xe4e0638a048703 0x23821cac221136d 0x3ca1cbc15701a6) (w 0xd561c280f106aa 0xe6e1488d9b04d9 0xe7643480d31d79 0x1ec21d1c25106bd)))) (q (q (q (w 0x5940af884f14aa 0x1e3c16c8e5087ab 0xfae27d886500ca 0x26641f7c4f91d79) (w 0xffe0618ddb0dc2 0xafc16283b31105 0x8546c2883907fe 0x13ec43280650f1e)) (q (w 0x1e3a1ffc3eb109e 0x512204c21500ca 0x1c0c058850f0236 0x74c0d8817915d2) (w 0x19447881f70f1e 0x21942d182ff0812 0x5161ff87b109f6 0x854285807d10fd))) (q (q (w 0x1c6c3c786eb0492 0x21a4069811700ca 0x213c0a282bf09f2 0x13ec43283d507d6) (w 0x361441c407d90da 0x1e3c499821515ce 0x34c08b80650e36 0x45c27c8868822f)) (q (w 0x219403e87d102b2 0x201a03ec86d09f6 0x219403e811780ea 0xeca03ec4f309f6) (w 0xbb428581fb057e 0x1f45ad414584fa 0xf5603a886480fb 0x220a1f5c3d718d5))))))) (q (q (q (q (q (q (w 0x292428743ff8c66 0x10260e18377123a 0x7ec10982ed109d 0x18841dc85490ba2) (w 0x1bac39087670a0e 0x119c220871b1332 0x284a205c3050602 0xddc63586690b1a)) (q (w 0x168417f874509f6 0x1c6c3698aa9033a 0x21a403e80d31d7a 0x15242c1878e8837) (w 0xeac29780650772 0x3af438b89671236 0xc1c181830101a6 0x109e03e887310d2))) (q (q (w 0x254441c86351105 0x6741dc85490e8a 0x246c1d585350a5e 0xc0c180871712ce) (w 0x109c432442f860e 0x389220dc5a10836 0x2ec3a4443b89f2 0x28452d443f91ca)) (q (w 0x247453981d7024e 0x13e42d0840916be 0xbc43f44098386 0x16843aa841a8883) (w 0xffa228c6370837 0x107c228883904ba 0x1e3a1ffc07d0836 0xeac43283df00c6)))) (q (q (q (w 0xf7e18183010772 0xf7c20dcc6b07a9 0xc1c29a873d0e16 0xffc40381a30602) (w 0x31aa1ffc07d10e6 0x14d439e870b07be 0x21cc18383010346 0xbfc54143df80fa)) (q (w 0x18aa228c1d1186a 0x3024190841f0826 0x11440e887950ac6 0x9ec43f87b11672) (w 0x3614109884f04fa 0xf7c40381d1186a 0xffc13b807d05fe 0x21fc54187b087bf))) (q (q (w 0x1664427827d04f6 0xbfc2e885cb0426 0x104e1ff82770b42 0x1ec470783c310d9) (w 0x9ec54883ab10fe 0x213c3c7870b04fa 0x14bc10982150e7a 0xc0c1808549191a)) (q (w 0x1f44398277060e 0x10ec75e445183a2 0x1c1c529853504b2 0x114420983b90756) (w 0xc1c1818301085e 0x45c03e887307fe 0x219212cc3df10ca 0x9f422043df9986))))) (q (q (q (q (w 0xf7c3aa84268827 0x25ac3c744278b42 0xc041d583b900ce 0x2f9c2b440678606) (w 0x21941eb8377075a 0x11d43d88c0300ce 0x21fc44182810b2e 0x18dc0178635109e)) (q (w 0x14d439e870b0826 0x20e421388070346 0xbfc18083ff04b2 0x168403e8873060e) (w 0x21b427387b080cf 0x5940ae807d8f1e 0xf5212cc2ff02c2 0xffe403866509f6))) (q (q (w 0xffc40385ab07a9 0xffe3aa801e87ab 0xddc4a68e2b0b01 0xc1418085ba8827) (w 0xddc3648a2a884f 0x16cc1ea443b8386 0x29344ea839c88a3 0xc1c180802f10fe)) (q (w 0xba237c06710ee 0x14d443f819d0e8a 0xe7438b891b149a 0xf54183830108a2) (w 0x1146033887710e6 0x3ac26a8a6502e9 0x70c38588d310da 0x220c526846f0e7a)))) (q (q (q (w 0x18dc017863510fe 0xbfc18183011072 0x19c43b8873060e 0xf52237c45110ca) (w 0x16b43aa447197b6 0x12063a283d488f3 0x1c1c5298535033a 0xc04238886d11a6)) (q (w 0x21dc43983070606 0x11bc228886500ce 0x1144597839c88a3 0x674240846e88a3) (w 0xc1c228873d0a6a 0x1f2228c8730602 0x259c13d806511a6 0x96438d871718ba))) (q (q (w 0xb2c427839d01a6 0xbfc181830110d2 0x11442d8806710ee 0x220c2288b7307aa) (w 0x18dc41c81d10c66 0x3fc357407d87aa 0xce4466861b0e06 0x209c27d83770a9e)) (q (w 0x744686807d10ca 0x18dc31988391106 0x1f622883d505fe 0x3fe1c6808d0295) (w 0x21b41dc84f30b1d 0xc0c18088d30756 0x14042088b5e8297 0x52c43282430e06)))))) (q (q (q (q (q (w 0xe7427e871712ce 0x220c2a8823f15de 0xe3407f88390c6a 0x16c4033887705fe) (w 0x19e228807d07aa 0x343a03ec1c107a9 0xc7427984d50b22 0x21fc05d80ae81ff)) (q (w 0x11a42338ebd0f62 0xf0438389a31326 0xc14181830111a6 0x52e43480671042) (w 0x52c43284fb0525 0x21b403388210476 0x119c220414b80fa 0xc0c18083c11346))) (q (q (w 0x21b40a583df060a 0x52e43b886900fa 0x19c41081c3086d 0xdf430242438296) (w 0xe3430a87030bd2 0x21fc52688731776 0x234c3838a530486 0x208418383030602)) (q (w 0x21dc03e886d00ce 0x90e0a581c309f2 0x96626183b9087d 0x2d7c085816518d6) (w 0x208404e884f123a 0x13e403e886d00ce 0x90c432814b0386 0x52a121c8cf0297)))) (q (q (q (w 0x45c43242cb9626 0x10bc39c42ff89f6 0x134c039845d10e6 0x21a40338821060a) (w 0x13ec432814b0486 0x102a165c2cb05fe 0x31ac43243058b4e 0x9dc0988873085e)) (q (w 0xee40b2814b060a 0x109c4cc87211216 0x21b4121886908ce 0x208404e884f00fa) (w 0x106c403413180ce 0x1c8448583b90262 0x21a423384271332 0x208404e884f0486))) (q (q (w 0x4c603e886d00ce 0x4c609882cb10fd 0x219427c842f1d79 0xfba0a5c8731986) (w 0x21dc46987071326 0xc0466188650296 0x31920a5c86d0606 0x208431b883903a2)) (q (w 0x52c05d813100ce 0x34ec08b414b85fe 0x381c0a58cc310ca 0x208409886371072) (w 0x330c432811700ce 0x48c008406780fa 0x6b411f82df01be 0x1eb42738e0280fb))))) (q (q (q (q (w 0x42c57c86310782 0x13bc30586370fd6 0x1c2c39f893318f2 0x387c750873d165e) (w 0xca429988dd0e9a 0xbc779854b033a 0xfdc29f40df80ce 0x18dc27380810f5a)) (q (w 0xbc77984ef0c16 0x267c5fd8bfc822f 0x380c30c83c1089a 0x387c75080df022e) (w 0x1c2c597874d0ece 0xca4299873d11ba 0x1fbc77980770a96 0xbc1bc8837011e))) (q (q (w 0x6b403e87eb12ee 0x8fc04e8637033a 0x37e033852b083e 0x152c09d85d7166d) (w 0x18640b281178782 0x3bcc31b88371c06 0xde40e08077005e 0x37c3a28479013a)) (q (w 0x14540e583f281bf 0x2a6c273897b020a 0x302082c4eb09e6 0x350205ec067017a) (w 0x345c2e740c185a6 0x52e27a829e8263 0x90e21884ed0cbd 0xb2e3da8631110d)))) (q (q (q (w 0x3a82133c267108d 0xc061bc82ff80ca 0x99a03ec07d0e89 0x3bac661863701be) (w 0x7de6b481f68607 0x165c0fb821505fd 0xbc1bc860b0606 0x16b4661841f00fa)) (q (w 0xc844d4861283ef 0x278c2cb8a8d1482 0x283a17fc5ad035e 0x3bdc1e08ae50176) (w 0x11e45ad84f31c06 0x99c6618379035e 0xbc30582ff0c6e 0x3a3a0fbc1f71c0e))) (q (q (w 0xc160fb803b1986 0x1932183c4d70a31 0x25c4229831d99de 0x330c44a860b09f2) (w 0x194a19cc63308ba 0x182c1cec12503aa 0x2ddc3bd43398672 0x2c091840d0666)) (q (w 0x330c44a8339000e 0xcce31988850c16 0x2a7a19cc15f1159 0x16ac20943d596be) (w 0xec1f7ca9f07bf 0xccc20f860b0f92 0x287454f440b8c66 0x182c67780290076)))))))) (q (q (q (q (q (q (q (w 0x12dc22a44138c66 0x10041d6441b9286 0x225419d837708ae 0x104c20d803b00ea) (w 0x1174442860b09f2 0xcce199841f0c66 0xec19dc4bf153d 0x182c4b8833318f6)) (q (w 0xcce2058633110a 0x182c091840d07a9 0xccc0918cf10c66 0x49432943338c16) (w 0x182c1ce8332875b 0x55c0fb864c8667 0x182c08581210fca 0x330c44a809d10c6))) (q (q (w 0x330c54f41f78c66 0x33dc28c439d8c66 0x7dc1ce8cf087ab 0x194c30541f78c16) (w 0x29643a2864c873b 0xddc44a860b09f2 0x48c25b89710c66 0x18cc1be860b073a)) (q (w 0x176447986dc873b 0xeb4305440b8d3a 0x116418e8894875b 0x100419083350d92) (w 0x22141d68971167a 0x182c1ce8a2d0c66 0x102c46b431d89f2 0x42c09087e51842)))) (q (q (q (w 0x194c1d6c60b0c66 0x23fc23d855b1db6 0x20d41998885063a 0xc76305863303ee) (w 0x170c01d81fb1961 0xf0439389fb00ea 0x102e4568bed1a9e 0x3b6c1d687090f89)) (q (w 0x31ac44a840b12fa 0xe7c76c89a5097a 0x20d41998ac906ce 0x17c42c5863303ee) (w 0xc7427c860b073a 0x140c2ec86ca83ef 0xa04061815f1022 0xcce2d58924863b))) (q (q (w 0xd9e305887103ed 0x441b383331129 0x18cc44284f9145a 0x7de30581f703aa) (w 0x57475b81ef10c5 0xd9c44a41ef910a 0x7de31981f706ee 0x49e25e8c61024d)) (q (w 0xddc37e89c1083d 0x11e431b803b1c92 0x15f42b781f286cf 0xd9c0fb84f90cca) (w 0x2240b9818e83e7 0x22602e8cb9122e 0x107a0b9c0751975 0x1d1400889430362))))) (q (q (q (q (w 0x100451541b185be 0x2994044439d8642 0x11c19a803306d6 0x32e4004894b15da) (w 0x24199849d073a 0x37a451681b10076 0x13e40fb836703e6 0x16ac77480108667)) (q (w 0xec199807513d6 0xd9c0f98a2d0362 0x11dc18e41b189f2 0x3aac2618e0303e7) (w 0x36425d80811a0a 0x25dc20680a101c2 0x13e431b802f1de6 0x15f415e40e183ee))) (q (q (w 0x27ac1e58b77145a 0xec2d580751726 0x13e407087550b5a 0xe5458a40e18362) (w 0x1d244478db11292 0x1cb436086d300ea 0x375c04483b90a0a 0x12f426184d5063e)) (q (w 0x194c0e3857d1bd2 0x30e406e80230176 0xa450e8cef0076 0x16840d880e101c6) (w 0x7dc27c849d0b52 0x22446a8cf2863b 0x22609084d5095a 0x17465c818f0435)))) (q (q (q (w 0x14442008cf680bb 0x2e402e88df02d6 0x127418e81210112 0x1c0fb84f90b42) (w 0x37401180e30012 0x2874677803b1972 0x1d540d880e10052 0x17667b85108047)) (q (w 0x3634339822711ad 0x38bc0f9408980ce 0x237c02e40b980ce 0x22405c884109aa) (w 0x1ac190878b0696 0x1f342ca8aa700ca 0x30ec6828eab06f2 0x3bcc3f58843006a))) (q (q (w 0x37450e8023005e 0x2400980e30052 0x13e431b81b101c2 0x28442f8402383ee) (w 0xd9c0ea81251866 0x7dc27c802306fa 0xa60d0803a8047 0xcba02ec3770839)) (q (w 0x22656b89dd053e 0x262056c4050159 0x1b4c5b082630082 0x1e3205cc0671266) (w 0x38619787af02b6 0x9920b5ca270f65 0x395c3d1418f801e 0x86e5668a648363)))))) (q (q (q (q (q (w 0x23143b38d6b0c41 0xa0420a88bf012e 0x11742c983b907da 0x145446588950642) (w 0x2b343058a9b0a26 0x7bc26b826b0e8e 0x57c0ad88ad0f46 0x228c0a888850ffe)) (q (w 0x3adc033815d10c6 0x996279833883df 0x56c456829f0f45 0xa7e4428eb702be) (w 0x29920f7c26503de 0xc760e1817501d6 0xe343498a0906a5 0x97c1308221033a))) (q (q (w 0x116a197c67711e6 0xcce27c833f0386 0x64c0cc89190fed 0xace27982b28327) (w 0x198c2cb816913e1 0x442088424866b 0xe342a08087047e 0x2c5a043c6630a56)) (q (w 0x119c194811107f6 0x1e6c3c587850f06 0xce6033806516a2 0x83c412809d10a5) (w 0x152c5728b8f01a6 0x1e4c449888f08ce 0x1dc19c888d198e 0x13cc1e28d6d09f2)))) (q (q (q (w 0x13cc001808709f6 0x13ec180434b8566 0x13ec5a843018696 0x19540b483388697) (w 0x198c03287911d42 0xc042798d6d09f6 0xce627c80770566 0x198c75081690ca9)) (q (w 0x3a840c643538f22 0x2c6458b87890176 0x4441a9879b0652 0xce46af83c30f16) (w 0x1dc27d834b08ce 0xacc2798d6d09f2 0xde40c643398602 0x1dc05d80d3104a))) (q (q (w 0x15ea1a5c4fb09f2 0x1a6439086d51c7a 0x13cc6b6834b029e 0xce44498cc70602) (w 0x13e403b82b309f6 0x336433a42b3805e 0x1dc2798d6d09f6 0x38f436a430189f2)) (q (w 0xc041e286751cea 0xbc6b6807709f6 0xc0627c84f30566 0x1cb449980651d05) (w 0xacc6b6807709f6 0x1ed219cc4f909e6 0xce418087b919c6 0x13e427d802f1a62))))) (q (q (q (q (w 0xc0615984f31ada 0x1e844cf803f0389 0x2b941df83c100ee 0x131c37a8741005e) (w 0x1c8428184c30c92 0xefc1dd88f31326 0x2b9434e8699078a 0x1e0c08880c5146e)) (q (w 0x73c3c0878b0f32 0xacc18087970f26 0x1dc27984fb1ada 0xa0a01fc06709f2) (w 0x77c16080710ce2 0x2945d68113022a 0x1f2c0628ae500ea 0x1dc3ed87cd0f8e))) (q (q (w 0x1a2c49986eb09f2 0x29603385070e5a 0x31ea0e2c185064d 0xa0e5b081cf8216) (w 0x130c26a857b114d 0xc9e61580288603 0xccc013833f03cd 0xcce108885c83cf)) (q (w 0x2b94191864b1a25 0x3bb219cc0c51652 0x934137434b8246 0x2a405380a106be) (w 0x31aa053c1231dda 0x8742a7891d0732 0x28400784f90dda 0x1ac18940a18152)))) (q (q (q (w 0xc0448e888f1a26 0xbc4c987211186 0x2d8434e869901f2 0x23c050889d01a6) (w 0x48c054810b0ff2 0x19c1a580a7105e 0x29e2798558811f 0x5640aa88a70f3a)) (q (w 0x23c054c7df1d72 0x3bb4280811b001e 0x57c408408f8246 0x295c46188a70502) (w 0xc06261845d090a 0x230c45388eb1021 0x130c03a803b0382 0xc4e3df88c30502))) (q (q (w 0x2a40af84d7114d 0xd2c01783128697 0xc841808521111e 0x1efc1af85f5086a) (w 0x3c2f780d90146 0x104404784bb1586 0x23c25080f88147 0x1e1c57343138822)) (q (w 0x229c18987df0152 0x23c25d84c3001e 0x34c46188470822 0x3e2051c0a3113a) (w 0x104404780a30102 0x6a051c02f105e 0x3a426a88a7071a 0x185425d800701f2))))))) (q (q (q (q (q (q (w 0x1044051823d011e 0x30ac5af80288147 0x28c0078007075e 0xa6005808f0822) (w 0xebc04784fb064d 0xa400780070016 0x28c1a880f88147 0x1efc52a8c5681d3)) (q (w 0x396c36e861f0fbe 0x1c6c4cc89330ece 0x230c12b80d3133e 0x291430b852e8627) (w 0x1c6c38b86d31236 0x20bc0698313133e 0x8f428d88b91a26 0xd7c1ae86090442))) (q (q (w 0xbc4618ef101d2 0x227445380a3108e 0x13ec27c84f3111e 0x3bb4014c4110052) (w 0x23c25f40a38466 0x36452d40e9801e 0x223c047877a8443 0xa477680a301d2)) (q (w 0x23e2498c468053 0xf3a051c1a30725 0x8e4332408f811e 0x5f4047810881d3) (w 0x2f603580bc811f 0x19ca11cc0670ce1 0x19c267423d80ce 0xc9e03386f68627)))) (q (q (q (w 0x28ca1a9c0670ccd 0x19c620435d80ce 0xe560338d8c86cf 0x32620ecc06703b1) (w 0x19c4e9439d80ce 0x65e0338196873f 0x19b21d6c0671c5d 0x19c04c43af80ce)) (q (w 0x25e03380968133 0xfea0efc06703bd 0x19c0da43bb80ce 0x60338000836b) (w 0xbca099c0670265 0x19c1c842f380ce 0x19e03383548723 0xaf62f482350579))) (q (q (w 0xa43b243558d72 0xe6460f435586aa 0x1e740c28c130cd6 0x16e443c88ff00ca) (w 0x116c01289ef111e 0x128a012c4f90386 0xb4405f865b07ce 0x333c28188c50986)) (q (w 0x70c27c887909fe 0xe661aa85b908ba 0x1c841cc8611114d 0x943df8c210d32) (w 0x27bc559845b067e 0x27441784f910f2 0xc72012c3550386 0x16e443c847f14da))))) (q (q (q (q (w 0x2c3c461433f86aa 0x130c16880bf0cb6 0x229c6678503118a 0x1a644798721067e) (w 0x3740a787bf0d3a 0x2a422e80250176 0x20bc43c87df0b72 0x4840858355013a)) (q (w 0x1cb4490835e804b 0xa0418085030bea 0x1efc45388c30696 0x130c48a8a570702) (w 0x2b0c22e80bb01ba 0x16e426085ef0976 0xd5400380250386 0x13e443c809d105e))) (q (q (w 0x77c020814e800f 0x1cb437589330d16 0x20bc3df8503141a 0x38c06e84c30702) (w 0x17bc25d8ac30176 0x13e443c87f91162 0x16e422e80290386 0x4bc281402582ca)) (q (w 0x1a64343872101e2 0x30c1848c210d3a 0x9d2054c16504f6 0x2312078c23b01c6) (w 0x23fc62b838916f6 0x2a43df8047023e 0x9408581210fbe 0x229c003885d10f2)))) (q (q (q (w 0x3c441785b908ba 0x1e27c81c314b2 0x1c35c82bd0ec9 0x1da003c33f0052) (w 0x13cc54d40258542 0x2a604e8adc8053 0x4a2078c4f90dd9 0x13d407d411f813a)) (q (w 0x3fe04180fe81f7 0x1502094c0831321 0x13e41f8412f8b62 0x5b60b6833484eb) (w 0xaf64a285871379 0xb460698c9716c1 0xc0632a81631999 0x632113c22704c5))) (q (q (w 0x18dc58b83098176 0x13e403b87e50222 0x18dc18443358542 0x3e40458d0a8613) (w 0x22141848adb0782 0x13e403b84f3115a 0x12a045c2a11806 0x22c3d18d5d0776)) (q (w 0x1dc44a87ff0c6e 0x13cc45682a109f2 0xa1c76a87c5066a 0x13e4279809d10c6) (w 0x26641d384448117 0xee406288cb07d2 0xf04462802f0613 0x218c0b28663112a)))))) (q (q (q (q (q (w 0x1dc3e28e55013a 0xa1c01788ca866b 0x1bac499868b03be 0x242c572872d022a) (w 0x1f1472a80c5066a 0xa8403b87ff116e 0xcd604e886302ca 0x24e44fb8e370021)) (q (w 0x213214bcc03052e 0xa5e4428297079a 0x1e8c3e281c510c5 0xcfe0b1815f02ca) (w 0xd2e29589cf0c51 0x353c39689330505 0xd2e19f88950696 0x27ec19185450b89))) (q (q (w 0x18343938b9103f6 0xd563318d4f0782 0xe066b381cf1651 0x228c3e28e550696) (w 0x30a413b8dca8697 0x397c0e881c510c6 0xd2c14186990dc2 0x228c41a864d067e)) (q (w 0x23120e2c895115a 0x1a6456487211a9e 0x13e4451828303a2 0x13cc45684fb112a) (w 0xd2c0e2845d1672 0x20d4017864d067e 0x13ec44a84f9110a 0x9b20e2c4f3115a)))) (q (q (q (w 0x228c1c081af0522 0x1f1419a884d0c9a 0x225427c81c5052e 0x71627988ad09f6) (w 0x359c39681af0bf1 0x218c0b28b9119b2 0xc24133426d813a 0xcd4143826d0782)) (q (w 0x225445186630f8a 0x27443181651196 0x35ac4ec8bfc84db 0xbb431088150a92) (w 0x232c3ff88b71212 0x213214bc09d10c6 0x2ddc57286ad054a 0x2eb464788f70176))) (q (q (w 0x9dc49c8885035e 0x266439288f3052e 0x353c39686eb0e42 0x9b445181650782) (w 0x225404e88630c9a 0x13cc45681c506b2 0xe4214bc4f909f6 0xa5c45f844d022e)) (q (w 0x353c390872511e6 0x13ec44a88a30ffe 0x13e40e283591196 0x22b404e886302ca) (w 0x8c41af429789e6 0xc261fb85f50bae 0x22c137822d1099 0x22fc0b288cb04ee))))) (q (q (q (q (w 0x218c45688a31ace 0x13cc27d81c5013a 0x1ac11e422d89f2 0x2fdc20c83bf064e) (w 0xc241168b9f1212 0x1ce405d80d10196 0x22dc4e58999133e 0x218c0b288cb0ffe)) (q (w 0x7141ac8895013a 0x359c45f84f3115a 0x34627c88a309f6 0x24e442680d713d9) (w 0x188413b808b045a 0x357410a85d10a92 0x1c843b385070772 0x5944658663110a))) (q (q (w 0x274431864d04da 0x22b40e28359112a 0x22fc14b88c509e6 0x13e445184fb1ace) (w 0x318c3d1408b81a2 0x22c0d7889500ca 0x198c3268297118a 0x18b2045c4fb112a)) (q (w 0x1524640868d0a72 0x2ba454785d10686 0x198c1dc8d5d042a 0x228c069835909f6) (w 0x13cc456816509f2 0x232c045883504fa 0x12c419740d1838a 0x141c48487210e4a)))) (q (q (q (w 0x59413e80d101af 0x7141ac88cb115a 0x22c41a80d309e6 0x35a068c4f91146) (w 0x35e451883501a6 0x303c0c2824917c9 0xb3417b422d9aba 0x35c0888277109a)) (q (w 0x1f945f6822d15ca 0x20d406988ad14aa 0x24d2116c2131146 0x17442a488e9033a) (w 0xa0406b83b91aba 0x84c11687c502be 0x228c33180d110c6 0xd6446588ad09f6))) (q (q (w 0x20d427984f9038a 0x295443140d18116 0x57c0b28bed0f8a 0x33c72f422d915a) (w 0x9f414088630f8a 0x23141e080d704ee 0x13ec44a864d01a2 0x7141ac88cb115a)) (q (w 0x8b4045883509f2 0x7842e840cf89e6 0x1d401d8215126a 0xee41e0891b118a) (w 0x19456d87170f46 0x33c45f8d67133e 0x22c41a80d3045a 0x22b40e288cb06b2))))))))) (q (q (q (q (q (q (q (q (w 0x13ec27988a3112a 0x12ea045c66309f2 0xa0403340cf8386 0x25c40188c1281a3) (w 0x143c08d87a30cd6 0x120c4568bed02c6 0x17bc0788ab311fe 0x1f140a888850386)) (q (w 0x2a5206bc4f9053e 0x13d414f87c50906 0x369c42641c582a2 0x35c43186370532) (w 0x1e8c0af87c502ca 0x35e0e288ad02c6 0x24a0e2ca5517d9 0x22140e284f507c6))) (q (q (w 0x8b2049c0d702a2 0x2dc45641c589ea 0x24c43189e902ca 0x71414f87c511fe) (w 0x30ba049c88501ae 0x1f9443188ad09ae 0x1e8c0aa816102c6 0xa7c3e288ff0126)) (q (w 0x24e44280d7038a 0x75a06bc3b915f9 0x1461e8859900a2 0x8ec2ea82ef04dd) (w 0x144c4bc851682c7 0x176c30f41c589ee 0x33bc64741d784fa 0x229c29387be83c3)))) (q (q (q (w 0x11242b3816502ba 0x87a116c85d10f2 0x140a10fc1d31612 0x26644b084431a86) (w 0x4ca124c6e10dd2 0x3cc04884450032 0x1b44344867b165e 0xeba00cc0c3148a)) (q (w 0x1040798091002a 0x224c14087b4802b 0x9b627985148267 0xcca14bc38d0b5d) (w 0x59441b429f842a 0xbde0b2886285df 0xc266dd85e30021 0x26fc3dd848301c9))) (q (q (w 0x20c5e4433389f2 0x260c27089808107 0xcfe3a685bc866b 0xd0e3df8d1301e9) (w 0x37ea1a5c4d50d9d 0x198c69e438183a6 0xa040618b048733 0xd4e0388352874f)) (q (w 0x4021ddcdd70075 0x1b621dfc0dd0062 0x4840b343c389c2 0xf16150803482cf) (w 0x906126824106bd 0xad627f815f0569 0x1e4202ac0550f71 0xa242a8415b82b6))))) (q (q (q (q (w 0x333416e84e10cd6 0xa2627c82a1078a 0x54414482fb1081 0x3c19942fb856a) (w 0xbec199c14b0012 0x27419942fb813a 0x15c12581408667 0x3044ba424b85b2)) (q (w 0x7da030c0610496 0x3060908a0311a2 0x92e49b86cd04c1 0x71c0f388a5194e) (w 0xa0403080c10aba 0x7ec04e84951156 0x15401d83330186 0x184144884080c3))) (q (q (w 0x2140a882fb0666 0x18623c82b5013a 0x313c0a987d314d9 0x30603082b500aa) (w 0xa2627c847f14fd 0x30427c821b0a25 0xa240a881530fa6 0xad402a8061189e)) (q (w 0x56c07d8cb880c3 0x273457582b500aa 0x15623c803b00c2 0x13e424184d70a25) (w 0x30631987e480c3 0x120c28b817b0a25 0x13540fb40fb89f2 0x144c030836501f6)))) (q (q (q (w 0x13e40a880550906 0x54402a8483045e 0x3ee52a805480c3 0x302c0cf81591999) (w 0xa6403080fb02a2 0x54414c8b0100aa 0x3c172405580aa 0x336a007c009001a)) (q (w 0x2512030c48701ba 0x54427c83a10a2e 0x20fc62340fb80aa 0x3ec56b80e10a32) (w 0x3ee004805502a2 0x1540a884f90679 0x311c09f806082b7 0x2512030c0090a32))) (q (q (w 0x3ec0ad8061077e 0x108a030c05502a2 0x54427c80610a2e 0xbbc420406180aa) (w 0x25140188a4e81f7 0x54424188ff0846 0x186030800900aa 0x4fe4ee814b01c1)) (q (w 0x2402a806115ae 0x120c623851280c3 0x13e40708945137a 0xd8c004805502a2) (w 0x52c4ee415b80c2 0x1540ad803115ae 0x15409f40318012 0x120c080415b8012)))))) (q (q (q (q (q (w 0xc40a8815b01ba 0x25141df8ad68063 0x406018815100aa 0x11f427c87371b1d) (w 0x108c030800911aa 0x1540188ad70202 0x56c01a866a82b7 0x40446a847d0e6e)) (q (w 0x1840188ad70846 0x2602a84f90012 0x103408d832b0125 0x2b5c27c800b01b2) (w 0x22b2005c0550846 0x2acc190403185ee 0x52a030c4f9137e 0x55c3e64093801a))) (q (q (w 0x54401c8af48203 0x25ca01cc4830012 0x218208dc77302c2 0x5ac09f415b8bba) (w 0x86e02a8ad702d7 0xea10ec0d90439 0x135c0ba422f842a 0x13e421e82e11b7a)) (q (w 0x86e10d848300aa 0xd431b81011a59 0x2c36d831a8203 0xb8410d80fb0c6a) (w 0x2402a84f90202 0xdc2f682048017 0x2b0c110850f0636 0x13e409081c3019e)))) (q (q (q (w 0x108c56b800902a2 0x2c02a818f128a 0x2d41698140806f 0x81615c800a8283) (w 0xdc10282d703ed 0x2c02a8423023a 0x50201bc00b03aa 0x54401b831b0232)) (q (w 0x108c56b800b0012 0x8cc056403780aa 0x3640588d070642 0x16418d88ff0232) (w 0x25140c7803700ae 0x2402a8ad70846 0x33dc28b40378016 0x10f46de81510bfa))) (q (q (w 0xdea02bc48309f2 0x10f46de8057016e 0x120c004805509f2 0xe428b4057806e) (w 0x120c02b89bd0236 0x2402a815109f2 0xdc02a816b006e 0xdc076813e8013)) (q (w 0xe602a8009001a 0xb8401b80930011 0x28ec55c405780aa 0x26f4084805500ae) (w 0xe403c848300ae 0xdc02a815109f2 0x26f201cc009001a 0x13e4044810509ce))))) (q (q (q (q (w 0xdc005805502a2 0x2e01c8009001a 0x145c28981f702f5 0x15401c80890906) (w 0x24006815109f2 0x3362004c00b006e 0x18aa005c3b912c2 0x1dc43582911bba)) (q (w 0x34c2006c4f9007a 0x1ee427c8e550c1e 0x107c5e08a86806f 0x1ed42b185610dde) (w 0xbf427d84a71352 0x189c2a487b30cc6 0x395401b8ad30986 0x117427c8d310f72))) (q (q (w 0x13e40178d308073 0x280c25685e680ab 0x18ac569803900aa 0x1ee472a803708ba) (w 0x156a01bc4f91a62 0x18aa01bc0370c76 0x179c14d84b31406 0x34c422e80550073)) (q (w 0xde01b84f900ab 0x34c401b84690019 0x2f12006c45d09f2 0x11744568ad301fa) (w 0x34698802f0c66 0x13cc27c805509f2 0x12a45ee8b64801b 0x73c01d40378986)))) (q (q (q (w 0x2f2c03a814f00ab 0x13ec73f8077006e 0x123a02bc28709f2 0x1dc02ccd9901fa) (w 0x215445180570176 0x18cc27c88a1013a 0x377a03cc4f9112e 0x22627d88930952)) (q (w 0x1c846a782191479 0x15456340938d32 0x224049805580ea 0x3445588931096) (w 0x18cc045863709f6 0xe1409683128113 0x175c34088111212 0xc94182812b07f2))) (q (q (w 0x18cc70183791086 0x1c82049c2870c6e 0x2b65578b9f0752 0x2c647989930b6d) (w 0xa1c05886e519d9 0x4b43ea40d9801a 0x22241658de3015a 0x1a74076c2e901b2)) (q (w 0xa1c04980b10dca 0x13e4006811f0112 0x226319808b09f6 0x22f402a8329132d) (w 0x2f32049c8931096 0x31544cf80ad0986 0x380c1bc8d2d1dd6 0x32ea07ec637001a))))))) (q (q (q (q (q (q (w 0x30a4261803b1802 0x2c444486e5015a 0x18dc049828701b2 0x18cc045800d09f6) (w 0x2e4412e87dc815b 0x215c054859f0076 0x107c04980fd015a 0x13ec27c800d0112)) (q (w 0x18cc0458637013a 0x2ec02c8dc68113 0x18cc31b808b0112 0x16600684f900f2) (w 0x19dc4c9814704bd 0x15400f869d125e 0xf4449884b1066 0xe9a03cc6371b92))) (q (q (w 0x7cc140801905e6 0x34143f588430ca2 0x6631b8e0306f2 0x1a74076801d10ad) (w 0x7c49780b10dca 0x18cc04580790032 0x3402c803d1b92 0x380a00cc4fb09f2)) (q (w 0x18dc132801f06e2 0x13e400c8ad70c66 0x24cc34581de8033 0x2b9439681150dd6) (w 0x19c281401d99b2 0x2eac00586e880b3 0x2e3318597028a 0x5b2033c2870661)))) (q (q (q (w 0xf044618079842a 0x1d45c88b510076 0x22042ff88bd0652 0x13e445084fb1126) (w 0x22a056c0190113 0x2b642580ad0c6a 0x1c8428186c51ced 0x13ec44980550d32)) (q (w 0x2b404484f91142 0x15a02ac019001a 0x9431d8639017a 0x13ec73f84f90fe6) (w 0x1a0431f8b64804b 0xe243eb81211922 0x8ec00680250116 0x2154143801900ee))) (q (q (w 0x9602a84f9013a 0x2b1c152812d00bd 0x20443b784191266 0x18242fa861f0d02) (w 0x15e143812b07ee 0x17e00684f9023e 0x17d4044c4e11451 0xee468b8909007e)) (q (w 0x165c6e084751756 0x1fdc00e40ad8cc6 0x1adc1e08845115e 0x2f32058c0c5050e) (w 0xce4664844509c2 0x31414384fb1a26 0x2c41e18e82817b 0x13ec02f80bd07ca))))) (q (q (q (q (w 0x1540128287015a 0x78a02fc00d0032 0x6404e805f0786 0x2d943208b9e80bf) (w 0x353406cc28717c6 0x274006805f0116 0x31ea02fc02500aa 0x2a40f1803b0242)) (q (w 0x27400c805f00ce 0x1f62012c02500aa 0x2f34088805589c2 0x13e444b8445162e) (w 0xca42ff88a480bf 0x19c4208ccd00be 0x3427d8889018a 0xa1c27c88970032))) (q (q (w 0x27401288571156 0x2bfa012c09d15ae 0xc8c5b080f70552 0xe3419789ff0d3a) (w 0x19e14080c70cc6 0x2a63b78b1f0ecd 0x342062c38d1901 0x3cc1308503002e)) (q (w 0x45434586d30e42 0x2c645c8871b1332 0x198c062401781ee 0x258444d8014818b) (w 0x263c36886890cf6 0x1c1401d40c78146 0x2b41e080bc81a3 0xa2c13f801d00ae)))) (q (q (q (w 0x372401e8019001a 0x20cc41587e909f2 0x13ec0128825103a 0x2944688c52803b) (w 0x20bc1e08ae50222 0x20742f1866302d2 0x20ba052c4fb104a 0x1e241dc83c112d6)) (q (w 0x3b6194804b1722 0xe34052824d01dd 0x7440f80ed105a 0x9fc27d88250032) (w 0x9427c803d1b92 0xf0c045401d801a 0x212c1cb86350fc6 0x22340548a20814b))) (q (q (w 0x15c05e80b1107a 0x22c00584fb09f2 0xa2c052800d01b2 0x13e46e4803d0032) (w 0x98a02bc01d004a 0x1c840ce86d30206 0x230c6a783550e5a 0x13ec449866302d2)) (q (w 0x230a052c6350116 0x1e841dc83c112d6 0x22f4194804b1722 0x224c31a808b014a) (w 0x29627d88611096 0x19c062822b0dbd 0x167c00b40678502 0xa043f68859106e)))))) (q (q (q (q (q (w 0x8ac4cf88448163 0x1fe400b40bd907a 0x223200bc2811a26 0x5c590854b1a9e) (w 0x149431085f502de 0x2c405e80a90dba 0xa0427d84f900ce 0x1a2c00a40178c76)) (q (w 0x3dc58c889b0e36 0xcbc191869d0e4a 0x5631a8281018a 0x1c4345872100b1) (w 0x2e4438d899900d6 0x5435280f71632 0x7f43ba86350fd6 0x29414080170116))) (q (q (w 0x13ec01e800d00ae 0x642f184f91b92 0xea00ac01d004a 0x2b1c03a810b0716) (w 0xdc06c808b0ea6 0x20cc27c803d001a 0x1a1200bc4fb104a 0xa7c6c2401d871a)) (q (w 0x2e443c4803b0782 0x20b4194804b00ea 0x5400c8017003a 0xf46e484fb104a) (w 0x5e00684f9004a 0xf9414181730075 0x22c115800b0686 0xa2c00e809301b2)))) (q (q (q (w 0x13ec01e8019001a 0xa8401284f91b92 0x72005c017002a 0x3da00ec0150032) (w 0x18ec00f822b0b3e 0x4846ef40378542 0x19dc1c9405783c6 0xa0c0f8869d033a)) (q (w 0x16633181d10426 0xdc02b807501a1 0x15e27c803d09f6 0x1fc41408db1018d) (w 0x23cc5104067911a 0xa0c02c869d111e 0x214c44680670076 0xa0401b808b00ae))) (q (q (w 0x34005801d0126 0x372427d803d0032 0x54150802509f2 0xfdc1b9400b802e) (w 0x5606286090d26 0x229c02f816f10ad 0x5445288e70652 0x1b7431085f50a92)) (q (w 0x22244208ccd0152 0x56455828109f6 0x229200bc2830c99 0x18841c980f50a5a) (w 0x23cc33b8993065e 0x5c00a401d8502 0x7434e84fb1112 0x372400588291156))))) (q (q (q (q (w 0x9401e8019001a 0x560af800b89f2 0x313c1e181671999 0x2c00a801915ae) (w 0x564ca80f48017 0x2dda005c4f30015 0x32f43268da503c2 0x1ed43d984f91b32)) (q (w 0x1efa00cceab09f6 0x343de81171576 0x13e43db87c30f66 0x193200ec00b1d56) (w 0x3aac00e80191946 0xa8c3dc84fb0f6a 0x110a00cc00b09e6 0x23cc33b899303ae))) (q (q (w 0x5c012c69d003b 0x642ad40379d56 0x1edc00680370f56 0x13ec3da87c309f2) (w 0x6600584f30546 0x1efc03a822f1c25 0x2b6c3c083b90782 0x1ef201bc3290096)) (q (w 0x1edc00680370bfe 0x1ee427d87b509f2 0x1792025c00b09e6 0x58c137864f04a2) (w 0x267a02bc23b0baa 0x2f8c3de8503135a 0x8ec02b8277052e 0x34025808b052a)))) (q (q (q (w 0x1ed427c87b70f86 0x13cc15187b909f6 0x1efa025c0190016 0xcbc0b487251a9e) (w 0x1663d980370f7a 0xa545f18abf002d 0x1eac49780590116 0x3433180190096)) (q (w 0x1ed427c87b70f86 0x13cc15187b909f6 0x366200cc00b0f5e 0x12e27c8dc90176) (w 0xec2198e350f7d 0x13ec3da800d1946 0x1ebc27982a30f72 0x64755804b04ee))) (q (q (w 0x8c4137404b8016 0x646e480bb04ee 0x15a02cc04b09f2 0x342cb80ad0b8e) (w 0x13cc15187b90f86 0x646e4800b0f5e 0x17e02c804b09f2 0xf0439083911211)) (q (w 0x1ef402f87bf1a9e 0x3402580590bfe 0x1ed43db87c30f4e 0x13cc15187b909f6) (w 0x646e4800b0f5e 0x2c2ad404b89f2 0x9dc02b829480b3 0x2c27c8dc900b2)))))))) (q (q (q (q (q (w 0xa5409082f080af 0x16402b83890f4a 0x2ec6e4804b0116 0x3427987b90032) (w 0x6600587af09f2 0x1b4c0818e210b81 0x1efc6a7872d0e42 0x1ef4755838d02d2)) (q (w 0x343318dc9006e 0x2743d587b70f66 0x7c3d684f30f72 0x3600584f90032) (w 0x3401bc4fb0f69 0x1c7c4e6400d8016 0x6400684f3189e 0x12e005855b001b))) (q (q (w 0x1c8444d81670f49 0x1f0c14a80170d32 0x15e3e2809d0f56 0x15c62781670529) (w 0x1edc27987b90096 0x2c006801909f2 0xbc005c00b006e 0x66319808a801b)) (q (w 0x183c2548a030321 0x13cc00584f9175e 0x2f7a006c019001a 0x10a4259849b1406) (w 0x13e414d80390bce 0xbc00684f30016 0x674130400b8016 0x12d44a1400d8bf2)))) (q (q (q (w 0x7c045401998f6 0x9dc09e40378c66 0x6bc00586630bf2 0x2c70380028073) (w 0x48c09281a68097 0x15e16f8c7b0e8a 0x1a6437086a11851 0x15c30c40598506)) (q (w 0x17e005800309f2 0x13e401e804b00ed 0x353c01c872c80cf 0x12c1338e0306f2) (w 0x2c001811f05fe 0x18cc04584fb0c6e 0x5146a788468073 0x34b400e86e50e4a))) (q (q (w 0x15c31b8d051de6 0xa0a025c6330116 0x214c4128379004a 0x9627d804b1126) (w 0x351432984a9182d 0x940698d0503a2 0x1b92012c6330116 0x210461480d3003a)) (q (w 0x22ac42b86a11052 0x2c0018039004a 0x76033863700be 0x18cc16f81ed0115) (w 0x2c001801d005e 0x22c6fc80fa803b 0x9621186330c6e 0x760058003003a))))) (q (q (q (w 0x13e403b82f51c85 0xe627c803d0016 0x18dc20f8019196d 0x12e0058003003a) (w 0x256c709836d01ad 0x20f476183290c16 0xe433188451096 0xc20f84f9047e)) (q (w 0x2a01cc8410016 0x18dc01c40579a16 0xc00e8215036e 0xc0a01cc04b0016) (w 0x107c005800300fa 0x3b0c08b88468097 0x64422884b107a 0xf420f800b0006))) (q (w 0x13e400e80390096 0x210402c882880bf 0x12c01e805f10ae 0x74005800309f2) (w 0x1cc6370072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53337788649276247558649678742748921885),(1,123160269013145),(3,1080982120619196528),(4,1761313),(5,1826968),(6,8783050953143073149600597297856534),(7,123158389719073),(10,10588976081697648336921),(11,10552379831126239666208),(12,124259780747439),(13,74962256289212361784475745),(14,1040454674191745139),(15,139102583791803),(17,1761395),(18,8265145753303644004385),(20,123709823721632),(22,123705259122711),(23,2039994),(24,1135030264285593633),(26,122058274218099),(27,1004420377601335411),(28,74961665961868010198032416),(29,1425454),(30,14362787926),(31,122608030023824),(33,123709823795354),(34,6863008513229599457303),(35,999917328266371207),(36,9298240007915623784587),(38,1013409981917487127),(39,118209714733110),(40,1085489569880187066),(42,1139533865858891804),(43,1004409381813870730),(46,118211392782450),(48,968390482211733654),(54,103371644007166285533864018),(57,16711999602),(59,14362820694),(60,76473450425678204580798578),(64,139103322128538),(65,15101092026),(66,12214255649),(67,9150666051479066239090),(68,139104597450909),(69,16913260668),(70,139103389048946),(71,8302034746099048358041),(72,86448526675474819022266387),(74,8265105228602035347534),(75,8376917447770183825685918350172194),(76,4206118885623523786758),(77,2028471242300489109506482273075206),(78,1581239),(79,596759038323855101889428586641),(80,1035946122198278258),(81,93696215596118192817561625),(83,123708078497937),(85,123707273224246),(87,1121496924475826326),(89,113261979107375),(91,8302034751046850683025),(92,8782565635006407006921444038983686),(95,9335174016915689980018),(96,138548935024668),(102,911198830801286066893874798640),(103,999920077984972914),(106,826974172819597133426425659462),(111,7600882813315129942119),(112,105563317993505),(116,999901933895573618),(117,15101214925),(120,118761685434482),(122,12618117929805699014681),(124,138554572750960),(125,1008911882129981473),(127,139104395993289),(128,999904682875707425),(131,7600923335263932358715),(139,2454456322406842629050850762940448),(147,8191345271708220358794),(148,9335065930524431892640),(151,9150666051479267565703),(152,72846562344926566835159185),(153,9150512885651294593079),(154,9335169526510336524440),(155,139103389335757),(156,14362001441),(157,279805582297415733729571758112),(161,2332724718724998253256490438705158),(162,96723400707105666021908512),(165,1013428126678753425),(173,1116998270905679905),(179,106115422724210),(184,76472675626406560178651250),(186,990910679707304050),(187,9335174016365330169934),(191,9150449851753615007760),(195,8302034753245873905809),(198,100615582826610),(201,1612415116274950179),(202,1342132616232787978),(203,247605841542286926641138581510),(205,1819509227992186914),(207,138550948626460),(208,131955220676655),(210,626472622171585114112280559810),(212,10846928735012546469894),(213,9335065933273478987933),(216,1135002773273673807),(217,7627097171416228316218063256559649),(218,47688082829932397421023843468236267546),(220,1445774783236685846),(222,8302034751046850977937),(223,6862796847897752903769),(224,1843375),(225,14430134386),(226,1013428677307285664),(229,8892344075502973329561),(230,7302553929377092452842147573727270),(236,50180385232884133005986988145296687110),(237,1139547609688113266),(241,1004408280489803840),(243,127008022519922),(245,1139514622124163105),(247,1134975279509544985),(251,16913195123),(254,138552291049550),(260,34155991763778151293124625),(270,8486470661086244921458),(271,594272276695220028381219471499),(274,1013416581336924317),(275,11437499269896189689875),(276,1378164161762451474),(278,1080985969245421601),(280,12282388594),(282,12550824050),(283,12013690994),(284,1823976541990764550),(286,1841990940500246534),(287,15168037003),(288,14094377074),(289,9335115470120399896733),(292,794824606286236820655181135894),(293,255032575083620988169172074518),(297,1013416581672435745),(298,5030631862445970836595770831593519),(300,549712178527288372839443595290),(301,139104932872306),(308,9150449853955188408377),(309,75263934305749616066535569),(310,123709823778976),(312,1013430876330262673),(314,8265109733854554488946),(319,138550948839478),(324,1013428127148810385),(326,7784922363703542890518),(329,122058341539954),(330,138550948593688),(334,1139543211910078497),(342,9335070436872905252978),(344,124259243548786),(345,1004404981955240080),(347,106665514074145),(350,1085489568873054241),(353,864793393506025505),(356,123617277192009961460531234),(357,86446092236734625036640282),(360,3210102802481504583706),(368,12886179873),(371,9335137990867450216649),(384,1135030263883104289),(385,8855473085561743728755),(387,1013428677374115997),(388,102264380407942),(390,299616552525263421529146122272),(392,139103321661585),(394,123709018054801),(395,139104597319885),(396,8117540287062387802246),(398,1013430876867412082),(399,1139532212229529633),(402,3579060206902842753046),(403,1837523629186318408),(406,549706433878633453079281008662),(407,127247965455200005283831830),(410,139103120679098),(411,34156139369243294849949728),(413,1135013769061040175),(415,1855545176132223056),(416,1116998270905163831),(418,69521425950599287017750662),(419,1035945575462789254),(420,1035945575865442438),(421,139103321989234),(423,16711688352),(424,16980549746),(425,1751943688038268938),(427,71939646596776410226499790),(428,9298276029016866521177),(430,37783101318056363772149794),(431,134154512908402),(435,1842004685469474822),(436,1099002567986659442),(439,29319698144469983294922774),(440,837753100084658209),(447,886440028391846142643997720614),(448,130857722830987),(449,5111736734804834589138226594373714),(451,37480722248666069009236002),(452,4612122915974116999197),(454,15504007282),(455,139103321989273),(458,1841990941238583302),(460,122607359090827),(461,136901748514951),(462,222654259019794),(463,1751930493898776586),(465,115461405950066),(470,15052993577442286829597),(471,17530678889124769464139782),(472,1085495067438227601),(473,139104395690160),(474,124808731189362),(475,31435871731116144759070767),(477,123159128162400),(478,134705409843314),(481,16979828850),(483,8486502191235264069766),(489,8265082711157211136016),(490,68010194893609404044935313),(491,1139543210903331010),(493,139104933027954),(495,138554573078735),(496,1085491219483205826),(501,139104395845826),(503,1135039062660317231),(506,4868347819558284353864306998378522),(510,927847086555775009),(511,139104194404539),(513,968391028141899890),(515,14295916658),(516,72845713668595637850423410),(519,16980345011),(520,14161174642),(526,118211057238130),(527,15436898419),(528,1017935575871864946),(533,69520134534379144305754226),(537,279803768576604373966018437152),(540,614086269754220192650973413528),(541,9335052418625702477938),(549,130856984895693),(550,113643491678320666228826199),(551,19647258394225192691089440),(560,1441253589946695712),(561,106115490013344),(565,1139540463198052466),(566,76473561187231630662017200),(570,139104060350578),(581,9150512907648506642489),(583,16980345017),(584,54102640426966649061769245),(592,1139532765609566362),(607,13893124250),(614,549706435059391727324541722682),(621,6752228993240006836360),(627,1139534413803233425),(631,13087752307),(638,1040450824625995890),(645,11806461178467179749408),(647,121509458231453),(654,23757471843),(657,124804368777350),(659,8302034738949739716753),(669,139104932765884),(675,1139527816330846322),(678,999920074092601458),(679,119310904819906),(680,15168364658),(685,138548666589208),(686,106115422830706),(692,74962293218737005958660296),(701,12987052816778924843040),(708,76472749363838310507823218),(710,7859245327188245930098),(718,136903694426226),(719,8486466157489234174016),(732,118761685311602),(740,134155586953330),(742,9150404801458388541468),(745,8855301948774091194429),(752,1085491218274844825),(753,1597554),(755,136903292051570),(757,9335174027360043810930),(759,118207835979890),(761,1695945),(763,299615645498780756036223762457),(765,16980345037),(768,139103389016178),(769,139104932913266),(771,15168151666),(773,16912957555),(776,69521536631061529849512050),(786,8855365002462174257199),(796,224308694499386),(809,12550750362),(810,138550948528144),(821,120960709116018),(823,1747451633954258978),(827,3449143),(835,3449113),(839,1139547059998621724),(840,123709890707571),(842,14094409842),(843,138552291049616),(844,3383583),(845,1099002568859426930),(848,9150593972441799458873),(849,15168299178),(850,9298194954326089850951),(852,217711624732730),(856,1139547611030405303),(858,1346631267118284834),(861,139102516559986),(862,3481903),(863,292764215570382873),(865,1139540461721452699),(871,139102986444914),(873,3547447),(875,8486502173637977514081),(876,139102986150002),(881,102816619257970),(885,3547457),(888,849264650346164774728439889952),(889,139104060145778),(892,3252579),(893,15503868018),(894,124258706997422),(905,11437274089914821189654),(906,138553364955322),(908,123709354033359),(910,16175087821),(916,9335151509363584729282),(917,11745411211),(919,16175079631),(924,12618036865563303231567),(932,3579082725447983906838),(937,710654055225011278907630157849),(952,1116972981198831736),(955,7627097208897392872371151748735037),(956,11806208973589243494429),(1031,9298086840439994327101),(1033,1139543212849643727),(1034,15089945614032249954338),(1036,122060556353675),(1127,1974487),(1134,3383655),(1137,2398346976348357214230),(1139,9150621011627119288416),(1140,4464580488031405129753),(1142,122059683897489),(1145,3449209),(1148,7600743172038122463310),(1151,977399330331181209),(1152,3383599),(1153,1860102650487038022),(1155,7464553199813961816979552584138841),(1159,2892063),(1160,4612122915974116933661),(1161,113259898593304),(1165,3481959),(1166,14765670607),(1171,113262583087151),(1173,34156139369251542462447686),(1174,954878033860771985),(1175,1116998272919207993),(1176,106115489857689),(1177,3547423),(1179,11142297321521979711530),(1180,828762948495417479),(1183,11806425149669892284448),(1191,2629947),(1192,139104396050640),(1193,111610899841052),(1195,1013430875457847450),(1197,1139543212849643722),(1199,8301904116418536398876),(1200,3514721),(1203,3481935),(1206,106663165255814),(1207,106115422896285),(1215,1013426478418354370),(1218,3383607),(1220,1445703312900284454),(1225,3449175),(1228,3383639),(1229,18438295717155610491568150),(1231,103367622153040725921095702),(1234,999920077314154653),(1236,139103053611202),(1237,9150593984536427307062),(1243,1139516821147631770),(1245,29319845722916825407553568),(1247,122060220686486),(1253,3383631),(1268,1135012669683630113),(1271,968389382498336903),(1272,9150670558927857172656),(1273,1035930179346415643),(1277,3481969),(1278,9150548933144977547322),(1281,12550873242),(1285,13872496542762679066649),(1291,13208332681418425950255),(1292,1400676665629884454),(1294,1695942),(1295,596759038729692485308101558416),(1296,13872496541113814548536),(1300,139104597450972),(1301,9335052415876587913410),(1304,19647258430258388293386262),(1306,12282175635),(1308,1139547061072363632),(1310,16980476124),(1311,139096073543773),(1313,14899765402),(1321,3449191),(1322,12953297049),(1333,1121520016837673154),(1341,122059885076619),(1346,12953452704),(1350,16980517069),(1356,139103322112160),(1357,1013431976714641568),(1359,138552290541615),(1361,3023201),(1363,139103120760986),(1366,13960339654),(1367,12986944727638752886809),(1368,139104597319868),(1369,999917328870744214),(1370,100065222246447),(1372,927847086018904097),(1374,3247018815222586753046),(1378,851278746333962378),(1383,29319661151888348744646694),(1387,123158188458017),(1389,29319698144468883111936022),(1391,139104597409985),(1392,1013429226861772953),(1394,3579064711049474424854),(1399,139104194674893),(1401,12987052816778589241376),(1403,139104395796656),(1417,1974494),(1419,3247018808625516986390),(1420,3247018808627060539418),(1427,36573843362462369485094944),(1431,3514711),(1432,100949475365906288218857546),(1436,1121515617918664857),(1443,122059751022794),(1444,70428415494743934782554318),(1448,136353267449976),(1451,122060556353741),(1453,1892574),(1456,1288077325875019802),(1458,4464548965583463874585),(1465,1892567),(1467,873796744135131270),(1469,9335052415876789240002),(1471,15973671119),(1472,96718677800160054364004384),(1474,1139540462862344349),(1477,9150670557827942711496),(1481,13826023471),(1483,139103389196443),(1484,16175128798),(1492,299615645461891771489036132384),(1493,4888650045273050160963861810184224),(1499,1139543212044009646),(1503,15827815375333176762400),(1508,16913031354),(1515,113262181335098),(1524,8855473083357954695207),(1532,7261830577983853547571568783458310),(1536,16980517084),(1539,132504238899374),(1542,116009685147786),(1553,299610809352780439751368302624),(1554,8892168410377218547770),(1564,113261911916591),(1565,102265051635847),(1567,8191345276106266869906),(1569,139104932954299),(1570,1071981519508463782),(1576,1818703),(1578,9150422813657874776121),(1582,8782872670736649928469865226829846),(1589,1704143),(1599,9335052415876453646490),(1601,8265082710607321956496),(1602,41210936217157393979016444960349552672),(1619,8486511180284925698087),(1623,4169256924873861939225),(1626,102264245706810),(1628,13825605679),(1629,41210936217151951820151936521968410656),(1631,1540279456911474743),(1633,207),(1635,927843788289327131),(1638,138553499009120),(1659,1013426478418247825),(1661,123158255501345),(1664,12987016787981905813536),(1665,13577348635934797389872),(1666,102266796138550),(1669,873798944769122442),(1671,72846082666534655126831298),(1673,8855473096552094556231),(1674,139104597450940),(1675,1085484072456175761),(1684,11812593803),(1685,1117015863091470423),(1686,105565599457344),(1687,1080981022584717456),(1688,1117015867252736089),(1693,1818799),(1698,16443203759),(1699,1013416579524960410),(1701,139104395927746),(1702,105565599539264),(1703,12987016787981637378080),(1706,1932097572630626336),(1708,139101174431920),(1713,130853696299047),(1715,9298194954321929101383),(1717,9298276032309361516649),(1718,123155772473377),(1719,1071986468854382766),(1724,819740354534367366),(1728,13872496542763753201720),(1731,9150404794861318774800),(1735,999920077112828061),(1736,1914091971019407408),(1744,65289410679054060817121415),(1750,1040454121281675399),(1752,8486430115490425069607),(1759,139104396001450),(1764,117659959230487),(1766,9150620988537844391975),(1771,123159127523375),(1772,11806425149670160719904),(1776,102266259505210),(1777,16980074653),(1779,1035911484024561697),(1785,9150688561780017922200),(1787,1695825),(1790,122059616632890),(1791,927821796849270831),(1793,123157785501792),(1794,13208337187768711438383),(1801,139104395854000),(1805,5608458783280471924752),(1810,16175055023),(1811,8892344075504718160017),(1814,238054669549590),(1816,837755299107913761),(1821,16980517089),(1826,931005871798895159290219675704),(1828,113262180384815),(1831,138552291049519),(1833,138555109621880),(1839,138548129792079),(1860,9298086840441269624910),(1861,126457662455855),(1865,927843788289073179),(1866,1695815),(1873,138552827338838),(1877,102264782872600),(1893,1035913683047555097),(1896,136351925117048),(1897,138553901662310),(1900,138554572169328),(1901,138555109081203),(1905,126453501706319),(1908,130856783569091),(1909,126456320385126),(1910,131953878524016),(1913,136351925076083),(1915,9150593984536695742522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577069 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe4017841f0031 0x13ec00e800b0006 0x2c01280028033 0xe6402b40198032) (w 0x13cc00c401d842a 0x8440c28a848033 0x6400580258566 0x12e52a800a8073)) (q (w 0xc00c8a550071 0x13e400c80370016 0x1b4c006401989e6 0xd34010809a801b) (w 0x111465f82610a0e 0x132408a898512c2 0x238c37086e90de2 0x9f41628b811846))) (q (q (w 0x36331800c8043 0x181c1a8869b0cb5 0xd4404440378032 0x15e10a81308073) (w 0xc2409782151b59 0xe3437d823f0822 0x16600580030032 0x17e017800b0566)) (q (w 0x21c0a4871d00b5 0x181c11f84b3094a 0x641c686fb00b2 0x17c00580b50006) (w 0x8544f84059805e 0x17e331805b8b2e 0xafc1b581b905d5 0x196c190807f00f6)))) (q (q (q (w 0x12942cd81fb00a6 0x34a40e983f70966 0xd7c1a4837d0702 0x148c05d86bb061e) (w 0x8c430083511272 0x198c1478a35031a 0x2c001801909f2 0x78c02f856509f6)) (q (w 0xc00c82b305c2 0x16427c80770016 0x2c5a02fc0190786 0x18d408586a51dee) (w 0xdf402481d300a6 0x198c0c68d0b0176 0x7404584f900ee 0x2c00180190bc6))) (q (q (w 0x2c15982e109f6 0x1a5a024c05f00b2 0x34a2029c05f09f6 0x24e44b6837d043e) (w 0x2c001828f1a16 0xc0248053003a 0x7600c85e30016 0xfe00c83c3007d)) (q (w 0x11606980451049 0xbac174820f02fd 0xc00c80788093 0x8dc1af40538016) (w 0xdc39585230822 0x2c001801906a2 0x27ec066405f8376 0x140c4dd87270ba6))))) (q (q (q (q (w 0x7ec0138da108ba 0x162c2ba81f503f2 0x9041af86f3048a 0x130c25289a90d2a) (w 0x17c01b83510cc6 0x78c170800b0006 0x742f1803f00a6 0x9e27d80590032)) (q (w 0x1174370899900d9 0x30340fd8da105d6 0x7d40fc832107ee 0x1aec1af82bf049e) (w 0x123c207865b0aea 0xc3318a3d0bf6 0x641a884fb0016 0x1242002c005006e))) (q (q (w 0x21043ec88290d42 0x14252802706be 0x13e403b82e103c6 0x642f1805f06a2) (w 0x641e18059003a 0x34042bd8892800b 0x224c2338020804f 0x8644587f1107a)) (q (w 0x3438d899f1da5 0x2c0018ed104fa 0x8404584f900ee 0x22c27c807709f6) (w 0x64022827f1a9a 0x16427c807709f6 0x36002808b003a 0x22c006863501f5)))) (q (q (q (w 0x160028ccd000a 0x125c59c859b0bd5 0x160178004801b 0x351432984b306bd) (w 0xc0e88019046a 0x1600280198016 0x1400580250005 0xc02580048007)) (q (w 0x8f439a40038032 0x13cc00140058a3a 0x2e62005cd3b0007 0x1ac1cf40198006) (w 0x860018b5a803b 0x214c44981451049 0xde0018b12804b 0x31fa01fc0f50f5d))) (q (q (w 0x2bdc190846d085a 0x12e0018a8d0766 0x2bca029c00318a1 0xf04374800112c2) (w 0x43c08683528003 0x2b9423983ac80b3 0x19bc02c801d0e92 0xbb4163820d102a)) (q (w 0x2c01d401d8a16 0x17e7128bd680b3 0xc84288836106ad 0x16a426a8aef09fa) (w 0x1b92033c003071a 0xfb4136406b865e 0x1b60018151057a 0x9e2bd80271185)))))) (q (q (q (q (q (w 0x32e203cc5ef00ed 0x9c4070407b814e 0x1f60018151011e 0x345c2578c3b0631) (w 0x384c02583b3143e 0xcd46a585a10b2e 0x20f401a8c250006 0x16045db8381026e)) (q (w 0x8420f85a10b2e 0x204a025c6370006 0x12c2d28021083e 0x44434784bc8097) (w 0x2f5a03fc0030216 0x9a400e40878606 0x1f340008087103a 0x18ec41e83c1006a))) (q (q (w 0x211c3f588431de6 0x330c00180210096 0x63058e030c6e 0xe1a00ec0031c4d) (w 0xb8c68185c503ca 0x3172025c54b050a 0x3414093802d0aee 0xec2d680df047e)) (q (w 0x3154722830d0ede 0x330c01a8637083e 0x19747758eed0a96 0x182c348865b0bea) (w 0x139c65a402d8006 0x330c41e82bf005a 0xb631b84ef0c16 0x27ec6c089070c41)))) (q (q (q (w 0xba437286e711e6 0x3782043c0030a96 0x9a462a830309ce 0x38ec776802d010e) (w 0x3bac348860b09de 0x40108ef30c6e 0x1ddc32d40019a5a 0x10e2016c2bf0cba)) (q (w 0x52c0c08cf70052 0x21e00184eb09ce 0x13a044c0031c49 0x12843ec408b828a) (w 0x152040c0030102 0x330c6fe405589aa 0x38c36b408f8006 0x53456d40938006))) (q (q (w 0x35ba04dc4670782 0x13842508657077a 0x16d43f18a390b42 0x24c2f740a58006) (w 0xbac0a682488153 0x1622056c0030216 0x7ec0018aa715ee 0x6fc0548077015a)) (q (w 0xa940858a430dae 0xef45db40b18006 0x20402a80b59452 0x42c04480a50162) (w 0x5e426d40a58222 0x2d9401987c501b6 0x2fe2019c4c30a1e 0x1c5c2a9891b00ea))))) (q (q (q (q (w 0x12ec1fb87390706 0x1cd4359851d0066 0xd9c11c86a50caa 0x4c0df807700ca) (w 0x42c52186d70152 0x95c1528113022a 0x4443f287ff117e 0xce0018cc303fa)) (q (w 0x135c712801d0361 0x1f940fe8033115a 0x330c08880a51196 0x1184139401d8006) (w 0x34ac38680db0dd6 0x704455813b1662 0xec03b8771035a 0x1d4067854d07ee))) (q (q (w 0xdb41be84e10942 0x1fc3f188931186 0xa94088810b117a 0x26a019c0031986) (w 0x27cc66387df0652 0xf040a6836e8137 0x14d414281a8814b 0x1bac48d82e900ea)) (q (w 0x1acc38d87170a3a 0xd9c11c87390e6a 0x2943fc88b91a26 0x2b2052c113022a) (w 0x2c9c142819b0416 0x222c3f8854b0472 0xfdc052888f111a 0x4c03b809b0942)))) (q (q (q (w 0x42c36b80a9037e 0x95c08981150222 0x5f43da409b8006 0x152c6a3803b0bee) (w 0x22343ea88891a76 0x70c03b8053111e 0x290c019809b0102 0x330c15281110216)) (q (w 0x330c00e87150006 0xc04780010042 0x2ec0698078803b 0x1f2c03cca310067) (w 0x9f403c40818b9a 0x2041e188cb04fe 0x44415482a5003a 0x76000810b011e))) (q (q (w 0x22943de84e70f35 0x25441ad856880f3 0x16b402d40818b2e 0x26e4cd88e280b7) (w 0xc2cb82e71715 0x2a626a831c814b 0x182056c0a70f45 0x30fc1ba85730486)) (q (w 0x142c4d48a2b057e 0x17bc0788ab30142 0xcd40e1804f0aa2 0x2d425c40a18006) (w 0x4c44d483e11906 0x11d42d08af71c26 0x1b5a058c0030b2e 0x375c08389bb037e))))))) (q (q (q (q (q (q (w 0x300407f80390986 0x11d40fd8d17034a 0x32e444985970162 0x330c044803b00ea) (w 0x84000808f0bc6 0x2dec03040398006 0x6c0498403008e 0x1d46eb88931976)) (q (w 0x70c054800b0076 0xbaa023c0031986 0x1a644fd86e10096 0x253c15540618d3e) (w 0x8a416081c91bb2 0x32c1ce86c70336 0x2ea41428061029e 0xc446eb801b037e))) (q (q (w 0x81c65c85f70f6a 0x1fc42a5800b0076 0x224c447888d1116 0x95c023807700a6) (w 0xc04785e31986 0x400e80210072 0xe60018cc30e2a 0xea023c1b50fc5)) (q (w 0x11d403a8b5100ae 0x419a85970b42 0x20a202bc003074a 0x114416899f1c76) (w 0x1a744c983a5028a 0x1a64370808b00ee 0x292030c0210002 0x70c054808b84ea)))) (q (q (q (w 0x84022807700b6 0xc1d28001066a 0x1840a780750076 0x15e01c801d00ae) (w 0xf5c55685a10101 0xc0108335004a 0x26a41f5817080b7 0xc0e18ab3014a)) (q (w 0x1dc1f5804480c3 0xc05d833500c2 0x16c3708699029e 0x74000802100ae) (w 0x130c0ba40578072 0x16e6a78d0108ba 0x1f0c030cb7b11fd 0x2ec06180f11566))) (q (q (w 0x16c3968933029e 0x2a40e188c31156 0x16c42340818006 0x28405d809b1082) (w 0xcd405486e10e42 0x24e001804f04fa 0xd14515802b1889 0x53c05d8ab308b6)) (q (w 0x16b404080930d32 0x13c2a880750076 0xc1d283350386 0xc941e080d48057) (w 0x105c18888ab004e 0xb4458c83411b0e 0x20cc194809b00ca 0x22d445e884b1186))))) (q (q (q (q (w 0xe9402b80390042 0x1a64390869f12ce 0x22e2040c01d029e 0x24e233899f1a9e) (w 0x210441486a10135 0xb40c380488143 0xc416882f0f56 0x211c40a8638805b)) (q (w 0x9f404d82ed1086 0x28426a8753005a 0x1c840c980810126 0x264c52989fb0dc2) (w 0x1a7434f869911e6 0xac03b8045029e 0xe400e8021074a 0xc02b8001066a))) (q (q (w 0xb6001843a8057 0x22d426184e1008d 0x3a5422340478ffa 0x22aa024c91d07ee) (w 0x264c02484d5008e 0x1dc0698b610d3a 0x212c4198893005a 0x1ed2023c003066a)) (q (w 0x30c0788ab300c2 0x9f441e809b0176 0xcd40e1804f005a 0x11404d40498006) (w 0x4412883d0916 0x1866fb8af280af 0x12403b8cc300ad 0xe400e802b008e)))) (q (q (q (w 0x1bac3bc402b8002 0x137c281819f0e5a 0x22b41ba866b0986 0x3c422e848311fe) (w 0x34c06180770f8a 0x20d413e809b0176 0xac42688cb110a 0x6000801d0072)) (q (w 0x60008635011d 0x22a00ec46b1a1d 0x42c196402b8386 0x16201cc003029e) (w 0x330c0008047924e 0x70c55986108003 0xc5a340498006 0x206001822c80af))) (q (q (w 0x54419a8d4704a5 0x17d40d9408b8006 0x162c479874d0cae 0xeac49587071396) (w 0x55c02a86d88137 0x5940808ccd05c2 0x3b4a050c0030002 0xef45cb407980f2)) (q (w 0xc8409480a5862e 0xa404581ab1a5e 0x20c0a886551532 0xc08082e109ae) (w 0x12e41b6809a816b 0xff4203854b0652 0x21c04083b902b6 0x4e40a88a990622)))))) (q (q (q (q (q (w 0xc17084d70012 0x20429382948103 0xb8426b806d016a 0x28404180790202) (w 0x40b0815d02ca 0x135c03e80030042 0x417080a10106 0x18d41e1803080f3)) (q (w 0x1e416188370202 0x3aa040c0030002 0x162c19f409b814a 0xc8420a846b012e) (w 0x6ac1dc845d0136 0x218c54c80290116 0x21742a581010c6a 0x54442984d700da))) (q (q (w 0x1fb442880090272 0x8442d8861106e 0x20400080790586 0x135c03e40298006) (w 0xb0c42880810052 0xbb2000c0790002 0x76a014c279041a 0x2d24313406d88ba)) (q (w 0xc0e183db017e 0x1f60c18d4680f3 0x2d5a040c0030379 0x243c01c408b8006) (w 0xe61bb806108ce 0x224a04bc1890bc1 0x19470d409b91f2 0x138418f40a196a2)))) (q (q (q (w 0xe3c0a98eaa814b 0xd601a860b0f9a 0xc28a8a9b07e5 0x2f62708b84816b) (w 0x65a05fc0751b61 0x2472062c20303fe 0xe40fe40c784b2 0xbc7698e53133e)) (q (w 0x316062893681a3 0x254a002c1990009 0x17403a8e4f09c2 0x33e00180cf083a) (w 0x14131854b1431 0x6844468db11126 0x394a06ac07500de 0x3541bb803900fe))) (q (q (w 0x42c01780cf00ee 0x44c0a682a90222 0x375a03fc637022a 0x42c521807f097e) (w 0x2f43e2407f8006 0x19ac045857311fe 0xf1a067c1c30a1e 0x3c455980cf1876)) (q (w 0x8401985510386 0x1dc05d89bf0186 0x18dc019c00301a6 0x16c6d840d58c6a) (w 0x222c062405b97d2 0x1a40d082a7111a 0x316131807500de 0x1a7433b863700b6))))) (q (q (q (q (w 0x1a64390869f0d7a 0x35ac702405b829e 0x16c0168ed301f2 0x18dc2a885e30a36) (w 0x1a745298635005e 0x24c6d8402d829e 0x264c33b80c51b9a 0x1c8434f86bd0d3a)) (q (w 0x14d202dc14f0d32 0x146c45e8dcd1d2a 0x1dc02d86fd0072 0x294c017803b005a) (w 0x12016c14f0d3a 0x14c403780690446 0x229c65388e704c6 0x294c0168637114a))) (q (q (w 0x3540a7869d0cee 0x2c01d809d00fe 0x28aa002c02f0042 0x15c49683d9080e) (w 0x1e2461c800306ee 0x13c2a589ab0412 0x20a4417827f1066 0xbc002882d1046)) (q (w 0x274005803b0c6e 0x54454240058042 0xc82016ccfb0422 0x151c2cd8cb90be6) (w 0x3c18082dd017a 0x18dc016803b1ada 0x1384367400f800a 0xd1a02bce4f0faa)))) (q (q (q (w 0x17cc50e83210b1a 0x16e00185ab1dd2 0x3c03a805711da 0xec004802102b2) (w 0xc0028637005a 0x31ac1e9805a801f 0xec0078dd700c6 0x140048637005a)) (q (w 0x31c20440058042 0x12007c0030386 0x17ba016c0031c4a 0x11403b40578216) (w 0x2ec04e805700ff 0x34c1f5827e80af 0x15c2f7809380ee 0x15e085809d0176))) (q (q (w 0x393c2cb80bd1d25 0x42c02e40bd8076 0xe41f58e52818b 0x314063c077005e) (w 0x301c31b8057017a 0x2acc0678c3a80af 0x15440e180c3068a 0x2742f780f1009e)) (q (w 0x18d400180bb0042 0x18dc04e807f0c6e 0x1fc007809280ff 0x2c203fc637013a) (w 0x84727802b042e 0x301c01d802f0c6e 0xb6c379402b800a 0xac03b80d10b2e)))))))) (q (q (q (q (q (q (q (w 0x1a744c986370042 0x15c603807f029e 0x3a015c005005a 0x1fc01580c7180e) (w 0x18dc0168c0700ae 0x2241dd402b800a 0x144378ccd07d6 0x165c14e8a3c80af)) (q (w 0xec02b802b1c9e 0x16a016c005005a 0x2401680510c6e 0x8400280570056) (w 0xec43c540058006 0xdfa015c0630a92 0x116c22a83230912 0x264131402d8006))) (q (q (w 0x10602081a300de 0x1461b88a551c61 0x2dfc03b40579082 0x27440e80d300b7) (w 0x16a03fc5ad000a 0x210403f85ad0072 0x16e002802f1096 0x2074069802300ed)) (q (w 0x1cf203fc09d000a 0xb422e84cd1aaa 0x70c078837713de 0x68c42388410066) (w 0x84422800b0076 0x1eb406980770176 0x1fc04e881d0186 0xec7248003000a)))) (q (q (q (w 0x1bf2016c0050016 0x38b439f4033883e 0x146c03b853100ba 0x53a01cc6fd0072) (w 0x10649986d30082 0x212c42080330071 0x211401d81a3005e 0x152c0168e490073)) (q (w 0xec017884b108e 0x211404e881d0016 0x15a016c021000a 0x3a016c02d000a) (w 0x20ec0698077018a 0x14420809d103a 0x8402d8033005a 0x3c0158038801f))) (q (q (w 0x2074010805b0076 0x3e0168005013a 0x14007805f0059 0x2c5db400f8006) (w 0x2e2005c41f0c16 0x144007402b9ac6 0x1da002c0051082 0x2ec04180450092)) (q (w 0x14010809d1986 0xec0318654801f 0x18440548d3b0512 0x20c04786370042) (w 0xb60018cc3000a 0x117458c834b0d49 0x135c03e85130216 0x1404180210306))))) (q (q (q (q (w 0x257c4ab40338006 0x444663819f00aa 0x1404184ff0216 0x3aa01cc6370066) (w 0x144c05a845d051a 0x397c0fe40458006 0x624053804509aa 0xe400280830c6a)) (q (w 0x3c661802d00ee 0xda2022c08f0c6e 0x206425c8ac50ae6 0x127c5588729080e) (w 0x255c2898a9b1be6 0x2882024c00309aa 0x223444981330136 0x28458b4051911e))) (q (q (w 0x1240c58ee30652 0x53c34e88f300a2 0x1a9407a82948093 0x264c02280491ca6) (w 0xcc01c814f0d3a 0xbc010802d00ee 0x20c0478637001e 0x1e22016ccc3000a)) (q (w 0x2c5c032845d0102 0x1f2c03b81110652 0x20b40558825009e 0x2740418cc3005a) (w 0x18dc00780050042 0x84005402d811e 0x1cbc002400b805a 0x84c0154033805a)))) (q (q (q (w 0x111401d871b00e2 0x20f44fe832900ea 0x1dc0178021108a 0x165c09a801c8057) (w 0x53a00ec00309aa 0x1dc0158039002a 0x394c352829504fe 0x25c4678077003a)) (q (w 0x14010809d001e 0x2c017802d0b42 0x256c5e4400b8066 0x1684005830f0616) (w 0x112c2a7400b805a 0x27a007c5ab038a 0x70400240158006 0x1431b80348057))) (q (q (w 0x393a016c0030016 0x2c0a8800f0696 0xac01d802d000a 0x28a002c0050106) (w 0x116a005c71b0da6 0xc25e400f8006 0xb600184c08057 0x1082019c003154d)) (q (w 0xc15640358006 0xee0018a2a8073 0x29ea022c0030689 0xc00d40498006) (w 0x146001832c8037 0x72a02ac0031b1d 0xc14940578006 0x176001826a80b7)))))) (q (q (q (q (q (w 0x269202fc003016d 0xc07440658006 0x1c60f4842a8007 0x32e203bc0090271) (w 0xc8c481407d89ce 0x17cc50e87210076 0x186233837700c2 0x285c19180bb001d)) (q (w 0x68c4c288dd04c2 0xfe2cf803e80ff 0x1e8a040c3f705a1 0x22144f4816100ba) (w 0x14000408382a2 0x161508001805e 0x2017c3ff0001 0x8d400040899bc6))) (q (q (w 0x24e1668000811f 0x204bc2d50001 0xb3c00040998242 0x27e15d80008137) (w 0x1aa2050c2af0001 0xe400040a3800a 0x29e62180008073 0x2055ca030001)) (q (w 0x179c00040498092 0x23604680008163 0x205ac005075d 0x154000407180e2) (w 0x16e02d800080ab 0x205bc2250001 0x157400040b983d6 0x3164db8000817b)))) (q (q (q (w 0x2063c6e30001 0x7c00040cf92de 0x3460028194803f 0x2032c0650001) (w 0xc00040d58736 0x1e00380008007 0x200bc0170001 0x14020400182ce)) (q (w 0x13442038042800b 0xfe01f88608083 0xba2021c0b704a5 0x10441d140b79312) (w 0x3663198a9e81af 0x35ac44a827d076d 0x3b6441a88bf10c6 0x7dc76d8ea30c66))) (q (q (w 0x122a06fc41f07be 0x12fc74540e380ea 0x16425f8c3881d3 0x77435a80d081d7) (w 0x218c041803081a3 0x27a402b855a8107 0xc631981ef0062 0x16202bc0c9044d)) (q (w 0x2ac6ac40c981d2 0x18cc19d805881d3 0x1b8403a802481db 0x91c49b80c51202) (w 0x34541f581c7014e 0x3b404b8dbf0b2e 0x2ce40bb402580b2 0x139c4448acf0916))))) (q (q (q (q (w 0x223c4298caf0f6a 0x12fc01e801f0f26 0xcc011807500c6 0x9402c81a301da) (w 0xeca012c41f0192 0xfba019c0ed012e 0x12fc31240a78c66 0xcc05380e900ea)) (q (w 0x940fd8059083e 0x2ac17c402581d6 0x54401880338126 0xc7a018c025010a) (w 0xc4600829d09d6 0x20c06f4031804a 0x940a880330c66 0x27a018c0590062))) (q (q (w 0x25c2078a3d0aee 0x9401880a50056 0xc8c50e8d66804b 0x264c13185df088e) (w 0x68c5b0869d0cee 0x3a8c45f883501a6 0x42c02c863303ee 0x8c00f402b804a)) (q (w 0xc8c040803a8063 0x8c50e85f3007a 0x1b0a019c10b06ee 0x36fc2cb895b0142) (w 0x15c0ec403b8b42 0x1fc46ec82070052 0x6844938db11116 0x1af4370807500de)))) (q (q (q (w 0x1a7434f86990cee 0x42c02c803d16c2 0xac01d80310066 0xa6011841f004a) (w 0x14ec41480611065 0x1a8c49683dd0142 0x30e455a8c6b007a 0x16401580290046)) (q (w 0xa60108025083e 0xe5411e80cb1579 0x131c1e483270286 0x119c0138af30996) (w 0xae06c8058804f 0xa4018c0b300b1 0x8435880288067 0xee02c8633153e))) (q (q (w 0x215c42a8467022d 0x216c42e885310c2 0x33451f844c80af 0x1cb43ac876f0a06) (w 0x2a8c013406188ce 0x1bac6ec80690096 0x119c0098ba900c2 0x224c44387d50036)) (q (w 0x223444587f11112 0x18ec02c820700a6 0x68404e80570112 0x8c010802900b2) (w 0x45c45640138076 0x3a8c45f889506b2 0x4c3198ed91db6 0x4e01080230076))))))) (q (q (q (q (q (q (w 0x152c2fb807d0f69 0x14c4468893110e 0x8c01080590066 0x1640d080130076) (w 0x17a009c0370056 0x330c009401b88ba 0x33c04d84628027 0x3040ac8dd68047)) (q (w 0xa605687c4804f 0x9a015c1651bad 0xa2013c009003e 0x3040a981550c66) (w 0x9402c8099004e 0x4c004801f0042 0x4c04c82b6804f 0x960138021004a))) (q (q (w 0x10c01540278062 0x2740098151004e 0x27a009c059004a 0x330c00940258afe) (w 0x329c5df8db08027 0x81c6ec844f0dd2 0x36c438987b4804f 0xb41da809e8053)) (q (w 0xf6c32c85730aea 0x2c2015c013012e 0x1b455e402d8026 0xfdc015810b095a) (w 0x1e401e8dc9005a 0x4c56b860304b6 0x35407380708057 0x164010800300f2)))) (q (q (q (w 0x12b404f402d8026 0x196404780b10aea 0x96c1ed81db012e 0xae016802a8063) (w 0xc4015831714d5 0x92015c01307b6 0x3945bb82b101ae 0x70c20e85ef0092)) (q (w 0x1d401440258026 0x17bc02780bb0053 0x1b844c280590026 0x940f38c85127e) (w 0x2b5c015892f00b2 0x112012c013000e 0x4c5b98d790386 0x1fc7454025804a))) (q (q (w 0x13c05186f90a3a 0x1b8400980590386 0x940f38c85127e 0x24bc31d8013000e) (w 0x9602c8ad70056 0x95465d84330341 0xb656b892f190a 0x34c4016838d0119)) (q (w 0x4c02c8025007a 0x345c5d540258056 0x1d43c9889308ea 0x233c698892700c6) (w 0x2b5c01285a10b2e 0xac497801300b2 0xe40548066804b 0x32ba016c013071a))))) (q (q (q (q (w 0x2a2018c0751b62 0x30e2019c0250026 0x24fc37089850052 0xa649789270342) (w 0x38405c8547010d 0xa201cc01305c2 0xcc6e48039003a 0x4c02c8025005a)) (q (w 0x4c02d401d8056 0x2d200ec01d004b 0x225416580910712 0x1a1c3f887b5012a) (w 0x1bc03a8dd70d32 0x24fc37086e500d2 0x9ec41240298342 0xa4015c0530f6a))) (q (q (w 0x2dcc00e8059124e 0x1ca014c03715ae 0x1ac49f402d8026 0x14c44788251126) (w 0xce0098059008e 0x19401a84fd07a9 0xb84070809909ae 0xd6009838d02a2)) (q (w 0x24bc01a80190065 0x2dcc6e48029005a 0x1ed401888248033 0x16400c892700ea) (w 0x732014c013000e 0x190439a87431416 0x1dbc37082e90592 0x144c282010e7e)))) (q (q (q (w 0x225406182610d7e 0x1ed44128db1111a 0x14c44587f11112 0xac2da80590026) (w 0x644938ad70052 0x2aba014c059003a 0x1405b872d0c8e 0x20946d8888d112a)) (q (w 0x4c03a88890f6a 0xf46e4802b00b2 0x16456b89270052 0x203a014c019003a) (w 0x1b841f682e9062a 0x18c31289850f26 0x36c402686bf04c2 0x7402987b5104a))) (q (q (w 0x64014804700b2 0xfa00ec0470056 0x2e3d7885b0016 0x1b44597801b0889) (w 0x379c0d1832904c2 0x174497815b0016 0x21407083fd1b92 0x544004807705c2)) (q (w 0x16400c8029003a 0x162005ccc3004a 0x15b42e440199d16 0xd4400f802f15be) (w 0x375a00dc00b0026 0x70c058401d8a06 0x14c449401f8026 0x1439f85310a96)))))) (q (q (q (q (q (w 0x1640d180130186 0x642a8851b1226 0xdc00380590042 0x4c027801f0026) (w 0x3a22003c00b013a 0x143968aaf0002 0x164029888d1112 0x2c04e803d0026)) (q (w 0x16461c80591226 0x2740038dc90036 0xd3a000c0210016 0x402c8cb90316) (w 0x168400a401b8016 0x152c65c888f0316 0x36c4446889311d2 0xf4000805900a6))) (q (q (w 0x2c04e80070036 0x30e402c89130042 0x330c005809d00b2 0x1e76587bc8003) (w 0x7ec0e382770495 0x24c54280bd05f2 0x246e481510026 0x27400080850346)) (q (w 0x8c00380590016 0x2c010800102a2 0x4009859c8003 0x1e0008013001a) (w 0x2252004c0bf159d 0x1d410387d51222 0xd7419b400b924e 0x1d43f88895101e)))) (q (q (q (w 0x9dc13c862f0a92 0x81c232845f0012 0x375c0d089270016 0x2c1fa400d80b2) (w 0x2ce41ba80510216 0x34c6eb800d08ba 0x7c01e800100b2 0x16461c8021000e)) (q (w 0xf046c8869e8017 0x344013400d802e 0x1d642df86430c8a 0x1fc444a800500d2) (w 0x1524006888d1116 0x2413b82790c5e 0x4c02c8047040e 0x375c010803d000e))) (q (q (w 0xf4069801f00b2 0x68402c4007803e 0x5626f8064801b 0x5459c80070019) (w 0x16461c80010016 0x36c00840079986 0x8c405780c70006 0x1a001c0130002)) (q (w 0x37fa001c003006e 0x70c02480590b72 0x258400e40078026 0x3c1918a170e7a) (w 0x1544008851b01ba 0x117447f808b0986 0x8740248019000e 0x16400080130386))))) (q (q (q (w 0x38c00440078042 0x1646eb8047040e 0x84003800d007a 0x330c02c8c390006) (w 0xecc3208d66800f 0x1c6c3b7861f088a 0x1423381fb057e 0x22344498009016e)) (q (w 0x249c029848b1b62 0xf4069801300b2 0x840018007119e 0x16461c80591bae) (w 0xe009805b1986 0x1c62002c099097d 0x1e635897f080e 0x1c02c807b0001))) (q (q (w 0x11a001c0030026 0x1e00182e1000a 0xb82004cdd700b1 0x5940048003000a) (w 0x2ae2002c003000e 0xddc1838cf700ea 0x5402a804115c2 0x54402c84d70132)) (q (w 0xc1708001000a 0x24c49840038026 0x32e40008003030a 0x1645c98cc300b2) (w 0x1986 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h59 h61 h79 h90 h95 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577069 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4017,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1187,(R u109 Z2091 109),Z2992⟩,⟨⟨Z396,Z4100,Z396,Z396⟩,Z1404,Z2255,Z3359⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R (R Z2456 u47 47) u64 64),Z3670⟩,⟨Z818,(R u34 Z1910 34),(R (R u117 Z2747 117) u125 125),Z3895⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,(R u34 Z2132 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4122,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,Z2274,Z3465⟩,⟨(R u109 Z654 109),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2538 u81 81) u114 114),Z3758⟩,⟨Z934,(R u98 Z1949 98),(R u127 (R u117 Z2834 117) 127),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u90 (R u82 Z1316 82) 90),(R (R Z2191 u47 47) u59 59),(R u61 Z3184 61)⟩,⟨⟨(R u15 Z517 15),Z4162,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1502,(R (R u109 Z2328 109) u125 125),Z3543⟩,⟨Z718,Z1793,(R Z2642 u123 123),Z3799⟩,⟨(R u18 Z981 18),Z2019,(R Z2882 u55 55),Z3937⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z4077,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,(R (R Z1366 u31 31) u59 59),Z2226,(R Z3229 u128 128)⟩,⟨Z554,Z1606,(R u109 Z2365 109),Z3614⟩,⟨(R u15 Z785 15),(R u98 Z1837 98),Z2681,Z3848⟩,⟨(R u18 Z1088 18),Z2051,(R Z2936 u59 59),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4021,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1192,(R u109 Z2097 109),(R u90 Z2998 90)⟩,⟨⟨(R Z402 u71 71),Z4105,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1415 u26 26),Z2259,Z3437⟩,⟨Z617,(R u98 (R u65 Z1689 65) 98),(R Z2461 u64 64),Z3684⟩,⟨Z822,(R u34 Z1918 34),(R (R u117 Z2752 117) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1259 u26 26),(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u61 Z1466 61),(R u109 Z2306 109),Z3491⟩,⟨Z671,Z1763,(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨Z938,(R u7 Z1971 7),(R u127 (R u117 Z2843 117) 127),Z3922⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 (R u82 Z1325 82) 90),Z2197,Z3194⟩,⟨⟨(R u15 Z524 15),Z4166,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1515,Z2343,Z3561⟩,⟨Z722,Z1798,Z2647,Z3817⟩,⟨Z1025,Z2028,Z2898,Z3943⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4081,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1381,Z2230,Z3318⟩,⟨(R Z561 u79 79),(R (R Z1629 u31 31) u64 64),Z2370,Z3618⟩,⟨Z789,(R u98 Z1841 98),(R (R Z2697 u84 84) u114 114),Z3860⟩,⟨Z1129,Z2055,Z2958,Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4026,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1216,(R u109 Z2109 109),(R u90 Z3007 90)⟩,⟨⟨(R u1 Z411 1),Z4111,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u90 Z1424 90),Z2266,Z3449⟩,⟨(R u15 Z621 15),(R u34 Z1723 34),(R Z2482 u128 128),Z3706⟩,⟨(R Z827 u79 79),(R u98 Z1932 98),Z2769,Z3905⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,(R u90 Z1265 90),(R u98 Z2157 98),(R Z3123 u128 128)⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,Z1490,(R u109 Z2313 109),Z3500⟩,⟨Z692,Z1777,(R (R Z2616 u55 55) u59 59),Z3769⟩,⟨Z962,(R Z2007 u71 71),(R u127 Z2850 127),Z3926⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4066,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u90 (R u82 Z1332 82) 90),(R Z2217 u123 123),Z3221⟩,⟨(R u15 Z530 15),Z1530,(R u109 Z2356 109),Z3578⟩,⟨Z777,(R u34 Z1803 34),Z2655,Z3828⟩,⟨(R u117 Z1064 117),Z2040,(R Z2910 u128 128),Z3947⟩⟩,⟨⟨⟨(R u15 (R u7 Z318 7) 15),Z4089,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,(R Z1391 u123 123),Z2236,Z3325⟩,⟨Z588,Z1646,Z2381,Z3635⟩,⟨Z793,(R u109 Z1880 109),(R u117 Z2730 117),Z3866⟩,⟨(R Z1177 u95 95),Z2059,(R Z2963 u125 125),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1229 u84 84) u86 86),(R u34 Z2122 34),Z3091⟩,⟨⟨(R u1 Z423 1),Z4116,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u90 Z1432 90),Z2270,Z3460⟩,⟨Z650,(R u98 Z1732 98),(R Z2487 u128 128),Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),(R u117 Z2782 117),Z3910⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4051,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1273,(R u98 Z2163 98),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨(R Z507 u66 66),Z4154,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1497 u95 95) u125 125),(R (R u109 Z2323 109) u125 125),Z3536⟩,⟨Z706,Z1789,Z2624,Z3787⟩,⟨(R (R Z966 u81 81) u84 84),Z2011,Z2875,Z3931⟩⟩,⟨⟨⟨Z288,Z4071,Z288,Z288⟩,Z1349,(R Z2221 u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨Z542,(R u90 Z1538 90),(R u109 Z2361 109),Z3589⟩,⟨(R u15 Z781 15),(R u98 Z1827 98),Z2670,Z3832⟩,⟨(R u18 Z1081 18),Z2044,(R u61 Z2919 61),Z3952⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4096,(R u7 Z361 7),(R u7 Z361 7)⟩,Z1399,Z2250,Z3335⟩,⟨Z600,(R (R Z1655 u95 95) u128 128),(R u127 (R u109 Z2420 109) 127),Z3642⟩,⟨Z814,(R u109 Z1893 109),(R u117 Z2738 117),Z3872⟩,⟨(R (R Z1181 u71 71) u95 95),Z2067,Z2968,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4018,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1189,Z2093,Z2994⟩,⟨⟨Z399,Z4101,Z399,Z399⟩,Z1411,Z2256,Z3412⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),(R (R Z2458 u47 47) u64 64),Z3672⟩,⟨Z819,(R u34 Z1911 34),(R (R u117 Z2748 117) u125 125),Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1247,(R u34 Z2134 34),Z3111⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u61 Z1454 61),Z2275,Z3467⟩,⟨(R u109 Z663 109),Z1746,(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨Z935,(R u98 Z1950 98),(R u127 Z2837 127),Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4057,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u90 (R u82 Z1319 82) 90),(R (R Z2193 u47 47) u59 59),(R u61 Z3185 61)⟩,⟨⟨(R u15 Z518 15),Z4163,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1503,Z2329,Z3553⟩,⟨Z719,Z1794,Z2643,Z3800⟩,⟨(R u18 Z982 18),Z2020,(R (R Z2883 u55 55) u64 64),Z3938⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4078,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,(R (R Z1367 u31 31) u59 59),Z2227,(R u127 Z3260 127)⟩,⟨Z558,Z1617,Z2367,Z3615⟩,⟨(R u15 Z786 15),(R u98 Z1838 98),Z2690,Z3849⟩,⟨(R u18 Z1089 18),Z2052,Z2946,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4022,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1197,(R u109 Z2102 109),(R u90 Z3001 90)⟩,⟨⟨(R Z403 u71 71),Z4106,(R Z403 u71 71),(R Z403 u71 71)⟩,(R Z1420 u26 26),Z2261,Z3439⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),Z2466,Z3686⟩,⟨Z823,(R u34 Z1922 34),Z2753,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1260 u26 26),(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4139,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1468 u31 31),(R u109 Z2307 109),Z3495⟩,⟨Z677,Z1764,Z2594,Z3763⟩,⟨Z940,(R (R Z1979 u47 47) u55 55),(R u127 (R u117 Z2846 117) 127),Z3923⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u90 (R u82 Z1328 82) 90),Z2198,Z3196⟩,⟨⟨(R u15 Z525 15),Z4167,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1516,Z2344,Z3572⟩,⟨Z723,Z1799,Z2652,Z3823⟩,⟨(R Z1046 u53 53),Z2029,(R Z2906 u128 128),Z3944⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4082,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,(R Z1388 u95 95),Z2231,Z3319⟩,⟨(R Z563 u79 79),(R (R Z1630 u31 31) u64 64),Z2371,Z3619⟩,⟨Z790,Z1850,(R (R Z2699 u84 84) u114 114),Z3861⟩,⟨(R u7 Z1135 7),Z2056,(R (R Z2959 u123 123) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨Z88,Z4028,Z88,Z88⟩,Z1217,Z2114,(R u90 Z3010 90)⟩,⟨⟨(R u1 Z414 1),Z4112,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1426,Z2267,Z3452⟩,⟨(R u15 Z630 15),(R u34 (R Z1729 u2 2) 34),(R Z2484 u128 128),Z3716⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R Z2776 u53 53),Z3906⟩⟩,⟨⟨⟨Z174,Z4048,Z174,Z174⟩,(R u90 Z1267 90),(R u98 Z2158 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z489,Z4147,Z489,Z489⟩,(R Z1494 u95 95),(R u109 Z2315 109),Z3505⟩,⟨Z694,Z1780,(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨Z963,(R Z2008 u71 71),(R u127 Z2852 127),Z3927⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4067,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u90 (R u82 Z1334 82) 90),Z2218,Z3222⟩,⟨(R u15 Z531 15),(R u90 Z1532 90),(R u109 Z2357 109),Z3579⟩,⟨(R u15 Z778 15),(R u34 Z1810 34),Z2656,Z3829⟩,⟨(R u117 Z1065 117),Z2041,Z2912,Z3948⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4091,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R Z1392 u95 95) u123 123),Z2240,Z3327⟩,⟨Z590,Z1649,(R u127 (R u109 Z2411 109) 127),Z3637⟩,⟨Z795,(R u117 Z1881 117),(R u117 Z2732 117),Z3868⟩,⟨(R Z1178 u71 71),Z2060,(R (R Z2964 u123 123) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4033,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1230 u84 84) u86 86),(R u34 Z2125 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4118,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u90 Z1433 90),Z2271,Z3462⟩,⟨(R u109 Z651 109),(R u98 Z1735 98),Z2488,Z3724⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1943 98),(R u117 Z2787 117),Z3912⟩⟩,⟨⟨⟨Z194,Z4052,Z194,Z194⟩,Z1274,Z2166,Z3177⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R Z1498 u125 125),(R (R u109 Z2325 109) u125 125),Z3539⟩,⟨Z710,Z1790,Z2633,Z3789⟩,⟨(R (R Z967 u81 81) u84 84),Z2013,Z2878,Z3932⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4073,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1355,(R Z2222 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨Z546,(R u90 Z1539 90),(R u109 Z2362 109),Z3591⟩,⟨(R u15 Z782 15),(R u98 Z1828 98),Z2673,Z3833⟩,⟨(R u18 Z1082 18),Z2045,Z2922,Z3953⟩⟩,⟨⟨⟨Z391,Z4097,Z391,Z391⟩,Z1400,Z2252,Z3337⟩,⟨Z607,(R (R Z1656 u95 95) u128 128),(R u127 (R u109 Z2422 109) 127),Z3661⟩,⟨Z815,(R u117 Z1894 117),(R u117 Z2739 117),Z3874⟩,⟨Z1182,Z2068,Z2977,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4019,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1190,Z2094,(R u90 Z2995 90)⟩,⟨⟨(R Z400 u71 71),Z4102,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1412,Z2257,Z3420⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R (R Z2459 u47 47) u64 64),Z3680⟩,⟨Z820,(R u34 Z1916 34),(R (R u117 Z2750 117) u125 125),Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1248,(R u34 Z2135 34),Z3117⟩,⟨⟨(R u65 Z447 65),Z4135,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u61 Z1457 61),(R u109 Z2303 109),Z3488⟩,⟨(R u109 Z664 109),Z1751,(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨Z936,Z1958,(R u127 Z2840 127),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4059,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u90 (R u82 Z1322 82) 90),(R (R Z2195 u47 47) u59 59),(R u61 Z3186 61)⟩,⟨⟨(R u15 Z519 15),Z4164,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1504,Z2341,Z3559⟩,⟨Z720,Z1795,(R Z2645 u123 123),Z3813⟩,⟨(R u18 Z985 18),Z2021,(R (R Z2884 u55 55) u64 64),Z3939⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z4079,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,Z1370,Z2228,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z559 u79 79),Z1623,Z2368,Z3616⟩,⟨(R u15 Z787 15),(R u98 Z1839 98),(R (R Z2695 u84 84) u114 114),Z3854⟩,⟨(R u18 Z1094 18),Z2053,Z2947,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4023,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1200,(R u109 Z2103 109),Z3003⟩,⟨⟨(R Z404 u71 71),Z4108,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u90 Z1421 90),Z2262,Z3445⟩,⟨(R u15 Z619 15),(R u98 (R u65 Z1694 65) 98),Z2472,Z3688⟩,⟨(R Z825 u79 79),(R u34 Z1924 34),Z2767,Z3903⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4044,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u90 Z1262 90),(R u98 Z2151 98),(R Z3121 u123 123)⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,Z1479,(R u109 Z2309 109),Z3496⟩,⟨Z681,Z1765,Z2604,Z3764⟩,⟨Z960,Z2005,(R u127 (R u117 Z2847 117) 127),Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u90 (R u82 Z1329 82) 90),Z2203,(R Z3203 u64 64)⟩,⟨Z528,(R u90 Z1527 90),Z2345,Z3575⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 Z1800 34),Z2653,Z3826⟩,⟨(R Z1048 u53 53),Z2031,(R Z2907 u128 128),Z3945⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4085,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1389 u95 95) u123 123),Z2233,Z3321⟩,⟨Z565,(R (R Z1631 u31 31) u64 64),Z2374,Z3620⟩,⟨Z791,Z1852,(R u117 Z2727 117),Z3863⟩,⟨(R (R Z1151 u31 31) u55 55),Z2057,(R (R Z2960 u123 123) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4030,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1218,Z2117,Z3071⟩,⟨⟨(R u1 Z415 1),Z4113,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1427,Z2268,Z3454⟩,⟨(R u15 Z632 15),(R u98 Z1730 98),(R Z2485 u128 128),Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R Z2778 u53 53),Z3907⟩⟩,⟨⟨⟨Z176,Z4049,Z176,Z176⟩,(R u90 Z1268 90),(R u98 Z2160 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u90 Z497 90),Z4149,(R u90 Z497 90),(R u90 Z497 90)⟩,(R (R Z1495 u95 95) u125 125),(R u109 Z2317 109),Z3517⟩,⟨Z695,Z1781,(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2009 u71 71),Z2859,Z3928⟩⟩,⟨⟨⟨Z267,Z4068,Z267,Z267⟩,(R u90 Z1337 90),(R Z2219 u123 123),Z3223⟩,⟨Z532,(R u90 Z1533 90),(R u109 Z2358 109),Z3581⟩,⟨(R u15 Z779 15),(R u34 Z1812 34),Z2664,Z3830⟩,⟨(R u117 Z1069 117),Z2042,(R u61 Z2917 61),Z3949⟩⟩,⟨⟨⟨(R u15 (R u7 Z320 7) 15),Z4092,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,(R (R Z1393 u95 95) u123 123),Z2241,Z3328⟩,⟨Z592,(R Z1653 u95 95),(R u127 Z2414 127),Z3639⟩,⟨Z796,(R u117 (R u109 Z1886 109) 117),(R u117 Z2733 117),Z3869⟩,⟨(R (R Z1179 u71 71) u95 95),Z2063,Z2965,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1231 u84 84) u86 86),(R u34 Z2128 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4120,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u90 Z1436 90),Z2272,Z3463⟩,⟨Z652,(R u98 Z1736 98),(R Z2513 u53 53),Z3745⟩,⟨Z917,(R u98 Z1944 98),Z2793,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4053,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1277,Z2170,(R u61 Z3182 61)⟩,⟨⟨(R u15 Z513 15),Z4156,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1499 u95 95) u125 125),(R (R u109 Z2326 109) u125 125),Z3540⟩,⟨Z713,Z1791,Z2636,Z3791⟩,⟨(R u18 Z972 18),Z2014,(R (R Z2880 u55 55) u64 64),Z3934⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4075,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R (R Z1363 u31 31) u59 59),Z2223,(R (R Z3227 u125 125) u128 128)⟩,⟨Z547,Z1542,(R u109 Z2363 109),Z3596⟩,⟨(R u15 Z783 15),(R u98 Z1829 98),Z2678,Z3842⟩,⟨(R u18 Z1083 18),Z2046,(R u61 Z2929 61),Z3955⟩⟩,⟨⟨⟨Z392,Z4098,Z392,Z392⟩,Z1401,Z2253,Z3339⟩,⟨Z609,(R (R Z1657 u95 95) u128 128),(R u127 Z2425 127),Z3665⟩,⟨Z816,(R u117 (R u109 Z1898 109) 117),(R u117 Z2742 117),Z3875⟩,⟨Z1184,Z2080,(R Z2989 u26 26),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1191,(R u109 Z2096 109),Z2997⟩,⟨⟨(R Z401 u71 71),Z4103,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1413,Z2258,Z3434⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),(R (R Z2460 u47 47) u64 64),Z3683⟩,⟨Z821,(R u34 Z1917 34),(R (R u117 Z2751 117) u125 125),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1251,(R u34 Z2137 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u61 Z1465 61),(R u109 Z2304 109),Z3489⟩,⟨(R Z665 u79 79),Z1752,(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨Z937,(R u7 Z1965 7),(R u127 Z2841 127),Z3920⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4061,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u90 (R u82 Z1323 82) 90),(R (R Z2196 u47 47) u59 59),(R u61 Z3187 61)⟩,⟨⟨Z522,Z4165,Z522,Z522⟩,Z1514,Z2342,Z3560⟩,⟨Z721,Z1796,(R Z2646 u123 123),Z3816⟩,⟨Z1023,Z2025,Z2897,Z3941⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4080,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1375,Z2229,Z3317⟩,⟨(R Z560 u79 79),(R (R Z1628 u31 31) u64 64),Z2369,Z3617⟩,⟨Z788,(R u98 Z1840 98),(R (R Z2696 u84 84) u114 114),Z3858⟩,⟨(R u18 Z1095 18),Z2054,Z2948,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4025,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,Z2106,(R u90 Z3004 90)⟩,⟨⟨Z406,Z4110,Z406,Z406⟩,(R u90 Z1423 90),Z2265,Z3446⟩,⟨(R u15 Z620 15),(R u98 (R u65 Z1695 65) 98),Z2476,Z3703⟩,⟨(R Z826 u79 79),Z1929,Z2768,Z3904⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4046,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u90 Z1264 90),(R u98 Z2154 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R (R Z483 u2 2) u26 26),Z4141,(R (R Z483 u2 2) u26 26),(R (R Z483 u2 2) u26 26)⟩,Z1481,(R u109 Z2311 109),Z3498⟩,⟨Z690,Z1770,(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨Z961,(R Z2006 u71 71),(R u127 Z2849 127),Z3925⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u90 (R u82 Z1331 82) 90),Z2211,Z3220⟩,⟨(R u15 Z529 15),Z1529,(R Z2354 u45 45),Z3577⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1802 34),Z2654,Z3827⟩,⟨Z1063,Z2039,(R Z2909 u128 128),Z3946⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4086,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,(R (R Z1390 u95 95) u123 123),Z2235,Z3323⟩,⟨Z571,Z1643,Z2375,Z3632⟩,⟨Z792,(R (R Z1877 u45 45) u53 53),(R u117 Z2729 117),Z3864⟩,⟨Z1156,Z2058,(R (R Z2961 u123 123) u125 125),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1228,(R u34 Z2119 34),Z3086⟩,⟨⟨(R u1 Z421 1),Z4115,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1430,Z2269,Z3458⟩,⟨(R Z643 u45 45),(R u98 Z1731 98),(R Z2486 u128 128),Z3721⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),(R u117 Z2781 117),Z3909⟩⟩,⟨⟨⟨Z185,Z4050,Z185,Z185⟩,(R u90 Z1271 90),(R u98 Z2161 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z498,Z4151,Z498,Z498⟩,(R (R Z1496 u95 95) u125 125),(R u109 Z2320 109),Z3524⟩,⟨Z701,Z1782,Z2623,Z3784⟩,⟨(R (R Z965 u81 81) u84 84),(R Z2010 u71 71),Z2871,Z3929⟩⟩,⟨⟨⟨Z275,Z4070,Z275,Z275⟩,Z1341,(R Z2220 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z541,Z1536,(R u109 Z2359 109),Z3582⟩,⟨(R u15 Z780 15),(R u98 Z1826 98),Z2665,Z3831⟩,⟨(R (R Z1070 u81 81) u86 86),Z2043,(R u61 Z2918 61),Z3950⟩⟩,⟨⟨⟨(R u7 Z357 7),Z4095,(R u7 Z357 7),(R u7 Z357 7)⟩,Z1394,Z2242,Z3333⟩,⟨Z598,(R (R Z1654 u95 95) u128 128),(R u127 Z2416 127),Z3641⟩,⟨Z797,(R u117 (R u109 Z1892 109) 117),(R u117 Z2736 117),Z3871⟩,⟨(R (R Z1180 u71 71) u95 95),Z2064,Z2966,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4035,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1234 u84 84) u86 86),(R u34 Z2131 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4121,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1439,Z2273,Z3464⟩,⟨(R u109 Z653 109),(R u98 Z1739 98),(R u117 Z2525 117),Z3756⟩,⟨Z926,(R u98 Z1948 98),(R (R Z2805 u86 86) u114 114),Z3915⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4054,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1280,Z2179,(R u61 Z3183 61)⟩,⟨⟨Z516,Z4157,Z516,Z516⟩,Z1500,(R (R u109 Z2327 109) u125 125),Z3542⟩,⟨Z715,Z1792,(R Z2641 u123 123),Z3792⟩,⟨(R u18 Z974 18),Z2016,(R (R Z2881 u55 55) u64 64),Z3936⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4076,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,(R (R Z1364 u31 31) u59 59),Z2224,(R Z3228 u125 125)⟩,⟨Z548,(R u90 Z1545 90),(R u109 Z2364 109),Z3613⟩,⟨(R u15 Z784 15),(R u98 Z1836 98),Z2679,Z3847⟩,⟨(R u18 Z1087 18),Z2047,(R u61 Z2931 61),Z3957⟩⟩,⟨⟨⟨Z395,Z4099,Z395,Z395⟩,Z1402,Z2254,Z3352⟩,⟨Z612,Z1659,Z2435,Z3668⟩,⟨Z817,Z1905,(R u117 Z2745 117),Z3881⟩,⟨Z1186,(R Z2089 u45 45),(R Z2990 u26 26),Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

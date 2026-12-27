import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2249531 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1515577) (lf 120960977551514) (lf 3342661)) (node (lf 7674638256168252833928) (lf 127008023060679) (lf 66528037642343) (lf 3252619)) (node (lf 119857237680274) (lf 15906480269) (lf 132506990739632) (lf 119857237680274)) (node (lf 352267) (lf 14295916693) (lf 139104664527069) (lf 352267))) (node (node (lf 92919001325703) (lf 172627352502314) (lf 139103053766861) (lf 3490135)) (node (lf 29139004497941) (lf 14564270279) (lf 1117024664621465800) (lf 3473791)) (node (lf 8117288054694580748428) (lf 7583965263) (lf 2007157) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 119311441649815) (lf 3162371) (lf 15906349229))) (node (node (lf 13624254603) (lf 16980091037) (lf 6241853521) (lf 3309923)) (node (lf 117657945956486) (lf 12175256455500821782538) (lf 1941613) (lf 126454307012636)) (node (lf 1482921) (lf 1728595) (lf 139104933028021) (lf 1482921)) (node (lf 132503030800529) (lf 8120901717) (lf 3522845) (lf 132503030800529))) (node (node (lf 139271) (lf 1745097) (lf 15705358563) (lf 3342701)) (node (lf 6789122479188201341064) (lf 1679437) (lf 139104396091597) (lf 131955220676686)) (node (lf 3825606697) (lf 133605361377491) (lf 136905641238713) (lf 3825606697)) (node (lf 12416622771) (lf 1117012018828214424) (lf 3211577) (lf 12416622771)))) (node (node (node (lf 9799024774) (lf 8120639529) (lf 6241869901) (lf 3244363)) (node (lf 5570256915) (lf 118211393151111) (lf 66527500754985) (lf 3449251)) (node (lf 33537319477275) (lf 5436465227) (lf 1990771) (lf 33537319477275)) (node (lf 11544125578) (lf 14832803989) (lf 139104597409980) (lf 11544125578))) (node (node (lf 110512261177481) (lf 1548349) (lf 139103053652125) (lf 3391835)) (node (lf 99516339658901) (lf 15638077641) (lf 1925227) (lf 113259361976336)) (node (lf 8117414157133615890572) (lf 7583965257) (lf 68727597867093) (lf 8117414157133615890572)) (node (lf 166029477363750) (lf 118761685926038) (lf 3293443) (lf 166029477363750))) (node (node (lf 909820593553113227) (lf 1548473) (lf 12987084340327049003088) (lf 3424615)) (node (lf 48930482233367) (lf 129206509478091) (lf 68726792478765) (lf 138548935098396)) (node (lf 335911) (lf 63227623530515) (lf 1135043461982863540) (lf 335911)) (node (lf 434227) (lf 5973286937) (lf 3178789) (lf 434227))) (node (node (lf 1216014781417340934) (lf 47834058006599) (lf 57731273252903) (lf 3441009)) (node (lf 7969822190145161576584) (lf 6241787981) (lf 1135037413930401964) (lf 119861129461846)) (node (lf 12416524455) (lf 981902380739747986) (lf 136905573990584) (lf 12416524455)) (node (lf 12685090997) (lf 51133398212635) (lf 3391803) (lf 12685090997)))) (node (node (node (lf 4765048839) (lf 16711622837) (lf 8389369941) (lf 3457359)) (node (lf 12013707411) (lf 1035941177416278150) (lf 132506789404873) (lf 3375485)) (node (lf 51131384602653) (lf 114363102478534) (lf 1666395641519816754) (lf 51131384602653)) (node (lf 7315365933) (lf 48934106587159) (lf 1056863) (lf 7315365933))) (node (node (lf 1138699) (lf 8389107757) (lf 1135028616763637916) (lf 3375457)) (node (lf 1237015) (lf 15638012041) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 2214797329) (lf 114912858316945) (lf 13724936103172250435636) (lf 2214797329)) (node (lf 3288670225) (lf 1777753) (lf 3482023) (lf 3288670225))) (node (node (lf 112710479093899) (lf 1515681) (lf 12987084340326780502048) (lf 3359083)) (node (lf 119307280507029) (lf 129206375243915) (lf 13429734148749316948012) (lf 1884262)) (node (lf 6912532487) (lf 63228026183699) (lf 2039929) (lf 6912532487)) (node (lf 942131) (lf 119311441764505) (lf 3326245) (lf 942131))) (node (node (lf 5436219409) (lf 47834057990151) (lf 1612345298024710182) (lf 3539313)) (node (lf 1946378251) (lf 14832738507) (lf 13577380161132188991568) (lf 131956025983066)) (node (lf 11879653513) (lf 5973385299) (lf 68727329366109) (lf 11879653513)) (node (lf 16443220149) (lf 12765570287405265141786) (lf 3244349) (lf 16443220149)))) (node (node (node (lf 11208417415) (lf 16711622809) (lf 8389369885) (lf 3342675)) (node (lf 14161207443) (lf 7047028807) (lf 136905372803273) (lf 3359103)) (node (lf 103914386137229) (lf 1712209) (lf 134156727894226) (lf 103914386137229)) (node (lf 15906218155) (lf 12617996333166656798742) (lf 1056893) (lf 15906218155))) (node (node (lf 5033385995) (lf 12685058205) (lf 6376087639) (lf 3490145)) (node (lf 118207768879251) (lf 58829979639883) (lf 129758144512170) (lf 138548666662936)) (node (lf 10805813393) (lf 132505178579089) (lf 139104664576213) (lf 10805813393)) (node (lf 11879686289) (lf 8120901719) (lf 3211535) (lf 11879686289))) (node (node (lf 112711552966797) (lf 630857) (lf 194620672491619) (lf 3506539)) (node (lf 101715094446217) (lf 129207314768011) (lf 132507057873101) (lf 2031736)) (node (lf 15436406918) (lf 133605092925651) (lf 13872528070710125199416) (lf 15436406918)) (node (lf 3825639475) (lf 136903762026649) (lf 3408183) (lf 3825639475))) (node (node (lf 936836693155217544) (lf 12027736550504451858438) (lf 127558852821158) (lf 3539315)) (node (lf 10404368996933625331722) (lf 15906513101) (lf 132507057856721) (lf 133057014022256)) (node (lf 8560118009301034123400) (lf 7852499029) (lf 14020102025498824900700) (lf 8560118009301034123400)) (node (lf 170428060811302) (lf 120410684874907) (lf 3195205) (lf 170428060811302))))) (node (node (node (node (lf 1138823) (lf 3825639449) (lf 120410617757850) (lf 3162439)) (node (lf 1204243) (lf 118210990497927) (lf 62129454243913) (lf 3375481)) (node (lf 119857237680266) (lf 8707854109071898132620) (lf 132506990543024) (lf 119857237680266)) (node (lf 876587) (lf 14832836821) (lf 139104664527037) (lf 876587))) (node (node (lf 110511187370119) (lf 172627352502298) (lf 121510733389981) (lf 3539287)) (node (lf 86321931657363) (lf 15638012103) (lf 1080992019110232232) (lf 3506559)) (node (lf 8117414157133615939732) (lf 5436465169) (lf 68727597867123) (lf 8117414157133615939732)) (node (lf 15906218125) (lf 118211661586583) (lf 3187075) (lf 15906218125))) (node (node (lf 11476885643) (lf 139100905971869) (lf 6241853473) (lf 3342691)) (node (lf 117657878806662) (lf 12175328513094859710474) (lf 68727060930667) (lf 128653330300956)) (node (lf 1482925) (lf 50033618231379) (lf 136905641074869) (lf 1482925)) (node (lf 16174686353) (lf 5973385241) (lf 3178785) (lf 16174686353))) (node (node (lf 647185) (lf 1745101) (lf 16242229475) (lf 3285391)) (node (lf 7969714099905612644488) (lf 5436448843) (lf 139104396091565) (lf 133054732320846)) (node (lf 7046832169) (lf 120410953375891) (lf 136904835801273) (lf 7046832169)) (node (lf 12685058227) (lf 1794139) (lf 3277113) (lf 12685058227)))) (node (node (node (lf 188423) (lf 8120639513) (lf 8389369947) (lf 3293515)) (node (lf 82814444134824463330082835) (lf 127007486173319) (lf 66528037642313) (lf 3539321)) (node (lf 51129505521691) (lf 12322848423588720623686) (lf 64329148424243) (lf 51129505521691)) (node (lf 15704875146) (lf 16443416725) (lf 139104597278908) (lf 15704875146))) (node (node (lf 110512261243017) (lf 4094074909) (lf 1135028616763703500) (lf 3490139)) (node (lf 117108525703317) (lf 14027399305) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 1318945) (lf 5436416017) (lf 68727597867061) (lf 1318945)) (node (lf 1450033) (lf 972895731106496662) (lf 3326211) (lf 1450033))) (node (node (lf 86321394720907) (lf 1548465) (lf 12986931216839938277408) (lf 3457383)) (node (lf 48932092846103) (lf 113813212455051) (lf 68727060930637) (lf 1687630)) (node (lf 6912548903) (lf 63228026216531) (lf 1117027414004367540) (lf 6912548903)) (node (lf 7717953587) (lf 8120901657) (lf 3195173) (lf 7717953587))) (node (node (lf 1187857) (lf 56630151028807) (lf 1612345848116297798) (lf 3457393)) (node (lf 7969822190145161560200) (lf 7315529805) (lf 1135039063399170220) (lf 136353804124246)) (node (lf 11342766217) (lf 1089988771796639890) (lf 1121530463204868280) (lf 11342766217)) (node (lf 12416622741) (lf 12765570287955625001034) (lf 3473723) (lf 12416622741)))) (node (node (node (lf 10134560903) (lf 136901614280857) (lf 6241820701) (lf 3490127)) (node (lf 14161191059) (lf 1035945575462789254) (lf 132506789404841) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 13960339658) (lf 1666395641519685682) (lf 85837127663781805736280084)) (node (lf 11879686315) (lf 48934106488855) (lf 25636634718) (lf 11879686315))) (node (node (lf 221195) (lf 8389107741) (lf 778331) (lf 3408225)) (node (lf 5838675991) (lf 8560262142083443769480) (lf 130307900334283) (lf 119856968712216)) (node (lf 1297054836503805968) (lf 132505178595529) (lf 139104933028083) (lf 1297054836503805968)) (node (lf 7583703081) (lf 5973401685) (lf 3514795) (lf 7583703081))) (node (node (lf 95118293082253) (lf 1450145) (lf 12987084339227268874272) (lf 3391851)) (node (lf 101715094462601) (lf 129207314800843) (lf 13429788191944845393964) (lf 1917034)) (node (lf 127004935774343) (lf 12470512451469814947858) (lf 66528306077785) (lf 127004935774343)) (node (lf 12081062034) (lf 136903762043081) (lf 3359023) (lf 12081062034))) (node (node (lf 97316510998665) (lf 56630151012359) (lf 128108608643271) (lf 3359091)) (node (lf 6107144219) (lf 15906480331) (lf 13577380161132188991536) (lf 136354072559706)) (node (lf 15637815465) (lf 7852433491) (lf 68727329366077) (lf 15637815465)) (node (lf 16443154581) (lf 121510733439179) (lf 3350935) (lf 16443154581)))) (node (node (node (lf 13355901063) (lf 4094058523) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 12013756563) (lf 5973352521) (lf 136905372803241) (lf 3383707)) (node (lf 121506572181645) (lf 5436465229) (lf 134156727894194) (lf 121506572181645)) (node (lf 12685025453) (lf 12617996332616565440534) (lf 8658034801) (lf 12685025453))) (node (node (lf 5033517067) (lf 16980091061) (lf 6376087631) (lf 3514795)) (node (lf 118207768879239) (lf 50033081278475) (lf 1062978719843958954) (lf 1277980)) (node (lf 10805780625) (lf 132505178546321) (lf 139104664576181) (lf 10805780625)) (node (lf 16174686381) (lf 5973401625) (lf 3490067) (lf 16174686381))) (node (node (lf 918828891648401546) (lf 696397) (lf 194621209362531) (lf 3178861)) (node (lf 119307280490633) (lf 981897982156300426) (lf 132507057873069) (lf 2064508)) (node (lf 1384489) (lf 118211795902611) (lf 13872528070710125068344) (lf 1384489)) (node (lf 4094074931) (lf 136903761928345) (lf 3424567) (lf 4094074931))) (node (node (lf 936845489248239752) (lf 118211393167559) (lf 127558852591782) (lf 3277173)) (node (lf 120407060603027) (lf 14027432077) (lf 132507057856689) (lf 136355548954736)) (node (lf 1400875) (lf 14564368595) (lf 14020102025498824900668) (lf 1400875)) (node (lf 170428060811286) (lf 120960977617098) (lf 3227973) (lf 170428060811286))))) (node (node (node (node (lf 1204359) (lf 8120639541) (lf 1810525) (lf 3211591)) (node (lf 1812127763) (lf 127007083520135) (lf 62129454243881) (lf 3408249)) (node (lf 119857170497674) (lf 1695823) (lf 132506722107568) (lf 119857170497674)) (node (lf 7181000715) (lf 16443449557) (lf 139104127525053) (lf 7181000715))) (node (node (lf 92919001391241) (lf 172627352436762) (lf 139103053766813) (lf 3211609)) (node (lf 117108257235091) (lf 13490512009) (lf 1117020816129196200) (lf 3539327)) (node (lf 8117414157133615939724) (lf 7583965261) (lf 66528306159669) (lf 8117414157133615939724)) (node (lf 8707709976289488486540) (lf 118761685926086) (lf 3195139) (lf 8707709976289488486540))) (node (node (lf 13624369291) (lf 139100905906333) (lf 6241787937) (lf 3359079)) (node (lf 1253401) (lf 12175328519691929477130) (lf 62129722712141) (lf 131951865233436)) (node (lf 12081004712) (lf 63227757764691) (lf 139104664330421) (lf 12081004712)) (node (lf 1080961228892078224) (lf 66526426865689) (lf 3244321) (lf 1080961228892078224))) (node (node (lf 647179) (lf 14228750536) (lf 16242262243) (lf 3375473)) (node (lf 7969822190145161576596) (lf 6241755211) (lf 132507057627309) (lf 136353267253326)) (node (lf 7046897705) (lf 133605092909203) (lf 136905574121688) (lf 7046897705)) (node (lf 12148170901) (lf 51133398278219) (lf 3309881) (lf 12148170901)))) (node (node (node (lf 319495) (lf 11511308765289616048152) (lf 6241869853) (lf 3342667)) (node (lf 10134659219) (lf 127008023044231) (lf 66528037642281) (lf 3187075)) (node (lf 51131384569883) (lf 114912858300615) (lf 63228563054643) (lf 51131384569883)) (node (lf 4094042157) (lf 9003002018649834406036) (lf 139104060407996) (lf 4094042157))) (node (node (lf 900812294115631238) (lf 8389107765) (lf 995415378645057692) (lf 3244381)) (node (lf 954862087250813074) (lf 15638143177) (lf 1630362445917470762) (lf 1245208)) (node (lf 2214830105) (lf 7583965201) (lf 13724918087124272185396) (lf 2214830105)) (node (lf 3288702993) (lf 118761685827734) (lf 3350935) (lf 3288702993))) (node (node (lf 95117487743115) (lf 1548449) (lf 12987084340327049003040) (lf 3506535)) (node (lf 84122774184073) (lf 129207314784459) (lf 68727060930605) (lf 1753174)) (node (lf 319495) (lf 50033618214931) (lf 1135041812513849524) (lf 319495)) (node (lf 63225475784723) (lf 103972048106303450790821912) (lf 3227941) (lf 63225475784723))) (node (node (lf 3288604689) (lf 56630687899719) (lf 1612345848116297766) (lf 3482023)) (node (lf 1269787) (lf 7315628109) (lf 1974385) (lf 126458467762266)) (node (lf 15637749927) (lf 1089990970819895442) (lf 136904768684216) (lf 15637749927)) (node (lf 16443187381) (lf 12765570287955625000986) (lf 3506491) (lf 16443187381)))) (node (node (node (lf 11208302727) (lf 12416524441) (lf 8389369933) (lf 3539279)) (node (lf 10403111059) (lf 1646665) (lf 136904835915977) (lf 3416479)) (node (lf 103914386186389) (lf 13960339654) (lf 1666395090623021106) (lf 103914386186389)) (node (lf 12684992683) (lf 12617996333166656897094) (lf 8658067577) (lf 12684992683))) (node (node (lf 614411) (lf 68723570810909) (lf 778327) (lf 3440993)) (node (lf 5838659603) (lf 1663051) (lf 130307900137643) (lf 131951596797976)) (node (lf 88521223381137) (lf 114912858284177) (lf 136905641320661) (lf 88521223381137)) (node (lf 7583703057) (lf 66526426882133) (lf 3547567) (lf 7583703057))) (node (node (lf 112710479126669) (lf 12416589985) (lf 1859683) (lf 3441003)) (node (lf 119307280507017) (lf 120410416439435) (lf 13429788193594314162220) (lf 1966192)) (node (lf 11275657350) (lf 12470512453668838203410) (lf 66528305946681) (lf 11275657350)) (node (lf 16241811602) (lf 119311441666201) (lf 3522863) (lf 16241811602))) (node (node (lf 114910844559497) (lf 56630687883271) (lf 128108608413863) (lf 3391859)) (node (lf 6107127827) (lf 13758980237) (lf 13577380161132188794928) (lf 138553095848026)) (node (lf 15637881001) (lf 6241853525) (lf 68727329235005) (lf 15637881001)) (node (lf 9002857885867424759956) (lf 121510733439131) (lf 3547567) (lf 9002857885867424759956)))) (node (node (node (lf 13356032135) (lf 4093992987) (lf 139103053766869) (lf 3408215)) (node (lf 14161240211) (lf 7047159881) (lf 132506789159081) (lf 3408255)) (node (lf 121508719730837) (lf 62127843434573) (lf 134156727763122) (lf 121508719730837)) (node (lf 11879686285) (lf 119311441748167) (lf 1056889) (lf 11879686285))) (node (node (lf 10403029131) (lf 12684992669) (lf 6376054863) (lf 3539297)) (node (lf 83573018345606) (lf 58829174300683) (lf 129758144315562) (lf 113260167282716)) (node (lf 160532187676712) (lf 941365585509941392) (lf 134706483601589) (lf 160532187676712)) (node (lf 11879653521) (lf 66526426882121) (lf 3244315) (lf 11879653521))) (node (node (lf 918828892453707914) (lf 178126521466952) (lf 194621209395299) (lf 3244397)) (node (lf 119309428007061) (lf 1053955576194228362) (lf 139104127639757) (lf 119860592590926)) (node (lf 3288670247) (lf 133605361361107) (lf 13872528070709319761976) (lf 3288670247)) (node (lf 4094107701) (lf 1117012018962530504) (lf 3473719) (lf 4094107701))) (node (node (lf 936845490254913676) (lf 127007486189767) (lf 127008761233574) (lf 3309941)) (node (lf 120407060603019) (lf 15906611405) (lf 132506789224625) (lf 138554572243056)) (node (lf 368683) (lf 14832804051) (lf 14020102025498824769596) (lf 368683)) (node (lf 170428060712982) (lf 990912328639266970) (lf 3260741) (lf 170428060712982))))) (node (node (node (node (lf 1204363) (lf 3825541145) (lf 6241869909) (lf 3162443)) (node (lf 5570224147) (lf 127008023109831) (lf 66527500755017) (lf 3424633)) (node (lf 1286173) (lf 44535523139655) (lf 1085497268139327664) (lf 1286173)) (node (lf 129204227498123) (lf 16443482325) (lf 139104597410012) (lf 129204227498123))) (node (node (lf 110511187435657) (lf 172626681348122) (lf 139103053717661) (lf 3359067)) (node (lf 99516339626131) (lf 14564335817) (lf 1117024664621220008) (lf 1179664)) (node (lf 8117414155484147122316) (lf 5436448785) (lf 68727329415221) (lf 8117414155484147122316)) (node (lf 3288686631) (lf 972895731106496662) (lf 3227907) (lf 3288686631))) (node (node (lf 13624500363) (lf 1135011022027194524) (lf 5973352481) (lf 3408231)) (node (lf 31338296188951) (lf 120410416455883) (lf 62129722712109) (lf 136349911810076)) (node (lf 1368103) (lf 63228026200147) (lf 1135043461982863572) (lf 1368103)) (node (lf 1466419) (lf 8120901705) (lf 3293473) (lf 1466419))) (node (node (lf 647175) (lf 1630279) (lf 1892455) (lf 3408241)) (node (lf 7969822186296669536392) (lf 7315497035) (lf 1080994218401956012) (lf 138552290541646)) (node (lf 11879653543) (lf 133605361344659) (lf 136905574121656) (lf 11879653543)) (node (lf 16443154611) (lf 51133398278171) (lf 3359035) (lf 16443154611)))) (node (node (node (lf 581639) (lf 12416622745) (lf 68725718605853) (lf 3359055)) (node (lf 10403094675) (lf 963883583378350214) (lf 136905372803303) (lf 3219847)) (node (lf 33537319477269) (lf 114363102478534) (lf 1666395641519816786) (lf 33537319477269)) (node (lf 7315267629) (lf 48934106587207) (lf 1139544861982818492) (lf 7315267629))) (node (node (lf 900812294652502150) (lf 4094009373) (lf 1135028616763703452) (lf 3318163)) (node (lf 954862087519248530) (lf 14564270217) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 2214830097) (lf 132505178595533) (lf 13724936101522781667380) (lf 2214830097)) (node (lf 7583703085) (lf 118211594469526) (lf 3449251) (lf 7583703085))) (node (node (lf 95118293049483) (lf 1515697) (lf 12987084340327048937504) (lf 3539303)) (node (lf 101715094462613) (lf 120410282221707) (lf 68726792233005) (lf 1785946)) (node (lf 843815) (lf 63227757748243) (lf 1135043461982617780) (lf 843815)) (node (lf 417811) (lf 136903762043093) (lf 3309861) (lf 417811))) (node (node (lf 5436088337) (lf 56630687948871) (lf 1612345848116068390) (lf 3506545)) (node (lf 1946378259) (lf 14027432139) (lf 62129722695729) (lf 128657491050586)) (node (lf 12416589993) (lf 1089990970954113170) (lf 2072701) (lf 12416589993)) (node (lf 12685058197) (lf 12765570287955624935450) (lf 3522875) (lf 12685058197)))) (node (node (node (lf 13355786375) (lf 16711622825) (lf 6241755165) (lf 3162451)) (node (lf 12013723795) (lf 5973286983) (lf 136904835915945) (lf 3441021)) (node (lf 103914386186381) (lf 13893189830) (lf 134706483716307) (lf 103914386186381)) (node (lf 11611234445) (lf 12617996333166656897046) (lf 8658067569) (lf 11611234445))) (node (node (lf 2885902347) (lf 11658900734476825231388) (lf 778319) (lf 3473761)) (node (lf 5838659591) (lf 50033081294923) (lf 129758144512202) (lf 136349643374616)) (node (lf 10805813401) (lf 132505178595473) (lf 136905641320629) (lf 10805813401)) (node (lf 62125695639569) (lf 5973401673) (lf 3383707) (lf 62125695639569))) (node (node (lf 112711552868493) (lf 103366442483872) (lf 63229100089443) (lf 3457387)) (node (lf 119309428007063) (lf 129206509461643) (lf 139104396091627) (lf 1982578)) (node (lf 126455112851590) (lf 120410953392339) (lf 13872528070710125199448) (lf 126455112851590)) (node (lf 1482805) (lf 136903762043033) (lf 3359031) (lf 1482805))) (node (node (lf 792721505079361672) (lf 12027664488512367419398) (lf 127558852821190) (lf 3424627)) (node (lf 6107127819) (lf 14832771277) (lf 13577380161131920359472) (lf 131957099724906)) (node (lf 15637749897) (lf 7852466261) (lf 68726792364093) (lf 15637749897)) (node (lf 3825623063) (lf 121510733373595) (lf 3178821) (lf 3825623063)))) (node (node (node (lf 84122371432583) (lf 3422904347) (lf 121510733455517) (lf 3424599)) (node (lf 14161436819) (lf 14027399367) (lf 136904835670185) (lf 3441023)) (node (lf 6936696433977169445004) (lf 5436465225) (lf 133605831098546) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 119311441748119) (lf 1056881) (lf 15906250925))) (node (node (lf 11476770955) (lf 16980091053) (lf 6376071249) (lf 3162467)) (node (lf 117657945956498) (lf 58829979607051) (lf 129207784521898) (lf 119857237147676)) (node (lf 1417385) (lf 1080978823225868432) (lf 139104933028053) (lf 1417385)) (node (lf 16174686377) (lf 66526426882073) (lf 3293467) (lf 16174686377))) (node (node (lf 139275) (lf 1679561) (lf 133606435250403) (lf 3309933)) (node (lf 119309428007049) (lf 1053962173263995018) (lf 139104127639725) (lf 128656685744206)) (node (lf 3825541159) (lf 133604958691475) (lf 136905641238745) (lf 3825541159)) (node (lf 7852204085) (lf 977398781112287384) (lf 3522871) (lf 7852204085))) (node (node (lf 936845490254913672) (lf 113812943986823) (lf 1908841) (lf 3342709)) (node (lf 85772310036618) (lf 14832738445) (lf 132506990739664) (lf 85772310036618)) (node (lf 7181017131) (lf 16443416787) (lf 14020102025498287898684) (lf 7181017131)) (node (lf 170427658059798) (lf 120960977617050) (lf 3293509) (lf 170427658059798))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc2a37fc3610749 0x1c0e1908701886e 0xc4a382c2a704c9 0x1912383c317053e) (w 0xcc418947098d36 0x1c3634486868e17 0x11da387c2a707c1 0xf54132471188be)) (q (w 0x174e34d85d28e27 0x114434386890c69 0x1a1e24085568c6b 0x1c562db86990b25) (w 0x1a6238bc69b0d05 0x164c31886998d36 0x1a0a38dc4510e33 0x1a1c235871d8e12))) (q (q (w 0x1a6c2f3471f8902 0x1b5419686a68bcf 0x17fc31785ce8e43 0x192a391c25d027a) (w 0x1c9e23887258b62 0x164c34cc6990d05 0x175a395c6870e53 0xb4c1fd47178e2e)) (q (w 0x1cbe1d183168e5b 0xc5a398c16d094d 0xbbc38247338512 0xc5239bc3150e6b) (w 0x1a6c332473985de 0xcc419a82648e77 0x1cfe16582648e7b 0x134c2fd86810cb9)))) (q (q (q (w 0x53c0d4474184ba 0x1d1618c83148e87 0xeb23a3c6a30b25 0x10d437447498176) (w 0x1cdc18b46e98866 0x1d2e16a83168e6f 0x153a3a6c4330d9d 0x8b42bd474f83da)) (q (w 0x13ca3a8c5950a56 0xeb23a9c1b3091a 0x19123aac29f054e 0x992322c4f10e76) (w 0x1cee14f8291065e 0x13fa3abc1e103a5 0xf5c2b6475989ae 0x1d76299851c8eb7))) (q (q (w 0x18ce34986950c65 0x1b6a3afc5b70d21 0x18ec31c47618482 0x184633686108ec7) (w 0x176a309c63b0c25 0x1a6c31345af8b5e 0x17b2313c6310bb7 0x1a542f445b38b66)) (q (w 0x16ce2d9862a8bd3 0xc3a2f6c5db0d21 0x1a7c2c94765850e 0x108416384008d3f) (w 0x1c4e1e887128ecf 0x40608180070201 0x40e365843d0d99 0x187a3b4c69b0bad))))) (q (q (q (q (w 0x1a6c30d461f8d12 0x1dae04a80c28c37 0x9922eac5b50ba9 0x186c318476d8842) (w 0x1dc634a86928edf 0x172a3b9c3d70ad1 0x178609e85e10d1e 0x17423bac5f704b9)) (q (w 0xffa2d6c13d0b5a 0x14cc2b445d18132 0x1de631984528eef 0x12e23bdc5330a35) (w 0x1a6c307477d88be 0x18a634a86288c1f 0xa1c18a461d8c3a 0x1e0613d83148eff))) (q (q (w 0x1b623c1c5330ac9 0x138428147858b3a 0x1e2616a83fa8f0f 0x1b323c5c48108dd) (w 0x115c369478d886a 0xea23c8c6d70f1f 0x14121adc3d106b6 0x12923c9c16702da)) (q (w 0x1e5628185010552 0x1bea351c63b0d45 0x14123cbc59f0b3a 0xcfa3ccc2a7055a) (w 0xc5418b82a705de 0x1e762d8866a8f37 0x1e7e02284bd08c9 0x1e860ca81a10979)))) (q (q (q (w 0xcfa3d1c2f909d5 0x19423d2c26104c6 0x1e9e34186518d36 0x8923d4c28b0629) (w 0x19da3d5c2330306 0xfc03b47ad8d12 0x1a6e34d86728f5f 0xe9a3d8c2890629)) (q (w 0x1a6c33247b386ae 0x19d434a85d88d37 0x19ce3af86728bb3 0x74411985110afa) (w 0x179c341475f8b22 0x15e43b886848f6b 0x1a342d046858ab2 0x4f400085c90f6f))) (q (q (w 0x1eee1e5855a8f73 0x19d23dec5230db1 0x17640fd46758d2a 0xabc01645d98a22) (w 0x1ef63de86da8f7f 0x16862d185a10001 0x7ea2d1c29f0525 0x1a0c0e385b70bae)) (q (w 0x175e00d83148b6f 0x15723e0c5230a25 0xc4a38bc1fd0e2e 0x7f22d1c3170b46) (w 0xccc13247c3829e 0x16d62da85ee8f8b 0x164420c82330af9 0x1f1e16984b68bdf)))))) (q (q (q (q (q (w 0x11c23ddc20b0f75 0x179c34847c9829e 0x16c42ee47cb8446 0x1f3616b83168b63) (w 0x1f3e0218045097d 0x13da3e8c2d3062d 0x16443e9c32d036a 0x1f5e26b84b88fab)) (q (w 0xb4c3ecc4370d95 0x14842c347db8e9a 0x1484114858a8fbb 0x1f8626b85868fbf) (w 0xfec3b6c41d0ed9 0x1f961c2854a8fc7 0xe9e38980b9074d 0x1f9e28784c10fb9))) (q (q (w 0x10143f4c5210b15 0x195e33686568fd7 0x7c42c345eb8bd6 0x16c432547ed8b1a) (w 0x192e23881f90b63 0x12ba3f7c1d10445 0x13042c347f18306 0x194e34a86528fe7)) (q (w 0x17ae11285eb0959 0x1da3fac37f06d5 0xccc18a47f7837a 0x1fee260858c8ff3) (w 0x12c433b86890ca9 0x16d411046778a1e 0x1ffe24884fe8ffb 0x7e23eac79d0fa9)))) (q (q (q (w 0xe1c2c64801829e 0x185e34686169007 0x1a3430348058bee 0x1b9e29186e68c0f) (w 0x15fa403c2d30805 0x11fc2b248098986 0x203613e83149017 0x13d2407c3610805)) (q (w 0x1a2432448118986 0x1a2614383168c93 0x204e00c801d075d 0xea440ac38304c9) (w 0xc3a40bc2f70eaa 0x5cc252481984f6 0x99240dc4ff0a06 0xa241d7481d870a))) (q (q (w 0x9941c183fe903f 0x15b40f6854c9043 0xb1c18841ed8aca 0x1f9e3f384aa9047) (w 0x7f2412c0450625 0x11fc2b645b18b62 0x15a40ba84a2904f 0x195c25748298aca)) (q (w 0x20b615083149057 0x97400087b70bed 0x7240e787b88f6f 0x13c11e811e905f) (w 0x20ce0c185ea9063 0x99241ac3850b0d 0xa8414740298052 0x10bc1318430906f))))) (q (q (q (q (w 0x10c61968450885f 0xea2337c63b0cdd 0x1c4c3a4483986c2 0x20f61c385189077) (w 0xc3a41fc35d07fe 0x5d42b4484185a6 0xa841d448438aca 0xbc41ff4845875e)) (q (w 0x1a642ad48478806 0x212629186998b26 0x1a72425c7190899 0x164c1f5884d8c52) (w 0x10cc2cc840b109f 0xadc15d87b690a3 0xaa414f847a856f 0xfec02282dc8577))) (q (q (w 0xbf427442dd87fe 0x21560df850090a7 0xba42bc4c30955 0x141242cc017054a) (w 0xd0c3db485b891e 0x1a842c9434d869a 0x214a336c66d0d43 0x214e28284ff033e)) (q (w 0x12041e586350ab9 0x217614383ae8c6b 0xc4a42fc40b07dd 0x189c2264861856a) (w 0x19bc31c486387da 0x120c19484f08c73 0x219619084f08cdf 0x1142433c49308f1)))) (q (q (q (w 0x1a8c3104869863e 0x1a742c946a38b26 0x21b620c884a90d7 0x1a72437c40b1095) (w 0x1a4e2c986930d2a 0x180412e46958af2 0x1a7600f80e08c03 0x514275815310cd)) (q (w 0x1916322846a82a7 0x188227cc4f90ac9 0x16d435246218c76 0x89e2c9822710cf) (w 0x1a942efc5f50bbd 0x82c438c59303f6 0x6c1d448738166 0xc641874875874a))) (q (q (w 0x1c64224487784ce 0x21ee119822290f3 0x21f643a82910749 0x13c4335c66d0cd5) (w 0x1a8e35183948cdb 0x97431f868d0bed 0x21fe240846a8bef 0x125c23c81690ad9)) (q (w 0x17ee2fd825c9103 0xa3a43cc32110f1 0x220e23b8479003a 0x1cc623b873108f9) (w 0xc4a442c48f0ac9 0xc64430488785ae 0x2226299858690c3 0x972445c2c90625))))))) (q (q (q (q (q (q (w 0xb341fd45ff8bfe 0x147c0f3854e911b 0x1ca42ae488f8a32 0x1d060c787408e53) (w 0x2246164832f0625 0x201412e489384ca 0x22561ec8568900b 0x164a315c63b0c55)) (q (w 0x161a433c22310ce 0x11c16d4897883a 0xfb244cc4b9096e 0x1402426c593109a) (w 0x9bc185489b88fe 0x227e1378702913b 0xe92450c1950311 0x123c27f48a3850e))) (q (q (w 0x1a1e2cd8686914b 0x1eea1adc0b906b5 0x10cc42f47bb8b3a 0x1d4e2cd875290bf) (w 0x10c238fc59b0e3d 0x10cc43744318b3e 0x218e219886290df 0x231ac59d0c69)) (q (w 0x16ac00045a98b52 0x16962d280008b57 0x22a000c5a70001 0x172409e408b8b76) (w 0x16ee2e5813c8b4f 0x4f22e4c5cd0279 0x17e412e413d8b9e 0x9762fe825c8b97)))) (q (q (q (w 0x22a2c9c6a50b25 0x17d42e0408b8c76 0x1736346863e8b83 0x16922e7c68d0c05) (w 0x1a3c2dd45a58d1e 0x172e34785ca8b77 0x1722000c6810001 0x1a042fd45c98d02)) (q (w 0x976331825c8beb 0x171a2dfc62f0b7d 0x18bc30545c78c5e 0x16a631785a88bf3) (w 0x16aa2fdc62f0bfd 0x10c3cf45ab8be6 0x17f62cc886e8be7 0x27c004828d06d1))) (q (q (w 0x180e15c889c8bff 0x67c09f84a50a09 0x18be40d860b89d2 0xc4a31dc0f310f5) (w 0xbc4189463f8596 0xda404f851a8cc7 0x1a3617e85028d03 0x13d2347c4e11035)) (q (w 0xb1c18946a58cd6 0x21be2ef81fa8f3f 0x147a41ec37d1079 0x13a243dc51b06fe) (w 0x227627f8505033e 0x229e2c581a109cd 0x3cc2bf85ed07dd 0x22122f6c233081e))))) (q (q (q (q (w 0xd6445148a98a6a 0x22b622a851e9157 0x1472457c5ab0c85 0x22ce0e388b18682) (w 0x22b60e383411159 0x1a9245ac48f10a5 0xd041ff46a58986 0x1a4c2be48b781da)) (q (w 0xc14983149173 0x142c1f648bb85be 0x162a285c57d0c76 0x66427548bd86fe) (w 0x12dc460c4bf117f 0x228c18684631187 0x2cc1cb48c5874a 0x2326290850e918f))) (q (q (w 0x197a465c4d71131 0x644268c4d10bf6 0x233645784588cbf 0x215a3e3c4c10f8d) (w 0x148c22b86870f4e 0x233e13387d08f4f 0x133626684cb0e45 0x18ea468c4c309e1)) (q (w 0x229c2c348d38b6a 0x230a46ac53f114f 0xd041d448c385a6 0x103c079850a91af) (w 0x23660f8858c8a17 0x2b246dc1f10a95 0x23760948125011e 0x236e2c388db0b19)))) (q (q (q (w 0xd4a46fc2f1096d 0xae44274353900a 0x9e60078278909f 0x2386213842904c9) (w 0x115428a48e38b1a 0x239e2d6866091cb 0xdb241ac3831069 0x23a61d683a50132)) (q (w 0x124423b48eb8502 0x98447548ed8502 0x23be140847691d7 0x23c6151829f09fd) (w 0x23ce28182a90a01 0x1d2213cc2790615 0x70c2824749851a 0x9c4005839891eb))) (q (q (w 0x23de22f84b684e3 0x23e62ae81df0a5d 0x23ee29c83590a31 0xc2a47cc8f90aad) (w 0x16aa174c2e905ca 0x23f618580350016 0xe541cc808706a9 0xd5447e861891ff)) (q (w 0x18661ca8399010e 0x240607e82d90801 0x106e2fa862d0835 0x18b626c82cd096d) (w 0xb12481c2390289 0x1d02482c30b006a 0x120427884f705da 0x242613383ac920f)))))) (q (q (q (q (q (w 0x242e17682e50955 0x13fa486c1c304ad 0xa041d2490f8b02 0x11f415184789223) (w 0x23dc17888989227 0xa341d6491588be 0x23c647883a4922f 0x246615382ad0eb1)) (q (w 0x1622478c4d711e2 0xdaa48dc8990a2e 0xda21b5c401013a 0x141a48ec2db000e) (w 0x132c278491f8982 0x23a2490c31d0997 0x2272491c261053e 0x236a492c25f0922))) (q (q (w 0x23405748db89c2 0x113a046c0e901d6 0x107c13240af8832 0xbf445f49278846) (w 0x113a45fc4b7097e 0x181c3ba47198e32 0x18cc2bf4929920a 0x18ce20c8233089e)) (q (w 0x552495c1c30a05 0xad43f3492d803a 0x1f9e1ff84010682 0x24b623c892d08ed) (w 0x804497c3b10ad1 0x24ce440892c9263 0x99249ac4d9096d 0x24e60f689378932)))) (q (q (q (w 0x24ee1e983cf04c9 0x11da49ec0430311 0x1254477493f892a 0x10441d9844891df) (w 0xf6c1ec82649283 0x25161c381ec9287 0x1c124a3c48f110a 0xfea382c38305ee)) (q (w 0x1e842c6436b86d6 0x8642b647a189be 0x252e07d83fe9293 0x13044a6c2410b19) (w 0x98415481ec929f 0x1a7c3d6850e92a3 0x916122858c92a7 0x5042a6495589be))) (q (q (w 0xc6428249578946 0x256e18c850292b3 0x22224aec45f1265 0x6842c5495f8eda) (w 0x78404d81d292c3 0xbf417983fa92c7 0x259e2fb845a92cb 0x99232cc7630cb1)) (q (w 0xc84468496985ee 0x25ae029807691a3 0x14624b6c4e30b11 0x117c47746818d02) (w 0x142e119850a91df 0x9924b7c2870e6d 0x98c1b5463f8c7e 0xc4a461c8c3117e))))) (q (q (q (q (w 0xa1c23b497185a6 0x25d61bd872c92e7 0x6224bbc2b5061d 0x150c2b449798332) (w 0x98429f88288a87 0x25f615a831692f7 0xdfc132497f90a2 0x1dd430382c29303)) (q (w 0x261626f85889307 0x261e1c3837f0e59 0x992463c3bb118d 0xe44c148d591aa) (w 0x230e16988c29313 0x23a24c5c9270801 0x25d24c6c26104f6 0xb2449a49758706))) (q (q (w 0x263e291857c926b 0x18124c8c30d07f5 0x98421646058b96 0x12240a5846c9327) (w 0x26561af82648297 0x14b62fd867d0a59 0xffa4cbc2f11029 0x154c27849998136)) (q (w 0x1a4c38a85790cca 0xb24385499b8986 0x267617984fe8e17 0x267e197848f0eca) (w 0x1f124d0c2c9061d 0xccc40c47c5865e 0x2576247895c9033 0x135c48c883504c9)))) (q (q (q (w 0x268e0b785049233 0xf7612f826307b9 0x182a4d2c3330f01 0x29c08f460b85e6) (w 0x269e0f181d2814f 0x206a4cec99d1139 0x124c42a460b8c16 0xc54151889c9353)) (q (w 0x26b619b83149357 0x227233ec5fb0cf9 0x99c163846b08fe 0x1d124d7c3150626) (w 0x61425849b184ce 0x252e1b3894a830b 0x1f324d9c37b06d9 0x25442e49b5850e))) (q (q (w 0xab439849b7813a 0x98c46d49b988ee 0x24fe13e893e91b7 0x26ee249879308f1) (w 0x13da4dec2f904c9 0xd2c1cb46398c72 0x16ce2d98224937f 0x15b24e0c0b303f9)) (q (w 0x14ec2c549c384a2 0x271e29d8588938b 0x7f24e4c5b50449 0xbf427f49cb8bbe) (w 0x85c2b649cd84ca 0x27461c2854c939f 0x14a426649d38ace 0xbd402d452b8a56)))))))) (q (q (q (q (q (q (q (w 0x275e07983ec93ab 0x276600c80990011 0x12fa4edc3cb0bf9 0x8cc2bf49dd88be) (w 0xeb41bd873693bf 0x13324f0c81f0512 0x1e1a245c48b091a 0x103443147878672)) (q (w 0xe141bd851890c7 0xda24f2c45f13c7 0x2741fd49e786f6 0x90c2c549e98802) (w 0x256e260895a8487 0x23e24f5c2ef05bd 0x5c442c467d8cfa 0x11ba47cc07900fa))) (q (q (w 0x4a238ec55d0e3a 0x55a4f6c125011e 0x1c34343415782da 0x23dc22f88c093df) (w 0x27c615682649183 0x9924f9c5530af1 0xb9c27849f584fa 0x1934309831d0616)) (q (w 0x1f6218ec7090cca 0x53c325464d8626 0x3fc04a83af04ce 0x1f6416a878d020e) (w 0x1b4c22b874d07f2 0x20d2325c1d10fb6 0x195c25587370982 0x7ec2ec85dd0f7a)))) (q (q (q (w 0x24144881f0162 0x74432586bb01f6 0x82c1fc82d5056a 0x1c4c356893b0db2) (w 0x1e343a687d9058e 0x17663ed86d308ae 0x21ba325c5df0f85 0x1eec40f868b0162)) (q (w 0x71c04d85210012 0x176436b851f0a32 0xb543ed846708c2 0x24ec36c820b07f2) (w 0x1f6416387130d5a 0x14722ecc78d0e9a 0x11fc1c2855d0b6e 0x11f423d873708ca))) (q (q (w 0xa1c05880091026 0x1764368885d136e 0x1c4c36c86ad0416 0xb1c16a83f91276) (w 0x1f643c685910fb6 0x1e322dbc3b10e9a 0x1b6a2ecc7d90d12 0x19e4408850f0fba)) (q (w 0x1aea338c5910ce2 0x1ccc3c64679825e 0x8a411247bb8fb2 0x19c6338858d0b6a) (w 0x26423e1c8170625 0x1f2a3eec3af102e 0x1f2e28e857f038e 0x204e25e88c50982))))) (q (q (q (q (w 0x202434885e70f55 0x10c11988130da6 0x21d436d86bb0012 0x1db449380ed012a) (w 0x100c2028383070e 0x1f7436a859107f6 0x1f643a6826506ae 0x16dc1ff48138f1a)) (q (w 0x204c18683a50e0a 0x1e3413283570fb2 0xcc419a83370e9a 0x25400448138fb2) (w 0x19121fec3fd106b 0x115c3de871f087e 0x10fe36c84810b22 0x1aea322c8130c99))) (q (q (w 0xfec3a6464d8466 0x20ce11988328e3f 0x19542c587ad1191 0x17ac25686db0452) (w 0x1aec26081831066 0x3b41fa80fd0606 0x1a442f745eb8682 0x147411285210bce)) (q (w 0x20ce25e846302f6 0xd8c04a85b70751 0x1e3440987b10012 0x1f643a6864505aa) (w 0x23163b683fe90df 0x15a432782010c95 0x2c4325c60b135e 0xffc1c183870752)))) (q (q (q (w 0xb1c132883f0f22 0xa1c36887db08c2 0xc5413d886f118a 0x204c3d8800906c6) (w 0x1e343ec864505aa 0x204c18a464f8e9a 0x1e343ec827b0fb2 0x194c33a87e690df)) (q (w 0xacc49d86d88fcf 0xe92464c47f0902 0x12c24c8c78d0b6e 0x11ac32386530306) (w 0x118447d87910902 0x26be3c686d308ce 0x1b644d782870da1 0x2404a83a9079e))) (q (q (w 0xffc4c882670512 0x21bc132876d06ae 0xb1c3ed82b50f1a 0x1f643a6864505aa) (w 0x1b5a437c64f0daa 0xea428f893b087e 0x1b6c26180950136 0x19243e4443f86c6)) (q (w 0x1e4442b8655136f 0x24132843f107e 0xa2413d86d108c2 0xad43c68267050e) (w 0x1f643a682d5058e 0x193c36a886f0db6 0x191632287db0da6 0x1b5c1b0883f111d)))))) (q (q (q (q (q (w 0x1b6c36c83cb0f4e 0x195618a87d88c9f 0xff2322c8130c8a 0x1d343ec878d0e66) (w 0xff44c883fe87fb 0xebc3a686550e0a 0x1f643a5878d074a 0x1de440443fd8e9a)) (q (w 0x1f0c38f474b865a 0x1f643c683fd0742 0xea404a84028e3f 0xa243a680090e3e) (w 0x1c7e3c687d907fa 0x1ef42b482190179 0x191c3b885ef0a42 0x25142b245ef8db6))) (q (q (w 0x191c3de875e8c8f 0xe842f7846b08fe 0x101414482670db6 0x1f6413d89270d76) (w 0x1e4436b874d0f1a 0x191e201874c8bdf 0x205c132883d0bdd 0x1184323882505ee)) (q (w 0x1f641fe827b08ce 0x1e2438f80070f1a 0x17be3a687d90e3e 0x119c36a88290c9d) (w 0xea43c880b10c96 0xfdc1c1883d070e 0xad423384610da6 0x9941ad86ad061a)))) (q (q (q (w 0xb54004827b058e 0xff4144874d0bde 0x182a1fbc7d90f1a 0x10fc1d486d51276) (w 0x1b4c1fb83ff012a 0xc34133846708c2 0xb54004827b058e 0xff4144874d0bde)) (q (w 0x20a21fbc7d90f1a 0x13c21fec1ed12ae 0x1ef4240850f0d36 0x18fa21fc5910db2) (w 0xa2413d80090e76 0xfdc1ab836308ce 0x143e3ec878d0e9a 0x1f6428787c50ca9))) (q (q (w 0x1e343a683f706ae 0x99449d89508a1f 0x8cc20c874a8bdf 0x2409880fd0d76) (w 0xec41eb87bb0d5a 0xb1c17b840107fa 0x1f642c885ef04be 0xd8c36d86450d4e)) (q (w 0x1e343a6836106ae 0x208c3ec45ef8daa 0x25dc42b460b8e9a 0x164427886650ca2) (w 0x1914353832d0fb2 0xb54004463f8986 0x18fc4648013061e 0x182c132893b075a))))) (q (q (q (q (w 0xd8c23387d90bde 0x1a9c196843f06ae 0x1b4c36d84c30c8a 0x1b5c3c8850f0daa) (w 0xd043c6874d06c2 0xe741fe45ef87ee 0x130c21f85ef04f6 0x1e4428786d5065a)) (q (w 0xd041b083570dae 0x1f643c686d307ee 0x119c32286a70e9a 0xbe444343f78db6) (w 0x9ec004826507fb 0x1f6425b878d0512 0x2064132443f8fb6 0x10fc42082f90f46))) (q (q (w 0x118c25b84bf0332 0x1e341b1836106ae 0x143e3ed874d0fb2 0x1cb442087050749) (w 0x130411987ca8bdf 0x10c25f84bd08c6 0x2541328009130e 0x1ccc2c887dd05ee)) (q (w 0x1f6c20180ed080a 0x17bc13d89270d76 0x1d343ec872d0f1a 0x259441984b68c17) (w 0xea41c1823304ca 0x209400480950136 0x9ec49386bb0c16 0x1ccc20180ed0bde)))) (q (q (q (w 0xfdc3ed850f0e5a 0x1d343ec878d0db6 0x9ec3f143f788ce 0x10fc18b450f8bde) (w 0xd8c1b0835708c6 0x1f643c687db0a1e 0xc5c3ec443f8e9a 0x17be2e486088a1f)) (q (w 0xbe436a81b50ce1 0xd042f583190e76 0x10040c1803d01da 0x1b5c36986450d4e) (w 0x119c21f83610f22 0x1db41b182890012 0x143c13d826507ee 0x1d343c683570fb2))) (q (q (w 0x14840c186768a1f 0x6d427a84c10b0e 0x1b522f5c591065a 0x1f9c33385eb0ff2) (w 0xfe41f9826504f6 0x1e4428782b5058e 0xd041b083570dae 0x191435387d90f1a)) (q (w 0xfdc21f86d30e9a 0x20d41d443f988ce 0x26442db82890a1f 0x1e343c483fb07fe) (w 0x1db42dbc74d0fb2 0x1d343ec878d134a 0x1b622f5c3f907ee 0x9ec46a8265135e))))))) (q (q (q (q (q (q (w 0xad4163899104ce 0x1f643c683fb07fe 0x119c1fb843f0e9a 0x18da21fc6d507f2) (w 0xabc22988c90faa 0xe9409783b10e0a 0x1084212827b0d76 0xcb421f84050eda)) (q (w 0x1e342c885eb0daa 0x1914353874d0fb2 0x1cda1fbc3f907ee 0xa1c45185b7083a) (w 0x1e343ec83f70da2 0x23b44dc43f98e9a 0xb1c232893b04ca 0xfdc36882870fb6))) (q (q (w 0x1e341ab83610fb2 0x1b442ec843f8e9a 0x1b42229c3f907ee 0x16de3ec83f70d12) (w 0x276448945d98f1a 0xb1c16a846504ca 0x114c1d685d90fb6 0x1d341fc836106ae)) (q (w 0x1f641fb86d1050e 0x27641d643f98f1a 0x82c4e54453874a 0x1ab405885570d16) (w 0x1c4c42e86d90f7a 0x114c1d8843f1276 0x11dc23e847f028e 0xa1c2c886d708ca)))) (q (q (q (w 0xfe43c683f70da2 0x1d3416a82c70fb6 0xe0c39b43f98fb2 0xd8437f899107fe) (w 0x1b44143874d07f2 0x16dc3c687d907ee 0x51c38b43f78f1a 0xfe623b847d08fe)) (q (w 0x2221fc2ef0679 0xdf44b44591812e 0x74a201c4030802 0x16de28f851903ce) (w 0x176618b89eb0629 0x147a2f5c4c90af5 0x79c28f460986c2 0x147a305c3610a32))) (q (q (w 0x182e1b0860b03a6 0x55231fc8471041 0x11de23b847d02da 0xeb2322c14d0f71) (w 0xdee144881f06f6 0x191e25f8979096d 0x192e1d488450c7d 0x100a327c28708f9)) (q (w 0x195618b8313053e 0x1452333c28708ed 0xbf421646718682 0x144a33bc58b0b12) (w 0x181413b468b83a2 0xcfe17b833e84ef 0x6a2289c6750a25 0x7440fc46058baa))))) (q (q (q (q (w 0x1c7e143847a8d37 0x1cce15682a30759 0x18fa39dc3b11211 0x18fe1d783a90502) (w 0x1fe2250c7330941 0xd74462473384fe 0xccc4d5474b84ca 0x107445e88c48e9b)) (q (w 0x8b4110475f84c2 0xa8c14947798392 0x1e3624c84fe8527 0x159a3c8c7570ad1) (w 0x1e443d3c75713e2 0x14cc28d8519013e 0x13744d385888f77 0x1e444f187ba8f87))) (q (q (w 0x146c28c809f0f86 0x27c3d347bb8a66 0x1e9e4f1851b0a32 0x1f0e25c82f3097d) (w 0x221c23b839d051d 0x136425181890006 0x50c0a0825f05f2 0xe7604f87c303a6)) (q (w 0xe7425b82d10311 0x74c3ab81430ace 0x146404f87a70f86 0x18c353439d8a36) (w 0x2023d3c6cb0947 0x106422647cb80aa 0x1f6626d84b88fab 0x146404f839d0f21)))) (q (q (q (w 0x167c432439d8a36 0x1f6e3fe85928f23 0x13a23eec5cd08b9 0x1f9e280850505f2) (w 0x11f23fcc913051d 0xdf41b447fd88be 0x200e401854a9027 0x161a40bc02301c5)) (q (w 0x200c2a4481992c2 0xc8c19686e08a93 0x102c20686c89007 0x15e02b80808d93) (w 0x18d6098832d0c69 0x116a410c4d70a01 0xc2a411c5ad0c86 0x85c0a248338572))) (q (q (w 0x106437a483f8422 0x1b8a364c6c90d7e 0x14cc2c446e38dce 0x1fc17d805c8dcf) (w 0xbf4273484780ee 0x215e29088b089cf 0x162a432c4c30da5 0x2f2273c58909ce)) (q (w 0x512437c3a910ea 0x1db421648b18332 0x22f61c388e105ee 0x113a0b7c16f0a01) (w 0x120427948c98642 0x251601380e29213 0x59c12b49518276 0x21ec132416982d2)))))) (q (q (q (q (q (w 0x135c46c87e092af 0x162445e858c91b3 0x25862478500917b 0x25a619d83330f4d) (w 0x22f24bbc04501fd 0x25a62718969047e 0x26462a082110acd 0x210c2b6858102dd)) (q (w 0x126c4d1416f8936 0x159a4d5c7051347 0x5bc38289ab121e 0x126c4e7416f8936) (w 0x26ae26b8588921f 0x15044d7c2110ad1 0x162a4e5c90f028a 0x16224f1c55f0476))) (q (q (w 0xe0c13284e10476 0x12642af814513c6 0x5124f1c9cb0936 0x5be4f1899102de) (w 0x159a4c8c1bf0a09 0x99429f89eb842e 0xa9c0df850109c2 0x278c4e581451322)) (q (w 0x162c0f485669323 0x278c0b789910a82 0x264615c86ce82df 0x9924e5c2b907dd) (w 0x130c33649e38676 0xab4253466d8b2e 0x27de0c184ac93e3 0x191a4fcc40b0d9d)))) (q (q (q (w 0x14dc4fdc1d3000e 0x27f622f85190a3e 0x27f41a083f70d45 0x1b6c2cb86cd0762) (w 0x99416488f709ba 0x99449a86d513ca 0xa1c133845f13ca 0x22040a246a384fa)) (q (w 0x280622f853713ff 0xff616b83fd11ed 0xb5c1fe87bb1181 0x146c442809f0012) (w 0xa2c22f86a31402 0x24164899487fb 0xff40cc818711ee 0x221fec27d0516))) (q (q (w 0x1f0c16b826506be 0xa2c22f83fd097e 0xb244fe43fd84fa 0xff428c853504ca) (w 0x26221fec27d08be 0xfac1f683b5077a 0x1a4430d85db072a 0x49c35d840f0af2)) (q (w 0xd9c04e86cf0dd2 0x221dac3410d9a 0x7c41da43bd910e 0x24c34085210a9e) (w 0x1b6c44783bd06ce 0xbf418082f909ba 0x1b5447b859b0982 0x98c17089350592))))) (q (q (q (q (w 0x1b64182845f0952 0x1aec09581208603 0x16d4318863b089a 0xee41ca86230c36) (w 0xed636d85950816 0xef635d8229024d 0x89c2f480f30442 0x135c36a859b10d6)) (q (w 0x5ec021803f076a 0x2416b88f7097e 0xe041af86cf0dd2 0x20f4366834106ba) (w 0xd7e22f887b038e 0x155a1dac45f13f5 0x1aec23f863b0f6a 0x4fc0cb8127125a))) (q (q (w 0x16540e381891142 0x1f644dd81448c47 0x188e16b83b90c46 0x68c0d081270d75) (w 0x1b6c26084eb0bda 0x17b6253892c8347 0x68c3be8189027e 0xb5c004809b0c46)) (q (w 0x16541da82b5061a 0x14e436786e90db6 0x1cb4290853d0716 0x20f443d835f0a32) (w 0xff436c830104ca 0xa1c145827d0d9a 0x6220d1c26708be 0x98c4474301808e)))) (q (q (q (w 0x18fc48a82db0b1a 0x65449682a3051e 0x26c04b8301027e 0x68c22f8005013e) (w 0x512186c047096a 0x124c2c685030336 0xd7e09f81888337 0x1a0429d819b094e)) (q (w 0x98c17785ff111e 0x220c25a891505b6 0xc340048285051a 0x66e22f81a3008e) (w 0x3b411081270c99 0x65443582270bd2 0x16541af8145032e 0x14f41c585390db6))) (q (q (w 0x99441e835d0a32 0xa14081819b059a 0x117c1868009051a 0x11c0bd86d90346) (w 0x141b44103838e 0xd94004419b851e 0xb340cd430d851a 0xd9c004419b84ca)) (q (w 0x66c12f82851132 0x40c28f887b061a 0x68c22f84b5008e 0xd9c16c80088207) (w 0x1ec251435f923a 0x2225ac04107fb 0x59c25a82db1332 0x79c26f8581028a))))))))) (q (q (q (q (q (q (q (q (w 0xd7c28c851f111e 0xa0414282a51226 0x68c3658261053e 0x117c08187c30972) (w 0x25c31f828e83cf 0x129a25ac0050136 0x54c441813f0fb2 0x14e425a8009051a)) (q (w 0xb641ae85190a7a 0x99443d84b90346 0x117c08187c303ce 0x15ec20783bc82a7) (w 0x165438a86910af2 0x146436d85210716 0x114147835911f6 0xb6c21d80030082))) (q (q (w 0x99441e81530d9e 0x12e43e184c103ce 0x68c365845f0206 0x14f41da40458db2) (w 0x117c43d83590a32 0x54e0a085ec8207 0x54c2a781d30a35 0x40c13284d909ba)) (q (w 0x68c0018007051e 0x40e22f804511ee 0x117c25f897911ed 0x40e022810302a7) (w 0xfc1fe81671259 0xa7c02284bf0d96 0x244c0d182a50546 0x1140a9845f0206)))) (q (q (q (w 0x12fc0cc89fe808b 0xa84142835f11ee 0x14d40d1845f04be 0x22c2081c0450a6e) (w 0x220c3e188f7092e 0xc3408182650336 0x14dc29a81a308be 0x27f40224103808a)) (q (w 0x1aec469861482a7 0x26c04881270e06 0x71c36582670012 0x24400281d28123) (w 0x229436a8189032a 0xbc417982f50d9e 0x54c15a82cd05de 0x14d40d182650f86))) (q (q (w 0x117c28f80450a6e 0x117c09f892c8123 0x244150849513fe 0x11422f85370206) (w 0x117c1ce40918db6 0x27e04f81d28207 0x24602280910205 0x74a081c45f0f75)) (q (w 0x40c04880070a6e 0x11422f839d008a 0x59c0b583fc82a7 0x66401f81450f46) (w 0xa041af416b8d96 0x68c25f87c304ca 0x11408180910006 0x117c0a9887b0a3e))))) (q (q (q (q (w 0x23dc0d1816a8333 0x51424b8479008e 0x40c0488199030e 0x1140a9851b0a6e) (w 0x1e64440416b88be 0x59c0b584d904ca 0x23dc0a2849708f2 0x14dc0cc8047030e)) (q (w 0x2440a9851b10f6 0x11622f80450206 0x24626c849104c9 0x11422f800308ed) (w 0x6220b5c97902a7 0x11da0ccc1530286 0xdfc1b4819b800a 0xb34229845f008a))) (q (q (w 0x153c24a855f04ca 0x54c04f851b10f6 0x6642b7816b11ee 0x114388845f08fa) (w 0x66e0cd81d282a7 0x13da0d1c9690a05 0x6a42e98665065a 0xac403d86a7036a)) (q (w 0x1b54253859b0552 0x1b6c29986d90346 0x66c28d851f02a6 0x6640a28193032e) (w 0x51c23f817b02d6 0x1c4422f847d02da 0x19fc2974153808a 0x15640d785ad078a)))) (q (q (q (w 0x1a0c27987530aba 0x7e42ee87690f3a 0x6407386ad0416 0x166c23e814708ee) (w 0x146c0e381e103ca 0x51415881d70a76 0x1b6436a84a71372 0x15bc08184d709be)) (q (w 0x11f40b6847f0a12 0x12e426080450e22 0x66a0b5c45f02a6 0x153c28d845f008a) (w 0x11f40b684a704c2 0x13ac0a180450e22 0x54c25c816b0f86 0x14d41ce419788be))) (q (q (w 0x114388849504ca 0x65c22f81530f86 0x82c05983f8832f 0x5407386ad0772) (w 0x1b3423e84770032 0x7840f2851906b2 0x279443d853d0b2a 0x1f6404886d9028a)) (q (w 0x5ac36d8197091e 0x114388847d02da 0x11622f81530972 0xec41dc856d0db1) (w 0x115c39386a08123 0x54e15484a681cf 0x5ae1dc83bb0d6d 0x1ab20cbc3cb0d61)))))) (q (q (q (q (q (w 0x65c37541998796 0x1994278419782d6 0xe94151887c8337 0x1aec19680ae8347) (w 0x4ac09d81370d4e 0x78611e8902815f 0x79e01080bb01d1 0x6fc142c1bb0289)) (q (w 0xa8e1088144851f 0x1d3216dc0450dad 0xb7c383430d84be 0x126c3f3435f84be) (w 0xe76152802c8717 0x199420287fb09e9 0xed6190871510f2 0x3aa1dec0130059))) (q (q (w 0x151413243c58152 0x162c17c881c87f3 0xff61538705117a 0x225a020c04113a9) (w 0x165c40844b58a72 0x14f6199878c8a5f 0x20222a2c595131d 0x10e44df455f8b2e)) (q (w 0x174e21d86028873 0x248a2eec4351281 0xa9c41645ed854e 0x180e2cf88c88bff) (w 0xe2a30ac59f11a1 0x166c395438b827e 0x18ee2ca88488c47 0x21e2138c43d04e1)))) (q (q (q (w 0x167c057463f8b3e 0xed621b83b4815f 0x2fe05f80050181 0x1772060c59f0cdd) (w 0x165c49045dd8b32 0x10d621a88c68c9b 0x180a337c3d31319 0x10dc31f4603886e)) (q (w 0x1a0621d884e8c7f 0x241a319c5990c65 0x167c1da46a38b36 0x21ec2a7851a876b) (w 0xc00280fe8d63 0x1bae22b846c8dd3 0x55a393c2d30ca9 0x13a200ec01d08ea))) (q (q (w 0x9bc237415784be 0x55e0ab84a488df 0x11d623c8913094d 0xc0625c8301096d) (w 0x11fc24085670db1 0x13a61698706894f 0x168a395c7f908f9 0x12c23a6c00305ae)) (q (w 0xdfc1d447698572 0x1e3609c86ba8efb 0x1e66271854912d9 0x15622a6c37f0a99) (w 0xd8443a47b58902 0xebc15088148fb3 0xe0c2b447f98752 0x139428148098a7e))))) (q (q (q (q (w 0x20760da86a69023 0x15120abc1570fcd 0x15f2349c5950d26 0x18ac34883ed10ae) (w 0x1b2a416c7470e2a 0x9bc30c484984de 0x11602286d28c33 0x27442b6484f8dae)) (q (w 0x85c24b88578ace 0xefc059871690f3 0x7440fd47178416 0x159c4f582a283f7) (w 0x159c2c185008547 0x15b41fe85048b07 0x220e0df849b1103 0x99427088bd0a05))) (q (q (w 0x202413248978a7e 0x225c2c4858b09c2 0x159a404c8810932 0x1626404858909f6) (w 0x512440c48f1259 0x220c2c488978a82 0x5122c4c8090376 0x1624404c23b047e)) (q (w 0x228629985669107 0x220c0df849b0b05 0x138c0a245838b12 0x16262c18211042e) (w 0x160c280856112d9 0x16240b7823f0376 0x160e2ce87188ac3 0x4a4091803d00b5)))) (q (q (q (w 0x220e2ce871a8b13 0x1122458c0f30d75 0x12ba460c3cb0b3a 0x164a463c4c1056a) (w 0xcdc28246058c0a 0x192e1b0864a9193 0x234614f82a70dfd 0x95a469c5970d41)) (q (w 0x73c0ff49078402 0x248605d8008923b 0x151a491c497139d 0xd2c3454935870a) (w 0x24be290892e8d17 0xea24a0c4c313ed 0x135c4954969812e 0x16ce2d983ee92db))) (q (q (w 0x25c24bcc4110bf5 0xc9426549898632 0x105420886008997 0x21a61e38868931b) (w 0x11224bcc41512f1 0x8142d6498f93e6 0x53c23649958412 0x26ee205844e9333)) (q (w 0x27624dfc2b100fd 0xb5418949cf85aa 0x2756247856693a3 0x12f24e4c9c90b25) (w 0xb3425e42c98592 0x14dc4d749eb89b2 0x165c19689ba935f 0x164e1fb85929377))))))) (q (q (q (q (q (q (w 0x275a4f9c02700fd 0xdcc29849fb881a 0x27fe1fb886a93fb 0x162a500c2230bd2) (w 0x8bc2d34a038a66 0x1c1c19f8312940b 0x281e2068718867f 0x2322504c45513ed)) (q (w 0x5240fc48c98386 0x11742364a0b8412 0x283e1e38448941b 0x11c23edc1830fb5) (w 0x1162238c00f08ba 0x1452508c5a70b9a 0x19fc22c851113fa 0x19fe2d385ad0b9a))) (q (q (w 0x4f422c85250a21 0x125c15149fd8c82 0x284e29c858a892f 0x16ca50ac4d70a05) (w 0x10c32a45b38572 0xb4c3238a17897e 0x172c31283cc9433 0x64c0cf84bc879b)) (q (w 0x189619c89e28b97 0xc2a4f1c1830441 0x1804162826b063e 0xab4470426b8c1a) (w 0xb163bb88a11406 0x1352185c33b0ffd 0xcec282460d91ce 0x1504273433b8922)))) (q (q (q (w 0xc2e18588e291cf 0x49a3f8c2b90fe1 0x9bc3e44127807e 0x286e158802c91c7) (w 0x200c35483210d55 0xe0c15683de8d53 0x22e21efc5690ace 0x70428246ab8816)) (q (w 0x1ab20e0c3370936 0x84c2b448038166 0x137416448b98a82 0x137633584f68593) (w 0x2562335c47f0121 0x18e4301495988fe 0xbdc19e46398642 0x27e64fc86da943b))) (q (q (w 0x18021d5c2910755 0x219a209c4170826 0x3cc35e4a1f838e 0xbac32f4a218dba) (w 0xfba32fc5790afa 0x21ac38c862905c6 0x1408242e38812 0x17345064a238006)) (q (w 0x28962498504941b 0x219a513c0a901c9 0xc7c507486783a2 0x28a629b8568941f) (w 0x1866307861b0c31 0x5e2237c14f08dd 0x2ac0724a2b82b2 0xd2c28a43d987b2))))) (q (q (q (q (w 0x6843f34a2d83a2 0x3dc2d44a2f8a02 0x1942d54a3181ea 0x832519c45d0c86) (w 0x130445245e18bc2 0x28de29b8566946b 0x5123dbc3450f6d 0x1baa0c9c1730326)) (q (w 0x8fc3cc4a39829e 0x28ee0e187a68f33 0x139a51ec1bf1011 0x1b52273c1430476) (w 0x60c37b481d903a 0x5040a181c4947f 0x19e633c86a69483 0x1b52297c52f0db5))) (q (q (w 0x4b435d4a438b3e 0x135c4d44a458d5a 0x29260dc8144948f 0x292e35381310d59) (w 0x1abe357812d0d79 0x1ad635a812d0d89 0x293609c81b904ad 0x1e621bcc3790cf9)) (q (w 0x135c180467d8286 0x293e3a686468f33 0x1f2528c3210e35 0x8f45264a538272) (w 0x295619b877e949b 0x10aa52bc9b90759 0xb2c0244a5985ee 0x296e18a87a68093)))) (q (q (q (w 0x1be637e863b0df1 0x1d9237ec28714ad 0x54c45188eb139e 0xa1c4b989b90e62) (w 0x1be437d415388ea 0x1cc614383ac8df3 0xf824c2c23f1309 0x26e61d483af0542)) (q (w 0x26124e7c4810e51 0x152611f84df0a92 0x152e3f2877d0a95 0x18fc38a85710335) (w 0x66e19084810c46 0x4fc0df84930fcd 0xc9419483788efb 0x220c42586230d06))) (q (q (w 0x20da1bcc4810e2a 0x95a3f2c01b0742 0x20de09b87e783c2 0x1f4a52bc1ab04ad) (w 0x120426e47d38902 0x2976261869489bb 0xba52fc31900fd 0xbe03b807d0556)) (q (w 0x20ca524c1bd1491 0x10cc4fd48338876 0x19f62b0867c93f7 0x21e22a4c1430a91) (w 0x165c26548798282 0x21a621b88688997 0x26ea484c59b1211 0x167450749bb8866)))))) (q (q (q (q (q (w 0x1f4e2cd87d2941f 0x263a355c5990d55 0x10f430c498f8b3a 0x18662ce8868887b) (w 0x272a434c437141d 0x167c31c443b8876 0x1a962cb86a48c73 0x9aa219c4330d55)) (q (w 0x3cc431426b886e 0x162c46d83f8886f 0x212436843f98eda 0x1d4c3a888228d57) (w 0x1e523a9c4c31282 0xee44f7415782ae 0x11b400882769047 0x88c45989d68023))) (q (q (w 0x54a13bc5e70bb6 0x25cc32786fd02da 0x5b61b083fa82a7 0x223a37ec91104c9) (w 0x60c1134849907a 0x180c313843a90c7 0x1b3a459c0f3081a 0x80452b49cb9162)) (q (w 0x283e1c3851c93df 0xc42023c0470625 0x13042c74311866a 0x28c09a80e0866b) (w 0x295e01281448b1f 0x47a530c3590a39 0x1efc0704a63826a 0x1a3c13247bf81ca)))) (q (q (q (w 0x1f5c0ca87988d1f 0xa4615282908faf 0xc3a532c7c50629 0x27428f4a678f8a) (w 0x10ec3654a698136 0x20f42154a6b8da6 0x1ede1a787b694db 0x207a4e8c33713a1)) (q (w 0xdee002837b06da 0xfea40fc53914c1 0xbcc1b54a61859e 0x298416e4a6f84c6) (w 0x26d64da846494c3 0x552538c8030d99 0x11ec1598793002a 0x3c42d040158922))) (q (q (w 0xd7416e42b381de 0x2884112449184c6 0x11e40b3838a8f27 0xe921c5c881091e) (w 0x165c37d4a73853e 0x1a0436946fb8b2a 0x157a53ac6cf0d96 0x1a44257843b043a)) (q (w 0x1d1c38a86570c56 0xfdc261859711a6 0x234e1fb884a843b 0x3cc1fb8a1f1059) (w 0x29de3d586ba943f 0x29e612f82610855 0x278c25888ad07d5 0x176c2f382b90306))))) (q (q (q (q (w 0x22122edc3f70ca2 0xbf453645378a6e 0x5122f3c91508be 0x1414281849b09b6) (w 0x10ac1be887c8ca3 0x1a3617b868c915b 0x11544244a6d915a 0x29d432983410962)) (q (w 0x1b4c202818310d6 0x1b2c36982b907ee 0x22d44548a589093 0xa3c41f8a28916b) (w 0x10ac3468a298376 0x212445a8461107a 0x21261fb8862907b 0x218e17b82fd1035))) (q (q (w 0x22b241ec5991079 0x20f42f38a7910c6 0x22b45148a6c915b 0x20f641e85e714f2) (w 0xeae00280970755 0xbfc17b81c314a5 0x20f641e86ce915b 0x14742b483ab0ead)) (q (w 0x1b6a1d5c37d070e 0xae410e483d907a 0x287a10ec6d50da6 0x87436548b58466) (w 0x287e41e821d880a 0xfdc190899b0c7d 0x1b7437886f30dde 0x20f437d8405143e)))) (q (q (q (w 0x5460a8878a8ddf 0x5424cdc36503a5 0x5461e082b704e6 0x1b44365819b10d2) (w 0xfb41f580f50daa 0x29e4202887d0682 0x1d1c3b1886b0c52 0x1bbc2f3869f0c92)) (q (w 0x1b641fb883d0df6 0x15f40ee8558943f 0x11b40ae852b099a 0xf043ba85cd08ba) (w 0x66c3c8886909ee 0x1a0c324864d0642 0x1a7c3b887630cca 0x101443587470e2a))) (q (q (w 0x120436e84a90a12 0x1bec37785e70dda 0x287c379883d0de2 0x28fc2d9415d87ee) (w 0x1d5a0cdc3f70dee 0x219436a45b3812e 0x20f42f3821c8c9b 0x146c108899a843b)) (q (w 0x29d22f3c5690a32 0x21f41a08517096e 0x99417e82f11052 0x101410e8a790756) (w 0x1b3c2cc815d107a 0x130c3f8415d8db6 0xeae45687a6843b 0x1b2c377c63f0da9)))))))) (q (q (q (q (q (q (q (w 0x1bee31f86f08def 0xec436583ab0ddd 0xe0c217842b080a 0x275c361415d82ba) (w 0x21ac31483f70d02 0xa0c41d43ab87ee 0x10ae1fb87148507 0x3cc13387030d89)) (q (w 0x184c1a0843b074a 0x21ac3a383ab0c52 0x1af21d5c3f70572 0x147a217c6dd13f6) (w 0x1a061d485b7012e 0x1b2a377c6fd08c2 0x1d8c1f7844f0612 0x22c443587470c52))) (q (q (w 0x2e4071430987ee 0x135c47947038146 0xbf447d842c9077 0x264a41ec91508be) (w 0xc8436a486584be 0xdf421648ad8d96 0x21324c9c87d10c6 0x1d0427b499b9162)) (q (w 0x18fc24083c10f22 0x1b1436088690642 0x18ac4eb842f0d8e 0x1c543a386310cca) (w 0xc24367442f87ee 0x74c11d82568613 0x10b440f835b0eae 0x19e452281c30d1a)))) (q (q (q (w 0x10143c283090256 0x2e40e9430982ba 0x2f2360c3a90a3a 0x21d428e86c1012e) (w 0xfdc4cd46c18752 0x166c36c46c78d9e 0x1b5436083410d8e 0x1bf423046c189ce)) (q (w 0x1b1e130825f0a32 0x57420283090d81 0x1bf63c28a748d83 0x23843638341080a) (w 0x1a32360c6c102ba 0x1b0429c82651476 0x1b4a363c86502ba 0x1b3c3cb86cb0756))) (q (q (w 0x1bf21d5c6c7080a 0x14e420286ef0682 0x1b040ae83ab0852 0x245443289928757) (w 0x6423b46c189ae 0x117c1408913075a 0x1b3c3cb842e8d8f 0xd041be842d05c2)) (q (w 0x1b04432883d10fa 0xeac254856f080a 0x23c4132442f82ba 0x1b42360c4d71236) (w 0x192436c86d510fe 0x99c22a83f70d3e 0x1b043cb83a50d02 0x109c12082650d8e))))) (q (q (q (q (w 0xeac0ae842f0852 0x3d40a8863e8ddf 0xfb436c86d50da2 0x1a7c315864907d6) (w 0xfdc3cb86cb0e8e 0x1b1c37783410d9e 0x9043608265052a 0x10142178429084e)) (q (w 0x88a0a8c15d0756 0xdf41d242239162 0xbf424a847304ca 0x20244c286e708c2) (w 0x210c2f38211028a 0x54429987770aca 0x20f4431415182ba 0x18fc36243ab90ca))) (q (q (w 0x179e4588a6a885f 0x1e5c1fb886b0c52 0x292a184c4050612 0xec4202884b11ea) (w 0xe0c1f082ad0e1e 0x1c4c0a8878507ee 0x544184815d0852 0x5441d884050dee)) (q (w 0x1d8c45684488613 0xeac1fb87970e8e 0xec40ae8405085a 0xeae18481510706) (w 0xeac21489190ded 0xec40ae84050612 0x1e4a184c6cf02a2 0x18f431885b50bb6)))) (q (q (q (w 0x1abc22683ab8306 0x9da1f0c3f70dbe 0xeac36185db81e6 0x1ad21d5c3f70c62) (w 0xf8422684490642 0x3cc0cd43e187ee 0xf842cf86e10d8a 0xec420285610756)) (q (w 0xe0c33b822907ae 0x544184815d0a66 0x1b742b086fa8337 0x5441d884050336) (w 0x574470815d0612 0x66e0a8830907a6 0xfdc51082770d79 0x10bc1fb85da84ef))) (q (q (w 0x22b4225427784ee 0xfdc13b8631148a 0xf5c29983b10ac2 0xacc08942778452) (w 0x172448280a104e6 0x134c32d865d0c0e 0x11fc3c88639031e 0x22842e0860f0f3a)) (q (w 0x85c31e86310c6e 0x514190860302b6 0x15844c2823b0de2 0x1acc35f86ed025a) (w 0xb8411482770dba 0x101441e842d0cee 0x57429983830ade 0x12a40a8830907ae)))))) (q (q (q (q (q (w 0xf4c47083f70336 0x2860ae81510612 0x283a089c96910dd 0xfdc38c412d86fa) (w 0x56e1fb884c82a3 0x1e9a0aec9910da5 0x1b8c372419b80ee 0xace1fb839484ef)) (q (w 0x1132170c3f708a1 0xfdc1f7430987ee 0xeae1fb83ec872b 0x113a1f0c3f707d5) (w 0xfdc22443eb87ee 0xe661fb839887db 0xe5a1cdc3f70735 0xfdc1f8439787ee))) (q (q (w 0xfc61fb843087df 0x21c2217c3f70c75 0xfdc439443187ee 0x112e1fb86988893) (w 0x1d1a226c3f70d3d 0xfdc350444f87ee 0x9e61fb827888a3 0x89a2e0c3f711f9)) (q (w 0xfdc47f422787ee 0x142e1fb850a8bb7 0x18ca174c3f705d1 0xfdc494460787ee) (w 0x18ce1fb871a8c1f 0x275a18ec3f70639 0xfdc336463787ee 0x39e1fb80e68c73)))) (q (q (q (w 0x18d231dc3f712a5 0xfdc311463587ee 0x2be1fb80ae8c47 0x1a4a31ec3f70d29) (w 0xfdc416466d87ee 0x1a4e1fb88c08cef 0x160a34ac3f71105 0xfdc3ed458387ee)) (q (w 0x1a7e1fb86a48d33 0x281a350c3f7131d 0xfdc30246a587ee 0xb8e1fb82e28c0b) (w 0x219a357c3f71391 0xfdc1bc46b587ee 0x1af61fb89ce86f3 0x297235fc3f70df1))) (q (q (w 0xfdc3ea46c187ee 0x1b161fb87288d87 0x2942363c3f710d9 0xfdc26e46dd87ee) (w 0xc4c17988ba87ef 0x150e108854289bb 0x126c10b89d3121d 0xe6236fc5610282)) (q (w 0xfc25e46e18c42 0xc4a01fc2d10606 0x136c2304303933a 0x1b9618987a68dc7) (w 0x13d2376c2b507c1 0x18c433283eb05da 0x12644c042ed864a 0xfaa377c56d0ad2))))) (q (q (q (q (w 0x6a2378c31b0812 0x1340d246f782be 0x22940cf885a8df3 0x136e26d8960833f) (w 0xee41f6842b0c61 0x1c1407546fb8b3a 0x1c1404046fd8242 0xecc1aa470f81c6)) (q (w 0x21021aac3990736 0x56a153c2a70542 0x7a42c547158696 0x1b6238cc5410ad2) (w 0x2094024416f82de 0x14f629e88928093 0x1da238dc9a30ad9 0x7440ff47298306))) (q (q (w 0x1d1e0d185648e83 0x91224cc4990a09 0x135c45e424589c6 0x12dc17788988ed3) (w 0x1e4e3ce8450896f 0xe6a207c40f1169 0x144c4ff47978c42 0x1e7619b85028a27)) (q (w 0xc223eac82b08a1 0xce404047db8816 0x22cc369482b80aa 0x1aec36586d50d9e) (w 0x15962398564905b 0x114241ec211146d 0x250c3bb48418cae 0xc5416389f49097)))) (q (q (q (w 0xfaa426c73d0626 0xc841704865865a 0x21a6206839490cf 0x113a435c14311cd) (w 0xae43ea486d8c26 0xfd404e83688573 0xa7c4ab436986fa 0x18021fac71108be)) (q (w 0x174a388c3b3076e 0x1dbc21c45d390da 0x5423b7c3bb05c2 0x21a23eac5990832) (w 0x1b84227486981e6 0x18f2437c26f0dc3 0xd34159463d8a46 0xc9c1958774869b))) (q (q (w 0xc54150899690e3 0x25dc1ff48738626 0x2104258488387f6 0x224e0e882269083) (w 0xfba44cc597089d 0x136429e48a18682 0x16340ca84b88a7b 0x1db44c387e0914b)) (q (w 0x285a459c3330f8a 0x2542e848b585a6 0x22ee09a89448ba3 0x1d6650a81730eb1) (w 0x1da2141c25f0505 0x20523b4ca151076 0xabe07080e5055e 0x1a7a40ac13b0101))))))) (q (q (q (q (q (q (w 0x185436d469f8642 0x185636986cb0daa 0x1b5436d864d09e5 0xdfe1bf836c9183) (w 0xba473c9b50c9d 0x1b6a017c003009a 0x2cc1cc404d8b32 0xc5a47ec3bb11e3)) (q (w 0x23fe13287398e72 0xc52482c3b90d0d 0xee418449158e7a 0x9841ab88c49233) (w 0x14e41ae851c918b 0x6f410a82569237 0x251629985189253 0x1b0a494c13b1251))) (q (q (w 0x108446d46c38b32 0x21962cf886491b7 0x219a3edc5990fb5 0xbf453748678b3e) (w 0x1e263c48a6092a7 0xba176c59f05d9 0x97c431402f827e 0x1b062cb86c0827f)) (q (w 0xfda363c5990d8d 0x13842c643f78b36 0x166e2cd86bc89c3 0x1b722cac5950c79) (w 0x83c0a2459f8b3e 0x1b9a35ec2150c7b 0xc4a36ec58b05fa 0xe92431c707137a)))) (q (q (q (w 0x8c42f549578a2e 0x25a611d89c48bd7 0x1b5436886ab0f15 0x5424c0c6cd0db2) (w 0x16cc28e498f93f2 0x140c0c984fe9323 0x64e3e184d9096e 0x1b3c36d89db0db1)) (q (w 0xf409444b78d5a 0x112a080c1050202 0x1ed436c47c38416 0x22c435747b58da2) (w 0x64e0c988ca9327 0x1b54353820b0c69 0x18d636886d90d5a 0x153a32cc6590c05))) (q (q (w 0x6844444385870a 0x1ca4022499b9406 0x163a022c6cb0d9e 0x1c4c381458f8172) (w 0x140c0b984fe8e07 0x90e29d82428e53 0xaca080c1010245 0xbdc331499d84de)) (q (w 0x1ec09a88588cc7 0x250c4a4407b80fa 0xe0c38289cc826b 0xea441a83fe90b3) (w 0x5b41b0887505b2 0x268e51988e2906b 0xb9638082e50c1d 0x2632159c6ab0565))))) (q (q (q (q (w 0x1c0618482e1063e 0x992287c8750a1d 0x1b324dac8e109c2 0x1f661d883b90fb2) (w 0x1a124dec01f12d5 0x1414281847f0982 0x3a40f580e28d0b 0x6f4014807e938b)) (q (w 0x210e29988428053 0x2892357c1830d5d 0x1f7c34549c9837e 0x17a633a85e90fde) (w 0x18da008c01108d5 0x11ae1a584390c3a 0x11b230ec0b51239 0x22920b2c16502be))) (q (q (w 0xbe442d44df89be 0x98c29e463792c2 0x9943e284988a7b 0x14744b185688933) (w 0x100c29a835d12ea 0x100e16983330f8a 0x1ddc42181e90289 0xf441d447779406)) (q (w 0x109c50947ef86b2 0x1dfe3bf80a09087 0x18ca142c77d0509 0x60c3a148a58772) (w 0x25d41538264923b 0x258e4cd8776854f 0x232e26b88df1195 0x2654362839303f9)))) (q (q (q (w 0x1c94236845d0c86 0x237e2c985df08a2 0xf7e299884b07bd 0x1bea425c1771435) (w 0x4c431949cd8816 0x249c39641318646 0x984393835d0dd2 0x1e4e3c984f68dd3)) (q (w 0xb9c0c885ef0581 0xb0629986dc8323 0x17be25a87c50e51 0x201a36ec4e90ed9) (w 0x141a394c099012a 0x11d2403c2f705fa 0x1b520bac47902ea 0x23b223cc6db0c72))) (q (q (w 0x2274132829f12ae 0x22143c1826511de 0x123c31b893b1152 0x1f1438288aa853f) (w 0x15a231cc0a10efe 0xd6429a83a91322 0x1c6e24d871a910b 0x23fa44eca7310f9)) (q (w 0x189c1f048a9850e 0x228c1ac88a88c4f 0x15962b283a49157 0xeba477c23d0289) (w 0x146428e8473012e 0x1b0e1dc86c2875f 0x23fe13783b90731 0x23c24abc20b03f9)))))) (q (q (q (q (q (w 0x15cc28843bf877e 0x7341a4851491e3 0x196c32e85a10bea 0x58c27784d50c1a) (w 0xa6401a800f031e 0x114439286eb0c0a 0x210417389ff0cea 0x8cc336416388ae)) (q (w 0xa664368832839b 0xb9e2cb82331401 0xeaa1a4c7fd0dad 0xada1d5c4430722) (w 0xecc22183e100ce 0x10243ba42b7876e 0x2141d544d5880e 0x9bc4ce82b70736))) (q (q (w 0x102418d83ec856f 0xb0616086d68737 0xcc439c805511f1 0x1cf43c082648757) (w 0x165e3dd86d68813 0x144a304c6090dad 0x18360e88893116e 0x110c1e0848b0d41)) (q (w 0x148c2178559088e 0x10ac34886830c62 0x1a5436c448b8b32 0x16762ce82e08b33) (w 0x13602685610f09 0x125e23084970289 0x123c1c5883d08c9 0x147e28f86d68cb7)))) (q (q (q (w 0x197628188f31179 0x8822f3c5e70d9d 0x143428f4695905e 0x290a286c34108aa) (w 0x14cc24b404d809a 0x139a24bc6d70ef6 0x117c18044e78a76 0x14ee20285e888bf)) (q (w 0x11c62d385cd08e1 0x50c4d784630601 0x26bc2a189388bd3 0x123c0f645438ac2) (w 0x1d7436b41ed92ba 0x4ac4868a4a8ebb 0x1da40dd83008eeb 0x1584435478189ae))) (q (q (w 0x67c29b81448f0b 0x4940c38104833f 0x1e4a29bc9ed034a 0xbec2c447bb809a) (w 0x7a60f581e90252 0x2a415583bd01c9 0x259a155c141078a 0x12bc1a58343098a)) (q (w 0x113c315884107c2 0xef602684510cae 0x1932262c1b90f4d 0x144436d84550602) (w 0x13042b385210a82 0x22b43c984f508fe 0x13422687ad0daa 0x10ac33281d10422))))) (q (q (q (q (w 0x13140d581c3009a 0x26aa262c7a70dae 0x1fac46945418a42 0x1e4e02683cb0f86) (w 0x1b5a0ccc1990db1 0x146c36b436186c2 0x146628c86d68a37 0x151a28ec51d0dad)) (q (w 0x142423245478a12 0x145e28b86d688cb 0xb821b6c50906d9 0x13418442e1809a) (w 0x14ce29986d68613 0x156a29cc5390dad 0x1342ae455b809a 0x155e02685568abb))) (q (q (w 0x1b5a2acc04d0ab1 0xd7436b435986b2 0xdbe284836e86bb 0x1b5a1b3c3670dad) (w 0x13427a436586ca 0x13c602684f089eb 0x15fa2bcc04d0af1 0x134279457f809a)) (q (w 0x15ee026857a89e7 0xfb21f5c04d07d5 0x1342be43ed809a 0x75628481d48afb) (w 0x13da29ac5350dad 0x14242f944f7809a 0x1fae40786d68be7 0x118a3fac5090fe9)))) (q (q (q (w 0x13446944638a12 0x203e44786d68ffb 0x1b5a218c04d0861 0x13422448339112) (w 0x21ae28488e88893 0x10aa436c8fb0dad 0x134225442b809a 0x164e02685928897)) (q (w 0x27fa226c04d0899 0x1342274889809a 0x11460268450889f 0x1b5a113c04d044d) (w 0x12d436b487b90f6 0x142e026850a896b 0x1b5a447c509128d 0x142447548b791ee))) (q (q (w 0x1bfe37f86d6917b 0x17b21b5c50906d5 0x142433745ed8a12 0x234e4f286d68cdf) (w 0x1b5a461c5091185 0x182c36b48e99296 0x18ce02686328c17 0xc723a5c74b0dad)) (q (w 0x134073431d809a 0x18ee026863a81cf 0x1b5a3bdc77b0dad 0x1340a846b18d62) (w 0x1b9e37386d682a3 0x21e238bc04d0e2d 0x16dc36b48798a12 0x23ae4af86d68b6f)))))))))) (q (q (q (q (q (q (w 0x1b5a47bc04d1401 0x1b5a33bc04d0cee 0x192c36b48d191a2 0x1a6602686988c97) (w 0x1b5a47cca030dad 0x40c36b42c5858a 0x1a9602686a48207 0x181247dc9dd0dad)) (q (w 0x13432f4605809a 0xb8e02682e28cbf 0x1ad238ec04d0e39 0x1341bc46b5809a) (w 0x1afe28486be86f3 0x152a0a9c50902a5 0x14242a4454b8a12 0xfe628483f88a93))) (q (q (w 0x19f221bc04d086d 0x134362467d8a12 0x243602689de8d8b 0x254a40fc81f0dad) (w 0x142446d49398a12 0xdee284837a91b7 0x1b5a4a3ca690dad 0x1a0436b40a18142)) (q (w 0x124624886d68d03 0x56a0b6c16d0dad 0x134207415b809a 0x142413b440f8dae) (w 0x1b7e28486de84ef 0x1c52378c04d0de1 0x251436b4715809a 0x1e0e3c186d6928b)))) (q (q (q (w 0x15324a5c9af0dad 0xfd436b454d8a12 0x224e026889287eb 0x21ba3b7c04d0edd) (w 0x20f436b486f809a 0x21060268840907b 0x174a15cc04d0571 0x13448c45d3809a)) (q (w 0x1b8602686e09233 0x215a49ac5091269 0x13446048578a12 0x254e28489b29183) (w 0x1b5a289c04d0a25 0x1424473491b9236 0xdfe284837e91cf 0x1b5a2f5c04d0bd5))) (q (q (w 0x1ddc36b495d9336 0x11602286d68eef 0x1b5a41ac8350dad 0x90c36b495f92d2) (w 0x1a1602686848487 0x1ed2424c04d1091 0x1343e147b5809a 0x1c0602687008f87)) (q (w 0x263a3ecc7d90dad 0x100c36b4967809a 0x25a602689928807 0x1b5a31cc6390dad) (w 0x17bc36b48439086 0xf7e1ef86d68bdf 0x1aba3bfc77f0dad 0xebc36b46af809a))))) (q (q (q (q (w 0x22ae45586d6875f 0x1b5a4b1c9630dad 0x20e436b4885910a 0x1fbe3f786d69073) (w 0x4c214fc29f0dad 0x1ba436b4131809a 0x237e02688de8dd3 0x58a452c04d1149)) (q (w 0x4b436b4163809a 0xa660268298825b 0x18321cdc04d0735 0x271c36b404d809a) (w 0x139e27386d68c1b 0x1b5a22fc45f0dad 0x1424262419f833e 0x49e0218126898b))) (q (q (w 0x142636a872109e9 0x1b44369878f13ed 0x27b408281248daf 0x1bae24086ea820b) (w 0x21224c7c1d10861 0x1484225499183a2 0x3cc38a49938a3a 0x266e2b0838a81e7)) (q (w 0xdaa0e6c4190399 0xdaa4d7c263059a 0xdae13182cd0842 0x10e44d9c61f0899) (w 0x271e08c80768873 0x273e1318389055d 0x5424e9c1c70a39 0x138c32e49d78816)))) (q (q (q (w 0x1bea271c23f0376 0x116c42049db8646 0x11b4392845093bb 0x133e267857e8e4b) (w 0x26aa192c32507d9 0x23d2410c821147a 0x70c4da8625137e 0x8540a249ab8482)) (q (w 0x26fe35e82ae936b 0x16c051811f012a 0x90427189ab1496 0x1c09584270852) (w 0x994013881480b7 0x1e1a04ac1c30c4a 0x11ac28e49ab8386 0x164405c86cd0772))) (q (q (w 0x10744df86cf0162 0x254052837d070e 0x1740b786bb148a 0x16c33c84e31356) (w 0x10140958005000e 0x3ac11d8a56800b 0xe0c1c486bd04ae 0x18944f9826480b7)) (q (w 0x26ac0e18a4500b6 0x16e271812b0cf2 0x164c0a785df0d35 0x160423086d10a36) (w 0x109c132865d0676 0x143ab82010852 0x292c0e187690eea 0x28202ec05b0482)))))) (q (q (q (q (w 0xa94061831510d6 0xf1415782ab0046 0x70c14780a9041e 0x1af412b409584ca) (w 0x1b344ed86ca8677 0x25435383d50bfe 0x138c36c833b0386 0x9942b0824100ba)) (q (w 0x109c00284050256 0x1602d8429084a 0x51c0a789130da1 0x7e44f7860480b7) (w 0x164c2ef818300b6 0x904095846503a2 0x1b4c213842904ca 0xaec406804480bb))) (q (q (w 0x16c32b86d108aa 0x18142288147029e 0x60c12082570356 0x203436540458da6) (w 0x1dfc36683bd02ba 0x51c0a786d10576 0x1b4c14a86cf080a 0x3dc1af8a6a80b7)) (q (w 0x7f4005882f0062 0x18ac0d981af03f2 0x164c22786050bbe 0x80436981830d9e) (w 0x60c30281ab04ae 0x1014095805b0da6 0x90402e86d30306 0x109c21482650daa)))) (q (q (q (w 0x166a02dc005084a 0x86436c405d8772 0x8040fe805d14e2 0x1e2c0be88de812b) (w 0x6ac36c86050902 0x1b3404a8257058a 0x177c0a782410256 0x25622686490b26)) (q (w 0x6ac36c874507ed 0x7e61208257058a 0x1fe418783410dd9 0x8040fe80b10eaa) (w 0x254050827b03f2 0x164c22785df0c56 0x4ac16d86d1029e 0x1b5421286cf080a))) (w 0x12a4213842904ca 0x12b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(2,139104395960353),(8,7261360160768925175141195976376392),(10,8892371093803142553798),(14,15637995687),(20,7822356348136871690385),(23,6494033124652429222027),(31,8707921669663579807883),(32,111611974123661),(34,626468390082535615733951602802),(35,114363102224523),(36,7674777892497390665867),(38,990912322330320938),(43,62871706577759590912499848),(45,1139539363417530401),(46,544997684231725112),(61,62871485216827957417484428),(69,129660319644891343849947155),(70,534854176828936409132123234440),(72,127555697582167),(74,76473413586248094888902689),(79,14161445043),(80,995415378846400626),(83,56826191963904516446904460),(87,1585355589789130865),(95,14362542231),(96,1657386792527913033),(115,517972787932479526),(121,517964540790104093),(128,66498963705985443386523794),(129,1139547610694869106),(130,66498963705985443386458250),(137,972895731106341016),(147,8117414163180929843339),(150,121510330515570),(152,48383813427217),(154,136904768585881),(158,222104838832168),(159,1117025214175879373),(165,1612355193965133865),(168,6174670880),(169,74962256293718162583183475),(171,623996742093032377854448730280),(173,50583642456090),(174,128657490829387),(177,307043890381960378622180409382),(178,1612345298024603689),(180,103365435777184),(181,136349643120727),(182,990912328974811250),(183,139104395559032),(186,9150666051479267647654),(194,1630361895557480459),(200,269898132273184108093777444874),(201,76473450479738995181469876),(203,136353804386393),(204,16644243545),(205,927838291000131720),(207,75264524642104469267742834),(209,8597218685024632193230),(224,1121528812259319953),(230,68727597850653),(234,12013682803),(240,12684951709),(243,65289927187896921448718471),(244,544756790485752738703819907216),(246,76171514199767063679664340),(253,170432020283414),(270,13356005721448725045327),(273,1414216051008700466),(275,3355787290),(289,1139531664151781490),(290,1139543211641249949),(302,220457719136328),(309,8276050094276458821431119690956810),(312,1540279456911450119),(315,9298276019114752237646),(316,827042477460455760500823244872),(321,118210990121095),(322,9298244509318174376113),(327,16174710961),(328,1035941177348661382),(329,1049465171377447046),(332,481935193277063238),(335,9187564043225575850098),(337,136905574121644),(339,1058466323519627468),(341,534853270134576201759936684176),(343,66800678634040638034854036),(345,12618608887587232473170),(347,856757874143499355609149071393),(348,486447589735653418),(349,127007620407462),(352,1139547608681250930),(354,9335174000970690699378),(356,1139539912234213546),(365,15772475506),(366,8634067138824709456076),(368,193519952724000),(369,50032946708506),(370,6774587279018832520536411041497158),(371,563012079183962138),(372,1504253408134668358),(374,1855545174051389472),(384,129758144512172),(385,9298244509318241714383),(388,193520221224992),(389,76473450484245341574242449),(390,1135039612953682121),(392,932356187030601873),(398,13245271208861257801798),(402,1585329197416120397),(410,1139544860908814445),(413,846773498512933017),(415,1080985420496978064),(420,1058472919313989746),(422,6936809416135599331503817682403334),(425,34457559077345613054541842),(426,846853145309220564801958363154),(428,118211795902578),(429,118211795427475),(430,120410819158130),(432,120410953375858),(434,118211661160562),(435,120410684416114),(436,121510397894811),(437,9335110967620351402099),(438,981901281160478835),(439,981902380672106611),(444,37481165033591828967522336),(445,8043748803866770071667),(447,1103501769634365555),(450,1135043461982658740),(453,9298280541963685781730),(458,1558296054712582170),(459,1540279456911474710),(460,1540279456911376406),(461,1585317102519705677),(462,896308694488260742),(467,7933045819780329840787),(469,7637875372410832879761),(471,73753072219680453824766066),(474,9334899240155291967536),(479,1540297598853234713),(482,65288783476248604570755208),(486,36271058496239748084465688),(492,75263491412736369298186390),(494,136354006221005),(495,76473745564587181741637746),(496,1558296054712647754),(501,193520221159456),(502,193520221225040),(503,1558295504352788506),(504,1585329197147226129),(506,71032952232056091825291378),(507,544997684231667760),(508,626472622171535567917967384691),(510,139102785249468),(513,75264524660120517112094834),(516,968390482010407057),(519,68727127891997),(521,224306613780509),(525,37480131907821365445066780),(533,413),(535,563016481593032760),(536,3758506006),(537,68727262109756),(538,188022327492633),(539,409875950105526301),(540,517963990832963606),(541,12765628834750780792858),(542,8376917447770257617167462351634511),(543,941365585442832528),(548,66526292361241),(549,66528238829624),(550,420),(551,428),(552,424),(553,972895730300936330),(559,1062978720179257458),(561,15436898419),(562,15705333875),(567,1612345848116207695),(568,7261384920476589561754022821806087),(570,9150666051479267508390),(571,127008761233542),(572,1135039054674198608),(581,37783396492999082734157857),(584,8634067138824910782578),(587,76473745623115283454853234),(588,9187564032779678744752),(592,9150666052579047956630),(593,1179727),(595,1098979471732318311),(602,1139540462795399282),(603,1135043460170186784),(610,1121509569061068915),(613,1657393389933232205),(614,37783101318056363772248104),(615,14020088496555383291949),(616,33853944816845430664527916),(618,213311497658440),(621,9187564045425672847533),(622,586854309268201882395770216648),(623,1139539913509404845),(624,1139543211641512124),(625,16980517037),(627,1139542662825025650),(628,129207314800841),(632,1657386792527921232),(633,1657386792527921200),(634,1657386792527724592),(635,1657386792259289136),(636,9187577559523492823249),(644,1657456613932236848),(645,114860719424487788796141597),(646,97863179329587),(647,972895731106144394),(649,63779392602162),(651,134705409843314),(652,134155586912370),(653,134155586650226),(654,134154512908402),(655,124258908258418),(661,37783396502006285545832488),(662,36272091640008665385730100),(663,13577938607485915627568),(665,139104933027954),(666,136905641074802),(667,39216992786671387072716754495661645964),(668,139104664330354),(669,126039851265291479042154522),(670,1121528814138679501),(672,1139543212648005749),(673,1121528812863586485),(674,14020088512500852293692),(675,1135043461982617715),(676,1139547060938580083),(677,9150688560678224183411),(678,1135041810433212531),(683,1693419988130267224),(684,1693419988130267192),(685,1693419988130136120),(686,1693419987324829752),(687,14020088508102268911676),(688,16980582641),(690,75264635322574959376261330),(700,1711436585663037532),(701,1711436585663037500),(702,1711436585662906428),(703,1711436585126035516),(705,66526628151328),(708,544755279439118145865691332752),(711,64986551913254707258335368),(713,432),(714,563016481593196636),(715,1139547610694828146),(716,136345348079648),(717,544997684231733304),(718,1585333595194130464),(719,62128313196576),(720,213856219643910),(721,1035945575932575878),(722,216055242899462),(723,213308745809960),(724,222652312666118),(725,224851335921670),(726,224853617901608),(727,3449143),(728,197366095593494),(729,12416606359),(730,3547451),(731,124258907996274),(733,216057524879400),(735,3318043),(736,123624987840968476690931730),(739,3318049),(740,218256548134952),(741,129206173704365),(742,3187043),(743,3187015),(744,120960977133715),(745,3948067152569081397327),(746,3547439),(747,114363102060679),(748,1053962173465280650),(749,846853145309220565352855535686),(750,1585335794150318160),(751,3547447),(752,4427475311459307946008),(755,12766200861180407545948),(756,9187541527427469213877),(757,1711436585663029293),(758,981902930294153331),(759,76473450484238745779642482),(761,1062974317032202355),(762,218258695880776),(763,195168951697480),(764,3318091),(765,222656742391880),(766,68725584363552),(768,224306009833544),(769,1585329197416046624),(770,3221569574),(771,563009332418183197),(772,1017933926738837618),(773,1017933926738575474),(774,1139540460714762354),(775,6774587278111916776881606179225670),(776,3481935),(777,3514703),(778,13577938677313427849320),(779,3187027),(780,1585333594590093344),(781,3383639),(782,170430141087763),(783,3449175),(784,3514711),(785,544999334170386520),(786,132505379938449),(787,1589821252104241226),(788,3416411),(789,3514715),(790,1085496717980950733),(791,623996742093032377856596476104),(793,5906235424),(794,1117024664419500176),(795,1121528813870227632),(796,8892371096552592826482),(797,63779392733266),(798,101716369670297),(799,62128581705807),(802,1918659564042247618570),(803,129207784521866),(804,3449191),(805,986406526230118514),(806,131957099831405),(807,1040455773166624934),(808,9187564045424129376432),(809,3416427),(810,120410416431258),(811,3481963),(812,1634868793317122080),(813,9298280541963685781685),(814,1139543212715114672),(815,7707625169460437423097580949741640),(817,14832754893),(819,1040455773166624902),(821,101162116915287),(822,563016481593065532),(823,9187460451637516640371),(824,1666447868322136114),(825,3121523),(826,3416435),(827,53801811172330366824841242),(828,10470162465),(830,139104395567219),(831,61479310120983581885907971940762877992),(832,1017932277471658098),(834,596749969571990183645884940344),(835,13872496542763753201752),(836,127008023109834),(837,1666395641519759447),(838,132505983885488),(839,76473708761179823500034248),(841,1585333595462565913),(842,94902890647218711393550342),(844,7181140018),(845,170432020283430),(846,55616491349509745386070151),(847,563012083009577008),(848,940940819941246109653683372112),(849,61147003124512628533347499552801423432),(850,50033148035101),(852,131955220938833),(853,126457662332999),(855,7181139994),(856,9298276030114096889970),(858,7718010906),(862,12416549017),(863,76171477301709337948520504),(864,563013732679901276),(865,12987070844371237863453),(866,66527433523256),(867,68725382578205),(868,138553096110173),(875,1630431723404550252),(878,1139539913173852367),(879,136905372278899),(880,48384350666774),(881,1085497817761079469),(882,13960298640),(883,1139547610761625714),(884,8670956120073764397170),(885,108203325485551235583762470),(887,9187564034978970435768),(888,1585317101915709472),(891,1360118426768850985),(892,71333560125763489681776779),(893,66526628208720),(894,4239479217460481894408915371786376),(895,986407080079966322),(896,15054128499941211496480),(897,64987289796530653948436616),(898,14832836817),(899,13893189833),(900,3383655),(901,129206509478033),(902,3449209),(903,4482848325663525781442146834940040),(904,224306345467980),(905,119311441690777),(906,517964540790104090),(907,544992735355256857),(908,1139547609688113333),(909,1121528812863619241),(910,36573843430029008950460454),(911,1044962121573064870),(912,16107307089),(913,3099395317540793450536),(914,57181517660198),(915,129207314800794),(916,1058466322848080019),(917,8523413693231168536710),(918,1058466873409683663),(919,968389932254576791),(920,1040450275608486038),(921,132505044328583),(922,119311240405195),(923,119311240388806),(924,13893214406),(925,118207567044679),(926,116562259992721),(927,954876934080757899),(928,170432020135958),(929,166033168400426),(931,75264635318065312367788238),(932,1040450275608043655),(933,9335038901779036323954),(934,1058472370632253579),(935,1135043461982617785),(936,1711436585998581813),(937,63145794622824019616750662465285308460),(938,118211527385238),(939,12416606354),(940,1139543212648169641),(941,1121523864993988761),(942,1139547609016713330),(943,1139531116543705242),(944,12684861564),(945,3514721),(946,1040449725382910154),(947,1139531116141191322),(948,1139543212648005808),(949,117658147283078),(950,139103053766856),(951,34759975013199154105229334),(952,3416445),(953,1121530462063755417),(954,1085470876638576673),(955,9335174018565024350322),(956,172631714603050),(957,1139547610090455154),(958,1135039612953878697),(960,1139543212648317116),(961,1139547610493419634),(962,1139547610627408053),(963,1139543210634641553),(964,1053963273782313099),(965,13208413754460270542886),(966,10805714972),(967,128650578813027),(968,1657386792527921231),(969,1139514067938181145),(970,9150670557827942449320),(971,1932092074401251350),(972,1139543212648317100),(973,1080983221473689744),(974,1085497266461343889),(975,120410483581133),(976,1139539913106604205),(977,1135039063399211180),(978,131955691233424),(979,1687696),(980,127007553347719),(981,1414199009651957786),(982,3449203),(983,6494024117452704669832),(984,118211460325511),(985,8080646800016091431062),(986,13873068562588793446456),(987,34759827421229969580310534),(988,1918659564040838266886),(989,62129386946608),(990,138555109056627),(991,455612715245090992391564951686),(992,13651153631026661179442),(993,66528238829593),(994,132505379938511),(995,1058470171944542317),(996,196819494387782),(997,62871706577752443885592712),(998,129206509420683),(999,129207784136843),(1000,129207314800838),(1001,1657391190909968401),(1002,68724845707293),(1003,1139543212648317117),(1004,986362543550120025),(1005,1585335794418778144),(1006,213862662881379),(1007,139102985822269),(1008,1139544862318485724),(1009,1139531116342493384),(1010,119310837670039),(1011,828759099735015581),(1012,139102986403957),(1013,986406529451376754),(1014,139104060407989),(1015,968391028141899890),(1016,1630362445917413455),(1017,139104597278829),(1018,1103499570611110003),(1019,761196307687768200),(1021,139102986403949),(1022,6174736416),(1023,1085497268072218825),(1024,170431214977074),(1025,10201260055),(1026,186372858675272),(1027,1085495068377850032),(1028,16980091048),(1029,136905573990505),(1030,127007553347785),(1031,9298276030116244635762),(1032,1085481873164337325),(1033,995415378779332754),(1034,7674638252319962136712),(1035,65289410570967669760229511),(1036,139104597278893),(1037,9150670557827942711496),(1038,16107307057),(1039,1139528917520367730),(1040,1139544862318485736),(1041,15532703509397612847191),(1042,114363102093451),(1043,136903694680169),(1044,9187577558973267247304),(1045,72845344589573134576918664),(1046,8855491117553982603296),(1047,229707772936142854),(1048,6383294111765882896523),(1049,1139547610761887858),(1050,8670960626972531286130),(1051,828759099734991001),(1052,986407080079573106),(1053,1139543212648112304),(1054,136904768397426),(1055,16711622828),(1056,58830449360938),(1057,1139527816330846322),(1058,118211594494102),(1059,53199082463666751790989448),(1060,7181058074),(1061,128102769434758),(1062,1040451924674601105),(1063,15503081578),(1064,68725584314442),(1065,9298244509318241820880),(1066,132506990739625),(1067,9298280537012527595635),(1068,1085495068377948360),(1069,1121528813870252208),(1070,1040449725517127830),(1071,1558314196654440474),(1072,13892198475),(1073,130306356666570),(1074,1585329197415661585),(1075,1585329197147611168),(1076,190221619118109),(1077,8043753311868605218931),(1078,1139534964968824946),(1079,463919145969901590),(1080,213310893596689),(1081,121510599196879),(1082,118761685926023),(1083,113813010128967),(1084,1135044010798555251),(1085,124259109585010),(1086,8486475169637500305608),(1087,13208413754460270772294),(1088,1121528813870399656),(1089,990912328638890130),(1090,1121515068901204082),(1091,129206576603275),(1092,416),(1093,129206576603341),(1094,1058466873409683661),(1095,76171514199764863985320051),(1096,132506923425997),(1097,7717863450),(1098,1121530461929537689),(1099,1139547611365474472),(1100,28723617905),(1101,132506990280809),(1102,8486475169637500330190),(1103,12322934004626561294410),(1104,1558361475654434842),(1105,1040450275608510671),(1106,66526292607008),(1107,9335151511563212128460),(1108,1040449725651345608),(1109,8523368657784718033010),(1110,16107814993),(1111,195164521971718),(1112,10469728283),(1113,9335137998014544224463),(1114,1058470171944542347),(1115,1062978720179503218),(1116,1139547609419391129),(1117,65289410557456870878118033),(1118,8523377665534265466995),(1119,9298240006267967611082),(1120,13577938677313427013680),(1121,623994324019996184869802205299),(1122,1139531116678127770),(1123,1630433370859986986),(1124,132506722099345),(1125,76473450479738995382894798),(1126,3911169165215450349574),(1127,129207314800711),(1128,986406529921523826),(1129,1058472920589443186),(1130,76473745650166570851860680),(1131,118761685434451),(1132,1139543212648267957),(1133,9335169526510470668403),(1134,544757697290793403921059741836),(1136,139103053611165),(1137,1612345298024849487),(1138,1666456664415027250),(1139,8523364149784292188275),(1140,990912325082046578),(1141,9335174027361318928498),(1142,1085494518957662409),(1143,103915929796765),(1144,111830250518345513156714546),(1145,132506990485680),(1146,132506722107537),(1147,4026941466),(1148,1139547609687883890),(1149,1058472919582457970),(1150,188022327394329),(1151,12618117938602933084182),(1152,1058466873409249419),(1153,103915392925853),(1154,13872496542763753201751),(1155,103365905481785),(1156,13577348635934797389872),(1157,1630361895557636173),(1158,1711436585126035485),(1159,136905372663977),(1160,1040450275608510665),(1161,127008761258150),(1162,116562125701265),(1163,1040450275608019079),(1164,1585333595462623264),(1165,1139531116543623282),(1166,166033437286448),(1167,1085495067505197165),(1168,968358042658816138),(1169,136904701575337),(1170,9298244509318174605513),(1171,121510733349021),(1172,103365435662481),(1173,132506990542993),(1174,127558852821160),(1175,136901546647641),(1176,136905572950073),(1177,1121523866068074712),(1178,1135043461982658675),(1179,1121528814004502732),(1180,1067473522573025395),(1181,136903762043084),(1182,11544125595),(1183,1121523315976560841),(1184,1630371792169033826),(1185,136903761952921),(1186,1139547610090717298),(1187,124255217016946),(1188,136904768684185),(1189,136903694655602),(1190,139104060407965),(1191,139102986149997),(1192,7969898747490334834833),(1193,981904029939548275),(1194,1139539913106366621),(1195,1396182407488675862),(1196,132502963167313),(1197,132502963200081),(1198,1139547609687761010),(1199,139102986346610),(1200,1121528814205984944),(1201,1139547609688113266),(1202,130306826453197),(1203,138553095487520),(1204,85768014364714),(1205,6494033124652764766344),(1206,1139543212648169617),(1207,1040450825364340943),(1208,129207314809039),(1209,1044962122311327951),(1210,1058466323519676623),(1211,111610900471954),(1212,222659493994568),(1213,9335174029561080512725),(1214,13893156939),(1215,932353982906196050),(1216,108208011521560239842902054),(1217,32039633624114613744893962),(1218,139104597401773),(1219,1103511116020621519),(1220,129207314800721),(1221,986399382491603098),(1222,224308761436232),(1223,7717978134),(1224,7718395930),(1225,7748434218219788238904),(1226,224858248519724),(1227,121510599155912),(1228,196819561537634),(1229,1121528814071767266),(1230,12618036865563303231567),(1231,9187564043225576104141),(1232,1058460275534569670),(1233,886399526425364955981353730054),(1234,132505581248713),(1235,12685041810),(1236,132506990731433),(1238,132505044304017),(1239,8670960626972396986483),(1240,13892198471),(1241,343),(1242,101716906573977),(1243,231454110662726),(1244,9150553451042148909206),(1245,12987070839973459787793),(1246,53199119357155449502834823),(1248,1396163716999069721),(1249,136904768684193),(1250,7969808679346279465096),(1251,57128238951367436309504136),(1252,132506654998697),(1253,14631010331),(1254,563016479982411856),(1255,8154420248466060157078),(1256,1085487920612253835),(1257,134154512384051),(1258,1121530463808970936),(1259,68725584298016),(1260,116009685147786),(1261,544986138285826065),(1262,13060808273374600577066),(1264,118211392749703),(1265,172630506700850),(1267,981904030141407378),(1268,120960977551507),(1269,1085496717511073962),(1270,8117414157133615882380),(1272,1117024664621359272),(1275,199018853261410),(1276,16913219677),(1277,190221619183645),(1278,8195009592078595304595239553302568),(1282,1747430194014388253),(1284,199026839224427),(1285,170432422887465),(1286,117581244339748101895807014),(1288,3911169165217732329512),(1290,1139543212648169648),(1292,129207784661199),(1294,995410430440046736),(1297,14631002247),(1299,65288783476248604570755222),(1301,70126183868681498328629382),(1302,1666395090623094871),(1303,9298244509318241558704),(1304,222657211752454),(1306,1121528813870252141),(1308,1612351895698735207),(1309,16174923953),(1312,131953543487632),(1314,10470228001),(1315,1139543212648358057),(1316,12081045649),(1317,10201727009),(1318,101166680875153),(1319,8671005666816961405130),(1322,1085494518219399313),(1325,13960265872),(1327,792721505079328849),(1329,56825306493165181198278796),(1330,132505379922118),(1331,1085484072322023622),(1336,14362542103),(1339,1414216053290786842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2249531,get4 s2249531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2249531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab41b68093055d 0x80405880c7108a 0x177c0a7869b03fe 0x744132812b0b26) (w 0x5a60b481548127 0x18fc23d86cb0f52 0x21ac2f683b1055a 0x24c36882810256)) (q (w 0x24e36a8265080a 0x171c51880610265 0x18625484590c82 0x119c15b8a4f0d95) (w 0xf8422a82b500c2 0x1c541a58a2d086a 0x41c20280930d9a 0x113c31586210d9e))) (q (q (w 0x16c04a844d0f5a 0x10a42128427000a 0x177c2c9405b8482 0x24e02d8a4480c3) (w 0x12f404687350051 0x854012841d0842 0x514367817b0da6 0x8ec11182210d32)) (q (w 0xa6114823f0b0a 0x10c40ff82090c89 0x3a445c80b10db2 0x2560eb85930bbe) (w 0xec415383b50d95 0x1db42108027012a 0x3c4077817d0da6 0x23dc11086990d9e)))) (q (q (q (w 0x164c2da86bb0446 0xb24153842c83f3 0xec41c183b50d96 0x2c40a681fe8447) (w 0xd4436683a90b52 0x7440ad80f30682 0x224c0c085930bbe 0x1b4448886cc81e7)) (q (w 0x22c0a78341069e 0x25407480b103fe 0x3cc367876d004e 0x22e436c8a0b027a) (w 0x1b4c0bd81810446 0x42408788491126 0x95c0d581f9045e 0x1aec20281d7041e))) (q (q (w 0x16d401485df089e 0x140e886d50b26 0x22e09580930cf2 0x53c23281750da1) (w 0x86434d8549028e 0x5140dc82570402 0x16d401489290116 0x140e885930bbe)) (q (w 0xa633c80930256 0xc8421e83731339 0x25c325408b8c36 0x2563058609128e) (w 0x10ba04bc52113a5 0x1bd437980f38416 0x144a087c0b30872 0x10e4291842f03ee))))) (q (q (q (q (w 0x1acc35c86b70696 0x7e63d6844c82eb 0x113a010c02101c1 0x11fc2ac42238f2e) (w 0x15d428942ad8e1a 0x7441a586b50e2a 0xd7e3b88888856f 0x71c34c43738abe)) (q (w 0xee44d983968713 0xef636683978db2 0x299a210c62707d5 0x13da213c9a50e7e) (w 0xaec455442d88fe 0xd74132443d91ce 0x175c39c84650576 0x1b42235c47d0fa2))) (q (q (w 0x192440586d31472 0x1fd405f8943089a 0x30c00d87390fa2 0xaa409a45758132) (w 0x2fc2ba835d04ca 0x30c00d85d70e72 0x2c41cb40bf8132 0x11ac05f86cd0682)) (q (w 0x264061801b0032 0x1b541968478817f 0x10821cbc6d30d4e 0x175c18b8319056a) (w 0x25fc36d44218036 0x258c1de446b8d9e 0x2c436788510db6 0x6c1a08317056a)))) (q (q (q (w 0x2fc4f3881306de 0x245205fc0990186 0xdbe05f83590746 0x2ec18b82d70011) (w 0x2fc1d1809905af 0x160652589668aeb 0xdbc2c087830c69 0x1f1418c80190692)) (q (w 0xe8c39c82650552 0x15d405e87b106b2 0xdbe05f839f0132 0x108636789f90841) (w 0x292c3d887a50fc2 0x2641bf8341017a 0xe8c1b7886b06fa 0x4822bac0bf073e))) (q (q (w 0xb5c2ba4581826e 0xb5e05f83a30132 0x15d605f80991241 0x2642ba84210179) (w 0x12cc2c344218682 0x18ca2c2c97b0c9e 0xc5c21085850332 0x2f43d88319066e)) (q (w 0xdf404c837f0aea 0xe7c1d1836f10d6 0x10864ec82d7017e 0x162c1258241108d) (w 0x4ac05e8013130a 0xdf416b846b1242 0x21ac210809906fe 0x2fc1b7839f0746)))))) (q (q (q (q (q (w 0x2fc1d187cd0682 0x92e40e85088027 0x2fc1d187d10025 0xb5e39780be8027) (w 0x148432688a70db5 0x194c399863b0956 0x2436888890f1e 0x9944ec864f0da6)) (q (w 0xad41f982c705aa 0xd841ab846505ae 0x4c05f80990682 0x27e436086da85af) (w 0xb5c1d185d886df 0x112210c013017e 0x99420686bb026e 0xc5c15a82cb07c2))) (q (q (w 0xd043bd87b50402 0x10ac34184610d9e 0x1b541b7844f0c56 0x53c0ff40458da6) (w 0x2c402282cb838e 0x1b442c985df0746 0xc05e801305ae 0x2fc1ac80990842)) (q (w 0x2c4165851a808b 0x177c23080450a42 0x11600986d10b26 0x11fc100856b0db1) (w 0x53c51c81fd0dd6 0x2c436a804506fe 0x177c369839f0132 0x1b4422686490b26)))) (q (q (q (w 0x11600980bf05ae 0x214425587f30db5 0xdf44be88890ca6 0xd04435837f0f1e) (w 0x22165c6cf0da6 0xd6421387c50f62 0x26436880450596 0x4c05f83a3073e)) (q (w 0xaec454404585ae 0x2661d1831513b2 0x177c1f7821f03fd 0x113c2c988410c56) (w 0xad4154897308aa 0x10f434488a9028e 0x2641ac86cf0682 0x1b4c16b80b106b2))) (q (q (w 0xe8c1cf83150026 0x199a04cc0bf008a 0x264232864f0032 0x4e00980bf008a) (w 0x1cda022c0ad024d 0x2b61d0809987a2 0x113205fc0130749 0x1a0422a86d1136e)) (q (w 0x1b440a78740824f 0x49c154c44d0b5e 0x4c05882671146 0x2b400180c3017e) (w 0x2fe00180bd0186 0xbdc0de89030201 0x144526807900ee 0x1c4c09b87a701fa))))) (q (q (q (q (w 0x1e9c0de8814824f 0x1bf411c823d028a 0x1c4c0288127023e 0x30c06880d701aa) (w 0x2fc00180bd026e 0x3ac01287a681a3 0x35e05f87a681ab 0x49e00180bd004a)) (q (w 0x754212854703e9 0xdb405042bb8dfe 0x13c02581c48597 0x49c41b81e1023e) (w 0xc05e813701a6 0x3ac41886bc824f 0xc05e8137024e 0x29343d3412781a2))) (q (q (w 0xb5e49487a6838b 0x33c05f81c5028a 0xc05e81270152 0x4643fb80d6838b) (w 0x49c06681c503c2 0x33600180bd026e 0x78408a86bd01a9 0x51206ac137047a)) (q (w 0x95c5268075078a 0x93c03b4119826e 0x13142a3412781a6 0x2840ea81f5070e) (w 0x2a4013810111c2 0x293408c814500f2 0x4dc06b812704ae 0x3f406a82d7007a)))) (q (q (q (w 0x2f405f80d1019a 0x1d6a03cc0030186 0xac13240cd8936 0x56444e817906b2) (w 0xcf2068c71307ea 0x22f206ac02b004a 0x4740ac82651202 0x35407581790156)) (q (w 0x141426c871301a2 0x9040018855145e 0x4dc10a81bf04ae 0x21f41c080ea81a3) (w 0x1e9a06ac71304ca 0x12740bb80d51056 0x6fc0e980d10926 0x35609b8141042a))) (q (q (w 0x4a42f980fd0141 0x12940288477023e 0x1f941eb871307aa 0xc42584fb078a) (w 0x14409440d78152 0xb41e2871310b2 0xb2a08cc0a90006 0x3ac15283a50576)) (q (w 0x97c13083d50b12 0x2a406b875b0232 0x20dc0e181bb028a 0x66a06bc1e1026e) (w 0x34c35e81bb009e 0x2fc03c80d501ae 0xc06180bd026e 0x1e9a05ec92100f3))))))) (q (q (q (q (q (q (w 0x34c09b86bd12d6 0x11f415440bf9476 0x1b8c3ca40d58b6e 0x4664c7834881af) (w 0x1c3429085590db1 0x464232844d0a3a 0x35406b847b08fe 0x248406180190036)) (q (w 0x4c147863d0b66 0x2c410c820f017e 0x55a00cc20100f2 0x204205fc79509b2) (w 0x139405f40c38376 0x43c0ba40bf8f2a 0x17a414740d5832e 0x43e26c868d027e))) (q (q (w 0x16412b821911b9 0x17a41478145047a 0x43c48784d904c6 0x1f1419c87a6821f) (w 0x98c12f810f1036 0x26a40a2410f89b2 0x245c4d7411989b2 0x61c0048019116e)) (q (w 0x27b446e82ef0a6e 0x30c3468257034a 0x4640dd823d00b2 0x136408789a904c6) (w 0x95c19c81e88187 0x8e40a1868d0a06 0x12f42f981888233 0xbdc27e8125125a)))) (q (q (q (w 0x13644d482ef05f6 0x41208ec2390286 0x6244f584bd05ea 0x50c26c803f09b2) (w 0x354366403f8472 0x47401f40d590d6 0x30c08c814308be 0x35201fc4d9021e)) (q (w 0x24f425d40d584c6 0x7ac08f80d508e6 0x49e11c8143041e 0x1c03c80a90f7d) (w 0x11cc0c480d50006 0xbc40938301097a 0xfc214842305fe 0x70c22f811d09fe))) (q (q (w 0x26a406181430232 0x7b201fc4d9021e 0x98c087803f0ac2 0x30e33387a6807f) (w 0xbc44f640d588ca 0x354395831305ea 0x35611c84650012 0x27140cb8a710dc1)) (q (w 0x5c146801b0d9a 0x11c024401b84ce 0x30c02884650e56 0x119400e801b01aa) (w 0x1ce43d3401b828a 0x24b44cd84fd0036 0x70c0df803f08ca 0x10a4270401b8376))))) (q (q (q (q (w 0x1ea43d3401d8482 0x48c01e89470012 0x79428d40478252 0x24b427e804703e6) (w 0x13fc2398a5a808f 0x1243e287a68093 0x6fc0a28263008e 0x6e00d81bb0386)) (q (w 0x11e3d3832f0605 0x18e44098369014d 0x129400d842305fe 0x97c407804709f6) (w 0xfc0e181bf04c6 0x11e00e82391296 0x13f423981c314b5 0x214a024c03f08c2))) (q (q (w 0xbe437240a785ee 0x124053801b05e6 0xfc11c81c308c2 0x62a00dc047003a) (w 0x11e11e81250086 0x4dc0c580070089 0x16427281a5008e 0xa140a2868d047a)) (q (w 0x1184131801d0efa 0x16841158a04803b 0x74407880ef0d32 0x1160a4814d1322) (w 0x1b42024c0b312ad 0x99c234847f08f6 0x1241df86c5028e 0x164c2ef86ad0416)))) (q (q (q (w 0x1dba053c44f0c42 0x2ce35686cd14e2 0x30e1d8840512c5 0x5ac05340d58db2) (w 0xa12053c5510d9a 0x1cc2087c9610cb6 0x24ec009c8a30026 0x26208ec99f0233)) (q (w 0x48a04cc013050e 0x25c2093c92701f6 0x1ba43e2413f9166 0x55e16989710b46) (w 0xd8416984e90fc5 0x4c382876482b3 0x10e4290893082d7 0x140a0bac5130862))) (q (q (w 0xd5c13241798c4a 0x134c4ca8660830f 0x10044f480fe8317 0xea41c189b8832f) (w 0x19c03285a08337 0x79646588d8838b 0x16720f4c5210a35 0x229436c41eb8772)) (q (w 0x8e61dd82e083db 0x110426a82970531 0x64e0f2819284bf 0x15f20f2c73d110d) (w 0x1952130c52106be 0x8a41104263856a 0xa5e1a088e4850b 0x53c02442998cce)))))) (q (q (q (q (q (w 0xaee202815a8093 0x10c216bc0b90751 0x1e204bc44b012e 0x8ec3c24079800e) (w 0xb2e165881285c3 0xbc6009895310b9 0x1b62179c2d50ca9 0x1b5435386d10fa6)) (q (w 0x2074390852e85eb 0x1b6217cc6d50da6 0x274427c86790b06 0x10140e981430f46) (w 0x25d44c3841d025a 0x118c431831902da 0x22d425e89710e9a 0x3f402182d5000e))) (q (q (w 0x1f5436d412d85e6 0xd5c3f182ff8d76 0xc4c2d183190f8a 0xc4e886790e0e) (w 0xc0e17980fd05aa 0x185c13a800b06a9 0x6cc36685a7105e 0x76c0e7818d0c42)) (q (w 0x1abc2278605012a 0x60c0a78991044e 0xf8c36986d10daa 0xc4096830308c2) (w 0x19e2096c2f301da 0x76e17980fd13a2 0xe1c4e787570a39 0x2914426835d0f12)))) (q (q (q (w 0x1dac07e80070cf2 0x23ec09580030d12 0x4b4179804305aa 0x115433887e28007) (w 0xb9c3d688b50db6 0x26440e8844d0da6 0x76c36a80030d76 0xb5438380fd01da)) (q (w 0x181c36d400385e6 0x7e428a83410fc6 0x22d425e84550982 0x3b44c881d10da6) (w 0xc4c18c87070086 0x3f435d82d50006 0x218c2c6400385e6 0x71c36d891b0eda))) (q (q (w 0x1abc42482290466 0x3b435d8003109e 0xbcc096870701fa 0xd841ff400385aa) (w 0x166c39d878a8087 0x2c42d8878a825b 0x76e37f883904ce 0x1c420fcc8a10a3d)) (q (w 0x2d41c985c105d2 0x61615e8184844f 0xaf618c891f0afd 0xb56202858d13f1) (w 0x1aec27a87610ff5 0x10ac202840d0cca 0x15bc36a88ad02a2 0xbce3c986ac85cf))))) (q (q (q (q (w 0x24e04987e90f85 0x291421786db0ec2 0x66404943038416 0x234c24840938db2) (w 0x20044dc819b0da2 0x25c0e381130162 0x164c2ef83610a3a 0xc6447a88ac812f)) (q (w 0x11fc04b89f90d26 0x1f0c36286310a42 0x82c52580930856 0x24e36c81990606) (w 0x18fc290809713f1 0x82c0cc86cb0f86 0x1a4a089c6d50db2 0x11fc04b89f9057a))) (q (q (w 0x44c31886910a42 0x6f421587c30d8a 0x8a4120876103c2 0x66410583030126) (w 0x24e5258a450db2 0x166c23f88c90da9 0x13bc30240978d8a 0x1a6c4278183095a)) (q (w 0x1c7c36a8455028e 0x11fc36888c912e6 0x1b1404b85df0cae 0x82c525859308a2) (w 0x24e04986d90332 0x1cf4089c3cf1109 0x158c38f419b80fa 0x51c0a786d10026)))) (q (q (q (w 0xaf4030869a857b 0x20fc02981b90336 0x1860958a4b0402 0x46423283311341) (w 0x53c368828708fa 0x7fa0a3ca4b028e 0x31e0e8869b018e 0x51e0a385930bbe)) (q (w 0x51429a849f04c9 0x24ec4a585690ada 0x29340a383ab0337 0x4ac5258a4500c2) (w 0x11fc3dd40618126 0x1b540d58145107a 0x95c3ba88ad098a 0x291403081e1028a))) (q (q (w 0x51e049883f0256 0x1b442ef814f018d 0x10ca15ec8790b26 0x5b42b386cf0a42) (w 0x1dc17b82ef02ee 0x292c02a812b00fa 0x1d8415e819b148a 0x6f412b82290482)) (q (w 0x292c522883f028e 0x1f20a3c12b0126 0x2374050892711a2 0xf3c28741778226) (w 0x4a446e802f0702 0xc641f68405024a 0x263c31880c900fa 0x293410081770856)))))))) (q (q (q (q (q (q (q (w 0x50c11e80530372 0x1845258a45028e 0x95a017c12b0126 0x1ab2030c1bd042e) (w 0x133427a402f805e 0x24e03c800880fb 0x163c05e89c701c1 0x6f44948025042a)) (q (w 0x992064c12b005e 0x1dc03f80550eaa 0x40405580d9019e 0x26f400440cf84ae) (w 0x5de06481e0828f 0x95c10780c90289 0x66e017812b02ee 0x249c06c87550101))) (q (q (w 0x1e407e8125023e 0xbc0cd8053028e 0x496095817704ae 0x28c09383d512a1) (w 0xbc0bb81250172 0x37c1d441258256 0x414531870f013a 0x2e4051814500a6)) (q (w 0x15403d4007800e 0xdf416582650e7a 0x4041d483ad1176 0x37c38287ca80a7) (w 0x14e08080530e26 0x46c165873d0101 0x37406c83a9019e 0x83c00380530156)))) (q (q (q (w 0x83c00380bd04ae 0x324095802f04ae 0x1e06481e1024a 0x282029c0bb0d39) (w 0x26c0fa893510e6 0x49c4f6811f0852 0x1cc03a83d70e26 0x2e42c780e5004e)) (q (w 0x209405040558152 0x24d40fa40738e0a 0x3f4470807303aa 0x47c09483d707aa) (w 0x2403c804b01ca 0x83c054805300aa 0x1c095802f1492 0x15a003c0c903c2))) (q (q (w 0x12e38980df07fa 0x248426087af0df1 0x111c22186a101a6 0x1d3c22585590fde) (w 0x804095851d0a42 0x1a4434186310ade 0x112a02ac7570856 0xec40ed40578886)) (q (w 0x1ce207859b0d9e 0x106424582350cd9 0x1b440a7807280eb 0x1d41198373109e) (w 0x2c40fe40738832 0x220a03ac14f025a 0x20e414080b90eda 0x1b3a03cc3610dfe))))) (q (q (q (q (w 0x1b2c03c815d10d2 0x1d436882db0026 0x113431585df0c92 0x1d635d844f0b26) (w 0x10c42c580b10a95 0x12c03a81d10052 0x1aec10080730db6 0x6e412b82190db2)) (q (w 0xbc49481450256 0xebc280404b800e 0x130429080d700aa 0x24342be809506c2) (w 0x10ac20786910d9e 0x1b6c20c8233039a 0x1b6402586d509c6 0x6e412b82190d76))) (q (q (w 0xbc0958929028a 0x156124804b800e 0x1ef42a286730a21 0x15341d240758db2) (w 0xf5c4a4877308e6 0x12e422a846300ea 0x1d60e886990da6 0x269c1ad8365101d)) (q (w 0x2e432540798d62 0x148428e89a70136 0x1a44367857d06c2 0x1ee114842b081e) (w 0x68436d841900ea 0x8a4017823f032a 0x15400386bb0096 0x207c05289a680eb)))) (q (q (q (w 0x28aa040c08d01d6 0x6f452f40a58942 0xb3436940c9804a 0x1b3c357836107f6) (w 0xfb4202840d0216 0x2232067c42b0c62 0x32406740d38eda 0x8a404083b10e26)) (q (w 0x51412380250d76 0x1d402580070256 0x232040c02f00aa 0x272c1f688c50762) (w 0x1ad431880ed0216 0x1aec11480c90856 0x4ac0a28247004a 0x15403a804b000e))) (q (q (w 0x118a012c081005e 0x15fa025c799148e 0x189428184c106be 0x14741b083590d92) (w 0x1b6420c859480ab 0x189428184c10d76 0x78c36d877300aa 0x8ec003822903e2)) (q (w 0xbc10781c304ae 0xe3203ac0250256 0x20620286c906ae 0xf44040866d0db1) (w 0x1b6c3b9805500ea 0x8ec0f881ef03c6 0x4ac0e182570452 0xbc012820f000e)))))) (q (q (q (q (q (w 0x10640e6807a80ab 0x1b6c01786bb0db2 0x95c11d81f10ee6 0x9410780070256) (w 0xca42664075805e 0x14a403983f70412 0x213c2bf857d0da2 0x10ac1b981cd0d22)) (q (w 0x1ce20c82330db2 0x106403982610ee5 0xbc10781d70466 0x1ee1eb88b880e7) (w 0x242422a84750da1 0x163429084c10a22 0x1b640e880290b16 0xb6c48486d08103))) (q (q (w 0x8ec30684e70982 0x5540f98052811b 0x23401480810b16 0x10ac22686650f5a) (w 0x1b6c11d807b0db2 0x1d40d586bb00e6 0x9410781410256 0x1c02a86d5005e)) (q (w 0x282c5088510800f 0x14e05c8092804b 0x83c15580e50f62 0x27843df40558152) (w 0x2a43d38055015a 0x1c33c820f0282 0x51202ac12b005e 0x8605d86bd0042)))) (q (q (q (w 0x1c33c8053005d 0x3840b8825680a7 0xe741d34073842a 0x1cc0a280590e06) (w 0x288c0298009013a 0x4ac0918129007a 0x1540038679005e 0x10417d86e4807b)) (q (w 0x26c35a851c80e7 0x1cc09080ed013a 0x3941eb8713070a 0x90411481e1042a) (w 0xf411e802100a6 0xbc02a80070cf2 0x1ad433b40738256 0x8a43b086cf13f2))) (q (q (w 0x48407686790482 0x1af4072871300a2 0x14c0398009134e 0x19e401e823d0042) (w 0x4ac0178055000e 0x3f407d8008807b 0x1044c540518cf2 0x38401580510b02)) (q (w 0x8402982490f7e 0x19e4017812b047a 0xae01e8055000e 0x8c00b87b304c9) (w 0x8402c871301c6 0x48c09480510176 0xbc095803d0056 0x8e02a80070cf2))))) (q (q (q (q (w 0xae1ea80bb102d 0x38c01ec2a50759 0x249c1ea802b00a6 0x1c33c802f0256) (w 0xf5401e40418046 0x101435483ec807b 0x201c2158631067e 0x39415783b1132e)) (q (w 0xf4016821502e2 0x1c017812b1096 0xcfa01ec0530046 0x8c07183d5132e) (w 0xbc0038053007a 0x18fc13b40518256 0x144050844b0d7e 0x80402084050a0e))) (q (q (w 0xf5447087050762 0x1c4c10c86d905fa 0x38433c802301c6 0x1c0958053007a) (w 0x140c4f84051805e 0x38410c821500a2 0x38c38982fd0e0a 0xbc029812b007a)) (q (w 0xf4070824f0046 0xf6017812b00a6 0x1040ce8a23023d 0x4ac02a8021047a) (w 0xbc01e80070cf2 0x198c38983ac80a3 0x1ed202cc0bb0512 0x10ac1d88683122e)))) (q (q (q (w 0x101436a86cb0c7e 0x16405085230402 0xac47086db0082 0x86436c80bb0046) (w 0x8411e805104ae 0x4ac33c8055007a 0x1a12039c007005e 0x2842918073143a)) (q (w 0x80410c86d900b2 0x238436d805104ae 0xf4010802b047a 0x4ac01184050082) (w 0x1540038679005e 0xa0c05f82648043 0x95c10a80dd122e 0xec42ad40238176))) (q (q (w 0x51434b81e70e1a 0x8a411e82490afa 0x2ac02a812b0046 0x1c33c802f0042) (w 0x1a5a011c56f0aa2 0x7842be80d1055a 0x11c0d2402b8452 0x99450e803f09ca)) (q (w 0x37435e804f0eaa 0x14c004802b04ae 0x2ac34287c50046 0x84051812b03a6) (w 0x1540038679005e 0x8e02a828f00ae 0x74c28e836113f1 0x19e401780210146))))))) (q (q (q (q (q (q (w 0xae2b78055000e 0x741f683b1007d 0x23cc28182650632 0x13941408264803b) (w 0x3740a280d7075a 0x8a412b82150032 0x1ac400e84c10afe 0x2ac21586310d22)) (q (w 0x28c095828f03a6 0x1c33c802f0042 0xac2b7855100aa 0x153c01180198a46) (w 0xbc01080ab0ade 0x1542a880070cf2 0x2ac2a78018803b 0x15bc2a8802f0042))) (q (q (w 0x66003867900aa 0x110c260889b0aad 0x1a4400c857d0af6 0x95c114842b0d06) (w 0x154147801d0402 0x26d412b40198256 0x19e4095824109c6 0x23bc12b401d851e)) (q (w 0x6436c8219019a 0x4ac147801d0db6 0x1c33c802f00aa 0xeb400b884a8033) (w 0x8644a480bd01d2 0x84051812b07ae 0x760038679005e 0x8e01780bb00a5)))) (q (q (q (w 0x213a015c2cf1315 0x21fc4fc86d106e6 0x15bc36a844d0c92 0xac1b6807908aa) (w 0x5c412b8229022a 0x99c1528265005a 0x2ac02a83a9075a 0x15bc00e86d90032)) (q (w 0x24095802301d2 0x19e401780210146 0x5c1d6402d800e 0xbc09580e9005a) (w 0xa243d3402d8046 0x1cdc3d3403d800e 0x8401680ab007a 0xf601780070cf2))) (q (q (w 0x199417c82d10b95 0xf4004856f0856 0x4ac0a2823d04ae 0x19e401080a300aa) (w 0xbc01687130032 0x1c7c17a403d800e 0x59c21586650f4e 0x25bc052404182e6)) (q (w 0x6402087a713c2 0x19e4055801d0046 0xbc01680db000e 0xbd2011c03d0042) (w 0x10ac33287a70026 0x8c00c80dd003a 0x76003802f0042 0x130427a842b0cc9))))) (q (q (q (q (w 0x16c390881d0b1a 0x19e412080190daa 0x1e003801d0db6 0x1b4a00cc3b10025) (w 0x272c35a401d8d5e 0x8e0e285a68043 0x4f4222818d0afd 0x14ac2fd84f109e6)) (q (w 0x13c2016c5290996 0xb419486fb0ae2 0x1a0c10482050aae 0x10ac36287710cca) (w 0x972016c3b91112 0x17842f18231099e 0x77c2be402f841a 0x1c42017c02f03ba))) (q (q (w 0x2564362403d8b56 0x21a2020c20b0c66 0x39a023c6a5060e 0x2102006c00d001e) (w 0x1bda007c0370072 0x12543b6403782c2 0x143201cc9630f06 0x238c0ff804f838e)) (q (w 0x20142ed4051829e 0x18441748411063e 0x11443fe86330c3e 0x17f436d4053889a) (w 0x15e299898480ab 0x19042fd8a3105c5 0x222433a8a2d08b2 0x1ce1098a2680b3)))) (q (q (q (w 0xde203ac3290c65 0x14e43e240798772 0xb6240802c80f7 0x2492040c72102a1) (w 0x249c1f580938632 0xee4029409d880a 0x2b6457845c814b 0x51200cc0190d99)) (q (w 0x1b3205cc2450486 0x2ee1d883b90026 0x2f618d841507d5 0x197a05fc27d0621) (w 0x148c21586fb0d22 0x32612c825b082a 0x3f41ff802b030d 0x236c0c382dc8057))) (q (q (w 0x1c02066c46511da 0x2f430c86010782 0x23a43c48008819f 0x146a068c361084a) (w 0x132429084ad08aa 0x5206bc17f0bd6 0x213200ac27d0666 0xea436640d99236)) (q (w 0x376290804c81b7 0x1a8a06fc71311ad 0x38633283c1078e 0x180c30c83c10d45) (w 0x197a071c3210b3e 0x275c2fe83c1078e 0x39e21586910816 0x197a075c4070be9)))))) (q (q (q (q (q (w 0x3f61f583090536 0x1f842c685170fad 0x9ec347410189ae 0x118443687c514ca) (w 0x10fc08083fa820b 0x20ec50a81790eda 0x20d2080c4d7096a 0x219c30183b1080a)) (q (w 0x46e4c481ea822b 0x10ac2cf80e10b05 0x1d6425a862481c3 0x22c411411f89ae) (w 0x22e1dc86650cd2 0x992090c71b033d 0x1f5c3c041258a7e 0x15b437781a2824f))) (q (q (w 0xf4c069893a8253 0x145429083410aca 0x34e22a84650a22 0xe2a096c5351129) (w 0x51e2b0814188ca 0x250c1ed8859135d 0x109401441559292 0x69c14282568053)) (q (w 0x148428941618356 0x25ac08b833a82cf 0x253200fc01f00ee 0x231c2004077884a) (w 0x20ba08bc42500ee 0x7f20b8c1b3035e 0x24740a781ab120e 0x59e1a0816682e7)))) (q (q (q (w 0x1b3203ac3c700e9 0x1a62016c007005a 0x206a0bbc1cb045a 0x101418c816d0966) (w 0xec442287fd0c66 0x5fe04a883906c2 0x6ec404860d0289 0x40626b8101037e)) (q (w 0x16e20c3c5ab04d5 0x2c0c6c0690b4a 0x21436780f70017 0x5c20cac06b060a) (w 0x1d0c01b81af08e2 0x7fc0ec81d1043e 0x1b5407b814f03fa 0x177c2ea86d10d9e))) (q (q (w 0xde22686490b26 0x53c2bf821b03fd 0x25b426086db13f2 0x1b440e183370f3a) (w 0x1a442c985df006e 0x1c9c0ca84a90856 0x2334516403781da 0xdec14c4171816e)) (q (w 0x2c40b886cd10ba 0x6320cac1d108ce 0x3dc0ca81ff029a 0x74439386cf01ea) (w 0x177c2548037109e 0x1ac22687ad0b26 0x2a01bc0ed060a 0x1ab2042c033010a))))) (q (q (q (q (w 0x10d403f8265004e 0x1b3439e8341058e 0x182443d851f0caa 0x2140ff81c703a2) (w 0x1ac0a7891d0356 0x3b436886d3060a 0x7a4219402788c2 0x71c10d81d10ec2)) (q (w 0x53c04281ff02e6 0x118401386cf1396 0x175422786210da2 0xc1403585930bbe) (w 0x2120cdc0370da6 0x6760358085860a 0x16d4218820102c1 0x16e403441618b26))) (q (q (w 0x8c40a4814d0b76 0x1de42ef89e303fe 0xffa034c5b50306 0x107c03481d106ba) (w 0x45c36d8033109a 0x60c44486530b26 0x67e182806b01da 0x1a4114875f0db5)) (q (w 0x1472034c5b513c6 0x7441ae83ff070e 0x3c44268069038e 0x164c0ce819f0d76) (w 0x3b4369830500d6 0xbac14d852c80d3 0x10cc2bf855506ee 0x1d844fc87db13ae)))) (q (q (q (w 0x72410082570482 0x7f40d5821b03a2 0x6340a681a903fe 0x3d407b8183010a) (w 0x66c03486cf1396 0x113c3b180370da6 0x1a442c985df0baa 0xde182806b0856)) (q (w 0x1aec47487a90011 0x229436184050632 0x4d2042c0031232 0x12f436c86ad1272) (w 0x1b340bd811b11fa 0x213c14384731126 0x286422a87c90da2 0x192422787630c42))) (q (q (w 0x99c16984a9089a 0x66e01b818d8fa2 0x17c41ca80c101d5 0x12e411b82b50982) (w 0x5f40ee86d5097e 0x224c34d812702f6 0x1b440a784630d6a 0x28c00440eb8ade)) (q (w 0x29c4150827f12a2 0x1c2c204831504ca 0x210c0f2873d0162 0x18ac083824101d6) (w 0x19942c985df089e 0xe4406d40eb8856 0x10341a087fd0762 0x18ac07586bb13f6))))))))) (q (q (q (q (q (q (q (q (w 0x36e05882e3089e 0x260c1a981811125 0xa6c1c88371010e 0x259c42f87db02b6) (w 0xc1406d86db13f2 0x12a422787630c56 0xdc0cd86cf05c6 0x1b54046814481b7)) (q (w 0x6ac0e181bd0db2 0x9045268257058a 0x1b643c586d4811b 0xc3c3ae896d04ce) (w 0x1a9415a83410632 0x23435d886913f6 0x10ac332844f0c56 0x217a075c44d0c92))) (q (q (w 0x3ac36d896710c2 0x7f40e381d10402 0x1b440a780db03fe 0x164c2ef844f0c56) (w 0x36e01b819b0d9e 0x20c05a82f10d99 0x8da041c0b1032a 0x19fc0128555086e)) (q (w 0x7742e485f103a2 0x16a4161835110a2 0x57c0ee813d0bf2 0x20c0ff81fb029a) (w 0x744449817d0302 0x36c233884f0d6a 0x1eb42c985df060a 0x1b3c17184a9089a)))) (q (q (q (w 0x275a041c0370336 0x36e36d885f10c2 0x86436c83b9012d 0x7dc3668a7104ae) (w 0x24740b980950356 0x177c2ea86d108c2 0x71c06c40eb8b26 0x1b3452a86d481b3)) (q (w 0x113c3b180850ea6 0x194c21586910cca 0x1932042c4671112 0x43e36d84c1021e) (w 0x27dc22a887b1099 0x8c404286d9021e 0x8a407580d90db6 0x264442486af038e))) (q (q (w 0x1b4c01b88890ca6 0xafc0fc40858106 0x1b4423081730016 0x21240e781c71322) (w 0x56e26082d4829b 0xafc1ca815f895e 0x73c0c186cf0016 0x24641f2815e8303)) (q (w 0x1b6436786cd077a 0x1b643c986ad0132 0xd0415d40998da6 0x1d8c04c875d11f2) (w 0x1b3c4448653089e 0x8a40a6818101b6 0x60c42486af038e 0x18ac18286cf1322))))) (q (q (q (q (w 0x164c2ef85d5089e 0x1b4c03588890ca6 0xde0418037010a 0x46c26b888f0db1) (w 0xa9c0a886cd0e42 0x1cb44b2840502d6 0x115423185150682 0x224c0bd84bf097a)) (q (w 0x1eb4227876303a2 0x1b62041c2d3089a 0x46c1d887a10eee 0x2043668633080a) (w 0x1d8c09f81590e42 0x632042c2d3089e 0x54204cc72701da 0x11408681a900e2))) (q (q (w 0x60c4f181170d76 0x194c2c985b50baa 0x74407686a71112 0x1b5c22b88f081b7) (w 0x17c07c411b8da2 0x1f0409e80890b7e 0x1eb42ef86d91416 0x8c41198177089a)) (q (w 0x164c2da81d113c6 0x43c125405f8db6 0x278c08d805f028e 0x16d40e880db0db6) (w 0x1eb421586650b26 0xf8c4448653089a 0x5ba02fc6d30d4e 0x1c436684e3114a)))) (q (q (q (w 0x118448e8095103a 0x52044c6a70da2 0x563fe80810762 0x2dc1de895d092d) (w 0xd041b386cd03a6 0xffc021895f0b56 0x22400a84050826 0x45c35d80f101de)) (q (w 0x1d9c3a582950306 0x222432985930baa 0x263200ac0ed0132 0x16b40a88633076e) (w 0x6b40d880710d9a 0x1b44230891d012a 0x16d40c187790baa 0x246400c40db8b26))) (q (q (w 0x6622787630ffa 0x99418c89250e41 0xd7436682c7114a 0x10141ff80430802) (w 0x98c25740f18032 0x36c07886d9021e 0x17c00a86db0306 0x1a9c444865301da)) (q (w 0x5601b80990da6 0x12bc02fc2b510c5 0x6209fc1830982 0x1b9c2c686d9080a) (w 0x71c114891b027e 0x175442486af0112 0x4fe44486530b26 0xad4145887b14cd)))))) (q (q (q (q (q (w 0x27dc257800908aa 0x1d4c2bb80fb0daa 0x1a44332801901e2 0xc44486530856) (w 0x119c36d82310306 0x11541c5824a81e3 0x3c436c810f13ee 0x1eac06d81c70d76)) (q (w 0x4fc36d88490d5e 0x26436980151322 0x19942c985b50d4e 0xdc44486530856) (w 0x1aec202894e802b 0x2074352815109ea 0x10ac33287210daa 0x202416a80188133))) (q (q (w 0x19f402584630db2 0x26426b81270ac2 0xac428240f18d9e 0x2ac0548265051e) (w 0x32c35680e901ca 0x53c058869b0402 0x2ae1d886d10552 0x5d41d980b700b1)) (q (w 0x4c36c86cd0696 0xfc05584670032 0xec418c832b0d76 0x1f6c4eb850b0daa) (w 0x3c436d89f91376 0x113c3b1862b03a2 0x1a442c985b50bbe 0x1a9c00a86cf0856)))) (q (q (q (w 0x208201fc4a9006e 0x11b423f84ff00f6 0x26426b812708aa 0x1b440a7844d0c92) (w 0x2834438405985b6 0x192407383c10aa6 0x1d8c3ed89bb089a 0xa3c328407b889e)) (q (w 0x1ec36c80e58a86 0x20418c83b11122 0x1b6c4fc89670fb6 0xb6c368814f00b2) (w 0x113c3b184a9007e 0xdc35380150d9e 0x1661dd86cc807f 0x115c0a781630f91))) (q (q (w 0x113432486d10dae 0x1ee0c188890ca6 0x144c25785210669 0x194c20283e707d2) (w 0x158436c413f9112 0x4fc0a880190e42 0x8a40c1856f00f6 0x164c2da81d113c6)) (q (w 0x1b541c586d8827f 0x27e44dd811b0032 0x26444f1813f0db6 0x113c3b1846503a2) (w 0x11343d685930b6a 0x1a9c36788890ca6 0x1c4452413f8da6 0x1b44082891d0d9a))))) (q (q (q (q (w 0x210c3e241058db2 0x1aec0a282411392 0x64202840d12be 0x158427186d9020a) (w 0x1b3c2c985d50132 0x1c448e41058d4e 0x6409086d880e3 0xec418c80710da2)) (q (w 0x27e43ed89d70102 0x1b4c09f81050db6 0x1d8c36786a7007e 0xdc2c985d5089e) (w 0x148c0734015802a 0x13c422a87c6806f 0x1b442408011072e 0xf0420a86cd0026))) (q (q (w 0x54445280750762 0x1c8436a86db0b32 0x10ac33283050db2 0x1b6a01fc44d0c92) (w 0x1b3c35386d51376 0x1b3418c823881cf 0x180c13782e48243 0x4fe1db83b30642)) (q (w 0x3a41d680170521 0x32c09f86ad0d9a 0x1b44365859f0762 0x2c422787630c26) (w 0x37c35640e98402 0x4a206fc20b0f82 0x80406f86d91276 0x16ac048870081bf)))) (q (q (q (w 0x187423780b708fe 0x49c36d80df0d9a 0xf8c07486d50c5a 0x1b2c03284630952) (w 0x1eb4324844f0ec6 0x7440ff80b1089a 0x164c2ef869b0402 0x302048c6d1029e)) (q (w 0x38c1e683010982 0x1014203822709be 0x180c4b389d70196 0x12a436a88ad0b3e) (w 0x10ac33286130da2 0x113c3b186cf0de2 0x29340a240c18d96 0x1a9c35686df00e6))) (q (q (w 0xec406586d90d76 0x17f401b850b0646 0x13b40c986db12ce 0x80404886cf0182) (w 0x1a440ff869b0162 0x74431585df0b6a 0x53c22785930856 0x5423186cb0da2)) (q (w 0x22b40f640378952 0x2461b182d680e7 0x10041a088e50f9d 0x24400482d907f6) (w 0x27e40d782e68183 0x1b3c37885fb13fa 0x282c36687490182 0x1b64039819900ea))))))) (q (q (q (q (q (q (w 0x177c0e884670952 0xec422687ad0b26 0x180c202859f06ea 0x1b2c22787630daa) (w 0x34c26f81448197 0x17441d440d38e32 0x239423e40df86c6 0xa3443a84530682)) (q (w 0xbfc48080df0012 0x34e22687ad01a6 0x7fc4a481610859 0x184c1dd82270d5a) (w 0x19942c985df089e 0x51206fc3b10856 0x1a9438c86bb12aa 0x1b3406986cf13f2))) (q (q (w 0x1014065892301be 0x22b42cf86030762 0x1d8c0e880370daa 0x32e00a86cb089e) (w 0x115440485410a21 0x1ff2069ca47024e 0x19044bc85fb06e2 0x1ef43e0851108b2)) (q (w 0x11343d686d90c32 0x113c3b186db017a 0xa8c12784da81bf 0x1154288852113aa) (w 0x37c43c848f1102 0x11343d680cb01a6 0xdc23386cb03a2 0x16b201bc0150952)))) (q (q (q (w 0x1e443008525098e 0x52c485851106ea 0x167c301848100ea 0x1b5436c81d10f1e) (w 0x113c3b186cb0da2 0x1eb4324842b0cca 0x32e4448653089a 0x1b341db800d0f6d)) (q (w 0x145429083410e8e 0xec40c2890b0a22 0x7442cf86030f1e 0x1d8c36586d10daa) (w 0x194c22687ad089e 0x1b4c006c0cb1112 0x9e2065c037002a 0x1b3c0ae825f0b9e))) (q (q (w 0xaa069c44f0c26 0x34c0b480091226 0x1d436687490146 0x119436c80730332) (w 0x167c1d888ad08ce 0x1d8c36a8603080a 0x13c2004c6cb089e 0x24cc23f84790ff6)) (q (w 0x43435d81230012 0x3b41d884050452 0x7442cf86030442 0x1b5445681831322) (w 0x1d8c23286d30d96 0x19942c985b5089e 0x32c01b80150856 0x1a6408d807a8013))))) (q (q (q (q (w 0x194c22687ad03a2 0x3bc011402b9112 0x1a644c8822b045e 0xc2c353402383a2) (w 0x1b3c3f880630982 0x194c0768183022e 0x28e34c82291112 0x5dc11885ad019d)) (q (w 0x8c35d80a30db6 0x74434c89911416 0x164c2ef844f0ec6 0x1b7c44040238056) (w 0x1b2c01580230db2 0xdc36984650012 0x4543674009802a 0x22943b1840b0d9a))) (q (q (w 0x1b44227815101c2 0x1b32011c4a9109e 0x88a01bc115027e 0x187405680b700a2) (w 0x53c13788e300ca 0x19242c985df0952 0x2444bb4051889a 0x1b34021816d01a2)) (q (w 0xec40cc87d9080a 0x1b642cf8151114a 0x1d442f5813c8087 0x130c246855312f2) (w 0x18542cf86190c06 0x1b2c36a86d90db6 0x1a44332844f0ec6 0x3540a840a38856)))) (q (q (q (w 0x1b54365859f0046 0x1d8c01b4023915a 0x113c2cf89d70c26 0x22b401186db12ce) (w 0x1b4425486cb0daa 0x9cc2d5402385b6 0x11540ff87c9039e 0x53c0bf80950162)) (q (w 0x19242c985df00ca 0x1aac0524037889a 0x1b6406780370d9a 0xf8c16d86d10d96) (w 0x223201bc44f0ec6 0x20f449d828f0d1a 0x11b4133847f074a 0x2541b084550f92))) (q (q (w 0x192401b80510d9a 0x1b2c08086db089a 0xde16d86d1029e 0x1aec05088550171) (w 0x11b402386cd08fe 0x49c22a87c911c6 0x1b440a786cb09ae 0x113c31586cf05b6)) (q (w 0x17da023c44d0c92 0x11b42bc845d06ee 0x23d4281847f0982 0xa6c19186a70386) (w 0x259c4fc87db0632 0x192437880470db6 0x10ac22687630d22 0x8c01b86cf089e)))))) (q (q (q (q (q (w 0x12a416d86d1029e 0x30c0a840378d96 0x1c8a021c0430b3e 0xa740d981af0ef2) (w 0x1a7c2da841506ea 0x164c2cf815108f2 0x11e36d86d50306 0xae2021c6d50086)) (q (w 0x904367815102b6 0x196410e40a18d96 0x20b405086db13f2 0x1b5445680430d9e) (w 0x10e36981830d96 0xad43f188d10ffd 0x11844fb88410982 0x60c04a836108aa))) (q (q (w 0x992050c8890ca6 0x1e1c47a8145093a 0x1a9c248895f0386 0x246418c8323080a) (w 0x1b6405086cd114a 0x1d8c365856109c6 0x3b453b40a1889e 0xad40b687eb013a)) (q (w 0x25422a84611082 0x16d422787630306 0x277204ec6db0b26 0x25e4183826f0c82) (w 0x22941dc891900a6 0x29622787630c32 0x14c30e80670079 0x1b44355814f00ca)))) (q (q (q (w 0x1d8c05e85930bbe 0x282201ec6cb089e 0x1b6401e838b021e 0x1b6c04e86cd014a) (w 0x60c36583e30142 0x197201ec8890ca6 0x14e120860d051e 0x18c18c892b0d4d)) (q (w 0x1aec02986db13ae 0x57415c88690982 0x113c315803d0d9e 0xdc36981830086) (w 0x2600a80090d96 0x65c07681390105 0x5616980030802 0x162041c0090dba))) (q (q (w 0x1ff423186ad02d6 0x1d8c20288bf015e 0xb4c36a844f002a 0x16600480830db6) (w 0xca401d83471305 0x21a44fd889305c6 0x18ac35d88b10d4a 0x3c4073403b889e)) (q (w 0x113c3b1803b0272 0x1b5425483050012 0x4201dc0590d9e 0x4c368878f0902) (w 0xdd420b83b10d9a 0x1aec43283f103d6 0x4ec09b86a70e42 0x19242278763060a))))) (q (q (q (q (w 0x4636a8075089a 0x166c36681530da1 0x1ab40cc820b0892 0x1b5423286d90022) (w 0x1e3c368401183a2 0x2354290893f0a22 0x10140cb82c7114e 0x4ec09b86a710ca)) (q (w 0x113c3b186d508ca 0x166001844d0f5a 0x1aec022819d03fd 0x164c2ef81d10272) (w 0x4c143879b1322 0x1162b786d300f6 0x1b3447e89b10471 0x74402c86ad008a))) (q (q (w 0x4422787630c42 0x21a2022c0090076 0x4e435d86a510c2 0x166367844f0c56) (w 0x1b44290878f0a21 0x1eb433780131052 0x1aec09b80b3089a 0x1c841f886a50762)) (q (w 0x11436780590d4e 0x113c3b181d10daa 0x46004803b0022 0x92a009c4191219) (w 0x193400986bb0272 0x199434880110db6 0x4601d80090856 0x30201dc4c30025)))) (q (q (q (w 0x38436686d10e92 0x167c1d886d900e6 0x11343d686cb0daa 0x12a44568151080a) (w 0x59c44140458ade 0x145202cc0910ee6 0x183c320838f08b2 0x1b3409f83b70bf6)) (q (w 0x1b3c022821900b2 0x4dc35d86a5082e 0x113c3b186130762 0xdd4202844d0f5a) (w 0x1b542cf88ad02a2 0xbb2022c4a90d96 0x41c09c841b103a 0x77c29840598daa))) (q (q (w 0xd04058851303f6 0x19ec13383a5075a 0x1aec20b825d0c1e 0xec421581d100b2) (w 0x164c2ef844f0c26 0x1b542cf815106ea 0x1a943c6809880b3 0xf241e586cd00b2)) (q (w 0x15bc02286ad0776 0x1b542cf81d1115a 0x128a022c4a90d96 0x2402282ff0272) (w 0x11600886cb115a 0x44004813b0f4d 0x20640c180dc80b3 0xb8449180d3028a)))))))) (q (q (q (w 0x1ab40cc83bb0792 0xec4006846700b2 0x101436586d50b3e 0x1b4c00888ad02a2) (w 0x1143698047008a 0x3600886cb115a 0x60c34c87df0099 0x1a94367401183a2)) (q (w 0x4dc39080850d76 0x82c04b40458276 0x1ab43688635008f 0x13616d86d90332) (w 0x1160068009008a 0x1b5436884a71331 0x113422a82510c92 0x11408185970a66))) (q (q (w 0x3401b800d0012 0x6644568598808b 0x22643b180af009a 0x3400486d50db6) (w 0x24bc2be404d808a 0x1a4420c82330d8e 0x5b436640598856 0x39c11c840505a6)) (q (w 0x1aec09c87210102 0x2bc356825100b2 0x2436a86db0046 0x113c3b1800d008a) (w 0x23809a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(1,14698537099),(2,139104395960353),(3,1761313),(4,1310752),(5,351293416526708746),(6,16107069472),(7,58830448975883),(8,1139531666701574251),(9,208915598770205),(10,71032509456154024869781536),(12,1040445321496985632),(13,596752388493792801547799994482),(14,15703965722),(15,53198639728297634660753543),(16,119857237352508),(17,16108052512),(18,61483082651646043738691925549800374316),(19,56830785114568799959774993355654701083),(20,1139532216457388065),(21,128658296430699),(22,563016481458937889),(23,7707625170668625273859073011679256),(27,129206441623584),(28,9335174024612539990130),(29,1711436585461702685),(30,72846414694409479589290016),(31,76171477301766518928965664),(32,8892123343588780408857),(33,1080992567254728736),(35,7637605134989089505305),(36,1396182411851259929),(37,9335137998011389780083),(39,6644457523),(40,1058408591507775567),(41,1139543212714860658),(42,138544572727328),(43,1139547610694393970),(45,139103053258785),(46,544997684231725112),(47,130306356666443),(48,1121499672650973329),(52,8634116678420408705051),(56,1360145918250852369),(59,139104060399773),(60,37481165033591828967514144),(61,1053968764964331627),(62,7464236253308889878526526742724648),(68,6125914168693329806548372841914400),(69,913636323205020597602648514639),(70,111230510285797484009758834),(73,9298244509318174548049),(74,124259512541298),(79,14161445043),(81,76171477301774765198762016),(83,14362542201),(85,6288143733751862776914285446455385),(87,1585355589789130865),(93,127007485534297),(95,1040445326933696657),(99,1396179108953858073),(100,37783396492998536334073933),(102,42041866001037499714235459890570707059),(105,38884340706952384793555594247529947208),(107,114861309107808598112428077),(108,76473081472789476692344883),(109,579425459700422726747884355601),(114,9187564045424666476748),(115,12987642866953647947808),(117,38884584373197935221491909224018305075),(121,563016481593032729),(126,7708187196958503680857185354154016),(130,626468390082562615338395852832),(135,1135044011000389741),(137,136903627808882),(139,109417121713999877736587306),(140,1121523315238363340),(142,1121528813870309583),(143,76473450479735143601938546),(144,1585384730604601369),(146,1139547611365736648),(147,139104396075234),(148,616566985831226327944771764408),(150,1121513417552896114),(152,48383813427217),(154,136904768585881),(160,9298280541963685781619),(163,1121528814071767155),(170,616566986015765828475464917107),(171,72846451637444376446754930),(176,720603431458627606),(178,1612345298024603689),(183,139104395559032),(184,7504776311600451459777816042815498),(185,93702893700318979666272278),(186,75259875432023019672190998),(187,68727195131957),(188,1085497266796888209),(192,60154585062788987316766183237930377232),(195,55497419014481076793937379497408020486),(197,37481165011069980727779372),(200,269898132273184108093777444874),(203,990912328102019210),(204,16644243545),(224,1121528812259319953),(230,68727597850653),(240,12684951709),(246,136345280970784),(284,1585314902959194137),(293,202326246817900),(312,1540279456911450119),(327,16174710961),(329,1049465171377447046),(331,1666456670857748530),(335,9187564043225575850098),(339,1058466323519627468),(345,12618608887587232473170),(347,563013181447528474),(348,486447589735653418),(352,1139547608681250930),(356,1139539912234213546),(365,15772475506),(377,1139514070019285024),(378,1657461018422198416),(380,1657463217445486736),(383,138548934737952),(384,129758144512172),(390,1135039612953682121),(398,13245271208861257801798),(402,1585329197416120397),(422,6936809416135599331503817682403334),(430,120410819158130),(437,9335110967620351402099),(444,37481165033591828967522336),(452,12013363260),(453,9298280541963685781730),(459,1135039063197352040),(460,1540279456911376406),(461,1585317102519705677),(474,9334899240155291967536),(478,136353803812886),(492,75263491412736369298186390),(494,136354006221005),(495,76473745564587181741637746),(501,193520221159456),(502,193520221225040),(508,626472622171535567917967384691),(513,75264524660120517112094834),(519,68727127891997),(533,413),(535,563016481593032760),(538,188022327492633),(541,12765628834750780792858),(548,66526292361241),(549,66528238829624),(550,420),(551,428),(561,15436898419),(567,1612345848116207695),(572,1135039054674198608),(588,9187564032779678744752),(595,1098979471732318311),(603,1135043460170186784),(614,37783101318056363772248104),(616,33853944816845430664527916),(622,586854309268201882395770216648),(625,16980517037),(627,1139542662825025650),(633,1657386792527921200),(635,1657386792259289136),(649,63779392602162),(652,134155586912370),(655,124258908258418),(662,36272091640008665385730100),(665,139104933027954),(666,136905641074802),(668,139104664330354),(669,126039851265291479042154522),(670,1121528814138679501),(676,1139547060938580083),(686,1693419987324829752),(687,14020088508102268911676),(688,16980582641),(700,1711436585663037532),(702,1711436585662906428),(703,1711436585126035516),(708,544755279439118145865691332752),(713,432),(715,1139547610694828146),(716,136345348079648),(720,213856219643910),(721,1035945575932575878),(723,213308745809960),(725,224851335921670),(726,224853617901608),(730,3547451),(731,124258907996274),(739,3318049),(740,218256548134952),(742,3187043),(745,3948067152569081397327),(746,3547439),(750,1585335794150318160),(751,3547447),(755,12766200861180407545948),(757,1711436585663029293),(759,76473450484238745779642482),(766,68725584363552),(777,3514703),(778,13577938677313427849320),(780,1585333594590093344),(782,170430141087763),(783,3449175),(785,544999334170386520),(786,132505379938449),(788,3416411),(789,3514715),(790,1085496717980950733),(791,623996742093032377856596476104),(795,1121528813870227632),(799,62128581705807),(803,129207784521866),(804,3449191),(808,9187564045424129376432),(809,3416427),(810,120410416431258),(821,101162116915287),(828,10470162465),(835,13872496542763753201752),(837,1666395641519759447),(842,94902890647218711393550342),(844,7181140018),(845,170432020283430),(850,50033148035101),(853,126457662332999),(855,7181139994),(856,9298276030114096889970),(866,66527433523256),(867,68725382578205),(883,1139547610761625714),(893,66526628208720),(900,3383655),(906,517964540790104090),(907,544992735355256857),(910,36573843430029008950460454),(912,16107307089),(914,57181517660198),(915,129207314800794),(916,1058466322848080019),(918,1058466873409683663),(924,13893214406),(926,116562259992721),(929,166033168400426),(934,1058472370632253579),(937,63145794622824019616750662465285308460),(944,12684861564),(945,3514721),(948,1139543212648005808),(950,139103053766856),(954,1085470876638576673),(956,172631714603050),(957,1139547610090455154),(958,1135039612953878697),(965,13208413754460270542886),(966,10805714972),(968,1657386792527921231),(969,1139514067938181145),(974,1085497266461343889),(975,120410483581133),(982,3449203),(988,1918659564040838266886),(989,62129386946608),(990,138555109056627),(992,13651153631026661179442),(993,66528238829593),(994,132505379938511),(996,196819494387782),(1006,213862662881379),(1011,828759099735015581),(1014,139104060407989),(1022,6174736416),(1025,10201260055),(1030,127007553347785),(1038,16107307057),(1043,136903694680169),(1046,8855491117553982603296),(1049,1139547610761887858),(1054,136904768397426),(1055,16711622828),(1056,58830449360938),(1057,1139527816330846322),(1060,7181058074),(1067,9298280537012527595635),(1069,1121528813870252208),(1076,190221619118109),(1079,463919145969901590),(1080,213310893596689),(1083,113813010128967),(1084,1135044010798555251),(1092,416),(1093,129206576603341),(1096,132506923425997),(1099,1139547611365474472),(1103,12322934004626561294410),(1107,9335151511563212128460),(1110,16107814993),(1120,13577938677313427013680),(1121,623994324019996184869802205299),(1124,132506722099345),(1127,129207314800711),(1141,9335174027361318928498),(1146,132506722107537),(1147,4026941466),(1148,1139547609687883890),(1150,188022327394329),(1151,12618117938602933084182),(1154,13872496542763753201751),(1158,1711436585126035485),(1166,166033437286448),(1171,121510733349021),(1174,127558852821160),(1179,1121528814004502732),(1184,1630371792169033826),(1185,136903761952921),(1186,1139547610090717298),(1192,7969898747490334834833),(1194,1139539913106366621),(1197,132502963200081),(1199,139102986346610),(1203,138553095487520),(1204,85768014364714),(1208,129207314809039),(1216,108208011521560239842902054),(1218,139104597401773),(1222,224308761436232),(1223,7717978134),(1224,7718395930),(1225,7748434218219788238904),(1233,886399526425364955981353730054),(1238,132505044304017),(1239,8670960626972396986483),(1248,1396163716999069721),(1249,136904768684193),(1252,132506654998697),(1253,14631010331),(1254,563016479982411856),(1261,544986138285826065),(1275,199018853261410),(1276,16913219677),(1278,8195009592078595304595239553302568),(1285,170432422887465),(1292,129207784661199),(1303,9298244509318241558704),(1304,222657211752454),(1306,1121528813870252141),(1308,1612351895698735207),(1312,131953543487632),(1314,10470228001),(1317,10201727009),(1318,101166680875153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2249531 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4ec09b81051059 0xde43668199012a 0x34004856f00f2 0x8c36a84610da6) (w 0x1e32022c6d10db2 0x11436d83970076 0x1b4421584810d22 0x1b4c00486d50db2)) (q (w 0x4ec12540458046 0x16343c984c10d5a 0x643328405049a 0x2436c80430856) (w 0x13600680450046 0x27e435d8139007d 0x1b6c05180190076 0x1a4436986d50db2))) (q (q (w 0x8c004804d0856 0x27c4a2403f808a 0x4641ef40458ef6 0x93412888f90582) (w 0x139c02284610086 0x3401f80230012 0x10e04a86cc807f 0x1c84073804d8472)) (q (w 0x2bc35d86ad0272 0xee36a86db0076 0x194c01d84551281 0x10ac44487630d22) (w 0x2436d86d5089e 0x3401186d3007e 0x8e2318126801b 0x24129824d0ed1)))) (q (q (q (w 0x256c009403b801a 0x70c09c86bb05fe 0xfe21586910db6 0x1ab436c819901e5) (w 0x2864128812880b3 0x84432840738c5a 0xc64290856904aa 0x1cc4fc896701fa)) (q (w 0x12a427683b10786 0x1a4422787630db6 0x5436540738856 0x1ff409886cf080a) (w 0x1cc36640158bfa 0x1ab402c80150776 0xec01f86a70db6 0x1ce2318009001a))) (q (q (w 0x8403ac9710d95 0xbfc11983190646 0x1b6c03981370d76 0x3401d803f0d4e) (w 0xc6403a40738012 0x66425b85990262 0xa9c36740758d5a 0x1b342b483bb00aa)) (q (w 0x224424c81130a6a 0x1d41298251006e 0xec01f86a70d5a 0xde0398009001a) (w 0x6ac268817d0e85 0x13042be850306ee 0x1b1c18c829b064e 0xbfc00984190466))))) (q (q (q (q (w 0x1b4401b81370d76 0x175436d84a909da 0x1a9c21586910b26 0x24006803b007e) (w 0x123c1d889c2806f 0x1b6c3568059002a 0x3401d803f0d4e 0x5601b82db0012)) (q (w 0x4c18c8a350db1 0x4dc35d82ff039a 0x1a4401b82db002a 0x2401d86db0856) (w 0x15bc03d4015801a 0x4dc12082f2806f 0x175404481048077 0x5436980370b26))) (q (q (w 0x1ab40cc8046807f 0x15840b7803f0276 0x1b44006800909c6 0x1a9c06d86da807f) (w 0x11c0388966808f 0xac2c985d50d4e 0x54368803f0da6 0x1aec2608012808f)) (q (w 0x11c0e181390f3a 0x10ac348803f0db6 0x25201fc00d0012 0x1a9436686cf006e) (w 0x1a9c35d832303da 0x1b4c004813b026e 0xfc365801508c2 0x23d201bc00d0ac2)))) (q (q (q (w 0x1b1418c86a708fe 0x66410585990262 0x15840b780370d5a 0xfc365800d09c6) (w 0x1a9c19182fe806f 0x259a023c13b026e 0x10c2f3404d809a 0x1aec36384190776)) (q (w 0x13419186a70272 0x1b6c02386ad0056 0x113c3158763006e 0x118436980090d96) (w 0x5ba01bc015007e 0x3400484e30076 0x257c40683f88077 0xc644e481450476))) (q (q (w 0x103436780bb0b32 0x5bc2b08019080a 0x1b3420280cc807f 0x16640f683eb01a6) (w 0x1d8c23386a70646 0x102021c6cb089e 0x70c09d86ad0332 0xfac01e80d28083)) (q (w 0x10c191859903da 0x1b2c30c80410d4e 0x242278763007e 0xdc23380150da6) (w 0x34271816f0ac2 0x27da01dc03b0d76 0x16422d87c30ae2 0x21c409b85cd0d5a)))))) (q (q (q (q (q (w 0x106420885990d76 0x10400c80bb0d4e 0x119c36980090db2 0x2224329803b0db6) (w 0x660068015006e 0xc6409a82390d59 0x1b34147885b0c6e 0x51c247811d107a)) (q (w 0xdc22787630032 0x1a9a00cc00d002a 0x1b6402081990262 0xa7c090403d8d5a) (w 0x50441e828f10b6 0x1d8c356803d091e 0x64365844f008e 0x5401b803b0012))) (q (q (w 0xc0cb4009801a 0x14ec38a400d85a6 0x1b3c010840e802b 0x1b4a00cc6bb0466) (w 0x1c36640218056 0x53c50c8980806f 0x1c231844d0c92 0xa9c4a8403b8da2)) (q (w 0xb243b68729011e 0x2340c4800d01fe 0x1c9c2908201130a 0x1a0c17a86870aba) (w 0x1ab423687090cca 0x53c50c871708aa 0xdc1dc812b0006 0x1b4436c86d50902)))) (q (q (q (w 0x62a006c0090076 0x53c237871d063a 0x22c3c884f7031e 0x3436586ab115a) (w 0xdc1dc84a90ade 0x1b4436c86d50902 0x36004803b07c6 0x95a016c02d0db5)) (q (w 0x21a40d586bb0ec2 0x191c26082b509e6 0x1d3422a81890972 0x26140a789810e4a) (w 0x192431482010a42 0x222402e86230cca 0x34367842b089a 0x1b54240802d0ade))) (q (q (w 0xee436880070256 0x3600480370db2 0x19e40a2804b023d 0x135c00280770fda) (w 0x61a01dc00909c6 0x184c0438345016e 0x324289886f00ca 0x1ef450c86cb089e)) (q (w 0x12a4368846303a2 0xf8c27686d90772 0xec0ab803d8db6 0x240038037001a) (w 0x21c05b89a2807f 0xfc36582b310de 0x1b44226861f0c92 0xf436c83b90952))))) (q (q (q (q (w 0x2401b800d0076 0xa3c0bc86788077 0x161c3f680530a72 0x3426b80050046) (w 0x1ef434540238012 0x170c3ee8724807b 0x1ac464813308fe 0x11fc23786ca807f)) (q (w 0x1bc35388f5007e 0xc6401e840f029e 0x1eb401186db139a 0x29c22680c50c92) (w 0x1b64006803b0d9e 0x1b440048037000e 0x250c413400d8952 0x1b2c10086ad08de))) (q (q (w 0x286434d80c70047 0xdc003846306d6 0x1c9201dc6d1029e 0x15c22a883f094e) (w 0xec01fc5330b2e 0x164c2ef86d1029e 0x34004844d0c92 0x2634017403b8daa)) (q (w 0x187424284830b56 0x53c23780670d36 0x227c47e85dd006a 0x230c36586ab115a) (w 0x1544368800708c6 0x177c21586910c62 0x1134324861f0b26 0x1b5401b844f0c26)))) (q (q (q (w 0x233c3e4402f8db6 0x1443658a1908aa 0x1924368803b005e 0x340048037089a) (w 0x1d8402d858a805f 0x1a2c00a85211396 0x562b786cf006e 0x1eb4444814f007e)) (q (w 0xcb427b403b889a 0x8340998485036e 0x28c400085e50b8a 0x53c34d81ff016e) (w 0x10d407b80f50a4e 0x7441a582b70d16 0x1c92000c107006e 0x4d4180847f08aa))) (q (q (w 0x1cf4526888b09d6 0x19ac27b403f8432 0xfc390881d07da 0x1b4401b8219025a) (w 0x13342bc403f8daa 0x13c0e481650a5a 0x7f4192826d0686 0xeec47e843503fe)) (q (w 0x1b2c01f86ad1006 0x64000814f00a2 0x1b3c01d86db13f2 0x154436886d5005e) (w 0x10ac34886650c62 0x192430f85930bbe 0x2401b844d0f5a 0x28640114001801a))))))) (q (q (q (q (q (q (w 0x118c34d80c70c5a 0x113432485930bbe 0x34000814f006e 0x392011c6d10012) (w 0x1b2c44882a70806 0x1b4401b802300a2 0x8e004800d0002 0xfb429e87c50155)) (q (w 0x4cc031806f0d96 0x2dc2d083d90b86 0x3dc10086ad0162 0xadc34d80c703fe) (w 0x1874215863103a2 0x177c368812b029e 0x41c4fc86cf0b26 0x158436d80230032))) (q (q (w 0x2401b800d0002 0x4b449b8134805f 0x8043f3403b8432 0x292c0fe81c30382) (w 0x1b2c448803b1006 0x8c00c802f00a2 0x42b086db029e 0x4ac00685930bbe)) (q (w 0x63688009006e 0xc445383f305bd 0x1ee439c83170a32 0x18740d7826704ea) (w 0x28e448e89810f16 0x8241028521029e 0x1204016805d120a 0x1b4c36880070daa)))) (q (q (q (w 0x1754215868308c2 0x113432485930bbe 0x1b640008009006e 0x65c00f85a2801b) (w 0x1b415a86550d4e 0x247402484af0d5a 0xc2f784c10306 0x1b4c36880070256)) (q (w 0x194c2c985df0baa 0x51414780371112 0x147a001c4e312be 0xd042db83ff0136) (w 0x118400280030566 0x1b641dc844d0c3e 0xdc000800d0042 0x1e7c31740038012))) (q (q (w 0x1b418686a7066e 0x175436986d1123a 0x3400480010b26 0x26342bf40198006) (w 0x1ee42d5818f0462 0x1943bc84870912 0x2dc0c1891d08de 0x1b2c15988ff010e)) (q (w 0x1b4400186db0032 0x175421586910da6 0x192430f85930b6a 0x1b641dc8001089a) (w 0xa4a001c009006e 0x26b4464807f002e 0x6ac03686a7066e 0x1b44003812b123a))))) (q (q (q (q (w 0x42c985d50da6 0xd32006c00d0012 0x174c138831f00ca 0x3436586ab0736) (w 0x1b641dc80030d9e 0x10ac31886d30da2 0x2401b844d0c3e 0x8a407540038002)) (q (w 0x17540138849044a 0x187c2c985b50bbe 0x1b4c0158183089a 0x5e2738044801b) (w 0x8a401a800b02e5 0x27e4261855f095e 0x6d400680170db6 0x2474015861d103a))) (q (q (w 0x4ac182814f0306 0x1a4423086d30da2 0x164c2ef85d50856 0xdc00088890ca6) (w 0x2e36a80030012 0x6cc12b82290d29 0x247403381ab035e 0xd435682190306)) (q (w 0x1b2c355889f11fa 0x1b4409586d50016 0x164c2da85d50da6 0x113c309844d0c3e) (w 0xc0008009006e 0x1e7400684dc8017 0x1b4353830d066e 0x1c095891d0356)))) (q (q (q (w 0x164c2ea86d30da2 0x2c2b080090002 0x28bc12b400d8006 0x247423781ab08fe) (w 0x1aac47e86ad0432 0x2c2b0800d0d96 0x175430f86490006 0x43698593089a)) (q (w 0x2401b812b0da2 0xe1a581748003 0x2e50c82970e59 0xed42e381af13f9) (w 0xee408387610266 0x11343d6856f006e 0x44408588f6801b 0x340da83b48033))) (q (q (w 0x18fc00c86bb0ec2 0x54014800b0d96 0x11242ef87ad1416 0x119c2c9844d1112) (w 0x416d81d10952 0x15bc00480370772 0x143f68144801b 0x3436a84d70096)) (q (w 0x416d80090a92 0x8c4110400d8db2 0x1eb4102802502fa 0x113421785df0b6a) (w 0x1b6c3de81d10b26 0xdc36c83b9001a 0xb6c25484670012 0x225c2c5400d8002)))))) (q (q (q (q (q (w 0x15bc3b0895500c2 0x125409285688033 0x7e10c81351286 0x7c52580191489) (w 0x1eb400a836b0052 0x1c095844d1112 0x2fc493401985b6 0x1eea005c00b05a6)) (q (w 0x4d412b847f0356 0x80c03e401f8432 0x263c134814902c2 0x1ab440188fd018e) (w 0x177c33281d10256 0x1774226861f0b26 0x8601b842b0c62 0x8400f8423135d))) (q (q (w 0x78400586cb115a 0x1eb40e880070256 0x2e36a82db089a 0x12f42b482cd1285) (w 0x8842be817b0a42 0x243411982190982 0x7e35d8a450832 0x95c23f8a4110ad)) (q (w 0x1c8440e821909ee 0x4ac36a800b1496 0x16d400f81e10cca 0x1b6c21586910b26) (w 0x2400c887903a2 0x2e000800d05b6 0x200c3ba8201131d 0x784005848f02aa)))) (q (q (q (w 0x1b6c0e88007003e 0x1a44006801910f2 0xb6c2c985b50856 0x2e00480370002) (w 0xadc05a80f702e1 0x1eb400586cf0006 0x12a42338037089a 0x3400c86db03a2)) (q (w 0xe004800105b6 0xd3c2de803301f1 0x5dc2f587c10b92 0xf8c08b86db0f7a) (w 0x1eb421586910306 0x1b644448653089a 0xf2005c6bb01da 0x42400586cf002a))) (q (q (w 0x7444c886991416 0x164c2ef88890da6 0xdc36c844d0f5a 0x16dc1a083bc8017) (w 0x27dc225845503ee 0x162c26088490a42 0x16c03b80ed01f6 0x60c0038761022e)) (q (w 0xee444486530da6 0xc00580370db2 0x1a62006c56f0012 0x7200cc8490212) (w 0x51200ec1110216 0x2724271800512be 0x7437d8319115a 0x1aec33c801901b2))))) (q (q (q (q (w 0x1b4c0008037001a 0x24001800b0db2 0x8c41c480d6800b 0x15dc4ed8190801b) (w 0x116c4fb84b1001e 0x169c2e285cd0266 0x1a642248a0b0b92 0x222432985df1092)) (q (w 0xdc2c985b50ef2 0x189447a400f8306 0x1b144c9847f06ba 0x760e182570402) (w 0x2a442084550d61 0x7e2008123056a 0x8044fb85730895 0xa3c358825708aa))) (q (q (w 0x1b6c36c88890ca6 0x16241ee801a8043 0x50c10780a904ae 0x7c07686af0042) (w 0x24c37d401b8306 0x292c00d8405124e 0x78400781c7003a 0xee4003812b020e)) (q (w 0x1d4c36a877d07c6 0x2c34886db001a 0x199436986d908ce 0xdc44486530856) (w 0x70c4ad86fa800f 0x1aec33c8419121a 0x343a986d5000e 0x1b4c23380050db6)))) (q (q (q (w 0x194c21586910cca 0x2c36c80371112 0x1600080090006 0xae4257805f0d95) (w 0x16c421858d0982 0x222432981830ec2 0x21dc1cc40078ade 0x60415a86fb0bce)) (q (w 0x103400c843b0452 0x272c4b4812f10d2 0x187c36981830d76 0x22243298629089a) (w 0x3e36780370772 0x663a982310abd 0x95c23f82010d89 0x1a9a00dc1c311ea))) (q (q (w 0x1df40f0801b00de 0x273418c80190daa 0x3c00386db13f2 0xee400580050d9e) (w 0x4233812b0db2 0x10ac34886650da6 0xdc00188890ca6 0xa400840058012)) (q (w 0x1dc1ed8a44800f 0x11544fb84c111d6 0x158400380170072 0x222432986d30002) (w 0x11fc30a40078012 0x264443c8069125a 0x27dc22a838b0cca 0x10ac08788890ca6)))))))) (q (q (q (w 0x52410389c08017 0x190c2e385ad0266 0x2c22d800d0c82 0x11541c582f900d6) (w 0x43c3bc89f70026 0x60c23380070db6 0x10ac34886650da6 0x194c2c985b50bbe)) (q (w 0x2401b80031112 0x2222003c001000a 0x2e22687ad002a 0x1b9c02d822912d1) (w 0x11544fb84c11066 0x60c2b0800b002e 0xc44486530da6 0x1c36780050012))) (q (q (w 0x86447e86ac8017 0x6ac187825704ce 0x11fc23c88c10632 0xe2c17c8061125a) (w 0x8a422a86cb056a 0x15fc4fb82b9095e 0x2c36d89f9021e 0x194c00280070d9e)) (q (w 0x222433286910c3e 0x1b4c0c1842b089a 0x2401b812b0006 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h15 h23 h48 h55 h59 h61 h95 h96 h97 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2249531 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1394,(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z405,Z1780,Z2652,Z3854⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128),(R (R Z667 u79 79) u93 93)⟩,⟨(R u29 (R u23 Z1037 23) 29),(R u98 Z2152 98),Z3220,(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨Z175,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2363,Z3722⟩,⟨Z471,(R u98 Z1827 98),(R Z2694 u114 114),Z3884⟩,⟨Z719,(R u48 Z2019 48),Z2965,Z719⟩,⟨(R u82 Z1120 82),Z2205,Z3317,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1542 96),(R u48 Z2446 48),Z3773⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1874 u33 33),Z2753,Z3955⟩,⟨(R u82 Z907 82),Z2064,Z3004,(R u82 Z907 82)⟩,⟨Z1227,(R u48 Z2235 48),Z3458,Z1227⟩⟩,⟨⟨(R u23 (R u7 Z306 7) 23),(R u98 Z1736 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3817⟩,⟨Z612,Z1905,Z2793,Z4110⟩,⟨(R u18 Z981 18),Z2102,Z3112,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),(R Z2275 u112 112),Z3582,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u27 Z1403 27),(R u48 Z2331 48),Z3665⟩,⟨(R u1 Z424 1),Z1790,Z2656,Z3861⟩,⟨Z674,(R u7 Z1962 7),Z2912,Z674⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128),(R (R (R Z1070 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z186,Z1500,Z2375,Z3735⟩,⟨Z497,(R u98 Z1837 98),Z2700,Z3906⟩,⟨Z723,(R u48 Z2028 48),Z2977,Z723⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3325,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z244 u71 71),(R u96 (R u95 Z1633 95) 96),(R u48 Z2456 48),Z3787⟩,⟨Z572,Z1881,Z2762,Z3960⟩,⟨(R u27 (R u23 Z922 23) 27),Z2074,(R Z3013 u114 114),(R u27 (R u23 Z922 23) 27)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R u48 Z2241 48),Z3488,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1751,Z2604,Z3828⟩,⟨Z616,(R u34 Z1916 34),(R Z2804 u114 114),Z4114⟩,⟨(R u82 Z998 82),(R Z2112 u97 97),(R (R Z3120 u123 123) u128 128),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z2285,Z3591,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1433 96),(R u48 Z2341 48),Z3684⟩,⟨(R u65 Z440 65),(R Z1795 u97 97),Z2679,Z3873⟩,⟨Z687,(R (R Z2006 u71 71) u111 111),(R (R Z2934 u59 59) u61 61),Z687⟩,⟨(R u18 Z1094 18),Z2174,(R u63 Z3235 63),(R u18 Z1094 18)⟩⟩,⟨⟨Z194,(R u29 Z1509 29),(R Z2379 u112 112),Z3758⟩,⟨Z512,(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨(R u48 Z795 48),Z2041,(R Z2991 u50 50),(R u48 Z795 48)⟩,⟨(R u23 Z1188 23),Z2223,Z3335,(R u23 Z1188 23)⟩⟩,⟨⟨Z282,(R u96 (R u95 Z1638 95) 96),(R u48 Z2460 48),Z3801⟩,⟨Z595,Z1888,(R Z2776 u50 50),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u27 Z937 27),Z2083,Z3071,(R u27 Z937 27)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2253,Z3496,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u7 Z363 7),Z1764,(R (R Z2620 u55 55) u59 59),Z3832⟩,⟨(R u29 Z626 29),(R u98 Z1936 98),(R Z2880 u55 55),Z4129⟩,⟨(R u82 Z1008 82),(R u34 Z2119 34),Z3194,(R u82 Z1008 82)⟩,⟨(R u82 Z1332 82),(R Z2302 u61 61),Z3601,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1439 96),(R u48 Z2345 48),Z3706⟩,⟨(R u65 Z447 65),(R u34 Z1802 34),Z2690,Z3880⟩,⟨Z714,Z2011,(R (R Z2959 u123 123) u125 125),Z714⟩,⟨(R u82 Z1109 82),(R Z2195 u59 59),(R u63 (R u48 Z3267 48) 63),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1538 96),(R u63 Z2394 63),Z3762⟩,⟨Z542,Z1866,(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨(R u96 Z817 96),Z2053,Z2997,(R u96 Z817 96)⟩,⟨(R u96 Z1222 96),(R u48 Z2229 48),Z3384,(R u96 Z1222 96)⟩⟩,⟨⟨Z293,(R u34 Z1719 34),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3808⟩,⟨Z605,Z1898,Z2782,(R (R Z3979 u15 15) u79 79)⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),Z2093,(R Z3093 u59 59),(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R u18 Z1290 18),Z2265,Z3574,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z401 u71 71),(R Z1770 u33 33),(R (R Z2642 u119 119) u123 123),Z3841⟩,⟨(R Z640 u15 15),(R u98 Z1943 98),Z2897,Z4162⟩,⟨Z1021,(R u34 Z2134 34),(R Z3198 u61 61),Z1021⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2320,Z3633,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1397 27),(R (R Z2328 u111 111) u125 125),Z3642⟩,⟨Z406,Z1781,Z2653,Z3858⟩,⟨(R (R Z668 u79 79) u93 93),Z1955,(R (R Z2909 u119 119) u128 128),(R (R Z668 u79 79) u93 93)⟩,⟨(R u29 (R u23 Z1038 23) 29),(R u98 Z2154 98),Z3221,(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨Z176,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2364,Z3724⟩,⟨Z486,(R u98 Z1828 98),(R Z2696 u114 114),Z3885⟩,⟨Z720,(R u48 Z2020 48),Z2966,Z720⟩,⟨(R u82 Z1121 82),Z2211,Z3318,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1545,(R u48 Z2448 48),Z3774⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1875 u33 33),Z2755,Z3956⟩,⟨(R u82 Z910 82),Z2065,Z3007,(R u82 Z910 82)⟩,⟨(R u96 Z1228 96),(R u48 Z2236 48),Z3469,(R u96 Z1228 96)⟩⟩,⟨⟨(R u23 (R u7 Z310 7) 23),(R u98 Z1739 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3823⟩,⟨Z613,(R u34 Z1906 34),Z2794,Z4111⟩,⟨(R u18 Z983 18),Z2103,Z3117,(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),Z2276,Z3585,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u27 Z1404 27),(R u48 Z2332 48),Z3668⟩,⟨Z429,Z1791,Z2664,Z3864⟩,⟨Z675,(R Z1979 u55 55),Z2922,Z675⟩,⟨(R (R (R Z1075 u81 81) u87 87) u93 93),(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128),(R (R (R Z1075 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z187,(R u29 Z1506 29),(R Z2376 u112 112),Z3739⟩,⟨Z498,(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨Z777,(R u48 Z2029 48),Z2978,Z777⟩,⟨Z1182,(R Z2220 u123 123),Z3327,Z1182⟩⟩,⟨⟨Z275,(R u96 (R u95 Z1634 95) 96),(R u48 Z2457 48),Z3789⟩,⟨Z575,Z1882,Z2767,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u27 Z926 27),Z2076,(R Z3015 u114 114),(R u27 Z926 27)⟩,⟨(R u29 Z1242 29),(R u48 Z2242 48),Z3489,(R u29 Z1242 29)⟩⟩,⟨⟨Z353,Z1752,(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨Z617,(R u34 Z1917 34),(R Z2805 u114 114),Z4122⟩,⟨(R u82 Z999 82),(R Z2114 u97 97),(R Z3121 u123 123),(R u82 Z999 82)⟩,⟨(R u82 Z1328 82),(R Z2297 u61 61),Z3594,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1436,(R u48 Z2342 48),Z3686⟩,⟨(R u65 Z441 65),(R Z1796 u97 97),Z2680,Z3874⟩,⟨Z694,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z694⟩,⟨(R u82 Z1103 82),Z2179,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u29 Z1510 29),(R u63 (R u48 Z2385 48) 63),Z3759⟩,⟨(R u27 Z522 27),Z1850,Z2732,Z3930⟩,⟨(R (R Z798 u15 15) u32 32),Z2043,Z2992,(R (R Z798 u15 15) u32 32)⟩,⟨(R u23 Z1189 23),(R u48 Z2224 48),Z3337,(R u23 Z1189 23)⟩⟩,⟨⟨Z287,(R u96 (R u95 Z1640 95) 96),(R u48 Z2461 48),Z3803⟩,⟨Z599,Z1892,(R Z2778 u50 50),(R (R Z3976 u15 15) u79 79)⟩,⟨Z953,(R Z2088 u33 33),Z3085,Z953⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2257,Z3536,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z391,Z1765,Z2623,Z3833⟩,⟨(R u29 Z628 29),(R u98 Z1937 98),(R Z2881 u55 55),Z4131⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3195,(R u82 Z1009 82)⟩,⟨(R u82 Z1334 82),Z2307,Z3613,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u29 Z1453 29),Z2354,Z3716⟩,⟨(R u65 Z449 65),(R u34 Z1810 34),Z2691,Z3881⟩,⟨Z715,(R u48 Z2013 48),(R (R Z2960 u123 123) u125 125),Z715⟩,⟨(R u82 Z1113 82),(R Z2196 u59 59),(R u63 Z3269 63),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1539 96),(R u63 Z2396 63),Z3763⟩,⟨Z547,Z1867,(R Z2749 u119 119),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u96 Z820 96),Z2056,Z2998,(R u96 Z820 96)⟩,⟨(R u96 Z1223 96),(R u48 Z2230 48),Z3408,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 Z1723 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3810⟩,⟨Z606,(R Z1900 u97 97),Z2783,(R (R Z3980 u15 15) u79 79)⟩,⟨Z970,Z2094,(R Z3094 u59 59),Z970⟩,⟨(R u18 Z1293 18),Z2269,Z3575,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z402 u71 71),Z1777,(R (R Z2645 u119 119) u123 123),Z3847⟩,⟨Z651,(R u98 Z1944 98),Z2898,Z4163⟩,⟨Z1023,(R u98 Z2145 98),(R Z3199 u61 61),Z1023⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3635,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u27 Z1398 27),Z2329,Z3644⟩,⟨(R u1 Z417 1),Z1782,Z2654,Z3859⟩,⟨(R (R Z670 u79 79) u93 93),Z1958,(R (R Z2910 u119 119) u128 128),(R (R Z670 u79 79) u93 93)⟩,⟨(R u29 Z1043 29),(R u98 Z2157 98),Z3223,(R u29 Z1043 29)⟩⟩,⟨⟨Z184,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2365,Z3726⟩,⟨Z489,(R u98 Z1829 98),(R Z2697 u114 114),Z3886⟩,⟨Z721,(R u48 Z2025 48),Z2969,Z721⟩,⟨Z1126,(R (R Z2217 u111 111) u123 123),Z3319,Z1126⟩⟩,⟨⟨(R u65 Z238 65),Z1546,(R u48 Z2450 48),Z3784⟩,⟨Z565,(R Z1877 u33 33),Z2756,Z3957⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2067,Z3010,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1231 u87 87),Z2239,Z3471,(R Z1231 u87 87)⟩⟩,⟨⟨(R u23 (R u7 Z316 7) 23),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3826⟩,⟨Z614,(R u34 Z1910 34),Z2795,Z4112⟩,⟨(R u18 Z985 18),Z2106,(R (R Z3118 u123 123) u128 128),(R u18 Z985 18)⟩,⟨(R u82 Z1322 82),Z2281,Z3586,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1420 u32 32),(R u48 Z2333 48),Z3670⟩,⟨(R u65 Z434 65),Z1792,Z2665,Z3866⟩,⟨Z681,Z1985,Z2932,Z681⟩,⟨(R u18 Z1087 18),Z2166,(R (R Z3227 u125 125) u128 128),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u29 Z1507 29),(R Z2377 u112 112),Z3745⟩,⟨(R Z509 u66 66),(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u48 Z790 48),(R u48 Z2031 48),(R Z2989 u50 50),(R u48 Z790 48)⟩,⟨(R u23 Z1185 23),(R (R Z2221 u111 111) u123 123),Z3328,(R u23 Z1185 23)⟩⟩,⟨⟨Z276,(R u96 (R u95 Z1635 95) 96),(R u48 Z2458 48),Z3791⟩,⟨Z593,Z1886,Z2768,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u27 (R u23 Z934 23) 27),Z2077,(R Z3016 u114 114),(R u27 (R u23 Z934 23) 27)⟩,⟨Z1245,Z2247,Z3491,Z1245⟩⟩,⟨⟨(R u7 Z361 7),Z1754,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨Z618,(R u34 Z1922 34),Z2859,Z4127⟩,⟨(R u82 Z1000 82),(R Z2115 u97 97),(R (R Z3122 u123 123) u128 128),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R Z2299 u61 61),Z3595,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1437 96),(R u48 Z2343 48),Z3688⟩,⟨(R u65 Z443 65),Z1799,Z2681,Z3875⟩,⟨Z703,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z703⟩,⟨(R u82 Z1107 82),(R Z2191 u59 59),(R u63 Z3265 63),(R u82 Z1107 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1519,(R u63 (R u48 Z2388 48) 63),Z3760⟩,⟨(R u27 Z528 27),Z1852,Z2736,Z3936⟩,⟨Z814,Z2044,Z2994,Z814⟩,⟨(R u23 Z1192 23),Z2226,Z3339,(R u23 Z1192 23)⟩⟩,⟨⟨Z288,(R u96 Z1649 96),Z2488,Z3805⟩,⟨Z600,Z1893,(R Z2779 u50 50),(R (R Z3977 u15 15) u79 79)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R Z2089 u33 33),Z3087,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2258,Z3543,(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z398,Z1766,Z2630,Z3835⟩,⟨(R u29 Z637 29),(R u98 Z1938 98),(R Z2883 u55 55),Z4132⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3196,(R u82 Z1011 82)⟩,⟨Z1337,Z2309,Z3620,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u29 Z1455 29),Z2361,Z3718⟩,⟨(R u65 Z450 65),(R u34 Z1813 34),Z2692,Z3882⟩,⟨Z716,Z2014,(R (R Z2961 u123 123) u125 125),Z716⟩,⟨(R u82 Z1114 82),Z2198,(R u63 (R u48 Z3270 48) 63),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1540 96),(R u63 Z2399 63),Z3764⟩,⟨(R (R Z559 u79 79) u91 91),Z1868,(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2059 u112 112),Z3001,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1225 96),Z2231,Z3445,(R u96 Z1225 96)⟩⟩,⟨⟨(R Z298 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3813⟩,⟨Z607,(R Z1901 u97 97),Z2787,Z4104⟩,⟨(R u18 Z971 18),Z2096,(R Z3096 u59 59),(R u18 Z971 18)⟩,⟨(R u18 Z1299 18),(R Z2270 u112 112),Z3577,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z403 u71 71),Z1778,(R (R Z2646 u119 119) u123 123),Z3848⟩,⟨Z653,(R u98 Z1948 98),Z2904,Z4164⟩,⟨(R u29 (R u23 Z1025 23) 29),(R u98 Z2148 98),(R Z3200 u61 61),(R u29 (R u23 Z1025 23) 29)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z2324 u111 111),Z3637,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u27 Z1402 27),(R u48 Z2330 48),Z3661⟩,⟨(R u1 Z421 1),Z1789,Z2655,Z3860⟩,⟨Z671,Z1959,(R Z2911 u128 128),Z671⟩,⟨Z1059,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128),Z1059⟩⟩,⟨⟨Z185,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2374,Z3733⟩,⟨Z491,(R u98 Z1836 98),(R Z2699 u114 114),(R (R Z3897 u15 15) u79 79)⟩,⟨Z722,(R u48 Z2026 48),Z2972,Z722⟩,⟨(R u23 Z1130 23),(R Z2218 u111 111),Z3321,(R u23 Z1130 23)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1551 u93 93),(R u48 Z2453 48),Z3786⟩,⟨Z571,Z1880,Z2757,Z3959⟩,⟨Z917,Z2070,(R Z3012 u114 114),Z917⟩,⟨Z1235,(R u48 Z2240 48),Z3473,Z1235⟩⟩,⟨⟨(R u23 (R u7 Z319 7) 23),Z1746,Z2594,Z3827⟩,⟨Z615,(R u34 Z1911 34),(R Z2802 u114 114),Z4113⟩,⟨(R u82 Z997 82),Z2109,(R (R Z3119 u123 123) u128 128),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),Z2283,Z3589,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1432 96),Z2339,Z3680⟩,⟨(R u65 Z437 65),(R Z1794 u97 97),Z2678,Z3868⟩,⟨Z683,(R (R Z2005 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z683⟩,⟨(R u18 Z1089 18),Z2172,(R Z3228 u125 125),(R u18 Z1089 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u29 Z1508 29),(R Z2378 u112 112),Z3756⟩,⟨(R Z510 u66 66),(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨(R u48 Z792 48),Z2040,(R Z2990 u50 50),(R u48 Z792 48)⟩,⟨(R u23 Z1186 23),(R (R Z2222 u111 111) u123 123),Z3333,(R u23 Z1186 23)⟩⟩,⟨⟨Z281,(R u96 (R u95 Z1637 95) 96),(R u48 Z2459 48),Z3792⟩,⟨Z594,Z1887,Z2773,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u27 (R u23 Z935 23) 27),Z2080,(R Z3017 u114 114),(R u27 (R u23 Z935 23) 27)⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2252,Z3495,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u7 Z362 7),Z1763,(R (R Z2619 u55 55) u59 59),Z3831⟩,⟨(R u29 Z624 29),(R u98 Z1932 98),Z2872,Z4128⟩,⟨(R u82 Z1007 82),(R Z2116 u97 97),Z3177,(R u82 Z1007 82)⟩,⟨(R u82 Z1331 82),(R Z2300 u61 61),Z3596,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1438 96),(R u48 Z2344 48),Z3697⟩,⟨(R u65 Z446 65),(R u34 Z1801 34),Z2682,Z3876⟩,⟨Z705,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2946,Z705⟩,⟨(R u82 Z1108 82),(R Z2193 u59 59),(R u63 Z3266 63),(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1526 u32 32),(R u63 (R u48 Z2390 48) 63),Z3761⟩,⟨(R u27 Z532 27),Z1854,(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨(R u96 Z815 96),Z2047,Z2995,(R u96 Z815 96)⟩,⟨Z1201,(R u48 Z2228 48),Z3341,Z1201⟩⟩,⟨⟨Z289,(R (R u96 Z1658 96) u128 128),Z2499,Z3806⟩,⟨Z601,Z1894,Z2781,(R (R Z3978 u15 15) u79 79)⟩,⟨(R (R Z967 u81 81) u91 91),Z2091,(R Z3092 u59 59),(R (R Z967 u81 81) u91 91)⟩,⟨Z1288,Z2259,Z3572,Z1288⟩⟩,⟨⟨(R Z400 u71 71),(R Z1768 u33 33),(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨(R u29 Z638 29),(R u98 Z1942 98),(R Z2884 u55 55),Z4158⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3197,(R u82 Z1012 82)⟩,⟨(R u27 Z1344 27),Z2311,Z3632,(R u27 Z1344 27)⟩⟩⟩,⟨⟨⟨Z172,(R u29 Z1464 29),Z2362,Z3719⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),Z2693,Z3883⟩,⟨Z718,(R u48 Z2016 48),(R (R Z2964 u123 123) u125 125),Z718⟩,⟨(R u82 Z1115 82),Z2200,(R u63 (R u48 Z3272 48) 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1541 96),(R u48 Z2440 48),Z3765⟩,⟨(R (R Z561 u79 79) u91 91),Z1872,(R (R Z2752 u119 119) u125 125),Z3951⟩,⟨(R u82 Z906 82),(R Z2063 u112 112),Z3003,(R u82 Z906 82)⟩,⟨(R u96 Z1226 96),Z2233,Z3447,(R u96 Z1226 96)⟩⟩,⟨⟨(R u23 (R u7 Z303 7) 23),(R u98 Z1735 98),Z2525,Z3816⟩,⟨Z611,(R Z1903 u97 97),Z2788,Z4109⟩,⟨(R u18 Z972 18),Z2100,Z3111,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),(R Z2271 u112 112),Z3579,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z404 u71 71),Z1779,Z2647,Z3849⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128),(R (R Z665 u79 79) u93 93)⟩,⟨(R u29 Z1032 29),(R u98 Z2151 98),(R Z3201 u61 61),(R u29 Z1032 29)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3639,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

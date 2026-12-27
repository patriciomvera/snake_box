import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 129204361715851) (lf 47834326425623) (lf 3457327)) (node (lf 113811198713999) (lf 133603213598867) (lf 6375989279) (lf 3375473)) (node (lf 6715326495144419672198) (lf 139100906021045) (lf 62129722712141) (lf 136351656640566)) (node (lf 18144022437905) (lf 129207314768011) (lf 2039929) (lf 18144022437905))) (node (node (lf 10134610055) (lf 15906250925) (lf 14564384981) (lf 3350935)) (node (lf 2214731791) (lf 16443154581) (lf 1612345848116297766) (lf 3391869)) (node (lf 32437539397651) (lf 56630151028807) (lf 1135037413930401964) (lf 2031736)) (node (lf 12081004712) (lf 12322848423038629232654) (lf 14020102025498824900668) (lf 12081004712))) (node (node (lf 5033385995) (lf 11745452199) (lf 9150562459341049888920) (lf 3342675)) (node (lf 5570453523) (lf 12282290327) (lf 66528037642281) (lf 86871619387416)) (node (lf 6862900449933387776138) (lf 1035941177416278150) (lf 1666395641519816786) (lf 136355548954736)) (node (lf 819750800968704134) (lf 63228026216531) (lf 3285391) (lf 819750800968704134))) (node (node (lf 43432789811215) (lf 1466419) (lf 16980336845) (lf 3359079)) (node (lf 47830836371475) (lf 1414163272303001642) (lf 1925227) (lf 113260301500446)) (node (lf 86441664234464075638292494) (lf 50033081294923) (lf 68727329415221) (lf 86441664234464075638292494)) (node (lf 15637815465) (lf 981902380739747986) (lf 3211553) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 1053944578930204810) (lf 12617996332616565440534) (lf 3277107)) (node (lf 96217938911367) (lf 3825639475) (lf 63229100089443) (lf 3424627)) (node (lf 84628054252200188107210760) (lf 1532063) (lf 68727060930605) (lf 119859250413626)) (node (lf 10805829789) (lf 1679437) (lf 13872528070710125199416) (lf 10805829789))) (node (node (lf 13355901063) (lf 26941189349391) (lf 16711885015) (lf 3293509)) (node (lf 97317584773263) (lf 30239992635415) (lf 128108608413863) (lf 3408255)) (node (lf 50029859659795) (lf 56630687883271) (lf 62129722695729) (lf 128656685744206)) (node (lf 56628540153895) (lf 13893189774) (lf 16980484285) (lf 56628540153895))) (node (node (lf 13624270987) (lf 1450033) (lf 1558297154224209946) (lf 3539287)) (node (lf 12013723795) (lf 66524279136309) (lf 132506789404873) (lf 117657945423896)) (node (lf 8043618171440365453450) (lf 7047028807) (lf 134706483716307) (lf 8043618171440365453450)) (node (lf 3288670247) (lf 12470404365078758055954) (lf 3449251) (lf 3288670247))) (node (node (lf 43433863536651) (lf 32439284424723) (lf 1745053) (lf 3506535)) (node (lf 47832447049751) (lf 103916399648939) (lf 1630362445917274154) (lf 128653464518686)) (node (lf 10551960965571011592206) (lf 58829979607051) (lf 13724936103172250435636) (lf 10551960965571011592206)) (node (lf 1400875) (lf 7852433491) (lf 3227941) (lf 1400875)))) (node (node (node (lf 2617368583) (lf 4094042157) (lf 118211661586583) (lf 3473719)) (node (lf 6420178585566483398790) (lf 7852236853) (lf 133606435250403) (lf 3309941)) (node (lf 119307817394313) (lf 102266796621982) (lf 132507057873069) (lf 138550948364346)) (node (lf 10805813401) (lf 15906480331) (lf 136905574121688) (lf 10805813401))) (node (node (lf 756688309946753158) (lf 1360113478899417102) (lf 136903762043033) (lf 3162443)) (node (lf 792721505079378056) (lf 1396146124410372118) (lf 127558852591782) (lf 3539327)) (node (lf 50031738707987) (lf 113812943986823) (lf 16175169768) (lf 119861129461846)) (node (lf 56628540137479) (lf 5302231057) (lf 8658067577) (lf 56628540137479))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 120410684874907) (lf 3473755)) (node (lf 14161436819) (lf 136901614297269) (lf 128108608430249) (lf 102265050841116)) (node (lf 10805813389) (lf 14564270279) (lf 134156727894226) (lf 10805813389)) (node (lf 7046832169) (lf 118211795902611) (lf 3383707) (lf 7046832169))) (node (node (lf 43433863667727) (lf 11289920813158069854226) (lf 16980287645) (lf 3342697)) (node (lf 118208171548823) (lf 1548349) (lf 129758144512202) (lf 1425454)) (node (lf 10805829775) (lf 129206509478091) (lf 139104664576213) (lf 10805829775)) (node (lf 32438747488267) (lf 16443416787) (lf 3211559) (lf 32438747488267)))) (node (node (node (lf 9597689991) (lf 11879686315) (lf 118761685827734) (lf 3391803)) (node (lf 7600842271574581174406) (lf 12685090997) (lf 1892455) (lf 3449251)) (node (lf 7969822190145161576584) (lf 1745101) (lf 139104396091597) (lf 1884262)) (node (lf 160532187676712) (lf 15906480269) (lf 136904768684216) (lf 160532187676712))) (node (node (lf 1812062219) (lf 11879702699) (lf 16711885001) (lf 3457359)) (node (lf 3422740499) (lf 12416639143) (lf 62129454243913) (lf 1179664)) (node (lf 120407194820755) (lf 118211393151111) (lf 1990771) (lf 131956831289446)) (node (lf 127005875314855) (lf 1728595) (lf 3187075) (lf 127005875314855))) (node (node (lf 918828892453732493) (lf 132503030849681) (lf 2072795) (lf 3514795)) (node (lf 30238650343447) (lf 136901614182553) (lf 136904835670185) (lf 128653330300956)) (node (lf 18144022454295) (lf 14564270217) (lf 2007157) (lf 18144022454295)) (node (lf 11342766217) (lf 120410953375891) (lf 3440927) (lf 11342766217))) (node (node (lf 96216999387271) (lf 133602810945683) (lf 6376087631) (lf 3178861)) (node (lf 118209782145171) (lf 68723570860077) (lf 1062978719843958954) (lf 119858981978166)) (node (lf 720663361889681550) (lf 129206375243915) (lf 139104933028021) (lf 720663361889681550)) (node (lf 10994736881380184383498) (lf 1745045) (lf 3457325) (lf 10994736881380184383498))))) (node (node (node (node (lf 141838208024582) (lf 129205167022219) (lf 12617996333166656897094) (lf 3522863)) (node (lf 96217938911371) (lf 837769598330101906) (lf 1777825) (lf 3482023)) (node (lf 7896026205551422750854) (lf 139100906021037) (lf 62129722712109) (lf 138550679928886)) (node (lf 18143888220177) (lf 1053962173398221003) (lf 66528305946681) (lf 18143888220177))) (node (node (lf 11208351879) (lf 15906349229) (lf 136903762043093) (lf 3547567)) (node (lf 3288473615) (lf 1499191) (lf 1612345848116068390) (lf 3416479)) (node (lf 32437539397643) (lf 56630687899719) (lf 1135039063399170220) (lf 2064508)) (node (lf 1368103) (lf 113813078204559) (lf 1711438235534524476) (lf 1368103))) (node (node (lf 13624254603) (lf 11745452175) (lf 1794139) (lf 3408215)) (node (lf 10403094675) (lf 828762948696850582) (lf 13282160193960348811304) (lf 100065759117336)) (node (lf 8043492070650799079562) (lf 1035945575462789254) (lf 1666395641519816754) (lf 8043492070650799079562)) (node (lf 1035927981128999046) (lf 50033618214931) (lf 3293443) (lf 1035927981128999046))) (node (node (lf 43433863553039) (lf 32439284441139) (lf 14698520733) (lf 3408231)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 59930564976683) (lf 117658348077086)) (node (lf 10551960966121102983190) (lf 58829979639883) (lf 68727597867093) (lf 10551960966121102983190)) (node (lf 12416524425) (lf 1089988771796639890) (lf 3244321) (lf 12416524425)))) (node (node (node (lf 9799024774) (lf 1417261) (lf 119311441748167) (lf 3309875)) (node (lf 113810124955783) (lf 4094074931) (lf 194620672491619) (lf 3473779)) (node (lf 101715631349911) (lf 1499311) (lf 13429788193594314162220) (lf 126456320278586)) (node (lf 10805829785) (lf 630859) (lf 13872528070710125068344) (lf 10805829785))) (node (node (lf 13356032135) (lf 26941189316623) (lf 14564384921) (lf 3342661)) (node (lf 720655664502898824) (lf 1396146674501828646) (lf 127558852821190) (lf 3441023)) (node (lf 32437673615371) (lf 12027664488512367419398) (lf 7584194609) (lf 131955220676686)) (node (lf 30239724199943) (lf 13893157006) (lf 139104597409980) (lf 30239724199943))) (node (node (lf 11476885643) (lf 26941189365777) (lf 12765570287405265141786) (lf 3359067)) (node (lf 14161207443) (lf 66524279136297) (lf 132506789404841) (lf 119856968712216)) (node (lf 10478020867438799962132) (lf 729161) (lf 134706483716275) (lf 10478020867438799962132)) (node (lf 3825541159) (lf 12470512453668838203410) (lf 3482023) (lf 3825541159))) (node (node (lf 25840603750407) (lf 63225878470707) (lf 2072781) (lf 3539303)) (node (lf 47832446984199) (lf 12550824107) (lf 1630361895557480490) (lf 131951999451166)) (node (lf 10805829787) (lf 12175328513094859710474) (lf 139104933028083) (lf 10805829787)) (node (lf 32438747504683) (lf 7852466261) (lf 3260709) (lf 32438747504683)))) (node (node (node (lf 4764852231) (lf 7315267629) (lf 118761685926086) (lf 3506487)) (node (lf 7600770206283894702214) (lf 12416622771) (lf 15705358563) (lf 3252619)) (node (lf 6789122479188201341064) (lf 178126521466952) (lf 139104127639757) (lf 1687630)) (node (lf 10805813393) (lf 13758980237) (lf 136905574121656) (lf 10805813393))) (node (node (lf 900812294115631238) (lf 1360113478899384334) (lf 16711885013) (lf 3244363)) (node (lf 792721505079361672) (lf 12416639155) (lf 127008761233574) (lf 85771570872336)) (node (lf 50031738707979) (lf 127008023060679) (lf 132506990739632) (lf 131955757547606)) (node (lf 10847144907794660253702) (lf 7583948873) (lf 8658067569) (lf 10847144907794660253702))) (node (node (lf 42333143965709) (lf 11216124826914660876304) (lf 120410617757850) (lf 3490139)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 136905372803273) (lf 1277980)) (node (lf 12684894365) (lf 15638012103) (lf 134156727894194) (lf 12684894365)) (node (lf 7046897705) (lf 133605361361107) (lf 3375385) (lf 7046897705))) (node (node (lf 87420906365067) (lf 11289920815357093109778) (lf 16980222109) (lf 3391851)) (node (lf 118207768879239) (lf 33539064504349) (lf 129758144512170) (lf 1490998)) (node (lf 10671579287) (lf 113813212455051) (lf 139104664576181) (lf 10671579287)) (node (lf 58827831894059) (lf 1777877) (lf 3309863) (lf 58827831894059)))) (node (node (node (lf 10134560903) (lf 12684992683) (lf 118211594469526) (lf 3506491)) (node (lf 1187857) (lf 12416622741) (lf 57731273482279) (lf 3187075)) (node (lf 1269787) (lf 14228750536) (lf 139104396091565) (lf 1917034)) (node (lf 1417385) (lf 1695823) (lf 2072701) (lf 1417385))) (node (node (lf 2885804043) (lf 97318524510351) (lf 14564270233) (lf 3490127)) (node (lf 5570224147) (lf 12282388647) (lf 62129454243881) (lf 113259361976336)) (node (lf 120407194820747) (lf 127007486173319) (lf 64329148555315) (lf 136354877866086)) (node (lf 127005875364007) (lf 50033618231379) (lf 3195139) (lf 127005875364007))) (node (node (lf 1171471) (lf 132503030833297) (lf 1794205) (lf 3162467)) (node (lf 47830836387863) (lf 833265998702641304) (lf 1080992019110232232) (lf 100066161770526)) (node (lf 18144022454287) (lf 15638012041) (lf 68727597867123) (lf 18144022454287)) (node (lf 15637749927) (lf 133605092909203) (lf 3473695) (lf 15637749927))) (node (node (lf 113809185431687) (lf 102816619585683) (lf 6376087583) (lf 3244397)) (node (lf 118208171532423) (lf 68723570860061) (lf 129207784521898) (lf 126456051843126)) (node (lf 1318945) (lf 129207314800843) (lf 1117027414004367540) (lf 1318945)) (node (lf 129204361732267) (lf 1761367) (lf 3359023) (lf 129204361732267))))) (node (node (node (node (lf 1138823) (lf 837765199746654346) (lf 12617996333166656897046) (lf 3244337)) (node (lf 113810124955787) (lf 1089971177462849682) (lf 1769632) (lf 3359091)) (node (lf 48929945346069) (lf 1532087) (lf 68726792478765) (lf 1523770)) (node (lf 1297054836638023696) (lf 981897982156300426) (lf 70926621024345) (lf 1297054836638023696))) (node (node (lf 13355835527) (lf 15906218125) (lf 119311441764505) (lf 3178821)) (node (lf 88520417992841) (lf 31339772796967) (lf 1612345298024710182) (lf 3359103)) (node (lf 50031738724379) (lf 56630687948871) (lf 1974385) (lf 119860592590926)) (node (lf 30239724216359) (lf 13893189830) (lf 1711438235534458940) (lf 30239724216359))) (node (node (lf 10403045515) (lf 11745419407) (lf 1558297154224275530) (lf 3424599)) (node (lf 12013707411) (lf 1515577) (lf 13282196226605859799080) (lf 102264782405656)) (node (lf 8043618172539944263826) (lf 1646665) (lf 1666395641519685682) (lf 8043618172539944263826)) (node (lf 1035927981531652230) (lf 63227757748243) (lf 3326211) (lf 1035927981531652230))) (node (node (lf 25840603750411) (lf 63225610018867) (lf 16980336797) (lf 3424615)) (node (lf 30238650327047) (lf 1414163272302936090) (lf 1630362445917470794) (lf 119857371365406)) (node (lf 10551960966121102983182) (lf 50033081278475) (lf 68727597867061) (lf 10551960966121102983182)) (node (lf 15637881001) (lf 1089990970819895442) (lf 3178789) (lf 15637881001)))) (node (node (node (lf 1105927) (lf 3288703019) (lf 119311441748119) (lf 3359031)) (node (lf 113811198697607) (lf 4094107701) (lf 194621209362531) (lf 3506547)) (node (lf 119307280490633) (lf 1499295) (lf 139104396091627) (lf 128655343566906)) (node (lf 10805829777) (lf 7315497035) (lf 13872528070709319761976) (lf 10805829777))) (node (node (lf 7305658333200028598407) (lf 25841409253391) (lf 136903762043081) (lf 3211591)) (node (lf 792713258540826760) (lf 1396146674501828630) (lf 127558852821158) (lf 3473791)) (node (lf 50029859659787) (lf 118211393167559) (lf 8657969257) (lf 136353267253326)) (node (lf 56628540203047) (lf 113813011087502) (lf 1056863) (lf 56628540203047))) (node (node (lf 13624369291) (lf 62125695688749) (lf 14698569931) (lf 3391835)) (node (lf 12013756563) (lf 66524279136281) (lf 136904835915977) (lf 126454038577176)) (node (lf 10478020867438799962124) (lf 860233) (lf 134706483585203) (lf 10478020867438799962124)) (node (lf 7046766631) (lf 120410953392339) (lf 3514795) (lf 7046766631))) (node (node (lf 43432789794823) (lf 63225610002451) (lf 1679517) (lf 3178857)) (node (lf 100615582834835) (lf 12550758555) (lf 130307900334251) (lf 136350046027806)) (node (lf 88521357582479) (lf 12175328519691929477130) (lf 136905641320661) (lf 88521357582479)) (node (lf 58827026571307) (lf 14564368595) (lf 3309861) (lf 58827026571307)))) (node (node (node (lf 2617434119) (lf 7315365933) (lf 972895731106496662) (lf 3522871)) (node (lf 7600842263877932630150) (lf 12685058227) (lf 16242229475) (lf 3375481)) (node (lf 7969714099905612644488) (lf 1679561) (lf 139104127639725) (lf 1753174)) (node (lf 10805780625) (lf 1941709) (lf 136905573990584) (lf 10805780625))) (node (node (lf 900812294652502150) (lf 1360112928808026126) (lf 14564368537) (lf 3342667)) (node (lf 1204243) (lf 101717107957927) (lf 1908841) (lf 86871082516496)) (node (lf 120407194837147) (lf 118210990497927) (lf 16175169712) (lf 131956025983066)) (node (lf 10847144912192706764806) (lf 5302198289) (lf 8658034801) (lf 10847144912192706764806))) (node (node (lf 95117487743115) (lf 132503030849709) (lf 1794261) (lf 3539291)) (node (lf 954862087519248530) (lf 136901614297241) (lf 136905372803241) (lf 113260167282716)) (node (lf 12684861589) (lf 13490512009) (lf 134156727763122) (lf 12684861589)) (node (lf 11879653543) (lf 133604958691475) (lf 3522845) (lf 11879653543))) (node (node (lf 113809185431691) (lf 133602945179827) (lf 1135026967093543068) (lf 3457387)) (node (lf 118209782161559) (lf 68723570860085) (lf 1062978719843958954) (lf 113261912113206)) (node (lf 10671579279) (lf 129207314784459) (lf 134706483601589) (lf 10671579279)) (node (lf 58827026554891) (lf 16443449557) (lf 3162411) (lf 58827026554891)))) (node (node (node (lf 11208302727) (lf 15906218155) (lf 1777753) (lf 3522875)) (node (lf 1140973581) (lf 16443187381) (lf 56631493189671) (lf 3219847)) (node (lf 32437673631771) (lf 1630279) (lf 132507057627309) (lf 1966192)) (node (lf 1482921) (lf 5302181903) (lf 68727329366077) (lf 1482921))) (node (node (lf 5033287691) (lf 11879702695) (lf 16711884953) (lf 3162451)) (node (lf 3422773267) (lf 12282388631) (lf 66527500754985) (lf 119856431841296)) (node (lf 120409073868947) (lf 127008023044231) (lf 64329148424243) (lf 131957099724906)) (node (lf 127005338427527) (lf 63228026200147) (lf 3227907) (lf 127005338427527))) (node (node (lf 25839664226311) (lf 132503030800529) (lf 16980336853) (lf 3309923)) (node (lf 47832447000599) (lf 1531963) (lf 1117020816129196200) (lf 102265185058846)) (node (lf 18144022421519) (lf 1044953874296258696) (lf 66528306159669) (lf 18144022421519)) (node (lf 12416589993) (lf 133605361344659) (lf 3490079) (lf 12416589993))) (node (node (lf 96217938927759) (lf 133603213631667) (lf 6376054863) (lf 3342701)) (node (lf 118209782210711) (lf 68723570810909) (lf 1941613) (lf 128655075131446)) (node (lf 18144022470681) (lf 120410416439435) (lf 1135041812513849524) (lf 18144022470681)) (node (lf 129205167038635) (lf 48934106587207) (lf 3408175) (lf 129205167038635))))) (node (node (node (node (lf 1204359) (lf 1053937981860438154) (lf 12617996333166656798742) (lf 3162419)) (node (lf 113811198697611) (lf 1482805) (lf 1859683) (lf 3391859)) (node (lf 31338296188951) (lf 1532079) (lf 68727060930637) (lf 113262180548666)) (node (lf 1297054836503805968) (lf 1053962173263995018) (lf 13872528070710125199448) (lf 1297054836503805968))) (node (node (lf 11208417415) (lf 1433647) (lf 14564384969) (lf 3227973)) (node (lf 97316511015049) (lf 31339772698647) (lf 128108608643271) (lf 3383707)) (node (lf 32437673615379) (lf 47834057990151) (lf 70926084186217) (lf 126457662455886)) (node (lf 56628003282983) (lf 113813011087502) (lf 16980549869) (lf 56628003282983))) (node (node (lf 11476787339) (lf 792729753094504590) (lf 1558297154224275482) (lf 3490135)) (node (lf 10403111059) (lf 31339772813337) (lf 136905372803303) (lf 1245208)) (node (lf 8043618172539944263818) (lf 598087) (lf 1666395090623021106) (lf 8043618172539944263818)) (node (lf 1384489) (lf 63228026183699) (lf 3350935) (lf 1384489))) (node (node (lf 43432789794827) (lf 63225475784723) (lf 2072789) (lf 3457383)) (node (lf 47830836371463) (lf 1414162721943142426) (lf 1630362445917470762) (lf 126454441230366)) (node (lf 10551960966121102950414) (lf 58829174300683) (lf 13724918087124272185396) (lf 10551960966121102950414)) (node (lf 15637749897) (lf 5973385299) (lf 3195173) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 4094009387) (lf 119311441649815) (lf 3424567)) (node (lf 113811198828687) (lf 7852204085) (lf 194621209395299) (lf 3277173)) (node (lf 101715631349897) (lf 1433759) (lf 132507057873101) (lf 131953878499386)) (node (lf 88521223381137) (lf 1679563) (lf 136905641238713) (lf 88521223381137))) (node (node (lf 110511187435657) (lf 1360113478899417126) (lf 119311441666201) (lf 3342663)) (node (lf 792721505079378060) (lf 1396146674501730326) (lf 1044962122311188646) (lf 3506559)) (node (lf 50031738740763) (lf 127007486189767) (lf 13577380161132188991536) (lf 138552290541646)) (node (lf 56628003266567) (lf 7583948877) (lf 25636634718) (lf 56628003266567))) (node (node (lf 13624500363) (lf 62125695688745) (lf 14698504347) (lf 3440987)) (node (lf 14161240211) (lf 11511308765289616048152) (lf 136904835915945) (lf 86871887822876)) (node (lf 10805813403) (lf 7047159881) (lf 133605898215603) (lf 10805813403)) (node (lf 3825606697) (lf 133605092925651) (lf 3547567) (lf 3825606697))) (node (node (lf 43433863536647) (lf 11289668611578937106450) (lf 2072733) (lf 3309929)) (node (lf 118207768879251) (lf 846779546229620890) (lf 130307900137643) (lf 138549069316126)) (node (lf 10805829783) (lf 120410416455883) (lf 136905641320629) (lf 10805829783)) (node (lf 58827831877675) (lf 1745107) (lf 3326245) (lf 58827831877675)))) (node (node (node (lf 4764917767) (lf 90673421238059478307651596) (lf 118761685926038) (lf 3211577)) (node (lf 7600842271574581174410) (lf 16443154611) (lf 16242262243) (lf 3424633)) (node (lf 7969822186296669536392) (lf 1745097) (lf 130307900154029) (lf 1785946)) (node (lf 725166411895472272) (lf 1679501) (lf 1121530463204868280) (lf 725166411895472272))) (node (node (lf 1138699) (lf 97318524510375) (lf 136903762026649) (lf 3408207)) (node (lf 1812127763) (lf 101717107957911) (lf 66528037642343) (lf 102264245534736)) (node (lf 120407060603019) (lf 127008023109831) (lf 16175136944) (lf 138553095848026)) (node (lf 127005338443943) (lf 7583948817) (lf 3162371) (lf 127005338443943))) (node (node (lf 918828892453707914) (lf 132503030849705) (lf 1794253) (lf 3318163)) (node (lf 1237015) (lf 136901614280857) (lf 132506789159081) (lf 119857237147676)) (node (lf 1302559) (lf 15638143177) (lf 133605831098546) (lf 1302559)) (node (lf 12416524455) (lf 133605361377491) (lf 3408159) (lf 12416524455))) (node (node (lf 87420906365063) (lf 133603213615283) (lf 6376087639) (lf 3539307)) (node (lf 118208171532435) (lf 33539064438813) (lf 129758144315562) (lf 117659958689846)) (node (lf 10671546511) (lf 120410282221707) (lf 139104933028053) (lf 10671546511)) (node (lf 58827831861259) (lf 2007253) (lf 3309867) (lf 58827831861259)))) (node (node (node (lf 13355786375) (lf 12685025453) (lf 66526426882073) (lf 3244349)) (node (lf 26939175854089) (lf 12685058197) (lf 1612345848116297798) (lf 3375485)) (node (lf 50029859676187) (lf 47834058006599) (lf 1080994218401956012) (lf 1982578)) (node (lf 1482925) (lf 43435743043599) (lf 1711438235534524524) (lf 1482925))) (node (node (lf 2885902347) (lf 11879702671) (lf 136903761928345) (lf 3293523)) (node (lf 5570256915) (lf 100617327796375) (lf 66528037642313) (lf 126453501706256)) (node (lf 120409073868939) (lf 963883583378350214) (lf 63228563054643) (lf 136355146301546)) (node (lf 127005875298439) (lf 63227623530515) (lf 3260675) (lf 127005875298439))) (node (node (lf 25840603766799) (lf 797232803100295312) (lf 14698586269) (lf 3342691)) (node (lf 30238650327059) (lf 33539064422427) (lf 1117024664621220008) (lf 1294366)) (node (lf 17044242358287) (lf 1663051) (lf 68727329415253) (lf 17044242358287)) (node (lf 11879653513) (lf 1089990970954121427) (lf 3522847) (lf 11879653513))) (node (node (lf 113810124972175) (lf 133602945163411) (lf 6376054815) (lf 3285391)) (node (lf 118209782145159) (lf 11658900734477227950124) (lf 68727060930667) (lf 131953610063926)) (node (lf 18144022470673) (lf 129206509461643) (lf 1135043461982617780) (lf 18144022470673)) (node (lf 129205167055019) (lf 48934106587159) (lf 3440943) (lf 129205167055019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc23a1c3d70825 0x104a3a2c6b904a2 0x17c1184747863a 0x1d2e34c85fe8e93) (w 0x58a3a6c0470751 0x11c048474f825e 0x1d4e04083a88ea3 0xeaa34bc6990d2d)) (q (w 0x124425547558042 0x10be217831a8eaf 0x16ba3acc4b70b0d 0x1a523adc5d10d4a) (w 0x16c1d4475d8d4e 0x1a9635386a48ebf 0x66431486570bd9 0x172c33347618626))) (q (q (w 0x1a523b2c4a50ec7 0x1d9e2d786a58d4a 0x1d7430647598eb2 0x1da618e83a48ebb) (w 0x137a3b5c3370749 0xdcc005476d83b6 0x1dbe19683390636 0xeaa3b8c6a70d01)) (q (w 0xdc41d447738092 0x1dde2e785de8eeb 0x13c23bcc1ad045d 0x8c1d5477b8a92) (w 0x1dfe35785ae8efb 0x177c2d785cf0d61 0x180434185da8bbf 0x1e0e18e83aa8f03)))) (q (q (q (w 0x3cc20c478580b6 0x1e2609781648f0f 0x181a3c5c1f30461 0x66413885e50d36) (w 0x1e3614e857e8c0f 0x16c42b282f50b41 0x93c260852e8f1f 0x1dc63b886608f23)) (q (w 0xa0a3c9c78102c9 0x8742d547958526 0x116439147978436 0x143429847998e2e) (w 0x1e7621885988f37 0x12123cfc56b0aa9 0x10f424247a18876 0x18e634186388f47))) (q (q (w 0x183a31dc6590c75 0x1a9c32547a58b92 0x1e9e2e6861a8c97 0x175c30cc6a30c31) (w 0x1e9e3d386528f53 0xc6a355c6ab0b5d 0x10ec21a87ab88d6 0x119c18d47ad890a)) (q (w 0x109421747af88d6 0x1ec62e58600885f 0x240a247b38466 0x11fc38a4145828e) (w 0x4ec00541478dbe 0x1a9c306413b8272 0x1ed62e686128d4f 0x19123dbc5dd055e))))) (q (q (q (q (w 0x1ee62ec86458d32 0x1e942ec47bb880e 0x17743da82b08f7b 0x180434186ac8f6b) (w 0x1efe11986018b5e 0x8cc301c5cf0c05 0x118418d47c18c92 0x1f1635186a08f87)) (q (w 0x179a2e6c5cd0bb9 0x17760cc86170d3a 0x18220b0c7bb02c1 0x17062f582730b82) (w 0x17ba30bc6250625 0x16522e3c1990b8e 0x21400545ef8ad6 0x7fc27b47c78e26))) (q (q (w 0x1f2e2b585528f93 0x19323e6c49109e5 0x1f4632187cf8d46 0x16c439047d3888e) (w 0x1f5e26987ae8fab 0x16423ecc3370755 0x16d439047db8ad6 0x1f7e31c85da8fbb)) (q (w 0x183a3f0c0ef022d 0x55406a474b8e96 0x2420aac29f07f2 0xa7e1d583a50092) (w 0xe943f1c38f0635 0x1f9e25b84a28fcb 0x59a3f4c4890dd1 0x13d23c0c2330f02)))) (q (q (q (w 0x13d61b881fb0a2e 0x10943f5c3d1082d 0x7540ed85368fdb 0x1abe32c86ae8fdf) (w 0x14da3f8c5df02cd 0x88c27b47f386ae 0xcec1d547f58436 0x1fe625a85368fef)) (q (w 0x1fee17d81f305c9 0x14d2344c6990d11 0xce41d547fd89fa 0x20060ee825e8fff) (w 0x1632016c3390059 0x3dc00548038d2a 0xa41d5480581f6 0x1a9e353869e900f))) (q (q (w 0x7cc11a874b0555 0x1a6c2db480984d6 0x66400185e51017 0x203e0f681f5101b) (w 0x1a1a408c55b0dd9 0x1a8c33148138d46 0x204437746638d0e 0x16e42db80028d0f)) (q (w 0x16e61be83a88b6f 0x1512408c02b0755 0x27c11a48158ab6 0x17242e985ff0212) (w 0xabc306860f0ba2 0x27e06e82cd083e 0x426157875d0b19 0xaba2e4c6a30bf9)))))) (q (q (q (q (q (w 0x173c30e45d3835a 0x18360d684a48b9f 0x13ea2e5c5cb0c21 0xeb2307c04b009a) (w 0xdec1d4461d86f6 0x11c02484fa8ebb 0x200e25b8802902f 0x13ca40cc4b70b19)) (q (w 0x11743e1481b8a1a 0x1f0e19683a488bb 0x199a40ec6830ce9 0x9ac17145cb8b96) (w 0x207e0f984e88ccf 0xeaa410c6a30ce5 0x173c1704823865e 0x209e2648530904b))) (q (q (w 0x19ca257c1a3095d 0x172627582310b92 0x18f2339c2490a6d 0x1a6c318463d8d36) (w 0x20a61bd84528c63 0x20ae0a3808f0de1 0x169240cc5ad1031 0xc340e2482d89fe)) (q (w 0xc6c19783a9011e 0x51c015845508ae 0x1c5c23e871306f6 0xdec1d2871508ee) (w 0x11dc38b847d0e26 0xe94389482f8e2a 0x20ce38a847d1063 0x121241ac5310e39)))) (q (q (q (w 0xc6c1a8883782e2 0x1c5c419845508ae 0xea40a3871508ee 0x20e638a847d0e26) (w 0x1c4a41dc2cd0e41 0x2044389483d8756 0xc6a408c71508fa 0xc3c0e284551046)) (q (w 0x51c408836f061a 0x1c5c23e87131072 0x1722408c71508ee 0x12ac38e84870e8a) (w 0x1c140ed87ef03e6 0xc3418481c50382 0x22c03f882b0746 0x51c408805b011e))) (q (q (w 0x1c6c38a847d0e26 0x172641c835f105e 0x105c19684210635 0x2c1ec88118836) (w 0x11ec38b837d06de 0xdf438b48238dbe 0x3e436f800b08f6 0xc34411482f81fa)) (q (w 0x1b7a411c5c9105e 0x1c4c417c481061a 0xcb420c48239046 0xc6a420c427107f) (w 0x2104408884387de 0xac417883c908b 0x208e41188478046 0x114a424c3b70e39))))) (q (q (q (q (w 0x120c20b484b87ae 0x199634c8664909b 0xcb434cc4570635 0x213e38983a5079a) (w 0x115c1d3832d0635 0x2042428c453008a 0x2c07c885388ae 0x1c5c427845510a2)) (q (w 0x1c4c18686df08f6 0x17244118847105e 0x20be17d86d29047 0x211e013802b0835) (w 0x114a428c3f30635 0x23c1d448558276 0x216622a869890af 0xcb423d885b8e2e))) (q (q (w 0x71442b83a50dbe 0x21762e4876b1046 0x217e011802b074d 0x211c42a485d90ba) (w 0x120423c86df0e2e 0x21562e4885d0e26 0x1c4a42ec8410e25 0x22c3e348618f86)) (q (w 0x1b7c1d487c78e26 0x1c5c23c847b0e26 0x21542e483cd07a2 0x215c23d86de90c7) (w 0x217c42781c50e2e 0x208c2e487130ed6 0x7641ae484f90aa 0x7140e0833303b6)))) (q (q (q (w 0x115c18d8427061e 0x120436f88631046 0x172442784790e2e 0x218c213869883b3) (w 0x172442784790e2e 0x764013802b0832 0x115418d41d98b92 0x11ec38b836f0d33)) (q (w 0xcb40e2830f0dbe 0x76441185c9066e 0xddc18d484f8056 0x21341ec83cd0016) (w 0x5e418781c50666 0x71242ac02b0276 0x1644390485f861e 0x1a62431c5590ab6))) (q (q (w 0x20141bb885f0666 0x11e436f871710aa 0x172442787130902 0x1a6601581d91046) (w 0x105a427c3b70d71 0x217e1a0885586a2 0x12400583d90746 0x213c38e48658056)) (q (w 0x105c21087e290cf 0x20141ec88650666 0x120423c86df0e2e 0xe8c02487130016) (w 0x7642e4802b0d32 0x10841b7831a8d33 0x3dc36f84810e26 0x17241ec841b0826))))))) (q (q (q (q (q (q (w 0x12aa432c69903b2 0xf4418d8371092e 0x70420d81db07b6 0x1c4c36f808f100a) (w 0x219438b847908f6 0x12400586991046 0x2102434c5c903b2 0x11ec1c286df100a)) (q (w 0xc540ec85c90886 0xf64213841290d7 0x1724434886b0e2e 0x764024800b0d32) (w 0x21a412281c490d3 0x11e441e41c59046 0x71434c88650e2e 0x120441e48658016))) (q (q (w 0x1052434c1c50d32 0xeac1c283d9084e 0xc5443486df100a 0x7642e4800b10ca) (w 0x104a432c1c50d32 0x17242138699089a 0x20f40ec84790e2e 0xeaa434c1c50d32)) (q (w 0x7160e2886b8d32 0xc6c1e684210825 0x172423c871706ee 0x76443288690d32) (w 0xddc0e2871286ef 0x714011886a838b 0x1c6c031880886ef 0xdd435c87050de2)))) (q (q (q (w 0x634184830f059a 0x1c7c363831b0e42 0x10ac213842902f2 0x10641e6845107ae) (w 0x1bcc2e481a3108e 0x8c34c81d91046 0x120436f81c5004e 0xddc38984790e2e)) (q (w 0x206425a8834838b 0x7662e886950b1a 0x14c429a81e109b9 0x1c4c23c871686ef) (w 0xc6a2e4c37106ea 0x105c34cc421084e 0x11f422887151013 0x11460268713070a))) (q (q (w 0x11dc40cc8450e29 0x1724228837b0e2e 0xe3c227838688a3 0x113e228804d809a) (w 0x2132228c3390835 0x1c5c38a8179089a 0x120423c847d0dbe 0xd6401645c9889e)) (q (w 0x1dbc18d800b0832 0xdbc1be83cd07b2 0x1c4c1b781c51012 0x1d2c117402d8b92) (w 0x374166809f055e 0xabc35385a2813f 0x16642c882c50ab2 0x1c640d6809f0e42))))) (q (q (q (q (w 0xbec1d5832f06a6 0x11543cc84830636 0x3740bd84430b5a 0x1d2e21c831a8d4f) (w 0x1a9a3b7c3510635 0x1b4c35c86c703e6 0x62c38286f10de6 0xc3c1868189031a)) (q (w 0x1c540a381790612 0xdec1b7871b005a 0xb62e48713089e 0x11dc38a838f1089) (w 0x1c4c016844f8e2e 0xc643f2402d8b92 0x1a6420a45c9862a 0x105441b8146882b))) (q (q (w 0xe8c227836f089a 0x6b404f46a7805a 0x1c14379871903e6 0xc2418681830962) (w 0x10ec21c86c70e42 0x1fc35c86a706ae 0x105438a81471056 0x116c22a86d30636)) (q (w 0xb41d181c5089a 0x113c1bd871b06de 0x1c5c226841a813f 0x1c4c23e871508f2) (w 0xe3c34c41c5813e 0x9400583d9082e 0x1c5c0168049038a 0x1c4c23e871508f2)))) (q (q (q (w 0x1a6420c402d813e 0x7160f98704813f 0x1056389802d0749 0x11e438b8457013d) (w 0x27e0168833082a 0x16442cc829d0af9 0x51c240885c882b 0x33c429444f8dbe)) (q (w 0x11409d800b028e 0x27c01683a9004a 0xcd442c46a78e2e 0x11f436f87150276) (w 0x27c35387130902 0xc3437946a78e2e 0x1a142a2826b0fcb 0xbec2d1869f0ba2))) (q (q (w 0xc2438245d18b5a 0xee443185d10d0b 0xb442584170e3e 0xd4c1a8845b0da6) (w 0x115c18d844f013e 0x20dc1d445d188aa 0x174438a847d0e26 0x115c18d8351089e)) (q (w 0x27c016879908aa 0x1c6a227c6a70e2e 0x7a40f9848709e6 0x17ec3308235094a) (w 0x1b1c39082cd03b2 0x1a642158429072a 0x5c40d68485083a 0xea438286f300b6)))))) (q (q (q (q (q (w 0xc742d68309061a 0x1b7c42b86f1013e 0x1c4c3b5871908f6 0x113c23b871508f2) (w 0x1134430402d805a 0xc6c1cd832d0826 0x27e22b869908aa 0x1c640ecc4890e35)) (q (w 0x16b60b78484889f 0x120436f84570d32 0x27e016809f0e26 0x174636f85ad0059) (w 0x172e25185cb055d 0x27c38b847b0ba1 0x17ee14982da8ba3 0x103c34c8373074d))) (q (q (w 0x1f1c40287130ba2 0x11ec36f80f708f2 0x27e016809f0e2e 0x16442ca81e509b5) (w 0x51c0b7802c86e7 0x207427443a7813e 0xd440bb83aa881f 0x51c01683a7090a)) (q (w 0x1c4c1b784550636 0x1c5423b871708fa 0x27c41c402d813e 0x1ec4118402d805a) (w 0xc4058624813f 0x110424241478626 0xcfa1d3c3150632 0xf5c20b45d186a2)))) (q (q (q (w 0x198621787868c4b 0xf4c353c3f70aa1 0x20261bd83a48f0f 0x202e2c881e50b29) (w 0x662411c8550835 0xe3c22945c18b82 0x11fc06d81629057 0x20d613e85569067)) (q (w 0x162a41bc6a30bad 0x156c352c5af0d4a 0x211e3e786a89073 0x51a426c5af088a) (w 0x1542429c36106ca 0x1ea417248558922 0x217621484168f53 0x218615687bd02cd))) (q (q (w 0x1392432c3950a41 0xd5401a486989fe 0x14da435c1e3003e 0x20dc326486d898e) (w 0x4bc224874f0c9b 0xf0c1dd8146906f 0x10ec21a831a828f 0x1d2e219874a90df)) (q (w 0x21c61b1811f0891 0x14dc298822110c9 0x194c32c877e90cb 0x19d4341865090e7) (w 0xd8c33ac4eb088a 0x21de08e816290eb 0x1a3243cc3370835 0x21ee32985410cb2))))) (q (q (q (q (w 0xdac2e286210c69 0x144c278487d8006 0x1ef4156487f86e2 0x1eee3dd81629103) (w 0x132c256488381d2 0x1abc32348858372 0x1d3a357c4070b5e 0x1aa42d748878bbe)) (q (w 0x1a8435186a89113 0x1a8e2cf86a18b5e 0x1652315c62b0625 0x1d41d446a98f2a) (w 0x191e32c86469117 0x16ba357c0e90d5d 0x65424246ad8d5a 0x223e0c58484911b))) (q (q (w 0xb9c448c5cf0d61 0x188c30a48938b5e 0x16bc15686b10c2b 0x104c0148416912b) (w 0xea401283a4912f 0x226e16a85949133 0xac244ec2fb05c5 0xd04209489f8c2a)) (q (w 0x22641a148a1912e 0x10a41b948a3874a 0x229e0978892914b 0x58a454c3950635) (w 0x12dc24f48ab81d2 0x22be1af84fa915b 0x133c25681d70b31 0x22ce15985529163)))) (q (q (q (w 0x22d626781b90959 0x22de2b782750aa5 0xc4a45cc3ef07c1 0xac19f46278c4e) (w 0x12ca45dc4ab095a 0x1db425948bd8676 0x131c2c8476d8956 0xcec3be84b2917f)) (q (w 0x23063a684f68efb 0x228a461c12f05cd 0x231e18d88c586e2 0xc4a464c12f0891) (w 0x121c2a843138c52 0x155c14b857e8c53 0x1d9c2c648cb8aa2 0x12940e684c48ecf))) (q (q (w 0x10a445048cd893e 0x234610c8204919f 0x14c2469c2190a69 0x196432948d5896a) (w 0x4fe09f84528ca7 0x13da32cc8910b5d 0x3a4156489191a6 0x196632c82e291af)) (q (w 0xe12210c4211141 0x236627984f1009e 0x1212460c37f1181 0x211c22348db883a) (w 0xfcc24248478b5e 0x237e19b841291bb 0x592470c4c70a61 0x3bc3f648e380c2)))))))) (q (q (q (q (q (q (q (w 0x1d3e23d874e8fdb 0xa3c8c5b50f21 0x171400145c38b86 0x16ee2dd80028b8b) (w 0xa2dec5bd0005 0x17940cc40038b7e 0x17962f381988b7f 0x6622f3c5e90331)) (q (w 0x17b40cc45e98bd6 0x85e2fc82168333 0x85a2d7c6b10b5d 0x188c2ea42178d06) (w 0x17ae34d865a8bab 0x16ea2f6c69b0be9 0x1a742f245bb8d3a 0x16f634985bc8bcb))) (q (q (w 0x189a2f3c6930bcd 0x19fc00145f58d26 0x17a633f85e88007 0x170a2fcc6570c7d) (w 0x195c18945c38cae 0x171631085c48627 0x20da310c47f1155 0x11fc357462388f6)) (q (w 0x18fe1c784f08c4f 0x18da32bc38f1085 0x137429b46378f9e 0x137629082210336) (w 0x1e5232dc1251139 0x3442a9467f856e 0xe5429a468387c2 0x1a6e28c83768d27)))) (q (q (q (w 0xb8a34ec5c30c15 0x185415646af823a 0x20de08f86208d63 0x155a353c3ef0d4d) (w 0x59244ec55307e2 0xe1a3efc3a10fbe 0xeac1d288ab8092 0x14dc110852091cb)) (q (w 0xd7c1d445218a62 0x23a62b688be91cf 0x58a314c3b90c51 0x131c43245df8bbe) (w 0x23b62e2864091d7 0x51a477c3b90aa9 0x47c419431f863e 0xf1e1e3885291e3))) (q (q (w 0x36c22387d10809 0x19a2429c3c1083e 0xc9424f84450ca6 0x18e41d048f386c6) (w 0x141a183aa91eb 0x228c1c388f78092 0x196c29e844691f3 0x874291453d8b46)) (q (w 0x13c447ec4fb11f7 0x24062e2867091ff 0x586192806102c1 0x142628485070ec1) (w 0x14f2481c3b9082d 0xc9424f453d824a 0x241e08f8446920b 0x1112484c6890c9d))))) (q (q (q (q (w 0x9420d487b90f6 0x21361b1884c9217 0x11c623884730635 0x19f2239c3b90889) (w 0x13fc2cf467d8b8e 0xc741dc8412921b 0x32c1f2490f888a 0xccc488c4190826)) (q (w 0xccc26484aa9227 0x245e06b8416922b 0x12aa48cc16f082d 0x124448a491b8666) (w 0x24761a98530922b 0x106248fc0f10831 0x124446549218666 0x101c00783a09247))) (q (q (w 0x12442784327864e 0x15c41e78550924b 0x249e2b985528ae3 0x13c2494c65d0915) (w 0x19c2495c50f06ea 0x169c298492d8b8e 0x24c61998412925f 0x12b2486c55b1219)) (q (w 0x2362499c4b306a6 0x24d62488925071e 0x104a49bc33d0831 0xd5c3cd4939923a) (w 0x24e628689391277 0x24f646c85490b55 0x100a239c35f08e5 0xc5c489493f864a)))) (q (q (q (w 0xc5426485209227 0x250e1dc85449283 0x12524a2c93b0909 0x14343cd88d90992) (w 0x118c22f831a928f 0x13ec1ca88fa88bf 0x3ec49b446389e2 0x252607d841891f7)) (q (w 0x12b4255802b0381 0xccc21684189297 0x166415c894a929b 0x14c215cc4ad1162) (w 0x143c278494f8a1e 0x254e269831a92a3 0x255621684230635 0x246a4abc4cd0955))) (q (q (w 0xd4445d491b899a 0x10dc18d48bb8956 0xfdc20a4437887e 0x256626388bf087f) (w 0x105618b84d30829 0x1652421c8431141 0xb442c9495b8afa 0x1a242a0495d8af2)) (q (w 0x115c3a5495f8d56 0x258e0ee853692c3 0x16444b2c4b50945 0x25a6168859492cf) (w 0x16624b5c2d30b31 0x143426a853303ba 0x25be25a879a92db 0x13c24b8c21904bd)))))) (q (q (q (q (q (w 0xd4c3d7497386be 0xf1e1de83c692eb 0x25a249fc3c1127d 0x22c44a549698ade) (w 0x25e61ee855692ef 0x58a15cc4910571 0x9dc2aa497b81b2 0x146c2d5497d8ade)) (q (w 0x1a0e341855092ff 0x1da24c0c3710749 0xbec29e476986be 0xe941a888a28a7b) (w 0x261610e82049307 0x1d5619c87550831 0x261e18b857706e5 0xdae30b863106d5))) (q (q (w 0x118a318c37d0749 0x7c08b498986f6 0x150a014c3430052 0x24424c5c56104ca) (w 0x13ea4c6c317065a 0x26461bf898f8e9a 0x25424c9c32f0749 0x156c2d1495186e2)) (q (w 0x12f40d484a0932b 0x265e07481668353 0x7024ccc31d093d 0x1a442b3499b8046) (w 0x16c1d543138626 0x1a461c788508acf 0x11224cec4b50961 0xc4a4cfc77f0ca6)))) (q (q (q (w 0xe92148c29107d6 0xdfc1d4431386a6 0xf6c07c84169343 0x26962b685509347) (w 0xa442cf49a7879e 0xe4429842918b4a 0x26ae263876b1353 0x105a4d6c4d30a41)) (q (w 0x131c15c49af87b6 0x231618a88c49363 0xeaa4d9c93b10a1 0x22ae19b876b1156) (w 0x13724dac0e90e9d 0x26a429044dd8722 0x137626e83769353 0x9ba4dbc50d0a69))) (q (q (w 0x13342c8426f8c12 0x7de0fb84ea8c13 0x22624dcc1bf1179 0xfb41f249bb86be) (w 0x106406588de937b 0xd5c3b648df866e 0xb642cc49bf8956 0xcbc4ab49c1899e)) (q (w 0x270e3f784ac92af 0xeaa4e2c2d50621 0xf0420243318662 0x247e217891e938f) (w 0x200a4e4c3c10805 0x1f4420448038eb6 0x1e9c17247d1888a 0x272e22b86988f4f))))) (q (q (q (q (w 0x23924e6c5390829 0x10e43d749cf86a2 0xd4449d88e493a3 0x169c2c849d3862a) (w 0x1ebc269853113ab 0x27662bc859493af 0x12124edc3f70635 0x173c17249dd93a2)) (q (w 0xc6c1ca853093bf 0x278e4e987ae93c3 0x15962b285630a11 0x1db24f2c125088d) (w 0x32c005476d8922 0xce420c49e7804e 0x27ae215841893d3 0x16924f6c49109f5))) (q (q (w 0x130428449ef85f6 0x4ac2e244c1897e 0x4b42e14509824e 0x11a418d49f18252) (w 0xfb42a849f388da 0x27d624883f587ea 0xf824fbc0870759 0xf043e949f987da)) (q (w 0x253c3a547d39392 0x13cc1c883849393 0x76c0e149fb89f6 0x249424888fc8387) (w 0x27f61ab831a91fb 0x27fe24889f51176 0x280613b856f0aa5 0x14d2314c62910d1)))) (q (q (q (w 0x4943fd4a03843e 0x47c23d81648ff7 0x1184197831a940b 0x282633284a0940f) (w 0x150a21fc43f0b21 0x198c2a04a0b84d6 0x28362ac85968cc7 0x279e20989e70831)) (q (w 0x1062507c2550a69 0x3240054a11937a 0x154414b82829427 0x14142d04a158aae) (w 0x28661a88340942f 0x155a42fc85f0835 0xa5c2ab4a1b87ae 0x203250ec3d70aa2))) (q (q (w 0xa0c2ab4a1f841e 0x2142510c3d7143a 0x76c0e04a239056 0x288a512c4ab0966) (w 0x2892511c4171046 0xe542914a278666 0x13ec4c284f09453 0x28ae19b84b2930b)) (q (w 0x1292516c3550229 0xccc18d4a2f863a 0x28ce19b8a249463 0x13da51ac26b0a89) (w 0x16fa51bc35f09fa 0x204c2a245ed8bda 0x28ee301822e9473 0xeaa51ec26b0555))))))) (q (q (q (q (q (q (w 0xd4c20c4a3f8816 0xa6416d4a4186ae 0x286214cc5951016 0x286620d8417004a) (w 0x290e01180250965 0xeaa522c3ef07c5 0x29262908a4786a6 0x292e13182f505c1)) (q (w 0xd0a526c32f0f5d 0xd441a14a4f86a6 0x294e437848494a3 0x68252ac4d30a61) (w 0xa4c17584f30a2a 0x295e2ca880b0f2a 0x13ec22689550d05 0x15ac2a8855305d6))) (q (q (w 0x1e544fe859294b3 0x34452b8a5913fb 0x295e2b585530aa2 0xa5427c82e90505) (w 0xba628985ab071e 0x68428a83030b55 0x165440587950526 0x13e41fa8a5689f3)) (q (w 0x154c2a880d105d2 0x14dc29142e98ad6 0x164c16d819b03ba 0x13cc21b831b06ae) (w 0xba44fe82eb1402 0xfd42a9855101a2 0x13cc1c884fa89f3 0x28061db86b693fb)))) (q (q (q (w 0x12cc26d4a578e0e 0x102c11c82410a6a 0xdd41bc8683040a 0x67c2c9839509e2) (w 0xbac1418795033a 0x34427c831513fa 0xfd61fa85530aa2 0x13e603180710d69)) (q (w 0x13e4370805f0d75 0x1aee03887f089f3 0x1b5252cc0e90809 0x296e38386e1023a) (w 0x289252ec51109e5 0x297e1c28005067e 0x297c1bf877d0015 0xc6c4d383d3060e))) (q (q (w 0x13ec4fe8a5d06e6 0xa4c0d0879503fa 0x3441fa880b0b2a 0x21823bec5530aa2) (w 0x1134341486181d2 0x42c2424a5f8aa2 0xc5c52f8a4105b6 0x1e540fe84fb0efa)) (q (w 0x202c2ca82930342 0x154406883f50b22 0x53c23a43f58aa6 0x20942d7477d890a) (w 0x1c4c03886de904b 0x29862f5848e94bf 0x298e2a9889d0f19 0x1c5a532c0890015))))) (q (q (q (q (w 0x20c5324a6786c6 0x2996499833e8107 0x1c52534c4910965 0x12b2535c719064a) (w 0xfdc2bd4a6d8922 0x29be28d8a0e8af7 0x29c60fd851509e5 0x14ca52bca570e1d)) (q (w 0x197c24645338a1a 0x1a642424a738b8e 0x217e1ed885e94eb 0x194253bc80b05b5) (w 0x23d6222831d11ea 0x16aa1e8c3d10635 0x122437d4a798ad6 0x29f6024884a94f7))) (q (q (w 0xd861b28361028d 0x27ea28fc3950a3d 0x156447741ff83fe 0xc5418b847491df) (w 0x147e28f85aa93f7 0x29fe20b88970201 0x2972540c21d0341 0x5ec2424a8383f6)) (q (w 0x2a1e25b852e950b 0x12524e1c4d71385 0x129c209454b8a96 0x2a2e12b85369513) (w 0x11224b1c9630b31 0x198c24f4a8d86c6 0x244400383408cc7 0x22cc1fa434187ca)))) (q (q (q (w 0x7cc27348b38922 0xd5c1a88756951f 0x2a4e26784ac9523 0x2a562a9827507e9) (w 0xc6a4bbc30712ed 0x81254bc50f0992 0xc6a54cc1bb060a 0xb0420c4a9b899a)) (q (w 0x12243b286ac953b 0x1f461e087d08ecb 0x27924cfc125133d 0xd4c4504a9f8782) (w 0xc545244aa18826 0x2a8e26a85369493 0x16624bdc17d12f5 0x13da552c41306a6))) (q (q (w 0x11b45294aa783d2 0x2aae22b8a749553 0x2322556c0710de9 0x16c44ca48c988f6) (w 0x20b62d9882c932b 0x271a52cc47f14b1 0x11e443849c788ee 0x241e23d890690e3)) (q (w 0x1e22471c48111c5 0x11e449f478988f6 0x23c60be88f0927f 0x2a924cbc47f132d) (w 0x11dc4294aa5885a 0x1d662da875890a7 0x21d241cc5b11071 0x11f4193487588f2)))))) (q (q (q (q (q (w 0x2a6654c82c2864f 0x23ca0b0c47d02c1 0x1404c48f388fa 0x10b44c64097812e) (w 0x24362da890c8133 0x251a426c4791099 0x11dc3e94947862a 0x1f4623b87d08fa7)) (q (w 0x263644e857f0aa5 0x502485c0211215 0x14da0a0c005000e 0x12242504aaf84b2) (w 0xac25481c29563 0x70e19284a28057 0x812254c65f091d 0x2ace27984f1009e))) (q (q (w 0x1f34492804f11a1 0x234043800a91a3 0x13cc4fe8522956b 0x2a7e54f8798956f) (w 0x112a532ca650965 0xd8c2754ab986c6 0x2af628d85349577 0x15a1adc35b0069)) (q (w 0x20405643998732 0x25fe2bd897e957f 0x15f2560c46d0d31 0x156c38043f187e2) (w 0xc4e18984da9587 0x162226dc23b0751 0xf5c2a84ac5896e 0x2b261eb8896958f)))) (q (q (q (w 0x16aa09fc381027d 0xebc315457b8af6 0x2b3620f89c69597 0x265235ac2510d69) (w 0x168a350c5b10d42 0x194c34f844711de 0x14da477c77f0eb6 0x3740844acf8996)) (q (w 0xab2084c2cd083e 0x13c4254ad184d6 0x624242404b8096 0x2b5608e86d695a7) (w 0x252a56bc1650f12 0x15ac2c94ad9898e 0x2b560978ad495b7 0x1b2256ec3630c45))) (q (q (w 0x172a364c0e901b2 0x4bc36745cb835a 0x47c36846cf824a 0x1b0c06d86f695bf) (w 0x1f3c43846c38d92 0x1bde0d687808d93 0x288a51dca3b0b5d 0xd5c3a14a2387ae)) (q (w 0xdf45504ae186a6 0x155425380c90016 0xfdc3538ac90e86 0x212c570831b0d22) (w 0x2b861eb882b1446 0x1ab23efc4810fbd 0x3a41574ae38b66 0x2b9e08e897a95cb))))) (q (q (q (q (w 0xac2574c1e9045d 0xa3c0cc4aeb84d2 0xb440804aed8396 0x2bbe004800505ae) (w 0x28d2238c82708e1 0x62c3d14a358782 0x2bce3a2871c95e3 0x155257ac4ff151d)) (q (w 0x32420b4af784fa 0x1e860c587a095f3 0x2ba3d3c7a70891 0x2ada57dc2250442) (w 0xe0427d4afd8416 0x2c0632e848c95ff 0x171a45ec1bd1179 0x1d72581c2cb0592))) (q (q (w 0x6b42504b0580b6 0x222e1be888a960f 0x139a584c07b0fed 0x4ac2db4b0b903a) (w 0x12440db8a92961b 0x277e4ef85ae836f 0x2a4e287837109ed 0x13da507c511141d)) (q (w 0x1e8a587c50f06ea 0x8f429b4b1182f6 0x155c44e83e09627 0x16942718448962b) (w 0x2c6607285b6962f 0x21c2265c4cb0a65 0x9141d545338c9a 0x2c760ca87ac9637)))) (q (q (q (w 0x250a2b4c3e90ad1 0x134c29b49438ab2 0xbde17b85be963f 0x2612562c5b51589) (w 0x25924c7c37b131e 0xd242624b21863a 0x128a591c4a1094a 0x13342cc47f98ff2)) (q (w 0x14d43f988a8964b 0x8d40af82b0964f 0x16fc0938b0c9653 0xbe40d581a5161b) (w 0x224c1708a4b1652 0x16bc2e786150c06 0x2cb6165880c9657 0x2c9a58cc0df1631))) (q (q (w 0x11b43a54b2f91ba 0x25842424b31890a 0x2cce3a5848492c3 0x14d2412c1f31049) (w 0x151a468c50d11a2 0xba22b4c5430ad2 0x15742a14b358922 0x2cde32e81990916)) (q (w 0x2ce603580650b85 0x1b8a59dc0d10505 0x2cbc24246e38d86 0x2c9e1f98b26965f) (w 0x128259ec17b13b9 0x624598496f92de 0x86411084f6967f 0x14dc28e89529683))))))))) (q (q (q (q (q (q (q (q (w 0x7cc170451d8a6a 0x2d0e03f83a892a7 0x1e6a5a2c4890a8d 0x9d44934b4783c2) (w 0x142a5a5c4911693 0x146c470467d8cfa 0x147e2bc851e969b 0x1224444882109d5)) (q (w 0x2d463388b22969f 0x2cc25a9c0710f11 0x9fc4bc4b558326 0x207e1b1881e92f3) (w 0x9ca5abc9470f5d 0x1882139c0bd0d3a 0x13da34ec0e91102 0xc9430645178a2e))) (q (q (w 0x2d6612e8aa29103 0x15362a6854f07e9 0x145a5adc4d90b31 0x297c3f8451783fa) (w 0x1b6a5aec6df0de2 0x20ec3634aad955a 0x1b0c06e86c09077 0x7f452e4b5f87f6)) (q (w 0x2d8e038816696c3 0xb5c2ca4b6581b6 0x15ac3414b678af2 0x1efe0d687be96d3) (w 0x2dae38980630d71 0x2812299c5331409 0x98432c4b6d8eee 0x2dc6263859896df)))) (q (q (q (w 0x1cc639880e90df1 0x50a5b9c5cd1409 0x6820a1c005000e 0xe2c1b64b75852e) (w 0x1966135865896ef 0x2de616b856f0b29 0x13a20e1c1ad0385 0x13fc3954b7b8ffa)) (q (w 0xf042a3472b8e52 0x87c55e4b7d84d6 0x154c0688794843f 0x4cc2e14b7f8aa2) (w 0x2e0628c88e08267 0xb3a098c1310265 0xb640d041338bba 0x1c140f988a6859f))) (q (q (w 0x230a13ec26104fa 0x56422345dd83e6 0x4620acc3c1138e 0x8640d048a786aa) (w 0x2ac25c1c1e11187 0x2db432a4b85835a 0x1ad635a86ea96db 0x1bae38781f30e79)) (q (w 0x1ace35b811d0d65 0x249235bca5b0bbd 0x1ada5c3c9ed043a 0x143455946b78d76) (w 0x2e2e03a83aa9713 0xa7a02ac0550159 0x80c27d4b8d844e 0x2e461268198971f))))) (q (q (q (q (w 0x1b5e43b874f0dad 0x12b25c9c4ff0d45 0x8c20f0c1b903c2 0xa2c30347938f26) (w 0x79e0f3835a972b 0x2bca1adc2250731 0xa8c5af4399844e 0x2a1e2da8a8695e7)) (q (w 0x21824bfc19f12fd 0x63c554486188fe 0x11f623e8b64831f 0x1aea23fc47f1105) (w 0xb454f44818902 0x56623b81588d77 0x147223bc4791519 0x11ec13e447984b6))) (q (q (w 0x242c0128a1084fb 0x147618e861c88f7 0x110230ec0db10ed 0x2812220c48511ba) (w 0x294a43bc05f02fe 0x273c220488388ae 0x1e3c5394441890a 0x1e3e27f8af50f22)) (q (w 0x2ada1d3c3a70881 0xc13744418446 0x9be2b1859e8007 0x22823c8c4db09ed) (w 0x273e1eb84570d32 0xc6a357c2fb0d5d 0x107448149319262 0x17c400081b49207)))) (q (q (q (w 0xa2c0e485e50c0e 0x177417282350422 0x1ec4000c1f30f16 0x4bc2eb85db0c32) (w 0x1b3c56a86e4836b 0x1c40da8b528393 0x17c61fb85548bcb 0x1c92303c0751341)) (q (w 0x2bfa392c707110e 0x2ae43894a118402 0x16e2529c71b0e2e 0x107448b4a73810e) (w 0x1d36027874c951b 0x1c6a54fc3c11689 0x2ade38c871f0eca 0x2ae638288870dbd))) (q (q (w 0x1a6c18d4b4581ae 0x206c10d897e8d37 0xe441bb421b9712 0xe4647283a5062a) (w 0xd561a88355022d 0x155a5afca6b0e25 0x1d2a067c0cd019e 0x1c23d4b6586de)) (q (w 0x2e5e18a87ae88f7 0x1dce19687730749 0xf4642083d11021 0x1d40d0825b00a9) (w 0x204604289a080ab 0xab246fc8df0015 0xdc434c49a181ae 0x2e643aa88de9733)))))) (q (q (q (q (q (w 0x1b8a5ccc76b06fe 0x740e046e395e6 0x12c41ae87ef047a 0x1bc200ec4c90a6e) (w 0xe3c45541c1860e 0xe3c23147ef8ed6 0x2bce19687ae9157 0xe3c5cdc39509e1)) (q (w 0x27ea5cec3f70636 0x2e7e0c8810b0bde 0x12124d7c0f7135d 0x5bc5204ba19232) (w 0xd740ef80309747 0x5c43ae4ba58a6e 0x2ea65188742974f 0x165440585fb0aa5))) (q (q (w 0x12b40ea8aa29757 0x233a551cad9098e 0x23a621488e9079e 0x45408c829b01a9) (w 0xa6e28688d88233 0xe0a56cc83b0de5 0x21cc23b4383871e 0x1c4c39185b1024a)) (q (w 0x1c1438b86d30e36 0x1bca439c02d0e42 0x1b7c52f87190dee 0x16cc3a046f7805a) (w 0x18435e47418b62 0x1af601688870fe2 0x1b94370884d0dd1 0xb435e87248dcb)))) (q (q (q (w 0xb409784468d7b 0x2eb63a7864d0e4b 0x1f541dc86bd0dc9 0x2904269841301ae) (w 0x64c43289f306a6 0xee45d646bd82f6 0x1cdc2098baf81ae 0x27cc1a98a410dde)) (q (w 0x1214432817b0d7a 0x1cde0c98a008d7b 0x238c37882590d71 0x1b3c36986df0ff6) (w 0x1b1c0be86de8ff7 0xbec3d34a018da6 0x1e9e1b1802d024a 0x13a423b82df1059))) (q (q (w 0x1d6c40e86530d3e 0x13fc2d98ae30efe 0x11dc38b4ae3805a 0x17f63c585fd0f9e) (w 0x23be0168b6f11dd 0x12441ca86a708e9 0x4944774b6f926a 0x1b4c0f987a691df)) (q (w 0x1bc438987170e36 0x1e9e5698723061e 0x13dc29a84d512e1 0xe541c7894f06ee) (w 0xfbc2428475031a 0xc3c4fd8b6f1142 0x1e9e3d38ad31763 0x5ec1ca87fb0a69))))) (q (q (q (q (w 0x21cc474848508ea 0x11dc32a87770b9e 0x1c4c16e86cf0e36 0x1c8c38b87a713f6) (w 0x68416883108ff7 0x152410c82390b2a 0x13c427b853509aa 0xe541c7894f06ee)) (q (w 0x2dbc45083ef08ea 0x1e9c16e89fb0ff6 0x1e2432688c88ff7 0x1af616e86bc90e7) (w 0x16440ee856f05b5 0x1f545508aa5163e 0x1845d687f10772 0x1b1c35c86f301b2))) (q (q (w 0x6440bd89150dbe 0xc2c4f984850326 0x142474c717005a 0x2474005855709da) (w 0x208c2098897057a 0x2324392835f0772 0x1b7c5a985d70f9e 0xc4404b87171346)) (q (w 0x5ec16e88e90de2 0x27cc24281510326 0x11a43be87130e46 0x1fec23687a70d7a) (w 0xaf62b788be82a3 0x8d235ec64d08ed 0x180601681ad0c02 0x1a4a1bbc39506ed)))) (q (q (q (w 0x25aa3d3c38f1682 0xd8c57147fb89aa 0x544389871d0e36 0xbec47748978e2e) (w 0x23be0a8871c91d3 0x1d044b5c8e90da5 0x29840d44ad382a2 0xd142b2861714c3)) (q (w 0x24d4379871913e6 0x168c27e85070ac6 0x1f1427085390b4a 0xb435586651112) (w 0x248c23988fc8a0f 0x229c48f4473805a 0x3c61628ad901e2 0x18ac30b8a610b8d))) (q (q (w 0x3c4401858907d6 0x11cc38c84b7075e 0xbe437989f3068a 0x138429c850705ea) (w 0x22243e788970e26 0x1aac332875b0d2a 0x11a447781510e82 0xb4569818908da)) (q (w 0x121c45640f1861a 0xee420988cb063a 0x1b7c23987250e32 0x2b4c234846d01e2) (w 0x22243e7889711de 0x5443a086ab0cca 0x3c638b8721005a 0x11a42368a9b0b21))))))) (q (q (q (q (q (q (w 0xebe0bd8b3085eb 0xee420b80d71572 0x1b4c59f86df0e4a 0xb7444487cf11d2) (w 0x19fa078c0f1005a 0x2a942ab83eb8192 0x16cc38e4473882e 0x3c60a880f10a0f)) (q (w 0x5462c884a70aa1 0x3c639180f10e2d 0x25aa2b1c1930909 0x3c438b84290faa) (w 0x207a078c0f11582 0xd8c434456589fe 0x3c607887228b8f 0x5bc20c83330f5d))) (q (q (w 0x279436c462b890a 0x285233fc02d109a 0x3f64d7841701fa 0xb444487cf0cfd) (w 0x3f41dc87170cff 0xb74389862b0926 0x723a0c0f108de 0x132419984b1153a)) (q (w 0x105c06b86d6903f 0x19fc23b83b90dd2 0x173444487cf0d9e 0x1c4c38b802d0efe) (w 0x3c42378741150a 0x13ac24e82348cff 0x20740f983630742 0x194438d86030c72)))) (q (q (q (w 0x1ae44f280630caa 0xb437887190da6 0x12741dc80fc893b 0x1214315818d0926) (w 0x3f616e846f061e 0x2a82315c7dd0e39 0x1c6a3a0ca41175e 0x1af63788b530d7a)) (q (w 0x2c3eec3350cc1 0x8fc2a8805107b6 0x1640cb85a70472 0x29bc55785310a6e) (w 0x1b3c24987410d7a 0x207c0bd81450dbe 0x1c5c315848501fa 0x11bc3d7867f0e26))) (q (q (w 0xe0c16e80f108d6 0x166016875a80a3 0x289a07ec84d0e35 0x15c4187831b061a) (w 0x24d424888fb072a 0x25145d1879a8707 0xee43a387e68cff 0x1c7437989e5035a)) (q (w 0xb438c87210da6 0x1aac33288890f9e 0x1bc433f830d005a 0x11ac233830f0636) (w 0xe0e07880510706 0xe0c315867f0f5d 0x105a1c1c05101e2 0x1f3c22383b9168a))))) (q (q (q (q (w 0xb436782dd1112 0x13243a0467f8706 0x18ac36f879b0f5e 0x14407883830cfe) (w 0xe0c23780f08707 0x2eaa1c1ca850e2e 0x27745cf8553056e 0x1ebc2668a410926)) (q (w 0x19fe2b585910bde 0x22ca35ec0f10706 0x2eb436f47418ad6 0x35c0bd816f0e2e) (w 0x16443d78a4113ba 0x1d0455083b90ad6 0x15ac2c885ef0d7a 0x28921c1c0f10706))) (q (q (w 0xccc4998419004e 0x24e418d46bd8922 0x1eba3a3c50d127a 0x3c41c1875b884e) (w 0x1bcc06c8b5c81e3 0x1c8a1c1c02d0dbe 0xe0c36347d58faa 0x1b7c36488888707)) (q (w 0xb4389871b0da6 0x1c1418487d50d93 0x219c389486981e2 0x20842ac8628912f) (w 0xd8c4448b93109a 0xddc34c88428c53 0x213607887049087 0x1082453c42b0909)))) (q (q (q (w 0x63444b442187de 0xe0e3ea83829167 0x13e41cc8aa70461 0x16bc3018383032a) (w 0xe3c3e4817b0faa 0x22cc182802d072a 0xe541c787c90de2 0x1084426884308ea)) (q (w 0xe0e4fd886916de 0x1c7438c8ad91005 0x1f2601687d50e42 0x1f221c1c3830909) (w 0xe0c20e842b060a 0x21a45b7884d1086 0x18a21c1c71713f6 0x2db44834629805a))) (q (q (w 0xd8c03183a08f93 0xb4389871b0d72 0x1b7c52f87c890d3 0xee40bd83090da6) (w 0x1c1418386f10e2e 0x23ac467848501e2 0x1f261c189fb0852 0x1b5636a89070dc1)) (q (w 0xd8c36c89070dd1 0x1b5601684450daa 0x295a36cc3070e09 0x14ca459c18d0612) (w 0x1b4c38d86df14be 0x1b6437888b30e26 0x1c5c0bd87c901e2 0x1f261c18429090a)))))) (q (q (q (q (q (w 0x1b7c52f811f0f25 0x1c5c3c9c02d0da6 0x7a412482390de2 0x195c5d884f70d26) (w 0x5ec23a8395119e 0x1f245b78421090a 0x22ce1c1842913f6 0x297c38c86010de5)) (q (w 0x22cc3bd837291df 0x108432b8475072a 0x10a43e48b6f119e 0xc6a1c1c9fb0706) (w 0x1dee234846d1282 0x24da3e4caf914fd 0xfbc2f848b381e6 0x10641dc88f48be3))) (q (q (w 0xe0a467c02d082e 0x3f4389477b8ef6 0x124c46583b90faa 0x3f63bd84930d4e) (w 0x3f423689ad13e5 0x1c7207ec7170706 0x1f54391871b0c52 0x27ca314c0fd0e26)) (q (w 0xbd449885491236 0xbd6234846d0852 0x152638b83830c52 0x1c5a3bdcac10909) (w 0xadc52046298c52 0x154c2ca85910f2a 0x192c34f859f0ab2 0x11cc1dc83db088a)))) (q (q (q (w 0x16cc016842913e6 0x1c44387836309fe 0xade24987070e1a 0x98416289a11481) (w 0x1e942a985950b22 0x1bd435186ab0ab2 0x1cac2838305005a 0x2d8a239c4930e5e)) (q (w 0x233c3bb80d7150a 0x1b9422280710caa 0x644598459f805a 0x167c1dc85570f92) (w 0x1bc4184871b06c6 0x27cc2398493060e 0x18a407882b70852 0x11ce1c180fd0a92))) (q (q (w 0x11cc283c5070e45 0x3c431482b7060a 0x1c5c1c180fd0a92 0xade183884c81fb) (w 0xee42a788af0889 0x11ce01682ef0f92 0x11cc2a4c1e911dd 0x64401688890f9e)) (q (w 0x1df437887d502a6 0x27cc18486bd090a 0x213407e83051582 0xe0c2368469056e) (w 0x64c2888800856f 0x121452a8b1f0b32 0x1524177447389a6 0x2cc42838153029e))))) (q (q (q (q (w 0x11cc59f86f105ea 0x2134183842913e6 0x2cc20a7c38301fa 0x153441187c9173e) (w 0x10a44f98b3f029e 0x53e1c180fd056e 0x2cc20a9c30b08e5 0x1c1c0a9870f0e6e)) (q (w 0x53c1c180fd13e6 0xc1407882b70852 0x92457440f1829e 0xe3c1ca869309ee) (w 0x53e1fb837281fb 0x28220a9c0f10e2d 0x14c42ff8487096a 0xe3c1ca80fd09e2))) (q (q (w 0xade54886bc81fb 0xbd63d7875b103d 0x2d8a1c1c02d0d55 0x1c5a239c02d0f6e) (w 0x21a22a4c3090d92 0x184c31c8653121e 0x233c06b82af0c22 0x1ae41b181ad00c6)) (q (w 0x20ec016871b0e32 0x1c6a2cfc7a1031a 0x1c4299c6d30a66 0x1c4c38b859f0dbe) (w 0x1ebc242817b0de2 0x213418382f50eb6 0x152217ac6f302a6 0xbd642682f50c56)))) (q (q (q (w 0xc6a2a4c18d0909 0x15c42358307056e 0xade42681530922 0xc0c3cd84d70341) (w 0x11ac42187470602 0x11ca2cfc15308ce 0x20ec36386df01b2 0x6b4433888d0a92)) (q (w 0x1bc438987190eb6 0xadc426859f060e 0xbd6379815305ea 0x54c239c75b0909) (w 0x54c23782f502f6 0x167e016884685eb 0x54c17a84290cfd 0x13b40a182ee8b67))) (q (q (w 0xa640b78a790202 0xf6c2a689dd173e 0x1ebc2c88aa11482 0xadc2b5884d0852) (w 0x54c17a85b305d2 0x21320a9c15308de 0xd020a9c153060a 0xa660a988a10842)) (q (w 0x59a0b1c02d02c5 0xb42014167805a 0x5960168164856f 0x11220b4c02d02d1) (w 0xb422342f5805a 0x100e01684448683 0x1022203c02d080d 0xb42024409805a)))))))) (q (q (q (q (q (q (q (w 0x1086016844a880b 0x1fc21d0c02d0741 0xb43c04445805a 0x11260168838888f) (w 0x1a92225c02d1129 0xb42d744ed805a 0x16be01688888a9b 0x1ab22d9c02d0efd)) (q (w 0xb443d45ff805a 0x18a601688928c27 0x14f22efc02d0bbd 0xb433a453d805a) (w 0x19d6016899e8c97 0x1d9233fc02d13c9 0xb44af46a5805a 0x1ab601687588d57))) (q (q (w 0x1a8a35ec02d12f5 0xb456b46a3805a 0x1a8601686a08d93 0x2c5a372c02d15cd) (w 0xb441246f5805a 0x1c3e0168b2a8e1b 0x28ea388c02d169d 0xb43df472b805a)) (q (w 0x1d1e0168b5c8e6f 0x19623acc02d13bd 0xb44014659805a 0x1b5e01686d68ecb) (w 0x1d9a30ec02d0c39 0xb435b4767805a 0x1df60168ab68d6f 0x1eea3bfc02d14a5)))) (q (q (q (w 0xb44434781805a 0x1ede5b985b2805b 0x58a3ddc30b0de1 0xbd406b86550eee) (w 0x1efe1af838f108a 0xa623c0c0db0f01 0x191c203429990b2 0x1b0c37186da8f93)) (q (w 0x10a45b289828dc7 0x200e18481968fe3 0x1b4a3cac2b30f29 0x1f04203481f8312) (w 0x6823e0c0dd035a 0x682412c6830ade 0x16442cc856f03ba 0x2c7c52a84d30442))) (q (q (w 0x20e6288889083bb 0x36c37982d50d8d 0x21c4369484381d2 0x211e36f87130e36) (w 0x95431c88690de1 0x211c412865108f2 0x1c6419287170926 0x22a2423c7150e26)) (q (w 0x21362c885310ada 0xacc33586b10de5 0x127c162884304c2 0xfbc24385950aaa) (w 0x1bc2335c6a70ada 0x13dc0f482390f26 0xe3c3498249108e 0xc94335831b072a))))) (q (q (q (q (w 0x5ec38a87170e26 0x1b7c38c871f13e6 0x1bcc02d88608d63 0xb1413082b30756) (w 0x19ac2ca8555063a 0xe3c32b84750ada 0x1c5436f86b11146 0x12d44f9848502f6)) (q (w 0x2134263871909aa 0x17ec2aa466b8e3e 0x17ee2b683ef0b2a 0x70c334863b10d1) (w 0x3f44518713064a 0x6b42fd831b071e 0xc3418786f30de2 0x1c64335818d0316))) (q (q (w 0x213425a84d5098e 0x121438a87170e3e 0x1c1417d895281fb 0x17ee391871b0da6) (w 0x3f638f81dd01f9 0xc340f48a010f25 0x4942fe871b09ee 0x1f0437983050e0a)) (q (w 0x1c4c19286c70e2e 0x5222fec6d30e32 0x6c4fc817912fa 0x68401a8005000e) (w 0x2dac52f84790156 0x107438a85fd00b6 0x23843488983072e 0x14c426a8b270492)))) (q (q (q (w 0x120c21c89f3087a 0x1d2c1ca871f0866 0x36c0b0401b81fa 0x60c18786df023e) (w 0x6c37882590d72 0x107438a87170da6 0x260c3898b270e32 0x1a444f9843d0d8e)) (q (w 0x1d2c1ca88e10872 0xcb45d2401b81fa 0x27cc0c9819109a6 0x195c20940fd8852) (w 0x47c3df4161874a 0x3bc00544838dbe 0x17f63a98087032e 0x3d40058075032d))) (q (q (w 0x1bc40d686f31346 0x128c1dc84170bfa 0x17643e786650682 0x1b7c08f8a050bae) (w 0x3d602d86d302f6 0xea407a89af0f8d 0x3d63aa839b090a 0xe3c422816f0905)) (q (w 0xc7438c86d301ea 0x213425a84c702c2 0x1d540bd80fd13f6 0x6c21480f1090a) (w 0x102200dc7170e3e 0x641ae40f18f72 0x10e40ee40f5804a 0x6e38f801b10b2)))))) (q (q (q (q (q (w 0x11ac3d7874b03b9 0x5be38f801b01fb 0xd020eec41510b1 0x1d3c56f44838f9e) (w 0x1a4c23a45fd82c6 0x1a4e03081668cd7 0x1bc223dc02108f5 0xa741f846b1861e)) (q (w 0xb6a3c9c8bf16e2 0x3e43f547b9853a 0x1f0607f89e88f7f 0x8ba3f5c11d02c9) (w 0x72c50f48478396 0x8c405b803f002a 0x180c0b381650466 0x21b2426c28d0eee))) (q (q (w 0x70a110c8e10442 0x17342d94861896a 0x18a243dc16910e3 0x1e94572488783e6) (w 0xd4440448898bb2 0x1d2612887489123 0x1b1a449c9c70e2d 0x156c39148958302)) (q (w 0x21d624388749143 0x5a2457c3c10b3d 0xf0421048cb81e2 0x23d6244873e919f) (w 0x23ca487c64d0841 0x272445f48f38912 0xf0420148bf898e 0x24fc32187cf123f)))) (q (q (q (w 0x10cc46387131263 0x131c38c841d0872 0x6c22b87171392 0x10a438a874b0a0e) (w 0x131c24a89730faa 0x6c29c89c90a1e 0x24de28387d50e96 0x271c49cc0dd0fc9)) (q (w 0x1c5421e86c7083a 0x1f54283801b0852 0x1c4c47588a2927b 0x1f3c201835f06c6) (w 0x1c6c21c893d0c86 0x10a438a83c1126e 0x24de3ea85070036 0x1ddc478846d0da5))) (q (q (w 0x1b7c06d89c70c92 0x1c5420e801b126e 0x1d2c21e86c70852 0x10e442d85070faa) (w 0x8ec4b849378faa 0xdec3ae84fb0152 0x14e449b843e8477 0x24f63ea85070036)) (q (w 0x1b1c18e80db0fa1 0x2a40ca86df0756 0x1c5c242801b031a 0x1f5449e84d310b2) (w 0xa249fc9370a0e 0x121436f81971086 0xe3c18d83f913e6 0x216438b831d0fa2))))) (q (q (q (q (w 0x24f426988a306be 0x6c29c89590e2a 0x210e28387d5126e 0x223c49cc9390d8d) (w 0x1c5c18e87d11086 0x2564451885906be 0x134c49b801b0a72 0x141c3ea8715127a)) (q (w 0x97c4b88a5c9087 0x24dc4ac8495011e 0x1f54283801b0a72 0x1bcc18286d0928b) (w 0x1b264cb86c9140a 0xeac02d89450dbe 0x12140bd893f1086 0x23dc1c389f309aa))) (q (q (w 0x100c32a8777071e 0x14e44ac88a306be 0x216438b801b0782 0x1f5438a893d09a6) (w 0x1c5a49fc9370a0e 0x5c436f46c98d92 0x12140bd805b0d92 0x24f4269885913e6)) (q (w 0x1b2649b85070faa 0x293c421801f0159 0x14d41ad86c90756 0x100c32a8777127e) (w 0x1c5c1af88f70782 0x134c4f988591146 0x6c29c8959127a 0x1c5449b87d50a0e)))) (q (q (q (w 0xd6e1c78384803f 0x3a4363818b0dbd 0x12545cd46c981ba 0x6c29c893712b2) (w 0x1b1a421c7d50a0e 0x102408286f31136 0x173c322814b0cce 0x1f4c32a864f0baa)) (q (w 0x1b4c092867f05f6 0x6c1e089370e46 0x41638b87d50a0e 0x6343018b6b0469) (w 0x20dc20486df0c92 0x12140bd81ad0d92 0x14e44ac8719064a 0xf0400f8713126e))) (q (q (w 0x1f54283801b0e2a 0x102432487770da6 0x7a418286f30d92 0x1c140ff84fb0de2) (w 0x210c18d83f7020a 0x1254242817b06b6 0x14e44ac8719064a 0x24dc4fd801f0e26)) (q (w 0x6c38a87170782 0x28d20a5c7d50a0e 0x2e3c38281050ab2 0x10241af86431026) (w 0xf040bd86c90fa2 0x1f54283801b0e2e 0x1c145ce810483ff 0x52c0ff86f3060a))))))) (q (q (q (q (q (q (w 0x1254242817b13f6 0x14e44ac8719064a 0x1f5428389370036 0x77438a801f0e26) (w 0x141c49b801b0a72 0x10544f941058faa 0x24dc00d8539020a 0x1c6a082c7d50a0e)) (q (w 0x216438b83c111e6 0x1c5443284b509a6 0x256438c801f0e26 0x141c49b801b0a72) (w 0x246200fc1050faa 0x24dc00f848507de 0xa643aa800a820b 0x6c29c841512b2))) (q (q (w 0x7c3ea89370a0e 0x1efc16880550297 0x584435843f09aa 0x4140cb89590532) (w 0x12141f784170216 0x10544f983f70b2a 0x24dc00d8539003e 0x2afa02ac5070faa)) (q (w 0x2bbc378805704b2 0x1bcc16d85cb033e 0x21ac082819700aa 0x165406b810b058a) (w 0xc641f783f7082e 0x12d438c89f3090a 0x58418e843f09aa 0x7c20a89590532)))) (q (q (q (w 0x141c3ea801b0a72 0x23c0cb4055926e 0x2a40cf82d71002 0x223c12a809080af) (w 0x2a402b82db0342 0x23c3f0819680af 0x15f4150819f04be 0x65a047c0a90b2a)) (q (w 0x15c082c2d5061a 0x2a4019814b011e 0x19ac18d838f0752 0x12144f9885900aa) (w 0x13544ac82990eaa 0x14e400f8415087e 0x141c3ea89370036 0x67c085895a8067))) (q (q (w 0xf940cb825f082e 0xcc0048085010e 0x19ac1c783a90152 0xa6426a80550636) (w 0x27cc4ac8859087e 0x24dc00f8415090a 0x141c3ea801b0a72 0xe94024800a8037)) (q (w 0x106406587550756 0x6c00fcaf30826 0x1c12019c01b0eb6 0x16ac2a582ef10e6) (w 0x97c0a1881b043e 0x8fc36f809112e2 0xd7c02d804902e2 0xe941d5839109ae))))) (q (q (q (q (w 0x247441385350a62 0x12140bd87af08de 0x6c31584590e2e 0x15e341871e80ab) (w 0xadc2c2849f0912 0x194432787630c8a 0x1c8438c86d30cfe 0x1c5c233846f0e36)) (q (w 0x23941978493063a 0x6c3d7846b08b2 0xf0402b408f8e2a 0x23c38b84930e2a) (w 0x1164472832f08ce 0x23e00d87af08d6 0x17c0d680e9088d 0xc1c18286f10de6))) (q (q (w 0x1ae438c83090dbe 0xcc04787050e2a 0xcbc2d3848502f6 0x23941a985370492) (w 0x11ac22c80550a1a 0x156315801b0f5e 0x1d341c384db040d 0x42e00d846b0432)) (q (w 0x1d341048307040d 0xe1c45141438432 0x14dc3a6851909a6 0x65a0a5c86d0a6a) (w 0x164402a416185b2 0x7fe1e0879883bb 0x6c2cd82078e2a 0x102400a8900847f)))) (q (q (q (w 0x1d8c32384a5119a 0x192c345868d06d2 0x1cf439c84890a82 0x2c2a150c7330e6a) (w 0x1504331868b0a4e 0xa8438d87190912 0x1c7c0ee8559047e 0x2c1a280b50fb6)) (q (w 0xc7444c88a3149e 0x16043a688e5070e 0x50c0a5846b03d2 0x2d600d803300aa) (w 0x2d40a1ca4d11c9 0x1e5a05ac01b08d6 0x13640d081170b1e 0x8400c8b6701aa))) (q (q (w 0xa7c0cb800701ea 0x6c1d5824302e2 0x27140cb40d580aa 0x62c18682da81eb) (w 0x3d60cd81fd01ea 0x68410282d91005 0x5840d040f581ea 0x15e407a81fb061e)) (q (w 0x3541a985910b32 0x12143a680550f5e 0x2d400d846708de 0xc6c47088c4816b) (w 0x134c47c40d594aa 0x14d443685370a32 0x275c02a40f5936e 0x25d447241178036)))))) (q (q (q (q (q (w 0x6c23580550b32 0x1ebc59284948297 0x2d40a5851509e6 0x2d600d80550bde) (w 0x2d40d08b5b0f5d 0x1544ec801b00aa 0x18542e940b58036 0x102442b86490de2)) (q (w 0x1f4438c823f06be 0x37418e832f0e3e 0x65c363835d0fb6 0x15416c81e303ca) (w 0x2d4162846f090a 0x1ebc38b80330e2a 0x16c523414b8036 0x18443d882330b22))) (q (q (w 0x1bc43a281ad055e 0xb1402a8719061e 0x6c3d7871d016a 0x37430486f3022e) (w 0x15e416b81970d8e 0x154379814b0342 0x1c5405a846f090a 0x45e00d87af0066)) (q (w 0x45c16882d30341 0x15208bc0b500aa 0x11bc05a8485020a 0x1e7c38f41058036) (w 0xd041dc82070297 0x175c34e87cf04c2 0x62c36f8837023e 0x1b4c08286f305b6)))) (q (q (q (w 0xcc2cd87150e2e 0x5ec00d846f00aa 0x67c05a82c5090a 0x20da02ac1170336) (w 0x6a05ac11f121e 0x15602a810588b2 0x274a08bc4390c55 0x15400d8117020a)) (q (w 0x1543d7801a80ab 0x4bc40f86de80ab 0x209c4284161824a 0x247405483aa83bb) (w 0x23c38241e38a6a 0x11ac472832d0b4e 0x274c24281e30a1a 0x6c22c80550f5e))) (q (q (w 0x1b0c3e88716811f 0x23c0b786df12ba 0xc742a4888d0e2a 0x6841d4835f065a) (w 0xd4c29b825d0152 0x146c235850d11ca 0x11644e9848503c6 0x23e00d80550f5e)) (q (w 0x1c5c38f87d10e29 0xbbc18282770dc6 0xd7c02681a1011e 0x42c12e80a90752) (w 0xc7419683530a6e 0x146c28685a911ca 0x1214446854903c6 0x116402a87af13a6))))) (q (q (q (q (w 0x29da026c01b08d6 0x15ac2f7897d15ee 0xd041dc823f0e3e 0x1c5441985d70f9e) (w 0x1b1c38b862b0036 0x202c2668312811f 0xd7c38f856b0fb6 0x1c145d68623047e)) (q (w 0xcc38a808f01b6 0x5ec36386df023e 0x45c4ee888d0a92 0x18ac18d86d30e2e) (w 0x119c235846f009a 0xce02a801b08b2 0x374379404d8e26 0xd5c45d40558d8e))) (q (q (w 0x24c2085c31b0d32 0x1c5422c871706c6 0x107400d86990e32 0x5be38d80330e26) (w 0x26cc0b784970215 0xfcc019801b08d6 0x1a1436f416f8e3e 0x8cc117807103e6)) (q (w 0x139437886770c06 0x121c12481a3047a 0x42c3f984b109fa 0xd441ab83f303ba) (w 0x1c6c22c871706c6 0x6c3d7893b08d6 0x1a0a085c0330e26 0xd5c0858493125e)))) (q (q (q (w 0x1ebc22c875b1276 0x42e00d83f302de 0x18ac08b84330f55 0x190a085c01b0216) (w 0x47c1e089c70906 0x28045af8780822f 0xcc44684cd0d8e 0x11bc1fd81570c56)) (q (w 0x1f6c3d7801b0216 0x1b4c08f81170e3e 0x18ac085801b08de 0x1ae208bc71d109e) (w 0x36c3638849111a 0x1c6208bc10b022e 0x14b43a08487093e 0x1c6c38f85ef16d2))) (q (w 0x1c9456e86bb07fa 0x176438287cf0cca 0x36c478808f0bae 0x119c44686c71402) (w 0x55c38e862b0b36 0x47c08b83fb0886 0x6c085846f0da6 0x8f90ce)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3501628076212217737214886696519013108675723278),(1,17531416866987303042629638),(13,2064513),(14,8892371093802672767158),(15,139102718189775),(20,569517707961641409315949715604),(21,128106460790951),(22,4722776342873476685846),(25,1695873),(37,1094495120404078731),(38,1056846),(40,614091710363148335048851832891),(42,100065759387671),(43,9003029041347177382002),(44,3383424),(65,96217938935951),(71,8855018169766133751839),(75,927837191354318991),(76,9187568539678377894089),(79,1914056233065988110),(90,225331384312115152915699851293),(103,133605830647955),(106,75264524664632913168072911),(120,1292580927314640918),(122,76473745654661373983580336),(126,139104933011697),(130,1794177),(132,38690090808156164995727385),(133,1777793),(140,534854175943384603354314457224),(152,1824007880823758854),(153,4427475311459307946008),(157,120407194820742),(159,1058466323049701515),(160,837756402579759239),(161,9335106470618062250188),(162,981886983952629915),(163,27506272503542194532073478),(165,1139547609016713330),(167,9187559539076260077768),(168,75264635376620353927921863),(169,133605294268622),(170,12684796050),(172,856757874586221213928269291551),(176,88516793425947),(177,1288047087694594070),(178,1288047087694594062),(179,1288047087694561294),(180,1288046537603203086),(199,10537345169),(204,222104838832168),(212,13208413748962376736809),(218,47688366808428672603897123629693132814),(219,9187573052624927580329),(224,1531950),(225,108202698242195238399959087),(226,102261762416683),(228,981871590654828571),(236,128650578813027),(240,1040455771018895529),(243,128103306305670),(251,13355924648406880313355),(255,68177439154259),(267,128452353101016640017219596),(269,626472622208528154501192302766),(271,139104395698349),(272,136905372786861),(285,71032730817082910458577057),(311,14020102025499160445013),(313,34456525915544701768908806),(318,601694174053453080856019460127),(328,7707632599821051413454918787891272),(332,1035946675981107400),(333,76473450479738995181469900),(335,7637843854910089724038),(347,1540279456911474758),(348,75264598447103960252350638),(350,9187573055923462799541),(359,1121498024121827481),(372,9335174031210683580598),(378,190221619118106),(379,14314948153214964662301),(399,225331384349031170608744972294),(403,103375480398456633684475911),(408,113812943519879),(416,190221619183642),(426,7416487435122425118868),(432,27506272503543844001349638),(437,32039633624114613744893962),(441,9187577558973267247304),(443,1117025214175748296),(449,3440768),(456,74962293200719308108980422),(460,131951059410991),(464,1504245711217672206),(467,74962034874235885305725080),(471,16711393313),(483,34759974995184208725999622),(488,968387733029568659),(501,102266997989527),(504,1135041812513841332),(506,9187577560622870315190),(513,190221619183690),(514,1540279456911474710),(515,1540279456911376406),(516,1540278906820018198),(519,1914089222441615402),(528,1558295504352788506),(535,119311441690777),(539,136903761952921),(543,1135044011537268952),(544,76171182140359338062487722),(546,576478346570022926),(548,563016481593032760),(549,576491542320398358),(551,128658296430691),(552,968389382498336903),(558,16980336840),(559,14698479773),(561,1135039063265132746),(568,1139543212715466909),(569,16980304032),(571,1558304301049831450),(572,1121528812594897041),(573,1089990971020664967),(574,86441406191725022686732313),(575,26599578080272879938953242),(576,4722722293080878473238),(590,4746653352266591340085856501882939),(596,224308023345251),(599,1044962122311188519),(608,37783396483989687744757812),(613,9335137998015349260457),(622,76171477306278366437531848),(630,576527280542253112),(634,8670987641972487217325),(636,927828394320977935),(644,1842004685268148230),(651,1058458625931436205),(654,1058466322848006215),(655,76473745650166568704188588),(656,1135039612953886924),(665,70727916241477803048165390),(670,7708172398800220013494626989596701),(676,14496817297),(678,3539072),(689,14496800913),(690,896306371543924372040243961903),(691,13893156879),(692,921139219441970303187357696050),(696,1139544311555875029),(701,9335169527061367193780),(719,70374851756058),(726,14496817303),(727,3408000),(729,3506304),(731,213856219643910),(732,120410415939723),(733,216055242899462),(734,218254266155014),(735,213308745809960),(736,34456525915544702910005266),(737,222652312666118),(738,224851335921670),(739,109412398870107956041179215),(740,13893214406),(741,31435871654542306642878486),(742,3514655),(743,3547451),(744,977398780709625990),(746,3547421),(750,94904624852840169098043423),(751,576478346570055702),(754,18943669410329915909079727572120764447),(755,218256548134952),(756,220455571390504),(757,3187043),(758,164380478373928),(759,1139547611231617208),(760,16309199026),(762,218258695880776),(764,3318099),(765,94909975052706117683920943),(766,86445058993852977741291542),(767,3473536),(768,4722830383870988599310),(769,3547439),(771,129206508986507),(774,13208332681418425950255),(775,129207784136843),(777,4280162592939940921418),(778,3547447),(779,213310893555784),(780,3416379),(782,86441406101644783734988825),(784,10551929453568162258970),(786,1094495120471548054),(787,4722762847470307696671),(788,576493191252230170),(789,16644964481),(792,120410416398475),(795,2842959),(796,3481935),(797,3514703),(798,3187027),(799,129758144512205),(802,3449175),(803,3514711),(806,2842911),(809,3514715),(811,14161633480),(812,4722884429816101527578),(813,11585118278274758623261),(816,968386083359498375),(818,3449191),(819,11585073225236054728730),(821,9298244500520806252700),(825,16175136817),(826,576510785049026589),(830,37480832969660159670714408),(833,9003105606939157643476),(834,1302586),(835,9298275992726473170974),(836,3449203),(840,14564286664),(841,10551893412126692392977),(843,3449209),(844,14564384972),(845,9335169526511208923336),(848,68727597850684),(849,70377133736044),(850,4722884455657577693222),(851,16309305557),(852,75264635254998422695338130),(853,576524531696156754),(854,544999334170386520),(855,11585118260681968443421),(856,1302574),(857,6862891436128740794384),(858,8855148803289835233310),(859,4178636939805184104210838994542614),(862,10551785325185745502233),(871,711654509138894875),(874,104580717400720314808885330),(875,86446239585456102966550550),(876,1433658),(881,963870386419859479),(882,10551803352778528759833),(885,8855491099955487432747),(890,7708172342585058639871938595741722),(891,569514684466311517818929283094),(902,4722848401019082522671),(903,316950431165883833704062992415),(904,4722884455657577725994),(917,576487143736950822),(920,8043744286519219970071),(923,4722830383871055749134),(929,1094495120471548102),(931,7600842271573506523158),(932,11142342353119804121105),(933,16711885004),(934,13892935819),(935,10551947470165694996502),(936,6420237140058287759494),(937,113813010899089),(938,118761685901447),(939,1094503917638443206),(940,576493741612023834),(942,129207314800782),(943,13893189647),(944,3099395317540793450536),(945,3481959),(946,4722911480553876947000),(947,576527279736946744),(948,13892149319),(949,127008023109834),(950,74962367014719950362837190),(951,119311240364231),(952,3023207),(953,118211393167499),(954,129206509478030),(955,3547423),(956,11142297321521979711530),(957,14429716637),(958,8929278100440655380518),(959,12766200861180406939674),(961,13892698183),(962,13892116495),(963,133605831172309),(964,10551947470165694996494),(965,11142315338119512449038),(966,1135043461982617785),(967,4237642543515028428393852329292736487647207468),(968,8707921662516351344815),(969,76171514204273961841918163),(970,102266997989522),(971,139104596893867),(972,1015898),(973,139104396075240),(974,1121523864993988761),(976,13490184345),(977,16711418009),(978,3449143),(979,132506923409581),(980,1292566082363932698),(981,16980279496),(982,16979853465),(983,2072776),(984,3481903),(985,1914056233065955342),(986,1292563332980850710),(987,4722776328030002585614),(988,1103483625746530456),(989,1499182),(990,2547999),(992,972895730905047175),(993,118211393175753),(994,3416445),(995,87420973473870),(996,1932092624492609558),(997,1139547611231699122),(998,1094504467595583658),(999,3416411),(1003,139104932995305),(1004,127008023109774),(1005,1139547611231748312),(1006,968386083560824967),(1007,23879015370781403396653070),(1009,14228742344),(1010,1302582),(1011,13208413754460270542886),(1012,8633787858466026315806),(1013,10551803340134145040398),(1014,118211795427475),(1015,1053969321029198031),(1016,1121522765751066831),(1018,129206173802669),(1019,127007485706375),(1020,13208954221050171277350),(1021,1121528812863414441),(1022,16174678125),(1023,118211392684167),(1024,833263249520951440),(1026,118208171532426),(1027,113809588076679),(1028,129207314800838),(1029,136905573990569),(1030,1918659564040838266886),(1031,32340684347767820887670790),(1032,129206509101195),(1033,3416435),(1034,13651153631026661179442),(1035,129207784038539),(1036,113813144911958),(1037,1139543212648317098),(1038,3481963),(1040,3416427),(1041,118211594494102),(1042,616567590146571189319584022696),(1043,132506990731465),(1044,1058466323049865370),(1045,120410617782426),(1046,1711436585461702716),(1047,85770296074299),(1048,13557612622),(1049,10551929440923711389721),(1050,1094498968359362743),(1051,86441553801710807428620317),(1052,132506923385005),(1053,136349642858551),(1054,13288718414),(1055,972895730905194646),(1056,118211393167510),(1058,118211393192086),(1059,11142090152090762821673),(1061,1094495120404332698),(1062,1072074512243033464183229505550),(1063,9664602191),(1065,36574249204354882658844697),(1066,1099011915513651410),(1068,1794248),(1069,1638490),(1070,136903627784342),(1071,73450730012249808406995078),(1072,108207457502166255464276015),(1073,1044953869195321459),(1074,138554640253160),(1075,16107307087),(1076,100953939941868726341124143),(1078,136905372786864),(1079,14564294809),(1080,2351232),(1082,8375303744657547714602),(1083,10551947463568558104593),(1084,1040449725517127830),(1085,576477796478664718),(1086,32039412254177976394006534),(1087,1139539913509298381),(1088,108202661326189092844003375),(1089,14698152089),(1090,1085494518957400233),(1091,4722848400468722704410),(1092,10588822942266880737311),(1093,120410415964299),(1094,14496768145),(1096,1058466323519627465),(1097,12618554794363924963350),(1098,83565098557457),(1099,16107815056),(1100,13893189767),(1102,133605831123122),(1103,1950088878576943126),(1104,138546586230899),(1106,9187577558973267239112),(1107,14429716633),(1108,15906537672),(1109,1135039063265132749),(1110,13208413754460270772294),(1111,576523980329639962),(1112,1121523315976634537),(1113,1040450275608043655),(1114,1121523315976364201),(1115,1121529913046130869),(1116,119861130453138),(1117,8560329705974532849870),(1118,1040455772629491847),(1119,1121530463809003751),(1120,129758144356491),(1121,98967926169768),(1122,1058472370632253645),(1123,8671005660219757420744),(1124,1558295503815794719),(1125,26297162157915291007500302),(1126,891425031574052344718489616454),(1127,12765664862997775466522),(1128,76473524293741836458475694),(1129,132506990256299),(1130,16175169641),(1131,11437373169657520209951),(1132,8707921672962785788108),(1133,1310809),(1134,1745056),(1135,8523368657784717525126),(1136,136905372827879),(1137,10551893412126692425745),(1138,1053962173465329862),(1139,13892698187),(1140,8965694149300729634845),(1141,1135044011470176487),(1142,186368428949510),(1143,69520835506141548071215146),(1146,9150638968851158327395),(1149,1040450275608092807),(1150,76171292834334579537576138),(1151,9298240006267967471818),(1153,118207567044691),(1154,13208337187768711700559),(1155,1558295504352436253),(1156,3039579),(1157,118211594018951),(1158,14020088512500852465771),(1159,1292583126337929242),(1160,8929206035155875692742),(1161,8929264583050610270409),(1162,8966203116541158547657),(1163,118761685925911),(1165,1121523315976626377),(1167,1558308699096408138),(1168,1040450275608436886),(1169,76171477315286115515269330),(1170,1094504467595583690),(1171,1139544311555596466),(1172,222108463186019),(1173,1085496717980950733),(1174,198465338834984),(1177,127008761258150),(1178,8966180598543021719758),(1180,87421375668247),(1184,1135039612953878729),(1185,1666466566462398514),(1187,76473487400253688167121097),(1188,972895730300870791),(1189,8560329705972183711912),(1190,1121523315238314134),(1191,132506923630797),(1192,1085496717980852429),(1193,11585037196439035723823),(1194,136903762043084),(1195,1121523315976560841),(1196,9298280542513911357656),(1198,1139547610493149365),(1200,16711901344),(1201,1121528813937426601),(1202,1612416766616059942),(1203,108208048433055081739894822),(1204,1121529912375042229),(1206,9335174030111171870889),(1207,108208195993507317894889510),(1211,75264192600716640590979254),(1212,1094498968963309715),(1215,9335169527061702738093),(1216,129206509478086),(1217,1035947225669820618),(1218,8670987639222433071242),(1219,9335174029561080512725),(1220,9298240006267967594703),(1221,13651153627726985224245),(1222,9298276039463032750258),(1223,8670987648569691291822),(1224,129207784562827),(1225,127007486197961),(1226,1711436585998639164),(1227,10551929453568162258958),(1228,1612398074985767010),(1229,819750800968704143),(1230,127006881923177),(1233,1094493471136735379),(1234,1121529913046376658),(1235,1121529913046393045),(1236,1135039612953886923),(1237,9187564043225576104141),(1240,75264598474127207284015278),(1241,1139543212648243404),(1242,86441553801713007995387935),(1243,139104396075184),(1244,1040455772629557383),(1245,13892640843),(1246,1089990971155439762),(1247,9150666051479267909830),(1248,1121523315305160857),(1249,1085494518957547689),(1251,12618090910408166268950),(1252,1121528814138884313),(1253,14698619095),(1254,9298280541962477576307),(1255,8966153568148090634440),(1256,16980582617),(1258,1139547610829095128),(1259,139104932995288),(1261,16443343048),(1262,16980582560),(1264,132506722140360),(1265,1139543211507392719),(1267,972895730300936330),(1269,118210788794518),(1270,1094503917571096746),(1271,14020102025498287628317),(1272,1824007878944710662),(1273,1638557),(1274,1094503917571219669),(1275,932356186829086859),(1277,138553096478876),(1278,129207784546474),(1279,73450914551754191149842636),(1280,86871888822305),(1281,132506990387373),(1282,10551947455322220896270),(1283,9335092953221707718855),(1285,13651113095330338922551),(1286,1121523865061097589),(1287,132506923163821),(1288,1058470171944280203),(1289,98416425255046),(1290,8966135548799832473746),(1291,114852675792886373519163437),(1292,8486470663288824971407),(1293,1094498968963571890),(1294,1094498968963571893),(1296,73450582456316567458594962),(1297,1094495120403939478),(1298,8523413684433464967302),(1300,138554573168812),(1301,1040455773166624934),(1302,65289410746611903719719060),(1303,1612398074918617126),(1304,1040449725651321031),(1305,69823804979453883109982342),(1306,111829918476942290041921591),(1307,129204025663563),(1308,1878064824006098994),(1310,11437499272096421175334),(1311,977399330801049742),(1313,127008760782983),(1314,133055269986450),(1316,9298244509316563935374),(1317,11585118260682304167978),(1319,1049465171377447046),(1320,1035947225669755014),(1322,136905372827849),(1324,12617969311018801094687),(1325,7600896314770914394139),(1327,113260301246479),(1329,9298276039463032791218),(1330,8523413693231168536710),(1331,119853948723275),(1332,1094503917571063974),(1333,126458199138375),(1334,1094503917638443174),(1335,139104395583661),(1336,1139539913509036205),(1337,120410416210059),(1338,14430077088),(1340,1139547611231781052),(1341,8486321992267675230262),(1342,8966104026349072146571),(1344,130304208887976),(1345,1085496717980590253),(1346,1769505),(1347,13577348635934797389872),(1348,8597223194671640666322),(1349,132506721837225),(1350,118211593576471),(1351,13355929156955920621615),(1352,1094503917571219657),(1353,1085496716705767594),(1354,9187577560622870315189),(1355,8892398125847945208020),(1356,571983915489858026226276548746),(1358,972895730301067431),(1359,111829881547431942942285874),(1360,8597218685024632193230),(1361,9187564043226314096814),(1363,129758144315435),(1364,10738704537),(1365,14698602656),(1366,7600878300365559554063),(1367,132506721837201),(1368,13208386729564038815782),(1369,8707921672960638042284),(1370,113811198722191),(1373,13355924648408021327914),(1374,139104395591853),(1376,14564384925),(1377,9150404784419448447030),(1378,13872496542763753201720),(1379,1099011914909573335),(1380,1094495120471548039),(1381,1837530776011923528),(1382,103367622207080622914215958),(1383,132506654736553),(1384,11437499272096421175318),(1386,981870484633411611),(1388,136351656902713),(1389,1139547611231748280),(1390,32342123337929553864810518),(1392,1094502817254269082),(1394,11437373169657520111647),(1397,11437247068317056942099),(1398,1819518574713471015),(1400,16711409817),(1402,109412398870107956040917039),(1403,1099011913835569335),(1405,1067448230181216398),(1406,9298240006267967193133),(1407,1058470171944239243),(1408,222109000056931),(1409,1842038771873669164),(1410,129207314800655),(1411,13208337187768711438383),(1412,127007485730951),(1413,1914089222441812010),(1414,17833574498879822037737478),(1415,1085496717511073962),(1416,16711360545),(1417,132506721837223),(1418,8966135553199758000274),(1420,1751930493697449994),(1421,113812742463655),(1422,16979796113),(1423,136905372541104),(1424,1612416773058781222),(1425,891425031574052344718489354278),(1427,16175014064),(1428,6288294709540321106910483858055195),(1430,299598718729367594470465421318),(1431,16174678176),(1432,16711418013),(1433,16711778464),(1434,9335174031210683621558),(1435,8195009592078595304595239553302568),(1436,1823983689688825871),(1437,950361788171845811),(1438,16980582433),(1439,16711409821),(1441,113813010768017),(1443,1139543212647915689),(1444,1139544311555612853),(1445,9335147005214604058805),(1446,1139547611097522349),(1448,1010267275345448851108805279782),(1449,86441553765684210439553055),(1450,16711393425),(1451,9335142504913780293838),(1452,136905372278929),(1455,126458200178759),(1456,1085496717980688557),(1459,1139547609419391129),(1460,76473745663672971553325268),(1461,113259361722383),(1464,1121528813870317752),(1466,134702188298408),(1467,1486246157188947978),(1468,1121529912375025817),(1469,13356528173640116158506),(1470,111829881506892948957519927),(1471,9003105606937009922230),(1472,1139547611097522381),(1473,128105185681579),(1474,108203104088588605979025455),(1475,1094503917571096749),(1476,76473450479738993033724076),(1477,113812742217867),(1478,7637843846113057095727),(1480,14905478146905801613352),(1482,34456636605016344422055954),(1483,2072781),(1484,129208120172751),(1488,118761685926047),(1491,1058466322848161951),(1492,73450766923757856256327884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af403887bb0de5 0xd0432a877702ca 0x236438d4117823e 0x58c2eb87cf08ee) (w 0x45c1dc841701ae 0x1ae42d3888d0d8e 0x47c0bd83b70b22 0x1b4c24a89dd06a6)) (q (w 0x11bc0a989131222 0x6c3d7846708d6 0x110c38e810b0066 0x1e64315808f0e2a) (w 0xac2047c01b0b36 0x1524427411784d6 0x1c74085808f0dbe 0x2561878094811f))) (q (q (w 0x16420b7c10b1741 0x5bc38a41dd9542 0xe120b7c3b90782 0x1e543d384f70012) (w 0x68428687970612 0x131c2aa84930526 0x1f6c2b5855109aa 0xcc00d871f0bde)) (q (w 0x1542e541e38216 0xc3425a86f315b2 0x42c242818b0f36 0x18dc43441e58036) (w 0x1214019816105ea 0x1c6c1b186f10216 0x184431c886882c3 0x1bcc56c8055055a)))) (q (q (q (w 0x9840b08705106a 0x1bc40f284930aae 0x12140c58549061e 0x1ebc4138719064a) (w 0x42c00d81530e2a 0x1c7c0198443011e 0xee4221816f03c6 0x58434241e3811e)) (q (w 0x42c286830f0a92 0x586047801b03c6 0xc9438c830d0039 0x119c18d8161063a) (w 0x23c0f185190216 0x54c38a401d8036 0x110c0b7871f003a 0x116438b401d8066))) (q (q (w 0x275200ec01d0036 0x6c085808f0fae 0x5be1b1861282c3 0x14c20f1c9090681) (w 0x23c3eb808f02c2 0xc3c12f41618036 0x14c429a821f09ae 0x122427284fd0b56)) (q (w 0x6c0858549011e 0xd8c2018651103a 0xc7425741e5803a 0x2b6402a8409055e) (w 0x244c38a830d0de6 0x19140f287190992 0x100c32a864f0c2a 0x251c38d849706c6))))) (q (q (q (q (w 0x62c00e80330f5e 0x6c085808f090a 0x7960b087170a72 0xa6c38d848902dd) (w 0x740198499092a 0x6c047853908d6 0x5be0f285590e2e 0x7ee2d388270f5d)) (q (w 0x6c047816f0e32 0x1a0a082c10503ca 0x1164233871710ea 0x7cc00e801b03f6) (w 0xc24382830f0de2 0x5be04781050e3e 0x1c6c0b78a2300a1 0x16b40b5870511a2))) (q (q (w 0x12140198309061e 0x1c7c00d810b011e 0x1c5a028c161020a 0x11bc00e8459093a) (w 0x14400d810b0a92 0x5861848705061e 0x19a432389390811 0x121c38a8325093e)) (q (w 0x11ac25a829b02a6 0x1c640b0879b08b2 0xcc082871f00a2 0x23c242818b003a) (w 0x2d5a00ec01b0216 0x251c299405188b2 0x11643d7879902a6 0x7436f80330b36)))) (q (q (q (w 0x42c047848502f6 0x1ae403081058036 0x6540c8801d0dbe 0x4120b0c10b090a) (w 0xd4c55786f100e2 0x1ebc0a981971222 0xcc22c846708de 0x23c242801d0dbe)) (q (w 0x4160b0801b0216 0x1b1c0b0c1910da5 0x5ec0b38a0501b6 0x121c482871882d7) (w 0x1e6c14d8935096a 0x11ac019850d00a2 0x1c5c0b585d90cca 0x1214082871508b2))) (q (q (w 0x1b7c00d810b011e 0x11bc38b8533003a 0x5ec00e86df08b2 0xce00d810b090a) (w 0x1c6c38b8add0db1 0x1b1c4db845901b6 0x1bc435c819504b2 0x1c54019807100c2)) (q (w 0x1b7c242817b020a 0x74047810b0036 0x22c44b684968037 0x1e2200ec4d50fb6) (w 0x132019c12f121e 0x17c0b2401b8036 0x1461c78898809b 0x1c22047c3c10811)))))) (q (q (q (q (q (w 0xe0a082c6d70bfa 0x127a085c5430d12 0x36c202416b8646 0x191c204416f883e) (w 0x5a420083a083cb 0x28e42d741fb8c76 0x5a41cf8408840f 0x103c2ff422f8842)) (q (w 0x8fe00d85b2847b 0x166213bc4a70b21 0x17fa150c5910f72 0x62c3d642d1903a) (w 0x346068828485a7 0x147a16dc43b1119 0x644554430f833e 0x8f61b1823c8627))) (q (q (w 0x296456885831469 0x191432a861501d2 0xc8e1e0864f0d12 0x2a9a1abc8ad0e31) (w 0xbec4f782e509fa 0xda61d98aca86b7 0xe3e19287c90b65 0xada1cfc55b0d45)) (q (w 0xd4434843b3828e 0xd461d483ab090a 0x21621f2c48f093d 0x10a414c43fd899a) (w 0x6408780308803 0x12c41d581d7014a 0xcbc242859906ba 0x16ba018c439099a)))) (q (q (q (w 0x2041a840a58036 0xb4616884ea821f 0x1bcc00d86270dbd 0x10ec348440f883a) (w 0x3141614415890a 0x3b411981130346 0x2c2a6840f0c06 0x1bc400d82490e2a)) (q (w 0x21bc4c0831d0856 0x1d403d805b090a 0x29e087807f014e 0x1c7c350884d0891) (w 0x153439187210dbe 0x138c1cf40c58036 0x56420186ed0dde 0x1c5c38f87150782))) (q (q (w 0x1f3c3238231018a 0x15342d785b30c06 0x1bca089c01b0e36 0xc140b482c381d2) (w 0x1e2c3698705023e 0x6c2a686030eee 0x1b7c38b87150e36 0x92405386f10856)) (q (w 0x16c242818f1106 0x1bfa053c10f00fe 0xecc25f86eb15ee 0x14c400a81f50772) (w 0x8cc11882b7080e 0x1d9c3018647096a 0x1c84313854d0b66 0xe9418e87170e2a))))) (q (q (q (q (w 0x10f4215841d0036 0x1074089871b0de2 0x56378843d0856 0x1c543e7864702b1) (w 0x16bc2d987170e3e 0x544628925018a 0x10f4215841d0036 0x1b7c37883950712)) (q (w 0x1fc05382c50f1a 0x43c12487ad00b6 0x10f446e8883082a 0x10541d4848510de) (w 0x29e44f854c802b 0x275a062c26b0c51 0x13bc104410f9366 0x44e123874d043a))) (q (q (w 0x26da06ac50f01a9 0x63e40d8b890432 0xea41d5802b0225 0x96404085370a6a) (w 0x21c43c4402b8616 0xdfc10084fa8103 0x80643881648227 0xb2104c239136d)) (q (w 0x2d1c4db421981b2 0x91e18a87dc8473 0x164c2bb876f0b31 0xece03883a0873f) (w 0x265a207c4310831 0x682078c0e901e2 0x1224085441584aa 0x23e192808e8217)))) (q (q (q (w 0x8fa219c8930e29 0xde427b44398f92 0x111e182870486f3 0x6d609781b502c9) (w 0xb5616a843d0b31 0x231a203c0dd080d 0x33400544838662 0x12763228382819b)) (q (w 0x129e242845913c5 0x1c5438f8a9f0e2d 0x1c7a257c71b0e32 0x6c38d87190216) (w 0x12c626a8a8a8217 0xa7a25fc1bd1265 0x5fc35c44d79716 0x280226cc6d30dbe))) (q (q (w 0x15ac2a844db9622 0x5f60be861c89d7 0x52137c5b104dd 0xc541bb4015832a) (w 0x135e00284d686ef 0x1df2283c5b50ec9 0x6c3a345198036 0x149e00d88ee8a3f)) (q (w 0x213ec01b04f9 0xc742044001825e 0x290c3ec452d8756 0x16c3ec45339466) (w 0x15f617c8a168a97 0x94e2f3860504a5 0x5421f5c3eb0aa9 0x19340b241518ada))))))) (q (q (q (q (q (q (w 0x148c46c43418682 0x14d45c185308b07 0x1be2298c9fd0a1e 0x155a2c2c6cb01b2) (w 0x9ca140c3db0502 0x9ce15882af0512 0x2022c7c6cf0eb1 0x1c4c35c870500c2)) (q (w 0x1b7c030c01b0e2e 0x105612b84148b27 0x114a2d4c325056d 0x199425245ad948a) (w 0x12960d684870706 0x13c62788a8109f5 0x253c45f803113b5 0xfcc4f045b1898e))) (q (q (w 0x172e1dc84048b6b 0x53a2e9c74b0b31 0x10c420b414f87e6 0x14543fa8a788bfb) (w 0x15be2b78a948c0b 0x1dc4456460989e2 0xb6c3484613950e 0x256230ec753090a)) (q (w 0x1bd2311c4c70b6a 0x16bc2c7869f0f9e 0xe822c7c6cf00b2 0x1b42314c5ff0c72) (w 0x2b54384811f0d9e 0x18de28d88268c57 0x202a321c4cd0f5d 0x17340fd46498ad6)))) (q (q (q (w 0x192e0f9875883f7 0x141e38e85070e31 0x1b1a12bc2570995 0x2d7a23ec71308fa) (w 0x1392265c31d0eda 0x1c6c1b185ff103a 0x1d5a326c01b0e2e 0x134618e8b5f09a2)) (q (w 0x244a327c6390bfd 0x12446f46518d32 0x19563aa876b0756 0x1802331c00710bd) (w 0x2baa034c1f100d2 0x1da415b40e381c6 0xe0c3e786450842 0x72c25042b78b5e))) (q (q (w 0xc6406a466983a6 0x19de43887ea81ab 0x24ca33fc491019d 0x12441998a9113ce) (w 0x1a165bf85948d07 0x1de2345ca7b0df9 0x11844d9468d83e6 0xfcc448831a8d3b)) (q (w 0x1af600d854c8d77 0x1b0e07780f30015 0x1bcc37884870c19 0x1c14182830709f6) (w 0x17643e2866513de 0x5b436f8a050bae 0xfbc3698717082e 0x1c8c4f9845502f6))))) (q (q (q (q (w 0x143434c831b14ea 0x6c27b84fd0a1e 0xea402d83a5063a 0x1bc20b6c76b0e32) (w 0x16c00d82430c02 0x7a43b587190752 0x143c46946c982da 0x3e412183d1040a)) (q (w 0x2c36486f3060a 0x22641d4816d0e9a 0x1994430853681f3 0x1c7439b83830492) (w 0x20a20b6c01b076e 0x1c4c3e383dd0272 0xf464028a228273 0x1b2600d8a6b0c51))) (q (q (w 0x266c18d84d10c51 0x1244532878712f2 0x114c1af83d10d92 0x2c09d83dd1056) (w 0x6c03b807300fa 0x252039c39b00b6 0x16c03986c91486 0x1f61af81390736)) (q (w 0xf7404183091309 0x1f9203ec07d08a6 0x1c641c186651102 0x1403e84870922) (w 0x1bc400387c70036 0x1f2041c7150112 0xa4203ec491102e 0x18cc27e85f504de)))) (q (q (q (w 0x11c3cc836d09ee 0x2c1d883b5006e 0x191c1dc83dd0b52 0x1642d984530d3e) (w 0x1f438c86c906be 0x16c38a81750106 0x110c00d84e10a72 0x1ce09c80730d72)) (q (w 0x242c09d8a7d07a1 0x1ae2039c07307ae 0x1cc0a9407d82da 0x1f43f240838116) (w 0x1f1c37880830e2a 0x1c02d808900ee 0x8c0128a690e32 0x1f62fb81f880ef))) (q (q (w 0x83409689f1025e 0x20e300873710f6 0x5a4379812f088d 0x6c2a687770106) (w 0x1ec18984d88113 0x61c47487228117 0x22c04b809b163a 0x3840f885bd0bc6)) (q (w 0x1c1404080db0d8e 0x22407486f3060a 0x1b7c02d84e1001a 0x1c64378871500ee) (w 0x6c011802514d2 0x69c1088b948117 0xb9411a823105ce 0xc14382812f0116)))))) (q (q (q (q (q (w 0x22407480e10de6 0x1bc42a686030b9e 0x6c270853900b6 0x1c5c03b86df001a) (w 0x9453487190e2a 0x127420440898046 0x193c1d083b506c2 0x2d7c18586f301d2)) (q (w 0x1e404686b90e26 0x6c02d87150112 0x8c0128a69001a 0x22638b80770dbe) (w 0x1ae40c0830700c1 0x1dc36f8079011a 0x22401089eb0d8e 0x3640414061804a))) (q (q (w 0x1e636387170036 0xc14382812f0b3d 0x18437880790de6 0x3400d84e100b6) (w 0x1c5c03b86df0e32 0x844f5890b0772 0x8c0128a690112 0x340128808801b)) (q (w 0x1e61eb890a80c3 0x1b22041c5cd047d 0x16c229808986be 0x12742d4408b80f2) (w 0x116c0a0408d8036 0x46c23f86f3060a 0x1c6404683b90116 0x23603c87150dbe)))) (q (q (q (w 0x185c25a85eb07c9 0xe2c1a5885906ba 0x46c2ec87df0cca 0xffc1f3808b02ce) (w 0x138429c805b0772 0x1c6438a86df0032 0x1e45af808d083a 0x1dc00680610e26)) (q (w 0x22e011802514d2 0x1c1422d86770da5 0x22c07886f3060a 0x6c02d806116be) (w 0x1e438a80770dbe 0x8c0128a69001a 0x280421d81188047 0x5ec22a845b10b2))) (q (q (w 0x1dc006802300c3 0x3600380210032 0x1bcc18286770e09 0x1364404831d01e2) (w 0x1b7c00d805b00ea 0xee422d86d300e6 0x1f7a00cc04908a6 0x2162011c11d16ee)) (q (w 0x13640308077805e 0x1b1c2e286350046 0x35c06d80e101ce 0x1b7c221811d1196) (w 0xb6c42c40238da6 0x1e626c8a0100c3 0x1c1418286f301e2 0x643898b5f0046))))) (q (q (q (q (w 0xdc02484530772 0x1b7c270805b0012 0x116c24c83fb00e6 0x114c04487128033) (w 0x6400583dd1052 0x12641fd800d00b6 0x8e00d86768033 0x1dc08a40378e0a)) (q (w 0x5ec500845710de 0x1b7c02d8093006e 0x28b442c40378da6 0x2804404845710de) (w 0x1c1401b867702f6 0x2c09e80c3018e 0x116c3698019008a 0x1b7c006801b00b6))) (q (q (w 0x68c053401980e6 0x1bcc532826101d2 0x19fc4bc88290aae 0x124440b800b07ba) (w 0x6c1fd80190e32 0x6603986df001a 0x2c064867f1445 0x3424888171436)) (q (w 0x280201bc0190e2a 0x124361844508b6 0x16c511884b01ae 0x1c5403986df0036) (w 0x115c35d40738032 0x2c06386251432 0xf5c0068073008a 0x6601b80190e2a)))) (q (q (q (w 0xde0bd877b1401 0x1b7c00d805b088a 0x3400580f70d86 0x20c0b4407381ae) (w 0x1c5c097805b00ef 0x1c72044c7050032 0x217407c87210d5a 0x1bcc13f85550ab2)) (q (w 0x1c64363808901b2 0xe8c1968417083a 0xf6c0398a190836 0x105c215800d0016) (w 0x3400583db00e6 0x141c1868ad88113 0x217421580f90e42 0x105c20e80890dbe))) (q (q (w 0x286420d83a3065a 0x3400583db00e6 0x1bcc25286f08113 0x22418283070502) (w 0xf6c039841b063a 0x1c64006801b0016 0x64043815280e7 0x53c454408980e6)) (q (w 0x20c418e86130e42 0x1c6407c871d0732 0x22437884fd0736 0x22c19688308117) (w 0x205c27b84870736 0x3404887510092 0x1d403940898112 0x18fc14d40738112)))))))) (q (q (q (q (q (q (q (w 0x12dc5c240898a1a 0x2363a585ee8117 0x136435c83131129 0x2563ae87168127) (w 0x25e4fa8a910635 0x124c38b827d1629 0xc6c1b8836f0e36 0x1ec19887f71132)) (q (w 0xc2c378830d0dbe 0x9f43c38716814f 0x1c6c5848493113a 0xc2c378830d0dbe) (w 0x31e0c988dc8187 0x5f41d680290d8d 0x16cc33a85cd06be 0xfdc24885550566))) (q (q (w 0x1a9c1fc83f307de 0xc3436f87150036 0x1b4c18b83050e0a 0x30c3ae8717018e) (w 0x1c5a014c07b014e 0x474053c01b115e 0x1c62061c6df0da6 0xd7c58481f30e22)) (q (w 0x30c3ae85ad0e36 0x1ec38a801b0282 0xc2c3788705061a 0x31c18280290e3e) (w 0x1c6c0f98710818f 0xc6c38c835f06e2 0x31c19887f71132 0x1c1437880290e3e)))) (q (q (q (w 0x6c03d83050616 0x12d44cc40298016 0xf04097842080f7 0x26141bd871706be) (w 0x1ff41cc40c78e0a 0x12243c58a8f0492 0x1ec440e80c70e36 0x12542d985ff0ca6)) (q (w 0x1c1438a801b0e3e 0x1b7c35c805f060a 0xc2c3788499061a 0x22641af8b7a818f) (w 0x20743c582490732 0x1c6c0f985ff0f62 0x17c18287050036 0x1b7c35c830b0de2))) (q (q (w 0x11a424140f9861a 0xdec38b808109b2 0x17c18287050036 0x3418686df0d72) (w 0x126418586f101f2 0x2a006c899018e 0x24c01940c79132 0xd7c1bd87170782)) (q (w 0x1c54248871f018e 0x1bc402f83050e0a 0xc3436f86b90616 0x1c6419d81bf0966) (w 0xce0058029001a 0x1c6c0f989bb05a1 0xcec25984870066 0x1bc40068719037e))))) (q (q (q (q (w 0x6c182830b0e0a 0x201a006c0290016 0xdc44c240338042 0x14003800c818f) (w 0x3e421487c081f3 0x3fe07f845081f3 0x280408ac42b1509 0x136416d8a008233)) (q (w 0x205431581e28273 0xada09dc26104f6 0x2cc08680d30772 0xe5c38b862b028a) (w 0x4e420e886f10b2 0x6c182827f150a 0x3b408c871502f6 0x4f650084d9002a))) (q (q (w 0x4ec06983050289 0x1c5c05983c1021a 0x21641cb83df0e42 0x4e44378435087a) (w 0x46438a817b150a 0x2c74391801501da 0x4f438f84d91402 0x2bc02183a88167)) (q (w 0x2cc0148075002a 0x46426c8a0102f6 0x10e22084f28053 0x1e2c3bc8b391601) (w 0x180424640b383e6 0x16fc0cc85eb1672 0x2bd4059824d049e 0x104450a40b383e6)))) (q (q (q (w 0x1f6438a40d3944a 0x1fbc548869081db 0x54c19b83a50caa 0x105c1f58594821b) (w 0xc6c08cc3cf0ada 0x14d43c882048273 0x2a4c1b8850f1072 0x4f626a89628277)) (q (w 0x104a0a0c0d90e9d 0x544209414584ee 0x100a0a7c9550636 0x9d458a41518ca6) (w 0x5d60c9877a82db 0x2c9a0bec17f0099 0x61e0ca8485002a 0x4a42ef80bb0841))) (q (q (w 0xaba0d3c5b30ca6 0x107c20341e3859a 0xf0c070822e8423 0x9be20f8438845f) (w 0x151a13bc1250da5 0x16dc2fa8267077e 0x142c33e86790cf6 0x4c10981d10a52)) (q (w 0x8d43958349007a 0x1d8c2a686031562 0xe342d788130bfe 0x1a82109c48905a2) (w 0x1dcc005426785f6 0xa0619b865484f7 0x1f6a148c4590219 0x12242e3429b8c86)))))) (q (q (q (q (q (w 0x124449589fe8567 0xb6e534871e856f 0x1c7a09cc9550271 0x7cc38742e785d2) (w 0x98c13480b285d3 0xba4301881d04d6 0x1c7a059c54d0bfe 0x11640a142639436)) (q (w 0x2b940e782328287 0x1ec42ec87a5034a 0x36436342e98bb6 0x292426e83a88663) (w 0x5fc3d487ea8677 0x1c7a0bfc05f023a 0x121c29f834b8aae 0x24d438f435d8772))) (q (q (w 0x179c30f82fe86db 0xdbe3da869285ff 0x50a1c5c6630e3d 0x28dc38d414388d6) (w 0x1c5c2c789ef05ea 0x1a7c3e781e91106 0x5ec02c85af0eb2 0x1c8c17d86df023a)) (q (w 0x1b4c50084d9163a 0xaf40d043978036 0x189c37942bd8442 0x2bdc42a88c70996) (w 0x168c41685590e36 0x51a1d1c01b0e3a 0x21ec1a38013007a 0x2bdc37980e90c4e)))) (q (q (q (w 0x51e00d83b90ab2 0x51c35184c10b0d 0x1f3c17a83a305fa 0xee41dd86970d3e) (w 0x167c1c180590b5e 0xe5c38e811f0e0a 0xe2444187170da6 0x1c8458e886f0e46)) (q (w 0x10ec21587150dbe 0x5ec542841d086a 0x6c26d8a0109b2 0xc9c18f83a0828f) (w 0x11dc1b1815b025a 0x1914389871b0daa 0x1f3c2ff86390706 0xdda0adc01b0b5e))) (q (q (w 0x14d400a815b126a 0x10f44378389072a 0x229c38a8485083a 0x51c0bd88830e2e) (w 0x51e36f8a0109b2 0x56e00d80710401 0x1c12100c4b10de1 0x4a411742fd872e)) (q (w 0x8be1ab871c8253 0xc7e491857510a9 0x15ba193c7cd0e3d 0xf5c38f43478922) (w 0x9d613a871e86af 0x1c7a13cc2790e3d 0x154c38f43778ae6 0xe5e2a8871e8713))))) (q (q (q (q (w 0x1c7a1d0c5550e3d 0x14e424b43a38922 0xec62a7871e875b 0x1c7a142c5390509) (w 0x6c2c543b58ad6 0xefe00d858c8777 0x16221e8c01b0b0d 0xf3c38f43d78036)) (q (w 0xf4e1e9871e879f 0xf8a1eac3d50e3d 0xf7438f43db8a72 0xf7e00d85a487bb) (w 0x16821f1c01b0a5d 0x6c2d143e58036 0xfce2b6871e87d7 0x111213fc27f0e3d))) (q (q (w 0x212c38f43f98036 0xffe29c849487f7 0x112a201c7870e3d 0x248c38f44078036) (w 0x10862b8871e8813 0x1c7a21ac9150e3d 0x6c02c44398eae 0x10ee00d84ec80b3)) (q (w 0x17fa1c1c01b0705 0x1a9c38f44418036 0x111e44e871e888b 0x14f2225c01b0bbd) (w 0x269c38f44518036 0x11fe29c895888d3 0x1c7a241c9b10e3d 0x14e44894491924a)))) (q (q (q (w 0x125e3a1871e892b 0x1c7a15cc2b90e3d 0x25a438f449d9346 0x12c63b6871e894b) (w 0x1c7a04cc5390131 0x287438f44b39442 0xfd61fa871e8983 0x10fa268c8fd0e3d)) (q (w 0x27fc38f443f8a72 0x13b600d867489bb 0x1aaa27bc01b0d49 0x298c38f45078036) (w 0x14be3e5871e8a17 0x1c7a29ec98d0e3d 0x2b1c38f454d9592 0x154629c897e8a9f))) (q (q (w 0x1c7a2a9ca790e3d 0x6c0844555924e 0x155e29c857a8213 0x1c7a2b5cadb0e3d) (w 0x12c38f456d942a 0x15be570871e8097 0x1bd22b8ca230e3d 0x6c38645738036)) (q (w 0x15ee2f7871e8aeb 0x1c7a2c3cb4b0e3d 0x22dc38f45899692 0x163658a871e8b17) (w 0x1c3a2c7cb350e3d 0x27b438f45a18036 0x6de0db871e8b47 0x1cda2d2c01b0e55))))))) (q (q (q (q (q (q (w 0x6c24045a98036 0x16be00d87588903 0x1c7a13ec27d0e3d 0x6c32c45b3970e) (w 0x176e42a871e8b7b 0x1d9a2efc9cf0e3d 0x6c4f745e38036 0x17ae00d86b68bcf)) (q (w 0x1c7a28cc5390a31 0x14e410d45ef92f2 0xb600d802c8437 0x1c7a23dc53908f5) (w 0x54c38f40cf819e 0x17d600d860082a7 0x167a2ffcba90e3d 0x6c474459f8036))) (q (q (w 0x14e43c946018e3e 0x185e00d88ae8c27 0x1c7a30fcb690e3d 0x13ac38f4627904a) (w 0x18a63ed871e89d7 0xfc207ec0fd0e3d 0x6c06243f18a72 0x86600d8218818b)) (q (w 0xe3a319ca6d0e3d 0x6c3db438f8036 0xd6e00d835a8c6b 0x8f2168c01b05a1) (w 0x14e4257423d8036 0x42e29c810a895f 0x81a31cc5391379 0x6c2be42078036)))) (q (q (q (w 0x18fe4d2871e8afb 0x1c7a2d6c5390b59 0x14e432846058c0a 0x194600d88868c9f) (w 0x1c7a040c01b0101 0x132c38f46498c92 0x1826304871e8997 0x1c7a034c01b00d1)) (q (w 0x1a0c38f410d821a 0x236046871e8cb3 0x1c7a311c5390c45 0x6c325416d82da) (w 0x25e04b871e8c97 0x1c7a00cc0190e3d 0x34c38f414f829e 0x46608c871e81a7))) (q (q (w 0x342312c6250e3d 0x1a1438f40d18a72 0x1ce039871e8a73 0x84a0d3c01b034d) (w 0x17c438f42138036 0xa46148871e8be3 0x1c7a14dc29b0e3d 0x4e438f42b7856e)) (q (w 0x6e00d80b28273 0x1c7a059c2bd0e3d 0x51c38f42bd96f2 0xc7e18f871e828f) (w 0x1c6a1a3c3470e3d 0x1c5c36f87050bba 0x1c4c2448aba8bbb 0xb92331c7190e2e))))) (q (q (q (q (w 0xb9609282fb0ae6 0xbee22084891615 0x42a29dc53b07c9 0x1bca2b9c6f304d6) (w 0x19d638c871b170a 0x10ea33bc26b0ca1 0x185a33cc3a10ab2 0x914299467b824a)) (q (w 0xe0a33ec7d91456 0x27ca33fc9c70c8a 0x10f415e402f805e 0x1a0e13083a0857b) (w 0x1a1609e84d30541 0x95437880630b51 0x87c2a840638492 0x67c1818556843f))) (q (q (w 0x155e46a83d68aa3 0x16ac2ac83830d2e 0x280c390851b0d23 0x1eb441d46a38a36) (w 0x1a8e59e86a302f6 0x16a2352c68d0e31 0x2c1c38c46a780be 0x1ab63d3810e8d57)) (q (w 0xc1c37888d50ce9 0x146c15186ad0e0a 0x1c12356c3830cca 0x1546356851b0aa2) (w 0x206c2d585590ae5 0x3142de81e905e2 0x146c1518717024a 0x1b4c2a883ff08b2)))) (q (q (q (w 0x9dc38b40c588de 0x3145a6821e824b 0x9a402e887c818b 0x16a403181f100a6) (w 0x1de40a682e305ea 0x49438c86b90d4a 0x173c3e787170da6 0x1af405286030baa)) (q (w 0x92423786a308b2 0x2af412a86f104b6 0x14c31b87ae80a7 0x1c14181869080a7) (w 0x5f2029c51b00a6 0x1ae436f811f0106 0x14c41d8b1d0f42 0x11bc22c87170da6))) (q (q (w 0x3f43d78a6f0de2 0x31407e8721018a 0x1a5c2ab872080a7 0x154c2d585590706) (w 0x31428d805305e2 0x20416582fe80bb 0x1b7c02f87170e42 0x20ec58e87a10d72)) (q (w 0x29bc378805d051a 0x1164105859b0f5e 0xbc406285530d46 0x19fa029c51b00a6) (w 0x1a6438a830d00aa 0x60c35c8549083a 0x166c36986c70f32 0x176237846b1402)))))) (q (q (q (q (q (w 0x119c02e87a10f55 0x2c7402e406389b2 0x2bb42a1405d80c6 0x6ac15840638916) (w 0x33c06485708107 0x1a0a062c4b304c6 0xccc42c40c98ab2 0x47e1a6816a819f)) (q (w 0xa820a6c7cf0149 0xf04103401d803a 0x5f6417872282d7 0x7c641687c50149) (w 0x1a9a105c4ff05f5 0x1914296421f84a2 0xc2c04842518706 0x1d3c097890e84ab))) (q (q (w 0xeac024825484d3 0x1261d2840d0f82 0x95638b82690e09 0xfe2024cb8b0091) (w 0x12400542698ace 0x126065840d0f82 0x9de02480cb0019 0xa3645c845b0051)) (q (w 0xee406b835f04a9 0x12418286df051a 0x27dc26b40498196 0x12613b804904ab) (w 0x9dc024837d04a9 0x7960f2823e8093 0x35c38a83b9063a 0x12602482558822)))) (q (q (q (w 0x12406580330205 0x5f60be87048067 0xdca13bc05f07f1 0x21c1d5428d876a) (w 0xeac0658ab485ff 0x2421a6c0330822 0xeac0108101111a 0x103402480cb069a)) (q (w 0x135a010c0330822 0xbfc01980210822 0x8601984110042 0xce363826f0e41) (w 0xeaa024c44d1171 0x86010817704aa 0x13543ce40918826 0x4064d483a88197))) (q (q (w 0x15d42db82f305ed 0x19dc13581230242 0x78a091c1a50356 0x23b41e5417781ba) (w 0xe3c0f283e7017e 0x112c01c806d064a 0x118404640bf87f2 0x10141dc814a811b)) (q (w 0x8fc203864704c2 0x102c52841e381ba 0x9be4aa828084ab 0x254404b42f39356) (w 0xcbc42c42f78746 0x276c2a742ff874a 0xd361d184351256 0xada1e5c4290501))))) (q (q (q (q (w 0x26da15bc48305ee 0x22142c3881b1186 0x142c54c440b8746 0xe12206c19f04ea) (w 0xbac27889fd0fee 0xe5c1a5856d052e 0x1c002843903b6 0xb6c0df83a31486)) (q (w 0xbae1d18444852f 0x14d40f482490b49 0xc6c25889fd152e 0xa5c17583e10cb2) (w 0x1c1d184390346 0xb6c0de86f1000a 0x18241f987e2852f 0xe8c14b83f5099a))) (q (q (w 0xb6c0df843903b6 0x9143ec8152837f 0x6fc1d18a2505b6 0xe5e1d58384852f) (w 0x242b682eb07c1 0x9142d189fd072e 0x289416d83070482 0x90614b81bf0746)) (q (w 0xb6c1d182bb0695 0xe8c15d8446848b 0xf8214bc24105b6 0x25c1228297153a) (w 0x90416d83a313fa 0xc5426842458012 0x16242238a9709be 0x124427882750b16)))) (q (q (q (w 0x76c1d18245009e 0x13e12082db0872 0x1b7c31583410e2d 0x1214186817b08de) (w 0xd2c02d853d0772 0x81413f8397033e 0xc54182800b130a 0x76c1d189bf09be)) (q (w 0x9040dd81bf0872 0xd2a122c04f05b6 0x133430482bb0cae 0x14f20edc1db0746) (w 0xb0415d840b081a 0xb6c1d181db048a 0x76e02782410872 0x916223827f0015))) (q (q (w 0x169c23a8563053d 0x25c32a8057061a 0xc9c2d189fd070a 0x6ec027824503b6) (w 0xe8c16d81bf0482 0x174c28a8408809f 0xc9c0dc82b516ea 0xe8c4fe831b1266)) (q (w 0x169c4bb84088373 0x16341f081b90ada 0xccc1c280570012 0xc9c18d832f06a6) (w 0xe8c4fe80970b46 0x6e61d18445009e 0x11142d3815300ad 0xcbc222831a8377))))))))) (q (q (q (q (q (q (q (q (w 0x13c28983a30376 0xcbc1b8831a8377 0x119c24881bf86da 0x13a0ddc04f0376) (w 0xe8c2228491037e 0x76e17588a9037f 0x163418280090409 0x75411b8b751296)) (q (w 0xccc268853700ae 0xe8c18a893306a6 0x87427781bb009e 0x76c17581b9037e) (w 0x19c0968164809f 0x138422782d0825b 0xee413e834a8373 0x149c097814d0efe))) (q (q (w 0x124c221839b0dbe 0xd8c0f981b909c2 0x13b4369414d861a 0x6fe0e8880c8377) (w 0x13f429a852b0e39 0x6b42d28249047a 0x7cc38c814d0de6 0x6ee1b181ba829b)) (q (w 0x16620eac3750635 0xdec1fd41db92aa 0x1ae40c086de840b 0xe8c29e41818d8e) (w 0xc6c04b8920843b 0x106c1ab804e846f 0xf3c20b423d867a 0x98a11bc097046e)))) (q (q (q (w 0x13c0258571019a 0xe8c11e823713fa 0xc7c1bb85da8097 0x9842ac8388819b) (w 0xab43de8162846f 0x9c19e82da8483 0x26742f14027847a 0x91619b89be847b)) (q (w 0x9d61d0855907d5 0x1cf213ec0e907f1 0x3dc02542978912 0xab60d68176853f) (w 0x5600a802f0161 0x101a017c0ef082d 0xaa064c43b0192 0x55c315402b860e))) (q (q (w 0xa60ab8028856b 0x16e215dc1570bd5 0x7cc0bf4045808a 0x1c6c36f87050da6) (w 0xcbc22f817d0d72 0xc3418285a3140e 0xf4c1d2874d1116 0xea404386f108a6)) (q (w 0x8c369408786fa 0x5fe36f80238e0a 0x6443242c1828e 0x21c52782c108ca) (w 0x141d283a900b6 0xdf41fd830d060a 0x1a7c1ad871a810f 0x1af402c81f10b9e))))) (q (q (q (q (w 0x1e64369817d023a 0xdf4221845b08b2 0xc14382830d0dbe 0x135a043c0870e3a) (w 0x11404342c1865e 0xdf43e1845e810f 0xc1e186807885d7 0xc1c02d808502fd)) (q (w 0xc7e08e85ae860f 0x16b2183c3070b71 0x21c1be800905d6 0x21e1828307026e) (w 0x4de38285bd0de5 0x5ec26c861d1401 0x29cc160885885d7 0x1d422d84d88583))) (q (q (w 0xe92183c5b9010a 0xb0c1fc432784aa 0x16a4373433d8e2a 0x1d419e86db0d6a) (w 0x16c04283070582 0x21c53986f10b72 0xbbc0aa8354860f 0xec40cb83111002)) (q (w 0x148429b89911072 0x12143188353060e 0x29cc1be83db064e 0x216422d804700ea) (w 0xb0422c845708aa 0x21c00280090206 0xdf422985b9010a 0x1141be88590f86)))) (q (q (q (w 0x11e13682b0808b 0x1d628788c10275 0x7da042c18b1105 0xfc171408786ce) (w 0x71438d410385c2 0x55612c871c8277 0xbea0c5c3a30ad9 0x283c37841c58426)) (q (w 0x96624d854283ef 0xb0638b812f0e09 0x462183c0d90901 0x41c15841198846) (w 0xe82083c26b147a 0x252a14ec29d0526 0x16ec31643278746 0x11245468ad08683))) (q (q (w 0xd6e2188b6686ab 0xd9e07d802513d5 0xdb620c86390835 0x91c21588fb0531) (w 0x2522123c3670ffe 0x9623d80251396 0x140ba8aab0291 0xcd44f94005800e)) (q (w 0x3ec003813506da 0x1ae40c186d2826b 0x91c36381350293 0x5ec07d802502f2) (w 0x940bc8309000a 0x54a002c0fb02f6 0x5ec0028a7500a2 0x944e58624804b)))))) (q (q (q (q (q (w 0xda002c0fb000a 0x160028025822a 0x15d201bc17b1555 0x77c01a405184c2) (w 0xc6a01ac0ab015e 0x11b40a440ab9046 0x5ec242842b0d8e 0x1c8a057c17b14ea)) (q (w 0x1b4c39080fb84ce 0x11cc56081358e0a 0x2a140a9842902f6 0x1a641c980348293) (w 0x1214002817b084e 0x5ec0a4807f1686 0x160578037022a 0x92015c02b0de1))) (q (q (w 0x3bc1c54005800a 0xde14282ee806b 0x1600283090049 0x9620c8a3f0835) (w 0x1fe1ec80f7082d 0x25540a783170bfd 0x4400984f6815f 0xfc02082d081df)) (q (w 0x3de0e788468083 0xd72053c2c1014d 0x6b444082b104c2 0x176434b83be822b) (w 0x12a408f4149896a 0x18fa08fc3610b8a 0x170c2f9414f87a6 0xf0438441798366)))) (q (q (q (w 0x60e2a1854104d6 0x45a0d9c6450865 0xc5419f411781d2 0x91e444899683bf) (w 0x99e24785c50cbd 0xa1638b8b530e25 0x1bc214cc4d313e5 0x11c218bc30b02b6)) (q (w 0x7a42d743358a1a 0xd7658e8330867f 0x1bc418586f30b26 0xe6c0ab802d02b6) (w 0x2cba1b0c705025e 0x554198817d0322 0xc2c3798593026e 0xd84016815b0de2))) (q (q (w 0x14940ab8705025e 0x10740ac43618736 0x8fc24287cf0c8e 0x5ec0028715014a) (w 0x11dc38d415986c2 0x1f3c382812f06c3 0x1c5c0ac804f014a 0xd9e18986d282b3)) (q (w 0x12c38a436d8d8e 0x1c4a1bbc0d701d2 0x239c467437d82b2 0x1f3c02d87d90e2a) (w 0x1c1409780a50102 0x182a1c9c37d0717 0x2392138c2711672 0x2e413843978b92))))) (q (q (q (q (w 0x192c040802d0516 0x1bc4205871b0ca2 0x4bc1c982a30616 0x9e42aa412f8e0a) (w 0x44c45e81a10016 0x50c1d182571506 0x55c1be812f0622 0x16cc0d0412f8726)) (q (w 0xe8c004837f02da 0xcbc264843882db 0x2c13f84470636 0x254404b828102da) (w 0x5b61d188851372 0x1b1a086c3930219 0x1ae4016818701b6 0x1bc438d81b500be))) (q (q (w 0x1c1408687150616 0xdf40b682a30932 0x5240a0410d8726 0xe943638ad91352) (w 0x1c1437987210856 0xa0419b841d05ee 0x4341be812f0726 0x95e58d82da8293)) (q (w 0x3340d08415159d 0x95c197831b07aa 0x44c00589511506 0x1b4a066c3a3117a) (w 0x1f3c3e282e513e6 0x1c6c4da85d70c32 0x4bc4a086f30e46 0x334382810d0e2a)))) (q (q (q (w 0xc441c9837d0292 0x33638b810d02ae 0x1c8418988530d8d 0x1c5c00287150582) (w 0x3340ac87130052 0xc741898032821b 0x402d815d0756 0x1c6c35e86030b9e)) (q (w 0x1bc4086870502da 0x126415180290616 0x1c4c38b80050e2a 0x232a019c159019a) (w 0xea41d2805b063a 0x1c8419188cf06be 0x1c5c1e082c10e0a 0x1bcc07481590e26))) (q (q (w 0x33400287150066 0x13c0c383a68067 0x1404987130066 0x55c0ac80cd02f6) (w 0x33658c85be8067 0x10ac24a89f302f9 0x3a43638715163a 0x1ddc37981370282)) (q (w 0x1af401683170b26 0xb0438b81570e26 0x3a4076410d8e0a 0x1bcc040802d00b6) (w 0x1c5c1c5810c825f 0x5060538714821b 0x4360868149800a 0x1c6a0acc2450501))))))) (q (q (q (q (q (q (w 0xa8c3dd85e5009e 0x5b638287170932 0xb4329837706c1 0x1c4c0b686f3047e) (w 0x1c141608717021a 0x1c6c2a581b482db 0xa8c24c81590746 0x2bd439141598f76)) (q (w 0x12340278b1d0e36 0x1ae43638b390cba 0x208402f80db01c2 0x1c540528081005a) (w 0x43424c87bb02b2 0xcc38e87050e2e 0x1c140b6812f02da 0x12342e340e18e2e))) (q (q (w 0x1714237865f0e46 0xd8c0fd806d00ce 0x4a4027871b0efe 0x1ddc32386531042) (w 0x1c4c35e823f014a 0x4340ab81470932 0xcc38e82c10e2e 0xce07080050e2a)) (q (w 0x9c2033c10d009d 0x57414584050786 0x1eec00086510c96 0x1438a84990546) (w 0x191c35e85cf0c06 0x543634129847e 0x17c20f805b0d72 0xa8c3dd81290002)))) (q (q (q (w 0x180c0a3817b0932 0x1c540ab86bd0b9e 0x28435c4001800a 0xc7410886c68143) (w 0x16c05083ab002a 0x437980e900ee 0x19c38d823f0c8e 0xb0438287210066)) (q (w 0x1438a81470e2e 0x55c08680e102f6 0xce2e185f68003 0x284c319860f0add) (w 0x12c0138263057e 0x12420440678746 0x1261d1845508c6 0x21642648b131265))) (q (q (w 0x3861d184028143 0x2861d180a10621 0x2652086c37b05fd 0x116c22c879902fa) (w 0x16434f81298886 0xdb2097c7210002 0x120418b80db023a 0x19c38a87bb0e0a)) (q (w 0x19e09787130002 0x132c50884bf0015 0xee41ee81e50a3e 0xddc38a84590812) (w 0x1bcc06280e10142 0x409783a300ce 0x19e000810d02ae 0x55c000845b05f9))))) (q (q (q (q (w 0x192c378406780ce 0x3940b340a18616 0x139c2438388825f 0x7bc2be85050ab2) (w 0xaec0ba84f882b3 0x8fc2e6815702ce 0x115c4e585fe82bb 0x250442c416d88aa)) (q (w 0x7ee22c8000836b 0x7ec03381b50001 0x1b1c0ca86b883f7 0x58408e86e511c6) (w 0x91658e86b882c3 0x179c36942578d8e 0x98e39184ff0e0a 0x7ec38e845908b6))) (q (q (w 0x438d80590d3e 0x116c0a3400180ce 0x86c104881a83f7 0x139a104c00107fe) (w 0x2b4210dc1ef0a0a 0xdc442242798662 0x10ac38a42bb8752 0xb6e22c82c0857f)) (q (w 0x1c4a172c4650da5 0x16c1d484590c9a 0xbec1af82df02ca 0x8fc2e6871909ca) (w 0x1c6c22780a51042 0x138c1d4866285ef 0x1e6422188c906be 0xbdc16d816500b6)))) (q (q (q (w 0x8fc32985cd0e0a 0x1c6c00080a51042 0x4da17bc7230412 0x1c6c17b82db0142) (w 0x28639187050412 0x202402d80810e2d 0x64c01142098756 0xedc1ce84730d72)) (q (w 0xc74104871316be 0x1c7400087230e0a 0xcc437940238142 0x1ae458e82098616) (w 0x59411580a30de2 0x28e11f85cd0896 0x28a115c45b0da5 0x2a1c01187e705b6))) (q (q (w 0x1a0438c87210e3a 0x2841c1866500b2 0xdaa011c7230002 0xef401e838d078e) (w 0x1ebc2cf88c9068a 0x8fc32987230f32 0xb6c2258165001e 0x1c8c38284e10046)) (q (w 0x1c4a011c23f0b9a 0x8fc32980a388ee 0xeac38b871b05b6 0xb6c0b2805b063a) (w 0x8bc22c823f0b9a 0xe0c3328023089e 0x439087230142 0x1c8409482c08047)))))) (q (q (q (q (q (w 0x27ca050c0590d3e 0x1c540ba85931082 0x1b4c18986c71066 0x1c140ab871708a2) (w 0x173c32980590d3e 0x173422580d70d7a 0x284094822f847e 0x16434f87210046)) (q (w 0x2860c884848047 0x1a6a17bc3ab0e59 0x124c2108391065a 0x1b3458e86be85ff) (w 0xd5c07f800a8647 0xaea07fc5ef008a 0x98413a432f80b6 0xd5c30c87c505c6))) (q (q (w 0x10bc41f831a84eb 0x81408d827485c7 0x2cbc0b08330840b 0x173418581550de6) (w 0x56c016823f0de2 0x1c140ab87130b26 0x55629282c10e2e 0x297c58e82090de1)) (q (w 0x20401681570b26 0x20620b0c7050e2e 0x2c743ba86c71066 0xc2c378805f0d72) (w 0x10ac00f420980b6 0x1bcc07483310e2a 0x20416081610412 0x1c1438b802d01ae)))) (q (q (q (w 0x1c5200fc23f0b9a 0xc2c37980e902a6 0x2040ab8a5f0de2 0x8c3828717005a) (w 0x36c18986c682c3 0x180436982bb0e2a 0x58406b87170e0a 0x20402d801f0e46)) (q (w 0x1c5c3828023005a 0x1c6c16080a2803f 0x28e11f86530e2e 0x28c1d4835f05e9) (w 0x20411f805b0ca6 0x1c1438b82c1003e 0x28e00c875c803f 0x1c1406dc11d0455))) (q (q (w 0x1bcc030833082c3 0x1bc4471830b0d72 0x1c4c0b0844b02b6 0xb0a104c23f0b9a) (w 0x177a13ac15b0f76 0x1c52185c3571046 0x112c06b830b04ea 0x4011871302c2)) (q (w 0x7c01180a3003e 0x3fe07f80c484eb 0x3637985ef0019 0x31418bc0db062d) (w 0x1bca1a2c7130e0a 0x1c5405f80e9062e 0x1c643828713068a 0x188400640bf8886))))) (q (q (q (q (w 0x11407f871501b6 0x124c11f85cd017e 0x8c382801f04ea 0x61c049400d8002) (w 0x28dc1ef401f82ae 0x39c08f402385ea 0x194c23b838f06ca 0xf0c1c18665047e)) (q (w 0x1c4a05fc0050e2a 0xbd41af80bf1306 0x5ec242841d0b3e 0x2fe002823f0ca6) (w 0xb0405f81490019 0x400687170e32 0x55c00682fd08b6 0x2ce09e80b2801b))) (q (q (w 0x11fa036c06d025d 0x68205fc623085a 0x10b44e640e78442 0xcc406789ea81ff) (w 0x72c0bc40cf81ae 0xd5c22b80ae823f 0x4be199845c815f 0x105c20c83cd1461)) (q (w 0xac20a4c42f027b 0x9ac5688127023e 0x16143c486c4823f 0xa043ec843100b6) (w 0x5e607480d90e2a 0xc9a0d1c1a30479 0xd2a0e5c4c91386 0x9ba11ec0211426)))) (q (q (q (w 0x47a137c3371302 0xc442c42758256 0x170c32f8062862f 0xb84093850903d6) (w 0x9ac2de89530206 0x1af42e783830d12 0xe8c0e540638356 0x384495831a8357)) (q (w 0xf7402441cb8746 0x6b408b40498812 0x150c1f483c883d7 0x6b451743338a8e) (w 0xd863af8164868b 0x5921b2c31d0ff1 0x173405c828b04e2 0x8fc328864b0896))) (q (q (w 0x37c1a0832a84e3 0x203a1a0c0e901ca 0x1ac1b5c26d04ca 0xe0c3d283f90562) (w 0x6b4035827286db 0x170c03e40398072 0x17d42d4803f041a 0x1f606f80e502be)) (q (w 0xcb4217809105c5 0xe40b340918636 0xe63bb861502c6 0x35c161830b0e29) (w 0x1c24047870682c7 0x1a4c359408f8e16 0x17340ab844b14b6 0x3a415f4167847e)))))))) (q (q (q (q (q (q (q (w 0x84c30642738662 0x2df409889288427 0x27410b41318c2e 0x2763c7878b05f2) (w 0x122c32f8b0306a9 0x150c17c83b90e2a 0x156c350881502d6 0x1af430a826b0932)) (q (w 0xba0b5c3830d12 0x84c547402f87b2 0x3ac08a81e48427 0x220403480e304ce) (w 0x185427081ad064a 0x4561c186650d7a 0x2a3c27e882708b9 0x208406284870926))) (q (q (w 0x264c22e4217814a 0x14bc59d84ea84cf 0x28f412c83d6857f 0x42212cc26b0ab6) (w 0x3740474109896e 0x1a1c505408f8d8a 0x37636e86e70fd2 0x2192161c0d51665)) (q (w 0x322171c85909a6 0x6f437843258b96 0x97e113825e837b 0x1bc2188c2270621) (w 0x13d437842438486 0xae611382b886ab 0x26121bec2271295 0x89c512437f844e)))) (q (q (q (w 0xe361138a328713 0x1bc21c7c2271565 0x89c28f41b7836e 0xe4e3c886f08723) (w 0x63a1cdc227131d 0x89c551418f844e 0xe9e53886f0874b 0x14ca089c1130de1)) (q (w 0x89c06943b1844e 0x31e11380c681a7 0xada1dfc8bd0de1 0xbac37842b7844e) (w 0xc9e113832685d7 0x1c520d5c2270355 0x1e143f34227800a 0xbe402881588787))) (q (q (w 0xe120acc78f00a3 0x77e1bf838903be 0x1b7a0d1c31d0345 0xe1635882f9801a) (w 0x176237805d028d 0x2b1451e82370555 0x1af430a80590d2a 0x12dc0d684a1090e)) (q (w 0x2b6211bc3830cca 0x1c6438e823705a6 0x6b44b743898546 0xe240c784870e32) (w 0xbe41c186650e0a 0xcfc01143c7870a 0x16434f8717024a 0x1c52011c23f0ca6))))) (q (q (q (q (w 0x6243bd831300aa 0x1c54102830a867f 0x5f4011808500aa 0x96415780d7067e) (w 0x16434a80a50546 0xe0c34486bd0c2a 0x81639187190e0a 0xc4c042817d0045)) (q (w 0x1c8c0d6820515b2 0xbe415187050e32 0x1c12102c3c7070a 0x81439042598712) (w 0x265c58282c0840b 0x250c550430b8c42 0x13ea1c4c5990b2a 0x2641bd875d0486))) (q (q (w 0x21fc4aa89870636 0xc2c36f424387fe 0xf1e15183108617 0x2644aa89870635) (w 0x194c48f8716879b 0x20441bf835f047e 0xe6c43f83cd0e2a 0x1c4a1e7c20507fe)) (q (w 0x4563828719022a 0x2e401943d38e2a 0xec007820f03f2 0x1de451e82ab055e) (w 0x1b1a007c1ad0b52 0x107421b82c503c6 0x78e11386290ad6 0x1af43bb86b10615)))) (q (q (q (w 0x90e10282430e2a 0xb1413c835b059d 0x10a435883890dbe 0x9e613583ff074e) (w 0x1ddc31080db0581 0x1b7a06dc7050d7a 0x1c5406d82cf8d62 0x1854382827901b7)) (q (w 0x8141c186890d7a 0x4458642438486 0xf664cb81170c42 0x90e1028b3d0485) (w 0xd7c14e86050341 0x7242cf82f50772 0x8fc32987170e0a 0x15ec324846f08b2))) (q (q (w 0x90c3588b970e96 0xa761e38243840a 0x15217ac4290711 0xbd438a83b7048a) (w 0x6b451e82b1058a 0xa8c38c871d0e26 0xe0c34486bd0c2a 0xa741e7870504d6)) (q (w 0x1aaa122c2050486 0x121c3a58629096a 0x199412282e7172e 0x81415182430706) (w 0x81c25a8a0c8487 0x105c18e83b90946 0x185415880d70832 0x9161c186650d7a)))))) (q (q (q (q (q (w 0x156420c832d06e5 0x10c420b83b9040e 0x235c38a80d90d8e 0x1af430a8ad101ae) (w 0x25214ec26b040a 0x2561fc802d00b6 0xb9e12284310d8d 0x1c5404a82a701b2)) (q (w 0x1af43bb826b0616 0xb1436f8719040a 0xc2c0d68a3c8617 0x1c1435e86150e32) (w 0x1c14185829c865b 0x5d4427429d8dbe 0x1c4c5aa886682eb 0x1b7c35786d3053a))) (q (q (w 0x90c391870504d6 0xa7610286bd0b9e 0xc2e0bd8b3105f9 0xdce10286b1053a) (w 0x1b4a1c4c17b12c1 0xf3e38b865b167e 0x1521edc39b0e46 0xf6c17a871515e2)) (q (w 0x6b451e82b1058a 0x1c14135829d0e32 0x18541ff82430546 0xe0c34486bd0b9e) (w 0x1b7a14ec20506e6 0x1c140f5c71903d6 0x89c1b986bd0c2a 0x16ec2f043eb853a)))) (q (q (q (w 0x1a41db80eb030a 0x1c4c08380e30562 0x1c6438e83db035a 0x1af42e7861507fe) (w 0x1c141358157044e 0x90c1b9829d07d6 0x55e0518107840a 0x55c0b181610895)) (q (w 0x55e36f81070546 0x1b1c36982730141 0x1c5c10c8601005a 0x41c121802d8e46) (w 0x28636f81570e0a 0x147430641578d62 0xe6c24387190032 0xe0c332810702c3))) (q (q (w 0x121c1a2415782ae 0x1c5421480c5092e 0x19941518719022a 0x1ac40ab82050706) (w 0x1c8a0abc1070142 0x58e0be80238046 0x2843828157167e 0x51a050c2050486)) (q (w 0x5840114157875e 0x1ac41c186650e0a 0x2840ab8b3f02fa 0x8e1218205020e) (w 0x4543588b31028d 0x89c0bd8107022b 0x8e01182050142 0x1a12050c87f021d))))) (q (q (q (q (w 0x4644aa81390122 0x46619c8660820f 0x143c1b883930a69 0x5860fb81a082af) (w 0x80442c823b163d 0x4120c2c1571666 0x1b7c30d80e90b9a 0x2172082c1c90cce)) (q (w 0x414120871501ae 0x1654162870504d6 0x5f415a83f707de 0x273436f89f30636) (w 0x2ccc0bd874b021e 0x8c1ff818502ae 0xa82082c6b1040a 0x5820c2c1970532))) (q (q (w 0x1ac40158185057a 0x8043a58b33020a 0x8c10282a302ae 0xf040a8823e8057) (w 0xcb401541058e12 0x5ec00282c282a3 0x1c1409285bc82af 0xe6c0a88b3f02fa)) (q (w 0x55c01583ff0142 0x1aa20a8c2050046 0xd0c1f985f1000e 0x2cfc4fd83ab08ea) (w 0x43c1888ba702e2 0x1d4083874b1666 0x8c151802b02a2 0x5cc415402b840a)))) (q (q (q (w 0xc7424b841b12aa 0x3141ab84870c1a 0xa8c18883830cca 0x9e407f8400820f) (w 0x1af430a87050046 0x81401583830d12 0x2140b140db81b6 0x1c540f58055067e)) (q (w 0x28f415882c505ea 0x63c1518719035a 0x1af430a83ff0046 0x81401583830d12) (w 0x21606d870504d6 0x55206dc10702a5 0x1b02083c6df0412 0xac08341518626))) (q (q (w 0x1c62011c0230d62 0x21401183d301b6 0x23a011c02b040a 0x49430b40858f46) (w 0x2584598808f8e2e 0x8fc323808481b7 0x2584113802b01b6 0x454102802302f6)) (q (w 0xac011817b044e 0x116c38b4023840a 0x11bc391816b0057 0x8c382872109c2) (w 0xc54094864e810b 0x1a7c09a87210f5e 0x36e042802300b2 0x3ec22c867b0e2d))))))) (q (q (q (w 0x21436980db0e2a 0x20a042c7050e42 0xa7c069408381d6 0x9e1d180270096) (w 0x2140118459009d 0x674141821c81a7 0x102426483dd06fa 0x1ac41d180e10396)) (q (w 0x38402480670dbe 0x34c3588027009e 0xa8c01180670dbe 0xfbc0a24027810a) (w 0x255424a831b0aee 0x133c45d88b08093 0x12ac0eb839e80cf 0x60a042c4cf095a))) (q (q (w 0x1642069c3830d12 0x2140d085790c86 0xdf2042c46b0e96 0x2140cd83a70c86) (w 0x16442ac80d2810b 0x12438a87af099a 0x9c04284870e96 0x11ac22c82a30046)) (q (w 0xee454485968093 0x150c2a382c50ab2 0x1854243826b15a2 0x245c1c186890d7a) (w 0x121c2a383b912aa 0x2161c1868904d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,17531416866987303042629638),(2,1761313),(6,16644522015),(7,51513710409124042249651836107134205999),(10,7637672708778065272974),(12,129207314276466),(13,37783101309035419481268255),(14,626472924403049035414726164632),(15,1085481319917690911),(16,14161666199),(17,129208052826167),(18,968387732626915470),(19,136355213951031),(20,932345738648887327),(21,1286234),(22,76170369929580572175499295),(23,986407080079597715),(24,136904701501641),(25,164378196393990),(26,8486470661086244921458),(27,465521978768795551508016021619),(28,8782565639842110285384908540207126),(32,58830448975883),(33,9298240006267967348906),(34,14698537099),(35,11437499269896189689875),(36,1139539910824190007),(37,1058472920454709362),(38,10551749296938616569873),(39,129208120197234),(40,940943842255763620476385353773),(41,139104395567159),(42,100065759387671),(43,9003029041347177382002),(44,413),(46,16979836961),(48,14698094737),(49,2332729662324020583085567151235103),(51,9187519004480456212649),(52,3800385095994014294027),(54,10551893424771143294983),(57,71032878373021100350234738),(58,1085496716705767610),(59,17044175241230),(60,120407127719969),(61,1612416773058781282),(62,262474420308425731350280232983),(63,986407080079646867),(64,409860003831472142),(65,11437373169107428827143),(66,616563963405992317276528271415),(67,13355924648407215857675),(68,9335137998015014060238),(69,886401642377635721902182293551),(70,1139547609620742258),(71,981870488391966779),(72,968390482010407065),(73,86871082541087),(74,8670901992204095709206),(75,1058472920589369458),(76,9187460451637516640371),(78,174853943860758061789782760731833536081971892958446160900102897681),(79,1914056233065988110),(80,9335174030111171952847),(81,129207314800754),(82,416),(83,981886981066383391),(85,968390482211733654),(87,1121523315506864242),(89,1121528813870317682),(90,225331384312115152915699851293),(95,9298280541963484323955),(97,8043492070648114241595),(98,8338914727845095194738),(99,71032730763038616022237231),(100,63473070155292609173970966),(101,9187564034427402395801),(102,16624648679265192862998538),(103,8523382168573398212631),(104,950359589014364275),(106,9187564045424532250829),(110,61481906586361469475084013708197158942),(112,1058472920723660914),(113,11437373171306787553299),(115,1121528813870022824),(118,127007485706326),(119,517972787932028935),(120,26297162157928485549760526),(122,76473745654661373983580336),(123,1360118426701742121),(124,136903090692231),(126,139104932995186),(127,9298280541962410467443),(128,9298244509318241706126),(129,1414163272303001611),(130,8043618148895813091386),(132,36574175471421784959795225),(133,1053968764427460658),(134,129208120205519),(135,1139547611097555148),(137,1058470171138678830),(139,93695994163116321102151711),(140,968387733029593223),(143,421969244703354975981790823339307602886662),(145,34760565182894980355907613),(146,119857236893723),(150,10551947481160811274251),(151,1139537714016346311),(152,7504776311600451459777818459037702),(153,4427475311459307946008),(155,837769593967050778),(156,9187446934790850691186),(157,128655343083563),(158,8523382169133892862102),(159,1058466323049701515),(160,981902378994130975),(161,139103926280399),(163,86871888511009),(164,8523382168583398432918),(165,1139547609016713330),(166,8485984209099603533871),(167,1121520566727778418),(168,86871954931736),(169,119861197521010),(172,517290349550174368700421426915617247027247),(173,355810211233259546),(174,64987363700540057837625366),(178,1288047087694594062),(179,62266542601589531305304086),(180,1288046537603203086),(182,127008291610738),(183,12618117929806504124441),(186,118208037003343),(187,11437526309087280939033),(188,389324404664698830578083149166215768039447),(190,138550948626493),(191,837756402578751502),(192,86871620321313),(195,132505043935377),(197,71032915243979706371031154),(204,222104838832168),(209,8522940745992001486887),(211,409868250168680467),(212,13208413748962376736809),(213,72846451641938078321229871),(217,15533140412437671641110),(218,1135039612953878747),(219,9187537021624724111406),(220,1035891143395065898),(221,702620371849437243),(222,127004801294382),(223,31736221446968253834412038),(224,1531950),(225,108202698242195238399959087),(226,307043890308155370335036063782),(234,1058466323184050376),(236,128650578813027),(237,1121523864994152632),(238,75264635318065312367788238),(239,319903810948424822068940415737287215726639),(240,1040455771018895529),(241,76473745614121274043719713),(242,47834259308566),(243,128103306305670),(248,68727060914236),(253,120407127375905),(255,68177439154259),(259,63779392602162),(261,4612203994514123972650),(264,12618117929805699014681),(265,4036922185888840249218562394648995687376961574),(267,344405803063988875593930018472252611715119),(268,3357573164031870754841),(269,13356005718149585920045),(271,4169428061659701960721),(272,136905372786861),(275,704545),(277,1794076),(279,65893319920805887462334490),(283,36574175471406391864254511),(284,139104396075177),(286,8338860649461973041266),(287,428),(290,5050854846392788943917650935169062),(291,26296202859673312393682958),(296,932323194030407702),(297,4132304886632550826000),(298,1035947225468428422),(299,16978739216),(300,5132063720527393682783611403034671),(303,797231703320035375),(305,14020660505390407884907),(307,1139537714016280778),(308,932353976664580118),(311,1121525515335426255),(312,282282669899700414925699801114),(313,119300702855191),(314,51509917566327511716527200114661572614),(315,211686776753012753),(317,968387732828209286),(318,391843406298734606),(319,100617327632498),(320,127008090284239),(322,86446239810636085341716511),(326,76473745650164371560136818),(328,139103724822642),(331,8855491060922825105507),(333,1139547610426310770),(336,9187523502580377649304),(342,93696215596118192817561625),(345,896306371617738378730550288463),(346,981886983817388059),(347,616566986015761324875837227055),(348,75264303285687431254130735),(349,1058464123824816270),(351,76473745587089785239273586),(352,119859249930267),(359,376862),(360,58830449360938),(361,16979845273),(362,136904768413849),(365,139100703416347),(369,1135044011470176475),(370,16980336668),(371,5050852361140989566391968971669528),(372,86743637538542289527496718),(373,932331994753646625),(377,1121528813870309583),(379,1117001568769474638),(380,16644522142),(381,517973337956999210),(382,102265185861665),(383,5132063720829772909830683879923826),(387,2914833287466285522969),(389,136901681201185),(391,9335174029561348718773),(392,102266796490799),(393,1286297),(395,136904701599951),(399,270248416054075421),(401,1139537156407230480),(402,846787561083497463969036558358),(403,71032952232041246001872943),(407,1058464123824816143),(408,83566574952471),(409,916177787546131378791088799762),(410,1139543212648358045),(413,76171477306278366437564558),(414,963870377963151374),(415,100066229723159),(416,23576710133417695275835402),(419,1121525515335147634),(421,124258908258418),(422,8892389116448727556210),(424,13892845710),(426,8670987641972487200814),(427,120410953375858),(429,1139547609352282265),(430,1139490424008990743),(432,10552469966337551360026),(434,13208954233699454214182),(435,1253404),(436,224307956056143),(437,284758549830683712087677796358),(438,19109822793423367188100046196108943382),(439,195611150781955346336275677201),(443,8671010108833265868823),(444,1062978718434410635),(447,8670987639222432776239),(449,420),(450,16644522030),(452,16711901217),(453,69823103872524109310328863),(454,69823804979453883109654575),(455,8707921672960638025775),(456,927828387811295254),(459,128657491878086),(460,131951059410991),(461,8670987648569691291695),(464,134154512908402),(465,129208120270962),(466,9187564043226314096687),(470,15705333875),(471,16711393313),(472,8523413693780991590447),(473,12322780866295170981919),(474,139104933027954),(477,1693419988130136120),(479,1040455772629164078),(481,108206498352553511121895439),(483,102265185034287),(485,136904701567183),(486,5132066196407472397690141375299699),(487,94909864300169235901407282),(488,1693419988130267224),(490,117112149532786),(491,1693419988130267192),(492,421997657215505529257503794614824891318303),(494,120410684416114),(495,208915598770236),(497,1657386792527921200),(498,1711436585663037500),(504,1135041810433212531),(508,17594266599438),(510,136904835915995),(511,15436898419),(512,1121522765482541256),(513,124259512524914),(515,30790016974870),(519,1121514518004048022),(539,136903761952921),(543,1135044010866049139),(544,424),(546,15168348274),(548,563016481593032760),(549,17594266632214),(551,128658296430691),(552,940939013525403965817992208413),(558,16980336840),(561,1135039063265132746),(564,1121520566459342962),(572,1121528812594897041),(574,86445796845599329597259807),(576,355810211233259542),(590,972895729294139506),(594,1121515066753458290),(595,139104395845792),(599,111834272426527470155358258),(608,1017933926738862194),(621,136899802136609),(622,71032915275520298536501362),(629,1139547610090717298),(635,517972787932479526),(643,63779392733266),(651,1058458625931436205),(652,1053968764359983142),(659,8486430115495793778730),(663,1139547610090455154),(664,1085496717980836020),(668,75264635300050911911919730),(669,114852565067381536404766771),(678,986407080079450226),(679,1099002568590942322),(690,896306371543924372040243961903),(691,13893156879),(692,921139219441970303187357696050),(696,986406526230118514),(697,8634112154473709068347),(698,481918149437308975),(705,623994324019996184319509495980),(710,8338910223695174844530),(711,9335174026812368273522),(720,37781108826483329887191071),(722,26391433527334),(724,463901001410535438),(728,1121528814138876111),(730,132506722181320),(735,213308745809960),(736,34456525915544702910005266),(737,222652312666118),(738,224851335921670),(741,1540347076943732758),(742,3514655),(743,3547451),(744,977398780709625990),(750,94909310897861870236352559),(756,220455571390504),(758,164380478373928),(762,463901001343385614),(764,3318099),(765,94909975052706117683920943),(766,1121514518809354390),(767,69823546729544850863652978),(768,563012631691485213),(769,3547439),(771,129206508986507),(772,9187537018878160076914),(774,13208332681418425950255),(775,129207784136843),(777,76171514199764863649734771),(778,3547447),(783,76473745587107379573063794),(784,10551929453568162258970),(786,986407080079573106),(787,616562451916671906465533198450),(788,1139547610493419634),(794,409845160357371918),(797,3514703),(798,3187027),(799,1121520566325100658),(803,3514711),(805,481918149437284378),(806,1053962166820683855),(809,3514715),(818,3449191),(820,1612345298024603689),(821,9298244500520806252700),(825,16175136817),(826,108207494967663784778072111),(827,4243233054552609906714),(828,7748434218219788238904),(830,1040455773166624950),(835,9298275992726473170974),(836,3449203),(837,8634112154473641828406),(838,91277847448039477437923375),(846,1139543212648259801),(848,68727597850684),(855,11585118260681968443421),(856,1302574),(862,432),(881,963870386419859479),(891,569514684466311517818929283094),(920,8043744286519219970071),(932,11142342353119804121105),(933,16711885004),(942,129207314800782),(944,3099395317540793450536),(945,3481959),(954,129206509478030),(955,3547423),(961,13892698183),(972,1015898),(977,16711418009),(978,3449143),(983,2072776),(984,3481903),(985,1914056233065955342),(989,1499182),(999,3416411),(1004,127008023109774),(1010,1302582),(1012,8633787858466026315806),(1013,10551803340134145040398),(1014,118211795427475),(1016,1121522765751066831),(1019,127007485706375),(1021,1121528812863414441),(1030,1918659564040838266886),(1031,32340684347767820887670790),(1033,3416435),(1037,1139543212648317098),(1038,3481963),(1040,3416427),(1051,86441553801710807428620317),(1054,13288718414),(1056,118211393167510),(1068,1794248),(1069,1638490),(1070,136903627784342),(1073,1044953869195321459),(1074,138554640253160),(1075,16107307087),(1078,136905372786864),(1083,10551947463568558104593),(1084,1040449725517127830),(1099,16107815056),(1104,138546586230899),(1106,9187577558973267239112),(1109,1135039063265132749),(1110,13208413754460270772294),(1113,1040450275608043655),(1114,1121523315976364201),(1126,891425031574052344718489616454),(1127,12765664862997775466522),(1131,11437373169657520209951),(1133,1310809),(1136,136905372827879),(1141,1135044011470176487),(1146,9150638968851158327395),(1149,1040450275608092807),(1151,9298240006267967471818),(1153,118207567044691),(1155,1558295504352436253),(1158,14020088512500852465771),(1165,1121523315976626377),(1173,1085496717980950733),(1174,198465338834984),(1184,1135039612953878729),(1190,1121523315238314134),(1192,1085496717980852429),(1194,136903762043084),(1195,1121523315976560841),(1198,1139547610493149365),(1200,16711901344),(1202,1612416766616059942),(1203,108208048433055081739894822),(1220,9298240006267967594703),(1221,13651153627726985224245),(1224,129207784562827),(1227,10551929453568162258958),(1236,1135039612953886923),(1243,139104396075184),(1248,1121523315305160857),(1252,1121528814138884313),(1254,9298280541962477576307),(1256,16980582617),(1259,139104932995288),(1262,16980582560),(1272,1824007878944710662),(1273,1638557),(1278,129207784546474),(1280,86871888822305),(1300,138554573168812),(1310,11437499272096421175334),(1316,9298244509316563935374),(1317,11585118260682304167978),(1320,1035947225669755014),(1322,136905372827849),(1327,113260301246479),(1331,119853948723275),(1344,130304208887976),(1347,13577348635934797389872),(1351,13355929156955920621615),(1359,111829881547431942942285874),(1366,7600878300365559554063),(1377,9150404784419448447030),(1382,103367622207080622914215958),(1384,11437499272096421175318),(1388,136351656902713),(1394,11437373169657520111647),(1405,1067448230181216398),(1406,9298240006267967193133),(1407,1058470171944239243),(1410,129207314800655),(1415,1085496717511073962),(1420,1751930493697449994),(1422,16979796113),(1424,1612416773058781222),(1425,891425031574052344718489354278),(1427,16175014064),(1428,6288294709540321106910483858055195),(1430,299598718729367594470465421318),(1431,16174678176),(1432,16711418013),(1433,16711778464),(1435,8195009592078595304595239553302568),(1436,1823983689688825871),(1439,16711409821),(1441,113813010768017),(1448,1010267275345448851108805279782),(1450,16711393425),(1452,136905372278929),(1455,126458200178759),(1456,1085496717980688557),(1461,113259361722383),(1464,1121528813870317752),(1472,1139547611097522381),(1474,108203104088588605979025455),(1478,7637843846113057095727),(1480,14905478146905801613352),(1483,2072781),(1484,129208120172751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa8c36f81790129 0x9c35e87770046 0x20c0988716812b 0x1af41c186150d12) (w 0x682069c26b044e 0x10dc5b889c105ae 0x3ae309841681b7 0x235c03b82df00c5)) (q (w 0x297c07485a1022e 0x1af430a826b0dbe 0x8c086809480c7 0x2cfc04740778e0a) (w 0xf2c38a870500ee 0x1de0118027021a 0x1ac2047c3af05d5 0x1dc382830b01a6))) (q (q (w 0x9c086849909c2 0x9d431040778046 0x5d438a806301d2 0x173c03686af0da6) (w 0x9ac35e87770c2a 0x1c8c38e87130dbe 0x12401184990e0a 0x2bfc005406380ee)) (q (w 0x1b603f808511f6 0x122c2a183fd10c5 0x1c5404185c30cba 0x7a422b874b00da) (w 0x4dc17081030242 0xa8c59f817d0da6 0x1c8c011849909c2 0x1854382826b0092)))) (q (q (q (w 0xe0c34486bd0b9e 0x173c35883cf004e 0x1c14391826b0d7a 0x18e03180270092) (w 0x131c4e48049087d 0x12603180270046 0x9c1c480a70dbd 0x18e3588049044e)) (q (w 0x1c14031896101a5 0x9c011849909c2 0x18fa024c04902f6 0xd5418d406387aa) (w 0x8f402580630c4e 0x6dc1df81130016 0x12e1d189571312 0x1b7c0c8837702cd))) (q (q (w 0xa843588b3300c2 0x137418d84cd0572 0x2624033860906ea 0x163c02780e1015e) (w 0xa8c01180270746 0x31c18d406d8092 0xe3a031c00900c6 0x67c18c80778a46)) (q (w 0x62c2c6828307c2 0x26244ab804b00c6 0x7ea025c3a30b1e 0x124036804f0d62) (w 0xe0423140638046 0xc9c0cd807680ff 0xdfc1ba831b099a 0xe8c2c780e100fe))))) (q (q (q (q (w 0xc640cf858280ef 0x62c2c683e10506 0x240ef407f8746 0x1dc1d1807f000e) (w 0x1b4002804b00c6 0xa8c01180270b1e 0x25c059404b8092 0xe8c02583470a62)) (q (w 0x8e01180270092 0x1ddc36f82db0c41 0x10c401740278d7a 0x12e3c184f68093) (w 0x8aa031c2970e71 0x173c39182cf0d5e 0x1164382826b0d7a 0x1c5404c88a480db))) (q (q (w 0x342a18a9f0ab2 0x1b7c38b871b089e 0x8c1c186890e32 0x1c14135806d0d62) (w 0x1fe21481dc80ef 0x6a42ae83210ec1 0xfa403f8721115a 0x156428185010772)) (q (w 0x15cc32684af0a8e 0x1c74389871b089e 0x9ac33282a30e32 0x1b401183830d12) (w 0x172036c0770e0a 0x3406e40778d62 0x20e3588023011e 0xf140e681b11019)))) (q (q (q (w 0x151c2b084f7093e 0x15cc5af821b010e 0x1c8c389871b089e 0x208433282a30e32) (w 0xe0c344826b014a 0x1a342948a8e810b 0x1c7438d844f0cea 0x180c38282a30e32)) (q (w 0x20841c186650d7a 0x1b60368023014a 0x60368001059d 0x18840958011023d) (w 0x4608b80e9132e 0x1eba043c715059e 0xeb400080871236 0x1ddc382806d0932))) (q (q (w 0x1dc01186bd0c2a 0xf2c0ba87128003 0x1abc00886d30e2a 0x1c8c38e86df001a) (w 0x1ddc000806d0932 0x9ac35e85cf0c2a 0x32000c6b10e0a 0x1b7c17e80119662)) (q (w 0x1ac4000806d82f6 0x177417287228003 0x9ac00d8677023a 0x1c1438e871b0dbe) (w 0x8c00086bd0b9e 0x1164237812480ef 0x8c000871b0cee 0x2cc439040878e0a)))))) (q (q (q (q (q (w 0x1c8c2fd8189121a 0x16434f871d0e36 0x8c00086bd0b9e 0x21c382826b00ee) (w 0xafc14a830e8003 0x401182a30a5e 0x2a3c29483d080ef 0xa9424385590b4a)) (q (w 0x1a5433c834b0742 0x7cc052882100b2 0x274414d408784c2 0xe1403bc0770926) (w 0x842047c0010046 0x98c38e40958346 0x8c02c869f0e36 0x29e0478313012f))) (q (q (w 0x1b7c04b82190055 0x29c35886c70e0a 0x23e1e3802b811e 0x1c6c36f801b0e45) (w 0x8c0a1401b8e3a 0x11bc0dd8798812f 0x1c8412c80970e26 0x23c01587050e36)) (q (w 0x27204bc0230b36 0x7cc1cc86b9150e 0x8dc0ac409d89fe 0x159438b806115b2) (w 0x27604e8b430e26 0x1c8c27f84e906be 0x110404780010e42 0x1af4301869f0d02)))) (q (q (q (w 0x7cc38e80a51042 0x8c04b80590e36 0xae01587050546 0x8c015800100ed) (w 0x2cfc0be83de80ef 0x13fc02c869f011e 0x1c7438d80770e46 0xbe2015c0230056)) (q (w 0xac0008147075e 0x172c04340778d62 0x1543638407083e 0x1c8436f82d315b2) (w 0x1c7438282a3001a 0x89c11f86470e36 0x401180770056 0x21e015817b13ba))) (q (q (w 0x1104151809d0e41 0x180c02c869f0d02 0x13fc274835f0d7a 0x29441081f30e3a) (w 0x1c8c0be81f0811f 0x1c8c00d808f1662 0x438e871b010e 0x1dc015817b0e0a)) (q (w 0xbfc38940018046 0x6e38b871b029a 0x28f419f81230da5 0x1af430a82a315a2) (w 0x1c5410b801a8057 0x18543908719055a 0x2b6401586c70d7a 0x1b7c1c282a305a6))))) (q (q (q (q (w 0x1c14011871b001a 0x107c192401b8002 0x6c148871500aa 0xb4c56c86c70056) (w 0x1b7c1c2823f0c8e 0xa8c382871b0e42 0x131200dc00d0046 0x6b4109402b925a)) (q (w 0x1c6c38c844f03e6 0xe0c05288210cca 0xee4139841680ab 0x9c2a386df0e2a) (w 0x1a24011844f0d62 0x2b4406b826b0706 0x15438286bd0c2a 0x9e382859b0046))) (q (q (w 0x7bc17d821505c1 0x15a4334868f0bd2 0x42c38c844f051e 0x199435e85cf0e36) (w 0x9c03bc3830d12 0x166c011870504d6 0x407e801b0b02 0x36c00e40278036)) (q (w 0x9c2638b810e96 0x6c00080530546 0x8c02a86b0803b 0x9ac46b86df0b36) (w 0x89c35e86150e0a 0x1c141358077003a 0x8c00d85810b36 0xa4c046861e804f)))) (q (q (q (w 0x14bc15f853907da 0x124c01383b509d6 0x1400d80230546 0x6f42e84027803a) (w 0xe9425584a7090a 0x8c15183ad095a 0x131c00e800502f6 0x1de000801b004e)) (q (w 0x18a40f183150b69 0x7401384c700ee 0x42a00dc0010036 0x1b1a00ec7211142) (w 0x35c06c87150bfa 0x9e1358ad111ae 0x17e422581270791 0xf640cc80d90432))) (q (q (w 0xee401386690266 0x157c2b0821b0a8e 0x1c6422787230dbe 0x18543bb871b0216) (w 0x29441086650d7a 0xe0c344826b0b02 0x167454740278d62 0x42c22780550aea)) (q (w 0x9ac05288210e36 0x21438a40558e0a 0xa8c2b9855900fe 0x1dc041802680ef) (w 0x9ac2a3801d0772 0xe0c3448705089e 0x15200ec0230036 0x26a200ec01d0046))))))) (q (q (q (q (q (q (w 0xeac1d4831d12ca 0x1c14171802c804f 0x3400d80230002 0x1ac4016c6df003a) (w 0x70c03781be80ab 0x38c013871300d2 0xa8c06280510e2a 0x185402c869f0926)) (q (w 0x29441083830cca 0x292c0d686030d1a 0x16c39186bd0b9e 0x1c1438d81f30bea) (w 0x154011801b0e32 0x1212028c01d0002 0x1c5c42c80b106b2 0x1c4c5b5814d031a))) (q (q (w 0x494325406980b6 0x2cfc028806f82fa 0x92402d80690676 0x1c640f9868d0bea) (w 0x1af430180010e36 0x15438280230036 0x4436f402d805a 0x5ec00e86b1028e)) (q (w 0xab40a84011805a 0x185400686ed0dce 0x51c00882270d7a 0x51c598801d005a) (w 0x36016817b003a 0x92402d833b00d1 0x1c640f9868d0bea 0x180c00087050e36)))) (q (q (q (w 0x44011801b0d7a 0x2584037400d801a 0x6c382871b1662 0x5ec008800d0046) (w 0x2164092400d805a 0x1c144f9817d0c96 0x8c00d800d1282 0xe14011871b0002)) (q (w 0xb3404a81768023 0x8fc32386bd0c2a 0x42016c41f003b 0x6c000800d11d6) (w 0x3637980018046 0x2643d740118f76 0x3418682f88037 0x14600087e48047))) (q (q (w 0x99a02ac3110021 0x30c082406986f6 0x26441bf835f08de 0xe6c011801b0e2a) (w 0x1b4a037c01107fe 0x1fe35c807796aa 0x173c02f87cf08a2 0x1af404080a50d3e)) (q (w 0x1b7c391871700b2 0x1bc38280110046 0x1be00883ff0736 0x11bc1d5805b02fd) (w 0x1d2c314828d06a6 0x20e0378023172e 0x1fa042c06f0145 0x44040860100be))))) (q (q (q (q (w 0x1c8c38b87050046 0x214041806f0dbe 0x1b7c1c5871680df 0x13c037810d00ff) (w 0x136a037c06f021a 0x8c0378081875e 0xd7c16d836080df 0x82c16885cd0e46)) (q (w 0x1c6c09d844f047e 0x4403787190dbe 0xb0413840838e3a 0x4400087050e36) (w 0x9fc1ee814a8003 0x11607c80450016 0x20c018845d00fd 0xc7c369407f8046))) (q (q (w 0x1d2435c8b5502fa 0x1af430187050276 0x1fc041c0230022 0x229203fc06f0e3a) (w 0x13ac02b80211082 0x50c1da84670926 0x20c38e4021808a 0x154037807f0042)) (q (w 0xa2010c6df0046 0x840118055075e 0x28439140218dbe 0xa601183ff0042) (w 0x6e4160835f06c1 0x8fc2e6871b0276 0x35408740578022 0xeb445a80e680df)))) (q (q (q (w 0xbcc263895d00de 0x8403a810e80df 0x9541cb407f8046 0x11403f849309d6) (w 0x8c02a80f913ae 0x127413d40458042 0x15407c89550272 0x275c4e6407f8046)) (q (w 0x97a041c7f110b2 0xeb40f083a90152 0x16c4436806f1352 0x258404184c70442) (w 0xeac0548b8c8107 0x129c00d80f514a2 0xad4117401b93ae 0x6c0a080ff13e6))) (q (q (w 0x84041802901f2 0x6e008802300aa 0x154010808300ad 0x6e008801b0046) (w 0x131c2d8806f10c9 0x8401180550036 0xd0c12d8b8c8037 0x6842888a550a6a)) (q (w 0x1d2c03f87fb094a 0x4402a80f900ea 0x2014c0210046 0x8c022802905c6) (w 0x2ca000c01b0042 0x426380310b6a 0x1b7c01080230036 0x602880230102)))))) (q (q (q (q (q (w 0x6e17c8b55112e 0x1b7c52f87eb0da5 0x173400d80010e0a 0x1b7a00dc011047e) (w 0x17340008705050a 0x6a010c011047e 0x1e8a00dc00d061a 0x1b400d4023832a)) (q (w 0x297c0bf401b80a2 0xa600883130002 0x420084591399 0x841ab84290036) (w 0xbe40ae80d710ba 0x11f2010c0010022 0x1c5411f85cd0002 0xa400880210003))) (q (q (w 0x146c0d040218dbe 0x2e043a587fb11c2 0x3405f84c712ba 0x417c80210036) (w 0x131c00682d50022 0x617c801b0042 0x2cc3a5839511c1 0x8400082f90036)) (q (w 0x14417c830b0dbe 0x1c5c56686c68003 0x4616e8000801b 0x6e38e8a870e41) (w 0x2010c3010001 0x80c000402983fa 0x11617780008063 0x2028c01103f1)))) (q (q (q (w 0x7040004055860a 0x1b6184800080af 0x2037c2ed0001 0x4fc00040758606) (w 0x20628b800080ff 0x2041c0110b81 0x44001408596c2 0x601b80008007)) (q (w 0xe201bc01100f9 0x1a2c2a340118022 0xe606f80b90176 0x13042a784450afd) (w 0x1c0c561854080fb 0x23d439d40878d16 0x194c4678730811b 0x23e38a823f0896))) (q (q (w 0x2c641a0866d1199 0x40403d83aa812b 0x2d540c0407b8912 0x20dc38b40979402) (w 0x2c142fa40998de6 0x15c38c86f30a4e 0x1b7c07886f2813b 0x28e38a8a5f16be)) (q (w 0x29e0d683c30be9 0x1c6439086f30a4e 0x15c220876303d2 0xdc0b240a98e3a) (w 0x1c8405386f2806f 0x1c7422087630e32 0xdc1fc40a78a4e 0x13cc27e801a806f))))) (q (q (q (q (w 0x1c6437980370452 0x8fc2e686df09c2 0xffc05380590d02 0x1c6a00dc0a900ae) (w 0x1c6439086f30116 0x1c7422087630117 0x95a00dc0570036 0x1c64390821f055a)) (q (w 0x15c1c187a50dbe 0x29e38e86f3044e 0x10c02240af8036 0x6b415882610087) (w 0x1b7c38c808b01d2 0x1c74220876307fe 0x89c37983830f4a 0x15c05480af0036))) (q (q (w 0x1c5441b80768037 0x1d743ba83cd0e2e 0x138401b805b14be 0x1b7c11f85cd0036) (w 0x22e02b86f30e32 0x3a4363840f0e29 0x7141b680d701b2 0x19d428c84bb063a)) (q (w 0x6b435c808b0e36 0x1b7c38c86f3043e 0x11043b1859b0036 0x23a045c71d00ae) (w 0x2ca416282c705ce 0x9340cc82650556 0x11043d885a5049e 0x23e0d683830f4a)))) (q (q (q (w 0x23c0f48afd00a1 0xd7c0d38b390bee 0x26243ba871711fe 0xdc02d8a5f00ca) (w 0x173427083ff0e32 0x23e36f86f3047e 0xacc13286410665 0x3a41a0880f0b8a)) (q (w 0x7d41b6803901ca 0x82c27b84b90976 0x1c6c33a844f035a 0x11043b187190e46) (w 0x204c41086f30153 0x1c7404786df014a 0x6e00d80570116 0x169407b8b391721))) (q (q (w 0x6b422087b10bea 0x22c0f480428117 0xac4130826d04ca 0xffc38c81ad15ca) (w 0x89c07483830f4a 0x1c7436f80570de6 0xac4194836a8087 0x6b410584f70976)) (q (w 0x1c64391871b0cea 0x89c02b80e90117 0x1e9422087630de6 0x17402186df0706) (w 0x682047c01b0e3a 0x23c1ff80850472 0x9942ae810a815f 0xdb401c80e5101e)))))))) (q (q (q (q (q (q (q (w 0x6b425e84f7038a 0x1c84379871b0cea 0x11043b186df0e32 0x2bc058c3830d12) (w 0x272057c0570b36 0x28440d808903d2 0x2c8c58c866c8113 0x7140e3836d03ea)) (q (w 0x6b4029860d0342 0x1c64379871b089e 0x1d8c2cd85250dbe 0xb6406540538882) (w 0x1afa04ec6cd0e2a 0x22402940a196b2 0xffc02b80af0b02 0x173401b4053811e))) (q (q (w 0xd940124037847e 0x6b4220876301ae 0x181c005402580b6 0x1ae408c80910fda) (w 0x97435c408995b2 0x254404482af004a 0x6b4270803700be 0x9602b83830f4a)) (q (w 0x2b9456c81870d71 0x68452f80250e2a 0x1e941ff808f010a 0xdc02f81ad0706) (w 0x1b7c38c805709c2 0xb2415540258de6 0x6a40cc408984ca 0x7d40f684890b86)))) (q (q (q (w 0x17d401b803901ca 0x1a24220876307f2 0xe0c3d281ad0112 0x11043b18026815f) (w 0x7d42e28b50804f 0x17d401c80e503a2 0xe0c34483f90b52 0x11043b181ad0942)) (q (w 0x18f44f883c88073 0xd3c261866d0cde 0x11241eb820707ce 0x1a540d282a70552) (w 0x2ce072855b00b2 0x203c16581d107ad 0x2cc0448233046a 0x2ee3c185188173))) (q (q (w 0x6b4057805b14be 0x16c03882f6815f 0x1cfc3068039063a 0x1d8c29280af011a) (w 0x15c38c808d8882 0x141401e880c815f 0x17d417d82d101de 0x4c33985a8807b)) (q (w 0x12d4136803d101e 0x6a430685430112 0x1bbc3f481ad170a 0x1b9c34386ed0dd2) (w 0x1e942208763015e 0x4e02b83830d12 0x304001828b0d41 0x6bc00b84f68007))))) (q (q (q (q (w 0xfe40b280410006 0x1a242a1823f0b9a 0xcec55640038706 0x2b0c37e800300b6) (w 0x21c381868b0e02 0x1a2400986fb0db6 0x23c02b80250706 0x2554122400380a6)) (q (w 0xac416280e90e2a 0xe0c3d281ad0556 0x74c572401780ae 0x128459183490656) (w 0x259a012c1ad0c1a 0x105c20c83f1063a 0x35c074871512aa 0x1c52020c057035a))) (q (q (w 0x128c0f284b503b6 0x297a043c4410ec6 0x14fc043831d0ace 0x1714337862f004a) (w 0x1ac2c085251672 0x138401b807100ca 0xabc162801704da 0x1e9422087630082)) (q (w 0x10602b81ad0706 0xfe44cb80d90139 0x282044c23f0b9a 0x15c044809d80be) (w 0x21402980410342 0xffc04780030a62 0x122401c40418dbe 0x6b40134039806e)))) (q (q (q (w 0xf2042c05700b6 0x2f41448669101e 0x25422582af0562 0x12245c284f70692) (w 0x19404287290e5e 0x6b401c806b00e2 0x11043b185810a4a 0xf602b83830f4a)) (q (w 0xfc42c884b50ce9 0x1c543668431082e 0xfe44cb80d701b2 0x11043b1823f0b9a) (w 0xe1a042c03d00ae 0x79c0888343005e 0x405680070012 0x88c540822515f6))) (q (q (w 0xeac08085350632 0x292412d84790752 0x27439386bf0342 0x21402d807100be) (w 0xaa000c057007a 0x16a42fa81d103da 0x261dc8506800f 0x9e02d80270dcd)) (q (w 0x1c013839d0dc1 0x2e1430683491316 0x1ba437787e9035a 0x1d8c34480010dce) (w 0x15c02084410706 0xc2c080530a4a 0x94a000c6f3011e 0x16a42fa81cf041a)))))) (q (q (q (q (q (w 0x1c400f87128007 0x24c56c809b0006 0xac413282af0a4a 0x89c07483830f4a) (w 0x1e3798057035a 0x83401f85ed00a1 0x16a42fa8169039e 0x7e270822701d2)) (q (w 0x14fc043831d1079 0x1714337862f004a 0x1ac03880651672 0x1604298801f00b6) (w 0xb141368265000e 0x1d8c3d282af0562 0x8fc22083830b9a 0x3a42928057035a))) (q (q (w 0xffc00082270de6 0xa003c719011e 0xe29280930136 0x16c03880bb0e25) (w 0xabc15882650006 0x89c37980e9035a 0x1c6402b83830f4a 0x1b7c000808f000e)) (q (w 0x1e1a483408003 0x110200fc1ad0b49 0xcc0284027813e 0x14ec391402b807e) (w 0xbc43178671004a 0x98413680450b8a 0x13cc4fe84fd002e 0x1a7c1ff801f03d2)))) (q (q (q (w 0x1e94220876300b2 0x194038806b0706 0x160402b84e1006e 0x14dc5908566802f) (w 0x924017c05714be 0x6b400d8525002e 0x1c6401b84410ec6 0x2cb200bc05709c2)) (q (w 0x1c5c107800f034e 0x297c2ad875d07ca 0x1ec402c869f0e42 0x16c1c187a50882) (w 0x1c8c01b806500d6 0xd7c02b801f09c2 0x7a427984fb09fa 0xba007c057003e))) (q (q (w 0x9242208763035a 0xa1c00d8017001e 0x1c6401b83ff0002 0x11a007c05709c2) (w 0x3c36f401781be 0x7a4124801e801f 0x1c64007881b136e 0x1bcc00d83ff00ae)) (q (w 0x7d40d280cc801f 0x9c11983f903da 0x92013c4410f62 0x1714317867103b2) (w 0x149400b806b00e2 0x5e01d8581035a 0x16c52f807b0e35 0x11043b185250072))))) (q (q (q (q (w 0x6c00985810dbe 0x4e02b8719001e 0x16a405880170dbd 0x1e942208763003e) (w 0x275a00bc59b0706 0x5c0588249164e 0x6c38c80130b36 0x3e3798057001e)) (q (w 0xc02d835114bd 0x6b41c187a515ca 0x89c14380570e32 0x4007817b0de6) (w 0x10c00740038dbe 0x4e007805d0006 0x89c074808b0e39 0x1e9422087630de6))) (q (q (w 0x4c00786df0706 0x29a00bc0570006 0x4c00b8021061e 0x6000800f0006) (w 0x46404887ed0015 0x36430786c70eea 0x1c540b2805b0896 0x46c11f85cd0c42)) (q (w 0x46c1ff816514be 0x15c11f85cd0002 0x1282001c6f30dbe 0x1d8c031860d000e) (w 0x13da007c1ad0882 0x1e3948b85000e 0xc38c803d0119 0x2a4007401380ae)))) (q (q (q (w 0x59403287190026 0x408d815b0896 0x110440e823f0b9a 0x15c00183830d12) (w 0x12c38d400f8dbe 0x6b40034013835a 0x16c03283230026 0x1340ad816501b2)) (q (w 0x1af43bb811b0896 0x1b7c02b83830cca 0x1bcc0018001001e 0x1c543ec87128003) (w 0x1ddc038805b0c42 0x1c438940038d7a 0x1c540ff81e4800f 0x1fdc1d5838d063a))) (q (q (w 0xeb402b805b0b36 0x1884076400f82be 0x16c00786bd0eee 0x3e0008057000e) (w 0xfe402b835d0731 0x15c35e86030466 0x68403a80448027 0x10c420b89c101a2)) (q (w 0x151448183ba802f 0xa1c00b87210aba 0x1a54118802703d2 0x46c30180d700b2) (w 0x1c5435e877702ca 0x1b1c1c1868901d2 0xe6200dc3f901b2 0x364363801b163a))))))) (q (q (q (q (q (q (w 0x4c15482a700ae 0x6a009c71b07f2 0xfe411982a9054e 0xeca00dc6bd0c06) (w 0x15c18e812f14ce 0x7c5938418803f 0x15c389801b0492 0x35c11f863b0026)) (q (w 0xec41fc80e90e2a 0xfe407487150e36 0x400783ad00ae 0x1c4a007c6f30dbe) (w 0x1a7409e40138902 0xcd4369401b88c2 0x1c5400d87170c6a 0x15c00980d701d2))) (q (q (w 0x297c00786df0002 0x11840a4401380ae 0x2cdc13285be8037 0xda200fc24f049a) (w 0x8cc1548547077a 0x171432e848b003e 0x1c5c09689f11632 0x39434486c70036)) (q (w 0x180c3bb80d701be 0xfe41c1815b060e 0x138424c80570d7a 0x4c38e87130dbe) (w 0x4e000800f0e42 0x4c00dc27d0e29 0x15c36f80070dbe 0x5c01481a08027)))) (q (q (q (w 0x1b1c218835b1382 0x56c18380d70236 0x1c4c00d805707f2 0x4c36f8001001e) (w 0x942009c05714be 0x16c03487170782 0x9bc38a80e907f2 0x4c36f8001001e)) (q (w 0x45cc800e802f 0x2c74006401f8026 0x1a435c823f0c8e 0x3a402b827d00be) (w 0x4c000800f0e42 0x1b7c00f8715002e 0xc41bc400f8de6 0xdd4040800b1452))) (q (q (w 0x10c445981490092 0xfe406b80d90d8e 0x5d436940138036 0x1c4c38e87170c6a) (w 0x4c1fc80e90e2a 0x6c06783f88027 0x122c00440178002 0x27c4215865d082e)) (q (w 0x1c8436387170ab6 0x3940b287150e46 0x1ddc06b80d901d2 0x126400b86bd07f2) (w 0x4007801309c2 0x10c407540098dbe 0x1b1c06b80e90e2a 0x15c389830707f2))))) (q (q (q (q (w 0x8d4106802a8027 0x2cc30180178466 0x1af405b80e901ca 0x1c8c389815b0722) (w 0x138424c80570e42 0x3c00480130a4a 0x15c00386df0002 0xd8c42d40098dbe)) (q (w 0x10c420c831d0766 0x8fc31d871b0d8e 0x265c38a894d00ae 0x35c06c823f0b9a) (w 0x1c4c000800907f2 0x1c72009c05714be 0x1c8c390871b121a 0x3c00980590d3e))) (q (q (w 0x156c05c40138012 0x1a5430a87210e36 0x37c35e860300b2 0x149424c872301ca) (w 0xfe402b8165074a 0xeb411f85cd132e 0x3c0008013000e 0x1e36f800900ae)) (q (w 0xee42a382a9002d 0x1c5433e8879090e 0x37c07480e502ca 0x1734301868901ae) (w 0x8fc35e838307f2 0x6a004c4e100ae 0x2600483ad0cfa 0x16c00087d9000d)))) (q (q (q (w 0x1ae404c80768027 0x8fc2e6801780be 0x54369401b80ae 0x2640068195002b) (w 0x191c2e687210d72 0x17c02d801b047e 0x1d74009871500ae 0x16c02b800302be)) (q (w 0x3600080070012 0xdb415781d307c5 0x13fc274822d0452 0x16c1d4871b06be) (w 0x16434086bd0c2a 0x1c7402b80a51042 0x24006800302be 0x3c003872300ae))) (q (q (w 0x64c36940038002 0x1c5c35c83c1016a 0x6d41d4835106be 0xc1fc805b00be) (w 0xec438a80e9001e 0x4003800d075a 0x15437986df00ae 0xe22d80790003)) (q (w 0x5ec1c188db0365 0x89c37980e9000a 0x1b7c02a80010006 0x13340ea400180da) (w 0xe03383270c12 0x1af2003c48100ad 0x3606c80098022 0x15c4055806f161d)))))) (q (q (q (q (q (w 0xcc4003400f86ae 0x5ba003c6f30e26 0x8fc06486470772 0x1c8400086c7083e) (w 0x1bcc3718b3115b2 0x5ec0028227028e 0x15436f8001000e 0x40b6400580da)) (q (w 0x1c840d68108800f 0x1b1c379871d0e32 0x1bcc06c82688023 0xcdc02a86df0d8e) (w 0x3438c4013800a 0x15c36f86c70de6 0x12006c00100aa 0xe8c4c4401b8796))) (q (q (w 0x8618b8004803f 0x15c36f801707f1 0x8435e877700aa 0x15400d87150dc6) (w 0xb438a4017801a 0x1bcc00b87210026 0x3600686c700aa 0x107c02a801d0de5)) (q (w 0x89c04b87210d8e 0x16c3d94013801a 0x2cbc1a886110492 0x1c6400881ad055a) (w 0x5ec02b86c70026 0x1402a86f3044e 0x1b400680970e42 0x40048056800b)))) (q (q (q (w 0xd3445585fe8013 0xe8c0a780050862 0x7c001400d8002 0x163c0a7800d056e) (w 0x41d1805500ae 0x24ac0d5831a8007 0x41d1840300ae 0x3cc212800e801b)) (q (w 0xd403f800b0a9a 0x2e002800106ae 0x1bcc38c80e90011 0x4652f8036801f) (w 0x4e38c86f309c2 0x4637980110e31 0xe0008003009d 0xdc38a80d7065d))) (q (q (w 0x1c6400780110012 0xc27080570de6 0x1403088668007 0x3400f87130023) (w 0x20a006c00108b2 0xba4164824b0182 0x265c12386f706de 0x1c5405186b901d2)) (q (w 0x297c008800b00c2 0x1c8400280010e26 0x3438c81ad0006 0x643ae80570de6) (w 0x13c00940038002 0x2e02b80010006 0x2403980d70575 0x1c64005800f0e2a))))) (q (q (q (q (w 0x4001804f0de6 0x12001c0550dbe 0x2e00081470626 0x3a413b40038006) (w 0x3638a86f30d72 0x21dc38b401180ae 0x173422c86b90da6 0x1458e8057047e)) (q (w 0x12009c6df08de 0x18400240178046 0x1e00380118022 0x4215828102a5) (w 0x5452f4019800a 0xcf441b819500b6 0x173400c8715001a 0x15c3798717047e))) (q (q (w 0x19aa003c007000a 0x1c7412486250626 0x17c3d8823301ae 0x6b4004821f08d2) (w 0x1c6400686b90882 0x1c24980130de6 0x1421e800300ae 0x42006c0170002)) (q (w 0x124c009800100fa 0x6003800d0006 0x105c1dc890706cd 0x2438a80d70856) (w 0x1bcc38c800f0e2e 0x2943e78001000a 0x15400586df000e 0xda)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h40 h55 h59 h61 h95 h96 h97 h110 h112 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1065,Z2185,Z3540⟩,⟨Z336,Z1280,(R u63 Z2402 63),Z3826⟩,⟨Z559,Z1533,Z2756,Z4048⟩,⟨Z782,Z1898,Z3071,Z782⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1115 82),(R u112 Z2250 112),Z3613⟩,⟨(R u40 Z362 40),(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨Z624,Z1752,(R Z2804 u114 114),(R (R Z4077 u32 32) u96 96)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1984 u55 55),(R Z3199 u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z212 1),(R u95 Z1166 95),Z2273,Z3706⟩,⟨(R u1 Z426 1),(R u95 Z1384 95),Z2665,Z3919⟩,⟨Z665,(R Z1795 u97 97),(R (R Z2933 u59 59) u61 61),Z4163⟩,⟨(R Z964 u81 81),Z2076,Z3324,(R Z964 u81 81)⟩⟩,⟨⟨Z309,Z1235,(R u110 Z2363 110),Z3784⟩,⟨Z525,(R (R Z1469 u31 31) u61 61),Z2700,Z3969⟩,⟨Z746,Z1854,Z2972,Z746⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z3470,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1074 u81 81),(R Z2196 u59 59),Z3559⟩,⟨Z343,(R u18 Z1290 18),Z2499,Z3837⟩,⟨Z590,(R u127 (R u95 Z1595 95) 127),Z2768,Z4055⟩,⟨(R u112 Z807 112),Z1905,(R Z3093 u59 59),(R u112 Z807 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1132,(R u112 Z2255 112),Z3639⟩,⟨Z387,Z1355,Z2630,Z3882⟩,⟨Z631,Z1766,Z2872,Z4109⟩,⟨Z926,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u110 Z3223 110),Z926⟩⟩,⟨⟨(R u65 Z233 65),Z1182,(R (R Z2300 u46 46) u61 61),Z3724⟩,⟨(R u65 Z446 65),Z1398,Z2679,Z3929⟩,⟨Z669,(R u34 Z1802 34),Z2946,Z669⟩,⟨(R u18 Z971 18),(R Z2086 u33 33),Z3333,(R u18 Z971 18)⟩⟩,⟨⟨Z316,Z1247,(R u112 (R u110 Z2368 110) 112),Z3791⟩,⟨Z531,Z1478,(R (R Z2724 u55 55) u61 61),Z3976⟩,⟨(R Z750 u31 31),Z1872,(R Z2991 u50 50),(R Z750 u31 31)⟩,⟨Z1023,(R u34 Z2125 34),Z3491,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1087 18),Z2211,Z3577⟩,⟨Z347,(R u18 Z1306 18),Z2525,Z3848⟩,⟨Z609,(R (R u95 Z1600 95) u96 96),Z2783,Z4064⟩,⟨(R u112 Z816 112),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),(R u112 Z816 112)⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1153 u31 31) u55 55),Z2259,Z3661⟩,⟨(R Z404 u104 104),(R (R Z1367 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨Z637,Z1779,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4114⟩,⟨Z937,(R u40 Z2015 40),(R u63 Z3265 63),Z937⟩⟩,⟨⟨Z244,Z1192,Z2320,Z3738⟩,⟨(R u65 Z452 65),Z1424,Z2683,Z3945⟩,⟨(R u110 Z712 110),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),(R u110 Z712 110)⟩,⟨(R u18 Z983 18),Z2094,Z3341,(R u18 Z983 18)⟩⟩,⟨⟨Z320,(R Z1259 u17 17),(R u110 Z2374 110),Z3800⟩,⟨Z545,Z1500,(R (R Z2747 u119 119) u125 125),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u95 Z758 95),Z1881,Z2997,(R u95 Z758 95)⟩,⟨Z1037,(R u98 Z2151 98),Z3500,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨Z351,(R u82 Z1325 82),Z2594,Z3861⟩,⟨Z616,(R u98 Z1739 98),Z2793,(R (R Z4073 u32 32) u96 96)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u1 Z205 1),(R u95 Z1157 95),(R u112 Z2266 112),Z3684⟩,⟨(R u1 Z420 1),(R u95 Z1372 95),Z2653,(R (R Z3903 u32 32) u96 96)⟩,⟨Z657,Z1790,Z2912,Z4154⟩,⟨Z952,Z2064,Z3318,Z952⟩⟩,⟨⟨(R Z299 u66 66),Z1218,(R u112 (R u110 Z2358 110) 112),Z3763⟩,⟨Z518,Z1440,Z2693,Z3956⟩,⟨Z725,(R u98 Z1840 98),Z2965,Z725⟩,⟨(R u82 Z999 82),Z2103,Z3463,(R u82 Z999 82)⟩⟩,⟨⟨Z332,Z1271,(R u63 Z2396 63),Z3810⟩,⟨Z554,Z1509,(R Z2751 u125 125),Z4040⟩,⟨(R Z772 u111 111),Z1888,Z3004,(R Z772 u111 111)⟩,⟨(R Z1048 u17 17),(R u110 (R u98 Z2161 98) 110),Z3531,(R Z1048 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1069,(R Z2191 u59 59),Z3543⟩,⟨Z340,(R Z1282 u81 81),(R u112 (R u110 Z2474 110) 112),Z3830⟩,⟨Z564,Z1535,Z2757,Z4049⟩,⟨Z788,(R Z1899 u97 97),Z3087,Z788⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1120 82),Z2252,Z3620⟩,⟨(R u40 Z363 40),Z1341,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z626,Z1754,(R Z2805 u114 114),(R (R Z4078 u32 32) u96 96)⟩,⟨Z917,Z1997,(R (R Z3200 u46 46) u61 61),Z917⟩⟩,⟨⟨(R u65 Z227 65),(R u95 Z1169 95),Z2276,Z3718⟩,⟨(R u65 Z437 65),(R Z1391 u123 123),(R Z2670 u50 50),Z3923⟩,⟨Z666,(R Z1796 u97 97),(R (R Z2934 u59 59) u61 61),Z666⟩,⟨(R Z967 u81 81),Z2077,Z3325,(R Z967 u81 81)⟩⟩,⟨⟨Z310,Z1236,(R u110 Z2364 110),Z3786⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),Z2710,Z3970⟩,⟨(R Z747 u31 31),Z1866,Z2977,(R Z747 u31 31)⟩,⟨(R u82 Z1010 82),(R Z2114 u97 97),Z3471,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1076,Z2198,Z3560⟩,⟨Z344,(R u18 Z1293 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3839⟩,⟨Z597,(R u127 (R u95 Z1597 95) 127),(R Z2779 u50 50),Z4059⟩,⟨(R u112 Z810 112),(R u40 (R u34 Z1906 34) 40),(R Z3094 u59 59),(R u112 Z810 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1135,(R u112 Z2256 112),Z3641⟩,⟨(R Z401 u104 104),(R (R Z1363 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨Z632,(R Z1768 u33 33),(R u40 Z2875 40),Z4110⟩,⟨Z934,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3225 u125 125) u128 128),Z934⟩⟩,⟨⟨(R u65 Z237 65),Z1185,(R Z2302 u61 61),Z3733⟩,⟨(R u65 Z447 65),Z1403,Z2680,Z3930⟩,⟨(R Z694 u46 46),(R u40 (R u34 Z1810 34) 40),Z2947,(R Z694 u46 46)⟩,⟨(R u18 Z972 18),(R Z2089 u33 33),Z3335,(R u18 Z972 18)⟩⟩,⟨⟨Z317,Z1248,(R u112 (R u110 Z2369 110) 112),Z3792⟩,⟨Z532,(R u95 Z1484 95),(R (R Z2726 u55 55) u61 61),Z3977⟩,⟨(R u95 Z753 95),(R Z1875 u33 33),Z2992,(R u95 Z753 95)⟩,⟨Z1025,(R u34 Z2131 34),Z3493,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨Z348,(R u82 Z1316 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3854⟩,⟨Z612,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2787,(R (R Z4067 u32 32) u96 96)⟩,⟨(R u112 Z818 112),(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),(R u112 Z818 112)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1154 u31 31) u55 55),(R u112 Z2261 112),Z3665⟩,⟨(R Z405 u104 104),(R u95 Z1368 95),(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨Z638,Z1780,(R (R Z2907 u119 119) u128 128),Z4120⟩,⟨(R Z940 u17 17),(R u40 Z2017 40),(R u63 Z3266 63),(R Z940 u17 17)⟩⟩,⟨⟨Z262,(R Z1208 u32 32),(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨Z455,Z1429,Z2690,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u110 Z713 110),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),(R u110 Z713 110)⟩,⟨(R u18 Z985 18),Z2096,Z3432,(R u18 Z985 18)⟩⟩,⟨⟨Z328,(R Z1260 u17 17),(R u110 Z2375 110),Z3803⟩,⟨Z547,Z1506,(R (R Z2748 u119 119) u125 125),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u95 Z762 95),Z1882,Z2998,(R u95 Z762 95)⟩,⟨Z1038,(R u110 (R u98 Z2154 98) 110),Z3505,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z353,(R u82 Z1328 82),Z2598,Z3866⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u82 Z906 82),Z1958,Z3177,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1158,(R u112 Z2267 112),Z3686⟩,⟨(R u1 Z421 1),(R u95 Z1378 95),Z2654,Z3906⟩,⟨Z659,Z1791,Z2921,Z4156⟩,⟨Z961,Z2065,Z3319,Z961⟩⟩,⟨⟨Z300,Z1224,(R u112 (R u110 Z2359 110) 112),Z3765⟩,⟨Z519,(R Z1441 u96 96),(R Z2696 u114 114),Z3964⟩,⟨Z726,(R u98 Z1841 98),Z2966,Z726⟩,⟨(R u82 Z1000 82),Z2106,Z3464,(R u82 Z1000 82)⟩⟩,⟨⟨Z333,Z1273,(R u63 Z2398 63),Z3813⟩,⟨Z556,Z1510,(R (R Z2752 u119 119) u125 125),Z4044⟩,⟨Z777,Z1892,(R Z3015 u114 114),Z777⟩,⟨Z1053,Z2170,Z3536,Z1053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1070 u81 81),(R Z2193 u59 59),Z3547⟩,⟨Z341,(R Z1285 u81 81),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3833⟩,⟨Z569,(R u127 (R u95 Z1592 95) 127),Z2762,(R (R Z4050 u32 32) u96 96)⟩,⟨(R (R Z802 u32 32) u48 48),(R Z1900 u97 97),Z3088,(R (R Z802 u32 32) u48 48)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1121 82),Z2253,Z3632⟩,⟨Z384,Z1343,(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨Z628,Z1763,Z2859,Z4104⟩,⟨Z922,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3201 u46 46) u61 61),Z922⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1172 95),(R (R Z2297 u46 46) u61 61),Z3719⟩,⟨(R u65 Z440 65),Z1394,(R Z2673 u50 50),Z3924⟩,⟨Z667,Z1799,(R (R Z2935 u59 59) u61 61),Z667⟩,⟨(R Z969 u81 81),Z2080,Z3327,(R Z969 u81 81)⟩⟩,⟨⟨Z314,Z1239,(R u110 Z2365 110),Z3787⟩,⟨Z529,(R (R Z1471 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3971⟩,⟨(R Z748 u31 31),Z1867,Z2978,(R Z748 u31 31)⟩,⟨(R u82 Z1011 82),(R Z2115 u97 97),Z3488,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1077 18),Z2200,Z3572⟩,⟨Z345,(R u18 Z1299 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3840⟩,⟨Z606,(R u127 (R u95 Z1598 95) 127),Z2781,Z4060⟩,⟨(R u112 Z812 112),(R u34 Z1911 34),(R Z3096 u59 59),(R u112 Z812 112)⟩⟩,⟨⟨Z139,Z1141,Z2257,Z3644⟩,⟨(R Z402 u104 104),(R (R Z1364 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨Z633,Z1777,(R u40 Z2876 40),Z4112⟩,⟨Z935,(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),Z935⟩⟩,⟨⟨(R u65 Z238 65),Z1186,(R u110 Z2307 110),Z3735⟩,⟨(R u65 Z449 65),Z1404,Z2681,Z3934⟩,⟨(R Z695 u46 46),(R u40 (R u34 Z1811 34) 40),Z2948,(R Z695 u46 46)⟩,⟨(R u18 Z974 18),Z2091,Z3337,(R u18 Z974 18)⟩⟩,⟨⟨Z318,Z1251,(R u112 (R u110 Z2370 110) 112),Z3793⟩,⟨Z541,(R u95 Z1487 95),Z2733,Z3979⟩,⟨Z755,(R Z1877 u33 33),Z2994,Z755⟩,⟨Z1027,(R u98 Z2145 98),Z3495,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1094 18),(R Z2218 u111 111),Z3579⟩,⟨Z349,(R u82 Z1319 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3858⟩,⟨Z613,(R u98 Z1735 98),Z2788,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u112 Z821 112),(R u110 (R u98 Z1948 98) 110),(R (R Z3120 u123 123) u128 128),(R u112 Z821 112)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1155 u31 31) u55 55),(R u112 Z2262 112),Z3670⟩,⟨Z406,Z1369,Z2647,Z3897⟩,⟨Z648,Z1781,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4129⟩,⟨(R Z941 u17 17),(R u40 Z2018 40),(R u63 Z3269 63),(R Z941 u17 17)⟩⟩,⟨⟨Z276,Z1212,(R u112 (R u110 Z2356 110) 112),Z3741⟩,⟨(R Z510 u66 66),Z1430,Z2691,Z3949⟩,⟨(R u110 Z716 110),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),(R u110 Z716 110)⟩,⟨(R u82 Z997 82),Z2100,Z3458,(R u82 Z997 82)⟩⟩,⟨⟨Z330,Z1265,(R u110 Z2380 110),Z3806⟩,⟨Z548,Z1507,(R Z2749 u119 119),Z4038⟩,⟨(R u95 Z764 95),Z1886,Z3001,(R u95 Z764 95)⟩,⟨Z1039,(R u98 Z2157 98),Z3517,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1109 82),Z2223,Z3596⟩,⟨(R u40 Z357 40),(R u82 Z1329 82),Z2610,Z3868⟩,⟨Z621,Z1746,Z2795,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u82 Z907 82),(R u40 Z1965 40),Z3195,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1160 95),(R u112 Z2268 112),Z3697⟩,⟨(R u1 Z423 1),(R u95 Z1379 95),Z2656,Z3908⟩,⟨Z663,Z1792,Z2922,Z4158⟩,⟨Z962,Z2070,Z3321,Z962⟩⟩,⟨⟨Z306,Z1227,(R u110 Z2361 110),Z3773⟩,⟨Z522,Z1447,(R Z2697 u114 114),Z3965⟩,⟨Z729,(R Z1850 u104 104),Z2969,Z729⟩,⟨(R u82 Z1007 82),Z2109,Z3465,(R u82 Z1007 82)⟩⟩,⟨⟨Z334,Z1274,(R u63 Z2399 63),Z3817⟩,⟨Z557,Z1519,Z2753,Z4045⟩,⟨Z778,Z1893,(R Z3016 u114 114),Z778⟩,⟨Z1058,Z2172,Z3538,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1072 u81 81),(R Z2195 u59 59),Z3553⟩,⟨Z342,Z1288,Z2488,Z3835⟩,⟨Z571,(R u127 (R u95 Z1594 95) 127),Z2767,Z4053⟩,⟨(R (R Z803 u32 32) u48 48),(R Z1903 u97 97),(R Z3092 u59 59),(R (R Z803 u32 32) u48 48)⟩⟩,⟨⟨(R u65 Z128 65),Z1129,(R u112 Z2254 112),Z3635⟩,⟨Z385,Z1349,Z2623,Z3881⟩,⟨Z630,Z1764,Z2870,Z4108⟩,⟨Z924,(R (R Z2006 u104 104) u111 111),(R u110 Z3220 110),Z924⟩⟩,⟨⟨(R u65 Z232 65),(R Z1178 u119 119),(R (R Z2299 u46 46) u61 61),Z3722⟩,⟨(R u65 Z443 65),Z1397,Z2678,(R (R Z3925 u32 32) u96 96)⟩,⟨Z668,(R u40 (R u34 Z1800 34) 40),(R (R Z2938 u59 59) u61 61),Z668⟩,⟨Z970,Z2083,Z3328,Z970⟩⟩,⟨⟨Z315,Z1245,(R u112 (R u110 Z2367 110) 112),Z3789⟩,⟨Z530,(R (R Z1473 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3975⟩,⟨(R Z749 u31 31),Z1868,(R Z2989 u50 50),(R Z749 u31 31)⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3489,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1081 18),Z2205,Z3575⟩,⟨Z346,(R u18 Z1303 18),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3847⟩,⟨Z608,(R u127 (R u95 Z1599 95) 127),Z2782,Z4061⟩,⟨Z814,(R u110 (R u98 Z1936 98) 110),Z3112,Z814⟩⟩,⟨⟨Z185,(R (R Z1151 u31 31) u55 55),Z2258,Z3651⟩,⟨(R Z403 u104 104),(R (R Z1366 u31 31) u59 59),(R Z2643 u119 119),Z3885⟩,⟨Z634,Z1778,(R Z2881 u55 55),Z4113⟩,⟨Z936,(R u40 Z2014 40),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z936⟩⟩,⟨⟨(R u65 Z239 65),Z1189,(R u110 Z2311 110),Z3737⟩,⟨(R u65 Z450 65),(R Z1420 u32 32),Z2682,Z3940⟩,⟨(R u110 Z701 110),(R u34 Z1813 34),Z2958,(R u110 Z701 110)⟩,⟨(R u18 Z981 18),Z2093,Z3339,(R u18 Z981 18)⟩⟩,⟨⟨Z319,(R Z1256 u17 17),(R u112 (R u110 Z2371 110) 112),Z3799⟩,⟨Z542,(R Z1498 u125 125),Z2736,Z3980⟩,⟨(R u95 Z756 95),Z1880,Z2995,(R u95 Z756 95)⟩,⟨Z1032,(R u110 (R u98 Z2148 98) 110),Z3496,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1100,(R (R Z2219 u111 111) u123 123),Z3582⟩,⟨Z350,(R u82 Z1323 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3860⟩,⟨Z615,(R u98 Z1736 98),Z2789,(R (R Z4069 u32 32) u96 96)⟩,⟨(R Z824 u96 96),(R u110 (R u98 Z1949 98) 110),(R Z3121 u123 123),(R Z824 u96 96)⟩⟩,⟨⟨Z194,Z1156,Z2265,Z3682⟩,⟨(R u1 Z417 1),Z1370,Z2652,Z3902⟩,⟨Z653,Z1789,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4132⟩,⟨Z950,(R u40 Z2021 40),Z3317,Z950⟩⟩,⟨⟨(R Z298 u66 66),Z1215,(R u112 (R u110 Z2357 110) 112),Z3756⟩,⟨Z512,Z1436,Z2692,Z3951⟩,⟨Z724,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z724⟩,⟨(R u82 Z998 82),Z2102,Z3462,(R u82 Z998 82)⟩⟩,⟨⟨Z331,Z1268,(R u63 Z2394 63),Z3809⟩,⟨Z551,Z1508,(R (R Z2750 u119 119) u125 125),Z4039⟩,⟨(R u95 Z767 95),Z1887,Z3003,(R u95 Z767 95)⟩,⟨Z1043,(R u110 (R u98 Z2160 98) 110),Z3524,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1113 82),Z2233,Z3601⟩,⟨Z359,(R u82 Z1331 82),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨Z622,Z1751,(R Z2802 u114 114),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u82 Z910 82),Z1971,(R (R Z3198 u46 46) u61 61),(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1163 95),Z2269,Z3704⟩,⟨(R u1 Z424 1),Z1381,Z2664,Z3912⟩,⟨Z664,(R Z1794 u97 97),Z2932,Z4160⟩,⟨Z963,Z2074,Z3323,Z963⟩⟩,⟨⟨Z308,(R Z1229 u96 96),(R u110 Z2362 110),Z3774⟩,⟨Z524,Z1455,(R Z2699 u114 114),(R (R Z3966 u32 32) u96 96)⟩,⟨Z735,Z1852,Z2971,Z735⟩,⟨(R u82 Z1008 82),(R Z2111 u97 97),Z3467,(R u82 Z1008 82)⟩⟩,⟨⟨Z335,Z1277,(R u63 Z2401 63),Z3823⟩,⟨Z558,(R Z1522 u32 32),Z2755,Z4046⟩,⟨Z779,Z1894,(R Z3017 u114 114),Z779⟩,⟨Z1064,Z2174,Z3539,Z1064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

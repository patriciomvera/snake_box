import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087506460) (lf 90119) (lf 90119)) (lf 100617059360903) (lf 1745097) (lf 1666395641519685682)) (node (node (lf 9731956871) (lf 11677777966) (lf 9731956871) (lf 9731956871)) (lf 1450033) (lf 63228026216531) (lf 3162371)) (node (node (lf 84023517546404981246148614) (lf 15369683030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685058197) (lf 136903762026649) (lf 3326265)) (node (lf 1302559) (lf 103366643761306) (lf 1876195) (lf 3391859))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 7047028807) (lf 112434676543674628493180980)) (node (node (lf 10035244958226898321416) (lf 133053121708086) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132503030849705) (lf 1744981) (lf 3178773)) (node (node (lf 1253401) (lf 15033221216) (lf 1253401) (lf 1253401)) (lf 12282290327) (lf 120960977617050) (lf 3195205)) (node (lf 12953313433) (lf 68723839311901) (lf 66527500754985) (lf 3391869))) (node (node (node (lf 9740205152083657170950) (lf 12482723875) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 14698520779) (lf 1761463)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 63225878470707) (lf 9003002018649834406036) (lf 3490079)) (node (node (lf 50031738707979) (lf 16241279078) (lf 50031738707979) (lf 50031738707979)) (lf 94300641405253634983526424) (lf 123709890977997) (lf 3424599)) (node (lf 1008893188419813520) (lf 139100905971869) (lf 129757540335786) (lf 123154966773776))) (node (node (node (lf 11476885643) (lf 16241279011) (lf 11476885643) (lf 11476885643)) (lf 26941189316623) (lf 13758980237) (lf 1121530463204868280)) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (lf 8929043885775664726162) (lf 66526426882073) (lf 3359023)) (node (lf 120409073868939) (lf 9150449853405433594024) (lf 8265136760400524181660) (lf 3514795)) (node (lf 1482921) (lf 12953559217) (lf 1974385) (lf 117657945423896)))) (node (node (node (node (lf 1138823) (lf 15369207836) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 1876181) (lf 134706483716275)) (node (node (lf 10671480971) (lf 138550143057966) (lf 10671480971) (lf 10671480971)) (lf 62126769446959) (lf 102158438002440724053245970) (lf 3260675)) (node (node (lf 87421443301511) (lf 136353804124246) (lf 87421443301511) (lf 87421443301511)) (lf 31339772796967) (lf 136903761928345) (lf 3506491)) (node (lf 157232243359766) (lf 35738222026805) (lf 7047274595) (lf 3309941))) (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (lf 10994466657705893576714) (lf 7047159881) (lf 139104664576181)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 6241853525) (lf 3424537)) (node (node (lf 7969822186296669536392) (lf 138553498501216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 53332555817045) (lf 3342661)) (node (lf 15101075615) (lf 106115557187741) (lf 132506789159081) (lf 3539325))) (node (node (node (lf 2885787659) (lf 1335363) (lf 2885787659) (lf 2885787659)) (lf 7315267629) (lf 14698504331) (lf 1693419988130267224)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 92487031319405306755432466) (lf 1540279456911376406) (lf 3227941)) (node (node (lf 102815008792731) (lf 136355548954736) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 121510733455517) (lf 3293529)) (node (lf 352291) (lf 9298023808194401697948) (lf 16980517101) (lf 133050571571216))) (node (node (node (lf 24740957921293) (lf 16912449571) (lf 24740957921293) (lf 24740957921293)) (lf 3154468879) (lf 1654982) (lf 1711436585663037532)) (node (node (lf 1237015) (lf 1597542) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 66526963769369) (lf 3195187)) (node (lf 8043618172539944263818) (lf 1531963) (lf 9298167940976408625308) (lf 3309923)) (node (lf 1876149) (lf 581699) (lf 7584161841) (lf 10201382936)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 89464347826477860678582280) (lf 12027736542807803314182) (lf 2007157)) (node (node (lf 11745222791) (lf 13087719478) (lf 11745222791) (lf 11745222791)) (lf 35737416572945) (lf 120410819158163) (lf 3350935)) (node (node (lf 118207768879239) (lf 15369715802) (lf 118207768879239) (lf 118207768879239)) (lf 11437233557518980268054) (lf 1558296054712647706) (lf 3375425)) (node (lf 10671579287) (lf 33539064504349) (lf 7047274535) (lf 3408249))) (node (node (node (lf 11208351879) (lf 131951999451166) (lf 11208351879) (lf 11208351879)) (lf 12550774955) (lf 13490512009) (lf 9298276040563618513076)) (node (node (lf 5570207763) (lf 123157785346106) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 7852433429) (lf 3375389)) (node (node (lf 50029725442067) (lf 16108003440) (lf 50029725442067) (lf 50029725442067)) (lf 66524279136297) (lf 68725718605909) (lf 3162443)) (node (lf 12953297041) (lf 103916399599773) (lf 1117020815994978472) (lf 10939924496))) (node (node (node (lf 5033287691) (lf 14630469667) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 5167996941) (lf 1693419987324829752)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213615283) (lf 14430134471) (lf 3162407)) (node (node (lf 120407060603019) (lf 138555109113976) (lf 120407060603019) (lf 120407060603019)) (lf 101717107875993) (lf 139103322218709) (lf 3490139)) (node (lf 1400995) (lf 1581121) (lf 16980484269) (lf 86871619387416))) (node (node (node (lf 1171471) (lf 105564793733166) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 6510190609) (lf 139104664527037)) (node (node (lf 30238650343447) (lf 16241942642) (lf 30238650343447) (lf 30238650343447)) (lf 7852236853) (lf 119311441764505) (lf 3326259)) (node (lf 51129237069845) (lf 1414163272302936090) (lf 15101305049) (lf 3342697)) (node (lf 56628540153895) (lf 1630403) (lf 132506990739632) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 95668115193886) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 963880284776317062) (lf 68727329415221)) (node (node (lf 26939175854093) (lf 12214640694) (lf 26939175854093) (lf 26939175854093)) (lf 106114751783085) (lf 8929206034056162730178) (lf 3547567)) (node (node (lf 118208171532423) (lf 136354072559706) (lf 118208171532423) (lf 118208171532423)) (lf 1396146124410372118) (lf 121510733439131) (lf 3506497)) (node (lf 10671595665) (lf 68723570860061) (lf 6912794663) (lf 3539321))) (node (node (node (lf 13356032135) (lf 11677319203) (lf 13356032135) (lf 13356032135)) (lf 12550758539) (lf 1663051) (lf 2040023)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 32439284441139) (lf 14832836821) (lf 3359007)) (node (node (lf 32437673615371) (lf 16644874360) (lf 32437673615371) (lf 32437673615371)) (lf 35737953443865) (lf 68725987057741) (lf 3293523)) (node (lf 15100747921) (lf 139101174472885) (lf 15235375275) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 835619) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 7315628109) (lf 16712016089)) (node (node (lf 10182981059645284720658) (lf 14362001475) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133602945163411) (lf 53332287348809) (lf 3457321)) (node (lf 102815008776331) (lf 106115288604825) (lf 139103322218653) (lf 3375457)) (node (lf 10773348927599370633250) (lf 175926223011888) (lf 925799) (lf 102264782405656))) (node (node (node (lf 25840603750411) (lf 119858445107246) (lf 25840603750411) (lf 25840603750411)) (lf 792729753094504590) (lf 1513271052548505616) (lf 139104597409980)) (node (node (lf 47830836371475) (lf 16913031292) (lf 47830836371475) (lf 47830836371475)) (lf 12148170901) (lf 136903762043081) (lf 3506487)) (node (lf 12684861595) (lf 103916399583387) (lf 827491) (lf 3211631)) (node (lf 88859811084653856798556166) (lf 630857) (lf 64329148555315) (lf 100066027552796))))) (node (node (node (node (node (lf 155655) (lf 117658213859356) (lf 155655) (lf 155655)) (lf 783718705347707014) (lf 1876169) (lf 1666395090623021106)) (node (node (lf 10671497359) (lf 131953073193006) (lf 10671497359) (lf 10671497359)) (lf 35737416622125) (lf 50033618214931) (lf 3187075)) (node (node (lf 87421443301523) (lf 14362132566) (lf 87421443301523) (lf 87421443301523)) (lf 16443220149) (lf 136904298930377) (lf 3359035)) (node (lf 17044242358287) (lf 846779546229620890) (lf 1908965) (lf 3424627))) (node (node (node (lf 1543626759) (lf 13087522846) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 729161) (lf 112434676557187076642734132)) (node (node (lf 9731956873) (lf 136351656640566) (lf 9731956873) (lf 9731956873)) (lf 106114751783057) (lf 5973385299) (lf 3277077)) (node (node (lf 48932092846103) (lf 131956428636256) (lf 48932092846103) (lf 48932092846103)) (lf 828762948696850582) (lf 120960977551514) (lf 3227973)) (node (lf 15100797081) (lf 95509714816837451367415836) (lf 108807456308923179341512744) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (lf 3020251149) (lf 1794251) (lf 136355683942582)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 63225610002451) (lf 1761367) (lf 3522847)) (node (node (lf 85232590957988797898440714) (lf 16643981414) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 94300641436780481642561560) (lf 139103322218715) (lf 3490135)) (node (lf 1008911880251736208) (lf 139100905906333) (lf 15168258218) (lf 15369109520))) (node (node (node (lf 13624369291) (lf 16241680498) (lf 13624369291) (lf 13624369291)) (lf 3288719399) (lf 15906611405) (lf 2072701)) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (lf 8929061900174174208146) (lf 66526963769429) (lf 3457327)) (node (lf 6862900449933387776138) (lf 9150449853405433594008) (lf 9298167940976811344028) (lf 3539297)) (node (lf 1876137) (lf 12953526449) (lf 7584194665) (lf 119856968712216)))) (node (node (node (node (lf 1204359) (lf 10469818396) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 1026937276964864194) (lf 16309313747)) (node (node (lf 11745222795) (lf 102266795671606) (lf 11745222795) (lf 11745222795)) (lf 62125695688721) (lf 120410953392339) (lf 3285391)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 31339772796951) (lf 9150593986187843141784) (lf 3522875)) (node (lf 157232243359758) (lf 35738222026797) (lf 57731273482311) (lf 3342709))) (node (node (node (lf 11208302727) (lf 10604027934) (lf 11208302727) (lf 11208302727)) (lf 10994520700901422022666) (lf 7047028745) (lf 139104933028053)) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 7852466261) (lf 3490073)) (node (node (lf 1269787) (lf 835685) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 53332555817037) (lf 3162439)) (node (lf 10537345169) (lf 139101174472891) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 5033271307) (lf 1597603) (lf 5033271307) (lf 5033271307)) (lf 7315365933) (lf 630859) (lf 1693419988130267192)) (node (node (lf 12013756563) (lf 12885729344) (lf 12013756563) (lf 12013756563)) (lf 102816619602099) (lf 1540278906820018198) (lf 3260709)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719529) (lf 139103053766861) (lf 3359067)) (node (lf 417827) (lf 9298023808194401632412) (lf 16175177933) (lf 136349106503696))) (node (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (lf 3154436111) (lf 1654926) (lf 1711436585663037500)) (node (node (lf 17044108140563) (lf 16107044931) (lf 17044108140563) (lf 17044108140563)) (lf 7852171315) (lf 103972048106303450790821912) (lf 3227955)) (node (lf 8043618171440365453450) (lf 33539064487963) (lf 1843297) (lf 3342691)) (node (lf 1026919682631073954) (lf 614467) (lf 925745) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 138548935098396) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 14430052551) (lf 68727597867123)) (node (node (lf 11745353871) (lf 117659958689846) (lf 11745353871) (lf 11745353871)) (lf 62126769446953) (lf 133605361377491) (lf 3449251)) (node (node (lf 100615985488019) (lf 14630568026) (lf 100615985488019) (lf 100615985488019)) (lf 1396146674501828646) (lf 1558296054712582170) (lf 3408193)) (node (lf 10671579279) (lf 68723570860085) (lf 57731273252903) (lf 3424633))) (node (node (node (lf 13355835527) (lf 133051511095326) (lf 13355835527) (lf 13355835527)) (lf 102816082649227) (lf 15638143177) (lf 9150688575524852891828)) (node (node (lf 1812127763) (lf 12483076154) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 14564368595) (lf 3391773)) (node (node (lf 50031738724379) (lf 16241279077) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 68725718605901) (lf 3342667)) (node (lf 15100780689) (lf 139100906021037) (lf 15906660555) (lf 95667175669776))) (node (node (node (lf 2885902347) (lf 14631067738) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 761933) (lf 16712114409)) (node (node (lf 1220629) (lf 133053792796736) (lf 1220629) (lf 1220629)) (lf 133602810945683) (lf 972895731106496662) (lf 3211559)) (node (lf 120409073885339) (lf 106115288703129) (lf 123709890928797) (lf 3539291)) (node (lf 1466531) (lf 35738222010417) (lf 139104396091597) (lf 10939990040))) (node (node (node (lf 17043571204107) (lf 11677491246) (lf 17043571204107) (lf 17043571204107)) (lf 97318524477583) (lf 7584096329) (lf 139104664395965)) (node (node (lf 47830836387863) (lf 16643981379) (lf 47830836387863) (lf 47830836387863)) (lf 7852171285) (lf 123709622509769) (lf 3359031)) (node (lf 10478164980977407000588) (lf 1414162721943142426) (lf 15101296856) (lf 3244397)) (node (lf 30239724199943) (lf 1663171) (lf 16175169712) (lf 86871887822876)))) (node (node (node (node (lf 873787397950750854) (lf 100066161770526) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416589993) (lf 1646665) (lf 68727597867093)) (node (node (lf 3288473615) (lf 15369420854) (lf 3288473615) (lf 3288473615)) (lf 132503030849709) (lf 8043744303020015894674) (lf 3383707)) (node (node (lf 118209782210711) (lf 138553095848026) (lf 118209782210711) (lf 118209782210711)) (lf 12416639155) (lf 121510733373595) (lf 3522881)) (node (lf 12953313437) (lf 68723839311925) (lf 1908841) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6862972516324592599178) (lf 1486229663507824650) (lf 2039991)) (node (node (lf 5570256915) (lf 133053390143546) (lf 5570256915) (lf 5570256915)) (lf 63225610018867) (lf 16443449557) (lf 3408159)) (node (node (lf 50029859659787) (lf 16912449637) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023593) (lf 68725987057693) (lf 3342675)) (node (lf 15101075609) (lf 106115557073053) (lf 15839543498) (lf 13087408144))) (node (node (node (lf 10403045515) (lf 1335398) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 7315496973) (lf 16712016057)) (node (node (lf 10182981059645553156114) (lf 14362894422) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133603213598867) (lf 66526963769431) (lf 3244331)) (node (lf 120407194820747) (lf 136902151184553) (lf 139103053717661) (lf 3408225)) (node (lf 1417379) (lf 175926222979120) (lf 925743) (lf 105563317338136))) (node (node (node (lf 25840603750407) (lf 123156980039726) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688270) (lf 1728595) (lf 139104597278908)) (node (node (lf 30238650327047) (lf 119861129461846) (lf 30238650327047) (lf 30238650327047)) (lf 16443154611) (lf 119311441666201) (lf 3522871)) (node (lf 14832345243) (lf 102816351084699) (lf 860261) (lf 3285391)) (node (lf 100617059377319) (lf 11953940565911115726914) (lf 64329148424243) (lf 102265050841116))))) (node (node (node (node (node (lf 155659) (lf 119857237147676) (lf 155659) (lf 155659)) (lf 819747502366670982) (lf 1745101) (lf 16443662563)) (node (node (lf 11745239183) (lf 133052584837166) (lf 11745239183) (lf 11745239183)) (lf 35737416622121) (lf 63228026183699) (lf 3195139)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 9002857885867424759956) (lf 123709622395033) (lf 3391803)) (node (lf 1288046537603203086) (lf 102816283967642) (lf 1941733) (lf 3506547))) (node (node (node (lf 2617368583) (lf 117658348077086) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 860233) (lf 139104933028083)) (node (node (lf 11879456911) (lf 138550679928886) (lf 11879456911) (lf 11879456911)) (lf 132504104607919) (lf 6241820755) (lf 3211543)) (node (node (lf 10330573028832560988180) (lf 133055940280416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1515577) (lf 120410617757850) (lf 3260741)) (node (lf 12953313425) (lf 106115557187765) (lf 136905372803273) (lf 3441021))) (node (node (node (lf 900812294652502150) (lf 12885426211) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 14698504331) (lf 2039929)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 63225878437907) (lf 1540279456911474758) (lf 3178789)) (node (node (lf 87421711769747) (lf 16912449638) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 123709890977949) (lf 3539287)) (node (lf 1008911880117485712) (lf 7084401006900703232156) (lf 1941613) (lf 9664512016))) (node (node (node (lf 13624500363) (lf 16643981347) (lf 13624500363) (lf 13624500363)) (lf 3288719375) (lf 15906480269) (lf 68727329366077)) (node (node (lf 117108525703317) (lf 1876163) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 66526426865689) (lf 3211569)) (node (lf 8043492070650799079562) (lf 9150418326558640242840) (lf 9298167940976811278492) (lf 3162467)) (node (lf 1482925) (lf 106115490054320) (lf 925805) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 1630279) (lf 16309313715)) (node (node (lf 96217938911367) (lf 105565330604086) (lf 96217938911367) (lf 96217938911367)) (lf 35737416605713) (lf 118211795902611) (lf 3293443)) (node (node (lf 118208171548823) (lf 123159932829786) (lf 118208171548823) (lf 118208171548823)) (lf 31339772698647) (lf 1794139) (lf 3277117)) (node (lf 157232243326990) (lf 35738222026781) (lf 57731273482279) (lf 3252619))) (node (node (node (lf 13355786375) (lf 15369224222) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 14564270279) (lf 139104933028021)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 5973385237) (lf 3522841)) (node (node (lf 32437673631771) (lf 1876070) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558553) (lf 68725987057755) (lf 3293511)) (node (lf 12953297049) (lf 103916399665309) (lf 1117024664621449384) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 14362001443) (lf 1812062219) (lf 1812062219)) (lf 7315234829) (lf 6241755211) (lf 1693419988130136120)) (node (node (lf 14161240211) (lf 15369502784) (lf 14161240211) (lf 14161240211)) (lf 100617462112403) (lf 14564384979) (lf 3309861)) (node (node (lf 120407060603027) (lf 136355683172466) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719513) (lf 121510733389981) (lf 3391835)) (node (lf 811043) (lf 9298010295745849426076) (lf 16175177901) (lf 138548129792016))) (node (node (node (lf 918828891648401546) (lf 100067235512366) (lf 918828891648401546) (lf 918828891648401546)) (lf 11142049619144025096206) (lf 1622158) (lf 1711436585662906428)) (node (node (lf 30238247673875) (lf 16107724912) (lf 30238247673875) (lf 30238247673875)) (lf 3825639445) (lf 123709622509781) (lf 3277107)) (node (lf 8043618172539877081226) (lf 1414163272303001642) (lf 6510321753) (lf 3211625)) (node (lf 1368103) (lf 680003) (lf 132507057856689) (lf 133051108442136)))) (node (node (node (node (lf 1597579) (lf 10603487262) (lf 1597579) (lf 1597579)) (lf 12416524455) (lf 13490512007) (lf 66528306159701)) (node (node (lf 6420178585566483398790) (lf 119858981978166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446929) (lf 120410953375891) (lf 3482023)) (node (node (lf 118208171532435) (lf 131956025983066) (lf 118208171532435) (lf 118208171532435)) (lf 1396146674501828630) (lf 1558295504352788506) (lf 3440961)) (node (lf 87421510402190) (lf 33539064438813) (lf 6913024071) (lf 3449251))) (node (node (node (lf 11208417415) (lf 136350046027806) (lf 11208417415) (lf 11208417415)) (lf 12550791339) (lf 15638012041) (lf 9298262528114529304756)) (node (node (lf 3422740499) (lf 15369453626) (lf 3422740499) (lf 3422740499)) (lf 8855301943827363070096) (lf 14832804051) (lf 3490077)) (node (node (lf 32437673615379) (lf 16242221170) (lf 32437673615379) (lf 32437673615379)) (lf 35737953542169) (lf 68725718605853) (lf 3211601)) (node (lf 15101075613) (lf 139100906021021) (lf 15906660523) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 15033172003) (lf 5033385995) (lf 5033385995)) (lf 12685025453) (lf 893005) (lf 16712114393)) (node (node (lf 15944596496403) (lf 136352327729216) (lf 15944596496403) (lf 15944596496403)) (lf 102816619585683) (lf 1777753) (lf 3326247)) (node (lf 102815008776339) (lf 136902151184565) (lf 139103322218701) (lf 3244381)) (node (lf 1859747) (lf 1441187618913452080) (lf 139104396091565) (lf 95667712540696))) (node (node (node (lf 17043571204103) (lf 13087653934) (lf 17043571204103) (lf 17043571204103)) (lf 96218744414351) (lf 6510157841) (lf 139104127525053)) (node (node (lf 47832447000599) (lf 16644595832) (lf 47832447000599) (lf 47832447000599)) (lf 12416622771) (lf 136904298930391) (lf 3408183)) (node (lf 10478164998020038606868) (lf 103916399648939) (lf 13060754226330580041762) (lf 3309933)) (node (lf 56628540203047) (lf 1728707) (lf 16175136944) (lf 10940022812)))) (node (node (node (node (lf 1105927) (lf 102265185058846) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 598087) (lf 68727597867061)) (node (node (lf 3288473613) (lf 12214648886) (lf 3288473613) (lf 3288473613)) (lf 106114751783081) (lf 8929188018558074372242) (lf 3211529)) (node (node (lf 7896026202252887867526) (lf 15033213024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 100617327796375) (lf 120410684874907) (lf 3547567)) (node (lf 15100797085) (lf 35738221912093) (lf 66528037642343) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 12214255651) (lf 22541129293831) (lf 22541129293831)) (lf 1417261) (lf 14698520779) (lf 1990871)) (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (lf 63225878454323) (lf 16443482325) (lf 3440927)) (node (node (lf 50031738740763) (lf 16913309820) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023577) (lf 105180088500219139439820828) (lf 3359063)) (node (lf 15101075601) (lf 139101174472877) (lf 15839543466) (lf 117657408552976))) (node (node (node (lf 11476787339) (lf 16107044899) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 14832738507) (lf 136905641238745)) (node (node (lf 86321931657363) (lf 14630469699) (lf 86321931657363) (lf 86321931657363)) (lf 6863008549520194945170) (lf 53332287348761) (lf 3309867)) (node (lf 120409073901723) (lf 136902151184537) (lf 139103053652125) (lf 3440993)) (node (lf 1482915) (lf 106115557171377) (lf 843823) (lf 10201096216))) (node (node (node (lf 9731956875) (lf 11677769774) (lf 9731956875) (lf 9731956875)) (lf 96768768655502) (lf 50033618231379) (lf 139104060407996)) (node (node (lf 47830836371463) (lf 123159664394326) (lf 47830836371463) (lf 47830836371463)) (lf 12685090997) (lf 136904298930389) (lf 3211577)) (node (lf 14832607389) (lf 103366643826858) (lf 893029) (lf 3482023)) (node (lf 96218610196615) (lf 1679555) (lf 1666395641519816786) (lf 105563585773596))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155772080156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 1876173) (lf 16443662515)) (node (node (lf 96217938911371) (lf 136351119769646) (lf 96217938911371) (lf 96217938911371)) (lf 35737416622097) (lf 102157552558725185994768402) (lf 3227907)) (node (node (lf 118207768879251) (lf 133055269191766) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 136904298930329) (lf 3440955)) (node (lf 1288046537603203086) (lf 1548349) (lf 2007269) (lf 3539315))) (node (node (node (lf 4764917767) (lf 119857371365406) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 598025) (lf 139104664576213)) (node (node (lf 792713258540826760) (lf 105565599039546) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849681) (lf 7852433491) (lf 3375385)) (node (node (lf 10330573028832560988168) (lf 136354475212896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35737953558581) (lf 1810525) (lf 3293509)) (node (lf 15100797073) (lf 106115557187757) (lf 136905372803241) (lf 3506557))) (node (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (lf 3288702989) (lf 1663115) (lf 66528305946681)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 1540279456911474710) (lf 3195173)) (node (node (lf 87421711769739) (lf 133057014022256) (lf 87421711769739) (lf 87421711769739)) (lf 101717107974297) (lf 139103053766869) (lf 3211609)) (node (lf 319523) (lf 9298023808194401697964) (lf 13429734148748914294828) (lf 131951059927056))) (node (node (node (lf 15944059559947) (lf 16644333688) (lf 15944059559947) (lf 15944059559947)) (lf 3154468903) (lf 13624729743) (lf 68727329235005)) (node (node (lf 117110136316053) (lf 835651) (lf 117110136316053) (lf 117110136316053)) (lf 3825639475) (lf 66526963769417) (lf 3162419)) (node (lf 8043618172539944263826) (lf 9150449853405433495704) (lf 9298154428528259072156) (lf 3195235)) (node (lf 1876141) (lf 1597507) (lf 925801) (lf 15369175064)))) (node (node (node (node (lf 1597575) (lf 133051376877596) (lf 1597575) (lf 1597575)) (lf 7046766601) (lf 56630687883271) (lf 1099011914909499570)) (node (node (lf 10671480967) (lf 12214362166) (lf 10671480967) (lf 10671480967)) (lf 62126769446957) (lf 133605361361107) (lf 3326211)) (node (node (lf 100615582834823) (lf 14630559834) (lf 100615582834823) (lf 100615582834823)) (lf 30239992635415) (lf 1558296054712647754) (lf 3350935)) (node (lf 1288046537603203086) (lf 68723839311931) (lf 7047274567) (lf 3375481))) (node (node (node (lf 10134610055) (lf 10604036126) (lf 10134610055) (lf 10134610055)) (lf 11745468587) (lf 15638012103) (lf 139104664330421)) (node (node (lf 3422724115) (lf 119859250413626) (lf 3422724115) (lf 3422724115)) (lf 132504104607889) (lf 6241820693) (lf 3244315)) (node (node (lf 50029859676187) (lf 16107044965) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023607) (lf 53332555816989) (lf 3342663)) (node (lf 15100780697) (lf 139100906021045) (lf 1080992018976014504) (lf 86871082516496))) (node (node (node (lf 2885804043) (lf 14362632278) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 7315497035) (lf 13872496542763149099064)) (node (node (lf 14161436819) (lf 12885737536) (lf 14161436819) (lf 14161436819)) (lf 102816485367955) (lf 14564384967) (lf 3326245)) (node (node (lf 102814874558603) (lf 138554706460786) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184567) (lf 139103053766813) (lf 3440987)) (node (lf 1368227) (lf 9298023808193998979228) (lf 16980484301) (lf 85772107743256))) (node (node (node (lf 918828892453707914) (lf 102266258800686) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524510375) (lf 13557612686) (lf 1711436585126035516)) (node (node (lf 17044108140551) (lf 16241279043) (lf 17044108140551) (lf 17044108140551)) (lf 7852204085) (lf 136903762043093) (lf 3309875)) (node (lf 1286173) (lf 1414163272303001626) (lf 193520556802136) (lf 3309929)) (node (lf 30239724216359) (lf 811075) (lf 16175169768) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 14430036103) (lf 68727329415253)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 133605361344659) (lf 3514795)) (node (node (lf 100615985488007) (lf 133055537627226) (lf 100615985488007) (lf 100615985488007)) (lf 1396146674501730326) (lf 121510733439179) (lf 3473729)) (node (lf 10671595673) (lf 68723570860077) (lf 6913024039) (lf 3506553))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (lf 11745452171) (lf 1044953874296258696) (lf 2040051)) (node (node (lf 5570224147) (lf 12483084346) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 16443416787) (lf 3522845)) (node (node (lf 50029859659795) (lf 16643981413) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023605) (lf 68725987057749) (lf 3162451)) (node (lf 12953264273) (lf 106115557138589) (lf 15906463915) (lf 102264245534736))) (node (node (node (lf 5033517067) (lf 15033720928) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 630797) (lf 16712114361)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (lf 133603213631667) (lf 53332287348821) (lf 3424553)) (node (lf 120407194820755) (lf 136901614280857) (lf 123709890863261) (lf 3318163)) (node (lf 368681) (lf 175926223011896) (lf 9298240007367613317292) (lf 100065759117336))) (node (node (node (lf 25840603766799) (lf 117659421818926) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 7584096273) (lf 139104597410012)) (node (node (lf 30238650327059) (lf 16912449603) (lf 30238650327059) (lf 30238650327059)) (lf 12685058227) (lf 123709622509721) (lf 3424567)) (node (lf 10478164998020038606860) (lf 103916399648923) (lf 1089996469384528034) (lf 3342701)) (node (lf 56628540137479) (lf 1859779) (lf 1990771) (lf 95667980976156)))) (node (node (node (node (lf 1006706695) (lf 105563719991326) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 5973286983) (lf 112434528969722038816768052)) (node (node (lf 3288473609) (lf 131953610063926) (lf 3288473609) (lf 3288473609)) (lf 97318524493969) (lf 8929206032956583854226) (lf 3457297)) (node (node (lf 7896026205551422750854) (lf 15369764960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388631) (lf 120960977617098) (lf 3178821)) (node (lf 10671562897) (lf 68723839311917) (lf 66527500755017) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 12215148598) (lf 40134926016521) (lf 40134926016521)) (lf 3288703019) (lf 1679563) (lf 1990839)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 32439284424723) (lf 14832803989) (lf 3473695)) (node (node (lf 50031738707987) (lf 16107044966) (lf 50031738707987) (lf 50031738707987)) (lf 66524279021593) (lf 123709890978005) (lf 3408215)) (node (lf 864778000343957648) (lf 139101174472861) (lf 15839346858) (lf 119856431841296))) (node (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (lf 3288719403) (lf 15906480331) (lf 136904835801273)) (node (node (lf 99516071190675) (lf 14631329882) (lf 99516071190675) (lf 99516071190675)) (lf 8929061901273753084066) (lf 66526426882121) (lf 3326251)) (node (lf 120409073868947) (lf 136901614182553) (lf 9298167940976811344076) (lf 3490145)) (node (lf 1417385) (lf 12953559225) (lf 201218144911406) (lf 13087473688))) (node (node (node (lf 96216999387271) (lf 15369355310) (lf 96216999387271) (lf 96216999387271)) (lf 96218677297294) (lf 63228026200147) (lf 1139544861982818492)) (node (node (lf 47832447049751) (lf 14362124374) (lf 47832447049751) (lf 47832447049751)) (lf 16443187381) (lf 123709622493337) (lf 3277113)) (node (lf 8117414155484147122316) (lf 103366643826842) (lf 958565) (lf 3359091)) (node (lf 100616656707719) (lf 1679561) (lf 1666395641519816754) (lf 10469531676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa2e145829510e1 0xa2c3d982890f71 0x220404287c48517 0x22024a9c5d90bb6) (w 0x220a4aac93f0bb6 0x25564aa85d90bba 0x1c444abc7ab0d71 0x11aa4adc18912b3)) (q (w 0x13a43f4495d80ba 0x25863d5871092bf 0x6244b1c95907b1 0x248c27487ea92cb) (w 0x4f40c449679292 0x25ae02e809492d3 0x1c6a4b6c08508d5 0x257c490471b8d32))) (q (q (w 0x1a5c38c495f9286 0x1e4a4b7c6c107b6 0x25ce38a89718f2a 0x22c24bac3db0c96) (w 0x1a643cc4977827a 0x102a4bcc6c30c9a 0x1eac37044fb89f6 0x25ee3ca875c8dc3)) (q (w 0x1674324497d8f26 0x244c09e88b692ff 0x260e4ab87589303 0x11aa4c2c7ab0f1d) (w 0x1eac381498780e2 0x262e1b887591313 0x263649f84770f89 0x263e41884770f5d)))) (q (q (q (w 0x76439387570d99 0xf6a4c9c3fb1323 0x1bca4cac64d12e6 0x110c28f4985930a) (w 0xfcc1fb85ba932f 0x266e20684689333 0x11aa4cec05b08d5 0x1a64361499f887e)) (q (w 0x2686040846c8d87 0x1f2a4d1c23504fd 0x26964a4892708ee 0x20324d3c12b0701) (w 0xf6a4d4c9150a5e 0x1df435f49ab8bd6 0x3fc4b449ad8dc6 0x26c61c6880c935f))) (q (q (w 0x20724d9c40d08d9 0x11b24dac819046a 0x1c44d949b78106 0x26ee09e818a9373) (w 0x26f60e982db0035 0x1b144dfc79b0dcd 0x6524e0c1d9058e 0xcbc18949c38236)) (q (w 0x271e21785b0938b 0x6324e4c38f07a9 0x94c33c49cb81e2 0x262438849cd84a2) (w 0xe3c1eb836d139f 0x274e35e818c93a3 0x231c464854311ad 0x275e2e485ee93ab))))) (q (q (q (q (w 0x6324ecc5c90b75 0x7aa4edc3d912b2 0x1dec39249dd86a6 0x1e8c3ad49df8d46) (w 0x213c00d49e18f42 0x24c43649e391b6 0x279e34d879e93cb 0x1c644f4c7610ebd)) (q (w 0x1a4e34986f693d7 0x279c35c49ed862e 0x1e843d1871293cf 0x6a4f8c3d913df) (w 0x1d2a4f9c14d02a2 0x27de3ac89f58f56 0x1c124fcc6970e11 0x27ee35d87058f46))) (q (q (w 0x22ba4fcc9f90ea1 0x27f6455884313e6 0x214e46f88530035 0x27f40a9814b029e) (w 0x27f64fa879e91bf 0x27fe43588f90035 0x211e46188470035 0x215e42b88e30035)) (q (w 0x210e45588430035 0x277e1fd89df01b1 0x28062aa85510815 0x13ea4eec35913b9) (w 0x1a5437144f189e2 0x1a56049887a89f7 0x59e0b4801102cd 0x58e00a801902c5)))) (q (q (q (w 0x5a61f983f50a3d 0x1932371c7ab0de5 0x1b8c3884a0392e6 0x1be2503c317140b) (w 0x1b0418b8a098d2e 0x16142c386769417 0x283e3ca8740941b 0x284e2648a118d7a)) (q (w 0x1e3c50ac7ab0e79 0x286634986bc942f 0x6a08fc0c5023d 0x242241fc891107e) (w 0x286e4628893065e 0x228a2a5c54b0815 0x287644b889309b6 0x1b0250fc7a30f41))) (q (q (w 0xcbc49346978d2e 0x1b1a360c8971192 0x1bf60ec86fd0f3a 0x21dc1d2829d03d5) (w 0x9544568901109e 0x24f443589dc9443 0x9ea511c3a70756 0x1a2c3764a258126)) (q (w 0x7aa345c6cb0592 0xfea427c901109e 0x74c1be4a278e3e 0x161c33c4a2983a2) (w 0x28a44ee8a2b8b0a 0x24f443581ea93bb 0xd4c1ac89dd10d7 0x76434886ce927b)))))) (q (q (q (q (q (w 0xfec17689908d23 0x8cc045827e8d9f 0x1cf639e84c89323 0xe9c1f2824f06f9) (w 0x28a61d5837e93bb 0xf62516c06106f9 0x2244234a2f93d6 0x28ce11a82769463)) (q (w 0x28d60ac80870329 0x65251bc2350b7d 0xa941f24a398126 0x28f638286f49477) (w 0x1cfc51fc7a30e99 0x11b2521c5111483 0x12042884a458826 0x2224152894a948f))) (q (q (w 0x1bdc3ca89d29493 0x11a402f80948def 0xfc420c49d388da 0x2936509818c9497) (w 0x23b2527c81910ee 0x244a528c8e90bb2 0x29564a08a538902 0x295e1c7838d1025)) (q (w 0x296645b838d1015 0x296e407838d1175 0x29763fb83a11111 0xa6c2f9825304ed) (w 0x29864b7818c94bf 0x1bf649b86fd0681 0x298e41d88750035 0x80a532c23304f5)))) (q (q (q (w 0x8642fa4203839e 0x7ec14e827c94cf 0x20bc096880a94d3 0xb2c1be4a6b916e) (w 0x10cc2fa4a6d874a 0x21dc26d888694df 0x24a429a890c94e3 0x166c2fa4a73900e)) (q (w 0x1a6c381837094eb 0xd9c0f083628e07 0x77c0f2836486c7 0x29de14383da86cf) (w 0x1c1c3c1c7950f05 0x1dfe3d5877e94f3 0x17d253dc5c50be5 0x105c2364a7d8442))) (q (q (w 0x2a0610d82b094ff 0x2a0e1f883f308d1 0x19b4542c9ef07ad 0x119c27884d2950f) (w 0x12540838525087a 0x11a426885249513 0x2a2e23b890489a3 0x2a36482863d128d)) (q (w 0x2a3e481863d1281 0xdfa548c03708d9 0x1e42549c2f505fa 0x192c3348a95943e) (w 0x2a664e7836e952f 0x1b1454dc79b0d01 0x193254ec1d9000e 0x13a43264a9f8c2a))))) (q (q (q (q (w 0x2a8e30988349543 0x17ca3c0c7a30f01 0x17142f74aa58502 0x2aa631c8902954f) (w 0x2a8c41b4aab9286 0x2ab62d385f49547 0x2abe31b8639120d 0x2abc4a6863d1211)) (q (w 0x224c31f89069563 0x190431e88a09567 0xadc1914ab39566 0x1a0c3408006956b) (w 0x1a0e222846a8d03 0xc6419982c11561 0x1bcc18a4ab7862e 0xa942fa4ab98d36))) (q (q (w 0x2af601c846c9577 0xc6255fc6130c01 0x1942560c36d147a 0x9fa561c317130a) (w 0x12d42b44ac5957a 0x73c0e8827e958f 0xcb419787ee9593 0x2b364e783709597)) (q (w 0x78415583cd07c9 0xcbc4384acf83be 0x24411d4ad190da 0x27ce02e815313e6) (w 0x19ba34cc6990e15 0x184c336470b8b8a 0x2a861998aa095a7 0x15da56ac09308d5)))) (q (q (q (w 0x1e7a56bc1d50b02 0x14ec3344ad99312 0x18403185c295b7 0x2b7e221846e95bb) (w 0x1342570c44308d5 0x17c2e144d18886 0xcbc1ed4ae380ba 0x2b9e4be865095cb)) (q (w 0x17fa574c5c90b79 0x89c13f4aeb8c22 0xe413e4aed83da 0x19f425e856095df) (w 0x2bce11a827a95e3 0x19ea578caf10cf1 0xc4a57ac611070e 0x172433b4af7947a))) (q (q (w 0x2bee23b87ea95f3 0x207a57ec4771061 0x18e44494aff865e 0x2a2c3de4b018c76) (w 0x230c19788f49607 0x2c1e1608602960b 0x15da584c4770f79 0x18fc2bb4b0b8c6e)) (q (w 0x151e2a3854a961b 0x152e0af84950a49 0xc52587c41308d1 0x2c4e1eb8b11940a) (w 0x64278810709a5 0x2adc51e836c962b 0x94412a827a962f 0x2c6e109827a9633))))))) (q (q (q (q (q (q (w 0x9fc10980350409 0xb041b74b1d84f6 0xccc0d087e0963f 0xb72590c3071436) (w 0x18fc33d860f05ee 0x12de25b849c9647 0x251a592c34b07c9 0x12f433e4b2788ee)) (q (w 0xfcc1fa85249653 0x1c7c3cd87369657 0x2cb63cd87308e6f 0x298a597c5430ae5) (w 0x1942598c08f0126 0xeac33d4b338b36 0x10c42178224966b 0x2cde2fa8830844b))) (q (q (w 0x2ce644182870f8d 0x2ce2144c25d0512 0xccc46a4b398516 0x2cf633e88d69677) (w 0x2cfe04780350329 0x102a5a0c4930a49 0xe643fe4b438a82 0x2d1e25c840a968b)) (q (w 0xad2518c08f1461 0x87c2d84b4983ca 0x102a5a5c5ef0be6 0x13cc2054b4d8976) (w 0x140c2054b4f89da 0x2d4e2e28aa496a3 0x19325a1c53f1685 0x8dc13f4b5589c2)))) (q (q (q (w 0x2d66049846e96af 0x1f4e3ef87d30035 0x1a6e34d879f0cdd 0xfec0038a9b0e3d) (w 0x2d6e16b83849537 0x19da5aec3a70701 0x4cc4014b5f8976 0xcb43ea4b6191f6)) (q (w 0x89420c4b6390da 0x28be517856e96cb 0x158e2b184050ac9 0xf6a2b2c44308d1) (w 0x221c5688315140a 0x1ed2502c86d10e2 0x22225b3c86d00ee 0x3541644b698cf6))) (q (q (w 0x1aa43738315024a 0x1eac3ca879b0de6 0x76438887150d8a 0x184c1d0861d07ae) (w 0x1a2e34581d88dcf 0x12c422d824d1325 0x19b433783370676 0x1e7c1eb817502ee)) (q (w 0x15ba5b5c7110d62 0x3cc0c44b6d9306 0x2dc63d186ba96df 0xdbc5b9c9fb0315) (w 0x18f42bb4b75871e 0xe840978b6a8aef 0x2dde4fd837096d7 0xc525bcc12d16de))))) (q (q (q (q (w 0xe841eb46f78dee 0x280e50183d696f7 0x1a6e287869b0e95 0x25a43a6cb710e99) (w 0x10ea5b8c13d0a26 0xfec38f879b0e62 0x1cc622580510e3f 0x2df628284ff0815)) (q (w 0x194453ac28114e9 0x2d425bfc33d07b6 0xc0c1be4b5189fa 0x4b40c44b8185f6) (w 0x3cc26e8a129707 0x14b42894b8596de 0x2c6e58d827e970f 0x15ba5c4c0631339))) (q (q (w 0x2e362888b8b93ee 0x1d442fe87610f09 0x1a3c3878732971f 0x16ea5c8c0070876) (w 0x2e5621f8b938b9e 0x1d0a5cbc4470b85 0x286418a4a099412 0x22225cdc1891733)) (q (w 0x25ec2b74b9d8b92 0x166418c497b8e82 0x1d7c3b086f9173f 0x28440c64ba181fe) (w 0x284c0c44ba3898e 0x2d6a5d2c0ff1427 0x84c1014ba78472 0x2eae0bf87f69753)))) (q (q (q (w 0x14b45d6cb9d12a9 0x1ae43d587590ade 0x1ae640c886f12d2 0x14bc44483b50fed) (w 0x1eac39e4baf8a5a 0x2da239ec7591742 0x2da6293852d175e 0x1cf607f873d0add)) (q (w 0xfea5d0c0e70251 0xe645d547298e52 0x2ec62b9887a9757 0x2ece3258591062d) (w 0x19ba5dac0890329 0xe3c1eb8bb793de 0x2eee19986509773 0x21d431e841908d1))) (q (q (w 0x2efe3b08742977b 0x19ba5e0c5350fed 0x15ba5e1c36f15b2 0x2f163d087a30eb6) (w 0x2f262968bc78cd2 0x189c44486110b8a 0x12f425d88791762 0x2dec29a8bb69797)) (q (w 0x21c456887f714ba 0x21ec3ea81bb035e 0x22245e58a7109c2 0x21dc31f85c50c4e) (w 0x21e431b88870c7a 0x2f3638d8b7a9797 0x2b443fb8bcf8ec6 0x6840cb856f10e2)))))) (q (q (q (q (q (w 0x2f4439e881897a3 0x14b415b886d1102 0x18f443b863f17a7 0x142c5d68637110e) (w 0x2f5643d86370c7a 0x2ee42b1819b10e1 0x130407a83330d72 0x2f4c061886f0faa)) (q (w 0x14b4223801b137a 0x171443a883b0cc6 0x221c43b863f10da 0x183c31e88790c6e) (w 0x2eb443d85b31796 0x2f2c307887917aa 0x1bea2b1cbbd0b66 0x2dfc43846b98e3a))) (q (q (w 0x1eac0d487110f1e 0xc5437b86f31032 0x13fc3ea80f50666 0xe640998bc28df7) (w 0x130429385530fee 0x30c43780710df6 0x111c00d89bd08da 0x21b443a883b12aa)) (q (w 0x18dc443863d10ee 0x2eb431f860f056e 0x21d420c85c50ac6 0x16cc5e5863d10f2) (w 0x6e404a44c1977a 0x1f54223846d0346 0x130453884e110f6 0x18f420c8877177a)))) (q (q (q (w 0x110c31b888710ea 0xcc23444c1977a 0xe641b7456388d6 0x12f44cb8bca8df7) (w 0x2ee62b184c0975b 0x14b45b48b231111 0x652591c83b0a4e 0x88401b83e506ee)) (q (w 0x2da615585f508da 0x19bc5c38387134d 0x1d843d587a70e96 0x21e42b7875f0eb2) (w 0x1d7e31e863714e2 0x1d2c3fb8133170d 0x1d6440c87ab0336 0x271239ec56f0e7a))) (q (q (w 0x1e4437a86510b22 0xe3c33787a10f46 0x21bc39e887115a2 0x25542e488890ebe) (w 0x16dc30782b71646 0x29c45dc84390b66 0x2c44085c510f6 0x221c43b863f10da)) (q (w 0x21e42608bad0c6e 0x1e543a7473d8c7a 0x4bc32885130f26 0x1f543fb83330a6a) (w 0x17d40dd81b50b36 0x163c264475f8556 0x1d843c787430ca2 0xc5437986f90f56))))) (q (q (q (q (w 0x21b407f875f15a2 0x281414686e68de7 0x29743d980f51406 0x6740d387d50fee) (w 0x2da44388ad10346 0x81c37988191662 0x20e41b482d103d6 0x2443f887d1076)) (q (w 0x21dc31f886d0016 0xadc31b88870c7a 0x2f045b846e79112 0x2c444e446f3836a) (w 0x3fc379887115a2 0x69c15846f390da 0xa0437988190352 0xb740f085b10bea))) (q (q (w 0x173444486e710de 0x21fc41d89550b92 0x21dc31f800b1102 0x18f443c8637110e) (w 0x2ce450242dd856e 0x1b9e0dd81b910e2 0x21c45688ab916d5 0x149c2a981bb0fee)) (q (w 0x1b9c2e485731112 0x1f540d1881901fe 0xb7426a84e109be 0x10e42d9860f056e) (w 0x21cc43c873d1772 0x18fc436887d1072 0x18dc443863d10ee 0x21ba16ec4c1175a)))) (q (q (q (w 0x13542b944c186fa 0x1b9e15583e489bf 0xb7616e84431771 0x1062379c0831031) (w 0x62a20cc4690ac6 0x13d42b9473d9306 0x102c2e589548e87 0xb7643f887505ba)) (q (w 0x13061c3838f0981 0x15ca3afc0ff0311 0x1d5c3c4479388c6 0x1e861fd86210e4e) (w 0x1d743d5ca0f098d 0x20ee21c85c28f67 0xdfa391c72307f5 0x6ec3ea49a78606))) (q (q (w 0x27264368ad10666 0x143c502c4390831 0x1d043ca874f1573 0x1f545e888188e83) (w 0x1d0426380f501fe 0x14b443b886d10ea 0x21e45d8888714e2 0x102c24784b3096a)) (q (w 0x25542e485cb1112 0x11ec31f863d0c6e 0xb7643a887f05ba 0x1062247c95d0b7d) (w 0x2c8e2058741887e 0x147a5b4ca5d10e1 0x144a5d6c4410a82 0x1c9c1fd4bb1827a)))))))) (q (q (q (q (q (q (q (w 0x2ee619e83d68e4f 0x17ca5decad107ad 0x1cdc1fd4bc1849e 0x1d463b087508e6f) (w 0x16fa5e1c1610a49 0x25843a54bc19782 0x258607f83148e97 0x25525e5c06d02fd)) (q (w 0x2ef44384bd19696 0x2f3e5e7856e977b 0x123a5e9c19702d5 0x25cc1eb448f888e) (w 0x19da5ebc65117ab 0x2f42313c6270aa2 0x19dc4444bd990fe 0x18dc16e8bd897b7))) (q (q (w 0x2f661d4837e85bb 0xdd61ba82510475 0x19b25eec59b0c91 0x27241eb4bdf95b2) (w 0x2f8e1fb8ad697c3 0xb8a56bc3f115ad 0xfd424d42e383a6 0x18ce2c386328937)) (q (w 0xb8231ac5870c69 0xfd424f42e183a6 0x8ee0e8823a893f 0x127224cc3f50931) (w 0x73c102449d87ea 0x271e2c189c6840b 0xb7a318c5870c61 0x160c2d642df83a6)))) (q (q (q (w 0x16be2c185ae8b5b 0x16c22ebc5850bad 0xf4459c45b18b06 0x2cc60448b309673) (w 0x2c2a1fac3f5096d 0x75458644b783aa 0x15de0ea85769617 0x8a21bac1d306e9)) (q (w 0x15ec2d142298392 0x18862bf86208b47 0x8aa21dc3eb0875 0x15fc311422b8392) (w 0x187e2bf861e8c47 0xb1a164c1cb0591 0x15f42e342c78396 0x121e1f684868b8f))) (q (q (w 0x7e2244c3ed0911 0xfa420841c7838e 0x10460e6857483f3 0x24f22bac08716ad) (w 0x2c84484493d9446 0x2b265648b1c9447 0x2702341c0890d05 0x219437e49c18396)) (q (w 0x27ce0e889f28dfb 0x2e42586c3f116c9 0x2cac5444b1d87d6 0x1a3634680069513) (w 0x1a347c68f000d 0x1a1c00346858d0a 0x1e34480068d0f 0x762344c6c503b1))))) (q (q (q (q (w 0x1b240ec46c58d8e 0x1b2636581d88d8f 0x8420ecc6cd03b1 0x1b5c10846cb8db2) (w 0x1b3639083fa8423 0x177a1fdc72507f5 0x1e8c35945df8ef2 0x1aa63ca86a88d67)) (q (w 0x1a7a108c7950421 0x1df4365469f8efa 0x1aae3b086aa8d97 0x1ab235ac7610d69) (w 0x1c7435b46ad8e3a 0x1b5e3cd87648d6f 0x1b4236cc79b0e55 0x1e743b346d18f36))) (q (q (w 0x1ba63ce86e88e3b 0x1b12342c79d0d09 0x1e7436646c58f3a 0x1bae3c686ea8d9b) (w 0x1b1a343c78d0d0d 0x1e3439146c78f1a 0x1e3bd80068e43 0xfea364c77b0d91)) (q (w 0x1d5c39643fb8ef6 0x1c963ab87388e47 0x1a32395c7570e91 0x1d5c393468d8eae) (w 0x1b5638786d48e4f 0x1bc236fc70f0dbd 0x1c3c38046f18e1e 0x1a3e387868e8e03)))) (q (q (q (w 0x6a0e7c1cf0035 0x75400d41dd83ba 0x7460e8801a83ab 0x6a0e9c1d30035) (w 0x212400d41db83b6 0x1cb640b801a8e1f 0x6a39cc85b0035 0x217c00d474990c6)) (q (w 0x1d863fa801a8eaf 0x6a3b2c8670035 0x340f5401b8f62 0x4e00981ea801b) (w 0x7aa00bc01703d5 0xfbc20841eb9096 0x8644e344118af2 0x12de1fb84b68ecf))) (q (q (w 0x15da3bcc3f71615 0xfdc0ea457787ee 0x1c3e1f3870e83ab 0x1cb20f5c8e503d5) (w 0x23a439c472d9046 0x1d2647887488e73 0x1d823abc8ed0ead 0x23d43b247619002)) (q (w 0x6e3dd801a8ecb 0x1bea3bdc70506dd 0x340e946fb8266 0xe341eb477d8026) (w 0x1e5623185f28f1b 0x1e6e2cf85a11325 0x62a3cec71b07b1 0x1a3437747a38e9a)))))) (q (q (q (q (q (w 0x1ec621e84188ddf 0x19423bdc77b0d75 0x4bc3af47bb92e2 0x20063fb88190feb) (w 0x206240bc5d31695 0xe7c34848498316 0x216e21c846a9097 0x217e33789fd0a25)) (q (w 0x218e1cc85350266 0x2dfa433c38f1771 0x271e43887d509c2 0x62a585cbb707b1) (w 0xf62590c66f13ce 0x25cc3284b578502 0xa042cd8b6587b6 0x298a5c8c5f30bde))) (q (q (w 0x2f960098017001a 0x2dba5f3c00b02d5 0x1f543fb8be9825e 0x1e725f5c1bb036a) (w 0x17142f987530502 0x293a5f7c51317db 0x13843d54bf181e6 0xeac33e47ab8d7a)) (q (w 0x2fd62e2866897e7 0x131a5fbc9fd0a21 0x138407985111482 0x3c45d94bf98902) (w 0x21dc320886d1392 0x20643ea812f17f2 0x2ae25fdc1a90376 0x221443a88770902)))) (q (q (q (w 0x19045f04ab985ba 0x2fec4388a5d1572 0x1c6c35c89f512e2 0x19a43d4879f0f4a) (w 0x1fdc2938b4b0b8a 0x184c29f88790aa6 0x154444482dd110a 0x220443a887f0816)) (q (w 0x2f9255cc88712aa 0x2f8643f835506b6 0x2dbc5fdc74d0a21 0x6ec40c87d5025e) (w 0x29ec3374bfd8352 0x143c5f6869a97ff 0x21c452e84190872 0x18e443b848117fa))) (q (q (w 0x1fdc2a888890a4e 0x255429f88790aa6 0x2ae443a887f0816 0x19b229fc2dd110a) (w 0x2ae61cc813317ee 0x19b437d85fb0a21 0x2fde4ac83d697db 0x2e6a600c53f0ae5)) (q (w 0x27c43364c038582 0x27c630985350742 0x175a602c3b50cf5 0x16ec2e18c0784a6) (w 0x1eae07987aa9813 0x6a440c848117d6 0x131a5f5c1bb0faa 0xc40e74c0b81ea))))) (q (q (q (q (w 0x13840798ba2981b 0x304607984c6981f 0x304e2e387270ee9 0x131460ac5950bf9) (w 0x28543bf8881182f 0xcf4309864d0f1e 0x21c419e8b91173a 0x21dc3ea848117d6)) (q (w 0x300426a84ed09fe 0x21d443f840b12aa 0x2e7616e8885110e 0x298a60cc4430a45) (w 0x147628e8b890ac6 0x306e18a85fb0c99 0x2dfa60ec0430251 0x1af44ab89710e22))) (q (q (w 0x30862598996983f 0x102c5ce88791802 0x14fe29f887510fe 0x2e7658a811114c5) (w 0x2ae2611c44f1639 0x55c5314ab98a6a 0x13f46004c2582b6 0x21d443f840b0a7e)) (q (w 0x300609585228a7f 0x3022315c62b0ced 0x4cc5f64c098886 0x14d42884bed8a6a) (w 0x184c5ed4c27825e 0xc0c33e4bdb8c22 0x30ae18186329853 0x30b632581230c91)))) (q (q (q (w 0x143a617c7830e9d 0x30ac33e4c31971e 0x11742dd4c2b8cee 0x2f9643f8be49867) (w 0x19f261ac7370911 0x102a5d7c527175e 0x19f22adc55b0aba 0x12e45af455d84aa)) (q (w 0x171a61bcc2b16bf 0x30e6334866d0496 0x2a9a3b9c7730b8d 0x2a9e32486690b36) (w 0x30ee09787a30a25 0x2da60cb81a116d1 0x17d261ec42f0bdd 0xbbc3104c3f855e))) (q (q (w 0x121a620c6490ca2 0x121e2ff85fd017a 0x310e2e584410b75 0x311632081ad15a1) (w 0x19b2623c5c91879 0x27ac2b74c49978a 0x30e2626c3d71897 0x121a61cc7270eea)) (q (w 0x94411d44878e6e 0x1cde290867d06f2 0x151c61e8b9d09a5 0x1cde43f88750e6e) (w 0x1cdc24585171855 0x16ec2de84410892 0xe02245c5c917c6 0x1ecc2b745178756))))))) (q (q (q (q (q (q (w 0x1ece0a9837e8e6f 0x17ba5cec38d145d 0xb82627cb4b0b52 0x314e1c08c5185ee) (w 0x10cc4eb4c55870a 0x316621985ee98af 0x298a62dc14f0701 0x127262ec111020e)) (q (w 0x2eb462fc523019a 0x318620285410882 0x17ba5b5c53516d5 0x29745dc4bf597ea) (w 0x318e11885d69773 0x2ee2632c5b50c1d 0x19443ea87990e36 0x16ea633c4d50a0a))) (q (q (w 0x2a9a631c5c318c6 0x17f2553ca1f12e2 0x17245c84c698822 0x15342a4840a98d7) (w 0x170c2318c068a93 0x1b6c114454d8b76 0x19ba636c6c7180f 0x174c33b4c6f93c2)) (q (w 0x31ce2e585ee98e3 0x102a63ac5cb0b75 0x102a277c4f909de 0xdc227cc5090a02) (w 0x317c28f4501825a 0x317e1c783d68a13 0x2e4a63bc38f07b1 0xecc33e4b938882)))) (q (q (q (w 0x1b4c0e34c798ba2 0xe0406582e08da7 0x86c2fa4c7b86fa 0x17bc2e68be518fb) (w 0x3206181863498ff 0x320e2e883c30cf9 0xac2642c59b13ad 0x101429f4c87849e)) (q (w 0x149c2b94c898802 0x323621c85149917 0x323e1e083c317c9 0x1fda648c38f145d) (w 0x320e293852f1906 0x143a649c38b0d11 0x62264ac43913ea 0x149c6004c9781e2))) (q (q (w 0x14b43cf8bf49933 0x326e1da856097eb 0xf9264ec5d50cf1 0x10e44cd4c9f874e) (w 0x2552650c4c51337 0x328e21f8be318ea 0x11a25f6c39917d9 0x266c2874ca58872)) (q (w 0x329e50a89f5098a 0x30242a684050a11 0x32ae3ac856e9953 0x21dc24084d5194e) (w 0x11a42168418995b 0x32b443c8443195f 0x221443d88750c72 0x1c45988848995b))))) (q (q (q (q (w 0x1cbc1fc81f89963 0x154059868f163a 0x13142878511004e 0x309442440b3898e) (w 0x131423d85250256 0x11ac2b1840d00e2 0x94c11d43f988d2 0x264e10489929093)) (q (w 0x1b92612c05706e5 0x298a14bc2970d8a 0x10ea372c08100fa 0x2f8c2dd4b2d965a) (w 0x32d6225871e9967 0x17f430182eb0c45 0x135c02a8cb4996f 0x329c287851109b2))) (q (q (w 0x174433c4cb593ea 0x302e26e8c0a9973 0x18ae2a3862b0815 0x2c2a654c4431951) (w 0xbec4d34b0b94ba 0x2543308be502aa 0x298c61f8be10556 0x2f863088660934f)) (q (w 0x1e7c1ed8669064a 0x269c4388cb50e22 0x1742fa823b0502 0x158c2d285c50b9a) (w 0x10642dd85c308d6 0x21dc439887d10ea 0x6b40d08800996b 0xa0433283d89003)))) (q (q (q (w 0x171422a85f31872 0xb409446658bc2 0x32c265dca4b006e 0xe045f282cf0256) (w 0xe1c2db85cd0982 0x1b92260c38f10de 0x2f941588305059e 0x13042de85f30462)) (q (w 0x102c0728cbb08da 0x196c32985a50b4e 0x21fc25b863910ea 0xe3c4378387087e) (w 0xd5c63f44c190e2 0x297426086110cc2 0x21c4332869b0cd2 0x1f5426c84d71002))) (q (q (w 0x1d6c3cf8c0b0ade 0x27d438d86c3141e 0x143c3a9874f147e 0x21cc43e8cb50872) (w 0x18ec436887f096e 0x18e443b89550902 0x269c11d44c19112 0x16942e6805d0bea)) (q (w 0x16ec2e1846b0ac6 0x2f92332c8750832 0x273433c823b075e 0x16f432985a7088e) (w 0x13042e489d70b76 0x130643f84b712aa 0xeb463f86350cc1 0xdfc33a8c090ad2)))))) (q (q (q (q (q (w 0x8ec0af8525019e 0x10bc02e8a630a12 0x11ac2b183ff0802 0x94c43a841908d2) (w 0x18d622185c30b76 0x18d24d3c5490a45 0x21e443f84b70c72 0x21ec4428cad0982)) (q (w 0x131401381f88983 0x173c6154027898e 0x120405946358816 0x2f765ee8bf48167) (w 0x2a9e3ad8aa70eb9 0x115461c4bf58ade 0x25742e14c7f8cd2 0x2f72658c447195b))) (q (q (w 0x1dfc60b4bdd8f1e 0x12043098bdd142a 0x1dfc38e8c68982f 0x184c60b8bdd0bbe) (w 0x32ca2efc4810bc2 0x12e4610471d8872 0x305e21f8c7497bb 0x158c11d854b14c5)) (q (w 0x16ec2e182531962 0x33428e4c218886 0x147622189970a46 0x15ba634c0e101a1) (w 0x308443c497d92fa 0x32d6200856098eb 0x172457c8c451696 0x184c19988890faa)))) (q (q (q (w 0x21fc32486510c22 0x32f6320886d110e 0x275c4448613154d 0x1d744b88cbd0b36) (w 0x21ec610856f110e 0x255443f8577182e 0x1a42610c8850982 0xf6c147c28f0526)) (q (w 0x21f43cf8c7e8527 0x2d2a65ec5e110e6 0x11ec2698cbf8826 0x111c43c8c5d0a1e) (w 0x171422785bb0886 0x21f443f86691872 0x221c30985e110e6 0x2e1c398818a9873))) (q (q (w 0x68440c4731825e 0x2b4462287f70e62 0x3306320887310fa 0x52c40c87310fed) (w 0x298c07080d102aa 0x102c439887d1962 0x134c4378413082e 0x17fc23d82b70582)) (q (w 0x2ecc2c480e90bfa 0x21b443a8cc10c96 0x15dc60b88810c82 0x27d4371895710fe) (w 0x31d43098cbd0efe 0x27d461c87a512e2 0x221c4448613197a 0x2bc2070c87f0aee))))) (q (q (q (q (w 0x21bc5688c450756 0x18042c482c10c96 0x2204320886d1862 0x143c3a789710f06) (w 0x326c11d473190f2 0x2f6c33c89cd096a 0x134c23d87310c22 0x10e42238c5d197e)) (q (w 0x172424585bd0b76 0x138c27384d501c2 0x255460b84e90faa 0x221426088871842) (w 0x38643f857710f6 0x179c3348a950c91 0xfe2245c6130bca 0x3fc0c643f98886))) (q (q (w 0xfe61fc88788e63 0x1b0c50a89f50166 0x20e443987630eb2 0x3845388877110a) (w 0x220c2ec887b0982 0x220e2408ca690fb 0x384538887d0add 0x32ca43ec87b0982)) (q (w 0x19a443c85c50886 0x22143ad8a1f0bbe 0x177c4eb88888bbf 0x1d744b886490b36) (w 0x1c7428745df8ade 0x28541fc89f50902 0x22143b187590d86 0x184c444856f0b92)))) (q (q (q (w 0x2214443887d0bbe 0x13040708a7110ee 0xb9c4e040e190f6 0x1c9c3c4861e87f3) (w 0x177e038846c8983 0x1c7626489b90319 0xf6a43ec45d168d 0x12ac26049b995a2)) (q (w 0x10bc23442f185e2 0x298e223846a8983 0xbc633782f10cd1 0x2a5624b815f0a49) (w 0x21c23a0c3ff0e81 0x2d7c2054b47945e 0x21b25afc5c918ae 0x26ec07f886f16b6))) (q (q (w 0xb6c1c24b5b831a 0x2ece2e485f285b7 0x194419988010fa9 0x2eaa400c5ef0b36) (w 0x2cc4437806d0186 0xe1c40c83810106 0x16dc337860f16b6 0x1c42e285cd0b66)) (q (w 0x2cc6221887900be 0x200414089b910e1 0x4ac3088b310be6 0x143c5c38aa708f6) (w 0x10e422188790abe 0xffc436846d08d2 0x22244aa82dd0802 0x1c6c31f8877110e))))))))) (q (q (q (q (q (q (q (q (w 0x1d644fa87630d86 0x1d744b8875b143e 0x18dc31e8a710ade 0x2d1a4dcc87b01c2) (w 0x20643ea81a116d2 0x17d407f80f50502 0x26e4206842f0992 0x21b42b78759142a)) (q (w 0x18dc538895505ba 0x38431f863d10ee 0x200456849b990f6 0x1d7436189710ca2) (w 0x166c2b788790ec6 0x30f423485ef0886 0x18fc43685c905ba 0x221c31e8a7110ee))) (q (q (w 0xeac5de48018c6e 0x20044aa4a71870e 0x38643d80e11372 0x1d6450a89f50165) (w 0x17142dd40b38ade 0x1e8e3d185109003 0x19ba4dcc44b1639 0x1c9c3c44aa78bca)) (q (w 0x1b0c50a871c95a3 0x2cc6293851c8e3b 0x21ec070852d10f2 0x2cc40704b479112) (w 0xe3c1608b129663 0x16f4223823a9627 0x320c5d78b5b8b76 0x2da65f189550b92)))) (q (q (q (w 0x2d1a5d5cbbf0f09 0x21e443d80e116d2 0x10142e98c2a96d3 0x2da65988b68975f) (w 0x323c16e85a913ad 0x1fdc29385c90cfa 0x2d1c5b489550a5e 0x2cc443d80e110f2)) (q (w 0x21ee20a846c81c3 0x1312598c481098d 0x163c5dd4b478902 0x221431f888110da) (w 0x28fc4b8850f0902 0x63452786bb0d7a 0x21dc40c80f3110e 0x2eee0d980e096d3))) (q (q (w 0x14fa5dec6131405 0x11ac236842d087e 0x12045d14bdb81c2 0x328c5a74c2181e6) (w 0x3842fb8c2110ee 0x30c626a887510fe 0x3cc0c68c1f12a9 0x140c279888710ee)) (q (w 0x1c4618888505ba 0x1354070887917b6 0x206428e8bdb8faa 0x6d40ce81af10e2) (w 0x132a60fc0e10ae6 0xe0a618c50f1482 0x17bc22385b7137a 0x30c4240888512aa))))) (q (q (q (q (w 0x21dc0798b7110de 0x1034209842f082a 0x21d4235846d0872 0x30e63ea80e10a7e) (w 0x2c017849f09a5 0x132a622c41313a6 0x28fc507850f1336 0x12040c686bb0d7a)) (q (w 0x17dc622887701e6 0x206443c80e11912 0xe6c164499b80e2 0x2d8c37686f707ae) (w 0x4ec31f800710da 0x2dc428785130906 0x11a44e98439003a 0x28fc442883910e6))) (q (q (w 0x6344ab87110d76 0x20e640c87d501e6 0x13842e184b7110d 0x119c20a8a4f12d6) (w 0x21dc0798839081a 0x1c44cd88850c7a 0x21c440c87d51872 0x5ec0be819d035e)) (q (w 0x14fc43c8571036a 0x307c29385570a8a 0x2eec444887f01c2 0x38427a8bd09073) (w 0x2d3c4aa85cb10fe 0x21d443f80e109e6 0x267c5ed86f29337 0x17cc5a885071672)))) (q (q (q (w 0x184c14085c5110e 0x297433683d90cde 0x329c43887110f3e 0x266c43b848117fa) (w 0x21d443f80e109aa 0x1fdc44488790a6a 0x17dc65146f39072 0x1bcc2b988390ace)) (q (w 0xdc2379c0e11912 0x2f8c621499b93f2 0x21fc0708b4f12aa 0x15924cfc5f710ea) (w 0x297629f8a4f885a 0x29742fb8c6101c1 0x267e379899f01c2 0x150429f84130ac9))) (q (q (w 0x2c2c4384a5d81c2 0x19942e282811617 0x2f8c2f785f50886 0x199644485f70b4a) (w 0x68c38d8971138d 0x25ac3d487a50352 0x17142e180a50cd2 0x10bc61e8be30bea)) (q (w 0x110c2b1846908d6 0x199444386130bee 0x14fc4aa8a5d10ee 0x267c2b985270a82) (w 0x222441c80e10de6 0x164407a83168a7f 0x1c44633886d0dc6 0x21c45dc833d0c7e)))))) (q (q (q (q (q (w 0x10e44408b690352 0x1f54236846900e2 0x1414216888710ee 0x15cc26a850309e6) (w 0x322443c85670a6a 0xffc41c87f71112 0x38429f888505ba 0x221452782dc8ccb)) (q (w 0x1992379c6650a7e 0x384379857314ba 0x20642708bf09103 0x21dc0dd81a90faa) (w 0x17d42e282811616 0x10342178c3d00e2 0x110c444846908d6 0x22044aa8637110e))) (q (q (w 0x221433282dd1072 0x1bcc2b985270a7e 0x1504284453f81c2 0x2c8a2a0cb5109ea) (w 0x38443a887f1912 0x1996070850309ea 0x322431aca010c69 0x38429f887510fe)) (q (w 0x14fc4aa8c570cca 0x1bce2d289d68ccb 0x21fc33285731402 0x255429f80e110ea) (w 0x6a462288769073 0x29412782b117d6 0x17cc5f1846d0b7a 0x275c2e485a9085e)))) (q (q (q (w 0x15cc500888510f2 0x21fc29f8c890cca 0x221c4aa80e110ea 0x33463246659072) (w 0xdfc33c823902ca 0x29c415b861106fa 0x25c438883150c96 0x3fc35e89570d26)) (q (w 0x1fdc43c88190fea 0xffc5af47f790da 0x3fc5b8886e9073 0x21b443c88190fee) (w 0x21c42708c6a8fef 0x1fdc0d181a90faa 0x1564293863f1392 0x18f443b859b0ae6))) (q (q (w 0x10e42d288871072 0x21fc4eb842f08d2 0x19944aa82dd10ea 0x147216ec53f01c2) (w 0x38429f82dd0a86 0xb76316867a81c3 0x17ba28ec0f10ded 0x312229fc40b08c6)) (q (w 0x118403646658a76 0x1f56099851088c3 0x1ed22e0c6090b81 0x14b464847f788ee) (w 0x21be11b85be9073 0x1b3a43ac2330701 0x82c1238457095a 0x2f3a256c17702ea))))) (q (q (q (q (w 0x14ec51746cf8a76 0xcf4451487f8742 0x222611a83849103 0x9ea4cfc3990cdd) (w 0x2edc63b49c7844e 0x297611c83849393 0x4543eb84dd1125 0x22c2354a718206)) (q (w 0x13a419e8c4c9617 0x4d409c868e96c7 0xcdc1cd83d696d3 0xf5c177866c976f) (w 0x2b3463b4bb98736 0x21413d4bbb871e 0x4dc09d868c979f 0x155c2a9840a97a3))) (q (q (w 0x2e725f5c57317b7 0xcd41eb4bf18a5e 0xa140ec4bfd8712 0xbdc1c24c1f8506) (w 0x812622c3811873 0x9fc1098c5d957a 0x4c41f4c6184f6 0x17f2632c89b002e)) (q (w 0x159444a4c678c26 0x31d6216852d18d7 0x21b423680850fed 0x229462b889f0bb6) (w 0xe023fbc42d18ea 0x222c63287f9075a 0x9c4150812b025e 0x17bc0c589bb04ae)))) (q (q (q (w 0x15bc3b186c30bea 0x244221881b112a 0x11b4234807113ca 0x1fdc216843309aa) (w 0x177443685d9113e 0xcf453047f7913a 0xa9440d888d01e6 0x22742ee886d13ca)) (q (w 0x315e03885f50502 0x31d644f85d91139 0x1f5c449846d18ae 0x2d4428284f31146) (w 0x10cc21687f7112e 0x1fde44d889107fe 0x2fd262bc2a504ed 0x2e325fac6130a5a))) (q (q (w 0x346324c838a5e 0x2f8c6198af89913 0x275c2e48b5f0cba 0x324632c85ee991f) (w 0x224c29688831955 0x172c5a884ef112e 0x224464788a51922 0x13be45084d51136)) (q (w 0x1e7a5fac4d517e9 0x3082441c6691106 0x1fe40ce881b0bbe 0x1f5c44988830a6a) (w 0x2fd444b8b7d169e 0x172c2e488a50c26 0x135444d88910b8a 0x13bc4518b4b1142))))))) (q (q (q (q (q (q (w 0xdc2277c7f71136 0x13bc63545df8256 0x220e10c827689df 0xb4c63282a10bea) (w 0x17342d985b70c1e 0x12ec25986371696 0x111c048840b107e 0x2244234846d087e)) (q (w 0x21b427787f71136 0x19f2169c89d0bba 0xb4c63a44bb876a 0x13be29680b285a7) (w 0x11ba5fac2350701 0x81413f4c658116 0xbdc33d4c6b9636 0x32462238b0a991f))) (q (q (w 0x21b464dc5dd1139 0x219c4464ca39922 0x6d4433c8a30fae 0x1ed2653c4fd09fe) (w 0x1c7c40d84750332 0x143c09e81410896 0x329c44b852d0a22 0x120444c888f0942)) (q (w 0x1a645f687f90e36 0x1cfc51f8a1f0e8a 0xb4c20684d5168e 0x172c25b8b4a994f) (w 0x22742ec889f182e 0x12045214cab9136 0x1fdc6554a43968e 0x32ce2db827e9957)))) (q (q (q (w 0xb4a65ec0511639 0x329c44544cf899e 0x9fc5af8235114a 0xcc01c889f10da) (w 0x227452585d90bba 0x102c5ee889505a6 0x224444d87f71956 0x329e26788931142)) (q (w 0x270265fc52d0add 0xf5c1058249017a 0x31dc1b78b8d0cde 0x14b45dc813d071e) (w 0x19bc5a983d89983 0x197c32888a296a7 0x19bc1c383e5064a 0x17d42f9859b0b8a))) (q (q (w 0x9fa32fc4d5054a 0xdf44de80330072 0x2d4c4458387046a 0x224432f888d1982) (w 0x14b42fb82d31132 0x287c3b186990e36 0x32fc3ae89710eb6 0x2d7c4528ca309aa)) (q (w 0x177443685d9113e 0x2f7444a8ca7113a 0x224444d87f70816 0xe465940339956) (w 0x10645a58a4b08ce 0x227c1698b51169e 0x22742ee886d0bb2 0x224444d87f71956))))) (q (q (q (q (w 0x65411a8bd28cbf 0x2c01b8c610a16 0x133c4f28a4b0c6e 0x197c44b80331036) (w 0x329c44e85dd10da 0x2244655840b17ba 0x328c16987f71136 0x148c066851e8067)) (q (w 0x133e0798a4c85a7 0x11b2285cc7316a1 0x27dc287465f8126 0x290426247f78ade) (w 0xb441be49e58a2a 0x290601c865e93ef 0x29360ac8155107d 0x3222568cad11881))) (q (q (w 0x2c044514bd39136 0x9f2620c4e909ba 0x18e42d84c89810a 0x812651c42f0832) (w 0x32c1be4ca78432 0xd645e94cab8702 0x4bc0c54cb386a6 0x330e1c383d89983)) (q (w 0x2682662c09508d5 0x2bf44144cc7882e 0xbec1704afd8f5e 0x332e14d85f29993) (w 0x1f92666cacd07b1 0xbdc1e74ccf865a 0xf6a669c25519a3 0x46442b4a07940e)))) (q (q (q (w 0x335e06381d299ab 0x33660e881cf04fd 0x336e1f883f316b1 0x71266ec09314fd) (w 0xcb45034cdf854a 0x33861c683d8940f 0x16ea57bcaf706dd 0x200a424c5c31092)) (q (w 0x110c2e14ce38a9e 0x29e653c860099cb 0x16fa673c2c10c01 0x33ae21c8ce98b8a) (w 0x19e2676c2c10625 0xaa464f4cef85f6 0x33c6160836c993f 0x175a640c6731901))) (q (q (w 0x184c3344cf384b2 0x6c23b875699eb 0x45c08989e28037 0x33a61138ce899ef) (w 0x2f0c24e84b50a45 0x24008811c9787 0x33e60d28b08823b 0x248224ec4b50939)) (q (w 0x67c3e04cfb83ea 0x33fe217846c99fb 0x3406081810910a5 0xb8a681c42f1495) (w 0x10b45254d0585ee 0x19c0348a9c9a0f 0x4c406a817480d3 0x4c62d285ee81ab)))))) (q (q (q (q (q (w 0x34262de845f0b85 0x131a67dccfb112d 0x4b44064d0b81fe 0x15ba686c8b91062) (w 0x3c45304d0f8a76 0x344e2e685bc9a23 0x248268ac0ff0ded 0x5ec2b34d17931a)) (q (w 0x33cc1c04d198ae6 0x1b72679cd090b7a 0xa8c4694d1b8d1a 0x343a44d1d8f92) (w 0x3268fc9350026 0x1df2690c29d0532 0x210a691c29d0532 0x349645a8013001a))) (q (q (w 0x340e881cf04ed 0x3032693c1eb0026 0x303613d827700b6 0x3492694c4811719) (w 0x32ac6064d25802e 0x349e00b8d269a57 0x127a695cd2b0701 0x1cb224fc519096a)) (q (w 0x5c416800d0026 0x12f43194d2d905a 0x34c633e8d2f8cf2 0x340098017108d) (w 0x184c55c4d33919a 0x193269ac4811573 0x136c4624d3792fa 0x34ee06785249a73)))) (q (q (q (w 0xc6c2de825906f9 0xdf269ec2310ef2 0x85413b4d3f85fa 0x34bc63c4d418436) (w 0x31ea63cc3b30ba2 0x12d424d4d2f8766 0x18ce59486328937 0x332a594c22f04fd)) (q (w 0x17442de4d438baa 0xe026a3c22f1a8b 0x34fa6a4c22d1632 0x18cc3184d3f85ea) (w 0x14b429788128c63 0x246427487e28c67 0x22c429787fa9a97 0x353e2e485f09a9b))) (q (q (w 0x2e326a8c08d0329 0x14ec48d4d538a5a 0x1f22319c633100a 0x1f226aac94708ee) (w 0x245a6abc7cd0c26 0x189433c4d598c26 0x25ee4bd8b309ab7 0x170a385ca1f0e15)) (q (w 0x10042b34d5d846a 0x18cc5394d5f87fe 0x358611a8caa94e7 0x183c31e85190935) (w 0xbc01a827c8937 0xa8414d8d2c8a33 0x35961178d129ac7 0xb64166801717c6))))) (q (q (q (q (w 0x359e1d583e485b3 0x30a62e48c2915f1 0x35a631683af0cf1 0x169c63e4d6b8b92) (w 0x35b62d389d698fb 0x359a6b7c2a10be9 0x35b46964d718556 0x358c11d4d6b9ad6)) (q (w 0x16f42dd8d4f00ca 0x78441684b70b92 0x19e26b6cd6b0b4e 0x198417e8d738b92) (w 0xe1c6b94d758c5a 0x1f543a9869906de 0x209c3f984810266 0x208c29385470ab6))) (q (q (w 0xb0457c8833105a 0x18dc40d88251066 0x35d42d2863b0c72 0x20746b68d2d0c5a) (w 0x280457c4d6d9ad6 0x2be26bac82d1046 0x2a945f84d778cba 0x174c33c83b9103e)) (q (w 0x12e441387f30816 0x20a46bb85470ab6 0x169432e8d2d1aea 0x207441688230b4e) (w 0x275c6b684d51ad6 0x2fc66af85728cbb 0x5fa6b5c52d104d 0x149c33e4d6d870e)))) (q (q (q (w 0xf240f283ca9aeb 0xf2e2408c308793 0x35de45e84e10fb1 0x35e63e984e10ec9) (w 0x35ee26d84e10fc9 0x35ec3f784dd124d 0x23f427487e09afb 0x360627487d09aff)) (q (w 0x360e6be8d7f1211 0x36163f684dd1249 0x361e14c83bd07c9 0x235202ec05d04ed) (w 0x34e631d86411a72 0x180a02ec05d04f9 0x2eae2408b311756 0xb540ca82750709))) (q (q (w 0x21c5324d898226 0x73e66d81ce94cb 0xdfc1c0823319ad 0x1cce36f87329b17) (w 0x33126c6c4310085 0x18bc2054cc58ac6 0x12de2c084b69b1f 0x15da3bcc5810ef1)) (q (w 0x12f464045778b02 0x127e066849e9903 0x1b92230c05908c1 0x46c67b46e5810a) (w 0x32ce1a68cb28237 0x35fa67bc0390409 0xfcc43e4d7b9af6 0x29c60898a7090fb)))))))) (q (q (q (q (q (q (q (w 0x328a3bec0170ef9 0x79c69e4ca387e2 0x31e60f28c7883cf 0x2d2a61ac3ed1869) (w 0xfac38f4d3d8c72 0x1ec61ff87b08e3f 0x15023cdc57b0f35 0x7ac3be454189fa)) (q (w 0x22d645a8d248efb 0x2a1a692c44312d9 0x14d45694d7f8742 0x14bc0998d289b23) (w 0x2f9e0048be69a53 0x329a6c9c36707c9 0x16dc13d4d958072 0xf926cbc09315aa))) (q (q (w 0x16142f84d99868a 0x7841014d9b8b06 0x367e12c8cca9b3b 0xbc191863f1a09) (w 0x3a41914d058016 0x329665285149b43 0x368e3e284771241 0x369641481bd0f5d)) (q (w 0x369e28989fd15a5 0xe646d4c6130cc9 0xf761ee86789b57 0x33626d6c08f10f5) (w 0x27926d7c113022e 0x22c3964db18902 0x2445484db38122 0x36de1cc8ad29b6b)))) (q (q (q (w 0x36e62de8d090bad 0x4c6ddc01719b1 0xa6414e81eb1a42 0x80408b83229a43) (w 0x4c00b87649b7b 0x23f26dfc939001a 0x24946e0c90d1662 0x241c309890a9b87)) (q (w 0x371e22185629b8b 0x17ca4bec97d0ca1 0x3140b24dc98baa 0x37361c38a3a9b97) (w 0x27f661389fd0cd9 0x1ba022c4350089 0x1d9c236406f88ca 0xe94693446584fa))) (q (q (w 0x16dc2344dcf874e 0xdfa586cb0d0be6 0x80c1914dd1818a 0x2fca6e9c00b018a) (w 0xaac5924dd58b92 0x375e2ea867c964b 0x32726ecc4810bf9 0x2fe26edc5d50c62)) (q (w 0x5c0ea4bf98a6a 0x37762c0800d0026 0x251a6efc2cb0ef9 0x24626f0c94b0c26) (w 0x245a6f1c8110a6a 0x1c326f2c80f0a6a 0x2bbc237470d8d92 0x184c4514aef8122))))) (q (q (q (q (w 0xd6c14e83e49bcf 0xe0403181649bd3 0x13042d74deb9956 0x32bc1f884688983) (w 0x32be138846a8b5f 0xdfa6f6c59d0c95 0x34aa69dc15f1a76 0xff46314def846a)) (q (w 0x2b12631c3f707e6 0x2f8c2de4ac58122 0x37ce153827a9be3 0xdf26fac07f04fd) (w 0x8c463c82d785ae 0x13845984c79874e 0x37e628d8dea9bef 0x9da6fdc20104fd))) (q (q (w 0xb541be4dfd9ac6 0x36e412b85bc9bff 0x380e15585f49c03 0x27862b789e115a5) (w 0x381641885d9105d 0x177440c82351bf9 0xaac2fa8219105e 0xe9c1d28d2d1c0a)) (q (w 0x15941f884189033 0x15c43304dfd8886 0x3d45614c819902 0xc52561c33309c2) (w 0xebc1bf4e078582 0x382e21c8ad49c13 0x38361ec89ef15a5 0x1f9c00980170fa5)))) (q (q (q (w 0xdca3e9c7e7001a 0x147c095847b14f2 0x340e84a798a46 0x2740bb4e0f802e) (w 0x38460968804813b 0x2ba2709c18b1376 0x4c0068e1583a2 0x18b46ee81eb002e)) (q (w 0xaa43738d730b0e 0x377470a46e787ca 0x38561dc83bd03d6 0x385e2c185850bdd) (w 0x1b9c1de83b9001a 0x385470b80129c33 0x386437383bd0772 0x385470b80169c2b))) (q (q (w 0x1b9e37383b9077a 0x1b9e37382ab1559 0x384270ac7830d79 0xf742f84e11827a) (w 0x1b9c32d86570b92 0x195e1d5837c87bb 0x19e2373c5dd0e71 0x89c13b4e198756)) (q (w 0x14744494e1b83da 0x3c43f04e1d8fc2 0x17744a14e1f81fe 0x5c00688569c43) (w 0x4f43f94e238026 0x4bc3fd4e258266 0x207407988ac9c4f 0x3cc4494e298fb2)))))) (q (q (q (q (q (w 0x1fa2715ce1f0fae 0x388a716c1f501e2 0x3439c491f923e 0x388e4968013002e) (w 0x250a68fc0171a3d 0x222a0fac8a303ea 0x18f431f88ad01fe 0x25e64bc8c969c5f)) (q (w 0xc5a718c5590ae5 0x4b464b4e3381fe 0x35161188d449c6b 0xf5a71bc9590ebd) (w 0x4440e84e39865a 0x17744904107820e 0xa1c03b8a608223 0x339e2408ce69c77))) (q (q (w 0xb1c30f86f10f15 0x153c33d461f85d6 0x1bc648588fb1006 0xa26144828b11a1) (w 0xa2e1d0853513f9 0x300a4cdc99b0a25 0x9f24fec8931c56 0x1dc0c541fd83fa)) (q (w 0x6d463b88c49c7b 0x11a421785f50502 0x20944ab89ba9c7f 0x38fc0ce88fb0e22) (w 0x38fe23580710a8a 0x4b40c287791c55 0x6ec4b588250b86 0x31dc46282a50352)))) (q (q (q (w 0x19bc3d4871b0d86 0x158c71f88030732 0xa0461e85c500e2 0x10b405285730a4e) (w 0x11a4205842f0bea 0x61648088db08d6 0x171a4b5c9871375 0x11c439347758eea)) (q (w 0x138c543833703b2 0x14dc393498789ce 0x212e1cd884a9c7f 0x390629c85370e51) (w 0x38fa721c4490b85 0xb3c1bf4e3f8a72 0x391e28f88fa9c8b 0x278a724c22f109d))) (q (q (w 0x10e45d84e4b8296 0x393e0388ae09c9b 0x71a728c22706e5 0x22c13d46d18da2) (w 0x395622182d29ca7 0x9f272bc53b1005 0x11e272cc0910402 0x1dfc24344798522)) (q (w 0x138c273852d0a72 0xf5c5de8a870e22 0x396e58188fc890f 0x125c30785b90a49) (w 0x108c1248c129cbb 0x15bc33784a30896 0x1d444f4879f0a22 0xdc44cd87091312))))) (q (q (q (q (w 0xe3c296813d1776 0x39860a68e5c9cbf 0x14442b784a30911 0x397c5dd828f0e76) (w 0x1c244f487510a5a 0x1cee1c7813d06e2 0x1f84731c1af11f9 0x26243888e390e76)) (q (w 0x398447d813d06e2 0x213447f88d90152 0x2094462838f1126 0x11aa39dc5f7044e) (w 0x397c47d84430122 0x231411388ff11b2 0x399609c86809cc3 0x2a3a733c5d91205))) (q (q (w 0x39842fb8e698bb2 0x39ae38883d69cc3 0x3062736c38f1312 0x4f447d85450256) (w 0x89c1c78e6d06e2 0x231431b8a1b1cdf 0x39a44824e71904a 0x398473888fc9ce7)) (q (w 0x209411b873b13c6 0xc0c17283c9115a 0x1cee1288663078e 0x13e433085a51bf9) (w 0x241472f8c1711f6 0xcbc25b8aab0bb2 0x23fc46c89d11436 0x38e43f088db1202)))) (q (q (q (w 0xe3c1b689890e22 0x398c738c893118a 0x26243888e390fc2 0xe3c48382c106da) (w 0x1cec731c893118a 0x9441e3830305fa 0x209445686630792 0x940c643c9844e)) (q (w 0xdc45b480fb062e 0x39044ab86e31312 0xf5c54384e70e22 0x23644848a1b1406) (w 0xe3c449884d11fe 0x1b1c3b9473b918a 0x39b428088028ee7 0x16dc23545019cde))) (q (q (w 0xdc40958e5c9cdb 0x398447d898913c6 0x17641eb8e5f0e22 0x23141c788ff11b2) (w 0x397650d8237044e 0x200c388812d0e05 0x15ca381c1af07ae 0x135440188fb0a8a)) (q (w 0x1aa40928b8312d2 0x1c4438a80d312ae 0xd8c7158e39060a 0x231444987030fc2) (w 0xd8e462838f1436 0x16a4381c5b70831 0xa8446d85f50be6 0x17644828363109e))))))) (q (q (q (q (q (q (w 0x397447e822f044e 0x18dc2fb8a8f104a 0x23141c7850086c7 0x184439d88fd1436) (w 0x209431b8363044e 0x27441928e7086c7 0x149c5a94501918a 0xe3c2ec89050ae6)) (q (w 0x190c283873b9206 0x224c1c78e390fc2 0x17c44824b53918a 0x2aac33585d90b8a) (w 0xcbc30882810ca6 0x274428083d91436 0x1c443cf8b5311fa 0x241c160836d1312))) (q (q (w 0x23141c7889306c6 0x213a1b1c227104a 0xd8a5a9c2a10536 0x2e1a1b1c8ad0792) (w 0x10e422188fb027a 0x2d2c61e846c8793 0x106420081849cbb 0x10fc2df418591b6)) (q (w 0x332a730c5cb1cbf 0x10bc2b24e6f8b9a 0x149c2968e469ce3 0x16fc30585c50cde) (w 0x27d450f83c90b86 0xe3c1eb87110e26 0x106c2d98b4a9c8f 0x14c423d8c350c1e)))) (q (q (q (w 0x2ec428a82bf0a66 0x17dc4c489f506de 0x39d609e84390c6e 0x38e439d8b7d0fc1) (w 0x236c48087110f3e 0x106c5a6473b871e 0x14cc2988c350ae6 0x2ec428a82bf0a4e)) (q (w 0x26244fa8e7506de 0x110c47d813d0e76 0x391c47e81850872 0x23fc2ec89051cc2) (w 0x2a3c1c788db1202 0x329c2fa4b4d8bee 0x9ec73bc0311ceb 0x286c5a64e7984ee))) (q (q (w 0x209446288930c6e 0xf2439d88fc969b 0xdbc38489890ea2 0x170c22188fb027a) (w 0xb041c78be31a12 0xf264628893120e 0x322a39dc825169a 0x39ee5438b4d89aa)) (q (w 0x241c3318dc5177a 0x22b41b1873a9cfb 0x19bc2e28e5c86c7 0x6745b0473b8a5a) (w 0x9fc58d8cf69cff 0x39fc1b882271d03 0x23ec39d88fd0cbe 0x176448280931202))))) (q (q (q (q (w 0x262450f8ae11206 0xe3c1eb87110e26 0x286a73fc6370126 0x231473f8e838c6e) (w 0x3a160958a389cff 0x2624703836f01d2 0x39ac743c2c10dc6 0x2d82744c38f1cd7)) (q (w 0x382c5c34e8b832e 0x3a2c1b787090ea2 0x24c5704e0b91f6 0x68c70588fc9d17) (w 0x3a2419687e11d16 0x224c48382c1071e 0x382e45688c51cfe 0x6b41e6436386c6))) (q (q (w 0x77c6a08e2b1476 0x7b4102831703c2 0x1a4c1b8822718ae 0x26ec35d86bd0e0a) (w 0x4f433180710122 0x38ac0dd88fc98af 0x1a5c3cf89690e76 0x89c1b887091312)) (q (w 0x240409e8c5704f6 0x1cee15288ad1126 0x287c1b88ce90cdd 0x4ac0c586bb0e0a) (w 0x125c16985250a4e 0x11ac038808b13c6 0x1cec47d844315de 0x2a3c2ec8905054a)))) (q (q (q (w 0x1cee2fb88ad0c6e 0x1c2e2f9870b0d75 0x3dc07d80511371 0x315e2118c349373) (w 0xd8a73fc2370b85 0x25a239dc8250e76 0x1492744c52d16da 0x278c24b8e8d829a)) (q (w 0x110c577846b0116 0x38ac6c18e8911f6 0xa940da81ad11fa 0x18dc54785d9120a) (w 0x128c62b4e898bee 0x2e1c288856f0896 0x255c0548a3f0eb2 0x2444dd89e30d76))) (q (q (w 0x4f447f80710116 0x3a244014c578a5a 0x22b439d83991d13 0x38aa39dc82506c6) (w 0x2c0a747c969035a 0x3a461528b038546 0x62c1b88071138d 0x3a4e038827c938f)) (q (w 0x4b474ac1b51005 0x10e457782049d2f 0x89c1e6899b03c2 0x315c13d827d1632) (w 0x22b409683870cc6 0x62a62bc8030a76 0x110c23580710e16 0x23f429d8c5711f6)))))) (q (q (q (q (q (w 0xe1c40181bb025a 0x1f841528a3b035a 0x2ac42ec8333120a 0xd8c4568893151e) (w 0x1cec19285f7104a 0x1b0c34c89c68e17 0x26ec4dc8b868e77 0x1c2434b875112d2)) (q (w 0x1c7a4dcc13d06de 0x15c225847f0846 0xdcc5c385110ade 0x255c3828a3f0eb2) (w 0xe644018e8f0d76 0x213447f852d1372 0x26e609e88930582 0x25a462bc1bb1c55))) (q (q (w 0xb041b787090d2e 0x26e447e813d1126 0xe6474a4e8f915a 0x22b44dc88fd1d1e) (w 0x3a3e73389049373 0x386c55b4e95854a 0x1af4382869306da 0x7b458b4ab78d76)) (q (w 0x1c413d827d044e 0x1f847158ab71396 0x2ac4ef4ab79126 0x108c30b861908aa) (w 0x19b433781750312 0x1ea435a86970ade 0xdbc39d87090ec6 0x6b4401812d0a76)))) (q (q (q (w 0x2adc47f88d90242 0x62230bc8930582 0xdbc384869718ae 0x185c47e86199d2e) (w 0x22b444982c11d2a 0x3a4447e4617920e 0xc947278e1c93bf 0x241c16083e5035a)) (q (w 0x277a55bc8ad1126 0xe644018ab7036a 0x26e447d8617070e 0x23f230bc907115a) (w 0x185c41249b988ee 0x89c0f68ac08c2f 0x185a560c27b04fa 0x63a385c3630e16))) (q (q (w 0x26e258bc37113f6 0xa9438589050352 0x315e1b182a30f7a 0x33dc2f985b716b1) (w 0x784049827b04fa 0x2d663858e67120a 0x77c10a83cd1475 0x24c13d827d1c92)) (q (w 0x2d6473389050336 0x315c38583630cc6 0x1c2e4dc890486c7 0x26e44828d970be5) (w 0x26e60d481a50f7a 0x231431b8a1b1c8d 0x200c0d788fd16b3 0xdbc1b68227025a))))) (q (q (q (q (w 0xa041ec87111312 0x315e15b88c5071e 0x1f84715832d0629 0xf6438886e318ae) (w 0x23141c782b71126 0x315e45683630502 0xdb462b82270791 0xa041ec87111312)) (q (w 0x23141c78363056e 0x140262bc825115a 0xadc5ac8607044e 0x1bda5acc8ad06c6) (w 0x38ac1968ac100e2 0xf5a560c8930fc2 0x26246cbc7111d06 0x6bc401812d06de))) (q (q (w 0x23f456088c5071e 0xe3c1b182b716b2 0x38e2560c8ad118a 0x1f84715832d1622) (w 0xa3454e4b119126 0xf6407b832b064e 0x1a5c388818907ae 0x1c244c4807500e6)) (q (w 0x2d661c7836f16ea 0x2b064128c571581 0x1ef428081b911f9 0x398c401812d16b2) (w 0xbec17a83c9044e 0x23645888ac105be 0xadc449884d11fe 0x22b4462838f06c6)))) (q (q (q (w 0x3ec34042df904a 0xb7e70582de8793 0x2ac01184231535 0x19b422b80470962) (w 0x5d40c581890ade 0x1a5c4f4879f02ee 0xdbc38489890d6a 0x14061cc812d0a76)) (q (w 0x236447f884d1d12 0x22b41b182b7104a 0x185e16f861705be 0x185c47e81b505bd) (w 0x23f430c82de9583 0x200c1cc88250c2e 0xd8c15b88ad1582 0xbdc17a8a3a86c7))) (q (q (w 0x26e4152870a8c2f 0xb7c0d481a50f7a 0xa8473942df86c6 0xf0c42743638bee) (w 0x26244e343c38782 0x2ecc739461992ae 0xf0c1508a8a9373 0x18a46b949c79216)) (q (w 0xd8c1e1829b109e 0x26e2560c5f71ce6 0x10d42fa49b98bee 0x242c56089b89623) (w 0x1c462e4ac185be 0xdc4038822704fe 0x1c444ab89890316 0x23141c6836307b2)))))))))) (w 0xa044128803025a 0x5acc8ad1582 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,8855094760100280189025),(19,103375185313602399407587400),(25,14564114486),(34,1049431082355728518),(46,96768768655499),(52,16616688715103144019930474951534026758),(55,1067447680156934282),(78,85837127663791151585116177),(89,2332729673507802052770283804704802),(106,85837127803408787347546131),(112,1425454),(131,7932973744041330139274),(136,15033172015),(141,824246153117778006),(142,963870386017198219),(143,7896026205551691227270),(152,136905372827849),(177,878304192523108507),(179,981886983952629915),(180,14765744323),(194,596755108909031924323190489147),(227,10847144907794660253702),(231,6457112614357087371398),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(236,14905419600110310195234),(237,873793445264703622),(238,873797843311214726),(243,102816753836205),(245,107214464712872),(250,1116992771199459367),(252,1468229558448218118),(254,792729753027199111),(257,95668787273862),(258,100066833784966),(264,127243279689435022388150280),(274,7416487435123968778406),(276,1342097980676988938),(277,1342104577746755594),(285,837765199746654346),(324,8855301942176215605295),(325,37783211917454912755327005),(327,123616834470152191827386402),(329,1012731670370424791560442249250),(331,2271877479334687806636249575604240),(355,11289920813158069854226),(356,11289920815357093109778),(361,120960977551507),(363,1094478076094898346),(364,72846193171336169176498323),(365,1094477525197996179),(366,1139547609687883957),(367,7896044233145682206806),(368,1089971177462849682),(369,1089973376486105234),(376,517249969341432039186687935647780430217282),(433,8966081487461623865430),(435,1116994424628682904),(442,851278747542053002),(481,9335016375532414804054),(484,963137299869344482792256454666),(485,34760011924705551143452694),(494,139104932995265),(506,1103514963975757970),(508,282280554205729115229634494482),(509,14794739153262386675778),(520,23757373539),(524,117661301801154),(541,181424519471114),(560,111611974123661),(562,1117020812505112718),(572,101553901260614520076116009),(579,1393961290849892344165628883266785428359315512),(580,12470512451469814947858),(581,4612231017211802386520),(583,1933451),(588,1089990970954121427),(589,73753441132047226266411154),(590,1089992620221554834),(591,133055739748507),(598,3166841946426044125748030028604974470801891354),(603,2040035),(605,1139540462862295197),(608,131957033353384),(615,3247018808625449869326),(616,14698602650),(623,15101296729),(631,2535585957496681918855927258693666),(632,8412692696941886718105),(636,9187505488733100589209),(637,3481903),(640,2535548817783202240660741470543901),(644,8929215044004330766538),(645,75264524646614667106132162),(651,1139516821147566234),(652,96768768532615),(654,2066283061724846432270),(671,72846340947973834312057026),(672,616567287988934789903635005634),(675,9335079443522806939842),(676,8412710713539151020189),(677,986406529451647123),(678,1135039062661112010),(685,9335079443521531822237),(686,1139540462862213293),(689,1654919),(690,1794246),(698,96218408804491),(699,1859799),(721,13282160193960348811304),(726,136355549880488),(727,14564376778),(728,136355079848104),(736,9039999100583060857002),(739,1639371844329504812),(747,1135039063399170220),(751,1414215499172503594),(779,1085473625216540847),(780,124828084917287332148928538),(783,36272091640008663909163026),(784,13724936101522781667380),(785,13724936103172250435636),(787,1139544312227045589),(789,626472924218563573681246240962),(792,9150688575525389566132),(793,1135026963334570077),(794,626472622208469602207538938050),(811,1139516821147631786),(814,9335174030106943537182),(815,13288988831),(818,4612208489316382900253),(832,14351864145614343323654),(833,14698143883),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(837,2312442300355490579888528234397714),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3449143),(842,1008893737302753326),(843,3514655),(844,3547451),(845,37782916774058281973399612),(847,3481873),(852,3449113),(853,3514649),(854,3547417),(857,3416349),(858,3514653),(859,3547421),(860,3547447),(864,9150593972441799458873),(865,3547423),(866,14499591230488700059682),(867,14647165183078376472610),(868,14794739135668052885538),(869,128452205509049651562856456),(870,14499591248083033849922),(871,4612122915974116999197),(872,14352026281799475060742),(873,14462706746241732370438),(874,3350823),(875,3187043),(876,3187015),(879,3350827),(880,3383599),(881,3383607),(882,80274080784430),(883,80273610948655),(884,3219763),(885,3252531),(887,11326598117525976858630),(888,73752371049700833052246044),(889,139104932995273),(891,2066283061724846407694),(893,11585118278274758623261),(894,614054529363309102598229131288),(896,3350841),(897,1067470772854341803),(898,3416379),(901,1080987070233231377),(902,11695686131284848214050),(903,80273610948675),(909,3547457),(910,15976740402862926061590),(911,3689727158897085054986),(912,14647165200672710262850),(913,3318087),(914,3318099),(915,14942313105852063088706),(916,15052993570294320398402),(917,3318105),(918,711649014735487006),(920,1288077325875011598),(921,2711851),(923,3579082729849721864214),(924,80273610948710),(925,130872714015360478022459418),(926,194065882890254),(928,14362976450),(929,136904298954967),(932,1089951383434608754),(933,2842945),(934,2842911),(936,3514715),(939,1080944184179867760),(943,1288077325875011610),(944,702641815480746012),(946,1116972981198831736),(947,136355079839911),(953,277331515718200797126260490274),(954,1819515829424324652),(956,1859767),(957,1292566082363998234),(958,1026919683100868776),(959,3383667),(960,3416435),(961,3449203),(966,1441187618846343197),(969,130307229155533),(970,132505983885488),(973,2454431560583041301546289728946210),(974,238048629981232),(976,2515308503280075497729613917339700),(977,3394610782210705539086),(981,10588976081698453446681),(984,120410886217922),(985,986391685037965469),(989,1896081970556502072),(1001,810742502202212376),(1002,12765561280206010277917),(1018,10551947485560401289245),(1019,3579082731499056414794),(1024,15168258157),(1035,9335169526511074648264),(1036,869298644481982494),(1052,37782510941183410327478320),(1053,15167995979),(1055,819735405792378934),(1057,837749804301860922),(1059,864771402066083904),(1060,1017924578943811722),(1061,123617277192009961460531234),(1063,963869287847886934),(1065,981864992377716826),(1067,1008886590141939808),(1069,1163339),(1071,37782916774058281436413978),(1073,4612172457219889520669),(1075,792356585627828945952193339446),(1077,1135006073687965820),(1079,129755929501835),(1082,846779546028163211),(1085,13490045063),(1086,1026942225639629000),(1087,4612122915974116933661),(1088,9150404751430072582169),(1089,1049435481946013865),(1092,102816284008602),(1114,837768498281513018),(1135,707150362641645626),(1167,1008905284121591904),(1182,7121285487298574753916),(1193,9597493264),(1194,1966254),(1195,3383583),(1196,2629919),(1197,176473696845846),(1198,13557391499),(1199,1117015863091576921),(1200,11437373169657520209951),(1201,157784281153584),(1202,2398346971950243594262),(1203,9150666047626010296409),(1204,1288079525166702614),(1205,1288140550209757215),(1206,13557424273),(1207,157784281120816),(1208,3449209),(1209,3088705),(1210,4464634540573453647920),(1211,8264979067335235330075),(1212,299616551602710039562318725145),(1213,34760196396652087829258262),(1214,4464580493531446706232),(1215,13872496542763753201752),(1216,981886980193509403),(1217,2892063),(1218,3088695),(1219,93547158688889452298654913203764119610857323640406033),(1220,3383611),(1221,1589803657770385434),(1222,131951059845217),(1223,1080950781651984414),(1224,102816082608267),(1225,16617053857906804222948496783695994914),(1226,4464634531777360625712),(1227,14765744338),(1228,1933507),(1229,27808651491857247890653210),(1230,13557260427),(1231,14020088505352482938909),(1232,13288743047),(1233,102816082608270),(1234,1117024664016781432),(1235,68916852301775236653883546),(1236,8855419025868775497821),(1237,175929444278328),(1238,2482463),(1239,10551947485560669921311),(1240,8855139778499468304443),(1241,1163335),(1242,770202401591640094),(1243,13288857745),(1244,1139544310750249046),(1245,1288079525166702606),(1246,8965991420966902775942),(1247,3186995),(1248,282280554095039643588122443794),(1249,968374535870169230),(1250,11437526296992653131814),(1251,4340903650017731929975080696332305),(1252,37782916774043986845720624),(1253,1288059732078305294),(1254,139104596893867),(1255,2629947),(1256,4611978784842518511658),(1257,891808394335355014),(1258,8154325639884241059904),(1259,16980517096),(1260,139104396001482),(1261,2398346971950243561486),(1262,869297544769192109),(1263,8265105221456888193110),(1264,37783396492990289057349692),(1265,963850593868234838),(1266,27506309415048039130251290),(1267,3121439),(1268,3514721),(1269,2892097),(1270,1896046233139855382),(1271,3121473),(1272,37783396492986988710199325),(1273,66195846735314701310451855),(1274,3383643),(1275,1094478076094881962),(1276,2842939),(1277,2580767),(1278,4340886311299181632979644197363738),(1279,1134987379708313724),(1280,9335079445721964413122),(1281,4464634531777360658488),(1282,117661167534155),(1283,2398324453952576495638),(1284,2810167),(1285,1292563883072208918),(1286,16980418780),(1287,3449175),(1288,2810143),(1289,3247018808625449877526),(1290,3383639),(1291,3088727),(1292,2547999),(1293,9150548936445525671993),(1294,9150593984536427307062),(1295,3416445),(1296,64684652643872754857623598),(1297,9150548918297141125175),(1298,96768768688287),(1299,14315123807345938333762),(1300,1139516821147631770),(1301,16980418748),(1302,846779546229497995),(1303,3579082729848245289008),(1304,864778549428609088),(1305,102816149790886),(1306,842269348257251467),(1307,129755929600175),(1308,96217939001494),(1309,1085473625686343855),(1310,2580791),(1311,3416411),(1312,96218475913351),(1313,34760011924706101771681818),(1314,14430052494),(1315,12765664863547799822362),(1316,9298028305192797995054),(1317,117661167575174),(1318,6899902026121131114550),(1319,14698619081),(1320,1966275),(1321,981847947531182163),(1322,1089990963436904531),(1323,1134992872366907451),(1324,837755299443515453),(1325,8929061886975671803965),(1326,102816283836555),(1327,132502896615590),(1328,2398328957551734079502),(1329,1163403),(1330,842269899086880907),(1331,132502963691687),(1332,869295345141883022),(1333,837756402579324955),(1334,869297544702107818),(1335,132505715417264),(1336,5866744739803985289270),(1337,1135030266030686301),(1338,16174096433),(1339,1441187618644942865),(1340,544759813427198308464242081834),(1341,16174678125),(1342,132503567728809),(1343,14429569159),(1344,7084382987553988771984),(1345,195),(1346,209461327659064),(1347,4612208486566060326968),(1348,68916852360296740290715791),(1349,1080981564823355409),(1350,131949046661206),(1351,7651246166),(1352,10134601863),(1353,102816753819802),(1354,1094495119531794579),(1355,37783396497499936804012088),(1356,1445688469694595098),(1357,2028448957264014187361744988487686),(1358,2028404384168011861222355525255174),(1359,13872496542212319518776),(1360,13872496542762679066649),(1361,9298275992726473170974),(1362,16175169585),(1363,1711436585461579836),(1364,16710942806),(1365,8053899350),(1366,136905372336297),(1367,16711041110),(1368,8053997654),(1369,7651115062),(1370,828762947891413043),(1371,329429723136766601567565519657940546142239),(1372,37783396492986989851140125),(1373,132506721984687),(1374,11208343687),(1375,13651153631026661179442),(1376,73450139585821868045869142),(1377,4464580488031405129753),(1378,11745443975),(1379,9298167940976341516444),(1380,819751350858604686),(1381,1116976274834137143),(1382,1445688469694529562),(1383,76171218835662161023672476),(1384,511805285337479959051515661745160391819330),(1385,14020088512500852293692),(1386,13557424287),(1387,16242204871),(1388,3121467),(1389,14020088509751603503133),(1390,15167873163),(1391,14698463374),(1392,1794190),(1393,15167774859),(1394,1441218405574565936),(1395,1589837195895308344),(1396,139104396001450),(1397,1666466560019808306),(1398,96216797241383),(1399,111062486999175),(1400,76473265962754263198695580),(1401,102816149790862),(1402,139102985822269),(1403,18136064262251954405949466),(1404,139104597450972),(1405,1080947479962386449),(1406,1080987066475610142),(1407,7084261359569871495198),(1408,16710811702),(1409,72543445252633344776872022),(1410,1116999922856960055),(1411,13651108582383788974135),(1412,963849492678582358),(1413,13557424267),(1414,596751783256097221841343791238),(1415,14430060745),(1416,132504641470601),(1417,37783174906860530037088278),(1418,68916704763853643288092819),(1419,18136064199188363872485390),(1420,103915594293390),(1421,96218677321870),(1422,2804242887868810346502),(1423,11585073225236054728730),(1424,37782916774041236120223758),(1425,1026938377013362882),(1426,1085473625686335657),(1427,1090003058870198289),(1428,96218878623886),(1429,14698438810),(1430,213860112490506),(1431,139103322202328),(1432,12618090910408166268950),(1433,1693481561116835896),(1434,1139544860908855483),(1435,1044931881177317406),(1436,1080959577744744497),(1437,9150449786876590481433),(1438,8707854100274663620672),(1439,91819892490375),(1440,1094495120404332698),(1441,8412728729038447247554),(1442,7084252354570109820987),(1443,12618090910408166268998),(1444,8855301946026721869968),(1445,1117025214578589896),(1446,15100256345),(1447,8412728726839155589314),(1448,9187505493132019597506),(1449,8892294512816187367510),(1450,13872496542762007986201),(1451,175933739245628),(1452,4929155430059472405826909932601430),(1453,1062973769357050028),(1454,869297544030929050),(1455,9335137994166119268546),(1456,8043744272225300602907),(1457,4464548965583463874585),(1458,4464580488581832179760),(1459,6715398548333900587023),(1460,123615100291544634567647238),(1461,560806112327559904653583697038207839625245),(1462,157786428899416),(1463,1288077324264357913),(1464,3394610777814538117142),(1465,173175161962510),(1467,1292566082363932698),(1468,26296350451642499535708185),(1469,1441220604597829661),(1470,8412728726838417309849),(1471,113650834045416353091297305),(1472,134702725243050),(1473,1288061931101593622),(1474,3579060201952221806617),(1475,12765709902292852490266),(1476,1269899),(1477,190771777732696),(1478,3579082731499056414746),(1479,1562812850090295378),(1480,8892393559566422908984),(1481,139103389311181),(1482,16980394189),(1483,15167996043),(1484,1292563883072307222),(1485,2066283061724846440470),(1486,29319845722916825340444701),(1487,11437445235497895346198),(1488,65289853400927223210492040),(1489,3247018815222519611406),(1490,3247018808627060531226),(1491,1094477526070411403),(1492,97318457368710),(1493,34760233285634986286137366),(1494,123709756686541),(1495,9335169527061703000269),(1496,12765561280205473407007),(1497,16980517040),(1498,87421510402187),(1499,1441220608355999797),(1500,14020966716625669070901),(1501,4611978784841981575194),(1502,37783396492985339442855992),(1503,3514711),(1504,132506990493869),(1505,599229175598864247485581377675),(1506,209463475404888),(1507,4612208495364301095000),(1508,4612208495364301086808),(1509,4462635249165255837419295248351370),(1510,1950127362490695709),(1511,96768768688273),(1512,122407096840658888262115334),(1513,819754099772031030),(1514,207262304403512),(1515,4464580488581832212536),(1516,869297544366366874),(1517,8412728729037172129949),(1518,14698619093),(1519,1418702609883824188),(1520,1121523865061097589),(1521,1982691),(1522,810743601982406702),(1523,981886983818403975),(1524,10551947485558790660121),(1525,8412728726288393060509),(1526,940939013525403965817992208413),(1527,596720045558748568961329627162),(1528,9298172442927036965020),(1529,1139540462862344379),(1530,103366643802266),(1531,157784281153592),(1532,2535600816705940878192147867844633),(1533,1292583676697788442),(1534,1441187618846318617),(1535,14020610960294868123708),(1536,120960977551387),(1537,34758794281953104282992662),(1538,1139544860908806301),(1539,1783450744159297546),(1540,1135039062661095628),(1541,12618009843415447429145),(1542,7158129430352400441490),(1543,4464503924087350042638),(1544,12617969311018800898073),(1545,277331515718236839119298248748),(1546,13651113095330674655303),(1547,16175087821),(1548,14765744282),(1549,7626953570371634206016490371997718),(1550,4381495706021261461097490666356870),(1551,122105197422654854925770786),(1552,34759975017706601956188174),(1553,4021727996733640753158),(1554,11584893080700599877643),(1555,12765709898993713274909),(1556,139104395952309),(1557,9335169527061367455956),(1558,13872496542763148582935),(1559,3039579),(1560,27808651550416138681237526),(1561,129757540491469),(1562,282280555275775397087943393298),(1563,9335169527061367455961),(1564,851283146058317978),(1565,3394610777812659052558),(1566,132506990485703),(1567,132506721984657),(1568,819708464468508697),(1569,132506319544525),(1570,102816485294234),(1571,139104395796679),(1572,4612208489316651565116),(1573,176478126571608),(1574,3579082729848245289016),(1575,1117025214578589865),(1576,1089975025887764626),(1577,73146911988722182323912850),(1578,8929066404872709161106),(1580,132506990616777),(1581,846779545692643467),(1583,1441220604597854264),(1584,100067303571598),(1585,138554572824763),(1586,111063963394187),(1587,13651153631026661310546),(1588,64383048328715367900954771),(1589,819751350858530950),(1590,247603725590029681966163705866),(1591,1589839395187032124),(1592,1139544862318362829),(1593,16175136973),(1594,16107618358),(1595,1441220604597854256),(1596,9335169500120043937965),(1597,8929070911221921120426),(1598,136905372410025),(1599,7707625169460437396075983185444930),(1600,75264561540101164989128888),(1601,3579078226249758515226),(1602,16980516969),(1603,7084346957107501006992),(1604,96768768655505),(1605,15101263965),(1606,1558357077607989274),(1607,1139544860908757171),(1608,1433739),(1609,960671696029296940649682370594),(1610,1860098252708995154),(1611,1288059732078313497),(1612,120410079993883),(1613,12214255663),(1614,1139544862318100653),(1615,1085473625619234989),(1616,1540279456911474763),(1617,128106662256808),(1618,1558354328828919834),(1619,128105319817350),(1620,9298249016216001405142),(1621,103366643761299),(1622,15168258187),(1623,111062554108075),(1624,1851531),(1625,869296444452053046),(1626,8265136760399987286172),(1627,921139219441970303187357958226),(1628,139104597016749),(1629,65289890366482862352572564),(1630,2804242887868810387462),(1631,1585335794821455960),(1632,1288079523287638030),(1633,175934544551984),(1634,909822792844837002),(1635,14429593735),(1636,1103514961828012178),(1637,132506990272685),(1638,2398346977998698528794),(1639,8264825944946160115767),(1640,9298023808193931870364),(1641,9298023808193931911324),(1642,67707778714526292569571424),(1643,873796744135131270),(1644,7158124910807975280774),(1645,13087662239),(1646,118209245339783),(1647,72846045570359781437407376),(1648,1441187618846277661),(1649,9335047917225567240220),(1650,15168397482),(1651,111829918476942290041921591),(1652,13556883499),(1653,11409399883),(1654,11437499272096421175334),(1655,1139540460714762419),(1656,11585073225236054728746),(1657,9298240001317547622554),(1658,14020088512500852424796),(1659,109413622153383),(1660,7896075745694529101910),(1661,1008906378531954727),(1662,1008893737973841936),(1663,15638012046),(1664,8043496572600890507354),(1665,128107467563142),(1666,57128607994349596349423751),(1667,119311374540934),(1668,15168282794),(1669,12617969311018801094687),(1670,8855274911783164182555),(1671,1585335794821431325),(1672,19647110851798349423779854),(1673,132506319167658),(1674,3209985700644520189966),(1675,131956428898406),(1676,76170628652458287556034715),(1677,11031450212346624032774),(1678,8929021365024385925136),(1679,8929251051358054056050),(1680,8412584591307564245134),(1681,564559297937638673671957897362),(1682,14698274961),(1683,8412526042313250930856),(1684,34760196392146838867107869),(1685,7158183480145401471146),(1686,810742502202261534),(1687,76473487157030168680571050),(1688,9335169527061367193780),(1689,864790096045736000),(1690,37783396492986990186684445),(1691,4464634536726975152184),(1692,864791740279365696),(1693,986399381686542483),(1694,1085497267870949576),(1695,102816753819818),(1696,101716571013289),(1697,139104395583661),(1698,139103389049005),(1699,139103388950701),(1700,842269349196808334),(1701,9150566928848098377817),(1702,8264979100320718872634),(1703,139104396050608),(1704,788217356300238983),(1705,4612122917624928157722),(1706,1090003060883603553),(1707,9298248963432396005392),(1708,8929205985121787617370),(1709,1139547611231781052),(1710,124258371461295),(1711,1135028616763613340),(1712,103366643802259),(1713,8892141388779454971934),(1714,132506319184045),(1715,1139516821147680944),(1716,1139547610761617589),(1717,8043492053604476100638),(1718,8117274542246028476477),(1719,132506721837225),(1720,9335137974922652352681),(1721,139104597450940),(1722,139104060145757),(1723,9150422813659485626426),(1724,74959009283906837427200087),(1725,1008923974476701785),(1726,1117015863091470423),(1727,4612208486566060294173),(1728,5829855740962542395422),(1729,1117015867252736089),(1730,8929233021562488823895),(1731,1139516820946280621),(1732,56524034363536646295732371),(1733,58639839069350577686372486),(1734,896308694488260742),(1735,76473598022154291630325941),(1736,114852565094406981922816029),(1737,74960522106096258035064984),(1738,128106460790951),(1739,1020136042510766189976715010108),(1740,869298094457921712),(1741,16175112368),(1742,99517480624262),(1743,132503836156077),(1744,828762948696850455),(1745,123154966913126),(1746,869281595943796752),(1747,309521584070553929408976486426),(1748,37783396492990288788684829),(1749,37783396492990288788676637),(1750,13490184327),(1751,58639654547857848767987850),(1752,34759975017706604842237978),(1753,788216806007496734),(1754,11745288327),(1755,114852565094406981989916701),(1756,1135039062660710570),(1757,4624869764775942602002249773301894),(1758,6789226075725204021383),(1759,1116991675178483832),(1760,846818694760842776950768074774),(1761,846824135148410040490903928854),(1762,9298249001915302977622),(1763,1794183),(1764,139104395591853),(1765,8043492070650799120522),(1766,1085473625417834557),(1767,68915893012529460567990440),(1768,846779546229465235),(1769,55617340012340322191499411),(1770,1139543211641413819),(1771,1139543211641372845),(1772,13651113095330339184727),(1773,76473708765689468830515373),(1774,124806650757288),(1775,8412557571359201657000),(1776,9298249016208954138736),(1777,9150566931049000927325),(1778,8929206002164486258781),(1779,9150404784419448447030),(1780,1121502422705234089),(1781,65893947393870761792094364),(1782,13872496542763753201720),(1783,873801694353686703),(1784,16242278570),(1785,1085463728873414798),(1786,788223404419457159),(1787,103367622207080622914215958),(1788,547230857286301562250231775387),(1789,824254950485901447),(1790,14698594504),(1791,846779546565165203),(1792,1135039062660751530),(1793,132506721984681),(1794,16107421726),(1795,11437499272096421175318),(1796,1139513522210095258),(1798,37783396492987538466111536),(1799,68915929865476964667949194),(1800,981870484633411611),(1801,10552519480646496935950),(1802,3039519),(1803,1974501),(1804,1139544861982597307),(1805,96768767647783),(1807,963853886832238615),(1808,16643981359),(1809,98967590600806),(1810,711654509138894875),(1811,6862891406993494630427),(1812,7896044219949998620695),(1813,963870386016215063),(1814,5608057922228349820951),(1815,1094476967924981783),(1816,139103322177693),(1817,11437373169657520111647),(1818,10551803352778528759833),(1819,1445703312832978970),(1820,1441187618913443865),(1821,2398328957001978265617),(1822,1288055334031802385),(1823,122408351372412926619615298),(1824,123315045737123898500644930),(1825,124259512172683),(1826,846779546430816403),(1829,64684431138816591129526358),(1830,12766061180315008196639),(1831,1794063),(1832,1414224295198343194),(1833,96768768688267),(1834,14765744275),(1835,7895909093815544946774),(1836,100617126535303),(1837,1080987070233706582),(1838,1117025214578589838),(1839,15839371434),(1840,16174915754),(1842,963137300016918435382201303046),(1843,14362222678),(1844,7651336278),(1845,433327072794256681642672717879),(1846,15906201742),(1847,16174669997),(1848,15638159561),(1849,131955757563990),(1850,1085467577566945414),(1851,1085467577566945423),(1852,1085467577567010986),(1853,68006689561807807870107704),(1854,4908900261783526244102865926193208),(1855,124258371362955),(1856,896316393150300302),(1857,8966081495708430155833),(1858,96217938968603),(1859,1022591368820914809479163740215),(1861,14698274975),(1862,986403780672331923),(1863,16107880534),(1865,96768768655375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x329a338c6710be5 0x18646cb4b758062 0x4b4462838d118a 0x2b045ac88ad1006) (w 0x271c3de4ac1904a 0x23f448583c3053e 0x18945508908938f 0x271e4e3867b0c22)) (q (w 0x325a5acc4df0c99 0x242a62bc71112ae 0x24124dcc2df1372 0x86448185d91a9e) (w 0x329e0d587bc98bb 0x30d26cbc52f0fa9 0x3543ea845101ae 0x1acc51f817702ea))) (q (q (w 0xa84614884e81ab 0x399c61ac9050536 0x188e25386229c17 0x213a705ce0b1215) (w 0x286c3788dc90c5a 0x399c67683c3120a 0x89c13b81ed18ba 0x262430c836d027a)) (q (w 0x241c160890b0dc6 0x24121e1c16f1126 0xf642f586199766 0x242c45683c30e22) (w 0x3a3a1e1c8c505be 0xb7c48586f19766 0x242c2e48e8e9c3b 0xb7c485867d05be)))) (q (q (q (w 0x9ea1e1c3c3070e 0xf0a723c9bb00e2 0x2b0441282df1c16 0x2d5e5ab88c48787) (w 0x9ec67b85b708dd 0xb7c485827d18ba 0xb7c48586771c17 0x944129867c9c93)) (q (w 0x9ec724862d109e 0xb7c485827d18ba 0x398e2ea884e9c93 0x62c50d80711c91) (w 0x26243888b5707ae 0xb041b787090d2e 0xe340968893120e 0xf0c45688c51006))) (q (q (w 0x241a1e1cac1104a 0x224c45682c11582 0x128c2258a9a9583 0x3dc07d805116af) (w 0x26ec5d885110ade 0x1a5c3a889e912d2 0x23f409e836f0e12 0x156c2ac88fb0836)) (q (w 0x240447f88d90a9e 0x149c41288db109a 0x2a660968a989c93 0x3dc07d80470d01) (w 0x1a240968b830316 0x1ad434b8177048e 0xcac193836f0e12 0x23fc46c83d907ae))))) (q (q (q (q (w 0x149c4628893109a 0x16942fa4047825a 0x200c54c8046848f 0x11e41288931c92) (w 0x3dc07d804f16ad 0xdcc5d885110ade 0x27d44f481890316 0x1c4438c89571312)) (q (w 0x27e45d84a99827a 0x1a04027805106e6 0x6240c580f701f6 0x11fc2754b57827a) (w 0x28fc3ac85110ade 0x241c5ab86bb12ae 0x1a240ec872b0c6e 0x236450d832f0656))) (q (q (w 0x484449884d11fe 0x1cae462813d0836 0x2d5c3448291194d 0x2d5e42688ff11b2) (w 0x764147873508f1 0x112c39387290d9a 0x2ec4288856f0946 0x1aec4ab8a3f0eb2)) (q (w 0x2a6439583db16ae 0x23ec20d88fd027a 0x200c2a7855b0ab2 0x11c1c5838d0712) (w 0x213448088ff11b2 0x2094462889311b6 0x128c4c940478a4e 0x1444188856f0716)))) (q (q (q (w 0x38e45fe83db0896 0x2a6451f86930eb2 0x2dc435d86bd12ae 0x106c47e813d12d2) (w 0x153c2ad855911f6 0x213448088ff11b2 0xa3e196852711b6 0xe34096877b1c69)) (q (w 0x1f84715828f1006 0x22b456083c3008e 0x231416f890b1126 0xd8c4274047904a) (w 0x19ec33e862904ae 0x242c4e388fc851f 0xc4638a8971033a 0x11a1b1ce6b120d))) (q (q (w 0xc441ed43c3832e 0xc463f0832d0502 0x28e413f812b1ca1 0x33b407481ed0126) (w 0xc4448382c11c0e 0xf6c38886e31312 0xc463f0832d0502 0x1c441ed82950c31)) (q (w 0x9f40f68ced0dc6 0x241c0cc87bd0126 0xc443f0832d1372 0x242c46280470786) (w 0xc46456889305be 0x7841818af90569 0xb7c4858255078a 0x40c1fa43c38622)))))) (q (q (q (q (q (w 0x2d8433d8a390a42 0x241c160836f0256 0x26241c68893051e 0x23141408ce10e22) (w 0xb7c48583c31006 0xc444568047033e 0xf0c1538e7287eb 0x22b41c680471cd6)) (q (w 0xfd43f08893065a 0xf0e1888803118a 0x242c1e1828f06c5 0x224c196804705be) (w 0x200c1c683f50fc2 0xa3e46288ad0622 0x2c644828c290789 0xb7c4858e670126))) (q (q (w 0x19f2188c0470622 0xb7c48580931c16 0xa3e188828f008e 0x2d2a188c6250cf5) (w 0xd8e480865f187a 0x1ef21e1c1a7008d 0x1bcc48284770332 0x1c644f4856f1b06)) (q (w 0x156c293828107b6 0x156447e890111b6 0x1f841968bb3032e 0x11c1478893032e) (w 0x3a3c16f890b118a 0x242c2e4836287eb 0x33c21b1c04705be 0xd8c13f8aaf044e)))) (q (q (q (w 0xa84049865f19ee 0x1c444c480471126 0xfd4401838d07b2 0xd8e14088c5115a) (w 0x360c1968e87155d 0x11dc3de819f0fc2 0xf643888363120a 0x11c44988fd173a)) (q (w 0x200c1c6828f0a4e 0xa0446288ad07ea 0x7c42d08210808f 0x301c3638687007a) (w 0x18dc48189091436 0xae415f80490486 0xdc41b78177120e 0x1c544c486b3163e))) (q (q (w 0x1ef467087110e26 0x11c2a183c316c2 0x213447f88d90502 0xb7c485825d1126) (w 0x200c1c6828f0a4e 0x387446288ad07ea 0x1c444c48b1e807b 0x241c0dd89fc808f)) (q (w 0x8461dc867b0c52 0xa3e19981bb0fc1 0x6d4401812d0421 0x213c41289df051e) (w 0x224c4848299053a 0x6ec4fe8e688423 0x8442ac854316c2 0x224c41289df051e))))) (q (q (q (q (w 0x84648482a5120a 0x22b410881a913bd 0x84601e82df1216 0x353a15cc2ff0cf5) (w 0x213c38583638442 0x6c41b387bd0572 0x242c1df81ad07ca 0xf921e1c03d05be)) (q (w 0x2be215cc3b90572 0x322458443f58ce2 0x186647e847998ba 0x241415c83bd109e) (w 0x242c01e821107ea 0xd8c731467185be 0xd940db8b088d8f 0x360c4bc46f391fa))) (q (q (w 0x241437983590fc2 0x19ec33e86110d8e 0x4b415c89091126 0xb7c48583c31006) (w 0xf41f28325115a 0x2a2a1e1c2110ce2 0x6843de836506c6 0xae433883e5034a)) (q (w 0x242c47e83c3104a 0xf0e108803d05be 0x24142ce84df0ca1 0x1af44b8890307ea) (w 0x200c456812d192e 0x6ec3f08333077e 0xf0c10882df1216 0x20944498909007a)))) (q (q (q (w 0x19c64fe890687eb 0x240c48286111bd9 0x1af41b189710cf6 0x242c15c8c9706ca) (w 0x242414783e505be 0x4b40dd87e11126 0x8441fa81b51006 0x22b441283c3007a)) (q (w 0xae601e83c30352 0x213c2f986191209 0x242c1dc83bd0cea 0xf415c821105be) (w 0x38d467188fa8787 0x15bc3b186c312d2 0x224c3f08e2b1b06 0x2a2a1fac8fd0a4e))) (q (q (w 0x6dc42787bd1b92 0xf941fa835306b2 0xb7c48588ad0786 0x23f415c8211007a) (w 0x166c6a78e5a8787 0x15bc3ae89710ca2 0x6940d08a231b06 0x224c47e83c3104a)) (q (w 0x242401e82df1216 0x84615c85270422 0x1aec5b889fd01a9 0x23fc4128c971c56) (w 0x3563f085271126 0x5cc39280d70911 0x7dc0f8806903b2 0xc5418b8903057e))))))) (q (q (q (q (q (q (w 0x1acc51f86930faa 0xe441ca86bb0d7a 0x1ef464b8e2b13fa 0x6f441280d50fc2) (w 0x2d8414781a90376 0x150c401841b11f6 0x149c10885591402 0x240447f88d90572)) (q (w 0x224c45688db109a 0x242401e82df1216 0x3565d98a8a80d3 0xa6442783b905b9) (w 0x35447e40d7853a 0xf7423c890481ab 0xee41de884f11fa 0xf416f890b00d2))) (q (q (w 0xb7c485806901ae 0x31746444173807a 0x200a06ac0d50f7a 0x4f409688fb156e) (w 0xc941ae890713fa 0x20940b983e50622 0x242c03488ad01ae 0x24120b9c03d05be)) (q (w 0x5cc108c3dd19f2 0x242c01e806911fa 0x18dc483417385be 0x224c4568b1f051f) (w 0x38d215cc38700d2 0x224c15c87090d2e 0x1f840da8803025a 0x22b441281730376)))) (q (q (q (w 0xc9433842b9807a 0xae41f283110376 0x6d44018825025a 0x242c03480d702e6) (w 0x35e01e88ad05be 0x35a15cc3bd109d 0x35e01e81730352 0x5ce47e83dd1605)) (q (w 0xee41de80d5109d 0x242c01e806902e6 0x6c458440d585be 0x18944e68bce857f) (w 0x70409689fd120e 0xd7442782bf1006 0xf946f4832506aa 0x22b447e817301aa))) (q (q (w 0xf403483dd120a 0x35616f890b104a 0x213c1ad85ab0cc1 0x140c1dc83bd0ce6) (w 0x5ce48088db1402 0x18b41aa84c10cc1 0x236c500850307ba 0xa3a15fc4391202)) (q (w 0x213c6c3832513fa 0x6ec7158b71057e 0x23ec5b081731bd2 0x209406a85590a86) (w 0xf416f890b115a 0x35606b852700d2 0x3540d4821111f9 0xb7c485803d00d2))))) (q (q (q (q (w 0x110c6568848807b 0x3562ee890280d3 0xf601e80d790ee 0x39920b9c6c31375) (w 0xa3e3448211826a 0x381a15fc0f70791 0xb761998aa1130a 0x180a16fc52d0cd9)) (q (w 0x1e2c20885ff0c46 0xf0e34486910dae 0x1a3215cc3b90571 0x20921e4c07b00f2) (w 0x33424d43f59c56 0x18fc01e44798c1e 0x1da42c484108913 0x139c4b88e3f0c96))) (q (q (w 0x2a1c5de84870e2a 0xe3c543448787ae 0x13060cb8e568937 0x23f41c78487120d) (w 0x371446c88ff115a 0x121e484890b0912 0x38343d482810e75 0xe3c296813d15a6)) (q (w 0x24468185648b57 0x17ac48285f508ca 0x22b41c78e0d0502 0x32ec56f44659212) (w 0x27cc2008bdd01ca 0x35942e185090a46 0x2f8c2ec89050886 0x14ec40188db1206)))) (q (q (q (w 0x16ac47d84650a4e 0x23f44838909115a 0xa344c3446581ae 0x67c70687bd0cca) (w 0x23640cb88030982 0xe3c47e884d11fe 0x37142328825115a 0xcec3f08489120e)) (q (w 0x24242438325067a 0xa9c2f944659216 0x1b343a384ea890f 0x93c12b85be8913) (w 0xdb405c83f88983 0x18ec23243f986e2 0x376a232c8c5007a 0xd1c1a8884f1b3e))) (q (q (w 0x13ac6c18b9089d7 0xf431f8909064a 0xe1c677832289d7 0x149c5b8899b01d2) (w 0xa84137884f1852 0x4f411385c9007a 0x23ec2758bb3115a 0x2ba42dd84390886)) (q (w 0xf43bc8d430b92 0xbf433c44eb904a 0xd8e15083628b57 0x213c2d5c2ff0b55) (w 0x241230cc5c91996 0xd8c30c44eb89d6 0x5ec28d816a86c7 0x30a4191819505b2)))))) (q (q (q (q (q (w 0xa845a9826f04e2 0xf411b811b1202 0x2ba42dd8bb30237 0xd8c01e87790b92) (w 0x241423288c509d6 0xd8e31d803c85b3 0xb6643b8e6705b2 0x1882232c21f13ad)) (q (w 0x12ae32586510956 0xb62275c2811765 0x6bc3f042d981aa 0x18fc73e833d0c33) (w 0x22b41c782d9007a 0x14d46d34621918a 0x10e422188fb16c2 0x1d044018907030a))) (q (q (w 0xf446d86210c7e 0x2314456838f05b2 0x176448241859216 0x18ec4848903030a) (w 0x172472e4185807a 0x26ec2ec8071120a 0x240c47d890112ae 0xcf430c88028c43)) (q (w 0x18661ec83db071a 0x1c4430c82810de1 0x24240c282d90c42 0x46a30cc8ad118a) (w 0x2ba45a985bb0b56 0x176437889050b92 0x209401e89030ef2 0x1bc208dc1850c32)))) (q (q (q (w 0x150c48185d9186a 0x35c0c282d90236 0x17c260411b86c6 0x203c309881280bf) (w 0xb6619783d6830b 0x24621b1c6ef0591 0x193230cc9510a5a 0x18863c783d70cce)) (q (w 0x2b92311c02b0251 0x19c62968c4b050e 0x316a300c4810c01 0x1c44ed46738466) (w 0x15602a871e8d8f 0x38ca366c6670add 0x24413f46ef9432 0x1bce0f689a28de3))) (q (q (w 0xdfc1c28251079d 0x1a1c35781428e17 0x1c9c22a866e8287 0x2032357c327183e) (w 0x1cae40587258bb2 0x10239ac09104f9 0x62a020c0a1084e 0xfb426540a192b2)) (q (w 0x9f4070473b87d2 0x1c40f682610e8f 0x2e41b142618502 0x8d407040b98396) (w 0x1dee13b80e086c7 0x1f86195829107b5 0xdf24bcc5dd01c1 0x88c09449858462))))) (q (q (q (q (w 0x3fc5cc875e930f 0xe8e38683a29327 0x2c6a386c5dd1225 0x287c16f49b98116) (w 0x277e2ee8944938f 0x2ab24f9c07713b5 0x352407049fd855a 0x288e11a8df49433)) (q (w 0x2a2e44482f717e9 0x15ba4f9c28713e5 0x8d41be4a9989b6 0x2ade21a8042955f) (w 0x30ca560c52d12f5 0x176c3f54ae588c6 0x2b2c44087d69607 0x2b2c59d87da9103))) (q (q (w 0x25f6296897c9613 0x130c71580f50fa1 0x2d5e1188d129677 0xa7e14f81fb04f9) (w 0x2d860f580131c1d 0x2db22e7c5cf1cbd 0x5925e7c7f50a5e 0x1cc2603c0170026)) (q (w 0x115c58e49ad935a 0x2c7603b8d1488af 0x2d1a619c5c91291 0x24d468f4c35881a) (w 0x316e1d98dd69897 0x31763e5832f0f69 0x20da653c4db1721 0xe844a54cad9ad6)))) (q (q (q (w 0x4bc48a4ce3901a 0x301c1c24cef901a 0x99c1b94cf196c2 0xdc412f83d899f3) (w 0x1aec4ab87050e22 0x136c1978c4c84bf 0x347e2e4867c9a27 0x26ec13282691775)) (q (w 0x353e1c7813d04be 0x19226b5cbb31019 0x23422bdc57f0af6 0x3fc44a4c85990a) (w 0x107c0fc4d9f91f6 0x1af413189ec9b4f 0x392a4f6c18d14c2 0x2c0b24dc5829e))) (q (q (w 0x1df46784dd78012 0x37a64258e4099e3 0x5b26f6c2fb0ef9 0x170a0b6c0090016) (w 0x222a6fac3f707e6 0x112c02a4e0b827a 0x53c0a5885680ab 0x383e2ee882e9c1b)) (q (w 0x1cb270ec4db1205 0x136c3284e35820a 0xeb46964e3f865e 0xeb44274e498762) (w 0x2f4c1978dbe9c97 0x313626d8c4c9ca3 0x4c00680170ec1 0x3400b87569caf)))))))) (q (q (q (q (q (q (q (w 0x9546e44e5b8026 0x262e4c5856e9cbb 0x4fe09f81410d19 0x233c438c5dd10e1) (w 0x398e2ee88ce9cbf 0x87c732c24f16c1 0x39ce1de8dda9cd7 0x20da73ec12d0315)) (q (w 0x2f3a743c8bf1376 0x344294e8989b6 0x702748c0170026 0x396a74ac3e5055e) (w 0xaa46e44e5b9262 0x3a464888e909b93 0x19f274bc4e91179 0x2d8432b4e9982f6))) (q (q (w 0x3a765158ddf1d37 0x3a7e3f884e912a1 0x204274bce970fb1 0x13744854ea18a76) (w 0x3a844a84ea38fe2 0x3a9626e87e89d43 0x1a2753c4431091 0x1322754c25d0ef2)) (q (w 0xedc7484eab9366 0x14b43864ead8776 0x1c743ac4eaf9d52 0x1dc610471d8ec6) (w 0x6c44a7891b0f9a 0x1c742b78a731d5e 0x3aa431f80f30ad6 0x794739471d89ba)))) (q (q (q (w 0x2d6e2e48b5a9ce7 0x25a2757ce7317c6 0x3aba758cb311422 0x3ace4aa8eaf84ba) (w 0x97431d863f0e3a 0xe943d98e948e3b 0x17346ef8b61068a 0x110c2dd85c30b0a)) (q (w 0x1c74090856b0ef2 0x3ad63bc8ca88f67 0x1ece31f84c30f66 0x216447384ef1281) (w 0x1774277c913128a 0x245456089469d6f 0x1ecc75b4eb99296 0x3a523d9c4dd0c7e))) (q (q (w 0x2d841a28c2902f6 0x39cc6ef837d06fe 0x39ce1d58a2b07ba 0x1c743d9863f12aa) (w 0x1c76090856b04ba 0x3ada3d9c40d0ac9 0x3a5626e863f1d52 0x18fc754c3dd1d5d)) (q (w 0x3a5612e89551d2a 0x70461f85a91bf9 0xd2c15583e50752 0x130c090856b1d6a) (w 0x1c7426e863f1d6e 0xaac4aa4eaf9d2a 0xd2c74a8eaf1ace 0x2dc238ec25d0e3a))))) (q (q (q (q (w 0x3a1c48d4e958872 0x22fc09e891a9d0f 0x3ad603e846c9d5f 0x1c7638e864101a9) (w 0x3aee320863b1211 0x25fa75ec25d12a9 0x1f2c4c687c71aae 0x39cc1a58d709aaf)) (q (w 0x32e61de8cb89ae3 0x34344d48b8d1229 0x3afe17d82e29ce7 0xef42e886311971) (w 0x18c66a688ae877b 0xaca38ec71d1c1d 0x11dc3e14ec184ae 0x1fec09788ae8f87))) (q (q (w 0x1fa2709c18b1c26 0x3b1638e8ec38bba 0x25044058dab1285 0x3b1e2ee88b7128a) (w 0x3b1c2ee8e1d1285 0x3b14320863f035a 0x25a44024e1d8c76 0x3aa44aa4ec79706)) (q (w 0x387631f8e1d04ba 0x170a754c63b1c41 0x200456d4ec983a2 0x13bc3ad8443143e) (w 0x14ec30984db0ade 0x25144a0880b1206 0x3b140d68ea90bba 0x2006320863f17c6)))) (q (q (q (w 0x1492404c8091cad 0x1422563c523158e 0x110620284410a9a 0x93c5f9817b0a2d) (w 0x18fc6b882b31d82 0x2bea6b8c1c11ace 0x9743d68d710556 0x20046b3871d0ad6)) (q (w 0x146c2dd4afb9c3a 0x18461481650b92 0x195c1bf8b611ba6 0xeac5158c9f1bbe) (w 0x18fc5f189551ae3 0x200457d81ad04ba 0x110c6f54dd39c3a 0x331272bc3ab0b86))) (q (q (w 0x34c472b85b70472 0x78431f8be30c76 0x97457d81ad1ba6 0x2bee70e88010756) (w 0x2bec0db82af1605 0x200470e871d1ace 0xd2c63c87d295f7 0x2bec1a2834d069e)) (q (w 0x1c7670e871d1002 0x200c4858bed11f5 0x1a6475b88ad120e 0x287c3ac89f50ec6) (w 0x15ac539856f0eb6 0x3a9a400c56b1b06 0x2f8c12e88010d06 0x1c74320863b0336)))))) (q (q (q (q (q (w 0x137448246838c7e 0x137445648018fd6 0x13744014afb8fb2 0x6843414b038f9e) (w 0x88c02246838e3a 0x1be12d806e808b 0xa2212dc0931b65 0xc1c59d428984ba)) (q (w 0xef60f283bc9677 0x1d023d8c3fd0f61 0xc468243fd87fa 0x34160638dd0998b) (w 0x36226d9c1e51bb5 0x15f46094d8982aa 0x1dce2be87729827 0xe024d3cb2b134d))) (q (q (w 0x15ec5684dd19bf2 0x1106621844095a3 0x1d843b28da913fd 0xe1c11c8da98e92) (w 0x66c18f838506fe 0x15ac31f863b1b06 0x44c08b81910342 0x17ca6e9c6830e3a)) (q (w 0x24b45b04ddb87c2 0xe0415582cb0bba 0x37e664f83e506fe 0x5c16a8a670645) (w 0x2b8c6cd808f1b52 0xe941c3819517c6 0x327c6e98df907c2 0x18fc31d8d830336)))) (q (q (q (w 0x1c740d0856b0d06 0xdf42c2877c94cf 0x80a536ca6d0b7a 0x29b41bd8323157a) (w 0x374c5f183e50556 0x64c12e863f193e 0x37e6341871d14ce 0xc8c6cd81ff0019)) (q (w 0xddc1f083a51b52 0x360c0cd8df9070e 0x6842b5863f0c76 0x5540ac8c9f1ba6) (w 0xdde341871d14ce 0xc6c0f38b6106f9 0xd141f183df1b36 0x190434183770696))) (q (q (w 0x11dc6ab41e79d7a 0x654047801a86ef 0x377c11c82ab063e 0x145c1bf824f05aa) (w 0x6940f383ab1456 0x176448a431f8e3a 0x27d428986839226 0x1efa533c56f0eb2)) (q (w 0x26a423b87bd1b62 0x170c206843914ce 0x355400d837b0076 0xacc109821d0646) (w 0x2f8c095856b1b06 0x117431785608037 0x37545b085bb0cf2 0x6c57482ab0b92))))) (q (q (q (q (w 0x5540c98c7917c6 0xc7c0c8815d02b2 0xeac515856b04ba 0x1c740d081a50336) (w 0x6e31d81e71ace 0xdf201dc25316c1 0x34c401d81918636 0x6c1a58345069e)) (q (w 0x6e0f383ab1456 0x320a159c77d1d35 0x34a445a431b8266 0x3a444278c4b1012) (w 0x15841ff8b4a863f 0x7a433e8679097a 0x79c12e8eb2869f 0x190431f863b0036))) (q (q (w 0x79e2ec89208037 0x1c7600d81a90221 0x1e0c324858b0bf9 0x1444521874f12e2) (w 0x6c088458b8902 0x202c5fc87e88037 0x1efe5358913128a 0x308426787b31225)) (q (w 0x20bc3e287e900ee 0x17744a047b38bba 0x3b0a3d9c7b31487 0x388406a87b309c2) (w 0x1c7400d81bd0376 0x2e0a00dc63b0c7e 0x35dc456471d81e6 0x299e5f689148f67)))) (q (q (q (w 0x1fea5fcc1331025 0xc8a610c8af0a6a 0x236263cc2f71b3a 0x4cc4894c838e76) (w 0xa740704d299016 0x2b0441b4d578036 0x3ae26cec8271052 0x25c45078dc306ee)) (q (w 0x367441943778d7a 0x244a1bbc377031a 0x19242ff86010b12 0x355449246018c26) (w 0x25c43c18e870c02 0xdb438487070d2e 0x3a47148323056e 0x360c1c38e8f06ee))) (q (q (w 0x18062ec894286ef 0x32a41bb8d559292 0xf340d681b10336 0x9dc0388227046a) (w 0x78407081fb04fa 0x2f8c1a583e503be 0x36760fd8a3286ef 0xddc0da83cd01c2)) (q (w 0xf940ef81e10036 0x74a1bbc34b1aae 0x79c4914d5785aa 0x29b611a8a6c83cf) (w 0x22e26d8c5d909dd 0x251c4a5880d1b6e 0x15bc3ad8a1f1b62 0x3cc75c4dd394e6))))))) (q (q (q (q (q (q (w 0x66c6d888310fd6 0x36c67478d831ba6 0x136c4584df983ce 0x374c7474e1d915a) (w 0x374c26d8e8e9ba7 0x34d669a88069ba7 0x23f4492890d1162 0x6b46e9cdd31252)) (q (w 0x26945f18ca91bf2 0xf9414c82a314da 0x318c69549a597c6 0x32a46d84c63846a) (w 0xd340f38db197c6 0xddc4d283e318c6 0x26966aa801b01c2 0x37e648284e10fd5))) (q (q (w 0x395e48184e10fd1 0x384536829918c5 0x2cc465488ae9d1f 0x184c4bf878f142a) (w 0x22e445b8e2909c2 0x1f6445688bf1176 0x1efa456cbe3117a 0x250441789031952)) (q (w 0x299a3dfcbe30bb2 0x1c1451f8a1f1952 0x20c44068b6f0d76 0x252c48287eb1a1a) (w 0x22b45f187bf128e 0x2f8c74787bf9aaa 0x6ec0da83770036 0x36e2456c9a50352)))) (q (q (q (w 0x374a4bfc3a7046a 0x247a4d2cbe31952 0x6b41db83bb1b62 0x2f8c4bf8d55134a) (w 0x22b41bb801b01c2 0x20c438e880c934b 0x25fc5f24a678fd6 0x2f8c3df83a5074e)) (q (w 0x26940da81bb0352 0xdde00d8377115a 0x349a3dfca3b01c1 0xd142f98d9b0b9a) (w 0x2c940708a3b054a 0x373a456c01b06ee 0x3846cd897f9b3a 0x22b41f083770036))) (q (q (w 0x2f962db8ad4934b 0x384512801b01c2 0x14ec0c24ca98036 0x9ea6d8c66f0cd6) (w 0x7040428dcf9cda 0x3841f085f31952 0x32a61bb88ad0036 0x29a413b8cc51619)) (q (w 0xedc1dd8d2703f6 0x3841f08d9b1952 0x22b41ef801b134a 0x36a442b43bb86ee) (w 0xc8c6628105161b 0x32a61c3827d00ba 0x3442d884010931 0x170c22181670bea))))) (q (q (q (q (w 0x22c5868be3020a 0x32a41008dcf04ea 0x9641e68301070e 0x4b458b41678be6) (w 0x41439688430ec2 0x89c0388cc501d2 0x9dc13e805d0646 0x2c44021472d870e)) (q (w 0x2c341908128961b 0x59c26a872d0402 0x9641e686170602 0x6840d68acf0be6) (w 0x269407083bb036e 0x6c45683df07c2 0x8b40c8416786ee 0x2c9451d8d991a4e))) (q (q (w 0x366c4bf82a51b36 0x340c2fa4321854a 0x16dc66283bb88d2 0x2fc230bc27704fa) (w 0x1d9c2d8856514de 0x14d40c2472d8bea 0x19ac6ac866f0cd6 0x2696169874892ff)) (q (w 0x19bc33585270c26 0x17cc396861694df 0xc8445683df159e 0x59c0da80e1054a) (w 0x20ba0b3c01b06ee 0x22dc3f4880b0e3a 0x299c45c43219206 0x136c4854377920a)))) (q (q (q (w 0x136c49043df9252 0x190431f81668c2f 0x9ec113837082cf 0x22b665785be8e5b) (w 0x299e45b85d91171 0x252c588c5d91289 0x32a62ec8e2297e3 0xdba657c4930a3d)) (q (w 0x35661cc8cc5825a 0x221e4a185dd110d 0x15826ccc5351b6d 0x18bc28d845d0352) (w 0x5ec33c85bb1ae2 0x38241a28dd50b92 0x2f8c6d98e9d1bbe 0x18fc1d58b251456))) (q (q (w 0x36722b0c16712aa 0xeac1de8a6d053a 0x18fc0b3856117c6 0x26a42c589148ac3) (w 0x17644a48905128e 0x202c18d89128b17 0x18442c5890314aa 0x299c18f83b9060a)) (q (w 0x5ac06580c103ce 0x36bc0ca8a690256 0x294465880931d16 0x15840d481a11b06) (w 0x25545f1819b1b0e 0x89c1b6430582ce 0xc1631f8304863f 0x396c69387c3123d)))))) (q (q (q (q (q (w 0xd144aa8167077a 0xf8c0d281a90696 0x396a182c63f060a 0x2de440443e39952) (w 0xae41138d2d0fa6 0xa7c13d83870772 0x704151808507ca 0xae62ec8d16853f)) (q (w 0x25a40c68e4f1229 0x149c4cb43b981e6 0x2454317c47b0b17 0x1d646fb84c70ade) (w 0xee435e8957141e 0x248c41887eb01e6 0xae44a48905128e 0x1584533829f0362))) (q (q (w 0x59c4aa83bd060a 0xd2c1f1429f9b06 0x59c1de829f068a 0xd162ec8da2853f) (w 0xd2e48a84811ce5 0xf943ab867505a5 0x16ec57082710122 0x248c1a584430b86)) (q (w 0x32c41a28905128e 0xd344aa8be3060a 0x158414f81b7035a 0x136c491429f82ce) (w 0x250a1a5c949120a 0xd2c2ec89030c2e 0x150c4cb429f853e 0x131c489834d88f6)))) (q (q (q (w 0x283c3f480f31bee 0x250441783210d7a 0x6ec0da85d91286 0xd3448a43219cce) (w 0x3cc5078df7098e 0xddc41887eb0d7a 0xc844a48905128e 0xc142b081bb036a)) (q (w 0x395a182c29f02ce 0x2522190c6010bb2 0x6ec18283211bf2 0x387445e429f853e) (w 0xa7e31f829e860b 0x209a190c52f1231 0xa7a1a6ce251c22 0x190400d429f8c82))) (q (q (w 0xa945d9401b81c2 0x59c14f801b06ef 0x1760fd805c8037 0x36e20b3c58f0f75) (w 0x1764468429f83a2 0x362419143b9919e 0x32aa1dec2d50226 0x17643f443e384b2)) (q (w 0x185e2ec87388ac3 0x2b7467947bb8eae 0x110c27789028f87 0x2f8c2ec82350b86) (w 0x1f0a404c9550c82 0xf8c3ab47c38466 0x1f0c11a85bd1b72 0x2f8c4aa880907c7))))) (q (q (q (q (w 0x176432089028f87 0x1f0c4aa83e309b6 0x244a1f1c63f17c6 0x122c293852d1caa) (w 0x32444a289410c2e 0xb7a245c9550bb2 0xb4a30bc52d178a 0x24523e1c4430a9a)) (q (w 0x32443ab87c30c2e 0x122c4a58de1071e 0x25545f18a670772 0x46a245c01b07c6) (w 0x247e26d88098c82 0xf8e1f1801b0916 0xf8a03ec07d14c5 0x336c66c43e38c7e))) (q (q (w 0x29a604181948917 0xe041bf82d503a1 0x42e0858e3494db 0x148c23d85270e6d) (w 0x296451747378a4a 0x1c7a592c5270a9e 0x129e2898511094e 0x32a60ab81451351)) (q (w 0x1c443948bfd0525 0xa4e0c4895708e6 0x2552239c2371c85 0xb541c24cf39922) (w 0x14a41494d17846a 0x244c09e8b710a56 0x21423584390886 0x1fa415c882f067a)))) (q (q (q (w 0x15ac07481050226 0x176449588e710b2 0xae64d989e48527 0xae24d9c63f14a9) (w 0x254a15cc46b0872 0x26cc15c89e588ee 0x35c62ec8913027a 0x110c23580850689)) (q (w 0xa4c51c882f1ae2 0x1764467856b0236 0x2d92149cd1714ce 0xa4a1a2c5eb0bce) (w 0x1eec68b891f0c82 0xa4e67989550036 0x240c26d89b31719 0x202c29786411226))) (q (q (w 0x57c0a585d91226 0xa4c67987bb0256 0x2144d982b896cb 0x247c0958913131a) (w 0x2d942ec89030526 0x254a4d9c01b12aa 0x265c2358b25052a 0x33448f89b30886)) (q (w 0x176446782930f76 0x2d9400d83e319e6 0xed453642938c82 0x26ce0898a3892a7) (w 0xa4c4aa8c910eae 0x2c6c26082b4964b 0x2d8c3f5819f181a 0x22e440689a9071a))))))))) (q (q (q (q (q (q (q (q (w 0x1840ac814702b6 0x54008806300b6 0x1a64396406191a2 0xa043b18093028f) (w 0x20345ce856f071a 0x514654891f1172 0x2344030875702aa 0x255400d8b250256)) (q (w 0x345c4aa40618526 0x251a0adc2930eae 0x145215ac4810c7e 0x1af451f8a0f1942) (w 0xae403889bb0d76 0x190409e8905056a 0x22e40308831122a 0x343439e472d8526))) (q (q (w 0x149c2a780710ade 0x1cb4221852308d6 0x1844188c9102b6 0x56e1f189550526) (w 0x56c1f1c6410695 0x2e240adc2930ad6 0x2d963208904964b 0x24544d48b8d056a)) (q (w 0x1cb4095814b02be 0x2c943ab856b07c6 0x1cf215ac29302b6 0x149c235856f00e2) (w 0xf8c15a8443132e 0x15ac5928757019a 0x4ac14980611062 0x17644a4406182b6)))) (q (q (q (w 0x1860308d5482b7 0x21e2149c0871385 0x73430142b58bba 0x2f8c65841cb8396) (w 0x25721f1cba7039b 0x2a4c63c472d80ca 0x254c297880a8e7b 0x6426d84ef0166)) (q (w 0x239c39c89031282 0x38432085dd10b2 0xfcc0e944ef87c6 0x345c11a83850b86) (w 0xf8c5f184ef10f3 0xad448944ef8c7e 0x41419142b589de 0x2f8c43c82b489df))) (q (q (w 0x102a15ac63f07c6 0x177445b43e3902e 0x176150805c902f 0x3ada0e6c63f0399) (w 0x9446d9495389b6 0x185a4aecb5b15d2 0x25144e1c613071e 0x25744a98808964b)) (q (w 0x6c15a80e117c6 0x27fa404c63f00c2 0x211c42187491386 0x2d1c2c786489387) (w 0x1d643ae8a1512e2 0x22fc309852d0ade 0x2e7626d88b71176 0x4f43bf8aa30bf9))))) (q (q (q (q (w 0x2e9e2b78b8d0eb2 0x26ec35d8a3f1949 0x32b409e82b900e2 0x12042068595174e) (w 0x31e603882b8974f 0x14b46568e87027a 0x285436187590ade 0x26cc5d38b470e8a)) (q (w 0x20245ce84db1386 0x6c08d8481039a 0x2c944674ca1856a 0x46c5ce84db1942) (w 0x32f2592c2b50036 0x26ec5d8866f089e 0x27d450f896901fa 0x1d643ad88330d86))) (q (q (w 0xe3c2b789b30ec6 0x234c430894f0a5a 0x270c0548b9d164a 0x734404811b09b6) (w 0x17ca592c01b056a 0x30a445a8ca18542 0x22ec24087f70a4e 0x2f8c2e485bb0872)) (q (w 0x28346508016994b 0x20ca654c5c91852 0x12044d989f51762 0x149c2b787f70eb2) (w 0xfcc0e88ca51952 0x172457485bb0872 0x46c26d8b251a86 0x20240e682b50036)))) (q (q (q (w 0x18fc3208be300c2 0x3846488852839b 0x7ec13b48098e1a 0x305c0364b258542) (w 0xa840fd817f1912 0x44166877d078e 0x4a40d58042878f 0x7ec24c84010966)) (q (w 0x3741e3832301a2 0x414624852714e6 0x2ef4192833d0fc6 0x15ac48d8613071e) (w 0x245c4578911118e 0x34c2068c11b09b6 0xadc166836d070e 0x1f8c1a384ee859b))) (q (q (w 0xa0413783db067a 0xb3465080170be6 0x15bc3b1871b0d32 0x17245748527044e) (w 0x202473780d11952 0x46c26d870d01c2 0x244400d88c700c2 0x2f8c15a81cd115e)) (q (w 0x2d6a00bc63f0c82 0x2f0a068cae904a2 0x29b2032c0650022 0x11245e141cd90ea) (w 0xf1e68b8879056b 0x2f8c00b864110e2 0xe02224c01b119e 0x1965958a6d00ca)))))) (q (q (q (q (q (w 0x17c215ac0110569 0xc8c10182191752 0x148429180c90b6e 0x2ef462483250a4e) (w 0x290c16a83850c26 0xad44ef80e10dce 0xf1c0708065070e 0x112400b8be300c2)) (q (w 0x136c06a40658c82 0x19603280e10c82 0x19443c82351c85 0x16ea032c01717c6) (w 0x184101c5c90886 0x1960328be3002e 0x5c0328be300d1 0x17142938bc68433))) (q (q (w 0x184c22185bb0a46 0x234c69c88d7056b 0x2f1453743c797c6 0x16ec29185c50a4e) (w 0x22ec1c784431922 0xad61e38be3056a 0x27fc13884950775 0x324423585250b86)) (q (w 0x8645f182b50886 0x6c030801700ca 0xad62228b0a8433 0x19400d891f0431) (w 0x86617d8c8e80cb 0x4a21ddc5c51879 0x1921e3c42d0862 0x5c0308be30406)))) (q (q (q (w 0x19614387c4802f 0x11a200bc63f002d 0x270c4294203987a 0x235c29d87fc885b) (w 0x11262408d528863 0x214c3a489ff13c6 0x250405989028933 0x177442c88e71226)) (q (w 0x144c6d8891a89df 0x32ac21c85c5070e 0x38411a85c30b7a 0x1d6c4fa8a1f09de) (w 0x52c319856f0eb2 0x2f8c56e812b0932 0x255c0388cc08933 0xa045b5823504f6))) (q (q (w 0x17744f8882501c2 0x236447f880302aa 0x23144818907109a 0x139c47d89e31b8a) (w 0x190424c83df09b6 0x2f8c56e856b0036 0x136c4f04499802e 0x211c4f183a10a76)) (q (w 0x1d84320874913fe 0x2b7424c815302be 0x12665f180170036 0x46a277cb89002d) (w 0x9244e0452192a6 0x2dec37d899f0416 0x253c4078839176e 0x1a6450f88d31266))))) (q (q (q (q (w 0x1d8c3ad84810e36 0x1b9e319856f171a 0x1126469844911ad 0xdc419d823f1381) (w 0x1c6c34c83d706de 0x27842bf861d0ec6 0xe3c29686170ade 0x5cc3a247619072)) (q (w 0x2e9c15c84c500e2 0x25144a788370902 0x1b9c0a284490ec2 0x46c054812b173a) (w 0x9bc6e785f282e7 0x8fc3cd444984ea 0x25c463b83710c92 0x1ea43d2871b0d32))) (q (q (w 0x11242de85c50cd6 0xcdc29c85370646 0xe3c5018c49064a 0x245c48d88af0c26) (w 0x231c46e88511226 0xc1c29080e102e6 0x32c0308be30256 0x1264277842d018a)) (q (w 0x247c32080170036 0x3b220b9c4990036 0x149c221842d82d2 0x211c1c786131892) (w 0x2f8c421874913fe 0x10c41cc89e089df 0x229c46988d70ffa 0x14861d086648863)))) (q (q (q (w 0x1fec52b858b1891 0x8fc1b845218a42 0xcec28086991382 0x218441988bb0ec6) (w 0x343c43f86cf11de 0x61430e86130742 0x262a0c2c5210afe 0x265c2e18527044e)) (q (w 0x61445f8a570886 0x3340ab814d0862 0x2b7409584ef0152 0x12640b9891f17c6) (w 0x5ce00b801b060e 0x2b742dd83f303a1 0x34c20c2c5c915d2 0x17245748379069e))) (q (q (w 0x2f8c0c2814b17c6 0x5cc00b80610ad6 0x10c61928322869f 0x5c1a7815f0309) (w 0x616030817317c6 0xc8a1a7c43107b5 0x144c1378e910b56 0x1d6465089f50be6)) (q (w 0x32a426d85270ade 0x74408d80cb018a 0x332c21c83f30c82 0x2ba44ae8add0b76) (w 0x5c095801b0b92 0x614030817317c6 0x13be1e38a4a8933 0x30a433e814d0789))))))) (q (q (q (q (q (q (w 0x332c1f9851b03a2 0x2ba44ae8add0b76 0x5cc0c284990b92 0x5c030801b17c6) (w 0x2146f940178c7e 0x616042846c82e7 0x324424cc017110d 0x1262290c0170eca)) (q (w 0x32322c5c5211366 0x242423586658902 0x1a5c3a889bb00e2 0x137437e46e7827a) (w 0xf5c5c682490416 0x14b463b8bb90cde 0x1bf641a813d071e 0xb345b885ab1b41))) (q (q (w 0x89c22484391b7e 0x2ba42dd8ca10a4e 0x1bf44a88c331952 0x1c6438487a71cde) (w 0x120443c88bd0dce 0x20d42f083071212 0x4400d88d50b16 0x2f8c03084990a42)) (q (w 0x190400b8919129a 0x10f45a842cd8c7e 0x11265668ce0887b 0xe12245c0930915) (w 0x117c28444998466 0x110c2d74405880a 0x148611a82b088bf 0x298a21ec3f30879)))) (q (q (q (w 0x2a1433540898112 0x1b9e0958b1e8b17 0x13365a784cd1759 0x1bf61f9843f169d) (w 0x2d2c1f885cb169d 0x15cc27986fd08d2 0xfd659d83f48ec3 0x170a404c2a916c1)) (q (w 0x124c5d648539bd6 0x13b45068635169e 0xa7e0ed829e89db 0x21c61d08613150d) (w 0x148214fc1d5053d 0x16f42f7821f049e 0x5643ab45218be6 0x8cc635487582aa))) (q (q (w 0x244631b8c7a910f 0x247e49888ed0815 0x246a4a9cb091119 0x4f4288498b97f2) (w 0x298e4b4874d1387 0x29be09983991335 0x157a542cc571c71 0x34b22afc3ff0802)) (q (w 0x17d42f985a70b9a 0x2c2e2318b4a9613 0x2cee19881f1062d 0xdb25b5c2950f89) (w 0x2e2c5d84b9d856e 0x4cc1c6899a9717 0x2ea6153827c974f 0x32d25d6ca0b0311))))) (q (q (q (q (w 0xcdc3444bc387fe 0x2f1e2e48b4a978b 0x2fde1c68bf71705 0xf6a4d8c9b111a1) (w 0x4bc64b4bf99102 0xb44116877c9867 0x7f2624c38106fe 0x52c0ea4c578542)) (q (w 0xe1c6954c89829e 0x32361ed83d70502 0x2f1a404c2ab1011 0x2b6437d4bc79456) (w 0x2b645694c8f9b32 0xbc13f4ca186de 0x329616a831d03a6 0x144a654c02f1bf5))) (q (q (w 0xfd440d4cb58e9a 0x385c21e43f59c56 0x38221ec4f50b5e 0x14d45374cbd854a) (w 0x2f062e68bc094df 0x132a4cdc1331335 0x345444e4a119422 0x22da665c903105e)) (q (w 0x2caa68bc80b0732 0x2d0c2b94d2b82c6 0xc601882049a5b 0x22dc4178b791015) (w 0x27e43ea4b798fd2 0x142e28586609a63 0xd561ad83551a4d 0xd6e13b8b7504f5)))) (q (q (q (w 0x2dd60c489691c4d 0x214a693c5351d29 0x256462f4d39846a 0x2846704d539376) (w 0x2ec54d40a1825a 0x2b454d40bb894a 0x2b40c444a5895e 0x1d22056c0eb024a)) (q (w 0x312a257c1090206 0x3821a9c35906a6 0x2b5407043598cbe 0x29760ac8a5c9537) (w 0x12ea6b8c3471895 0x8044d144bb8b92 0x1bc404581d29b0f 0xb5406283849b13))) (q (q (w 0x9dc02f827e9b33 0x17e119831d1bbe 0x2d526cdc01711a9 0x285e6fb8613142e) (w 0x8cc6a48b1b0025 0x1cfc51f850e9b43 0x36a66ef83849b47 0x36c608c8115108d)) (q (w 0x19ea6dbc4810a29 0xa840704dcf85fa 0x37563a685149ba7 0x170c0528271190d) (w 0x10da6f5c44315c2 0x10de102802b19ee 0x4e009800d1b75 0x11ac053805900dd)))))) (q (q (q (q (q (w 0xd7c1ab8b6080b3 0xa045128b3880df 0x4bc6ea87f4814f 0x169c63e866086bf) (w 0x36ee1ab866098fb 0x11b26fbc27f01c1 0x2962f98c3d014a 0x37e63ed80f51119)) (q (w 0x37ee125824506e1 0x2eba440c88112a5 0xb0457b49538aaa 0x2ebe160831895ef) (w 0x26ea704c28d0d21 0x22ba713c13d1baa 0x3b1a715c8bb0796 0xfd47158e1116ee))) (q (q (w 0x32ec5f38a390cba 0x11b42068d03006e 0x35a408d80d104e2 0x2ba425f822716c2) (w 0x156c1c38e5d0816 0x19e421c845d0a4e 0x196c2f684190cee 0x385c2d285a70ca6)) (q (w 0x2ecc25b863b0c6e 0x18aa068c9d70c72 0x3443d885c90262 0x2662068ce170c72) (w 0x22ba068c0d10b92 0x281a315cec716ea 0x8d4646465381e2 0x197610f85ac8cb7)))) (q (q (q (w 0x2cca33bc4e11821 0x1ccc1144c118666 0x15c226843b8876 0xdbc4e185150482) (w 0x1e1434c875106e6 0x1cce09e86030f0e 0x3a0a715c4430a49 0x15cc47e4e358c7e)) (q (w 0x280c293853b09aa 0x117c2b94e439afe 0x14ec29a88fd11f6 0x1b2a22fc90b0a4e) (w 0x304c3cd81f1007e 0x5dc035824d0ee6 0x390c30d845f0cde 0x1c5c3598a1f1206))) (q (q (w 0xf54401890b0e26 0x4ac1c383ad075e 0x213411a888906fa 0x231414085e111b2) (w 0xb9415387bd054a 0x391201fc90916a6 0x241222fc9e31b8a 0x25bc0c546cb8bea)) (q (w 0xec61d88e4a8e2f 0xe9e1d283a7109d 0x9646a2825718c5 0x9ec01882768f7b) (w 0x213606782e08063 0x144a47dc2e90d15 0x2e0433c496f8a5e 0x8d457449e3875e))))) (q (q (q (q (w 0x399c482803d18c7 0xec4339845e9b8b 0x390e1528e7888bf 0x117a722c6450c85) (w 0x135443f8803158a 0x17b4285866111fa 0x236c2de8d3f1702 0xa845a982811202)) (q (w 0x117e4848905046a 0x399c4828aad0061 0xf4462845f046a 0x24246e2890b1cce) (w 0xe9c1f2445f9c8a 0x24041168aad06aa 0x242422f8e43054a 0x399c482803d1c8a))) (q (q (w 0x166c4ba43a797c6 0x242450d845f8502 0x17ba401c5f30bde 0x200a22fc5f308be) (w 0x1844462884f0c5a 0x399c48285c90cf2 0x18b601e884f075e 0x35a485c3331a6d)) (q (w 0x29f41f240d7874e 0x213c1d583a78556 0x25d67338905007a 0x29f67338dc91209) (w 0x25d431485c91c31 0x35c733890514fa 0x2440fe4975807a 0x286c2e4845e83fb)))) (q (q (q (w 0x241430886251212 0x25d446280d71cce 0x240433a8c4e9437 0x24146b98af90c8a) (w 0x35c2fb8ab11cce 0x18b2427c84f1436 0x18b64ba884f03c2 0x32746ad86111005)) (q (w 0x241431683b30baa 0x231401e80d71cce 0x177454745d592ea 0xd6a316c0d70bee) (w 0x3841b48a21046a 0x35a401c03d0c5a 0x18dc01f484f9c6a 0xc4669803f909e))) (q (q (w 0x24142ea80d71126 0x38411a88031cce 0x175601e83b10c5a 0x8d42ea82a11105) (w 0x241401e862d01c2 0x2b9c68745d59cce 0x213e6f780e09007 0x175401e88db0c5a)) (q (w 0x2d4c1688aae9107 0x1754441862d01c2 0xf4733890501ae 0xb4401f88928bab) (w 0xa9406b803d16a6 0x21da01ece67120a 0x1b2a01ec03d0c5a 0xf601e85d51cce)))))))) (q (q (q (q (q (q (q (w 0xe644cf8ce906e1 0x2d2c2d98418807f 0x15dc25b858107ee 0x135c26c872881af) (w 0x1c443c78b7e87ef 0x222401a8cd68bab 0x16dc2f9462d9346 0x1ca6138846c8d97)) (q (w 0x15ca43bc4131766 0x8cc5644883969e 0x293451c862d1127 0x28e246dc0931122) (w 0x2f9433e49019b6a 0x1f5c6208839114a 0x5e40cb8897111a 0x5ac0ce817b0336))) (q (q (w 0x24040058009112a 0x222c13e82810de2 0x24c57080931346 0x24c63549019482) (w 0x112250dc90112eb 0x4cc4b74449871a 0x229468189d692df 0x1ed423b8cbf113e)) (q (w 0x1d644b787f90332 0x132439f8a15147e 0x3a408a8a71007a 0x2254206883f1116) (w 0x22941c38af09443 0x1fe42978a6f1336 0x28e2520c897112a 0x225c52081451442)))) (q (q (q (w 0x20fc11388db1116 0x2b842368901046e 0x11ac2db843f0872 0x322a510ca1b0126) (w 0x1fe41c6899b0066 0x28840d4888d033a 0x2b8423588950872 0x236c4458a1b044e)) (q (w 0x2f12480c0931202 0xf641eb828d0522 0x11c423a8a269337 0x245467785129437) (w 0x28fc510c5270a86 0x13cc2764a418d76 0x17442e08cb889db 0x1d5c5f18b9689e7))) (q (q (w 0x8d41008cab05ae 0xebc1d98e5a8b83 0x36e22e0c1fb0b82 0x377c3bc888906f2) (w 0x17062e081fb1262 0x94412c87790b79 0x23b40e642518b82 0x1d5a0e6c2510402)) (q (w 0x8040e680cb172e 0x8b412882d717c6 0xb5e128822d06fa 0x28b43ab82351bfd) (w 0x7ec49882d71bbe 0x73610081cd04a2 0x9dc6a082551cb5 0x7344c8425185fa))))) (q (q (q (q (w 0x6460c8832285af 0x1d5c0e680911345 0x64216bc2d705aa 0x73416b832304a2) (w 0x21d424c4191846a 0x64408981170eae 0x9464ad83d6839b 0x9fc654805b0ead)) (q (w 0x259446842d78322 0x30340098281074a 0xe1c49888ed1632 0x1d5c02d812b1062) (w 0xe1416b81fb0402 0x6446cc80e9039a 0x23444ed8830839b 0x1c41408d23010e))) (q (q (w 0xc7413f8277194a 0x23b41c381cd0596 0x6446cc80e91262 0x9fc02d8ca4839b) (w 0x7341be8381063a 0x64611a819111da 0x7365a384811b45 0xb2e45e832f114d)) (q (w 0xb5e48a813d1171 0x314a18ec88901c1 0x6a11cca5d0472 0x27ec6ac401b8c76) (w 0x13245048e068933 0x195a3bcc0f50b83 0x18143068e190b6a 0x24c65af80d08b6b)))) (q (q (q (w 0x2ba45ad824f1765 0x25962238e7e92b7 0x2f8c2ec8ae9128d 0x11945d949919282) (w 0x28261968d1088cb 0x8d413d82131345 0x29362328c4a945b 0x147252ec4b70b79)) (q (w 0x28c0944a71865a 0x13fc28286348147 0x3fc508873089ff 0x18d614d877c8a0b) (w 0x27be1ec89ef05bd 0x202c3e283a113e5 0x248a53ec8cf128a 0x338c1ec4aad9002))) (q (q (w 0x32b44144aaf91a2 0x20bc4f987c49593 0x8d42de49f3919e 0x2bc64bd891495cf) (w 0x20da57cc1b70fd1 0x2d4e45f88131cfa 0x2d6e240852d14c5 0x2d825bfc4db1a1d)) (q (w 0x13225cbc2151526 0x2f9626e8bc581ea 0x305a606cd950be9 0x2c8a627c3ff01ae) (w 0x32446d74c5390f6 0x144a645c09319b6 0x5ec6e84ca593ea 0xeac32b85170432)))))) (q (q (q (q (q (w 0x126624c8b828caf 0xb7a654c48114c5 0xdbc65cc9c30bf6 0x1aec3828a3f143e) (w 0x334e29689bb027a 0x34ba674c5a71add 0x24443d4d1183ca 0x34be1d98c4a9a47)) (q (w 0xc8a6acc08f0329 0x7fe08781ff06a2 0xea6adc08110f5 0x3ad44e9403b8b0a) (w 0x42e087810a93a7 0x1012068c3dd01a1 0x1ef4573440588c6 0x1ef631d891088c7))) (q (q (w 0x1062488ce171695 0x2e4c2204d6f9506 0x2c2e1ff8b0a8883 0x31b2009c1eb0025) (w 0xf7449841c98392 0x13fe28384fe83d7 0x2ea498c00913a5 0x5646d040bb87da)) (q (w 0x8e6008823893a7 0x129a629c00f18a5 0xf4c35744a78afe 0x5e32280168d5f) (w 0x2c2a231cb5708c5 0x13d42764407880e 0x274e04389d289db 0x1dc14389630315)))) (q (q (q (w 0x4260848d5092c7 0xdfc59a85b508f1 0x136c69b44798756 0x2bfe57f881a8b6b) (w 0x2c2e40f8c4d1051 0x132a0fcc59303f1 0xb2400181f9017a 0x1c8c3c589bf0956)) (q (w 0xe740ec86910d12 0xf5c1ed820905d2 0x1a4c3888e3312c2 0xcbc07f86bd12ae) (w 0x2f61408e928007 0x24b2255c133100d 0x28ac159478b8bb2 0x89c41d42b38756))) (q (q (w 0x148c46f87fa9077 0x24b628685270a76 0x9ea626c2190ef9 0x39ac2f74c6d9c02) (w 0x354668485cb0be6 0x36563f180f11129 0x25443f88aa11149 0xcf445e4d999252)) (q (w 0x13a469b4da18fb2 0x371611780309b47 0x20d2173c2e70171 0xb2c4454dc995fe) (w 0x234419789488597 0xcbc62f4ddf913e 0x38061c78a849bff 0x22fa70cc20504f9))))) (q (q (q (q (w 0x38d652b87fb0742 0x390e3f885d51295 0x9fa31ac2a10c69 0x24453f4d899b12) (w 0x148c24e85249c8b 0x27261c789c8893b 0x11b40f5842f1695 0x11946438271182e)) (q (w 0x2ba44eb8bb30b92 0x9e2725c8cd1186 0x16c45a5821f0b6e 0x1dca10fc767085e) (w 0x35744bc424b8496 0x170a5a5c43f04f3 0x73201dc5bb0076 0x11ac2368439081a))) (q (q (w 0x55401c81ce839b 0xb044a741cf9346 0x396e1b88373071e 0x20ba6f2cde5129d) (w 0x14fa733c89d01fe 0x6c01e44b98972 0x924344411b8236 0xf5c105866f1772)) (q (w 0x8fc0e4453f87b2 0x39ae1b7836d00a6 0xfe44e080050391 0x20d2002c2ef0afe) (w 0x12b2177c7d1067a 0x358c58443f98846 0x10f621e8d2c895b 0xcf440f8b7b0fe5)))) (q (q (q (w 0x27c24e0c81f0fa2 0x17a459b4d2d850e 0x192c1ea859b0502 0x17a64fc8b1e87ab) (w 0x2cde1cc8e250faa 0x1f42647c2c1191d 0x206c6e483330376 0x171454b4e6d906a)) (q (w 0x2a5e2fa85f30b36 0x149c54b82a512f1 0x2a8c41a882f106e 0x20cc41688231402) (w 0x206c41a87d10666 0x35fe6bf881e9ce7 0x17644184e7f8fe6 0xccc73f8e731d07))) (q (q (w 0x20dc5ed85270fa2 0x28045518835105e 0x206c419882d1046 0x39b40dd8d7e9ce7) (w 0x1fcc41b85271ce6 0x208c5008aa317b6 0x4a26bfc833105a 0x16c4111805d0216)) (q (w 0x12fc4f882810bea 0x101c192840b16fa 0x1c6c4b889c107aa 0x1ea43d280e11062) (w 0xe8456985dd0bb2 0x2a8c6bf801b103e 0x2d0c4138527106a 0x2f6c3f98a01106e))))))) (q (q (q (w 0x20bc419882d1046 0x12f4572840a80bb 0x42e416882317c6 0x20b427a887d0b5d) (w 0x18ec02e43d580ba 0x9e613c882e90fb 0xf24e0cd3901c1 0x2cdc2408ae58c72)) (q (w 0x17b46404b37903a 0x2b9c2568d3f0062 0x3844da8c7d1a72 0x208c5ed8b430bba) (w 0x1744178be3105a 0x38141ea810b10fa 0x21f440d8b3706d2 0x209c293883300ba))) (w 0x1fcc50088371686 0x176416882317b6 0x10b8c6e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2305129234462068463936532177906919928093667177734814818333),(2,427414095124480329959403410438135742824488),(3,14794586003383372562438),(6,1026919682631073927),(9,8412526041763293757582),(11,100614307520609),(13,1581239),(19,103375185313602399407587400),(24,819751900950118568),(25,14564114486),(29,124258371403944),(30,14362787926),(31,940929337986776363627123548186),(32,5517469059042582719095983793340422),(34,128103306305670),(35,11843327642267988451354),(42,450406147259170843),(44,8744549410244383588488),(46,8929237563101039280158),(47,564557181948514960797456326795),(48,1117024661265236065),(50,648574425796845615),(52,124259512303790),(55,9187505471138766872729),(62,1187979),(68,1302667),(78,85837127663791151585116177),(80,2398342468350616248334),(81,65288783350142316842197135),(82,132506990485649),(83,8855202854738076377137),(86,86448526675474818955157523),(89,2332729673507802052770283804704802),(92,282270278373146871828672757766),(93,2028471242300489109506482273075206),(94,96218407903247),(104,139104932995288),(106,14362001455),(107,16175096008),(112,1425454),(131,7932973744041330139274),(132,788217356300263559),(133,9187491980132973002782),(136,15033172015),(141,14362820694),(142,963870386017198219),(143,7896026205551691227270),(152,136905372827849),(159,122407096840672632358789126),(161,1825580289944514897476308764278790),(163,130872714015405558066536474),(173,136355548954727),(177,878304192523108507),(179,15532703502249109282872),(180,14765744323),(182,981886983952621703),(185,132502896590993),(194,13288988817),(200,1080966727188471920),(227,10847144907794660253702),(228,30225064158939170161885194),(229,203417369329699),(230,5239393281474302771287),(231,60150959396328725181218954),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(236,14905419600110310195234),(237,873793445264703622),(238,873797843311214726),(243,16107962464),(245,9335174030110702010562),(250,1116992771199459367),(252,12027750053606685204486),(254,96768768680071),(255,824256599686324359),(257,132506990493897),(258,100066833784966),(264,117570471193471488694116358),(268,139102986346675),(271,614091105863390068435219505294),(274,7416487435123968778406),(276,1342097980676988938),(277,1342104577746755594),(284,8929066404871970963595),(285,837765199746654346),(291,136905372541104),(293,33853944681724795848818722),(296,2398346976348290105366),(301,96217066496030),(303,10588723865274370351130),(304,3288653839),(316,1017924579010789406),(324,1080969473349263407),(325,37783211917454912755327005),(327,16616688732437931716369072554770653190),(329,7932924206644854997131),(331,2271877479334687806636249575604240),(335,9298239983722609852550),(345,9334921798841533825192),(346,14698274955),(348,5239285192883954139162),(351,117570471175457090184601610),(355,11289920813158069854226),(356,11289920815357093109778),(357,9150449853955188408377),(358,9150566945894354174049),(361,120960977551507),(363,8855419042361449373723),(364,1441218405574606903),(365,1094477525197996179),(366,299616552599018869327990562838),(367,14020088509750865256508),(368,1089971177462849682),(369,1089973376486105234),(371,282270278373169389826809610246),(375,9150296712868308394014),(376,517249969341432039186687935647780430217282),(386,9150593984536695742522),(392,1139547611231649980),(397,3579078226249758760989),(398,102816283836462),(399,1414224295265525810),(400,9150566911255912357917),(418,544997683224911928),(421,9150666047630171045977),(422,981871590654828571),(423,96720817879233314876301360),(425,8929093428119875035250),(426,75264044855604722401665196),(428,13288857646),(429,1049438780548047018),(431,27506272499037494252396573),(433,12550758446),(435,1116994424628682904),(442,851278747542053002),(443,139104395731119),(465,2515266397298923014271456770277404),(467,132504104698025),(472,7896057746692873887830),(476,16107700288),(477,132504641658989),(478,6899911046515867771027),(481,503638508511097501600358499547805483597858),(483,7416487435122425118868),(484,122406174417886809864421391),(485,34760011924705551143452694),(494,139104932995265),(495,9298167937122211668057),(497,76473708761178723988340930),(506,963870386419859479),(507,123314123386405015691821122),(508,386577386038335462755241217985166960730138),(509,14794739153262386675778),(510,1753293),(514,1090001416650145997),(515,136355616891085),(520,23757373539),(524,117661301801154),(534,68312426362018359441178758),(536,824256599484973113),(539,8560262138233877758119),(541,2804242894467625213962),(542,75264524628598618926416066),(544,1089995369336193229),(548,2398342468351354445850),(555,2767164743340240486406),(559,8892393559568301957176),(560,111611974123661),(561,124257364730029),(562,16980517033),(569,124259512213643),(572,9335151513209727836338),(579,132506990272657),(580,2434136767347830231678982132613144),(581,788217355763269766),(583,1933451),(588,4611951758295274070038),(589,4612208486566060318776),(590,8929210537655118545042),(591,133055739748507),(594,16617236399593237087901235419493253126),(595,856689871660317657048476237834),(597,8264843959346414444571),(599,8928940288138948984946),(603,2040035),(604,72846340947973834647601346),(605,1139543211641364637),(608,13557440685),(614,8412728727938801524930),(615,3247018808625449869326),(616,14698602650),(623,15101296729),(629,16980516913),(630,76472860116370793707528386),(631,64684873982270451391561862),(632,8412692696941886718105),(633,76473524118078357757075626),(636,9187505488733100589209),(637,3481903),(639,76473487341701395385958553),(640,2535548817783202240660741470543901),(642,3210102802481504575502),(644,8929215044004330766538),(645,616567892931491473280401424568),(651,1139516821147566234),(652,96768768532615),(654,2066283061724846432270),(656,8892393617297763688592),(671,7870515857365382719099762832277538),(672,616567287988934789903635005634),(675,9335079443522806939842),(676,8412710713539151020189),(677,986406529451647123),(678,1135039062661112010),(685,9335079443521531822237),(686,1139540462862213293),(687,1135030266232520905),(688,10201473048),(689,1654919),(690,1794246),(698,96218408804491),(699,1859799),(701,206716307021912),(709,4612208495362153349176),(721,13282160193960348811304),(725,139104060121269),(726,136355549880488),(727,14564376778),(728,136355079848104),(730,4464634536726975143992),(736,284752808613717738307371589654),(739,1639371844329504812),(743,16980222122),(746,15201202550773226414105),(747,1135039063399170220),(751,1414215499172503594),(756,12802558334100885135386),(768,16643981425),(779,4612208489316584456252),(780,9298276025712023183453),(783,36272091640008663909163026),(784,1020159311048953521966351392824),(785,65288783413194361027068039),(787,1139544312227045589),(789,10552519497145680912406),(790,58639802121807689665331338),(791,14697603155),(792,8265123232005697019962),(793,1135026963334570077),(794,8892357563211104788655),(809,2398324453952576544793),(811,76472048338016765945921694),(813,11806790008317904691256),(814,136355549880497),(815,13288988831),(818,12766061192959392145434),(824,2535600811265774694448609651712017),(825,846779546028187787),(827,12618117929806504124441),(832,14351864145614343323654),(833,16107913306),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(837,2312442300355490579888528234397714),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3449143),(842,1008893737302753326),(843,3514655),(844,3547451),(845,37782916774058281973399612),(847,3481873),(852,3449113),(853,3514649),(854,3547417),(855,34712057819312087065511462699363766470859855093794),(857,3416349),(858,3514653),(859,3547421),(860,3547447),(864,9150593972441799458873),(865,3547423),(866,14499591230488700059682),(867,5276061572045281157142),(868,14794739135668052885538),(869,132504775688363),(870,12987070842172886155325),(871,4612122915974116999197),(872,14352026281799475060742),(873,14462706746241732370438),(874,3350823),(875,3187043),(876,3187015),(879,3350827),(880,3383599),(881,3383607),(882,80274080784430),(883,11585253399457786454071),(884,3219763),(885,3252531),(887,10588822942266880737311),(888,96218677297287),(889,102816082411559),(891,2066283061724846407694),(893,11585118278274758623261),(894,1026944424662982859),(896,3350841),(897,1067470772854341803),(898,3416379),(901,76169411027718040785748122),(902,14630469679),(903,80273610948675),(907,2398328957551734112270),(909,3547457),(910,10551929455767118389273),(911,3689727158897085054986),(912,14647165200672710262850),(913,3318087),(914,131951865159708),(915,14942313105852063088706),(916,108863530852523),(917,16107405340),(918,1400971),(920,1288077325875011598),(921,284755831075894770665110487071),(922,96768768655495),(923,66196141802114400809312278),(924,80273610948710),(925,188022327369750),(926,467997858884264306003884032134),(928,14362976450),(929,136904298954967),(931,96768164479022),(932,1089951383434608754),(933,2842945),(934,2842911),(936,3514715),(939,1080944184179867760),(943,1288077325875011610),(944,9150670553429560754391),(946,1116972981198831736),(947,136355079839911),(953,33853944681719847509622818),(954,1819515829424324652),(956,284752808613717738307371589657),(957,96768433111086),(958,1026919683100868776),(959,3383667),(960,3416435),(961,3449203),(965,1876081),(966,1441187618846343197),(969,130307229155533),(970,132505983885488),(973,2454431560583041301546289728946210),(974,238048629981232),(976,2515308503280075497729613917339700),(977,3394610782210705539086),(981,10588976081698453446681),(984,14698594509),(985,9150548933144977547322),(989,131951194357894),(990,1121499673859096746),(991,1085473625686343726),(993,1135039062661095571),(1001,810742502202212376),(1002,12765561280206010277917),(1008,1441187618577784849),(1018,10551947485560401289245),(1019,3579082731499056414794),(1024,8855401009271242760281),(1025,37783396443450692887576605),(1028,8892357570357997478059),(1035,12482723887),(1036,869298644481982494),(1052,37782510941183410327478320),(1053,15167217707),(1055,819735405792378934),(1057,837749804301860922),(1059,864771402066083904),(1060,1017924578943811722),(1061,123617277192009961460531234),(1062,1089987120515678387),(1063,873801694353686574),(1065,68312352435422231428055196),(1067,1008886590141939808),(1069,1163339),(1071,37782916774058281436413978),(1073,4612172457219889520669),(1075,792356585627828945952193339446),(1077,1135006073687965820),(1079,129755929501835),(1080,37783396492987538466078749),(1082,8855279415932480438384),(1083,9335137987018219708587),(1084,68311208714765065155330182),(1085,13490045063),(1087,4612122915974116933661),(1088,1116998272919207993),(1089,8412728728488423030978),(1091,6899902034916351762566),(1092,102816284008602),(1097,6899902034916955766923),(1110,129755929518255),(1114,837768498281513018),(1133,6899902034917492572214),(1135,707150362641645626),(1149,2312442301262406305528384630046738),(1152,100067303481398),(1157,36574286124867380446683161),(1160,136355617013960),(1167,1080980472493310064),(1174,542278794823679445675146977338),(1176,108863329386635),(1182,7121285487298574753916),(1193,9335169527061703041229),(1194,1966254),(1195,3383583),(1196,2629919),(1197,1139543212044009646),(1198,76473708765689471380701358),(1199,1117015863091576921),(1200,11437373169657520209951),(1201,2398346971400487780369),(1202,15168037003),(1203,9150666047626010296409),(1204,1288079525166702614),(1205,1288140550209757215),(1206,13557424273),(1207,12765583798203610259485),(1208,3449209),(1209,3088705),(1210,819751350858670214),(1211,8264979067335235330075),(1212,1425511),(1213,34760196396652087829258262),(1214,37783396443450693089165368),(1215,7707939644315490162489976549113916),(1216,981886980193509403),(1217,2892063),(1218,103366643826861),(1219,70427898814747242390536340),(1220,3383611),(1221,9298140883638609731611),(1222,131951059845217),(1223,1080950781651984414),(1224,139104462651506),(1225,3209985700644520189978),(1226,4464634531777360625712),(1227,14765744338),(1228,1933507),(1229,960738189015586725194300145681),(1230,13557260427),(1231,14020088505352482938909),(1232,13288743047),(1233,102816082608270),(1234,73148129640476875603099762),(1235,8412701696994047139994),(1236,8855419025868775497821),(1237,175929444278328),(1238,1364638519540310030),(1239,10551947485560669921311),(1240,8855301932278463569979),(1241,824254949747802259),(1243,13288857745),(1244,96218677321867),(1245,1288079525166702606),(1246,8965991420966902775942),(1247,3186995),(1248,68312352435422230622732334),(1249,12765561280206010277919),(1250,11437526296992653131814),(1251,15385147571205372076092),(1252,4612172457769041354800),(1253,1288059732078305294),(1254,139104596893867),(1255,2629947),(1256,4611978784842518511658),(1257,8412557569709665673355),(1258,8154325639884241059904),(1259,16980517096),(1260,139104396001482),(1261,2398346971950243561486),(1262,869297544769192109),(1263,16912449583),(1264,37783396492990289057349692),(1265,1139540460647653546),(1266,9597493345),(1267,3121439),(1268,3514721),(1269,2892097),(1270,19647110851797799667941390),(1271,37783211944481458322112560),(1272,37783396492986988710199325),(1273,58034269161203918065491990),(1274,3383643),(1275,1094478076094881962),(1276,2842939),(1277,2580767),(1278,136905372278929),(1279,1134987379708313724),(1280,9335079445721964413122),(1281,4464634531777360658488),(1282,117661167534155),(1283,2398324453952576495638),(1284,2398324453952106733582),(1285,1292563883072208918),(1286,16980418780),(1287,3449175),(1288,1292580927314640918),(1289,3247018808625449877526),(1290,3383639),(1291,309521584070549423609117614102),(1292,842268248410013742),(1293,14315123814493300736017),(1294,9150593984536427307062),(1295,3416445),(1296,7018340193067207576197054755061791),(1297,842269348726972551),(1298,96768768688287),(1299,14315123807345938333762),(1300,1139516821147631770),(1301,16980418748),(1302,102816082632846),(1303,3579082729848245289008),(1304,864778549428609088),(1305,102816149790886),(1306,842269348257251467),(1307,129755929600175),(1308,96217939001494),(1309,1085473625686343855),(1310,2580791),(1311,3416411),(1312,5821678026451759021184166929186847),(1313,16241279023),(1314,14430052494),(1315,12765664863547799822362),(1316,9298028305192797995054),(1317,117661167575174),(1318,9335142504910088929394),(1319,14698619081),(1320,1966275),(1321,981847947531182163),(1322,1089990963436904531),(1323,1134992872366907451),(1324,837755299443515453),(1325,8929061886975671803965),(1326,16712040618),(1327,132502896615590),(1328,2398328957551734079502),(1329,3394610782212584628246),(1330,842269899086880907),(1331,16107651130),(1332,87421510402193),(1333,837756402579324955),(1334,58639839069354975732777094),(1335,4612095886679368613917),(1336,2398324455051618361358),(1337,1135030266030686301),(1338,16174096433),(1339,1441187618644942865),(1340,544759813427198308464242081834),(1341,16174678125),(1342,623979813995205886171513348118),(1343,14429569159),(1344,7084382987553988771984),(1345,195),(1346,2398346975798534291481),(1347,4612208486566060326968),(1348,68916852360296740290715791),(1349,102816485335194),(1350,131949046661206),(1351,7651246166),(1352,10134601863),(1353,102816753819802),(1354,1094495119531794579),(1355,72844274448711835198390328),(1356,1585333595798208599),(1357,13557293102),(1358,2028404384168011861222355525255174),(1359,13872496542212319518776),(1360,13872496542762679066649),(1361,9298275992726473170974),(1362,16175169585),(1363,1711436585461579836),(1364,16710942806),(1365,8053899350),(1366,8855446079355061403737),(1367,96723363809152957745594416),(1368,8053997654),(1369,7651115062),(1370,828762947891413043),(1371,1049431081818857606),(1372,37783396492986989851140125),(1373,132506721984687),(1374,11208343687),(1375,13651153631026661179442),(1376,37783175050993312446734358),(1377,4464580488031405129753),(1378,11745443975),(1379,76170591763467142023053466),(1380,9298167939323516395550),(1381,1116976274834137143),(1382,1445688469694529562),(1383,76171218835662161023672476),(1384,62476231120297846563851675032787419202),(1385,14020088512500852293692),(1386,13557424287),(1387,16242204871),(1388,3121467),(1389,14020088509751603503133),(1390,15167873163),(1391,14698463374),(1392,1794190),(1393,15167774859),(1394,16711598166),(1395,129757540212911),(1396,139104396001450),(1397,1666466560019808306),(1398,96216797241383),(1399,111062486999175),(1400,4868318081494279149040043335278614),(1401,102816149790862),(1402,139102985822269),(1403,34758831188952601950732314),(1404,106112603701272),(1405,7896044216647773003834),(1406,1080987066475610142),(1407,7084369466306188484638),(1408,16710811702),(1409,7895909108658951888924),(1410,1116999922856960055),(1411,13651108582383788974135),(1412,9187564015185411948574),(1413,4543735167950094162212434165039134),(1414,8892123369431062618246),(1415,14430060745),(1416,16912449649),(1417,37783174906860530037088278),(1418,68916704763853643288092819),(1419,18136064199188363872485390),(1420,103915594293390),(1421,96218677321870),(1422,26296202859679910470082577),(1423,11585073225236054728730),(1424,37782916774041236120223758),(1425,1026938377013362882),(1426,1085468127255675049),(1427,1090003058870198289),(1428,96218878623886),(1429,14698438810),(1430,213860112490506),(1431,139103322202328),(1432,12618090910408166268950),(1433,1693481561116835896),(1434,1139544860908855483),(1436,1080959577744744497),(1437,11437526317883373985814),(1438,8707854100274663620672),(1439,91819892490375),(1440,1094495120404332698),(1441,8412728729038447247554),(1442,7084252354570109820987),(1443,12618090910408166268998),(1444,8855301946026721869968),(1445,124258572787815),(1446,15100256345),(1447,8412728726839155589314),(1448,9187505493132019597506),(1449,86447494099215538185011214),(1450,13872496542762007986201),(1451,132506319282349),(1452,13872964974300141355064),(1453,309519770017737215012013072406),(1454,869297544030929050),(1455,9335137994166119268546),(1456,1026919682631098536),(1457,4464548965583463874585),(1458,131953677172822),(1459,6715398548333900587023),(1460,123615100291544634567647238),(1461,648580475593957425),(1462,157786428899416),(1463,1288077324264357913),(1464,3394610777814538117142),(1465,173175161962510),(1466,10552375365460568563734),(1467,1292566082363932698),(1468,460561452940104994336547504170),(1469,1441220604597829661),(1470,8412728726838417309849),(1471,12987070844371909402653),(1472,134702725243050),(1473,1288061931101593622),(1474,3579060201952221806617),(1475,12765709902292852490266),(1476,1269899),(1477,29319845736440269612998687),(1478,3579082731499056414746),(1479,1562812850090295378),(1480,8892393559566422908984),(1481,139103389311181),(1482,16980394189),(1483,68915671633577930871070874),(1484,1292563883072307222),(1485,2066283061724846440470),(1486,1414228693312036906),(1487,11437445235497895346198),(1488,65289853400927223210492040),(1489,3247018815222519611406),(1490,3247018808627060531226),(1491,27808651491859996669722653),(1492,1085463728604979342),(1493,34760233285634986286137366),(1494,2066283055127776673814),(1495,11437499272096353927190),(1496,12765561280205473407007),(1497,16980517040),(1498,87421510402187),(1499,1441220608355999797),(1500,14020966716625669070901),(1501,4611978784841981575194),(1502,37783396492985339442855992),(1503,3514711),(1504,16174891181),(1505,1008927827197239452),(1506,12617969311017995788313),(1507,1139547061341454524),(1508,4612208495364301086808),(1509,4462635249165255837419295248351370),(1510,1950127362490695709),(1511,29319808829440772280672285),(1512,122407096840658888262115334),(1513,819754099772031030),(1514,207262304403512),(1515,4464580488581832212536),(1516,869297544366366874),(1517,8412728729037172129949),(1518,14698619093),(1519,1418702609883824188),(1520,1121523865061097589),(1521,1982691),(1522,12618009843414642122777),(1523,981886983818403975),(1524,10551947485558790660121),(1525,8412728726288393060509),(1526,940939013525403965817992208413),(1527,596720045558748568961329627162),(1528,16913399932),(1529,1139540462862344379),(1530,103366643802266),(1531,2398342472748662759446),(1532,11807033199947460124720),(1533,1292583676697788442),(1534,1441187618846318617),(1535,14020610960294868123708),(1536,120960977551387),(1537,34758794281953104282992662),(1538,1139544860908806301),(1539,564566551012904980684949651611),(1540,1135039062661095628),(1541,12618009843415447429145),(1542,1085476923818508455),(1543,4464503924087350042638),(1544,13873000948669119651865),(1545,33853944717761840547381292),(1546,13651113095330674655303),(1547,16175087821),(1548,14765744282),(1549,7626953570371634206016490371997718),(1550,4381495706021261461097490666356870),(1551,122105197422654854925770786),(1552,8043618171438351753274),(1553,4021727996733640753158),(1554,11584893080700599877643),(1555,12765709898993713274909),(1556,139104395952309),(1557,9335169527061367455956),(1558,13872496542763148582935),(1559,3039579),(1560,27808651550416138681237526),(1561,10551947467966604615705),(1562,12618469225971206258775),(1563,9335169527061367455961),(1564,851283146058317978),(1565,3394610777812659052558),(1566,132506990485703),(1567,132506721984657),(1568,819708464468508697),(1569,132506319544525),(1570,102816485294234),(1571,139104395796679),(1572,73450656103665879947215002),(1573,1089970077414260850),(1574,9335079442970366541992),(1575,1974477),(1576,1089975025887764626),(1577,1026938377012887687),(1578,8929066404872709161106),(1579,1085463728806281351),(1580,132506990616777),(1581,1139543211641364653),(1582,9150404794861318774800),(1583,1441220604597854264),(1584,100067303571598),(1585,1139543212044017839),(1586,111063963394187),(1587,13651153631026661310546),(1588,64383048328715367900954771),(1589,819751350858530950),(1590,9298240001316742316174),(1591,1589839395187032124),(1592,1139544862318362829),(1593,16175136973),(1594,16107618358),(1595,1441220604597854256),(1596,3357703786016605945871),(1597,8929070911221921120426),(1599,7707625169460437396075983185444930),(1600,75264561540101164989128888),(1601,188030850195478),(1602,1139516266358054976),(1603,7084346957107501006992),(1604,1022419930287661190),(1605,100617059295383),(1606,96721223748140282277273656),(1607,37783396492986988307603485),(1608,1433739),(1609,960671696029296940649682370594),(1610,1860098252708995154),(1611,1288059732078313497),(1612,120410079993883),(1613,12214255663),(1614,1139544862318100653),(1615,1085473625619234989),(1616,309521584070553912365539541018),(1617,128106662256808),(1618,1860037229746405402),(1619,72846488039973085749190712),(1620,34760011924705550136500246),(1621,103366643761299),(1622,9298140884736309698590),(1623,1094495670428688586),(1624,1851531),(1625,869296444452053046),(1626,1292583676697722906),(1627,921139219441970303187357958226),(1628,517286689366230118061172669833153459150879),(1629,65289890366482862352572564),(1630,132504104607790),(1631,1585335794821455960),(1632,1288079523287638030),(1633,175934544551984),(1634,11584825526706189361181),(1635,14429593735),(1636,1103514961828012178),(1637,64684246675850311099629582),(1638,2398346977998698528794),(1639,8264825944946160115767),(1640,9298023808193931870364),(1641,309519770017737200168606097422),(1642,67707778714526292569571424),(1643,873796744135131270),(1644,7158124910807975280774),(1645,13087662239),(1646,118209245339783),(1647,72846045570359781437407376),(1648,1441187618846277661),(1649,9298239962829606625341),(1650,15168397482),(1651,111829918476942290041921591),(1652,136905372328105),(1653,11409399883),(1654,11437499272096421175334),(1655,8855419025868774957083),(1656,564566551271195428713596698780),(1657,1966219),(1658,14020088512500852424796),(1659,109413622153383),(1660,11584821018158558404634),(1661,1008906378531954727),(1662,1008893737973841936),(1663,15638012046),(1664,8043496572600890507354),(1665,128107467563142),(1666,103366643605651),(1667,119311374540934),(1668,15168282794),(1669,12617969311018801094687),(1670,8855274911783164182555),(1671,1585335794821431325),(1672,9335142475223409205418),(1673,36573585126071831024336951),(1674,3209985700644520189966),(1675,837755300987322429),(1676,76170628652458287556034715),(1677,11031450212346624032774),(1678,8929021365024385925136),(1679,139104395952316),(1680,8412584591307564245134),(1681,13490315399),(1682,14698274961),(1683,61357597441320861768589334),(1684,981870487519322139),(1685,986395533261389980),(1686,309521584070549411513885761553),(1687,76473487166040116714340466),(1688,11621863147636018077725),(1689,864790096045736000),(1690,4543646026293627706599692049244219),(1691,4464634536726975152184),(1692,68312352435422231763599516),(1693,986399381686542483),(1694,1085497267870949576),(1695,102816753819818),(1696,101716571013289),(1697,139104395583661),(1698,139103389049005),(1699,139103388950701),(1700,842269349196808334),(1701,9150566928848098377817),(1702,8264979100320718872634),(1703,4612095881731566329887),(1704,1085492869690138804),(1705,37782289463144991978414094),(1706,16644964472),(1707,7158178974346951868550),(1708,87421510402183),(1709,13490069639),(1710,124258371461295),(1711,1135028616763613340),(1712,103366643802259),(1713,8892141388779454971934),(1714,132506319184045),(1715,1139516821147680944),(1716,1139547610761617589),(1717,1139507473217880092),(1718,8117274542246028476477),(1719,14362951880),(1720,73146838206245638688153714),(1721,139104597450940),(1722,139104060145757),(1723,9150422813659485626426),(1724,74959009283906837427200087),(1725,1008923974476701785),(1726,1117015863091470423),(1728,5829855740962542395422),(1729,1117015867252736089),(1730,8929233021562488823895),(1731,842273747377438855),(1732,7158142941151282643090),(1733,58639839069350577686372486),(1734,896308694488260742),(1735,76473598022154291630325941),(1736,114852565094406981922816029),(1737,74960522106096258035064984),(1738,8043600154838469697559),(1739,12765583798204147130397),(1740,931007081019835655304376189044),(1741,9150449852302700060736),(1742,842273747444818089),(1743,8043744286519219970071),(1744,9150422813657874776121),(1745,4464634536726974890009),(1746,869281595943796752),(1747,1468229559589068806),(1748,68915671624570731549229210),(1749,37783396492990288788676637),(1750,13490184327),(1751,58639654547857848767987850),(1752,7932964730244871307328),(1753,9335169527061702738093),(1754,11745288327),(1755,12765664862997775466522),(1756,1135039062660710570),(1757,9187577554574280925337),(1758,6789226075725204021383),(1759,1116991675178483832),(1760,846818694760842776950768074774),(1761,846824135148410040490903928854),(1762,819751900950143144),(1763,1794183),(1764,9150449851754554531870),(1765,8043492070650799120522),(1766,1085473625417834557),(1767,1139544860908789941),(1768,66800641758581733673123996),(1769,132503030800430),(1770,1292583126337929242),(1771,981871590655615111),(1772,13651113095330339184727),(1773,132506990420157),(1774,124806650757288),(1775,9150666030035837517881),(1776,9298249016208954138736),(1777,9150566931049000927325),(1778,9298249004116675018845),(1779,9150404784419448447030),(1780,20771215915288153484462613428554760226),(1781,1017933925195325608),(1782,1103507265045233832),(1783,873801694353686703),(1784,16242278570),(1785,1085463728873414798),(1786,1597610),(1787,93469629595694),(1788,7084369463005371957271),(1789,1414190210337841178),(1790,14698594504),(1791,11806479223652350386231),(1792,37781330205429360616488985),(1793,132506721984681),(1794,16107421726),(1795,11437499272096421175318),(1796,1012665177679242374300435759121),(1797,6863008500583537827867),(1798,8264983604474263158880),(1799,10603585566),(1800,981870484633411611),(1801,10552519497145680912398),(1802,3039519),(1803,1974501),(1804,6715407572583236878470),(1805,96768767647783),(1806,8265105217604838694970),(1807,963853886832238615),(1808,16643981359),(1809,98967590600806),(1810,711654509138894875),(1811,3357676757270472679438),(1812,7896044219949998620695),(1813,14698561690),(1814,5608057922228349820951),(1815,1094476967924981783),(1816,139103322177693),(1817,11437373169657520111647),(1818,1135009371148263485),(1819,1445703312832978970),(1820,1441187618913443865),(1821,2398328957001978265617),(1822,1288055334031802385),(1823,113643491624268673533354039),(1824,123315045737123898500644930),(1825,1020138760306157779444352876609),(1826,14429839495),(1827,86444690144583331139248159),(1828,6973711525362110013470),(1829,9335137993064929427520),(1830,12766061180315008196639),(1831,1794063),(1832,74960116241692341310070841),(1833,96768768688267),(1834,14765744275),(1835,963853891262005337),(1836,100617126535303),(1837,777502515926371432365142917146),(1838,139104395698349),(1839,12886327360),(1840,16174915754),(1841,12885426223),(1842,1026919682966642856),(1843,819742000445841431),(1844,7651336278),(1845,6368924221690545833409223779008552),(1846,9150598470542257758238),(1847,16174669997),(1848,15638159561),(1850,1085467577566945414),(1851,1085467577566945423),(1852,1085467577567010986),(1853,68006689561807807870107704),(1854,1288061931101593614),(1856,896316393150300302),(1857,131951999377438),(1858,96217938968603),(1860,36573585121568230725640221),(1861,14698274975),(1862,986403780672331923),(1864,981883686357368922),(1867,9150422813660022513722),(1868,1139540460714565787),(1871,9298275989428407902297),(1872,9298275991627162722397),(1873,9298122867041077305433),(1874,684603224963620951),(1877,1540309143792574486),(1878,8043649714780571410522),(1879,9298140900131283918875),(1880,34759975017706603835285526),(1885,12281905238),(1886,1966127),(1887,1103514962096447634),(1888,8855504605810728960144),(1889,10200932376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c42985b704f1 0x267c337881d070e 0x1fcc41b8b430a4e 0x42c48885c517b6) (w 0x9e641688231402 0x214c40f83e11cf1 0x39b411a8b7b01ae 0x2f6c3f988371686)) (q (w 0x38431f87a90e36 0x42c41782790bba 0x17441688231402 0xdc406b883a80bb) (w 0x20741cc8e2510c6 0x9e43d4869900ba 0x2d0c41389110b8a 0x28045ed87f3106e))) (q (q (w 0x176085882d1046 0x48c26540d79c0a 0x35aa085c481168e 0x1e341408a590bb2) (w 0x2daa13cc3db07ae 0x1c9452c43d58bb2 0x247a1f0ca67071a 0x15542a88a010f16)) (q (w 0x4bc65a44ad94a2 0x202c48187e917d2 0x2fa22a8c82f1226 0x24543f58a210e9a) (w 0x1764418880d120a 0x10e420981a70aa2 0x2144b681b908da 0x25542a185590a4e)))) (q (q (q (w 0xf844cd4725895a 0x1a040c883b91292 0x1cc44f81bb0c76 0x6243af87eb0046) (w 0x1c6c3618b6f0316 0x15646778a210ea6 0x10543dd80a90a86 0x1c943e389551922)) (q (w 0x24bc2568413120a 0x732416c85d11d6 0x18fc4a4894709c2 0x9e453341cd8c76) (w 0x31ac44f8235065a 0x10540d483b9039a 0x12b448a883108ce 0x150c2ac852712aa))) (q (q (w 0x20ee6238a0084f3 0xfc413c88539c2e 0x20ea13cc7530e36 0x20ee1f887eb0fce) (w 0x22e243ec3f110a5 0x144c4ba8133046a 0x119c20a8279039a 0x203448a882d1062)) (q (w 0x149c43e8955095a 0x73621c85430ab2 0x9e641681a31061 0xfc40e6883b10a6) (w 0x9e441d41cd8872 0xf8213cc87d0872 0x1c6c1ec83871ac2 0x4bc1ea85130ea6))))) (q (q (q (q (w 0x68c0dd882f0772 0x1764489880b0fd2 0x150c2ac852704f2 0x1eec39289550872) (w 0x21f42568415088e 0xcb41de88da84f3 0xf641ed83e1064a 0x18b453343bd92aa)) (q (w 0x144c09581331472 0xf541de871113ea 0x202c2a881a90772 0x1eec4aa85d91226) (w 0x73448243bd8242 0x104c20a8279077a 0x12b4392844708ce 0x1564293843910fa))) (q (q (w 0xa0e6c3f10a86 0x6ec1dc8ddf0f1a 0x227c5d284e11076 0x251c31b863f1292) (w 0x12044b88a0f0e22 0x33043d186bd12ae 0x2454482883119de 0x198c406892f10ba)) (q (w 0x10342a185590a4e 0x24c03884130836 0x12b44aa81cd08d6 0xf541978a608007) (w 0x2e9472b81bb0772 0x18fc4a1889d1cce 0x4bc3d18a550c6e 0x244c4058903105e)))) (q (q (q (w 0x1c404980030bb2 0x12b4392846b0826 0x150c2ac852712aa 0xe43e81cd081a) (w 0x36cc64e860515d1 0x6a41588c8704aa 0x7362328bb30cbe 0x244c4058c3b105d)) (q (w 0x229c5b889d484f3 0x144a1dec52713b6 0x207c09983d90e96 0xef441387f3103a) (w 0x19e4094838701d2 0x18142d589e301be 0x37740df8be303aa 0x9c414d82a515d2))) (q (q (w 0x9e42ee80e10122 0x10d414080a5039a 0x1c45008b5f03d6 0x11942e48439088e) (w 0x385c54189d71766 0x15ac331846908da 0x150c2aa85590a4e 0x290466040a58006)) (q (w 0x176440689151062 0x150c2ac852704f2 0x11a421c89550cbe 0x294001846d00e2) (w 0x4bc71287fa8007 0x7365fa80e0814b 0x29670880a5115d 0x2df213ccbfb0311)))))) (q (q (q (q (q (w 0x17521dec033160a 0x2bd467343e189c2 0x10d63c08705163e 0x12b63f1832d118d) (w 0x3822a8ce0b1129 0x13843e84555945a 0x31cc5a74725906a 0xbfe17f8dce905b)) (q (w 0xf641eb83f90add 0x255c35987110eb2 0x37d241dc38d0d76 0x21f632d8853846a) (w 0x13f627e85031645 0x20a2281c2470815 0x75246dc8971326 0x2f8c2b1860b1d1a))) (q (q (w 0x25b62218c910b86 0x102a276c4ed0ae5 0x229a4bacbdd149e 0xc5c379c0710de6) (w 0x1b0c35c89cb12d2 0x1e642f386509337 0x235444688811336 0x26d62ed80e10fb6)) (q (w 0x19444da8c8511ad 0x266c3b18799197e 0x3c444088d509d2 0x50a4cdc7db111a) (w 0xc5c7038025009a 0x1ae44e58189015a 0x19343cc86c30d5a 0x275c46b86131a1e)))) (q (q (q (w 0x3c427488451182 0xc5c70386f2936b 0x3c436186b91396 0x1ee416986e48de7) (w 0x234423b844315c2 0x1944293859b136a 0x1bcc3b187990ade 0x13a412e899b118e)) (q (w 0x1f6c440888d11aa 0x275c2f388d08dcb 0x1944309859b11ae 0x1bce27487991542) (w 0x1e44cdc4270949 0x49c0928317004a 0x1ab435c89cb0312 0x15bc22986f30d86))) (q (q (w 0x13a442288c11196 0x9ac18b46f381e2 0x1d8c36186b91396 0x3c437280e10de6) (w 0x220444688d50fb6 0x1bce2bb85c28dcb 0x17cc4dac27101c1 0xdc2500c5b70bba)) (q (w 0x11941584a2197be 0x55c7154a419766 0x382518ca31092e 0x233c2ee8a4f8122) (w 0x16c0a6884695eb 0x26f64de8888960b 0x2c1657a8b051c55 0x211c591c08b12f1))))) (q (q (q (q (w 0x2c1657a8b05092e 0x2c8c42384971c55 0xfc46b4b2395ea 0x2a6426a88d501a2) (w 0xeec4cf403f8ade 0x23244ea85651686 0x287c3ac83b9007e 0x39f435d89570e0a)) (q (w 0x229c22189970a4e 0x16c423849702be 0x2c143fe8b230256 0x2bd446188cd00e2) (w 0x233c518881f0a1a 0xfc31e88c4807f 0x16e1d289f6807f 0x339a1ddc223156d))) (q (q (w 0x2684423450d8c26 0x2ea407049a18036 0xe446783b90bba 0x6c42380811342) (w 0x275609e85149343 0x28c621c89f78902 0x207c55bc1171ab1 0x2c1600d812b027a)) (q (w 0x2342591cb871679 0x32fc23b88d71c96 0x137459189f50eb2 0x6740bd87db1192) (w 0x28e40b5819702f2 0x16e421c87b9022e 0x2c1410086f10b6e 0x211c4538443118e)))) (q (q (q (w 0xd1c73244778036 0xadc08781ff0646 0x1a645b783730fb6 0x89c00d88cd0d86) (w 0x120431f88d283ff 0x207c0ff87530a2a 0x110c4638b0508ee 0x24413e88a70872)) (q (w 0x6c42382010de2 0x6c2b1884683ff 0x6c72f41ff83fe 0x361a0ffc1ff068f) (w 0x211c1a384778122 0x6c46289a103fe 0x25141d0880a83ff 0x1bc65068c4c868f))) (q (q (w 0x148400685b71a7d 0x148620a846916ae 0x6c290863b0b61 0x8842c1863f17c6) (w 0x148431d85ac8a43 0x7f44aa42218442 0x7f631d85ad0cba 0x243c4998dd911fd)) (q (w 0x1312290c57f0af2 0x6bc40545ad89b6 0x303c4f8865d8fd2 0x29544a28287108f) (w 0x1f1448989411286 0x23c06a85dd105e 0x6c520846d00e2 0x371c0fe8b570c76))))))) (q (q (q (q (q (q (w 0x2f8c004800b03fe 0x231623b80e10c7e 0x14b440584bb1289 0x136c05985270a5e) (w 0x21644a089431242 0x177425dc91311ce 0x18fc6e381fd0c76 0x354462847701c2)) (q (w 0x2512462c47701c2 0x250c40588cd9a5a 0x17743e289131282 0x2adc0a4837b15d2) (w 0x371c004800b03fe 0x11dc070863f17c6 0x211e03b884691ff 0x295425d8945050e))) (q (q (w 0x1f1448989411286 0x2f1a4d0c5dd105e 0xdd60048ae906ea 0x23fc1ba89a101a9) (w 0x105401c80370646 0x18ec23b80e1118a 0x2400581ff03fa 0x88431f8be31b8e)) (q (w 0x7f623b8954806f 0x20c2110c02f1521 0x240a1bac7c700ee 0x105631f85dd0976) (w 0x29544a28847105d 0x244c48189411286 0x18fc2ee84150f8a 0x84c232832311fe)))) (q (q (q (w 0x95c54082b10c76 0x8842fa85ef0502 0x2c0ff801b01c2 0x7f401b8dc70012) (w 0x26dc707403788ee 0x12045a38677081a 0x7f450a85d483fb 0x360c38680d51486)) (q (w 0x7fc7618dc7006e 0x36a206ac0090016 0x1645ab85b7055a 0x244401681b31bae) (w 0x69c43d846d1c2e 0xdc0408dc70ac6 0x7f406a8e2083fb 0x18fc5f180e112aa))) (q (q (w 0x3846e3841481ab 0x255401b80d50372 0x3541008a2281ab 0x1faa01bc63b006e) (w 0x35641882d716de 0x7f662f895912d1 0x1fc441b8eaf16dd 0x20bc6a789128427)) (q (w 0x2f9a158c9df055b 0x18fc171441595be 0x111c43742e38646 0x3240628e2a88ef) (w 0x2404588868977 0x22246688bf48e1b 0x21be0f08b48908f 0x221e20680710a09))))) (q (q (q (q (w 0xac10b80170409 0x285438d8620918b 0x118c6dc46218e8a 0x4543b24463846a) (w 0x27ac62f48ff8232 0x274c1198c389343 0x22b411d49b79b16 0x10fc2e58bc10be6)) (q (w 0x3c44b4423b9cc2 0x27ae752892093a7 0x4640ca819b17cd 0x31b402d8be2941b) (w 0x8d457982a51a42 0x25f6274897c9447 0x225c3f28ac3124d 0x62403a821094ab))) (q (q (w 0x2ff41474a81831a 0x2340438748851f 0x22165218884956f 0x245a521c15514d1) (w 0xccc5cc4a6995c2 0x1fb2582c0f1192e 0x23c5064b23835e 0x27e04f8126941b)) (q (w 0x26962218dc71349 0x2cde2218b0f1685 0x17245d9855d1481 0x290472e8db28abb) (w 0x2cf611a89909483 0x251c5a4c5d91281 0x357432b8c7a96d7 0x337a5ccc01b046a)))) (q (q (q (w 0x276a5e0c27d1752 0x367446980710502 0xe1c02f801b145a 0x24d45fa888918aa) (w 0x2214119801101d2 0x18c56b8c6480bf 0xf64469423395ba 0xd401789a295af)) (q (w 0x335c0628888805f 0x221401788f10e92 0x26dc02f8832806b 0x221401788f1126a) (w 0x221401a8233006a 0xd61998316805f 0x251c02fc6cb08d5 0x2504442827b0bb2))) (q (q (w 0x245c6f28e4c818b 0x1c44570846b13ea 0x251c15288d307b2 0xe6444289410bb2) (w 0x253c40788330502 0x3792062c8bb018a 0x2a9c119c527134a 0x1b7c3bb46cb929e)) (q (w 0x1ac2e3c2290b8e 0x5dc33782430092 0x1f2436582330dbf 0x1acc12e80850116) (w 0x1aec3828371143e 0x221473e8399025a 0x20cc4a7880f00e2 0x3792062c8bb018a)))))) (q (q (q (q (q (w 0x1b7a365c8851d16 0x1c4c3bbc6b3143e 0x89c13d828107b2 0x1ad404e49a584ba) (w 0x26941b884490e12 0x17a04ec8850732 0x22140498df3054e 0x11260998a6880bf)) (q (w 0x1b2c02f87c9013a 0x24c4a788bb101e 0x17e4a38885018a 0x27613e8c0d08d9) (w 0x17c469801b054a 0x251c06288850126 0xa041528ad680bf 0x245c2f288628d97))) (q (q (w 0x24c235843915c2 0x26964a7880f110a 0x90c024806b0875 0x28fc0bb83710a26) (w 0x17a035c6b30e0a 0x17e06288bb134a 0x39aa062c4e11789 0x1d8c1468699000a)) (q (w 0x1f24492856f145e 0x191c3f681ab035e 0x24cc19e833b065e 0xb1a002c88504ba) (w 0x274409a821101f6 0x37ec12289bf1502 0x304c51387c91066 0x179422a81ab032e)))) (q (q (q (w 0x2d8c2b787ed0846 0x255c49988ef10c2 0x1c644f487111312 0x393c48b424398be) (w 0x10ee07889d3031a 0x4f448b85451831 0x1b6a4d2c8bb0256 0x8a405a82c70dd6)) (q (w 0x37ec0c58189009e 0x10ec4d2837106de 0x6bc0ce87ed1066 0x255c4c48243124a) (w 0x18740028c5f0e22 0x22ec442825d0c36 0x346a002c05f129e 0xdbc6fd8229016a))) (q (q (w 0x18ec450424386e2 0x19bc002843b929a 0x2e02002c94f0cda 0x2cf41e7461b846a) (w 0x22140f081df078a 0xebc69743c582f2 0x245c6f2885e8dd7 0x2b9c2e2894f0886)) (q (w 0x22145f18d5d0872 0x1bac0bc83870256 0x2af43a443c5878a 0x26960bc8e9890bf) (w 0x249455084e90d99 0xd4c4a687ed036a 0x6c51d88a106aa 0xe3c1cc88d3101e))))) (q (q (q (q (w 0x25c43ac8371070e 0x1aec35e89570e0a 0x17a1a9c885126a 0x62c41946cd836a) (w 0x26de44280710126 0x2a9e33183690d99 0x8c03980eb1539 0x62c0c48bfd051a)) (q (w 0x6cc41987ed0f92 0x218402f819d035e 0x82c1b4893311de 0x262434b871107ae) (w 0x2eec1c783710e12 0x2a763318aa711a6 0x2a9e1528b271a39 0xf4454e8925110a))) (q (q (w 0x2cf60ef8dc495af 0x1fb25b1c01b110a 0x66c0d68833192e 0xda402f8b6306a6) (w 0x2b5c00d88a10cc6 0x2b5e2ec894686a7 0x251a1a9c94106a6 0x9243b94b638bd6)) (q (w 0x19bc5eec44b178b 0x82c5c3852d1772 0x2d8c2f08a6907ae 0x1d44388879f136e) (w 0xdc438489890d2e 0xd4c4698bbb071e 0xd4e4308a9d124a 0x2ecc365c6cb1109)))) (q (q (q (w 0x253c1b889890e22 0x1ca44c849b786a6 0x24d4614855b187a 0xa8414d8c4b11e2) (w 0x296c394c5c9110a 0x26dc5d982a511a6 0xd4c4a78369110a 0x26de19e894c86a7)) (q (w 0x35c25b1c35316d5 0x2a9c469435186a2 0x2a7445d4aa7910a 0x2a764428227046a) (w 0x22ea5efc38f129d 0x2214478865b18be 0x10ea5fdc32f17d3 0x5a21dc32b0676))) (q (q (w 0xeac6f74bfd8402 0x105c048846e981b 0x296c1ec4c198886 0x25bc3a9871b154e) (w 0x2b5421c8443122e 0x5bc1b48281110a 0x31dc3a58b86954f 0x30e44c8894e9873)) (q (w 0x30e40cd88d29873 0x2b5421c8443122e 0x2a9c4078281110a 0x2fd261ccb63044e) (w 0x188a61dc3ad0292 0x71443f89a309aa 0xbe44a78749156e 0x15ac1be8d731956)))))))) (q (q (q (q (q (q (q (w 0x186c469802f146a 0x30ec40782351a7e 0xf144234623910a 0x312c61d86230dd6) (w 0xa94150829b054e 0x188e5b58281110a 0x20e44a78729164d 0x6640cd87c911a6)) (q (w 0x38ac2248917101e 0x4ac14088850126 0x361431188bb1872 0x3240818115120e) (w 0x4ac4428a390ad6 0x1bae31188bb1872 0x22ec0cb8aa7101d 0x36d43a4487f8c46))) (q (q (w 0x234c50381ed0aea 0x1124450880f0336 0x3a443f87ed1916 0x4ac3758ab7032a) (w 0xa0431188bb1872 0x1aac04f4575910a 0x241c18b8d850df2 0x228408a8a07065a)) (q (w 0x3a428c8c8b0e92 0x9f40f687ed0ad6 0x15d451282370126 0x4ac5b14519910a) (w 0x289411a88bb044e 0x14644694623910a 0x28e40cc819b0f92 0x14662ba88850c46)))) (q (q (q (w 0x1464407844916c5 0x289411382351176 0x14662ba88850126 0xbe442802f1471) (w 0x2adc3a48abd04f9 0x2214532802f02aa 0x89c5b1402f8aea 0x15d401788bb144a)) (q (w 0x12ba017c12b110a 0x22145128a39046e 0xbe01785190aea 0x89c48b813d16c5) (w 0x20cc442827b15c2 0x39dc57944af805e 0x280473c45199466 0x100428186428aeb))) (q (q (w 0x203c48b89a709a2 0x89c5b1812d027a 0x22ec25785750b86 0x20cc44289350a32) (w 0x251c6278be3005e 0x12be47889410bb2 0x18ec72c80171299 0x12be44284af0c47)) (q (w 0x170a311c6231109 0xd4c113827b0aea 0x221431185191176 0x251c5f184af0256) (w 0x37a2257c9410bb2 0x149c614894f0876 0x312c49988ef10c2 0x234c1ed829b0542))))) (q (q (q (q (w 0x11d43658281054a 0x12bc44282a70f92 0x234c21d83da8aeb 0x12bc1408885054a) (w 0xbc432386688c47 0x296a178c93311de 0x1ca42e486790c36 0x92c178894f0dd7)) (q (w 0x11c42ba856f0c46 0x1b2c1ed838708ea 0x255c50f87110eb2 0x20cc430818b0d76) (w 0x234c2f08281005e 0xb9415387c9054a 0x221414d82a11896 0x1bac469424b895e))) (q (q (w 0xa6c1508c4b054a 0xbc61c384af110a 0x19cc0a5885f1345 0xe8445d880f17ea) (w 0xe1c178894f18ee 0xa9446982810d96 0xd022bac4af110a 0xafc4d18129118a)) (q (w 0x1a2445d80e30dfe 0xe7c1c7880f0d92 0x24cc47788610742 0xb940178833110a) (w 0xd063f680e9064a 0x32ac094802b0e91 0x22141d680e30ce6 0xbc2b581c28c47)))) (q (q (q (w 0x12bc44282a7054a 0x8d431189a28ce7 0x191c30f4623910a 0x19ac18580b50952) (w 0x22ec121836f0cde 0x21841a086730c46 0xa94469825d11de 0x1d414d82a11896)) (q (w 0x262419284d500e6 0x1fb40748713143e 0x1c444ab81890246 0x221415387c90aea) (w 0x20cc1258071095e 0x1ca40e14123805e 0xa942b58123129e 0x12bc44282a7005e))) (q (q (w 0x221415288d30876 0x26445ef4123895e 0x1b6c34380b506de 0x21845b182270452) (w 0x2624442825d11de 0xbc41989570312 0x15ac31181c28453 0x38c09441c3805e)) (q (w 0xc1c635802b0ce6 0x2d400386ed058e 0x89c1c5827f06de 0x70c45d8b630452) (w 0x312c17288ef10c2 0x1d4038829b0542 0xa9c3e4824b00e6 0x624074898909aa)))))) (q (q (q (q (q (w 0x48c1ed871112ae 0xa0444282a511a6 0x1e0178833095e 0x1fb46c280f11565) (w 0x255c0c4856b000e 0x234c09183db0e22 0x12bc1408885054a 0x2532003c02f1066)) (q (w 0x3c427488a10692 0x286a03ac02f1066 0x22844a682bf09c6 0x1d43f6835106ae) (w 0x1c444ab8189000e 0x23bc430812307b6 0xa9446982811266 0x1cc14d82a11896))) (q (q (w 0x221415387c90496 0x1e0178833095e 0x15d203accbf14d1 0x1d603a87630e36) (w 0x30a41788527145d 0x1c40038075129e 0xa6c4698c4b0496 0xa0444282a50542)) (q (w 0x1302003cb6b095e 0x22ec09e89170886 0x20cc442825517ea 0x1c09584af005e) (w 0x2b84138896c80eb 0x2d609e880f122e 0x20cc0c182810142 0xa944698007005e)))) (q (q (q (w 0x12bc4428b49128e 0x48c54588ba8247 0x2d244a382a11896 0x1c09584af110a) (w 0x1b1c469412380ea 0xbdc625829d145a 0x8d45fa8385070e 0xa040178833110a)) (q (w 0x1d4003812b095e 0x4b405a40758246 0x20cc44280751176 0x1e00384af005e) (w 0xbe35e8a0f1d55 0x89c138844906a5 0x171a03ac8bb110a 0x144c1228057089e))) (q (q (w 0x31dc38889f51392 0x275c1388cfe816b 0x2fd2091cbb315d2 0x8d4366418382f6) (w 0xa945d985f506b6 0x1c4928307110a 0x70e4a085d9128e 0x4f468184d1122d)) (q (w 0x158c13888330bea 0x16dc234846b15aa 0x25042ec8947110a 0x1c4928a9d0256) (w 0x19645f54229929e 0x11b44078c3d043e 0x17bc456827100ea 0x23c449a82290be6))))) (q (q (q (q (w 0x251c0038925110a 0x1d645d89410bb2 0x8ca10fc5ed06b5 0x22c4198a091646) (w 0xa044e480710126 0x2214183821f0bea 0x17644a38007124a 0x1d46f885c51282)) (q (w 0x22ec0e188d3129e 0xc1c442807518c2 0x1c442938ca480eb 0x25343218bfb0ec2) (w 0x34fc622850b0256 0x245c1508c4b0c36 0x87c21c84430a32 0x8d45738d5d16ae))) (q (q (w 0x23c449a894f00ea 0x251c1838be3110a 0x1c49289410bb2 0x293203ac1c311a6) (w 0x1d40018d471852 0x249444285d9128e 0x1d65f18941000e 0x1724091863b1221)) (q (w 0x17543f6412397c6 0x23c449a84d516fa 0x6c4698007124a 0x22120e1c0751142) (w 0x2b5c03a88a10246 0x13d41fe42299282 0x2494478893516a2 0x10144bf4233800e)))) (q (q (q (w 0x6bc2e2880f0742 0xffc3f6891109ee 0x234c3cf81c30baa 0x253c03a88a10036) (w 0x24945b584d50452 0x70e119894d000e 0x67451c81cf00bd 0x3cc419865f0126)) (q (w 0x19442c784c901d2 0xcf45f4871512e2 0xff46488b7d0fda 0x70c50a8761120e) (w 0x24d45b58233129a 0x1c492888511e2 0x228400d88d31282 0x1354114894f00ea))) (q (q (w 0x70e00389250ae2 0xe3c40781831175 0x234c44283870742 0x253c03a88a10036) (w 0x24940e185730452 0x140c4db4183800e 0x24d40d785530fda 0x253c4698be911e2)) (q (w 0x60c36587950452 0x15cc03a88a10036 0x8ce00389250386 0x17c42383c51bdd) (w 0x1b2c2f985cd0466 0x1d4450801b11e2 0x17e0c188850452 0x19bc2e28ae70009))))))) (q (q (q (q (q (q (w 0x60c02f8713143e 0x249444285730a4e 0x6c4698be3000e 0x8a44a780751142) (w 0x164a08ad70386 0x1ff2003c47b181d 0x101c3b0405f8266 0x1d42ec87ea80eb)) (q (w 0x1f7c5a784f50fd2 0x4cc5f740758fce 0x60e1c7853510c6 0x1f6c3d4871b17f1) (w 0x171414082a50cd2 0x1457385190c26 0x15cc31e85770a4e 0x1d432085dd01c2))) (q (q (w 0x70e3f887ef0fd2 0x6d43ed88810935 0x149c3f18c8f0f9e 0x1f7c3f38573166e) (w 0x143eb87ef00ea 0x70c3ec87f10c7a 0x8a631e80048387 0x1fbc3f881c30c26)) (q (w 0x15ca0e1c6390c82 0x1d40e182338006 0x1d42b087ea80eb 0x70e726846a80eb) (w 0x289a121c9a301c1 0x12125c5290a56 0x18a423c42c78c6e 0x2e5c10a837b0566)))) (q (q (q (w 0x193a10ac3ab1456 0x2eb435e859312e2 0x18444118187174a 0x11e4038819311d2) (w 0xc9410a837b04fa 0x3c00a8d7911ea 0x1f7c07a80190c6e 0xeac1f28663127a)) (q (w 0x6c6068891007a 0x16c3be400f8256 0x96a00ac37d1a82 0x28a403882b70a3a) (w 0x5410a800f04fa 0x28ac331893d0fbe 0x641d583e5064a 0x3e606801b1122))) (q (q (w 0x4ac15b89931045 0xd9c624837d0342 0x224419281df045a 0x303431b800f0036) (w 0x28ac00d803d07ca 0x8d402d400f8756 0x3c14e82990566 0x64c0e7846c801f)) (q (w 0xeac5fa8add1732 0x3442007c00f17c6 0x364a00ac01b0462 0x6c4e6824f0c4a) (w 0x3b046c941878756 0xeac00d8bf30622 0x3744279421583be 0xdf40de821502f6))))) (q (q (q (q (w 0x3c1d5818716ba 0xd9c64f4215802a 0x6c0dd821507ba 0x8b63038678842b) (w 0x20d210ac1a90429 0x236c2da88a31326 0x93e5b3818a8463 0x263c3cc89930d86)) (q (w 0x136c293864d18b6 0x2612118c8db0462 0xeac01e8231056e 0x6dc0d08215001e) (w 0x8c600d835d064a 0x225c3e08b1d1051 0xadc5f985270b6a 0x4ac28b8a2904a6))) (q (q (w 0x38410a803d0462 0xc940db81a1001e 0x264c12742318036 0x2a643b186c3131e) (w 0xadc5ae812b11b6 0x327423c89cd0a4e 0xf41188611166a 0x6c10a80150756)) (q (w 0xc940db81a1001e 0x1a4c0fa8e32842b 0x3fc03b818d0d7a 0x85445188350f96) (w 0x38401e832506ba 0x6dc0d0800f0036 0x359c12b822c842b 0xeac10a89dd045b)))) (q (q (q (w 0x8b41be4215802a 0xeac00a8215030e 0x79431b8364830f 0x5410a818703be) (w 0xf744aa40158036 0x3c4aa4187801e 0x18a41688478801f 0x1fac07a889e83bf)) (q (w 0x77c1d382b283cb 0x541d5801b0c86 0x1cda007c187001e 0x34ec24e40158886) (w 0x2b84413418782ba 0x1f9407a8dc283bf 0x7944d48af0842b 0x181c664422d9246))) (q (q (w 0x3c403a40cb8196 0x10a127c3f50463 0x134c09483c7005a 0x94e2c38dec805b) (w 0x95e21a852714c5 0xa761c882bd06dd 0x387a159c2f507c9 0x2cc401e42318462)) (q (w 0x2b8215ec4d509ea 0x12178cce504e2 0x330c65542f58c0a 0x17644a482a511aa) (w 0xa040c589570e22 0xc2e13f827700e2 0x254421c8de30a25 0xc4648c8ae91aba)))))) (q (q (q (q (q (w 0xc445f1863f1ce9 0x9cc0c586bb147e 0xc42139c83500e2 0x23545f183d90e96) (w 0x9ec00d863f0502 0xe1c0ad827318d6 0x20d4185800b1956 0x5540af814b0256)) (q (w 0x2b143b2415b9286 0x63441a42739712 0x3552185c0710126 0x13c2188c2770542) (w 0x24243f781291696 0x23d449c80ff01e2 0x1a5c18540c38186 0x335c06183190df2))) (q (q (w 0x350447a8385056e 0x85c0f68093106a 0x56c16d8be31286 0x26e458d80910eca) (w 0x30e18881fb1146 0xb546df82550061 0x56c6558385188a 0x2440ed415b8186)) (q (w 0x36fc12a8b191ca6 0x30c47a8c450702 0x56c13940c382b6 0x56e11a80c38186) (w 0x38212ac2db0009 0xe3c1b7427399d2 0xc9c73542d5827a 0xdca16dc20b0582)))) (q (q (q (w 0x360441a430b947a 0xd0624980048623 0x121a4c63f0009 0x18a400242d185a2) (w 0xd4e307800486a3 0x121b2c6090009 0x183400243678c16 0xb862fb82e086f7)) (q (w 0x190a1c8c4970009 0x2d0400243a78bee 0xf1e2fb8be2878b 0x30aa1fec6270009) (w 0x17dc28444058bee 0x10d654a8004880f 0x150221dc5f7186d 0x17dc24f44498bee))) (q (q (w 0x124e2fb8de088f3 0x1224bc5f71901 0x17dc63d449b9c5e 0x11062fb8440893f) (w 0x12257c5f712b9 0x17dc62844c1995e 0x13d62fb895289e7 0x315211cc5f70471)) (q (w 0x17dc27f45098bee 0x12762fb849c89ff 0x12285c5f71cb5 0xfc002405b80b6) (w 0x14662fb8a40807f 0x12290c5f70a41 0x17dc75f4005937a 0x15862fb884c8a83))))) (q (q (q (q (w 0x61a091c5f70245 0x17dc10a41878bee 0x15c662e87b8842b 0x102a2bac9b11171) (w 0xec21f891f0f16 0xc8619089268077 0x55466e81590915 0x15de66e848a82b3)) (q (w 0x28e22c3c32f10e1 0x5642bb8593822a 0x28d404388928aef 0x5660ac85770526) (w 0x31aa149cd310df5 0x15de0048087046e 0x15bc14081470ec5 0x1b8c7034147945e))) (q (q (w 0x174c6c745c78e22 0x17360f4867d0cf6 0x174e48684db1231 0x17b61b68ad90cd5) (w 0x8c22fbc3251b99 0x12043d546058376 0x11e4114460796de 0x12cc203460989a6)) (q (w 0x10e44b744078a3e 0xd8617e83608967 0x21b228fc2a7048d 0x182e44e8bf50bba) (w 0x1c4403889f50385 0x182c44588671aa6 0x22540ce817d1036 0x15142a988a51a32)))) (q (q (q (w 0xcc29385590aae 0x15ca0e1c881111a 0x6d40e145578066 0x17144e441c38aae) (w 0x4c444585578502 0x21b40e18bf5048e 0x2f6c0bd817d0bba 0x38c445285730a4e)) (q (w 0x226c0da81af111a 0x31d444e80331122 0x22c416585b48387 0x30f42b2460b917a) (w 0x38745e7881c8c1b 0xf43fd88af1162 0x11c3c6460f860e 0x188e6b280e08c3f))) (q (q (w 0x243202fc05f118d 0x4cc48c44ab8956 0xcbc5ea864a8c4b 0x189631288108c4f) (w 0xcb406c8b2d0d41 0x12c17680b108fe 0x1f54289878d08a2 0x1d44388817702ea)) (q (w 0xdbc38489890d6a 0x12e1608133071a 0x3352058c19b1061 0x54441f40d9822a) (w 0xc6c4064151829a 0x17a46cb42ed9172 0x203444f85750637 0x15bc10a44519172))))))))) (q (q (q (q (q (q (q (q (w 0x302a10acbbf13d2 0x186449345e98902 0x18de4298dee8c53 0x18f671a8b4511ad) (w 0x100c2c085ef0075 0x23942c285830812 0x35ba01dc1e903c6 0x2b9c07041e38872)) (q (w 0x100e3718cec83d3 0x102619784db0689 0x58e0b1854502d1 0x1ce22c0c13d1ba9) (w 0x25a22c1c5dd088e 0x74467245818b02 0xf7c4a8458583aa 0x18f471a88a687bf))) (q (q (w 0x18fe01d8bea8c7b 0x102a321c03b1aa1 0xec278440b8076 0x151e01d854689e3) (w 0x2c52323c03b1511 0xec5a8464f8076 0x1a1e01d8b7c8ce7 0x34f2006c03b0019)) (q (w 0xec5af46c78076 0x152601d85488d93 0x112227cc03b09f1 0xec2ad44498076) (w 0x1b2e01d877c8ab7 0x301a366c03b19e1 0xec5b046db8076 0x1bb601d89a68dd7)))) (q (q (q (w 0x13321f1c03b07c5 0xec3b044cd8076 0x1bf601d86fc8dff 0x2022394c03b1685) (w 0xec5ed47498076 0x1be01d806e8e97 0xd52009c03b0025 0xec73243558076)) (q (w 0x7ae01d81ea8ec3 0x13fa3bec03b18a5 0xec21e44ff8076 0x140e01d8502887b) (w 0x13f225cc03b0971 0xec41644fd8076 0xef601d83bc8f17 0x288a31ac03b0c69))) (q (q (w 0xec4ba47958076 0xee01d88828f57 0x2fda01ac0f50069 0x266c09347c981fe) (w 0x382229c453024a 0xe6403547d59c1e 0x19823f3c535069a 0x319a3f6cb811a7e)) (q (w 0x272404c3ed07de 0x20b6152880f8126 0x1f72419c0710139 0x17f40d786671c72) (w 0x1c6c3c087ff11c2 0x1d1439f85350a5a 0xfa407f873b1862 0x199e1f683ef07d6))))) (q (q (q (q (w 0x65c58f838d0ffd 0x20843ee8a390256 0x1cec07480ff01ea 0x1e1c3c28699177e) (w 0xfb41f782c10c06 0xdae1b589608e77 0x13ae19784eb07b5 0x211e1f683ef160d)) (q (w 0x21361f683eb13a9 0x110c4cb8b0f0a91 0xf6c46043418682 0x166c2fa8281054a) (w 0x285438d878f0ca2 0xfa426d84c50e8a 0x28541f0454987da 0x6a43ee88c1018a))) (q (q (w 0x23cc2a488e10346 0x2372429c3e9058e 0x268c57088a9135e 0xfb41f4850500e2) (w 0x1b0c35c8e3303da 0x208407f8c830e8a 0x214e11488d910a6 0x23643ee812b0c8d)) (q (w 0x89c07f80f106e6 0x1c3c56a85c31042 0x11cc2218ae11b8e 0x1454742882088e7) (w 0x3a423988dd109a 0x1ae434c87511c0e 0xb0442387870f0a 0x214c1e383ed07d6)))) (q (q (q (w 0x197c67b89a288e7 0x1dfc40446478126 0x323431c871111e6 0x197e1f3866711b2) (w 0x23dc32f86471041 0xa9446082a118c6 0xf1c573821f0bea 0x11cc454823510a6)) (q (w 0x110c46e465f860e 0x11cc4548d5d0cbe 0x21ca239c853078e 0x239c239865f8bba) (w 0x1c3e2ee88e688e7 0x211e11a83071cf1 0x2224410866711bd 0x236424f83cf001a))) (q (q (w 0x1fb412982c70c8e 0xda418386610c72 0x39841f384f91182 0x2972129c8f7046a) (w 0x94a323c235043e 0x23cc3ee864703d6 0xa84460832f065a 0x3984423829b054a)) (q (w 0xf9c3878873046a 0x94e2398325060e 0x18e4163873b11b1 0x35ba1f3c2531152) (w 0xc42db85a50c72 0x33a415285f30bea 0x191c1f388c08c8f 0x39c446e43e7860e)))))) (q (q (q (q (q (w 0x1ffc5678a6f0b62 0xd6c47b81ad044e 0x23041528bb30bea 0xfac1f388f3065e) (w 0x22a42398325060e 0x191c460425384a6 0x1f74199832d11e6 0x197c239830704a6)) (q (w 0xfa42d6425391ce 0x176447343e787da 0x1f72129c25311d6 0xd2444743eb867a) (w 0x371c00b447384a6 0x94c320888e8b5b 0x197e1c68cc48c8f 0x18ec46c83e711e5))) (q (q (w 0x2384129888f0c82 0x2ff4218854887cf 0x190431d88d911e6 0x1cfc3c08603056e) (w 0x23841f683ef07ce 0x21cc2ec88eb08e6 0x94c44788e70bba 0x152408783ea87cf)) (q (w 0x18ec46c88f3002e 0x223c00d88c10c82 0x176447588e104a6 0xf9c47385dd10e6) (w 0xf6c05e818c87cf 0x21ca05ec71b0d86 0x48c44743eb8e1e 0x23ac1f5847304a6)))) (q (q (q (w 0x1ffa1f5c8e70bb2 0x149c0d7866d0742 0x135427085730fba 0x1dfc5df879f098a) (w 0x23dc30988090f0a 0xfa432388d907d6 0x223c00d88c107da 0x11cc47983e704a6)) (q (w 0x94e129888f0c76 0x1c441b683d9114d 0xf9e35d89570e0a 0x27fa1f4c1911171) (w 0x8121f5c119022a 0x4a1f6c9a3145a 0x8d45168d49188a 0xfbe0388a7e846b))) (q (q (w 0xf12218c08f14fd 0x123463444738886 0x46608c8d58891b 0xb9a262cb770311) (w 0x1cc418c8e33009a 0x94c36186b90ebe 0x152609e84c485cf 0x94c29585290f41)) (q (w 0x199e69187288c8f 0x227c4a48dff1171 0xb2387c94b11a2 0x27ac481402d88f6) (w 0x20bc280880a8e77 0x24844a2892b10b2 0x4ac11a450184a6 0x1e86398875f00e2))))) (q (q (q (q (w 0x252c4188ce31641 0x1fb622d87728fbb 0x1f743ffc1771772 0x287c3598ce310ba) (w 0x252c5bd820b0d76 0x255c3888aaf101a 0x9241e888310316 0x255c3888aaf0fba)) (q (w 0x92641883d10316 0x144126868d0ee9 0x19bc05b8023089e 0x624613851302ee) (w 0x255c4fa86b3143e 0x94c29a87110e26 0x144c05b8c228eeb 0x1ffa05bc535184e))) (q (q (w 0x1d4c4fa86b70f3e 0x115a05bc535016e 0x5dc0ba85130156 0x1ea43cf86b713ea) (w 0x2ae29a80b70cde 0x5dc5dc87ed0cdd 0x62435d86b3143e 0xa0c03d80790156)) (q (w 0x82c1408af301c2 0x1c43ba8b7b155e 0x252c67185350492 0x203441883d110ba) (w 0x15d45424079922a 0x20ec0c540ab91a2 0x11ac4918071016f 0x110c4cb85270006)))) (q (q (q (w 0x23441a483c70f86 0x4ac497885d0036 0x22e40ab8831019a 0x94c0a6880d02be) (w 0xdcc0388b728417 0x110c2e1822708d6 0xb040ab88310256 0x82c44f815f1172)) (q (w 0x1ddc35d4283878e 0x241407f875f098a 0x252c3e382290732 0x20c409585431a4a) (w 0x227c406815f1172 0x24fc2ee89550416 0xa0c06689970a4e 0xd2a105c157029a))) (q (q (w 0x1d642b782c70452 0x39f222bc92312ae 0x149c10584571c9e 0x20c40668283132e) (w 0x20340af88b902ae 0x259c69b40cd829a 0x38aa105c9491246 0x2a62141c391019a)) (q (w 0x1dc42d144579306 0x104e209864e8ee3 0x1e043018595127d 0xa0c39885050d76) (w 0x20c424a890508f6 0x393c06480cd1472 0x343405b89228eef 0x149c2a78543101a))))))) (q (q (q (q (q (q (w 0xf1c72a84430a9a 0x6c0c883e911a2 0x20c4141892f10ba 0x393c06480cd1472) (w 0xb043bb40b784a6 0x2dc44f82831172 0x255406780cd1112 0x2b844438564816f)) (q (w 0xcb40788b128507 0x33405b8e2a8a87 0x2e0c4fd865e816f 0x15362e3878c819b) (w 0x171e4aa81031471 0x1843bbc1a31245 0x1dda3eec00b0c76 0x171c0a280b71352))) (q (q (w 0x1fb624082928eef 0x22e448a804b0451 0x241444f880d016e 0x2c43a81a111a2) (w 0x1f742e381450eee 0x114624084508097 0xb1a053c227014d 0x15d4689894908a2)) (q (w 0x21d4095891511a2 0x12c44f80b70016 0x1ddc0d18923028a 0x12e0d085c70fba) (w 0x15d40998acd0f19 0x31ac1f682271172 0x23444a4833d0692 0x6740d482c7101a)))) (q (q (q (w 0x1fac05b89150016 0x25ba228c0930096 0x15bc3ac89f510b6 0xfb445c82c712ce) (w 0x26a440689230126 0x35b22e3c923122a 0x25241058a030a4e 0x11841a982c70c22)) (q (w 0xcb4400846b0b72 0x32405f80c7022a 0x66c0cc8a3911a2 0x31ac11785c7028a) (w 0x11444918349113e 0x1fac05b800b0126 0x26a42b740bf8096 0x2fe05f89548193))) (q (q (w 0x1c6c356809f07b5 0x2cc44688745065a 0x26cc074889f0336 0x1fac05b89151472) (w 0x32da04fc1450096 0x1c6c3c083db067a 0x104401387450e7e 0x1c9c36b86d90f12)) (q (w 0xa2412984751436 0x14a429680b111a2 0x3842ee80b30a56 0x24bc42e87c7013e) (w 0x200424087eb0302 0x245402580bf120a 0x9e0cc8253016e 0x248a04fc32d14ed))))) (q (q (q (q (w 0x290a013c027033a 0x26a44bd82ed01d2 0x12c0d38923155a 0x245405f89050902) (w 0x712058c027016e 0x2414556822d0036 0x2552105c04b016e 0x28e44aa422d8322)) (q (w 0xcb42a6422f8226 0xa240d488d08513 0x24c3164289913e 0xa2445c89551472) (w 0x4400c822f03ca 0x2034482804b0fd6 0x2fc01380b10416 0xc1c07a8288845f))) (q (q (w 0xf6405383708513 0x2552053c71b0d32 0x1d4c28a843915aa 0x6c4688575014e) (w 0x21d445c8289113e 0x2c4105822f0256 0x24142408027101a 0x1fac05b89150016)) (q (w 0x1904013c0bf0096 0xcb4099861e814f 0x674468880d0aea 0x2ce2058c8b90352) (w 0x20340a281991472 0x9c08a878d07b6 0x1fac053889f065a 0x15d458f420b8096)))) (q (q (q (w 0x255451c812b028a 0x234410587111312 0x2fc1b48027022a 0x322105c0a7113e) (w 0xdcc4b3870913d2 0x24c63582270c72 0x245440681331246 0x2c4105819b12aa)) (q (w 0x245400583690582 0x2fc02587eb016e 0x12e053889f004e 0x9e013815912a9) (w 0x9e013804b1171 0x12e16c89590e61 0x3802053c3ed12a9 0x12058c8b905ae))) (q (q (w 0x4400c800b0296 0x1fac1968e3b01c2 0x6cc3e381b511a2 0x6bc1a4889f0462) (w 0x2d62002c0271062 0x252405fc67b0c22 0xe1c163855912e2 0x274c542894b0d7a)) (q (w 0x1445c82d70162 0x23441a4889f065a 0x24540d781b50fd6 0x160138831016e) (w 0x252430381af0fd5 0x190448280050c76 0x2454013883105ae 0x382064c22d016e)))))) (q (q (q (q (q (w 0x1e840704133846a 0x2c41e3846282b3 0x38ec07080b70cc6 0x9c418889f065a) (w 0x52c1da8bf48163 0x22e416b8c028417 0x82c058894a845b 0x6cc3e38e3b01c2)) (q (w 0x6d4468832d045a 0x227c0d782310fd6 0x9c41880050192 0x2d345984005816e) (w 0x1aec51f8915148e 0x33bc0c486bd141e 0x9c41880b7000a 0xe5402b81c88163))) (q (q (w 0xa7458f833106e6 0x24bc45c822d0582 0x62435d8705101a 0xf1c6ae40c999de) (w 0x10e43a189490192 0x245413c85150a4e 0x33bc0c486bb147e 0x9c41880b7000a)) (q (w 0x32612e80b1120a 0x119c1d5864f037d 0x357469c8b4b010a 0x9c05b800b014e) (w 0x29e49f8307000a 0xccc6ef81bb0fd5 0xc1c1e380a7045a 0x241405b80271062)))) (q (q (q (w 0x1914064847b0162 0x32631c8948814f 0x29e0588905014e 0x82e21c85c5146d) (w 0x82c33484930191 0x14d45f685131172 0x203448a80a71296 0x1aec50f8a3f0e0a)) (q (w 0x2dc0028cef0312 0x2c448280271062 0x13dc2b940a792aa 0x3fc48282310006) (w 0x2c60138831014e 0x22e2064cc8f0191 0x24544a580c908c6 0x2c41e380ff120a))) (q (q (w 0x2dc002880d12aa 0x29e0138831014e 0x2c60538641113d 0xa2c249863b1291) (w 0x252c05889050902 0x2dc418880d122a 0x29c44f801b11a2 0x5da058c027000a)) (q (w 0x15d467080998132 0xdd4070819107d2 0x1adc3f581b90f8e 0x1e8c3a980f30e36) (w 0x20344188a4704f2 0x326240801b11a2 0x32429384ff0ae5 0x1467780a7113e))))) (q (q (q (q (w 0x3cc3f580b7122a 0x2c400c80271062 0x283c26f8b308163 0x149c05881890d7a) (w 0x20c467789150192 0x14053889f016e 0x29c44f8b65004e 0x1c443f0868a814f)) (q (w 0x9444ab82e9073a 0x3fc3fa87c91736 0x24bc42e889f1bbe 0x1f1c0dd834911a2) (w 0x13dc28389050372 0x203448a80a90ae6 0x9c418800519de 0x1c3a058c0a7016e))) (q (q (w 0xd2403c82490eea 0x245442e894b19c6 0x23444188cef101a 0x2c405b85270006) (w 0xb1c0028027014e 0xd203cc1bb014e 0x32606280b18b32 0x241449f82c71292)) (q (w 0x1af450786930452 0x245400d889f1866 0xcb432d40f38fd6 0x25541a4889f0156) (w 0xd22055c8d119de 0x1c440554191814e 0x64444f8c3312ae 0x1e407987eb122a)))) (q (q (q (w 0x6405b8831101a 0x160138005014e 0xd2c5e781ad1019 0x24540028923058e) (w 0x24141a4889f016e 0x191a00cc0271062 0x19342b78cbf05d6 0x255c20e89710eb2)) (q (w 0x1d7c5d289930d7a 0x227c4978ddf00f3 0xccc03c40ab9292 0xd2c05580190fd6) (w 0x24bc48282c71292 0x9c41880b7122a 0xd2444f80051246 0xbac21286468033))) (q (q (w 0x1934328856f197e 0x1af44ab89710eb2 0x62079c1891736 0x94c34640198452) (w 0x82e129868e8323 0xfea117c2530e41 0x94c393424984a6 0xa761298a268513)) (q (w 0x1a12174c2530d01 0x94c5e842ed84a6 0x2ce12980b286eb 0x2b421cac25316d1) (w 0x94c3cd439d84a6 0xfee1298c1287d3 0xf22228c2531c81 0x94c15f43c984a6)))))))) (q (q (q (q (q (q (w 0x8461298210857f 0x50a230c2530d5d 0x94c63f414384a6 0x2e612980b888eb) (w 0x129209fc253027d 0x94c244449384a6 0xfde12983f68913 0xfe2252c2531435)) (q (w 0x94c41d43f984a6 0xa3e129828e89ef 0x37a227fc2531501 0x94c125450784a6) (w 0x94e12984528497 0x1d5a229c9570315 0xec408d45b98116 0x2960c080a48763))) (q (q (w 0xc227ec63909f9 0x60412745c78c76 0x73e0e78234849f 0x1d7a10ac4c30429) (w 0x20d211ac0ff1422 0x32c230fcdc91616 0xf1c658462d86ce 0x14921e2c445078a)) (q (w 0xf14008849d0c5a 0x46222899d088a 0x7540088e550859 0x94a169c2d30022) (w 0xba414e43c58666 0xc5454f82c3053b 0x172c247823a8587 0x10b61978c1a8477)))) (q (q (q (w 0x2ad203fc07f1751 0x1c441eb836f064a 0x62c35d89570e0a 0xb8c10d801286df) (w 0x3494437421b84fa 0x2c4d18b290436 0x804048827d0036 0x2de42ec80d4888b)) (q (w 0x6e40d9863d07ce 0x69c140827f044e 0x2c594821b10de 0xc8c15b827d0036) (w 0x2444d186410236 0x1bc206ac4450402 0x78419180d50006 0x268c0058b290436))) (q (q (w 0xbfa06ac2010122 0xd3466643e78006 0x7fc53381b31c6a 0x111406a864107ce) (w 0x89c00d886f034e 0x86c13e828104fe 0x2444d180091652 0x244206ac00b0402)) (q (w 0x9fc235887b0b6e 0x80404880d50c76 0x16dc62c891081ab 0x35213ec573080e) (w 0x1faa06ac0911522 0xba441880ed032e 0x15d41c48689057e 0xf4442e892f1172))))) (q (q (q (q (w 0x11e02383d881db 0x9fe19680f10459 0x15d21f3c04f0391 0xf4413f87eb0356) (w 0x1d7c31c811a880f 0x101c58f87090d2e 0xc1c6ef82d71172 0xf5c14687c707a2)) (q (w 0x11c58f89890e22 0xafa203c2d71172 0x101c344829700e6 0xf5c132832b064e) (w 0x1a5c388818b0312 0x2c7c02387091312 0xb5c45c885d125e 0x1cc0d587c6880f))) (q (q (w 0x21740c58189057e 0x12402087c6888b 0x7240d58001009e 0x1b1434e87eb0bba) (w 0xdcc1e1885d125e 0x1afc38287810d3e 0xf4c34484450d76 0x2174497832b065e)) (q (w 0x9fc3f582d70582 0xf442ba838b0712 0x10645c8407071e 0x1261cb8dfb0cdd) (w 0x49c056801f0285 0x14ac24940ad809a 0x4942b78427003e 0x1be435589e9024e)))) (q (q (q (w 0x147418a8b9b009a 0x4ec129404d81e2 0x6244e5856f003e 0x1aac34b89e9024e) (w 0x17ec5c6401f81e2 0x924164813b0a56 0x1a8435189bf05d2 0x8405784b101b6)) (q (w 0xbac09381250856 0x109416180b8815f 0x15bc09d80250a56 0x255c3b181891396) (w 0xbac05786a70d5a 0x1be45508651062e 0x3c4026801f0f2e 0x110c169401f89d2))) (q (q (w 0x742057cdc7009b 0x27e452340db9506 0x58c595414386e2 0x5a42a78d2a82c7) (w 0xad4333875682d3 0x17fa0d5c00511da 0x2bb41b942498b1a 0xb045824253938a)) (q (w 0x2c7c4e782d8856b 0x271470d83728587 0x33b216bc6f90e12 0xa72175c2270616) (w 0x112c028847f09ce 0x62c5d88d970ade 0x14bc34b875113d2 0xc940f683128617)))))) (q (q (q (w 0xe1c11383e504ee 0x1be43848b1f06e6 0x242c3ec42778582 0x22fa1e1c8bd1d2e) (w 0x1096293852d1852 0x17321fcc6b507f1 0x229a222c3c10ab6 0x38aa247c8c7027a)) (q (w 0x382249c495029a 0xea431b44b199b6 0x14446178abe89d3 0x5ce0b980e08a3b) (w 0x382292c6410d81 0xa9c0704575810a 0x17361fd899e8b1b 0x1702316c6df06e1))) (q (q (w 0x15b62b6846d081a 0x11441fb841d0991 0x9418c45c18a72 0x3fc4ab86e30e62) (w 0x92c2c886d0804b 0x19442138021041e 0x1e3c09380351532 0x285435686b90eb2)) (w 0xccc07a80c50e8a 0xc6f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16980386013),(2,131956496031856),(3,7785070982491178999822),(6,98967590600839),(7,139102583791803),(8,1794187),(9,810744151738220686),(10,8080367511959618904086),(11,100614307520609),(12,1080944732324888602),(13,1581239),(15,164713282907300581937537245383196120678425),(18,15237402448291596328967),(19,131952066846832),(22,4381532844222440022505737640083539),(23,1292611164287197206),(24,819751900950118568),(25,14564114486),(26,11437526309087280939033),(27,117660295028871),(29,1013430876867494082),(30,14362787926),(31,986393881107906624),(32,4868318102952823195203302366568479),(34,128103306305670),(35,34759015660898587941142554),(36,114859537981668596111482906),(37,36573216069578322816000014),(38,14765744262),(42,450406147259170843),(44,8744549410244383588488),(45,869297544567799922),(46,8892344074953620176926),(47,8043645193032022056987),(48,1117024661265236065),(50,648574425796845615),(52,124259512303790),(53,8457992613195251348015912824553489),(55,1121498023584948377),(58,123709487775768),(60,164715609117155299606560010449384571658266),(62,1187979),(63,1085463728604979335),(68,1302667),(76,703177749821777113785271721999),(78,1085467577567010958),(79,11806208971389616201745),(80,2398342468350616248334),(81,65288783350142316842197135),(82,981886983817388059),(83,1080987615492989040),(85,2765619107595204950145381918234197714673066010),(86,26127463994133958726140578879988668452342176333839),(87,1802459),(88,93696215596118193891368985),(89,284757040223120367769810034722),(90,20771459291823392190458139155810836506),(91,131956093378672),(92,34456525915544701768908806),(93,2028471242300489109506482273075206),(94,130872677081342682534764566),(95,113648362109707314510372920),(97,1116995523670524024),(98,12618117929805699014681),(100,103374595103368679958962201),(101,134702389682331),(102,2398342469450127876118),(104,139104932995288),(106,123707340480647),(107,1013431425616298014),(108,8265109706363072757856),(109,94018043199622),(112,1425454),(118,326701979066793750471126912718056376582150),(121,164715609117155299606559870837244756705302),(131,7932973744041330139274),(132,788217356300263559),(133,103367400738063147178860569),(136,15033172015),(140,118208171556999),(141,14362820694),(142,963870386017198219),(143,7896026205551691227270),(145,1139543209158238323),(152,136905372827849),(153,102814673125422),(159,14942272559708702466054),(161,284754017687187867269845041178),(163,3549773284930045095105665733976090),(168,8080493645739030790198),(172,10552379831124628979743),(173,136351992635512),(177,1013430325769355422),(179,15532703502249109282872),(180,1139531115335729310),(182,981886983952621703),(185,132502560841774),(193,72842392727668087547453469),(194,13288988817),(195,66196584740194986375766131),(200,1823976541990764550),(213,8855450586807476281456),(225,123707273224246),(227,10847144907794660253702),(228,30225064158939170161885194),(229,203417369329699),(230,103366643630126),(231,7342646410684658729098),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(236,14905419600110310195234),(237,873793445264703622),(238,873797843311214726),(239,86870948790302),(241,14362935371),(242,8855256894083166822423),(243,16107962464),(244,129757540212782),(245,1139547611097301186),(250,1116992771199459367),(252,12027750053606685204486),(254,37782289463144991978414102),(255,963870935370252352),(257,132506990493897),(258,100066833784966),(261,1841990940500246534),(264,14351832620417824284678),(265,708177872841491411419981119575),(266,8701708382996231959396763923308599),(268,139102986346675),(269,3772981326741708165829318463864974),(271,8892398124745010569386),(272,1237127),(274,7416487435123968778406),(276,1761394),(277,1342104577746755594),(278,4868318102952823195198354429829142),(279,1787984033285242952),(280,1013393482733314071),(281,16980386008),(282,3210102802481504575514),(284,6899902026121064046707),(285,16174915770),(289,102815478431790),(291,136905372541104),(292,111829918476949987696984103),(293,14315123814493904920648),(295,8301854571868054609943),(296,2398346976348290105366),(297,52178486814857015110190098567072727066),(298,842266599142613106),(299,567633027192194490825643574447325862641686),(301,96217066496030),(303,10588723865274370351130),(304,3288653839),(313,136905372278830),(315,1059735010793124028277760385050),(316,3394610782210705539094),(318,614091105568206143255947337843),(319,4868318102952823195203302232154137),(321,986336152653324319),(324,1824012830304206920),(325,37783211917454912755327005),(327,435578046327251259143184955956175504089094),(329,37782326473739374294351901),(331,2271877479334687806636249575604240),(334,247613398103517339262421909510),(335,9298239983722609852550),(342,65892286903130615116685359),(344,76170370127762595951108143),(345,869298094323687600),(346,36574249060222102396944409),(348,5239285192883954139162),(350,846826250805483333048840445974),(351,14351814606019314769930),(353,36574249087246450819522586),(355,2039922),(356,11289920815357093109778),(357,9150449853955188408377),(358,9150566945894354174049),(360,102816485367922),(361,120960977551494),(362,94905288935630121780789279),(363,8681307118151712408278467210526746),(364,1441218405574606903),(365,52174531559270023069093006316749070382),(366,299616552599018869327990562838),(367,14020088509750865256508),(368,819754100241612915),(369,56221839838157080735432850),(371,8782565635006407006921443971874822),(372,1751918947952836614),(373,423410252229882007121058643994),(374,1769933346462318598),(375,9150296712868308394014),(376,124259512230063),(378,16443531378),(383,139102986379445),(386,9150593984536695742522),(389,39187862002565851698234421603996778570503388545030),(392,9150296712870456139806),(397,2332717292293651395036583345496090),(398,102816283836462),(399,1414224295265525810),(400,9150593986731289845789),(416,986406528914530418),(418,544997683224911928),(419,1134992874849968189),(420,1499250),(421,9150666047630171045977),(422,981871590654828571),(423,96720817879233314876301360),(424,139104664068210),(425,1099002567986659442),(426,9187347845152077373612),(428,13288857646),(429,1049438780548047018),(431,27506272499037494252396573),(432,9150449855604658192552),(433,12550758446),(434,134705409581170),(435,15235440754),(437,767549120744280908782603853851),(439,3712091998898415016360205103611918),(442,14942272545964605792262),(443,139104395731119),(445,15235178610),(456,120410684416114),(458,15089702383366206349318),(462,7626493056676983223126425174900808),(465,2515266397298923014271456770277404),(467,136353804632179),(472,963874235381686358),(476,16107700288),(477,128102769434758),(478,614086269569707707120303153209),(481,614074480144493365903556558903),(482,3122269041077113403329975746874620415483920390),(483,1859699),(484,14942074387581001416719),(485,34760011924705551143452694),(490,79172421034033),(494,139104932995265),(495,9298276029016866521177),(496,15201202550773159305241),(497,9335169526510000865474),(499,30225064158939170161885199),(500,299613227610234533879222730786),(501,9298127374490807648380),(502,842273197621624966),(503,14429511695),(506,963870386419859479),(507,15052993577442018517068),(508,71281879742734346893371465377461280794),(509,4132561611054912176172),(510,1139540463198052466),(513,15237528551280588808230),(514,9335169523761758765171),(515,4868318102952823195203302567895071),(516,4464621025927757307959),(517,116561924391106),(520,23757373539),(521,7933045819780531167379),(522,7305748408491983356039),(524,117661301801154),(530,72844643635781692839125050),(534,7626953570371634206016490975977494),(536,14429708423),(538,986399381619105906),(539,8560262138233877758119),(541,9335169523761758806131),(542,9187564039927309598914),(544,1017933926671949939),(546,9335137978771412787357),(548,75263934292251464387018867),(552,15053106169082507141192),(553,227051231723534),(555,1292599620019126359),(559,8892393559568301957176),(560,4237311745521495003114192187113910479922520098),(561,1135039062660833455),(562,16980517033),(569,120410952908914),(570,940872213068901049325681541192),(571,15839125643),(572,121510196109427),(579,132506990272657),(580,297135835857889432578000748568),(581,788217355763269766),(582,64987621918987124745617555),(583,8043645209524696244251),(585,120410952933523),(587,75264192573692292235722867),(588,4611951758295274070038),(589,837732206746263575),(590,8080637785666051260531),(591,6936818044912748806259),(594,1747451637511389201),(595,856689871660317657048476237834),(597,8265123215508995792923),(598,8043645190834743615543),(599,76473708761177622731669619),(600,13087531054),(601,12766061183063787266077),(603,2040035),(604,8892375600152152965314),(605,14698078355),(608,990912328974811250),(610,2213875024314985824278),(614,1013430327245988034),(615,3247018808625449869326),(616,14698602650),(623,15101296729),(628,869297544232296605),(629,11807055750379109621815),(630,9335065932174169137346),(631,64684873982270451391561862),(632,977399330331181209),(633,851280397144834163),(634,9335169526510873321587),(635,5821299173575732107058574642094106),(636,1121515617918664857),(637,3481903),(638,136904298930370),(639,117578587760863920896786449),(640,76170591488721169762705458),(641,9187564032779477336240),(642,3210102802481504575502),(643,2535548817784198423395765091368994),(644,6899902032168378056819),(645,777502511240898437642916806682),(646,916113412467674390415538610231),(651,1139516821147566234),(652,76473708761158930228445299),(654,309521584070553929409513275418),(655,1121528811856715921),(656,1666451723256750181),(658,9150593985086854266937),(671,7870515857365382719099762832277538),(672,1103484175300837491),(673,37783174906860529969782809),(675,1139532216458084546),(676,3357577669831192469526),(677,986406529451647123),(678,34759015656393339046174742),(680,8043618185727237677083),(682,102815679758382),(683,8744553896798023327803),(685,1139532215182966941),(686,9335137989766394790032),(687,1135030266232520905),(688,950359589014364275),(689,1654919),(690,1794246),(694,2880386919247455449561810877210646),(696,9150449851753615007760),(698,9731956782),(699,100067303481483),(701,206716307021912),(704,3357676757270472679446),(705,111610229211183),(706,986394980821057670),(707,37783396492987538466070557),(709,4612208495362153349176),(710,132503030603822),(713,968370137823658131),(721,13282160193960348811304),(725,139104060121269),(726,120408805154913),(727,14564376778),(728,136355079848104),(730,4464634536726975143992),(732,8855225365589321105520),(736,1010262439826583786834803482646),(739,1121493075983941800),(742,63140865378310337614905464359412400157),(743,16980222122),(745,9150593986729276547159),(746,15201202550773226414105),(747,1135039063399170220),(751,1414215499172503594),(756,103367400765086945107173401),(758,37783211994004011390222378),(763,1085473624812920889),(768,16643981425),(770,1013416022721683479),(771,36574249204354882658844697),(772,8154433776309922652310),(773,5030592236878516465518603496251450),(774,132506990633161),(775,4543799557759496850596632258363447),(779,4612208489316584456252),(780,9298276025712023183453),(781,134702725243055),(783,5030592236878368783466428287647774),(784,103670001262959567227592760),(785,132506319167534),(786,9150566931048664883227),(787,4464634540573453680695),(788,9298276029017134923869),(789,10552519497145680912406),(790,4237569029563800524493242724849611595669782545),(791,14697603155),(792,8265123232005697019962),(793,1135026963334570077),(794,1085466478256726191),(795,20106601917395091675491291283084132377),(798,1135012671697158205),(799,1013428676837523613),(801,132506319429812),(803,2515308503280075556285756197109812),(807,7933045819780329840787),(809,2398324453952576544793),(811,76472048338016765945921694),(813,11806790008317904691256),(814,123701903458328),(815,11584848044704326213661),(818,12766061192959392145434),(824,2535600811265774694448609651712017),(825,1121520016837673154),(827,12618117929806504124441),(833,16107913306),(835,1013429226861772953),(836,14315123789751604543522),(837,2312442300355490579888528234397714),(840,15089887040847405711394),(841,3449143),(842,1008893737302753326),(843,3514655),(844,3547451),(845,37782916774058281973399612),(852,3449113),(854,3547417),(857,3416349),(858,3514653),(859,3547421),(860,3547447),(864,9150593972441799458873),(865,3547423),(866,14499591230488700059682),(867,132506990600392),(868,1139543211440177346),(869,98968060395688),(870,65893357062023359596052636),(871,4612122915974116999197),(873,14462706746241732370438),(874,3350823),(877,65893098771575330949005467),(879,517276387849255355810583884236451918069777),(880,3383599),(881,3383607),(882,614076294640189571752417296415),(883,11585253399457786454071),(884,3219763),(885,98967590625448),(886,986399382491603098),(887,10588822942266880737311),(889,14430060714),(891,2066283061724846407694),(893,11585118278274758623261),(894,123709622509771),(895,1117025213840326871),(896,3350841),(897,1067470772854341803),(898,3416379),(901,76169411027718040785748122),(902,102816552444043),(903,792357796619945127609552519280),(907,2398328957551734112270),(909,3547457),(910,10551929455767118389273),(911,3689727158897085054986),(913,3318087),(914,9150296712869919252510),(916,1013431426891710658),(917,16107405340),(918,1400971),(920,1288077325875011598),(921,284755831075894770665110487071),(922,96768768655495),(923,66196141802114400809312278),(924,80273610948710),(925,1008923974476546137),(926,467997858884264306003884032134),(928,14362976450),(931,96768164479022),(932,1085473625149415595),(933,1013431425616593053),(934,2842911),(936,3514715),(939,1080944184179867760),(943,1288077325875011610),(944,98967926169768),(946,1116972981198831736),(947,136355079839911),(952,15053047625036465766440),(953,33853944681719847509622818),(954,53337808909396279935152094368141361167),(956,284752808613717738307371589657),(957,96768433111086),(958,117661972414599),(959,3383667),(960,3416435),(961,3449203),(965,8892375602351176343746),(966,1441187618846343197),(969,130307229155533),(970,1135013221520236686),(974,238048629981232),(976,10552379879505288159263),(981,120411087536322),(984,14698594509),(985,9150548933144977547322),(989,131951194357894),(990,1121499673859096746),(991,1085473625686343726),(993,1135039062661095571),(996,26296534919090934823247901),(1001,810742502202212376),(1002,11678236702),(1008,1441187618577784849),(1011,69290431236818541072504379355988992017),(1014,309519769833269774274917711901),(1019,3579082731499056414794),(1025,37783396443450692887576605),(1031,1085467577567010975),(1035,12482723887),(1036,869298644481982494),(1046,1085473625283616927),(1049,1085467577567010831),(1052,37782510941183410327478320),(1055,819735405792378934),(1057,837749804301860922),(1060,1017924578943811722),(1061,123617277192009961460531234),(1063,873801694353686574),(1067,1008886590141939808),(1073,4612172457219889520669),(1077,1135006073687965820),(1079,1080969475833340048),(1083,9335137987018219708587),(1084,68311208714765065155330182),(1085,13490045063),(1086,1441254696840339512),(1088,1116998272919207993),(1110,129755929518255),(1114,837768498281513018),(1126,5111466836370108868436161806442513),(1133,554652149554246349471216975898),(1135,707150362641645626),(1149,2312442301262406305528384630046738),(1151,9150553421901131235448),(1152,100067303481398),(1157,36574286124867380446683161),(1160,136355617013960),(1174,542278794823679445675146977338),(1176,108863329386635),(1194,1966254),(1195,3383583),(1196,2629919),(1197,1139543212044009646),(1199,1117015863091576921),(1200,11437373169657520209951),(1201,2398346971400487780369),(1202,15168037003),(1204,1288079525166702614),(1205,1288140550209757215),(1207,12765583798203610259485),(1208,3449209),(1209,3088705),(1211,8264979067335235330075),(1212,1425511),(1213,34760196396652087829258262),(1214,37783396443450693088903193),(1216,981886980193509403),(1217,2892063),(1219,70427898814747242390536340),(1220,3383611),(1221,9298140883638609731611),(1222,131951059845217),(1223,1080950781651984414),(1225,3209985700644520189978),(1226,4464634531777360625712),(1227,14765744338),(1228,1933507),(1231,14020088505352482938909),(1232,1589839392301080632),(1234,139104059891867),(1237,175929444278328),(1238,1364638519540310030),(1239,10551947485560669921311),(1240,8855301932278463569979),(1242,97318255845422),(1245,1288079525166702606),(1248,68312352435422230622732334),(1249,12765561280206010277919),(1250,11437526296992653131814),(1251,15385147571205372076092),(1252,4612172457769041354800),(1256,4611978784842518511658),(1259,16980517096),(1260,139104396001482),(1261,2398346971950243561486),(1263,16912449583),(1264,37783396492990289057349692),(1265,1139540460647653546),(1266,9597493345),(1267,3121439),(1268,3514721),(1269,1008889886260535383),(1270,19647110851797799667941390),(1271,37783211944481458322112560),(1272,37783396492986988710199325),(1273,58034269161203918065491990),(1274,3383643),(1275,104576326557677776622018591),(1277,2580767),(1278,136905372278929),(1279,1134987379708313724),(1282,117661167534155),(1283,2398324453952576495638),(1284,2398324453952106733582),(1285,1292563883072208918),(1286,8043748796172604792967),(1287,3449175),(1289,3247018808625449877526),(1290,3383639),(1291,309521584070549423609117614102),(1292,842268248410013742),(1294,9150593984536427307062),(1295,3416445),(1296,37783211921946417352228890),(1298,96768768688287),(1300,1139516821147631770),(1303,3579082729848245289008),(1304,104579573292723340455665695),(1308,96217939001494),(1309,1085473625686343855),(1311,3416411),(1314,14430052494),(1315,12765664863547799822362),(1316,9298028305192797995054),(1317,117661167575174),(1319,9597673518),(1320,1966275),(1321,981847947531182163),(1322,614085966046746482738434072614),(1323,1134992872366907451),(1324,837755299443515453),(1326,16712040618),(1327,132502896615590),(1328,2398328957551734079502),(1329,3394610782212584628246),(1331,16107651130),(1333,837756402579324955),(1334,58639839069354975732777094),(1335,4612095886679368613917),(1336,2398324455051618361358),(1337,1135030266030686301),(1338,16174096433),(1339,1441187618644942865),(1340,544759813427198308464242081834),(1341,16174678125),(1342,623979813995205886171513348118),(1343,14429569159),(1345,195),(1346,2398346975798534291481),(1347,4612208486566060326968),(1350,131949046661206),(1351,7651246166),(1353,102816753819802),(1355,72844274448711835198390328),(1356,1585333595798208599),(1357,13557293102),(1360,13872496542762679066649),(1361,9298275992726473170974),(1362,16175169585),(1364,16710942806),(1365,8053899350),(1366,8855446079355061403737),(1368,8053997654),(1369,7651115062),(1372,37783396492986989851140125),(1373,132506721984687),(1374,11208343687),(1375,13651153631026661179442),(1376,37783175050993312446734358),(1377,4464580488031405129753),(1379,76170591763467142023053466),(1380,9298167939323516395550),(1381,1116976274834137143),(1383,76171218835662161023672476),(1385,14020088512500852293692),(1386,13557424287),(1389,14020088509751603503133),(1390,15167873163),(1391,14698463374),(1392,1794190),(1393,15167774859),(1394,16711598166),(1396,139104396001450),(1397,1666466560019808306),(1399,111062486999175),(1402,105562713940032),(1403,34758831188952601950732314),(1404,106112603701272),(1405,7896044216647773003834),(1406,1080987066475610142),(1407,7084369466306188484638),(1408,16710811702),(1409,7895909108658951888924),(1410,4464359791307088150553),(1412,9187564015185411948574),(1414,8892123369431062618246),(1415,14430060745),(1416,16912449649),(1417,37783174906860530037088278),(1419,18136064199188363872485390),(1420,103915594293390),(1421,96218677321870),(1423,11585073225236054728730),(1424,37782916774041236120223758),(1426,1085468127255675049),(1428,96218878623886),(1429,14698438810),(1430,213860112490506),(1431,139103322202328),(1432,12618090910408166268950),(1433,1693481561116835896),(1437,11437526317883373985814),(1438,100067370721453),(1439,91819892490375),(1443,12618090910408166268998),(1449,86447494099215538185011214),(1450,13872496542762007986201),(1451,132506319282349),(1453,309519770017737215012013072406),(1462,157786428899416),(1463,1288077324264357913),(1464,3394610777814538117142),(1466,10552375365460568563734),(1471,12987070844371909402653),(1472,134702725243050),(1473,1288061931101593622),(1474,3579060201952221806617),(1475,12765709902292852490266),(1476,1269899),(1477,29319845736440269612998687),(1478,3579082731499056414746),(1479,1562812850090295378),(1480,8892393559566422908984),(1481,139103389311181),(1482,16980394189),(1485,2066283061724846440470),(1486,1414228693312036906),(1487,11437445235497895346198),(1488,65289853400927223210492040),(1489,3247018815222519611406),(1490,3247018808627060531226),(1491,27808651491859996669722653),(1493,34760233285634986286137366),(1495,11437499272096353927190),(1496,12765561280205473407007),(1497,16980517040),(1498,87421510402187),(1499,1441220608355999797),(1501,4611978784841981575194),(1502,37783396492985339442855992),(1503,3514711),(1504,72846045561347634380341390),(1505,1008927827197239452),(1506,33853944681719847845167138),(1507,1139547061341454524),(1508,4612208495364301086808),(1509,4462635249165255837419295248351370),(1510,1950127362490695709),(1511,29319808829440772280672285),(1513,819754099772031030),(1515,4464580488581832212536),(1516,869297544366366874),(1518,33853944677216248217796642),(1520,1121523865061097589),(1522,12618009843414642122777),(1523,981886983818403975),(1526,940939013525403965817992208413),(1528,16913399932),(1534,824254950284402785),(1535,14020610960294868123708),(1536,120960977551387),(1538,1139544860908806301),(1540,1135039062661095628),(1541,12618009843415447429145),(1544,13873000948669119651865),(1546,13651113095330674655303),(1547,16175087821),(1548,120410953080967),(1550,4381495706021261461097490666356870),(1551,122105197422654854925770786),(1552,8043618171438351753274),(1553,4021727996733640753158),(1554,11584893080700599877643),(1555,12765709898993713274909),(1556,139104395952309),(1558,13872496542763148582935),(1562,12618469225971206258775),(1566,132506990485703),(1567,132506721984657),(1568,819708464468508697),(1569,132506319544525),(1570,102816485294234),(1575,1974477),(1579,1085463728806281351),(1583,1441220604597854264),(1585,1139543212044017839),(1589,819751350858530950),(1591,1589839395187032124),(1592,1139544862318362829),(1594,16107618358),(1595,1441220604597854256),(1596,3357703786016605945871),(1603,7084346957107501006992),(1604,1022419930287661190),(1605,100617059295383),(1607,37783396492986988307603485),(1608,1433739),(1609,960671696029296940649682370594),(1610,1860098252708995154),(1612,120410079993883),(1613,12214255663),(1616,309521584070553912365539541018),(1617,128106662256808),(1619,72846488039973085749190712),(1620,34760011924705550136500246),(1621,103366643761299),(1622,9298140884736309698590),(1624,1851531),(1625,869296444452053046),(1628,517286689366230118061172669833153459150879),(1629,65289890366482862352572564),(1630,132504104607790),(1631,1585335794821455960),(1632,1288079523287638030),(1635,14429593735),(1637,64684246675850311099629582),(1638,2398346977998698528794),(1639,8264825944946160115767),(1641,309519770017737200168606097422),(1644,7158124910807975280774),(1646,118209245339783),(1648,1441187618846277661),(1650,15168397482),(1652,136905372328105),(1653,11409399883),(1654,11437499272096421175334),(1657,1966219),(1658,14020088512500852424796),(1659,109413622153383),(1660,11584821018158558404634),(1661,1008906378531954727),(1662,1008893737973841936),(1664,8043496572600890507354),(1665,128107467563142),(1666,103366643605651),(1667,119311374540934),(1668,15168282794),(1669,12617969311018801094687),(1671,1585335794821431325),(1673,36573585126071831024336951),(1674,3209985700644520189966),(1675,837755300987322429),(1676,76170628652458287556034715),(1679,139104395952316),(1683,61357597441320861768589334),(1684,981870487519322139),(1689,864790096045736000),(1690,4543646026293627706599692049244219),(1691,4464634536726975152184),(1693,986399381686542483),(1695,102816753819818),(1696,101716571013289),(1697,139104395583661),(1698,139103389049005),(1699,139103388950701),(1701,9150566928848098377817),(1702,8264979100320718872634),(1703,4612095881731566329887),(1706,16644964472),(1707,7158178974346951868550),(1708,87421510402183),(1709,13490069639),(1710,124258371461295),(1711,1135028616763613340),(1713,8892141388779454971934),(1714,132506319184045),(1716,1139547610761617589),(1719,14362951880),(1721,139104597450940),(1722,139104060145757),(1723,9150422813659485626426),(1725,1008923974476701785),(1726,1117015863091470423),(1729,1117015867252736089),(1732,7158142941151282643090),(1734,896308694488260742),(1736,114852565094406981922816029),(1738,8043600154838469697559),(1740,931007081019835655304376189044),(1741,9150449852302700060736),(1743,8043744286519219970071),(1744,9150422813657874776121),(1745,4464634536726974890009),(1746,869281595943796752),(1747,1468229559589068806),(1749,37783396492990288788676637),(1750,13490184327),(1751,58639654547857848767987850),(1752,7932964730244871307328),(1754,11745288327),(1755,12765664862997775466522),(1757,9187577554574280925337),(1758,6789226075725204021383),(1759,1116991675178483832),(1760,846818694760842776950768074774),(1763,1794183),(1764,9150449851754554531870),(1765,8043492070650799120522),(1768,66800641758581733673123996),(1769,132503030800430),(1771,981871590655615111),(1773,132506990420157),(1774,124806650757288),(1775,9150666030035837517881),(1777,9150566931049000927325),(1779,9150404784419448447030),(1781,1017933925195325608),(1785,1085463728873414798),(1787,93469629595694),(1788,7084369463005371957271),(1789,1414190210337841178),(1790,14698594504),(1791,11806479223652350386231),(1793,132506721984681),(1794,16107421726),(1795,11437499272096421175318),(1796,1012665177679242374300435759121),(1798,8264983604474263158880),(1799,10603585566),(1801,10552519497145680912398),(1802,3039519),(1804,6715407572583236878470),(1806,8265105217604838694970),(1808,16643981359),(1809,98967590600806),(1811,3357676757270472679438),(1812,7896044219949998620695),(1813,14698561690),(1814,5608057922228349820951),(1817,11437373169657520111647),(1818,1135009371148263485),(1819,1445703312832978970),(1822,1288055334031802385),(1823,113643491624268673533354039),(1825,1020138760306157779444352876609),(1826,14429839495),(1827,86444690144583331139248159),(1828,6973711525362110013470),(1831,1794063),(1832,74960116241692341310070841),(1834,14765744275),(1835,963853891262005337),(1836,100617126535303),(1840,16174915754),(1841,12885426223),(1843,819742000445841431),(1844,7651336278),(1845,6368924221690545833409223779008552),(1847,16174669997),(1853,68006689561807807870107704),(1854,1288061931101593614),(1856,896316393150300302),(1857,131951999377438),(1860,36573585121568230725640221),(1861,14698274975),(1864,981883686357368922),(1867,9150422813660022513722),(1871,9298275989428407902297),(1872,9298275991627162722397),(1873,9298122867041077305433),(1878,8043649714780571410522),(1879,9298140900131283918875),(1880,34759975017706603835285526),(1885,12281905238),(1886,1966127),(1889,10200932376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x312333c6b90629 0xa6c0704681881a 0x26bc70a850c8d0b 0x8d42ca87328a1b) (w 0x1a3e59889188d1b 0x1a7646486e5103d 0x32fa34fc38f1779 0x5bc00f46a19342)) (q (w 0x2104459860f103a 0x163c2d146a39116 0xa241ce876f0bce 0x15bc65f847d0a56) (w 0x283c3ac841d098e 0x1af44ab8b8512e2 0x222c40d8969027a 0xccc19f8899112a))) (q (q (w 0x2e140b3889c867f 0x206c4b4813d0d7a 0x59e19f88951116 0x1af407989710af5) (w 0x2b0a23ec969027a 0x18dc2f3c58f0b32 0x20ac3ea882f04ba 0x59c19f86a308fa)) (q (w 0x841e24167807a 0x1d6409383170ade 0x285409c86ad0d72 0x865f28ba50e8a) (w 0x2d5417984270c8d 0x49c2b78cbf0af6 0x1ab43ac878f024a 0x3d45f28745142a)))) (q (q (q (w 0x2ae0558e0485e7 0x49405681710add 0x285436186ad0eb2 0x2e9426780210e8a) (w 0x22ba010c33317ca 0x196c40e40ad942e 0x2b60568212824b 0x184c0598c15168d)) (q (w 0x1dfc50a852d0902 0x131a0b8ccbf0eb2 0x25c43498a0f085a 0xf161bb80e0867f) (w 0x22fa213c87d01c1 0x2cf2216c8af1582 0x10b4458429b8536 0x6c14c8b3c899f))) (q (q (w 0x15ee6ae80e08533 0xb6a31bc9771219 0xf4e70382db87a6 0x1a3a351c95910f9) (w 0x1e82347ca0f067e 0xf4c63b46a38d46 0xf4e38d86b90d32 0x2112353c0ff175d)) (q (w 0x184c0b88617071e 0x18041a546ab89b6 0x95c35d460189b6 0x1ab607f8eb084af) (w 0x246c45289af117d 0xb0c0e187f88d5f 0x492368c38f1572 0x9e2092c8231bfe))))) (q (q (q (q (w 0x1f2236bc0a51a9a 0x22544028919065e 0x222c30788bc8db3 0xa6e14d8a668c1f) (w 0x3ca372c5d91319 0x26ba079c0ff065e 0xa405d445788ae 0x13246858317083a)) (q (w 0x188429c81390dc6 0x37fc68982510e22 0x35ca05dc32f071e 0x2a621a8c3510782) (w 0xa542b843c198de 0x2ea14ac3d907ae 0x1bbc39840bb89b6 0x1bbe114811a8ae3))) (q (q (w 0x228c4a8838f163d 0xe3c16146f191aa 0x1c9e07f86ee8e43 0x1f8c6a5833d1779) (w 0x30d4234473f9232 0x389c35e8439141e 0x2dd23a1c4811376 0x255c1828d77035e)) (q (w 0x3fc38887150d1e 0x229c45e888b09d6 0xcbc46d468f8236 0x1dbe50e84db0582) (w 0x6043b78c790e85 0x264a3a1c481027a 0x1b4445282c1065e 0x1b46240813d0e86)))) (q (q (q (w 0x1b44446850d11ad 0xc1465f450d8236 0xf843ec46d19162 0x38fc106868a8edf) (w 0x25c41cf83db12c2 0x4dc30e871b0d72 0x16d43b1875d1a26 0xc14368852d00f2)) (q (w 0x2104459811b1162 0x18f41284079917a 0x3cc45245b5814a 0x254449d83df1252) (w 0x1a2e07f81fc81e7 0xf842da81af0fe1 0x22944ab832f01fe 0x19222dac9510d5e))) (q (q (w 0xa042cd8c7712e6 0x1abe30985f30bde 0x25c463b8a750c91 0x19ac3d487a50e36) (w 0x184c1c786af0b8a 0xae624082b88d5f 0x1b722dcc0910b71 0x82c22846dd8322)) (q (w 0x11462a380ae8417 0xcfa3bbc527015d 0x1724202433f81fe 0x15b62b68a98880b) (w 0xcfc68a875d00e2 0x1a7c45282c101fe 0xbfc191433f89b6 0x101420089108f13)))))) (q (q (q (q (q (w 0x120421287f6880b 0x315c08d83050026 0x359400b86410122 0x110c4578439095e) (w 0x22c445e83c713b2 0x29431885128f2f 0xb4287479b915e 0x41c21285ab01c6)) (q (w 0xa9c13887d90026 0x5bc5d9801f0542 0x13ac38889f50f36 0x1e5c44582cb0d1e) (w 0x22cc42088bd1162 0x11dc6b28ae9115e 0x26643648439095e 0x27642218c170b92))) (q (q (w 0x9bc1a742a7878e 0xdcc2f982b70502 0x160438d869901d2 0x4f44fb84810ea6) (w 0x2940a3426f844e 0x30a422283870a4e 0x315c43d8013178e 0x24342e980170122)) (q (w 0x190408d826f1232 0x26642578d6515d2 0x276422184390b92 0x14bc5d3426f878e) (w 0x11162e48404869f 0x2ba422288770ab5 0x11161e385c91332 0x1fe422287430235)))) (q (q (q (w 0x225c4518895069e 0x10e45748227095e 0x9bc1e389d90886 0x2ec4293840484df) (w 0x4f41b987090ea2 0x172421c8ae9044e 0x101616083c713b2 0x7c40fb82111925)) (q (w 0x27141b9836d05ca 0x9c437189890026 0x13ac5d987110542 0x214448789191226) (w 0xa9c13782c1080a 0x35944ec82270886 0x8461e384af15d2 0x1c5c34b828105ad))) (q (q (w 0x7c41f3426f9376 0x1b8c4c489c506e6 0xb5e53f8016854f 0x1e22222c21114cd) (w 0x3a4293821b0432 0x136c2408eb1171a 0x190400580910236 0x86609e801717fa)) (q (w 0x9be09e832f04dd 0xbac13d44778582 0x1c441ed828104c2 0x24fc23b8071054e) (w 0xe244aa825d125e 0x4f419782c30716 0x94a175c2c10d06 0x26aa129c6e31312))))) (q (q (q (q (w 0x9bc03882530e22 0x31d4160832f05d6 0x4f44aa8d470432 0x35540f383c70d06) (w 0x62a175c211088a 0x16e457044459c9e 0x104c2a340b7816e 0x30643dd82d3092a)) (q (w 0xd14204895f0236 0x31d419780b70bb2 0x35544aa81690b5a 0x110c00883c71726) (w 0x8440c082eb03ce 0xbae3af811a8423 0x39ac2fc8bc50cd5 0x11de320811a8827))) (q (q (w 0xa0413d82270286 0xb5213dc38f18ee 0x26244fa8a1f1972 0x151e1c787110e26) (w 0x144211844b094d 0x1e7c5d88cbf05be 0x1c244c4875113d2 0x1c42a3827b0de2)) (q (w 0x246430c813d19a6 0x14645e8951071e 0x1ea419186991739 0x149c235866f04ea) (w 0x396406d82d30976 0x317c63b83250502 0x89c2218011071e 0xdc464c866e84f7)))) (q (q (q (w 0x1c443898989143e 0x306409582ea894f 0x19bc29382d30a46 0x1c244c486970f3e) (w 0x31dc13d88a305b6 0x171411384a718be 0x14422185bb0b86 0x25442ee838f01c2)) (q (w 0xf1c49b8943117a 0x46c182817080a3 0x178423a42db9082 0x14b469b84e709c6) (w 0xfa4238829685d7 0x1e944b8864b0b42 0x138c2ee85e105d6 0x11d2175c52d1a6e))) (q (q (w 0xbac1ed8713143e 0xe6c1cf84e309ce 0x19041658a871a6e 0x22cc2f0852d05b6) (w 0xbae45b86131082 0x442498c191085 0x188431784c68ab7 0x46c18280ff0c16)) (q (w 0x1fea2d0c2cb1116 0x30642ad892d0b0e 0x110c2d6888b0b42 0x177407082eb115e) (w 0x14445f88b70c26 0xf7c15c455b8422 0x5c32080910236 0x27122c3ceaf1236))))))) (q (q (q (q (q (q (w 0x1c1c349826f04c2 0xb042e182270a16 0x142c10483e684c3 0x1ae434c89bb138a) (w 0xe2c1c482c10d86 0x10e413042098586 0x38410487531762 0xf6c153871084c3)) (q (w 0x3862137c32f0e2e 0xa443e68085198e 0x139c14481d9040e 0x14ac29483e90ca2) (w 0xa0410482610f32 0xb0c1c4838b04de 0x143445282c1065e 0x21a42ee80e10b0e))) (q (q (w 0x246c4a28eaf1276 0x156c1088051078e 0x38c17b8bca8413 0x297c171832300fe) (w 0x43c0708bfd189e 0xc9440285270bba 0x36ac4f089130e7e 0x46c26d86ab0d3e)) (q (w 0x24005816d0c82 0x72203fc38f002e 0x13c11f8bb70676 0x28842a38a871132) (w 0x14b466989ef0e42 0x43e1c78613027a 0x189c38885910805 0x244c44a832f1bfe)))) (q (q (q (w 0x43a0b6c38f0c26 0x1fc0b6810f9a9e 0x84402881810412 0x4ac161407f8ab6) (w 0x12542498e2b0c7a 0xcfc08d8c1901b6 0x46a0b6c011065e 0x149c37683c1161e)) (q (w 0xdc40958523158e 0xe3c33587a90d32 0x89c0b688a51bce 0x16ec2e185c50b5a) (w 0x1fc62180690886 0x8441e380510ab6 0x1b0c1408e4680a3 0x28843d48227016a))) (q (q (w 0x3841c7861315a6 0x27d451885c280ff 0x2eec0b6c711044e 0x9d41b7420998ee) (w 0x9862e1846f00e2 0x1e0c3cf84130bf9 0x1d4c3a789f50d32 0x27dc21c826084df)) (q (w 0x41406e84ef04de 0x8241408e5910ae 0x149408d8c910902 0xcdc19e833b0fca) (w 0x247442a83c7064a 0x29cc299838f0c26 0x384390889700fe 0x24842ee890d0c6e))))) (q (q (q (q (w 0x14445889271252 0xfea06ec2110bc2 0x19ac3258dfb0b3e 0x1c544c48a1f12e2) (w 0x37462f87110e26 0x18dc03f85330a62 0x249c30985e1121a 0x22c41088929071e)) (q (w 0x37602889210bba 0x129c62f827b0d81 0x16ec2e185c5044e 0xe3c07080dd0886) (w 0x22c449089290bba 0x14610883c700a2 0x1a0a06ec6170d05 0x136c08d8641021e))) (q (q (w 0x3554309838f01ba 0x371c00887ba81bb 0x2fc406e81058f86 0x14410883c714ce) (w 0x8ca028c05103ce 0x23d427a80dd8d92 0x43e6aa895100a2 0x172427a899901b9)) (q (w 0x1cc0c5421180a2 0x3bc075828f0322 0x764344829709fe 0x151413e8ce481d7) (w 0xf1c320811b0426 0x8c470340ef835e 0x64407788a48323 0x22fc0c089570dc6)))) (q (q (q (w 0x190401840ef835e 0x17cc58785a90b6e 0x1354140863f0bea 0xf8472183db0236) (w 0x1fc419e80ef0e22 0x3be47c85e1035e 0x37c109c6870251 0x111c6c680e903ba)) (q (w 0x11b45c1886b087e 0x1c44ab8b2508d6 0x33340508711044e 0x6e406a812d07b2) (w 0x3a426240a191f2 0x34c03381290392 0x19e096817502ee 0x2d4c1b880730391))) (q (q (w 0x19c35889571312 0x172c34385730a4e 0xa342fa85f30776 0x6e43e680a10502) (w 0xcdc19e833b0fe2 0x23e449d8181064a 0x35445f8813025a 0x484080406781c2)) (q (w 0x246c0df86a513ee 0x2b841768df30872 0xb14113804f08d6 0x197c1b880710046) (w 0x255c4c489f516a6 0x19c1eb82510e22 0x204c09682c3114a 0x38473780ef0c7a)))))) (q (q (q (q (q (w 0x22fc4a288690bba 0x14408781810422 0x19e3d58b2e8047 0x3543f5827f113d) (w 0x144d887bb035e 0x19c4aa896514ce 0x1652883c7172a 0xad408d864118e9)) (q (w 0x286533813d0c0e 0xe3400285d90cb9 0x5b4666400594ce 0x1fa40dc83d507b2) (w 0x1eec08d80a70bb2 0xb0c63a80d50c82 0x1a0c09e80a1000a 0xf1c5ca896500ce))) (q (q (w 0x2fc45338a5112aa 0x1608780510046 0x8e4ab871d1d75 0x6fc022808500b1) (w 0x31dc14085f50be6 0x60440880230e22 0x3aea011c0d50fde 0x132022c13d0412)) (q (w 0x15c28a404d8a8a 0xdc433581c90bf6 0x1c1451f8a1f1cd6 0x1c4c35d80ea8143) (w 0x17143e5828d0142 0x11414085f30366 0x8c0268919027a 0x24dc2f083350672)))) (q (q (q (w 0x228c06a838f10ca 0x8e07087ef0a86 0x2fb40388ae11231 0x27d44c489571cfa) (w 0x1163898a1f0e22 0x246409e8b6f1d75 0x255c0228811009a 0x3540118c5f0e22)) (q (w 0xf1c3f785431146 0x38402888bd000a 0x39f2011c9430bba 0x1ea436186b70132) (w 0x1a1c2b985270cde 0xa042f985c50b96 0x1f2c096804519c2 0x8c0d781b91022))) (q (q (w 0x1447a88bd071e 0x1bfc08d402380a2 0x25c43348b550a4e 0x1163898715143e) (w 0x2bc08d8e290159 0x287c33485270dfe 0x192c3cc87910d86 0xf6c14085f50b36)) (q (w 0x1f6422f85c5008a 0x11630986631b42 0x17d43b382251945 0x15942e182710e52) (w 0x2662218ae1015e 0xa2c050c48108ed 0xc941658099115e 0x6bc3fd8613078e))))) (q (q (q (q (w 0x17142c540ad9156 0x6bc31e80ad08be 0x22dc2ee80e1008a 0x184c02886630302) (w 0x1fa022c0050046 0x1f8c2b9813d0a4e 0x384357809909aa 0xcf43ef87e90bba)) (q (w 0x1fe2f083c7064a 0x184c03f8e7b0d3d 0x137c357407f871e 0x19b4069c527015b) (w 0x184c63b8713143e 0x261c2d840df871e 0x159c6af80e9097e 0x26403440eb8c56))) (q (q (w 0x1ea43618a8301d6 0x13542e285cb0cd6 0x1abc2f980ad0bea 0xe3c3098663078e) (w 0x1fc06f8281064a 0x8c0288005008a 0x37c0698a8681bf 0x1141c7807f035e)) (q (w 0x1402880230c26 0x4f410484768047 0x1140dc83d4808b 0x1f0c2ec86830fd2) (w 0x35464887bb014e 0xf1c197833d18ea 0x1164aa8d550cc6 0x1d5409e812d0a79)))) (q (q (q (w 0x10a41fd822f1bf6 0x26244b8864b0bc6 0x1c4438a857d08b2 0x317c543858b0952) (w 0x299c1c780450d3e 0x140118d550c26 0x2322002c0510ad6 0x101444682190466)) (q (w 0x39bc22186c9118e 0xf1c4ec8b95095e 0x235c46a88a71186 0x8e00283b9000a) (w 0x46a022c53707d1 0x2c3c446840d0a0a 0x2bd43768d9b08d2 0x110c3fe847b00e2))) (q (q (w 0x123c0968e2b15c2 0x14600288a70256 0x19a407d804f1845 0x6240c58373170e) (w 0x1b0c34c87510f3e 0x14b43c387850efe 0x15c19881c8809f 0xdcc5c3864b00ff)) (q (w 0x1af43828a3f12e2 0x89c63540d38d76 0x134c34c841706e6 0x2f2433484d50f52) (w 0x108c23a40df8a5a 0x1fc5c340eb8ade 0x1a644fa8ced06e6 0xe4c3b187590d72)))))))) (q (q (q (q (q (q (q (w 0x14b41608ca1072e 0x3be21183fa80ff 0x37c03f856f08aa 0x6240c580e900e2) (w 0x17fc2cb858901a6 0x11ec242847f009e 0x328428e8393072e 0x46c320888d0582)) (q (w 0x232c422852d0d56 0x3842ec8613114e 0x19a2027c8cf0bba 0xdcc29389890f3e) (w 0x16b444682c114f2 0x170c2dd82270b8a 0x14402788c70886 0x8c30988a7078e))) (q (q (w 0x1ff2027c00511aa 0x123c0968dc7009a 0x2842fe4051914e 0x1fe46a86130f02) (w 0x10e40508b8f0a29 0x1aec0c5807108d6 0x2354011861300fe 0x1402788c900a2)) (q (w 0x12422783fa80ff 0x106c27286691762 0x15cc31f87db0a4e 0x19243fe84d5035e) (w 0x28fc50f897117da 0x230c35d86bd0e0a 0x30b43ed40d38c26 0x1ff43a781af12e2)))) (q (q (q (w 0x10e40508ab90a2a 0x6240c5807108d6 0x229c03f858901a6 0x176446a80230c26) (w 0x13c4648051119e 0x6bc3fe407f800a 0x223415a8c8f0fb6 0x8c46a88a700fe)) (q (w 0x1402788c900a2 0x2861138a2080ff 0x1342e185270c7a 0x231c6e38443015e) (w 0x13c464805100fe 0x235401186630c26 0x161e38005114e 0x2482011c1f11389))) (q (q (w 0x126c0c4404f8cba 0x222c275871112ae 0x1fe522840a80a3 0x34e00b887b1221) (w 0x17244eb842f1221 0x40672280e081bf 0x2a62087c48701c1 0x1ec403341218eee)) (q (w 0x5b60d7876e80cf 0xc520bace5901c1 0x1a220d9cb3b11f6 0x3ec15f80b90046) (w 0x8e09d81370366 0x22d205ccc1f07b1 0x6ce1a88bb30542 0x29422188ad1765))))) (q (q (q (q (w 0x350c1a480510366 0x299c45e80050b92 0x14645b85dd01c2 0xf5c5db839f0045) (w 0x11b2011c7190df2 0x1c43ec81b38d02 0x46c3688731035e 0x1a5c5df89e90452)) (q (w 0x22cc45780a50046 0x22dc1a4888b1082 0x2444214023917a 0x447158ae10722) (w 0x1774070812b0046 0x1dd42294023916e 0x18f43fd83d70e22 0x5b2104c8bf1082))) (q (q (w 0x46c03c875f12ae 0x222c2ec82090452 0x22dc1a482cb0046 0x14445f88bd14ce) (w 0x260c0904079800a 0x5b6114811b0ebe 0x1c431e804b0235 0x371c235804d0452)) (q (w 0x22bc221816d1162 0x222c165802300f2 0x22f402888bf0692 0x11946df4023800a) (w 0x13dc4d7405186a2 0x249c11483210236 0x4f44518865126e 0x80c22840799232)))) (q (q (q (w 0x8cc03c844302db 0x8ec36480511022 0x172407083491cde 0x250c4a88d550bba) (w 0x35d454c405191ea 0x255c12f8759070e 0x80e2328ddc80f3 0x1c4c660809b19c1)) (q (w 0xe34297806b09ee 0xd442328e508137 0x84600282288413 0xd445d982a11d21) (w 0x1fe210cc13d014a 0x226441e87b50136 0xcbc36088950412 0x26e2e4848704ba))) (q (q (w 0x329c44b8e3709d5 0xd242e482190136 0x46c6a180050046 0x4f403c409b8422) (w 0x244c4908a8f135e 0x3842ee85c9113a 0x1401183490136 0x275c21983e280f3)) (q (w 0x17244cc83fd0466 0x1e600280790137 0x8264d885d914b1 0x46c30084090155) (w 0x1440c081e70452 0x8c09e8c75000a 0xe1c4b880be8157 0x3fc3af82510d7a)))))) (q (q (q (q (q (w 0x2ac00182290236 0x1a0c63a813d065e 0x8c028834900f2 0x3cc08d4079800a) (w 0xd2448d8eaf0452 0x2ac2da86ee8157 0x25142ec894b0692 0x5b203cc00500f2)) (q (w 0x5a4055c4430b92 0x31d205fc18100f2 0x79c05b84090692 0x2554114811b00ce) (w 0x1440c08169017e 0x2fe00280790046 0x24a403884f70315 0x4ac293872915c2))) (q (q (w 0x11cc2608b0f1026 0x23e4434893b0682 0xdac3af41698886 0xd24452832f05b2) (w 0x1d8c38d86c30d72 0x12c452416d8242 0x1341a480710c7a 0x5b44948dc708d6)) (q (w 0x2fc22181690236 0x8c002805100f2 0x112c3b9866e80a3 0xcac19380b5047e) (w 0x7f42a48b71143e 0x228c4d780ff0d76 0x4f4108811b0692 0x250c48c86290bba)))) (q (q (q (w 0xe3c331800510ca 0x1e62f0802300a2 0xb5a05ac5dd0559 0x2e2a05fc0170122) (w 0x14b441c83c117ba 0xcbc19b8895107a 0x5a626d838f0676 0x243c44a8d9f0175)) (q (w 0x136c0b486a110a2 0x225c360868a8177 0x1e41a480bb121a 0x17840118051000a) (w 0x25aa03cc2110236 0x60c03584390d76 0x6e44088de30f96 0x4f454287ef035e))) (q (q (w 0x2d41c789191146 0x78c0c140bb8302 0x6bc2b987f91abe 0x198c44083bd065e) (w 0x1fe43f387b482d3 0xfd407f81af0372 0x5a462f81fd0e26 0x6ca0b4c181016a)) (q (w 0x1c4403887e3142a 0x1b646ff804b035e 0x8a408d8169112a 0x141a4823b0176) (w 0x1e40118051071e 0xcbc39381fc80f3 0x1a0c6aa834918ea 0x144011800500f2))))) (q (q (q (q (w 0xe44048876480f3 0x2ee0088e2b15c2 0x5a60c4812b0e6d 0x149c2fa85570bdd) (w 0x11a405782291a06 0x14401184431b8e 0x12a0b6c00500f2 0x31d4114811b1c9e)) (q (w 0x1e40b68d550692 0x140118051071e 0x2a6432386488047 0x1d64194841d0b1e) (w 0x255c23e8ba512e2 0x26bc26d80ff0d7a 0xd2444682110236 0x235445388cb000a))) (q (q (w 0x8c24788c7119e 0x12c04d88c88097 0x12e011800511ae 0x223411484570235) (w 0x231c453852d0692 0x159c0d787da80a3 0x10342008573018a 0x1e62348d6f0b5e)) (q (w 0x1a1c5d280b10fb5 0x144c293857309aa 0x1a4c50780790872 0x26bc35d86bd147e) (w 0x8a41a4811b111a 0x198c02888c90476 0x235445388c30096 0x8c24788c7119e)))) (q (q (q (w 0x12e01183b9000a 0x8c002803f15c1 0x33ac33740058096 0x61407040238a26) (w 0x12e4c18168807f 0x1465d1862f0add 0x110c09084db0095 0x35f40d688068097)) (q (w 0x18ac5398b6c80f3 0x184c16e41698ad6 0x5b648c87e31236 0x2920c2c26906e5) (w 0x6d405241b3835a 0x22545ad88a483fb 0x14d41494211912e 0x1c140c2818e8433))) (q (q (w 0x61637c86f50d2e 0x46a0c7ce8108dd 0x11ec39c84930506 0x445708e2b0122) (w 0x6c44e8a6b1302 0x1a0a112c12b0302 0x4f411285d9016e 0x1c2434b8444816f)) (q (w 0xb042e1822706e6 0x12a112c443078e 0x3554114811b01fe 0x6c63a8225058e) (w 0x9dc151898c845f 0x3ec0d6880b0616 0x216449581e701ee 0x355415a85d90fd2))))))) (q (q (q (q (q (q (w 0x8ce00d8c750c72 0x72436280010da5 0x2c7c1b983190482 0xcc419487050d26) (w 0x6245cd86bb0d7a 0x176449588590466 0x6c63a82c104ba 0x2032000c6391aaa)) (q (w 0x89c0d685c30966 0xb043828a3f06e6 0x89c20b8c6a8393 0xc2c384837308da) (w 0x62c03881ad101a 0x3dc07d81c90d76 0x217416083c70d06 0x355415a87eb125e))) (q (q (w 0x8ce00d8c750c72 0x8cc0c481c90d75 0x355415a80010fd6 0xf1c34181e70c72) (w 0x1c7a000c01b18ea 0x1c142bc844d184a 0x1364399858114c6 0x1ab424086bb09ae)) (q (w 0x408d80ff0ebe 0x6c63a825d0582 0x2dc0f3822f0d06 0xe742c7898c8003) (w 0x14b420e808512e2 0xbc35e852b0a52 0x3fc3af8457174a 0x3554114811b0c02)))) (q (q (q (w 0x8bc3418001058e 0x6c05b81e718ea 0x6cc6ca400192aa 0x216042809c805f) (w 0x3fc08d84d1005d 0x140a017c12b0036 0x38ac1d38523096a 0x2cac05bc4d10886)) (q (w 0x4152801b1886 0x3ab20d9c3c70256 0x5b41aa8a3b19d2 0xa9405281ad06ee) (w 0x6cc09e802f0532 0x12c05d402f8002 0x1f8c2f380208177 0x243c48c85d3035a))) (q (q (w 0x2ec052898110a2 0x1c9c16382290236 0x86095813d005e 0x9dc34b88330315) (w 0x4152801b005f 0x16dc1ad416d8042 0x204423885cc8367 0x254426b84d90092)) (q (w 0x2ac0288527029a 0x1f2c03882d30eca 0x12c5708aef11ea 0x2142218c910176) (w 0xb1c15285e10036 0x11a2028c2290236 0x10342f985f50366 0x46c6c180bb9426))))) (q (q (q (q (w 0x1f2c3f388108367 0x5a454c83df0ba6 0x6040d981ad0c66 0x287c028808504ba) (w 0x1d6407f86bb0e0a 0x8a408d875f12ae 0xa94010816d058e 0x41bb801b0002)) (q (w 0x14609584d08043 0x14408d83f50029 0x1f5c620812b0302 0x154409687f9035a) (w 0x288200ac0210036 0x22942938de70732 0x276416982270ff2 0x110c60c8ce502a2))) (q (q (w 0x54631c801b09a2 0x34da0b4c4c31601 0xc20b6c9e10bee 0x1fe456783990142) (w 0x31043eb81ad1966 0x22942968de702da 0x6c0b488a3054a 0x40a8889506ee)) (q (w 0xf1c00a80210532 0xac39a41518036 0xf341808129161a 0x28ec0d682a5159e) (w 0xe9a094ccb3036e 0xfd20d9c01b07ba 0x60400d80e90252 0x28ec1c384c48253)))) (q (q (q (w 0xe9c6728355044e 0x46c0d981290422 0xa941e3803302a2 0x6c01082990002) (w 0xcc0944151802a 0xa641528bb30036 0x8a45598a1d0176 0x8400a8151058e)) (q (w 0x56000801b054a 0x3842ee80691301 0x140205dc3c70043 0x6042ee87e9035a) (w 0x256c07080f10582 0x4a600a8001078e 0x1aec18c870519f1 0x2ec0948189030a))) (q (q (w 0x2ee00a80e10582 0xb1c4a141298452 0xefc68f41518096 0x14bc296880b128a) (w 0xb1c4a184570a4e 0x4a408d81511226 0x405d87270bba 0x38464d801501c2)) (q (w 0x2da00ac01b002a 0x310c00d88e3054a 0x4ac31b8021078e 0x860008015078e) (w 0x6c44b82a5005d 0x25e40108001002a 0x1a010c0151242 0x46c5708e2b00e2)))))) (q (q (q (q (q (w 0xb1c11487e5124e 0x4b431b8807035a 0x1e01080150256 0x201c1cc86df0989) (w 0xe442938e2b029a 0x2bbc494885705a6 0x238c2f084430156 0x2e92017cc9104ba)) (q (w 0x6b403c87e50162 0x1af4349892702de 0x1e600d88970ebe 0x201c3f383771251) (w 0x287c017890d00f2 0x3fc3af86bb0d66 0x8a4042811b0f82 0x60412e82a5058e))) (q (q (w 0x54490801b112e 0x25e40108001000e 0x299c000c0151242 0x6c393888a800f) (w 0x6b43ec40158002 0x12c457860f02ce 0x8a445e811b060a 0x6c0c08015058e)) (q (w 0x384a00ac0011162 0x2b6a010c18b00a2 0x22f445f85c50c26 0x110c31c89d90b76) (w 0x22fc30980ea805f 0x108c25189d90912 0x14442b784390896 0x22bc05286310f36)))) (q (q (q (w 0x28fc50f8759005e 0x22cc01086bb12ae 0x178400a83c71162 0x6b43fd80ff0236) (w 0x6c44580f10fb2 0xa944198001000e 0x1c45b85dd01c2 0x22f2010c0010036)) (q (w 0xe1c3098a3b06aa 0x24b4017c66f0cd2 0x276457785c5117e 0x14615284430b76) (w 0xba03cc377000d 0x22fc29685f30b8a 0x287c02888af00f2 0x541e388b10d76))) (q (q (w 0x38414d8007054a 0x6c00088b70bba 0x54419818c802b 0x177407082a50042) (w 0x1c000801b116e 0x222c003c6050003 0x1e4c60440158036 0x8622185bb165e)) (q (w 0x8422484cd074d 0x60400d844302c6 0x31d2010c3c70002 0x2003c01b000e) (w 0x2c146aa402f8376 0x2c60fe800080f3 0x1d4058863900f1 0x8401782c10002))))) (q (q (q (q (w 0x107c38f407594ce 0x148422680570952 0x1604531823506e6 0x1ab424087050f02) (w 0x7f40c486830d76 0x416080750236 0x31d4003802114ce 0x345c4a240078036)) (q (w 0x4ac0d58b170bb2 0x89c0da8e2b132e 0x16fc1fa836700e2 0x175c0dd8c0915c2) (w 0x110c0b180670f62 0xa6453381810036 0x8600080070452 0x60400d81bb07e9))) (q (q (w 0x3243f540578002 0x1b5439740678bb2 0x10ac10781f9038e 0x31409386510052) (w 0x1fa472b80350666 0x1aa43498a0f00ce 0x35544d786bd12e2 0xbc63a811b0d06)) (q (w 0x8a4163802100ae 0x1c533801b04ba 0x16cc1a9400792aa 0x10bc55d80948043) (w 0x15940578729037a 0xa60088dc715c2 0x1c000818102c6 0x171467a88bc805f)))) (q (q (q (w 0x22fc6af86c70c72 0x18ac35d8a1f0006 0x2a0c01d81b50a4e 0x15ca02bc0150002) (w 0x22f42938a0f057a 0x62430382790d7a 0x15c08d84810162 0x6c60b81bb0fb2)) (q (w 0x541e380070002 0xd6a02bc02f115e 0xe642fa8de70142 0x38445282a502d2) (w 0x1fe429385dd0006 0x2c40da803b113a 0xbc0c083f50462 0x2a0c0dd80570036))) (q (q (w 0x1efa03ac001000e 0xc641c3832504ce 0xb0458f819106e6 0x1fe45f688a480f3) (w 0x6c0da803b0006 0x149c52340a19506 0x284019811b0ae6 0x287c3498079112a)) (q (w 0x1aec35e8705147e 0x40dd80750312 0xbc02b80b10036 0x1c1e38c17000e) (w 0x22f43d98c1080af 0xa9411482c70bea 0x1af44b885dd01c2 0x543ec81b50c56))))))))) (q (q (q (q (q (q (q (q (w 0x400d88b71116 0x16dc6818468802b 0x2742f9835b0122 0x1d600d82a50bea) (w 0x1b242d78d2713bd 0x2dc203cca830ae6 0x149c0018d5f03c6 0x1774489880b00f2)) (q (w 0x8a40da807501c2 0x8ec0dd80150462 0x1c017800100ae 0x5602b82288003) (w 0x227400a807512f1 0x6003801b0002 0x3812003c0350fc5 0x93407740158002))) (q (q (w 0x5dc2b7899f08b6 0x11fc35a89e90f3e 0x1bec14987091312 0x22dc4058d171a52) (w 0x8a017c9130a5a 0x345c6948371044e 0x3aa02bc913116e 0x2b54034407589c6)) (q (w 0x24622184b700f3 0x1f8a03cc44300f1 0x2c0c26e8ea30fda 0x104430140a18c66) (w 0x10340c98ade8163 0x110c07a8be50e6e 0x2b840b58194816f 0x1b9401387571b6a)))) (q (q (q (w 0x66c67989550126 0x79c0008e05034a 0x3261bb895a8177 0x3ae41785dd0789) (w 0x2b22077c0010176 0xc440b68527015e 0x49e41b88351546 0xd5451d83b71611)) (q (w 0xa9407781ad024e 0x177407082990176 0x2b1a093c001105e 0x209c09584431886) (w 0xe641608c8f1942 0x2ffa094c8370fe6 0x89c1b689890f3e 0x20d41ae8acf0062))) (q (q (w 0x70429d83990252 0xb041e381270fe6 0x2140778837103a 0x177405d80e1054a) (w 0xc600d8001105e 0x2b8439b814d04b5 0x209a093c11b0886 0x1f441fa812702ce)) (q (w 0x1774070801b035a 0x46c26d8001105e 0xe6453d83c0824f 0x20d409387f30a76) (w 0xc411482c70236 0x20bc2ee80e1054a 0x3bc41b881d0176 0x376c6b940318002))))) (q (q (q (q (w 0x172406483c705ea 0x29ca077c0bb0193 0x382057c527015e 0x257c093c5dd105a) (w 0x4a60d080bb0036 0x22f429d86130785 0x36a096c8bf0ff6 0x1a46728c1902ae)) (q (w 0x33b20a6c01109a2 0x254419986510b22 0x1d8c35c87f1128a 0x164a0a8c75d12e2) (w 0x289413b80db0256 0x177407082a50aee 0x6c4f48151005e 0x283409682c10bc2))) (q (q (w 0x15ba06dc3c7029a 0xf1c0a680db0c66 0x2ec00d8129074e 0xc40d0819b01de) (w 0x163c50a8be481b7 0xccc5bf88030eb2 0x1f643fd88bd116e 0x29244074129917e)) (q (w 0x6c4a285dd01c2 0x4ac316412d8bc2 0x1fa456383990bba 0x2dc22187ad0f9e) (w 0x28543b186990d6e 0x15bc3ad8a1f0eb2 0x2dc0938056816f 0x1d6c34c89f5143e)))) (q (q (q (w 0x6c2b787630eb2 0x66c09481a50bc2 0x6846c1812d0476 0x3bc06d82290236) (w 0x66c05780bb0062 0x1f8a057c0ef0062 0x28205bc7cf17da 0x2f02050c11b00f2)) (q (w 0x18e457d40db8126 0x18e405041278342 0x66c0d081270582 0xf1c05780ef0062) (w 0x49e31c80ae8143 0x38450f829900a1 0x343c2ee842d0eb6 0x1f643fd88b701ea))) (q (q (w 0x246a028c3c7117e 0x2f92094c7f10bd2 0xbc05b80f5173e 0x1e9c50a89f50252) (w 0x8543ac86f90e12 0xb0403c86330ade 0x284093811b00a2 0x66c0d080bb0bc2)) (q (w 0xb1c1e380ef0062 0x1e4486402f815e 0x201c45883c7191e 0x2efc06240319252) (w 0xd452a86f90b1e 0x7b401882290236 0x249c2ee80e101b6 0x1052018c9210fca)))))) (q (q (q (q (q (w 0x2b3c1028b3f0072 0xa9414c80db06aa 0xc42ee80e10d2a 0x32449081a10036) (w 0xc600088290336 0x184c67682490c95 0xbc01840398582 0x6a400a402f8176)) (q (w 0x40754015805e 0xc601780150352 0x17d439287911665 0x1774152811b00d6) (w 0x14d41cc87d50452 0x1fcc1a68333191e 0x6ec0da8da50fa2 0xbc2b58029104e))) (q (q (w 0x20dc417881d002a 0x6a40008031106a 0x171a014ca83005e 0x18e42f982470e06) (w 0x177407082a519d2 0x2a0c0d48001105e 0x5601780150052 0x382014c1fb01c1)) (q (w 0x804070402f846e 0x14604680e08063 0x382046c25d0129 0x22c0704087810e) (w 0x24e04980e08117 0x38204acb1901c1 0x31ac07040a19636 0x2de12e8848815f)))) (q (q (q (w 0x38205dccdd01c1 0x358c07040c999b2 0x3ae59480e081b7 0x382077cd4101c1) (w 0x28e4070412784b6 0x5366d780e0825b 0x3820b1cdbd01c1 0x22b407041679b6a)) (q (w 0x5b612e84ae82d3 0x382034c25d00d1 0x32440704177964a 0x61612e873c8303) (w 0x321a0c8c87901c1 0xd6c07041a584ba 0x4e00980e08357 0x3820d9c90101c1))) (q (q (w 0x318c07041b79a8e 0x7064b280e0837b 0x24c20e3c65b01c1 0x42407041c984ba) (w 0x78e64580e08213 0x3820fcce8b01c1 0x18d407041fb9b12 0x73e0e780e083fb)) (q (w 0x382100c25d0ab9 0x97428c42058c36 0x85638680e0841f 0x382117c46301c1) (w 0x48c07042318f2a 0x87e10f80e08247 0x3820adc15b01c1 0x27407040c38186))))) (q (q (q (q (w 0x8ce17880e0813b 0x3820a3c14701c1 0x15dc07042378a3e 0x90624580e0847f) (w 0x38205ec0bd01c1 0x2cf4070424987da 0x49609280e0849b 0x38210dc21b01c1)) (q (w 0xa6407040d581aa 0x96e27480e084a3 0x38212ec6a301c1 0x2640704085810a) (w 0x63e0c780e08133 0x38205fc0bf01c1 0x326c0d940e184a6 0x6c000881b04a7))) (q (q (w 0x94e00d82528003 0x3812000c0150001 0x76200ac001000a 0x7dc0f8838b027e) (w 0x33b41b6837305ca 0x2ecc371898901b6 0x2ac41384eb0e22 0x207c411882b102a)) (q (w 0x5b42de82270582 0x20bc41a881d078e 0xc1c00080051b92 0x2eca09fc0150b92) (w 0x1aa0ecc35101b6 0x1fcc1a6852f071a 0x177408787af03b2 0x2ac41384eb0e26)))) (q (q (q (w 0x207c4148823103a 0x5409f85c90002 0x4002882f106a 0x89c2e285ec827f) (w 0x76622185c30b76 0x20dc1c78ac9150d 0xb041e38aa303b2 0x207c40e8837071e)) (q (w 0x141838dc9027e 0x48401e425f8002 0x317c38c89e90452 0x207c40e8dc9106a) (w 0x144148001000a 0x8a441242618002 0x2b2440f838f0c3e 0x1440e883704c2))) (q (q (w 0xc1c09f825f0002 0x97e1e38078827f 0xf2130c0010771 0x4243718a1500ce) (w 0xf5c09587110232 0x99e19783070586 0xf6c1408abd0e8d 0x7c407642698e22)) (q (w 0x3844e28e070282 0x99c1c582690dc6 0x176401387bb003a 0x3af404982c1065e) (w 0x4ac10482c281db 0x257c086812d032e 0x24fc2048345007a 0x79c341823f01da))))))) (q (q (q (q (q (q (w 0xc1c0008a671d7a 0x97c130832f027e 0x7c66aa80ed827e 0x1ff429381790cf9) (w 0x1c243a8896f0a26 0xb04096812b06e6 0x229c4648db1118e 0x2a0c05585c90002)) (q (w 0x1d84212856e84bf 0x2ecc0cb8dd31d2e 0x22bc275871913d2 0x4b2134ca830156) (w 0x144c086826f8256 0x22bc1348631038a 0x172408780011162 0x1c444fa8a830156))) (q (q (w 0x2ba4113825f09d6 0xe9c11f89d90872 0x4fc0f883c702da 0x3a4137410d860e) (w 0xb0470380e1021f 0x13ac38886e3021a 0xe9c12f8093065e 0x276421c8ae9044e)) (q (w 0xf1c0b68307047e 0x2042086c13f03e2 0x2464096834f134a 0x43445e892711fe) (w 0x2a0c2e480ab04be 0x89c4ec8439047e 0xf1c0b683a715d2 0x436183813f03e2)))) (q (q (q (w 0x10240b6c2290079 0x65c03341c5860e 0x1e3c10486b9142a 0x471f8bd70f32) (w 0x2f9c08441f1865e 0x163c17987eb032e 0xd2c570891503e2 0x24fc3dd80bb007a)) (q (w 0x4340f381c5004e 0x8fc130832f14ce 0x3af409f8093060e 0x37c1ac41c59aaa) (w 0x97e09f81c503e3 0x97c134c0011cc5 0xf4653811084df 0x172408683070452))) (q (q (w 0x714137832f04be 0x11b2086c25f1c42 0x4820e2c08301be 0x1c64341825f93d2) (w 0x136c387894b0d42 0x299c130832f0812 0x40768229007a 0x35540f38307021a)) (q (w 0x1f6c4408da281db 0x184c64787fd032e 0x1aa137c52d060e 0x1ee43fe805f0c7a) (w 0xd43ed819f032e 0x231c45386510b22 0x9c600085dd03f2 0x17c31e862d0f71))))) (q (q (q (q (w 0x22040cb819f0ffa 0x1a6450f897104e2 0x1d6c3ae86b70d72 0xf426d8a990ec6) (w 0x231c296826f0452 0x4fc18385dd03f2 0x232446780ed0bc2 0x4453810d11ae)) (q (w 0x194423883e880bf 0x366474f87cd0c2a 0xe243c781970332 0xb0c070863d0716) (w 0x41f5812d0256 0x21a4049832f060e 0xb0a070c8bf0582 0x204c52b854d021e))) (q (q (w 0x3d42b6410f865e 0x43c0cb87f102a2 0xc1c070803d07be 0x251445f8093065e) (w 0x1c6412f8a7281c3 0x204c52b878d1a26 0x179c1794151865e 0x65c3f881f91236)) (q (w 0x8a401e83df02a2 0x43445f894501c2 0x4fc11f805f065e 0x2b8445740e1860e) (w 0x546049800105d6 0x22bc4be858f05e5 0x1fec0cb81f90fb2 0x8a401e8e1d0d9e)))) (q (q (q (w 0xcbc07688b702a2 0x384183813f00be 0x76416f891282a3 0xf1c16086130072) (w 0x65c2c8800683b3 0x4843508a731226 0xf426d8d131c7e 0x25c44f481d90452)) (q (w 0x1c64371877f143e 0xe3c38887130e2a 0xc1c07081511bfe 0x17c197810d027e) (w 0x4843508912800f 0x17740ec8a8f09b6 0x1dfc50f897113d2 0x1c4c38a87190dc6))) (q (q (w 0x205c6ff838f0e22 0xcbc086800713be 0x89c2ef400780be 0x2ec06c80af025a) (w 0x12ac0358cfc8177 0x22c40cb880714e6 0x16445eb40d9921a 0x1f946bd80e1806a)) (q (w 0x2ec01e8ae101b2 0x26242ee823f0d2a 0xe3c38887130dc6 0x22c449089291bfe) (w 0xc1c02f832f000e 0x1bc2003c10d027e 0x262409682290256 0x25441c783d70e22)))))) (q (q (q (q (q (w 0x17e11f88ff11aa 0x1bc402383f90e11 0x65c09588111d42 0x24dc4328ab1025a) (w 0x8fc47f8951071e 0x249c01e805f1596 0xc1c09f810d117a 0x2ee000800711aa)) (q (w 0x65c0958ea1028d 0x2b2c05d8093025a 0xe3c01e88ff00be 0x8fc0868951117a) (w 0x4fc00388d5124e 0x12202fc001060e 0x11540cb83fb0c4a 0x19bc21184d71afa))) (q (q (w 0x2b8448c8629197e 0x262450f89e90126 0xf5c38887130e32 0x1264a8838f124e) (w 0x11c463b8e0907ed 0x2464312806b0e26 0x3a840cf87cb15c2 0x249c04981971022)) (q (w 0x25441c7893710ca 0x51c57086248177 0x2ec04981971d42 0x124565832b064e) (w 0x3b42f0813f00be 0x254445e838f124e 0x400388d5021a 0x1e00389430bba)))) (q (q (q (w 0x26c001843b0ae5 0x1264178e830b92 0x19bc6af85c50c19 0x1a1c2b9852701ae) (w 0x17e41b8823035e 0x17c3e8872501c1 0xe411d8229007a 0x1b8c3bf8a1f12e2)) (q (w 0x1c4438987151062 0x20dc1c78dff0bb2 0x20bc40e80070092 0x40028dc9103e) (w 0x7c45334049860e 0x2854033405f8092 0x99c3888a8d0dc6 0x67440689b10f1a))) (q (q (w 0x8fc2ec80270f76 0x68c1dc832f060e 0xd40f68df68177 0xb0c1b88a8f044e) (w 0x1b8c4c48ae11a52 0x67452c82d90e22 0x68c04980bb0fd2 0x17c0f880010772)) (q (w 0x80202fc049000e 0x17c0018ebd034e 0x17e02480070002 0x202c694853500d5) (w 0x8a2035c9450f8a 0x19c4a5803d0072 0x68c0d3806b0bb2 0x1dfc4b88ae10d06))))) (q (q (q (q (w 0x1c4c38a86e3142a 0x67471a82d90e22 0x299c1dc832f0126 0x19e18380011d7a) (w 0x218c2e28c3d1221 0x67446384390ffa 0x7e4049846b06b2 0x1ae00088a711ae)) (q (w 0x30840628ad302d9 0x68c0ce87d91c6a 0x1c443898a15143e 0x274206828107b6) (w 0x22fc049835915c2 0xf205dc32f060e 0x1fc411483590d02 0x1f8a06bc307021e))) (q (q (w 0x31411387cf14de 0x8a467b803d1bee 0x3662068093060e 0x36439080391a51) (w 0xd6404e84391ba6 0xc1c049846b15c2 0x1dfc50a86e3065e 0xb6438a89710e22)) (q (w 0x1c4450a81a301ae 0x2ec0ce8e3505b2 0x12402f806700d6 0x1a46944039800e) (w 0x233c45b83c70e42 0x38aa033c0010bba 0x1a457083670326 0x244c29a805680d7)))) (q (q (q (w 0x674405806700d6 0x1c4c4c489f5143e 0x233c4a28dff0e22 0x17c01c85dd116e) (w 0xe602480070002 0x20d40f880499aaa 0x15e00080050072 0x17e48c81831021)) (q (w 0x2a6c570819d0872 0x15c4a888d50126 0x1441a88bd000e 0x177402480390002) (w 0x2602003c0391286 0xe64c98d151c9e 0x110c112854f1801 0x294c12b81888093))) (q (q (w 0x202c02489811226 0x1c31c803d01fe 0x1041164057860e 0x15c2ec880d0092) (w 0x299c16080ff019a 0xc1c0038639007a 0x12416380068093 0x11a024c2611c0a)) (q (w 0xf5404880579a52 0xb1c0cb8209033e 0xee453380070092 0x302a033c5d90002) (w 0x1be456f8bbf14a6 0x3d43bc8e07081a 0x19c3f489eb065a 0x18e401e82c70bb2)))))))) (q (q (q (q (w 0x299c0f38307000e 0x12404980010772 0x4240488be680cf 0x2eac341406b832e) (w 0x1de4206859515be 0x1fac55681e5065a 0x9c49f87bb00d6 0xee4160809300ce)) (q (w 0xb1c11f800114ce 0x1c0248639007a 0x15e42ff4049860e 0x3af402440678afe) (w 0x2e5433985728093 0x2a0c02480070006 0xe00382c7078e 0x1c32280391555))) (q (q (w 0x339201cce050582 0xe3c4e88407044e 0xc01c85d91296 0xee453382c1078e) (w 0x11a01cce050002 0xe3c2ec89810bd6 0x10458880010772 0xee47028039020a)) (q (w 0x299c1e380030002 0x17ac2f289c88073 0x1062ec89450a5a 0x3a44c486e70259) (w 0xe3c62f8b130e22 0x65c0b581088093 0x1eec024832d0fd6 0x1a0c020894b004e)))) (q (q (w 0x8fc0f383b900f2 0xc1c0008a670072 0x10675e83c70006 0x15a035c0ff15c9) (w 0x203202bc5d907aa 0x69c02b894b0432 0x674341863d0902 0x403c8639007a)) (w 0x1c02083c70006 0xb0401c830704c2 0xe00382c714ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,16107651127),(2,136352328269855),(3,16644522039),(6,98967590600839),(7,139102583791803),(8,1794187),(9,810742502202130478),(10,136355549495454),(11,100614307520609),(12,1080944732324888602),(13,1581239),(15,164713282907300581937537245383196120678425),(16,9003078576544293470322),(17,940939008212741659945257631770),(18,15237402448291596328967),(19,131952066846832),(20,100616656707630),(22,4381532844222440022505737640083539),(23,11476754478),(24,100616522227758),(25,14564114486),(26,11437526309087280939033),(27,117660295028871),(29,1013430876867494082),(30,14362787926),(31,13288742958),(34,20771641865699894035115444214281109538),(35,34759015660898587941142554),(36,393702715667657787947958591534),(37,8080218893171848110102),(38,123709756252294),(39,56081535696920),(40,87420772081710),(42,450406147259170843),(44,8744549410244383588488),(45,869297544567799922),(46,8892344074953620176926),(47,5030634334696762934595636183965755),(48,1117024661265236065),(50,648574425796845615),(51,203417369485362),(52,124259512303663),(53,1121496366464622615),(55,1121498023584948377),(58,63145469517485573458457559294058135641),(62,1187979),(63,968390481808998542),(66,1085467577566765102),(67,87420772114478),(68,1302667),(69,9597706286),(70,5829819724262903169071),(73,10671480878),(74,103915459821614),(76,614091105605122149400161222702),(77,1139547061341659250),(79,11806208971389616201745),(80,93469830922286),(81,65288783350142316842197135),(82,981886983817388059),(83,1080987615492989040),(85,139104395944130),(86,596755109130037024306250653755),(87,819748600200347694),(88,13652184952041921724466),(89,284757040223120367769810034722),(90,8043492053602328338479),(91,1017924578943516719),(92,1000352269497798014158997151778),(94,130872344585080844925001750),(95,968374533319565358),(97,1116995523334570030),(98,12618117929805699014681),(100,7157994304219489812526),(101,134702389682331),(104,139104932995288),(105,74962293209700663739490401),(106,123707340152878),(109,8892141388778313203742),(110,1139543211977048258),(111,139104865886407),(117,95118897037358),(119,101716235460654),(121,2810231492345568855069737275295586036127883290),(128,14429511726),(130,138554573078747),(131,7932973744041330139274),(132,716157013416009774),(133,103367400738063147178860569),(136,15033172015),(140,118208171556999),(141,14362820694),(142,963870386017198219),(143,7896026205551691227270),(145,1139543209157746734),(146,6490762300004344983617753751863326),(147,80273945772062),(148,6937208072120736654353789046415415),(150,87421510402094),(152,136905372827849),(153,102814673125422),(161,284754017687187867269845041178),(166,58639654475795856079536174),(172,10552379831124628979743),(173,136351992184878),(177,6789226075724130082862),(179,10134544430),(180,129755929518126),(182,12214747222),(184,309521584070576447408053084194),(185,132502560841774),(186,100617126207534),(187,1085468126920122414),(192,1138734),(193,72842392727668087547453469),(194,467997858884264295008499187759),(195,66196584740194986375766131),(199,909827191696637998),(200,68311208714753519209463854),(210,7084346955458032042031),(213,1049438780548005934),(217,100066228879406),(219,139103388934190),(222,1139543212044017710),(224,15167741998),(225,123707273224246),(226,1139547061341118609),(227,11806790008310522642478),(228,108862255489071),(229,203417369329699),(230,103366643630126),(231,7342646401887424823342),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(237,873793445264703622),(238,873797843311214726),(239,86870948790302),(241,100615985487918),(243,16107962464),(244,129757540212782),(245,1139547611097301186),(248,1139547061341118510),(250,1116992771199459367),(252,14698143790),(253,7158142938402234974254),(254,1085466478256726062),(255,963870935370252352),(256,9335137989766394544175),(257,1139543212111069356),(258,134702725242926),(260,72542633564357351910645819),(261,2535548817784198423378719775211526),(263,76473708761158928214941743),(264,41875225666772935467006134626581471254),(265,557134680053386916845965181064),(266,102816552149038),(268,4612095891077415190557),(269,3772981326741597458334482080841774),(271,8892398124745010528302),(272,1237127),(276,1761394),(277,1342104577746755594),(279,1135039062660833326),(280,1135013221519966254),(281,124259512229934),(282,3210102802481504575514),(283,1121528811856470062),(284,6899902026121064046707),(287,100066229575726),(288,716152614362857518),(289,102815478431790),(291,136905372541104),(292,842273195406966830),(293,14315123814493904920648),(294,100067370704942),(295,8301854571868054609943),(296,12953428014),(297,12953313334),(298,842266599142613106),(301,869297544232149038),(302,56520492093217505175519263),(308,12482773039),(313,136905372278830),(316,3394610782210705539094),(325,37783211917454912755327005),(330,792356585627828941553341571132),(334,247613398103517339262421909510),(335,9298239983722609852550),(344,76170370127762595951108143),(345,869298094323687600),(348,5239393280924345622554),(351,14351814606019314769930),(355,2039922),(356,11289920815357093109778),(358,9150566945894354174049),(360,102816485367922),(362,94905288935630121780789279),(364,1441218405574606903),(365,41210611658978166511178838177156390970),(367,14020088509750865256508),(368,819754100241612915),(371,8782565635006407006921443971874822),(372,1751918947952836614),(375,9150296712868308394014),(383,139102986379445),(397,2332717292293651395036583345496090),(398,102816283836462),(399,1414224295265525810),(418,544997683224911928),(419,1134992874849968189),(420,1499250),(422,981871590654828571),(424,1139543209023873138),(428,13288857646),(431,27506272499037494252396573),(432,9150449855604658192552),(433,12550758446),(434,134705409581170),(442,14942272545964605792262),(445,15235178610),(458,15089702383366206349318),(465,2515266397298923014271456770277404),(467,136353804632179),(472,963874235381686358),(476,16107700288),(483,1859699),(484,14942074387581001416719),(485,34760011924705551143452694),(489,8782592878151301594139630334492694),(490,79172421034033),(496,15201202550773159305241),(500,299613227610234533879222730786),(503,14429511695),(506,963870386419859479),(517,116561924391106),(520,23757373539),(524,117661301801154),(531,1441254689458290734),(536,14429708423),(538,986399381619105906),(539,8560262138233877758119),(542,9187564039927309598914),(544,1017933926671949939),(559,8892393559568301957176),(560,4237311745521495003114192187113910479922520098),(562,16980517033),(572,121510196109427),(582,64987621918987124745617555),(587,75264192573692292235722867),(588,4611951758295274070038),(590,8080637785666051260531),(591,6936818044912748806259),(594,1747451637511389201),(598,8043645190834743615543),(600,13087531054),(603,2040035),(604,8892375600152152965314),(605,14698078355),(610,2213875024314985824278),(615,5111721883151140672952913604591638),(616,14698602650),(629,11807055750379109621815),(630,9335065932174169137346),(632,977399330331181209),(633,851280397144834163),(636,1121515617918664857),(637,3481903),(638,136904298930370),(641,9187564032779477336240),(642,3210102802481504575502),(643,2535548817784198423395765091368994),(644,6899902032168378056819),(651,1139516821147566234),(656,1666451723256750181),(671,7870515857365382719099762832277538),(672,1103484175300837491),(673,37783174906860529969782809),(675,6510963002542203947807878729392159),(677,986406529451647123),(682,102815679758382),(683,8744553896798023327803),(687,1135030266232520905),(688,950359589014364275),(689,1654919),(690,1794246),(696,3209985700643714883598),(698,9731956782),(701,124258371461166),(705,111610229211183),(706,986394980821057670),(709,4612208495362153349176),(710,132503030603822),(721,13282160193960348811304),(736,1010262439826583786834803482646),(743,16980222122),(746,15201202550773226414105),(771,36574249204354882658844697),(772,8154433776309922652310),(785,132506319167534),(789,10552519497145680912406),(795,8265123232001669980187),(798,1135012671697158205),(801,132506319429812),(807,7933045819780329840787),(809,2398324453952576544793),(811,76472048338016765945921694),(818,12766061192959392145434),(819,1950089428668399638),(824,2535600811265774694448609651712017),(825,1121520016837673154),(827,12618117929806504124441),(833,16107913306),(834,132503030833198),(835,1013429226861772953),(836,14315123789751604543522),(838,156547004439992124269309886307612993249306),(840,15089887040847405711394),(841,3449143),(843,3514655),(844,3547451),(845,37782916774058281973399612),(846,614085966415816501892018495552),(851,93695994163116321102151711),(860,3547447),(864,9150593972441799458873),(865,3547423),(868,1139543211440177346),(869,98968060395688),(870,65893357062023359596052636),(875,4543799549295909006867944270192662),(877,65893098771575330949005467),(878,1346594981489491974),(880,3383599),(881,3383607),(884,3219763),(885,98967590625448),(889,14430060714),(891,2066283061724846407694),(894,123709622509771),(895,1117025213840326871),(896,3350841),(901,76169411027718040785748122),(907,2398328957551734112270),(909,3547457),(911,3689727158897085054986),(913,3318087),(914,9150296712869919252510),(917,16107405340),(918,1400971),(920,1288077325875011598),(924,80273610948710),(925,1008923974476546137),(928,14362976450),(932,1085473625149415595),(933,1013431425616593053),(934,2842911),(936,3514715),(943,1288077325875011610),(946,1116972981198831736),(952,15053047625036465766440),(954,53337808909396279935152094368141361167),(957,96768433111086),(958,117661972414599),(959,3383667),(960,3416435),(961,3449203),(965,8892375602351176343746),(974,238048629981232),(981,120411087536322),(990,1121499673859096746),(1001,810742502202212376),(1008,1441187618577784849),(1019,3579082731499056414794),(1025,37783396443450692887576605),(1035,12482723887),(1036,869298644481982494),(1052,37782510941183410327478320),(1055,819735405792378934),(1061,123617277192009961460531234),(1063,873801694353686574),(1067,1008886590141939808),(1079,1080969475833340048),(1088,1116998272919207993),(1114,837768498281513018),(1126,5111466836370108868436161806442513),(1135,707150362641645626),(1157,36574286124867380446683161),(1160,136355617013960),(1195,3383583),(1199,1117015863091576921),(1201,2398346971400487780369),(1208,3449209),(1213,34760196396652087829258262),(1220,3383611),(1221,9298140883638609731611),(1223,1080950781651984414),(1226,4464634531777360625712),(1238,1364638519540310030),(1239,10551947485560669921311),(1242,97318255845422),(1248,68312352435422230622732334),(1249,12765561280206010277919),(1250,11437526296992653131814),(1251,15385147571205372076092),(1252,4612172457769041354800),(1260,139104396001482),(1261,2398346971950243561486),(1263,16912449583),(1265,1139540460647653546),(1266,9597493345),(1267,3121439),(1268,3514721),(1269,1008889886260535383),(1270,19647110851797799667941390),(1272,37783396492986988710199325),(1273,58034269161203918065491990),(1274,3383643),(1277,2580767),(1278,136905372278929),(1279,1134987379708313724),(1282,117661167534155),(1283,2398324453952576495638),(1284,2398324453952106733582),(1285,1292563883072208918),(1287,3449175),(1290,3383639),(1292,842268248410013742),(1294,9150593984536427307062),(1295,3416445),(1300,1139516821147631770),(1303,3579082729848245289008),(1311,3416411),(1315,12765664863547799822362),(1317,117661167575174),(1319,9597673518),(1321,981847947531182163),(1326,16712040618),(1328,2398328957551734079502),(1331,16107651130),(1334,58639839069354975732777094),(1336,2398324455051618361358),(1337,1135030266030686301),(1339,1441187618644942865),(1342,623979813995205886171513348118),(1345,195),(1347,4612208486566060326968),(1353,102816753819802),(1355,72844274448711835198390328),(1356,1585333595798208599),(1357,13557293102),(1360,13872496542762679066649),(1361,9298275992726473170974),(1362,16175169585),(1364,16710942806),(1365,8053899350),(1374,11208343687),(1375,13651153631026661179442),(1379,76170591763467142023053466),(1380,9298167939323516395550),(1390,15167873163),(1392,1794190),(1393,15167774859),(1396,139104396001450),(1397,1666466560019808306),(1403,34758831188952601950732314),(1404,106112603701272),(1405,7896044216647773003834),(1406,1080987066475610142),(1407,7084369466306188484638),(1410,4464359791307088150553),(1417,37783174906860530037088278),(1423,11585073225236054728730),(1424,37782916774041236120223758),(1430,213860112490506),(1431,139103322202328),(1432,12618090910408166268950),(1451,132506319282349),(1453,309519770017737215012013072406),(1472,134702725243050),(1475,12765709902292852490266),(1476,1269899),(1480,8892393559566422908984),(1482,16980394189),(1488,65289853400927223210492040),(1497,16980517040),(1498,87421510402187),(1501,4611978784841981575194),(1505,1008927827197239452),(1507,1139547061341454524),(1508,4612208495364301086808),(1510,1950127362490695709),(1511,29319808829440772280672285),(1513,819754099772031030),(1515,4464580488581832212536),(1516,869297544366366874),(1520,1121523865061097589),(1522,12618009843414642122777),(1523,981886983818403975),(1528,16913399932),(1538,1139544860908806301),(1541,12618009843415447429145),(1547,16175087821),(1550,4381495706021261461097490666356870),(1555,12765709898993713274909),(1566,132506990485703),(1567,132506721984657),(1570,102816485294234),(1592,1139544862318362829),(1594,16107618358),(1595,1441220604597854256),(1604,1022419930287661190),(1610,1860098252708995154),(1613,12214255663),(1617,128106662256808),(1619,72846488039973085749190712),(1620,34760011924705550136500246),(1621,103366643761299),(1622,9298140884736309698590),(1624,1851531),(1629,65289890366482862352572564),(1630,132504104607790),(1631,1585335794821455960),(1632,1288079523287638030),(1635,14429593735),(1637,64684246675850311099629582),(1639,8264825944946160115767),(1641,309519770017737200168606097422),(1650,15168397482),(1661,1008906378531954727),(1664,8043496572600890507354),(1665,128107467563142),(1666,103366643605651),(1667,119311374540934),(1668,15168282794),(1676,76170628652458287556034715),(1684,981870487519322139),(1689,864790096045736000),(1690,4543646026293627706599692049244219),(1691,4464634536726975152184),(1693,986399381686542483),(1695,102816753819818),(1698,139103389049005),(1707,7158178974346951868550),(1708,87421510402183),(1709,13490069639),(1711,1135028616763613340),(1716,1139547610761617589),(1719,14362951880),(1721,139104597450940),(1729,1117015867252736089),(1736,114852565094406981922816029),(1741,9150449852302700060736),(1747,1468229559589068806),(1750,13490184327),(1755,12765664862997775466522),(1757,9187577554574280925337),(1760,846818694760842776950768074774),(1763,1794183),(1764,9150449851754554531870),(1765,8043492070650799120522),(1768,66800641758581733673123996),(1769,132503030800430),(1771,981871590655615111),(1775,9150666030035837517881),(1781,1017933925195325608),(1787,93469629595694),(1788,7084369463005371957271),(1790,14698594504),(1793,132506721984681),(1794,16107421726),(1798,8264983604474263158880),(1799,10603585566),(1808,16643981359),(1809,98967590600806),(1813,14698561690),(1814,5608057922228349820951),(1817,11437373169657520111647),(1822,1288055334031802385),(1828,6973711525362110013470),(1832,74960116241692341310070841),(1834,14765744275),(1835,963853891262005337),(1840,16174915754),(1841,12885426223),(1843,819742000445841431),(1844,7651336278),(1860,36573585121568230725640221),(1879,9298140900131283918875),(1886,1966127),(1889,10200932376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f201ccb9503d5 0xe2020c32d01e2 0xbc0c740399506 0x17ca017c4470116) (w 0x15e2e5843f02d2 0x17d203cc639000d 0x15945708ca3136a 0xc2218ce504e6)) (q (w 0x12943db408b800e 0x32ec207803f05d2 0x3946b784390796 0x22ac45988410816) (w 0xc0c0bf403f916e 0x8dc2af8dbb00da 0xd5c01f80e30b4a 0x4ec09b8273116a))) (q (q (w 0x135c36b82790256 0x14b424084d515f6 0x188c04588af099e 0xf1c01c88bf1162) (w 0x604003800300ae 0xf407f88b70bba 0xfe40e8079060e 0x140a036c4011bf9)) (q (w 0x15c1e3806d0466 0xc5418079000e 0x3abc240868c8117 0xb0441b89451236) (w 0x23245ad88c68123 0x17cc4da846c813b 0x2ee33785c514ba 0x1c1c0fb86930d4d)))) (q (q (q (w 0xb04262836d072a 0x87c5f040bd81fe 0x89c12285bd0cd6 0x2ec2e08691017a) (w 0x13e43a287a91976 0x20143f183d301ca 0x2144487890d1226 0x10045418057078e)) (q (w 0x150c1c782c10932 0x2c4c193832b064a 0x2f6183803d01fe 0x2f44d789fb05a9) (w 0xf416080ff013a 0x1e7c05d40bd860e 0x1bc1b68cbb1312 0x171434d406f844e))) (q (q (w 0x2ee2e185bd0872 0x32fc22584d90e3d 0x5043a889e90a1e 0x89c1b681430e12) (w 0x209c1c784810176 0x20ac40f8829195a 0xf1c01c84a1017a 0x2f6183803d0582)) (q (w 0x27640f80ff0139 0x94428890f0415 0x4e409e81350c6e 0x272402387111592) (w 0x171404e838f18ee 0x140c20d81310502 0x22c04880bd0816 0xf1c01c80011506))))) (q (q (q (q (w 0xc02b803f0582 0xc1c03c803d000e 0x1e6342824c804b 0x135427c83f512f5) (w 0xac4467408b807a 0xfc01285dd00d2 0xc1e380390002 0x292c1ac4025800e)) (q (w 0x40c120403f97ce 0x65c01f812d0212 0x2bec07a84ce807f 0x22c4183803d0fb2) (w 0x11ac2db80ba813b 0x65c01f863d0262 0x22bc240852d013a 0x24c00088b1117e))) (q (q (w 0xe401281f9047e 0x18e401e8003078e 0x199a01fc307000e 0x1fc43a2832d01ea) (w 0x262c18d409d8252 0x2740cb863d1026 0x235c494891b0902 0x1ba04ec2c10002)) (q (w 0x2bc06085b70262 0x4b45f3816b1536 0x65c27c8d0114e6 0x231c1c78049095a) (w 0x8fc25880930002 0x274160807900ae 0xc1c31c803d007e 0xf1c01c802503f2)))) (q (q (q (w 0x25ea037c0070006 0x65c3ed8df909ba 0x112c59640bd8ffa 0x143c03381cb0a7e) (w 0x1d443c187110f3e 0x1c2438389890282 0x2ec113836d0286 0x86429680bd071e)) (q (w 0x65c66740678902 0x19c46488070092 0x27403784810432 0x18e401e803f0582) (w 0x940fc83070002 0xc00383c70072 0x1a6418f8a5c807f 0x143c34d87530b8a))) (q (q (w 0x22452980b70872 0x244c1e386451556 0x22dc00088cf071e 0x251448982c10a5a) (w 0x177403488b71242 0xf1c01c8025007e 0x1c16380070006 0xfe2c68084804b)) (q (w 0x9cc21e8deb048d 0x1d1426540499506 0x10dc50380410b32 0x1f6412385a50502) (w 0x9e405281af0e96 0x207445780ff0902 0x9cc00088b7114e 0xc1c31c803d0a4e)))))) (q (q (q (q (q (w 0x231c07f8ca88083 0x1a5c3154067903e 0x2c7c02e870901fe 0x91a037c34d1abe) (w 0x1bc3a581310aae 0x1040338091071e 0x7ac1838639007a 0x15c33985730a4e)) (q (w 0x941e380491506 0x10600080070006 0x19e1108be71ab1 0x357c03386391495) (w 0x124020819d06b2 0x15cc0f58001078e 0x1c54180570ce6 0x1c1638003004a))) (q (q (w 0x177405a88ce8083 0xe4000881713be 0xf1c03480070006 0x98c57b406f8082) (w 0x34a43f48047065a 0x205c0d185dd119e 0x1a4037819d0c7a 0x10400083c70072)) (q (w 0xb1c0038003004a 0x7e440f4003800e 0x960318a9a800f 0x83a01cc4430939) (w 0x11841ec4041834e 0x4b2023c7110f3e 0x14551406382ae 0x12e463840698002)))) (q (q (q (w 0x212c3b8406f87fe 0x58c17f821a810b 0x19ec12085410062 0x24c0bc817b028a) (w 0x2f9c6cd4091825a 0x400288c9000e 0x2f9c03081e6800f 0x6dc04881f900c3)) (q (w 0x78c09683c70382 0x24600a80030366 0x86a04ec00318e9 0xc40ba80eb10de) (w 0x40cc81450482 0x4b4030812d0126 0x38140c0809d03c6 0x40028091020a))) (q (q (w 0xd2440d4061878e 0x18400080050006 0x2441a481b28123 0x27431d80610006) (w 0x53403180c880c3 0x18e25880930022 0x5604e863b0029 0x36dc1ea879d0ea5)) (q (w 0x11ac1208439014e 0x824320811b0302 0x453383b90d06 0x24c0ce80d500c6) (w 0x4b40958061034e 0xd2400a809d03c6 0x18e40024015813a 0x18600180011036))))) (q (q (q (q (w 0xba44fa879f0a7d 0x3f403989c30a8e 0x334c240852d01f2 0x46c57088950422) (w 0x1ed444c883d00c2 0x7ac452838f007e 0x5440d800500ae 0x4446888b1122)) (q (w 0x140a030c003112e 0x18e467289b500da 0x1840388cd3112a 0x15c0f588a5071e) (w 0x224400a881b000a 0x225c000888d1116 0x141638003078e 0x18600180011036))) (q (q (w 0x357c0c186391409 0x222c4468049112a 0x1fe42b981eb114a 0x1402b88910ce6) (w 0x70c00a80011036 0x1425b800300c2 0x6cc00180011036 0x172406940498006)) (q (w 0x15e41a8017149e 0x15c41b817103bd 0x5c08d8a4f09b6 0x20d40248015017e) (w 0x15e0008005102a 0xbbc04c81af1abd 0x149c02e8a87064a 0x20dc034838f015a)))) (q (q (q (w 0x208c02b88290246 0x1441a881f103a 0xf1c02480150002 0x15c31d804880af) (w 0x17600a81f100af 0x22c445782db117d 0x34d44864061917a 0x2542031c9271252)) (q (w 0x1c031801700be 0x90423581450872 0x4b40128093002a 0x7e4030811b03c6) (w 0x1e024805d00ae 0x360c5dd82b91235 0x37dc1408197044e 0xc40ba8be703fe))) (q (q (w 0x46c03080070016 0x1740fc812b0126 0x15c0f1812d004a 0x1e02486410092) (w 0x341c52584011a31 0x11ac1ac843f0c82 0x4b40fc800701aa 0x15c049804903c6)) (q (w 0xd24024863b00ba 0x5675e80078092 0x40028e0f000d 0x1c0018c9a800b) (w 0x9613480068007 0x68c543833d0fd1 0xe3c30980ad0a4e 0x24841a48041128a))))))) (q (q (q (q (q (q (w 0x177445b8943002e 0xc00a80070002 0x1a000c025000a 0x371c5f34025902e) (w 0x19441c4031833a 0x19c48989450332 0x136c2368dc701be 0x942ee89431242)) (q (w 0x7fc08d808f000e 0xc400580090862 0x400181171ab2 0x7aa000c015000a) (w 0x18ec00140058e82 0x5c42b40018002 0x1e1b480008007 0x260008229001d))) (q (q (w 0x10d42bd8a4f03a9 0xd8c10a8443031e 0x974482400b8002 0x227c11488311bbe) (w 0x2a00ac00107a2 0x110c2bd83c70692 0xb3c000400b8002 0xc61688000804b)) (q (w 0x2024c3a50001 0xeb40004057875e 0x17e1b1800080bb 0x2030c1610001) (w 0x54c000406382be 0x19e0ae800080cb 0x2034c14f0001 0x554000406d8292)))) (q (q (q (w 0x2461d4800080e7 0x204cc14b0001 0xe04000409d86fa 0x29e1c18000814b) (w 0x2056c37f0001 0xe1400040b5876a 0x2f6003822a816f 0x205fc0070591)) (q (w 0xecc00040c98756 0x34e1bc8000819b 0x206bc00711bd 0x10d400040d99702) (w 0x38612a800081bf 0x2071ccab0001 0x90c00040e58a2e 0x3b650c800081d7))) (q (q (w 0x207ccd690001 0x34fc00040fd9526 0x41668280008207 0x2084cd3b0001) (w 0x1c1d1410d9032 0x45e7068000821f 0x208dce490001 0x61400041219ba2)) (q (w 0x4a60c880008247 0x2096ca6d0001 0x1c2c00041319912 0x4e63668000826b) (w 0x209ec49f0001 0x734000413f9382 0x50e18e80008283 0x20a2c9e30001))))) (q (q (q (q (w 0x7a4000414797b2 0x52e0de80008293 0x20a6c84f0001 0x71c000414f8aaa) (w 0x54e11c800082a3 0x20aac7bd0001 0x142400041579a8a 0x57e5ab800082bb)) (q (w 0x20b0c6570001 0x73c0004163884e 0x5ae602800082d3 0x202dc05b0001) (w 0x28a40004171840a 0x5e6117800082eb 0x20bfc2310001 0x3c0004037806e))) (q (q (w 0x56e0ad8000801f 0x20c0cc450001 0x30c0004183830e 0x6166ab80008187) (w 0x20c3c54b0001 0x4cc00041918492 0x64e00382e68267 0x7a0acc1590001)) (q (w 0x96c0004007800e 0x612e8000803f 0x3b40ccc0a10025 0x6ce21c818e81db) (w 0x6f60fd8a4f1579 0x1c5a0e1c101006d 0x34cc5e98071065e 0x32f4140819901b6)))) (q (q (q (w 0xc3b240db9ba6 0x29c41a287ea8007 0xcc34e8afd1102 0xe9c269864f09aa) (w 0xadc2338561018e 0x57407280710aea 0x4cc0a185c30302 0xf1c02f8d0902b6)) (q (w 0x2342063c3c702f2 0x293c076415b802a 0x3840c080b703a6 0x31c017805f01c3) (w 0x3240b0813c818f 0x375c0b8816a8193 0x1c429381910332 0x255c4fa818b0a26))) (q (q (w 0xee419781630e22 0x3247028c750d06 0x5e40db85c30872 0x17c1e380c30256) (w 0x62064c00b018e 0x664527829f13ca 0x4ac02d800904a2 0x540008e688033)) (q (w 0x381463a83b9065e 0x17c06480190186 0x19fa00ac0c7005e 0x55c2e8836502f6) (w 0x2d404e80310d96 0x1c40c8814f1bae 0x64200cc12b0316 0x540f340c78202)))))) (q (q (q (q (q (w 0xd7c1ea880c802b 0xee407f848113b6 0x15d44c78c750d06 0x4cc1c380b500e2) (w 0x17c2e18439014a 0x1d346db40c9878e 0xf463a868302b2 0x10e4064812b1c0a)) (q (w 0xf41e3805f0b86 0x541638639001e 0xf1c0bc40c98016 0x59c09840c98192) (w 0x32416340ed9b96 0x1c40994015802a 0x3260c4818d0256 0x80a00ac01503cd))) (q (q (w 0x17c57485c9028a 0x4f665e85f48263 0x19a432585390089 0xe7c1cd8a1f12e2) (w 0x58c2c587130e2a 0x246c4638613065e 0x11644a88511226 0x4ac26984670265)) (q (w 0x10e4287851308f6 0x119c2b0864e828b 0x4cc0a1818102ba 0xfbc4ff414f80be) (w 0x53c09580990316 0x1fc4278814514e6 0x27d406480e901e2 0x4388803d12ae)))) (q (q (q (w 0x398446b832f02c6 0x3a40a2414f80be 0xf436189f50192 0x135426d87a90f3e) (w 0x184c2968bc90cd2 0x5140a788a4828b 0x171410f813d008a 0xbc1e385bd0b86)) (q (w 0x17c06180790262 0x5160d585f4808b 0x5b20a7c05f197a 0x231c19781578002) (w 0x235a0b0c895029e 0x255c3ac8cbf01e6 0x8a401e84db02b2 0x4ac03c8131029e))) (q (q (w 0x1140b0802f01c2 0x2c00a805f0186 0x2e1c03881b281e7 0x1d6436189f50316) (w 0x8a401e8a990ec6 0x58407988a50a5a 0xbc02280e10256 0x2c00a80790262)) (q (w 0x492022c05f0186 0x1ea46e4881f0e36 0x171410f8669027a 0x30c1e385bd1546) (w 0x4c441b881b00be 0x4340a640f380f2 0x1bcc01e410d997a 0x27a45c38a990872))))) (q (q (q (q (w 0x494388871913ea 0x4ac0868dc9103e 0x32b441b80f301c2 0x30c022881b104e) (w 0x1e4098802f00be 0x552022c00b002a 0x184406c866b070e 0xc9425684f90cc2)) (q (w 0x171448d88c70002 0x1aec50f805f14ba 0x103c174400182b2 0x1364296824b128a) (w 0x132c28781370276 0x12046db8b310396 0x1e0450785210002 0x56435d86bd147e))) (q (q (w 0x170c21c863901fe 0x36ea000c05f096e 0x5543eb80d982e2 0x2ec3fb838709ba) (w 0xcc45284810a5a 0x18e401e82c7112a 0x17c25b85c30872 0x55406c87d08067)) (q (w 0x2ec3fb838709ba 0x32b441b84810116 0x4f40198001104e 0x170c01e821f0872) (w 0xb1c25b863914ba 0x4c402f8e61008a 0x6005801500f2 0x192c299853107d1)))) (q (q (q (w 0xe6c50f89710cd2 0x162c3898715073e 0x4f436088c902c6 0x16f430985c5043e) (w 0x24a442a8921078e 0x30c48680790262 0x1714590403380be 0x17c4038838714e6)) (q (w 0x5fc0a681ab003e 0x232200fc05f197a 0x4ac00f86c102ae 0x17c017803301c2) (w 0x1e40988929112e 0x107c207829c803f 0x4dc09d85330a62 0x36dc2878dc10996))) (q (q (w 0x1aec35e8a3f141e 0x10e407f81590902 0x12dc31c85c3007a 0x2434494801f058e) (w 0x20a4490891d10aa 0x4c402f8001112e 0x6005801500f2 0x17c0e180170185)) (q (w 0x2ec24088fc802b 0x52c4948a730c82 0x45c04e838703ce 0x70c0e08129030a) (w 0x24341e3805f0002 0xd2400080150016 0x2640ee40158002 0x18ec00a401f80d2)))))))) (q (q (q (q (q (q (q (w 0x5a41ac40018002 0xce11f80158126 0x612022c32f02a1 0x4cc0a18051010e) (w 0x4049813280a3 0x1a45c4801480d3 0x1bf41d340018002 0x51200ac6750ae6)) (q (w 0x60400a817903fa 0x50c0a085c30292 0xb82034c3c700be 0x2043c4f30566) (w 0x2b8c070406980d2 0x17c09980b706f6 0x13b41d3406980d2 0x1e2c2b9408b8002))) (q (q (w 0x22c0bc821f074e 0x42e181490a36 0x62c093408b878e 0x22a049c19900e2) (w 0x4fa045c06900be 0x1bf400a85730ab2 0x5242e18179074e 0x372c2694015878e)) (q (w 0x2bc23c817b08ce 0xe9c080878b0dfe 0x170c0a48015043e 0x1a401783c70002) (w 0xee200ac08b00be 0x1dea022cc75008a 0x1942045c21d042e 0x84c3ed888109c2)))) (q (q (q (w 0xa54467859d0116 0x372c07785750182 0x33436d819902ca 0x1a41c38057016a) (w 0x24061800b005e 0x8a401e805f0b9e 0x1af44b880150002 0x5aa04cc9570e22)) (q (w 0x2740b280cb0ab2 0x1c945eb40af81c6 0x2bfc40f82130b3a 0x3bc04580c1105e) (w 0x1b6c0498dcb0032 0x15c05a80cd0132 0x56c01e80af070e 0x400482290b9e))) (q (q (w 0xbc00a80690256 0x2602f80c30016 0xd8421f86871741 0xfd4015877d0026) (w 0x63c075817f012a 0x1c406381910142 0x4ac00080c90316 0x240bc80ed00be)) (q (w 0x4e005802f00d2 0x8c04885350e55 0x17c3418bf1008a 0x28fc50f8711070e) (w 0x4ac00986bb12ae 0x17c061800b00d2 0x6f414f40138012 0x17c00980e3013a))))) (q (q (q (q (w 0x26702802f0012 0x84c2b98d5f0085 0x375c6e581bf0d0e 0x40c04e805d0602) (w 0x32f406d8dd30062 0x4c4730803f028a 0x2c061800900f2 0x1a4095800100be)) (q (w 0x15ca004c02f002a 0x560a080138cea 0x19cc00a8013015d 0x34240a48179088e) (w 0x4004805f0b86 0x1ba009c00b078e 0x34433986590caa 0x5600980010012))) (q (q (w 0x50c0a2818103f9 0xbf409c401980be 0x154c25e86610242 0x6468c821f0ae6) (w 0x170c684814909fa 0x4004827300be 0x4c03c800b078e 0xcc00482c7002a)) (q (w 0xa407783228013 0x2d402b8dcb0272 0x3072009c05f013a 0x15cc06081031abe) (w 0x6e46e581650272 0x1f4a00ac1af0d0e 0x35c08d83b10c0e 0x5cc0df812b00ba)))) (q (q (q (w 0x5e40bb8641002a 0x4a404e82590026 0x34240e080c3030a 0xd241e3863b0292) (w 0x406a801b0016 0x1ce2005c05f0012 0x902009c06300c2 0x560398b8901aa)) (q (w 0x5400580510011 0x600580090002 0x2004c32f0ae1 0xc9c189400b9d7a) (w 0x1d245d940158576 0x1194375401981ca 0x2c1e3815f15d2 0x4e411180588047))) (q (q (w 0x2b840d885f50be6 0x403880770f8a 0x2a5a014ce230556 0x25140dd81ad14e6) (w 0xe1c6c8402b8556 0x287c0a380ad1016 0x63437b86bb056e 0x184c489802b1c5a)) (q (w 0x271c490402f928a 0x1fa41c381bb0d76 0xc3419983e5031a 0x184c489802f064a) (w 0x632017c2ab128a 0xac3f480f11416 0x33044f382de8057 0x2440dd880b1242)))))) (q (q (q (q (q (w 0xccc1f287e9070e 0xaac017802b064a 0x388c01489130c26 0x17742688943128a) (w 0x326c1e3815f0002 0x2c1d380230002 0x212014c0011c1e 0xdd4489402b8852)) (q (w 0x11ec2088e2b0ed2 0xc3c3bf8abf0bfe 0xf6c53087170e22 0x177442c81f304c6) (w 0x1932017c32f0c26 0x1e3c16c864b0056 0x2a1a015c32f0e22 0xafc2968689073e))) (q (q (w 0x5409d80f1009e 0x244c0c5818d1982 0xbc004803d09a2 0xac3718957065e) (w 0x216449589450c26 0x562f080010bba 0x331c03f848d0e71 0xf407487e900fa)) (q (w 0xc5c32987c5056e 0xc603b89c51c66 0x54038826b04ca 0xcbc103802b0dc6) (w 0x25144678e230c26 0x305c42c892b1286 0x8c2f080010bba 0xa400583c702be)))) (q (q (q (w 0x464d80011c1e 0xce2ee80008053 0xfe03b89fd0f89 0x13e42088aeb0cc1) (w 0x29c442587e90ed6 0xc9470188cf13e6 0x81c4958859062a 0x1a4c35d87810b4e)) (q (w 0x401f818d0d7a 0x298470188ce8087 0x98c03580430612 0x401f89fd0b4e) (w 0x9b411380a68087 0x233c4f98287070e 0x13ec18c82b71c06 0x63435e86bf0d26))) (q (q (w 0x27f43e2804300d6 0x251471185a7007e 0x57c01180010066 0xf1c00580290c86) (w 0x464d80011c1e 0xa611381808047 0x41c278802d157d 0x2c1435d87e90f02)) (q (w 0xb63e280011c7a 0x24843f48333000d 0x4bc40581b5035a 0xe9c2688913005a) (w 0xadc052872d1286 0x25144958859015a 0xd0c6d3810a805b 0x1da43b587230e02))))) (q (q (q (q (w 0x244c5298b310162 0x283c18c81ef0072 0x1aec35e87810d26 0x2aac665873101fe) (w 0x1dc01686450c72 0x305c2ee882f0f8a 0x74c6b982af003a 0x9417c82fb010e)) (q (w 0x2b407e872d056e 0x41e88049014a 0x8c17281e1078e 0x1cbc6d3401d8016) (w 0x283c4258b310a0a 0x1af44f9891314a6 0x32ec39880ff0aca 0x100407386391556))) (q (q (w 0x21640f081a50a06 0x1914467882f1256 0x460b84f906ae 0x32ec236402d878e) (w 0x74c31c8d5b0102 0x2b41ab802505f2 0x28243f484f9005a 0x20bc0f981ef04d6)) (q (w 0x460b8945119e 0x9b2016c72d078e 0x14b41e54039935a 0x11ac490840d0872) (w 0x1f1448981b908da 0xe4038807715c2 0x194c3f48aa901fe 0x60201cc9450002)))) (q (q (q (w 0x3fc4ed402d805a 0x9ac01683871552 0x20bc01180010072 0xb600e800b119e) (w 0xe60f08ca308d1 0x17cc01c85b70301 0x8c01682810bea 0xa601180290016)) (q (w 0x8c01485c901f1 0xbc13640298016 0xcbc1ed87110dc2 0x1c41358030805b) (w 0x1c443718001105e 0x2f2017c32f07b6 0x3dc07d80530dba 0x63438b802d03ae))) (q (q (w 0x305c4ab802f002a 0xf1c00083db0e22 0xcbc41788590016 0x7446780291286) (w 0x99400a402d928a 0x2c000802d050a 0x250c00e88cf105e 0x184422f40158052)) (q (w 0x5402b85c91ae6 0x233c0148943065e 0x177400e800b0046 0x560008c9b0002) (w 0x248200ecdc70025 0x291c405852d036a 0x744898a53184e 0x4ac3af86bb147e))))))) (q (q (q (q (q (q (w 0x14b403a8cbe8047 0x255c3ac86bb143e 0x19a42e289108053 0xec0da85271abe) (w 0x1aec50f80291242 0x18e44a2892b0bc2 0x2be43e240299226 0xa40c48e3d01e2)) (q (w 0x2aac309801d0002 0x251460b8023007a 0x5409583c7105e 0x464d80010bba) (w 0x291a00ec0011d7a 0x244c65f84d90a0e 0x29f41d08065009e 0x25c04f87e112c6))) (q (q (w 0x24ac42c812b0002 0x1aec51f88cf128a 0x8e4ab87590e22 0xcb45048263062d) (w 0x47c06080a28053 0x244a016c0810e72 0xb4570846b0cca 0xa43f484f906ae)) (q (w 0xf473380230f8a 0xf1c60b88cf15ba 0x1af434986bb147e 0x400a812b0316) (w 0x7bc0154029803a 0xa44a186130012 0x21642f08001007a 0x7446789451256)))) (q (q (q (w 0x54095818b12ae 0xac10683da8013 0x250c309832f0c96 0x25c438880090c72) (w 0x17840c586bd12ae 0x233c4a2892b10b2 0x2600a812b003a 0x2e2014ca530469)) (q (w 0x202c1a383c90eea 0x331c39c801f0152 0x244c2068029007a 0x1dc3e28ae108da) (w 0x1784172800900e2 0x24ac42c83c715ba 0x400e88cf128a 0xaa004c0150256))) (q (q (w 0x8c3e2401f8c26 0x1ac31c89fd007a 0x62c4ab801f1286 0x251449588590bc2) (w 0x8e103812b119e 0x2e1c07889f1009d 0x244c21c818904ca 0x2b84235895713ea)) (q (w 0x1c401f8943003e 0x2471182070046 0x21644958945119e 0xf1c0af85e1003a) (w 0x177400a812b0002 0x326c0008e0f0002 0x260008ebd0002 0x182408282210b05))))) (q (q (q (q (w 0x1b2420583a7187a 0x19e422e84bd03d6 0x17244ec80d30cfa 0x3af41e3800115d2) (w 0x2600480150002 0x1d9200acc9b0001 0x76008804b1b8e 0x2200fc63b0011)) (q (w 0x48c09a40238c82 0x12ec0268b2f0212 0x422180130f56 0x285433b40138036) (w 0x184c145804f07c2 0x244c52980dd128a 0x61439c89210026 0x32c44818c17002e))) (q (q (w 0x6c1e38943119e 0x2c00085dd003e 0x260048023006e 0x24009ce0f0001) (w 0x54c0e8815c8013 0x1d042b440178012 0x1254248817d0156 0x38ac2218e550212)) (q (w 0x8e0e2820e803f 0xa014c2211ab1 0x2431d81130112 0x202c0cb895e8057) (w 0x14b414389f11a6e 0x25143e2832f0c26 0x227446789211286 0x8c0ca80831226)))) (q (q (q (w 0x5c31c801f022a 0x42ee800b0012 0xbe02a850e805b 0x291a018c005074d) (w 0xf6438889f5005e 0x65c3e28347050e 0x136426b89eb033e 0xc44a2852d0166)) (q (w 0x21644678a531242 0x5c00f89131256 0x42ee800b0012 0x2482016c02d007a) (w 0x2ed4001801f059a 0x2c004802b0c76 0xa401680010bba 0x2e2439c40038012))) (q (q (w 0x2200fc00900e6 0x11c5e6402b8862 0xd1c26c875313ea 0x22740598a47128a) (w 0xac01b89030062 0x305c297840b0942 0x216446789211016 0x4ac1e389131256)) (q (w 0x7c6d6806d00ce 0x2400085dd0006 0x6475e40038016 0x61a00cc175004a) (w 0x184c485401f8886 0x25144a1895f0fd2 0x29cc2ee82531242 0x66c31c8019003e)))))) (q (q (q (q (q (w 0x68400d8001002e 0x6600481190006 0x7440ea85830b85 0x240398b890002) (w 0x6600480190862 0x110c56383c70881 0x27ac0594025801e 0x177448988591242)) (q (w 0x40128a730342 0x6c00c803d001e 0x9600480030336 0x6c5da81a10239) (w 0x244c42c80b28057 0x248400d803d0e76 0x6840078a730bba 0x64012806700da))) (q (q (w 0xe00180090002 0x660c281d1016d 0x202c3e280231199 0x3af44a188cf1226) (w 0x400f86390bba 0x7e0048003034e 0x159407e8d03092d 0x33c0c18135074e)) (q (w 0x2471584431caa 0x83a011c0170006 0x1062012c001000a 0x14d46af8711192a) (w 0x25142b9832d14ee 0x202c52987c50fd2 0x13f444e88cf1226 0x94001803d0002)))) (q (q (q (w 0x9401183a7005b 0x7c2ee85db004e 0x2400181a70002 0x24001819d002e) (w 0x7e0208ebc802f 0x6740898123026a 0x2240c2812d0032 0x2400080170c76)) (q (w 0xa400440178006 0xc00481a3002e 0x660d48008802f 0x27200bc0170006) (w 0x76c0e881dd079e 0x1cc0368b8903a6 0x3af2011c009002e 0x7c0008639000a))) (q (q (w 0x6a400480030002 0xb2002c0030012 0x431c863b0bba 0x1b40018067034e) (w 0x6a40058009002e 0xe9a00bc0090006 0x23c2368417006e 0x5c00280090046)) (q (w 0xc0d180030032 0x1611480038012 0xb1a004c0030691 0x329c41a40178006) (w 0x200cc5c91052 0x23c2c2401f9cc6 0xc2218ae101be 0x9671080008047))))) (q (q (q (q (w 0x265423486110041 0x98c15b840d08f6 0xd418a80c5098e 0x2e442ea86e3142a) (w 0x2c00080f509c2 0x7c0128005007a 0xc1a480171102 0x464d80011d86)) (q (w 0x33ea010c0030692 0x72012c1f50096 0x76001844301be 0xccc57080710ae1) (w 0x9400e87e5124e 0x6c1fa803d0002 0x1a012c0170042 0x24844898333179e))) (q (q (w 0x1fa449588591286 0xf46c180250bba 0x6c00b8001000a 0x16c00640078042) (w 0x23415582a90b6e 0x11b461f85f50bde 0x10342cd84690392 0x1d143cc84c90ca2)) (q (w 0xc114803d0002 0x9ac01a400d8036 0x3436186b9031a 0x250c72b83331d7a) (w 0x93c00b80010fd2 0xc0038229007a 0x383c01980210036 0x6c0008c9b0002)))) (q (q (q (w 0xac01140078042 0x36003802100ce 0x168c05f86e90ed9 0xc540f7861d0842) (w 0xd455088030906 0x3d46058be50666 0x244c35c8a1512e2 0x1fa44a1880b128a)) (q (w 0x176c3b187590eba 0x34539856f0bba 0x3c01e8d830222 0x6c0008017000a) (w 0x8400180070336 0x340d48020801b 0x8400d8015000e 0x362b1883e800f))) (q (q (w 0x215a007c0ff0039 0x37c008800f0ac6 0x1401e80030886 0x37c00680170026) (w 0xd2400184430022 0xcc490400d8006 0x38cc6538cfa801f 0xcbc27587110dc6)) (q (w 0x8f408740118b92 0x28bc19d83371ca2 0x19f42938b9108ca 0xc3fc8351016a) (w 0x20f400b85c90cc6 0x2f0c33e401d9132 0x14bc5178387178e 0x225c2e4801d02de))))))))) (q (q (q (q (w 0x5c0028a1d112a 0xf47108011154a 0x1724000801f000a 0x460058017001a) (w 0x372400c80050079 0x2c00b8011103e 0x1ec13581928023 0x136c65f89ed0ec6)) (q (w 0x24844898945065e 0x407f80331286 0xf400f8c9b0006 0x440068001000a) (w 0x260048013002e 0xc000809b1d79 0x6e42ee8a7c8023 0x1401e80ff035e))) (q (q (w 0x5c00380010022 0x383c0008c9b0012 0x2600183490002 0x1a008c197000d) (w 0x2442009c009033e 0x80400040179786 0x4c05585c9002e 0x2c00182c70022)) (q (w 0x136c338400b8012 0x24844a287c51226 0x8c2ee889d1286 0x7c002803d0112) (w 0x240018001058e 0x240d1800b0026 0x160018349000e 0x2600281ad000d)))) (q (q (w 0x2e002801b0029 0x250c4898e891015 0xf4007800b0066 0x1400d82c70452) (w 0x4707800d0006 0x1400381a10012 0x600380050376 0xfcc000400387e2)) (w 0x308d2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h55 h59 h61 h80 h95 h103 h115 h117 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3948,(R u1 Z8 1),(R u1 Z8 1)⟩,Z960,(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u103 Z333 103),(R Z4028 u115 115),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1182,Z2076,Z3317⟩,⟨⟨Z536,Z4117,Z536,Z536⟩,(R u82 Z1331 82),Z2265,Z3587⟩,⟨Z724,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3835⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3967,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),(R u34 Z1802 34),Z2990⟩,⟨⟨(R Z374 u16 16),Z4047,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1215,Z2117,Z3412⟩,⟨⟨Z565,(R Z4135 u115 115),Z565,Z565⟩,(R u123 Z1387 123),(R (R Z2325 u111 111) u125 125),Z3633⟩,⟨(R u80 Z809 80),Z1516,Z2656,Z3874⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3985,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),(R u117 Z1886 117),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1248,Z2166,Z3465⟩,⟨⟨Z638,(R Z4155 u115 115),Z638,Z638⟩,Z1418,Z2357,Z3719⟩,⟨(R u80 Z825 80),Z1545,(R (R u117 Z2751 117) u125 125),Z3909⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4011,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1135,(R u98 Z1938 98),(R Z3123 u128 128)⟩,⟨⟨Z489,Z4085,Z489,Z489⟩,Z1285,Z2233,Z3536⟩,⟨Z664,Z1442,Z2377,Z3763⟩,⟨(R u82 Z907 82),(R u80 Z1646 80),Z2859,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3954,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),(R u98 Z1742 98),Z2947⟩,⟨⟨(R u103 Z341 103),Z4033,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1191,Z2088,Z3323⟩,⟨⟨Z543,Z4122,Z543,Z543⟩,Z1343,Z2269,Z3595⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1501,(R u55 Z2595 55),Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3972,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1046 u53 53),(R u34 Z1813 34),Z2998⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1223,(R u34 Z2128 34),Z3434⟩,⟨⟨Z615,Z4140,Z615,Z615⟩,Z1398,Z2330,Z3641⟩,⟨(R u80 Z813 80),Z1529,Z2692,Z3879⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3991,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1089 18),(R u117 Z1898 117),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1260,(R (R Z2195 u47 47) u59 59),Z3491⟩,⟨⟨Z647,Z4163,Z647,Z647⟩,Z1424,Z2362,Z3730⟩,⟨(R u18 (R u1 Z836 1) 18),Z1549,(R u117 Z2781 117),Z3915⟩⟩,⟨⟨⟨Z261,Z4015,Z261,Z261⟩,(R u55 Z1145 55),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z512,(R Z4092 u115 115),Z512,Z512⟩,(R u18 Z1293 18),Z2242,Z3555⟩,⟨Z668,Z1447,Z2381,Z3773⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1663 1) 34),(R u55 Z2866 55),(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,Z995,(R Z1769 u39 39),Z2965⟩,⟨⟨(R u103 Z345 103),Z4037,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1199,Z2097,Z3328⟩,⟨⟨Z547,Z4126,Z547,Z547⟩,(R Z1362 u31 31),(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨(R u80 Z751 80),Z1506,(R u55 Z2601 55),Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3977,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1058 117),(R u98 Z1829 98),Z3013⟩,⟨⟨(R u1 Z415 1),Z4056,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1229,(R u34 Z2137 34),Z3451⟩,⟨⟨Z625,Z4146,Z625,Z625⟩,Z1403,Z2335,Z3661⟩,⟨(R u80 Z817 80),Z1534,(R Z2697 u115 115),Z3899⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3997,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),(R u34 Z1912 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,Z1268,(R u123 Z2210 123),Z3498⟩,⟨⟨Z653,Z4167,Z653,Z653⟩,Z1428,Z2367,Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),Z1606,(R u117 Z2788 117),Z3919⟩⟩,⟨⟨⟨Z300,Z4019,Z300,Z300⟩,Z1158,(R u40 Z2026 40),Z3221⟩,⟨⟨Z518,Z4098,Z518,Z518⟩,(R u18 Z1306 18),Z2253,Z3561⟩,⟨Z678,(R (R Z1471 u31 31) u61 61),(R u80 Z2474 80),Z3800⟩,⟨Z926,(R u98 (R u65 Z1689 65) 98),(R (R Z2907 u119 119) u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1000 82),(R Z1796 u115 115),Z2972⟩,⟨⟨Z356,Z4042,Z356,Z356⟩,Z1210,Z2111,Z3339⟩,⟨⟨Z556,Z4131,Z556,Z556⟩,(R (R Z1367 u31 31) u59 59),Z2309,Z3618⟩,⟨(R u80 Z805 80),Z1510,(R u55 Z2613 55),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3981,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u117 Z1069 117),Z1852,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1236,(R u98 Z2154 98),Z3460⟩,⟨⟨Z632,Z4150,Z632,Z632⟩,Z1411,Z2343,Z3704⟩,⟨(R u80 Z821 80),Z1539,(R u117 Z2745 117),Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4005 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),(R u34 Z1922 34),(R u123 Z3105 123)⟩,⟨⟨(R Z483 u2 2),Z4081,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1277,Z2228,Z3512⟩,⟨Z658,Z1437,Z2371,Z3758⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),Z3924⟩⟩,⟨⟨⟨Z314,Z4024,Z314,Z314⟩,(R Z1178 u119 119),(R u40 (R Z2034 u39 39) 40),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z525,Z4102,Z525,Z525⟩,(R u82 Z1322 82),Z2257,Z3578⟩,⟨(R u80 Z700 80),Z1481,(R u34 (R u18 Z2551 18) 34),Z3820⟩,⟨Z940,(R u34 Z1719 34),Z2921,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3950,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z966 u115 115),(R u98 Z1737 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u103 Z335 103),Z4030,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1184,Z2077,Z3318⟩,⟨⟨Z539,(R Z4118 u115 115),Z539,Z539⟩,(R u82 Z1332 82),Z2266,Z3589⟩,⟨Z735,(R Z1498 u125 125),(R u98 (R u82 Z2583 82) 98),Z3837⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3968,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u40 (R u34 Z1810 34) 40),Z2991⟩,⟨⟨(R u80 Z384 80),Z4048,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1216,(R u34 Z2119 34),Z3417⟩,⟨⟨Z575,Z4137,Z575,Z575⟩,(R Z1388 u95 95),(R (R Z2326 u111 111) u125 125),Z3635⟩,⟨(R u80 Z810 80),Z1525,Z2670,Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1082 18),(R u117 (R u103 Z1892 103) 117),(R u123 (R Z3068 u115 115) 123)⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1251,Z2170,Z3467⟩,⟨⟨Z643,(R Z4156 u115 115),Z643,Z643⟩,Z1420,Z2358,Z3722⟩,⟨(R u80 Z827 80),Z1546,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4012,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u55 Z1136 55),(R u98 Z1948 98),Z3177⟩,⟨⟨Z497,Z4086,Z497,Z497⟩,Z1286,Z2235,Z3540⟩,⟨Z665,Z1443,Z2378,Z3764⟩,⟨(R u82 Z909 82),(R u80 Z1649 80),(R u55 Z2860 55),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3955 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R u98 (R Z1745 u66 66) 98),(R u123 Z2952 123)⟩,⟨⟨(R u103 Z342 103),Z4034,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1192,Z2091,Z3324⟩,⟨⟨Z544,Z4123,Z544,Z544⟩,Z1344,Z2274,Z3596⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1502,Z2597,Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3973,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1048 u53 53),(R u34 Z1815 34),Z3003⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1226,(R u34 Z2131 34),Z3437⟩,⟨⟨Z618,(R Z4141 u115 115),Z618,Z618⟩,Z1399,Z2331,Z3642⟩,⟨(R u80 Z814 80),Z1530,Z2693,Z3881⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3992,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1094 18),(R u40 (R u34 Z1906 34) 40),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1262,(R (R Z2196 u47 47) u59 59),Z3493⟩,⟨⟨Z650,Z4164,Z650,Z650⟩,Z1425,Z2363,Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),Z1550,(R u117 Z2782 117),Z3916⟩⟩,⟨⟨⟨Z262,Z4016,Z262,Z262⟩,(R u55 Z1148 55),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z513,Z4095,Z513,Z513⟩,(R u18 Z1297 18),Z2247,Z3557⟩,⟨Z669,Z1453,Z2435,Z3774⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1666 1) 34),(R u55 (R u40 Z2869 40) 55),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3960,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R u103 Z1777 103),Z2966⟩,⟨⟨(R u103 Z346 103),Z4039,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1200,Z2102,Z3333⟩,⟨⟨Z550,(R Z4127 u115 115),Z550,Z550⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨(R u80 Z752 80),Z1507,Z2604,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1063,(R u98 Z1839 98),Z3015⟩,⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1231,(R u98 Z2145 98),Z3452⟩,⟨⟨Z628,Z4147,Z628,Z628⟩,Z1404,Z2337,Z3670⟩,⟨(R u80 Z818 80),Z1535,(R u117 Z2732 117),Z3900⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3998,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),(R u40 (R u34 Z1916 34) 40),(R u123 Z3099 123)⟩,⟨⟨Z459,Z4076,Z459,Z459⟩,Z1271,(R Z2218 u111 111),Z3500⟩,⟨Z654,Z1432,Z2368,Z3741⟩,⟨(R u82 (R u65 Z864 65) 82),Z1617,Z2793,Z3921⟩⟩,⟨⟨⟨Z302,Z4020,Z302,Z302⟩,Z1161,(R u40 Z2028 40),Z3222⟩,⟨⟨Z519,Z4099,Z519,Z519⟩,(R u18 Z1308 18),Z2254,Z3572⟩,⟨(R Z693 u16 16),(R (R Z1473 u31 31) u61 61),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3813⟩,⟨Z934,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3964,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1007 82),Z1799,Z2977⟩,⟨⟨(R u40 Z363 40),Z4043,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1212,Z2112,Z3341⟩,⟨⟨Z557,Z4132,Z557,Z557⟩,(R u123 Z1371 123),Z2311,Z3619⟩,⟨(R u80 Z806 80),Z1513,Z2647,Z3866⟩⟩,⟨⟨⟨Z139,Z3982,Z139,Z139⟩,Z1070,(R (R Z1875 u39 39) u53 53),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z424 1),Z4062,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1239,(R u98 Z2157 98),Z3462⟩,⟨⟨Z633,Z4151,Z633,Z633⟩,Z1412,Z2345,Z3706⟩,⟨(R u80 Z822 80),Z1540,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3905⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4006 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),(R u34 Z1924 34),(R u123 Z3106 123)⟩,⟨⟨(R Z484 u2 2),Z4082,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1280,Z2229,Z3521⟩,⟨Z659,Z1438,Z2374,Z3759⟩,⟨(R u82 Z902 82),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),Z3925⟩⟩,⟨⟨⟨Z317,Z4025,Z317,Z317⟩,(R (R Z1179 u95 95) u119 119),Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,(R u82 Z1323 82),Z2258,Z3579⟩,⟨(R u80 Z701 80),Z1490,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z948,(R u34 (R Z1729 u2 2) 34),Z2922,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3951,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z967 u115 115),(R u98 Z1739 98),(R u123 Z2940 123)⟩,⟨⟨(R u103 Z336 103),Z4031,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1187,Z2083,Z3319⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,Z1337,Z2267,Z3591⟩,⟨(R (R Z745 u16 16) u31 31),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3840⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3970,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R u40 (R u34 Z1811 34) 40),Z2992⟩,⟨⟨(R u80 Z387 80),Z4049,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1217,(R u34 Z2122 34),Z3424⟩,⟨⟨(R Z588 u16 16),Z4138,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3637⟩,⟨(R u80 Z811 80),Z1527,Z2690,Z3876⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3987,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),(R u103 Z1893 103),Z3071⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1254,(R (R Z2191 u47 47) u59 59),Z3488⟩,⟨⟨Z645,(R Z4157 u115 115),Z645,Z645⟩,Z1421,Z2359,Z3724⟩,⟨(R u80 Z829 80),Z1547,Z2753,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4013,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u55 Z1139 55),(R u98 Z1950 98),Z3195⟩,⟨⟨Z498,Z4090,Z498,Z498⟩,Z1288,Z2239,Z3546⟩,⟨Z666,Z1444,Z2379,Z3765⟩,⟨(R u82 Z910 82),(R (R Z1654 u95 95) u128 128),(R u55 (R u40 Z2862 40) 55),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),Z1746,(R u123 Z2953 123)⟩,⟨⟨Z343,Z4035,Z343,Z343⟩,Z1196,Z2094,Z3325⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,Z1349,Z2276,Z3602⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1503,Z2598,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u98 Z1827 98),Z3004⟩,⟨⟨(R u1 Z411 1),Z4054,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,(R u34 Z2132 34),Z3439⟩,⟨⟨Z621,(R Z4142 u115 115),Z621,Z621⟩,Z1400,Z2332,Z3649⟩,⟨(R u80 Z815 80),Z1532,(R Z2695 u115 115),Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3995,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1095 18),(R u34 Z1910 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1264,(R u123 Z2199 123),Z3495⟩,⟨⟨Z651,Z4165,Z651,Z651⟩,Z1426,Z2364,Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),Z1551,(R u117 Z2783 117),Z3917⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4017,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1150 u31 31),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z515,Z4096,Z515,Z515⟩,(R u18 Z1302 18),Z2250,Z3559⟩,⟨Z670,(R (R Z1469 u31 31) u61 61),(R u40 Z2446 40),Z3794⟩,⟨Z917,(R u34 (R u1 Z1668 1) 34),Z2898,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3961,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z998 82),(R u103 Z1779 103),Z2968⟩,⟨⟨Z347,Z4040,Z347,Z347⟩,Z1202,Z2103,Z3335⟩,⟨⟨Z551,Z4129,Z551,Z551⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3616⟩,⟨(R (R Z776 u95 95) u111 111),Z1508,(R u55 Z2606 55),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3979,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1064 117),(R u98 Z1841 98),Z3016⟩,⟨⟨(R u1 Z420 1),Z4058,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1234,(R u98 Z2148 98),Z3456⟩,⟨⟨Z630,Z4148,Z630,Z630⟩,Z1406,Z2339,Z3690⟩,⟨(R u80 Z819 80),Z1536,(R u117 Z2733 117),Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3999,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1113 82),(R u40 (R u34 Z1917 34) 40),(R u123 Z3100 123)⟩,⟨⟨Z460,Z4077,Z460,Z460⟩,Z1273,Z2223,Z3506⟩,⟨Z656,Z1433,Z2369,Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1628 u31 31) u64 64),Z2794,Z3922⟩⟩,⟨⟨⟨Z305,Z4021,Z305,Z305⟩,Z1167,(R u40 Z2029 40),Z3223⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,(R u82 Z1316 82),Z2255,Z3574⟩,⟨(R Z694 u16 16),Z1478,(R Z2511 u53 53),Z3816⟩,⟨Z935,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3942⟩⟩⟩,⟨⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R u82 Z1008 82),(R u40 (R u34 Z1800 34) 40),Z2978⟩,⟨⟨(R u40 Z369 40),(R Z4044 u115 115),(R u40 Z369 40),(R u40 Z369 40)⟩,Z1213,Z2114,Z3352⟩,⟨⟨Z562,Z4133,Z562,Z562⟩,Z1381,Z2320,Z3620⟩,⟨(R u80 Z807 80),Z1514,Z2652,Z3868⟩⟩,⟨⟨⟨Z147,Z3983,Z147,Z147⟩,Z1076,(R u103 Z1880 103),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u1 Z426 1),Z4063,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1242,(R u98 Z2160 98),Z3463⟩,⟨⟨Z634,Z4152,Z634,Z634⟩,Z1413,Z2351,Z3716⟩,⟨(R u80 Z823 80),Z1541,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,(R u98 Z1936 98),Z3111⟩,⟨⟨Z486,Z4083,Z486,Z486⟩,Z1282,Z2230,Z3524⟩,⟨Z660,Z1439,Z2375,Z3760⟩,⟨(R u82 Z903 82),Z1643,(R u63 (R u55 Z2824 55) 63),Z3926⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4026,(R u103 Z330 103),(R u103 Z330 103)⟩,(R (R Z1180 u95 95) u119 119),Z2065,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z530,Z4115,Z530,Z530⟩,(R u82 Z1325 82),Z2261,Z3582⟩,⟨(R u80 Z713 80),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z949,(R u98 Z1731 98),(R (R Z2933 u59 59) u61 61),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3952,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u98 Z1740 98),(R u123 Z2942 123)⟩,⟨⟨Z340,Z4032,Z340,Z340⟩,Z1190,Z2086,Z3321⟩,⟨⟨Z542,Z4121,Z542,Z542⟩,Z1341,Z2268,Z3593⟩,⟨(R (R Z746 u16 16) u47 47),Z1500,(R u98 (R u82 Z2587 82) 98),Z3841⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u40 (R u34 Z1812 34) 40),Z2997⟩,⟨⟨(R Z402 u104 104),Z4050,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1218,(R u34 Z2125 34),Z3432⟩,⟨⟨(R Z590 u16 16),Z4139,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1395,Z2329,Z3639⟩,⟨(R u80 Z812 80),Z1528,Z2691,Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3988,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1088 18),(R u117 (R u103 Z1894 103) 117),Z3087⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,(R (R Z2193 u47 47) u59 59),Z3489⟩,⟨⟨Z646,Z4162,Z646,Z646⟩,Z1423,Z2361,Z3726⟩,⟨(R u18 (R u1 Z833 1) 18),Z1548,(R Z2776 u53 53),Z3914⟩⟩,⟨⟨⟨Z249,Z4014,Z249,Z249⟩,(R u55 Z1142 55),(R u103 Z1997 103),Z3196⟩,⟨⟨Z501,(R Z4091 u115 115),Z501,Z501⟩,(R u18 Z1290 18),Z2240,Z3553⟩,⟨Z667,Z1445,Z2380,Z3767⟩,⟨(R u82 Z912 82),Z1659,(R u55 (R u40 Z2865 40) 55),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3958,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z986 18),Z1766,(R Z2963 u125 125)⟩,⟨⟨(R u103 Z344 103),Z4036,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1197,Z2096,Z3327⟩,⟨⟨Z546,Z4125,Z546,Z546⟩,Z1355,(R (R Z2297 u47 47) u61 61),Z3613⟩,⟨(R (R Z750 u31 31) u47 47),Z1504,(R u55 Z2600 55),Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3975 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1053 117),(R u98 Z1828 98),Z3010⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1228,(R u34 Z2135 34),Z3445⟩,⟨⟨Z622,Z4145,Z622,Z622⟩,Z1401,Z2333,Z3651⟩,⟨(R u80 Z816 80),Z1533,(R Z2696 u115 115),Z3897⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3996,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),(R u34 Z1911 34),(R Z3095 u59 59)⟩,⟨⟨(R u65 Z452 65),(R Z4073 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1267,(R u123 Z2204 123),Z3496⟩,⟨⟨Z652,Z4166,Z652,Z652⟩,Z1427,Z2365,Z3737⟩,⟨(R u82 (R u65 Z859 65) 82),Z1552,(R u117 Z2787 117),Z3918⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4018,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1156,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z517,Z4097,Z517,Z517⟩,(R u18 Z1303 18),Z2252,Z3560⟩,⟨Z671,(R (R Z1470 u31 31) u61 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3799⟩,⟨Z922,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),(R u103 Z1790 103),Z2971⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1205,Z2109,Z3337⟩,⟨⟨Z555,Z4130,Z555,Z555⟩,(R (R Z1366 u31 31) u59 59),Z2307,Z3617⟩,⟨(R u80 Z804 80),Z1509,(R u55 Z2607 55),Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u117 Z1065 117),(R Z1850 u104 104),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u1 Z421 1),(R Z4059 u115 115),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R u98 Z2151 98),Z3458⟩,⟨⟨Z631,Z4149,Z631,Z631⟩,Z1407,Z2341,Z3697⟩,⟨(R u80 Z820 80),Z1538,(R u117 Z2736 117),Z3902⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4000,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),(R u40 (R u34 Z1918 34) 40),(R u123 Z3101 123)⟩,⟨⟨Z472,Z4078,Z472,Z472⟩,Z1274,Z2224,Z3510⟩,⟨Z657,Z1436,Z2370,Z3756⟩,⟨(R u18 Z890 18),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2805,Z3923⟩⟩,⟨⟨⟨Z308,Z4023,Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),(R u40 Z2031 40),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z524,Z4101,Z524,Z524⟩,(R u82 Z1319 82),Z2256,Z3575⟩,⟨(R Z695 u16 16),Z1479,(R Z2538 u115 115),Z3817⟩,⟨Z937,(R u98 (R u65 Z1695 65) 98),Z2912,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3966,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R u34 Z1801 34),Z2989⟩,⟨⟨(R u40 Z372 40),Z4046,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1214,Z2115,Z3395⟩,⟨⟨Z564,Z4134,Z564,Z564⟩,(R u123 Z1383 123),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R u80 Z808 80),Z1515,Z2655,Z3873⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,(R u18 Z1077 18),(R u117 (R u103 Z1881 103) 117),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1247,(R u98 Z2161 98),Z3464⟩,⟨⟨Z637,(R Z4154 u115 115),Z637,Z637⟩,Z1414,Z2356,Z3718⟩,⟨(R u80 Z824 80),Z1542,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u55 Z1133 55),(R u98 Z1937 98),Z3117⟩,⟨⟨Z488,Z4084,Z488,Z488⟩,Z1283,Z2231,Z3525⟩,⟨Z663,Z1440,Z2376,Z3762⟩,⟨(R u82 Z906 82),(R u80 Z1644 80),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3927⟩⟩,⟨⟨⟨Z332,Z4027,Z332,Z332⟩,(R (R Z1181 u95 95) u119 119),Z2070,(R Z3228 u125 125)⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,(R u82 Z1329 82),Z2262,Z3585⟩,⟨Z722,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨Z951,(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z3947⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2573409 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1360113478899384334) (lf 16980353181) (lf 85772107743256)) (node (lf 97316510998665) (lf 1515577) (lf 1639371844329504812) (lf 133053792796736)) (node (lf 7969822190145161576584) (lf 1679561) (lf 8389500989) (lf 7969822190145161576584)) (node (lf 53328528777241) (lf 1540279456911376406) (lf 3506497) (lf 53328528777241))) (node (node (lf 11208351879) (lf 62126769446953) (lf 1013431976714764448) (lf 102265050841116)) (node (lf 12013756563) (lf 16711622809) (lf 1657386792527921200) (lf 126458870415456)) (node (lf 10537361547) (lf 15638143177) (lf 3293443) (lf 10537361547)) (node (lf 123705863954577) (lf 123709622509781) (lf 3473761) (lf 123705863954577))) (node (node (lf 9597722763) (lf 12282388627) (lf 1071984270166999206) (lf 126454441230366)) (node (lf 47832447049751) (lf 846779546229620890) (lf 133605831098546) (lf 47832447049751)) (node (lf 121508719763613) (lf 6510190609) (lf 3359007) (lf 121508719763613)) (node (lf 1368103) (lf 9150593986187843141784) (lf 3457393) (lf 1368103))) (node (node (lf 17043571204103) (lf 1548437) (lf 16040960171) (lf 133053121708086)) (node (lf 118209782145159) (lf 16980123837) (lf 1693419987324829752) (lf 118209782145159)) (node (lf 999887088878043278) (lf 16309182611) (lf 3506479) (lf 999887088878043278)) (node (lf 1342104577746755594) (lf 122059885199514) (lf 3416479) (lf 1342104577746755594)))) (node (node (node (lf 9799024774) (lf 1071953480082833550) (lf 139103322218653) (lf 105563317338136)) (node (lf 792713258540826760) (lf 66524279136281) (lf 16980484301) (lf 1835104)) (node (lf 17044376608779) (lf 1630279) (lf 139104664527069) (lf 17044376608779)) (node (lf 35736342700049) (lf 999917878962176150) (lf 3227973) (lf 35736342700049))) (node (node (lf 13356032135) (lf 132503030849681) (lf 1859683) (lf 126454307012636)) (node (lf 86321931657363) (lf 4094124075) (lf 132507124957360) (lf 138553498501216)) (node (lf 102815008776331) (lf 13758980235) (lf 3482023) (lf 102815008776331)) (node (lf 123705863938201) (lf 123709622509721) (lf 3228003) (lf 123705863938201))) (node (node (lf 11476787339) (lf 16308920467) (lf 66528037642343) (lf 138549069316126)) (node (lf 87421443301511) (lf 35738222026781) (lf 139104933028083) (lf 87421443301511)) (node (lf 8117414155484147122316) (lf 1728595) (lf 3490079) (lf 8117414155484147122316)) (node (lf 127005875364007) (lf 14832787659) (lf 3309941) (lf 127005875364007))) (node (node (lf 87420906365067) (lf 1396146674501828646) (lf 16040878283) (lf 1523770)) (node (lf 7896026202252887867526) (lf 35738222010417) (lf 136905574121656) (lf 7896026202252887867526)) (node (lf 18144022470681) (lf 7852433429) (lf 3326259) (lf 18144022470681)) (node (lf 12550758539) (lf 68725987057741) (lf 86871082516496) (lf 12550758539)))) (node (node (node (lf 2617368583) (lf 26941189365777) (lf 15101321431) (lf 126454038577176)) (node (lf 3422740499) (lf 12953526455) (lf 16175194343) (lf 2031736)) (node (lf 10404224881745549475850) (lf 127008023044231) (lf 139104597278908) (lf 10404224881745549475850)) (node (lf 88521357631641) (lf 1777753) (lf 3359063) (lf 88521357631641))) (node (node (lf 110510650499207) (lf 131953275027600) (lf 1892455) (lf 138548935098396)) (node (lf 1237015) (lf 3959775259) (lf 7852679219) (lf 138553901154406)) (node (lf 12550627467) (lf 14832738507) (lf 3211529) (lf 12550627467)) (node (lf 123705863905425) (lf 123709622493337) (lf 3457383) (lf 123705863905425))) (node (node (lf 13624500363) (lf 133603213598867) (lf 136904835915977) (lf 131953073193006)) (node (lf 118207768879239) (lf 68723839311901) (lf 16980549875) (lf 118207768879239)) (node (lf 1288047087694594070) (lf 1522279351851835410) (lf 3227941) (lf 1288047087694594070)) (node (lf 126456052433063) (lf 14967005339) (lf 3424633) (lf 126456052433063))) (node (node (lf 96217938927759) (lf 101717107957911) (lf 130857723248842) (lf 131953878499386)) (node (lf 84628054252200188107210760) (lf 1441187618644951072) (lf 1024115) (lf 84628054252200188107210760)) (node (lf 18144022437905) (lf 14295916693) (lf 3506487) (lf 18144022437905)) (node (lf 3288702989) (lf 15101305045) (lf 105562780467216) (lf 3288702989)))) (node (node (node (lf 10134560903) (lf 35737416622097) (lf 14967038111) (lf 138548666662936)) (node (lf 10403094675) (lf 136902151184567) (lf 16040911023) (lf 131955757547606)) (node (lf 10671595675) (lf 126458200121478) (lf 3162371) (lf 10671595675)) (node (lf 88521357598865) (lf 53332287348761) (lf 3244381) (lf 88521357598865))) (node (node (lf 1006739467) (lf 63225610002451) (lf 1612345298024710182) (lf 105563719991326)) (node (lf 47832447000599) (lf 846779546229620890) (lf 133605898215603) (lf 136355683172466)) (node (lf 33537051025421) (lf 14832738445) (lf 3522841) (lf 33537051025421)) (node (lf 8265006124671624773784) (lf 136903761928345) (lf 3309933) (lf 8265006124671624773784))) (node (node (lf 112159850864778) (lf 2007219) (lf 136355080093896) (lf 117659958689846)) (node (lf 118209782145171) (lf 12685107357) (lf 2039929) (lf 118209782145171)) (node (lf 122606352326807) (lf 16309199059) (lf 3162411) (lf 122606352326807)) (node (lf 3825606697) (lf 999920077649821850) (lf 3219847) (lf 3825606697))) (node (node (lf 82208726765350394861289480) (lf 101167352135830) (lf 130857051963562) (lf 1572928)) (node (lf 6789122479188201341064) (lf 106115490054304) (lf 2072701) (lf 6789122479188201341064)) (node (lf 53328528793617) (lf 14832803989) (lf 3350935) (lf 53328528793617)) (node (lf 26941189316623) (lf 16980353237) (lf 131951059927056) (lf 26941189316623))))) (node (node (node (node (lf 1138823) (lf 1360112928808026126) (lf 139103322218709) (lf 86871619387416)) (node (lf 97317584773257) (lf 35737953558569) (lf 1639378441399271468) (lf 136352327729216)) (node (lf 7969822190145161560200) (lf 1745097) (lf 8389369917) (lf 7969822190145161560200)) (node (lf 35736342732817) (lf 122610110882003) (lf 3522881) (lf 35736342732817))) (node (node (lf 13355835527) (lf 62126769446929) (lf 123709958095008) (lf 105563585773596)) (node (lf 14161240211) (lf 136902151184537) (lf 132507057856689) (lf 131956428636256)) (node (lf 12550643867) (lf 15638012041) (lf 3326211) (lf 12550643867)) (node (lf 123708011454623) (lf 136903762043093) (lf 3490145) (lf 123708011454623))) (node (node (lf 11476770955) (lf 16308953267) (lf 8781695141208057757862) (lf 131951999451166)) (node (lf 87421443301523) (lf 102816283967642) (lf 2007157) (lf 87421443301523)) (node (lf 6936696433977169445004) (lf 7584096329) (lf 3408159) (lf 6936696433977169445004)) (node (lf 30239724199943) (lf 9150593986187708924056) (lf 3482023) (lf 30239724199943))) (node (node (lf 25840603766799) (lf 2007229) (lf 15906660555) (lf 136351656640566)) (node (lf 6715326495144419672198) (lf 139101174472861) (lf 136905641238745) (lf 6715326495144419672198)) (node (lf 999887088878010510) (lf 1089988771796639890) (lf 3522863) (lf 999887088878010510)) (node (lf 102816082649227) (lf 1810525) (lf 3383707) (lf 102816082649227)))) (node (node (node (lf 1105927) (lf 1071952929991475342) (lf 139103053652125) (lf 1245208)) (node (lf 1812111379) (lf 66524816023593) (lf 139104396091597) (lf 1884262)) (node (lf 32437673631771) (lf 127008023060679) (lf 139104127525053) (lf 32437673631771)) (node (lf 53328528744465) (lf 972895731106496662) (lf 3293509) (lf 53328528744465))) (node (node (lf 7305658333200028598407) (lf 132504104607889) (lf 23757471843) (lf 131951865233436)) (node (lf 117108257235091) (lf 4094124059) (lf 1990771) (lf 131956831289446)) (node (lf 10671579275) (lf 1663115) (lf 3514795) (lf 10671579275)) (node (lf 106113677893777) (lf 136903762043081) (lf 3342691) (lf 106113677893777))) (node (node (lf 13624270987) (lf 102816619585683) (lf 66528037642281) (lf 100067235512366)) (node (lf 100615985504407) (lf 68723839311931) (lf 136905641320661) (lf 100615985504407)) (node (lf 8117414157133615890572) (lf 63227757764691) (lf 3522847) (lf 8117414157133615890572)) (node (lf 127005338427527) (lf 14832787611) (lf 3342709) (lf 127005338427527))) (node (node (lf 96216999387275) (lf 1396146674501828630) (lf 16040878251) (lf 117660227125306)) (node (lf 7896026205551489900678) (lf 1441187618913452080) (lf 136905573990584) (lf 7896026205551489900678)) (node (lf 18144022470673) (lf 14564368595) (lf 3359031) (lf 18144022470673)) (node (lf 102266259726474) (lf 53332555702301) (lf 95667175669776) (lf 102266259726474)))) (node (node (node (lf 2617434119) (lf 62125695688749) (lf 15101321375) (lf 131951596797976)) (node (lf 5570224147) (lf 12416639129) (lf 16175194287) (lf 2064508)) (node (lf 87421711769747) (lf 126458200129735) (lf 139104060407996) (lf 87421711769747)) (node (lf 88521357631633) (lf 53332287348821) (lf 3424599) (lf 88521357631633))) (node (node (lf 110511187370119) (lf 131954281685136) (lf 57731273252903) (lf 95668115193886)) (node (lf 17044108140563) (lf 11584825526706189451290) (lf 64329148424243) (lf 133057014022256)) (node (lf 6862900449933387776138) (lf 15906480331) (lf 3490065) (lf 6862900449933387776138)) (node (lf 123708011454617) (lf 136903762026649) (lf 3506535) (lf 123708011454617))) (node (node (lf 7453250302387237781643) (lf 1515699) (lf 136905372803273) (lf 102266795671606)) (node (lf 118209782161559) (lf 12953559227) (lf 16443662549) (lf 118209782161559)) (node (lf 1288047087694594062) (lf 14430150867) (lf 3260709) (lf 1288047087694594062)) (node (lf 126455515504774) (lf 14966939803) (lf 3449251) (lf 126455515504774))) (node (node (lf 96217938911371) (lf 101717107859607) (lf 130857723248810) (lf 133053390143546)) (node (lf 119307817394327) (lf 106115557171377) (lf 1024059) (lf 119307817394327)) (node (lf 35736342749209) (lf 14832836821) (lf 3522871) (lf 35736342749209)) (node (lf 7315267629) (lf 15101305037) (lf 1179664) (lf 7315267629)))) (node (node (node (lf 11208302727) (lf 62126769446959) (lf 1843297) (lf 86871887822876)) (node (lf 10403111059) (lf 136901614297241) (lf 1974385) (lf 133055269191766)) (node (lf 102814874558611) (lf 598087) (lf 3195139) (lf 102814874558611)) (node (lf 106113677910169) (lf 66526426882073) (lf 3318163) (lf 106113677910169))) (node (node (lf 1812062219) (lf 1378164161762451474) (lf 128108608643239) (lf 1294366)) (node (lf 30238650327059) (lf 103366643826858) (lf 134156727894226) (lf 138554706460786)) (node (lf 51131384569883) (lf 15906480269) (lf 3244315) (lf 51131384569883)) (node (lf 8265006124671624773776) (lf 8265118743802991411352) (lf 3285391) (lf 8265006124671624773776))) (node (node (lf 112160656171146) (lf 1548473) (lf 136355549880520) (lf 123157516910646)) (node (lf 100615985488007) (lf 16980091067) (lf 1693419988130267224) (lf 100615985488007)) (node (lf 720663361889681550) (lf 16309215443) (lf 3359023) (lf 720663361889681550)) (node (lf 3825541129) (lf 122060556353690) (lf 3244411) (lf 3825541129))) (node (node (lf 88520417992845) (lf 828762948696850582) (lf 1941613) (lf 123158187999296)) (node (lf 7969714099905612644488) (lf 106115489988768) (lf 8389566557) (lf 7969714099905612644488)) (node (lf 53330676293663) (lf 1761367) (lf 3375425) (lf 53330676293663)) (node (lf 11142049619144025096206) (lf 14832803997) (lf 133050571571216) (lf 11142049619144025096206))))) (node (node (node (node (lf 1204359) (lf 1071953480082866342) (lf 139103322218701) (lf 100065759117336)) (node (lf 6493974569610265067656) (lf 35737953558553) (lf 16980517101) (lf 138551351017536)) (node (lf 1269787) (lf 1745101) (lf 68727329235005) (lf 1269787)) (node (lf 53328528777233) (lf 122610110881943) (lf 3547567) (lf 53328528777233))) (node (node (lf 11208417415) (lf 106114751783057) (lf 123709958062240) (lf 1277980)) (node (lf 14161436819) (lf 1531963) (lf 132507124990184) (lf 133055940280416)) (node (lf 102815008776339) (lf 1044953874296258696) (lf 3350935) (lf 102815008776339)) (node (lf 88521223381137) (lf 119311441764505) (lf 3514795) (lf 88521223381137))) (node (node (lf 13624254603) (lf 12550824083) (lf 1071983720075411622) (lf 133051511095326)) (node (lf 100615582834835) (lf 1548349) (lf 68727597867123) (lf 100615582834835)) (node (lf 8117288054694580748428) (lf 6510157841) (lf 3440927) (lf 8117288054694580748428)) (node (lf 56628540203047) (lf 14967087315) (lf 3506545) (lf 56628540203047))) (node (node (lf 25840603750411) (lf 1098981675520901268) (lf 15906660523) (lf 138550679928886)) (node (lf 7895918115861830975622) (lf 16980091037) (lf 136904835801273) (lf 7895918115861830975622)) (node (lf 999886538786652302) (lf 6241820755) (lf 3277107) (lf 999886538786652302)) (node (lf 12550791339) (lf 68725987057749) (lf 83572547584016) (lf 12550791339)))) (node (node (node (lf 1006706695) (lf 1450033) (lf 9298167940976408625308) (lf 117657945423896)) (node (lf 3422724115) (lf 66524816023577) (lf 138554573168844) (lf 1966192)) (node (lf 32437673615379) (lf 118210990497927) (lf 139104597410012) (lf 32437673615379)) (node (lf 53330676293657) (lf 999917878962077846) (lf 3342661) (lf 53330676293657))) (node (node (lf 9740205152083657170950) (lf 105564995960976) (lf 16309346531) (lf 133051376877596)) (node (lf 10537345173) (lf 3959840811) (lf 7852679267) (lf 133056342933606)) (node (lf 12550660251) (lf 761933) (lf 3547567) (lf 12550660251)) (node (lf 123705863938193) (lf 119311441666201) (lf 3359079) (lf 123705863938193))) (node (node (lf 11476885643) (lf 133603213631667) (lf 136905372803303) (lf 105564793733166)) (node (lf 118208171548823) (lf 68723570860061) (lf 16712114419) (lf 118208171548823)) (node (lf 1302559) (lf 47834460741651) (lf 3178789) (lf 1302559)) (node (lf 127005875298439) (lf 14832722075) (lf 3252619) (lf 127005875298439))) (node (node (lf 87420906365063) (lf 1396146674501730326) (lf 16040681643) (lf 123157785346106)) (node (lf 1253401) (lf 1441187618913452064) (lf 136904768684216) (lf 1253401)) (node (lf 35736342749213) (lf 14832804051) (lf 3424567) (lf 35736342749213)) (node (lf 4094009387) (lf 68725987057693) (lf 100065222246416) (lf 4094009387)))) (node (node (node (lf 4765048839) (lf 35737416622121) (lf 1827031) (lf 133051108442136)) (node (lf 3422773267) (lf 16711622839) (lf 1958119) (lf 123159664394326)) (node (lf 87421711769739) (lf 117661167575174) (lf 1958111) (lf 87421711769739)) (node (lf 106113677910173) (lf 53332287348809) (lf 3490135) (lf 106113677910173))) (node (node (lf 110511187435657) (lf 1466419) (lf 1612345848116297766) (lf 100066161770526)) (node (lf 30238650343447) (lf 103916399583387) (lf 7718199347) (lf 136355548954736)) (node (lf 1286173) (lf 13758980237) (lf 3424537) (lf 1286173)) (node (lf 123708011454609) (lf 136904298930377) (lf 3539303) (lf 123708011454609))) (node (node (lf 86321394720907) (lf 1548467) (lf 136355549880550) (lf 105565330604086)) (node (lf 100615985488019) (lf 106115557187741) (lf 16980582645) (lf 100615985488019)) (node (lf 1288047087694561294) (lf 133605092925651) (lf 3309861) (lf 1288047087694561294)) (node (lf 126456052375686) (lf 14161633435) (lf 3539321) (lf 126456052375686))) (node (node (lf 96217938911367) (lf 100617327796375) (lf 130857723052202) (lf 136351925076026)) (node (lf 119307280507017) (lf 106115557105825) (lf 942139) (lf 119307280507017)) (node (lf 53328528793625) (lf 16443449557) (lf 3211577) (lf 53328528793625)) (node (lf 7315365933) (lf 16980386013) (lf 123154966773776) (lf 7315365933)))) (node (node (node (lf 13355786375) (lf 62125695688721) (lf 1585320401323098144) (lf 95667980976156)) (node (lf 12013723795) (lf 12953526425) (lf 7584194609) (lf 136353804124246)) (node (lf 10537361555) (lf 14564270279) (lf 3227907) (lf 10537361555)) (node (lf 123705863954585) (lf 66526426865689) (lf 3375457) (lf 123705863954585))) (node (node (lf 2885804043) (lf 1378164162030886930) (lf 131407143526567) (lf 117658348077086)) (node (lf 47830836371475) (lf 103366643826842) (lf 134156727894194) (lf 138555109113976)) (node (lf 85837127663781805736280076) (lf 1062970472097464460) (lf 3326235) (lf 85837127663781805736280076)) (node (lf 8265006124671490523280) (lf 9150593986187843240088) (lf 3375473) (lf 8265006124671490523280))) (node (node (lf 1171471) (lf 1515669) (lf 16040960227) (lf 126456051843126)) (node (lf 118208171532423) (lf 139100906021021) (lf 1693419988130267192) (lf 118208171532423)) (node (lf 8191075032088930599054) (lf 14430134419) (lf 3440943) (lf 8191075032088930599054)) (node (lf 1400875) (lf 122060556288154) (lf 3277179) (lf 1400875))) (node (node (lf 97316511015049) (lf 101167352037526) (lf 68727060930637) (lf 126456722931776)) (node (lf 7969822190145161576596) (lf 106115221553312) (lf 8389566525) (lf 7969822190145161576596)) (node (lf 18143888220177) (lf 1540279456911474758) (lf 3440961) (lf 18143888220177)) (node (lf 1360113478899417126) (lf 16980353229) (lf 136349106503696) (lf 1360113478899417126))))) (node (node (node (node (lf 1204363) (lf 1071953480082866318) (lf 123709890863261) (lf 102264782405656)) (node (lf 720655664502898824) (lf 66524816023607) (lf 16175177933) (lf 1753174)) (node (lf 17044376608787) (lf 14228750536) (lf 14020088509751603462204) (lf 17044376608787)) (node (lf 53330676293661) (lf 999917878962176198) (lf 3178821) (lf 53330676293661))) (node (node (lf 13355901063) (lf 132504104607919) (lf 123709823844512) (lf 123155772080156)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 132507124990128) (lf 136354475212896)) (node (lf 10671579283) (lf 1679563) (lf 3449251) (lf 10671579283)) (node (lf 106113677893785) (lf 123709622509769) (lf 3539297) (lf 106113677893785))) (node (node (lf 10403045515) (lf 16308986035) (lf 1908841) (lf 136350046027806)) (node (lf 118207768879251) (lf 35738222026797) (lf 1675407238955417684) (lf 118207768879251)) (node (lf 8117414157133615939732) (lf 7584096273) (lf 3473695) (lf 8117414157133615939732)) (node (lf 100617059360903) (lf 14967087259) (lf 3539313) (lf 100617059360903))) (node (node (lf 25840603750407) (lf 1499191) (lf 15906463915) (lf 105565599039546)) (node (lf 7896026205551489900690) (lf 1581121) (lf 136905574121688) (lf 7896026205551489900690)) (node (lf 1318945) (lf 7852499029) (lf 3309875) (lf 1318945)) (node (lf 11745452171) (lf 53332555767837) (lf 85771570872336) (lf 11745452171)))) (node (node (node (lf 1543626759) (lf 35737416622125) (lf 1843423) (lf 123155503644696)) (node (lf 1812127763) (lf 11511308765289750265880) (lf 1974511) (lf 1982578)) (node (lf 32437673615371) (lf 127007083520135) (lf 139104597409980) (lf 32437673615371)) (node (lf 53330676293649) (lf 999917328870719638) (lf 3342675) (lf 53330676293649))) (node (node (lf 84122371432583) (lf 131954281685166) (lf 16242229475) (lf 136349911810076)) (node (lf 954848893111279762) (lf 3959840795) (lf 7852679251) (lf 136354877866086)) (node (lf 12550627475) (lf 893005) (lf 3383707) (lf 12550627475)) (node (lf 106113677861009) (lf 136904298930389) (lf 3424615) (lf 106113677861009))) (node (node (lf 13624369291) (lf 133602945163411) (lf 132506789404873) (lf 1425454)) (node (lf 100615582834823) (lf 35738221912093) (lf 139104664576213) (lf 100615582834823)) (node (lf 17044242358287) (lf 63227757748243) (lf 3195173) (lf 17044242358287)) (node (lf 100067236438150) (lf 14967005387) (lf 3375481) (lf 100067236438150))) (node (node (lf 96216999387271) (lf 1396146124410372118) (lf 15235375275) (lf 126456320278586)) (node (lf 84628054252200188107210772) (lf 1441187618913386528) (lf 1121530463204868280) (lf 84628054252200188107210772)) (node (lf 53328528793629) (lf 16443416787) (lf 3473719) (lf 53328528793629)) (node (lf 7315234859) (lf 12839492372788570325020) (lf 102264245534736) (lf 7315234859)))) (node (node (node (lf 9597689991) (lf 62125695688745) (lf 1826975) (lf 136349643374616)) (node (lf 5570256915) (lf 106115288719513) (lf 1958063) (lf 126458199326806)) (node (lf 102815008792731) (lf 126457260597382) (lf 1949918) (lf 102815008792731)) (node (lf 123705863954589) (lf 66526963769431) (lf 3539287) (lf 123705863954589))) (node (node (lf 109960827576454) (lf 32439284424723) (lf 1612345848116068390) (lf 102265185058846)) (node (lf 47830836387863) (lf 102816351084699) (lf 134706483716307) (lf 138554572243056)) (node (lf 33537051025429) (lf 15906611405) (lf 3490073) (lf 33537051025429)) (node (lf 8264866511433774596240) (lf 123709622395033) (lf 3244397) (lf 8264866511433774596240))) (node (node (lf 112710479126669) (lf 1466517) (lf 131957033582792) (lf 1490998)) (node (lf 118208171532435) (lf 139101174472891) (lf 16712114389) (lf 118208171532435)) (node (lf 1288046537603203086) (lf 118211795902611) (lf 3326245) (lf 1288046537603203086)) (node (lf 3825541159) (lf 122060556353738) (lf 3187075) (lf 3825541159))) (node (node (lf 783705509597364358) (lf 101167352135846) (lf 129757540335786) (lf 138550948364346)) (node (lf 119307817394313) (lf 106115490054320) (lf 207816020082746) (lf 119307817394313)) (node (lf 35736342749201) (lf 16443482325) (lf 3359035) (lf 35736342749201)) (node (lf 1433647) (lf 15101304989) (lf 126453501706256) (lf 1433647)))) (node (node (node (lf 10134610055) (lf 62126769446957) (lf 123709958095064) (lf 100066027552796)) (node (lf 14161207443) (lf 16711688377) (lf 7584161841) (lf 138552827412566)) (node (lf 102814874558603) (lf 15638012103) (lf 3260675) (lf 102814874558603)) (node (lf 106113677910161) (lf 66526963769369) (lf 3440993) (lf 106113677910161))) (node (node (lf 2885902347) (lf 12550856883) (lf 1071984270166999238) (lf 123155906297886)) (node (lf 47830836371463) (lf 103366643761306) (lf 134156727763122) (lf 47830836371463)) (node (lf 121506840682651) (lf 7584096333) (lf 3522845) (lf 121506840682651)) (node (lf 19596148776) (lf 9150562459341049888920) (lf 3441009) (lf 19596148776))) (node (node (lf 17043571204107) (lf 2007225) (lf 16040960203) (lf 131953610063926)) (node (lf 118209782210711) (lf 12953559197) (lf 1693419988130136120) (lf 118209782210711)) (node (lf 999887088878043286) (lf 133605092909203) (lf 3457327) (lf 999887088878043286)) (node (lf 32438747504683) (lf 120960373571738) (lf 3391869) (lf 32438747504683))) (node (node (lf 97317584773263) (lf 100617260679318) (lf 68727060930605) (lf 131954281152576)) (node (lf 7969822186296669536392) (lf 178126521466952) (lf 8389501021) (lf 7969822186296669536392)) (node (lf 35736342732825) (lf 1540279456911474710) (lf 3473729) (lf 35736342732825)) (node (lf 1360113478899417102) (lf 14832738461) (lf 138548129792016) (lf 1360113478899417102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193235fc35b070d 0x17c2111c21d0446 0x88e11185eb0436 0x15022d6c5e30b59) (w 0x19362bd85eb8bc6 0x174c2ae46c182a2 0x1b162f1857a8d87 0x16022c1c52d0b05)) (q (w 0x1b1e2a482f10a56 0x1742364c1050579 0x1b362be86cb8ba6 0x16fe2e885d30b7d) (w 0xc1a367c42d087d 0x178c2ad46d1875a 0x17442e9859e8da7 0x1b5622484da8ba3))) (q (q (w 0x55436bc5eb0b39 0x1b6e2f185ce8db3 0x15da36ec5e30b39 0x166c2aa45778bc6) (w 0x1b7e17f81bf0b16 0x15aa362c6c50ab5 0x14b42a546db8db6 0x15442e685b68a97)) (q (w 0x169429944838906 0x15460f2820a8a67 0xafa2dbc1c503f9 0x54c0ff810503ba) (w 0x150629785410ab6 0x1b8606781c704f9 0x151a371c21b05e1 0x18aa2e1c55f0b86)))) (q (q (q (w 0x79431b46e58592 0x3441c646e78c66 0x5ec0bb85f48dd3 0x1bb612880088dd7) (w 0x9a2377c0df02c9 0x112c25046f1850e 0x170c0a9444b842e 0x1b2616286c88de7)) (q (w 0x15ec2a382ed02a6 0x156c2af852f0a52 0x156e2bb857a8a5f 0x15de33d83f50d09) (w 0x108a37ac4850949 0x1be60d986f7881e 0x11c237dc4c9097d 0x19340aa46fd890a))) (q (q (w 0xedc21246ff85de 0x1c0e06681628e03 0x168a382c0cd02bd 0x1c262c087078b4a) (w 0x22293c5270ad9 0xc1a385c11d0242 0x1b42201c4050806 0x7241024405874a)) (q (w 0x1c361fa86f68da3 0x8042afc5290abd 0x178c2b5470f8afe 0x1c4e36684de8e23) (w 0x9b438ac7110af5 0x1c6629585708e2f 0x164a38dc54904da 0x1c762a285938ba6))))) (q (q (q (q (w 0x178c2c8471f8702 0x178e29385448b23 0x1c862a4871904dd 0x9fa296c52d0ac5) (w 0xff418345638392 0x19641cb86628e47 0x17842ef47258cb6 0x14ae29585488bbf)) (q (w 0x196c33d82870d4d 0x15d42ec854e8a93 0x4a4004454f837e 0x6fc29285568aeb) (w 0x155e03981608a4b 0x4942f0c0c302bd 0x1ca626484ea8e4f 0xaf2395c4cd09d5))) (q (q (w 0x1c24177472d85ae 0x1cc609681648e5f 0x11d2399c35d0711 0x89c17b473583ca) (w 0x120e24181be8e6f 0x139a39cc12702bd 0x113434b473b8992 0x1b0c2b646978d32)) (q (w 0x1a660e4820a8adb 0x1b0e16582c90c61 0x1cf633782c90c51 0x55221bc449086d) (w 0x153c147473f8d8e 0x5161ff8144851f 0x153e10085c302a9 0x1d06062824b04f1)))) (q (q (q (w 0x17023a1c3210951 0x111c25447458a52 0x1d2610c82f08e8f 0x3343a5c19102bd) (w 0x77411a82ba8e9b 0x94c12d82bc8e9f 0x1d4e2b682028ea3 0x153428cc5d70a31)) (q (w 0x13723aac1bf0002 0xe7c26f4757888e 0x7fc36282ee8eb3 0x1d7609380088eb7) (w 0x1b6e13686db09c1 0x1d7e14282870c2d 0x137a3b0c12d07b5 0xa243ac47638512))) (q (q (w 0x10e60e284388eb3 0x17ca3b2c5290add 0x1c543784767868e 0xa1c178476985e2) (w 0x1db61a3868c8ed7 0x11ca3b7c44909c1 0x14a42bf4771890a 0x1dce261850c8a53)) (q (w 0x1432294c5290b81 0xa1c31c45c1890a 0x1c8e1fc87228eeb 0x1d9c346477787ae) (w 0xf823bcc6890ecf 0x9aa3bdc12f06ba 0x14423bec2ed0e2a 0x11ec3b9477f84b2)))))) (q (q (q (q (q (w 0xf8c26185108ee7 0x144c131850c8f03 0x16c63b285b08f07 0xd8a3b2c3e30ee5) (w 0x113c252477386de 0x1e1e26286928f0b 0x14423c4c3f5083d 0x8642fc478b85ae)) (q (w 0x7dc10d86518ca2 0x194611186508f1b 0xf823c7c2890d05 0x174c2d7479186b6) (w 0x1e4e1f983068b5f 0xe3a166c2cd0c45 0xc1a3cac0250052 0x1164252479786e6))) (q (q (w 0xe841d3830688b3 0x1e6e1da83068f33 0x137a1f8c3f10f25 0x115c273479d8736) (w 0x1e862af81fe8f3f 0x2843d1c1d304fd 0x9aa3d2c0d502be 0x96c17d47a78a4e)) (q (w 0x1eae11887a985fa 0xbfc00085190b0d 0x161e25f868e8a33 0x94c3d6c25505f1) (w 0x8de11b87548f5f 0x12f23d8c06902c1 0x93413f47b38852 0x1ede12682c28f6b)))) (q (q (q (w 0x5823dcc3750a19 0xc523ddc0690342 0x1cbc20e47bd863a 0x17162d285c48e5f) (w 0xf723dfc35b0711 0x1ba23e0c3fd064e 0xddc25d46e9880a 0x1f0e1cc841c86ef)) (q (w 0xe223e2c3f50a21 0x17b23e3c38f063a 0x1aca325c64b00c6 0x2223e4c4f506b6) (w 0x1c741bf47cb8672 0xcc41ed471d82a2 0x2dc0a8433187c2 0x1f3e12684c08f9b))) (q (q (w 0x108a120c24104f1 0x10b425d47d1836a 0x9ac2f181548fa7 0x1f5e16882ec8fab) (w 0xaf2389c71305d9 0x11bc16147d9825a 0xc1a3edc12d07c2 0x1e6a3eec3b70762)) (q (w 0x98c15d43af875e 0x42c0a8479b84b2 0x2dc1cc871e8fbf 0x5ac30047e18f9a) (w 0x122423847e38bca 0x168e2e285a28fcb 0x11e22e2c11902c1 0x134c25d47e78656))))) (q (q (q (q (w 0x9ac38c85948fd3 0x1c6616282be8b2b 0x13aa3f5c5e304d5 0x152c3e647ed84a6) (w 0x1c7c0a847ef8b4e 0x1eda3f8c0c10e3f 0xe7c20e47b783d2 0x1fd617182f88fe7)) (q (w 0x12fa2c6c58d05fd 0x1b742b547f78486 0x1b760d884248ad7 0x1f5e2d385830fad) (w 0xe222b9c5850ae5 0x107a3fcc387004e 0xc5c1c347fb8722 0x940e947fd8ff2))) (q (q (w 0x5423ffc27704f2 0x164c1bf48018182 0x125428b48038b3e 0x16262c482fe900b) (w 0x10fc22080290629 0x201e22d843e862b 0xf5a404c4c90a19 0x1fda405c32707e6)) (q (w 0x162c17f47f7899a 0x162e19383d685ff 0x203625d82590981 0x143a407c48f0a2d) (w 0xecc275481184aa 0x20561b983d69027 0x116240bc13107c1 0xfe42864819891e)))) (q (q (q (w 0x1f5e3eb841c87f3 0x206e27086cd05d9 0x143240ec2d50579 0x103c20f481f8806) (w 0x208e19383069043 0x58a412c42d1019 0x1c4a413c15f008e 0xa141784829851a)) (q (w 0x9e401282769057 0x20be14c84ea905b 0x19423c8c4150f21 0x104c3dd465185ce) (w 0x148629080008f77 0x2291c5230001 0x1474000451b8a36 0x628f80008a3b))) (q (q (w 0x6fa28fc54d037d 0x15540df454d8aa6 0x154e2ed84f6837f 0x14d227bc5dd09ed) (w 0x169429b45358ba6 0x14e62c285388a6f 0x156229fc5850a7d 0x176428d45558bae)) (q (w 0x15662e685a88a37 0x162228ec5cd0a39 0x16ec00045858b9a 0x15362dd854c8003) (w 0xbfa290c59b0a41 0x15e429e42ff8b36 0x15a62bc85688a7b 0x1f82291c5790a45))))))) (q (q (q (q (q (q (w 0xc9c238457982ea 0x166e16482ec8b13 0x1e8a2d2c01f01d1 0x159a2d4c005013e) (w 0x1b2c27045bb8a42 0x122c22c45cd8a8a 0xdde1b6837688b3 0xdbe25e836f0981)) (q (w 0x148a2e9c4910a2d 0x175e0aa80bf017a 0x176606d80d50011 0x108a2d5c5230b55) (w 0x13822edc407035a 0x1b3617885dd8d9a 0x129c252820d088e 0x1ece11a87b28fc3))) (q (q (w 0x1c72418c2d70a25 0x19341764833816e 0x20de0108008906b 0x120624082ff0b71) (w 0x137a2dcc06d02c5 0x1b7a41cc26b0966 0x54223ec47f08fa 0x414400447f820a)) (q (w 0x16a605285a88dbf 0xe3a41dc2350579 0x61c397483d8046 0x210604b8522907f) (w 0xaf23dcc3730f71 0x8ac17d484384b2 0x129618f84a4908b 0x1b3a423c0cd0719)))) (q (q (q (w 0x10b423846cf892a 0x136a425c4951093 0x24c1a8484d898e 0x1e0a049c37d0702) (w 0xb8417c484f890a 0x16142cc83ee90a3 0x1616243858887df 0x21a2c4c22b05f9)) (q (w 0x123c37a4599866a 0x1c26384841c8deb 0x105428b485385da 0x215e090879090ab) (w 0xf7242cc12d02bd 0x2176098885b8656 0x110242fc4af06fd 0xafa430c445063e))) (q (q (w 0x200c20e486385ae 0xb5c242851290cb 0x21a609182bc90cf 0x143a41fc2c9107d) (w 0x98c25e486b85c2 0x21be12a82be90db 0x12941c348718586 0x1bd619086f4894b)) (q (w 0x12962478485094a 0x21ce26882470979 0x202c1ee80a306c5 0x103c18283f3064e) (w 0x21de207880e90eb 0x108a43cc2d305f1 0x12243c1487b8822 0x21fe126827690fb))))) (q (q (q (q (w 0xfee1ff83fb060d 0x110421f8029039d 0x9fc129827c9103 0x221606d81cd1107) (w 0xc1a443c50b057d 0xc521d1c3ab0746 0xc1a444c43f063a 0x13b2445c3b90766)) (q (w 0xb2c176488d8546 0x224608e83da911f 0x13a2449c2e30a25 0x1f9244ac4d5052a) (w 0xb6c28847e5864e 0xad423b489789aa 0xc9c3e084890a26 0x10ba44cc7e50a2a))) (q (q (w 0x226428b889b892a 0x2276125827e9133 0xaf244fc29509d5 0x228e16c88a1847e) (w 0x202244fc4cd113d 0xccc1eb48a58e46 0xff440448a7866e 0x105445383a29153)) (q (w 0x93415e48a786b6 0x133412384be9157 0xe8c45388a8915b 0x22a609682be914f) (w 0x582457c2a109d5 0x96c28748b1882e 0x22d612687fe9167 0x175e0a981090bad)))) (q (q (q (w 0x29a45bc87d060d 0xe43aa40ab8156 0x174420e403983e2 0x174616b82ba83e3) (w 0x552259c4b304d5 0x6ac17c48b98182 0x22f61ad84ba9177 0xb5c45fc29d05f1)) (q (w 0x230e09887b69183 0x23161af80d90711 0x1722463c2510585 0x1f401b45c985fe) (w 0x1f61b08890806f 0x201e21f8321100d 0x15ec270849f05e1 0x101442348918d96))) (q (q (w 0x13162628712908f 0x22da464c0d502bd 0x135427548b78806 0x233626885109197) (w 0x58a467c4d10a1d 0xcd402c48d18196 0x9404f8008866b 0x23560f3847491a7)) (q (w 0x7fa46bc1e3057d 0xfb43eb48d983ba 0xb441f6872e8faf 0x2376146866291b7) (w 0x2246fc1e50585 0x89410448e1809a 0x23960f482c291c7 0x214a473c4f30ca5)))))) (q (q (q (q (q (w 0x6fa474c39f051a 0xf8210ac20f042a 0x95416148eb825a 0x23be09182be91db) (w 0x23c61ba836b0975 0x30c0b248f3885a 0x95428840c3824e 0x1e4e1b9879291eb)) (q (w 0xaea47bc3e30839 0xc0c1e048f9848e 0x172442643bd877a 0x172616f88be8783) (w 0x1b32426c2510579 0x1b52366c21b0892 0x123442448fb8d96 0x23fe190830691fb))) (q (q (w 0x240612384cd0979 0x240e15f80a10575 0xf6a482c1850c35 0x70410049078e46) (w 0x111c0e086da9213 0x2221fc43f088a 0xf6a485c09d003e 0xb0a486c30706e6)) (q (w 0x1c5c178490f84ea 0x244606e80088e2f 0x1ce2489c09d0011 0xc7418b473981ae) (w 0x130218bc38f0712 0xd6c406491586b6 0x7b60f68754922f 0x9f23aac3311219)))) (q (q (q (w 0xa1438b490d8392 0x73e0e784448e2f 0x57a48cc12b0eb9 0x1004312491b81ae) (w 0x247e0958160923b 0x147a490c1d31105 0x86c415451f8aaa 0x1b1636281fc8aab)) (q (w 0x20ae190831f0719 0x248e2bd871104d1 0x11da40ac4691029 0x249619383dd066e) (w 0x249e01080230889 0xe3c1c4830b0ea9 0xd8c1b683dc8617 0x1c0744755902e))) (q (q (w 0x17640b240e98006 0x24ae1cd86d49253 0x1a821b6c36d06c5 0x23fc274492d838a) (w 0x122440848ff84a6 0x24be12984e89023 0x132425e881111fd 0x132425e87ed11e2)) (q (w 0x11cc19984789023 0x18ec03185f28667 0x24ce19084569263 0x1c72496c92d0cb5) (w 0x3041bf49358182 0x18e40bc85f0926f 0xfcc1ee49398cf6 0x24ba49dc40f064e))))) (q (q (q (q (w 0x73a497c4bd1266 0x1ef60f580030f7a 0x24f62d087450941 0x19a431d810b0c49) (w 0x190c085862a927f 0x13cc35449418ce2 0xfb420e49438cda 0x1a4c312893d128b)) (q (w 0x1a5c49a8642927b 0x111c49f8943127a 0x7407c81670cae 0x824222820d004e) (w 0x79c00489270396 0x91c12b81490f7a 0xc0427283bb04aa 0x11e4444847b0676))) (q (q (w 0x103c20b884b11fa 0xe0c1e783d1078a 0x20442188805092a 0x12f425d80a50692) (w 0x1cfa00ec8f10722 0x744974027816a 0x123c2c288fe803b 0x1fb425e88f1003a)) (q (w 0x86c33c401d897a 0xe0e09682c28677 0x324218c07502c5 0x178609385e089cb) (w 0x81c1028047106d 0x12f234bc2bf1206 0x7c426f47bd84be 0x15d6092857483e3)))) (q (q (q (w 0x11123f6c0a507c1 0x10b42204837885a 0x23fe12d82ba9113 0x10d2481c1990b71) (w 0x94c47f492f8b5a 0x24d62ba866c91ff 0x24f633883470bdd 0x81c102807503a9)) (q (w 0x251e089891a80eb 0xc5a4a4c7990849 0x49448d494b86be 0x1b400441258832) (w 0x8c0b2491b80d2 0x1a3a4a6c41901ba 0x12415f47878f0e 0xaf24a7c12902c2))) (q (q (w 0x242e4a781611216 0x11e22a8c4970aa1 0x12fc340494f83ca 0x249c0e5820892a3) (w 0x7c0128208924f 0x9f413b89130a2a 0x24ce49984ea92a7 0xaf24aac1670849)) (q (w 0x964131879b009a 0x256622484a092af 0x10924adc03501f5 0xb74477495d836a) (w 0x257e16b82f691df 0x1614123836f060d 0x13c427986450c6e 0x2584427864892c3)))))))) (q (q (q (q (q (q (q (w 0x1246248878492c3 0x143a3c2c04f0265 0x19124b1c4d505b6 0x1354273496589ea) (w 0x25a6391851092cf 0x25ae22984d504b6 0x13aa4b6c4850a1d 0x259e26a896712d6)) (q (w 0x1b3a4b5c2e50a21 0xc2a4b7c321063a 0xd643f4430b882a 0xc9c4b8c3070fd3) (w 0x10b41248009061e 0xd7c004497380a2 0xd8400449758622 0x13041b78823061e))) (q (q (w 0x208e216805112e6 0x25ce1b0832b0011 0x25c4216830f101a 0x10b424a88230666) (w 0x10b44ba880c9047 0xc1c2c2845a92e3 0x10b424a83150fd2 0x1e440268970862b)) (q (w 0x12544118479062a 0x13cc3244315885a 0x90c25e84d10fd3 0x79c0f486371102) (w 0xc5418f882308f2 0x2032411c42d092a 0xc3c411800906c2 0x1334187c42d062a)))) (q (q (q (w 0x12f4121801c862b 0xc3c18a842d003b 0xc562168810861f 0x208e243844f060d) (w 0x208c22d830111f9 0xdbc26688fd89a2 0x212c0e78243097a 0x1254001805103ce)) (q (w 0xdbe18786cf085a 0x7ac05281cb0011 0x133448084bb097a 0x240e581ea9097) (w 0x12ec25e80a5048e 0x29426988fc814b 0x125422284671096 0xdbc18786cf085a))) (q (q (w 0x7ac1ea82bc89a7 0x203413184d31092 0x11141b780a504b2 0xf562168495061e) (w 0xf540fb84f30dcd 0x111405284d10c92 0x12541b7830f085a 0xe742e584c6814b)) (q (w 0x138426e82130a4a 0x1d142e784a10896 0xa24134856f0e22 0x73c01280ff0c06) (w 0x18d422281c103ee 0x18cc0e58972839f 0x90c1298257039e 0x134425d84bd046a))))) (q (q (q (q (w 0x190c22d88070646 0x13e418a84850c8e 0x1b3c22284470956 0x11cc23d8479061e) (w 0x73e24a842d014a 0x11cc0e783330919 0x73e24a842d014a 0x113c411837712c1)) (q (w 0x11cc18786cf039e 0x29624a842d014a 0xb840e7c7e90c6d 0xe6c302426985a6) (w 0xe6c307430f8cc6 0xe643534323872e 0x1832199c3230c2e 0x1a741b7c695073e))) (q (q (w 0xe6434343778666 0x126434c439d8c16 0xfcc19483d887ab 0xe1c18f87fc8653) (w 0xf660248204870f 0x822222c4970a2d 0x1f7421243d987b2 0x29605286448897)) (q (w 0x244a227c2450579 0x134e15e82bf03c6 0x18fa2b7c3e307b5 0x18ce37585e9031e) (w 0xc1a34ac1e50f35 0xfdc37b44d789ae 0x1a76203844a8d33 0x222c15080ad0205)))) (q (q (q (w 0x1b9e1d387928207 0xcd2375c1a10845 0x105435f4045808a 0x16162478584866b) (w 0x1bba35fc4970e69 0x18cc49c46ef8832 0x17260d385c88c67 0xfe2191c32306dd)) (q (w 0x105c061436f899e 0xfe620b85c48187 0x240a2e2c4190e71 0x105c2f047358192) (w 0xca620783288bc3 0x211a39cc4170fb5 0x61c46d47938832 0x124e24985168fb7))) (q (q (w 0x39e073800501d5 0x23a2075c40f1015 0xff444c4807831a 0x67c0d780e69017) (w 0x1aa40b7863081cf 0x20f600f883c9047 0x4ce00180050265 0xbda1a6c34d05fd)) (q (w 0x2126148884785c2 0x822425c29105ed 0x232244cc05d0382 0x60431148db8226) (w 0x1104430845a91d3 0x23f6065815e8883 0x1440f549038232 0x1fd20f5c47308e2)))))) (q (q (q (q (q (w 0x98c2744471832a 0x1ab422486b888e7 0x24e604d80e28feb 0xaf24b0c40f07b9) (w 0x123c25349718136 0x25d6203879892e7 0xaf24bbc44709dd 0x1a5a3f6c12f0fda)) (q (w 0x1fe24bcc1e5092e 0x41c291497b86b6 0x48c1ee497d8212 0x205e195881692ff) (w 0x26063a086e10011 0xae24c1c23f0585 0x11da4c2c2d9047e 0xaea23bc4751136))) (q (q (w 0x9413c489b849a 0x1e5a4c3c24d10fe 0x1e5e1c4838f063a 0x9e24c2c11f1309) (w 0xd242b7498981b2 0x262e22484348adf 0xa241cd80b90db5 0x263616d82bc8db7)) (q (w 0x9e2493c515124d 0x71432b498f84b6 0x128c27449918d16 0xb8426a82f70a1e) (w 0x264e26484e88947 0x143a3b8c48f0ee1 0xa7c251499585ae 0x30405a860c8947)))) (q (q (q (w 0x6140c085e48c1b 0x18dc05b866a932f 0x2dc32c49998c0e 0x17d232cc60d0c0a) (w 0x1aba4cdc17102ea 0xf6a4cec663038a 0x10541ad83310f2e 0xc7c19083348663)) (q (w 0xcd6060826c863f 0x8040fe803d03d9 0x137425684348f2f 0x10d426187b2895b) (w 0x149c2d784dd0de2 0x16c421a44dd8d96 0x1ece00f815e8b63 0x224cfc21b05dd))) (q (q (w 0x94131895712e2 0x96412f827704f2 0x268627886a492af 0x268e10c80630e7d) (w 0x19fa2b4c5690b95 0x12fa111c78d0446 0xf9417f45cb849a 0x26960f288ee8f1b)) (q (w 0x1632485c90b02bd 0x1e321f2c3e907ca 0x33c13e478d87d2 0x46c00441cd839a) (w 0x26a60e28434934f 0x81a4d5c07102c1 0x4543d849ad83ce 0x26c61b084be935f))))) (q (q (q (q (w 0x11d24d9c44d09d1 0x112a243c487064e 0xa7c27549b58bb6 0x130c3ab49b7899a) (w 0x26e61fa884e8eaf 0x207a4ddc3e3109d 0x840ea481f8912 0x26fe1e284be937b)) (q (w 0x5424e0c5eb02a5 0x1e9a4e1c5eb055e 0x1e9e0a88545054e 0x1a6a4e2c2e51199) (w 0x103c1ed469b89ea 0x27262648510938f 0x13824e5c25f0a21 0xcdc18347fb8ff6))) (q (q (w 0x1a7a19bc4a70e86 0xbe234fc66b09e6 0x12144b94743853e 0x273620b816492e7) (w 0x273e03380650a41 0xcda31ec6590c79 0x170c0ff433786e6 0x274e3de827893a3)) (q (w 0x9f24eac229094d 0x15ec05886d31212 0x1ffa484c2ef0dfe 0x97c45949d78486) (w 0x90c26889be9167 0x254e1ec8952937f 0x24ca4ecc0c50011 0x25ca499c89509aa)))) (q (q (q (w 0x11ec40449db841a 0x111c39784a107c6 0x264e39489930722 0x277612a825b04ed) (w 0x5540e080b104f9 0x6c60d8842293bf 0x187a4f0c28705d9 0xe5c34849e3850e)) (q (w 0x279e20b81ba93cb 0x1bc22ddc5bb0479 0x8240e082d91076 0x19e420e85a70ae6) (w 0x1c4e27d87129077 0x137a4f4c2bd058a 0x27ae2e782ed0a0a 0x8d437887110af6))) (q (q (w 0x8240e0828713d2 0x195c41d86930cf2 0x81a41dc1230d22 0x111c2e649e983ca) (w 0x18ec25482871172 0x1743b686790cae 0x27a44f285cd8d22 0x27a64f3819102ce)) (q (w 0x18ea3b5c2190ed5 0x27b62bd85eb1172 0x24c44f6876b0cf1 0x193c3b5c6910cae) (w 0x279c0c8816713d2 0x2004420893693d3 0x18ec2c6805f00c2 0x10741b383e9068a))))))) (q (q (q (q (q (q (w 0x1644365870709be 0x15f42c089ed0bd6 0x19e414382f10af6 0x1a44349820d0cae) (w 0x59c4f489e500bf 0x7ea030c9e70322 0xafc13e81dd0382 0x55416281050162)) (q (w 0x14b42a582ef02a6 0x13ec26d41fb8b06 0x22420c4a9088e 0x71c4c189e983c6) (w 0x254e091874112a6 0x175420e88410ed9 0x193c10c81fb0b4e 0x27a23b6c63b12a6))) (q (q (w 0x193c1048207038e 0x1d043b6805d1262 0x1db634986910cf2 0x1d0400481e31309) (w 0x13c434748418dc2 0x1db4420822c92a7 0x210627886808edb 0x64403089e50ed9)) (q (w 0x1072030c16713ce 0x141626f82ed0a0a 0x17ac365857b0b3a 0x173c28249838a8a) (w 0x15c438887070af6 0x22e444c83348a0b 0x1594262823c9133 0x25415e8001058a)))) (q (q (q (w 0x41401d8011046a 0x22e4400833504d6 0x141420b85e90182 0xa942f682871306) (w 0xe5c2f885ff02ce 0x4627885fa8003 0x6ec2b2c1231145 0x9e412680108bf7)) (q (w 0x17f400085fb02b2 0xcd2008c0610bfe 0x173441d40618bc6 0x17e02f876b0c9e) (w 0x15ec3a885eb0dbd 0x1736140820d05e2 0x59c0dd89e500bd 0x42fe405f882e))) (q (q (w 0xd1c35b400180be 0x178e4f2841c80bf 0x600882930001 0x200420e813b05d9) (w 0x1c4429587070af6 0x13c433040118ae2 0x1dae12388de8bf7 0x4f405f80bd0071)) (q (w 0x1dac082815302a2 0x152c29f84f10cc2 0xb443ed841d0b4e 0xa2c30f863507da) (w 0x198201cc397050e 0x187c168876b098a 0x1740e08550827b 0x260c09e88b9066a))))) (q (q (q (q (w 0x187c36f83970a0a 0xe44c187d70c36 0x12a435b4039872e 0xbc4223849f041a) (w 0x17ac365857b09c2 0x1a4a09ec1510a8a 0x69434880398072 0x127e0b380010332)) (q (w 0x131628e853b0221 0x5440e18065012a 0x70e19a826b02aa 0x3044c185050fae) (w 0x14761cb8657050e 0x18d430d82870fad 0x1a4c29dc3970a3a 0x193c348853f854a))) (q (q (w 0x6940b38679093e 0x237a24fc0010332 0x4c44c046df847e 0x2c423f46df8dbe) (w 0x170e2e1820288ff 0x2c40ee876b82aa 0x9dc13c82c30382 0x33c0f480089077)) (q (w 0x1d0411f82790586 0x2f429082149147 0x54c0a8806500ce 0x4c44c3800891bf) (w 0x228c08288df0c8a 0x10742d3854b09e2 0x1d0431283ed0fb6 0x1a4c1cb86df0c9e)))) (q (q (q (w 0x228e27886b88dbf 0x6940cc86df0d21 0x4c400448df82ce 0x13c41a489509303) (w 0xaf4058826306fe 0x21024a8c68504f2 0x11fc4a84985849a 0x169c2a5898504f2)) (q (w 0xe5c20e859d0b22 0x1a0c342862307da 0x127c46f863908ff 0x40cc81a502ce) (w 0x18742e68898893f 0x1414152853b0c3e 0xe5c3eb861b1306 0x14ee33c82930502))) (q (q (w 0x30409e81050ea1 0x4f634283970502 0x192409e82930cc9 0x66424f86910a76) (w 0x60b38001034a 0x1a2209ec0630a9d 0x33c4c040018002 0x163a24fc74104f2)) (q (w 0x25c1a881110a7a 0xd460f2864e8223 0x7e4104c2090c9d 0x7e6106805d0382) (w 0x1d6a04ac0950b75 0x794327864b0432 0xd4229dc1dd0bda 0x14ec45c853d9262)))))) (q (q (q (q (q (w 0x1e3410a83508b77 0x30420e83810636 0xcbc240421585de 0x7ce28381f3093a) (w 0xf94292820f06a1 0xe4c27584c303e6 0x76410a8391072a 0x15ec2ce82ef05da)) (q (w 0x15142f585df0b26 0xb1429d85bb0a86 0xf7a0f9c2c3057a 0x13ac02283b306c6) (w 0x91c12c82450292 0x7cc1bd82d9015a 0x40c881a502ce 0x1160c8863b0246))) (q (q (w 0x64606087eb1001 0x1a4c00082a10089 0x18c37f40458aca 0x83e168862483e7) (w 0x41e888ad12a5 0xe4443242158d26 0x133445684eb0692 0x21c21d9c0c106a3)) (q (w 0xecc4a943e583ca 0xac03d833c8767 0x222c0e883130012 0x3cc03dc3b901ee) (w 0x10b40f2846503d2 0xb0c4d884eb079e 0x91c26688ad1202 0xecc1f684f10c5a)))) (q (q (q (w 0x6ec10a816706f6 0xc4e0008045029a 0x79423281e900f5 0x13ac1e7842d0162) (w 0x24041a882c31362 0x198412384cd115a 0xc4c30f83ed09e2 0x854000816706f6)) (q (w 0xa84022814d0376 0x105c30d407b8002 0xc4e0cc863a842b 0x1a4c03d804513ce) (w 0x98c07984ea808b 0x1ee14d82bd04f2 0x8fc13c80cf0011 0xa6c19ec7410262))) (q (q (w 0x120611f807a8767 0xa6c24f43b38766 0x240e6842e893b 0xadc09883d308f2) (w 0xa6c3a0849d049a 0x600080450902 0x19e2022c2a106a1 0x8640f940018002)) (q (w 0x6000868883e7 0x1aa427882470d49 0xafc17a820686a3 0x12061cb841c88f3) (w 0x127631283ed0d25 0x1134345449f8bc6 0x10741c8888d0ece 0x80c0ee879a889b))))) (q (q (q (q (w 0x11341c881c509d6 0x17ac2af859d083a 0x195c15188b90a8e 0xb4c39b444d9262) (w 0x113432782a30ece 0x6bc0d38167093a 0xa8e0cd863b0336 0x14f408284790c9d)) (q (w 0x22e4400805d1262 0x169c2a5865702ce 0xa8c31d8167093e 0x69e0cd81af034e) (w 0x1a4c151c24d12a5 0x33c470444d834e 0x8fc13c82bd0576 0x69c14b874105a6))) (q (q (w 0xb4c15e40018002 0x60008688834f 0x13c423cc2470d1d 0x7e445c45078d26) (w 0x14ee2b5826a83f3 0xa9428e80390c9d 0x4fc15e451d8cf2 0x1cbc42041418282)) (q (w 0x22e402e87cb041a 0x59c20e85a70a96 0x103434985fb07c6 0x13ac1c8837301ee) (w 0xb141e281bb115a 0x5041e382bd04c6 0x3de00084170a0e 0x193a206c51d1145)))) (q (q (q (w 0x103435e80390a7e 0x12fc0b380f70cf2 0xf141e382bd04c6 0x420b85070282) (w 0x3de27886488073 0x98c25f80390c8a 0x141c1e283c7057a 0x1d4201cc001082e)) (q (w 0x401c840d878e 0x11fa283c23f0073 0x6ec1e3807b11be 0x59c2838141081a) (w 0x1ee01c8001082e 0x10340dd83b311bd 0x1ec31c85070282 0xe600084170072))) (q (q (w 0xe41e381a7089a 0x1ee1a880398002 0xaf413184bf1341 0x1aa403d83c5078e) (w 0xeea000c0010072 0x13a41b980398642 0x2374302407b89d6 0x1e3c30441418ebe)) (q (w 0x2e430141a78ebe 0x18621a8c37b0cb2 0x13c430a437389e2 0x113626a88ae8767) (w 0x1f8223fc5290941 0x1e0420e4507890a 0x1604365870709be 0xb3c0df451d8afa))))))))) (q (q (q (q (q (q (q (q (w 0x86c37182ef0516 0x7ec14087488a53 0x1ad20fdc2190b06 0x7e4178453d890a) (w 0x7e628a85830a96 0x7c229fc29304f1 0x11322a1c4c307c6 0x42b5c4891116)) (q (w 0x145400089630a2a 0x144c1e382bc8b77 0x15ae2b589628b9b 0x14421efc46707bd) (w 0x100416e81231086 0x12d426185868bbf 0x175449b84df0692 0x9ac0fc82350b2e))) (q (q (w 0xa1c1cb801104da 0x195c34886250182 0x59c20b80118c76 0x16ec34486790bbe) (w 0xf7a0fcc5150002 0x14444e485130ee6 0x23bc20082dd0246 0x16ee242868c87bf)) (q (w 0x228223ac32b08e9 0xd24401433d867a 0xcf616d833c8bf7 0x20b2302c5150002) (w 0x18140fc461d847e 0x1ada0fcc1f90526 0x210a302c62b05a2 0x1054343462d85b2)))) (q (q (q (w 0x15ea0fcc1f90cc3 0x16322a0c2f10a82 0x14fa3afc3eb07ce 0xaa43d04773847e) (w 0x111c4d447818a8e 0x105c3f4478d8852 0x7cc15481fe8f1f 0x151c2af85f30432)) (q (w 0x53449880c11172 0x59c33487a18cae 0x105c31d47cb8d0e 0x7e432787cb0fd3) (w 0x1fae27986928f97 0x1e3434548038cd2 0xc54408828109d2 0x15ec34782ed0992))) (q (q (w 0x15142f584f50b5e 0x30431282c90fbe 0x1e3633486570c76 0x69432781671006) (w 0x7e434387cb0332 0xe5c14388529083 0x1a1c00886889087 0x21043e581a50332)) (q (w 0x19a23e5c67902ce 0x75c147484183f2 0xbbc1788201059e 0x232a147c5610b02) (w 0x272434745618536 0x24c448484f5058a 0x138c4b5488d829a 0x83432885610952))))) (q (q (q (q (w 0x14540dd8401111a 0x193c0a6829b02ce 0x12a63e588410fd6 0x222c346848b1149) (w 0x1a3c39489930772 0xbbc2bf874509ea 0x122e14d86250592 0x1ca424283b91149)) (q (w 0x86c34684f50d1e 0x3cc121827889c7 0x25cc14d86b30e52 0x122c106821b09ea) (w 0x59c3f584a9034a 0x12a642087cb0c9e 0x13241a385c10c85 0x6ec2f486450802))) (q (q (w 0x12a43c784f5082e 0x1a2425483131082 0x15ec15889c08377 0x24a189c2ef0eb6) (w 0x148c2c7875f0636 0x2c436c841c8127 0x704292827d0ebe 0x80416782810516)) (q (w 0x54a254c2ef05e2 0x24c42b0c7810556 0x24c40b38313029a 0x25cc2ff457f829a) (w 0x83410c865109e6 0x7e432786690afe 0x163e16486248aff 0xf9c05e84f50125)))) (q (q (q (w 0x18941cb883f0fbe 0xc4c03380650d22 0xbbc2bd85eb0b22 0x25cc34640938b1e) (w 0x13cc349821b041a 0x15fc0d280930627 0x1a1c32781670cd2 0x1fa434481bb03f2)) (q (w 0x24220ddc4150cf2 0x7e6031821902f6 0xb142af88d9057d 0x30445c81f30a8e) (w 0x534498817b0cae 0x20ea2bfc5f30432 0x1d041ef86930546 0x193c091817b0536))) (q (q (w 0x138411687468547 0x1db41a382810d1a 0xa8c34885df072e 0x48c2bf81fb0baa) (w 0x145434389310be6 0xa8e0bd864f029a 0x1d7c17f83930839 0x14940df8341068a)) (q (w 0x268c2ce82cf0506 0x22e406085eb03e6 0x24c42f986250cae 0x193c0bd814d0d0e) (w 0x76c01642cf8546 0x146c03c8531068a 0x41c09c8109017e 0xb140a981550a82)))))) (q (q (q (q (q (w 0xa3c0fc85330a56 0x157c2bd84a8805b 0x1d7c2eb85470bd6 0x1e62f18397068a) (w 0x3b426c829b0059 0x193c10c868704ce 0x1e4348402d82f6 0x8640fd85a7005a)) (q (w 0x1a1c49885f30c4a 0x193c0a682a3059e 0x1c5419a402d82f6 0x13ac19c888a80f3) (w 0xb6431681470286 0xbc205fc0ad0542 0x1c4a083c17b00f2 0x48c05f41098a06))) (q (q (w 0x13c4022868e817f 0x3040bd869307da 0x2fc2b586250cae 0x70a022c6870376) (w 0x177c34989830a0a 0x441cb8287026a 0x195c06080450d22 0x5ec327814d0d0e)) (q (w 0x8fc3ff4011854a 0x2fe08f89a6808b 0x4e617686e30c09 0x1dca0e1c23f1319) (w 0x4bc00441db819e 0x2120fdc13103f3 0x1ffc4d980f5045e 0x10c02484eb0ee6)))) (q (q (q (w 0x7ec11f89570586 0x440ed87410012 0x1b7a016c1bb005a 0x15940168691067a) (w 0x5340bd80110d0e 0x19c2008c0110526 0x200a016c6b709e6 0x135c27540438022)) (q (w 0xd6081888b006a 0xb9401a840b0a21 0x1e8401ac2a109aa 0x193c0dd80430cd2) (w 0x216008868702f6 0x3d6183845309d9 0x2232081c4f30cd1 0xd40bd85f30432))) (q (q (w 0x6ec02186690802 0x21414d80110c9e 0x10e27985ee806b 0x200c0bd814d0f19) (w 0xd400886870c9e 0x6ee2788672810b 0x200c33484e30915 0x193c01a80850536)) (q (w 0xbc201ac01102f6 0xd344e740858a3a 0x5443c0833f0686 0x76e155817b0e3a) (w 0xb14164891d0a25 0xa3e0bd8560845f 0x273c05e81db0b75 0x21414581bf051e))))) (q (q (q (q (w 0x5ec16282c7045e 0x1b3c3454085872e 0x1b54184844703b7 0xd941b3837d09b6) (w 0xcb41cb834307de 0x8bc427868c845f 0x15f434785910d96 0xbbc39784f50af6)) (q (w 0xe5c3f58401010a 0x193c049813509e6 0x19a4348831302f6 0x193c0088687006a) (w 0x9ba008c689082a 0x443f440358ea6 0x61c0c785e68023 0x24e150872a810b))) (q (q (w 0x4d6143839709c1 0x1f5a117c2470579 0x1b40ad428f830e 0x18ba0adc0090192) (w 0xa1c348429b93c6 0xe5c42942a38cae 0xc4e0c38624859f 0x19e2196c51503d5)) (q (w 0x133427440118022 0xcf61a585188673 0x188a1a0c8c30011 0x13cc333434582de) (w 0xd3614e88508697 0xdf60b781790bcd 0x19221efc25510d9 0x26fc28843ef9046)))) (q (q (q (w 0x6bc2c4440b89a2 0xdf448285e888a7 0x1a3410e85f286fb 0x12a642880108917) (w 0x200a26bc16f0fbd 0x124421744a98952 0x144c287872309a2 0x1214196897305ea)) (q (w 0x1d9c00884a91006 0x1a2400884a9035e 0x13d427986ba865b 0x12440dd86768923) (w 0x4414e832c8377 0xbe40008686865b 0x1732000c41505a6 0xb5c242850f04b2))) (q (q (w 0x14540008011065a 0x4414e8011065a 0xbdc0d782308003 0xcb400882d305f2) (w 0x6008829d0002 0xaf2008c16b0c4d 0x1442196c82d03f6 0x1822254c4d500f6)) (q (w 0x180a271c17b02ea 0x1802281c17b031a 0x186a282c17502de 0x141628286030302) (w 0xbe417b822b036d 0x14762ce88f68a37 0xf04223844903b5 0x167434787c307ce))))))) (q (q (q (q (q (q (w 0xcfc27a83090d96 0x15e42a285eb0686 0x1894348893f09ae 0x1aca0edc0b70cd2) (w 0x182c0ed867109ea 0xcb611f832c89af 0x102c19684d70d0d 0x41bb82e10a36)) (q (w 0x135e20d84f903ee 0x426b82e10951 0x1a32254c41b03ee 0xa4425441db83b6) (w 0x182c1cf86908953 0x18ec20a84a889af 0x106c0fb80010a0a 0x152c4ef82008953))) (q (q (w 0x135c20e45258a5a 0x8c425189bb0a63 0x169c20d81f70002 0xb8c17b82f90356) (w 0x6ac10689310a4a 0xb8c14882f905ee 0xa4417c45258952 0xb8c29281670a67)) (q (w 0x12a633c863b0952 0x179a292c2951195 0x15064cb86010316 0xdda254c4170951) (w 0x1f322b0c41b082a 0x1fa42b2c60b127e 0x433085a70a96 0x10722b5c41b03ee)))) (q (q (q (w 0x13d430a4579893a 0x152c2b2457f8c0e 0xa4419688028b13 0xc1424681ea8b1f) (w 0x26cc22883850776 0x1ffc41784e90876 0x95413189dd04f2 0x106c0fb80010a2a)) (q (w 0xfb431043058b1e 0x27c25f84910cee 0x198420e837b01ca 0x106c0fb80010ac2) (w 0x98c13c882d0ad6 0xc142c782df04aa 0xc16148858f05a6 0x418282df0a09))) (q (q (w 0xc162c7841b03ee 0x5e60bc818b0c05 0x5e42f481750bc9 0xc1620b830482f3) (w 0x1a121c2c34b0d09 0xc1433c43ed89e6 0xb8c45d43058952 0x124617089c88877)) (q (w 0x231c254c46b0f9d 0x12422b0c5a90136 0x19a2248c4c900f6 0x163e347856b89ea) (w 0x3b420d88030922 0x2012248c29906f6 0x76a2ddc2e7060a 0x5d440787670876))))) (q (q (q (q (w 0xc1427c84910732 0x76e148880305ce 0x1246247848503d5 0x175e40282911169) (w 0x76c0fb82e7060a 0x18564a986928c0b 0xd2425446058c0a 0x226c15e81051066)) (q (w 0xe640ba824d0a2e 0xa4428d462d85ae 0xb5c11f82bd0246 0x151425788fa8a37) (w 0xaf408287cd1066 0x12be16b8691047e 0x1a3425782990089 0x5d40fb88050d16))) (q (q (w 0xc14316868f0732 0x76c302851b05ce 0x203a0edc41b01da 0x275a257c2e7060a) (w 0xa418b451b900a 0x14c2302c27d071e 0x4141f181510dae 0x542316c3e107ae)) (q (w 0x97c25f4645927e 0x23c423483d68ca3 0x4cc18683c307f6 0xcc41c78389062e) (w 0x145c402865104e2 0xc1428d446986b6 0x11a2328c1f705ce 0x194434382990836)))) (q (q (q (w 0x76c07682e7060a 0x13a41d5845688d3 0x22d2339c299105e 0x175c23446b3900a) (w 0x1aee173830503ee 0x19ce402880f0ce5 0x2482367c4f10d25 0x185236bc8830052)) (q (w 0x1f2433846bb8d76 0xe3c18e83c28db3 0x964339431d8712 0xb9c18281f70ffe) (w 0x19ce170877e8787 0x167420e83e30ffe 0x1d9c21d86450bd6 0x1fd2322c1f70162))) (q (q (w 0x1d14250866909ea 0x107423d85a10db2 0x212c1f1850f041a 0x181412c867305c2) (w 0xb9c182864504f2 0xf0e34382910786 0xe4426b82991195 0x76c0ba80ed0786)) (q (w 0x16ec23484af0d76 0xa6627a86b883b7 0xa441e1c1f70089 0x76e31d81db0b76) (w 0x11a630384f30c31 0x314120464583b6 0x19ce25787668483 0x19140d787ad0ffd)))))) (q (q (q (q (q (w 0x191633985bb03ee 0x76c322829708d1 0x1ae60ed860a8c8b 0xa5c3b381af10a1) (w 0x12be25786450d72 0x18da14cc2990ce9 0x175c1d9464592ca 0xb9c18281f70c32)) (q (w 0xf0a1d9c4af03b6 0x12bc1d982970b76 0xece37981fe852f 0xb9c18285d30ecd) (w 0x11625781f7008a 0xbe402281af0c15 0xa5c25782d703b6 0x17c2ff40458522))) (q (q (w 0x76e279893c80bf 0x16e214bc069123d 0x19440dd43c381b6 0x17e0ed805e895f) (w 0x25ec18e881511e1 0x49c46441db86b6 0x12be14884ae8b77 0x88a328c41512f5)) (q (w 0x99c1a8422383ee 0x1ae620986ea86a3 0xa5a35dc193135d 0x2744b84297882e) (w 0x1bae0d289b48dbf 0x1c0a0f9c17703e5 0x6541fc46f38832 0x1c0e0258754832b)))) (q (q (q (w 0x19ce022819f0ce5 0x232400f87030011 0x19cc096816102be 0xb9c1828045095e) (w 0x1cae09487b68e27 0xc140fb86b30e25 0x1ace14884af05ce 0xb9c182867310b1)) (q (w 0x11435980df095e 0xc162308516808b 0x12be17082311095 0x19cc359c29110a1) (w 0x76c18b4045808a 0xd6c41e41db86b6 0x11602286888ce7 0x19b2381c0070e05))) (q (q (w 0x48c40e471389ea 0x13cc2eb86688e83 0x175e30a81f70d26 0x12ba3a3c4f50c6d) (w 0x6d42eb81f7101e 0x13d430344af808a 0x1d4e35d80088baf 0x179a3afc29110f1)) (q (w 0x1f8c301476d82e2 0x19240b486308ee7 0x6ec257875e8eff 0xfce1f9844a8ebf) (w 0x5a43b6444b8362 0x1c4c352476d8ee6 0x12bc359875e8d4b 0x14ce25785328d67))))) (q (q (q (q (w 0x1acc0fb82f30a35 0xa4417e42f38a66 0x182a179c4af05e6 0x1a34348868b1256) (w 0x25642df86d4895f 0x14ce12580088a37 0x16fe33583970cd9 0xbcc359c4450c9d)) (q (w 0x17d4008863e85e7 0x5a4320401186fa 0x125c327437d8c52 0x19ac4cc837e8ebf) (w 0x1ade27886b68cd7 0x17da3c0c1690c4d 0x1ff23c6c6ab043a 0x1e3e1ad80eb0f32))) (q (q (w 0xcda3d0c35b07ad 0xcde21284230456 0x1dcc30d817d0bd1 0x159431d476d8eda) (w 0x1dce27a86708acb 0x16fa3d6c4f50ce9 0x1a9414c83970d36 0xf0636583c08533)) (q (w 0x134a2dfc24b1311 0x18b234dc0e50136 0x26b23e4c35b0656 0xdd418e47cb80d6) (w 0x231412780d9097e 0x364399431d86be 0x1cce14686cc86eb 0x1f3e27185030c71)))) (q (q (q (w 0x181a0c5c18b0be1 0x1ed23ebc667031a 0x1cac07247e383a6 0x125c3f185610012) (w 0xf822b0c6150a2e 0xcac05885790bf6 0x17c03486bb02ca 0x1fac33545fb8d0e)) (q (w 0xf8c20e859d0b22 0xcac1f083dd0692 0x15842fd841b06ee 0x182a2fdc41b06ee) (w 0x48431d85790fde 0x1a1c20d83770256 0x12ba2fdc5fb020a 0xf8c20e859f0d96))) (q (q (w 0xd8425f84c307b6 0x16242d344af849e 0x4742bc85898c76 0x17ec00484af024e) (w 0xddc30a85610d0e 0x64c46441278836 0x158614b8766895f 0x59c2b087a50011)) (q (w 0x111417981270f9e 0x11dc492848c824f 0x10bc098832b03d2 0x92c06c87a2891b) (w 0x123624680088ac3 0x158622281270ac2 0x106c2b0831d0681 0x1b0c4034561824e)))))))) (q (q (q (q (q (q (q (w 0xf8c31b86030c72 0x1e441eb862d0242 0x76c19580b101be 0x21541ad831d0012) (w 0x49c0dd82f30836 0x209c00441db8ac2 0x59c3e787a501be 0x111409382f303b6)) (q (w 0x3140e9889c824f 0x76e093848d018b 0x76a18ec1990e4d 0x13ec39741db888a) (w 0x3141a0441b89fa 0x49c0ed8517092e 0x1cba0edc1bb018b 0x19bc28d850109fe))) (q (q (w 0x19da1a0c4f30836 0xe1410d83410fd6 0xd0606282f30c9e 0x188431b870b11f9) (w 0x18c448186488837 0x61c0bd841b09e6 0x3141c2834102ce 0xb422282f3024e)) (q (w 0x34c3df40c5818a 0x3141c883970d0e 0x19e2062c12703b6 0xa34305412785e6) (w 0x49c327868b0d9a 0xb143ad41db89ae 0xb0c15e834183ba 0x12360e9827c8837)))) (q (q (q (w 0xaf20e1c1c30189 0x4c40e144fb8a66 0x10741b382fe89ff 0x15ec2ce86d50a52) (w 0x17ac19f83430d96 0x7e217fc1510a8a 0xbba0e1c1c309fe 0xf8c43241f98d8a)) (q (w 0xd9e1f083dd0692 0x34c34383970656 0x18920edc0b103b6 0xf741f18401107e) (w 0x13fe10d86690656 0x1a1c28dc6d70719 0x193c27f8391072e 0x100439e872e89ff))) (q (q (w 0x13fc33c452987c6 0x70c06282f303b6 0x23f43d885e483b7 0x63c0bd818d0c76) (w 0x182227fc1670cf2 0x13fc0ed418b8316 0x74c13d41db85e6 0x19a427a868f049e)) (q (w 0xa3430589d90012 0x74e32786cd0502 0xe5c34383750011 0x1a1a0e9c1d30722) (w 0x14a41c88397118a 0x13d4356836107b6 0x3140e9866f0012 0x49c10d81db0386))))) (q (q (q (q (w 0x100403e41d38c9e 0x232430d88c90c8a 0x59c0c3817b0012 0x3140ed812703a6) (w 0xe2434341278386 0x18e20e9c391072e 0xbfc30041db868a 0x93e366828d0c06)) (q (w 0xd242f5851d07ad 0x1a1c31d871d02a2 0x1234058824f01a6 0x13c08286cd0502) (w 0x193c33c81210256 0x13e345812705e6 0x34c30187c90afd 0xe7c343851b0162))) (q (q (w 0x4ac0278391072e 0x15f2027c1c3024e 0x20fc17783e70782 0x19a431284f50592) (w 0x474004424f8892 0x13e419f8343049e 0x93e327868b0436 0x2213dc09b0011)) (q (w 0x93c13d81d30146 0x70c0938679009e 0x1802027c2f3018a 0x186a062c1150196) (w 0x3140b141218242 0x186a062c121008e 0x3143ae8009023a 0x59c0c3817b031a)))) (q (q (q (w 0xbcc0938679009e 0x118c289404f8d1a 0x48646d8752818b 0x49e24b81e70fcd) (w 0x12fa027c445009d 0x36444e41c386aa 0x61c0bd861a83a7 0x5ec31d41db83b6)) (q (w 0x10041ed424f8cf2 0xcfe4d381da85ff 0x1a421a2c4970f95 0x1164183404f809e) (w 0x144003875486eb 0x13ea028c8a909f6 0x96447a43c191ae 0x28405184c088b3))) (q (q (w 0x28e407804e8143 0x12360c7818d0bc9 0xcfe0ed811f067d 0x21431181850be1) (w 0x22a402486ee810b 0xd3c19e405180a2 0xcf60b3870c830b 0x70a1a7c301103d)) (q (w 0x86c38741c3899e 0x86c25044fb8dc6 0x146e140897689ff 0x242a1a8c3510c79) (w 0x60c2f24529825a 0x15e606e85b88ac3 0x179a1d0c3a1116d 0x18022bfc17f0312)))))) (q (q (q (q (q (w 0x4ac42d45618ac2 0x21e02d80868b3f 0x3ee07d825d0201 0x1952080c57f0ac1) (w 0x5b42f341a7834e 0x266c31f456182ee 0x1a220bcc1790c1e 0x5a431c424f849e)) (q (w 0x18022bfc6230c12 0xa2421f45b982e6 0x183c0c485f48bcf 0x5b42dc448d891a) (w 0x17ee18686e88b73 0x19ec313816d0c7d 0x1c6c0a841db83b6 0x18b628a89d48c2b))) (q (q (w 0xbaa1bac48f06e9 0x121431642eb8436 0xb2441a87de8c5b 0x12340c5867a8c7b) (w 0xc4e18986788317 0xbc2322c6e50cfd 0x5fc30d466b8282 0x15fe2bf85b90c06)) (q (w 0x1092107c20f0d25 0x7142f645b98752 0x10643a646ad8bee 0x1c242aa4117822e) (w 0x1a3432b860b031a 0x1a5a362c6890cf2 0x1a5e176820d058a 0x226ec28709b9)))) (q (q (q (w 0x68421246d78c5a 0x186c0c185e88dcb 0x1a5e34b82f08e13 0x1de2189c3130d11) (w 0x13444d470b833e 0x19344cf404d9156 0x1bfe16286fe8c9b 0x1a422b0c5610e11)) (q (w 0x23fc13c47098f0e 0x7c105471b847e 0x1c9e12582750012 0xd4632c83510c69) (w 0x1b9201ac1c50069 0x10442dc46598826 0x1cae4e881548dcb 0x25e1b280970a31))) (q (q (w 0xfc00981d703d9 0x54c10081ff011e 0x4e2a5852d02aa 0xfe00285a9062d) (w 0x160c178801305dd 0x3bc04581508027 0xfc4211408b8166 0x4a4472408f8e02)) (q (w 0x75e34e84228167 0x7b626385690479 0x23fa0ffc2d1133d 0x16441bf423d83ca) (w 0x92c04d82c2898f 0x64608581908497 0x13ac28cc25b0a21 0xc84274452d89aa))))) (q (q (q (q (w 0x69e0a081a689d3 0x15a626a825b0f89 0x145a34ec3f51041 0x258c3344701878e) (w 0x1cf6408868f09ea 0x14243a6c8ff09d5 0x5cc38b4753912e 0x1d4c3344717816a)) (q (w 0x1cf4408868f09ea 0x13d444b86688ea7 0x146c25047558d1e 0x146e2bd85bd05e2) (w 0x1b4c0fe85251321 0x10041fa83130a36 0x193c10d87550a12 0x11ec3a981dd03ca))) (q (q (w 0x1a3c27a86690e7a 0x259c34686791022 0x16f44c8892e83fb 0x1a2c23d84a1052a) (w 0x19e410d88b30852 0xc4c1784509888e 0x160c4e485690802 0x11ec25085c704b6)) (q (w 0x111c14086791166 0x1a241cc83668a37 0xf1430681730d0e 0x18ec18f85690796) (w 0x1d430589c9097e 0xa8412d82530cae 0x13242318465052a 0x8344598497085e)))) (q (q (q (w 0x1e7c284864f0a36 0x10bc394873b0992 0x259c346867903fa 0x139c228896880eb) (w 0x13d433484d505b6 0x1d603a83150d1e 0x19e20fec1b505f9 0x2dc1bf431f8546)) (q (w 0x5cc3e644518736 0x152c17686c90a13 0x12fa28dc1730b06 0xafa292c26304aa) (w 0x1b1c0a9456985aa 0x15142f588908b7b 0x11ce12d84728c1b 0x219cc29f0671))) (q (q (w 0x103c00046c78366 0xaf41e884c08d93 0x81239dc24707be 0x1c5a39ec207137a) (w 0xedc36e47178436 0x100e0d884030dbb 0x1a5e0f284970d2d 0x1afe24483270d7d)) (q (w 0x100a3a9c47b1329 0x1e6c2874403881e 0x222c277475585b6 0x75e0d481d689df) (w 0x12fa3aec4851165 0x13444c6878b0796 0xc9c4bf4247848e 0x1e7e0ea820a8f0f))))))) (q (q (q (q (q (q (w 0x1a623e2c4f50ca5 0xe9c1d047c9832e 0xf5c3c283da8743 0x1e1611f898e87af) (w 0x7ec3c281c70781 0x8fc13f43c1838e 0x1ac11943c18782 0x1a6a119c3d90416)) (q (w 0xf0400f81d301aa 0x78c02382b881ab 0x9cc00f80d50012 0x154412d83c104e2) (w 0x35614983c104e6 0x9da0e9c6c105d9 0x71c4c040d581aa 0xf0412582c301aa))) (q (q (w 0x11c39340d5847e 0x3520f1c2750416 0x38400440d583ca 0xa1c333427181b2) (w 0x138c33d42738cea 0x2cc0f4886e84eb 0xecc155875a8573 0x54c154864c8783)) (q (w 0xbe2154c21b0782 0x10044bf43c184be 0xce01980fe87b3 0x9a271c1a512b5) (w 0x1e6c2884027850a 0x1b0614387688d37 0xeca393c25305f1 0x106c15d810503ba)))) (q (q (q (w 0xb1432681528577 0x86c20d82bb020a 0xec41db88b68577 0xece42f879c8763) (w 0xede433854312d9 0x258c26a848909dd 0xa14136441b8542 0x18c387874889df)) (q (w 0x175425645438432 0x125c4a744ad8b6a 0x420a80e48c9b 0x1d2620b88ea8e1f) (w 0x183c31f817304e9 0xb440f947698f9e 0x19f435886290bee 0x1d8620b876083e7))) (q (q (w 0x6da19dc33b0d19 0x1b7c00441b78bbe 0xa44169832c8f0b 0x12ee1e284ba865b) (w 0x1cdc42482250ecd 0x14fa39bc29105c2 0x102c352453f8486 0xcb433684f30d52)) (q (w 0x19b427986a905c2 0x2354469440b865a 0xf3e28a8525079e 0x9e412187370375) (w 0x1a96148840b065a 0x19be33784f30d61 0x102c196873700bd 0xe202fc225044e))))) (q (q (q (q (w 0xce420a835901e6 0xcb40dd87f7113e 0x167424f869e8073 0x81c02e81550bd6) (w 0x6ec1ef83cf08ca 0x102c196851504d2 0x212417b82df13ba 0x1a94058815900be)) (q (w 0x1a9401c829102ce 0xe620a805f1092 0xa4401c805f05f9 0x17e498854e8073) (w 0xe64079c0b90701 0xe4022864e82b3 0x12a201cc2f3081e 0x22aa022c24b013e))) (q (q (w 0x81e126827904b6 0x28424b843d0fc5 0x14022827f040e 0x11ac47f4045849a) (w 0x92e12682790a2e 0x92e125824d13a5 0x22134c7b70011 0x9a428b8131008a)) (q (w 0x261a134c517008a 0x1ef2134c26904b6 0x226c3c2898708d6 0x145c1258269009a) (w 0xe5c36a424b849a 0xa4649186e284d3 0x241a179c59110bd 0x1c3a17ec30306a6)))) (q (q (q (w 0xc0e4b083dd082e 0xec00681370989 0x22c07880ef0556 0x152c29c82ed02aa) (w 0x1c741bf85970b06 0x12fa09bc0b702e6 0x76a196c4cf06b2 0xb74434435985fe)) (q (w 0x18e40b585f0879f 0x26aa0b5c5610c46 0x105c2dd440b882e 0x11ae20a87a0887b) (w 0x902254c4951111 0x44c25742418526 0x12be20b85288227 0x17ea243c48f090d))) (q (q (w 0x5cc01343018602 0x12fe0bb8542804f 0x2522267c0050f49 0xadc0f145298822) (w 0x146094805083c7 0x28a15bc4110f1d 0x105417e40a389b2 0x136614a893285fb)) (q (w 0x1422a1c1310e05 0x36401f4051882e 0x15861d48650807f 0x9ac1b4808d03d9) (w 0x2e4144876301de 0x165c2b985390736 0x1d2a046c5910b9e 0x131a077c4170232)))))) (q (q (q (q (q (w 0x1c320f6c57b0722 0x112436d43698346 0x7c229cc1c5098f 0xc9439145bb872e) (w 0x4de1cd81368bf7 0x18fa34fc7750c69 0x1e2a167c639059e 0xb8446646a58986)) (q (w 0x1b563eb866c8d63 0x1c0e28287810c1d 0x1c3e31f87f30c8d 0x194a34fc69f0c8d) (w 0xa1c447427384e6 0x1a4426b87328ca7 0x1cde345868d0c16 0x1b0c31082d10ced))) (q (q (w 0xf741b683e085a3 0x1b0e473866486db 0x115e239831508ad 0x1d237dc2530df5) (w 0xd9a3a5c58f136e 0x1a2432b860b0172 0x1bec1e483cb0626 0xfd42c78339112a)) (q (w 0xeac190868700f6 0x13243a583910772 0x10041fa87230b1e 0x19ec0c185f48673) (w 0x1ca2042c0850c4e 0x10c2ff41838642 0xc8619588568087 0x64219cc3391005)))) (q (q (q (w 0x1bec3944191846a 0x222c37d807a86cf 0xfd4264841506ce 0x163c19c83c507fa) (w 0x5c0b143399006 0x72064c1670192 0x9ec1ed401d899a 0xd6c3fc832b0712)) (q (w 0x18c213dc41508d6 0x721b3c62109e6 0x60c22b401d885a 0x2724242825b08e6) (w 0x163c19c88031012 0x18ec49b86568307 0x1a2c4ac86908673 0x8ce0f382328757))) (q (q (w 0xe441cb86510d0d 0x6c436e83f08793 0x103c22541b1881e 0x112e2ed852887fb) (w 0xb2631282c90cf1 0x115e321816d0c55 0x252a239c25f0a31 0x21e228cc005082a)) (q (w 0x12cc1bf45db853e 0x1ca2259c5910e22 0xe22315c9c904b6 0xd5620a8355074a) (w 0x180430781870c11 0x1b760bf8626874b 0x15dc37dc3a1083d 0x15de33d84150d0a))))) (q (q (q (q (w 0x37c10388ed00a1 0x15da028c6ef0042 0x13c4407867f068e 0x17c410386810832) (w 0x1bbc06f889d1236 0x1bbc0248050868f 0x1d442df4051868e 0xd1c01080510012)) (q (w 0x1ce426040518dde 0x125441b43478dda 0x15de20a86728983 0x23e22dfc2d3045d) (w 0x25bc183467385a6 0x1ecc1fc468191e6 0x1a62376c119082e 0x18c32146ef835a))) (q (q (w 0x1ccc30747298bf2 0xe6c2ee86e28e67 0xc8c41445dd851a 0x1ce620889548647) (w 0xc240ac474b8752 0x1dd614b80088ecf 0x27aa3c0c1cb0881 0x1e162cb85910b06)) (q (w 0x57608a806902b9 0x5723c7c2250ef1 0x104c46d415d8326 0x67447e4193832e) (w 0x1e8620c89468f37 0x196c30786db0d4d 0x112e0d6844a8f4b 0x1bda3d9c415101d)))) (q (q (q (w 0xe5c4a244098812 0x1b1e36385168f7b 0x14423e5c25d0285 0x103c04743c18782) (w 0x103c1f986f8811f 0x6ac1e043f38366 0x21d21e0c40105c6 0x120a37cc7dd0752)) (q (w 0x4542ab432f865e 0x9400f8550822b 0x155e144826c8907 0x442079c39b01e5) (w 0x72405141118076 0x1bd43c441c7838e 0xe42ba80508f13 0x1f3e01c867880a3))) (q (q (w 0xefa3ebc1250011 0xefe24286f50f72 0x140a260c4c10d1d 0x2237ac60f082e) (w 0x1e8635d85790f42 0x4820aec0e902b9 0x204434741218786 0x1a3c1a384688f73)) (q (w 0x27c17f861909e2 0x4840ae86ed0012 0x4640b3815f091a 0xe9437a860f0a06) (w 0xe9437a87a105ce 0x59c173848d0a06 0x245434741218c1e 0x15e42e2800882bb)))))))))) (q (q (q (q (q (w 0x1de21d2c297068f 0x89c112878b07ea 0x8f417b448d8d2a 0x1ea246c2d7091a) (w 0x257c17c8231036a 0xb5c26a848d04a6 0x26405744a38946 0xa7c132409986f2)) (q (w 0xaf43a1813f0132 0x225c16b84d50946 0x1cac3a787d48133 0x1ab426385f6815f) (w 0x1ca403185e50bfa 0x7141448610827f 0x4fc2a780af133a 0x191c29c8640815f))) (q (q (w 0x99630186350c86 0x71429382810669 0x8343c6854505ee 0x99409f80af02aa) (w 0x130c3a940af8072 0x1b2c3a284db0942 0x112410e85450a8e 0x17b432f865d02aa)) (q (w 0x2bc187864b0cc6 0x68c327835104ca 0xb5c34387ab02ce 0x21dc01c8099091a) (w 0x22cc18288fe815f 0x103c05781b505f2 0x118438040af85ae 0x22cc47f87510f16)))) (q (q (q (w 0x4fe16b82f904be 0x1a8435184490f49 0x195a10ec6a7125a 0x182c05c82658072) (w 0x2bc34443058d0e 0xcd61448690861f 0x107426f83e30d49 0x1c4438385cf0d22)) (q (w 0x71419a826d0ae2 0x2641bb864f02ce 0xc3c182848d015e 0x195c305868b027e) (w 0x1fb41b640af8072 0x1d7417b413f825a 0x1c1c38743058456 0x9b430a85710c06))) (q (q (w 0xc3c0e08440861f 0x4143c5846507c6 0x1d4412f88ff1166 0x6d40cf81670502) (w 0x1b6c348430f892a 0x119443081c10c16 0xf1c34d4335892a 0xb5c4028335057e)) (q (w 0x2bc132845b088e 0x201219ac6870132 0xcd428782590b9a 0x17ea19ac0af05ae) (w 0xaf4082871f0612 0x1a1c418850f04b2 0x1194440437985ae 0x1254246803910c6))))) (q (q (q (w 0x70401580088883 0x1c7429384b504de 0x54438f85450612 0x11040828131025e) (w 0xddc132868706f2 0x264123868f077a 0x1fc0738335015e 0xd44187895f0106)) (q (w 0x264057826502ce 0x18ec0da819f0072 0x20e16b8305033e 0x14743c540e7836e) (w 0x26520dbc4c30966 0x105c09f825908ce 0x91c07387d91152 0x103c2e940e785ae))) (q (q (w 0x2ba073c0af01ce 0x1de209fc40f100a 0x20e073813f0106 0x111c20e84e10d4d) (w 0x70422186cb0b3a 0x185418485450bd6 0x39e38187f11002 0x186c0c081b703e1)) (q (w 0x39c30186470c7e 0x1a1c2ef87d906a2 0x94c1408265015e 0x119408282470d1e) (w 0x22cc47f875108c2 0xddc12f878b07c6 0x20c17c80990072 0x41c13f05ae))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(8,1008893188419747873),(9,130868618266211813188427790),(14,16712098023),(19,2398324453952106733582),(22,138554572750960),(25,65289410679054060817121415),(26,31131869222130632009891854),(27,900817241850847366),(28,1581239),(31,8486502191233452327059),(33,138550948528144),(34,1094506113641406611),(38,1094478076094898315),(39,74962256289212361784475745),(40,7932942225441410826304),(47,391232575514785414669884710934),(48,10588822942266880737311),(58,139104932790464),(60,11843201539279130247199),(61,75264635291046463315312792),(62,1094496770006950035),(65,1139528366422450328),(66,1008911880117420065),(67,61661120461090940959932552),(69,708186330525489717430808944659),(70,6957173539756478022558477596229657),(71,15100805273),(73,136905506881689),(74,4206118885623523786758),(75,28110587807869520008265734),(80,133605830647955),(81,8486502173637977514081),(82,127004197142558),(85,64383048328715367900954771),(89,102816283877515),(95,102814874558598),(97,87421443268750),(98,1139535515060101308),(100,8191070525189627371553),(106,12550856879),(116,963870386017198219),(117,15101214925),(119,87421711753366),(121,12618117929805699014681),(122,9187564034979037544632),(123,138549069242398),(125,972865490711134344),(128,702645114417717281),(129,1523837),(131,240186664156269352916145717279),(132,37783396393906147640672288),(136,34457485285851971472023567),(137,8191178614880561422481),(138,8191142586633432572043),(139,968376734893449369),(144,1008889883777048600),(146,968376734960574611),(147,15168037003),(153,837756402579759239),(154,113643491624268673533354039),(155,36573216146142265327476761),(156,792357796324418850233786949664),(158,14508844000472858901004305),(160,1116992773347090489),(162,7563885732483294199948),(172,12618009843414642122777),(173,48362899542839071679324298),(174,124259243802738),(181,864778000343892001),(188,1008893188151312417),(193,2039994),(194,34759827421229969580310534),(197,1008911879848984609),(200,443208830377710789114013671453),(201,1013410532143898771),(202,106113543676046),(211,1116998272919207993),(216,15100747921),(221,16913416378),(223,27112341544),(225,1139544310817661106),(227,8191178623677325320289),(230,1040432681274515591),(231,138550948642846),(233,19647258430245742634549270),(235,123709957578905),(237,1008911880251736097),(241,71937986173611153112129687),(245,1071986468854382766),(246,1445774783236685846),(248,36574286124867380446691360),(249,5111736730572487595988783275958294),(252,19647258394225192691089440),(253,12550627462),(254,1013416031379914897),(255,96718677764131256539545629),(259,1094477526070411414),(260,1071953479478657070),(263,138548934615101),(266,122606015725596),(270,5030631862445970836595770831593519),(273,1080969473349263407),(279,133603280773274),(281,8855509117656760631435),(283,17833685210871661313736710),(286,12550873263),(288,12282175635),(293,133605562474679),(295,123158188507169),(308,113643491678320666228826199),(312,118209782145162),(313,9150449853955188408377),(314,8265006119717513207839),(317,133605428494551),(327,4612122915974116999197),(328,279794095989347741577211330592),(331,87971601719435),(332,9150675054829426393177),(333,9150404801458388541468),(337,136351656190009),(340,279794096099992167325771186190),(347,1094501168389480648),(348,102815008768139),(349,463043376060961994285355622414),(356,105563585749051),(358,7084252354570109820987),(359,37222278495847171376844260680000602142),(360,1135009371148263485),(373,11806425149670160793647),(377,15237537589268316872726),(382,139102651064474),(383,1139532765609566362),(384,999917328266371207),(385,66498373347121390960132230),(389,1040449725516693654),(393,123158188490785),(394,139104933011687),(395,8486502191235264069766),(398,8191196629278802469009),(399,136352328237113),(400,133605092466827),(401,4543789635498434097596882393235481),(404,1013425378637856907),(406,139104530112690),(407,68177036148776),(408,133605092442262),(409,1117015863091470423),(411,72846562295392468424982673),(412,12618392688416839622738),(413,131954280636463),(414,16980385825),(415,58035339135439730027274273),(416,57128054056024804384047118),(418,96768768483467),(419,8191322730618527293578),(421,105565599539264),(422,139101174235289),(423,139104597319885),(424,963870386419859479),(426,1094492921246458006),(428,626465367915601068545249853473),(435,138550948626460),(436,139103321989279),(438,8929224048454000656530),(439,139104530301141),(441,138548666589208),(442,9335169526511208923336),(443,1117015867252736089),(446,8486213928416270622745),(449,102816283967647),(450,138551351525440),(451,8597218688323234226386),(462,117657945514073),(464,139103322185943),(465,136903762043084),(466,999917325514956945),(469,13577920657409239253040),(471,136904298930380),(472,139103322185881),(473,7627032798534148470356282938957846),(475,42041723905314126110461015705703088160),(479,9335169526510336524440),(480,139101174210705),(481,8191178615430451437703),(484,1094448934606872665),(487,139100771729565),(490,1040432130981970062),(491,67103500501862538332569746),(492,1139532765072941213),(495,16309305533),(498,12550791322),(502,138551350526011),(503,9298167906338033598497),(504,15101305032),(505,15101075609),(508,87971601817742),(509,14832697501),(510,123705796796561),(513,139103321661585),(514,119311441690777),(516,139103321718941),(517,788217906391629969),(518,122610379088057),(525,1139547610493182105),(536,8191142586633432514695),(539,13208413754460270542886),(540,13208332681418425950255),(541,1139516820946133137),(542,100616052662419),(543,4827785482278861670450123736801302),(546,1818799),(549,1013431976378736785),(550,139104932790425),(551,103366643630227),(552,12618117929806504124441),(553,1085473625417654417),(555,8855148809891133005857),(556,16980345011),(564,138550948593688),(565,133605428486346),(568,1139516820946149533),(569,16980345017),(570,130857722790027),(571,133056746307754),(572,12550824050),(574,4612194985114302218280),(575,1445717610041507888),(576,12987052816778924843040),(577,102816082485383),(579,16174915754),(581,131951059410991),(582,139101174456495),(584,1139543212044009646),(585,16175055023),(590,138548934877277),(591,106394770402078992993280032),(594,9335137990867450216649),(596,133606233923750),(598,130568453148416927244681254),(599,103366643679391),(601,1022573837773095336522956595222),(605,1099011914909606109),(607,2398328957002448101393),(608,127006881923186),(610,2139948428184489377798),(615,69521425806464304645660819),(617,6936818041062713122950),(619,136349643186265),(620,1139547611030405303),(622,1042418959786412277015595376678),(625,65289410557456870878118033),(626,8191142586633432539271),(628,1121530462198112440),(631,11437274089914821189654),(635,219910647988282),(637,34154552733070276633559054),(639,13577312604388730609711),(642,711654513232846881),(643,626470506440229363530265460768),(644,10551929459065653248025),(652,1094501167717859475),(653,1072112597870639041122626953241),(655,20065910824),(656,222652312666118),(657,224851335921670),(658,16309174461),(659,3449143),(660,123709488201888),(661,3514655),(662,139104932823256),(663,750248187656341085507639566350),(664,12987624804168506245152),(665,842273747645841542),(666,3449113),(667,3514649),(669,1589801458478759958),(670,1139547061072363632),(671,133602944950422),(672,702645114417979425),(673,8929224048452993933451),(676,9150593972441799458873),(677,3547423),(678,26911014952),(679,14508844000472858901004302),(680,102816082608270),(681,217711624732730),(682,96718234826095207838384153),(683,11437526291493953937430),(684,3252579),(685,2629947),(687,3481903),(688,1094498418938814599),(689,1040432131183337622),(690,86445059002895919177457696),(692,869297543829495962),(693,1523827),(694,2548015),(695,122056126210131),(697,3547447),(698,102815008776326),(699,133605092352135),(700,8191322730618527293575),(703,864778000343957537),(705,3547457),(706,16175087821),(707,134154512908402),(708,106694566481440957853786144),(709,122060556353741),(710,224306009833544),(711,1982650),(712,3383639),(713,3449175),(714,1544765462205054998),(716,7564079388915934544008),(717,11806208973589243494429),(719,122060555935883),(721,3023201),(722,7896026202252887867535),(724,1035943925054292115),(725,195164521971718),(726,3383655),(727,3449191),(728,1400676665629884454),(731,11142297321521979711530),(732,1013431976378761369),(733,36574286124867380379582496),(734,19647110820264355939172366),(735,133603616317594),(736,139104597450972),(737,1292558934397468686),(738,118208238706835),(740,12953297049),(741,1099011913835569335),(744,1139516821147631786),(745,16175128798),(747,102264782872600),(748,100615985488010),(749,136902151200928),(750,299615645498780756036223762457),(751,16980074653),(752,87971601784979),(753,12987624773931600896032),(755,4827785482278861670450123669446678),(757,3383583),(770,69521425950599285541626006),(774,86744892178370621763682336),(778,16926990787607296603275286),(782,102816686727303),(789,1139547611231650008),(790,1139543211842592913),(793,1008911880251637793),(798,19647221536757595215470614),(802,8855301932278463569979),(806,124258371461295),(808,133605160050823),(809,96718677800160054364004384),(812,123709554942097),(816,1826902),(821,96723215973969593341706272),(823,138553901662310),(825,133603616317610),(832,133606166700236),(842,16443203759),(843,11806758476516061282336),(844,15100805277),(846,16980386008),(847,9150449851754554531870),(856,139104530170049),(857,1818670),(859,138554572169328),(860,123709823377553),(861,999886538987937931),(863,139101979762863),(864,36572404367797585294180384),(865,138550948839478),(866,594278925787250414191070871599),(867,1071962825864519833),(868,14966702233),(869,3449209),(870,299615645461891771489036132384),(871,2064499),(872,8781690611216795689130),(873,3383599),(874,8265006138415116664865),(875,9335137991967498248337),(876,1080982122230399088),(877,4464580488031405129753),(878,8264843959344669401113),(879,103366643605651),(880,828762948495417479),(881,11806425149669892284448),(882,123709487841433),(883,123709890961623),(884,8191322754810400415879),(885,1013431972486389905),(886,87971601817735),(887,15100780689),(888,11437526296992653131814),(889,968361891486441614),(891,15101296800),(892,133056008233113),(893,1139534415682830551),(894,1139543212849643722),(895,57124143269711187126960142),(897,8264852999535111446559),(898,8191322730618527367321),(899,3514721),(900,138555110080629),(901,1080987068824559775),(902,16980385952),(904,3383607),(905,123157785501792),(906,2629943),(907,34154552728566677006180377),(908,102815746965565),(909,102816619511958),(910,26599578134303431016529942),(912,1292563332980850710),(913,16980353224),(914,9150593984536427307062),(915,106115490013344),(917,14508844018487257410486286),(918,1139516821147631770),(919,29319845722916825407553568),(920,999901932284985486),(921,37221467107853044957138850601087918112),(922,999886538719502471),(923,614090803520912368480878452768),(924,123709555400737),(925,133605831205051),(926,8781686107067412504746),(927,19647110820264355939139598),(928,106115422896285),(930,3481969),(931,102265185525790),(932,115462278439071),(933,123709487783969),(934,1121530462130888874),(936,12550873242),(938,139104060137642),(939,1693488165703065656),(940,13872496542762679066649),(941,19647258394225192691040270),(943,1957934),(944,120960373448863),(945,13872496542762075086873),(946,139096073543773),(947,12618469216075332902937),(948,1008911880251703329),(949,14206428078128464511811598),(950,711654513233231905),(951,13872496541113814548536),(952,139104396001450),(953,131953878524016),(954,720663361352769670),(955,1139532765609935048),(956,16107962512),(957,999917328333758611),(958,19647258430258388293386262),(959,9297870667660967288857),(960,74962256325246109491781767),(961,16980476124),(962,849264650346164774728439889952),(963,999920077314154653),(964,1139543211977195721),(967,1080987068824690863),(968,133605092835482),(969,968386083359547545),(970,999917328870465671),(971,747734221618217931385371508742),(972,123709622509772),(973,8302034732902559989913),(974,13872496542762007986201),(975,71939572589095693147291782),(976,8191322730618527391889),(977,8486326530506415587462),(979,151046518514938761147261861910),(980,12953452704),(982,136351925076083),(983,12953477280),(984,8191075032088930558091),(985,1974487),(986,1094477526070509718),(987,1094477526070411403),(988,139104932872306),(989,1013397337668722827),(990,106390084357094681826557981),(991,1094496769738989718),(992,139103120760986),(993,12986944727638752886809),(994,102266796138550),(995,999917328870744214),(996,15100797085),(997,6936809025617322524812),(998,10551929440923711389721),(999,1499200),(1000,1013431976714576017),(1001,134156727935186),(1003,7932942212797027139718),(1005,4612122915974116933661),(1008,596759038729228549665967243296),(1009,73450729886136376067539078),(1010,139104194674893),(1012,1826846),(1013,2064443),(1021,113647329078528383396937784),(1024,10551929453568162258970),(1025,2064570),(1026,1892574),(1027,4464548965583463874585),(1029,1139543761531543739),(1030,16309305554),(1031,1974494),(1033,1121530461929537689),(1035,122059885076619),(1036,1117025214578606280),(1037,36573843362462369485094944),(1040,15101296856),(1042,16309346514),(1045,1049460773398061206),(1052,7626953570371634206016490371997718),(1057,299610809352780439751368302624),(1058,1085473625686147217),(1059,139101174431920),(1062,1094478076094660755),(1063,16980517084),(1064,139101174431904),(1066,1949911),(1070,122060556165259),(1073,1139516821147566234),(1077,139104597409985),(1080,12550750362),(1081,139104530219195),(1084,106115422945440),(1085,123709823836320),(1086,16980345037),(1087,1094477526137757862),(1090,127005875232903),(1091,9335119975917305544858),(1093,136903761952921),(1097,1139540462862344349),(1099,139104932823227),(1106,1139547611231781064),(1107,1139547611231625431),(1110,136905506832571),(1112,87971601793166),(1116,10551929453568162258958),(1118,134156727894231),(1119,106115489857689),(1120,1139516821147484313),(1121,133603213631627),(1124,8191178615430451511443),(1125,139104932790456),(1127,139104530301116),(1128,8191178615430451503246),(1129,116009685147786),(1137,8781519470032237764750),(1140,7084252339176946802713),(1150,8191178615430451511449),(1158,1040432681274695830),(1159,6899906535768877908119),(1160,968361341193699466),(1161,98416425255046),(1163,16309305559),(1164,10671579270),(1171,8523413698176957669511),(1172,8191178614880360054922),(1174,8486511180284925698087),(1176,86871082655759),(1178,8264857502583775559738),(1179,12617969311018801094687),(1180,6715326496793754263686),(1181,15101173914),(1183,102265185861659),(1184,8855274911783164182555),(1185,138553499009120),(1190,968383331963191431),(1196,13577348635934797389872),(1198,1013431976446140561),(1200,123709823729818),(1201,139104932954299),(1206,139104597450940),(1209,16980517040),(1210,1013431426757615773),(1212,103366643810479),(1214,1841989291971141638),(1221,13208413754460270772262),(1222,139100771729562),(1224,126456051392551),(1231,11806425149670160719904),(1234,139100771704989),(1241,1121530463808970936),(1244,16980517089),(1245,16980516957),(1249,15237276345301798739990),(1250,139104530170013),(1251,123709823795354),(1253,139102986404025),(1254,87421510402190),(1255,1823983689688825871),(1261,16980516913),(1264,11806461178467179749408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573409,get4 s2573409 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573409 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c14e86c705f1 0x1de204cc083091a 0xa7417c81b3035e 0x264247808305ae) (w 0x2661fa89c68107 0x232a057c25305ed 0x146434740e78746 0x5ac0b383fc827f)) (q (w 0x5ac20183ec8367 0x76a0b5c1db0afe 0x18220d9c57f0366 0x5ac33341b78242) (w 0x91e28a86d082d7 0x9962f481730bc9 0x9940c481770c05 0x9962ed81828313))) (q (q (w 0x258c041848901cd 0x1a4c14fc183053e 0x163a16bc68f09e2 0x24c420b8161025a) (w 0xedc349430580ba 0xc3e347858f09e2 0xcd6384849d03e1 0x135c3058289061d)) (q (w 0x66c0d186570d12 0x1a44182816705ea 0xe40fb89310462 0x15cc256419b85ae) (w 0x2644345826d0892 0x163c0418415100a 0x182c05a8289066a 0x1a3431d869109ae)))) (q (q (q (w 0xe432b80390d1e 0x6ac0da81af0d12 0x8ac16b8167033e 0xd6c347419b8336) (w 0x6ae121868e8347 0x1a3a115c2490d1d 0x13443474243899a 0xb5e25e868e8493)) (q (w 0x1a3a17ac42d0d1d 0x12dc34743058972 0xcd6264868e861f 0x1a3a1adc4ab06c5) (w 0xd7c347436186c2 0x936126868e86bf 0x1a3a1b1c4cb0d1d 0x1e44347425184a2))) (q (q (w 0xede255842e86f3 0x1a3a1dec80d0d1d 0x1ed434743ed8f6e 0xdbe1b7868e87fb) (w 0x202a216c8a70d1d 0x1f4347442f8956 0x110648b868e80fb 0x1a3a221c84d0d1d)) (q (w 0x22f4347445b8ca2 0x123643f868e88c3 0x1a3a251c5cb0d1d 0x229434744b5915a) (w 0xcc6198868e896f 0x11da25cc8730d1d 0xc5434744778956 0xf7e1ef868e862b))))) (q (q (q (q (w 0x6ea25ec7d30d1d 0xadc34741bb8956 0x131e2558542856f 0x1a3a264c7e30d1d) (w 0x12ac14c41c38386 0x286050868e8533 0x1a3a235c46b0d1d 0x8bc347404d809a)) (q (w 0x132e26e868e845f 0x1a3a266c73b0d1d 0x149434744a98952 0x92e125868e89a3) (w 0x1a3a25dc4bb0d1d 0x1143474207840e 0xcb6196868e808b 0x1a3a1b6c4ab06d9))) (q (q (w 0x1ac4347427b84f6 0x136e4e2868e89af 0x1a3a1e4c3c90d1d 0x16fc34743218642) (w 0x140e339868e89bb 0x1a3a28cc6810d1d 0x12ac37c451d8ac2 0x14e6315868e8a4b)) (q (w 0x1a3a2a1c8c30d1d 0xd5434745618f7e 0x15de2bb868e86ab 0x1a3a2c7c8cf0d1d) (w 0x14fc34740938126 0x16fe412868e8a7f 0x66a00ec01d0d1d 0x1914338419b8956)))) (q (q (q (w 0x5160d281448957 0x110c1af8261014d 0x1e7a053c0d704a2 0x125c001807303ce) (w 0x946390815680e7 0x11c21afc4151009 0x1bda221c2e31396 0x8ba2e5c3f702ce)) (q (w 0xb844b6422f85aa 0x1736068800885c3 0x1c0a12ec25d05f1 0x1796200814d07ea) (w 0x24422f4c4190f41 0x63436e45ed81ae 0x17ec474867a8bf7 0x10041fa81b7836e))) (q (q (w 0x1416282863e8bf7 0x20c301c4f50c41 0xa5c20b83470302 0x10041fa850502ce) (w 0x1c4a1a3c5fb0bca 0xfd41a385fb0106 0xe9620c83a4868f 0xfd42828167068e)) (q (w 0xd1e30585e50802 0x17d4307817d0c4d 0x10041fa83470a82 0x23040b78712868f) (w 0x59c460860302ce 0xfd40ed88c10e8e 0x18a22f2c34702ce 0x61e350867d030e)))))) (q (q (q (q (q (w 0x11fa1acc09906b1 0xcc223fc99f0436 0x2760ae80a1013a 0x1a12050c39d0d11) (w 0x7820aec2d1059a 0xfdc21341e183de 0x17ee20b8730859b 0x199a17dc2d505f5)) (q (w 0x181a0aec15d05a2 0x155a168c63702ea 0x30431e45578172 0xa5430e460382da) (w 0x186e1318586852b 0x20a30ec2d312f1 0x103c3c4462990aa 0x167e20b859e8c57))) (q (q (w 0x111231ac0cb01dd 0x20c33d463d882a 0xb6422746418d52 0x1916208844a889f) (w 0x142630585090d0d 0x9f417781e30e31 0x17ac140857b04ee 0x17410681530b7a)) (q (w 0x1f3c0f28551040a 0x1aa20e4c4970392 0xbc07d41e382ea 0xd7406c830a84ef) (w 0x12c429d403f807e 0x2d40ba81f1083a 0x1b40b2430b8512 0x12c609680dd02cb)))) (q (q (q (w 0x15aa13bc0d104ed 0x14ee02e84150e62 0x145c236845f0ea9 0x117e2b586cf082a) (w 0x21c044819b0371 0x16e02d805d1262 0x2432681cb076d 0x6e404340898aa2)) (q (w 0xd4c3bb40878dd2 0x1e6402d419b860e 0xc041868031064a 0x10bc0cd89311056) (w 0x1dec044864f0a76 0x15ac22f83d900ba 0x1dec00484150d9e 0x22620a856b08be))) (q (q (w 0xf8c389839f0615 0x2643e286370bae 0x36406b80c707b6 0x1eb4004835d0136) (w 0x1b3c20a84f50306 0x1dec23682c28137 0x215400481fb1226 0x26e04484150136)) (q (w 0xf740cdc3f500b5 0x64438846d07b2 0x374241864f01a2 0x105421780890136) (w 0x48c0cd41b98d9e 0x66c37d805a8337 0x105421781b90246 0x193c06880190d9e))))) (q (q (q (q (w 0x22404d80dd0906 0x122419384768033 0x15ac00c885480b7 0x22644384768033) (w 0x15ac0f4813110ba 0x1b3c20a80190656 0x26e1e685128033 0x18e2055c3570155)) (q (w 0x62430485f102e2 0x103c0f186488313 0x112c2ff419b882e 0x1dfc0ba81710d52) (w 0x3ac3cc41b98c92 0xb5a075c1a304f6 0x70417a84a90eae 0x1b2c135826d046a))) (q (q (w 0x68c1c741cb8a4e 0x1e0a0f1c4150622 0x103c34441fb88ce 0x241b083bc846b) (w 0x145417a8781024e 0xc2e207877885af 0x30432b856b0a7d 0x1fa420a86870162)) (q (w 0x127c4dd848086a7 0xd4c0a885eb0b3a 0x1fa4185840f0022 0x8d43488417127e) (w 0x8d60c184150d0e 0x1a2429889bb093d 0x105c00886870ef2 0x105420782350306)))) (q (q (q (w 0x442c486868617 0x10542078235082e 0x4141f240118616 0x7a4487430b9002) (w 0x1a8a1a9c7730262 0x13c19083d707ea 0x150c0c1802d0db2 0x9c4070841506a6)) (q (w 0x74a06cc0df01b2 0xc8414684ab1282 0x190c0b981830d6a 0x4140e943538cfe) (w 0x12341f682c50502 0x9c40588353009a 0x19fc06f864302e6 0x13606986130072))) (q (q (w 0xcac42e81e90111 0x22635b87730262 0x224026880501b1 0x1e52026c271082a) (w 0x3541fe87a30346 0x1341af8415049a 0xc1c0d581c281a7 0x1b643e38777064e)) (q (w 0x13420a80d3005a 0xb411f8772805b 0x77402d808681a7 0x14bc25f82030bf2) (w 0x17ec1d0864308ae 0x6c0148021071a 0x22400c80390cfe 0xf3c06a864f082a))))))) (q (q (q (q (q (q (w 0xa0413f81c10d6e 0xb43b980d304f2 0x4bc01f401b809a 0x22406a801b0012) (w 0x6e20a802d0ee6 0x78c01283110981 0xa60e285568043 0x108a016c0450a2d)) (q (w 0xfe212841112ea 0x1dda022c0c70711 0x534381404d864e 0x21e20a856080b7) (w 0x1412044c4130f35 0x10642bc405b80b6 0x3562ba833e81a7 0x8ca06cc4990f01))) (q (q (w 0xb3c323412f892e 0x8e413741c38d3e 0x158c129890c83c7 0x6bc12d88448467) (w 0x1724342423988a6 0x5d40bd83ef0c32 0x9c60d183da84b7 0x1862017c02f0b31)) (q (w 0x59c20881b90b72 0x6e412d86a88373 0xa1c41c41b98c92 0x23e0ce808e84b7) (w 0x1c1c1bf856f0839 0x9e62bd85810b22 0x3c4045800d0989 0xa24305400d8076)))) (q (q (q (w 0x5ec31b40f18d22 0x5ec342427f8cce 0x79c23a42cf8c92 0xcfe06385cc8623) (w 0x73c117c123045d 0xd5e0ba863a86a7 0x1bb41f0804b0011 0x68c20a8119032a)) (q (w 0x34c3ba41958b8a 0x59c2e281950a82 0xe942a0419586ae 0x1b3c1a38442873f) (w 0xd5c1cf819506ae 0xa942b5419582ce 0x97c1298586868f 0x6560ca860a84a7))) (q (q (w 0x5842f680410f95 0xb8c238841502be 0x6540b381191286 0x5842f680490ad2) (w 0x59c20a811902be 0x24d43d880088083 0x34c20a82a5024a 0x5f41d285f48093)) (q (w 0x182c0b380410c4e 0x34e39c8041832a 0x34c092c6e70845 0x10620a81670082) (w 0x100423580c50881 0xa941a3894305c6 0x31417d866c818b 0x34e322819502ce))))) (q (q (q (q (w 0xb7c02a825d0285 0x584227800882c3 0x10ec36740bf817e 0x9b20b0c1230ea2) (w 0x24b412ec5b70ada 0x140c0ee80210d42 0x1a9c14480bf02c2 0x2d410680390bb6)) (q (w 0x182c32786450c7e 0x2fc062866c817f 0x195c0b380d30c8a 0x18f402081950072) (w 0xe9c1f887d0817f 0x16c20a895d082a 0x14a205fc0bf0082 0x5e43b68167080e))) (q (q (w 0x5e42118041017e 0x59c20a8041017e 0x2fe27886308083 0x3160b386e50081) (w 0x73a069c5c90081 0x21441b3894302de 0xa7406280d302ce 0x59c14e88790082)) (q (w 0x32401b40c58082 0x98407e80f9075a 0x1bcc20a87a905f2 0xa7406280cd02ce) (w 0x37407740378082 0xea401b806d010a 0x5c06e816701f6 0x17dc0c786a08083)))) (q (q (q (w 0x1040b140c58cfa 0x10606e8167082a 0xe2c21083cb02bd 0x492064c0dd082a) (w 0xdc0c58167082a 0x1b4011818b0192 0x8e020803702ce 0x4042f8817d0c45)) (q (w 0x105401181628083 0x622011c0dd02ce 0x116c1d480c98c8a 0x34e01180370366) (w 0x1da4319802f0809 0xdc0b3846b01a6 0xbe2bb845b0046 0x25d41fd83ad0ed1))) (q (q (w 0xdc0d9845b005e 0xc041fd402f8046 0xdc20a876903b6 0x1b9c21240d38046) (w 0x34e0b3841501a6 0x34e069816710f5 0x76c01781230ad5 0xbe01180d3006e)) (q (w 0x15c01780ad0289 0x1da431981db080a 0x9dc01b802301a6 0x59c06987690c66) (w 0x19b2011c023006e 0x3242bf402f84fe 0x4741ac81b88193 0xdc0ed841506ba)))))) (q (q (q (q (q (w 0x3be16786a881a7 0x1ce43cc83290011 0x24640b385c50046 0xf2c43d40f98046) (w 0x2207cc0f902ce 0x3ee0b385c50046 0x40207ec4150e09 0x59c07d80fd052e)) (q (w 0x5f414b85f081f7 0x188c00480fd0c16 0x1714011803701f6 0x3e607c87c902ce) (w 0x3ee20a87c7060d 0xdc020c0410c15 0xdc064876881fb 0x496063813e823b))) (q (q (w 0x1a4a07cc0f90239 0x15ac27982710802 0x3e40db86d50232 0x3e601b8415023a) (w 0x33401189190661 0x9ea08ec56b01f2 0x47401b81b307ee 0x2207cc0f90752)) (q (w 0xbc27980d30642 0x4742b581b301f2 0x50a069c023006e 0x47c07cc0ad05b2) (w 0x76c3b480d302ce 0x46c07c411d806e 0x8c0b3811d0012 0xdc0ed876901a6)))) (q (q (q (w 0xc1c12280aa81f3 0x46c06380a909c6 0x15402b8009080a 0x1da40ed863301f2) (w 0x1560698023006e 0x15401b80c90e96 0x59c06987d700ab 0xfc07e40ab8046)) (q (w 0x4a43dd815f019a 0x34c02a84150156 0x3540af403f82ce 0x6dc04280cd0092) (w 0x8c01b8167082a 0x8e01f80d300aa 0x8c08b85e90315 0xdc0698055007e))) (q (q (w 0x35c1c4402382ce 0x100426b403786ba 0x10541ce860e807f 0x10540c183768093) (w 0xf443a884ea80ab 0x154055c4b50486 0x1241cc866080ab 0x14b420688ca8093)) (q (w 0x60c27883910d52 0x15420a804906ee 0x1261c8841506ee 0x1560f286950e99) (w 0x1672024c40f0091 0x31e3e185bb05e6 0x32636585930765 0x177c063813b0c49))))) (q (q (q (q (w 0xbb434487e90a12 0x3242be8545018f 0x1f3c348828d0ad6 0x13c434984150092) (w 0x34c05b87e881a7 0x31c33c40d38cc2 0x69c064857d0a8a 0x1a4c348856b0106)) (q (w 0x34c343835109e2 0x31e20b84150092 0x66c04182d10e25 0x31c3b484f109ea) (w 0x141a063c415082e 0xd2425140c98a2a 0x1754228879d0986 0xa34126851b0b2e))) (q (q (w 0xaac09d811081a7 0xd942a587cd02aa 0x137c19181f10baa 0x4dc1a484bd0986) (w 0x136a05bc0b7051a 0x18342b280d58802 0xa3406484170d1a 0x12406386910cc2)) (q (w 0x16ea07cc0390cf2 0x42440380fd89fa 0x1a4c1a58111851a 0x1a4401c804901f2) (w 0x34c31d40f98cc2 0x31c07c8679082e 0x34e33086910072 0x1a2207cc4010c4d)))) (q (q (q (w 0x105c3b440d381a6 0x1652069c03901a6 0xc244008159055e 0xbd40e585e70a8a) (w 0x45e14480b90a2a 0x173c2b989c304d5 0xbd421f411b8baa 0x1ef4006411d8a2a)) (q (w 0x47e0698656801b 0x13cc31780d50d25 0x105c33a86470c06 0x1a2c08d876e8253) (w 0x105405b868d0cd2 0x12408886930192 0x31c0a081290c76 0x105420b83510d0e))) (q (q (w 0x1d9a05bc11f01a6 0xa2408b811d011a 0x1a34224868a811b 0x1d8c27084c305c2) (w 0x23433c86690236 0x200c3f484f90512 0x1a1c02480b70d22 0x31c20a841706a2)) (q (w 0x1332046c11f01a6 0x1cdc32740b785ea 0x324346860d0616 0x2dc34881110d26) (w 0x1a1c06380490282 0x47c04680d3082a 0x23406380b68193 0x4460418678816f)))))))) (q (q (q (q (q (q (q (w 0x15140e085270aad 0x794113830b040a 0x3445c41178a2a 0x15c429b852b0e0e) (w 0xa244c880290c2a 0x1b2c3b7400d8d16 0xc2c08b85450d1a 0x19e4345800d0c9e)) (q (w 0x1a4414481110d26 0x1a1c02480c9016e 0x34c20a841706a2 0x18ec08f808d054a) (w 0xd4a006c689082e 0x8543b481790782 0x6040ba80c7082e 0x8bc4a14029801a))) (q (q (w 0x105c3b4805b007e 0x103c0068029018e 0x164c12d837e801b 0xa62a286cb0a4e) (w 0x60c006c00d0c15 0xf1c3a8807a8093 0x3420a889709aa 0x1263678049081e)) (q (w 0xf441dd875109d1 0x90c05584b506d6 0x124207800d082a 0x1bfa006c00d0306) (w 0x17405884d3041a 0x1c6c1238105039a 0x1f3c0e4823d07aa 0x126006800103ca)))) (q (q (q (w 0x17ac2bd85490d2d 0x402487250616 0x19ec20a8299001a 0x198434883970c7e) (w 0x1242b5405b882e 0x15ac014830a8093 0xa634886790cae 0xa403dc0c10cad)) (q (w 0x16c00680010092 0xa620b863b0cc2 0x1a4c35f888b00a9 0x4014818309e2) (w 0x26940174029801a 0x76c27884f50d26 0x105c00680010052 0x19341e983e48053))) (q (q (w 0xa427a83b70cd2 0xa6207800d0002 0x8d2024c2390019 0x172411380490c3a) (w 0x1ea2024c029001a 0x15611a8225035e 0x3202dc029001a 0x1e3c30e408d8b92)) (q (w 0xa4024808d00b6 0xa600686c9081e 0x3415082431365 0x5404b40498052) (w 0xe0449b826d0636 0x1e141f4810f0e22 0x194c42181d30af6 0x144200ac2870596))))) (q (q (q (q (w 0xa41ef82490976 0x924172896c80b7 0x3641148926812f 0x16fc09383610012) (w 0x34000802905ea 0x60c00682350157 0x5242c28058816f 0x49c1e883c505ae)) (q (w 0xbd42df80ab07be 0x3405680010052 0xf442684059816e 0x69402b81450296) (w 0xee444583fb0ef2 0x2b402c80930092 0x126014800d016e 0xb1419281ed05dd))) (q (q (w 0x14c28883070102 0xf441e28489041a 0x1ac1a281e70692 0x161c18c832b0622) (w 0x1b8400480b1065a 0x90429f81ab0492 0xa420a85150526 0x18b422a800d0002)) (q (w 0x411a81b30cf2 0x10543438417001a 0x200c01480d50092 0xa406a801080a7) (w 0x15e36b800c8023 0x1661b0822b0b0d 0xa4124812f0012 0x1ae0ea800d0002)))) (q (q (q (w 0x168425587450755 0xcc1c8841d0e5e 0x1cf4105820d004a 0x163c12b847b08ca) (w 0x1c8c26882530b0e 0x92428a83e3078a 0x4035806f00b6 0x105c33c81b3001a)) (q (w 0xa4029801100ae 0x164419c40258092 0xcc17783910af6 0xc1c1a488d3041a) (w 0xb14130873d0416 0x1444232832d0b0e 0x1e0c43e847308b2 0x105c00680010a2a))) (q (q (w 0xc02d80290492 0x196c2a481908007 0x161c336863f0c4e 0x19e400183c5004a) (w 0x105434384170366 0x15c035806f0492 0x402480530052 0xa406a8011001a)) (q (w 0x1a441cb80148007 0x1a4c20a86870cd2 0x1a1c03d86c30696 0xc3498053082a) (w 0x460018417039e 0x105c00884f3005d 0xc4a180030d26 0x222c24484b68007)))))) (q (q (q (q (q (w 0x60c00140118772 0x21c41e885868007 0x79401484790d2a 0xc00ac00d0002) (w 0x9603088b88007 0xc00680550001 0x404680028003 0x16ac2154001802a)) (q (w 0x620780008007 0x42e9400d888a 0xa60008804802b 0x193a017c1ad0811) (w 0x428b4033801a 0x1f9428c841e8093 0x417a849507ea 0x1560e5857c80a7))) (q (q (w 0xcba02bc3310d0d 0xa2c174895903ea 0x15f436587fa80b7 0x186000844905da) (w 0x189a035c0010925 0x1be000809905fe 0x9f2040c3f501f1 0x28a046c001038e)) (q (w 0x7aa04cc00101c2 0x100417f850d061e 0x126c317853d091e 0x26419840ab8002) (w 0x1d6c0a78278815b 0x2de000810505de 0xf24056868713b6 0xac415581050146)))) (q (q (q (w 0x31e000806b0c9e 0x2042e0830f0921 0x1ac05580c700de 0x1ae401810b020a) (w 0xa3404680cf0c15 0x87c05b408d8502 0xa2c04681bf0c9e 0x1a2c22485211036)) (q (w 0xf2400586870d1a 0x43c08280a3015a 0x182a046c001021a 0x1a6432785dd0352) (w 0x189434484450892 0x68c343868d0d16 0x414348808d00de 0x415882ab0216))) (q (q (w 0x15ac014806b1006 0x30402b406b8cd2 0x1be3be80578162 0x1ba046c29b0c3e) (w 0x35435e86c3050e 0xabc155806b011a 0x15ac08286690216 0x15ec02d82ee80d7)) (q (w 0x236252881880df 0x74a055c001101d 0x121404640ad8f4e 0xfd4075408d8002) (w 0x2360d1808c816f 0xb2439783c90145 0x18ac04b83e30d12 0xdbc1068375109e))))) (q (q (q (q (w 0x19a4348848512e6 0x28e00080290ad6 0xd54180804d01f5 0x1a4439b804f0132) (w 0x2dc006864f0d12 0x1aca04cc0010346 0x31e000868d0552 0x151c2f5874500dd)) (q (w 0x267c2ad82b280df 0x6fc11d82c703be 0x54405e89cf0ace 0xf24366828b00de) (w 0x182c2018689009e 0x193c10d89310bba 0x1a343458449001a 0x26434380c70d22))) (q (q (w 0x4334814d04ce 0x15ac03580290146 0x134202406f9006 0x2d404387c70c16) (w 0xa1c33480ad0162 0x13600081a30cae 0x19a418f807b0159 0x1a4402686870cae)) (q (w 0x1362b5806f00d6 0xd9c2d385830b35 0x11ac1f183ff083a 0xea420286a9064e) (w 0x1a1c30c80870722 0x2b405880c1016a 0x19dc35e8665050e 0x15ac035806f009a)))) (q (q (q (w 0x1ae067853e809b 0x1f82026c1030099 0x13433c406f872e 0x68c3e382b6809b) (w 0x20426d407b8002 0x15ac4a181b302da 0x206026817b029a 0x10e0b3870d0085)) (q (w 0x10c19e86eb08d1 0x5cc0a680810366 0x10e000804d02ee 0x15ac27980d501dd) (w 0x10c0a6816b0cce 0x172c0b54081809a 0x2040a6804d0086 0xa0c11082f08087))) (q (q (w 0x2061c88538809b 0x139a04cc1830085 0x68c19a842d070e 0x42c540a38002) (w 0x31e1b18812815b 0x1882064c4010bc9 0x5c40b485ef0dde 0x170a067c3f30c0e)) (q (w 0x34e1288157055a 0x8da06ac4011125 0x186206cc2170426 0x3642db40e18b92) (w 0x3ae082805681b3 0x16c201ac0350d15 0x1a44001826f0892 0x19c346868b1322))))))) (q (q (q (q (q (q (w 0x3ac1578183006a 0x13d4087810d0562 0x101406a8618806b 0xfec23580ad08c6) (w 0x4cc18b40d58346 0x68c04387c701aa 0xa40a680570882 0x30434380b1016a)) (q (w 0x15e27984f50002 0x1a3415680d90d15 0x34c137806700ca 0x157c2a285271322) (w 0x15c32781510a8e 0x343278039006a 0xe432b800d8052 0x200c01f8624806b))) (q (q (w 0x1a2401a84f502de 0x25413740358156 0x55401d81c500ce 0xee2a5857302a2) (w 0x19a201ac0350cd1 0x3601c8657001a 0x41fa83bf083d 0xfcc3d98803007f)) (q (w 0x360c1800d006a 0x1faa02bc001066d 0x59c01a80cf0e1a 0x1c4471400d801a) (w 0x36006863a806b 0x1c095832b06d9 0xd7402240958002 0x9242c340458002)))) (q (q (q (w 0xd2067c1a30f5e 0x182c36d87790382 0x1a2c2248497069a 0x182a01ac68d0d22) (w 0x193c4c886db069a 0x11240678687006a 0x1a2c34686911006 0x60c006856b0072)) (q (w 0x44078001100a 0x1d6201ac0390cae 0x182c07880b90966 0xd4385800c819f) (w 0xe3201ac001101e 0x41c740d38002 0x36600083dc81ab 0x57a075c00107c1))) (q (q (w 0x43e040f98002 0x40e000885c81f7 0x1f2085c0011191 0x4494407d8002) (w 0x43e00084e4821b 0x1cd2088c001062d 0x440b41178002 0x47600086048237)) (q (w 0x1aea08fc001098d 0x41e141278002 0x13e000804e8253 0x23f2095c001099d) (w 0x417f412f8002 0x44e00081128267 0x75a09bc0010639 0x4125413b8002))))) (q (q (q (q (w 0x506000836c827f 0x234208ac0010229 0x43c341438002 0x52600084b0828b) (w 0xb20a5c00102c9 0x413c402d8002 0x53e0008430829b 0x32000c001006d)) (q (w 0x36401803506d2 0x1da01ac1f703a1 0x7dc116403783ee 0x1c6038864e80ef) (w 0x193a0a8c1f70b51 0x7dc118410f821e 0x55e0fb84c882ab 0x193a095c1f70255))) (q (q (w 0x7dc18141598816 0x45608a864e82bf 0x193a039c0730c9d 0x8cc327414f829e) (w 0x58e011868682c3 0x22c20b2c0ab0ef1 0x8c0b380f90b4a 0x34021863a82d3)) (q (w 0x5ae18484368087 0x5c60e0820d0411 0x1de20bbc00d0cf1 0x132c2be407180e2) (w 0x99c13986670dc6 0x71433a8449001a 0x1bc40b882f082f3 0x175415385830ae6)))) (q (q (q (w 0x1a1c1cb81351036 0x1124038828710aa 0x1d7c0bb86690d16 0x1c634686890086) (w 0x48408785e10011 0x5dc3448167031a 0x10c133807300e2 0xab414840718d22)) (q (w 0x86c0e281790b6e 0x1a2c371857b0da6 0xa1c34680710ad6 0xa9c378407382ee) (w 0x160c2b9866905d6 0x11240e281350baa 0x1f40ad410f850e 0x61c20081190b3e))) (q (q (w 0x1f60b3800d018a 0x48403e810f0d19 0x58c0bb8043031a 0x1a242b5807100e6) (w 0x2c406a40718d22 0x15ac04640738612 0x1bc344407d80e2 0x123c143807d0d0e)) (q (w 0x1a440bb8071090a 0x3404b831280fb 0x1c603e80710ad6 0x200a03ec00d0709) (w 0x1cc21c407180e2 0x71438885ad04da 0x19c4001898a80e7 0xab4007803d0122)))))) (q (q (q (q (q (w 0x16dc360820104da 0x16b438886d3038a 0xe14382f10af6 0x112437185830959) (w 0x86c346400f8ee6 0x7140078003007b 0xcc3458177050e 0x3ca001c0711372)) (q (w 0x1c442c885570866 0xe6c4f0881b0af6 0x1f24234868702ba 0x343af808f10aa) (w 0x1ea007c07d050e 0x155c13686870162 0x5744f0857b0e22 0x71404787c908d2))) (q (q (w 0x19bc03e8287001e 0x1c400680030376 0x1c419e80038086 0x11a40bf8366801f) (w 0x3c03e808f0f92 0x1a4403880430006 0x31c07a40038306 0xa4001400f9116)) (q (w 0x1c60ce860a8007 0xd6a03dc19901d1 0x4cc0a383710152 0xddc399407d8802) (w 0x6da048c6a30d42 0x26431d40978286 0xc32b4099801a 0x31608b87788153)))) (q (q (q (w 0xcc02781770e6e 0xa40c180990152 0xe4414086cc8153 0x31e0d18087023a) (w 0x664074c919025d 0x31c0488779022e 0x264351800d0cf6 0x1a842b580030cb6)) (q (w 0x31e05486a70066 0x31c06f80cb0121 0xc32d80990d4e 0xcc00680a90cf6) (w 0x53a048c0290306 0x64c08a800901b6 0x4a400440a9832e 0x31e0d0843d052e))) (q (q (w 0x184386828d00e1 0x1fac1fa87c90592 0x19a400686910d16 0x186048809902ee) (w 0x3e40af804b006d 0xfdc08c83f90dda 0x184346404b832e 0x1ae2030c0290306)) (q (w 0x1c632c83b507e2 0x562048c33d00c1 0x49c04b40999232 0x264095800900d2) (w 0x10c0b3800d0252 0x1de400180610cae 0x25c0488802812f 0x25e09380088123))))) (q (q (q (q (w 0x3a40db40998226 0x59c0948099001a 0xc03086570086 0xc32b8043018e) (w 0x21431a818a8133 0xc0308657001a 0x582006c0990086 0x1f3c05481010196)) (q (w 0x11c4428036810b 0x2140b380890286 0x195c0218091001a 0x11e04c80610006) (w 0x5dc08081930095 0x2640068085008e 0x18432b80430122 0x25a001c1830006))) (q (q (w 0x360b3818b0252 0x10e07581510281 0xa94001c0ab0005 0x12e3148002808f) (w 0xa030c5df0005 0x9140014085847e 0x24623c80028113 0xa04bc2d30005)) (q (w 0x7a4001409985b6 0x31e09880028153 0xa06fc1230005 0xb5400140e9825a) (w 0x3d615f800281e7 0xa080c2c10005 0xb74001410f857a 0x45616180028227)))) (q (q (q (w 0xa08cc2b50005 0x11c2a941038206 0x48602384f6823b 0xa091c8630005) (w 0x258c00141278ea2 0x46e08d80028253 0xa095c6df0005 0x2634001412d896a)) (q (w 0x4ce25c80028263 0x131209ac5d10005 0x47c0014143808e 0x51e0ab8002823f) (w 0xa09bc1370005 0x1d8400140b38166 0x5462578002829f 0xa0abc2b90005))) (q (q (w 0x4fc00141598e92 0x56e1038002827f 0xa0aec8710005 0xaec001415f8836) (w 0x58e26e800282c3 0xa0b8c5030005 0x150c00141778e5a 0x5ee3a0800282f3)) (q (w 0xa041c0830005 0xe0c001405180a2 0x5fe02381e082fb 0xa053c0a70005) (w 0x14cc0014145828a 0x60e32080028303 0xa0c3c2950005 0xb400141498292))))))))) (q (q (q (q (q (q (q (w 0xe1178002805b 0x6da01dc0470075 0x7ec4b0400d801a 0x954057404787ea) (w 0xbe0178188815f 0x9203cc07905d9 0xd8430d4189850e 0xa1c4c884fa8317)) (q (w 0x147c0bf418f8066 0x44c03e417f83de 0x1844223815e80fb 0x2ec0f1411389fe) (w 0x25b412c81308177 0x171c089415f8132 0x19f423d8013004e 0x1aac019829f0252))) (q (q (w 0x2c403f802a804f 0x1cac0aa830d0062 0x2a417b83070012 0xbf4044872703ba) (w 0x20c0bb8123024e 0xae07d80990066 0x1b3a018c127108d 0x5ac341407f82be)) (q (w 0x1824202844d01a6 0x39c15140d38cfe 0x1a1c06982f10502 0x2d406085af0af6) (w 0xac2ae86d30162 0x1b3c07d82010a9e 0x1d2015c033038a 0x1a24083831f1116)))) (q (q (q (w 0x19e438b860b0806 0x1a1c04185f30d1a 0x3ec015801900c6 0xcc0e280350d9e) (w 0xae345807f0c76 0x19e201ac9730d9d 0xcc01e820d0062 0xac10680350d9e)) (q (w 0x119c080402b8cae 0x36404c84590f06 0xae01586cf0192 0x8340ee80af0269) (w 0x157c4c882010406 0x20c00c81530a8e 0x26a018c1050066 0x1dc424286fd0232))) (q (q (w 0x2ec3cb4035891e 0x26444cf821b009a 0x136033868d0cf2 0x86c0c780270d5d) (w 0xc401986ab0cfa 0xedc01586cf006a 0x71419d8200804f 0xc40198027804e)) (q (w 0x157c1db86cf006a 0xac08288010a8e 0x149c2af857b009a 0x20042a285470bd6) (w 0xd401881050066 0x1361db802b0d9e 0x54c2a3855f004d 0xd402686870032))))) (q (q (q (q (w 0x4141db80330062 0x195c31d86cf0056 0x2a423b40278052 0x6c42fe402b8656) (w 0x148c05e871c8063 0xd0c2c6818512fa 0xe5c2f183eb07ce 0x1363e78026806b)) (q (w 0x6400d808502c1 0x6e013804d0066 0x31c015850b01e9 0x1a72015c0a90206) (w 0x136401340758742 0x1fe27886930052 0x10741d5876504d1 0xe5c2d385c70baa))) (q (q (w 0x16c2d18034810b 0x160c009899f00ca 0xe5c00586cd010a 0x1a443438625009e) (w 0xcc10d868b0d12 0xe433c806109f2 0x6c01480270d1a 0x2082005c6cf00fe)) (q (w 0x11242ee860b0762 0x13434586910d0e 0x1fc00d80290066 0x1b3c346800b07ea) (w 0x1f2005c0ab0c76 0x76c13a801381be 0x6e01181670106 0x6c34280e1017d)))) (q (q (q (w 0x8c0c1817502de 0x2a00dc4f10016 0x6c3498027867a 0x3cc393401b89e2) (w 0xc430b403582f6 0x76c00987688063 0x2c0118167004e 0xdcc29282cc8027)) (q (w 0x2c0b384f101de 0x5b41738013017e 0x6e005801b02e6 0x1922013c46f0201) (w 0x4e00d84f10026 0x6c009808301ed 0x22005c00b0046 0x1a1c0a483a30002))) (q (q (w 0x7c01b40018016 0xda009c8b101f2 0x3343c989cd129a 0x4c0de86870066) (w 0x18407d802b0002 0x6005803301d2 0x7e2009c0dd0295 0xb140ee801b9322)) (q (w 0x86c489812b02fa 0xd04087404d8066 0x11b4024404f82fa 0x174044804e80b7) (w 0x19e410d804d139a 0xa401980090d1a 0x6a026c00b02ae 0x119c094401b8436)))))) (q (q (q (q (q (w 0x134002815d0282 0x2c074800106f6 0x6042368114800b 0x61c019802b0086) (w 0xa4002804901d2 0x6005800106f6 0x1a44e6807b1161 0x2406b89cc800b)) (q (w 0x2c0ab8033006e 0x600086ce8087 0x1802024c14b0ef1 0xa1430c861303fe) (w 0x16c0ac40698272 0x24489809f02fa 0x22c400f8023023e 0x4005816701f2))) (q (q (w 0x22000c00b01d2 0x33a02dc00b02ae 0x15f434886570d96 0x86c199866b0af6) (w 0x4dc01b80c280f7 0x49c07f4007800e 0x5c0de840504ae 0x3e403080fb009e)) (q (w 0x4c3678019139a 0x5e005803301ba 0x1a2433c80c500f5 0xcc10d80170d0e) (w 0x2c02680010cf2 0x5e00580e90d1a 0x1a1404a81810261 0x5c005805109e2)))) (q (q (q (w 0xac0c0804e806f 0x2c01986cf0032 0x13c02e810c8033 0xcc00c80950302) (w 0x5c019803d0016 0x36c0244019806e 0x3a400b800b0032 0xf8c36240178016)) (q (w 0x1c04f8377029e 0x4019811f0012 0x3e4458801f0046 0x2c00b816701d2) (w 0x42c097800c8003 0x2c074800102ce 0x13bc3054001802e 0x2ac00040079322))) (q (q (w 0x10c0cf85c48003 0x1b3a006c05b0016 0x3400080178106 0x4c3bc400d8002) (w 0x21aa006c00b001a 0x1b3c242817704b2 0x22c2006c001001a 0x3400b401380da)) (q (w 0x600580e90002 0x1b3a006c0690cad 0x6000815d008e 0x2009c1a10025) (w 0x402000c00b01d2 0x118c23280eb060a 0x404c83350a1e 0x5e000812c8017))))) (q (q (q (q (w 0x4141e580810e39 0xd4400b83490016 0xc543dc80a30d0e 0x2e00087690c76) (w 0x28c0c380e5028d 0x40198029005a 0x11941e58100802f 0x2642878091025a)) (q (w 0x663dc83350a72 0xeba005c0170015 0xcd400c800b069e 0x62c013400b8002) (w 0x46c0718913013a 0x40d183790662 0x195c0588006802f 0x1c4401980010662))) (q (q (w 0x8433c86e30af6 0x2c0d38033002e 0x5e000868d0ed2 0xd7c49c81a30221) (w 0x1a2a00bc0170002 0x4742ac842b00e6 0x401981a30cae 0x8433c86e30af6)) (q (w 0x13e4000868d002e 0xcc3b4800b034e 0x19e439b821c802f 0xbd4099401f8ed2) (w 0xcc00b8687003e 0x23200bc00b0002 0x1a4200fc35f0002 0x7c1bb86790fc2)))) (q (q (q (w 0x1da400b848f090a 0x14a00bc00b034e 0x264438b401f8002 0x9e03a80168043) (w 0x15ec38880070cad 0x69c33c868d0dc6 0xbe01781b28057 0xd44017803f0055)) (q (w 0xcc00b801f004e 0x409f400b8016 0x50a005c00b002f 0x1a4c284808b051e) (w 0x17ac29a860b0142 0x15f403280670d12 0x86c371873f0af6 0x195a013c68d06a2))) (q (q (w 0x19e4013860b050a 0xd7c052800b0066 0x2e05587690002 0x1b8a00ec0010039) (w 0x1a3432b869100aa 0x9e00080330cf2 0xfdc0a28519084d 0xae00081670366)) (q (w 0x69c0158015004d 0xd7c1a8800b003a 0x182c01086568017 0xcc00586790c76) (w 0x2e00b80ab0d1a 0x5e401681870011 0x17640ad401d8002 0x2c059800101d2))))))) (q (q (q (q (q (q (w 0x46c48840218356 0x3a40d180a70662 0xbe000800b0057 0x2e40c6814d0aa9) (w 0x182c32b80a10d1a 0x19e401980e90d12 0x2ac005802f0d0e 0xde0038032805f)) (q (w 0x1c01ec0b90c15 0x15ec38886570066 0xebc3438019001a 0x24ec3e4802b0082) (w 0x19e401980e900e2 0x4055802f0052 0x1c5401b40078016 0x19e4111803d0cd6))) (q (q (w 0x98c02c400d8066 0x4c0a880090033 0x3a400681a10f76 0xa4000802b0d0e) (w 0x2ac005802f000e 0x54400c8168800f 0x59c000800d81d2 0x8432b800b000e)) (q (w 0x1bc32340078002 0x1182005c4850c7e 0x20c025886b08ba 0x4e00380010492) (w 0x6600081a30259 0x16d421a84490d21 0x71400080b50076 0x1104214860b0066)))) (q (q (q (w 0x2ac34680290d16 0x195c31d80190002 0x1272010c0070072 0xec2d387c30006) (w 0x4019868b0d12 0x195c30580070d0e 0x841a880130c76 0xe01480070072)) (q (w 0x834245828103f9 0x992009c54f004a 0x26440098931036a 0x1a1c00180330072) (w 0xa401c802106a2 0x195c31d80070156 0x15a009c0070072 0x24c434681b5091e))) (q (q (w 0x3c436d80250892 0xcc4c8868b0d22 0x8400986870006 0x182c01480070072) (w 0x1c01c86570c76 0x407481628007 0x1842001c003000e 0xa0412e401386fa)) (q (w 0x5c417c820d03ba 0x59c00080970f52 0x195c0e2802306a2 0xcc00380390006) (w 0xc0b380350026 0x32009c0070052 0xe4001801302ce 0x24a001c001000e))))) (q (q (q (q (w 0x400880030002 0x264408340078006 0x18943ed8692801b 0x11fa008c6790436) (w 0x111c349820f08fa 0x34140828309da 0x4410d83950726 0x1a24346863b0cf2)) (q (w 0x30431d40138066 0xe44008868c8043 0x1a1c01986890026 0x195c01480070032) (w 0x14040bf801a8023 0xec03285c70942 0x264434586930a9e 0xa0414184ed088e))) (q (q (w 0xcc33c821b001a 0xa434380070002 0x8400c86890c76 0x512003c0190d0e) (w 0x1c346401387fe 0xc00880131116 0x46c00440078cae 0x7405580068023)) (q (w 0xc19f8086800f 0x4e00081a30236 0x16cc383841d0d11 0x34406a83090872) (w 0xf8c22080090852 0x4c1c88405015a 0x68c092811b0d16 0xa401980030002)))) (q (q (q (w 0x86c18f800c8027 0x1a1c01986890cf2 0xa4009868d0c76 0x1a4a009c657000e) (w 0x175426f897309fa 0x1e401d8397041a 0x26443458691001a 0x40198679063e)) (q (w 0x4c3d986870182 0x363448029000e 0x192408480fd0385 0x18fc323800b072e) (w 0x123c00686390d3e 0x1c00987b30d0e 0x1ac00440078cae 0x40038179005a))) (q (q (w 0x264413640078006 0xa1c371857b0e22 0x88c02f400b8d22 0x1c00181b10066) (w 0x774243800e801b 0x24c4012876b0502 0x30434581c5001a 0x6c401480010066)) (q (w 0x1a1c32b80070006 0x1534090400d8032 0x4f401281d90422 0x17c406081c500c6) (w 0x401986550cfa 0x121403b84a6801f 0xc2018033091e 0xcc005868c8027)))))) (q (q (q (w 0x3c00986570182 0x100c05b8687003e 0x1c001800109f2 0xc7c013400b801a) (w 0x5432b800d0182 0x42007c35f0d0e 0x14741d481a3008a 0xc2008c0030002)) (q (w 0x7140c4854f0432 0x4ec0d8893103e6 0xcc00180ed0182 0x19e400886870cae) (w 0x34003800b001e 0x93c003c0170c76 0x2c09d80028017 0x22003c0070366))) (q (q (w 0xe92002c919000a 0x1400180070332 0x1c0018117026e 0xa002c0ab0ef2) (w 0x160038005011e 0x1406580e902b5 0x60018001000e 0x40d78097117d)) (q (w 0xa002c1650006 0x800507e6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  intro h39 h40 h59 h61 h90 h95 h103 h109 h117 h123 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have good : Claims4 f s2573409 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1154 u31 31) u55 55),(R u109 Z2365 109),Z3918⟩,⟨Z391,Z1394,(R (R Z2776 u50 50) u53 53),Z4076⟩,⟨Z616,(R u98 Z1735 98),(R u61 Z3186 61),Z616⟩,⟨Z790,(R (R Z2195 u47 47) u59 59),Z3618,Z790⟩⟩,⟨⟨(R u65 Z126 65),Z1200,(R Z2484 u128 128),Z3945⟩,⟨(R u65 Z449 65),(R u90 Z1436 90),(R (R Z2881 u55 55) u64 64),Z4135⟩,⟨(R u109 Z653 109),(R u98 Z1839 98),Z3325,(R u109 Z653 109)⟩,⟨Z812,Z2250,Z3761,Z812⟩⟩,⟨⟨(R u65 Z221 65),(R u90 Z1264 90),(R Z2642 u123 123),Z3975⟩,⟨Z531,(R Z1498 u125 125),(R (R Z2964 u123 123) u125 125),Z531⟩,⟨Z713,(R u40 Z2026 40),Z3460,Z713⟩,⟨Z917,Z2274,Z3829,Z917⟩⟩,⟨⟨Z305,(R u90 (R u82 Z1331 82) 90),(R u117 Z2730 117),Z4047⟩,⟨Z558,(R u90 Z1539 90),(R (R Z3096 u59 59) u64 64),Z558⟩,⟨(R Z774 u95 95),(R u109 Z2109 109),Z3542,(R Z774 u95 95)⟩,⟨(R (R Z1048 u17 17) u53 53),(R (R u109 Z2328 109) u125 125),Z3875,(R (R Z1048 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1180 u95 95),Z2371,Z3925⟩,⟨(R Z402 u104 104),Z1404,(R u117 Z2787 117),(R (R Z4105 u39 39) u103 103)⟩,⟨Z620,Z1746,Z3220,Z620⟩,⟨Z794,(R Z2219 u123 123),Z3635,Z794⟩⟩,⟨⟨(R u65 Z130 65),Z1218,Z2488,Z3955⟩,⟨Z486,(R u61 Z1456 61),(R (R Z2910 u104 104) u128 128),Z4140⟩,⟨Z658,(R u109 Z1887 109),Z3335,Z658⟩,⟨Z816,Z2256,Z3769,Z816⟩⟩,⟨⟨(R u65 Z232 65),(R u90 Z1271 90),Z2652,Z3980⟩,⟨Z543,Z1503,Z2992,Z543⟩,⟨Z722,Z2064,Z3465,Z722⟩,⟨Z961,(R u109 Z2307 109),Z3848,Z961⟩⟩,⟨⟨Z328,(R (R Z1363 u31 31) u59 59),(R u117 Z2738 117),(R (R Z4053 u39 39) u103 103)⟩,⟨Z562,Z1617,(R (R Z3119 u123 123) u128 128),Z562⟩,⟨Z778,(R u34 Z2137 34),Z3561,Z778⟩,⟨(R u117 Z1069 117),Z2343,Z3897,(R u117 Z1069 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1185,(R u127 Z2414 127),Z3934⟩,⟨(R u1 Z420 1),(R u90 Z1421 90),(R u127 Z2837 127),(R (R Z4112 u39 39) u103 103)⟩,⟨(R Z643 u45 45),Z1792,(R (R Z3226 u125 125) u128 128),(R Z643 u45 45)⟩,⟨Z804,Z2223,Z3716,Z804⟩⟩,⟨⟨Z174,(R (R Z1231 u84 84) u86 86),Z2594,Z3960⟩,⟨Z512,(R u61 Z1467 61),(R u61 Z2919 61),Z4157⟩,⟨(R u109 Z664 109),(R u98 Z1936 98),Z3352,(R u109 Z664 109)⟩,⟨Z821,Z2262,Z3789,Z821⟩⟩,⟨⟨(R u65 Z239 65),Z1280,Z2681,Z4030⟩,⟨Z547,Z1516,(R u90 Z2998 90),Z547⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2089 u33 33) u45 45),Z3491,(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z965 u81 81) u84 84),(R u109 Z2315 109),Z3860,(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨Z334,Z1370,(R (R u117 Z2747 117) u125 125),Z4061⟩,⟨Z590,(R (R Z1631 u31 31) u64 64),(R u63 (R u61 Z3125 61) 63),Z590⟩,⟨Z782,(R u98 Z2152 98),Z3578,Z782⟩,⟨(R u18 Z1088 18),(R u109 Z2356 109),Z3903,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1190,(R u127 Z2427 127),Z3939⟩,⟨(R u65 Z437 65),Z1427,(R u127 Z2850 127),Z4120⟩,⟨(R u109 Z648 109),(R (R Z1798 u97 97) u103 103),Z3317,(R u109 Z648 109)⟩,⟨Z808,Z2230,Z3745,Z808⟩⟩,⟨⟨(R u1 Z195 1),Z1251,(R (R Z2620 u55 55) u59 59),Z3966⟩,⟨Z522,(R Z1494 u95 95),Z2958,Z4165⟩,⟨Z679,(R u98 Z1949 98),Z3439,Z679⟩,⟨Z826,Z2269,Z3816,Z826⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 (R u82 Z1323 82) 90),(R (R Z2697 u84 84) u114 114),Z4039⟩,⟨Z554,(R u90 Z1532 90),Z3071,Z554⟩,⟨Z757,(R u109 Z2096 109),Z3517,Z757⟩,⟨(R u18 Z981 18),(R u109 Z2324 109),Z3868,(R u18 Z981 18)⟩⟩,⟨⟨Z374,(R (R Z1390 u95 95) u123 123),(R (R u117 Z2752 117) u125 125),(R (R Z4067 u39 39) u103 103)⟩,⟨Z612,(R (R Z1655 u95 95) u128 128),Z3177,Z612⟩,⟨Z786,(R u98 Z2161 98),Z3613,Z786⟩,⟨Z1135,(R u109 Z2361 109),Z3914,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1155 u31 31) u55 55),Z2367,Z3919⟩,⟨Z396,Z1399,(R (R Z2778 u50 50) u53 53),Z4077⟩,⟨Z617,(R u98 Z1736 98),(R u61 Z3187 61),Z617⟩,⟨Z791,Z2197,Z3619,Z791⟩⟩,⟨⟨(R u65 Z127 65),Z1202,(R (R Z2485 u104 104) u128 128),Z3946⟩,⟨(R u65 Z450 65),Z1439,Z2898,Z4137⟩,⟨(R u109 Z654 109),(R u98 Z1841 98),Z3327,(R u109 Z654 109)⟩,⟨Z813,Z2252,Z3762,Z813⟩⟩,⟨⟨(R u65 Z226 65),(R u90 Z1265 90),Z2643,Z3977⟩,⟨Z539,(R (R Z1499 u95 95) u125 125),Z2965,Z539⟩,⟨Z718,(R u40 Z2028 40),Z3462,Z718⟩,⟨Z934,Z2275,Z3830,Z934⟩⟩,⟨⟨Z308,(R u90 (R u82 Z1332 82) 90),(R u117 Z2732 117),Z4048⟩,⟨Z559,Z1542,Z3111,Z559⟩,⟨(R Z775 u95 95),(R Z2114 u97 97),Z3543,(R Z775 u95 95)⟩,⟨Z1063,Z2329,Z3881,Z1063⟩⟩⟩,⟨⟨⟨Z88,(R Z1181 u95 95),Z2375,(R (R Z3928 u39 39) u103 103)⟩,⟨(R u1 Z411 1),Z1412,Z2793,(R (R Z4108 u39 39) u103 103)⟩,⟨Z621,Z1780,Z3223,Z621⟩,⟨Z795,(R Z2220 u123 123),Z3639,Z795⟩⟩,⟨⟨Z139,Z1228,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3957⟩,⟨Z489,(R u61 Z1457 61),Z2912,Z4154⟩,⟨(R u109 Z659 109),(R u117 (R u109 Z1898 109) 117),Z3337,(R u109 Z659 109)⟩,⟨Z817,Z2257,Z3774,Z817⟩⟩,⟨⟨(R u65 Z233 65),Z1273,Z2665,Z4017⟩,⟨Z544,Z1504,Z2994,Z544⟩,⟨Z723,Z2067,Z3467,Z723⟩,⟨Z962,(R u109 Z2309 109),Z3849,Z962⟩⟩,⟨⟨Z329,(R (R Z1364 u31 31) u59 59),(R u117 Z2739 117),Z4054⟩,⟨Z563,(R (R Z1628 u31 31) u64 64),(R (R Z3120 u123 123) u128 128),Z563⟩,⟨Z779,(R u98 Z2145 98),Z3572,Z779⟩,⟨(R (R Z1070 u81 81) u86 86),Z2344,Z3900,(R (R Z1070 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1186,(R u127 Z2418 127),Z3936⟩,⟨(R u1 Z421 1),(R u90 Z1423 90),(R u127 Z2841 127),(R (R Z4113 u39 39) u103 103)⟩,⟨Z645,(R (R Z1793 u97 97) u103 103),(R (R Z3227 u125 125) u128 128),Z645⟩,⟨Z805,Z2224,Z3719,Z805⟩⟩,⟨⟨Z176,(R (R Z1234 u84 84) u86 86),Z2604,Z3963⟩,⟨Z513,(R Z1468 u31 31),Z2922,Z4162⟩,⟨Z665,(R u98 Z1937 98),Z3397,Z665⟩,⟨Z822,Z2265,Z3791,Z822⟩⟩,⟨⟨Z244,(R u90 (R u82 Z1316 82) 90),Z2690,Z4034⟩,⟨Z548,(R u90 Z1527 90),(R u90 Z3001 90),Z548⟩,⟨(R (R Z748 u31 31) u47 47),(R u109 Z2091 109),Z3493,(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z966 u81 81) u84 84),(R u109 Z2317 109),Z3861,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨Z340,Z1375,(R (R u117 Z2748 117) u125 125),Z4062⟩,⟨Z598,Z1643,(R u63 (R u61 Z3128 61) 63),Z598⟩,⟨Z783,(R u98 Z2154 98),Z3579,Z783⟩,⟨(R u18 Z1089 18),(R u109 Z2357 109),(R (R Z3906 u39 39) u103 103),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1191,Z2435,Z3940⟩,⟨(R u65 Z443 65),Z1430,Z2859,Z4121⟩,⟨Z650,(R u40 (R u34 Z1800 34) 40),Z3319,Z650⟩,⟨Z809,Z2233,Z3756,Z809⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1259 u17 17) u26 26),Z2624,(R (R Z3969 u39 39) u103 103)⟩,⟨Z524,(R (R Z1495 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4166⟩,⟨Z681,(R u98 Z1950 98),Z3445,Z681⟩,⟨Z827,Z2271,Z3823,Z827⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u90 (R u82 Z1325 82) 90),(R (R Z2699 u84 84) u114 114),Z4041⟩,⟨Z555,(R u90 Z1533 90),(R (R Z3092 u59 59) u64 64),Z555⟩,⟨(R Z771 u95 95),(R u109 Z2102 109),Z3536,(R Z771 u95 95)⟩,⟨(R u18 Z984 18),(R (R u109 Z2325 109) u125 125),Z3869,(R u18 Z984 18)⟩⟩,⟨⟨Z381,(R Z1391 u123 123),Z2753,Z4070⟩,⟨Z613,(R (R Z1656 u95 95) u128 128),(R u61 Z3183 61),Z613⟩,⟨Z787,Z2170,Z3614,Z787⟩,⟨(R Z1150 u31 31),(R u109 Z2362 109),Z3915,(R Z1150 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1177 u95 95),Z2369,Z3923⟩,⟨Z400,Z1400,(R u117 Z2781 117),Z4078⟩,⟨Z618,(R u98 Z1739 98),Z3196,Z618⟩,⟨Z792,Z2203,Z3620,Z792⟩⟩,⟨⟨(R u65 Z128 65),Z1216,(R (R Z2486 u104 104) u128 128),(R (R Z3949 u39 39) u103 103)⟩,⟨(R u65 Z452 65),Z1447,(R (R Z2906 u104 104) u128 128),Z4138⟩,⟨Z656,(R Z1850 u104 104),Z3328,Z656⟩,⟨Z814,Z2253,Z3763,Z814⟩⟩,⟨⟨(R u65 Z227 65),(R u90 Z1267 90),(R Z2646 u123 123),Z3978⟩,⟨Z541,Z1500,Z2966,Z541⟩,⟨Z719,(R u40 Z2029 40),Z3463,Z719⟩,⟨Z935,(R u109 Z2303 109),Z3831,Z935⟩⟩,⟨⟨Z314,(R u90 Z1337 90),(R u117 Z2733 117),Z4049⟩,⟨Z560,(R u90 Z1545 90),Z3117,Z560⟩,⟨(R Z776 u95 95),(R u34 Z2122 34),Z3559,(R Z776 u95 95)⟩,⟨(R u117 Z1064 117),Z2341,Z3895,(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1182,Z2381,Z3929⟩,⟨(R u1 Z414 1),Z1413,(R (R Z2805 u86 86) u114 114),(R (R Z4110 u39 39) u103 103)⟩,⟨Z630,Z1781,(R (R Z3224 u125 125) u128 128),Z630⟩,⟨Z796,(R Z2221 u123 123),Z3641,Z796⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1229 u84 84) u86 86),(R u117 Z2525 117),Z3958⟩,⟨(R u90 Z497 90),(R u61 Z1465 61),(R u61 Z2917 61),Z4155⟩,⟨(R u109 Z660 109),(R u40 (R u34 Z1916 34) 40),Z3339,(R u109 Z660 109)⟩,⟨Z818,Z2258,Z3784,Z818⟩⟩,⟨⟨(R u65 Z237 65),Z1274,Z2678,Z4019⟩,⟨Z545,Z1510,(R u90 Z2995 90),Z545⟩,⟨Z724,Z2068,Z3488,Z724⟩,⟨Z963,(R u109 Z2311 109),Z3854,Z963⟩⟩,⟨⟨Z331,(R (R Z1366 u31 31) u59 59),(R u117 Z2742 117),Z4056⟩,⟨Z565,(R (R Z1629 u31 31) u64 64),(R (R Z3122 u123 123) u128 128),Z565⟩,⟨Z780,(R u98 Z2148 98),Z3575,Z780⟩,⟨(R u18 Z1081 18),Z2345,Z3901,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1187,(R u127 (R u109 Z2420 109) 127),Z3937⟩,⟨(R u1 Z423 1),(R u90 Z1424 90),(R u127 (R u117 Z2843 117) 127),Z4115⟩,⟨Z646,(R (R Z1794 u97 97) u103 103),(R u127 Z3260 127),Z646⟩,⟨Z806,Z2228,Z3722,Z806⟩⟩,⟨⟨Z185,Z1235,(R (R Z2616 u55 55) u59 59),Z3964⟩,⟨Z518,Z1481,(R u61 Z2931 61),Z4163⟩,⟨Z671,(R u98 Z1938 98),Z3434,Z671⟩,⟨Z823,Z2266,Z3792,Z823⟩⟩,⟨⟨Z275,(R u90 (R u82 Z1319 82) 90),(R (R Z2695 u84 84) u114 114),Z4035⟩,⟨Z550,Z1529,(R u90 Z3004 90),Z550⟩,⟨(R (R Z749 u31 31) u47 47),Z2093,Z3495,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z967 u81 81) u84 84),(R u109 Z2320 109),Z3864,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨Z343,Z1381,(R (R u117 Z2750 117) u125 125),Z4063⟩,⟨Z600,Z1646,(R u63 (R u61 Z3137 61) 63),Z600⟩,⟨Z784,(R u98 Z2157 98),Z3582,Z784⟩,⟨(R u18 Z1094 18),(R u109 Z2358 109),Z3909,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1192,(R (R Z2458 u47 47) u64 64),Z3943⟩,⟨(R u65 Z446 65),(R u90 Z1432 90),(R u40 Z2875 40),Z4122⟩,⟨(R u109 Z651 109),(R u98 Z1827 98),Z3321,(R u109 Z651 109)⟩,⟨Z810,Z2239,Z3758,Z810⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1260 u17 17) u26 26),Z2633,Z3970⟩,⟨Z525,(R (R Z1496 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4167⟩,⟨Z695,(R Z1955 u104 104),Z3449,Z695⟩,⟨Z829,Z2272,Z3826,Z829⟩⟩,⟨⟨Z300,(R u90 (R u82 Z1328 82) 90),(R u117 Z2727 117),Z4044⟩,⟨Z556,Z1536,(R (R Z3093 u59 59) u64 64),Z556⟩,⟨Z772,(R u109 Z2103 109),Z3539,Z772⟩,⟨Z1023,(R (R u109 Z2326 109) u125 125),Z3870,Z1023⟩⟩,⟨⟨Z385,(R (R Z1392 u95 95) u123 123),Z2767,Z4073⟩,⟨Z614,(R (R Z1657 u95 95) u128 128),(R u61 Z3184 61),Z614⟩,⟨Z788,(R (R Z2191 u47 47) u59 59),Z3616,Z788⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2363 109),Z3916,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1179 u95 95),Z2370,Z3924⟩,⟨(R Z401 u104 104),Z1401,(R u117 Z2782 117),(R (R Z4103 u39 39) u103 103)⟩,⟨Z619,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3203 u64 64),Z619⟩,⟨Z793,(R Z2217 u123 123),Z3632,Z793⟩⟩,⟨⟨(R u65 Z129 65),Z1217,(R (R Z2487 u104 104) u128 128),Z3952⟩,⟨Z455,(R u61 Z1454 61),(R (R Z2909 u104 104) u128 128),Z4139⟩,⟨(R u109 Z657 109),(R u117 (R u109 Z1886 109) 117),Z3333,(R u109 Z657 109)⟩,⟨Z815,Z2254,Z3764,Z815⟩⟩,⟨⟨(R u65 Z231 65),(R u90 Z1268 90),Z2647,Z3979⟩,⟨Z542,Z1502,(R (R Z2990 u26 26) u50 50),Z542⟩,⟨Z720,(R u40 Z2031 40),Z3464,Z720⟩,⟨Z960,(R u109 Z2306 109),Z3832,Z960⟩⟩,⟨⟨Z317,Z1341,(R u117 Z2736 117),Z4050⟩,⟨Z561,Z1606,(R (R Z3118 u123 123) u128 128),Z561⟩,⟨Z777,(R u34 Z2134 34),Z3560,Z777⟩,⟨(R u117 Z1065 117),Z2342,Z3896,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1184,(R u127 (R u109 Z2411 109) 127),Z3931⟩,⟨(R u1 Z417 1),(R Z1418 u26 26),(R u127 (R u117 Z2834 117) 127),(R (R Z4111 u39 39) u103 103)⟩,⟨Z632,Z1782,(R (R Z3225 u125 125) u128 128),Z632⟩,⟨Z797,(R Z2222 u123 123),Z3706,Z797⟩⟩,⟨⟨Z172,(R (R Z1230 u84 84) u86 86),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3959⟩,⟨(R Z507 u66 66),(R u61 Z1466 61),(R u61 Z2918 61),Z4156⟩,⟨(R u109 Z663 109),(R u40 (R u34 Z1917 34) 40),Z3341,(R u109 Z663 109)⟩,⟨Z820,Z2261,Z3787,Z820⟩⟩,⟨⟨(R u65 Z238 65),Z1277,Z2679,(R (R Z4022 u39 39) u103 103)⟩,⟨Z546,Z1514,Z2997,Z546⟩,⟨Z735,Z2080,Z3489,Z735⟩,⟨(R (R Z964 u81 81) u84 84),(R u109 Z2313 109),Z3858,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨Z332,(R (R Z1367 u31 31) u59 59),(R u117 Z2745 117),Z4059⟩,⟨Z588,(R (R Z1630 u31 31) u64 64),(R Z3123 u128 128),Z588⟩,⟨Z781,(R u98 Z2151 98),Z3577,Z781⟩,⟨(R u18 Z1083 18),(R Z2354 u45 45),Z3902,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1189,(R u127 (R u109 Z2424 109) 127),Z3938⟩,⟨(R u1 Z424 1),Z1426,(R u127 (R u117 Z2847 117) 127),Z4118⟩,⟨Z647,(R (R Z1795 u97 97) u103 103),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z647⟩,⟨Z807,Z2229,Z3724,Z807⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1247,(R (R Z2619 u55 55) u59 59),Z3965⟩,⟨Z519,Z1490,Z2946,Z4164⟩,⟨Z677,(R u98 Z1948 98),Z3437,Z677⟩,⟨Z825,Z2267,Z3813,Z825⟩⟩,⟨⟨Z288,(R u90 (R u82 Z1322 82) 90),(R (R Z2696 u84 84) u114 114),(R (R Z4038 u39 39) u103 103)⟩,⟨Z551,Z1530,(R u90 Z3007 90),Z551⟩,⟨(R (R Z750 u31 31) u47 47),Z2094,Z3496,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z972 18),(R (R u109 Z2323 109) u125 125),Z3866,(R u18 Z972 18)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z1389 u95 95) u123 123),(R (R u117 Z2751 117) u125 125),Z4064⟩,⟨Z609,(R (R Z1654 u95 95) u128 128),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z609⟩,⟨Z785,(R u98 Z2160 98),Z3589,Z785⟩,⟨Z1129,(R u109 Z2359 109),Z3912,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1197,(R (R Z2482 u104 104) u128 128),Z3944⟩,⟨(R u65 Z447 65),(R u90 Z1433 90),(R u40 Z2878 40),Z4123⟩,⟨Z652,(R u98 Z1828 98),Z3323,Z652⟩,⟨Z811,Z2242,Z3760,Z811⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1262 90),(R Z2641 u123 123),Z3972⟩,⟨Z530,(R (R Z1497 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z530⟩,⟨Z701,(R u40 Z2025 40),Z3458,Z701⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2273,Z3828,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩⟩,⟨⟨Z302,(R u90 (R u82 Z1329 82) 90),(R u117 Z2729 117),Z4046⟩,⟨Z557,(R u90 Z1538 90),(R (R Z3094 u59 59) u64 64),Z557⟩,⟨(R Z773 u95 95),Z2106,Z3540,(R Z773 u95 95)⟩,⟨Z1025,(R (R u109 Z2327 109) u125 125),Z3874,Z1025⟩⟩,⟨⟨Z387,(R (R Z1393 u95 95) u123 123),Z2768,Z4075⟩,⟨Z615,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u61 Z3185 61),Z615⟩,⟨Z789,(R (R Z2193 u47 47) u59 59),Z3617,Z789⟩,⟨(R (R Z1153 u31 31) u55 55),(R u109 Z2364 109),Z3917,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

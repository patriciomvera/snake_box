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
private def s2575504 : Store4 := (node (node (node (node (node (lf 90119) (lf 12953526455) (lf 3326211) (lf 90119)) (node (lf 10403094675) (lf 116561924391106) (lf 3539287) (lf 10403094675)) (node (lf 8117414155484147122316) (lf 16711885015) (lf 105563585773596) (lf 8117414155484147122316)) (node (lf 12483649674) (lf 1663147) (lf 117660629778496) (lf 12483649674))) (node (node (lf 10134560903) (lf 103916399583387) (lf 3195173) (lf 10134560903)) (node (lf 30238650327047) (lf 630859) (lf 3482023) (lf 30238650327047)) (node (lf 18144022437905) (lf 14765670602) (lf 10604118046) (lf 18144022437905)) (node (lf 62125695688721) (lf 7718199347) (lf 16644595832) (lf 62125695688721))) (node (node (lf 5033385995) (lf 139101174472891) (lf 3424567) (lf 5033385995)) (node (lf 118209782145159) (lf 16309215443) (lf 85771570872336) (lf 118209782145159)) (node (lf 88521223381137) (lf 14832738461) (lf 548910) (lf 88521223381137)) (node (lf 133603213598867) (lf 139104933028053) (lf 16912449638) (lf 133603213598867))) (node (node (lf 3154370575) (lf 106115221553312) (lf 3162443) (lf 3154370575)) (node (lf 10537361555) (lf 1540279456911376406) (lf 10200924184) (lf 10537361555)) (node (lf 56628003282983) (lf 1612345848116297766) (lf 12214730806) (lf 56628003282983)) (node (lf 1396146124410372118) (lf 207816020082746) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 1204359) (lf 136902151184567) (lf 3514795) (lf 1204359)) (node (lf 12013756563) (lf 109964519030918) (lf 3260771) (lf 12013756563)) (node (lf 1288047087694594070) (lf 136903762043033) (lf 10469818396) (lf 1288047087694594070)) (node (lf 1360113478899417126) (lf 68727060930637) (lf 133053792796736) (lf 1360113478899417126))) (node (node (lf 11208417415) (lf 103366643761306) (lf 3326245) (lf 11208417415)) (node (lf 118207768879251) (lf 15906480269) (lf 3375481) (lf 118207768879251)) (node (lf 35736342732825) (lf 14094516378) (lf 376867) (lf 35736342732825)) (node (lf 1450128) (lf 134156727894226) (lf 14362132566) (lf 1450128))) (node (node (lf 11476885643) (lf 139101174472861) (lf 3211577) (lf 11476885643)) (node (lf 1253401) (lf 8929188018558074372242) (lf 102264245534736) (lf 1253401)) (node (lf 106113677861009) (lf 14765719712) (lf 835630) (lf 106113677861009)) (node (lf 1548473) (lf 1693419988130267224) (lf 136355683172466) (lf 1548473))) (node (node (lf 1187857) (lf 680003) (lf 3440975) (lf 1187857)) (node (lf 102815008776339) (lf 118761685926038) (lf 10201096216) (lf 102815008776339)) (node (lf 56628540137479) (lf 66528037642343) (lf 105565599039546) (lf 56628540137479)) (node (lf 101167352135830) (lf 139104664527037) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 1597587) (lf 16711622809) (lf 3522841) (lf 1597587)) (node (lf 954848893111279762) (lf 15638012103) (lf 3424615) (lf 954848893111279762)) (node (lf 87971601793174) (lf 16711885001) (lf 10603577374) (lf 87971601793174)) (node (lf 1450033) (lf 7584194665) (lf 14362894422) (lf 1450033))) (node (node (lf 9740205152083657170950) (lf 35738222026781) (lf 3359023) (lf 9740205152083657170950)) (node (lf 118207768879239) (lf 925713) (lf 3187075) (lf 118207768879239)) (node (lf 88521357631633) (lf 2072797) (lf 14362001443) (lf 88521357631633)) (node (lf 12550856883) (lf 133605831098546) (lf 138552827412566) (lf 12550856883))) (node (node (lf 112160656171146) (lf 1441187618913452080) (lf 3440961) (lf 112160656171146)) (node (lf 7969822190145161576584) (lf 16443416787) (lf 117657408552976) (lf 7969822190145161576584)) (node (lf 319523) (lf 1859683) (lf 16912449582) (lf 319523)) (node (lf 2007229) (lf 136905574121688) (lf 2007229) (lf 2007229))) (node (node (lf 792713258540826760) (lf 1728707) (lf 3162451) (lf 792713258540826760)) (node (lf 12550660251) (lf 66526426882133) (lf 10201464856) (lf 12550660251)) (node (lf 3825541159) (lf 1908936) (lf 12483076154) (lf 3825541159)) (node (lf 35737953558569) (lf 139104597278908) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 1543626759) (lf 4094124059) (lf 3473695) (lf 1543626759)) (node (lf 47830836387863) (lf 1486229663507824650) (lf 3309929) (lf 47830836387863)) (node (lf 1318945) (lf 9150562459341049888920) (lf 10603749406) (lf 1318945)) (node (lf 35737416622121) (lf 7852679267) (lf 1597552) (lf 35737416622121))) (node (node (lf 1138699) (lf 68723839311917) (lf 3522863) (lf 1138699)) (node (lf 118209782145171) (lf 12470512450370236071954) (lf 3391869) (lf 118209782145171)) (node (lf 10805829785) (lf 16980353181) (lf 16912449571) (lf 10805829785)) (node (lf 16308920467) (lf 139104933028083) (lf 16912449637) (lf 16308920467))) (node (node (lf 3154255887) (lf 106115557171377) (lf 3547567) (lf 3154255887)) (node (lf 32437673631771) (lf 14832803989) (lf 136349106503696) (lf 32437673631771)) (node (lf 368681) (lf 860261) (lf 13087719478) (lf 368681)) (node (lf 30239992635415) (lf 1121530463204868280) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 3422740499) (lf 1679555) (lf 3359063) (lf 3422740499)) (node (lf 33537051025429) (lf 14564384981) (lf 86871887822876) (lf 33537051025429)) (node (lf 32438747504683) (lf 15906660523) (lf 136351925076026) (lf 32438747504683)) (node (lf 66524279136281) (lf 3195139) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 155659) (lf 12416639129) (lf 3350935) (lf 155659)) (node (lf 10403111059) (lf 1630279) (lf 3318163) (lf 10403111059)) (node (lf 1302559) (lf 14564384921) (lf 10469531676) (lf 1302559)) (node (lf 3288703019) (lf 15235375275) (lf 12885729344) (lf 3288703019))) (node (node (lf 13355786375) (lf 102816351084699) (lf 3227941) (lf 13355786375)) (node (lf 47830836371463) (lf 14832738507) (lf 3539313) (lf 47830836371463)) (node (lf 35736342749209) (lf 120960373571738) (lf 133051511095326) (lf 35736342749209)) (node (lf 62126769446957) (lf 63228563054643) (lf 16912449603) (lf 62126769446957))) (node (node (lf 5033517067) (lf 16980091067) (lf 3473719) (lf 5033517067)) (node (lf 6715326495144419672198) (lf 14430134419) (lf 86871082516496) (lf 6715326495144419672198)) (node (lf 10805813401) (lf 16980353181) (lf 1597486) (lf 10805813401)) (node (lf 1515699) (lf 16980582645) (lf 16241279088) (lf 1515699))) (node (node (lf 87420906365067) (lf 1597507) (lf 3244363) (lf 87420906365067)) (node (lf 102814874558603) (lf 1540278906820018198) (lf 100065759117336) (lf 102814874558603)) (node (lf 56628540153895) (lf 1612345848116068390) (lf 133053121708086) (lf 56628540153895)) (node (lf 101717107957911) (lf 2072701) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 1597575) (lf 136901614297241) (lf 3547567) (lf 1597575)) (node (lf 14161240211) (lf 1646665) (lf 3309923) (lf 14161240211)) (node (lf 1288047087694594062) (lf 16711885013) (lf 10469900316) (lf 1288047087694594062)) (node (lf 1360113478899417102) (lf 68727060930605) (lf 136352327729216) (lf 1360113478899417102))) (node (node (lf 13355901063) (lf 846779546229620890) (lf 3162407) (lf 13355901063)) (node (lf 87421443301511) (lf 1062970472097464460) (lf 3424633) (lf 87421443301511)) (node (lf 35736342732817) (lf 1810525) (lf 12214255651) (lf 35736342732817)) (node (lf 1466419) (lf 134156727894194) (lf 14362214486) (lf 1466419))) (node (node (lf 13624369291) (lf 16980091037) (lf 3350935) (lf 13624369291)) (node (lf 84628054252200188107210772) (lf 5973385299) (lf 105562780467216) (lf 84628054252200188107210772)) (node (lf 10805780625) (lf 1802400) (lf 917550) (lf 10805780625)) (node (lf 1515669) (lf 1693419988130267192) (lf 138554706460786) (lf 1515669))) (node (node (lf 82208726765350394861289480) (lf 811075) (lf 3457359) (lf 82208726765350394861289480)) (node (lf 10671579283) (lf 118761685827734) (lf 13087473688) (lf 10671579283)) (node (lf 88859811120682653817520134) (lf 66527500754985) (lf 12482797626) (lf 88859811120682653817520134)) (node (lf 101167352037526) (lf 139104127525053) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 106662426919046) (lf 1531963) (lf 3244315) (lf 106662426919046)) (node (lf 1237015) (lf 15638143177) (lf 3457383) (lf 1237015)) (node (lf 87971601793166) (lf 14564270233) (lf 100066161770526) (lf 87971601793166)) (node (lf 35737416622125) (lf 7584161841) (lf 835651) (lf 35737416622125))) (node (node (lf 84122371432583) (lf 68723839311931) (lf 3440943) (lf 84122371432583)) (node (lf 118209782161559) (lf 7583899665) (lf 3219847) (lf 118209782161559)) (node (lf 106113677910173) (lf 1810589) (lf 835619) (lf 106113677910173)) (node (lf 16308953267) (lf 2007157) (lf 835685) (lf 16308953267))) (node (node (lf 1171471) (lf 1441187618913452064) (lf 3473729) (lf 1171471)) (node (lf 1269787) (lf 14832836821) (lf 9664512016) (lf 1269787)) (node (lf 352291) (lf 13060808269526108487714) (lf 102266795671606) (lf 352291)) (node (lf 2007189) (lf 136905574121656) (lf 2007189) (lf 2007189))) (node (node (lf 1204243) (lf 1859779) (lf 3277139) (lf 1204243)) (node (lf 12550627475) (lf 48934106603545) (lf 133051108442136) (lf 12550627475)) (node (lf 3825606697) (lf 1941731) (lf 12483084346) (lf 3825606697)) (node (lf 35737953558553) (lf 139104060407996) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 2617368583) (lf 3959840811) (lf 3490079) (lf 2617368583)) (node (lf 47832447000599) (lf 1679563) (lf 3285391) (lf 47832447000599)) (node (lf 18144022470681) (lf 14832787611) (lf 13087522846) (lf 18144022470681)) (node (lf 62125695688745) (lf 7852679251) (lf 16241279043) (lf 62125695688745))) (node (node (lf 1812062219) (lf 68723839311901) (lf 3277107) (lf 1812062219)) (node (lf 100615985488007) (lf 14430150867) (lf 3416479) (lf 100615985488007)) (node (lf 106113677910161) (lf 16980353237) (lf 12214255662) (lf 106113677910161)) (node (lf 102816619585683) (lf 16712114419) (lf 917606) (lf 102816619585683))) (node (node (lf 2080497675) (lf 106115490054320) (lf 3178821) (lf 2080497675)) (node (lf 10404224881745549475850) (lf 1761367) (lf 138548129792016) (lf 10404224881745549475850)) (node (lf 1315106069726691362) (lf 893029) (lf 117659958689846) (lf 1315106069726691362)) (node (lf 1396146674501828646) (lf 1024115) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 5570224147) (lf 1679561) (lf 3424599) (lf 5570224147)) (node (lf 121506840682651) (lf 136903762043093) (lf 10469359644) (lf 121506840682651)) (node (lf 32438747488267) (lf 15906463915) (lf 138550948364346) (lf 32438747488267)) (node (lf 66524816023577) (lf 3227907) (lf 66524816023577) (lf 66524816023577))))) (node (node (node (node (lf 9518817198302440800262) (lf 16711622839) (lf 3449251) (lf 9518817198302440800262)) (node (lf 12013723795) (lf 6912925767) (lf 3514795) (lf 12013723795)) (node (lf 17044242358287) (lf 136903762043081) (lf 13087506460) (lf 17044242358287)) (node (lf 4094009387) (lf 129757540335786) (lf 12885737536) (lf 4094009387))) (node (node (lf 10134610055) (lf 103366643826858) (lf 3260709) (lf 10134610055)) (node (lf 47832447049751) (lf 15906480331) (lf 3309941) (lf 47832447049751)) (node (lf 35736342749201) (lf 14765670554) (lf 136350046027806) (lf 35736342749201)) (node (lf 62126769446953) (lf 134706483716307) (lf 16913031292) (lf 62126769446953))) (node (node (lf 11476787339) (lf 139100906021021) (lf 3506487) (lf 11476787339)) (node (lf 7895918115861830975622) (lf 133605092909203) (lf 9664053264) (lf 7895918115861830975622)) (node (lf 10805813393) (lf 14832836769) (lf 14362001454) (lf 10805813393)) (node (lf 1548467) (lf 2039929) (lf 16643981424) (lf 1548467))) (node (node (lf 87420906365063) (lf 581699) (lf 3342667) (lf 87420906365063)) (node (lf 10537361547) (lf 118761685926086) (lf 102264782405656) (lf 10537361547)) (node (lf 30239724199943) (lf 1612345298024710182) (lf 136351656640566) (lf 30239724199943)) (node (lf 100617327796375) (lf 8389566525) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 1204363) (lf 12953526425) (lf 3211529) (lf 1204363)) (node (lf 14161436819) (lf 7047159881) (lf 3342691) (lf 14161436819)) (node (lf 1288047087694561294) (lf 14564368537) (lf 133051376877596) (lf 1288047087694561294)) (node (lf 1360113478899384334) (lf 16980484301) (lf 138551351017536) (lf 1360113478899384334))) (node (node (lf 13356032135) (lf 102816283967642) (lf 3162411) (lf 13356032135)) (node (lf 100615985504407) (lf 183623408467982) (lf 3449251) (lf 100615985504407)) (node (lf 35736342700049) (lf 1810645) (lf 12482723875) (lf 35736342700049)) (node (lf 32439284424723) (lf 134156727763122) (lf 133055269191766) (lf 32439284424723))) (node (node (lf 13624500363) (lf 1581121) (lf 3375425) (lf 13624500363)) (node (lf 84628054252200188107210760) (lf 14564368595) (lf 9664225296) (lf 84628054252200188107210760)) (node (lf 12953329817) (lf 1769632) (lf 16241279022) (lf 12953329817)) (node (lf 2007225) (lf 1693419988130136120) (lf 138555109113976) (lf 2007225))) (node (node (lf 97317584773263) (lf 1630403) (lf 3490127) (lf 97317584773263)) (node (lf 102815008776331) (lf 118211594469526) (lf 117657945423896) (lf 102815008776331)) (node (lf 1491111) (lf 108807751488355205353373736) (lf 13087752250) (lf 1491111)) (node (lf 100617260679318) (lf 139104597410012) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1105927) (lf 4094124083) (lf 3359007) (lf 1105927)) (node (lf 17044108140563) (lf 1044953874296258696) (lf 3506535) (lf 17044108140563)) (node (lf 87971601760398) (lf 16711884953) (lf 102265185058846) (lf 87971601760398)) (node (lf 26941189365777) (lf 1657386792527921200) (lf 1597542) (lf 26941189365777))) (node (node (lf 110510650499207) (lf 68723570860061) (lf 3457327) (lf 110510650499207)) (node (lf 100615985488019) (lf 1728595) (lf 3277179) (lf 100615985488019)) (node (lf 10805829789) (lf 16980353237) (lf 917539) (lf 10805829789)) (node (lf 12550824083) (lf 68727597867093) (lf 917605) (lf 12550824083))) (node (node (lf 25840603766799) (lf 1441187618913386528) (lf 3506497) (lf 25840603766799)) (node (lf 17044376608787) (lf 16443449557) (lf 9664593936) (lf 17044376608787)) (node (lf 417827) (lf 16242204866) (lf 105565330604086) (lf 417827)) (node (lf 1098981675520901268) (lf 136905573990584) (lf 1098981675520901268) (lf 1098981675520901268))) (node (node (lf 1812111379) (lf 11953940565911115726914) (lf 3293523) (lf 1812111379)) (node (lf 12550627467) (lf 66526426882121) (lf 136349643374616) (lf 12550627467)) (node (lf 7046897705) (lf 1941707) (lf 12483166266) (lf 7046897705)) (node (lf 66524816023607) (lf 3162371) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 2617434119) (lf 3959775259) (lf 3522847) (lf 2617434119)) (node (lf 30238650327059) (lf 13758980235) (lf 3375473) (lf 30238650327059)) (node (lf 18144022470673) (lf 14832722075) (lf 117658348077086) (lf 18144022470673)) (node (lf 35737416622097) (lf 7852679219) (lf 16241942642) (lf 35737416622097))) (node (node (lf 2885804043) (lf 12953559227) (lf 3309875) (lf 2885804043)) (node (lf 118208171532423) (lf 133605092925651) (lf 3383707) (lf 118208171532423)) (node (lf 10805829777) (lf 14832803997) (lf 12482723886) (lf 10805829777)) (node (lf 133603213631667) (lf 139104664576213) (lf 16241279078) (lf 133603213631667))) (node (node (lf 25840603750407) (lf 106115490054304) (lf 3260741) (lf 25840603750407)) (node (lf 102815008792731) (lf 1540279456911474758) (lf 85772107743256) (lf 102815008792731)) (node (lf 1368103) (lf 958565) (lf 12214640694) (lf 1368103)) (node (lf 1396146674501828630) (lf 1024059) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 3422773267) (lf 1745097) (lf 3473751) (lf 3422773267)) (node (lf 103914386186381) (lf 119311441764505) (lf 100066027552796) (lf 103914386186381)) (node (lf 10994520700901422022666) (lf 1859787) (lf 12885450816) (lf 10994520700901422022666)) (node (lf 66524279021593) (lf 3285391) (lf 66524279021593) (lf 66524279021593))))) (node (node (node (node (lf 1138823) (lf 106115288719513) (lf 3482023) (lf 1138823)) (node (lf 14161207443) (lf 118210990497927) (lf 3162467) (lf 14161207443)) (node (lf 10551681742394114621454) (lf 119311441666201) (lf 117658213859356) (lf 10551681742394114621454)) (node (lf 3020251149) (lf 1941613) (lf 12885819456) (lf 3020251149))) (node (node (lf 13355835527) (lf 103366643826842) (lf 3309861) (lf 13355835527)) (node (lf 87421443301523) (lf 15906611405) (lf 3252619) (lf 87421443301523)) (node (lf 18143888220177) (lf 14765605018) (lf 138549069316126) (lf 18143888220177)) (node (lf 62126769446929) (lf 134706483585203) (lf 14362124374) (lf 62126769446929))) (node (node (lf 13624270987) (lf 16980123837) (lf 3522871) (lf 13624270987)) (node (lf 7896026202252887867526) (lf 16309182611) (lf 100065222246416) (lf 7896026202252887867526)) (node (lf 12953329821) (lf 1802456) (lf 827438) (lf 12953329821)) (node (lf 2007219) (lf 66527500640313) (lf 16912449648) (lf 2007219))) (node (node (lf 79174434898054) (lf 614467) (lf 3359055) (lf 79174434898054)) (node (lf 12550643867) (lf 972895731106496662) (lf 105563317338136) (lf 12550643867)) (node (lf 56628540203047) (lf 1908841) (lf 138550679928886) (lf 56628540203047)) (node (lf 101167352135846) (lf 14020088509751603462204) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 1597579) (lf 16711688377) (lf 3457297) (lf 1597579)) (node (lf 7748434236364146507923) (lf 14564270279) (lf 3359079) (lf 7748434236364146507923)) (node (lf 1288046537603203086) (lf 136903762026649) (lf 138548935098396) (lf 1288046537603203086)) (node (lf 1360112928808026126) (lf 16913375436) (lf 14362001475) (lf 1360112928808026126))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 3244331) (lf 7305658333200028598407)) (node (lf 118208171548823) (lf 925773) (lf 3539321) (lf 118208171548823)) (node (lf 88521357631641) (lf 1810637) (lf 12885426211) (lf 88521357631641)) (node (lf 11289920815357025861650) (lf 1099011914909499570) (lf 136353804124246) (lf 11289920815357025861650))) (node (node (lf 112159850864778) (lf 35738222010417) (lf 3408193) (lf 112159850864778)) (node (lf 7969714099905612644488) (lf 14832804051) (lf 13087408144) (lf 7969714099905612644488)) (node (lf 12953329809) (lf 14765719712) (lf 16643981358) (lf 12953329809)) (node (lf 1548437) (lf 1693419987324829752) (lf 1548437) (lf 1548437))) (node (node (lf 720655664502898824) (lf 1663171) (lf 3539279) (lf 720655664502898824)) (node (lf 10671579275) (lf 1777753) (lf 10201382936) (lf 10671579275)) (node (lf 1368198) (lf 2031849) (lf 117660227125306) (lf 1368198)) (node (lf 1515577) (lf 139104597409980) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1006706695) (lf 4094124075) (lf 3440927) (lf 1006706695)) (node (lf 30238650343447) (lf 1663051) (lf 3539303) (lf 30238650343447)) (node (lf 87421510402190) (lf 136903761928345) (lf 105563719991326) (lf 87421510402190)) (node (lf 62125695688749) (lf 1990771) (lf 917571) (lf 62125695688749))) (node (node (lf 110511187435657) (lf 35738221912093) (lf 3506479) (lf 110511187435657)) (node (lf 118208171532435) (lf 63227757748243) (lf 3342715) (lf 118208171532435)) (node (lf 88521357598865) (lf 16980353229) (lf 16241279011) (lf 88521357598865)) (node (lf 16308986035) (lf 13724936101522781798484) (lf 16241279077) (lf 16308986035))) (node (node (lf 2080514063) (lf 1441187618644951072) (lf 3522881) (lf 2080514063)) (node (lf 17044376608779) (lf 16443482325) (lf 133050571571216) (lf 17044376608779)) (node (lf 811043) (lf 827491) (lf 12214362166) (lf 811043)) (node (lf 1499191) (lf 136904768684216) (lf 1499191) (lf 1499191))) (node (node (lf 1812127763) (lf 1646787) (lf 3342675) (lf 1812127763)) (node (lf 6862900449933387776138) (lf 66526426882073) (lf 138548666662936) (lf 6862900449933387776138)) (node (lf 1400875) (lf 1941675) (lf 133053390143546) (lf 1400875)) (node (lf 31339772715033) (lf 3187075) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 4764917767) (lf 103916399648939) (lf 3178789) (lf 4764917767)) (node (lf 47830836371475) (lf 1663115) (lf 3457393) (lf 47830836371475)) (node (lf 35736342749213) (lf 14161633435) (lf 10604036126) (lf 35736342749213)) (node (lf 62126769446959) (lf 7718330419) (lf 16643981379) (lf 62126769446959))) (node (node (lf 2885902347) (lf 106115557187741) (lf 3359031) (lf 2885902347)) (node (lf 118209782210711) (lf 16309199059) (lf 83572547584016) (lf 118209782210711)) (node (lf 12953329823) (lf 16980353229) (lf 12885426222) (lf 12953329823)) (node (lf 133602945163411) (lf 16980549875) (lf 16643981414) (lf 133602945163411))) (node (node (lf 2080497671) (lf 106115489988768) (lf 3293509) (lf 2080497671)) (node (lf 10671595675) (lf 1540279456911474710) (lf 86871619387416) (lf 10671595675)) (node (lf 30239724216359) (lf 1612345848116297798) (lf 12214648886) (lf 30239724216359)) (node (lf 1396146674501730326) (lf 942139) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 5570453523) (lf 1745101) (lf 3490135) (lf 5570453523)) (node (lf 8117414157133615939732) (lf 14564384969) (lf 102265050841116) (lf 8117414157133615939732)) (node (lf 12550758539) (lf 1859755) (lf 13087801408) (lf 12550758539)) (node (lf 11511308765289750265880) (lf 3293443) (lf 11511308765289750265880) (lf 11511308765289750265880))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14fa2e7c2c105c9 0x132a2e8c1a1034e 0x17462e884c5033e 0x123a2e9c0550315) (w 0x12f420a448f897a 0x4242eac44d082b 0x176625684328baf 0x115a2edc4bd0899)) (q (w 0x12b420b44578816 0x102422a45dd8922 0x12aa22ac41b04ae 0x178622885df895a) (w 0xc1c14045e38796 0x179e25e84308bcb 0x12a22f4c3690791 0x12ac1e645eb897a))) (q (q (w 0x123c25444ab880a 0x117c24184268bdb 0x124a213c27502b6 0x176c21845ef880e) (w 0x176e2f5843e8863 0x62220ec40b0839 0x67c12b45eb82ce 0x10d425084188be3)) (q (w 0x17d6118850a8be7 0x4a2fbc0b105d5 0x7d40ed45f98382 0x17f62f9810a8bf7) (w 0xd2a2ffc3310b19 0x180e1988601829a 0x181612a85d50219 0x442303c3130699)))) (q (q (q (w 0x16440094609815e 0x11ae250846a8c17 0x1102236c48508d9 0x16940094405880a) (w 0x183e2bf80128c1b 0xa02308c56d0025 0x179219dc33f0676 0xcc41a542fd85fa)) (q (w 0x10d62038434867f 0x3da2f2c453031a 0xc82309c00f0022 0x10fa30ac26f04e2) (w 0x17841e6443f897a 0x186621f844c8c2f 0x1024222461b83be 0x187e20d81df0c3b))) (q (q (w 0x105c310c4ad08f5 0x11e2312c2e10c47 0x101420b4627897a 0x106c30e81e08c53) (w 0x18ae2ac80128c3b 0x16ba205c40b0871 0x10e62c0855b03ea 0x106a25cc4bb0971)) (q (w 0xc241ea44098812 0x112425984208613 0x3b4009441b82b6 0x6bc1fe843a8843) (w 0x116c13a43fd884a 0x56c20184288877 0x3a405381108807 0x11261dc83d48853))))) (q (q (q (q (w 0x89a210c5910841 0x3c408b44bb8482 0x18be16182e88c5b 0x18c6136827105d9) (w 0x442319c5e504a9 0x12f4233463581d6 0x41e314810688cf 0x11f231bc46b0831)) (q (w 0x176422046398bde 0xc540e883d48883 0x81e103814d04ba 0x15142ecc6250219) (w 0x6f428a463b8a22 0x149c1ed83dd0a46 0x8cc118850e8c7b 0x15cc11885088467))) (q (q (w 0x13ec11d85508c7f 0x190e1b483628c83 0x7fa322c4550219 0x18c400941ff8836) (w 0x6342f9810c8837 0x147c06c85088c8f 0x101c24f46498ae6 0x192e0ce8256893f)) (q (w 0x442326c2b50651 0x9c4173412f825e 0x6ac112464f84da 0x724113465182ee) (w 0x12c41fa46538386 0x56c002841f0cab 0x62c21882548caf 0xfdc1fa80048cb3)))) (q (q (q (w 0x77c2ed83ce87eb 0x7cc0fa84f487ef 0x196e07883248bb7 0xd9232ec1f90799) (w 0x101c221465f82ce 0x95c30c85fa880f 0x19861d983ec8887 0x198e1d9822f07e1)) (q (w 0xc82332c1f50a2d 0xb0c19446678676 0x18640ee466981e6 0x41c0ee466b84a6) (w 0x1982083c1f9012e 0x7441f64661870e 0x101c249466d87e6 0x9bc1388328880f))) (q (q (w 0x11c6258847084df 0x442230c4b108c1 0xcc41a3466f827e 0x152c0ce84d48ce3) (w 0x19ca33ac19f0ce7 0x7e42c546738ba2 0xb3416783468cef 0xca233dc2810cf3)) (q (w 0x12b4248467d8582 0x19fe19783468923 0xd1a340c32f0501 0x1402341c2f9065a) (w 0xb41764235846a 0xb4c14046858052 0x1a2615884ca8d0f 0xbfc140468b8b0e)))))) (q (q (q (q (q (w 0x1a3e174868d85f2 0x622348c1350695 0xc4414046938882 0xf440e683d68d2b) (w 0x1a6619686808d2f 0x77a34dc2f70799 0xf42203c363080e 0x10d40c5469d86e2)) (q (w 0x1a860b781ec8d3f 0x772351c4eb0025 0x72412f46a5880a 0x1aa60d486a784c2) (w 0x9d4002865508b5 0x70c0e2825c88b7 0x1aae0d686568cab 0x8b2356c1bd03d9))) (q (q (w 0x7cc27046af837a 0x4f408946b18a76 0xb0417446b380c6 0xcdc14d83268d6b) (w 0x17de17e85f68d6f 0xc9235cc1390851 0xcc41f846bb8666 0xbb414782e88d7b)) (q (w 0x1b0602a84c68d7f 0xff40ad46c38a76 0x170a362c39d07fb 0xb7a363c3df0582) (w 0xc92364c1090c46 0x422151c3290546 0x6f41d846cb8132 0x1b3e0a7834a8d9b)))) (q (q (q (w 0x1b460ee86290219 0x89a369c23b04a5 0xe0c11646d581e2 0x1b6607883290daf) (w 0x1b6e189830d0501 0x89234ac30b0d29 0x137236ec1c703a2 0x45236fc4bf023a)) (q (w 0x37c08946e1826e 0xf6c160854c8dc7 0x1b9e31481dc8dcb 0x70c1ea46e98212) (w 0xb7c311810c8dd7 0x189631281088c47 0x1542376c17f0d5d 0x92412e46ef87ba))) (q (q (w 0x1bce0fd853e8de3 0xda41af85ed079d 0xea22f6c5490a96 0x121423f46f586e6) (w 0x12160a5834c88ff 0xba2223c459088d 0x1bd237bc2e50056 0x1bd61ba832105ae)) (q (w 0xd2a37cc14d04b9 0xbbc1a346fb8232 0x1bdc14482e48dfb 0x1c06180869c8dff) (w 0x5ba381c301068d 0x1c160f381e90052 0xa0415382a50641 0x42237ac5430dea))))) (q (q (q (q (w 0xa9c1a34707814a 0x1c2615e83010502 0x1b2c29e80f10a21 0x105c19380d307ba) (w 0xb74270847b095a 0xd1c08c82ef062a 0xe3415385510696 0x1c2e1ba8545056a)) (q (w 0xa0434a82d10d39 0x1514142870a8e1b 0x150c37a87090e1a 0x1b942a847098a92) (w 0x1c2e15884c48dcb 0xd1c37283190296 0xe3413f86f50696 0x52c2704319854e))) (q (q (w 0x1c2418c854a8dcb 0xc642a1867a8633 0xda41af43198dea 0x1bd61dc83ec8cf7) (w 0x1c2614d832f0641 0x1c3e170809909c1 0x138222fc45f04e9 0x71c1d8471183f6)) (q (w 0x1c2414047138752 0x4a412947158a86 0x7141f7471783f6 0x1c6e07a83288e33) (w 0xd1a38ec0a503b9 0xb5e38a82d705aa 0x1c541be832d0641 0x152a16bc2d70752)))) (q (q (q (w 0x89a38ac5490cf6 0xcec1f6471f847e 0x1c8e14d82808e43 0x150c340867905ad) (w 0x11f437e82dc8e4b 0xa1438a84930942 0xad439282c10a8a 0x124e16b83510a92)) (q (w 0x13ec04c811b0211 0x14f407880e70a22 0xc9c069872587ba 0x11ec2568417065e) (w 0x1514270828505ba 0x1c0438682ef062a 0x1544249854f0d3a 0x150c1d2837d0e42))) (q (q (w 0x152416b82b50632 0x124e02b810a874b 0x14f2380c1f304ad 0xe9c11187210dde) (w 0xa40f346ef8a86 0x1c94270470d83d2 0x153c1dc83150aa2 0x12b425484170bd2)) (q (w 0xb7423c847b097a 0xeac1d9867f05de 0xe1419380d30dde 0xa04142829b065e) (w 0x150c16082bf0a8a 0x152416b82b50632 0xf5215fc3a50a96 0x9cc1aa43198412))))))) (q (q (q (q (q (q (w 0xb2613882c886ab 0x19ca144c26d0511 0xd741db43a5849a 0xa661338298876f) (w 0xdb20bec15302f9 0x5540d7436d86b2 0xae613482b8835f 0xd4a0b5c15102d5)) (q (w 0xcf41a3435382ae 0xd761ae86c488f3 0x121ffc3ff0009 0xfe400244018802) (w 0x161fd800487f3 0x56a1fdc41f02b5 0x10940ad441f8846 0x9d622e827482b7))) (q (q (w 0xf82211c4b507c1 0x128420743e1896e 0x104622c8410881f 0x10aa212c4b1090d) (w 0x12c4216442b8962 0xfe625983f8885b 0x107a002c4a70009 0x126c244441f894e)) (q (w 0x56e24d815a88b3 0x11d213ac49b04e9 0x120c1ff445d8906 0x117e241845e87ff) (w 0xd4a200c44b0801 0x4a1a9c35704d6 0x98c009435784e6 0x11d628d80128897)))) (q (q (q (w 0x4a23dc5950025 0x166400944838b3a 0x12262828012890f 0xd7224dc5a10025) (w 0x18e41af435d82aa 0xbd4178845e8943 0x93e12783ca894f 0x31a256c1fb04ad)) (q (w 0xffc21e40c7804a 0xab431b810a8963 0x174432082548967 0x12de09e870a896b) (w 0x123225ec14f0e15 0x5141a545a18802 0x17841e746398682 0x1442339c2570bc3))) (q (q (w 0x4a409184fb01be 0x34c15a83248cff 0x26436446c585be 0x150c19682808ddf) (w 0x1c2e25e853e865b 0xd1a392c5d504a5 0xb441f84727865a 0x117e22f849885a3)) (q (w 0xbdc04c81210c45 0x94c33183cc8933 0x120431384570952 0x1cae03281148e53) (w 0x1bbc20b839b0955 0x15c24c46ef8d96 0x53409f84e10a22 0x3c41ef853c8933))))) (q (q (q (q (w 0x7ec33f86ef0a22 0x152c192870b01a6 0x151427082ef0696 0x1c9c17c82cd061a) (w 0x153c19685430502 0x452196c2bf0a9a 0xe24213467f8126 0xa5c19043898716)) (q (w 0xc2c393438b856a 0xcb62a18281065a 0x14fc2e884ad09c1 0x51408c81470286) (w 0xb8403d82b8884f 0xa2c13a407b85ba 0x1ec15a847305ae 0x15342a0854705ba))) (q (q (w 0x9d6123825c80f7 0xc9a239c0e50cf9 0x1c2e07a84ad853e 0xfba393c2410451) (w 0x714114472d848e 0xb22398c22d0e5f 0x1c24399c3270116 0x1cd613f832f0536)) (q (w 0x1c3a39bc08903d1 0xb72387c2ef0626 0xad416e4739850a 0x12d625a853e8e77) (w 0x1c5e27d86410e2d 0x13ec29f812b0969 0x1c5c37244b5898a 0x109e213853f096a)))) (q (q (q (w 0x138425784570e2d 0x1c441778313079e 0x15241b4834d0626 0xafc2a7834b0666) (w 0x1cea25ac53f0a96 0xd4425487130c4e 0x15241b485ed079e 0x15322f6c54f0a96)) (q (w 0x12d62a883db096a 0x7bc372c23d04b9 0xa141a682ef0bda 0x14f42a284b50a92) (w 0x15441ed854d07ba 0x1ec1da85e8896b 0xd4c24582af094e 0x177c2a482850e2a))) (q (q (w 0x11342288627091e 0x153c2a08547084e 0x152c2a883db0a8a 0x152c25a84bd096a) (w 0x122e17f834c80f7 0x129e2a883db0a99 0x1ec253848b057d 0xd441418714896b)) (q (w 0x153c160871305ca 0x109c226848f097b 0xafc17f84b50a96 0x109e03d854f094e) (w 0x43420b84910979 0x15c16082e90126 0x4fc0a78511098a 0xafc17f84b50232)))))) (q (q (q (q (q (w 0x1ee03d8427094e 0xe343364427867e 0xcb6196807b094f 0x12d604c86c50ddd) (w 0x1ca425a84b70a21 0x1ec08c853f03f6 0xbbc196831309c2 0x15342a78427068e)) (q (w 0x1b741bd8320896b 0x131435e8499056a 0x14f425a814f0482 0x1ec336854b07be) (w 0x1514213854f0a9a 0x126417f83468933 0xcb603d8331065a 0x94a24cc1bd03cd))) (q (q (w 0x53c37944b58cc6 0x15c25484c5079e 0xa14387863b0c4e 0x144404c811906d2) (w 0x109c2a582ef096e 0x138417f85450a9e 0xcb415f83470626 0x1ee03d83310a92)) (q (w 0x8a2196c28705d5 0x27c17143eb87d6 0xbec140409f856e 0x1240c042b7860a) (w 0xc5c18782808303 0xc3e399832085f7 0xc5e1f9838d0501 0x109e1e1820507a5)))) (q (q (q (w 0x12a61e1824307e1 0xe341f982210709 0xd54110c29b0d6e 0xf6c3388550896f) (w 0xc0439a44bd8a9a 0x1ec2a184bd0d2a 0xb5c14882e4897b 0x25c08442d78582)) (q (w 0x153e0de82268a87 0x17b61dd81b70759 0xfba31dc2850a91 0x6f438246638392) (w 0x6c179845a8d8b 0xb841b1803b01aa 0x189c24786cb021a 0x1ac222dc099082a))) (q (q (w 0x113436981ef0d8a 0x14fc28884e108b6 0x13140a7813d0296 0xa1427d82af0562) (w 0xd1c2a281190666 0xf7429e82d7069a 0x15042a383670a92 0xafc188828b0a52)) (q (w 0xb5e2a8807b097a 0xd4c01d80d50b41 0xd7c08681090036 0xba4141809306c6) (w 0xd7e1cb82c10b9e 0xd7c2a2863b08b5 0x123c25c83e70722 0x1b4c226844f082a))))) (q (q (q (q (w 0x1444270853f0c82 0x4f40a5814f09f6 0xd1c26281190666 0x152415782b1069a) (w 0xf441eb83b303de 0x14a42a0854705ae 0x12f415f83110516 0xb5e2a5855100f6)) (q (w 0xc4416b832b068d 0xb5e03d84bd057e 0x19c2195c42507f5 0x1ec25e82bf0622) (w 0xf0434e407b85ae 0x129c14042bf84fa 0x68c0d2840285af 0xdac0b183608347))) (q (q (w 0xd7e1208224834b 0xea21b5c0a50219 0x83412e43918582 0xf9e07a86ec8783) (w 0x100e0e681d104b9 0xc3a212c0b50221 0x113e34a8301065e 0xf5216bc33b05ad)) (q (w 0xac4263445b8786 0x12e60fd8564894f 0x154a25ec17f0459 0x10c40c544c587ba) (w 0xd0419e828089c3 0x13ee0788328867b 0x144616a82cd0751 0x1a02294c1c507e1)))) (q (q (q (w 0x2642ec42d385a6 0x37409a81128a7b 0x151e0db82248a7f 0x19ca2a4c1c1044d) (w 0xa022a5c19f06d2 0xf741db45a18526 0xede21e84a5035e 0x4a252c33b0649)) (q (w 0x8b22ecc085004a 0x186c12b41e583ca 0x18ee04280128c37 0xa2231ac0b70c69) (w 0xa2617682e9051e 0xb041d846418586 0x19ce16087128ce3 0x186a32bc1850cad))) (q (q (w 0x4ac12a461b83e6 0x8f411446818462 0x1ac605b81108d3b 0x1bbe27680b70d45) (w 0x1322379c0ef0225 0x67c380470f8342 0x1c4621881888e03 0x1c56149829105d5)) (q (w 0x1c5e226843f03b5 0xa6c19382a70709 0x3ac04381168e67 0x2ec05a860a8e77) (w 0xb2416783268e7b 0x2ec31d473f8e36 0xb223a0c1eb03ce 0xb4425242cf859e)))))))) (q (q (q (q (q (q (q (w 0xb46137827d066a 0xcd60e185a107a5 0xf4a2d0c38d0e31 0x9c419a47198386) (w 0xee41d583a90b42 0xee41d586eb0a22 0x144615884c8866b 0x168602c80610985)) (q (w 0x14f23a1c29306e1 0xcbc1934745850a 0x1d0c38c47478536 0x36428547198756) (w 0x19123a4c5750a42 0x1c64375474b812e 0xa1415646eb8756 0x18428b47198b76))) (q (q (w 0x1d3e078822c8e9b 0x45a3a8c2b10985 0x1602053c0a701d2 0x8923a9c585050a) (w 0x4dc39547558392 0x1d560e187548eaf 0xd323acc5110ae9 0xb14144475b8d1a)) (q (w 0x3a607486b08513 0x2fc03180650835 0x44c02282288837 0x1764113422981da) (w 0xeba2ecc2290226 0x1bdc06143af8636 0x1c5c12846b185d2 0x1d0e3a183d48ebb)))) (q (q (q (w 0x394193475f87a6 0x4641a640e5853e 0x1d8e28d86988ec3 0x67c3b2c3690729) (w 0x1da60a7834c8ecf 0x3da3b5c24104b5 0x90c1f7476d8096 0xf7c291476f8786)) (q (w 0x1dce07383248ee3 0x149a3bac24b07e1 0x1de628a877787ba 0x13920f3c20903cd) (w 0x138a3bdc57905ee 0x126a3bec56505ee 0xa023bfc6a305ee 0xc6c19782e50522))) (q (q (w 0xc8a148c3470d06 0xd3214ec32f053a 0x46c2a143238db6 0x1a0e1c683f28a87) (w 0xc8a3c0c3330695 0xbfc16947838682 0x1e1609e834a85a7 0xeda39ec0bf0e79)) (q (w 0x2ac3ab43b7873a 0x17de00585f68eaf 0x113a1c4c35b0711 0xcdc110444f8616) (w 0x12de19b84b68443 0x3de003800901ed 0x96a3c3c24704b5 0x1a5418c47898402))))) (q (q (q (q (w 0x1e2e14283628633 0x17023c6c48d06a5 0x53c3a8478f850a 0x1e4e15884d88f23) (w 0x1e562e083690b99 0x1cde05a87370849 0x1722099c1330de1 0x30a378c5bd06d2)) (q (w 0x20c11347978106 0x1e6e19883f28f33 0xe223cec3410d19 0xac426b42b38566) (w 0x136a3cfc5c30713 0x1a541a347a18562 0x1e963be855a8f47 0x10023d3c2c10ded))) (q (q (w 0xc9a3d4c0d701aa 0xa7c38d47ab81ce 0x1eb61aa83848e37 0x7aa3d7c1bd0449) (w 0xa40f4402b8056 0x7a23d8c1bd0932 0x1a1a014c0290362 0xba41768631051e)) (q (w 0x1ece05c81e88d0f 0xfda3dac36906c1 0xfde0fc82f70136 0x19f23dbc243044d) (w 0x1bba026c049009a 0x942377c2db017a 0x117c1b647b98bca 0x117e12083ee86db)))) (q (q (q (w 0x1eee052809709d9 0x15ba203c167080d 0x1ef627285150132 0x1eec27180990ab5) (w 0x1f060b386468f7f 0x1f0e2b281670b7d 0xb0415186870649 0x1f1603082ac8547)) (q (w 0x2940ef47c7850a 0x1f2e06c85428f93 0x94212fc13b04bd 0xe641b047118e22) (w 0x4423e6c3cb0733 0x67c12a47cf804a 0x7cc09182528fa3 0x1f5603086468fa7))) (q (q (w 0x174633a85d10b0d 0x1f5e27781230a3d 0x1f6613982710e25 0x6061c282210301) (w 0x42a3edc1390c0d 0x4fc08947dd80aa 0x1f8602a851c8fbf 0xc8a2ecc5d90221)) (q (w 0x134428387e38c72 0x164408c8125023e 0xd2a3f2c12309da 0x141c3f3c333028e) (w 0x2841fa47e981b2 0xfd615884d08143 0x1c823f5c3690b51 0x10542494721871a)))))) (q (q (q (q (q (w 0x10540854493889a 0xf2c33083948fdb 0x85435243cb86d2 0xd2a330c109082e) (w 0x1fbe1a186a58286 0x1fc62b783df0b59 0xfc21a7c143069d 0x83437c47f38772)) (q (w 0x1fd60e683f08df3 0x16c237ec6fd079d 0x43a3fbc56f07ba 0x2820ecc18f03b2) (w 0x10d40c7409d813a 0x5940af86aa8143 0x9720b2c17902f6 0x1e340d247f9841e))) (q (q (w 0x6960d686ab0802 0xd2c1a086950699 0x1aae0cf85aa835b 0x16aa349c6930bf5) (w 0x7e00f836306d2 0x151212fc25f09a1 0x7c0ef436380c2 0x5e421f848f034a)) (q (w 0x944388844d02f6 0x14c42d3858f0d56 0x1efc28e401f82ce 0xf7c00f85a882f3) (w 0x5ee0b385a8803f 0x1d720d2c5450ab6 0x1a4a00fc6ab003e 0x69400f8215042e)))) (q (q (q (w 0x1aac2ad85af0872 0x7e2a2856f0b02 0x85619a83730de9 0xcc41ef85ad003e) (w 0x62a00fc56f0fee 0x6843e582518be6 0x1344276850700aa 0x1a4e0a7814d028e)) (q (w 0x762388c7eb079d 0x12bc205841d06c6 0x1a4c1a482ef0e22 0xcc42a2855b0436) (w 0x7c3f485af0b56 0x41a0ecc56f0fee 0x53426884ed00aa 0x7641a58119029e))) (q (q (w 0x16bc19885450ab6 0x15bc3fb801f0fd2 0x147409f834a820f 0x156c2d781f9020e) (w 0x7c30184ed0662 0xe3434a41078fee 0x41c10786f50892 0xf7c2d68331003e)) (q (w 0x7e2b785910fee 0x1d7a083c1b30e09 0x73433141d9838e 0xa4e14983d486c7) (w 0xf5621383c30e85 0x7ec28387ef09d9 0x1aac12a82570462 0x81434a8448884f))))) (q (q (q (q (w 0x93c3b24603871a 0x52c276424f86d2 0xf2c26881fb0696 0x114c2ef849f0562) (w 0x16bc21385a908a2 0xcc42b785ab0a8a 0xd2a1e5c5810fee 0x1aac2a244278296)) (q (w 0x1bd21e5c5810796 0x16441ef85ad0c06 0xf2c198801f0ade 0x4f419f43cb8fee) (w 0x198e37d83ca8c07 0x13b2349c3db0b59 0x47c094851d0fb6 0x198c1a1833b0a0e))) (q (q (w 0xf2c2c085910fee 0x67402c818a8797 0x1aae0fa82528cc7 0x1f22258c4b1035d) (w 0x104c06d46298c52 0x18432240db800a 0x4342f9818e8827 0x1c461ed85c88deb)) (q (w 0x42a3a1c0550c8d 0x9a4171475d8baa 0x1f4258426984ca 0x1b9c383407d82aa) (w 0x15430244b1814a 0x1e36142865e8ebf 0x149a3afc19d0ebd 0x1c442e647cb87b6)))) (q (q (q (w 0x7cc04d866a8e23 0x1fa603085128fb7 0x12e62ed84b909c5 0x176e2ed867709cd) (w 0xb6c3df809b09bd 0x1fae1ed84f68cef 0x4323fdc3db09e5 0x1ffe04c87fd80c2)) (q (w 0x19623fdc7fb09ed 0x131a400c19d00b2 0x1c32401c4d903ea 0x8ec2e3470d8362) (w 0x11042fd48058a16 0x85c34f45fb831e 0x1fc1ae469f8832 0x113410e87ec86bb))) (q (q (w 0x42a10ec2550cb2 0x1a7e030869f0432 0x87634f80610439 0x1a7e0ae81ef03d5) (w 0x20123f6c1b10e09 0x194a402c2530be2 0x1a4c2d8480781ce 0x171c1ee85748d27)) (q (w 0x120c1ef86109013 0x202e005800f0022 0x1832406c3dd0991 0x44308880f87ba) (w 0x15da408c00b001e 0x59c3c5481387b6 0xd9614283648f17 0x78240ac1b7044d))))))) (q (q (q (q (q (q (w 0x15a240bc2250356 0xf742b4481987be 0x207606c810a9037 0x173240fc20d04e9) (w 0xf02410c57907ba 0x18428a43c1847a 0x1c3e38785749047 0x28620c81670141)) (q (w 0x20961ef83dd0b95 0x204e41288130af5 0x20961ee87a10b8d 0x43a1e0c1490781) (w 0x18406c818d0be6 0x209e14285ba8be7 0x972414c7910a41 0xf7c279482b8402))) (q (q (w 0x206c2c6482d89ca 0x20be1ee858c9037 0x1b32418c2090d89 0x804362437f86fe) (w 0x20ce03087448d9b 0xeb23f6c2090fd9 0xf6c2e14835839a 0xf6c2d848378b8e)) (q (w 0x1b1e36385749073 0x13da41dc3df0b91 0x15e241ec4e507ba 0x1dc428a483b9076) (w 0x1c2c167871a8ee3 0x17f62fe818a907f 0x1caa379c0630de5 0x2fc08a48418176)))) (q (q (q (w 0x3ac212441b8836 0x210e02c84d6884b 0x19da377c0af0ddd 0x2143cc467783ae) (w 0x20fe006883e8f33 0x1f8a0aac15502c9 0x4943af41418282 0x1d7e41f881282cb)) (q (w 0x1cfa0c0c38d0301 0x2d4009473f808e 0x6a43c440b58176 0x80413a47e3848e) (w 0xed40fe82b284eb 0x7f61e483cf072a 0x14f2159c00d0e7d 0x149c27b878f0b42))) (q (q (w 0x1bc40fe43cf87b6 0x105c20c85df093e 0x1540d08099021a 0x135c29b84f30b86) (w 0xf3c291859b0b96 0x1fea0fec7110d26 0x1c440fe869305ee 0x4fc08c814f029a)) (q (w 0xf3e073871e83fb 0x147a349c2010e09 0x18f434946f1850a 0x1a4e17b84be8c7b) (w 0x1b34382c2850ae5 0x1884170878f07ba 0x1c462d0810d082e 0x13dc1ee86cd0f79))))) (q (q (q (q (w 0xbdc27b471f8132 0x1b343bd83dd0b9a 0x53431e871f0e22 0x46409f81fd029e) (w 0xf74366856e8c7b 0x1f8c0fe863d0b62 0xf7c26441fd829e 0xac4278456f89ae)) (q (w 0x1fb40fe463d897e 0x53c3f146cd9026 0x209428846cd8d9a 0xca414b87190e23) (w 0x3dc3a38319074e 0x7ac0df80c50016 0x824323815d03ce 0x10642358831028e))) (q (q (w 0x464103871f021a 0x4fc0a781fd0b42 0x136c0d085c6818b 0x1fda07bc70f07ba) (w 0x53c41480f7018a 0x7f409f86cd1062 0x1a5413883a8818b 0xd141f6838d06e6)) (q (w 0x1b3406284490772 0x1b92062c1fd0412 0x48426040f78402 0x79e36f84de837f) (w 0x7f6293811b0a1d 0x81e290811b0a15 0x169207bc0c501ed 0x3dc409420987b6)))) (q (q (q (w 0xc66197832281ef 0x46c0df4323884e 0x9d407b41bf83ce 0xac425f40f7818a) (w 0xe9e062882a868b 0x41a134c2690b1d 0x3de1d380f704b2 0x31407b820104c1)) (q (w 0x3de0dd8012818b 0x14f2062c0c500f5 0x46c28f425980ae 0x81c27842618a12) (w 0xe241ed87a0840f 0xe9e1ed85c68713 0x20da1d4c3db0b99 0x804372814f0712))) (q (q (w 0x16ec0d084d28713 0x1ecc1f3801287db 0x6f43ec82010f62 0x134a100c0c50712) (w 0x80440943898562 0x1a3a083c1070403 0xb0441a870903c6 0x1a3437f41e38fb2)) (q (w 0x41a347c2c10e12 0x31610080c503c6 0x1432083c2c10641 0x6a20f1c4f30236) (w 0x9d43c48201829e 0x3160628247018a 0x79c27c81270985 0xf7c2b941bf837e)))))) (q (q (q (q (q (w 0x91e1ef857483cf 0x18ba13ac3df0af1 0x7ec2a5462f8172 0x11ec30784870d46) (w 0x5be0b786ac88f7 0x1b360bb822f0cb1 0x13e236fc22d044e 0x121a071c0ed01c6)) (q (w 0xeb237fc0f501e6 0xce419242bd857a 0x14a60e385288e3f 0x1c163c783dd0e09) (w 0x1cfe044808b0761 0xcfa3c4c0610ef1 0x9ec39047b18232 0xaf61de82bc8e43))) (q (q (w 0x9b6138826d05c9 0xa9613f82a5061d 0x17921dec0b90c81 0xe522f2c5f1033e) (w 0x19dc0bc4641833e 0x19de253856082f3 0x12fa3d9c0f10bb1 0x2f439547e38256)) (q (w 0x1fb617c82d68e57 0x1fde094812d0981 0x13c23f1c7e309b9 0x16ea412c4d5025a) (w 0x12b2414c4d30562 0x14403744ad81de 0x20ae07686b280df 0x33e06781cb01a1)))) (q (q (q (w 0x1552068c7f70fc5 0x1f042aa41cb8bb6 0x1f8e28b874d0b0a 0x9e013802505d5) (w 0x20c6092811f0981 0x145a41ac7510a41 0x20de28084e70236 0x18ea41fc12309b9)) (q (w 0x48c2bf4845817a 0x1f4c04b85d6908f 0x21260a2834c8fa7 0x17da41fc11f107d) (w 0x187c084484b850e 0xcb6060832c909b 0x161a427c2ff0675 0x12e412b45f58bea))) (q (q (w 0x1a8c41584be90a3 0x1fda429c1290256 0x137424480e30d66 0x13e2071c10310a6) (w 0x3423fbc4df0252 0x38c05e811500ca 0x20fc3fb40e381d2 0xc0c1a647f7906e)) (q (w 0x143c08f858c906f 0x134c0b384c6907f 0x1ee625c87b890a7 0x158242ac0970ff9) (w 0x67c42bc5bb02ce 0x187e30f87fc90b3 0x187a42dc13d0699 0x4ac261485d812e))))) (q (q (q (q (w 0x2bc370485f89f2 0x21860b3885c8dc3 0x218e04b81f90c3d 0x1262a780490f5d) (w 0x1c922eac5d50fa1 0x20c442f472583f6 0x1efc0bc85128f5f 0x128625082dc82f3)) (q (w 0x9ba015c02d0055 0x1f042d448318c26 0x134242fc51d0ab6 0x1d7434047e18fc2) (w 0x1c541b8468181b2 0x946128810c86e3 0x5c432b486580aa 0x62c03b803f003a))) (q (q (w 0x102c086810b031a 0xfc2004657883a 0x6340c58077003a 0x10542f387fd0216) (w 0x4c4088403f80c2 0x195c12a40dd81ba 0x4220c5c45704ae 0x1d604a80cb00ea)) (q (w 0x120a04ac69f0319 0x1bea32bc06500c6 0x1dcc409469f8666 0x3c411e85d890cf) (w 0x148c2ce881310d3 0xf8c08c869f03c6 0x78c19f85ca83c7 0x1a641a541e38232)))) (q (q (q (w 0x464303859d10d7 0x12f20f1c1e310db 0x1e0c1a544bd81da 0x4a4199850c8f07) (w 0x78c2c4886d09e6 0x16220f1c1190696 0x8bc12486cb0e4a 0x1af427985c90b5a)) (q (w 0xb54186830b05f2 0x1c7c06980df0a46 0xc2e166886703c6 0x40407f8131009d) (w 0x4c62ce868c81ff 0x15c29e82850b79 0x1a6a35ec4d705de 0x10542ef844d096a))) (q (q (w 0x13ca25ac1fb082e 0xd2c0a281430d7a 0x1a4429181e30b5a 0x1af614d82b68d37) (w 0x167434d829b0d19 0x1b2e3d588128d37 0xe3434180fd0555 0x1b2c18783270262)) (q (w 0xa0207ec30b0d36 0xc8419382bb0302 0x1f42098c59d0676 0x6842e941818476) (w 0xc2e07883268557 0x6ee0dd80830459 0xfc22e9c0650d11 0x8c03846838392))))))))) (q (q (q (q (q (q (q (q (w 0x72e25c81ca8047 0x164234dc1230ffd 0xe2c15646cb84da 0x1064310846b05c6) (w 0xe2e1b580a5082e 0x1c7e04b81230c35 0xb7a392c1230fa5 0x5023e9c2f70132)) (q (w 0x20ac30548678b22 0x20ae28e86b90eae 0x21a4436c0c5003d 0x141a437c5910232) (w 0x21bc28e811b100e 0x8f412e820d09da 0x13b2403c11910da 0xf2c094811f1056))) (q (q (w 0x1ee2415c8070b02 0x156c2a2822f02f6 0x1a540cf860b0f32 0x151402980650e7a) (w 0x1acc06e863910b6 0x16ac2c881410a7e 0x141c40385810796 0x1f9428e40dd9056)) (q (w 0x39c403858101ba 0x20ac28388070796 0x13b43c1850681bb 0x201c2c0812d0256) (w 0x164408c80dd09a2 0x5ee22a810a81bb 0x67c2f8806109c1 0x19ac0d586de88ab)))) (q (q (q (w 0x44c049822f00a6 0x1c7a268c1110bb2 0x108408944e1833e 0x29e05381370eae) (w 0x113421f81af03b5 0x53c37241af8be2 0x164607887de8843 0x14c2a284210fc2)) (q (w 0x4e430d84ec8cd7 0x37408b81130126 0xffc21e81ae8dcb 0x1f8407886e4835f) (w 0xffe2c0819f00a6 0x45427680930c35 0x29e06e813d014e 0xc542d784390a95))) (q (q (w 0x13b40a5834d05de 0xffc053851d09c2 0x14c3358581033e 0x156c0b380dd003e) (w 0x35c04e40a78a8a 0x14c428e885f0216 0xffe2ad80dd0b1e 0x10a43ab82290c15)) (q (w 0x8dc1fd83ff026e 0x13b420488670a0e 0x7cc0f88437045e 0x67c2f2818d0c66) (w 0x14c42d3801f0b02 0x15142ad816701ba 0x29c00f842103e3 0xfd2053c5a907ea))))) (q (q (q (q (w 0x7c2114c33f027a 0xfd42a2824d00c2 0x12120f8c2290a3a 0x109c19d82298626) (w 0x7c60f885a8846f 0x834126c1790c3d 0x156c06e85a902ce 0x160405381ef0a8a)) (q (w 0x97a0f8c10303e2 0x194a12fc1910342 0x7c428e80a701e2 0x83405341f1803e) (w 0x6ac36a8178841b 0x10cc20281db03be 0x7bc2a2855b0312 0x694106801f014e))) (q (q (w 0x7c3aa80a68677 0x147219dc33b02ee 0x69419d825f049a 0x15142ad80dd041a) (w 0x7a106c0a703de 0x6ba106c20d047a 0x77c01e80790032 0x6942f2818903b6)) (q (w 0x11341ed85e7087e 0x8342c0819f0be2 0x29c0f781f10b62 0x3742c785310a8a) (w 0x7e00f82130ab6 0x93a053c38708bd 0xfba0c4c3b3070e 0xf620d2c2430dba)))) (q (q (q (w 0x50c3c141af85f6 0x7e00f85aa83b7 0x6e01d801b00f9 0x1e020f8c3df0aa5) (w 0xbfc3f6420d826a 0xc843b68324849b 0x97e0d4825a849f 0x14f217dc7150d2d)) (q (w 0x175c129433b85ee 0x2e4060848687b3 0x15e40fa856887eb 0x12f40bf872e87ff) (w 0xb8c16582b88813 0xcc440942cb85c2 0x17f410c86588843 0x10de3ae82548853))) (q (q (w 0x175221cc19f0439 0x67c214810b042e 0x117e04982ea887b 0x3f619c80fd068d) (w 0xc5e19c8615062d 0xc5c1f882d508f1 0x3fa18bc24b0672 0x92c1f940ff81be)) (q (w 0x34c249424b8672 0x69c08081fb04ae 0x51c2b7804f0ad2 0x20b41a581450232) (w 0x74c07f87710fde 0xce418b827b1076 0xfa407e83df0aea 0x18543d1404f8496)))))) (q (q (q (q (q (w 0xc5c027827b0672 0x13c19c8774809f 0x3f60f9874a809f 0x97207fc1f50885) (w 0x5dc2fe41018386 0x74e36f822501a6 0x34c11785d50215 0x74e0cf86df03a6)) (q (w 0x896186831305ad 0xa62125c369080d 0xabc22a84650086 0x6ba01fc03f0f8a) (w 0x8443b783c3071a 0x1134233803e8087 0x1f3201fc19f04ae 0x16920d7c497095e))) (q (q (w 0xabe1ed86150662 0xc36290819f0a2d 0x1424269823b02c9 0x1632189c5850b82) (w 0x1f1218bc5c7033e 0x16321f4c7fd0c6e 0xf742e0440787b6 0x168432344438ae6)) (q (w 0x119604d82e088ab 0xdfa23cc69507ad 0x153a0ddc1bb010e 0xdfe0de81e90392) (w 0x5be00481bb02dd 0x74a0ddc5e30be1 0x1c5c2f8448580c2 0x12be030818a8927)))) (q (q (q (w 0x9f613e82bb0949 0xe2a252c303068d 0xadc196438b850a 0xda41cc45078502) (w 0xa1c14a43998bd2 0x14b42b580da8a63 0x86401d801701f2 0x43403a80cd0196)) (q (w 0x115c20e841104a6 0x48c36482df0902 0x47426540178132 0x1d63d785010a2e) (w 0xa92065c0090779 0x9ec42540cd854e 0x3e609180fc81b7 0x1a02071c11901c5))) (q (q (w 0xc1417d40fd823e 0x9e613c87208433 0xaca152c20507a9 0xc0c3d342b381ea) (w 0x1540ce843685f7 0xb7c1ae83cc877b 0x4be06f812e86bb 0xcfa16fc72905bd)) (q (w 0xda41fb43d5827e 0x5a21bc1670823 0x1994289401785ee 0x1f2400d871c8a7b) (w 0x1074223836b0e0e 0x151602c84d48037 0x164293813b09b5 0xa141f4455b80c2))))) (q (q (q (q (w 0x13940fd85788adf 0x14f629e85248b1f 0x17121ffc3ff0aa5 0x17562b0858703ea) (w 0x15ea2ebc0610a41 0x8ce11984ff0476 0xb3e19382cf0651 0x178e07780eb0c1d)) (q (w 0xb6c39a859d0d29 0xd5414d81308bd3 0x4c62ce82b7060a 0x204c09885e90fe1) (w 0xe3419b866c8263 0xf7c2b686951026 0x39402741318262 0xd1a027c8130672))) (q (q (w 0x159a072c1310842 0x1c142504131898a 0x31400f43058886 0xb0434343cb8796) (w 0x13163c6807a8943 0xb8a2f4c80d09b5 0xeec14945fd8c9a 0xa7c239429381ca)) (q (w 0x9ec149847888e7 0x204434c427784ee 0x216c3d042938662 0xc441ee880908f3) (w 0x1c92305c3310526 0x8a42c6883d0466 0x36415884db0ed2 0x143c404860b0ef2)))) (q (q (q (w 0xa4c18883dd0666 0x11e43bc460b8662 0x20f403d81290872 0x4c4062820b0b1a) (w 0xccc188850f0c16 0x9dc1ee83311012 0x24c25042938526 0x11e61b5810d0796)) (q (w 0xa8c098820b0f79 0x12863c4807a8417 0x11e406980930415 0x1de4072810b021a) (w 0x1a6419782770942 0x82e19882931022 0x1b4c2b487690a21 0x20241058415089a))) (q (q (w 0x13fc19786950af6 0x1a6413b81ef0666 0x82e14983311022 0x2024105885b0a21) (w 0xcc4408832f0d2a 0xcbc34a87610526 0x1baa105c3311022 0x131409842778776)) (q (w 0xf4c23e82050bde 0xc1422183670e72 0x1c2415a827706a2 0x1a5407283bb05de) (w 0x1af408342779022 0x82c07282770796 0xd5c1d842779022 0xba4192863b0106))))))) (q (q (q (q (q (q (w 0x41c16086f7053e 0x13fc1ee850e8527 0x82c13b8346860b 0x396072820b042a) (w 0x82e26f81fb0a49 0x85621382290ec5 0x20ca13bc6390eb5 0x47c2bf43bb85ee)) (q (w 0xbdc26f43d38a0a 0x73434144798a4a 0xa26004828888fb 0x7263f981c90891) (w 0x1a42224c24d068d 0xc0be433d867a 0x13161fd83fd085a 0x2052114c2290d31))) (q (q (w 0x8f42a345ef847a 0x16a404982188a8f 0x13bc28f869b0ffa 0xac4269814b027a) (w 0x4640c0844d082a 0x1a5428485c1069a 0xcbc19983310b2a 0x8662dd85950d32)) (q (w 0xcbe06f87cf0dc5 0x62a305c1450f01 0x148231bc19d00aa 0x149231cc4d500aa) (w 0x17c2326c4f50246 0x17860fd82f70bc2 0xd2a332c3030ec1 0x9da335c34d109e)))) (q (q (q (w 0x117415c4277828a 0xd2a03fc07f076e 0x4ec12e42b98686 0x4ee0e281c304be) (w 0x1cc40bb806104a1 0x97408c825b0322 0x148c2b1854d012e 0x3140e181c50276)) (q (w 0xede37c84f284bf 0x16f212fc1c504be 0x10140f0845d82ce 0x158c04b8543082e) (w 0x15341db85bd818a 0x71409d85230356 0x97c073850d01a6 0x150c0fc86e68277))) (q (q (w 0x4743ee425f812e 0xf061e0879e876f 0x7840cb819b0989 0x16dc29b86470dea) (w 0x11740868417080a 0x84c0628563012e 0x8f436a419789e6 0x65c291813b8276)) (q (w 0x78c2e183c10a9a 0x4ec0308522832f 0x1fa09dc54d032e 0x25c2f9407f876a) (w 0x4fc26b85230342 0x65e0628563029e 0x18020cdc60710d5 0x167418cc14d0632))))) (q (q (q (q (w 0x4ec19f8812876b 0xaac0aa85bc8783 0x158c2db859b032e 0x10d406c84d7018a) (w 0x4fc291881d0832 0x210c0a3850d03c6 0x13cc1e085c3029e 0x4ec2bb854d076a)) (q (w 0x51e3a3868c8277 0x16b414180d308be 0x1a6c3fe803f0216 0x16742cd853700c2) (w 0x170c2f8844d082a 0x162427981e30a9a 0x1cac241403f8276 0xc920cbc6f30c6a))) (q (q (w 0x158c04384d10842 0x167407584250222 0x16240f1854d033e 0x8403743b58276) (w 0x195c24186e3022a 0x1bcc0cb8735076a 0x1e7c01f8523027a 0x7640e940218b86)) (q (w 0x153407285c300c2 0x7ec2e481ef03c6 0x4ec2c484f30042 0x21043798482807f) (w 0xfc291813d0e6e 0x840f781f30ac6 0x4ec2c484f30f3e 0x1b6c18187348043)))) (q (q (q (w 0x842ce8347007f 0x61c018806a80df 0x10bc206817d02b2 0x35c207800507f2) (w 0x18cc229801d00ee 0x9543028659077a 0xcc414585cb0476 0x67407e806f0d32)) (q (w 0x143429184d700aa 0x66c0ed81390296 0x15342ce859b0a6e 0x84064813b0b12) (w 0xf1c1b6401d83c6 0x77a010c175051a 0xbdc232403183f2 0x1be23b82ca80d7))) (q (q (w 0x31406080b90c1d 0x13ac17f868e81af 0x13ac16b87fa81fb 0x3f617c82ff01fa) (w 0x19a08ac02700cd 0x1a407881170012 0x9c35140698dde 0x3f4078811700d2)) (q (w 0x3a435140698dde 0x1a425f813d0e56 0x4ee359863c80d3 0x4ea034c06901da) (w 0x1ad4416413b81de 0x3f4034813b0dde 0x4ee07e834680d3 0x105422687d100f5)))))) (q (q (q (q (q (w 0xccc04987f70212 0x139c27880fd0d6a 0x5663fd806909be 0xa5c0bac3e900f5) (w 0x1ad433e82830126 0x1a426f87f70b9e 0x1fec19980fd01a6 0xccc26e406982b2)) (q (w 0x139c27b80690476 0x1da2034c13b0662 0x3f631e806901fa 0x7209dc3350039) (w 0x15c26c41598ce2 0x1dac100825c830f 0x2420cbc2410386 0x752040c2d90102))) (q (q (w 0x1fe407d8081041e 0x9041e18197044e 0x194436840818952 0x1044269409184a2) (w 0x15425f84d910a6 0x7e427740fb8c72 0x191c04887c302ce 0x10dc28f409181f6)) (q (w 0x144c0cbc5210a4a 0x7bc3e441d589be 0x105c12d8167080a 0x244086819107da) (w 0x24606281d501f6 0xf241ca83b3014d 0x105c20c85df093e 0x157c08683690342)))) (q (q (q (w 0x1b0c2b284c70ac2 0x5e40ea80910efa 0x1aa408c813f00f6 0x3140408241003e) (w 0x5dc20288168103 0x59c08686f5082e 0xd8c1bb87548123 0x904040814f04ba)) (q (w 0x13c404d85608103 0x20412086f8814f 0x1f240b9818c8103 0x10d420b840502be) (w 0x25c07e40fb8832 0x1f020eac17902bf 0x1542e385c10342 0x806198832483c7))) (q (q (w 0x72145c14f0981 0xcc430a428d8762 0xd441d1828c85af 0x48443242d9856a) (w 0x70c12d42f98342 0x57e0af87ba866b 0x1b521a8c2b708b5 0x70e11e825d0386)) (q (w 0xc8a144c2890039 0xd8e3fb80750232 0x1d42bf8237105d 0x146c191436d8fee) (w 0xdde3fb80750232 0x4641bb83d30645 0x15a203ac7f700ea 0x48c25f436d86da))))) (q (q (q (q (w 0x49426f43778986 0x15ca1bbc377025a 0xd421d1c5750cf6 0x83c3b78081071a) (w 0xb0400e420f81ca 0x6ce0d9801c8583 0x720dbc1b70039 0xefc00e41b98372)) (q (w 0xeae1d5801c871b 0x721d6c3ad0039 0xee400e43b18bf2 0xb261cb82c8876b) (w 0x72163c2c70039 0x6f400e42c5858a 0x7060e0801c837b 0xd521dcc67d0039))) (q (q (w 0x1c4c00e4355872e 0xf06376801c877f 0x721e4c6ad0039 0xe5c18743d38b9e) (w 0xfb61cb84b6861f 0x1cd21fcc6c50039 0xe5c227440d872e 0x1046339801c881f)) (q (w 0x721d7c3af0039 0x1e9c00e44378a92 0xe461c8801c889f 0x72229c4990039) (w 0x17b400e445b8fb2 0x136026801c88bb 0x1eb2151c2a30039 0xe5c409445f872e)))) (q (q (q (w 0x120e347801c88cb 0xaca24cc3970ebd 0xaf400e42b3872e 0x3361cb80cc857b) (w 0x7225bc73f0039 0x12400e4107820e 0x12fe357801c8093 0x72210c3970841)) (q (w 0xdfc00e44c18a9e 0x5be0b7801c86ff 0x72167c397059d 0xe5c02742938526) (w 0x11ce239801c809f 0x72262c3971015 0x151c00e44d18bde 0xbee17d801c89af))) (q (q (w 0x7201fc397007d 0xf9c00e41c98392 0x7635a801c872f 0x109a1f3c8030995) (w 0x17d42ba42298452 0xb140e7808e89e7 0x23e05b81c1086e 0x57a0e0c61d021d)) (q (w 0xf6c2b3414d829a 0x159c2ac824c839f 0xcdc18742c587b6 0xc3a13fc27f0536) (w 0x1d3a19bc321059a 0xb34164808d06f6 0xfc0bc865b0cda 0xcc419b855903e2)))))))) (q (q (q (q (q (q (q (w 0x424289403f858a 0xad4192865b01a6 0x72c09484b505be 0x7c0f880810aaa) (w 0x1b6c27185650662 0xbbc2ac866d019a 0xfc162833109fa 0xfc13f8694807f)) (q (w 0x72a01fc2c50ab2 0x73a066c13f0272 0x234115403f807e 0x1dcc1bd82d10592) (w 0x91407387ab049a 0x15641a1804f0cda 0xfe1ed8567007e 0x23612487f50265))) (q (q (w 0x4742718323098d 0x156411441338236 0x1ec40e18130839f 0x156409941c38232) (w 0x70c28984fd0232 0x4a40e784e28267 0x4cc2aa812b098e 0x41a099c69f09fa)) (q (w 0x182c33b41c38536 0x141409484ea839f 0x18c34441f18afe 0xa8a031c5d30c1e) (w 0x5660ac84b7010a 0x113c2ac81c30d19 0xa3c16a87228387 0x224176801d075a)))) (q (q (q (w 0x12c0e1862b0106 0xb042ac8107064a 0x12c2ac82d28097 0xf741988566820f) (w 0x20c315871b0aa6 0x41c00e844f0096 0xfa429d404b8582 0xa7c1ab80b70a26)) (q (w 0x4cc02583b9052e 0xf4c141844f0822 0x12e083801d0126 0x15842ac8229094d) (w 0x41e025810302f2 0x70e07580ef0c21 0x8d611982350b19 0x1852122c3330ee5))) (q (q (w 0x8da124c6130666 0x8cc2b4427f85ae 0xbe426d4233846a 0xc211ac4f70b8e) (w 0x81438640318136 0x4dc33f8268851f 0x99432f41378dc2 0x4a4380426984d6)) (q (w 0x4dc29f84e90a06 0x14c02c8519099a 0x11b423f818d0f8a 0x125c24a84570816) (w 0x9942c9816704d2 0x15042be819f04ce 0x180c26641378b2e 0x12441348592858b))))) (q (q (q (q (w 0x14c2c842cd88d2 0xb343e282ad0a32 0x4dc2a0826704ca 0x146402c82c4826f) (w 0xf743e282ad0b46 0x164c134849508da 0x15ac2a0826704ca 0x1a341494137826e)) (q (w 0x9a616087090662 0x210437984250895 0x1f142668519027a 0x19ec24a846d0562) (w 0x164c135826704ca 0x9962a081370aae 0xe5c0b7828f0895 0x155c132859f01ca))) (q (q (w 0x112a133c597026e 0x1c2c12682bf0a0e 0x98c13283310b3e 0xf6c2d183ed0196) (w 0xf7c2b581370aae 0x167a09bc59704ce 0x99420683310f46 0x99c13183db0b46)) (q (w 0xb2209bc597026e 0x100403742638cf2 0x3d40bf873080df 0x99e3a3828084cb) (w 0x9ae1ed85a50576 0x1a740bb87690469 0x149c3f584e10b1a 0x119430680bd0162)))) (q (q (q (w 0x24c1d383db0ace 0xfa412281fc857f 0x1fac2938283052e 0x2a405b82e50652) (w 0xbbc04982bf0586 0x1704232807b02ce 0xba2122c3db0ace 0xa1c13342c585de)) (q (w 0xaec17785a505d6 0xb0c30683db058a 0x9161ed8245058a 0x46426d8033019d) (w 0x150c08583b709ee 0x9c01140cf8a1e 0xe1426d82a905d6 0x6340bb81910342))) (q (q (w 0x33c20c8435031e 0x17040b3835505de 0xa1c140402387b6 0x8c17482eb0576) (w 0x1841d382ef0b4a 0xd22011c07b07b6 0xb9c14184b30232 0x8c14b831f063a)) (q (w 0x18407380d305de 0x1194078852700f6 0x7bc1eb402387b6 0xd8430f83670f2a) (w 0x105c1cf81fd0922 0x2c408781c10fd6 0x149c03080230126 0x39c07980f10c1a)))))) (q (q (q (q (q (w 0x1ec0b3824501a6 0x17041778465074e 0x187a011c3db0ace 0x8a087c12303e6) (w 0xe12011c46504ca 0x5fc14f8733071e 0xbac329802a8343 0xf6c0d0860d0182)) (q (w 0x8c317846506aa 0xc5c0bd41a185de 0x1ec015806103de 0x149c08f80c105d6) (w 0x3d4078850f0c1a 0x16340d080d301ce 0xbbc01180c50c5e 0x2012011c3db08ca))) (q (q (w 0x3142c68317012a 0x106420a8435089a 0x30403d80610216 0x143c3068527023e) (w 0x39c07980f501e2 0x3142c6846501a6 0xa4009402b87b6 0x194c232402982fe)) (q (w 0x6863978464812b 0x2540f481eb0052 0x30423283db0b4a 0x1832014c02b0012) (w 0x68411640958196 0x1194014809502fe 0x1192014c3db0056 0x1a3437b402b8e62)))) (q (q (q (w 0x18341ed829b0b4a 0x119401580f3063e 0x1972015c3db053e 0x25620b839d0bbe) (w 0x686015838f08bd 0x149c2a1809504bd 0x34c07380f10a1e 0x13da04ac46507b6)) (q (w 0x1c0c1d48095094a 0x159c01182a7064e 0xac22f83db0052 0x25415f402b8342) (w 0xa1c06d82eb0fd6 0x8c37b82bb0502 0x4c03d80290ace 0x11940bf83db0b4a))) (q (q (w 0x19a42d2868d0056 0x119403d85c102ce 0x2561ed80290ace 0x1a5c38a8291057d) (w 0xadc37b82bb0502 0x17040b380950752 0x4c03d80290ace 0x5fc1ed85a50cd2)) (q (w 0x163204ac02b08ca 0x1fac0fe84850d9e 0x5dc04980b1046a 0x1694334801300f6) (w 0x149c015846502fe 0x1702058c3a707b6 0x18405880cf0142 0x1ec0bb80290ace))))) (q (q (q (q (w 0x5fc2d286690026 0xf6c293802b08ca 0x34c07382230636 0x169433480130dee) (w 0xf6c015846502fe 0x28623283270616 0x1bdc18d827b04d5 0xf6c2d286690026)) (q (w 0x284015846502fe 0xf6c2d2840f012a 0x177c1cc83a68143 0xf6c01185c10922) (w 0x2c621980a10752 0x2c4067c1670b81 0xf6c03d80290ace 0xa406785668163))) (q (q (w 0x149a06dc3db00f6 0x1842ad84db0e56 0x2c406d818f00b2 0x19a4009807b02ee) (w 0x11940bf83db0b4a 0x3c43a340b18056 0x12aa04ac09508ca 0x63c2fd8433073a)) (q (w 0x25429340db83ea 0x159c01180db00c2 0xac03d81770052 0x2c42c680a10752) (w 0x159c03d80cf07b6 0xaa011c3db0052 0x1122011c0230702 0xae01180298662)))) (q (q (q (w 0x14e029862d098a 0xf7c04ac82300f5 0x692058c0530143 0x2c4011838106ea) (w 0xa0415d8666819f 0xd4346829481b7 0x16840058715050e 0x14c00583ed01b6)) (q (w 0x8c05880cf00f6 0x36c030847481b7 0x2c4067866900f6 0x9bc009405380a6) (w 0x20c10040b181e2 0x8c1ef86110586 0x2141c0822c819f 0x11d2042c0f30cd2))) (q (q (w 0x1ec03080850162 0xc9a029c053019e 0xaa042c3810662 0x12b2029c0530016) (w 0x28602980a10842 0x1c2c058c3eb08bd 0xa7c050817f01ea 0x145a029c02300a6)) (q (w 0xddc27384cb0242 0x146c42384ea8143 0x4a43c0850e819f 0x92c2e340db8232) (w 0x7e42e0878f0aa2 0x68604d80e50b9a 0x7f40d085a510d1 0x46406d858d0d3e))))))) (q (q (q (q (q (q (w 0x9dc26d40db8b62 0x169429381fd0242 0x1a6436784da8343 0x834287848b024e) (w 0x6960d081190b4a 0x4a428780df0d75 0x68416081a50b1a 0x1a3206dc0db0046)) (q (w 0x68616082930e12 0x14ca0d2c12d0c95 0x7ae0a8815706ca 0x91c07a817f03c9) (w 0x11cc198824e83cb 0x7941cb88090d8e 0x2e605f80b907ea 0x7ec279874907b1))) (q (q (w 0x48c07285c508e6 0xf620f2c5870a42 0xf0411781ef01a6 0x24c0f2804908a6) (w 0x2fc290812307ea 0x2cc27880c50b0e 0x1c2c0bf80b08093 0xe9c12380f5053e)) (q (w 0x2c405c80488163 0xb04342404987ea 0x1240de83c90d42 0xa040d982bc8173) (w 0x1b1c35f86670536 0x1242cc80b91012 0x2e40d882468173 0xb412682ea8363)))) (q (q (q (w 0x6c40f683a70b32 0x4a016c0490172 0x2e4058802d0196 0x25c087402d8b32) (w 0x2c607982468093 0x20c1d681cd03d1 0x3cc123808b0112 0x22e04182888113)) (q (w 0x209c02d805f00dd 0x29438384170c42 0x14d4039808b0b56 0x1584075852101a6) (w 0x16e09b80b10112 0x16aa02fc3310715 0x16c404805f0512 0x3ac29080f30106))) (q (q (w 0x2c404485610b76 0x47411484d480b7 0x16c2858521040e 0x16e07080eb0022) (w 0xb1c02d82011011 0xec436b828c80bf 0xca402f80110012 0x17e006805b058e)) (q (w 0x16c3db81b5048e 0x17c123805f074e 0x17e0f981a480b7 0xd2a037c1670061) (w 0xba2041c34d0f3a 0x4dc00240898152 0x22e09b8400800b 0x1ea2054c1370875))))) (q (q (q (q (w 0x4dc04e40b1826e 0x2e609b8154813b 0x62a03ec13700f9 0x4dc00d40e1826e) (w 0x3ae09b84ae8037 0x18da010c1370041 0x39c25f410f826e 0x55602d8486826f)) (q (w 0x55437f804d0459 0xbfc241404d836e 0x134227859902ab 0x62e05e866e809b) (w 0x720bac28302e9 0xd64010415582aa 0x69608181d48043 0x66a0d8c2c10649))) (q (q (w 0xc0c06141bd8272 0x9ba061c63104da 0x9c41ab828d0446 0xabc00941cd8026) (w 0x131422d41cd839a 0x73600981cd03ab 0x20c20f2c24904dd 0x1aa0f4c6150672)) (q (w 0x95a0f6c4f1104e 0xcc404641fd8c2e 0x81e1ef8410811b 0x18d40e1c1c306ae) (w 0x88e08c872b0232 0x2dc1ab82070c21 0x46439582230cde 0x88e1378844840f)))) (q (q (q (w 0x734078874f0cde 0x81c39580e9046b 0x81e08c86f30232 0xc12122c66b0bd1) (w 0x46412281270cd6 0x1412122c20701fa 0x3f412284cf024e 0x2341044207840e)) (q (w 0x2361398271077e 0x2341a682ff0679 0x8d2046c119040e 0x1a720c5c0f10316) (w 0x3c4089818b008a 0x11608c808d01d2 0x23628d8121099d 0x9dc00580110185))) (q (q (w 0x77a008c045018a 0x1b3a061c5eb0882 0x62e3b482ff0ec6 0x62c08d85050d31) (w 0x4600880fd008a 0x1b3a0c5c2ff0ed1 0x1d6a008c18b0022 0x3f404681190682)) (q (w 0x460228011037e 0xd2a022c0230905 0x143a008c1190022 0x20dc008408d87b6) (w 0x49c28040118232 0xd320dfc0d10996 0x1bec005811905a6 0x1fdc13b80a08017)))))) (q (q (q (q (q (w 0xa74068860e840f 0x1d8434682d30f0a 0x8340f886350016 0x4408c8111015e) (w 0x7c407781c283e3 0x70e08c86350016 0x70c08c831b0695 0x4a437781108387)) (q (w 0x46431a800b0912 0x182437980d083e3 0x132a0f8c11903e2 0x182407e81270de6) (w 0x440f885010c1e 0x83408c86350016 0x6fc07e41278386 0xc0c32741c38022))) (q (q (w 0x133c09680690dde 0x1a6008800f0afe 0x1452096c83f0a4d 0x162a08fc4ff023e) (w 0x33c10341f18c9a 0x81e0938011019f 0x1d436583330525 0xc0c093801105b6)) (q (w 0x47c40c4207840e 0x49c103804f07be 0x1994067404f8022 0x18c2c340cf8022) (w 0x3a4034801280c7 0x2c08c804f019e 0x1e1419980e280d3 0x4430780690cca)))) (q (q (q (w 0x33c08c80e90016 0x20c0e1400b809e 0x3b43598111015e 0x13c067800b001e) (w 0x88c3a7400b8232 0x142318298801f 0x7840d582d8800b 0x1ea008c1670f1a)) (q (w 0x5440c7404f8ffa 0x294083406982a6 0x94c0d383e68107 0x6e41d640af84aa) (w 0x18a41b540cf858e 0xd4c045848c81c7 0x3a60ed877a8117 0xe52076c1450571))) (q (q (w 0x139a083c35906b6 0x9fc278411f80d6 0x49e03d819f074a 0xf7c2c781bb00f5) (w 0xecc0f3824706d2 0x546232842107e2 0x5440a9c2370a21 0xf7c2628465045e)) (q (w 0x177c37e4151848e 0x69e1b4825308a2 0x5440d381530b1d 0x108423284c5048e) (w 0x206413a83df03ce 0xfcc0c483f082a3 0x3ac2374153845e 0x15c403d819f0f8e))))) (q (q (q (q (w 0x10e403d41898a5a 0x34c16082008377 0xa5c0c441c38af6 0x34c2ba8331064e) (w 0x70c1e585730af6 0x200426d418982a2 0x81e0dd85ba8387 0x8742b78099024d)) (q (w 0xf2c14b820700f6 0x80419882c1064e 0x6ec2e3420781a6 0x6240a882070413) (w 0x13bc11b84d28313 0x876030807a840f 0x93a111c66107b1 0xac4264833104ee))) (q (q (w 0xb0406585750206 0x1164211423588b6 0x105c24883a306a6 0xf2c14280950216) (w 0x40c2bc8573046a 0x10a410b8254812b 0xb60dd802c842f 0x6ee2e2843d00f5)) (q (w 0xc8415a87d3024d 0x85c1988719052e 0xf2c0dd807b0872 0x11ac20b8621005a) (w 0x42c20a844d0832 0x5440c48095043a 0xb4104857a805b 0x40c0f48268805b)))) (q (q (q (w 0x176c13f8802812b 0x17142b282230562 0x6ee0c4802d0af2 0x138c0a98427015d) (w 0xf82057c55f0ac2 0x95c2b885750346 0x12d405781f50446 0x11340f581bb0662)) (q (w 0x10542ef8491093e 0x20c08484170832 0xb40c480950796 0xc0c00e409582a2) (w 0x29404b83cb09ee 0x159c0fa82230126 0xb404a857b0b9a 0x1842016c1510312))) (q (q (w 0xee406580c1053e 0x18842fe40958546 0x1ff42b78417052e 0xf2c382857300f6) (w 0x2be1f180d3012a 0xab415080410009 0x43c11485e8800b 0x28c03d800508de)) (q (w 0x2bc03b81050f7a 0x34c04a83cb0e0a 0x15c4081845b07c6 0x163c1ec40418a5a) (w 0xccc04980b30466 0xb040d087090d0e 0xb4020845b07c6 0xc165409582a2)))))))))) (q (q (q (w 0x2a423084710532 0x105c31084b30542 0xbd417884a10212 0x1c142b881030c4a) (w 0xef426440a987c6 0x66c0ed814b0466 0x2a43de83e300f6 0x15e402080950796)) (q (w 0x40c0a8845b005a 0x25605180048083 0x10601683dd0081 0xa5c169817507a5) (w 0xa8c1dc81b10126 0x28e069856d02a2 0xad400b86a51079 0x11da00bc333064a))) (q (q (w 0x1c140b482cb0162 0x1134240843f0f92 0x13fc35580d50036 0xf2c05280170466) (w 0xb41f180d30146 0x15cc2bc852d02a2 0x5e02083ff0aa6 0x1cc177844f0025)) (q (w 0x177c23983fd079a 0x8cc11c83e502c6 0xf6442686e9082e 0x15b401683e30212) (w 0x15cc2bc852d0ae2 0x54400b83ff0aa6 0x1b8082 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,100947888635129087370838022),(5,1761313),(7,64986662652269243676156042),(8,886458763679773548573985464342),(11,614076294787371679834068738075),(13,5030569953957808801720609045471254),(14,118761685434482),(15,14362787926),(16,4132543599405718667321),(17,16913195123),(19,118761685377159),(20,16980304066),(21,14429995123),(22,74960485203569018073776159),(24,11437526309087280939033),(31,119309226369078),(32,74960485203601453666795551),(33,9335174025160617844889),(34,138552895144130),(36,2398324453402820730905),(37,118209714733110),(38,118210050277488),(39,157232310509590),(41,14429347855),(45,1204336),(47,11806208971389616201745),(49,864778549428609088),(52,166029410197518),(53,12618117929805699014681),(55,93696215596118192817561625),(58,105563720744993),(61,46),(62,4206118885623523786758),(63,4612231018311381049395),(64,139102583791803),(65,819717810182938647),(66,16979943578),(68,972895731106128019),(69,4206303523861793161222),(70,138548935024668),(71,7932942212246935855218),(72,3813556026193075980536481566605326),(74,6774540230343949939245670583123982),(78,14351814606019314769930),(79,12618090908207934595091),(80,864778000075456545),(83,819738702582046743),(90,873798943695364234),(92,30225322453892447301099559),(97,255032575083620988169172074518),(98,1581239),(99,7896026202252887867535),(101,14429905043),(102,1116992773951840313),(103,16375767154),(104,702645114417717281),(107,968374535333167168),(109,1134975279509544985),(110,14362001441),(112,8782530966035846037480816169443342),(113,26296202859673312393682958),(114,2039994),(116,74960558990563456464904250),(117,1072086299564922611997169942559),(118,16979828881),(123,7158178974346951868550),(124,2398324453952106733582),(125,86743637538542289527496718),(126,14429650968),(127,36572404367797585294180384),(128,106115490013344),(131,202317723639856),(135,1072086299564918101250582765585),(138,972895726676861066),(143,846809020918896792027456340023),(147,139092583391256),(150,9298023791149957742625),(151,87421711753366),(152,138550948839478),(153,12214255649),(155,842273747042017394),(157,139104932872306),(160,106663165239441),(163,119311441608858),(166,869283242459783191),(168,1116998273187340320),(170,118210520334450),(172,124259243548786),(173,1805998429110075426),(175,83566574952471),(178,2398346971400487747601),(181,10847144912192706764806),(183,102816619323506),(188,963870386419859479),(189,19647110820264355939172366),(190,1342104577746755594),(192,96718677764131256539545629),(195,1116971880478400527),(197,118210990448785),(203,74959230379077708355452953),(210,819738698756382743),(211,544730191461038730646282240032),(214,136902218088605),(215,130568453148416927244681254),(217,12282388594),(219,12550824050),(220,12013690994),(222,13020422297),(223,7084252369418885275673),(224,16624574865262352122691598),(225,623965305704423082443699208224),(228,1139547609688113266),(229,1116998272919207993),(230,94018043199622),(231,12215099446),(233,463043376060961994285355622414),(234,1597626),(236,16711614643),(237,13020405913),(241,623959258529593246938378190865),(242,13087752350),(243,12483190886),(246,12618257560088664006711),(248,9150449838560012861473),(254,36574286084320138245832736),(255,297135834677153674679864803352),(256,16980263066),(259,1139517365197930512),(261,9150296712868308394014),(262,1302685),(263,139104932610241),(266,86871687438366),(268,1121517810095759407),(270,253967),(272,139103389196475),(274,139102785126553),(276,13020373137),(281,1135012671697158205),(283,139101241286801),(291,12483190896),(296,14508844018487257410486286),(300,26599578080260235488075793),(303,36572035410387666330664985),(304,711654509876879385),(305,117661905338483),(308,139102650908786),(311,1597594),(316,16980541645),(318,1139528917520498842),(319,16979796113),(325,869283249237753872),(326,124258908258418),(327,136901748514951),(337,118207835979890),(338,16980582583),(341,11142342353119804121105),(345,963873134192189555),(347,1121515618656944322),(352,14430134386),(359,963881381267652723),(363,2072771),(381,118207768748146),(382,977399330331181209),(386,138550948626460),(388,1121530462063755417),(390,864777993162448926),(391,990909579994415219),(393,623979813995205886171513348118),(395,1135012667535532079),(396,13020700825),(405,1598832846251032610),(406,972895730502393991),(407,87971601817735),(410,106115490013360),(413,36573216092080926179401742),(415,2072736),(418,83572548313112),(423,120960775856281),(424,9335174015815440154808),(425,23757471843),(426,1859699),(430,511841506800300719987525046715560516452374),(431,1139516821147631786),(433,873803891430621217),(437,10551929453568162258958),(438,7084387480707046834209),(440,15638126742),(447,842273745968218226),(452,9664602214),(453,66494720499927195075207182),(454,16980549746),(456,134155586953330),(459,102816619257970),(467,16912375920),(468,138555109081203),(469,134155586650226),(471,9003029042994028437618),(474,139104933027954),(476,118211057238130),(477,36573806464460724954718233),(478,19647258389713345988214801),(479,15168323698),(485,14362820694),(487,106115422896285),(490,16980123807),(492,19647258430245742634549270),(507,4464580488031405129753),(508,102816686727282),(509,1747451633954258978),(510,282280554242609088729612304402),(511,9150449853955188408377),(513,16443252896),(514,3449143),(515,138551350943808),(516,102815008768139),(517,3547439),(521,19647110820272602343530518),(522,3383583),(525,7932924198398517723281),(526,3547423),(527,1787984030600593442),(529,219910647988282),(530,100616052662419),(533,3186983),(534,3186987),(536,2629935),(538,3481903),(540,4169256927072885145631),(543,3383607),(545,16912957542),(547,3547447),(551,118761685311602),(554,391232575514785414669884710934),(555,3547457),(558,136903292051570),(562,16912957555),(563,3383631),(570,711649014735487006),(572,9150296712869919252510),(573,3894599021803947797848626720792608),(574,16980345017),(575,3514711),(577,118210923348082),(578,56523849616816649693036575),(579,80273610948720),(581,14430052512),(583,3383655),(584,3449191),(585,279794095989347741577211330592),(588,138552827535475),(589,1116972981198831736),(596,139104932823227),(598,14765252747),(600,26296202859679909463449626),(604,1116992773347090489),(605,1139516821147631770),(606,102816283877515),(608,846779546565034098),(616,106115422699634),(619,106115422830706),(633,864793393506418749),(637,115462278439071),(660,16980345011),(664,8560262145931733958791),(670,9150449851754554531870),(674,79172353777679),(677,299615645461891771489036132384),(695,31133049921837739807072278),(720,86871082655759),(744,105562780344367),(746,1116998272918880313),(747,86868935172111),(748,7158183480144327598234),(749,1116998270905163831),(750,2941215),(751,3449209),(752,299615645498780756036223762457),(753,864778550032515136),(754,34154552733070276633559054),(755,3383599),(756,138550948528144),(757,11142297321521979711530),(760,11806425149669892284448),(763,968386083359498375),(767,121508920787008),(770,19647258394216945615552526),(773,1286289),(775,864771402066083904),(776,837749804301860922),(778,1802435),(780,2629943),(781,19647073926779507122053142),(783,16926990828142991851642902),(784,3449175),(785,26599578134303431016497166),(786,26599578080260235488083990),(787,3383639),(789,819735405792378934),(793,19647258394225192422604814),(794,118208238706835),(797,873796744135131270),(799,837755299443515453),(800,13577312604388730609711),(801,13208413754460270542886),(802,19647110820264355939139598),(803,14508844000472858901004302),(804,837756402579324955),(805,11806208971939372072977),(809,12550873242),(810,12953477280),(814,13872496542762075086873),(815,13208332681418425950255),(817,1360122824748253201),(822,16980476124),(826,79169199677487),(827,12214992950),(828,1745107),(836,105562780868672),(837,12886081600),(841,5608458783280471924752),(842,136903761952962),(844,14832697538),(847,1286177),(851,12953452704),(853,11806461178467179749408),(856,65289927304997658451706002),(857,87421510361227),(859,16980222106),(860,102815008759955),(864,6715263390866586460175),(870,57128054056024804384047118),(871,14765531281),(873,11806479192865420607517),(876,1022432576684834975),(881,87971601817742),(888,86867257647134),(889,87971601719435),(890,14206428078128464511811598),(891,118761685926023),(896,96718234826095207838384153),(898,138550948061255),(899,10551929453568162258970),(900,1720525),(903,837748699420827695),(904,138550948528241),(909,14094393483),(915,1139516821147566234),(916,849303339624973870246088081440),(917,968361891486376071),(918,139104597409985),(920,12550750362),(925,116009148244110),(928,7158165463547197513866),(929,14508844000472858901004305),(930,31133086873864435977625614),(931,1679514),(934,864777994169081871),(935,102816283967647),(936,86871083196446),(937,117660629655616),(940,12483428410),(946,13577348635934797389872),(947,111225640025577860217970735),(948,14497095825),(951,139104932954299),(955,138549068783646),(956,138550948642846),(958,9150404799260976144438),(959,74959009283906837427200087),(960,1310877),(962,14765252753),(963,139101174431920),(965,13208337187767973240879),(966,13208332681419566800943),(967,138546787311687),(968,869283249372667934),(969,136349106503793),(970,1135043453861634153),(971,6715326496793754263686),(973,16980476092),(978,9150548930945954291766),(984,2072609),(985,873801694353555615),(986,13208413754460270772262),(991,963870386016215063),(993,1116992771199459367),(995,12322888959833321889823),(997,138549069242398),(1001,12618117929806504124441),(1002,1771099121151472033814),(1003,711652310853885985),(1005,26296534923593984359268377),(1009,475423987039837875248516300822),(1011,1581213),(1012,819741997224288271),(1013,138548666589208),(1022,1288055334098952214),(1023,10551929449170115747865),(1026,96723363430780763346690080),(1028,16912957552),(1031,1134987379708313659),(1032,16913031354),(1036,105565599457344),(1037,138551351525440),(1039,139101174235289),(1040,138555109621880),(1042,684626315714240545),(1043,7516905543),(1044,1179750),(1047,138551350526011),(1049,31133086873872682381991961),(1050,10604380190),(1051,14429716633),(1052,138552827338838),(1054,138550948593688),(1056,824246703410520199),(1060,14496800913),(1062,16926990787607296603275286),(1064,96723215973969593341706272),(1065,819734300173066256),(1066,10551785333982039891993),(1067,100063074705447),(1068,819690869598052391),(1069,14496817297),(1070,16926990828142991851642905),(1072,31131906138136776894832665),(1073,36572035396880715940618265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575504,get4 s2575504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x25c00e830309c9 0x154c0a8801b0126 0x3a41ae401b8082 0x8e40b185df0c42) (w 0xf6442684170466 0xf2c05287070962 0x154c1ff80170036 0xf8c2b685790ae6)) (q (w 0xb41ee8041005a 0x132c17b8258802f 0x14040a1814509ce 0x189200dc0d90696) (w 0x9fc273809905ee 0x1d4c00d82b10996 0x15fc19882690796 0x15a40a8882f0ad2))) (q (q (w 0x5e00b85870b16 0x17a200dc78106c5 0x20f2016c119067e 0x1d401687b10282) (w 0x494091810303ca 0x1a7c1b6402d802e 0x5e0818017005a 0xb6205806901c1)) (q (w 0x1a4a020c0e5002d 0x232034c18700ae 0xc4434c4073823a 0x13fa046c7690d9e) (w 0x48408d84c90c16 0x25e2b6831909ca 0x782045c1570115 0xec0b3805d00fa)))) (q (q (q (w 0x10742238109021a 0x53441b83ca8077 0x3142a980a502be 0x1c3c11484e480bb) (w 0x1ec0b387d510c6 0x154c072857900ba 0x176062856d0ae6 0x79404181550795)) (q (w 0x1f606280930206 0x62c03d81e30bd1 0x1f41ee848304d2 0x40c0f2805d07be) (w 0xd2c02b828a8107 0x192418283310716 0x15e3f3810301b2 0x28e08181e50631))) (q (q (w 0xa141c580690c49 0xcc419f814f1052 0x1c14035883c80d3 0x188405180691042) (w 0xf2c02b8109082e 0xf7c03e80e50106 0x1da4263405780ba 0x1ae15882ef00d3)) (q (w 0xf2c06c82850c4a 0x15840e7804b09fa 0x1f406280570abe 0x20f202bc05d07be) (w 0x25c19f83dd01b6 0x15c09981190632 0x15e08181e5018a 0x34077829f059d))))) (q (q (q (q (w 0x1761618088801b 0x1be240844700dd 0x20d203ec6f3090d 0x1e4419f4083846e) (w 0x2261ea80570a42 0x1de204bc48b0905 0x8a441e405780ae 0x59c15883f70bd2)) (q (w 0x2084404836900f6 0x4fc04b83cb0886 0x25e044846500ae 0x18542018655075d) (w 0x119404b827304de 0x3940448057027e 0x25e00580dc80af 0x46408880c70225))) (q (q (w 0x22409840a38016 0x206c02bc0c500ae 0x13e407687508113 0xcc429081a70462) (w 0x147c28a87790153 0x15c00b853d0a2e 0xcfc3bc40af83ae 0x15c00b80af0232)) (q (w 0x2c611b868a815f 0x139a059c753023d 0x9a400f83f70162 0x161c40c816706d2) (w 0x75c02b857f0b0a 0x15d404587b48163 0x86c00c803d00f2 0x17ac07f818d03be)))) (q (q (q (w 0x123c21f85e702ce 0x660fa8257089a 0xda42f88457035d 0x7b400f403d848e) (w 0xcc413482ef0e52 0x19d42cc885b046e 0x59c01e8019033e 0x6605881f503ae)) (q (w 0xc43ed80b90cc5 0x4e409e84ef09a6 0x18fc2f3843f067e 0x9a4106844d003e) (w 0x16542dd81e70be2 0x7d400c85730b66 0x2bc0eb807b0162 0x7c04981548033))) (q (q (w 0x113421f803103be 0x83441e82330d56 0x7d403d8167037a 0x119440884430112) (w 0x2bc0eb80570032 0xc12018c7b10033 0x6f4106883d0252 0x6401888110112)) (q (w 0x4f43c94019815e 0x14942e28821067e 0x39400c8057002e 0xc60a281ac8033) (w 0x13e201ec0190261 0x104289407983b6 0x1dfc23d404180ae 0x10600c80408113)))))) (q (q (q (q (q (w 0x69a045c3df0eb1 0xcc419f8565019a 0x157c020803d01ca 0x154c0e784fd0462) (w 0x642b080570aaa 0x2a4041820a807b 0x147c28a85170eee 0x39402b80170a4a)) (q (w 0x166421c851a8083 0x15c020857f0ada 0x2104307404180f6 0x1a2409e84250de6) (w 0x222054c0570b0e 0xf2c308880f046e 0x1bcc20d88410936 0x10402b813d084a))) (q (q (w 0x226045807b007a 0x109437988410025 0x2fc0aa408b827a 0xc9c0238066815f) (w 0xccc06f86e3065e 0x17841a24047826a 0xcfc26d40b186d2 0x1e4c05882b10272)) (q (w 0xe2403d83dd0082 0x2bc1e580a90eb2 0x10401e80890116 0x12b423e87408113) (w 0x171c319833102ba 0x11c04484f30a8a 0x22c2e8875907ba 0x10403d80570152)))) (q (q (q (w 0xf60ea80e5007a 0x216c18886990f09 0x11e3d8803c8083 0x22602b80170ef2) (w 0x6401e808b0265 0x11c38840898112 0x210403e40478112 0x5c290805b0232)) (q (w 0x6401e813300ae 0x4ac097850a80fb 0x1f441284d5015a 0x15c00b85210b0e) (w 0x11c00c803d0266 0x6fc273401781ca 0x75400b401981a2 0xf61b38640802f))) (q (q (w 0x5a023c213002d 0x6dc00b4057836a 0x22611e801680fb 0x5a045c243002d) (w 0x3d400b40a982fe 0x2be0798016815b 0x5a058c0e7002d 0x8fc00b40b981e2)) (q (w 0x3061158016817f 0x5a063c227002d 0x11c0be40cd845a 0x356120801681a3) (w 0x5a06cc21f002d 0x1b6400b40dd8d72 0x386023842281bf 0x5a072c3f9002d))))) (q (q (q (q (w 0x12a400b40e78442 0x3be393801681d3 0x5a078c5d9002d 0x1dbc00b40f38ca6) (w 0x3fe38d801681eb 0x5a081c45d002d 0xacc00b410586be 0x43625e80168213)) (q (w 0x5a08dc7b3002d 0x102400b411d8982 0x48627d8016823f 0x5a091c37f002d) (w 0x11c1fe41258e62 0x10e02180168253 0x5a095c1d3002d 0x134400b412f890a))) (q (q (w 0x4d626b80168263 0x5a0a0c4bb002d 0xf3c00b4143872e 0x2060408016828b) (w 0x5a0a5c74f002d 0x23c00b40918122 0x3de07b8016811f 0x5a0a6c28f002d)) (q (w 0x5bc00b4137826e 0x1360268016829f 0xea007c00f002d 0x71419a4017808e) (w 0x159c11d82548077 0x11e2aa81cf09fa 0x36606c81d10755 0x2820a8c2370985)))) (q (q (q (w 0xc0400e40ed81da 0x162a0a9c09302f2 0x7d407140b38166 0xc8433c830e82af) (w 0x9fc273415d852e 0x1ec2aa816710ba 0x58e158820682bf 0x3e40fa85e502ce)) (q (w 0x197a0b4c07b033e 0x124c226839f091e 0x1faa0b7c1670be2 0xf6c06d812d03b6) (w 0x5d60bb8124825b 0xf440ef809306e1 0xf0c1a882b703de 0x13bc1b3804282fb))) (q (q (w 0xb407c84a30c82 0x83c07a8585070e 0x3e62dd85b300f6 0xd4049806d005d) (w 0x73412881a9050e 0x5dc054825b0502 0x3cc13e80570202 0x1ec040814101de)) (q (w 0x1612017c6b70116 0x3e42df802f02d2 0x147c10e85bb02da 0x15e0798786806b) (w 0x6442dd819f0b0a 0xd603d85c1006a 0x8c41c80a50fa9 0x214092406d80f6))))))) (q (q (q (q (q (q (w 0x1ec0b3806d0153 0x1d941c3872c80db 0x83c0a08525038e 0xe1c01e40ef8a42) (w 0x14f426f80f50086 0x3bc28b85e50e02 0x6342f3844d093a 0xf6290807b02ce)) (q (w 0x14f4021c33101d1 0x204378851702de 0x149c01e8053003e 0xd403d806d0a42) (w 0x5d437a403d87b6 0x8c41c80a500f6 0x17fc074406d80c2 0x57c11b85da81d3))) (q (q (w 0x64402b85d101d2 0x29404840e980f6 0x13c41088309003e 0x1ec0b383c30092) (w 0x14c424340918116 0x27418380370072 0xa04024861f09e2 0x17540ab801f04fa)) (q (w 0xfec048836f0b8a 0x64c29a85b500b6 0x59c074819f0332 0x15c2e886b7006a) (w 0x1b4030807b0322 0x1ec1ed803502ce 0x15c1864035807a 0xf40c880350a4e)))) (q (q (q (w 0xba01ac3db00f6 0x1e6a017c08100a6 0x10c2b28767070e 0xb425185610116) (w 0x1fa403d40378aba 0xbc01b85548073 0xbe1ed856700f6 0x6440cf80570aa9)) (q (w 0x159c2b08039005e 0xf6c01a855f0a26 0x972017c07b02da 0x464096808901e6) (w 0xbe054802f0266 0xb8a008c01105c5 0x18840f083a10f1e 0x59c3838417080a))) (q (q (w 0x17042938567014a 0x1ec1ed80231072 0x207a01ac02f01a6 0xbbc3b440398292) (w 0x13bc12f839d0cba 0x41201cc3890072 0x63c0c881770076 0xe43e1403b831a)) (q (w 0x215c0b38509041e 0x10642ef84350076 0x204029810b082e 0xe605880d300f6) (w 0x16fa01ec5f70bb5 0x16140cf816901f2 0xd401c807b0b76 0xe7c3c64043805e))))) (q (q (q (q (w 0x1ec02181670382 0x1c1c20b8491014a 0x1ec030802f01a6 0xcc013807080af) (w 0x121c02484f105fa 0x1ec2e881910b0e 0xd54073817c804f 0x57c141803c8067)) (q (w 0x183c019858b0c86 0x17440288027033e 0x10d40218167031a 0x105c20c84050922) (w 0x15c00f80530216 0x2bc056803901ce 0x34c1aa807b0162 0x972013c035005e))) (q (q (w 0xda40d781ef0f22 0x83c292403381aa 0xec290840b0066 0x59c01a808100a6) (w 0xce03d80270a3e 0x7cc26f82b102a1 0x1ec28b81670bca 0x7cc11b84de8073)) (q (w 0x168400f86f102de 0x145c290803900a6 0x1ec013851f0066 0xc6c37b4027806a) (w 0xce04081050a52 0xcc0bb82ab00d1 0x14c0858419086a 0x1ec01f80d30102)))) (q (q (q (w 0xce05680af0c56 0x15840cf80370abd 0xcc2aa87e900f6 0xd401385130ac2) (w 0x342013c02f00f6 0x10ac216816b0002 0x9440b8818507f6 0x63ea86450c0a)) (q (w 0x9a017c22909b1 0x140bd4033854a 0x120400a81ef013e 0x3ac07b81d908de) (w 0xc5c3c78061025e 0x126429c85b90b1a 0x3141ed83a71072 0xac013803300f6))) (q (q (w 0x560ae87c6800b 0x1ffc2738225068d 0x160400a846f083a 0x9c062807b0b0a) (w 0xe1c33640338662 0xda401684a30c82 0x67c2d785a90b4e 0x404c8162806b)) (q (w 0x1840cf85330b66 0x1274083400180f6 0x542378467005a 0x75c03080350002) (w 0xcc03d819f0662 0x601380050056 0x107401687ff024d 0x16ac2dd801508de)))))) (q (q (q (q (q (w 0x42da85d70b0e 0x1ec01380c50662 0x8a43f540018056 0x1e5415885e109b6) (w 0xe9c1d488390b1a 0x14000807b07b6 0x601380c50056 0x178426f82150ea1)) (q (w 0x149401483690a3a 0x145c290851f054a 0x403d8027018a 0x252000c0010f96) (w 0x2122002c077050a 0x1ec4000401585de 0x1e0403984da804f 0x9c06d84f70452))) (q (q (w 0x4099811907b6 0x51405f81008057 0xbe01784f4805b 0x400dc1190035) (w 0x149a000c02b018a 0x600083db004e 0x9e033863b022d 0xae0a586cd018d)) (q (w 0x19c00980b7022d 0x1372019c001023e 0x7cc27b84f10302 0xe040904035900a) (w 0x4c31d80870296 0x44c012800b0212 0x9600081190222 0xde000811f0025)))) (q (q (q (w 0x44a01cc2850021 0x4f431a403b80ca 0xce00080370066 0x21c033813d0221) (w 0xe04066403d8e76 0x48409e81110c76 0xcc0068037007a 0x70c2c6403f8002)) (q (w 0x334117817707b6 0x80401f8027018e 0x3403d8037007a 0x11a006c0010066) (w 0x8a013c5d1006a 0xea011c125010a 0x10c43314033827a 0x1fac2b384db00be))) (q (q (w 0x80201ac40707b6 0x24011803b84c6 0xcc03d8035001a 0x4006812502ee) (w 0x45c0a381148047 0x1e3c16e40358002 0x7f4226839b0c4e 0x7ec17b819d0c96)) (q (w 0x20e43f5858d09b6 0xd401d83db0752 0x2ec0198009000e 0x40068023029a) (w 0x2ac01b400780f6 0x1c09c80dd0222 0x22407840078002 0x1a004c001027e))))) (q (q (q (q (w 0x405c8009004a 0xde418d80c08003 0x22c1f7807d0206 0x1e09d83b50392) (w 0xed400382790d29 0x21842c240098002 0x126a006c5170aaa 0x139a011c77f08f6)) (q (w 0x2164322400d801a 0x11e43be80610c3e 0xd60cf8412804b 0x17142b0885702ad) (w 0x149201bc0350bae 0xdc290851f0a96 0x960e5800d004a 0x9401bc0ed00e9))) (q (q (w 0x1ec014801f02f2 0x34c09140258012 0x1ec3fe810b0126 0xee03d80610002) (w 0x162c3a6833b0b01 0xf628b84e70ea6 0x13c42d583bb0b75 0x6cc030812b0b8a)) (q (w 0x152a01fc07b0002 0x147423c85250416 0xf401f85210a3e 0x2401280370052) (w 0x7cc289402580f6 0xe4277402989be 0x1884202807b03e6 0xc06840378922)))) (q (q (q (w 0x107c0f0842f0252 0x105c37a8183080a 0x69442a81670fc6 0x1d342c2800d03ee) (w 0x14bc2c1855509ce 0xe03d80010a2e 0x159c0e786d309f9 0x3442b861e801b)) (q (w 0x1ff401a8415089a 0x69402587be801b 0x94000807b001a 0x182c27c400d8006) (w 0x10fc261844d0da6 0x1ec30d81df033a 0x5540bc40358a4e 0x147c0b380350126))) (q (q (w 0x400684df0a26 0x36001807b004a 0x7cc01b80fd09d9 0x11c0cf8560806b) (w 0x105c20a844d006a 0x40a9807b0ffa 0xc00680250972 0xe001800d0052)) (q (w 0x139c2c2806f0165 0x11fc00a82e0801b 0x59c14281df088a 0x72c0f8800d0fae) (w 0x4cc0508179035a 0x464005809700ea 0x392001c07b0006 0x35c0aa40158002)))))))) (q (q (q (q (q (q (w 0xf2014c0010286 0x1ec00a8029040a 0xc401f40298006 0x192c402804d09aa) (w 0x113400a81ef0be2 0x403d803b082a 0x11d417f832c8063 0x11d201bc0cb008a)) (q (w 0x40a1814f029a 0x149423c854a8077 0x50c01b851d0076 0x4290851f00f6) (w 0xdc0f780e4806f 0xc01280290062 0xe0c06c40258002 0x2c4199811d064e))) (q (q (w 0x403a8003026e 0x1043454003804a 0x178c08940258006 0x4f431a872b00c6) (w 0x3400f40298d16 0x1554001807b0052 0x48a006c0250b16 0x43400080b9016a)) (q (w 0x34012c1b30006 0x734007400d8002 0x23c15180ff017a 0xaa007c0b90582) (w 0x77c0d5885300b2 0xa605c807b03ba 0xae053809b0689 0x10401580350051)))) (q (q (q (w 0x1134228843f0cee 0x1a5400f8007004e 0x83400780190ba2 0x1ec05c80410e8e) (w 0x1e0018001001a 0xac42886190051 0xc0e5800d0ba2 0x744067401980f6)) (q (w 0xcc08d8023004f 0x1ec00c813d0d66 0x4007801f0172 0x28a00cc003000e) (w 0x405c811b004e 0x6600180190232 0x3c3d2854b0ac1 0x157c2b2813300f6))) (q (q (w 0x1c0e580190002 0x4012800d0006 0x1cb41b983908007 0xc000838d0102) (w 0xee41be8158800f 0x7422786b10f2e 0x41608003018a 0x41608102801b)) (q (w 0x120c17f800c801f 0x1da41c4400d8002 0x762dd82ef0033 0xad438486950031) (w 0x1842dd801d0c46 0xe403d401980f6 0x18842488019003b 0x1ec3ff8417080a))))) (q (q (q (q (w 0x1884248801c8033 0x6420b84ef080a 0x340bc801f009e 0x130a00cc003018a) (w 0x6429082b1011a 0x1ac41940198006 0x144c271855f0ac2 0x3400f807b0032)) (q (w 0x77200cc003018a 0x7e432e87d300fe 0x177c2e085bf05ee 0x8200ec621080a) (w 0x187c17983930542 0x15bc419878b0faa 0x105c248801d02ce 0x1c000807b009e))) (q (q (w 0x340bc8019003e 0x1e2a003c003018a 0x120424b82e1078e 0x59c142801701c6) (w 0x1c27a84ef00c2 0x5e400f800100f6 0x6400180c5001a 0x1c0cb84de800f)) (q (w 0x314006801f00f6 0x1d12003c0190006 0x1fa4271855f0f4a 0x7c00c80070a26) (w 0xc062807b001a 0x405c8130800f 0x13ba003c0070006 0x7bc061400d84c2)))) (q (q (q (w 0x4d412e819102ee 0x46400080890d4e 0x4cc0b3800b02f2 0x1ec00180c5000e) (w 0x1c08c802d001a 0x37c146400b8006 0x28c08881b9010e 0x1c00581190172)) (q (w 0xe0008003018a 0x16ec1b585dd0cbd 0x1e29085d7104e 0x1f541a981830655) (w 0x2941b580fb0dea 0x14d442b85b5000e 0x1ec00085210bae 0x2e07f8012800f))) (q (q (w 0x120424b84050021 0x1d4c1b58017082e 0x403d874d0b0a 0x1f0c3ea400d814a) (w 0x460cf841303ea 0x19140b0823903fd 0x32403d86470c0a 0x342aa40138006)) (q (w 0xc4a006c00f003e 0xc5403d8219069e 0x115200bc0030452 0xc114807b0ba2) (w 0x1ec052801702ce 0x11bc00283bc802f 0x43c11d8013000b 0x131c36084fd033a)))))) (q (q (q (q (w 0x15742b381cf0abe 0x1ec00680170a56 0x240018229078a 0x382004c00f003e) (w 0x38c0b9819502b6 0x2940b380550e86 0x160c2aa85850996 0x36000807b0a5e)) (q (w 0x29403d8011000d 0x9a400f800d0cee 0xc00083e3046e 0x8a434540078012) (w 0x174005400d8006 0x417d83030582 0x67401740018006 0xc4c0b381570c8e))) (q (q (w 0x2940ed82290b42 0x2e03d80030192 0x131c087800502c9 0x1fa427e823b0452) (w 0x15742b381cf0abe 0xc03d800b0a56 0x1c0068001003e 0x8ec03c40018012)) (q (w 0x59c00185a10c66 0x1603d84c3033a 0x12003c0830005 0xc0038527042a) (w 0x4289851f0a2e 0xc10180148003 0xa000c01b0002 0xa000c001037a)))) (q (w 0x9cc000c0010632 0x1613880008007 0xb5c2d283db077d 0x180050002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h39 h40 h59 h61 h90 h95 h103 h109 h112 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2575504 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u90 Z1421 90),Z3327,(R u1 Z8 1)⟩,⟨(R u65 Z437 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3724,(R u65 Z437 65)⟩,⟨Z722,(R u112 Z2255 112),Z3946,Z722⟩,⟨(R (R (R Z1070 u81 81) u86 86) u87 87),(R u119 (R u117 Z2742 117) 119),Z4068,(R (R (R Z1070 u81 81) u86 86) u87 87)⟩⟩,⟨⟨(R u65 Z116 65),Z1481,Z3489,(R u65 Z116 65)⟩,⟨Z529,(R u40 (R u34 Z1906 34) 40),Z3830,Z529⟩,⟨Z782,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3977 u120 120),Z782⟩,⟨Z1192,(R u61 Z2931 61),Z4100,Z1192⟩⟩,⟨⟨(R u1 Z212 1),Z1530,Z3575,(R u1 Z212 1)⟩,⟨Z558,(R u109 Z2102 109),Z3896,Z558⟩,⟨Z814,(R u112 Z2370 112),(R Z4020 u87 87),Z814⟩,⟨Z1280,Z3003,(R Z4157 u115 115),Z1280⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1657 u95 95) u128 128),Z3661,(R u39 Z320 39)⟩,⟨(R u109 Z651 109),(R (R Z2195 u47 47) u59 59),(R Z3922 u87 87),(R u109 Z651 109)⟩,⟨Z924,(R (R Z2616 u55 55) u59 59),(R Z4046 u120 120),Z924⟩,⟨(R (R Z1367 u31 31) u59 59),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1427,Z3337,(R u65 Z25 65)⟩,⟨(R u65 Z449 65),(R (R Z1795 u103 103) u115 115),Z3771,(R u65 Z449 65)⟩,⟨(R (R Z747 u31 31) u47 47),Z2259,(R Z3955 u115 115),(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2767,Z4076,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1497 u95 95) u125 125),Z3496,(R u65 Z128 65)⟩,⟨Z542,(R u98 Z1950 98),Z3858,Z542⟩,⟨Z789,(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3981 u87 87),Z789⟩,⟨(R (R (R (R Z1231 u84 84) u86 86) u87 87) u120 120),(R (R Z2959 u123 123) u125 125),(R Z4118 u115 115),(R (R (R (R Z1231 u84 84) u86 86) u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z1542,Z3582,(R u65 Z237 65)⟩,⟨Z565,Z2114,Z3902,Z565⟩,⟨Z820,(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R Z4028 u87 87) u115 115),Z820⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z3092 u59 59) u64 64),Z4165,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1668 1) 34),Z3683,Z353⟩,⟨Z656,(R (R Z2219 u111 111) u123 123),Z3926,Z656⟩,⟨Z937,Z2652,Z4050,Z937⟩,⟨(R (R Z1390 u95 95) u123 123),Z3221,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1436 90),Z3439,(R u65 Z32 65)⟩,⟨(R Z507 u66 66),(R u98 Z1828 98),Z3787,(R Z507 u66 66)⟩,⟨(R (R Z773 u95 95) u111 111),(R u112 Z2266 112),(R Z3963 u87 87),(R (R Z773 u95 95) u111 111)⟩,⟨Z1182,(R u40 Z2871 40),Z4082,Z1182⟩⟩,⟨⟨(R Z165 u2 2),Z1503,Z3536,(R Z165 u2 2)⟩,⟨Z547,(R u40 (R u39 Z2021 39) 40),Z3866,Z547⟩,⟨Z805,(R u112 (R u109 Z2358 109) 112),Z3995,Z805⟩,⟨(R u90 Z1262 90),(R (R Z2964 u123 123) u125 125),Z4123,(R u90 Z1262 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1628 u31 31) u64 64),Z3616,(R (R Z298 u66 66) u86 86)⟩,⟨Z616,(R u98 Z2151 98),Z3907,Z616⟩,⟨(R u18 (R u1 Z833 1) 18),Z2488,(R Z4033 u87 87),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z3118 u123 123) u128 128),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R Z402 u104 104),(R u98 (R u65 Z1694 65) 98),Z3697,(R Z402 u104 104)⟩,⟨(R u109 Z660 109),Z2226,(R Z3936 u120 120),(R u109 Z660 109)⟩,⟨(R u18 Z972 18),(R (R (R (R Z2696 u84 84) u114 114) u115 115) u120 120),Z4057,(R u18 Z972 18)⟩,⟨Z1399,(R (R Z3226 u125 125) u128 128),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u61 Z1457 61),Z3464,(R u1 Z99 1)⟩,⟨Z519,(R (R Z1877 u45 45) u53 53),Z3799,Z519⟩,⟨Z777,Z2273,Z3967,Z777⟩,⟨Z1187,(R u61 Z2917 61),(R Z4096 u120 120),Z1187⟩⟩,⟨⟨Z194,Z1515,Z3543,Z194⟩,⟨Z554,(R Z2089 u45 45),Z3874,Z554⟩,⟨(R u112 Z810 112),(R u109 Z2365 109),Z4015,(R u112 Z810 112)⟩,⟨(R u90 Z1271 90),Z2992,Z4151,(R u90 Z1271 90)⟩⟩,⟨⟨(R u39 Z310 39),Z1643,Z3620,(R u39 Z310 39)⟩,⟨Z621,(R u98 Z2161 98),Z3916,Z621⟩,⟨(R u18 Z890 18),(R u34 (R u18 Z2557 18) 34),Z4037,(R u18 Z890 18)⟩,⟨Z1355,(R Z3123 u128 128),Z1355,Z1355⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1731 98),Z3716,(R u1 Z420 1)⟩,⟨Z677,(R u112 Z2250 112),Z3940,Z677⟩,⟨Z1025,(R u117 Z2733 117),Z4063,Z1025⟩,⟨Z1404,Z3319,Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u90 Z1423 90),Z3328,(R u1 Z12 1)⟩,⟨(R u65 Z443 65),Z1746,Z3756,(R u65 Z443 65)⟩,⟨Z724,(R u112 Z2256 112),Z3947,Z724⟩,⟨(R u18 Z1077 18),(R u117 Z2745 117),Z4071,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1490,Z3491,(R u65 Z118 65)⟩,⟨Z530,(R u98 Z1936 98),Z3832,Z530⟩,⟨Z783,(R (R u109 Z2324 109) u111 111),Z3978,Z783⟩,⟨Z1197,Z2932,Z4101,Z1197⟩⟩,⟨⟨(R u1 Z213 1),(R u90 Z1533 90),Z3577,(R u1 Z213 1)⟩,⟨Z559,(R u109 Z2103 109),Z3897,Z559⟩,⟨(R u112 Z816 112),(R u112 Z2371 112),(R Z4021 u87 87),(R u112 Z816 112)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u90 Z3004 90),(R Z4162 u120 120),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z328,Z1659,Z3665,Z328⟩,⟨Z652,(R (R Z2196 u47 47) u59 59),Z3923,Z652⟩,⟨Z926,(R (R Z2619 u55 55) u59 59),Z4047,Z926⟩,⟨Z1370,Z3177,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1430,Z3339,(R u65 Z27 65)⟩,⟨(R u65 Z450 65),Z1799,Z3773,(R u65 Z450 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R u112 Z2261 112),(R Z3957 u120 120),(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2768,Z4077,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1498 u125 125),Z3498,(R u65 Z129 65)⟩,⟨Z543,(R Z1955 u104 104),Z3860,Z543⟩,⟨Z791,Z2329,Z3983,Z791⟩,⟨Z1235,(R (R Z2960 u123 123) u125 125),(R Z4120 u120 120),Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1545 90),Z3613,(R u65 Z238 65)⟩,⟨Z588,(R u34 Z2119 34),Z3903,Z588⟩,⟨(R u112 Z821 112),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),(R (R Z4030 u87 87) u120 120),(R u112 Z821 112)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z3093 u59 59) u64 64),Z4166,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z374,(R u34 (R u1 Z1669 1) 34),Z3684,Z374⟩,⟨(R u109 Z657 109),(R (R Z2221 u111 111) u123 123),Z3927,(R u109 Z657 109)⟩,⟨Z941,Z2656,Z4051,Z941⟩,⟨(R (R Z1392 u95 95) u123 123),Z3223,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1447,Z3445,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z512,(R u98 Z1839 98),Z3789,Z512⟩,⟨(R (R Z774 u95 95) u111 111),(R u112 Z2267 112),Z3964,(R (R Z774 u95 95) u111 111)⟩,⟨Z1184,(R u40 Z2878 40),(R Z4091 u115 115),Z1184⟩⟩,⟨⟨Z172,Z1504,Z3539,Z172⟩,⟨Z548,(R u40 Z2030 40),Z3868,Z548⟩,⟨Z806,(R u112 (R u109 Z2359 109) 112),(R Z4005 u115 115),Z806⟩,⟨(R u90 Z1265 90),Z2965,(R Z4141 u115 115),(R u90 Z1265 90)⟩⟩,⟨⟨Z300,(R (R Z1629 u31 31) u64 64),Z3617,Z300⟩,⟨Z618,(R u98 Z2154 98),(R Z3912 u115 115),Z618⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2513 u53 53),Z4034,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z3119 u123 123) u128 128),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z406,(R u98 (R u65 Z1695 65) 98),Z3703,Z406⟩,⟨(R u109 Z663 109),Z2227,Z3937,(R u109 Z663 109)⟩,⟨(R u18 Z981 18),(R u119 (R u117 Z2727 117) 119),(R Z4059 u115 115),(R u18 Z981 18)⟩,⟨Z1400,(R (R Z3227 u125 125) u128 128),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u61 Z1465 61),Z3465,(R u1 Z100 1)⟩,⟨Z522,(R u117 (R u109 Z1886 109) 117),Z3823,Z522⟩,⟨Z778,(R u109 Z2309 109),Z3968,Z778⟩,⟨Z1189,(R u61 Z2918 61),Z4097,Z1189⟩⟩,⟨⟨(R u1 Z205 1),Z1516,Z3559,(R u1 Z205 1)⟩,⟨Z555,(R u109 Z2091 109),Z3875,Z555⟩,⟨Z811,(R u112 Z2367 112),(R Z4017 u87 87),Z811⟩,⟨Z1273,(R u90 Z2995 90),(R (R Z4154 u115 115) u120 120),Z1273⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1654 u95 95) u128 128),Z3632,(R u39 Z315 39)⟩,⟨(R Z643 u45 45),Z2170,Z3917,(R Z643 u45 45)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u34 (R u18 Z2560 18) 34),Z4039,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u61 Z3125 61) 63),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1735 98),Z3719,(R u1 Z421 1)⟩,⟨Z701,Z2252,(R Z3943 u87 87),Z701⟩,⟨Z1037,(R u117 Z2736 117),Z4064,Z1037⟩,⟨Z1413,Z3321,Z1413,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1424 90),Z3333,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z446 65),(R u39 Z1763 39),Z3763,(R u65 Z446 65)⟩,⟨Z735,Z2257,Z3948,Z735⟩,⟨(R u18 Z1081 18),(R (R u117 Z2751 117) u125 125),(R Z4073 u115 115),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1495 u95 95) u125 125),Z3493,(R u65 Z125 65)⟩,⟨Z531,(R u98 Z1937 98),Z3848,Z531⟩,⟨Z785,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3979,Z785⟩,⟨Z1200,Z2946,Z4102,Z1200⟩⟩,⟨⟨(R u65 Z232 65),Z1536,Z3578,(R u65 Z232 65)⟩,⟨Z560,Z2106,(R Z3900 u87 87),Z560⟩,⟨(R u112 Z818 112),(R u112 Z2474 112),(R Z4023 u87 87),(R u112 Z818 112)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3071,(R Z4163 u120 120),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z331,(R u34 (R u1 Z1663 1) 34),Z3670,Z331⟩,⟨(R u109 Z653 109),(R (R Z2217 u111 111) u123 123),Z3924,(R u109 Z653 109)⟩,⟨Z934,(R (R Z2620 u55 55) u59 59),Z4048,Z934⟩,⟨Z1381,(R u61 Z3184 61),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z1432 90),Z3352,(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R u34 Z1813 34),Z3774,(R u65 Z452 65)⟩,⟨(R (R Z749 u31 31) u47 47),(R u112 Z2262 112),Z3958,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u117 Z2787 117),Z4078,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1499 u95 95) u125 125),Z3517,(R u65 Z130 65)⟩,⟨Z544,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3861,Z544⟩,⟨Z794,(R u112 (R u109 Z2356 109) 112),Z3985,Z794⟩,⟨Z1247,(R (R Z2961 u123 123) u125 125),Z4121,Z1247⟩⟩,⟨⟨(R u65 Z239 65),Z1606,Z3614,(R u65 Z239 65)⟩,⟨Z590,(R u98 Z2145 98),Z3904,Z590⟩,⟨(R u112 Z822 112),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),(R Z4031 u87 87),(R u112 Z822 112)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z3094 u59 59) u64 64),Z4167,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z387,(R u98 (R u65 Z1689 65) 98),Z3686,Z387⟩,⟨Z658,(R (R Z2222 u111 111) u123 123),Z3929,Z658⟩,⟨(R (R (R (R Z965 u81 81) u84 84) u87 87) u115 115),Z2673,Z4052,(R (R (R (R Z965 u81 81) u84 84) u87 87) u115 115)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3224 u125 125) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,(R u61 Z1454 61),Z3460,Z88⟩,⟨Z513,(R Z1850 u104 104),Z3791,Z513⟩,⟨(R (R Z775 u95 95) u111 111),(R u112 Z2268 112),Z3965,(R (R Z775 u95 95) u111 111)⟩,⟨Z1185,(R (R Z2881 u55 55) u64 64),(R Z4092 u115 115),Z1185⟩⟩,⟨⟨Z174,Z1510,Z3540,Z174⟩,⟨Z550,Z2064,Z3870,Z550⟩,⟨(R u112 Z807 112),(R u109 Z2361 109),(R Z4009 u120 120),(R u112 Z807 112)⟩,⟨(R u90 Z1267 90),Z2977,(R Z4145 u120 120),(R u90 Z1267 90)⟩⟩,⟨⟨Z308,(R (R Z1630 u31 31) u64 64),Z3618,Z308⟩,⟨Z619,(R u98 Z2157 98),(R Z3914 u120 120),Z619⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2538 u81 81) u114 114) u115 115),Z4035,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 Z1337 90),(R (R Z3120 u123 123) u128 128),(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩,⟨⟨(R u1 Z411 1),(R u34 (R Z1729 u2 2) 34),Z3704,(R u1 Z411 1)⟩,⟨(R u109 Z664 109),Z2231,Z3938,(R u109 Z664 109)⟩,⟨(R u18 Z985 18),(R u119 (R u117 Z2729 117) 119),(R Z4061 u120 120),(R u18 Z985 18)⟩,⟨Z1401,Z3317,Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u61 Z1467 61),Z3467,(R u1 Z102 1)⟩,⟨Z524,(R u109 Z1887 109),Z3826,Z524⟩,⟨Z779,(R u109 Z2311 109),Z3970,Z779⟩,⟨Z1190,(R u61 Z2919 61),Z4098,Z1190⟩⟩,⟨⟨(R u1 Z206 1),(R u90 Z1527 90),Z3560,(R u1 Z206 1)⟩,⟨Z556,Z2093,Z3881,Z556⟩,⟨(R u112 Z812 112),(R u112 Z2368 112),(R Z4018 u87 87),(R u112 Z812 112)⟩,⟨Z1274,Z2997,(R Z4155 u115 115),Z1274⟩⟩,⟨⟨Z317,(R (R Z1655 u95 95) u128 128),Z3637,Z317⟩,⟨Z647,(R (R Z2191 u47 47) u59 59),Z3918,Z647⟩,⟨Z917,(R u34 (R u18 Z2561 18) 34),Z4042,Z917⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u61 Z3128 61) 63),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1736 98),Z3721,(R u1 Z423 1)⟩,⟨Z705,Z2253,Z3944,Z705⟩,⟨(R Z1048 u53 53),(R u119 (R u117 Z2738 117) 119),Z4065,(R Z1048 u53 53)⟩,⟨Z1414,Z3324,Z1414,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1426,Z3335,(R u65 Z24 65)⟩,⟨(R u65 Z447 65),Z1781,Z3765,(R u65 Z447 65)⟩,⟨(R Z745 u31 31),Z2258,Z3950,(R Z745 u31 31)⟩,⟨(R u18 Z1082 18),Z2753,(R Z4075 u120 120),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1496 u95 95) u125 125),Z3495,(R u65 Z127 65)⟩,⟨Z539,(R u98 Z1948 98),Z3854,Z539⟩,⟨Z788,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3980,Z788⟩,⟨Z1202,Z2948,Z4116,Z1202⟩⟩,⟨⟨(R u65 Z233 65),(R u90 Z1539 90),Z3579,(R u65 Z233 65)⟩,⟨Z562,(R u109 Z2109 109),Z3901,Z562⟩,⟨(R u112 Z819 112),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R Z4026 u87 87),(R u112 Z819 112)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3091,(R Z4164 u120 120),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u34 (R u1 Z1666 1) 34),Z3680,(R (R Z349 u87 87) u103 103)⟩,⟨(R u109 Z654 109),(R Z2218 u111 111),Z3925,(R u109 Z654 109)⟩,⟨Z935,Z2647,Z4049,Z935⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3203 u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1433 90),Z3395,(R u65 Z30 65)⟩,⟨Z455,(R u98 Z1827 98),Z3784,Z455⟩,⟨(R (R Z750 u31 31) u47 47),Z2265,Z3960,(R (R Z750 u31 31) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2805 u86 86) u114 114) u120 120),Z4081,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z139,Z1500,Z3521,Z139⟩,⟨Z545,(R u40 (R u39 Z2014 39) 40),Z3864,Z545⟩,⟨Z804,(R u112 (R u109 Z2357 109) 112),Z3987,Z804⟩,⟨(R Z1260 u26 26),(R Z2963 u125 125),Z4122,(R Z1260 u26 26)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1617,Z3615,(R (R Z296 u66 66) u86 86)⟩,⟨Z613,(R u98 Z2148 98),Z3905,Z613⟩,⟨(R u112 Z823 112),(R (R u112 (R Z2487 u104 104) 112) u128 128),(R Z4032 u87 87),(R u112 Z823 112)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z3096 u59 59) u64 64),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R Z401 u104 104),(R u98 (R u65 Z1692 65) 98),Z3688,(R Z401 u104 104)⟩,⟨(R u109 Z659 109),Z2223,(R Z3934 u115 115),(R u109 Z659 109)⟩,⟨(R (R (R (R Z966 u81 81) u84 84) u87 87) u115 115),(R (R (R (R Z2695 u84 84) u114 114) u115 115) u120 120),Z4054,(R (R (R (R Z966 u81 81) u84 84) u87 87) u115 115)⟩,⟨Z1394,(R (R Z3225 u125 125) u128 128),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u61 Z1456 61),Z3463,(R u1 Z89 1)⟩,⟨Z518,Z1852,Z3792,Z518⟩,⟨(R (R Z776 u95 95) u111 111),Z2269,Z3966,(R (R Z776 u95 95) u111 111)⟩,⟨Z1186,Z2912,(R Z4095 u120 120),Z1186⟩⟩,⟨⟨Z185,Z1514,Z3542,Z185⟩,⟨Z551,Z2080,Z3872,Z551⟩,⟨Z808,(R u109 Z2363 109),Z4011,Z808⟩,⟨(R u90 Z1268 90),(R Z2990 u26 26),Z4147,(R u90 Z1268 90)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1631 u31 31) u64 64),Z3619,(R u39 Z309 39)⟩,⟨Z620,(R u98 Z2160 98),Z3915,Z620⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u18 Z2551 18) 34),Z4036,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1341,(R (R Z3122 u123 123) u128 128),Z1341,Z1341⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1730 98),Z3706,(R u1 Z417 1)⟩,⟨Z665,Z2233,Z3939,Z665⟩,⟨Z1023,(R u119 (R u117 Z2730 117) 119),Z4062,Z1023⟩,⟨Z1402,Z3318,Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1478,Z3488,(R u1 Z103 1)⟩,⟨Z525,(R u117 (R u109 Z1898 109) 117),Z3829,Z525⟩,⟨Z780,(R u109 Z2320 109),(R Z3975 u115 115),Z780⟩,⟨Z1191,(R u61 Z2930 61),Z4099,Z1191⟩⟩,⟨⟨(R u1 Z211 1),Z1529,Z3572,(R u1 Z211 1)⟩,⟨Z557,(R u109 Z2096 109),Z3895,Z557⟩,⟨(R u112 Z813 112),(R u112 Z2369 112),(R Z4019 u87 87),(R u112 Z813 112)⟩,⟨Z1277,(R u90 Z2998 90),(R Z4156 u115 115),Z1277⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1656 u95 95) u128 128),Z3639,(R u39 Z318 39)⟩,⟨(R u109 Z648 109),(R (R Z2193 u47 47) u59 59),Z3919,(R u109 Z648 109)⟩,⟨Z922,(R (R Z2615 u55 55) u59 59),(R Z4044 u115 115),Z922⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 (R u61 Z3137 61) 63),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1739 98),Z3722,(R u1 Z426 1)⟩,⟨Z720,(R u112 Z2254 112),Z3945,Z720⟩,⟨(R u117 Z1069 117),(R u119 (R u117 Z2739 117) 119),Z4066,(R u117 Z1069 117)⟩,⟨(R Z1418 u26 26),Z3325,(R Z1418 u26 26),(R Z1418 u26 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

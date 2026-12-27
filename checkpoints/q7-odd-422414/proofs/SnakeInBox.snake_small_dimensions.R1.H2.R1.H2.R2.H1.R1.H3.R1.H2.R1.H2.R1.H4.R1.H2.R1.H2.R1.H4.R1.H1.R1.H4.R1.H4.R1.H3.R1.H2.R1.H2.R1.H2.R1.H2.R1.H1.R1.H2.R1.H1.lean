import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524477583) (lf 14295916693) (lf 3342661)) (node (lf 113811198828687) (lf 66524279136281) (lf 6376054863) (lf 128653330300956)) (node (lf 32437673631771) (lf 11953940565911115726914) (lf 129758144315562) (lf 16107044918)) (node (lf 811043) (lf 1679501) (lf 2039929) (lf 136355548954736))) (node (node (lf 11208351879) (lf 132504104607917) (lf 972895731106496662) (lf 3309941)) (node (lf 10403111059) (lf 67624059232283) (lf 133056343859362) (lf 133051511095326)) (node (lf 120409073868939) (lf 118211393151111) (lf 7584211023) (lf 119859653066816)) (node (lf 127005338427527) (lf 114363102445710) (lf 8255266907) (lf 127005338427527))) (node (node (lf 11476770955) (lf 63225878437907) (lf 136903762043081) (lf 126453501706256)) (node (lf 30238650343447) (lf 103916399665309) (lf 127558852821190) (lf 14631067738)) (node (lf 10805829775) (lf 15638143177) (lf 132507057660081) (lf 13825253454)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 8658034801) (lf 8560118009301034123400))) (node (node (lf 1171471) (lf 12416622741) (lf 120410617757850) (lf 126454038577176)) (node (lf 3246879176145877778452) (lf 1532079) (lf 136904835670185) (lf 14362722390)) (node (lf 35736342732817) (lf 129206509461643) (lf 133605898215603) (lf 131956025983066)) (node (lf 3020251149) (lf 133605361361107) (lf 3227941) (lf 3020251149)))) (node (node (node (lf 1204363) (lf 792729753094504590) (lf 1745045) (lf 3211601)) (node (lf 97316511015049) (lf 136902151184565) (lf 70375053131856) (lf 10940039198)) (node (lf 50029859659787) (lf 14228750536) (lf 13429720636300764741676) (lf 12482797626)) (node (lf 1859747) (lf 61028331806791) (lf 576527280542253112) (lf 1859747))) (node (node (lf 13356032135) (lf 132503030800529) (lf 1777753) (lf 3219847)) (node (lf 14161240211) (lf 549471593488007194) (lf 893029) (lf 1335350)) (node (lf 1286173) (lf 1035941177416278150) (lf 13503521126143666995278) (lf 131954281152576)) (node (lf 3288670247) (lf 44535523123217) (lf 2007277) (lf 3288670247))) (node (node (lf 13624270987) (lf 133602810945683) (lf 136903761928345) (lf 136349106503696)) (node (lf 47830836371463) (lf 12685107357) (lf 1908841) (lf 15704809578)) (node (lf 18144022470681) (lf 1663051) (lf 132506990543024) (lf 133054732320846)) (node (lf 10994736873683535806474) (lf 941365585509941392) (lf 8657969217) (lf 10994736873683535806474))) (node (node (lf 96216999387275) (lf 16443154581) (lf 14698520733) (lf 136349643374616)) (node (lf 119307280507017) (lf 1581121) (lf 1117024664621220008) (lf 15704899690)) (node (lf 4362346521) (lf 1053962173263995018) (lf 133605831098546) (lf 15704342629)) (node (lf 12684992683) (lf 133605092909203) (lf 3162407) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 35737416572945) (lf 423386749323591702) (lf 3162467)) (node (lf 7674638247921714299016) (lf 136902151184537) (lf 576512435256164384) (lf 105563719991326)) (node (lf 120407194837147) (lf 98530627489893313900199942) (lf 132507057873069) (lf 126456320278586)) (node (lf 1482915) (lf 4058707078566841466894) (lf 136905574121688) (lf 1482915))) (node (node (lf 110511187435657) (lf 8855301943827497320592) (lf 5973401625) (lf 86871082516496)) (node (lf 46731190542357) (lf 12550824107) (lf 61029808365607) (lf 12886237248)) (node (lf 12684894365) (lf 5973352521) (lf 62129856716849) (lf 14362001475)) (node (lf 12416524455) (lf 7583965261) (lf 16376496316) (lf 12416524455))) (node (node (lf 7453250302387237781643) (lf 1089970077883973778) (lf 1794139) (lf 11678187544)) (node (lf 118207768879251) (lf 12953559213) (lf 132506789404873) (lf 16241680498)) (node (lf 18144022437905) (lf 99740291179273090748661770) (lf 67627817787443) (lf 126458199326806)) (node (lf 129205167055019) (lf 63228026200147) (lf 3227907) (lf 129205167055019))) (node (node (lf 96217938927759) (lf 30790016974886) (lf 119860996178076) (lf 10469425180)) (node (lf 7969714099905612644488) (lf 576496490189815840) (lf 4501501009324950700106) (lf 12482723894)) (node (lf 88521223381137) (lf 14027432139) (lf 16712114419) (lf 128658296356966)) (node (lf 15906250925) (lf 5973385299) (lf 3326251) (lf 15906250925)))) (node (node (node (lf 10134560903) (lf 132503030849705) (lf 119311441748119) (lf 3244397)) (node (lf 1204243) (lf 1116998273120764056) (lf 106993846205060452603936802) (lf 119857371365406)) (node (lf 120409073885339) (lf 127008023060679) (lf 16175177901) (lf 136351925076026)) (node (lf 98967590600866) (lf 113813078204559) (lf 1121530463204868280) (lf 98967590600866))) (node (node (lf 2885787659) (lf 32439284441139) (lf 8120901657) (lf 105562780467216)) (node (lf 99516339658901) (lf 35738222026805) (lf 128108608643271) (lf 13825761358)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 4722875450107926216752) (lf 16107044931)) (node (lf 15637815465) (lf 132505178595533) (lf 1007727) (lf 15637815465))) (node (node (lf 95118293082253) (lf 12416622771) (lf 4501428942383386017818) (lf 10201096216)) (node (lf 118208171532423) (lf 7084401006900703232156) (lf 128108608430249) (lf 12483674170)) (node (lf 2214846481) (lf 113813212455051) (lf 549502933931802674) (lf 136353804124246)) (node (lf 8633913991695816810658) (lf 102158438002440724053245970) (lf 3178773) (lf 8633913991695816810658))) (node (node (lf 113811198697611) (lf 1515577) (lf 778271) (lf 113260167282716)) (node (lf 7969822190145161560200) (lf 614467) (lf 130307900137643) (lf 14362001462)) (node (lf 864779649745649816) (lf 1712333) (lf 16443662517) (lf 131957099724906)) (node (lf 8707709976289488486540) (lf 7852433429) (lf 3178821) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 11879702671) (lf 1777877) (lf 3342663)) (node (lf 6420178585566483398790) (lf 35737953542169) (lf 6376054815) (lf 131951865233436)) (node (lf 50029859676187) (lf 1679561) (lf 1062978719843958954) (lf 16241279030)) (node (lf 1368227) (lf 15906480269) (lf 66527500640313) (lf 136355683172466))) (node (node (lf 13355835527) (lf 132503030833297) (lf 118761685926038) (lf 3342709)) (node (lf 12013723795) (lf 549472143847866410) (lf 133056612294818) (lf 136350046027806)) (node (lf 6862900449933387776138) (lf 127007486173319) (lf 7449960551) (lf 12885729344)) (node (lf 783718705347707014) (lf 113813011087502) (lf 8255266875) (lf 783718705347707014))) (node (node (lf 13624254603) (lf 92487031319405306755432466) (lf 119311441666201) (lf 128652524994576)) (node (lf 47830836387863) (lf 12685107381) (lf 127558852821158) (lf 15435874339)) (node (lf 10671546511) (lf 14564270217) (lf 132506789224625) (lf 126457662455886)) (node (lf 1400875) (lf 132505178579089) (lf 1056889) (lf 1400875))) (node (node (lf 43432789811215) (lf 16443187381) (lf 1794261) (lf 128653061865496)) (node (lf 3246879176145877778440) (lf 1532063) (lf 1117024664621465768) (lf 14631157850)) (node (lf 2214830097) (lf 129207314768011) (lf 134156727894226) (lf 133055537627226)) (node (lf 3288702989) (lf 133604958691475) (lf 3260709) (lf 3288702989)))) (node (node (node (lf 1335435) (lf 1450033) (lf 16443416725) (lf 3162451)) (node (lf 114910844559503) (lf 136901614280857) (lf 51682952740896) (lf 11678236702)) (node (lf 50031738740763) (lf 1630279) (lf 13429734148748914294828) (lf 113262180548666)) (node (lf 10773348927599370633250) (lf 61028197556295) (lf 576527279736946744) (lf 10773348927599370633250))) (node (node (lf 7305658333200028598407) (lf 132504104607889) (lf 5973401685) (lf 3244411)) (node (lf 14161436819) (lf 12685107379) (lf 958565) (lf 12482723875)) (node (lf 270233571774644244) (lf 1035945575462789254) (lf 1974385) (lf 133053792796736)) (node (lf 3825606697) (lf 7583965263) (lf 16443613373) (lf 3825606697))) (node (node (lf 11476885643) (lf 133603213598867) (lf 1117012018962530504) (lf 85772107743256)) (node (lf 47832447049751) (lf 106115557138589) (lf 66528037642343) (lf 16107044899)) (node (lf 18144022470673) (lf 50033081294923) (lf 132506722107568) (lf 136353267253326)) (node (lf 129204361732267) (lf 1080978823225868432) (lf 1056833) (lf 129204361732267))) (node (node (lf 113809185431691) (lf 9002857885867424759956) (lf 1794205) (lf 86871887822876)) (node (lf 101715094446217) (lf 576496490458316848) (lf 1925227) (lf 16107552880)) (node (lf 4362346513) (lf 1679437) (lf 2007157) (lf 16107044965)) (node (lf 15906218155) (lf 133605361344659) (lf 3309863) (lf 15906218155)))) (node (node (node (lf 2617319431) (lf 62126769446953) (lf 423386749323493398) (lf 3309923)) (node (lf 7674638256168252850316) (lf 136901614182553) (lf 70374650413088) (lf 10603749406)) (node (lf 102814874558611) (lf 118211393167559) (lf 15906726093) (lf 128655343566906)) (node (lf 1417385) (lf 4058707078016750108686) (lf 136905574121656) (lf 1417385))) (node (node (lf 900812294115631238) (lf 8855301943827497287824) (lf 66526426882073) (lf 11678122000)) (node (lf 10182981059645553156114) (lf 12550758555) (lf 495453140528414790) (lf 548899)) (node (lf 10537312397) (lf 14027399367) (lf 62129722499121) (lf 14630469699)) (node (lf 15637749927) (lf 7583965257) (lf 1056891) (lf 15637749927))) (node (node (lf 42333143965709) (lf 4094074931) (lf 549490837693284426) (lf 10200989720)) (node (lf 118208171548823) (lf 12953559197) (lf 132506789404841) (lf 16643981347)) (node (lf 35736342749209) (lf 99740291233316286277107722) (lf 64329148424243) (lf 128657222615126)) (node (lf 129204361715851) (lf 63228026216531) (lf 3285391) (lf 129204361715851))) (node (node (lf 113810124972175) (lf 30790016974870) (lf 778331) (lf 102265050841116)) (node (lf 7969822190145161576596) (lf 12953559217) (lf 4501501008774590709802) (lf 12885426230)) (node (lf 106113677893785) (lf 1679563) (lf 136905641320661) (lf 131956831289446)) (node (lf 12684992653) (lf 7852433491) (lf 3162419) (lf 12684992653)))) (node (node (node (lf 11208302727) (lf 106114751783057) (lf 119311441649815) (lf 3244399)) (node (lf 3422724115) (lf 1116998273120665752) (lf 106994141370980030466244642) (lf 126454441230366)) (node (lf 120407194820755) (lf 118210990497927) (lf 1080994218401956012) (lf 12885450816)) (node (lf 1368103) (lf 114363102478534) (lf 8255332459) (lf 1368103))) (node (node (lf 5033385995) (lf 32439284424723) (lf 103972048106303450790821912) (lf 9664225296)) (node (lf 117108525703317) (lf 35738222026797) (lf 128108608643239) (lf 14362001443)) (node (lf 1302559) (lf 14564335817) (lf 4722875450107657584688) (lf 16643981379)) (node (lf 12416524425) (lf 114912858316945) (lf 1007711) (lf 12416524425))) (node (node (lf 112710479126669) (lf 12685058227) (lf 14698569931) (lf 113259898847256)) (node (lf 711652314142883974) (lf 1581243) (lf 136905372803273) (lf 12886327360)) (node (lf 4362346527) (lf 129207314784459) (lf 549502383035138098) (lf 14630559834)) (node (lf 8633859947400709554314) (lf 120410953392339) (lf 3293461) (lf 8633859947400709554314))) (node (node (lf 96217938911367) (lf 35737953558569) (lf 6376087639) (lf 117658213859356)) (node (lf 1269787) (lf 680003) (lf 129207851638955) (lf 14630469686)) (node (lf 319523) (lf 15906513101) (lf 16712114389) (lf 133056611369066)) (node (lf 11879702699) (lf 14564368595) (lf 3195205) (lf 11879702699))))) (node (node (node (node (lf 1204359) (lf 11745452175) (lf 16443449557) (lf 3162443)) (node (lf 7600842271574514024582) (lf 66524816023577) (lf 6375989279) (lf 133051376877596)) (node (lf 50029725442067) (lf 1745097) (lf 129207784521898) (lf 16643981366)) (node (lf 1400995) (lf 1695823) (lf 576527280542384216) (lf 1400995))) (node (node (lf 11208417415) (lf 106114751733905) (lf 118761685827734) (lf 3252619)) (node (lf 14161207443) (lf 549472143847866394) (lf 827491) (lf 1425443)) (node (lf 8043492070650799079562) (lf 127008023044231) (lf 7449960527) (lf 126456722931776)) (node (lf 1035920284480454790) (lf 1712209) (lf 8255135803) (lf 1035920284480454790))) (node (node (lf 10403045515) (lf 102816485367955) (lf 136903762043033) (lf 131951059927056)) (node (lf 47832447000599) (lf 103916399599773) (lf 127558852591782) (lf 15436374118)) (node (lf 720663361889681550) (lf 15638012041) (lf 132506990739664) (lf 128656685744206)) (node (lf 58827831877675) (lf 132505178546321) (lf 8658034753) (lf 58827831877675))) (node (node (lf 43432789794823) (lf 12685058197) (lf 14698586269) (lf 131951596797976)) (node (lf 101715631349911) (lf 1433759) (lf 1080992019110232232) (lf 1425509)) (node (lf 4362346525) (lf 1053962173398221003) (lf 134156727894194) (lf 136354072559706)) (node (lf 7315267629) (lf 133605361377491) (lf 3309861) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 1761367) (lf 3293529)) (node (lf 6493974569610265067656) (lf 106115288604825) (lf 70375053131808) (lf 10603642910)) (node (lf 87421711769747) (lf 56630687948871) (lf 16175177963) (lf 117660227125306)) (node (lf 1384611) (lf 4058707078566841499718) (lf 136905641238745) (lf 1384611))) (node (node (lf 84122371432583) (lf 7084346957107568115856) (lf 5973401673) (lf 83572547584016)) (node (lf 7748434236364146507923) (lf 12685107371) (lf 1892455) (lf 12483584058)) (node (lf 270233571774644236) (lf 1646665) (lf 62129856913489) (lf 136352327729216)) (node (lf 7046832169) (lf 5436465169) (lf 2007229) (lf 7046832169))) (node (node (lf 13624369291) (lf 837768498751226002) (lf 977398781112287384) (lf 86871619387416)) (node (lf 47832446984199) (lf 12953559221) (lf 108807456308923179341512744) (lf 16107462768)) (node (lf 35736342749213) (lf 58829979639883) (lf 1085497268139327664) (lf 119861129461846)) (node (lf 102815948431499) (lf 1728595) (lf 3162371) (lf 102815948431499))) (node (node (lf 96216999387271) (lf 31339772698647) (lf 1745053) (lf 10940022812)) (node (lf 119309428007049) (lf 576496490458316832) (lf 67627280851043) (lf 16241770610)) (node (lf 88521357631633) (lf 5436448843) (lf 13724904574675183108148) (lf 16241279077)) (node (lf 12685025453) (lf 981902380739747986) (lf 3244331) (lf 12685025453)))) (node (node (node (lf 2617434119) (lf 62126769446929) (lf 423386199232135190) (lf 3211625)) (node (lf 7674638256168252850312) (lf 864792845361676440) (lf 1859683) (lf 113260301500446)) (node (lf 120407060603027) (lf 127007486189767) (lf 15906726061) (lf 131953878499386)) (node (lf 1482921) (lf 114912858300615) (lf 136905573990584) (lf 1482921))) (node (node (lf 900812294652502150) (lf 8855301943827363070096) (lf 8120901717) (lf 9664118800)) (node (lf 86321931657363) (lf 846779546229620890) (lf 495453140528414758) (lf 1335363)) (node (lf 12684861589) (lf 14564270279) (lf 62129454063665) (lf 15435874371)) (node (lf 12416589993) (lf 7583965201) (lf 1056879) (lf 12416589993))) (node (node (lf 86321394720907) (lf 7852171315) (lf 549490837693284378) (lf 102264782405656)) (node (lf 118207768879239) (lf 12685058205) (lf 136904835915977) (lf 16644333688)) (node (lf 2214846489) (lf 120410416455883) (lf 549502933931933778) (lf 131955757547606)) (node (lf 129205167022219) (lf 50033618214931) (lf 3326211) (lf 129205167022219))) (node (node (lf 113811198713999) (lf 30790016876566) (lf 778327) (lf 105563585773596)) (node (lf 7969822186296669536392) (lf 869298094524989600) (lf 130307900334283) (lf 548918)) (node (lf 106113677893777) (lf 15906480331) (lf 136905641320629) (lf 133056342933606)) (node (lf 15906349229) (lf 7852466261) (lf 3277107) (lf 15906349229)))) (node (node (node (lf 13355786375) (lf 132503030849681) (lf 118211661586583) (lf 3285391)) (node (lf 12013707411) (lf 1531963) (lf 133606435250403) (lf 128653464518686)) (node (lf 120407194820747) (lf 127007083520135) (lf 7584211051) (lf 113262583201856)) (node (lf 10847144904496058220550) (lf 936862535504150670) (lf 8255332443) (lf 10847144904496058220550))) (node (node (lf 5033517067) (lf 63225878470707) (lf 136903762043093) (lf 113259361976336)) (node (lf 954862087519248530) (lf 35738222026781) (lf 128108608413863) (lf 14362632278)) (node (lf 10805829787) (lf 15638077641) (lf 132507057856721) (lf 117661569302606)) (node (lf 15637881001) (lf 132505178595529) (lf 909407) (lf 15637881001))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 14698504347) (lf 117657945423896)) (node (lf 963857191810515078) (lf 1581231) (lf 136905372803241) (lf 1425475)) (node (lf 35736342732825) (lf 129207314800843) (lf 134706483716307) (lf 126458467762266)) (node (lf 8633913990596238000266) (lf 133605092925651) (lf 3178789) (lf 8633913990596238000266))) (node (node (lf 113810124955783) (lf 35737953558553) (lf 6376087631) (lf 119857237147676)) (node (lf 17044376608787) (lf 811075) (lf 129758144512202) (lf 15435874358)) (node (lf 352291) (lf 14027432077) (lf 16712114357) (lf 136355146301546)) (node (lf 97318524510351) (lf 1745107) (lf 3227973) (lf 97318524510351))))) (node (node (node (node (lf 1335431) (lf 11745419407) (lf 2007253) (lf 3342667)) (node (lf 97316511015053) (lf 106115288703129) (lf 5973352481) (lf 136349911810076)) (node (lf 50031738724379) (lf 1745101) (lf 1941613) (lf 105565599039546)) (node (lf 1466531) (lf 61028331806795) (lf 576527280542384184) (lf 1466531))) (node (node (lf 13355901063) (lf 132504104607913) (lf 118211594469526) (lf 3187075)) (node (lf 12013756563) (lf 549472143847800858) (lf 860261) (lf 1425571)) (node (lf 8043618172539877081226) (lf 963883583378350214) (lf 7449927759) (lf 128655746220096)) (node (lf 1035923583015338118) (lf 5436465225) (lf 13946292525157864652858) (lf 1035923583015338118))) (node (node (lf 11476787339) (lf 133603213615283) (lf 136903762026649) (lf 133050571571216)) (node (lf 47830836371475) (lf 12685107373) (lf 127008761233574) (lf 15704342563)) (node (lf 1318945) (lf 8560262142083443769480) (lf 132506990739632) (lf 131955220676686)) (node (lf 58827831861259) (lf 1080978823360118984) (lf 1056881) (lf 58827831861259))) (node (node (lf 87420906365067) (lf 16443220149) (lf 1794253) (lf 133051108442136)) (node (lf 101715094462601) (lf 105565599940766) (lf 1117020816129196200) (lf 15436464230)) (node (lf 2214797329) (lf 981897982156300426) (lf 134156727763122) (lf 15435874405)) (node (lf 11879686315) (lf 120410953375891) (lf 3326245) (lf 11879686315)))) (node (node (node (lf 89070240874630) (lf 62126769446957) (lf 423386749323591750) (lf 3318163)) (node (lf 7674566190327676371080) (lf 136902151184553) (lf 70375053066272) (lf 102265185058846)) (node (lf 87421711769739) (lf 56630151012359) (lf 132507057873101) (lf 119859250413626)) (node (lf 1417379) (lf 4058707078566841499662) (lf 136905641238713) (lf 1417379))) (node (node (lf 92919001391241) (lf 8855301943827497320616) (lf 8120901719) (lf 85771570872336)) (node (lf 15944596496403) (lf 103916399648939) (lf 61029942616103) (lf 12885426211)) (node (lf 86322065875085) (lf 5973286983) (lf 62129856913457) (lf 13825065027)) (node (lf 11879653543) (lf 62127843434513) (lf 1941693) (lf 11879653543))) (node (node (lf 13624500363) (lf 1089973376486105250) (lf 1117012018828214424) (lf 10939990040)) (node (lf 87421443301523) (lf 106115557073053) (lf 136905372803303) (lf 16241279011)) (node (lf 2214846493) (lf 50033081278475) (lf 1990771) (lf 14362124374)) (node (lf 102816082649227) (lf 50033618231379) (lf 3187075) (lf 102816082649227))) (node (node (lf 113809185431687) (lf 252231819058266134) (lf 1679517) (lf 11678220316)) (node (lf 6789122479188201341064) (lf 576496490458251296) (lf 61030076604459) (lf 16644423800)) (node (lf 88521357598865) (lf 5436448781) (lf 13724918087123332661300) (lf 16643981413)) (node (lf 11879686285) (lf 1089990970819895442) (lf 3309867) (lf 11879686285)))) (node (node (node (lf 4765048839) (lf 132503030849709) (lf 119311441748167) (lf 3178861)) (node (lf 7674638256168252833928) (lf 1116998273120764072) (lf 63229100089443) (lf 117658348077086)) (node (lf 102814874558603) (lf 113812943986823) (lf 16175177933) (lf 133053390143546)) (node (lf 1482925) (lf 114912858300559) (lf 136904768684216) (lf 1482925))) (node (node (lf 1138699) (lf 1466419) (lf 8120901705) (lf 102264245534736)) (node (lf 117108257235091) (lf 1548349) (lf 495452590436827174) (lf 13825064995)) (node (lf 12684861581) (lf 15638012103) (lf 4722875450107926216784) (lf 15704342595)) (node (lf 11879653513) (lf 101553901283135817486237712) (lf 1056863) (lf 11879653513))) (node (node (lf 112710479093899) (lf 3825639445) (lf 549490837693218842) (lf 105563317338136)) (node (lf 118208171532435) (lf 12684992669) (lf 136904835915945) (lf 1425462)) (node (lf 35736342749201) (lf 129206509478091) (lf 549502933931933746) (lf 133055269191766)) (node (lf 6862972516324592599178) (lf 63228026183699) (lf 3350935) (lf 6862972516324592599178))) (node (node (lf 113810124955787) (lf 30239925518358) (lf 778319) (lf 10469531676)) (node (lf 7969822190145161576584) (lf 581699) (lf 130307900334251) (lf 13825065014)) (node (lf 106113677861009) (lf 13758980237) (lf 16443662549) (lf 136354877866086)) (node (lf 15906218125) (lf 5973385237) (lf 3350935) (lf 15906218125)))) (node (node (node (lf 10134610055) (lf 106114751766673) (lf 118761685926086) (lf 3277173)) (node (lf 14161191059) (lf 67624059232307) (lf 128658297348258) (lf 131951999451166)) (node (lf 120409073868947) (lf 127008023109831) (lf 7584211047) (lf 117660629778496)) (node (lf 127005338443943) (lf 114363102478478) (lf 8255332411) (lf 127005338443943))) (node (node (lf 9597722763) (lf 63225610002451) (lf 119311441764505) (lf 119856431841296)) (node (lf 1237015) (lf 12953559227) (lf 127008828350631) (lf 14630469667)) (node (lf 10805829783) (lf 14027399305) (lf 132507057856689) (lf 119860592590926)) (node (lf 15637749897) (lf 114912858284177) (lf 70376932360286) (lf 15637749897))) (node (node (lf 918828892453707914) (lf 12685090997) (lf 120410684874907) (lf 119856968712216)) (node (lf 1253401) (lf 1581215) (lf 132506789159081) (lf 13825851470)) (node (lf 2214830105) (lf 120410416439435) (lf 134706483716275) (lf 128657491050586)) (node (lf 1417261) (lf 118211795902611) (lf 3195173) (lf 1417261))) (node (node (lf 113811198697607) (lf 66524816023607) (lf 6376087583) (lf 126454307012636)) (node (lf 17044376608779) (lf 598083) (lf 129758144512170) (lf 15704342582)) (node (lf 417827) (lf 1941709) (lf 1117027414004367540) (lf 133057014022256)) (node (lf 11879702695) (lf 16443416787) (lf 3293509) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a3c2c3e5083d 0xe323c3c633042a 0xeac290838d88ee 0x147c29087428f13) (w 0x1b9c03a86408f17 0x60425a478d8a3e 0xcec184478f82f6 0xe8c199839e8f23)) (q (w 0x1e1e3c3853a8f27 0x1e56373851f0dd5 0xbba3cbc4390cc1 0x10e43324799857a) (w 0x11c041479b8f02 0x1e7e1dd839e8f3b 0x1e5c3bb47a180ea 0x1e8e10a82f08f2f))) (q (q (w 0x13023d2c33b089d 0x110c18447a7893a 0x1eae23c84908f53 0x16942df47ad82b6) (w 0x1ec613f82708f5f 0xe823d9c1b309d1 0xdc43c847b5803e 0x3a3dcc3a10f6f)) (q (w 0xc4c190830906b2 0xeec1df83088f77 0x1efe1ac83088f7b 0x18623e0c30b081d) (w 0xc0428485fd0c4a 0x17f61d284908a13 0x109230cc2bd0d05 0x168c38747c381aa)))) (q (q (q (w 0x148c3b947c58b42 0x1ee41d147c78a3a 0x1e1e26587868f73 0x1f2623984790d31) (w 0xbc424885830a75 0x61c125800e8b07 0x17ce31385f28f97 0x1f36199833b0849)) (q (w 0xc223e7c4cb0b15 0x1f4619983290772 0x16c23e9c2590499 0x15123eac1e903d6) (w 0xfec3db47d78a1a 0x1f6622285968f6f 0x13f23edc5710acd 0x136c2c847dd8a1a))) (q (q (w 0xb7c16e868a8fbf 0x1f8e35e800e8fc3 0x1f9636b80810ded 0x123a3f3c5cb0d21) (w 0x11ec34c47e988f2 0x1fb62e587068fd7 0x3a3f7c5cb0e41 0x1ac400746c18d82)) (q (w 0x1ab6356800e8fe3 0x179c18085d70c01 0x1fd618f839a8fe7 0x1ea23fbc35f0e39) (w 0x11d438f47a9887e 0x1cf404086e08ff3 0x47400747fb88ea 0x1aa400747fd8236))))) (q (q (q (q (w 0x1be413f87588d53 0x119c18447ff8e3e 0x1be421787049003 0x201614880f89007) (w 0x17d2403c4450b29 0x174e2f182430ba6 0xc022fac6bd0331 0x148434a46bd8bf2)) (q (w 0x175c2f348098d3e 0x95c30085d78316 0x15c42ca42578602 0x202e20e83a28bcf) (w 0x1fc2406c4750e19 0x145c2a2480f80ee 0x203e407871c9023 0x13fa409c5710ac9))) (q (q (w 0x11d42474815893a 0x206618983a0902f 0x164240dc3d308a9 0x145c2a4481d8ae2) (w 0x172c2e1872c903f 0x1b9c26786ea9043 0x102409a80bc9047 0x124041426584ca)) (q (w 0xc22412c3a10736 0x16943af482786e6 0x1a5a3e2c7c50e26 0x11fc3a647eb8fd6) (w 0x1a723f5c7eb0906 0x1a52414c69f0a3a 0x1d72415c69b0a4e 0x20be3ba882d87a6)))) (q (q (q (w 0x20c634a85250d39 0x20ce38882bd0cfd 0x20d634282bd0e2d 0x3a41bc6a7001d) (w 0x11e434b46b98d72 0x125c34e483988ea 0x11e4344483b8d42 0x1f463e8854a907b)) (q (w 0x20fe21f83df0845 0x21060d781b30a95 0x15242a3833d09cd 0x148c28f87789087) (w 0x1a6c080867e908b 0x170c3c048478e22 0xd042a548498b8e 0x1474374484b8676))) (q (q (w 0x10bc377484d8dd6 0x13441a3484f8dc2 0x7d42804851877a 0xc1c1e541f583d2) (w 0x65414c4853860a 0x8f415242998536 0x104023808c8537 0x215626585368083)) (q (w 0x215e0c98197052d 0x155242cc3210055 0x10e42c4485b879a 0x217e11e855690bb) (w 0x3a430c1bd068d 0xe82431c0d901ae 0x189c2e64865874a 0xce1a1803290cf)))))) (q (q (q (q (q (w 0x17362e785cd0001 0x21722e7c3330655 0x9c1d0485d8502 0xe8c2e7839e90d3) (w 0x21ae10582ee8b9f 0x9d2436c2b705d9 0x82c178486f8336 0x9f413f866890e3)) (q (w 0x1b5c13f86da90e7 0x21de23b86f690eb 0x162243cc4770e95 0xef4184487b8502) (w 0x7c050800e90fb 0x1fe413e865c90ff 0x12860c484a09103 0x220e025804d0a09))) (q (q (w 0xf22442c35d0745 0x221e2a38549067a 0x222602380490a09 0xbc2445c4750e79) (w 0x143427f488d84fe 0x11dc23c8694911f 0x224e15e82ec9123 0x9fc34848958b6e)) (q (w 0x226611e855a912f 0x222a400c4631001 0x20f4007488b88ee 0x226e0608272907b) (w 0x344210489d8502 0x8f4139489f8f52 0x228e23c868a9143 0x2002452c0bf04e9)))) (q (q (q (w 0x13442a248a78626 0x124e1da84929153 0x182a455c2b705dd 0x1812305c5f90c4e) (w 0x20441b46058c4e 0xd7423048ad80fa 0x22c6140872c915f 0xc22459c3150741)) (q (w 0xf9423048b587fa 0x22e618f83a2916f 0xc2245dc045073d 0x132c2c348bd8626) (w 0x940148426917f 0x230e20183089183 0x23161bc87cd0846 0x1a4446087fd08c1))) (q (q (w 0x1ac423984790e42 0xc4c1cd48c78ff2 0x1c7403e880e9193 0xe8c1bc88bc80fb) (w 0xf9c1ed807d073e 0x11e4390871d0d22 0x1fe4463847308ee 0x231e23c8690901f)) (q (w 0x1ac418f81a705ca 0x1c720d3c0290ff2 0x69e0d388cb88ee 0xca4466c3350845) (w 0x109c06b88c6919f 0x1fe4239872107ce 0x1c82463c00f034e 0x1ac446348d188e6))))) (q (q (q (q (w 0x11dc3fb8720918f 0x65c11a47f788e6 0x203c3fb88c6846b 0x1ede3db8424918f) (w 0x69c40787f91182 0x69c1d088c7004a 0x69e46588c70042 0x15142a481b909cd)) (q (w 0x13422e8368901f 0x7b416c445d86e6 0x234e1908426918f 0x216246ac37306d1) (w 0xc243f884250686 0x1ac41ed83e70f76 0x230a3ddc35506be 0x21662138423066a))) (q (q (w 0x1c741aa81a70f76 0xcd418441a788ee 0x23440d387f88f77 0x1a441f3807c834f) (w 0x1f623984790e42 0xe141cc87f9084e 0x22d20d3c8cb034e 0xe6c1bc84270f9a)) (q (w 0x1fe423b81a70e3a 0x8cc0c982309197 0xde445a88c48463 0x1f423042338626) (w 0xc843fe8233073e 0x69c35884790d22 0x11dc38e84730e42 0x202a03ec7f91196)))) (q (q (q (w 0x1ac443187f700ee 0x11dc38e84790d22 0x1fdc08e846100fa 0x1ac423c869110c6) (w 0x96414a407d80fa 0x16540de84e4834f 0x101c2c846b18b22 0x1f603e88d08fef)) (q (w 0xe82405c49509e1 0x1f43fc48c58286 0x193e327800e80fb 0xc0400088670bf1) (w 0x6360c6800e8bf3 0x1b8a3f9c7f30315 0x1b7a3fcc6e108f6 0xed4248486788ee))) (q (q (w 0x23461f284229197 0x158a3e1c7a90f85 0x23661f088d7880e 0xe6a46dc5b305d9) (w 0x10c424648dd86ba 0x23862dd85b311bf 0x238e27084410b21 0x23962c881bd0b29)) (q (w 0x9ca466c8cd084d 0x174c0c548e790ea 0x1dfc1f287608ba7 0x16c2474c59f0b4a) (w 0x16ec20842ad855a 0x23ae1b984608b77 0x1312476c5a51035 0x158a477c33d0666))))))) (q (q (q (q (q (q (w 0x171417648f1893a 0x23d62e485be91e7 0x151a2c2c56b0b09 0xeac1c748f7844e) (w 0xce401a48f98a42 0x23ee0dd8035803a 0x115a47ec4cf0a95 0xf3c2fc48ff8216)) (q (w 0xd3427945f987aa 0x132c21c858a9203 0xc241ed83669207 0x241e18f8426920b) (w 0x13f2026c04d1175 0x24261ab88bb8a26 0x14da485c0730741 0x314209490d8756))) (q (q (w 0x662488c651121f 0x143437549138a22 0x245e0658412922b 0x244248cc4cb1219) (w 0x132c48a4911888e 0x14343ca491b8966 0x53c337491d8b7e 0x24860aa8650923f)) (q (w 0x2472491c30d0825 0x149c2df491d8b4a 0x1b62493c6e7124b 0x1804180491d923a) (w 0x24a624e88d68c03 0x1e54495c4cb0965 0x244c358492d8dd6 0x1a9c489c24711ca)))) (q (q (q (w 0x244c3e98594925f 0x10f42b384230146 0x24b437349138ae6 0x24c60b482ec925b) (w 0x24b2499c7e10db5 0x24d6213830b0a1a 0x3c06d80770745 0x10fc49a80a30836)) (q (w 0x158c24a85670d4e 0x239c36b49358aee 0x8dc48e82db11cf 0x247621180bf08e6) (w 0x247249bc3a5091d 0x1bbc2bb8567126a 0x244e37186a71226 0x247634581550919))) (q (q (w 0x2474039850d0795 0xc1c21484470ca2 0x24d629e8590923b 0xe8c2b9891d0d62) (w 0x215248ec32b0736 0xe9437386eb0f2a 0xe6c37785070a1a 0x244c3fc891d0656)) (q (w 0x244e293891890ab 0x1bbc48cc507122a 0x2476373841f087a 0x1b6249cc4290d61) (w 0x111c497893b8f5e 0x1b5c186890f0ca2 0x1b9c293847d0ae6 0x159c28685731272))))) (q (q (q (q (w 0x7543e5492f8ae6 0x158c24a891a9273 0x1b7c18685270aee 0x1b8449786ef0dce) (w 0x215436f8329123a 0x1a2a42ac4630dc6 0x13d446b491b85c6 0xa9242ac855123b)) (q (w 0x40c345492f820e 0x107c0138422927b 0x25061d2839a927f 0x250e1cf80230735) (w 0xe8a4a2c3a50911 0x251e4698321003e 0x10f436f89130ddd 0x1ac24a4c93f128e))) (q (q (w 0x1bba488c50d1222 0xe8c18589111256 0xc1c4a183cb00de 0x14343ca86eb0dce) (w 0x246448886ee9257 0x1b5c49586df061a 0x12544a486e10dce 0x143437585770ac6)) (q (w 0x244628386e710aa 0x244421486b1109d 0x143437585771292 0x1fe4373850710aa) (w 0x141c28686eb1292 0x118c48e88550dce 0x2446219887a90ab 0x1baa42ac92910a9)))) (q (q (q (w 0x215642a850d0b8e 0x246649f8329083d 0x18cc48ec0730d15 0xe6c4a1832a9253) (w 0x25260ac848e9257 0x12324a5c4290911 0x144c184494d8852 0x115242ac855129f)) (q (w 0x56c34549518216 0x24362e3890c92a7 0x123a4aac30d081d 0xdfc1844957829e) (w 0x256e1d7853692b3 0x114a219c433081d 0x144c45a495d8692 0x213c246485590aa))) (q (q (w 0x25861d5848892bf 0x6c42cb49638dbe 0xe7a4b2c4d70986 0xa4193491d923a) (w 0x131a4b3c4c10986 0x1ecc26349698646 0x133c2c847b38982 0xeac4a5891892d7)) (q (w 0x25be1d5894a92db 0x14040238379073d 0x1f540eb497186ae 0x1a9c4b88571055a) (w 0x1a2a4b8c3570a02 0x218c06889219242 0x24ca431c6a7001e 0x25c24b9c15902d6)))))) (q (q (q (q (q (w 0xd24280497190aa 0x19bc0af848c92eb 0x10a4222865108de 0xc2423989711232) (w 0x108c0a7894c92e3 0x1ff443f868b1146 0x1a9c4a3839f009a 0x1b7c433896c8ffb)) (q (w 0x11a41bc866f0ffa 0x25c437188eb06b6 0xaa23fec6eb0612 0x53c246487f8216) (w 0x25c64b9863292db 0x24aa4bbc02d011d 0x1fe44b1497986ae 0xde440084291256))) (q (q (w 0xc242b886b106e6 0x1fe637585c70ffa 0x20a2ffc5ff0601 0x113c1dd804701a6) (w 0x107c213839b0746 0x13f424a84b30616 0x21541ab89470a02 0x16142b1444f8612)) (q (w 0x1b9c26585c1092a 0x170424445858dd6 0x24641d584290ffb 0x1e54239844f0dbe) (w 0x1bac3fc86ef0996 0xde4495444f8dce 0x1614496494786ae 0x213c4a386df061a)))) (q (q (q (w 0x113c37086ef0dce 0x1fe418488010dc6 0x10d40f28508889f 0x1ff429b853b086e) (w 0x132c2e086e50dba 0x5540b4893283cb 0x194429dc48d0a13 0x24a23fcc4450b0b)) (q (w 0x19423fec15b02d6 0x10a421c842301a2 0x251e1dc880e9253 0x7d42a284dd0331) (w 0x16c41b9837904b6 0x203a4b1c5710ace 0x1a9c4b1897b86f2 0x113e227830910aa))) (q (q (w 0xe42353c5c30911 0x182c180496380c6 0x25f617786da8c17 0x56436d822b0c65) (w 0x25cc247497f82b6 0x26061d283c10c66 0x19bc36c85a5125d 0x16c423682b70556)) (q (w 0x260e06582728557 0x1b624c2c12108c1 0x169447f491b9236 0x261e18684b291ff) (w 0x26262d2810708ad 0x246a4c5c577089d 0xaaa48dc103020e 0x159c11b844f10aa))))) (q (q (q (q (w 0x118c37142ab9316 0xd9a155c44f0556 0x113e27f84fd009e 0x12ca4c5c9570cdd) (w 0xe94353498d8a4e 0x235c413498f901e 0x2154155849d09fa 0x209e18f841e8557)) (q (w 0xbc24c8c4cf0a89 0x62424f499384fa 0x68e0c181a2893f 0x942251c1890945) (w 0x6140eb4251830e 0x7660c281d883af 0x76a0eec18503b9 0x60c0d241db830a))) (q (q (w 0x93e0c3824e834b 0x1e2a126c1870499 0x61c3e9478d8f1a 0x1de03b88ac8fa7) (w 0x13320e4c17d0391 0x12ac2b644cd894e 0x1eb62e587ac8adb 0xd421a9c2f906a5)) (q (w 0x12ac2b7435185f2 0x5fe0bf82428957 0xf62121c4a90a15 0x5ec0ce43d985f6) (w 0x67617b831082f7 0x126a188c1810931 0x1fec41c41818302 0x126e068883e8933)))) (q (q (q (w 0x2172254c31510a1 0x171c465450b8b86 0x1e1e28f87868adf 0x1232209c4750825) (w 0x11dc24847fb8b96 0x17e617d85f8907f 0x14da428c5c71225 0x11cc22a485d8b8e)) (q (w 0x232e2428962915b 0x243a481c5c31205 0x17142c1490f8862 0x244e21786a68b07) (w 0x2249c5c70925 0x174400045d58baa 0x17462ee818a8003 0x62a2eec5df0315))) (q (q (w 0x178c0c545df8bc2 0x62e2f2818a8bc3 0x14a2180c5fb0601 0x18ac2d345298c36) (w 0x178e31386108b4f 0x17722f2c6270bd1 0x18a418045dd8c52 0x631280008603)) (q (w 0x17822efc6250bbd 0x183c2ed45e18c3a 0x17a6307860c8bb7 0x17c22fdc60f0bfd) (w 0x17dc2ea45f18bee 0x60e0c1800e8bab 0x3a0c8c191001d 0x61400741898312)))))))) (q (q (q (q (q (q (q (w 0x61e0c3800e830b 0x3a0c7c18f001d 0x1a2400745f78d6a 0x1836362800e8bff) (w 0x3a307c6d1001d 0x19b400746118d9a 0x187636a800e8c37 0x662007c6c9001d)) (q (w 0x2c0cc4007800e 0x3600681988017 0x6020ccc2fd0621 0x12940cc418185fa) (w 0x60625281808333 0x23e2188c4770931 0x11fc47f449988ee 0x18962e08786894b))) (q (q (w 0x23b2241c483122d 0x1204489462788f6 0x18ae1b984fc8c53 0x19b61cf8047106d) (w 0x22d2344c30b0735 0x1c0c346b586e6 0x148c2df46c58016 0x1b362d085be8d93)) (q (w 0x1b461f680ab0ac9 0xa9236ac517101d 0xd5449547878216 0x23e62b8856291db) (w 0x15a247fc3fd11ad 0x1b32489c56507fe 0x21342df49178a4a 0x265629285be92c7)))) (q (q (q (w 0xe6c4cbc04906d1 0x265437449998742 0x26761ee88269337 0xfb24cfc91b08ad) (w 0x11c0ed49a1814a 0x1ba442686cc9347 0x21c643885488d9b 0x2c0068007106d)) (q (w 0x269e2d185be934b 0x16fa4d4c325106d 0x24f422b49ab8b3a 0xa2414789a4927b) (w 0x26be0838454935b 0xe824d8c523130d 0x26ce02480030656 0x14da4dac92b06d2))) (q (q (w 0x141c29b49b78a42 0x16fa4ddc44f1373 0x266c36f49bd8a42 0x27062b58554937f) (w 0x113a4e1c9550dcd 0x185426649c58a1a 0xf4c4aa44cd8bba 0x185602488368bbb)) (q (w 0x13c24aac3cd081d 0x26f437549c7892e 0x227c06a88369393 0x273612f89a49397) (w 0x26f24e7c3cd0845 0x167422949d18b3a 0x2756011842693a7 0x263a4ebc9c90dbd))))) (q (q (q (q (w 0x263e42a86ef093a 0xf344c7895d09f9 0x1b8c4df88550556 0x5943fd498f8dda) (w 0x269416686db137f 0x152433784d303da 0x16c41bc846f0a8a 0x182c1ec49d98a2e)) (q (w 0x182e24e897a87b3 0x1eca4bdc98f13ad 0x205424e81d51352 0x263e15583e910aa) (w 0x113a4d4c9610dd5 0x22d2315c8550c56 0xaac4d4862b0c16 0x25ec2d086e910aa))) (q (q (w 0x25ee37686e30dbe 0x275e22983870911 0x1b841e989db8b7e 0x1b5a4eec59d0dbe) (w 0x275a4efc6d9047a 0x34c32849d78b3a 0x1a2c36d81690846 0x1524319897f0456)) (q (w 0x122424683a5075a 0x1ba428689d7079a 0x26f437589ab0a4a 0x25ec2ce86df13ba) (w 0x34c211497b8dc6 0x11b4237830893af 0x27860a7866f13bb 0x8ac36d887505e1)))) (q (q (q (w 0xeb42a486330416 0x151a4f1c48f074a 0x51425c85450116 0x11541a480fb09fa) (w 0x1b6c0b5863308a6 0x275c21283cd0fc2 0x16744f0868b01a6 0x156a045c50d0dc6)) (q (w 0x22c4f149e5892a 0x1b9c37586e90a1a 0x26ac29385210a4a 0x194442786e30dbe) (w 0x158a045c6ef0872 0x794373480b9016 0x1bbc375898f0756 0xf74184836b0dbe))) (q (q (w 0x18aa4f1c6e90556 0xc244f189e78c16 0x1ba442a82ab07ba 0x16fc2d285a10db2) (w 0x22c376884f0dc6 0x27a624e862a93c7 0x149c29286e70dd2 0x1bb44f189eb8dbe)) (q (w 0x1baa045c97b0116 0x267a4b7c6df12de 0x11bc33786a7070e 0x16744d584030612) (w 0x202a353c4290dde 0x16841a6857707f6 0x215428b86e90612 0x88c4d2480b8a0e)))))) (q (q (q (q (q (w 0x16844f386e892f7 0x202c20183090b7e 0x1b7c35386ed13d6 0x22e371808b12de) (w 0xfba353c1690ca1 0x202e212841f014a 0x113c250896f8632 0x22c2868303060a)) (q (w 0x13024cfc84f0852 0x279e18c89e389a2 0x267e2288385133d 0x153c4cf8147091d) (w 0x19ba4cfc5250dd2 0x22c0b8816f127a 0xeb42a2863309a2 0x14344cf83a5070e))) (q (q (w 0x27443758451070a 0x149437485270dce 0x1bbc21c86511356 0x24f61e6845482df) (w 0x51c2a284d10115 0x1434244848d074a 0x27443758451070a 0x149437485270dce)) (q (w 0x1302045c16f1356 0xc64212416f8632 0x27b624e89e6933f 0x27be19b83330a89) (w 0x149c4f589ed0dcd 0x272422883850b7e 0x1bb442789950dd2 0xcf42a349eb8116)))) (q (q (q (w 0x27ac4b049ed8a92 0x27ce115854a93e3 0x24524fac5170611 0x1b9a48ac99b13e2) (w 0xc0c2278925093a 0x1bb422883850556 0x24544cd89db079a 0x13f2045c9eb0116)) (q (w 0xf742b14915893a 0x15e42b249258aee 0x53c0b2893293b7 0x215426887a69267) (w 0xc241f082aa93d7 0x27c61e6856287c3 0x27de287835b09f9 0x218c06c80d51241))) (q (q (w 0x24861f3883690c7 0x1f5a4fcc4d312f5 0x1ba440084d1128a 0x1b8c29385250dce) (w 0x16fc4de86eb0116 0x24541ad83e093f7 0x27ae3d389eb09a2 0x107a4fec30b12a9)) (q (w 0x56c17649ff8632 0x1e9c1a0841e9403 0x68a501c2ab0632 0x1f0c26281af835e) (w 0x119c18c84d113da 0x1082502c50d1002 0x116c40089ef1396 0x128427e835b06c6))))) (q (q (q (q (w 0x266c210c50d140a 0x10e4328884f0852 0x22c37186ef13f6 0x200418c89269397) (w 0x10a44e583e5083e 0x27ec04586e3109e 0x272e18c88008117 0x27ee0a7846b0cdd)) (q (w 0x281e0698a058d16 0x21c2045c08b1391 0x21d4345815b0bfa 0x143416d82e30db6) (w 0x166c374859f0db2 0x1bb4377884f1352 0xcdc2614a098116 0x64c0d14a0b898e))) (q (q (w 0xac412681d7000a 0x16a448a881506c6 0x282c2b4856304ba 0x1baa506c49d1002) (w 0x27ac28384c9121a 0x116c4fe89150f4e 0x1b8404585b9141a 0x12424f5ca09109e)) (q (w 0x25b434549fd8756 0x1b6442782e3141b 0x1ba4235866f0b46 0x20fa4f5c08b13d6) (w 0x1a2c0ad8871074a 0xb6c17186db10ea 0x32c11b88e6941f 0x15e416685b091cf)))) (q (q (q (w 0x1b6c1108227134a 0x1ba428689ed137e 0x14345074a118b46 0x283e36c89610dd6) (w 0xb8c2b488e70d15 0x283c24f86d705b6 0x11ac3378a110db2 0x27ac4b086eb1002)) (q (w 0x22c370884f1412 0x1b9c18689550dde 0x239e42786e113d6 0x1a2c1d2815b10e1) (w 0xb8c36d88750c52 0x158a314c50d05b6 0x18a44d449558b52 0x1b6442786e10dde))) (q (q (w 0x1b8c2d086e90b4a 0x113a314c08b11ce 0x239e24e891506e6 0x1baa4b0c3250849) (w 0x107a4f5c3ab0fae 0x14342148a0993de 0x1bb42d186e91422 0x255c3454a0f8b3e)) (q (w 0x10e4211865101a6 0x1bac1d584890852 0x2004235866f141e 0x255e2cf86ed07ca) (w 0x1b6c43a893310e1 0xe941d686330456 0x1f5a507c50d13da 0x1222508c33b0682))))))) (q (q (q (q (q (q (w 0x1bb42cd86e9141e 0x2004235866f0dde 0x108432884390116 0x1ba431486ef1422) (w 0x22c37688010b36 0x59416d86da8843 0x108437583ab091e 0x255c36c846b0cde)) (q (w 0x1086377808b0c52 0x28262868a111411 0x283e20f84430b09 0x127c2b185a913dd) (w 0x284e1f28a090632 0x284c20f8429141d 0x107a507c3e51002 0x1ba2509c3ab1296))) (q (q (w 0xd8c49689b709da 0x24a441b8121116e 0xc6437384cb1352 0x2004509830b0636) (w 0xf9450786eb0756 0x1bbc4ab86d90842 0x1592210c6290116 0x26942bc84ed848e)) (q (w 0x1e9c22784d90a2a 0x1366181849d0632 0x18ac1ee860b0611 0x16c2305c50d0556) (w 0x113c164855d8aba 0xc0c1828a0908e2 0x792305c50d0c16 0xf74373830906d6)))) (q (q (q (w 0x1ba437782ab131e 0x26ea0f2c6eb0dda 0x75408b82b50ac2 0x19441f487c3106e) (w 0x12242148439083e 0x11c437382c90996 0x794181830509b2 0x1ba430586eb0dde)) (q (w 0x60449641e58dda 0x10d41b585fb0c26 0xf744d48309086e 0x1b7437282ab131e) (w 0x1ba42d286d90dde 0x6062ce86ed0b42 0xad42d8855f089d 0x75616481d5022e))) (q (q (w 0x75441b83e91251 0x1b9c4d488510a0e 0xc1426c831b08e2 0x79418581810606) (w 0xe1430586eb0756 0x169436c85b90dde 0x167437685a10dd2 0x18a404584210dc6)) (q (w 0x35406888368117 0x7562ae844e8303 0x7961b3800907d9 0x202a210c3cd1385) (w 0x25ba21ac3050666 0x13442504437860a 0x157617186d889b3 0xc222afc3a5102d))))) (q (q (q (q (w 0x722232c46908ca 0x25822b0c5df0bda 0xeac24745ed81b2 0x143443589ec8c17) (w 0x59436c82bd1392 0x1a2c3f086db05c6 0x1bac26d87d68c27 0x19ba314c3a50756)) (q (w 0x1b8c400846b0c26 0xa40d146139336 0x205e17189de8c57 0x18ae261862b0981) (w 0x1a2c309859f0ab9 0x2594315455d8dda 0x6d44bd83c88c27 0x13f2428c5470a8a))) (q (q (w 0x10f4184486b8a1e 0x1354260492d8882 0x5be26a816e92af 0x25be260833512cd) (w 0x25ee22484470611 0x1e4620183790f21 0x17f24c7c1b51349 0x133c508854513c2)) (q (w 0x165a2fec4290a1a 0x18a44c549a98522 0x22c4c5c80108d6 0x107a4dbc55d0dc6) (w 0x6c40d149219242 0x26de4db899a9377 0x1b8a45dc35b1175 0x166c374855d1316)))) (q (q (q (w 0x157604586ed136e 0x18a640086290911 0x25d24c5c9ab0dd9 0x6d44d289d303ce) (w 0x25ac2a385970afa 0x25d61e9850d099e 0x123a4dbc34913a5 0x88431986db02d6)) (q (w 0xde442889a5078a 0x165c2be81b5074a 0x133c4b585470a8a 0x214604583850a1a) (w 0x270e37689d10ab9 0x165a428c8510dd6 0x143426e8547036a 0x1bb44d5855c93a3))) (q (q (w 0x214642886e70a4e 0x1b6a4efc57d1349 0x148441146a78d4e 0x31436b48238a4e) (w 0x1bb42ce8994941f 0x2146428855d0dd2 0x265616a82d71349 0x2722509c7fb0db5)) (q (w 0x1bb42ae859d099e 0x17f437549c98116 0x17f6428808b1386 0x12424e1c3a513d5) (w 0x10a422286510a12 0x270e4e1808b10a2 0x1b844b783d313c9 0x17f434588171386)))))) (q (q (q (q (q (w 0x1bb42ae859d070a 0x16744cd89c910a2 0x167449386ed0aba 0xaaa2aec6ed0aba) (w 0x127419a896f082e 0xe942a445fd8f4e 0x205e246848912fe 0xeb42a482230c65)) (q (w 0xfac2b44851874a 0x25be26a89e8924f 0x15324bfc1690ff5 0x59436d49c38446) (w 0x26544d2866f05a2 0x26e42d8499584be 0xeac4dcc48f132a 0x2796233892c9393))) (q (q (w 0xc224f4c3411001 0x135440049eb86f2 0x22c21487f8942b 0x25bc21082aa8ff3) (w 0x1b8421483850682 0x112450786508843 0x103c20983cd0556 0x17f4373830d0852)) (q (w 0x157404583850842 0x108622887f90dc2 0x10a421086290dc5 0x245c37444218116) (w 0xa2c4d244218842 0x152c32885190452 0x1bac31985090a8a 0x12341d283ab075a)))) (q (q (q (w 0x10a44f485930912 0x1b8c045855d0ae2 0xa2c35344218842 0x263a2fec9a5135a) (w 0x18a62a2854b0a22 0x15c42d882c908e1 0x165447289c88d4f 0x15c42c888230992)) (q (w 0x1fe6045855d0842 0x2654411c5190b61 0x21444e645fd8bfa 0x266a428c50d0b62) (w 0x1ba440086e30b42 0x136c2fe848f10a2 0x164447287f90dd6 0x157421085710b2a))) (q (q (w 0x1b442b1408b8116 0x157624e816e8843 0x75a344c3490d11 0x21ac3ca46d1808e) (w 0x1fe61ab87f50942 0x148c42684cf0dcd 0x133c4b148518dd2 0x1514287830892df)) (q (w 0x19443758449088e 0x13024c7c167076a 0xf4c207499b863e 0x7d415686d09393) (w 0xd5c2d88501073e 0x194422383090a26 0x2514214848d0a12 0x10a41a0858d10a2))))) (q (q (q (q (w 0xd5c4f0891c8da3 0x194422484470612 0x24764c786330a12 0x1514328851712f5) (w 0x122448e884d0a12 0x25143688429091a 0x22c36f859d0b7e 0x2002368c4290dda)) (q (w 0x10a429d491d8892 0x1b44371891d0ca2 0x263e1ab83088da3 0x12ca4e6c1eb03ad) (w 0xc2c37389e9892e 0x1fca507c39b0fea 0xf415447f38352 0x50c0c080da942f))) (q (q (w 0x10941d083df003e 0x209c21b831f0612 0xc843da84249433 0x286e2bd86b08f6b) (w 0x13f4289850d0612 0xe6c3fa83130942 0x287e2368308943b 0x75a50dc3051435)) (q (w 0xc240f3857b055a 0x14342a484db09fe 0x286425087950fae 0x28663fc8a1d06c2) (w 0x2144291899b0dcd 0x286450ec6e90946 0x114404586df1316 0x28861fe880a9433)))) (q (q (q (w 0x288e037806b106d 0x214c511895d0745 0x202c1ff83df12d6 0x1144413831f079a) (w 0x1b7a1ffc6ed0b3a 0xffc3ca808b1302 0x1b4404586df1432 0x18141a843ff9316)) (q (w 0xdac50f46058d7a 0xe6c302866f062a 0x11541a4803b1236 0x1b7c36e86e508a6) (w 0x14542d846bd89d6 0x10b421586bc9433 0x287e2ce83d30912 0xc5403989e10d15))) (q (q (w 0x10ac1cd839f091a 0x1b7c22986bd0692 0x14ee218853a8d7b 0x18ca4f0c7fd0db5) (w 0x287c1d983b50d7a 0x167404589750dd6 0x26a44f043b387a6 0xc2418a84d50746)) (q (w 0x1814337836b08da 0x11541a4803b1236 0x1b7c36e86e508a6 0x10b4215865109d6) (w 0xe9424784890a76 0x1bb41e9859d0766 0x1b4404583ff0dc2 0x75c2be82ac8077))))))))) (q (q (q (q (q (q (q (q (w 0x15240f38361134a 0x14344e884ff09fa 0x1e54250808b0dbe 0xec3ca89811316) (w 0x1b4404586df1316 0x148c30986e68077 0xec37484a310a2 0x1a2a01dc6d11316)) (q (w 0x288c0a186331292 0xd741cd83a3074a 0x2002156c08b0dbe 0xd741cd83b3862a) (w 0x165c01089ba87ff 0xc5447784d50746 0x1b7c1ae83ff1002 0x1b4401d86e30116))) (q (q (w 0x166c4b7861287ff 0x1bb41ff84a30dd2 0xacc23043ff8da2 0x11c41b81d707ce) (w 0x1642159c7b5073e 0x184e40085a9067a 0x13f428281eb0566 0xc2c49042b386ba)) (q (w 0x125c50784b306be 0x229c20f46bd8f6a 0x16442b58555079a 0x166c50e86bd0992) (w 0x1af637686e9092e 0x1b5c01b823f0ba9 0xf3443186030ab6 0x5c20f8425033a)))) (q (q (q (w 0x12cc25a830b065e 0x5e37086a50dba 0x15ac2aa8a07139d 0x194400b84c90b22) (w 0x1b8424784890a12 0x676431848c802f 0x125c00b83a50d79 0xacc3748a1d0b36)) (q (w 0x1b8c04586df0dc2 0x16a42c840178dda 0x24ac1cd8337047f 0x184c250835d09fa) (w 0xace250835d09fa 0x14cc15b899512f9 0x16544dc85b10522 0x166c364432f8a0e))) (q (q (w 0x237a25ac6ed0dd2 0xcbc2d88651132a 0x12d2197c5070b2a 0x128400b840d0566) (w 0x22c36f86e30dce 0x5e368803b07fe 0x1fd43da86150741 0x1e544d5403b863e)) (q (w 0xffe36486e68567 0xd5c25ac7a90b09 0x10a404586df0fea 0x15563e0839a8a67) (w 0xf4c4ae86e10852 0x22c36f85330dc2 0x10922c2c6ed0b3a 0x209c18f803b014a))))) (q (q (q (q (w 0xf4c4ae85548077 0x161401d86e1109e 0x167404586df002e 0xe944a545858dda) (w 0x288c4db83a28c07 0xf34405885307be 0x1b8c3768827063e 0x184c42784888c27)) (q (w 0x1b7c2c283a50c06 0xacc37180170116 0x14ca159c6e30dda 0x209a299c429128a) (w 0x1b7c18f85331442 0x1fe425a45338116 0x10a44c589450852 0x202a25ac08b0dbe))) (q (q (w 0xe7a2c2c3050626 0xd842828603808e 0x108c494819c8c27 0xc24309883707be) (w 0x1bbc3da880f0a1e 0x12d4250808b0dbe 0x14cc25a85851302 0x676371808b0dbe)) (q (w 0x205c2c587e110e9 0x251428687d70992 0x1bbc159819d109e 0xf9c156419d802e) (w 0x1b7c18f8827084a 0x229c1cd42b38116 0x29415644b586ba 0x200418987cd083e)))) (q (q (q (w 0x22c36f84b50f22 0x1f84232891e855b 0xc5424687fd0db6 0x22c36f839b073e) (w 0xd7442784b5928a 0x14ce00b808b0dbe 0xe7c31980731419 0x217433783a5076a)) (q (w 0x132c27e850708d6 0x14cc37384a10f2a 0x1bbc37582ad109e 0x1b7c0ce835d002e) (w 0x1ea43d242ad8116 0x1fd415983b90806 0xace04586df06ba 0xacc299c4a10fb9))) (q (q (w 0x1b7c0ce835d002e 0x12d2159c2ad0116 0x14cc04586df06ba 0xd7415682b3109e) (w 0x22c36f8017033a 0x10940c08650833b 0x21aa0c0c4290872 0x1ed441b42ad86ae)) (q (w 0x840d142b38c26 0x131c25ac1b30742 0x674251899b063e 0x14ce4a2808b0dbe) (w 0x14cc0c080030345 0xc7c4cd84c70366 0x67425180170dde 0x2572299c08b0dbe)))))) (q (q (q (q (q (w 0x1ba42cd855507a6 0x1b8c1e9808b0dbe 0x12d42604555928a 0x2dc05644b5898e) (w 0x22c25a86de8c2b 0x155404586df0766 0x251437684a30dc2 0x67400b8533109e)) (q (w 0x1ba42cd83fe802f 0x5e0ce80170dda 0x67616882cd1349 0x175a1ffc30508e1) (w 0xaaa299c20f0426 0xf8c18445558626 0xc8c18a88370556 0x1b264a986da8d7b))) (q (q (w 0x142401d84450ca1 0xc241ab89148da3 0x12742ae892510aa 0x11144ce83088abb) (w 0x18cc32883bb077e 0xeee4b985090da2 0x1b2616d82e30d91 0xe82368c3731185)) (q (w 0x27ec34580730766 0x1b7c3e083a08767 0xd0415947a58116 0x1e9c3d983e9067a) (w 0xace18f849d1406 0x1af442a835709f9 0xe9430984b5062a 0x22c36f849d0912)))) (q (q (q (w 0xcf41cd44b58d9a 0x22ec1f083150f4e 0x28121f0c49d06ba 0xecc31947c180e6) (w 0x123424483a5076a 0x22c36f84b50dc6 0x24ea1d9c0170dd6 0x12d63ca848d0d92)) (q (w 0x1b641ae89a70dd1 0x18cc3e086c9073e 0x123424483a5076a 0x1e54375808b0dbe) (w 0xece1d984b50dc6 0xec1d283bb091d 0xeee19b839a8077 0x20dc25ac361073d))) (q (q (w 0x1ed431986c99446 0x107a3fcc3a5076a 0xc5c36445558aaa 0x1b2651183bf0742) (w 0xf8447883fd0841 0xf862b8849d0aba 0x145427a84ed1349 0x16fc2d286d90d4e)) (q (w 0xcf41cd835d0dc6 0x286c3588303066e 0x22c36f83e10f2a 0x5c2b8859111ca) (w 0xf8637783b30852 0x10a4045803b0dbd 0xee00b86ef0766 0x9cc13880cd02f5))))) (q (q (q (q (w 0x18042eb85eb04a6 0xec410982ed0bf6 0xcbc4dc8539090e 0x9e435286dd0dca) (w 0x10ac21685910992 0x77c36b82910db6 0x10c4328828b134a 0x1b8421488e50b2a)) (q (w 0xecc37584ad0076 0x213437780170ae2 0x116c1cd403b87c2 0x158c4b185a10dc6) (w 0x1ac424f8337067a 0x16441f086e90076 0x22c36f86ef0ae2 0xee1d98429002e))) (q (q (w 0x1e1437182b30d99 0x10a42c0884f063e 0x1e7a066c08b0dbe 0x288c18482b386ae) (w 0x1b6416d86250d92 0x1b8c3fc85bf0b4a 0x15541ee83e507d2 0x16fa197c08b0dbe)) (q (w 0x1e121d8c0cd0f2a 0x16841d843e1914e 0xcbc37483e10dc6 0x213c06686e70f2a) (w 0xecc214803b0b02 0x5c04586df0dd6 0x1fd41ba85448077 0xe6a066c3b9099e)))) (q (q (q (w 0xee443e432f86ae 0xee43da866c8763 0xf7442a83090a02 0x23221d9c55507d2) (w 0xfa421143e1877a 0x10b618189788857 0x16442cb85750c51 0x136c1b083b2890f)) (q (w 0xfa43da8487106e 0x15541ee83b10aaa 0x16c41798a128767 0xee428b85090a92) (w 0x10a4222892d0ca2 0x23b424f842085e7 0xc0c18389d9085a 0x13b650888c2890f))) (q (q (w 0x14ee224853b0ca1 0x230a2aac1b50a95 0x15c41798429090e 0xbcc370853b128a) (w 0x22c36f85710852 0x14ee1fe82aa85e7 0xc2429d849f11fd 0x164426d896b0772)) (q (w 0x17f4246453b8ae2 0xbcc2b8859511ca 0x15240f685b08abb 0x96428b89a50bd7) (w 0x127c49285650612 0x25ac47285950766 0x14ec2b8859109b6 0x269428c85ea8767))))))) (q (q (q (q (q (q (w 0x1b8421886510516 0x239429d855d0766 0x1bbc2b882f30b2a 0x22c36f803b002e) (w 0x20dc01084c685e7 0x1fd44cb83a08767 0xc1c225453b863e 0x27cc4b8455d8606)) (q (w 0xd041d087fd0db6 0xc4c4cc45fd866a 0xecc1d046258606 0x184c18486bd07c6) (w 0x203c155849d055a 0xece12d824c8557 0xe6c02481810919 0x22c36f81818742))) (q (q (w 0x127c49283088c27 0x203c42a86298a2e 0x22c36f8613063e 0xaaa309c9370b02) (w 0x184c4af42ab8a1a 0x34421346138b02 0x19b61d08a2307d2 0x19b418f8629101d)) (q (w 0x27e2155c3c10556 0x15142a4880f0af2 0x213c1e08517090e 0x24cc236866e890f) (w 0x18cc15584870612 0x184c28489730ca2 0xaae04586df0b02 0xaac1de83130301)))) (q (q (q (w 0x16044af808b0dbe 0x121e28689ec8303 0x1f0436d89990456 0xef418183a10ffa) (w 0x15e44f887a48c27 0x8a436d89a50ffa 0x1f444f98519093e 0x27bc370884f0fae)) (q (w 0x184c1898337062e 0x194431980310952 0x60428485fd12e6 0x16041558305077a) (w 0x22c36f803b05e6 0x133c4cd4017802e 0x22e18588648077 0x209a0c0c3230745))) (q (q (w 0xaae18f8425014a 0xbce05480a1120d 0x142626083410f65 0x135c2fec2930b2d) (w 0x18a618a89568c27 0x16ea319c37b0611 0xf4c208466d8196 0x1a961af88368cdf)) (q (w 0x1a9e18983e9083d 0x107a35ec0c30cdd 0x2662364c3e50626 0x1b3618183351422) (w 0x136c36cc23f0a89 0x1b9e2be85948dcb 0xc240ce837f0b61 0x100c1a084dd0b1a))))) (q (q (q (q (w 0x14644d685928dd3 0x1b6c37485450b52 0x1bac2e186ef0b96 0x15f42cc46e98b8e) (w 0x146411389ad134a 0x277a3cfc5450a96 0x6742a485b10442 0x14644d685948f4b)) (q (w 0x1e7c26e87a50b52 0x1bbc2e586db0dd2 0x1ba62e386eb0b86 0x101c184479f8f22) (w 0x6743d2c3790b62 0x1f0619e853d09ba 0x6744d2857d0b61 0x6762a388f70442))) (q (q (w 0x67428c89ad0b2d 0x1b6c374879f0f82 0x1bac2e186ef0b96 0x1e442c8419d8b8e) (w 0x189e08386268dd3 0x5a375c5790b61 0x20441844017833a 0x1bbe05f8272833b)) (q (w 0x20023cfc85b083d 0x2940c147c1877a 0x168437f47d1804a 0x1bfc29286f68ff3) (w 0x20460e985008ffb 0x78c1b783f704ad 0x6ae096812b0356 0xf9c213839908c1)))) (q (q (q (w 0x95e142870483c7 0xe8a142c49d0a09 0xdbe469832108be 0xc8421283fb0f71) (w 0x11d4248439991a6 0xa0c17643f78862 0xf0c40f42838572 0x205e1ab87a088bf)) (q (w 0xd447d81bf0b2d 0x3400586a8806b 0x14843eb8700909f 0xd0429286ff0676) (w 0x214e0ff84c490a3 0x212c29186d70dfa 0xcd41a087d70dfe 0x5642b748558676))) (q (q (w 0x1d434686350adf 0x1b5c37b85bd0fca 0x215438086f70742 0x214419d83350852) (w 0x8410081ae8b7b 0x1f961018548835f 0xe84201830906ea 0x1c0436b85bd0736)) (q (w 0x1bfc29286f70a3a 0x213e003884e90a3 0x214242ac1fb0dad 0x2154280485b8a1a) (w 0x216c2a484ed06e6 0x149c37b485590a2 0x10141fd856290b7 0x148419786f6880b)))))) (q (q (q (q (q (w 0x214442a87011186 0xb9434648518b7a 0x21463c8885090ab 0xe8a431c49d0809) (w 0xfec1f6486b80f2 0x1404102839e90eb 0x1e4436b835706fe 0x112a43ec5bd1186)) (q (w 0x1e44184837f1322 0x147438085bd0806 0x1bfc29186fd063e 0x130a225c85110fa) (w 0x7ec2a3487d833e 0x1b4427e85010972 0x149437f88510b7a 0x1c0436b85270dfa))) (q (q (w 0x143422586f70a42 0x149429086ff0e02 0x2682225c44b0dee 0xdc41b445bd87f6) (w 0x23262e585be90a3 0xc220d2c1b30349 0x1f2c49348d38682 0x7b42a448f78d52)) (q (w 0x246e1a6845691f7 0x247e050804d0d51 0x248623383150611 0x188612a86210ad9) (w 0x250a493c1630cd5 0x20e419084250f22 0x20043e449299122 0xe82499c891077e)))) (q (q (q (w 0x228a49bc32100de 0x224449983a100ea 0x200441c88910626 0xef41cd49338f92) (w 0x24a600f89289277 0x24a441e80791145 0x1f241f388910746 0x27042c8483d9072)) (q (w 0x2244453883c9253 0x1f2422d87c91072 0x124c425869e907b 0x107c21487b90406) (w 0x5ac40084630626 0x20f445182dd00fa 0x18c43e488911072 0x1e443fa47c99266))) (q (q (w 0x107c3e884249073 0x21be43784c6907b 0x210a3e4c4790f91 0xbb2421c193042e) (w 0x16de15e85b704fa 0x61a448c27d04e5 0xff44f548a38146 0x97412648a788c2)) (q (w 0xe82499c5690ac6 0x1edc1d0485190a2 0x251619a83288f6f 0x15a2467c8cf084d) (w 0x9742b4494987ca 0x15a24a9c3e50ac6 0x255e1f28953049a 0x9da4aec8eb1185))))) (q (q (q (q (w 0xb943e442778336 0x131c0d981a292bf 0x257c37149638982 0x25c60b4865e92df) (w 0x3ca3ccc1610f31 0x10040794973816a 0x11cc4b7497593ae 0x108c466895c92df)) (q (w 0x258a4bec3e712f3 0x273427e49818632 0xd04262498b8a0a 0x11dc4af86de932b) (w 0x268618f84c6932f 0x1f2203bc0770f91 0x1dc4cb41438286 0x269e235867a80ef))) (q (q (w 0x1dc08d81e30621 0x50c3e4899712de 0x3cc1ed80bc80ef 0x193c30e844513ae) (w 0x50e13c827d04fe 0x6440a181651129 0x50e35486ad0c36 0x1114212801d01ed)) (q (w 0x9f413f865b10f2 0x19e40b2889504f2 0x50c1b788770e16 0x47408882e308ee) (w 0xb7c03e896f028a 0x164a0a1c7c900ee 0x65413483b909ca 0x111c4bd80bd11da)))) (q (q (q (w 0x7418b80f701de 0x9a405e41e38646 0x25ec07985950816 0x78c1d083a306e2) (w 0xb7c13c87ff1102 0x4743f1888b0222 0x11d437c896f028a 0x19ec0b288950f92)) (q (w 0x44403e8143101a 0x1f240a282df05c6 0x2f603b847512de 0x50e23a895f0dc1) (w 0xe8c1cf8333114d 0x20dc1af811d03c7 0x25bc03b886701b2 0x2f43e4814312be))) (q (q (w 0x36618c8308817b 0x19740b485b7134d 0x33c03e880d0df2 0x51416f82e301ae) (w 0x1f2403b80bd0236 0x258a03bc47512de 0x4f43e4407d863e 0xdfc23840bd80ee)) (q (w 0x4fc3e440cf8b62 0x8cc1d1413d80ee 0xde41e5413f873e 0x4fc1f386a48467) (w 0x11cc1cc86e312f2 0x2f605e895f027a 0xc7c45c87b7120d 0xfec20b87b8827b)))))))) (q (q (q (q (q (q (q (w 0x9a618f84c4827f 0xc461a083370849 0x25f205ec0bd132d 0x8c4a243178236) (w 0x131a1b7c4270846 0x25721e5c0210046 0xfee21384230632 0x1dc3e481410179)) (q (w 0x133c26140778286 0x5062038594817b 0x4aa0a1c3350655 0x155a057c105015e) (w 0x136c2a24105892e 0x13fc28a86c48657 0x23943e982590562 0x24b4210440b8b2a))) (q (q (w 0x1594158850508b6 0x164a158c5710ac6 0x102c15887d311a6 0x15c42b285630156) (w 0x140c157824c8563 0x144c2d8837304b6 0x145416385b0855f 0x23943e982590d8a)) (q (w 0x1014158440b8b2a 0x158c05582af0816 0x1412157c5710aca 0x27f2158c4ff06ea) (w 0x56431c440b8b8e 0x148448644178d22 0x1a7c0808682888f 0x144427f45038e2a)))) (q (q (q (w 0x25c0ad84168b6f 0x1c307464f828e 0x1c35646a58016 0x17fa371c00d0016) (w 0x1ede00680070016 0x1fc22bfc4070afd 0x1f26003800b001a 0xa5a3f1c3ad091d)) (q (w 0xc9a406c1b104b2 0x127426348379416 0x1c94186871e90cf 0x21e624e84c290ef) (w 0x210a440c3fd07d9 0x145427f488b8a32 0xf3445648958396 0xeb41da8746914f))) (q (q (w 0x234e28685469173 0xc22467c3e9119d 0x15c42d848ed87be 0x2541be805e921b) (w 0xd2c2fc437d811a 0xdfc28d434b869e 0x1a42ff434f8b62 0x14f41e3451b80da)) (q (w 0x14021e3c37b067a 0x72c2db45f98a22 0x25160da85468b6f 0x2576035806f0bfd) (w 0xbc24afc03101e1 0x133c2a3496f8b96 0x265e28c88fa92fb 0x1a440b585cb091d))))) (q (q (q (q (w 0x18c403b83a50442 0x269e28c89ed078a 0x123a4d4c3790791 0x1a4403b85cb02ca) (w 0x1e9416b82d10cd6 0x269e28c83a5134e 0x16c24d5c5a5135d 0x1a424d6c57d0586)) (q (w 0x1dc2ca82891192 0x25ac34d869d0a46 0x11442d084710806 0x20044ee86990d3a) (w 0xdfc2be854b09b6 0x1ba24d7c9ad0a1a 0x1dc4bf453d8a7a 0x19344bf8690936f))) (q (q (w 0x10a44bd828912ff 0x15f403b85910b26 0xdfc29e89af0a7e 0x251229ec57d135a) (w 0x137447285970b52 0xa3c149897e935f 0x15124bfc42900ee 0x1e444bf85930b52)) (q (w 0x24c24bfc4dd135e 0x20ec2ab49318b96 0x25fe4bf87b69077 0x8f441d453d8a7a) (w 0x6c4261868d0d36 0x13744e885970946 0x15c4350859f0ad6 0x20ee472853d0d1e)))) (q (q (q (w 0x19aa4d7c57d0b21 0x172c0b489dd1126 0xa2414586910c9a 0x16c24dcc4db04f2) (w 0x26e42ca49bb8a1a 0x20ec3db857d135e 0x1a4229ec53d0d1e 0xf4c2ad483b937e)) (q (w 0x16c4166883a935f 0x100c33583090a2e 0x16343db807713ba 0x14f421484dd09b6) (w 0x1a4421489b69077 0x164c145864d0512 0x20ec29e897f0afa 0x20ee0b488e08a7b))) (q (q (w 0xca24bfc3c50611 0xca61f7880b000a 0x1a6a4dcc49d055d 0x1a7c404851f120e) (w 0xd0419a87a69383 0x169423e85be939b 0x1a8c2e088bb0d32 0xac42b489390d1e)) (q (w 0x144c48a4939893a 0x135c26149d986ae 0x14140e9868a93bf 0xf8c2ff836113c3) (w 0x276418488d7093a 0xf8e24e8323062a 0x1a54228893906cd 0xfec34c48d787c6)))))) (q (q (q (q (q (w 0xc9c34f89c111ae 0x67c2618a0b09a6 0xf8c24e87b703ae 0xfec47348d7809e) (w 0x72c3158337064e 0x29c05188d70326 0x127400280ab0492 0x239a46bc4f907c6)) (q (w 0xc2249cc3e309f2 0x27661ad89c191b2 0x235c2ff831d1272 0x276246bc04f093a) (w 0x1f2c18e88e7093a 0x13c27c83e311ae 0xc9c00283ec91af 0xc941f485fe9273))) (q (q (w 0xc241ad893893b3 0x113c1f585fe9273 0x276449c8303063a 0x13c46b85691226) (w 0x235e1f1849d09f2 0x7941f583630bfd 0xc1418c831d12aa 0x235c15884ff07c6)) (q (w 0xac44e081e5893a 0xc9a49cc49d11ae 0x24e41b38003124a 0x235c15881e50612) (w 0x24920f2c3e3093a 0x79448a894f093a 0x3d4219864c91af 0x158c0de83cd0802)))) (q (q (q (w 0x218c286857709d2 0xc9c00e8027129e 0x11f446b869712ce 0x1a54185849d0d32) (w 0x79448a86a307c6 0x2444ad86308803 0x202427485c10372 0x27dc1c1837b0d3e)) (q (w 0xf2c00e88d90612 0x1a544b383270992 0x245428386a307c6 0x235c200849d03ca) (w 0x12740f289e0803b 0xf2e1f58954864f 0x27c07a89110c99 0x262c12585690fa2))) (q (q (w 0x17040d8819f0d1a 0x14342bc869f0f6e 0x1274282891503d6 0x17fc1e584210ad6) (w 0xce45058697064e 0xc1419a8319063a 0x1a8c0f28915003a 0x258a00ec9b9093a)) (q (w 0x7424e800303a6 0x17fc0d081d68363 0x158c2b280ab048e 0x127426381970af2) (w 0x15220d8c1b1003a 0x72c34541e5934e 0x131c0d981b10f6e 0x6c600e87a7093a))))) (q (q (q (q (w 0x82c1d780910c61 0x1a5440485390a6e 0x17fc44483610086 0xcf41a2868b0342) (w 0x1a8c34f84e90b82 0x6cc26489b90a1a 0x141400e87a7098e 0x12740d884ff0a0e)) (q (w 0xc7628a87b6848f 0x1e9c26381b30492 0x12740d884ff003a 0x15e418e4247848e) (w 0x6c427f82470aca 0x743d384c70366 0xd741cf401d893a 0x91e19e84e88363))) (q (q (w 0xc7621784310cd1 0xc743ac84390cb9 0x196c218873c863b 0x107c19b8918864f) (w 0xf2e00e86a0875f 0x18c21f1c5f10c0d 0x1b42200c15b02d6 0x10ce1d0839f066a)) (q (w 0x140229bc2dd0dad 0xa921bdc37106f6 0x2e407c45f18202 0xaf40b282ee8cd3) (w 0x25ec14586688d17 0xd041a280f891af 0x10642de491189ce 0x24e603a8a228b7b)))) (q (q (q (w 0x257220bc401082d 0x34362494f80e6 0x18862a886208d8b 0x19ba4aac3bd0655) (w 0x72c2fc466f88f6 0x10d619d84348bf3 0x1b322eec47d0bb9 0x11e446446cd8676)) (q (w 0x182e2e3860a88f3 0xf62464c475121d 0xbe430243d985f6 0x193e09d864e8c0b) (w 0x1162487c5c71379 0x11fc35e495b88f6 0x1af6240840e88ff 0x248a4aec5c30921))) (q (q (w 0x171443849238902 0x269e23d89c890e3 0x182a4dec4410b09 0x11cc4df460b88ee) (w 0x102e23b840a9383 0x245a23bc477121d 0x7c4ea490f88fa 0xc0028122922f)) (q (w 0x27561ae81e29393 0xa601484bd0349 0x13e402781eb03b9 0x12f618686bc834b) (w 0x256a35ec04f0b9d 0x19d24adc39f0692 0x282c27449d982be 0x13c0eb49e18986))))))) (q (q (q (q (q (q (w 0x164a4f5c4ff09fa 0x3430e426784ce 0x131a4f8c0070016 0x14640f24837906e) (w 0x496050812483cb 0x151a1c1c38300bd 0x15fc41149f989ee 0x2c006818893f7)) (q (w 0x340c149fd800e 0x139419e83ba8307 0x60603f81808777 0x24fa501c3e50ac5) (w 0xd8c4c24a0587ca 0x281e305869e930b 0x28362bd84030b29 0x159a29cc5070a71))) (q (q (w 0x147c34d493d927a 0x2c003800e941f 0x1c0c24a13801a 0x1c35c4a1d801a) (w 0x151a35cc00d0016 0x152a2d5c5930b56 0x137450fc5970f22 0x1e942a44a21844e)) (q (w 0x288e2bd83090a2e 0x16c428b8a0d0611 0x287e50f84db1446 0x288e2d8853f0b25) (w 0x26c2512c1010cf9 0x288c50f49b1892e 0x18ae267862a9447 0x8f431581050c19)))) (q (q (q (w 0x8842cd89fd0a6e 0x223c50982db0d5a 0x2c00386a5030a 0x15c42be89fd001a) (w 0x288416e8a230ad6 0x2692315ca1f0442 0xb3416889a585ba 0x15c42c94a1f8c56)) (q (w 0xa6e2cf829a9443 0x16aa511c10b1449 0x18ac50f822709ba 0x16ae2c785b0844f) (w 0xa3c14485191349 0xa244d2462b844e 0x19ba4d2c227051e 0x22d449f4a1f8862))) (q (q (w 0x151c2c78822944b 0x26941688221044e 0x166c38942278c56 0x30432e462b8b3e) (w 0x170c2df49a58196 0x58c0af862c944f 0x41c085866a9453 0x194c06186f89457)) (q (w 0x1c30649a5934a 0x1a92516c00b001a 0x1dc2df46a5801a 0x28c61e0854a945f) (w 0x1e124bcc3e512f1 0x1e12519c3370682 0xeba51ac3330676 0x12e4051818706be))))) (q (q (q (q (w 0x23fc50287850ace 0x28cc18486d1080e 0xf944758979116e 0x12162428392830f) (w 0xbb251bc0cb04e9 0x36a51cc27d02a6 0x28ee00480030516 0xc2251ec57d1041)) (q (w 0xd343b84a3f8c52 0x29061c8838f061a 0x1ae2117c1b5045d 0xe42521c28b0526) (w 0x22aa1c8c30d0a4e 0x14cc3114a458b96 0xd8c2824a478ada 0x25a60d089689493))) (q (q (w 0x6c200ac01502f5 0xadc175417b80ea 0x292e0e5881485d7 0xe7a526c35f0fa1) (w 0x2232527c06b06be 0x1ffc479488d8416 0x67c4ef47598eb2 0x29461ab850093bf)) (q (w 0x80c1cf4a538a1e 0x15a448983ec94ab 0x15d4144859487db 0x134e26988d294af) (w 0x296628c89ed13b9 0x1d4c3a885151495 0x29643aa851d0a3e 0x29161058a449497)))) (q (q (q (w 0x1654486837f12f5 0xbc413c87ff0ae2 0x1c7c2e5820b148a 0x7be0f78138948b) (w 0x1d440cf849d1415 0x23d647a871e8ea3 0x28062b887ff1401 0x9ca52cc9ed1001)) (q (w 0x9f4498429f853e 0x1d443a94931857a 0x27b43aa851d0a3e 0x17d62bc85a90bea) (w 0x42c2fa88a70acd 0x292c23589dd0e9a 0x42c45345f58b72 0xf3450085668ea3))) (q (q (w 0x42c2d287eb08aa 0x1c7c2e586970e9a 0x27b447a8754914f 0x1694085893d0b52) (w 0x11ac4ee874d0fd6 0x1a5c3868a450bea 0xf343ed831c8beb 0x42c2e58455091a)) (q (w 0x11ac3a687eb0b4a 0x1a5c38f870d0bea 0x1d662b887588beb 0x1652345c5cb0d15) (w 0xbb413c87ff0892 0xaf42e588a71002 0x19ec15e87590e3e 0x1d6638f870d0bea)))))) (q (q (q (q (q (w 0x19ec3ac89310cb9 0x1c7c37c870d0bea 0xfce1f984aa8beb 0xa92255c5e50ba1) (w 0xaf42f845e58b3e 0x8f42fa87568be3 0x17d637c870d046e 0x11ac3a685a50f0d)) (q (w 0x1dc24647598d2e 0x15c42ca84290f0f 0x1fac2f287568fd7 0x1c7c17682790ffe) (w 0x1d6433d85cb0202 0x10ea2f2c6970e3e 0x1d5c22a848d07a2 0x11240c585e90bce))) (q (q (w 0x9e43ff827f04f6 0x37c37c86bb0e9e 0x172c08585a5065a 0xd341db43d18e3e) (w 0x14cc30481c90422 0x180418085ef0316 0xf41f8836d0bf6 0x129422a848d091e)) (q (w 0x172c1e882f10552 0x1d3419685a50216 0xae433d846b13ba 0x1cc42f282bb057a) (w 0x1a5c38f86bb0e9e 0xfc43f9418b80ee 0x1154137848d0576 0x28e414182f106da)))) (q (q (q (w 0x42c25285cb091e 0x27743a6832d0b4a 0x1aec3a7873108d6 0x236c152426f84fa) (w 0x9bc33d82bd0202 0x62c32e89a504fa 0x1be438685f500ee 0x1a5c0ad86970e3e)) (q (w 0x1d4a0c5c2e50e3e 0x8cc1cf426f8b46 0xb740c542338f26 0x152442589588317) (w 0xc062b5885e8507 0x28ba196c50d14b1 0x136c40043b78b96 0x62e0c586e087a3))) (q (q (w 0x6642ab83f30ab5 0x17442eb85e30c46 0x277447788a88333 0xfce055824c87e3) (w 0x1a5a21dc50d0a91 0x100c1414455934a 0x174615b82a48507 0x1414444804b03c5)) (q (w 0x14022ebc35d1316 0x25fa0f8c1e703e2 0x97c2d845e38786 0xd044ee45e584c6) (w 0x3d22f4c5e71442 0xf1445445ef8062 0x162c1fa856c8beb 0xf142a5456d8b0e))))) (q (q (q (w 0x15f41a745fb89a2 0x18262fa89dc8c03 0x1dc2074c0e9011d 0xbb232ec7c7108a) (w 0x14943a446bb84fe 0x9fc33846f98ef6 0x1d6605f866e8e9f 0x1f1e17b82fb0829)) (q (w 0x1fae13d821105e1 0x20a434f801d141d 0x1ffe30587008fe7 0x20ae418801d1055) (w 0x1d1a42fc51d0ec1 0x1c02453c5250a3a 0x1912454c6fd099e 0x22e645c863d0756))) (q (w 0x12341da842f0f01 0x135c26248f5891e 0x100c1a0844c9263 0x152a226c5950b26) (w 0x24f61e084dd0452 0x256637b840b0e01 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(10,1324114368224616471),(11,1425502),(14,1094503917570736158),(20,15637995687),(25,977373487780929670),(26,1121515067826962569),(29,9187564043226314367183),(32,6494024117452704669832),(38,114363102093451),(59,95),(62,8523413693780991524998),(69,113808983597127),(87,3357577654986913030163),(94,1121528813870399654),(102,9187564043225576104141),(103,1098998170074448028),(108,1040449725651321031),(116,537328847096122237376208683148),(130,4501528034771005661234),(146,8043492070650799120522),(158,1040449725315334286),(159,977399330801049742),(160,136903694917816),(161,1035947225669755014),(183,1121523315976626377),(189,8670956117324985655441),(191,11289920815357093109778),(192,1040445326933483655),(193,6641602578041531351174),(194,94018043199622),(195,1094502817254269082),(196,124804368777350),(197,14362820694),(198,92918531571846),(199,95117554827398),(200,99515601338502),(204,166077735810094322447788948107276836995106),(206,1085495067773894856),(209,95668787273862),(210,130305752514731),(211,864792845294567576),(213,1115158413909048965409736184528169674993803290),(215,11879637135),(216,1058466322915647630),(228,1342130966025822218),(234,601710194387003692096840892604),(235,837765199746654346),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(241,986402131404865678),(242,1085464278830661662),(247,56826044448500371395133588),(248,129206173704365),(250,129206173802669),(275,16712081601),(279,8855301948225745174700),(280,1080969475564880016),(281,1080977723579564174),(282,8855301946026721869968),(287,136905104359640),(289,1639371844329504812),(291,1117024664621293736),(294,102266662445202),(295,133053390684339),(296,133052988022930),(299,1116928445541433369),(306,12684796050),(307,1121523863249158325),(308,1044962121573064870),(311,1053959968803962939),(315,91812912316438),(321,132505715474608),(322,1094503917571096746),(332,136352328261784),(333,517946946456313882),(335,4538173794149170864150),(341,1040450275608486035),(342,1085496717980852429),(343,136905507037410),(344,129207784546474),(345,1058459725644046478),(373,851250702679736368),(377,1040449725315375251),(384,9039454098500715241527),(392,128107534688406),(395,986406526565662867),(398,136353804386393),(403,963883580156223566),(404,4908912642396202648349303235002568),(405,1121528814205796553),(406,132506923524272),(407,1058460275534569670),(421,2028466291749516073564784185065478),(423,1099010266178748588),(424,12175328513094859710474),(425,12175328519691929477130),(439,8486470663288824971407),(445,129206643695786),(446,435806883542358030672054009992),(449,1067447680156934282),(454,495439944778072134),(456,3800452665383265624078),(460,968387729405624455),(471,8597218685024632193230),(472,132505379938511),(473,103916332540050),(475,8188182593),(477,8855486620551492485288),(483,130307765969102),(485,1058472916629209118),(488,136905372803291),(492,282280555275775397087943393298),(496,1085485721589465289),(497,2711851),(502,8966135553199758000274),(504,1085497268071874717),(505,116010960453811),(507,576508586428203033),(509,8523382168583801094294),(511,119860459282588),(512,86871082803233),(514,133605831155925),(517,62128313196576),(521,48384350666774),(523,105563720646689),(528,9003105606939157643476),(533,1094493471136465043),(534,8671005660219488985293),(537,119310971953294),(538,1089990971021205705),(539,8929264583050610270409),(541,132506923434160),(547,62129655578703),(549,14563532854),(550,1121530461996646552),(551,8707921672962785788108),(554,963857191877132311),(558,15705137307),(559,132504909906065),(562,14698479773),(571,8188207183),(572,67077591801887),(575,4243161012903637934105),(577,396364600662482975),(578,4058639521273291726862),(579,132506923376816),(585,62128312811537),(588,62127709175822),(589,118211795427475),(591,15705358563),(592,16242229475),(593,16242262243),(594,50032745603103),(596,8892371093803075444872),(597,10884029392041627942946),(602,1058460275534053515),(606,463919145969926223),(614,2271889873848535090615370251567138),(617,1085496718316142761),(620,1090003616613032137),(630,132506923507916),(641,8855274911783164182555),(644,9150666051479267909830),(645,66528238559257),(653,6457072074813548388382),(660,14610325770566240092238),(665,123616834470152191827386402),(667,1581110),(668,8744333213820420685872),(669,70730683825120790760251596),(670,1121528809910419486),(682,1085495067505270953),(686,136354006221005),(687,114907555749920),(688,262473513392650549699564290058),(694,112434824135641616947281972),(695,508958440845205521),(703,136355885498548),(705,299615645720173218365675274272),(706,8929206035155875651785),(723,14610375311811408511034),(725,1121526065225236665),(731,1085496717980590253),(733,553991138517336086),(734,119861331779735),(742,14351864145614343323654),(743,8486466158039661658246),(744,851247403742150682),(745,2312442300355490579888528234397714),(746,15089733908562725388294),(747,8670987648569691291822),(749,3318037),(750,4243215057748501389391),(751,14647165183078376472610),(752,14794739135668052885538),(753,132505379938449),(754,15839207605),(755,136905506881720),(756,136905506619549),(757,1099010816068944045),(758,1040450275608092807),(759,65289410679054060817121425),(760,4501298320399858393117),(761,3186995),(762,1085497268072161425),(763,80273610948675),(764,1085496716369977517),(765,1085494517279621265),(766,1121523865060974745),(767,711649014735487006),(768,9187559541273404022956),(769,936862535503929483),(770,262473514573395310948597170186),(772,1085497268071800977),(773,7583948832),(774,1035908187906162790),(775,1089951383434608754),(776,1080944184179867760),(777,1121523315305160857),(778,64383048328715367900954771),(780,8855139778499468304443),(781,702641815480746012),(782,1116972981198831736),(784,1819521877275213875),(786,8634058129426297249993),(787,517963990765625373),(788,1121523315976560841),(789,128655343706227),(793,130306356682952),(807,62871226962395530910769183),(814,131957100691567),(820,65288783476248604570755208),(822,4538295406734017486879),(823,517963990832963606),(836,114363101438023),(837,35738087718941),(850,1089970077414260850),(851,8966090515553747280019),(852,80273610948662),(854,837749804301860922),(856,9187577558973267247304),(858,14161633480),(860,927840490828922958),(861,4722911454162711928864),(862,69521130766643865874161798),(864,981864992377716826),(866,98968060395688),(868,8966104026902922125513),(870,1085487371528036553),(872,14564286664),(874,9150670554527931408584),(876,1121528813937426640),(881,837768498281513018),(882,1121528812863619273),(883,136903694680245),(884,136905574121681),(885,133606502006965),(887,83016886444082),(892,1089999766509469807),(935,702628066685820956),(936,950326597691858975),(940,680106771759169623),(962,1094495120471548102),(963,8590655520),(964,62127709175878),(965,126457662546031),(966,1035906536960811024),(967,60480119693347),(968,1777873),(969,113813011112078),(970,131956831797359),(971,1117019161626460249),(972,4722659249284238778385),(973,1117024659184681049),(974,6420237140058287759494),(975,65289927250921474755551330),(976,932357836364963985),(977,4722875425365424341009),(978,129756399468732),(979,1094503917638443206),(980,119311441690777),(981,576509136184016927),(982,48383880863775),(983,576521231751929915),(984,544971292731129894),(985,9150666051479267770566),(986,972895730972352647),(987,810742502202261534),(988,977397681265098894),(989,119311240364231),(990,116562259992721),(991,954876934080757899),(992,132505849700559),(993,968386083359498375),(994,128657491705979),(995,51682885525526),(996,864790096045736000),(997,1094477525801844870),(998,118211527385238),(999,4722911480553876947000),(1000,116009685147786),(1001,102266997989522),(1002,16375980203),(1003,132506923630800),(1004,1121523864993988761),(1005,136905506832562),(1006,132506923581642),(1007,1121530463808848073),(1008,1581086),(1009,576512434651791377),(1010,1085497266528444559),(1011,105563720523806),(1012,70374113148959),(1013,4722659247084745785361),(1014,105565599572026),(1015,119859653386330),(1016,864771402066083904),(1017,1094506661450473502),(1018,1040449725382910154),(1019,136904768684245),(1020,128651115585590),(1021,51682952618016),(1022,128656685785142),(1023,131946697375776),(1024,1794248),(1025,136353803870262),(1026,75263602133733207933354120),(1027,1121530462063755417),(1028,1080977170870689822),(1029,8929206035155875692742),(1030,1116998273120755879),(1031,9150670557827942711496),(1032,1062978718233125003),(1033,136905506963634),(1034,1094504467595583658),(1035,1058459725644292241),(1036,968388282987126926),(1037,4501523519625432326170),(1038,136905507012824),(1039,132505111470256),(1040,16644571265),(1041,134156593365165),(1042,62871780463815627174445190),(1043,1040450275608510671),(1044,1080992564033478686),(1045,1094487969752801310),(1046,8486484121853924925523),(1047,8929260079443331440723),(1048,1053955573106466846),(1049,8486340029205837258813),(1050,8929061886975671803965),(1051,8523413693231168536710),(1052,1040450825364299978),(1053,67625804111897),(1054,972895730300936330),(1055,576509136184401952),(1056,132505111175335),(1057,9150670557827942441133),(1058,131957099716711),(1059,8486340030308973068315),(1060,16644964481),(1061,132505715417264),(1062,131957100232815),(1063,98967590600758),(1064,70730204160228680669446282),(1065,1044962120431968431),(1066,11744493598),(1067,136352328261805),(1068,118211594518678),(1069,113257147588662),(1070,508967238281003088),(1071,1080983764786307162),(1072,65289669010057027776749704),(1073,1094503917571219669),(1074,113812742193233),(1075,1094503917571063974),(1076,936862532081139847),(1077,932356186829086859),(1078,851250702679736352),(1079,8523413684425008275478),(1080,72846488431799445993488416),(1081,1116976274834137143),(1082,981904030141407378),(1083,8486466149785069477952),(1084,1094503917638443174),(1085,4722911482202137485337),(1086,1044962122311000233),(1087,4501415413990170116127),(1088,119861130453138),(1089,129207784136843),(1090,1058466322848465038),(1091,8892393606303452627088),(1092,129207784038539),(1093,1117025214175502509),(1094,6530723929370300702752),(1095,132506923581610),(1096,292764215704494102),(1097,4722659249284775673885),(1098,129207784300717),(1099,7084261359569871495198),(1100,4501523521823851372599),(1101,252231819058208793),(1102,544965794837291033),(1103,7933045819780329840787),(1104,517946396499173398),(1105,98416425255046),(1106,83016886444070),(1107,131955220668523),(1108,1121524407836917814),(1109,851250702679670816),(1110,67076316872730),(1111,1058466323049865370),(1112,9150449786876590481433),(1113,1040445877025054862),(1114,14161641672),(1115,1094495120404332698),(1116,131955220938833),(1117,129207784661197),(1118,968390482010407111),(1119,4722911482203815600184),(1120,118211594215559),(1121,14564294856),(1122,936862535235395735),(1123,7084401006900703273116),(1124,47833453879321),(1125,4058644027621698166801),(1126,118211594494102),(1127,73450730012249808406995078),(1128,1094495120471548054),(1129,132506923630768),(1130,128657491845258),(1131,75263159357832243644145800),(1132,133605831172309),(1133,553978492321464352),(1134,1058466322915647686),(1135,576512435188662297),(1136,67625803841561),(1137,1121530462063894697),(1138,136905573990569),(1139,8966180598543021719758),(1140,8855405545307201470523),(1141,120410617782426),(1142,968389932053233811),(1143,127007620407462),(1144,1099011915513651410),(1145,544971293066723360),(1146,74962255829774824605220881),(1147,73450582456301171074187318),(1148,136905506963666),(1149,1085497266528559277),(1150,1121528813870252208),(1151,16309305557),(1152,36876296263881448235851818),(1153,544997684231471129),(1154,64987548258139110620332170),(1155,1040449725517127830),(1156,129207784562893),(1157,936862535235395729),(1158,136905507045564),(1159,70375925571663),(1160,614088687900872197106937569428),(1161,133605831123122),(1162,1094504467595583690),(1163,118211594018951),(1164,8486475169637500305608),(1165,4501487490828413296666),(1166,136903896277145),(1167,7674777865008324853814),(1168,1040451924674601159),(1169,463919145969901590),(1170,133605831139541),(1171,711654505246343185),(1172,75264192533105464797053010),(1173,8486466158589753508040),(1174,136903762043084),(1175,4501415414540529975325),(1176,1121523314097201318),(1177,1094498968359354514),(1178,9187577559523492823249),(1179,968388282986668167),(1180,113809252556943),(1181,1085481323207401670),(1182,1121528812259319953),(1183,118761685926023),(1184,113813011087441),(1185,114363102478471),(1186,1085497268139139241),(1187,74962293209726506625507528),(1188,1094498968963571890),(1189,119305602318416),(1190,119305602318368),(1191,932325396946477086),(1192,4501428942383385894943),(1193,1094498968963571893),(1194,1121528814205788361),(1195,8966135553749580988562),(1196,1080977166172602400),(1197,515045623493308057539496787994),(1198,544987237864570912),(1199,65289410570967669760229521),(1200,1040450275608019079),(1201,1040455772025503878),(1202,1121523315976634537),(1203,8560329705974331457736),(1204,1040455772629491847),(1205,1121530463808970968),(1206,576512435255762973),(1207,35737886392352),(1208,981868287690809377),(1209,65288783381671362860073107),(1210,534855084593230290777869066390),(1211,62870046267194771252543623),(1212,1094495120403939478),(1213,136903761952921),(1214,1121528814205984944),(1216,8523413693780588871814),(1217,391843957598208031),(1218,1058466323049701515),(1219,4058752127208774099023),(1220,423388397718429725),(1221,8670987639222433071242),(1222,468430992672677958),(1223,1058462474557808840),(1224,1121528814205984976),(1225,4722659247085215547417),(1226,1040450824424702118),(1227,132505111339181),(1228,8634058125577939419334),(1229,1044962122311327951),(1230,8966158070098450620623),(1231,1040450275608436886),(1232,1040455773166624934),(1233,1053937981860438159),(1234,117657944973335),(1235,517963990832963654),(1236,114912791167120),(1237,423388398255300637),(1238,136905036882101),(1239,4501523521824455581746),(1240,4243233079294843084879),(1241,69521130771167260804972683),(1242,579425459663930110651060027592),(1243,5906112537),(1244,136905507037415),(1245,134156593750204),(1246,9187568539678377894089),(1247,51682952618013),(1248,50033685176349),(1249,8892393620597372199057),(1250,8892389113699881304268),(1251,36876480744838482845556810),(1252,837756402579759239),(1253,127008291610823),(1254,1094503917571219657),(1255,118761685434451),(1256,1121528814138753193),(1257,517965640301690954),(1258,1058466322848104590),(1259,972895731106177177),(1260,864776894657339417),(1261,133605830860978),(1262,1638557),(1263,1121523315976298665),(1264,9150666051479267508390),(1265,1085494518957547718),(1266,136903896277207),(1267,1085494518957662409),(1268,4243246591743059877958),(1269,8707921672960638042284),(1270,132506990485680),(1271,132506990485703),(1272,1116991675178483832),(1273,1085495067505336465),(1274,132507057684680),(1275,1085496717980950733),(1276,8892389116999019921579),(1277,9150675064173530349741),(1278,124806650757288),(1279,1040450275608510665),(1281,1099011914909573335),(1282,1094495120471548039),(1283,1080950777289375774),(1284,1085496717242679497),(1285,127008761258150),(1286,16711852216),(1288,132506923507913),(1289,1053941280395296874),(1290,136904835915995),(1291,4501343356396132057099),(1292,134156190711981),(1293,1121528264047395029),(1294,810742502403670154),(1295,517963990765346838),(1296,136905507012792),(1297,981870484633411611),(1298,972895730703859847),(1299,67078330368094),(1300,83572547657757),(1301,711654509138894875),(1302,1035926881885814886),(1303,8590934126),(1304,1085495067438088337),(1305,1094502817254269129),(1306,1094495120404390089),(1307,391843957598109727),(1308,4722659249834464370713),(1309,9187311814154826997899),(1310,134703060787329),(1311,9187519004480322003148),(1312,4746653332921490591293670314074126),(1313,9187406391946964574286),(1315,2373324208112046637570627813646370),(1316,1058470171944239243),(1318,8080624277619236724887),(1319,986402681496150155),(1320,1062978718568915114),(1321,1085496716705767594),(1322,936862535503978671),(1323,1121529912375124149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194a4bfc40b0e39 0x195a12bc87304ae 0x1932439c8731162 0x22c620689a5018a) (w 0x1652500c00b1439 0x2942507c57d0516 0x32c3374a1d8a26 0x292e13f8982948b)) (q (w 0x294611182290d89 0x1d2252cc30b134d 0x18d252dc7450b36 0x152a52ec64904fe) (w 0x243c34e4a5f89be 0x298e305872894c3 0x1a8a30bc5cd0c2d 0x1c7a532c68d0d76))) (q (q (w 0x133c2cb4a678b96 0x1d3406586fa94d3 0x1e5424e884c8e9b 0x7e615b81f894d7) (w 0x1d22536c10b0de1 0xb5c4864a6f8b3e 0x137c5184a718a2a 0x1540474a738452)) (q (w 0x5940b5862e94eb 0x100c20480f094ef 0x1d3e3a7868694f3 0x29ee37b827f0e95) (w 0x29f6427827f13e1 0x29fe16b82d50dc5 0x2c003800d0c21 0x2a0e0b286789503)))) (q (q (q (w 0x3a542c23d135d 0x15d42c94a87821e 0x2a2e0a786749513 0x2802546c59f0e0d) (w 0x168c3bd4a8f83ce 0x27ea548c62b0e2e 0xc342414a9385a2 0x168c3a24a95885e)) (q (w 0x10bc2094a978e16 0x168c3be4a99861a 0x168c3474a9b8e32 0x5643174a9d8d3a) (w 0xb341a74a9f829e 0x16843b2434f832e 0x1b141f64aa18efa 0x1bc42d186fe87db))) (q (q (w 0x2a7c49386309547 0x2a7e2cf86a0924f 0x2a9634785a50d31 0x2a9e33281690e51) (w 0x2aa62ce85a50e2d 0x2aae0ad81550cad 0x2aa4387859f0ec5 0x56c0b4864c9553)) (q (w 0x197c2d28654955b 0x1bec2d286f0955f 0x344fe83ec9563 0x2c00386c087db) (w 0x53c3254ab3801a 0x57c3354ab582aa 0x246a55acab50c9a 0x10e438c491b8b42))))) (q (q (q (q (w 0x192c0b3862e956f 0x2adc32a4a299452 0x2ae63058760956f 0x2aee0ac81670c99) (w 0x2aec31881550c59 0x196c0af86789577 0x19940af8682957b 0x5d410f82f4957f)) (q (w 0x262e1ae898a82eb 0x2a4a560c6c51025 0x14344f54a93832e 0x1c442d187709587) (w 0x2b1e1b98050958b 0x15220bac2cf02e9 0x2b2629d87f506ea 0x2b2e18f85090849))) (q (q (w 0x209c21b8a4d0fe9 0x266c28487b3048e 0x1092123c9e1063e 0x9bc38647b3863e) (w 0x2c003818284df 0x27861688a188307 0x286638585a50e7d 0x1ee2474c8e90e29)) (q (w 0xd1c1844a4d863e 0x2b3e081870e959b 0x2b4633284310ea9 0x2b4e32a84310e19) (w 0xe0a56ac11d12f1 0xb2453f41f783ee 0xe4624083908707 0x2a4a240c4731355)))) (q (q (q (w 0x65c4fd4a7f844e 0x11ce239896c93f7 0x16222cec59d1509 0x11ec520496d8b86) (w 0x23d623a88f488f7 0x246a520c5b51299 0x11d4520447d88fa 0x246e0f58a0088eb)) (q (w 0x2906323859f0c6d 0x2a16333859f0ca9 0x2a4e33185a30ca9 0x2b5e31b85a50c7d) (w 0x1c3256cc7c70e61 0x149c3a3470d885e 0x19ba3c5c78b0ee6 0x148c3ba4adb885e))) (q (q (w 0x148c388477b8ef6 0x148c3404add8e26 0x148c3af4adf8cfe 0x7f41cf4ae18eba) (w 0x6cc12341fd8a02 0x91e4cd89a11596 0x1d0a4ffc9ff0611 0x16943ae47438a4a)) (q (w 0x1b142b24acb8e22 0x1c42571c9e113fa 0x1a3a572c7150a3e 0x167c3524a9f953e) (w 0x167c38a4ae78dc6 0x1d52575c77f15d3 0x1c62576c781085e 0x1c3438c4aef8b3e)))))) (q (q (q (q (q (w 0x41e083847c95e3 0x2bce3c0851f0eed 0x2bd65558aad0d21 0x19520b3c1670c71) (w 0x183257bc70702d2 0x1c8257cc6110a3e 0x1ac25a4afb8b42 0x2bf601889dc896b)) (q (w 0x195a537ca6f0e15 0x1694360416782ce 0x5c40774aff8d5a 0x2a2c3484b01816a) (w 0x2c0e017800a9517 0x159a524c1d31491 0x5c409c4b0587ba 0x124429882f0960f))) (q (q (w 0x1c1c2d287209613 0x2c2658485be9617 0x2a2c0b2815b0cd5 0x1c740ad86949517) (w 0x1c940ad869a961b 0x3cc01980ee961f 0x1fc40ad85fe8067 0x2c4e0ad8b0a9623)) (q (w 0x2c5638a85a50ec1 0x1a1a58bc031011d 0xcd44004b1988d6 0x1c9a58dc423084e) (w 0x180a58ec7250a46 0x148c007404f809e 0x1b5418446038c1a 0x18961d886250c1b)))) (q (q (q (w 0x2b0c44781e913f5 0x6240c2888e963f 0x251e28789469643 0xe6c1818375101d) (w 0xd244a043759332 0xc1c1dc860c9283 0x210e28888428c1b 0x1c2a591c7fb0e41)) (q (w 0x3ca592c7110a4e 0xce407a4b2782e2 0x21dc38e4b29866a 0x1d0e3a187709657) (w 0xd741de89ef0735 0xec41cd4b2d9002 0x148c2938744965f 0x148c34e47438e86))) (q (q (w 0x2a42b44b318d36 0x5a43164b33814e 0x2c4c552462d82d6 0x2cd60b2861a9627) (w 0x29dc33a81630c71 0x293e1e08a4e82c7 0xe82582c5771609 0x6244d04b378092)) (q (w 0xaae18f82ab107a 0x115259cc0c11141 0x6c0d144559162 0x13141a3884103fe) (w 0x14ea00dc4d10a96 0x75a458c7f506e6 0x7f42a44b3b809e 0x10ae06b842a967b))))) (q (q (q (q (w 0x159206cc0d90f09 0x2cfe2ca88e5034e 0x1bca5a0c333083d 0x14843bc487390e6) (w 0x7c2124b43914e 0x5343174b458046 0x298434a415782ae 0x1dc4a8462f8d32)) (q (w 0x298653d82ec92a3 0x1c825a3c15b0e4d 0x5ac3904b4982b6 0x1dc247463f8c7e) (w 0x2d365a486989697 0x1a425a7cb470d39 0x52633a86570292 0x26225a8c1530c95))) (q (q (w 0x25c4390498980ee 0x1f8e03b87e292e3 0x2d4e38e85250e4d 0x2d563af85250e7d) (w 0x1c9240fc379103d 0x5a5abc71d0a4e 0xde436a4b5985ba 0xdcc0f8881e8dab)) (q (w 0x2d7603b8b5896b7 0x1d123a8c75113fd 0x3a453c8a71686 0x41c34149ff80ce) (w 0x28c3e941078ef2 0x164425c85629687 0x2d864a8869496bf 0x25da5afcb5f083d)))) (q (q (q (w 0x5345a84977968a 0x2d8e407878a96a3 0x12325b2c2e5002d 0x55434f4b6795ea) (w 0x2d865b0873e96d3 0x1f0a4d5c9ab0ce9 0x1f145174b6b8636 0x2d925b6c29d1042)) (q (w 0xaf45304b6580ee 0x208438e8679161a 0xaf435d86fe94c3 0x1494340877d168e) (w 0x29845b68b531056 0x15a2530cb651042 0x2dbe21189330146 0x2db43a187511055))) (q (q (w 0x11bc5b2829d0f8a 0x28ba530ca6108da 0x1cfc3af8b6d8a4a 0x208414e87c514c2) (w 0x2d406880f094c3 0x26064c0830896e3 0x17b41bf892505ca 0x722f6c8e7093a)) (q (w 0x1eba00ec5a50ea2 0x249400e475180ee 0x76473849d06fe 0x12741bf892508e1) (w 0x1aec37d4b7391ce 0x16fa5bac67d057a 0x11c41bc837f16c6 0x1694410891907fa))))))) (q (q (q (q (q (q (w 0xc0c1ff45bf80ee 0x1d945ba872087ff 0x2dcc1ff88210b7e 0x8bc04b45bf94c2) (w 0x8be07b813310ae 0x143442bcab90e7d 0x1a7a00ec8e7003a 0x27f25b1c6950756)) (q (w 0x8640ea844f05aa 0x143450484871086 0x2dd603b878b002e 0x121c0ea820b1155) (w 0x1c8455c850d1412 0x27745ba87510e7e 0x2d9400e846f1042 0x1e0200eca610b7e))) (q (q (w 0x16944a845bf8c16 0x2dd65b28a8a9157 0x18b40b34b77803a 0x6d40db822901f2) (w 0xb5409a82d713fa 0xc24504848703aa 0x11bc0a3850d089e 0xc4334413588da)) (q (w 0x1e9c0d9880d0d8a 0x16a42b2841715ea 0x17b418c84c70a2a 0x59e0a388e7093a) (w 0x59c3c588210f5d 0x745bb813513ba 0x2c420b3c07714c2 0x8bc078406980d2)))) (q (q (q (w 0x34c01882e50f9a 0x59c4b8863f169a 0x29845bb813513ba 0xa5200ec01d028e) (w 0x33c212825f01a6 0x1f4c4098b050972 0x15c447285910bce 0x1f4c2b241358856)) (q (w 0x15c42158135093e 0x254450341358bce 0x1a643f787e882cf 0x2d8404b88b902ce) (w 0x12e421280e701ca 0x7b414a87d31026 0xde41c0825f05b2 0xfa41fe8471019e))) (q (q (w 0x23942678b5f079a 0x15c42c885e70f8a 0x39614e801d026a 0x39e2b283e90fa5) (w 0x179c072849f1232 0xa7400e83ff0ae2 0x7414e81351516 0x127c07383ae81cb)) (q (w 0xa7407289dd09aa 0x742b885910bce 0x97c0fa82d881cb 0xa741ff80cf0d6a) (w 0x39e1fe85e70ae2 0x4d62e385cb0e51 0x16944a88a0716c1 0x29c44fe416790ae))))) (q (q (q (q (w 0x59c57a828b055e 0x39c4ee84db16ca 0x3944dc83af079a 0x15c42c888e50bce) (w 0x1d8200ecb5d003a 0x282418440e588ee 0x1232073c50d03aa 0xb9403b8a8b1042)) (q (w 0x2a0c38e41678852 0x740b380168367 0x2dcc36a416780ee 0x2d945b341b787fe) (w 0x208423784290f52 0x59e0b3801d00ee 0x1ca20eac1650d05 0x2d740b3422f8c32))) (q (q (w 0xb640f6828282cf 0x264424f881304b6 0xde42b880cf053a 0x59c201847106fe) (w 0xeac5534381803a 0x4d424684890366 0x10a41c0842b80ee 0xe0600e8167088a)) (q (w 0x17b603b8abd0919 0x123424483ab157d 0x1d1a2f6c0770bda 0x89c2f685c7020e) (w 0x59c22284290702 0x57c5914107803a 0x111432f84290cfa 0x17b603b801d02ce)))) (q (q (q (w 0x1cfc1c0822701c9 0xa743e28167020e 0x740b3844113ba 0x51c3fd89aa81cb) (w 0x75c033804b028a 0x254429e81fb045a 0x96c2b383cd0b7a 0x13f428081f513fa)) (q (w 0xa743eb843b09ba 0x1dc2d285710852 0x12e22284290856 0x2bc05883d91155) (w 0x1a0c33283a70256 0x171c5b187470ed6 0x2ad4515848d0916 0x89c03b854f05be))) (q (q (w 0x1114214840d0096 0xdcc2f680af856e 0x11c41b5837906fe 0x3942b88403019e) (w 0x2ae2058c01d02ce 0x19f40af80b1044e 0xdcc057873f0cbe 0x33c1b5837906fe)) (q (w 0x11142b8840308e2 0x2774072801d02ce 0x7600e81670882 0x2d44326815d0cd5) (w 0x243c38940af8292 0x114a072c70b0163 0x67c498410780ee 0xc940d084c68257)))))) (q (q (q (q (q (w 0x5760ed82b48293 0x59e1fe84031231 0x3921c0c60b0e29 0x5944a643a78fda) (w 0x1c3a1ecc0770ce6 0x1c3a1d3c01d074e 0x7438c85c301ca 0x1c542e380b081cb)) (q (w 0x1c3c1d380e5044e 0xe02058c01d0e16 0x19cc0b2870b036e 0x59c23840e5803a) (w 0x2c41ff8b7301ca 0xe0a072c01d0e0e 0x39c24382e70432 0x1c2c347815b0702))) (q (q (w 0x27742368b650e0e 0x7405880e508de 0x1f8a072c07716b2 0x21b448640e782b2) (w 0x179c35882790a1a 0xffc33983d902ca 0x6de3f687070ae2 0xa2c26d8af70701)) (q (w 0x238c4fe85e70b22 0x11bc4ee8a71125a 0x26e41578571036e 0xffc4a586b0836f) (w 0x1c541d585c70ae2 0x2b8a1c1c077044e 0x277447185e90512 0x15c44dc81b70706)))) (q (q (q (w 0x7438580b101ca 0x39603b8a268163 0x18c20dbc2e10dbd 0x5a0b0c66b02c2) (w 0x1dc058838385c2 0xe0e03b83828163 0x1a321d3c15b0d45 0x1fe437d43d982b6)) (q (w 0x114e4fe8ac08857 0x582246c1650c15 0x59c194415782ae 0x1df20b0c0b11232) (w 0x123a194c74b0a4a 0x1dc22b8077070e 0x103e03b840e870f 0x115a247c0770921))) (q (q (w 0x1dc245445780ee 0x122603b84888917 0x104220ac0770829 0x1dc22c441180ee) (w 0x124603b858288b3 0xe4a1c7c077071d 0x1dc3fd439380ee 0x16f603b89d28b07)) (q (w 0x257200bc077002d 0x1dc4df45c380ee 0x186603b87c68bdb 0x206a36ac07711bd) (w 0x1dc56c47a780ee 0x1f1e03b8b088f5f 0x1a3203bc0770add 0x104222ac9a508aa))))) (q (q (q (q (w 0x1154209456f879a 0x14440f885488f9b 0x16540d385668a23 0xe323f1c57307fa) (w 0x1a523fcc5b50692 0x1fee39e86f71306 0x11ee1a6847b0ea5 0x1fd23a9c3d30829)) (q (w 0x2d14155435586aa 0x206e1d58b4a901b 0xa5242bc57b12d5 0xb74395429584c6) (w 0x22e628b897c90db 0xe8246fc5191321 0x50418448e380d6 0x239e0b889728283))) (q (q (w 0x1a12498c3a51695 0xf9c483468b8d16 0x25364bd8a0e9297 0x1bb24aec4db0a95) (w 0x25c60ad86a105ca 0x3e2436c86d0dd9 0x25c443649738f22 0x3c43c8809692e3)) (q (w 0x26ae3bd8a2e934b 0x26fe19d833511b9 0x281e23389d39186 0xe8a513c4930e51) (w 0xf4c083485190a2 0x289e5138638820f 0x260a530c3a50b85 0x17942ca4a71847a)))) (q (q (q (w 0x7b40f980969507 0x27a64f4872a954f 0x90a55cc53d0d45 0xdcc1b342438c2e) (w 0x185e2da88ca86cf 0xe7c048804303ed 0x232e2e587c883ef 0x232c55ec217002d)) (q (w 0x165c2ca84dd147a 0x164451e88ca957f 0x255426d8ac18a32 0x1c944f4872695b3) (w 0x145c2f288ca93d3 0x2afc0da8ad90612 0x15142c785eb1042 0x6d456c83090a2e))) (q (q (w 0x163e4108abf0762 0x152c2a484db13e9 0x4d441083b10b1e 0x265c1ca81f48b1f) (w 0xff42d888cb083e 0x1654472850d0bca 0xe5609a88210af6 0xc2c2e585b513d1)) (q (w 0x127c49283fd083e 0x215c2c884c9072a 0x163c09a88210af6 0xb9c1b98a54872b) (w 0x24b41d88549053a 0x2d941ca8135087a 0xe5409a892d0a2e 0x16c416388ca8b1f)))))))) (q (q (q (q (q (q (q (w 0x163c3f645eb935a 0x15142c684dd0bd6 0x4d449683b10a2e 0xe564108395087a) (w 0x163e2a187f70761 0x13c0ee82e103b5 0x7ec11841db83ce 0x76e41081db0b1e)) (q (w 0x97c47281e91401 0x189c39542318b2a 0x24343f685cb0cea 0x64c28c81e90bd6) (w 0x1e435e41e98af6 0x7660ec81dd0006 0x151c2c7c4dd0bd5 0x7a40ec89350c4f))) (q (q (w 0xe5453383bd13ba 0xec442b857b0fde 0x766410813503b6 0x24aa0f4c5cb0e49) (w 0x13c28b84db06d2 0x1af647e85490a96 0x1fde2ca825f1401 0x76c0ec86bd0269)) (q (w 0x1fda0ecc821072a 0x1af62d881db91ca 0x264421647f78faa 0x27a64aa83b10612) (w 0x20844f4857b0fed 0x76409a850d072a 0x1fde2a1859083b3 0x1bca4f4c5cb0e4d)))) (q (q (q (w 0x27d62e5872b14e2 0xb944fa81e51571 0x283447f8279002e 0x127c1ca8a670b02) (w 0x215c2bd86270fda 0xee4184857b0fee 0x15ec49a8821077a 0x20841de83b90612)) (q (w 0x16cc497867483cb 0x17ac11b87ed0b96 0xff44e88567056e 0x143425087a513ba) (w 0x15ec42b81e5111e 0xef41dc87ef0612 0x15520f2c1d91042 0x136c4da45eb89ba))) (q (q (w 0x152447e854b0a2e 0x97c46546278876 0x14fc2d547f7932e 0x27d43f345ab8c4e) (w 0x16ac5608544925f 0x7942f583950fee 0x136c11f45ab9042 0x14fc2cb423f92aa)) (q (w 0x26cc44788d48fef 0x25544c8892b0942 0x189c2d585e70fee 0x764410839503ca) (w 0x8fc40041d9826a 0x1caa11fc13503cb 0x8fc0ec45ab8b96 0x271c0f441d99042))))) (q (q (q (q (w 0x16cc25185ab0c52 0x27a41a485070b6a 0x1514410833511ba 0x7641a081350676) (w 0x159c2f581a6847f 0x116c2d4823f1442 0x4d419d83410a8a 0x1b340ec88210892)) (q (w 0xc1419a8135165e 0x145c46141a783b2 0x69c410892b1322 0x7643c8839503b2) (w 0x69c0ec86d1026a 0x69c1e08134834f 0x4d40f2882083b3 0x28f429f8590847f))) (q (q (w 0x8fc31382231196 0x4d40d3893d03b2 0x75c44743959042 0x26cc1b984a106d2) (w 0x17944d6892b0bce 0x28f44b5839512aa 0x189c111821d1196 0x4d449e81d9047e)) (q (w 0x2a0a11fc821034e 0x152411188cb147a 0x69c09a893d03b2 0xad417343959042) (w 0x1ac03989a3024a 0x9640fb842300ea 0x283c01a83fd0a7e 0x266418485910b2a)))) (q (q (q (w 0x14342d785a91196 0x27741ca85190a2e 0x76411f8ad903ca 0x20840d38135127a) (w 0x7de10e8016806b 0x69c0ec80350506 0x172c38e4035826a 0x16d425941a7806a)) (q (w 0x9042ad41d9892e 0x90a11fc5b307ae 0x8fc48081c7038a 0xc3c3c785b50b66) (w 0x14ac2da81d905ee 0x13c424b81a7026a 0xdac28b85450992 0x125c2ee8a67125a))) (q (q (w 0x4d421485b50b66 0x7160d3834d1042 0x15c4202801d0841 0xd43f781c50b56) (w 0xd042c9401d9042 0x158c40080ab0fa6 0x19d20e2c5711026 0xb9449741c78b96)) (q (w 0x9e44968a67002e 0x7142a285930a2e 0x127c0f489e9003a 0x16a44108135053a) (w 0x7440083410656 0x4d441089e9093e 0x12c43a401d83d2 0x75c25085670012)))))) (q (q (q (q (q (w 0x13f43f7825b03f6 0x2d6c2d882d90a02 0x163423783731002 0x13b428687d70876) (w 0xd414e801d1422 0x163a00ec1351042 0x4d441085450b1a 0x299c17187cc8097)) (q (w 0x25ec4968a67061a 0x743f6804b0a2e 0x4d4410842903d2 0x7fc00b401d834e) (w 0x100c1848335098a 0x133c47e89910a2e 0x1e4409a8821003a 0x12e12b8872803b))) (q (q (w 0x7162da830d0719 0x16420ecc27d1141 0x166211fc96b075e 0x90600e8a3d0bca) (w 0x1e92121c01d0b21 0x22d2187c54513de 0xdae410813509b6 0xe3627e83731389)) (q (w 0x1af21cac5cb0c71 0x1fe428685010bf2 0xd340e243d78af6 0x7a418683d713d2) (w 0x741d285e310ae 0x71609a87ef1042 0xff42b189b10b55 0x16a44f4849f0612)))) (q (q (q (w 0x10ec0f484c909b6 0x23f42a5881f0a92 0x4d410e8821038a 0x1f9c0318017072a) (w 0x145c1b541c596ca 0x23f42a58549075e 0x208409a801d006a 0x178c42b816686d7)) (q (w 0xe5410e836b078a 0x1f9c5338063002e 0x2d9409a801d006a 0x25720b3c1c51042) (w 0x87423188010bc6 0x1f9c0318017072a 0x20845b2813502ce 0x118c372830880c7))) (q (q (w 0x208400e813508ce 0x85c12088ca82cf 0x208409a85410432 0x9061868616838b) (w 0x125c120879f14cd 0x121c4be89e903d2 0x16ac5b287e70b66 0x16442b58333103a)) (q (w 0x136c1d283c5072a 0x7a600e8821026a 0x16a40f481c5002d 0xc2426d81670b22) (w 0x4d400e846708c6 0x274425141679042 0x71626e881d12ca 0x5842cb84350aa9))))) (q (q (q (q (w 0x5860e284dd103a 0xe941c7847b0fdd 0x165c2d481b50a9a 0x18c2da89d111ca) (w 0x59c0b081c509ba 0xd400e81351042 0x1fbc08181c6806b 0xf4c4058a6680c7)) (q (w 0x71e121882082c3 0xd2428081f503b5 0x27a428684570b62 0x136c4ee806308fa) (w 0x4d400e85b3038e 0x1fbc5b287e71042 0x11f44f441c782ce 0x2774184806316b6))) (q (q (w 0x1fbc5b287e7026a 0x15f4465857b02ce 0x18e01a8821038e 0x7c41a481610b79) (w 0x1fbc00e88d313de 0x232c2d4857b02ce 0x15c42d580350afa 0x208403184db038e)) (q (w 0xc3c4054035826a 0x742de83d314ce 0x16ac2d685a90af6 0x15c409a806309b6) (w 0x27a41a68821038e 0x760b387ef006a 0x69a01ac10b08b1 0x85c36f401d803a)))) (q (q (q (w 0x71435c851912fa 0x28fa031c96b0afa 0x237c4c889fd0a2e 0x7142be80630762) (w 0x13c2031c96b10ae 0x166c24b84b30d12 0x28b430188130d4a 0x2c00386c51426)) (q (w 0x146428689fd001a 0x1b6426e84c90a0e 0x58600e8a2e826b 0x1b1440986a50b36) (w 0x223c301800f13fa 0x3400580071402 0x2af436c84dd13fa 0x57209ac1350a92))) (q (q (w 0x21641718a3b024a 0x33c1fe82e10c4e 0x277428b850d0a7e 0x1b6426d89ad03ca) (w 0x165412f8259032e 0x2c72092c1350afa 0x28bc56e8adf1126 0x27745b2801d015e)) (q (w 0x136c2be859504f2 0x283c092850d1522 0x16542f286d9026a 0x33a057c1350afa) (w 0x200405787e313ba 0x15f4507859504be 0x1b6426d84dd026a 0x745a540af80c6))))))) (q (q (q (q (q (q (w 0x2bc1e08417074a 0x13744a28598815f 0x4d628687a4824b 0x113a0aecb65015d) (w 0x16420b3c4fd06e2 0x16dc36f41a787a2 0xb1c12641c78e86 0x283c52180ab1046)) (q (w 0x15c459f85630aca 0x157a0edc15d0bce 0x277439e89970366 0x136c0d380b113fa) (w 0x20742b8890d0bca 0x7425089d10bce 0x18c0b087430a1a 0x136c2cc41e582ba))) (q (q (w 0xd9c35c88010bca 0x49628684fd024a 0x1ae426e821911a5 0x223c0e981250afa) (w 0x1d0c36f81e5038e 0x496031815d02c2 0x167c38581d10dbd 0x71e157888f0e92)) (q (w 0x69c4fe82c71431 0x179c2b8890d0bca 0x14340e384a113a2 0x69e092806302ba) (w 0x69c24f81db14b5 0x18e031815d024a 0x264a092c1b7152d 0x6dc38541c782a6)))) (q (q (q (w 0x49415787490b3e 0x9e4175890c836f 0x16e438e801d0a72 0x1b5439e41d18992) (w 0x196c34a8a3302a6 0xb8452182e51432 0x1fea0edc4a10a2a 0x28cc0388567046e)) (q (w 0x7d450c809108b6 0x17944fe82c703e6 0x85431e81db121a 0xcf436f81d10416) (w 0x9e40de86b1068a 0x12842f3881d0ae2 0x1c7400e8125036e 0x1c2a038c0630e8e))) (q (q (w 0x26e43a4859f05c2 0x4941708a96824b 0x6de50a881c824b 0x1c603881250dbd) (w 0x4964b383330981 0x7220e8ca7b0e39 0x1e2a0e4c35107c6 0x15220edc8a7093a)) (q (w 0xb404a41e58782 0xb8c34b41e980da 0x62a0f8c15b0316 0x7c60f8871f05b6) (w 0x4bc0f9c01f01e1 0x4be0168097012a 0x7d602d83c3012d 0x162c1788535091d))))) (q (q (q (q (w 0x10a400e87868483 0x99e12f82668487 0x2d2a175c4b90b21 0xa24544430d876a) (w 0x164414a85968513 0xc3e4bd85e6852b 0xd74199c7931001 0xdae28e8a2e86a3)) (q (w 0xe3e0c582e10dc1 0x13321cac1970c01 0xa044b641ad835a 0xf5e13f88f287a3) (w 0xa0a0d7c1af0741 0x53444942838f22 0x104c3a68698829b 0x9fc38343e3934e))) (q (q (w 0x42c38a44058e32 0x13b40d3444f8ec2 0x2aa40d88a90834f 0x7ac27c81dc88f7) (w 0x1e0a0eec209009e 0x10a409d842f015e 0x10bc3c141eb870a 0x125e217878688fb)) (q (w 0x1c5c554846b0d15 0x12944a087e8899b 0x147c3a48775062a 0x11ac3b187510a42) (w 0x1a844b8883513ba 0xba400e871716ca 0x13c609e875689bb 0x744b884dd05dd)))) (q (q (q (w 0x27543b144dd85d2 0x2d9435080fb0216 0x744b88b4a89f3 0x13741db853105d2) (w 0xe8401481dc89bb 0x1d451881e5073e 0x1f5a014c3c1043a 0x262c46e84a10972)) (q (w 0x77652780290782 0x13743bf8029002d 0x1e0c4bd8a688a63 0x9e413e827f0cce) (w 0x2fc06584f08a6b 0x145c1dc899089e3 0xbc413f85350f06 0x25c41db877b0a73))) (q (q (w 0x23f229fc2e9003a 0x9fc29a87830772 0x133c2b687828a83 0x130c30f85558992) (w 0x9d415c819b0bc2 0x1db4278854105da 0x2d9435089710d9e 0x8344d582e9003a)) (q (w 0x7429f820b0422 0x13c6251877f05d2 0xba400e89710a71 0x26ac2aa84c28a73) (w 0x83415c85e10c3e 0x1b3c3b682f105da 0x744b887eb0946 0x15044d5453f85d2)))))) (q (q (q (q (q (w 0x1c0c29f82e9003a 0x1c0c2788203040e 0x13743bf8717002e 0x1412103c5310c8e) (w 0x822278c36103a6 0x12e429c820b13f2 0x14c638184a1097e 0x107c0d3847d0ead)) (q (w 0x11641e687ad0852 0x1d8c1d283b90692 0x1a8444283a10746 0x13e41c282e916ca) (w 0x32c0f5841288fb 0x11f4185870305d2 0x20d20f5cb650d42 0x126c3338a3908da))) (q (q (w 0xc84189860f0612 0xab427881eb0eae 0x74381847d0a62 0x81c26e877f05d2) (w 0x5c5b286a10e2e 0x10ec1cb850083d7 0x5c10182050a1a 0x13743bf820703d6)) (q (w 0xadc29a82ec83d7 0x14041b881350942 0x1434243843b111e 0x744b88203040a) (w 0x214a101c70305d2 0x14344f7848709a2 0xdc429a82f0840f 0x25c446987d70416)))) (q (q (q (w 0x1e0a23ec2e9003a 0x12ec2678209111a 0x223c28084a108fa 0x1c0c174801d12e2) (w 0x20040b3447d8a1a 0x121c286897d0942 0x1aec3c144f98876 0x10ec09a82b709f2)) (q (w 0x25c423e81fb090e 0x80c38182e9003a 0x11f606584148407 0x80e00b82030efd) (w 0x7ac10186f9145d 0x21b4174801d09ba 0x250c102879c83d7 0x14040ee87c108f6))) (q (q (w 0x14345548b6506ba 0x1a120eec1eb1522 0x874323879908d6 0x2aa42d987170dda) (w 0x7ac548843b0416 0x2c7c26c88008407 0x80c39582dd044e 0x7ac5488aa90fae)) (q (w 0x11ee16e86ec8407 0x200201fc03f00bd 0x2a4455486ed040e 0x1aec381420783d6) (w 0x121c3c187a5056e 0x1cac2d9897109f2 0x774286820308f6 0x2b0a0eec1eb1522))))) (q (q (q (q (w 0x223c0ee81e703f6 0x7ac54882070942 0x191c10a84cc83bb 0x11ec395833300ea) (w 0x2a441ae81dd0efe 0x79e37681eb1552 0x79c3a485b31035 0x7ac4b881dd0efe)) (q (w 0x79e0b8895e83bb 0x6e621d81b90fad 0x1e4a0f5c40b0e29 0xc0c5b5420386ba) (w 0x11ee1da8490840f 0x4d621d84870269 0x1d82248c3831551 0x9f444d44cd91a6))) (q (q (w 0x3cc1a188c289b3 0x44c09c44dd81de 0x15ec3dd859689f3 0x1ef445945318b26) (w 0x132426584cc8a6b 0x14e60bb8096899b 0x1d7a29fc491145d 0x15641e98763020a)) (q (w 0xdc41d041058922 0x10bc24745418746 0x157e27085fc8aab 0x5722b1c3831521) (w 0x5a0aec385125a 0x168c393458d80da 0x10bc0c5458f8e0e 0x166e4e5849e8b33)))) (q (q (q (w 0x179a2d5c9490f0a 0x11ac54545bd923a 0x17862d987868bbb 0x1a022f5c2df1539) (w 0x17aa2fcc6730b46 0x17ae0b2858f029e 0x1f142f5846b0bf1 0x89414682f48bfb)) (q (w 0xb8c16d8a8a844b 0x18e2300c5fd08d6 0x55c33a86910296 0x2d342d08b4e8297) (w 0x18040abc5fd05c6 0x18a2d0c5fd05b6 0x37c5554063844e 0x5de0bb82248bfb))) (q (q (w 0xd2112c5c70619 0x17243d1430d8b4a 0x5f60be85608b8f 0x4ba0d6c4a70359) (w 0x89c0d3412f82e2 0x129e1828534834f 0x1f1a1f1c40d07c5 0x16d41c345358b96)) (q (w 0x9062e28240870f 0xbba2b0c5c5145d 0x1f3a2dac2e9003a 0xa1c00345c18b82) (w 0x82c2da45c5851a 0x172e2d9887a8b93 0xbb4300cafb0e4d 0x185e24b872c8c1f))))))))) (q (q (q (q (q (q (q (q (w 0x16ea0dbc429036d 0x168c38445bb885e 0xa442de461f8e6e 0x17822dec7c50ac6) (w 0x189e21785e18b42 0x2a6c14886d51525 0x189e2d085b30c4e 0x158c2b885bd0899)) (q (w 0x189e16d86268b7b 0x189c2de84971535 0xb6c20685a10b66 0x32c1e685ba8b7b) (w 0x16ee5518b65153a 0x15ac2c4840d0b31 0x16cc13f85bb0ace 0x2a8c2de858f0ac6))) (q (q (w 0xf340db866c8b33 0x204c2b88567093e 0x1f1454e85991536 0x6de5b285631546) (w 0xb0e16382c313f9 0x24320dbc383036d 0xb0c184859986fe 0x159a161c4d709aa)) (q (w 0x10a42f045bb8b5a 0x178644b868c8b7b 0xf94313c3830f89 0xe3c2c4856b0ace) (w 0x16262d98563036e 0x158c0db85ab071d 0x162421486270b57 0x18f622188008b13)))) (q (q (q (w 0x12c13f842b0b56 0xba42c081b7071e 0x1ef449b442b8b12 0x1f1416d86008b13) (w 0x12c4b6442b8856 0x160416d84670f52 0x159c2b585ab0852 0x6dc1c7842b07ca)) (q (w 0x18f454946018ac6 0x180455184290b96 0xf942d585670ad6 0x158c0db838f0856) (w 0x16ae2de85aa8857 0x16cc15b82bf0c1d 0x33a15fc2790f8a 0x288449682bf08de))) (q (q (w 0x15c424f82c3103a 0x16ac3e28aa11026 0xe3c58285a10856 0x22aa0dbc563036e) (w 0x288c56742bf87a6 0xd961b883648587 0x4162ac8105105d 0x1c2a1b8cb430acd)) (q (w 0x10ae34a873f0216 0x1cb2093c883024d 0x178435143a7874e 0x101620286f08b43) (w 0x1c04394827f0f01 0x16f65858a2e8b57 0x2c022e5c79b12d9 0x1ea45b845e181a2))))) (q (q (q (q (w 0x16f600e85bc8c03 0x1dda307c0d10159 0x159a31ec74b0a4e 0x152a323c3eb0496) (w 0x1412100c2010976 0x1c92333c4fd1236 0x1242336c7290a3e 0x2bdc205467588ce)) (q (w 0x19d4276897b0e2a 0x7742cf84290ac6 0x7ae11381ea8d0b 0x7aa344c46b0921) (w 0x10a44bd8a8502be 0x167c34486730d0a 0x57e248846703ba 0x100c4df86750611))) (q (q (w 0x158c248815f14de 0x29bc2238aea82bf 0x141c19e833711ba 0x179426488011376) (w 0x1244373859104be 0x7ae2be815f0ac6 0x5a12fc8010921 0x12845738447912a)) (q (w 0x158c12f84d509c2 0x2ad4205425f83d6 0x1c1c14882df15a6 0x7742cf8673091a) (w 0x2bac344815f0b2e 0x72c00b44e184be 0x158c0f58ae70397 0x200418c84e08ceb)))) (q (q (q (w 0x19d4280835d14de 0x158c0f58ae70a2a 0x20f427046858922 0x97c0af8685098a) (w 0x14041ae8a6f06c6 0x7ac57385150cea 0x13fa270c5630922 0x145427086750942)) (q (w 0x7ae2b181eb15ce 0x1386383859f0e55 0x14041ae860b14dd 0xdf227fc4910ac6) (w 0xb9410281d302f2 0x29043448563002e 0x138454281690b8e 0x1384542816909fe))) (q (q (w 0x2bac0af85910b52 0xa3c149827904be 0x7ac0c981bb036a 0x57e0af825f0b2e) (w 0xe942f18a771695 0x138440083050656 0x1a240af82270a1a 0x57e2d984910ac6)) (q (w 0x163c549883b04dd 0x207427684490882 0x136c181815f044e 0x100c3c8819c82f3) (w 0x294c0fe8b3a833b 0x89c0ae86d10f22 0xa0c4dd81ed0a1a 0x18c2b888010162)))))) (q (q (q (q (q (w 0x200405887c5070a 0x1f6a0aec15f02f2 0xd9c35a80090fa6 0x179c11883850a02) (w 0x15c44dd850d00c6 0x75c00488748377 0x140412d81fb0ace 0x7b44ee86d1118e)) (q (w 0x14344dd81bb0506 0x15c411381790f8a 0x5e4400815d02be 0x99c4dc84e482bb) (w 0x2d7416c4179832a 0x1f140bc89dd0377 0x7ae0af815d1002 0x2c2c35884290bd9))) (q (q (w 0x7b63ea89e1102a 0x5742d2867d03d6 0x15c440089dd0f8a 0x7b20f5c5af02be) (w 0x6ec3e2815f0ae2 0x16bc0bc81eb0ce6 0x20044ee87c502ba 0x23c450d417982be)) (q (w 0x5e4067840307fa 0x57440087c513ba 0x27f2067c15f0ae2 0x5e647c87db04b2) (w 0x2c450c89870315 0xabc24a84f50776 0x2b2c264815d0b72 0x57c3e280cf09aa)))) (q (q (q (w 0x33a0ddc81d11ca 0x16e44c341eb87fe 0x1c94246867e83db 0xabc24a81ed0ee6) (w 0x23742298a5700e2 0x135419e83370316 0x207447284c91466 0x1e1a0f6c15f0ae2)) (q (w 0x19820d9c5b30366 0x12f420886fd018a 0x5e40d9c3cd0366 0x5e60af81950512) (w 0x1f6c23080a70fa5 0xa3c15784f50366 0x62c226817908a6 0x11242208341137e))) (q (q (w 0x14540f68429139a 0x33c0af857102ba 0xf9442c417983d6 0x6dc5a188e10316) (w 0x17e42f580cf0606 0x57c486817903d6 0x2884519844c8367 0x33c54981b30ae2)) (q (w 0x57c486817903d6 0xfac24f88f88367 0x112440e824d09aa 0x5e40db83950366) (w 0x2434067815d03d6 0xa4c229417982be 0x6ea0d9c449141e 0x24340bc846b0ae2))))) (q (q (q (q (w 0x31449141bb82be 0x13d41cd8ab11432 0xcd4220818b0842 0x2abc0dd84290676) (w 0x26e428a8acb0366 0x5e423585e90f8a 0xc140af8571121a 0x18b446d4179819e)) (q (w 0x4c409b8b0b012e 0xa3c0da82d908d6 0x9e415b815f08a6 0x62a098c5af0bca) (w 0x28a209bc44111c2 0x195a0d9c147154e 0xb440d9813705da 0xcec1a1813105ae))) (q (q (w 0xadc06785b30892 0x1c2098c17904f2 0x1ca42c788dd0c16 0x58a038c5b305da) (w 0x5740388147154e 0xcdc19e8279056e 0xb4416b881d068a 0x15c409888e508a6)) (q (w 0x57c06785af0bca 0x114c16b83ff02f2 0x15c42f2813111ca 0x5e42d780cf02be) (w 0x28841a085e680e3 0x1c60af80cf00e2 0x33e39483ab0e39 0x2a605480a70fb5)))) (q (q (q (w 0x4c65858169155d 0x1c438c85a50ec9 0x1c0068afe826f 0xcc40d5415d8016) (w 0xec459b83e082bf 0xb7457a41798626 0x6ce05a84f88357 0x1c4a0ddc563145d)) (q (w 0x1cb20f5c7150a3a 0xbc43948725117e 0x98407841ed803a 0x28ac339423181ee) (w 0x40e511870f0206 0x239201fc03f0129 0xaf438e425f8ae2 0x12542ce42618cf2))) (q (q (w 0x11641c5841484cf 0x197c13e872084df 0xa3e53686fa8513 0x1fea157c21909a5) (w 0x12415542d983a2 0xcae3da87f50742 0x1eb219dc313131d 0x1e1a1a0c4130712)) (q (w 0xbbc1768b4b02be 0x14467415f857a 0xd0e24e8b3285df 0xd9e1ee843f0845) (w 0x119c1b987f50161 0xeee29d80b08717 0xeec1f288c10345 0x212c262884103fe))))))) (q (q (q (q (q (q (w 0xc24276831909a2 0x27620d1c7910716 0x59432b438b936e 0x226a1c5c38b0c96) (w 0x1ca42968a2f0aa2 0x142c2c584c90fae 0x123c1d28439003a 0x195c2fe8439003a)) (q (w 0xeee02586f30e5a 0x1ea421f8357165d 0xcba210c7b3063e 0x11144a344598772) (w 0x1c7421087a90886 0x34406a87f08843 0x12f643b8392891b 0x28ba269c2e50db5))) (q (q (w 0x1ec00b44e196ae 0xea41a5841480f7 0x1bcc06583910726 0x18e438e8b571656) (w 0x1c7c00b806d00fe 0x44357872300c2 0x8401188670e4a 0x46390807b0d22)) (q (w 0x13b4394434b8162 0x123c1d283b5065e 0xd2c0378639082e 0x7400884250852) (w 0x46011807b003e 0xd2e00e893111b9 0x1c7a1c9c0110046 0x123c1c884290f0a)))) (q (q (q (w 0x11f437943a9803a 0xeb42c6863889cb 0x1c7439280610752 0x8401188670022) (w 0xd2425e40218726 0x442ee80208047 0x4543f8401180f6 0x18425e4021808a)) (q (w 0xd24457871d16ae 0x86008802108c2 0x10343488b2b09c9 0xc2c272407b895a) (w 0x1ac20b834b8696 0xf341f587f100f6 0x134c34880110042 0xd2a010c4ad081a))) (q (q (w 0x134c348806b0296 0x12423083cd0042 0xd4c1b6839080f7 0x3242ea8607090a) (w 0x1abc38d8415018e 0x2d5c595869108a2 0x11841e6807b0e3a 0x13ac03080370092)) (q (w 0xde256840d09a6 0x118438e8b570045 0xdc3f883eb115e 0x12b4206801100c2) (w 0xde03886168047 0x2d5c545801d145e 0x7401b407b895a 0x10a4031872c806f))))) (q (q (q (q (w 0x19b400e8787092e 0xe145458037145e 0x1143f8811f00f6 0x4400e80210046) (w 0x9da010c4ad09a6 0x1bcc41b82370196 0xfac1a188af0ad2 0x1c9424e88890fe2)) (q (w 0x1a44008840d0042 0xd0c4bc402189a6 0x22244a487f10146 0x8438f8011093a) (w 0x7445784e08047 0x8c010871f07ca 0x2344503836e806f 0x1ee02287f10142))) (q (q (w 0x1c7c1f28011006e 0x1ea01bc0230042 0x8438f83e50022 0x10e44b640238046) (w 0x1c42b5872d0096 0x228c17086570ace 0x22bc0248085091a 0xdc0118979116e)) (q (w 0x134c010871f07ca 0x15c439640218022 0x1bcc2b586570a16 0xfa424688a30ace) (w 0x90a011c0110fe2 0x5a01bc42302a2 0xdc31c807b80ea 0x443f883e906de)))) (q (q (q (w 0x28ba01bc0230cae 0x7401b84210cda 0x8c1b783850846 0x2c2c00887f107d2) (w 0x20400b40378042 0x8c1b780370d22 0xe0c00887f107d2 0x2d5c17085bc8023)) (q (w 0x5c008802100f2 0x1c9c1a684bc8023 0x8e1c28b570e42 0x113201bc50d0719) (w 0x21aa040c571061e 0xaac18f80c786c2 0x218c4e683088193 0x54651a89a88297))) (q (q (w 0x90e00e85550e59 0x28ba13bc42f14c1 0x11944e442ab8b1e 0xd21a5c30513aa) (w 0xd4e1a4834d87a6 0x170a155c01d0555 0x10bc207436f885e 0x4162488104871b)) (q (w 0x21a21c8c07108f1 0x82c0fc4393803e 0xdd20fcc2f105da 0xd8440842f18762) (w 0xd84027850086eb 0x29405088ae809f 0x8d60ca82348753 0x13a2207c30b08f9)))))) (q (q (q (q (q (w 0x19f220ac345037e 0xecc2dd44218b4a 0x43c03381448767 0x190c10a872680cf) (w 0x22e4496881c821f 0x27f405e4145899e 0x150c0d741838306 0x6be18f899b1342)) (q (w 0xc22226c1c30551 0x273436844858a82 0xc7c1cd832b1162 0x1e444ce44bd8162) (w 0x12f605884bd0762 0x15cc21183710b29 0x7f40eb437187ba 0xd5c28785110a92))) (q (q (w 0x24620ebc3b914a6 0x5b403344d39682 0x5b618f848480cf 0x32175c2eb083d) (w 0x772165c2cb059e 0x22bc24841dd85c2 0x77437644858ac6 0xe402981c883bb)) (q (w 0x4b4153845703c2 0xc8403f83a28073 0x22c247405386ba 0x7451c408b8826) (w 0x1484332412d85d2 0xc140bc41c98cb6 0x78618f832a82f3 0x194222bc21d1461)))) (q (q (q (w 0x219c0ee448f85ca 0x13962cc81dc89c3 0x2ab2058c0b103b9 0xc4c485448f891e) (w 0x77227ac7bd0612 0x124c31a44f99292 0x212447a86488927 0x144613c898289ff)) (q (w 0x31633280c50e01 0x772296c983071d 0xcdc178453b8ad2 0x1e92178c4e7060a) (w 0x1a32182c54913da 0x42c3d344e785be 0x15463ed81dc8a87 0x722aac92d0dcd))) (q (q (w 0x15a6517801d96ba 0x158a2b9c01d121d 0x2400281b70f96 0x166600e8b6c8b1b) (w 0x3e2177c2ef03b9 0x6f620a84e9037a 0x77220ac48f0cad 0x9240ee43e587ca)) (q (w 0x123e2ba81dc8493 0x772274c57903b9 0x159c0ee45658aca 0x127624e81dc8acf) (w 0x128a2bac7cb03b9 0x153c12844a38a9e 0xfbe2a783ee84a3 0x7722bcc01d0f0d))))) (q (q (q (q (w 0x15dc0ee45718ae2 0x162e00e858a8aef 0x7722c3c01d0b0d 0xfac0ee43dd87ba) (w 0xfa61f481dc87d7 0x12222d4c01d1695 0x153c1274489803a 0x92e12581dc849f)) (q (w 0x1fa2176c01d05d9 0x22dc0ee45b3803a 0x12862a784a08b77 0x20fa2e1c8d903b9) (w 0x743d545d5803a 0x17e62a7880a8bd7 0x7722fec92503b9 0x244c0ee460791fe))) (q (q (w 0x18b648a81dc8c2f 0x77221bc54f086d 0x153c21a464b8f0a 0x16162a78584886b) (w 0x772328c6a703b9 0x153c4de465f8d92 0x1a164ab81dc8ceb 0x1e62345c95303b9)) (q (w 0x23dc0ee4697803a 0x15fe2a7857e8d43 0x772352c01d0ea1 0x28140ee46a79026) (w 0x1ac650181dc8d5f 0x77235ac54f13f5 0x276c0ee46bb921a 0x1b1651081dc8d7b)))) (q (q (q (w 0x772364c93303b9 0x28d40ee4187830e 0x1b564bc81dc8d9f 0x7722f3c5e703b9) (w 0x26e40ee45e98bd2 0x15b600e856c8db3 0x772142c28503b9 0x1fcc0ee46db9056)) (q (w 0x1b8600e8a648dbf 0x772239c01d08e5 0x153c12346e594d6 0x1bb62a78a7e848f) (w 0x2c7a37ccad503b9 0x153c54f47038a9e 0x1c7e59981dc8e2f 0x772073c01d01cd))) (q (q (w 0x3640ee472396de 0x18be00e862e81b3 0x71a1f6c3ed03b9 0x23e40ee41c7803a) (w 0x1cf640e81dc8e57 0x7720a6c01d0299 0x74449430f861e 0x1d3643c81dc8e93)) (q (w 0x125a1fbc01d07ed 0x153c2484497803a 0x158e2a785628923 0x772054c0a903b9) (w 0x97c0ee445388a6 0x1a262a7868884bf 0x14fe00e854f0a7d 0x57a323c64703b9)))))))) (q (q (q (q (q (q (q (w 0x12f40ee415f803a 0x68e0d181dc897b 0x772040c08103b9 0x52c0ee43438686) (w 0x8601081dc8297 0xdaa1d9c3b303b9 0x153c082436b803a 0xdc61b881dc820b)) (q (w 0x7723a8c8d103b9 0x5440ee436786ce 0x7e600e81f882a3 0x12120a2c14503b9) (w 0x440ee44858a9e 0x22e00e808a8023 0x762a7801d0375 0x7720ddc6eb03b9))) (q (q (w 0x297431c41db83b6 0x2ac413f813683bb 0x18e611787148a9f 0x15a2224c4490bdd) (w 0xe942d445ef8e86 0x1c2c29287128dd7 0x1d8e21787648eaf 0x1c023b6c85f0ebd)) (q (w 0x15a23bac6ff0a3a 0x102c385477b8cba 0x53c34e477f8e2a 0x21342b447838d02) (w 0x1e1e21485788f0b 0x139a3c7c4ed12b1 0x19c42148579029e 0x139c2f686f289cf)))) (q (q (q (w 0x1bca273c6710852 0xb9436b45378a6e 0x17b41ec85368bdb 0xc1c20484dc87b3) (w 0x17b605385668a6f 0x15a23c9c8550dad 0x1e7e37b87998a4e 0x27b23d1c2b70269)) (q (w 0x1e964008519157a 0x270a244c3a50911 0x1c42b447ab878a 0x161a3ddc2e30f5b) (w 0xb5c1ff47c78ad6 0x59434347cb8d6a 0x27745ba47cd8e5a 0x1bb63d287cb0dda))) (q (q (w 0xe2a3e5c4c90b15 0x5ac56b431d863a 0x146418247cf9616 0x88418247d3957a) (w 0x14dc18e42218a32 0xff41d985670146 0x58c47d85e30aee 0xb1c16b82d1052e)) (q (w 0x64c0cb86ed0fa6 0xe2a163c1470a32 0x25d218ec4150872 0x178c06981470f52) (w 0x23ec1e187cd063a 0xb5c28c81631516 0x64c0cb82d1052e 0xc444f788c4852f))))) (q (q (q (q (w 0xec440784170a8a 0x2c425e85770446 0x146435a85b1060a 0x1e9416382970442) (w 0x1c1c0b286728443 0x89c16b8b74852f 0x1eec54542c78442 0x4d40f2897d0e86)) (q (w 0x89c16381630446 0x1eaa0b1c5190442 0xb4628c89dd09b6 0x15340828435071d) (w 0x136c35d897d026a 0x275c1c741058ad6 0x15ac2ac83cd07a6 0x8f4237897b0b62))) (q (q (w 0x5ac0b484150c6e 0xb8c28c86bb0922 0xb1c168863f082e 0x88411387a502c6) (w 0x16c455e810485af 0xb5c383823d13ba 0x58c168841705c6 0xb1c35d82270f4a)) (q (w 0x278a082c2210a32 0x11cc347416393de 0xb1e339870f0e1a 0x1baa168c4290915) (w 0x2af428c8549020a 0xb5e4b7872c820b 0x56139801504e1 0x9c617482e5161d)))) (q (q (q (w 0x149403184290b05 0x1974113872504e2 0x1a92138c771002e 0x1bf437886fb0a46) (w 0x7c42148758860b 0x6ec2f086691602 0xb5401881470bca 0x18bc2b98b468623)) (q (w 0x2d34188850d161a 0x2bd420b89dd08d6 0xbc4043854a8623 0x12a405081390b9e) (w 0x3446b86cd0462 0x143428c85af06d2 0x178c2358009000a 0xc430080b508da))) (q (q (w 0x21e4ee8a7308de 0x88c48885e50019 0x17d40f2854512aa 0x27740a38a73010e) (w 0x2d423684170bc6 0x25a043c31115ea 0x297a0f2c22300b2 0x21c0f2800d0452)) (q (w 0x2bd44ee85e30062 0x21e2368147082e 0xd1417880850129 0x178c2fd89f309be) (w 0x8ac16e813513ba 0xb4c1138009000a 0xa1c146800c83cb 0x4e4050822389ba)))))) (q (q (q (q (q (w 0x79455d805d016a 0x21c11382d30442 0x51c236846b08de 0xc429c405d8012) (w 0x21e11585e30612 0xb6c33982bf0acd 0x228c06880a50cf6 0x88a0f2c009000a)) (q (w 0x118c33e81e5016e 0x2402f8087080e 0x8a6115845e83cb 0x8a455a814f03c9) (w 0x89c1108147124e 0x159a0f2c05d1516 0x3440f8842f0cde 0x88c34c80bf1146))) (q (q (w 0x2dc1fe840708c6 0x79455c8ab5010e 0x89c110822900be 0x2402e8a8b124e) (w 0x3e202ec147000a 0x2a05bc5c5005a 0x2c0a0f2c287051a 0x79417a80f9059a)) (q (w 0x100c20480b70bfe 0x21c018803e8447 0x2ad411185e30612 0x249c114822b00ba) (w 0x2a2c1138221028e 0x2c0df80f8807f 0x99416682830a8e 0x6fe0f282f50b5e)))) (q (q (q (w 0xdf20f2c14f0c35 0xb40438a79003e 0x2ad40df805f03ca 0x8ac1148221007e) (w 0x51c5458927044e 0x110c011403f80ba 0x1bc00f8b0d03ce 0x4cc02a80611622)) (q (w 0x17ec243864f012a 0xfc235805d028e 0x56c20b8af50062 0xc242f1841703ee) (w 0x11bc2368b5d082e 0x7dc20b4023807e 0x11b423783091096 0x7cc042405f807e))) (q (q (w 0x4cc02a894f0a36 0x17c0fb8097012a 0x105c57a85e30062 0x8c184805d028e) (w 0x2d7401f846d08de 0xe00189808047 0x2bd201fc3351329 0x5a44ec405d96ba)) (q (w 0xf642bc405f882a 0x1c7c05186d480c3 0x12a042c68509f2 0x24b4382896d05b6) (w 0x1ac42b584290f52 0xf94475849f010a 0x18d45288090810f 0x16a41d583ad0e02))))) (q (q (q (q (w 0x1bdc024804307b2 0x192c32f86a90672 0xc2436780870d5e 0xf942e185bb11d6) (w 0x21427c824b0d16 0x1e1c3574087893e 0x2141ec81210d42 0x18621480608123)) (q (w 0xc04340958d5e 0x25435482e1130a 0x13e412583e511d6 0xe0488607010a) (w 0x1a32043c3a50bd5 0x247c08e83a50b66 0x127c45783a90d52 0xc1f283d9104e))) (q (q (w 0x24603087510d5e 0x1bdc1ec87d70ffd 0xc24e84d3075e 0x2461f280610122) (w 0x184325859b0005 0xf6430540038122 0x118c0b1830880c3 0x24624e89f70a1a)) (q (w 0x20042b88a110fbd 0x18d410e86d6812b 0x122c1d283ad0876 0x18438080951006) (w 0x1522030c00307b2 0xe9424540958dd6 0x4862258568823b 0x1e3c2b189d30921)))) (q (q (q (w 0xf6421481210ac6 0x48423784e68243 0x4ce12d824e8243 0xc9a0b1c5210e29) (w 0xf644ac41698a42 0x7962908700837f 0x1fc20dfc803037d 0x10bc19441f3966a)) (q (w 0x886569877e83ef 0x29a44b582630305 0x162a10bc219042e 0x147c2b4422384f2) (w 0x8a62178534844f 0x1ac588424b84fe 0x1b7c2b44263882e 0x5e43df8b2e84cb))) (q (q (w 0x1ac3de839c82f3 0x9c22d83a2857f 0xb3605280dd003e 0xbc63b0851f0eb9) (w 0x2202188cae5006a 0x138a166c0a5059a 0xc41a3888f08a6 0x6240c781910612)) (q (w 0xcbc06d8185031a 0x1ef42c481e111c6 0xf7420e8419014a 0xe5c56641e1859a) (w 0x2c8428282b109c6 0xac60c2818d0312 0xac418ec079002d 0x12744b142b187ba))))))) (q (q (q (q (q (w 0x18cc28040c98192 0x20943ce8361067e 0x1a9435640838106 0x1b045908af905c2) (w 0xac2193c0a500f2 0xf7405283270106 0x107406a80c903c2 0x114a041c2cd0832)) (q (w 0x5c03c818d031e 0xb3406a80a50106 0x20c18e81908107 0x20e16680d5014a) (w 0x2be435283830d59 0xe841b083b10d82 0x35406480830746 0xf7420e8419014a))) (q (q (w 0x240c5654083859a 0x15a416b8aaf11d2 0x32627d82090416 0x9342b2856b03d9) (w 0x12c104820b046a 0x1af412d81ba831b 0x6940fd81c11402 0xa640648895031a)) (q (w 0xec439e82dd0096 0x78455d83dd0f6a 0xe8c01284e10032 0x7c2a08309067a) (w 0x10643da83dd083a 0x36c00b82e1059a 0x1b7a00cc0a50106 0xb8400c85b90622)))) (q (q (q (w 0xe8c1d88349002e 0x9400f87b509c2 0xf341ee808301b6 0xb3420e8419014a) (w 0x20e1fe85f88033 0xb3420c841d0032 0x3263ca85688033 0xe9423589270b51)) (q (w 0xf6c46e87bd11ba 0x66166841d0032 0x158c3e889a10ef5 0x641f284a301b7) (w 0xb3420e83db165e 0x6344358784831b 0x158c1ed841d165e 0x63600c82cd07ca))) (q (q (w 0x36a0c7c5630ef5 0x64251818d06be 0x15a206dc2cd07ca 0xec41c981918c06) (w 0x158c1ed80a501b6 0x6341af87d11342 0xb341f280190946 0x189c598856881b7)) (q (w 0x5b20c6c01901b6 0xcac3e8880d11de 0x15a20b6c41d0832 0xf741d881a59052) (w 0xcac00c80db0c4e 0xb340c6841d0832 0x20a416e81608377 0x168445041618c4e))))) (q (q (q (q (w 0xec17087e10d1e 0x2684012807d02c2 0x1a340c681bb0946 0x36c00c82cd017e) (w 0x106420e8082804b 0x213201dc0db059a 0x189c2b4407d85c2 0x36c1ee817900fa)) (q (w 0xb3420e803b0032 0x1db445581ea80fb 0x5e431383cd0ad2 0x9401d807d07ba) (w 0xb3420e801901b6 0x10c58b8308804b 0x1ef403582bf06b2 0x64400f88508087))) (q (q (w 0x36c313841d014a 0xf74012816d0032 0x665b282cd0076 0x1ee2012c6e10d21) (w 0x2c201dc41b087e 0x15c563406b87de 0xc1c234806a80af 0x1f606587ae80d7)) (q (w 0x32c30c40838e62 0x643d940db8d26 0x187c2b44161904e 0x1494275816d85c2) (w 0x5820bcc72f002e 0x336066818d925a 0x1cca06dcb6501b5 0x1ea41dc8355061a)))) (q (q (q (w 0x6460b082fb05f2 0x5140d6858b0e75 0x8e411e820b041a 0x1d426c81c70c76) (w 0x12b429582ff0d66 0x9f40b08429002e 0x36c39881910cb2 0x1c6c0bc83830e12)) (q (w 0x21c1d041ad96ba 0x584214831f035a 0x1cc40c8865902a6 0x5e41c1870901b6) (w 0x1a4a043cb5d0e36 0x5c04380db85ca 0x54e0418692810f 0x85c1bd803f0791))) (q (w 0x264410e81fb03fe 0x1e8a0bcc50d12fa 0x25bc1eb81ad8416 0x121c4ee41bb84fe) (w 0x5e40dd873a8383 0x21c39b82dd0e36 0x179870a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(1,120410952581174),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(8,71032878373012853006155840),(10,10847144913293225115688),(11,174),(12,14161666199),(13,8892371093803142553798),(14,15704416366),(16,8670956108524597166144),(17,16174530593),(18,9150449838553838125086),(20,1085481322133446801),(25,455612715245090992391564951686),(26,4501415426636164587551),(27,1085496717980942542),(28,20272877096466617556144710195752419345),(29,8006855315719552426126),(31,127008157278374),(32,6494024117452704669832),(33,64080706283422559432220811),(37,136352327991353),(38,114363102093451),(39,1062978718636040331),(41,8670956121173276352647),(43,7563930768479567855755),(46,10604445729),(47,105563586494497),(48,1058466316606365750),(49,136905372663886),(51,716158662482206859),(52,475421871420022898149662179361),(53,7933050324479938633874),(56,16711630971),(59,62128312803345),(61,13892722831),(62,963818153509838879),(64,1121513968651141234),(65,117652240916511),(66,1017933926738903154),(67,1085494510970495031),(69,7637591606047191334934),(72,1085496718316494962),(74,132506990280736),(84,136899600736370),(87,75264524574545525981036622),(88,119861197521010),(91,534848433988481306033139097735),(94,1121528813870399654),(98,1080947480969535511),(99,1058459725174530187),(100,131956831797370),(102,1121528813870309583),(103,1080977173152145472),(108,69823546729544850863652978),(109,11744600094),(114,8188272750),(115,5301854225),(116,537328847096122237376208683148),(129,8043618172539943247899),(130,16174653495),(131,549502382565417034),(135,8633940996796946661425),(142,14026473504),(144,14563565622),(146,8560329705974331482318),(147,71032730812567764683939986),(149,1121523314097250473),(150,292766964819157017),(151,534852967607865303783185719431),(152,8043645209530602577953),(153,103916332540019),(154,132506923270320),(155,119859250684024),(158,1040449725315334286),(159,977399330801049742),(160,1121515068162900152),(161,1035947225669755014),(162,9187564043225575850098),(164,1040455773166362759),(165,1058472920589369458),(166,292766415130451997),(168,8080642293117458972786),(169,117658347921463),(171,1053962172458033185),(174,8043618184635646017659),(175,247607957531442157015309459482),(176,127008090284239),(177,1080966172600033338),(179,8707921672962785812686),(180,7896134288641394335833),(182,128654605402179),(183,1121523315976626377),(186,869295894763380881),(187,869298093518168209),(188,72846303815716831584772128),(189,8670956117324985655441),(190,32040223802813787805122570),(191,11289920815357093109778),(192,1040445326933483655),(193,9187564043223227007144),(194,94018043199622),(195,1049459124130234482),(196,124804368777350),(197,14362820694),(198,1121523315238363340),(199,131957100691571),(200,596756922334668318271326347295),(204,166077735810094322447788948107276836995106),(206,132506722181320),(209,8892371094353368219762),(210,1080992564033568798),(211,1121528814138654798),(213,96217871876129),(214,132506922229809),(215,8892371099301170503857),(216,1058466322915647630),(217,56826413324833400894414988),(219,15704932475),(220,132506923434153),(221,8892389055965251952672),(222,614090803631881119930512515220),(223,1117024663346200630),(224,132506923171997),(226,1121528813870317737),(228,1080977170468036632),(229,15772000427),(232,1117005970171084857),(234,1080949679992610849),(235,8892389103253648261258),(236,4243043903368260165654),(237,1080988718964031599),(238,1116998270368292880),(241,986402131404865678),(242,131948845064246),(243,65289410557456870878118033),(244,62870636662092568835793031),(245,1080992565912526906),(247,56826044448500371395133588),(248,14362001441),(249,7084252366119948566561),(250,72845344589573134576918664),(251,9150639016129889771607),(252,71333006696401531641987104),(254,71335294263840300300902575),(256,72846304049974937956704399),(257,1058466322848489614),(259,118210990121095),(267,9187564043225642967215),(272,72543445311185086191190048),(273,101712946593880),(274,7583563793),(275,8188207207),(276,36876702119266618551238688),(279,8855301932278463569979),(280,7969808679346279465096),(281,1080977723579564174),(287,75264635367604908268863694),(288,4464621020978478514208),(289,9150449799522517778464),(291,74962256293718162583183475),(292,99517816004722),(293,36876702119266618551230496),(295,102266662445171),(296,98968060182643),(299,136349642924089),(303,136903694557298),(304,7600923335263932358715),(305,62568995426430379329896481),(306,1080950780175728670),(307,8375339773454902059063),(308,1044962121573064870),(311,302090920634826372702982586390),(312,1121524965511651430),(315,114907085987872),(321,16175014064),(322,1058472919582457970),(324,8043645190834743615543),(327,981886976972283931),(330,9187523502581048737944),(331,864793393505976353),(333,517946946456313882),(335,4538173794149170864150),(341,1053947878404112448),(342,1085496717980852429),(343,1085496718316134569),(345,1058459725644046478),(353,8043618171432042995739),(355,65894353213217240289058874),(357,869298643206906003),(360,14563278880),(364,74961296950417643478302770),(373,75264635322574959376261330),(374,35738154893344),(375,8486470661086043594866),(376,1080990369036755034),(377,1040449725315375251),(384,9039454098500715241527),(386,1035947773545766966),(390,409872651033993247),(391,1121508469750571122),(395,986406526565662867),(406,132506923524272),(407,1058460275534569670),(409,120410416431246),(413,8670938105125499658439),(416,33550938513119535132041238),(417,1058472916428152946),(421,581898015011997952938223976583),(422,36876480659258542838472735),(423,1099010266178789557),(424,129207314800782),(425,61357486868960406512558111),(434,1053962173599563979),(435,968391028141899890),(437,8188207211),(439,66526292607008),(440,9187451444438664429682),(442,1062978718568669323),(448,1080966170452377632),(449,187),(451,4501505503576849645594),(454,66526292623430),(455,1753174),(456,1121498569179144223),(457,114363102060679),(458,1121528264315601077),(460,968387729405624455),(467,1116998271308333089),(472,132505379938511),(475,8188182593),(477,74962071650596351377932319),(483,130307765969102),(485,1058472916629209118),(488,544999332492271641),(491,544971293066715168),(492,442401),(494,118211795902578),(496,1085485721589465289),(497,8043492048106313932870),(498,120410953375858),(500,118211661160562),(501,120410684416114),(502,8043744285425212391538),(504,1085497268071874717),(505,116010960453811),(507,47834124779545),(509,8523382168583801094294),(511,14631379100),(512,86871082803233),(514,1116998273186873401),(517,62128313196576),(519,896264160105914399),(520,48384350765078),(521,48384350666774),(522,105563317084184),(523,105563720646689),(528,981870488928608284),(533,8043708259925788049435),(534,8671005660219488985293),(537,119310971953294),(538,981902930294153331),(539,8523377665534265466995),(547,15772434605),(548,75263048690874751508447377),(549,14563532854),(550,770182610449481754),(551,8855419042361449373723),(554,117658348617751),(555,1085495067438080145),(556,1085496716705767622),(558,15705137307),(562,14698479773),(569,50033684897821),(570,119304461410336),(571,8188207183),(572,67077591801887),(573,36574175502934887253671953),(574,391858252256043039),(575,4243161012903637934105),(576,50033282474013),(577,396364600662482975),(578,945869731537051763),(579,132506923376816),(580,1712216),(581,5906235424),(582,7932964726946336424000),(583,136905640812658),(584,14630740083),(585,648580474654343200),(587,8120885280),(588,62127709175822),(589,118211795427475),(590,129208120270962),(591,15705358563),(592,15436898419),(593,15705333875),(594,50032745603103),(595,1040445326866129038),(597,10884029392041627942946),(602,1058460275534078091),(606,1085494518420791410),(614,71032435475475663296454746),(617,8486475169637500330190),(620,292764215704543257),(622,7527100332376132337812),(624,1058472919313989746),(626,136902956515442),(628,16443154546),(630,132506923507916),(632,1058470171138973835),(634,7933054828629254725777),(639,9150666003643397496864),(641,8855274911783164182555),(644,9150666051479267909830),(645,66528238559257),(648,833213763510747167),(660,14610325770566240092238),(662,963801110274261023),(664,1121523864255914168),(665,123616834470152191827386402),(666,4501514509125897617440),(668,62871263855890825760309384),(669,124258908258418),(670,1121528809910419486),(671,14630674542),(673,4501523517975896219679),(679,981886981603074105),(680,136903291977842),(682,1121514518406955189),(686,136354006221005),(687,1121515067961319577),(688,67078330368065),(689,15704481907),(690,134155586650226),(691,134154512908402),(692,999534),(694,13724922589073960796212),(695,116004383023126),(696,16712114290),(698,842271545871089778),(700,720928),(703,136355884990579),(706,8043753311868269699187),(707,66528238960696),(709,66527433523256),(710,128655411011707),(711,1053947878404218944),(716,8188158031),(718,4243192539750297198647),(720,1116998271307816990),(723,14610375311811408511034),(725,1117024661869035577),(729,5368971295),(730,35738154827808),(731,1085496717980590253),(733,986406529451376754),(734,981890284366184512),(735,1117024657036927008),(736,544997684231733304),(739,508942495779127313),(740,97311141625888),(741,74962255937876061015900216),(742,14351864145614343323654),(743,8486466158039661658246),(744,851247403742150682),(745,2312442300355490579888528234397714),(746,48383880978464),(747,8670987648569691291822),(749,3318037),(750,120409409437729),(751,14647165183078376472610),(752,64986551913254707258335368),(753,132505379938449),(754,15839207605),(755,136903694680178),(756,136901546975346),(757,48383880593439),(758,1098993768202395762),(759,128658297176186),(760,4501298320399858393117),(761,3186995),(762,1085497268072161425),(763,80273610948675),(764,8043753311868605218931),(766,124259244089458),(767,711649014735487006),(768,64987289796530653948436616),(770,262473514573395310948597170186),(772,1085497268071800977),(773,7583948832),(774,9150670554527864299720),(775,64987511238522682488291475),(776,1080944184179867760),(777,1121523315305160857),(778,64383048328715367900954771),(779,124259109585010),(782,1116972981198831736),(783,128655343706179),(784,1819521877275213875),(786,614091105900292572029304602831),(787,15705260155),(788,1121523315976560841),(789,128655343706227),(790,1062978720179503218),(796,8855301948774091194429),(798,1117019165250486383),(803,1098998718152204402),(808,7969961827575354515570),(814,131957100691567),(815,8080646800015688802418),(819,1058470170803470504),(822,1080990367291924544),(823,517963990832963606),(826,9187460451637516640371),(836,10537099379),(843,292766414593564689),(850,7382720571),(851,136904365719666),(852,80273610948662),(858,1117025211356913779),(860,927840490828922958),(861,136905036890226),(862,124256962101362),(866,136904768422002),(868,1017928976990093426),(870,1085487371528036553),(871,986406529921523826),(872,14564286664),(874,986406526230118514),(876,136904970133618),(877,927828392308236318),(879,1080950779638833182),(881,837768498281513018),(882,1080988716816547951),(883,136903694680245),(884,136905574121681),(885,1712160),(887,83016886444082),(892,8080642265625910141042),(897,74962293205220706565341299),(907,837756400364838942),(913,8338901217047823728754),(917,136904365981810),(926,136904768684146),(929,128658297176175),(932,292766415130460189),(934,1058473471284396146),(935,1116978473857392668),(936,986407080079573106),(937,517963990765715478),(939,1053955574985515066),(945,1117012560395837527),(950,1080992568060010586),(954,131957099716662),(957,131957100691578),(961,1053929184693141537),(962,131957100232826),(963,1777696),(964,62127709175878),(965,131956832059503),(966,1035906536960811024),(968,1777873),(969,442398),(970,131956831797359),(971,1117019161626460249),(972,8188125263),(973,1117024659184681049),(975,113257885786166),(976,932357836364963985),(979,549502382565416986),(980,119311441690777),(982,16711630958),(983,14361845782),(984,544971292731129894),(987,810742502202261534),(988,977397681265098894),(990,116562259992721),(992,132505849700559),(993,968386083359498375),(994,128657491705979),(995,134698295427128),(996,864790096045736000),(997,128101225529400),(999,8043645209530065707041),(1000,116009685147786),(1003,132506923630800),(1004,1121523864993988761),(1006,132506923581642),(1010,1085497266528444559),(1016,864771402066083904),(1022,128656685785142),(1024,1794248),(1025,136353803870262),(1026,75263602133733207933354120),(1027,1121530462063755417),(1028,1080977170870689822),(1031,9150670557827942711496),(1035,1058459725644292241),(1036,968388282987126926),(1044,1080992564033478686),(1046,8486484121853924925523),(1048,1053955573106466846),(1049,8486340029205837258813),(1052,1040450825364299978),(1056,132505111175335),(1057,9150670557278186627245),(1058,131957099716711),(1059,8486340030308973068315),(1062,131957100232815),(1063,98967590600758),(1068,118211594518678),(1069,113257147588662),(1070,508967238281003088),(1072,65289669010057027776749704),(1074,113812742193233),(1079,8523413684425008275478),(1080,72846488431799445993488416),(1086,1044962122311000233),(1087,4501415413990170116127),(1090,1058466322848465038),(1091,8892393606303452627088),(1093,1117025214175502509),(1095,132506923581610),(1096,292764215704494102),(1098,129207784300717),(1100,4501523521823851372599),(1101,252231819058208793),(1102,544965794837291033),(1103,7933045819780329840787),(1104,517946396499173398),(1105,98416425255046),(1106,83016886444070),(1107,131957100494959),(1108,1121524407836917814),(1109,50033282474015),(1110,67076316872730),(1111,1058466323049865370),(1114,14161641672),(1117,129207784661197),(1118,968390482010407111),(1124,47833453879321),(1126,118211594494102),(1129,132506923630768),(1133,553978492321464352),(1134,1058466322915647686),(1135,1121528813870252205),(1138,136905573990569),(1139,65288783368158364753354897),(1141,120410617782426),(1142,968389932053233811),(1143,127007620407462),(1150,1121528813870252208),(1154,64987548258139110620332170),(1155,1040449725517127830),(1156,129207784562893),(1163,118211594018951),(1168,1040451924674601159),(1172,75264192533105464797053010),(1173,8486466158589753508040),(1174,136903762043084),(1179,968388282986668167),(1180,113809252556943),(1181,1085481323207401670),(1183,118761685926023),(1189,8523382168583599734931),(1190,136902889349273),(1192,549489187821674527),(1197,515045623493308057539496787994),(1200,1040450275608019079),(1204,1040455772629491847),(1205,1121530463808970968),(1206,66528238829624),(1207,35737886392352),(1209,7711567773113227837576),(1211,534855084408654759800486330503),(1213,136903761952921),(1214,1121528814205984944),(1215,7600923311625103474720),(1217,391843957598208031),(1220,50032745603101),(1222,468430992672677958),(1228,8634058125577939419334),(1229,1044962122311327951),(1231,1040450275608436886),(1234,435803256506617749804300730504),(1239,4501523521824455581746),(1245,134156593750204),(1247,1058466323519627465),(1248,50033685176349),(1250,8892389113699881304268),(1255,118761685434451),(1257,1058466323519627468),(1258,1058466322848104590),(1262,1638557),(1263,1121523315976298665),(1266,136903896277207),(1267,1085494518957662409),(1269,8707921672960638042284),(1270,132506990485680),(1271,132506990485703),(1272,1116991675178483832),(1278,124806650757288),(1279,70728027169676516144496746),(1284,1085496717242679497),(1285,127008761258150),(1287,136903694655641),(1289,1053941280395296874),(1290,136904835915995),(1291,4501343356396132057099),(1292,981897980947685454),(1293,1121528264047395029),(1294,129206509478058),(1295,517963990765346838),(1298,972895730703859847),(1299,8855301925679783215136),(1307,391843957598109727),(1314,4243161012903638130719),(1315,2373324208112046637570627813646370),(1316,1058470171944280203),(1317,4464503914743112024095),(1318,8523373161384681005198),(1324,896279553872953431),(1329,1080969468987310112),(1332,1121528813870317752),(1336,4243142982560129671199),(1338,62870046285209169762017416),(1342,9150395803062139101241),(1344,1080962878159519856),(1347,70728027219221609805037674),(1349,105563720744993),(1350,864793391291850816),(1351,98967926169768),(1354,4464575984433388511263),(1356,544992185599778838),(1357,1117021362931589240),(1358,1053944577990287390),(1361,128655343706166),(1362,981886983952359454),(1368,119859250683958),(1369,981883686357368922),(1371,1116994972370542650),(1372,1085462078800461854),(1378,1053968769125146726),(1380,596757829619378413292138127536),(1381,1035947773545898086),(1384,1080981568514555993),(1385,963872585039945786),(1387,981886983012835344),(1389,544998782938046486),(1390,1053968769125048378),(1392,1053968771272532058),(1394,1080990366889271354),(1396,1080966173405634672),(1398,1117024663345430617),(1399,1116994970424639603),(1400,1117010367815032890),(1401,1117024664419237999),(1402,105563720712225),(1404,8855473063568490938479),(1406,86321931624585),(1407,8043618165941666365563),(1411,56825306493165181198278796),(1413,981890284366291008),(1414,927847086958428193),(1415,1035933478015516705),(1416,7084261373319203307553),(1417,8043645209531005231137),(1418,1080983769819603056),(1420,136354139668508),(1421,120410953367702),(1422,1053968769527701568),(1424,1085496712611577990),(1426,1035941176476033082),(1427,65288783368158364753363089),(1428,7416487435122425118868),(1430,1085497268340744399),(1432,1053968767246000158),(1436,4243016880121228550169),(1438,72846488553444474218954927),(1444,981890277923102751),(1446,981890282486972449),(1447,1053947876525031457),(1449,1053955575388168256),(1450,1053962173397459034),(1451,1035941176878686272),(1454,193),(1458,159),(1460,1080950779503976473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c0e3c2dd0e35 0x584041417982f2 0x1274156814a83c3 0x7b4344889883db) (w 0x1cdc17d82fd03c2 0x7b60bc872f010e 0x7b4106c2e10e11 0x120c0c8873083db)) (q (w 0xaf409684290cb2 0x19dc170870903c2 0x1cbc17b871b03da 0x167c44c417982f2) (w 0x5e20c8c2fb05fa 0xbe401a417985ba 0x116427641e185f6 0x1b720f6c31f02c2))) (q (q (w 0xb8c349417982f2 0x4144f5423582f2 0x1cdc1728235093a 0x14340bc8693010e) (w 0x21e0c880870e6e 0x1a4c04382e30e11 0xf84232408782f2 0xbdc1c6417986ba)) (q (w 0x16940f0423585f6 0xb9403e86928473 0xec40a8407d8e62 0x234c23187d7043a) (w 0xb8438485a50e66 0x1a4a0a8c07d0ad2 0x22943a841e183c2 0xec40f087330806)))) (q (q (q (w 0x149c257872f0fae 0x1cd426481510b72 0xb8438482e5010e 0x10042d9415180fa) (w 0x7861d286930052 0x134c214815b0ba9 0x1a4c1f281e10e5e 0x7861d282dd0e36)) (q (w 0x784126c2390e65 0x1a4a0f0c7090d26 0x216214cc7090472 0x1340eb81230142) (w 0x1361f28179115e 0x1ccc026898d0e5d 0xb840a881e10532 0xbf417b807d05ca))) (q (q (w 0x36a026c0870e6a 0x644026407d8472 0x644384404d841a 0x54626487c68247) (w 0x71a026c04d0db9 0x1340d3873b04fe 0x143c1ab8b3c82f3 0x5e639781790772)) (q (w 0x9b426487d90f5d 0x1cec32c84b70966 0xbf417b827f04fa 0x71c13c80870e6a) (w 0x21c39a81790a4e 0x187a026c6dd009a 0x148c0b6417985c2 0x21c39a804d0e6e))))) (q (q (q (q (w 0xbdc3c4404d8dba 0x1cc2043c72f05f2 0x26fc32f41c7846a 0x197c40041e19002) (w 0x1b741708709049a 0x93617086dc846b 0x1ce439a851f02d9 0xe620b6c6dd009a)) (q (w 0x1dc31d426d80fe 0x109c1898309102e 0x13439c86dd0142 0xfa411a816d0852) (w 0x1ccc20183e9115e 0x5b412687090472 0x14c2fb4077846a 0x274c03b837f06ea))) (q (q (w 0x93438482390e66 0x36c36e823502da 0xb9436e40778dba 0x48a03bc07702a6) (w 0x1ce40438077049a 0x167c1064077809a 0x2140e340878dba 0x1c42d2873b0e66)) (q (w 0x1b7424e82e10e12 0x1b7403b808702f2 0x22bc03e8732810f 0x1f41f4808280fb) (w 0x17dc1a182e50d26 0x64424e84f112d2 0x147439b80770dba 0x21c2b485210e5e)))) (q (q (q (w 0x1b74106804d0e72 0x1de1d285b2809b 0x1bd203ec83902c1 0x1344262404d809a) (w 0xc944b087d1120a 0x5542bc4083927e 0x109c18982ee810f 0xd742dd40db87d2)) (q (w 0x54e1ef86148247 0xe3a0b5c16b0449 0x5b6185831f0906 0x5463a681510ac9) (w 0x8dc0cd81b7093a 0x2c6a0bcc27304ea 0x71e313819187ca 0x836184814b133d))) (q (q (w 0x83428983730c59 0x71c106c49d0bfa 0x8d61ee8422838f 0x10a43d4811d065d) (w 0xe242b4411d863e 0x2b442bc42399192 0x1f2a14cc40d049b 0x1ef425a42b18852)) (q (w 0xb3618f8508857f 0x91e0b08445048d 0xb5e16e85f10e51 0x454341811b0d3e) (w 0x47c38a823d15d2 0x2ba42b442f78e02 0xd74226850485f3 0x2ba407d865d0f16)))))) (q (q (q (q (q (w 0x1c0408f8715047a 0x47c57485690942 0x1d5406d880085f7 0x15a40388781092e) (w 0x36e17d811f0142 0x53e341814f0d3d 0x1b2c0af82dd0e51 0x36c3ca804d0ed6)) (q (w 0x1c5408d80fb029e 0x36e08a8683023e 0x1e04394863907ad 0x45408f80a905ba) (w 0x36c1a1884d0e02 0x2a417b80168153 0x4540a785690153 0x36c1a181b70236))) (q (q (w 0x2a408f82f9014e 0x2a608d8115029e 0x10a422083d10f01 0xa042e5878081b7) (w 0x1e2c3d686650f02 0xc2406d865101b2 0x19942b3856b080e 0x23ac36a80d10146)) (q (w 0x93406cc3eb0152 0xa4404040db8e02 0x1a0c281815f0e52 0x13438a876b0d96) (w 0x23ac06d8b6508d6 0x1c0406c83eb0152 0x1ca4018880481b7 0x2d40ac815b0c8a)))) (q (q (q (w 0x2da4232866512f6 0x51c5b2869f029e 0xfac05488eb01b6 0x11ac0a7849681b7) (w 0x46e06c87550f02 0x1d5208fc4970f01 0x1c0406c8781092e 0x1ca423581d501b6)) (q (w 0x1c0406d811b05be 0x13ec2d682b481b3 0x142ba853b0c8e 0x2a41f5846101b2) (w 0x1b9427940db8012 0x125415a81c305c2 0x1de42c685670b5a 0x3642ba853b01b6))) (q (q (w 0x2400284610692 0x1a7a06cc3eb0152 0x19143a382e501ce 0x11240a7811e81b7) (w 0x36c172880108d6 0x1400488a3013a 0x5c06c824f04b2 0x2244394409d8eaa)) (q (w 0x1c04062801705ba 0x2743328755046e 0x228c1fd878a813b 0x15a405580050012) (w 0x36457480a9013a 0x11ac1a78638813b 0x1ca42d582ec818b 0xe541a780c50bba))))) (q (q (q (q (w 0x4cc127801705ca 0x2ac054809d115e 0xc4c44f409d81b2 0x3160ad869e8157) (w 0x2ca407a833f0735 0x260c14c847504f2 0x78c03a864502b2 0xb9434f845b08ca)) (q (w 0xc2c375839a81b7 0x116c06d814f08fa 0xf9c3aa809f079a 0x2a405282e50d3e) (w 0x1c54574823d0ad2 0x27e170870101b2 0x5a06dc40f11b9 0x18a4232409f813e))) (q (q (w 0x16ac2b488af0cba 0x22bc25184851142 0x27c06c80bf0e2a 0x97412740e78152) (w 0x2ce204ec0d9013a 0x2d433280f584fa 0x36439480e7015a 0x2745b2869f0e2a)) (q (w 0x5c16e80a9013e 0x27416b8682813b 0x121411e8b650d3e 0x1c5406c80a9013e) (w 0x216204ec701002e 0xb8404e40ad81a2 0x27c24288af0f0a 0x122a04ec0d90152)))) (q (q (q (w 0x2b440aa87010472 0x1d5434f87470cca 0x17c42358682813f 0x8f457482dd0e52) (w 0x5c06c83830e2a 0x3661c484128153 0x39e14682871501 0x2d9438080a90d3d)) (q (w 0x46e42285688153 0x174a08fc8a10e29 0x94c0d483cd1156 0x8dc176896f0aa2) (w 0x28dc4c1872903be 0x283c13c82911502 0x1dac365825f0bce 0x1d842bc842915a2))) (q (q (w 0x2d7439441338eaa 0x2a404c813302b6 0x2665b2869f0e02 0x15e20a7c2d302ed) (w 0x9aa0d4c64502b2 0xb2c540824909d2 0x1a0c05a81a9029e 0x1d8404c8aed08e6)) (q (w 0x53e5b2869f0152 0xcc17a80a103dd 0x53c0c98175059e 0x1a0c0b980b5000a) (w 0x1d8404c8aed08e6 0xce5b2869f0152 0x4e40508afd1349 0x564322821f00b2))))))) (q (q (q (q (q (q (w 0xa3407382cb0af2 0x1a0c05a81730066 0x1d8404c8aed08e6 0xce5b2869f0152) (w 0x1ca4073c15b0af1 0xcc0438664829f 0x1a7c04c8aed029e 0xe0c58a403396ca)) (q (w 0x241c3d080c88133 0x233404c80b10da2 0x1ea40ac86450152 0xcc1f480d10846) (w 0x2d9434f81550cca 0x34421140998af2 0x264214879b0193 0x154204cc03307d2))) (q (q (w 0xfa421484230146 0x322051c0990066 0x28c0438665088a 0x1a7c01983e90132) (w 0xfa4307403396ca 0x60268000810f 0x57a04cc04d0b99 0x5e42b4404d809a)) (q (w 0x32603c86108147 0xa20acc29d0315 0x4a4161402985c2 0x40e09d81028253) (w 0x57e03c835f0665 0x18d20b9c51d0d01 0xe720c9c701044a 0x5a0a1c1430f22)))) (q (q (q (w 0x1bac06d415f82be 0x143c02781d681b7 0x154c139404f8772 0x24aa0d4c27f12da) (w 0x2a342b441d59276 0x77e2da8b5683af 0xc22062c0c50e51 0x283c2bd8a810abe)) (q (w 0xae415d817c83c7 0x5f611e829b0552 0x7be13e80c1023d 0xd4112c4ef0551) (w 0x2fc09e818a806b 0x1c5411e811f1306 0x25ec0f185948473 0x128444a81c3143a))) (q (q (w 0x46e08d877283c7 0x46c12388a7076d 0x7bc3328ae90946 0x1c5411e89830316) (w 0x113c14d87148237 0x1e540f1878a848f 0x6642b484ad0cca 0x9ec2d5827f0552)) (q (w 0x2ba4365876b04f2 0xae40f7844f047a 0x13ac12382e90576 0x154c45641e38e2a) (w 0x264310817f0212 0x2cc2ec85db0be6 0x384009809b07f2 0x9d412a815501c6))))) (q (q (q (q (w 0x10e4060889b0a16 0x37c17281aa8027 0x2d9420b4099802e 0xc5400d409b96ba) (w 0x12542ce849c8167 0x38624e86c881bf 0x3540f88267098d 0xf64442802b169a)) (q (w 0x1054191802d0342 0xb8434783cb0132 0x38e5b2809b002e 0x7c41ec80df024d) (w 0xd8418f8b4d00a2 0x31c0e9805502be 0xb8434780e30bfe 0x26c5b280171516))) (q (q (w 0x2d343a9828481c7 0x74c0af83610196 0xc8c18f8b1103e2 0x7c2084cb650616) (w 0x35424a823d135e 0x138401584c70e0e 0x2d3401681a105c2 0x42406388851622)) (q (w 0x16e4071815b07b2 0x26c00b8099082a 0x31e04d893916ca 0x234a034c06d00d1) (w 0x1a40e982090976 0x31404d8017043a 0x2d940638b0d0a42 0x59c1e384c080db)))) (q (q (q (w 0x154049806d1492 0x87403481471516 0x2c3400b8521018a 0x1b604d8b65018e) (w 0x1b425f8a491389 0x15410480930786 0x2a2c0a38b1103a6 0x1484062821d00d2)) (q (w 0x31c58680170136 0x10bc111406d96ca 0x9c1d384c901de 0x131c05e84c303e2) (w 0x178c05d802d0292 0x26420a814703d2 0x87403681a11516 0x5c04d8521018a))) (q (q (w 0x9e5b280c7161a 0x10bc232866f1699 0x1f0c01581f1017e 0x151c4be84b9074e) (w 0x824013849d09ee 0x7a40d081f5078a 0x874034806d005a 0x2c342908017018a)) (q (w 0x105404d8147018e 0x9e5b28a8b0132 0xae383815b0d1d 0x2b6a034c9fd0ccd) (w 0x20242b4406d8196 0x1cfc2908760817b 0x38e11e889c818f 0x42606a802d0461)))))) (q (q (q (q (q (w 0xdc2093c0bb0611 0x167c2b44149887a 0x83420e84e082ab 0x5fe0f389dc82cf) (w 0x283a0d0c46f0f51 0xec0b041ab888a 0xfa42f6403b827a 0x1c18d886083a7)) (q (w 0x1e02d80590612 0x2d7420b814712ed 0x2d945ae8af516ca 0x1765b2805c83d3) (w 0x3dc07880bb000d 0x35420b802d0212 0x2d740a381e900ba 0x2d945ae8a8b16ca))) (q (q (w 0x140358916800f 0x51c016808f00de 0x105c54587a900b6 0x2bd45b2800716ba) (w 0x105a003cb6516ba 0xb457a405d96ba 0x1be5b28b5d0136 0x81c49f806b0611)) (q (w 0x3c405d87bd000a 0x2bd4037814701aa 0x2d745b284171516 0x1f142b44005800e) (w 0x143c8800680d7 0x1e5ae85dc800b 0x1a037c0d7062d 0x4440f940d596ca)))) (q (q (q (w 0x3c6214816081af 0x3de58782270189 0x314084c029002d 0x2c3c02e85690a3e) (w 0x2c3a02ecb5d16ca 0x174088cb0d0f32 0xbba02ecb5d16ca 0x10dc4ee41e981a2)) (q (w 0x35454580b103df 0x2d9402e816116ba 0x2d740d08a8a80bb 0x2d9457a8b6500ba) (w 0x11ac02f405d96ba 0x17e02e8b5d0262 0x1bc36a86f901ad 0x13d2037c00516ba))) (q (q (w 0xa5a039c0730566 0x7a457f80670842 0x2c2c0b287cf00e6 0xd9c0e3806f0c4e) (w 0x34c02e800516ba 0x167c14b405f80be 0x1745ae805f0d12 0x17c0038b1280bf)) (q (w 0x29d202ecb5d00ba 0x2c4401886cf0092 0x16ec47580ad08ca 0x140a3811907ca) (w 0x2d7420b8a8b15ea 0xafc058403180ba 0x44c05a808680bf 0x1740028b110aea))))) (q (q (q (q (w 0x19e5ae8a8b15ea 0x2d7420b803100bd 0x2d74545846d00ce 0x14413180b080bf) (w 0x45c0188009000a 0x17420b806700aa 0x4e2028cb5d1516 0x2c2037c0b90582)) (q (w 0x6d44b980bb0f7a 0x2c0178041011e 0x1bc01881cd008e 0x19c08b841700aa) (w 0x1745ae8af51516 0x2ec4b94041828e 0x2341b281b50f7a 0x10a023c02f011e))) (q (q (w 0x15c05880bb117a 0x11c00582c50272 0x1bc02080510092 0x19c08b805500be) (w 0x2bd402e81470062 0x2e5ae84171516 0x734018c2510569 0xb140d98b11022e)) (q (w 0x140a3819700b2 0x105c5458af500ba 0xc2020c00b16ba 0xb240a3805d00de) (w 0x2a2c08b80090016 0x2602e8b5d15ea 0x17400481cf002d 0x17840da89a48013)))) (q (q (q (w 0x2d4037800d005e 0x24588811301a2 0x2bd402e8005028e 0x1045ae84171516) (w 0x3412281528013 0x2d40f3802f0612 0x1ea4300811301a2 0x2402a805b1622)) (q (w 0x2bd454584170082 0x1740028b5d028e 0x2bfa002c05d05c6 0x260c48689010a) (w 0x2c2005c40b0cb5 0xde43de8309086a 0x109409f8426801b 0x1e0c23587c4805f))) (q (q (w 0x55a018c2df05b6 0x1c9c0b2868108d6 0x129c4ee40318062 0x10e5b28b4e8083) (w 0x7e00f89ff01b9 0x178c3a284770ef1 0xb4c02140478f7a 0x86c11587848093)) (q (w 0x164509828705ea 0x1240bb8031028e 0x7c07440518086 0x50c0b683a0803f) (w 0xb7c01680890d3a 0x117437f801f01de 0x3cc54380dc803f 0x1d1202ac175016e)))))))) (q (q (q (q (q (q (q (w 0x10a43c8801f08ee 0x2e43bc8b0700aa 0x5d417a8a130456 0x5dc0028031028e) (w 0x7e02880430092 0x1563c880ed0a71 0x24c0978045001d 0x51c58380550912)) (q (w 0xa443be842f00a2 0x284c10f800503e2 0x1240bb801f050e 0x11c04b40458086) (w 0x87c02280bb01d6 0x51c00f82871426 0x10c02481770062 0x1540bf401f80a2))) (q (q (w 0x5dc1438a13043e 0x9ac337848e8063 0x3cc50984290aba 0x32c018817509ba) (w 0x29c050869d0ebe 0x2d4583810d022a 0x1240bb8051003e 0x1bfc00281f1028e)) (q (w 0x264331401f8086 0x10a00fc09b003e 0x7e00f878305be 0x3a018c78702c1) (w 0x108c21283e70642 0x10e42bc404582be 0x12650a873c808f 0x1a42028c12b002d)))) (q (q (q (w 0x127401b40558776 0x1660a786de80af 0x1c3a02dc1a90821 0x11fc39086fb03b2) (w 0x1484540405d8186 0xdba02fc6b90306 0xd0416c406781b2 0x1be11e838f0196)) (q (w 0x1ce0ac85430ec5 0x1bf2043c4cf08ad 0x147c352408990b6 0x2362178aed0eee) (w 0x1a442d085350d3d 0x1ddc291877c811f 0x25e29186fe8127 0x1bf204cc1031159))) (q (q (w 0x1a1a04dc7010a3e 0x9fc0a640a1892e 0x29e37d867d0eca 0x1812056c1eb0ad1) (w 0x5cc34140b78ede 0x10bc01e80b68173 0xa9c198836d079e 0x16cc4568473094a)) (q (w 0x2de5788578807b 0x9634882bd0049 0x26ea061c5270df9 0x1c02069c4e905aa) (w 0x1bda06ac6ff06d6 0x1d2a030c0cb00c2 0x5206bc60b092e 0x13434340158956))))) (q (q (q (q (w 0xe1402b806a81b3 0x15fc0ca822c80d7 0x1ad409a89bb0c12 0x14fc03540e98a1a) (w 0x14940dd871280d7 0x3ae38387190de2 0x3ac08585b9070d 0x32c13740eb80d6)) (q (w 0xac1e9810b07b2 0x4ec075800503e2 0x62a076c06b0b72 0x3be05f80cb041a) (w 0x372021c0570085 0x3e4079802d014a 0x3b402180ea805b 0x10e0358525070a))) (q (q (w 0x2d243b281bb0df5 0x1ac021872116aa 0x1a943854043870a 0x1d2c0dd86f680af) (w 0x3c40c5406b8e3a 0x3762488950814b 0xd241d28a590735 0x3ae1e9830d0916)) (q (w 0x70407481ff07e1 0x279c4ee40e98a1a 0x9840c580e90946 0x8f414d8983056e) (w 0x1c2c21586f703a2 0x1bc2074c0430276 0x3c638c80ed8376 0xf4c06e40f38e0e)))) (q (q (q (w 0x3a40f6818b01e6 0xee43d4865481bb 0x6bc4378ac90182 0x4363788161063e) (w 0x32c38c8af100b5 0x1bc4202810d0316 0x37425180e90e0e 0x43621485ea80b7)) (q (w 0x128c0b081af0505 0x1df411e80348227 0xd61e9810b0e0a 0xd4075c42f01d5) (w 0x37402d81130316 0xd629f849101d2 0x82c26888ef0a95 0x19e40cd896f13ba))) (q (q (w 0x62c065814d04ea 0x1c2c37b81d10162 0x16e01a80430e3a 0x2ca06ec0350979) (w 0x11b44ee83b10d9a 0x1c6406e82c70167 0x1af206ec05b0276 0xfb459080e98492)) (q (w 0xabc2db84f112d2 0x282089c4bd093a 0x129427782a7057a 0x11ca050c10b0b4a) (w 0x45e3be8681085e 0x26641d085170fc9 0x169405085688233 0x2cc0c581170316)))))) (q (q (q (q (q (w 0xb9c08984bd01ba 0x28601a805b0276 0x464185842f0905 0x284379872d04ee) (w 0xb9c25e818b0226 0xd601a813b00b6 0x16e0b082b11335 0x29a050c9830315)) (q (w 0x1c3c021873f0166 0x8a01ac0350e42 0x1c5201ac0350276 0x1a92021c70b08ee) (w 0x29e248810b070e 0x9840c5842903dd 0x74414d824b0a6a 0x29c3a3874b0dee))) (q (q (w 0xd424880430216 0x29e29086a48087 0xd402180c70ad1 0x85423d40438922) (w 0x10a40b08af081bb 0x14a410885de8227 0x13ac32286a512de 0x46c15d82b900ea)) (q (w 0x16ac14d80170472 0x1c54365876b089e 0xe1401a84ad0e02 0x101429a41178086) (w 0x8f40cc41138226 0x46413d896e8233 0x8542da82bb0572 0x1cc5224119895a)))) (q (q (q (w 0x1ce38284910316 0x58418f88650219 0x464324807500e6 0x14743b786d30e0a) (w 0x45c089853f002e 0x62a039c4910086 0x4841da816106de 0x14d2086c27f03ba)) (q (w 0x18d412580a5814a 0x2c9a086c10d0b8e 0x2fc3de86710176 0xf4c337895b0902) (w 0x48401d818b1006 0x42c13c827f04ae 0x48405f88a08077 0x62a05dc161027a))) (q (q (w 0x1d401d80bb0452 0x5c0898073021a 0xee0218491022e 0x1bec125827f0149) (w 0xd401d87650ec2 0xee0ad80430922 0x10e24884770e39 0x1b40c5811d02c1)) (q (w 0x195c352851d0e4e 0x1c1c39086f301c6 0x2b6c0f840438086 0x7c41ec80cb000a) (w 0x1cb43948043000a 0xee01a803b0e42 0x9d4576819b02cd 0x229c07780e10af2))))) (q (q (q (q (w 0x1c5438085ab0d4a 0xec01a80330ec2 0x1ce1d585b28087 0x1f14052c0ef02f1) (w 0x1bc420284770177 0x1484352803b0e32 0x66c270410d8086 0x8343918275083a)) (q (w 0x15c45381db01de 0x92c29a818b0852 0x1d2c50c86f703a2 0xd401d8043021a) (w 0x9fc05d85688087 0x10c06387650df6 0x582021c03b006a 0x2940894057859a))) (q (q (w 0x1c6437884050e2a 0x29601d8043006a 0x642bc820d15d9 0x10c01a80330d92) (w 0x83200cc03b093a 0x2bf407c40bb81a2 0xaf43a780b502e2 0x14ea068c25704f2)) (q (w 0x8dc05a8171005a 0x34401e82a50e9e 0x62c27f88170296 0x4ec13c82570176) (w 0x16942758385006a 0x25a4278861d0216 0x127402180a5002e 0x205c184402d8076)))) (q (q (q (w 0x85450586170c92 0x9cc4b7819b046e 0x3bc00b802d04ea 0xec24e80430e0a) (w 0x1d40ee402d8032 0xf62f5808b076a 0x124c4e088e70ce1 0x1a94225803d017e)) (q (w 0x1aa405d818b1006 0x29413c827f04ae 0x13c44b4802d0032 0xf601d849d0086) (w 0x54203ac8030a69 0x9d44c1819b046e 0x169424e807501de 0xf400b408b8316))) (q (q (w 0x6401680570116 0xec01a849d014a 0xd405640198086 0x53a016c0190f8a) (w 0x10c01a803115da 0x22e28e86a4807b 0x1dd435240a58efa 0x10a429a80b584fe)) (q (w 0x92c03a40bb82c2 0x29405d818b016a 0x1f140218035007a 0x32200cc02d0032) (w 0x1d8c120402d80fe 0x1d8424e80570316 0xeda01ec76504fe 0x1bec01e87c50eda))))))) (q (q (q (q (q (q (w 0xec01a80430032 0x1c7429085bc8033 0xd400c803d8e52 0x1d624b818a8087) (w 0x1cb401d849d00ae 0x10e00c8043006a 0x1ca4021808b0e4d 0xd400c87210e0e)) (q (w 0x6f2021c15b0033 0x12743a68a0b024e 0x3a41f640578296 0xf2045c49d112a) (w 0x22a01ec043006a 0x5c40b8057033e 0x2bd420b8569004e 0xec09d8a8b028e))) (q (q (w 0x1402180351616 0x1c9a00cc03d0032 0x2c2c394801906d6 0x19e200cc0350086) (w 0x17d4400402788d6 0x1a5c58c40358a1a 0x6ec338403b8c92 0x16d401ec2bd08d6)) (q (w 0x221c10580f10076 0xd400c84670a1a 0x1cc38540358032 0x15e01a80438e2a) (w 0x22e09d846b0a05 0x22c14d846b045d 0xd423b80190e02 0x52045c0570b3e)))) (q (q (q (w 0xf5c10782130572 0x1bdc0e8823d12de 0x1d1c3a086b70e96 0x15c01a84ad0116) (w 0x15e0488018802b 0x382039c0730f01 0x62c21780a90ade 0x102c00c849d010a)) (q (w 0x2140c58073085e 0x62c0308019093a 0x127400c8035010a 0x10bc1204035802a) (w 0x1d1c0e880850316 0x127401a874b00ae 0x36a00ac019002a 0x1a1c08a8461079a))) (q (q (w 0x187403e818b0be2 0x1c1411e80170302 0x57c1ae8aef0e32 0xd7403e8074806b) (w 0x6400a803500af 0xfac1a188ae806b 0xa142eb8969030a 0xd740af8035093a)) (q (w 0x27b200ac019002a 0x1434400850103f6 0x1fc201ac0170032 0x1234041842307ce) (w 0x19c2b440738f52 0x1cc0c5842f0196 0xd6c1b186f300aa 0x6409d8a8d006a))))) (q (q (q (q (w 0x24400a871d0e5a 0x2a3407240358032 0xd439485210e5a 0x62a02ac0150e3a) (w 0x15424e80850486 0x5400c8035019e 0xd402b872c806b 0x1bda00ac0150032)) (q (w 0x5e41db403583ca 0xefc1cd405584fe 0x177400c4057862a 0x177200ac0150276) (w 0x279c57840678276 0x1ce25185791002 0x132041c0e50e31 0x7dc037408b8202))) (q (q (w 0x4ec0c585690ffa 0x279c400406f8ac6 0x54251807300de 0x229c2b4406f8032) (w 0x1be00a856300de 0x1ce24b80d70f01 0x6409d85dd00dd 0x2465a9856880df)) (q (w 0x1be00a856300de 0x584090827f00b5 0x8f42f88b18814b 0x542b187190e0a) (w 0x29403a40a98032 0x54251806f0152 0x2a653886fe814b 0x12a052c15b0149)))) (q (q (q (w 0x57c02d894b091a 0x25a43f880750e5a 0x1bc0af84a3002e 0x29400a872d0032) (w 0x12e00c813b0bba 0x1b4c3b7808b1631 0x4ec1d380190e32 0x404363804c80b7)) (q (w 0x1b3c0d1801a80df 0x29640084630632 0x2940c580cb0145 0x543ab86f1080a) (w 0x28e025801900b6 0x149413f87490d01 0x9fc13082ec814b 0x71c11b86ee816b))) (q (q (w 0x29405dc3b7036e 0xc13f846b016a 0x2d62b0805a814b 0x2a8c02ac0cb00a9) (w 0x28c052818b016a 0x6400a804b00b6 0x5341a08026816b 0x2d43fe827f0196)) (q (w 0x28c052818b085e 0x16c00c80150096 0xc13f80ba804f 0x62c02a81be8147) (w 0x16c02580190146 0x9e00a8027114e 0x2d3c58685a30b31 0x5409d80270056)))))) (q (q (q (q (q (w 0xc541de801a804f 0xc601880748037 0x17ac0c483a50725 0x1560b0842905e6) (w 0x56c02d8031004d 0x542c78090804f 0x8042194031804e 0x1540c382690f22)) (q (w 0x58418f83e5084e 0x1ca400b815f010a 0x163c01885690a3a 0x5439380190096) (w 0x11d400d404b804e 0x1ca4025818b1002 0x1c9c2c785690a3a 0x640188027002a))) (q (q (w 0x9c00a82aa8033 0x147401480c48037 0x6420b801b002e 0x4ec01387270062) (w 0xdac3944019802a 0x1e7c37e401b8e4e 0x9e00c86f10b3e 0xc62b180190bdd)) (q (w 0x9e01381bb0e31 0xec2b4803d03bd 0x1c0c196820b043a 0x167c00c84a1006e) (w 0x2772013c031004e 0x13b43ee835d0b0a 0x62a018c4a1055a 0x2624338803101d6)))) (q (q (q (w 0xd741a487050df6 0x21fa018c4a10fba 0xd74248888f0386 0xee11e84a10fba) (w 0xc401d81bb0ec9 0x12843ee835d01e6 0x72018c0270032 0x12e018801915ba)) (q (w 0x643b280930d49 0x6418286fe80ab 0x158c1db405b8062 0x1fc24d800e8123) (w 0x1294570400f80f2 0x84450b817c80f3 0x190c085823d12de 0xc24007839f0782))) (q (q (w 0x9fc2b187690cc6 0x8941a483e1002e 0x1e41a483e10c1a 0x42c03680e30316) (w 0x6402a809115c2 0x8f40188563004e 0x15a2007c04b00b6 0x1562b180190126)) (q (w 0x11202dc0970df9 0x9cc33180bf0f52 0x8f4054818b01c6 0x20ca022c05b04fe) (w 0x1e6291829b08d6 0x148c03c846b108d 0x4ec00e805b008a 0x3c02a84670032))))) (q (q (q (q (w 0x3e01380310096 0x3c00c8ae50105 0x1ea44e7401d8922 0x70c2588a1d0ab6) (w 0x9cc05f82a90f62 0x9e11e810b04fe 0x161421188ed15f1 0xc63ca878b04da)) (q (w 0x12443b980270cc9 0x9e17880e30f16 0x9c29a84290061 0x1b4139818b017e) (w 0x124404d823d04fe 0x2424178879509e2 0x14fc57984a10f16 0x760078019003a))) (q (q (w 0x10a013caef0ad1 0xe940bd4031801e 0x141c06e885d0c6e 0xc42eb835d09fa) (w 0x128438a87110996 0x64007801d004e 0x2740168350804f 0x9e0aa80268063)) (q (w 0x2be41f380ab1001 0x92c3cb818b00a6 0x9fc018851f0a6a 0x2bcc3ca85b90136) (w 0x1e2c0af84a11176 0x3c00c801d004e 0x3e00c800f031e 0xec379401d83ae)))) (q (q (q (w 0x2c743ee835d0e42 0x64250801d16ae 0x15a200ec00f0e0e 0x2a3400e80278cda) (w 0x127a007c019001e 0x7600180850376 0x4140e0821902b9 0x34c09d86f105ce)) (q (w 0x22018c00f0f8a 0x24dc15f84430ca2 0x1f1405889dd001a 0x195456b800988da) (w 0x1bc4202801302d6 0x113c3558129001e 0x4dc081870f0062 0x15a409b80750ad2))) (q (q (w 0xa842a788da801b 0x1262006c569001a 0x1c2c38a800100ca 0x13ac0918a090b4e) (w 0x3fc07e8085093e 0x11ac40083490ce6 0x3ec22883e50b76 0x3c00c80b70d56)) (q (w 0x236a000c569001a 0x404150846b0e9e 0x62b4800d0002 0x39a006c0b1016d) (w 0x12d40c44013956e 0x17f424d8a2500ee 0x1f14004847107fe 0x206418440098f52))))))))) (q (q (q (q (q (q (q (w 0x205c00440318f7a 0x171c56b80170f8a 0x15b2004c013016e 0x2400640138c46) (w 0x1c643e280ed0e2a 0x262b4800f080a 0x3624f85fd0c49 0xc2201dc337101d)) (q (w 0x13c18984ed046a 0x1f5a017c00d005e 0x2c5201dc50d0076 0x161c1fa82b9148e) (w 0x13342c583d70376 0x4dc3e2896f0416 0x153c2d2875b0d7e 0x15a400c8acb1562))) (q (q (w 0xbb2004c00f0012 0x28244004043853e 0x11ac06c404587ca 0x1dbc00480010097) (w 0x1bf2029c7190da6 0xe140dd80611532 0x64007801d0316 0x2b1454a8aa280ab)) (q (w 0x6400e818b00aa 0x15a40048053001e 0x1f0401d88dc80a7 0x15654d874b0077) (w 0x292a01dc03b00d5 0xec0db8aa3046e 0x3c02a801d0316 0x15a400480530032)))) (q (q (q (w 0x2fc0218380803b 0x16fc001827f0322 0xe1400e80728077 0x242b4803b0316) (w 0x12a00ec01d001e 0xee38c86d30ede 0x1c2c02180bf1635 0xf9400181e104fe)) (q (w 0x400e803b00ea 0x600780090ad2 0x21411b827f0141 0x127c54d81b71546) (w 0x6400485690002 0x3c45724001801e 0xe000801915ba 0x42c369876f0099))) (q (q (w 0xec40dc40098eca 0x27c410c81c0803b 0x2cb4004403b81a6 0x5c421803b0d0e) (w 0x2bcc049863d0a1a 0x9fc06181d08013 0xec13b88708077 0x1d0c28680b10316)) (q (w 0xe615e80388087 0x34c236801d14f9 0xa3c37d80390e9e 0xe142dc827f03ba) (w 0x3427580291116 0x3c00080030086 0x6b44b7401d8032 0x10c006801d05da))))) (q (q (q (q (w 0x1d400c800f0002 0x20ca006c13b05ce 0x4a00ec22f0a3e 0x1b0c3b985330a5e) (w 0xcec1d040138ece 0xb43758029873e 0x25bc009851f0066 0x9fc32e87950f16)) (q (w 0xbb415c801d08da 0x162009c09b04fe 0x4c0c5808d0496 0x3c00485b90276) (w 0xc00080190136 0xc004800d05e2 0x3600c800f0002 0x1d0c01d803d05d9))) (q (q (w 0x6400080030012 0x752009c00f001a 0x143440087c113de 0x1d200ec35d03c2) (w 0x4c00e849f010a 0x6400080030012 0x1d2009c00f001a 0x4c3c5865d03c2)) (q (w 0x6400080030012 0x1a92000c00f001a 0x11c32b400396ae 0xdd4008802f091a) (w 0x1c1c39687210006 0x3c00c80170a1a 0x439680750002 0x640008b0b004e)))) (q (q (q (w 0xc58e86a48007 0x6400087070e42 0x1cb402280748007 0x298c00780010006) (w 0x1fc2004c0010e3a 0xd2c20385cf03a6 0x844ea835d02be 0xec43de8232801b)) (q (w 0x4ec1ae81b1001a 0x400780090042 0xaaa001c0030032 0x640008003163a) (w 0x4ec58985688003 0x56c00040038002 0xc03380008013 0x2d5c08484168007))) (q (q (w 0x400480030cda 0x1eb4000c13b0032 0x21040ff822c8007 0x672004c8df11fa) (w 0x1cf4004800d807e 0x5bc4004009899e 0x15c44f2823e801f 0x1464427401187ca)) (q (w 0x85c14a828b12fa 0x133c09081c514d2 0x107c1e689288027 0xbaa00ec4d50632) (w 0x156c2b583cd13ca 0x1c2a010c4950aae 0xf54455402f82c6 0xacc01840398266)))))) (q (q (q (q (q (w 0x1a9c1f9872a8063 0xf610c80168077 0x5a01fc205002d 0x7f400b4043902e) (w 0x11e4ef8016808b 0x5a025c87d002d 0x21c00b404d842e 0x156157801680a7)) (q (w 0x5a016c02d002d 0x140f840138026 0x5e26a8140800b 0x10a42188161071d) (w 0x18628f80e480b3 0xf5c15e846b0cd5 0x2a942e0842f000a 0x1a8c347869f00c2))) (q (q (w 0x42d086910d36 0x8c0dd406196ba 0x434886a300c2 0x2d74013406196ba) (w 0x1865b28060804f 0x9e0308071004d 0xd74101803f0a09 0x24b450d83090cea)) (q (w 0x18201fc4a11212 0x20b445540658f5a 0xe3c33f846b0eba 0x47a033c061007e) (w 0x147c341846b03c6 0x1c406585f100ce 0xfc1c78ae5047a 0x1a7a01fc0610f16)))) (q (q (q (w 0xc2033c69b0a3e 0x5ac28f86410f1a 0xb403b80288063 0x1e2c0a480310066) (w 0xbc2014c061007e 0x15441e6846b1156 0x5344c1867f046e 0x10b2018cae500c2)) (q (w 0xc3c330406b86f2 0x184018827904fa 0x11ac01c82f08063 0xe3c572814d0d06) (w 0xc3c332403980c2 0x147c01c827904fa 0xa41c7806b0062 0x1943c58067007e))) (q (q (w 0x2d7407b802700c2 0x9e5b2806100e2 0xee41ab80450a91 0x13c0d340298a1e) (w 0xc61c28061004e 0xa61c28029034d 0x2d743478b250005 0xadc2be89ba8073)) (q (w 0x121c151803d151e 0x8f444788010386 0xc403080710072 0x128401b80270942) (w 0xde5b28031004e 0x1aec15b85c90129 0x2d740328b570a1a 0x18401380370062))))) (q (q (q (q (w 0x1c45ae8b650222 0x1a3a013c03100c2 0x2d7400a803196ca 0xe65b28690806f) (w 0x2d94351842f011d 0x2d94047403d871e 0xf201fc1610852 0x9c00a80370b3e)) (q (w 0xdc2cf803f16ba 0xf65ae8027002a 0x2d7401380150179 0xf401b8b650b3e) (w 0x1ec0204037804e 0x2a2c2b48809007b 0x5438b8037082e 0xde5b28b5d004e))) (q (q (w 0x19aa01fc1bb0d45 0xfc34840418e92 0x2d7401380150046 0x8a01bcb65006e) (w 0x2d941e5402396ca 0xdc0138b5d002a 0x3040d58656802b 0x544c18273071e)) (q (w 0xde5ae8707047a 0x274c1c7805d0cad 0x1c74484818d12f6 0x9e437384290816) (w 0x11c22387c9006e 0xde013801516ba 0x5403880210a59 0x2d74383823d004e)))) (q (q (q (w 0x584053871c8043 0xe3c0608657088a 0x84390898304e6 0x1c1c11e8015004e) (w 0x274c4bf402196ba 0x15ac23385950852 0x8f400a80710aae 0xfe24a8b5d0e0e)) (q (w 0x1f642bd84b90bf1 0x289a022c445100e 0x1c7402c818d0086 0x11432b86a50a42) (w 0xe3a021c7210e52 0x1c84021804f81be 0xdc0108279007e 0x9c38386910e52))) (q (q (w 0x52010cb5d002a 0xd7403440378722 0x285414a403f80be 0x16607a865a8087) (w 0x10a44e983410442 0xdc01f894d0086 0x111c02380210196 0x9c007838f1176)) (q (w 0x10a030cb5d002a 0x5544a6880913a6 0x22ec030868f0f6e 0x540138447008e) (w 0x24240c6406196ba 0x8f426c81c880cb 0xc02f802f0356 0x9c00a8b5d00ca))))))) (q (q (q (q (q (q (w 0x19e53886e280bf 0x24242148a45018d 0x1ae00a894d141e 0x2d74569805d0ca9) (w 0x1ac450805d871e 0xe3c065853f00ce 0x9c00a804700be 0x115450f4067888e)) (q (w 0x1944a6838f0c9a 0x1a640aa88091212 0x184033868f0f6e 0x9c22380470042) (w 0xd0432d4061802a 0x1b9c4a6842913a6 0x540658037007e 0x25343264065804e))) (q (q (w 0x22ec1c780650f6e 0x9c2238047001e 0xd4c034400f802a 0xa22032c6e31566) (w 0x1b9c0358429148a 0x17c1c7803700ca 0x54023807116ba 0x17e13c8447004e)) (q (w 0x10a4484840b0d29 0x1edc32686e7129a 0x9f4007805f0d3e 0x11c223806104f2) (w 0x3e0108015004e 0x1c4496801d1001 0x12542338027002a 0x1644180802e803b)))) (q (q (q (w 0x200428084d506ba 0x25ec01f85150396 0x9c00a8071129a 0xd0402c802e807f) (w 0xe3c065842913a6 0x125401f804300b3 0x3c00e803708ce 0x2d7400a80270042)) (q (w 0x27c0b48412807f 0x23942bd8309062a 0xc2c298829300b2 0x1c401f84d700a2) (w 0xe3c01b80cb08ce 0x9c010800f003a 0x15c318401d802a 0x20241ae880102d6))) (q (q (w 0x74347869f02aa 0x5200ec021004e 0x22d417540378f5a 0xfe2be892d086e) (w 0x10a4123812d0015 0xdcc37382b700fa 0xfc28985e50b62 0x9c00a857d0356)) (q (w 0x15ec1fe82ea8017 0x10e49684370612 0x1404021837703f1 0x9c00a85150396) (w 0x724222861280af 0xc7c017823d09b2 0xbe00a802700a2 0x9e413e80450391))))) (q (q (q (q (w 0x72c0218057143a 0xdc005802f13fa 0x262005c027002a 0x1741e9894d08de) (w 0xbe1c780710e1e 0x135452289dd0cf9 0x9e437385930852 0xbc11e85f11306)) (q (w 0x2c1c780710afa 0x9c010800f003a 0x41c387402f802a 0xe3c0388a71006f) (w 0x72c28a85010692 0x8400e800f0016 0x5c2cb4045802a 0xd34144401792f6))) (q (q (w 0x9e401b8373002e 0x72c2808349008a 0x2c1c780710a2a 0x9c010800f003a) (w 0x11f200bcb5d002a 0x22841c7870f07a6 0xc2c005838f0196 0xde013801500a2)) (q (w 0x9e42cb842907c5 0x135c028830b006e 0xe3c017801713fa 0x8400a80270016) (w 0x2022005c01d001e 0xfc0aa837300fa 0xc7c4048154802f 0x20241db402f80a2)))) (q (q (q (w 0x27f40e58043143a 0x16c200bc017005e 0x15f416a894d0a26 0x1a6400b804e805f) (w 0x3c00e800b0d1e 0x5401380710042 0x60c2be86e88017 0x133c08280550fae)) (q (w 0x2d9401380150016 0x1f240ad87b68017 0x111c57a8a8b005e 0x545ae8b65008e) (w 0x2d32007c00b004e 0x2d94015800701be 0x2c002802716ba 0x1b6400a4005801e))) (q (q (w 0x15a2002c005004e 0x1dea003c0050c56 0x6a005c0050c56 0x14315800f96ba) (w 0x645b28828802b 0x14003800b16ba 0x17c44ee80b8802f 0x229c314862b1052)) (q (w 0x7ac11e80170946 0x140058015000e 0x2d94062400b96ca 0xe5200ac01f0a3a) (w 0x14353803b04b6 0x14441c740178016 0x66272818d0102 0xc200dc0050159)))))) (q (q (q (q (q (w 0x6c038801d8002 0x2d7400e401b96ba 0x400281a4803b 0x2a7200fcb6516ba) (w 0x2d74000801f16ca 0x1c4007401f800a 0x17a2007c01f000a 0x1474087896f04f2)) (q (w 0x127c5ae803d0f5a 0x860058005002e 0x9e5ae88a70005 0x147405c876900dd) (w 0x6c01380210f5a 0x3e007801f000a 0x1c40078b6504c9 0xb2007c01f0016))) (q (q (w 0x5240b08a4d0066 0x8ec2e880188043 0x1c400d844f0266 0x2d9434f80270042) (w 0x1400b849f001e 0x1a0a005c00b003e 0x6c005846b0116 0x2d74394876b0d96)) (q (w 0x2e0078b650d3e 0x2d7400580150ad1 0x2e002801f00e2 0x3e5ae80010071) (w 0x3c2d0846b0081 0x5600e8b5d0002 0x2cc400a80b30015 0x2d7400080051062)))) (q (q (q (w 0x42420b80250cd6 0x2d7400080071062 0x2d9400e80050016 0x562b086a2800f) (w 0x2cc4020846b0165 0x168454e80150db6 0x2d7400080050d1e 0x2d94003800b001e)) (q (w 0x1eb4003c00b0046 0x13942aa8080801f 0x1a9c01d825904b6 0x33400880b0802b) (w 0xe3c22286628023 0x8f445089830182 0x54293806315ba 0x1424f82710a46))) (q (q (w 0x14f200bc00b000e 0x41400b801996ca 0x6200bc00b000e 0xe3c233875f148a) (w 0x9f4331844512f6 0x18c2148015002e 0x2c7413885270a46 0x4140028b5d093e)) (q (w 0x3e00780070016 0x15f44b583350339 0x128c260804b0306 0x1c2678105000a) (w 0x66c00640058016 0x1b1413c873d146e 0x2ae4008838f099e 0x142c0810516ca))))) (q (q (q (q (w 0x16003800b001e 0x1a32003c3030339 0x2d74000800b800a 0x11e2007cb65001b) (w 0x2d74379868d0136 0x2d940078071000a 0x9e416885e68023 0x18d410a83b512de)) (q (w 0x1ec0c9401580f6 0xe3a00bc0d506a2 0x58437d828f0f4e 0x484038868d002e) (w 0x2d94002800f0022 0x118c49087b8802f 0x1a9437d40198092 0x143ba86f10032))) (q (q (w 0x1c045ae86f3002a 0x3c00880170db2 0x3e00283d9000a 0x2d7434680290001) (w 0x465b28005001e 0x15a200ac0010f25 0x44002805b1546 0x5409080628023)) (q (w 0x145ae800f070a 0xe941fb8652802b 0x2bc004800712f6 0x14ac4548015070a) (w 0x3340c58053095a 0x2d74002868d0002 0xf645b28011001e 0xd40014001800a)))) (q (q (w 0x40028b5d0d1a 0x14044400796ca 0x1eb400640098002 0x2d7400940098012) (w 0x340048007000a 0xe5ae8002801f 0x1c002844b0099 0x49424e87fc8023)) (w 0xc00888fd028a 0x1c2678001000a 0x2c004800d001e 0x38316ca)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h48 h59 h91 h95 h97 h110 h112 h114 h126 h143
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1161,(R u98 Z2152 98),Z3641⟩,⟨Z346,Z1404,(R u63 Z2399 63),Z3956⟩,⟨Z621,(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),(R Z4046 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u110 (R u98 Z1949 98) 110),Z3071,Z4163⟩⟩,⟨⟨(R u65 Z126 65),Z1223,(R Z2218 u111 111),Z3848⟩,⟨(R u65 Z443 65),Z1457,(R (R Z2538 u97 97) u114 114),Z3978⟩,⟨Z664,Z1790,(R u63 Z2814 63),Z4069⟩,⟨Z962,(R (R Z2009 u111 111) u119 119),(R u63 Z3138 63),Z962⟩⟩,⟨⟨(R u65 Z226 65),Z1254,Z2257,Z3912⟩,⟨Z518,Z1532,(R (R Z2641 u119 119) u123 123),Z3998⟩,⟨(R u95 Z758 95),(R u98 Z1839 98),Z2901,Z4106⟩,⟨Z1021,Z2047,(R u63 Z3269 63),Z1021⟩⟩,⟨⟨Z300,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3934⟩,⟨(R Z588 u140 140),(R u127 (R u95 Z1594 95) 127),Z2693,(R Z4023 u23 23)⟩,⟨Z791,Z1894,Z2958,Z4129⟩,⟨(R u18 Z1082 18),Z2096,Z3491,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1178 u119 119),(R u110 (R u98 Z2161 98) 110),Z3690⟩,⟨Z385,Z1433,(R (R u48 (R Z2456 u46 46) 48) u176 176),Z3962⟩,⟨Z633,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2778 u62 62),Z4051⟩,⟨(R u82 (R u65 Z866 65) 82),Z1964,(R (R Z3094 u59 59) u188 188),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2223,Z3868⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u157 157),(R u34 (R u18 Z2560 18) 34),(R Z3984 u91 91)⟩,⟨Z671,(R Z1795 u97 97),(R Z2829 u23 23),Z4075⟩,⟨(R u18 Z971 18),Z2018,(R u126 (R u110 Z3220 110) 126),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1271,Z2269,Z3916⟩,⟨Z530,(R u126 Z1536 126),Z2647,Z4008⟩,⟨Z778,Z1852,(R (R Z2909 u119 119) u128 128),Z4111⟩,⟨(R Z1046 u23 23),(R Z2059 u112 112),(R u63 Z3273 63),(R Z1046 u23 23)⟩⟩,⟨⟨Z329,(R u82 Z1334 82),(R u110 Z2364 110),Z3938⟩,⟨Z600,Z1606,(R Z2699 u114 114),(R Z4029 u23 23)⟩,⟨(R u48 Z796 48),(R Z1903 u97 97),(R (R Z2964 u123 123) u125 125),Z4143⟩,⟨(R u82 Z1107 82),Z2106,Z3498,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,Z1199,(R (R Z2193 u59 59) u171 171),Z3765⟩,⟨Z402,Z1439,(R (R u48 Z2460 48) u176 176),Z3966⟩,⟨Z648,Z1768,Z2783,Z4059⟩,⟨(R u82 Z903 82),(R Z1983 u167 167),(R (R Z3118 u123 123) u128 128),(R u82 Z903 82)⟩⟩,⟨⟨Z185,Z1232,(R u48 Z2230 48),Z3897⟩,⟨Z472,(R u95 Z1484 95),Z2607,Z3988⟩,⟨(R u110 Z713 110),(R u34 Z1810 34),Z2869,Z4081⟩,⟨(R u82 Z998 82),(R u48 Z2025 48),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z998 82)⟩⟩,⟨⟨Z244,(R Z1285 u91 91),Z2276,(R Z3922 u23 23)⟩,⟨Z542,(R u126 Z1541 126),Z2679,Z4012⟩,⟨Z782,Z1875,Z2919,Z4118⟩,⟨Z1064,Z2070,Z3321,Z1064⟩⟩,⟨⟨Z334,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R u110 Z2377 110) u112 112),(R Z3944 u91 91)⟩,⟨Z613,(R (R Z1631 u31 31) u160 160),(R Z2721 u181 181),(R Z4034 u91 91)⟩,⟨Z814,(R u98 Z1932 98),(R u126 Z2992 126),Z4153⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3525,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1215,Z2200,Z3813⟩,⟨Z406,(R Z1443 u91 91),Z2511,Z3971⟩,⟨Z654,Z1780,(R u126 Z2794 126),Z4063⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1997,(R Z3123 u128 128),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u1 Z200 1),Z1236,(R u48 Z2242 48),Z3903⟩,⟨Z497,Z1501,Z2623,Z3994⟩,⟨Z718,(R u98 Z1829 98),(R Z2881 u184 184),Z4095⟩,⟨(R u82 Z1009 82),Z2040,(R u63 Z3238 63),(R u82 Z1009 82)⟩⟩,⟨⟨Z287,(R u82 Z1316 82),(R Z2302 u173 173),Z3926⟩,⟨Z556,Z1547,Z2683,(R Z4018 u23 23)⟩,⟨(R u48 Z786 48),Z1882,(R (R Z2935 u59 59) u185 185),Z4122⟩,⟨Z1071,Z2088,Z3412,Z1071⟩⟩,⟨⟨Z342,Z1394,(R u63 (R u48 Z2392 48) 63),Z3949⟩,⟨Z617,(R u34 (R u1 Z1666 1) 34),Z2736,(R Z4039 u91 91)⟩,⟨(R Z826 u112 112),(R u110 (R u98 Z1942 98) 110),(R u126 Z2998 126),Z4158⟩,⟨Z1126,(R u34 Z2137 34),Z3632,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1163 95),(R u110 (R u98 Z2154 98) 110),Z3651⟩,⟨Z347,Z1406,(R u63 Z2401 63),Z3957⟩,⟨Z622,(R u98 Z1735 98),(R Z2751 u125 125),(R Z4047 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),Z3091,Z4165⟩⟩,⟨⟨(R u65 Z127 65),Z1224,(R (R Z2219 u111 111) u123 123),Z3849⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u157 157),(R (R Z2539 u97 97) u114 114),Z3979⟩,⟨Z665,Z1791,(R u63 Z2817 63),Z4071⟩,⟨(R Z964 u91 91),(R (R Z2010 u111 111) u119 119),(R u63 Z3139 63),(R Z964 u91 91)⟩⟩,⟨⟨(R u65 Z227 65),Z1260,Z2258,Z3913⟩,⟨Z519,(R u126 Z1533 126),(R (R Z2642 u119 119) u123 123),Z4005⟩,⟨(R u95 Z767 95),(R u98 Z1840 98),Z2904,Z4108⟩,⟨Z1023,Z2053,(R u63 (R u48 Z3270 48) 63),Z1023⟩⟩,⟨⟨Z309,(R u82 Z1329 82),(R u126 (R u110 Z2361 110) 126),Z3935⟩,⟨(R Z590 u140 140),(R u127 (R u95 Z1595 95) 127),(R Z2695 u114 114),(R Z4024 u23 23)⟩,⟨(R u48 Z792 48),Z1898,(R (R Z2959 u123 123) u125 125),Z4130⟩,⟨(R u18 Z1088 18),Z2100,Z3493,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1182,(R u98 Z2163 98),Z3697⟩,⟨Z389,Z1436,(R (R u48 (R Z2457 u46 46) 48) u176 176),(R Z3963 u23 23)⟩,⟨Z634,Z1746,(R Z2779 u62 62),Z4053⟩,⟨(R u18 (R Z900 u2 2) 18),Z1970,(R (R Z3096 u59 59) u188 188),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z139,Z1228,(R u48 Z2224 48),Z3869⟩,⟨(R u65 Z452 65),(R u95 Z1474 95),(R u34 (R u18 Z2561 18) 34),Z3985⟩,⟨(R (R Z694 u46 46) u142 142),(R Z1796 u97 97),Z2859,Z4076⟩,⟨(R u18 Z981 18),(R u48 Z2019 48),(R u126 Z3221 126),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1280,(R Z2270 u112 112),Z3918⟩,⟨Z531,Z1538,Z2652,Z4009⟩,⟨Z779,Z1854,(R (R Z2910 u119 119) u128 128),Z4112⟩,⟨Z1053,(R Z2063 u112 112),(R u63 (R u48 Z3274 48) 63),Z1053⟩⟩,⟨⟨Z330,Z1337,(R u126 (R u110 Z2365 110) 126),Z3940⟩,⟨Z605,(R (R Z1628 u31 31) u160 160),Z2700,(R Z4030 u23 23)⟩,⟨(R u48 Z797 48),Z1905,Z2965,Z4145⟩,⟨(R u82 Z1109 82),Z2109,Z3505,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1200,(R (R Z2195 u59 59) u171 171),Z3773⟩,⟨Z403,Z1440,(R (R u48 (R Z2461 u46 46) 48) u176 176),Z3967⟩,⟨Z650,Z1777,(R u126 Z2787 126),Z4060⟩,⟨(R u82 Z906 82),(R Z1984 u167 167),(R (R Z3119 u123 123) u128 128),(R u82 Z906 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1233,Z2233,(R Z3900 u23 23)⟩,⟨(R Z484 u2 2),(R u95 Z1487 95),(R (R Z2615 u59 59) u179 179),Z3989⟩,⟨(R u110 Z715 110),(R u98 Z1826 98),Z2875,Z4083⟩,⟨(R u82 Z1000 82),(R u48 Z2028 48),(R u63 Z3232 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z262,(R u18 Z1293 18),(R (R Z2297 u46 46) u173 173),(R Z3923 u91 91)⟩,⟨Z545,(R u126 Z1542 126),Z2680,Z4013⟩,⟨Z783,Z1877,Z2922,Z4119⟩,⟨Z1065,Z2076,Z3324,Z1065⟩⟩,⟨⟨Z335,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u63 (R u48 Z2385 48) 63),Z3945⟩,⟨Z614,(R u95 Z1634 95),(R Z2726 u181 181),(R Z4035 u91 91)⟩,⟨Z815,(R u110 (R u98 Z1936 98) 110),Z2994,Z4154⟩,⟨(R u82 Z1119 82),(R u34 Z2125 34),Z3553,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1216,Z2205,Z3821⟩,⟨(R u1 Z414 1),(R Z1445 u91 91),Z2513,Z3975⟩,⟨Z657,Z1781,(R Z2802 u114 114),Z4065⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),(R u63 Z3135 63),Z917⟩⟩,⟨⟨(R u1 Z212 1),Z1247,Z2247,Z3904⟩,⟨Z498,Z1502,Z2624,Z3995⟩,⟨Z724,(R u98 Z1836 98),(R Z2884 u184 184),Z4099⟩,⟨(R u82 Z1010 82),Z2041,(R u63 Z3239 63),(R u82 Z1010 82)⟩⟩,⟨⟨Z288,(R u82 Z1319 82),(R u110 Z2307 110),Z3928⟩,⟨(R Z559 u91 91),(R u127 (R u95 Z1583 95) 127),Z2690,(R Z4019 u23 23)⟩,⟨(R u48 Z787 48),Z1886,(R (R Z2938 u59 59) u185 185),Z4125⟩,⟨Z1072,Z2091,Z3418,Z1072⟩⟩,⟨⟨Z343,Z1399,(R u63 Z2394 63),Z3950⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2745,(R Z4040 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),(R u126 Z3003 126),Z4159⟩,⟨(R u95 Z1157 95),(R u98 Z2145 98),Z3633,(R u95 Z1157 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1169 95),(R u98 Z2157 98),Z3661⟩,⟨Z352,Z1413,(R u63 Z2402 63),Z3958⟩,⟨Z625,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),(R Z4048 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,(R (R Z3092 u59 59) u188 188),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1225,(R (R Z2221 u111 111) u123 123),Z3854⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u157 157),(R u34 (R u18 Z2551 18) 34),(R Z3981 u23 23)⟩,⟨Z666,Z1792,(R u63 Z2820 63),Z4073⟩,⟨(R Z967 u91 91),Z2011,(R u63 Z3140 63),(R Z967 u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1267,Z2259,Z3914⟩,⟨Z522,Z1534,(R (R Z2645 u119 119) u123 123),Z4006⟩,⟨(R Z772 u111 111),(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),Z4109⟩,⟨Z1032,Z2056,(R u63 Z3271 63),Z1032⟩⟩,⟨⟨Z318,(R u82 Z1331 82),(R u110 Z2362 110),Z3936⟩,⟨Z597,(R u127 (R u95 Z1599 95) 127),(R Z2696 u114 114),(R Z4026 u23 23)⟩,⟨(R u48 Z793 48),(R Z1899 u97 97),(R (R Z2960 u123 123) u125 125),Z4131⟩,⟨(R u18 Z1089 18),Z2102,Z3495,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,Z2170,Z3730⟩,⟨Z400,Z1437,(R (R u48 (R Z2458 u46 46) 48) u176 176),(R Z3964 u91 91)⟩,⟨Z645,Z1763,(R u126 Z2781 126),Z4054⟩,⟨(R u82 Z901 82),(R Z1979 u167 167),Z3111,(R u82 Z901 82)⟩⟩,⟨⟨Z172,Z1229,(R u48 Z2228 48),Z3895⟩,⟨Z455,(R u95 Z1475 95),Z2594,Z3986⟩,⟨(R (R Z695 u46 46) u142 142),Z1799,Z2865,Z4077⟩,⟨(R u18 Z983 18),(R u48 Z2020 48),(R u126 (R u110 Z3222 110) 126),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1282 u91 91),(R Z2271 u112 112),Z3919⟩,⟨Z532,(R u126 Z1539 126),Z2670,Z4010⟩,⟨Z780,Z1866,(R Z2911 u128 128),Z4114⟩,⟨Z1057,Z2064,Z3317,Z1057⟩⟩,⟨⟨Z332,Z1349,(R u126 (R u110 Z2374 110) 126),Z3942⟩,⟨Z611,(R (R Z1629 u31 31) u160 160),Z2705,(R Z4031 u23 23)⟩,⟨Z805,(R u34 Z1906 34),(R Z2990 u62 62),Z4147⟩,⟨(R u82 Z1113 82),(R Z2112 u97 97),Z3521,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1202,(R (R Z2196 u59 59) u171 171),Z3794⟩,⟨Z404,(R Z1441 u91 91),Z2488,Z3969⟩,⟨Z651,Z1778,(R u126 Z2788 126),Z4061⟩,⟨(R u82 Z907 82),Z1985,(R (R Z3120 u123 123) u128 128),(R u82 Z907 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1234,(R u48 Z2235 48),(R Z3901 u91 91)⟩,⟨Z486,(R Z1498 u125 125),(R (R Z2616 u59 59) u179 179),Z3991⟩,⟨(R u110 Z716 110),(R u98 Z1827 98),Z2878,Z4091⟩,⟨(R u82 Z1007 82),(R u48 Z2031 48),(R u63 Z3234 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z275,(R u18 Z1297 18),(R (R Z2299 u46 46) u173 173),Z3924⟩,⟨Z547,(R u126 Z1545 126),Z2681,Z4014⟩,⟨(R u48 Z784 48),Z1880,(R (R Z2933 u59 59) u185 185),Z4120⟩,⟨Z1069,Z2077,Z3327,Z1069⟩⟩,⟨⟨Z336,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u63 (R u48 Z2388 48) 63),Z3946⟩,⟨Z615,(R Z1658 u128 128),Z2732,(R Z4036 u91 91)⟩,⟨Z817,(R u98 Z1937 98),Z2995,Z4155⟩,⟨(R u82 Z1120 82),(R u34 Z2131 34),Z3559,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1218,Z2211,Z3823⟩,⟨(R u65 Z440 65),Z1447,Z2525,Z3976⟩,⟨Z659,Z1782,(R u63 Z2808 63),Z4067⟩,⟨(R Z940 u23 23),(R Z2006 u111 111),(R u63 Z3136 63),(R Z940 u23 23)⟩⟩,⟨⟨(R u1 Z213 1),Z1248,Z2252,Z3906⟩,⟨(R Z510 u66 66),Z1503,Z2630,Z3996⟩,⟨(R u95 Z753 95),(R u98 Z1837 98),Z2897,Z4103⟩,⟨(R u82 Z1011 82),Z2043,(R u63 Z3244 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),(R u110 Z2311 110),Z3929⟩,⟨(R Z564 u91 91),(R u127 (R u95 Z1588 95) 127),Z2691,(R Z4020 u23 23)⟩,⟨Z789,Z1892,Z2946,Z4127⟩,⟨Z1074,Z2093,Z3488,Z1074⟩⟩,⟨⟨Z344,Z1400,(R u63 Z2396 63),Z3951⟩,⟨Z619,(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),(R Z4044 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),(R u126 Z3004 126),Z4160⟩,⟨Z1158,(R u110 (R u98 Z2148 98) 110),Z3635,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u95 Z1172 95),(R u110 (R u98 Z2160 98) 110),Z3670⟩,⟨Z382,Z1432,(R u48 Z2453 48),Z3959⟩,⟨Z628,(R u98 Z1739 98),Z2753,Z4050⟩,⟨(R u82 (R u65 Z864 65) 82),Z1961,(R (R Z3093 u59 59) u188 188),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1226,(R (R Z2222 u111 111) u123 123),Z3866⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u157 157),(R u34 (R u18 Z2557 18) 34),(R Z3982 u23 23)⟩,⟨Z670,(R Z1794 u97 97),(R u63 Z2823 63),Z4074⟩,⟨(R Z969 u91 91),(R u48 Z2016 48),(R Z3149 u62 62),(R Z969 u91 91)⟩⟩,⟨⟨(R u65 Z232 65),Z1268,Z2265,Z3915⟩,⟨Z525,(R u126 Z1535 126),(R (R Z2646 u119 119) u123 123),Z4007⟩,⟨Z777,Z1850,(R (R Z2907 u119 119) u128 128),Z4110⟩,⟨Z1043,(R Z2058 u112 112),(R u63 (R u48 Z3272 48) 63),Z1043⟩⟩,⟨⟨Z328,(R u82 Z1332 82),(R u126 (R u110 Z2363 110) 126),Z3937⟩,⟨Z599,(R u95 (R Z1600 u91 91) 95),(R Z2697 u114 114),(R Z4028 u23 23)⟩,⟨(R u48 Z795 48),(R Z1900 u97 97),(R (R Z2961 u123 123) u125 125),Z4141⟩,⟨(R u82 Z1103 82),Z2103,Z3496,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1197,(R (R Z2191 u59 59) u171 171),Z3756⟩,⟨Z401,Z1438,(R (R u48 (R Z2459 u46 46) 48) u176 176),Z3965⟩,⟨Z646,Z1765,Z2782,Z4055⟩,⟨(R u82 Z902 82),(R Z1982 u167 167),Z3112,(R u82 Z902 82)⟩⟩,⟨⟨Z184,Z1230,(R u48 Z2229 48),Z3896⟩,⟨Z460,Z1478,Z2601,Z3987⟩,⟨Z702,(R u34 Z1801 34),Z2866,Z4079⟩,⟨(R u82 Z997 82),Z2021,(R u126 (R u110 Z3223 110) 126),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1283 u91 91),(R Z2275 u112 112),Z3921⟩,⟨Z539,Z1540,Z2678,Z4011⟩,⟨(R u48 Z781 48),Z1867,Z2912,Z4116⟩,⟨Z1063,Z2065,Z3318,Z1063⟩⟩,⟨⟨Z333,(R (R Z1362 u31 31) u155 155),(R u126 (R u110 Z2375 110) 126),(R Z3943 u23 23)⟩,⟨Z612,(R (R Z1630 u31 31) u160 160),Z2716,(R Z4032 u23 23)⟩,⟨Z808,(R u34 Z1918 34),(R Z2991 u62 62),Z4149⟩,⟨(R u82 Z1114 82),(R Z2115 u97 97),Z3524,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1212,Z2198,Z3810⟩,⟨Z405,(R Z1442 u91 91),Z2499,Z3970⟩,⟨Z652,Z1779,(R u126 Z2793 126),Z4062⟩,⟨(R u82 Z910 82),Z1988,(R (R Z3122 u123 123) u128 128),(R u82 Z910 82)⟩⟩,⟨⟨Z194,Z1235,(R u48 Z2240 48),Z3902⟩,⟨Z489,Z1500,(R (R Z2620 u59 59) u179 179),Z3993⟩,⟨(R u110 Z717 110),(R u98 Z1828 98),(R Z2880 u184 184),Z4093⟩,⟨(R u82 Z1008 82),Z2034,(R u63 Z3235 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z282,(R u18 Z1302 18),(R (R Z2300 u46 46) u173 173),Z3925⟩,⟨Z551,(R u126 Z1546 126),Z2682,(R (R Z4017 u23 23) u91 91)⟩,⟨Z785,Z1881,(R (R Z2934 u59 59) u185 185),Z4121⟩,⟨Z1070,Z2083,Z3328,Z1070⟩⟩,⟨⟨Z341,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u63 (R u48 Z2390 48) 63),Z3947⟩,⟨Z616,(R u34 (R u1 Z1663 1) 34),Z2733,(R Z4038 u91 91)⟩,⟨Z820,(R u98 Z1938 98),(R u126 Z2997 126),Z4156⟩,⟨(R u82 Z1121 82),(R u34 Z2132 34),Z3613,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1222,(R (R Z2217 u111 111) u123 123),Z3847⟩,⟨(R u65 Z441 65),Z1454,(R (R Z2537 u97 97) u114 114),Z3977⟩,⟨Z663,Z1789,(R u63 Z2811 63),Z4068⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),(R u63 Z3137 63),Z950⟩⟩,⟨⟨(R u65 Z221 65),Z1251,Z2253,Z3908⟩,⟨Z512,(R u126 Z1530 126),Z2636,Z3997⟩,⟨(R u95 Z756 95),(R u98 Z1838 98),Z2898,Z4104⟩,⟨(R u82 Z1012 82),Z2044,(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1325 82),Z2320,Z3930⟩,⟨Z565,(R u127 (R u95 Z1589 95) 127),Z2692,(R Z4022 u23 23)⟩,⟨(R u48 Z790 48),Z1893,Z2947,Z4128⟩,⟨Z1076,Z2094,Z3489,Z1076⟩⟩,⟨⟨Z345,Z1401,(R u63 Z2398 63),Z3955⟩,⟨Z620,(R u34 Z1714 34),(R (R Z2748 u119 119) u125 125),(R Z4045 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u110 (R u98 Z1948 98) 110),(R Z3015 u114 114),Z4162⟩,⟨(R u95 Z1160 95),(R u98 Z2151 98),Z3639,(R u95 Z1160 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

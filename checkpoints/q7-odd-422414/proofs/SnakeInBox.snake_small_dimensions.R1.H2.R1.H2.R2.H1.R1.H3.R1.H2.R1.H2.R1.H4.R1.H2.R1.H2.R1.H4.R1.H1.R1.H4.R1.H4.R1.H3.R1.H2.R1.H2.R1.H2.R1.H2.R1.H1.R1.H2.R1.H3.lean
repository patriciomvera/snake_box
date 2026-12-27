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
private def s2253289 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1450145) (lf 132506990543024) (lf 9518817198302440800262)) (node (lf 7674566190327676371080) (lf 1695823) (lf 3195173) (lf 7674566190327676371080)) (node (lf 10537361549) (lf 118211594469526) (lf 16107044894) (lf 10537361549)) (node (lf 7583703081) (lf 495452590436827174) (lf 131956831289446) (lf 7583703081))) (node (node (lf 11208417415) (lf 127008023060679) (lf 16712114419) (lf 11208417415)) (node (lf 86321931657363) (lf 5436465169) (lf 3187075) (lf 86321931657363)) (node (lf 417827) (lf 977398781112287384) (lf 475190) (lf 417827)) (node (lf 98968060313746) (lf 132506789159081) (lf 98968060313746) (lf 98968060313746))) (node (node (lf 11476885643) (lf 15638077641) (lf 136905574121656) (lf 11476885643)) (node (lf 1253401) (lf 133605092925651) (lf 85772107743256) (lf 1253401)) (node (lf 92370185240710) (lf 1679517) (lf 15704342586) (lf 92370185240710)) (node (lf 30239925518358) (lf 129758144315562) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 5301739535) (lf 129207314768011) (lf 1056879) (lf 5301739535)) (node (lf 7969822190145161576584) (lf 1777877) (lf 113260167282716) (lf 7969822190145161576584)) (node (lf 94569476931722) (lf 576512435256164384) (lf 136353267253326) (lf 94569476931722)) (node (lf 549472143847800858) (lf 7449960551) (lf 549472143847800858) (lf 549472143847800858)))) (node (node (node (lf 1204363) (lf 680003) (lf 67627817787443) (lf 1204363)) (node (lf 7674638256168252833928) (lf 4058707078016750108686) (lf 3350935) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 66526426882073) (lf 475171) (lf 6936696433977169445004)) (node (lf 11879653521) (lf 1044962122311188646) (lf 133056611369066) (lf 11879653521))) (node (node (lf 110511187370119) (lf 118211393151111) (lf 16712114389) (lf 110511187370119)) (node (lf 954862087519248530) (lf 114912858316945) (lf 9663922192) (lf 954862087519248530)) (node (lf 1466531) (lf 549490837693218842) (lf 14630469686) (lf 1466531)) (node (lf 12416622771) (lf 1080992019110232232) (lf 12416622771) (lf 12416622771))) (node (node (lf 86321394720907) (lf 15638012041) (lf 8255332459) (lf 86321394720907)) (node (lf 101715094462613) (lf 120410953375891) (lf 113259898847256) (lf 101715094462613)) (node (lf 12416524455) (lf 778319) (lf 13825065027) (lf 12416524455)) (node (lf 66524279136281) (lf 132507057873101) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 113809185431691) (lf 5436448843) (lf 909407) (lf 113809185431691)) (node (lf 50029859676187) (lf 1761367) (lf 128653330300956) (lf 50029859676187)) (node (lf 15906218155) (lf 106994141370980030466244642) (lf 128657222615126) (lf 15906218155)) (node (lf 33539064438813) (lf 909415) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 2617319431) (lf 1745097) (lf 134706483716307) (lf 2617319431)) (node (lf 12013723795) (lf 114363102478534) (lf 3162443) (lf 12013723795)) (node (lf 2214846481) (lf 136903762043093) (lf 14362632278) (lf 2214846481)) (node (lf 1080961228892078224) (lf 66528037642343) (lf 136355683172466) (lf 1080961228892078224))) (node (node (lf 900812294652502150) (lf 1035941177416278150) (lf 66527500640313) (lf 900812294652502150)) (node (lf 47832447000599) (lf 132505178579089) (lf 113259361976336) (lf 47832447000599)) (node (lf 1417379) (lf 14698504347) (lf 16107044918) (lf 1417379)) (node (lf 12685090997) (lf 58830516477995) (lf 12685090997) (lf 12685090997))) (node (node (lf 112710479093899) (lf 99740291179273090748661770) (lf 8255266875) (lf 112710479093899)) (node (lf 119309428007063) (lf 1089988771796639890) (lf 128653061865496) (lf 119309428007063)) (node (lf 15637881001) (lf 6376087583) (lf 16107044931) (lf 15637881001)) (node (lf 136901614280857) (lf 16175177933) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 113259362508934) (lf 15906480331) (lf 1056881) (lf 113259362508934)) (node (lf 50031738740763) (lf 423386199232135190) (lf 442398) (lf 50031738740763)) (node (lf 7449436199) (lf 133056612294818) (lf 126458467762266) (lf 7449436199)) (node (lf 1548461) (lf 4722875450107926216752) (lf 1548461) (lf 1548461)))) (node (node (node (lf 13355786375) (lf 56630687948871) (lf 134156727763122) (lf 13355786375)) (node (lf 14161436819) (lf 113813011087502) (lf 3342691) (lf 14161436819)) (node (lf 88521223381137) (lf 136903762043033) (lf 15704809578) (lf 88521223381137)) (node (lf 32439284424723) (lf 136904835915977) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 13624254603) (lf 14564270279) (lf 576527279736946744) (lf 13624254603)) (node (lf 118207768879251) (lf 1728595) (lf 128652524994576) (lf 118207768879251)) (node (lf 1482925) (lf 1794253) (lf 13825065018) (lf 1482925)) (node (lf 9002857885867424759956) (lf 130307900334283) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 918828891648401546) (lf 129207314784459) (lf 2007229) (lf 918828891648401546)) (node (lf 6789122479188201341064) (lf 14564368595) (lf 10469228572) (lf 6789122479188201341064)) (node (lf 3959791659) (lf 70375053131856) (lf 126457662455886) (lf 3959791659)) (node (lf 136901614182553) (lf 7584211051) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 97316510998665) (lf 14027432077) (lf 3350935) (lf 97316510998665)) (node (lf 119857170497674) (lf 118211661586583) (lf 14362001438) (lf 119857170497674)) (node (lf 60475958411278) (lf 1892455) (lf 136354072559706) (lf 60475958411278)) (node (lf 1548465) (lf 132507057856689) (lf 1548465) (lf 1548465))))) (node (node (node (node (lf 1138823) (lf 103366442483872) (lf 132506722107568) (lf 1138823)) (node (lf 7674638247921714299016) (lf 4058707078566841499718) (lf 3326245) (lf 7674638247921714299016)) (node (lf 103914386137229) (lf 1777753) (lf 16241279006) (lf 103914386137229)) (node (lf 7583703057) (lf 128108608643271) (lf 133056342933606) (lf 7583703057))) (node (node (lf 13355901063) (lf 118210990497927) (lf 136905641320629) (lf 13355901063)) (node (lf 117108257235091) (lf 62127843434513) (lf 3219847) (lf 117108257235091)) (node (lf 811043) (lf 1794139) (lf 548918) (lf 811043)) (node (lf 133052988022946) (lf 136904835670185) (lf 133052988022946) (lf 133052988022946))) (node (node (lf 13624369291) (lf 14027399305) (lf 136905573990584) (lf 13624369291)) (node (lf 3246879176145877778452) (lf 133605361361107) (lf 10200793112) (lf 3246879176145877778452)) (node (lf 126455045701766) (lf 119860996178076) (lf 16107044922) (lf 126455045701766)) (node (lf 1515577) (lf 129207784521898) (lf 1515577) (lf 1515577))) (node (node (lf 2080497675) (lf 981897982156300426) (lf 1056863) (lf 2080497675)) (node (lf 7969822190145161560200) (lf 16443449557) (lf 117658213859356) (lf 7969822190145161560200)) (node (lf 11879686315) (lf 70374650413088) (lf 119861129461846) (lf 11879686315)) (node (lf 549471593488007194) (lf 7449960527) (lf 549471593488007194) (lf 549471593488007194)))) (node (node (node (lf 1335435) (lf 811075) (lf 64329148424243) (lf 1335435)) (node (lf 3422724115) (lf 114912858300559) (lf 3178821) (lf 3422724115)) (node (lf 1318945) (lf 8120901717) (lf 1335354) (lf 1318945)) (node (lf 16174686377) (lf 127558852591782) (lf 136355146301546) (lf 16174686377))) (node (node (lf 92919001391241) (lf 127007486173319) (lf 16712114357) (lf 92919001391241)) (node (lf 1237015) (lf 132505178595529) (lf 10939924496) (lf 1237015)) (node (lf 1859747) (lf 4501428942383386017818) (lf 827446) (lf 1859747)) (node (lf 12685058227) (lf 1117020816129196200) (lf 12685058227) (lf 12685058227))) (node (node (lf 95117487743115) (lf 8560262142083443769480) (lf 8255332443) (lf 95117487743115)) (node (lf 119307280507029) (lf 133605092909203) (lf 117657945423896) (lf 119307280507029)) (node (lf 15637749927) (lf 778271) (lf 14362001475) (lf 15637749927)) (node (lf 11511308765289616048152) (lf 132507057873069) (lf 11511308765289616048152) (lf 11511308765289616048152))) (node (node (lf 113809185431687) (lf 7315497035) (lf 70376932360286) (lf 113809185431687)) (node (lf 50029725442067) (lf 423386749323591750) (lf 131951865233436) (lf 50029725442067)) (node (lf 11879686285) (lf 133606435250403) (lf 131955757547606) (lf 11879686285)) (node (lf 12685058205) (lf 909391) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 9597689991) (lf 1745101) (lf 134706483716275) (lf 9597689991)) (node (lf 14161207443) (lf 936862535504150670) (lf 3162451) (lf 14161207443)) (node (lf 2214830105) (lf 119311441764505) (lf 14631067738) (lf 2214830105)) (node (lf 1466419) (lf 136905372803303) (lf 1466419) (lf 1466419))) (node (node (lf 1138699) (lf 1035945575462789254) (lf 576527280542384216) (lf 1138699)) (node (lf 30238650327059) (lf 132505178546321) (lf 117657408552976) (lf 30238650327059)) (node (lf 1482915) (lf 120410617757850) (lf 16241279030) (lf 1482915)) (node (lf 16443187381) (lf 4501501009324950700074) (lf 16443187381) (lf 16443187381))) (node (node (lf 95118293082253) (lf 120410416455883) (lf 8255135803) (lf 95118293082253)) (node (lf 101715094446217) (lf 1089990970819895442) (lf 131951596797976) (lf 101715094446217)) (node (lf 15637749897) (lf 6376054863) (lf 117661569302606) (lf 15637749897)) (node (lf 12416524441) (lf 16175177901) (lf 12416524441) (lf 12416524441))) (node (node (lf 113259295359110) (lf 13758980237) (lf 3162371) (lf 113259295359110)) (node (lf 120407060603027) (lf 119311441748167) (lf 475166) (lf 120407060603027)) (node (lf 60476361097254) (lf 827491) (lf 128657491050586) (lf 60476361097254)) (node (lf 1548445) (lf 4722875450107926020144) (lf 1548445) (lf 1548445)))) (node (node (node (lf 10134610055) (lf 98530627489893313900199942) (lf 133605831098546) (lf 10134610055)) (node (lf 15944596496403) (lf 1712209) (lf 3285391) (lf 15944596496403)) (node (lf 10805813401) (lf 136903762026649) (lf 16107462768) (lf 10805813401)) (node (lf 63225878470707) (lf 136904835915945) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 10403045515) (lf 15638012103) (lf 136905641238745) (lf 10403045515)) (node (lf 118207768879239) (lf 63228026216531) (lf 131951059927056) (lf 118207768879239)) (node (lf 98967590600866) (lf 14698520733) (lf 14362001466) (lf 98967590600866)) (node (lf 30790016974886) (lf 130307900137643) (lf 30790016974886) (lf 30790016974886))) (node (node (lf 918828892453707914) (lf 129207314800843) (lf 1941693) (lf 918828892453707914)) (node (lf 7969714099905612644488) (lf 1745107) (lf 10940022812) (lf 7969714099905612644488)) (node (lf 3959775243) (lf 51682952740896) (lf 128656685744206) (lf 3959775243)) (node (lf 67623924949035) (lf 7584211047) (lf 67623924949035) (lf 67623924949035))) (node (node (lf 114910844559501) (lf 1941709) (lf 3178773) (lf 114910844559501)) (node (lf 270233571774644244) (lf 118761685926086) (lf 14630469662) (lf 270233571774644244)) (node (lf 1450033) (lf 495453140528414790) (lf 15704342629) (lf 1450033)) (node (lf 1548449) (lf 132506789224625) (lf 1548449) (lf 1548449))))) (node (node (node (node (lf 1204359) (lf 581699) (lf 1085497268139327664) (lf 1204359)) (node (lf 7674638256168252850316) (lf 4058707078566841499662) (lf 3162419) (lf 7674638256168252850316)) (node (lf 10537312397) (lf 8120901719) (lf 16643981342) (lf 10537312397)) (node (lf 11879686289) (lf 127558852821190) (lf 136354877866086) (lf 11879686289))) (node (node (lf 13356032135) (lf 127007083520135) (lf 16443662549) (lf 13356032135)) (node (lf 99516339658901) (lf 7583965201) (lf 83572547584016) (lf 99516339658901)) (node (lf 1368227) (lf 67626072694859) (lf 13825065014) (lf 1368227)) (node (lf 133052920774802) (lf 1117024664621465800) (lf 133052920774802) (lf 133052920774802))) (node (node (lf 13624500363) (lf 15638143177) (lf 1121530463204868280) (lf 13624500363)) (node (lf 3246879176145877778440) (lf 133604958691475) (lf 10200989720) (lf 3246879176145877778440)) (node (lf 3825541159) (lf 778331) (lf 16241279034) (lf 3825541159)) (node (lf 66524279136309) (lf 1941613) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 2080497671) (lf 1053962173263995018) (lf 1007727) (lf 2080497671)) (node (lf 1269787) (lf 2007253) (lf 119857237147676) (lf 1269787)) (node (lf 12684992683) (lf 1859683) (lf 14362124374) (lf 12684992683)) (node (lf 1548349) (lf 909419) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1335443) (lf 11953940565911115726914) (lf 549502933931933746) (lf 1335443)) (node (lf 10134659219) (lf 114912858267791) (lf 3195205) (lf 10134659219)) (node (lf 2214846493) (lf 8120901705) (lf 13825761358) (lf 2214846493)) (node (lf 132503030800529) (lf 127008761233574) (lf 133057014022256) (lf 132503030800529))) (node (node (lf 110511187435657) (lf 127008023044231) (lf 136905641074869) (lf 110511187435657)) (node (lf 30238650343447) (lf 114912858284177) (lf 9664118800) (lf 30238650343447)) (node (lf 10773348927599370633250) (lf 14698569931) (lf 15435874358) (lf 10773348927599370633250)) (node (lf 12148170901) (lf 1117024664621220008) (lf 12148170901) (lf 12148170901))) (node (node (lf 112709673787531) (lf 1663051) (lf 8255332411) (lf 112709673787531)) (node (lf 101715094462601) (lf 133605361344659) (lf 119856968712216) (lf 101715094462601)) (node (lf 12416589993) (lf 6376087639) (lf 15435874371) (lf 12416589993)) (node (lf 12416622745) (lf 15906726093) (lf 12416622745) (lf 12416622745))) (node (node (lf 79174434898054) (lf 14027432139) (lf 8658034801) (lf 79174434898054)) (node (lf 50031738724379) (lf 423386749323591702) (lf 133051376877596) (lf 50031738724379)) (node (lf 15906250925) (lf 128658297348258) (lf 133055269191766) (lf 15906250925)) (node (lf 1548469) (lf 1974385) (lf 1548469) (lf 1548469)))) (node (node (node (lf 10134560903) (lf 14228750536) (lf 134156727894226) (lf 10134560903)) (node (lf 12013756563) (lf 114363102478478) (lf 3318163) (lf 12013756563)) (node (lf 2214830097) (lf 136903762043081) (lf 15436374118) (lf 2214830097)) (node (lf 32439284441139) (lf 132506789404873) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 9597722763) (lf 7047028807) (lf 576527280542384184) (lf 9597722763)) (node (lf 30238650327047) (lf 1080978823360118984) (lf 119856431841296) (lf 30238650327047)) (node (lf 1417385) (lf 1794261) (lf 16643981366) (lf 1417385)) (node (lf 12685058197) (lf 4501501009324950503466) (lf 12685058197) (lf 12685058197))) (node (node (lf 112710479126669) (lf 129206509478091) (lf 2007277) (lf 112710479126669)) (node (lf 119309428007061) (lf 7852433491) (lf 133051108442136) (lf 119309428007061)) (node (lf 8560118009301034123400) (lf 6376054815) (lf 119860592590926) (lf 8560118009301034123400)) (node (lf 16711622825) (lf 15906480301) (lf 16711622825) (lf 16711622825))) (node (node (lf 97316511015053) (lf 1712333) (lf 3187075) (lf 97316511015053)) (node (lf 120407060603019) (lf 119311441748119) (lf 548894) (lf 120407060603019)) (node (lf 60476361097230) (lf 860261) (lf 131956025983066) (lf 60476361097230)) (node (lf 12684992669) (lf 4722875450107657584688) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 11208351879) (lf 118211393167559) (lf 2007157) (lf 11208351879)) (node (lf 46731190542357) (lf 5436465225) (lf 3277173) (lf 46731190542357)) (node (lf 10805813393) (lf 136903761928345) (lf 16241680498) (lf 10805813393)) (node (lf 92487031319405306755432466) (lf 136905372803273) (lf 92487031319405306755432466) (lf 92487031319405306755432466))) (node (node (lf 11476787339) (lf 13490512009) (lf 136905641238713) (lf 11476787339)) (node (lf 83573018345606) (lf 102158438002440724053245970) (lf 133050571571216) (lf 83573018345606)) (node (lf 1368103) (lf 1794205) (lf 14630469690) (lf 1368103)) (node (lf 30790016974870) (lf 129758144512202) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 1171471) (lf 120410416439435) (lf 16376496316) (lf 1171471)) (node (lf 7969822190145161576596) (lf 16443416787) (lf 10469425180) (lf 7969822190145161576596)) (node (lf 7181131819) (lf 70375053131808) (lf 131955220676686) (lf 7181131819)) (node (lf 549472143847866410) (lf 7584211023) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 114910844559497) (lf 1679501) (lf 3293461) (lf 114910844559497)) (node (lf 86322065875085) (lf 118761685926038) (lf 15435874334) (lf 86322065875085)) (node (lf 3288702993) (lf 495453140528414758) (lf 16107044965) (lf 3288702993)) (node (lf 1515697) (lf 132506990739664) (lf 1515697) (lf 1515697))))) (node (node (node (node (lf 1335431) (lf 614467) (lf 1990771) (lf 1335431)) (node (lf 7674638256168252850312) (lf 4058707078566841466894) (lf 3211577) (lf 7674638256168252850312)) (node (lf 12684861589) (lf 5973401625) (lf 1335350) (lf 12684861589)) (node (lf 16174686381) (lf 127558852821158) (lf 131957099724906) (lf 16174686381))) (node (node (lf 84122371432583) (lf 127008023109831) (lf 16443662517) (lf 84122371432583)) (node (lf 117108525703317) (lf 132505178595533) (lf 85771570872336) (lf 117108525703317)) (node (lf 1400995) (lf 549490837693284378) (lf 14362001462) (lf 1400995)) (node (lf 7852171315) (lf 1117024664621465768) (lf 7852171315) (lf 7852171315))) (node (node (lf 7453250302387237781643) (lf 14564270217) (lf 136904768684216) (lf 7453250302387237781643)) (node (lf 84122774184073) (lf 133605361377491) (lf 10201022488) (lf 84122774184073)) (node (lf 11879653543) (lf 778327) (lf 16643981370) (lf 11879653543)) (node (lf 66524279136297) (lf 16175177963) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 5301854223) (lf 1679437) (lf 1007711) (lf 5301854223)) (node (lf 32437673631771) (lf 1745045) (lf 126454307012636) (lf 32437673631771)) (node (lf 11611234445) (lf 63229100089443) (lf 126458199326806) (lf 11611234445)) (node (lf 33539064504349) (lf 7449927759) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 89070240874630) (lf 1679561) (lf 549502383035138098) (lf 89070240874630)) (node (lf 10403111059) (lf 113813078204559) (lf 3211591) (lf 10403111059)) (node (lf 2214846489) (lf 8120901657) (lf 14362001443) (lf 2214846489)) (node (lf 16174686353) (lf 1908841) (lf 136355548954736) (lf 16174686353))) (node (node (lf 900812294115631238) (lf 963883583378350214) (lf 1117027414004367540) (lf 900812294115631238)) (node (lf 47830836387863) (lf 132505178595473) (lf 9664151568) (lf 47830836387863)) (node (lf 1384611) (lf 14698569883) (lf 15704342582) (lf 1384611)) (node (lf 16443154611) (lf 1925227) (lf 16443154611) (lf 16443154611))) (node (node (lf 95118293049483) (lf 58829979639883) (lf 8255266907) (lf 95118293049483)) (node (lf 119307280507017) (lf 981902380739747986) (lf 126454038577176) (lf 119307280507017)) (node (lf 15637815465) (lf 6376087631) (lf 15704342595) (lf 15637815465)) (node (lf 16711622837) (lf 15906726061) (lf 16711622837) (lf 16711622837))) (node (node (lf 113259362508938) (lf 1679563) (lf 1056889) (lf 113259362508938)) (node (lf 50029859659787) (lf 423386749323493398) (lf 1335326) (lf 50029859659787)) (node (lf 8707709976289488486540) (lf 133056343859362) (lf 136353804124246) (lf 8707709976289488486540)) (node (lf 12684992669) (lf 4722875450107926216784) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 11208302727) (lf 1630279) (lf 134156727894194) (lf 11208302727)) (node (lf 14161240211) (lf 114363102445710) (lf 3260771) (lf 14161240211)) (node (lf 2214797329) (lf 119311441666201) (lf 15704342563) (lf 2214797329)) (node (lf 63225878454323) (lf 132506789404841) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 11476770955) (lf 14027399367) (lf 576527280542253112) (lf 11476770955)) (node (lf 47832447049751) (lf 1080978823225868432) (lf 126453501706256) (lf 47832447049751)) (node (lf 1482921) (lf 14698586269) (lf 548922) (lf 1482921)) (node (lf 16443154581) (lf 4501501008774590709802) (lf 16443154581) (lf 16443154581))) (node (node (lf 112711552868493) (lf 113813212455051) (lf 16443613373) (lf 112711552868493)) (node (lf 119309428007049) (lf 7852433429) (lf 136349643374616) (lf 119309428007049)) (node (lf 1400875) (lf 6375989279) (lf 13825253454) (lf 1400875)) (node (lf 16711622809) (lf 1080994218401956012) (lf 16711622809) (lf 16711622809))) (node (node (lf 97316511015049) (lf 15906513101) (lf 3326211) (lf 97316511015049)) (node (lf 85772310036618) (lf 119311441649815) (lf 13825064990) (lf 85772310036618)) (node (lf 60476361064462) (lf 958565) (lf 133055537627226) (lf 60476361064462)) (node (lf 1548473) (lf 132507057856721) (lf 1548473) (lf 1548473)))) (node (node (node (lf 13355835527) (lf 127007486189767) (lf 13724904574675183108148) (lf 13355835527)) (node (lf 10182981059645553156114) (lf 7583965263) (lf 3309941) (lf 10182981059645553156114)) (node (lf 10805780625) (lf 1117012018962530504) (lf 16644333688) (lf 10805780625)) (node (lf 133602810945683) (lf 136905372803241) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 13624270987) (lf 14564335817) (lf 136905574121688) (lf 13624270987)) (node (lf 117657878806662) (lf 120410953392339) (lf 136349106503696) (lf 117657878806662)) (node (lf 6912663591) (lf 1745053) (lf 15435874362) (lf 6912663591)) (node (lf 30790016876566) (lf 129758144512170) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 2080514063) (lf 129206509461643) (lf 1056891) (lf 2080514063)) (node (lf 7969822186296669536392) (lf 14295916693) (lf 10469457948) (lf 7969822186296669536392)) (node (lf 129204227498123) (lf 70375053066272) (lf 133054732320846) (lf 129204227498123)) (node (lf 549472143847866394) (lf 925807) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 6493974569610265067656) (lf 15906480269) (lf 3178789) (lf 6493974569610265067656)) (node (lf 103914386186389) (lf 118761685827734) (lf 15704342558) (lf 103914386186389)) (node (lf 7583703085) (lf 495453140528185382) (lf 128658296356966) (lf 7583703085)) (node (lf 1515681) (lf 132506990739632) (lf 1515681) (lf 1515681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa0a2c9c2c705f5 0xa0e14f83dd0692 0x16561ed83dd0ab1 0xa522cbc23f0429) (w 0x16022ccc299046e 0x5d22cdc3e907be 0x4fc1c0459d80be 0x163c18784d28b3f)) (q (w 0x168e01e806c8b43 0xe122d2c2a90529 0xc5c10a45a786d6 0x16ae1a583608b53) (w 0x12a22d6c45308d5 0xeb22d7c501054a 0x6c14b45b18296 0x16d613685968b67))) (q (q (w 0xab410a45b7852e 0x95c10a45b98552 0x16f609f81728b77 0x14f22dfc0bb05fd) (w 0x16022e0c44f08a2 0x158a2e1c3d907c2 0xa622e2c345068e 0xd2c27d45b78b6e)) (q (w 0x5740ba45c7868a 0x128424245c989e6 0x8dc11f82fe890b 0x17361c8837e8b97) (w 0x6822e7c3910871 0xf1c1fe45d18352 0x16d616c85b48ba7 0x10fa2eac4210831)))) (q (q (q (w 0xd2c1af45d7873a 0x3cc07a800e8bb3 0x3a2edc50b0a7a 0x142c00745138a26) (w 0x177611382908a17 0x7022d4c3130b51 0x23c05f45df8336 0x141e283800e8bc3)) (q (w 0x14d22f1c3390429 0x12022f2c527060a 0x120609684870946 0x832243c5110275) (w 0xf7427b45118916 0x11e424145e78a02 0x10842214479825a 0x17a61e883fc8907))) (q (q (w 0xefa2f5c421082d 0x87414b45ed86d6 0x17c615d83268bdf 0x14122f9c421087d) (w 0xf4420045f588de 0x17e623785348bef 0x6d417381070151 0xa4401f806c820f)) (q (w 0x114c2b941b5852e 0x13fa2e0c5c10a82 0x13da2fdc50107b2 0x13fa2fec4fd07ce) (w 0x3a2ffc4f707c6 0xd2c27c450d8a1a 0xd2c27e4601868e 0x140c1b384fe8c07))))) (q (q (q (q (w 0x181e1a584ee8c0b 0x100a304c46f0b09 0x161a305c1470296 0x163a306c3e107b6) (w 0x100a307c47108de 0x161a308c23f048a 0xdc2309c3df07ca 0xada30ac0430782)) (q (w 0x77a30bc2110426 0xf403f46198336 0x4fc2b8461b806e 0xc3c21b461d8a52) (w 0x18860cd840c8c3f 0x188e152818307e5 0x5e2312c29b052d 0x11ca313c46902ba))) (q (q (w 0x4b4000847f0942 0x11fe03b80d8825b 0x2314c247005d 0x8ca239c47508e6) (w 0x72430f4475846e 0x18ae01182968c3f 0xa52316c19b03b9 0x6fa23ac29908ea)) (q (w 0x5742a3462f827a 0x18ce09f81be8c63 0x5e231ac2ab0429 0x4ac1b74637827e) (w 0x18e612d829886df 0x18ee01e803f0785 0x103231ec3c7077d 0x190622e863f883a)))) (q (q (q (w 0x190e1a4834b09ed 0x6ea322c5c704b6 0xd2c27846478336 0x192e0cd840e8c93) (w 0x3a2f1c3350bc5 0x4fc0bb46078c0e 0x193e05681bc8c9b 0x66c0de46518392)) (q (w 0x189e09f86268ca7 0x13fa32ac21d0bc5 0xe541fe46578696 0x196e15283628cb3) (w 0x124a32ec17b0805 0x1242245c48b0942 0x96c19944918942 0x128610f82968927))) (q (q (w 0xcca32fc21d05fd 0x89c14c4661858e 0x199601d82948cc7 0xa42333c2e10429) (w 0x8e417e4669843a 0xbfa336c2310cd7 0x53c1d545b58b6a 0x992337c3fd0802)) (q (w 0xcc613780430662 0xc0417e82390ccd 0x110c0a883a88ce3 0xb6c17d4673887e) (w 0x6540cc812c8ceb 0x4be097800e825b 0x70233bc18302ed 0x8e41174679827e)))))) (q (q (q (q (q (w 0x19f616382fc8cf7 0x10522dfc5a90b7d 0x1a06161867f85ca 0xd72341c25b0521) (w 0x119c22f8685860e 0xe8c18a843e8d0f 0x10fc0a884428d13 0x19ae33583008d17)) (q (w 0xbb2346c05f0959 0x9bc199468f88ce 0x1a4e22985f08d23 0x1a5612082370715) (w 0xffa34bc36b0829 0xa7c14246998316 0x8f4018428587ba 0x3c4194469b8032))) (q (q (w 0x21400980308d3b 0x89c18040318112 0xa5c00e81b48d3f 0x199602186648d43) (w 0xef2351c3eb08d5 0x1a9e12a86a5879a 0xbba354c29f07dd 0x86417746ab816e)) (q (w 0x1abe01380d88d5b 0xd72358c39106f5 0x8c17e46b3821e 0x7c14846b585f6) (w 0x8c417d46b7852a 0x1adc11942318d6a 0xc0c1ac46b98522 0x1af6181835c8d77)))) (q (q (q (w 0xc9a35fc3cd0429 0x11c435446c181e2 0x1b0e086835e8d53 0xfba362c27b0429) (w 0xc2417542a38546 0xe1c012822e8613 0x16c41c643ef870a 0xe4c21f45b1870a)) (q (w 0x1b2608686bc8d8f 0xd72365c0f103c5 0x95435c46cd821a 0xe4423684328d9f) (w 0x122e245820c8867 0x1a720dec0b70379 0x8641bd469d88a6 0x114c076832886f7))) (q (q (w 0xef402282628da3 0x89c17d46d3877e 0x1b5e1c983fc8dab 0x5021b6c12b06d9) (w 0x4940a14141824a 0xdc609583708287 0x6920b0c12702c1 0x4a40d141a58252)) (q (w 0x68609481a08347 0x107a2e8c1290ba1 0x81c128437786ee 0x676090819c84a3) (w 0x86a15ec2090579 0x48c1b4421b840a 0x107e237861e86d3 0xbba30ac12b0c29))))) (q (q (q (q (w 0xd1419342ef868e 0x187e238865a868f 0x832000c4770001 0x125a106c4a3091a) (w 0x125423e44778936 0x6244800088fb 0x3a092c125001d 0x4ac00741338266)) (q (w 0x49e093800e8257 0x3a094c129001d 0x13bc00741318262 0x123628a800e8913) (w 0x3a24ac51d001d 0x136c00744978a36 0x128e28f800e8937 0x3a26dc519001d))) (q (q (w 0x1c09d400f8956 0x2e005813a800f 0xda2006c00d0275 0xa1209dc3730416) (w 0xd4434e42858692 0xdce020861486d3 0x1a4a255c3550d55 0x1c09444ef869a)) (q (w 0x113c23545158016 0xb3c04c84168a33 0x14761e8866e8a37 0x19fa28fc4210829) (w 0xb7420d461585b6 0xf8c28c42dd882e 0x196e01f82648a33 0x1b52349c2970522)))) (q (q (q (w 0x1a841c5469d8582 0x1aae1ee846a8d43 0x1b4a36cc01d0249 0x85c31c46db878e) (w 0x1b7e226846a8dbb 0xaf2370c01f0601 0xd0410a42bd8916 0xd94207448b867e)) (q (w 0xbec04982d28dc7 0x1b9e11086e585fe 0x884374c3950709 0x1bb61b2840c8dd7) (w 0xff2377c22105fd 0xffa378c23b046e 0x100a379c4010482 0xdac1de46f5831e))) (q (q (w 0x109416084148def 0x1bee21384168df3 0x1bf61e482590779 0xbfa37fc1eb0015) (w 0x51c0a04701842e 0x1c1611085e28e07 0x1c1e1c6823b070d 0x1052384c29f06c1)) (q (w 0x9bc369470b88aa 0xbea386c36b0dee 0x9142e9470f8de2 0xf1c3878711847e) (w 0x1b4c208845c8e1f 0x98c00482ce8e27 0x1c5e11b86e48e2b 0xdba373c2110dcd))))))) (q (q (q (q (q (q (w 0x2340544719872a 0x852046c0e101c6 0xd7a054c33b066e 0x940a04337853e) (w 0xef2012c387070a 0xc4410a471b8792 0xe641c24311862a 0xc7418d82148e3b)) (q (w 0xb8413a85968e3f 0x1c860eb84468b2f 0x111a352c2590d49 0xf1c1cf83ff029a) (w 0x1c9613a82148e47 0x1172393c05300fd 0x146c20a472987a6 0x1cae11383848a37))) (q (q (w 0x1ae2175c2bb05d5 0x178a396c2910472 0x5a40b0472f863a 0x10b621684428e63) (w 0x16ce11485b305fd 0x1cce10884290ce5 0x946288849104a1 0xa52248c3cf08b9)) (q (w 0x97c1e18511807a 0x1cde32a82908e6b 0x50238dc2550e35 0x8342474739803a) (w 0x123e1088342841b 0xa4239dc26f0ccd 0x97c14a473d8476 0x169612a85a48e7f)))) (q (q (q (w 0x18d23a0c2550521 0xaac3344635854e 0x1b3e10786ce8cd3 0xa5a3a1c7110ccd) (w 0x196e11385dd0cb6 0x84e1078213063d 0x1d16107821d0d25 0x1a623a3c1ab0341)) (q (w 0xf1c3794749872e 0x189610b86248e97 0x89c17f80930da9 0xe1412285b08e9b) (w 0x1c7610f871c8e9f 0xbb23a8c2770429 0xb2c17d42ed8576 0x2bc1764753843a))) (q (q (w 0x1d560f58108815f 0xb1c3abc21d05f5 0x8e438886928eb3 0x10ac221475b841e) (w 0x117417282148ebb 0x10ac22e475f84ea 0x13be07684ee8ec3 0x8523b1c42708b9)) (q (w 0x1b5c39645e98bd2 0x754223476584f6 0x1da615585e28ecf 0xdf23b5c16d08b9) (w 0xdac2d8476d86ca 0x8404981248edf 0x1dce1b583c28ee3 0x17da3bac3e508d5))))) (q (q (q (q (w 0x2c28347778562 0xf942974779801a 0x8fc12285d30ef7 0x1dfe1ef85308efb) (w 0x74381477d8efa 0x1de600387788e07 0xa443c0c3eb0a49 0x1e0e3bd874304de)) (q (w 0xb8e17182d90829 0x199c1ee87410a49 0x1df43bd87830a62 0xdac171477b8b2e) (w 0x1e161f4852c8f07 0xa9c1e4838307f9 0x1dec3c2877f0e36 0xc7a3bfc77d0cce))) (q (q (w 0x165c10a827b0dae 0xf64298877d05c2 0x14bc1f0852d044e 0x100236bc77b0efe) (w 0x1b5c3c0477b8792 0x1df613682648daf 0x11c43bfc3df08d5 0x54c12480308f03)) (q (w 0x1a428340318112 0x91410a478580d6 0x23c33285068f0f 0x7340e987788a0f) (w 0xce410f82148f13 0x69c24f83768f17 0x1e3613d83c0893f 0x1a0c1de85cb0ea1)))) (q (q (q (w 0x1e4608a84d88f1f 0x171a3c9c06d0529 0x165c17d47958bc6 0x190c15687948f2f) (w 0x1e660ae83b28f2b 0x1e5432187370b8d 0x1ac14b47378c02 0x195414b479b8452)) (q (w 0x171c30086430f2a 0x178c0c786108f3b 0xb243ce828f05f6 0x1e54300879b0c0e) (w 0x190c2e3873704ba 0x1d3c1b283b68f3b 0x1e7c31386028f3f 0xa5c02e84f302ba))) (q (q (w 0x9343ca846708d2 0xc443ce86450cae 0x1cdc129860105f6 0x87432485c70c86) (w 0x181a233c6010c86 0x180423382c90f36 0x190c2e3825d0f2a 0x119e2e385e30e6e)) (q (w 0x180e12e85970521 0xa421b1c30306c5 0x9dc39a46278556 0x8a410e8607042a) (w 0x191432183bd0c02 0x19543cb86828453 0x6c01e86068c93 0xf0c114878f0532)))))) (q (q (q (q (q (w 0xb2416382bf06de 0x190c30086450c92 0x60c2e442298b8e 0xce410a82ab0a02) (w 0x11a4148829900ba 0x195c23384a90c86 0x8a430085c7057e 0x1804321865506f2)) (q (w 0x8a62e3832d0b8e 0x19ac14b801b0369 0x18042f1821d0556 0x8a42e384670c86) (w 0xbec08a83628b93 0x178c19e821d09b2 0x118c2e48501054a 0x12a42e386430c02))) (q (q (w 0x1a8208ac22908ce 0x1b542f18597048a 0x45427e822708ce 0x8a62e386010c86) (w 0xc4410a86eb0e9d 0x89c322825306e2 0xb1c321811509fa 0xd8e2e38601057e)) (q (w 0xd8c231c5970bb9 0x45427e86430c02 0x19dc28043638452 0x85434a8669027a) (w 0x177414c805d0672 0x89c23384a908d2 0xafc321811509fa 0x119e2e386010452)))) (q (q (q (w 0xdc410a87710e0d 0x119c322825304ba 0xb1c15f836305fe 0x13f411385c70452) (w 0x4563008643022a 0x8a617d877105fd 0x452129c62f0719 0x5741db41158696)) (q (w 0xd8e04881288697 0x119e19982db0e49 0x106c20a81af0341 0x171e3be829688d3) (w 0xc022dac5b5052d 0xb1c20d45c98cda 0x10540d7841a8c03 0x68420d4607858e))) (q (q (w 0x199a303c2c70c0e 0x52c0a0462f8d22 0x18ba321c385071a 0xef2322c2fd0cd6) (w 0xe32324c3c30e62 0x85c1c04655844e 0xa5411b84668caf 0x88410a466d8532)) (q (w 0x1cd611386428dd7 0xe0239bc18302e5 0x9ec1a1477d86ca 0x60c257478f88ba) (w 0x814106821a8f2b 0x86e1c7837c841b 0x1a7a15bc275056d 0x16d611386630b6a))))) (q (q (q (q (w 0xb6616c82f30b6d 0xdf2179c13f06fd 0x8521bfc13f06ce 0x8ec17f465f8cbe) (w 0x5740ee4663848a 0x1c0618187008f2f 0x1e7600e801f0719 0xc0417e82210c5d)) (q (w 0x1e7e33183a48c5f 0xeca168c2db05a1 0x8ec11947a186ce 0x1e9611c82328f47) (w 0x26e075809b01f5 0x110a075c3670819 0x1e1c22047a78ba2 0x105404c87a70ba2))) (q (q (w 0x11723c3c421082e 0x1e1a3d4c3cd0e8e 0x2643d487a705c6 0x1e1e2108417082a) (w 0x1e9e1df82710785 0x1ea603080670951 0x1ea427b805f0961 0x1c2623887088f53)) (q (w 0x1aa23d5c0550111 0x90422246a987ba 0x1c24a4445847e 0x1c28547ad8016) (w 0xb4a3d7c00d0016 0x12223d8c32f05b6 0x1ece00680070016 0x8ba217c2e5085d)))) (q (q (q (w 0xdac1c647b58e0e 0x1ee61b583868f6f 0x36a3ddc2db059d 0xf3c1df47bd8052) (w 0xa84152855c8f7f 0x15e02b80888f83 0x1f0e2bc830f0999 0x17223e2c3c707fd)) (q (w 0x108422e47c78596 0x21c13c805a8f93 0x9ec1eb427980fe 0x1f2e1b283b287af) (w 0xf021ebc3d708b9 0xf7c1fa47cd8796 0x5360a683fe87eb 0x1f3e034806b0911))) (q (q (w 0xe1c1c282370c15 0xb406d460b8742 0x5240a382028fa3 0x1f4e1c983fe828f) (w 0x1f561e981870de5 0xf4c3ea81f10ebd 0x111c22a814c8fab 0xff20a6c39f0d16)) (q (w 0x165c0ea844108aa 0x10320a6c39f029a 0x5343d943fd8c0a 0x13f40cd83fc829b) (w 0xdc40a4838709e2 0x10741cf8723088e 0x13cc2108503089a 0xf1c22e41498d16)))))))) (q (q (q (q (q (q (q (w 0x18160e7844287fb 0x5260a487b30856 0x1172391c2bb081d 0xb8410a83d103da) (w 0xe7c1ce843b0f66 0x73c22041498292 0x5260a4814d0856 0x8520a6c1d50881)) (q (w 0xdac3c347d78566 0x1f6e12283ac8fb3 0x1f7612282390b4d 0x1f7e12a83cd0ded) (w 0x1dfe280846d0efd 0x1bdc2798453078e 0x13ec2e2848904be 0x85433f82c3058a))) (q (q (w 0x87c3ec85050fbe 0xb161b582270456 0x1c3233fc04502c1 0x9411d822f0c5e) (w 0x254048867f026a 0xb141b580050132 0xeec386462f8776 0x1a0410a47df858a)) (q (w 0x8943ef82590fc3 0x1141b5862f0912 0x8bc00282ce8c5f 0x8b416584888fbf) (w 0x85412c87de845b 0x1b4c16684888fbf 0x8b43ef820f044a 0x114317841b05ba)))) (q (q (q (w 0x8b6162836b0776 0x1c5416682610911 0x84411082250e16 0x8b43d383bf058a) (w 0x1e9c3f0822586d6 0x8ba1ddc36b045a 0xeec13180030df2 0x8b43d38225042a)) (q (w 0x1be2112c2c506d6 0x89437b86bf06d6 0x37c18484c2845b 0x10540a882b905be) (w 0x1e0c1e38425075a 0x8bc00c80230d7e 0xd3c11684f907de 0x13dc10b836b09f6))) (q (q (w 0x89437b8505058a 0x20c15184a884c7 0x179c1d6846d029e 0x1bf413f82770a02) (w 0x1e7400c8681042a 0x13dc1f7822f071e 0x1bdc1e28505058a 0x8b4131836b044a)) (q (w 0x1ea40bd80828033 0xdc1f5817902e6 0xf0c0ab84f70c76 0xb1411e8237044a) (w 0xdac00c8707027a 0x641b586488033 0x190a00cc7d9044a 0xde00c836b0006))))) (q (q (q (q (w 0x4e40b042258e62 0x14321422d806e 0x1dfc282422f8342 0x105c21082cb0b8a) (w 0x106c16684fb08a6 0xdac11684f3045e 0x1f5420042638032 0x20c39b84a884ff)) (q (w 0x90412484890f3a 0x14041d6826307be 0x8bc20b842104fe 0x8b43d9816302ce) (w 0x4f40ab8037044a 0x169c1b5838d0296 0x7240dd40378032 0x190c01080df0986))) (q (q (w 0x6b4278838d027a 0x109c20b81930352 0xeb43a787b30492 0x1f641e383cf0a0a) (w 0x642d3838d0296 0x661b58037077e 0xa5201bc3990429 0x9041d6422584b6)) (q (w 0xc1418384d6845b 0x15bc18784ca845f 0x8ec118422f845e 0x7ac3d9426385f6) (w 0x61c3d9427f83de 0x73c3d942a38316 0x6428142c583aa 0x114c19e852885bf)))) (q (q (q (w 0x8e439d43098d56 0xc242928297052a 0x1c7c08a85f90a42 0x1ec03c853101c6) (w 0xeee02a818f00ea 0x364040801b0bc1 0xa5218fc31f048e 0x1e6c137850708fe)) (q (w 0xb8418f85970b52 0x80c1dd81090b2e 0x5403e850687df 0x11fa03ec0dd01c6) (w 0x9bc07c8295011e 0xfbc332871f0676 0xeec084807d0b2e 0xc24292407d8406))) (q (q (w 0x1de423880a500fa 0x63c0c281890a62 0x14840fc81fd0402 0xc26088835a80fb) (w 0x14c4292873b0ec9 0xc0c18482a50542 0x45438f8319063a 0x62c0c387788613)) (q (w 0x1f418484ac8677 0xa5203ec11509e2 0x1a34040852504e6 0xcea184c05d00ce) (w 0x11c429883d10ec2 0x45403e84dd0d92 0x1f627881f90e3e 0x14940c4869b052d)))))) (q (q (q (q (q (w 0x174033868d0612 0x1e32184c4f10402 0x55c0ae852f0e76 0x1b5c290817b02ea) (w 0xc2603e8309041e 0x17403385b70a49 0x1c4429843ef89e2 0xd740ae84710a5e)) (q (w 0x85411c83ef02ea 0x1b5c181852105c2 0xe601c805a87df 0x5ec184810f07dd) (w 0x165c03e84c509e2 0xa941fa407d822a 0x11c40bd8309895a 0xcea1f7c1850a62))) (q (q (w 0x1f43ae447f8856 0xfbc3bc44cb83fa 0x53c23f84cb07df 0x1f42218447071e) (w 0xcec1f7407d83fa 0xfbc0c4830887df 0xc2619d853102f6 0x14bc2f686df0a65)) (q (w 0xfcc0ab815d078a 0x1a3425682a502ea 0x1de21f7c46d07be 0x14b223fc1850312) (w 0x5ec18483ef0722 0x11fc19d853108da 0x13c403e85350a42 0xcee00a802e8613)))) (q (q (q (w 0x13741f7c0a501c5 0xd7c087810d098a 0x132e14d81150486 0x132c24586c309b9) (w 0xc240fe829b0b2e 0x17e410084f1022a 0x63c25644cb80fa 0xcdc15085310b8b)) (q (w 0x1dd412845e186be 0x2e409980330bc2 0xae413482fd0d6a 0xc2c26283270652) (w 0xd7c18785e5061a 0x14ac291845306ba 0x45418485350a42 0x14a2019c07d0bf2))) (q (q (w 0x45435e80330bc6 0x1e12019c07d0bf2 0xbec17f81b50126 0x149410e85b3052e) (w 0xd742f083030bca 0x132c03e85f9022a 0x2a2019c03304a3 0x39c29484dd04a2)) (q (w 0x13c4290803301e2 0xfbc18b831e8067 0x9460528211005a 0x94405485ad0a51) (w 0x14c41dd83df0212 0x131426e818f014a 0x444087810d095a 0x7f42fc84cb0066))))) (q (q (q (q (w 0xc2403e852103f2 0xce10084f1022a 0x1ec203ec6b70f25 0x3428a4251812e) (w 0xc26204849e84d3 0x1d6a176c34d05d9 0x11c419b430d847e 0xc9e2288798863f)) (q (w 0x1aaa15ec2090579 0xd44057432988e2 0xcde2378360815f 0xd721a8c3530d59) (w 0xc03843bb868a 0xd34175406f80de 0xbae1a4831e80e3 0x1c2218fc3e5064d))) (q (q (w 0xd2419443278692 0xd261a785188653 0x3da1a6c01b0dc1 0x1ac21a7c003000a) (w 0x96c336440987b6 0xe1c38383ac893f 0xefc33f83bc870f 0x160c1c885908997)) (q (w 0x2c00684a28a2b 0x1ed41c644a3800e 0xc12f84748a33 0x14ae12783b488eb) (w 0x4aa217c42f0e51 0x1786003800b001a 0x1cf2092c00d0249 0x1ad22f3c3a90482)))) (q (q (q (w 0xb8422145ed858e 0xf6c27e462f8852 0x1a3610c84f68cff 0x13fa34dc30506b9) (w 0x1782355c5030032 0x536220814d039e 0x34005800709b5 0x3400381268d5b)) (q (w 0x2c003850c8d63 0x4fc29246bd801a 0xb5410646bf8ab2 0x110422b83fe841b) (w 0x111c2cb840285ab 0x1b260c5839f08af 0x1b7e1e8875f0801 0xdfa370c429042a))) (q (q (w 0x18bc10a437f87ca 0xe74370845d07a2 0xfe4220445788ae 0xf942bf462f88ba) (w 0x39c27246e187d2 0x18be31784568e13 0x9218fc367063d 0x3ac24643938726)) (q (w 0x1784019819b0726 0x1ab428581870892 0x1c3d681270c7a 0x10ac2f0800d0016) (w 0x1b24317841d0842 0x1e5a075c457030e 0x18f4356819b089a 0x1eb409387af03ca))))))) (q (q (q (q (q (q (w 0x1c2f082690bd6 0x7b40f8800d0016 0x7b40f8877901d6 0x17c0bb445781d6) (w 0x1b2621084408c5f 0x85230cc44d0c31 0x3c4384470b8562 0x62c1cf82d48e13)) (q (w 0x1172075c0eb08ae 0x93c1b442d5887a 0x1f416286bd073f 0x73c0ea81d70062) (w 0x144c132805b03fe 0xfdc3d785e30916 0x1ab41e883f9073a 0x2c0068007078e))) (q (q (w 0x3ac0e781d507a6 0x123418f87ae8063 0x17ac24a8031004a 0x9a400680070d5a) (w 0xf1c1e985e10016 0x3ac0ea81cf078a 0x1ebc09f86468063 0x4a424685eb0f5a)) (q (w 0x7542f087790386 0x73c00380eb039e 0x75400580eb03aa 0x73c00680eb039e) (w 0x17841c980eb03aa 0x1f607581cf03aa 0x3ac1ff843d0e51 0xc403e81f1030e)))) (q (q (q (w 0x113422485408063 0x3ae237846a80fb 0x3b607680f109b1 0x1232094c00b001d) (w 0x7fe005800d000e 0x1932132c00d0f59 0x12bc29f84f300be 0x14d409f8584858b)) (q (w 0xe4e08a846a863f 0x19121cec2af0805 0x9142c943f7858e 0x8fc2c9443d8476) (w 0xd5c1444449846e 0x115e05b81c08513 0x191605c80bb024d 0x11aa323c39b0ecd))) (q (q (w 0x18d42e9464d87d2 0x1c6c1c187408d7b 0x1af41e38659042a 0xf942ad47158c6a) (w 0xf9c143472987d6 0x71423c47318432 0x9341b441c5838e 0x1cde12e877088f3)) (q (w 0xa5239ec25b0d6d 0xf023adc06904ba 0xb3a3b2c3c904aa 0x18123b3c41b05ba) (w 0x5ac08446058846 0x1de637985e282d7 0xa523bfc11506b9 0x15b214ac599056e))))) (q (q (q (q (w 0x7c424342b7889a 0x15b41e787c88f0b 0x1e36228844d0ad2 0x184620086110d89) (w 0xdf2362c18f0739 0xf1c3bc47938276 0x4f438387e08ef3 0x1e160f687848f2f)) (q (w 0x1e1422e82e50e29 0x15a42a983c70e92 0xf7c1f283eb0ad6 0x1e6634a86588e2b) (w 0x19342b3871508d5 0x19362b7846f022a 0x100437983350e15 0x5f42b584b3078e))) (q (q (w 0x13e20bec17b02fe 0x62c3e244b380c6 0x1c2e1c783910ad6 0x1e1424383c70ec5) (w 0x1c2e1c8870b0ad6 0xc2c23b849d06ed 0xdf421a84390276 0x61c3e2430b88de)) (q (w 0xe3c1c8870b0ad6 0x4fc185856e86ef 0x19427c4195832a 0x5cc259817d025a) (w 0x143c2b2854b02f2 0x65409f856f038e 0x15a42b6837703b6 0x114422684530ac6)))) (q (q (q (w 0x149c2b7853b08ca 0x149c09f81ba832b 0x1e4a0cac64d032a 0x5f40ddc1c50932) (w 0x15a4287856502e6 0x5640dd4173827e 0x4fc1bb819502e6 0x15bc293850f0aca)) (q (w 0x158c228856908ca 0x1934226856d08a6 0x10432441598a76 0x154c12d87730cda) (w 0x5ce1b5805d00ce 0x96c2b582850aa5 0x55c3b9863d049a 0x114c2b1846502f2))) (q (q (w 0x15b4228856906d6 0x159c27c8173089a 0x158c226856d02b2 0x14ec228856908a6) (w 0xdac35287970c9a 0x158c2b681590ace 0x1144229844d0ad2 0x15aa0acc53b0c9a)) (q (w 0x5320b9c0310f02 0x4540b9414d8736 0x4543c0417382b2 0x1e143c6848682fb) (w 0x1b220cac1cf03aa 0x4fc0ca81bb8436 0x1e1c3ec83650ace 0x114422685690ada)))))) (q (q (q (q (q (w 0xc42b583df02e6 0x566293853b02b2 0x18420b9c3c70801 0xd9431f419585c2) (w 0x18ec020866c838b 0x96c32481c78786 0x58c0b683c0850b 0xdde15887d68617)) (q (w 0x6ce0d981b108b9 0x120c36482450915 0x121e159865888ef 0xace1ca82b30805) (w 0x20224ec42b07ad 0x18342bf44b3819e 0xe5c1ce450f8b86 0x81410482f0873b))) (q (q (w 0x140400c867e8a4f 0xbac29845538bf6 0x17fc00c85fc8acb 0x159e34d858e8033) (w 0xf661f183d90ab9 0x12ea1f1c249005d 0x170e3e084b1053e 0x17ee1f583e90ab1)) (q (w 0x110417082450641 0xc9c29843218886 0x183600586b08bfb 0x74621581d10885) (w 0x1c2308c0b705d9 0xa6c0b94071842e 0xfac1ef855c8c7f 0x8541d084028c9b)))) (q (q (q (w 0x7040b881e28cb3 0xbca33fc0b70336 0x1aac27e469b8432 0x158c05b85288d57) (w 0x1ac6015807e8ac7 0x4a6003800d0251 0x184a385c1af04d1 0x157a38ac59b06d6)) (q (w 0x18c42c54781889a 0x1e161cb84028c63 0x3820c6c18d0739 0xac06c439d8042) (w 0xb8417380da8f1b 0x1e5e0a181548f27 0x2c003800d0935 0xc6c05380dc8f53))) (q (q (w 0x1c00684968637 0x66c39147ad8016 0x1ec610b86428e47 0x11020e5c4810395) (w 0xd9431044818846 0x1b2e0ae86ca8c43 0x137a3dac1630c19 0x11442c447c1821a)) (q (w 0x10ba3e2c07d0a8a 0x43427047d583e2 0x161c018858a8faf 0x14e4228855a8fbf) (w 0x86418282ee8fc3 0x7c40f685e08433 0x151c228858a8fc7 0x13fc22884f28fcb))))) (q (q (q (q (w 0x43408884a68fcf 0x1fa61348766894f 0x1fae29084510a5d 0x1fb62a1815d0b0d) (w 0x129e25387910951 0x1e4629c806709e5 0x140a3cac7950a85 0x114c27d47ef889a)) (q (w 0x114c2a247f189e6 0x11342bb47f38896 0x131a3f9c7f30a7a 0x14823fac4cd08a6) (w 0x1fa23fbc52908a6 0x144a3f4c00d0bc2 0x1fe6006800b000e 0x1306087810d0981))) (q (q (w 0x1304261811309b1 0x1fee1e387488983 0x1ff6263830f0a8d 0x1ffe0c2818f0f59) (w 0x130a400c2eb0ae9 0x129208bc111022e 0x45e08b84a9021e 0x129608e81850405)) (q (w 0x1922401c1eb04c9 0x7ac3fc480584b6 0x9a42f5480783de 0x161c22885429013) (w 0x1f5609c87d49017 0x1292406c3c70995 0x9c420044a583de 0xbfa407c65b0bba)))) (q (q (q (w 0x7bc37f48118e9e 0x204611388108dff 0x1b5437387370bb9 0x1cac3a785b1045a) (w 0xbfa2d8c387044e 0x1c09246e7844e 0x1dac1eb41258016 0x12460f8849087af)) (q (w 0x1cde29c84530aa9 0x8523b5c2270b6d 0xbdc33d48138496 0x5b40c8467b8046) (w 0x46c37f820282db 0xa940c183f4902b 0xadc29d43f58722 0x134c183856a856f))) (q (q (w 0x131c183853a902f 0x1ffe0c487fe860f 0x1f521a9c3530e61 0x11b41fa47318062) (w 0x10be09c842e87eb 0x1b323bac4510ee9 0xf9c34d46cd868a 0x112e22587228d37)) (q (w 0x10da227c44f0d95 0xfac0ba443788de 0x486090812c8d97 0xd7a096c3570d45) (w 0xd542b34345868a 0xd16086834486ab 0x15d20b4c1690c19 0x15c425a857907ea))))))))) (q (q (q (q (q (q (q (q (w 0x159e34684fc86af 0x12f4306c44d095d 0x135422684c68d1b 0x134422884c68d47) (w 0x12bc22984b48e47 0x19de02f86768fab 0x5743f681830971 0x60e0f5820282bb)) (q (w 0x14ea40cc5270a95 0xf9c2ae453b860a 0x16c21f3c5950b02 0x1cac32a88110296) (w 0x7860f281e08297 0x165629f84530ae1 0x12442f08269082d 0x16c63f784f284d3))) (q (q (w 0x1fbe3d7844d04c9 0x20462c1844d0a7d 0x163440dc44d0a85 0x163c182856a903b) (w 0x20862268546903f 0x13ea411c53b0a8d 0x80a412c0ed0e12 0xf6c24648278312)) (q (w 0xb9420c4829892e 0x11d603484749057 0x122a39fc0690e7d 0x1e0429c482d805a) (w 0x142c22985128f03 0x20be015800a8a27 0x422418c2c10831 0x113429c48338232)))) (q (q (q (w 0x37431480d8906b 0x150c22985748c53 0xc0411c85e2906f 0x114288483985fa) (w 0x12341f084da808b 0x1d1428e8214891b 0x59421745118c6a 0x18f2217c80d0c7a)) (q (w 0x19ba3a2c12b024e 0x1a4c148820f04e2 0x18f40b2880c84e3 0xaac378829082cb) (w 0x1a4e1e385e304b6 0x13fa41dc6350521 0x106a1f0c4fd07c2 0x1d6a41ec095012e))) (q (q (w 0x119c341475b855e 0x8ac1b7483f84b6 0xc12d86390c92 0x20c621288308457) (w 0x1952420c03f052d 0x89c3a682290256 0x210e05686528e9b 0x196e2ee826f0cb5)) (q (w 0xbea422c6eb0b25 0xf742c34847846e 0x6c17f484987b2 0x454360484b803e) (w 0xd7e08a835e8d83 0x1b42426c39f0a01 0x9d42fb46d1822a 0x147613a851c8bef))))) (q (q (q (q (w 0xf661ec88490ab5 0x1742424c2cb0341 0x43c175484f8122 0x105c0e7884890a3) (w 0xf9a424c443082a 0x1acc27b48538cde 0xa7c2ba46b38992 0x45435948558aaa)) (q (w 0x134c08785008d67 0x215e08a835d0652 0x11aa426c84d0b0d 0x16fa235c1150b82) (w 0x1f0c1ae42238446 0x24420d45bf822a 0x36a20dc2fd08d2 0x16b23e1c0a10172))) (q (q (w 0x1be41a14859822a 0x216e386836b04f6 0x1402247c20f091d 0x1b0242ec4f7053e) (w 0xb6c1a146c188a6 0x1c3424782310a3a 0x21342ae470d878e 0x3ac2bc484d8aea)) (q (w 0x1ca4235485f822a 0x15841cf87de90c3 0x217c430846f0bea 0xfb61f687290b82) (w 0x217e2b0846d0ab9 0x21862c5846d0b0d 0x21842bc839f0a09 0x2134235846d10be)))) (q (q (q (w 0x15821cfc3ed0e52 0x11bc251446b88de 0x21360c581870947 0x18c242fc60f0725) (w 0x11bc2bc463188de 0xbfc010864290c3 0x218e1b582210e0e 0x13ea432c60f10b1)) (q (w 0x13942ba829f0d86 0x193430788650aaa 0x1b0e08a839f0e1a 0xf1c389870f0429) (w 0x219632685ac8e1b 0x10242b84867822a 0xd9443385790aea 0x183c17d841b042e))) (q (q (w 0x7cc10a88630e1a 0xe7c3618341067e 0x45430788648813 0x6842e883ee8837) (w 0x105c22a871290cb 0x46c016876d10ca 0x4fc1c884cd06ae 0x13ec294857110a2)) (q (w 0x106c2aa85790aea 0x85443184090596 0xcfc0f9870d0c9a 0xd5e1cf86c30682) (w 0xe641c186750429 0x12443e4836d04f6 0x21240e785e10fc6 0x1084241843f0d16)))))) (q (q (q (q (q (w 0x216c28e435786ae 0xf642d6439f891e 0xf661f681150c1e 0x9ec1cf885310bd) (w 0x216c247834304ea 0xf64229835705c2 0x183c42b86b287db 0xfb41a087430b52)) (q (w 0xd5c181845307b2 0xd7408684fa87b3 0x13942bc846f0606 0xfb608a835707b2) (w 0x11bc2df810f09f5 0xd042d484cd0af2 0xf661ec835707da 0x1b021f6c14d06d9))) (q (q (w 0x3ec04d809d057a 0x15f427584d3053a 0xd6c238885d0aba 0x101c26080ed06ba) (w 0xc0c1748031022a 0x200204dc1e50632 0x133427281130062 0x1e3c133809b0aaa)) (q (w 0xc6421082e10686 0xc54245835707b2 0x20aa04dc35707b2 0xd242a0409d85b6) (w 0x1b2a133c53901f7 0xb84118429d82ae 0x4fc29842bd85b6 0x99c29e43498b02)))) (q (q (q (w 0x99e04d854708de 0xc42a1847101f5 0x26c29c853d04ce 0xa7c1a284f281f7) (w 0xaf41a1839f0a86 0x151c23785390a7a 0x26c42d84df091e 0x1f74431426781f6)) (q (w 0xd0e0648108857b 0x22403f85cb0076 0x1240bb817b0406 0x12bc01687c30a16) (w 0xc5c11182eb0222 0x1e4442884c70236 0xaf429f813f09e6 0x14e4386854307d6))) (q (q (w 0xcfc1a080fb0a42 0x99c0f9809b0916 0x123c35d867284cf 0x150c14f84710842) (w 0x9a215ec1150062 0x122c3448477039e 0x99c21087d9057a 0x26e04d853901f6)) (q (w 0x1584075c11501d5 0x99e2f0880881f7 0xd6a15ec11506c1 0x4541ac4357822a) (w 0xbc608a82f086b3 0xa1a195c1150655 0x45419b4287822a 0xd6e08a8774866f))))) (q (q (q (q (w 0x1a121aec1150a4d 0x4542f84361822a 0x45608a8818873f 0xf6623880310b19) (w 0x1482204c1cf0859 0x85c17742c5858a 0xf2c18584008837 0x142e425874c885b)) (q (w 0xa5a28ec217050d 0x9b415a452780d2 0xea633183a8856b 0x1fca164c2c90d3d) (w 0xa6c1ac457d867a 0x12940c482648b5b 0x31c06480a500fe 0x16fe0be858c818f))) (q (q (w 0x33440a45f1831e 0x1fcc2f8807f0056 0x1354024803b01ea 0x7341324049897a) (w 0x6140c480e30be3 0x31c040807f0b2e 0x198e194855e8103 0x17c2080c10109d9)) (q (w 0x40404045f183a6 0x12424a801b002a 0x13b425e84d5011e 0x1260f98202802b) (w 0x40602980818be2 0xcf43f982970cc5 0xfbc17082150472 0x1ec03c858d04ca)))) (q (q (q (w 0x17c4080818f0312 0x1ee276805300aa 0x7ac13281890d61 0x1ec063810903de) (w 0x165c071407b89da 0x9940528754818f 0x1d604080750312 0x14c0f783430949)) (q (w 0x13b400a807b00ea 0x44408684d5097a 0x560858503021e 0x157c1ee857d01d5) (w 0xddc10a858d055a 0x34c2c8808904ea 0x129408481d705ce 0x1d60c2805303de))) (q (q (w 0x29413281890091 0x200a03dc0750be2 0x1ec06c81090056 0x99203dc0750be2) (w 0x17c40528103104e 0x1e40c182648103 0x1ec04080d90056 0x12f427680750be2)) (q (w 0x42c2818111021a 0x145421c4075802a 0x742b6838b060a 0x8b424a884b003e) (w 0x35403f80890076 0x16340e180d30142 0x165c044401f8b22 0x106c148407981b6))))))) (q (q (q (q (q (q (w 0xec1b48073049a 0x2dc18285ad010a 0x2a417e85770ada 0x1e4013802d01ae) (w 0x22203dc46f04a2 0x34c053801f06ee 0x75c2c8846f00f6 0x4d40c28053094a)) (q (w 0x99200fc5450a66 0x17c40f580ff0f1a 0x29441680d880f7 0x1ec101818904ca) (w 0x12f4276801f0be2 0x540858111021a 0x140a00ac50300ea 0x5600a84d5021e))) (q (q (w 0xa2200fc3eb0725 0xbac2af407580ce 0x201203dc0150d06 0x12f410f873f06de) (w 0xd7c14d82a500f6 0x54175855f002a 0x8e4341407b8bc6 0x206333807f847e)) (q (w 0x3fe23783d90b21 0x6f2080c5c70531 0x52428241038336 0xef413786da8293) (w 0x6f6078832a8307 0x1b4a116c3c70ebd 0x1002128c3bd04da 0x6c06d4265855e)))) (q (q (q (w 0x9c044808701fa 0x9d6152835e81fb 0x50a144c1cf0901 0x16642f142a5803a) (w 0xda609c849c8687 0xa5a1ecc1c9086d 0xe261c484398e06 0x652240c3e50725)) (q (w 0xfa42de41958b2e 0x1a5416686d8892b 0x16e224ec4670666 0x254036841905ca) (w 0x127419786430256 0xd3a197c2910532 0x7434a84bd8152 0xa4414c849d065e))) (q (q (w 0x5e40ae8794865f 0x1a5438a813d02ee 0x190c3b984670556 0xc01e80690076) (w 0xa6402e8291065e 0x1fcc11287c482bb 0xc41828590844b 0x119e182877e865f)) (q (w 0x1a0c1b783830ba5 0x12763ad82af100a 0x1f4c1b785e304a1 0x9460b9874b078e) (w 0x4b228ac0b705e1 0x189a2d6c50301fe 0x1e2c41d45bd843e 0x171e12d849305b6))))) (q (q (q (q (w 0xcbe2b6832f0955 0x18d441d85dd042e 0xcba2b6c5330a06 0x14cc2818217044e) (w 0x13b40f9822c865f 0x844148829b068a 0xcbc28180ff0ada 0x160c1f2858908f2)) (q (w 0x16b42af839307d2 0x36a1a2c0ff0a06 0xd3c009811b014e 0x142c363822f0036) (w 0xb8417282bd00da 0x15b401d829b055e 0x96c2e386390d06 0x160c19783450aee))) (q (q (w 0xe4c1f283e90b12 0x16b42af80ff0b7e 0x168a009c545002a 0x12743b482250d6e) (w 0xf1c3f9825b0782 0x178a00ac0130f8a 0x174c018842f0e32 0x3fe00987c50fe6)) (q (w 0x6dc20f80e309a9 0x16442f08243083a 0x1d7c2cb845d101a 0xf1c39880310316) (w 0x14cc00987c501fe 0x6de0fe81f90402 0x6dc03dc07b0b19 0x4c3e287f308be)))) (q (q (q (w 0xd601a805a836f 0x117c3f9807b0f89 0x1d243f1407b8026 0x1d2c217875f06de) (w 0x5407f8251078e 0x4c3e281b700f6 0x5612d81c68027 0x150a03dc1190fa1)) (q (w 0x96c2cc40ff864e 0x71e1078222836f 0x8b20fcc45f06bd 0x199a111c1730e96) (w 0x89606c80dd048e 0x1be1bb863500dd 0x1282116c39105e5 0x47c04442478b72))) (q (q (w 0xbce238850084a3 0xe2197c7f30725 0x90415a403984e6 0xad6018846a84e7) (w 0x9b614c826d052d 0x12fa1a2c42107ad 0x8442f1446b88de 0x1276382836c88f3)) (q (w 0x120a250c6010b26 0xb0c20c44d58e5e 0x114425c42c3884a 0x117c3bf44ed895e) (w 0x137c22884e88a07 0x157e08687e68a8b 0x17042af833d0a89 0x6240e982028adb)))))) (q (q (q (q (q (w 0x11c413a4577823e 0x1d61f5807484eb 0x6f22c1c3db0b99 0x46407e41bd88a6) (w 0x466108824681fb 0x173a123c10f06c1 0x11c4311446d88da 0x74c0e680068b13)) (q (w 0x153c22885368b1b 0x1f140eb84d48b5b 0x15b428144d58b82 0x1c8a2dfc3050a07) (w 0x16fc3f281d706c2 0xc821b0c56d08be 0x13563e2842109aa 0xd8426a84670fc9))) (q (q (w 0xba6174856d08be 0x10621b0c27b0f91 0xc0c28144d588b2 0xba425081588a07) (w 0x16e43cd42e98f8a 0x170428182e88943 0xc3b5822885d3 0x1cd432a879d044e)) (q (w 0x15b603081788a07 0x160a2dfc2bb0d81 0x141428084fd0ace 0x2b429444f989f2) (w 0x47c0174567899a 0x14e206fc0df01ba 0x160e27b855501e2 0x19e221bc5a1086d)))) (q (q (q (w 0xc9c2ba45c7815a 0x1404033855c8b9b 0xb4616883328abb 0x5a61de81690785) (w 0x14ce290844d0a65 0x3fa2e7c3390fe5 0x1c7c35181130062 0x11342be84df0606)) (q (w 0x44e3f983390026 0xb8403f85cf0429 0x1f143f981130f02 0x1e04354881c8227) (w 0xf14120823b0d06 0x6cc1c785e307fa 0x1fcc3ae843f0362 0x6c621581130f8a))) (q (q (w 0x1fba2e7c5e30fe5 0x17c61b787c50f7e 0x188e35188510b61 0x1e0440e83a90c8a) (w 0x1a321d4c7c502be 0xd4c02e80610106 0x1ed40b383a9056e 0x1fbc3c0829f0be2)) (q (w 0x9241d188110d06 0x173c1cc82410476 0x20740d887c50fe6 0xc1c260832680c3) (w 0x111c009844d03ae 0x18440e857d0226 0x44c39086228107 0x59e3c08061103a))))) (q (q (q (q (w 0xdbc10f87390715 0x59c12d8599100a 0x1fbc2f1806102be 0x57e3f987c50362) (w 0x1e042f182210105 0xf3c0af83c104b6 0x1fcc3e281b10fde 0xe2c114808282cf)) (q (w 0x984030811302ce 0x57c1e0825b0f02 0x1fcc0d887ef079e 0xdbc1df40838f8a) (w 0x1fbc1e7808302be 0x111c0ea87c50362 0x186018811300c2 0x17a2041c73b0615))) (q (q (w 0x6ea089c2e10b2e 0x16541b2813f03aa 0x1f643c387f70bc2 0x178c2e0846503da) (w 0x178c2e0849100c2 0x1cca0afc0610842 0x1e3c17082db0d2e 0x178c2e0848b02be)) (q (w 0x57e03084210062 0x26c39b837b02b1 0x1e1c1b283b90bce 0x16541c7803108ca) (w 0x1842e0815f0732 0x57a0b3c5f30d16 0x181413341b1891e 0x6ee03084210d16)))) (q (q (q (w 0x99a110c28900c1 0xc84110822983aa 0x6ec18e8315048a 0x57c0308421079e) (w 0x56416386708377 0x83c174884f0d0e 0x6c42a2855f02be 0x88603087c90376)) (q (w 0x1084364843d0641 0x6c40af87230442 0x88603087c90376 0xe64166836d0a3d) (w 0x88418e85f30342 0x6c40dd82e906d2 0x1843e4815f0062 0x7440ec82668363))) (q (q (w 0x10840b341bb863a 0x1843e481b1067a 0x1cdc058835082cf 0x146c1dc82910fee) (w 0x8fc11c831502b2 0x6ec3fa81670606 0x17043ec83cf0b2a 0x1f240d8833d08ee)) (q (w 0x57c10880610842 0x6cc11480608163 0x2c605881f108b6 0x2c436482450905) (w 0x150a030c06102be 0x114c2bc40b1853e 0x144a0afc0610a8e 0x59e0058007001a)))))))) (q (q (q (q (q (q (q (w 0x87431a88410cd1 0x6ce3e283928363 0x80a0ddc0910349 0x3b426f41d1839a) (w 0x3a6384853d01d2 0x1a2a01ac035010d 0xd9422540ed8842 0x1d419282f083b3)) (q (w 0xcac1d8844a8443 0x139407482bb03c6 0x66c2a284e909b2 0xfc3a6422989be) (w 0xfe2d985dd052e 0x20f211cc0050f8d 0xc4c17e423f86d6 0xa9c3a042618582))) (q (q (w 0xa7e1f4859e8513 0x60a15bc2c70699 0x54c1f14183878e 0x1e0c3ee821485e3) (w 0x84425e849e860f 0x12ec02f85008617 0x135c0578504864b 0x2be2b785910af2)) (q (w 0x18aa195c2550c91 0x18d4138434d8036 0x97c02283c086a3 0xe2e23787de86f7) (w 0x95c0268045008d 0x1452022c0690cca 0x54c1d64047842e 0xc14236404d8492)))) (q (q (q (w 0xec604d87168753 0x10e21f1c74709a9 0x89c395865507f6 0x10f60ab81e28873) (w 0x1cea136c26d0429 0xa4401f865b0fba 0x1a72223c09b044e 0x26c22386350b2e)) (q (w 0x112e15980a8888f 0x1d9412a842d02c1 0x211c1184255854e 0x9b6113826c8463) (w 0x10b60f581ef0019 0xaf617786250579 0xfa0d8c2110361 0x1edc0094477844e))) (q (q (w 0x127e04d8012891f 0x4a26ac7870025 0xc4269455f8c02 0x135e237847109ae) (w 0x7022b7c33d0981 0x164623885310692 0x6e22ccc4710a61 0x11c42ba459f839e)) (q (w 0x13b4182861e8b9f 0x179e40580610fca 0x18c401884710fd9 0xe2e238838a8bd3) (w 0xdfa0ffc63303fd 0x2dc2fa45f1871e 0x16742fa45f38bf2 0x17a423084bf0b3b))))) (q (q (q (q (w 0x5ec0c7846f0062 0x68c1a2860e897f 0xd1625f83d7035e 0xf5e1e287cb0829) (w 0x68421087c90132 0x117c30783690346 0x1f2a20ac38b08c2 0xf5c22e4601878a)) (q (w 0x68404c846108be 0x182c33c860887af 0xf4c0ac870b016e 0x109410a86f30cd6) (w 0xd140c983d70826 0xc42fa85f90716 0x26404885e9082a 0x83c36f43d78342))) (q (q (w 0x8543e58614841f 0x1822209c46108be 0x70433c813d0d2a 0x172c0ac44258bf2) (w 0x109621280ab0be6 0x9c62c982710135 0x4fc138845702b1 0x100c1ca823b0c12)) (q (w 0x6541e28413084a 0x83c1eb81af08ba 0x17e41c583450326 0x17a420a80310bea) (w 0x83e2f88608835f 0x17e421287070806 0x8bc32880ae84e3 0x9c42f180df09ae)))) (q (q (q (w 0x17dc0ca81410ce2 0x6a40d680050132 0x68c0d281bb026e 0x17d40d7801306e2) (w 0xe2c20a80310bf2 0x2be1a281930bd2 0x151a06fc0e703c5 0x17a40ee41a988de)) (q (w 0x117c0c980af03ca 0x17820c9c0310352 0x108428f836d029a 0x7c43a381a30132) (w 0x2bc0c981ab0c1e 0x2be31680128133 0x5d20a6c4610c6d 0x18dc30441938cba))) (q (q (w 0x6ae2fc85e908c2 0xeac108823b06a1 0x7c40f684a2835f 0x17e40cd86788377) (w 0x8be227886083bb 0xe5410f83890805 0x8bc19a85e30c6a 0x8be01885f90336)) (q (w 0xdd411a826b0419 0xecc1db840d081e 0x2dc05a837f0702 0x182409f836703ba) (w 0x118422f819b045e 0x6a415a80310bf2 0xe2c2f4840706e2 0x10020eec0310bea)))))) (q (q (q (q (q (w 0x1154106c4a3030e 0xb7420b86fb0c6a 0x1b14350422f8062 0x85431a8395043e) (w 0x117420c83d105b6 0x109c31a820c846b 0xdb411a845505ca 0x6ec0ee8013045e)) (q (w 0x77601882b50132 0x1d2422d84550469 0x18d422a8400841b 0x8341b6809d082e) (w 0x1d24107409d8316 0x83601885f90d32 0x6a443084ef0451 0xaac0ac848b0bc6))) (q (q (w 0x17e41cb87850e56 0x1822107c18b0062 0x117c1e2820f0f42 0x4c018838b08c2) (w 0xad40ee809d06e2 0x4c10685e90132 0xe2c15a81dd013a 0x1bcc3af409d8132)) (q (w 0x15b423541dd8802 0x17e409f846106ee 0x83400982dd041f 0x1d241b686090802) (w 0x27401880990bd2 0x1962106c18b0716 0x2642f482dd041e 0xf440c58031013a)))) (q (q (q (w 0x83e1bc836d041a 0xed2114c0670be9 0x5e2117c46108be 0x85411ac695027a) (w 0x8bc12788610586 0x2642f484610452 0xf441e2838b013a 0x83c3048785041a)) (q (w 0x1472106c18b0062 0x1e141c2829b08c2 0x8a40a68609072e 0x17a40c5820d06e2) (w 0x83601885f9013a 0x5341b880250c11 0xc42f485f9080e 0x118411a414d841a))) (q (q (w 0x83c1a98608841f 0x534009844902b2 0x8bc12788610bc6 0xe2c04e85e90536) (w 0x21842f182410062 0x2742f4822f049e 0x6aa0a6c0310716 0xe540c941ab8062)) (q (w 0x6ac0a685e908c2 0x118422f852a829b 0x64c2f188608327 0xc41c5809d0bd2) (w 0x12fc0ee414d829a 0x6ec114814d078a 0x27604e8031041a 0x13aa0a6c4710a85))))) (q (q (q (q (w 0x11c43d6419388e2 0x8360f683688357 0x6aa107c4710649 0x1602117c1850312) (w 0x1c1c245423588e2 0x83c2c88179027a 0x2742f48461023a 0x37e06f8192823b)) (q (w 0x17a422f80ad023a 0x4c0cd837105e6 0x37a08ec09d029a 0x117c08e84d70236) (w 0x4c0cd82f30bd2 0x5d206fc09d029a 0x11840bd822f041e 0x47604e820d0bd2))) (q (q (w 0x70c0eb884309ad 0x4c06f811d0406 0x37e04e82f3029a 0x37c2f586010f91) (w 0x2642f4846108be 0x2742cc40df8716 0x99a06fc0df023b 0x2bc2f5842107da)) (q (w 0x2642f4845f029a 0x7b40f881e5013a 0x183a04cc11d01be 0xb1204cc099013a) (w 0x65c0ef409d8f2a 0xa741df40af83ce 0x476078839e81bf 0xefc137803706dd)))) (q (q (q (w 0x80c0a787b50782 0x10ac241845508b2 0x1c8422182e50132 0x129c1ab403783ae) (w 0x9f436782510b86 0x54c22e81f30b2e 0xc0c21d814f0736 0x26438f83cd0632)) (q (w 0x5d617685ce829f 0x53c36480130672 0x2dc18181d70356 0xc640ac859905e6) (w 0x20c101414f8e3e 0x7b43b0408383e2 0x1c7c1e68083029e 0xdc18e81d70132))) (q (q (w 0x5d400940378062 0x1c7c05b83610bc6 0x564018859905e6 0x7ec181831d0632) (w 0xe8c0d54083806e 0xefc3d383cf042a 0x78c206815706ca 0x10a407380130336)) (q (w 0xbcc0c9875d0906 0x26422f8599029a 0x107439080370236 0xc40eb80830886) (w 0x10fc0e28024806f 0xb52041c64708be 0x1bb41de414f83ee 0x53c221841d04de))))))) (q (q (q (q (q (q (w 0x66c041845f079a 0x2643ec8013029a 0x6aa0a7c0310b32 0x85421484090922) (w 0x66c041814f0732 0x2643ec86470026 0x20e0188599029a 0x110c34581cf0355)) (q (w 0x4a0a7c0990922 0x4fc0a784210bbe 0xbcc0568083046a 0x135c0188599029a) (w 0x171c1794083806e 0x920a7c4d70b32 0x66c0a782350dda 0x107421d84210026))) (q (q (w 0x26422f81ab0922 0xdc2cc814d0106 0x9141e68666829f 0x7b4215844108ba) (w 0xdec04d4175839e 0xef41e0836f02c2 0xc4439d85e3079a 0x110419082450736)) (q (w 0x132a04dc597026a 0x108422a80130c42 0x53422f809b083a 0x75409a80370b32) (w 0x2640418175029e 0x20e2ea8012806f 0x167201bc031006d 0x63c235817b08c2)))) (q (q (q (w 0xf0404dc1570446 0xff4172821504de 0x183c1e387fb0376 0x6a20a6c099006e) (w 0x17e422f840d0336 0x1d8c00983fd083a 0x6ec11181870946 0x183c04c83c70ff6)) (q (w 0xd9406f414f806e 0x1af415a8229029e 0x5ec172814d072a 0x1fec0dd822307fa) (w 0xdc3078099078e 0x183c04d863c81bf 0x2640b28099006e 0x1a6204dc0370c1e))) (q (q (w 0xf1c23087e30436 0x182409f860f0132 0x26c1b280370bf2 0x1d8c426414d81be) (w 0x26c1b7814d0446 0xdc30783c701be 0x2661c980378132 0x38a04dc2390025)) (q (w 0x37e02683ad02a2 0x37200fc037003d 0xfbc05282430676 0xdc096414d826e) (w 0x53e1638012825b 0x4a0a8c19f0025 0x109c00941578846 0x64e20c801282eb))))) (q (q (q (q (w 0xdc20cbc36b0025 0x1044009419f880e 0x6ae20382d28353 0x4a0ddc0370efd) (w 0xdc21a41c58842 0x7561608012839f 0x4a0efc2cd0025 0xdc1f941e78596)) (q (w 0x83601b83f083f7 0xd62107c03706bd 0x101c0d2421b806e 0x68e20381a2834b) (w 0xdca114c0370bb1 0x1984009422f880e 0x8e6203836e846b 0x16aa122c6810025))) (q (q (w 0x101c372424f806e 0x9c637c801284d7 0x4a14ec5a70025 0x1bdc00942b58c2a) (w 0xb0e2c980128583 0x4a162c51b0025 0xb8c00942c78ede 0xb363a980128597)) (q (w 0xeea169c7590025 0x181c00942d5806e 0xb8e01b885885bb 0x4a179c7dd0025) (w 0x11a4009431d8bda 0xc961fb80128643 0x4a19dc03706b5 0x1d9c00943458906)))) (q (q (q (w 0xd4e3b9801286a3 0x4a00cc0190025 0xdc36643598aa6 0xd5601b835486b7) (w 0x91a1afc7150025 0x101c0a54247806e 0xd8634b80128297 0x4a1b3c4070e61)) (q (w 0x101c21743699062 0xdbe20385b086d7 0x4a115c4070455 0x20f4009426984d2) (w 0xdce422801286e3 0x4a1bac7e90025 0x1ee400943798c0a 0x5760ae801286ff))) (q (q (w 0x1fca1c2c03708cd 0x101c1684389880e 0x99e133801285a3 0x12021c5c4070a65) (w 0x3b40094393806e 0xe5e203857c81db 0xcbe01b8407065d 0x4a1ccc4470025)) (q (w 0xc1c009423f847e 0xe6e1f18012860f 0x4a1cfc67d0025 0xadc009426184c2) (w 0xaf601b82bc856f 0xde20380370365 0x83a009c7630025 0xc142bc41b38536)))))) (q (q (q (q (q (w 0xeb628780988747 0xece274810d09fd 0x2621dac6130131 0xc0c0dd438b8716) (w 0xeee08684f0876f 0x75c019c0330405 0x9421dec10f098a 0x9ac24f43d18056)) (q (w 0x122c2dc83b087af 0x1374256833d067e 0x13c42cb810d0222 0x131408784f08763) (w 0xfb608884f087c7 0x1a542f2846d0a59 0x1bc39c83b10a62 0x11fc029872704a2))) (q (q (w 0x14d40e181cd0f12 0x7cc1de85770066 0xfb4256802d09e2 0xeec26e833f0916) (w 0x86a019c10b07c6 0x18404c406f8536 0xeee37080988763 0xf4c0eec18703b9)) (q (w 0xfa404c43bd83e2 0xfb637886e887c7 0x7761e981f503b9 0x14f429d835b09e5) (w 0xc0c1ab41f589be 0x6bc039808687a7 0xacc37a83a10492 0x63c111848b06ee)))) (q (q (q (w 0x7cc0188009000a 0x7340e9800c80e7 0x42404781af844a 0x1cc08b80590142) (w 0xcf41a081f3077a 0x1ce004810b067e 0xddc10a802d04a1 0x16fc0c94249831e)) (q (w 0x2e404984e309be 0xe86004800506c6 0x13941d080a3035d 0x16c12482e5066a) (w 0x63c3bb43a18012 0x130408683a087e3 0xef408584a707e2 0xbb40c943a180e6))) (q (q (w 0xd8c05c8159060a 0xcd40d784fb0156 0x92405182db05ca 0x16c1d081490982) (w 0x1cc25383bd07e2 0x1ce08580050012 0x5262c6802701c5 0x6be0e681d30015)) (q (w 0x80c07181ed105d 0xb9c0a48489035e 0xb401a42e785c2 0xb9c1bb82150492) (w 0xfc40c780730982 0xd61de810b094e 0xffc005815301c5 0x116c08381ed032a))))) (q (q (q (q (w 0x126a083c1af0406 0x6c13c4153821a 0x54c01382490f26 0xd4260810700b6) (w 0x129c0c783f1077a 0x136a01ac0730216 0x80c2e0858d0726 0x3a02dc18f0446)) (q (w 0x62c10141538222 0x2940a9858d000e 0x3e402d80590212 0xd0419e80730216) (w 0x16e1de803503e6 0x38c24f823d04d5 0x89405f85a90362 0x8540c5800b014a))) (q (q (w 0x16c00181af020e 0xcf419f80730216 0x16e1de80350682 0xcfc10a82b30775) (w 0x63c11185c10682 0xd40f98117067a 0xf5a02dc05b01f3 0xa411e80bf036a)) (q (w 0x7341f78225029a 0x8540c782a3014a 0x80c2c684888053 0x17fc0754107820e) (w 0x41c0148711061a 0x3e41de85050fe2 0x16c10a803103e6 0xcf419f80730216)))) (q (q (q (w 0x262014c0350682 0xcf41ac80358fe2 0x1ce0a3814080b7 0x140402d838902f9) (w 0x26202dc33d0052 0x43427240eb8c9a 0x41e226817c81f3 0x50608684df09d6)) (q (w 0xc920a3c0330375 0xb742af83710122 0x51e1818146832b 0x141c14d822909e1) (w 0xcc36a836d0926 0xe7c18e8195029e 0x174c2b24249828e 0x8c413185250066))) (q (q (w 0x51c1248195032e 0x12740ca4231829e 0x51e11881470586 0x852118c03305d5) (w 0x1bf41e3833507da 0x1c442eb4249832e 0x5ca0e2c5e3038a 0xd5c14d82a10b8a)) (q (w 0x8c429881c50bca 0xd5a0e2c1470066 0x3c430c42318536 0xb762d7820e84c7) (w 0x6c60d885bb1075 0x6c011832d0531 0x24c3dd8093017e 0x18f413383a68047)))))))))) (q (q (q (w 0x4cc10a802d0496 0x49c097812b0262 0x11dc2938741017a 0xbd404985b90942) (w 0x92e01181d505f2 0x1e9c1d3828b1025 0x4bc09587450786 0xf3c1e0412f824e)) (q (w 0x15d430e867684cf 0xd22145c4fb096a 0x7ee02e817703f6 0x7ec0bd81af02a9) (w 0x85412082670016 0x50c14d83c504ee 0xf414883c106be 0x4bc12f863b0362))) (w 0x12f83aa 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,129754990026866),(10,1058470171944542347),(12,113257348980766),(15,999503),(17,117661905838231),(18,127558852821160),(20,1974305),(24,2040049),(25,442401),(26,14630633502),(27,15704416366),(28,111611974221965),(31,8523368657784785199302),(34,936862535705043083),(35,896264160105914399),(36,101166882226333),(38,136355549880457),(43,62871706577759590912499848),(45,10536362014),(48,2039931),(55,1712216),(56,896279553872953431),(57,103365301502086),(58,43435675926559),(60,435803256506617749804300730504),(61,65289410557456870878118033),(62,15704481907),(63,1058466323519627465),(64,1058466323519627468),(65,136903291977842),(70,534854176828936409132123234440),(76,999534),(77,8486470661086043594866),(78,1080990364070690874),(84,14698479773),(87,4501523500381428228122),(88,131946831798330),(99,7711567773113227837576),(111,614090803631881119930512515220),(116,119857236664347),(117,16107815034),(118,136903694557298),(124,981870486713802783),(125,1117005965473726542),(126,534852967607865303783185719431),(127,1080912294382616608),(128,8634058125027579117706),(129,4243142982560129671199),(131,7718445115),(137,132506722181320),(138,14361845782),(139,10201727009),(140,1040445326866129038),(142,4501523517975896219679),(144,2028404386284037923462673126735878),(146,98967590600871),(147,94018043199622),(148,810742502202146832),(149,124804368777350),(150,8187928607),(151,1520411445427460211521667414114406814602761239120795713650),(152,95117554827398),(153,99515601338502),(157,194621209395299),(160,1080949680193675295),(161,15436406918),(163,120410952581174),(164,65288340659811394471993479),(165,74962256293718162583183475),(166,534853270134576201759936684176),(167,120410953375858),(168,99517816004722),(169,5387097863744825597983),(171,136905640812658),(172,1753174),(174,8523382164185218072690),(175,14630740088),(176,11544125578),(178,132506923581629),(179,981883686357368955),(180,1058470170803470504),(181,56826044448500371395133588),(182,1080994214576455824),(185,132506923434160),(186,16443154546),(190,999537),(193,1085496717980942542),(198,1085494517682217105),(201,134154512908402),(202,124259512541298),(203,129208120270962),(206,11289920815357093109778),(207,15705333875),(208,12081062034),(209,12081062003),(210,12013682803),(212,134705409843314),(213,981901281160478835),(215,101716369547403),(216,8892299034010014236811),(217,1712160),(218,936862535235272838),(219,1058466322848489614),(221,720928),(222,409872651033993247),(226,1058466316606365750),(227,118210990121095),(229,297135834677144667480610062360),(231,66528238960696),(232,846776247560437913),(234,118211795902578),(236,8375339773454902059063),(238,16174653597),(239,120410684416114),(240,851247403742085146),(243,118211661160562),(250,981902376980914234),(252,8255045664),(255,69519876230419211627192342),(262,508967238281003056),(263,655392),(265,136354006221005),(268,544992185599778838),(269,720976),(272,37177826652427865249013782),(273,132506923270320),(274,7527100332376132337812),(276,5368971295),(277,8670956116770867437683),(278,4464621033075656671287),(279,1062974317032202355),(280,14026473504),(282,986406529451376754),(284,15436898419),(287,1058472916428152946),(290,124259512524914),(291,5838725145),(292,1085496718316494962),(293,8670920087974452535410),(295,48383880593439),(296,7674638252319962136712),(297,8523413684425008275478),(298,1085496716705767562),(304,968391028141899890),(305,4243160997508596293663),(306,1085497266461343889),(308,1099007513775636594),(309,8043753311868605218931),(310,8523364152535823220878),(312,124259244089458),(313,1080992017700995275),(314,7583563793),(316,435806883542358030672054009992),(319,103915124400158),(321,62127709175878),(322,129207784661199),(323,495439944778039310),(324,1085496716705767622),(325,8855473103151311994970),(330,1080977723579564174),(334,1058473471284658290),(335,56631426072631),(337,132503232192542),(338,15436406927),(345,1085494517279621265),(346,15168348274),(347,986406525491798130),(350,7637591606047191334934),(352,1062978720179503218),(353,986407080079966322),(354,9003029041347177382002),(355,74962256311735308865028210),(356,8523382168583599734931),(357,124259378307186),(358,7969961827575354515570),(360,8080637785666051260531),(361,8080646800015688802418),(362,6107627552),(364,977399330801049742),(366,131951059271710),(367,129208119345182),(369,7382720571),(372,15704932475),(373,7583948832),(374,517963990832963606),(375,48384350666774),(376,128102769434758),(377,1058472920589344882),(387,1058472920589369458),(388,1819521877275213875),(389,8670956120073764454535),(392,136903762043084),(397,75263491412736369298186390),(399,136354877866023),(400,124258907996274),(402,986406526230118514),(403,62128313196576),(404,8188207183),(405,1058470171139219594),(407,14630674542),(408,15705137307),(411,66526359715872),(413,876603),(417,120410416431246),(418,136903694680178),(419,67076316872730),(420,131956831289383),(421,4501501008774590709819),(422,114363102060679),(423,10470252679),(424,8338910223695174844530),(425,1058472919582457970),(426,9150665986048996409375),(427,5906235424),(429,50033684897821),(430,5839020054),(431,131956629979247),(432,1099007517198532722),(435,16174653555),(436,118211795632242),(437,1117025214511464563),(438,15705358563),(439,8255332382),(441,69823546729544850863652978),(442,8043744285425212391538),(443,132505379938449),(444,136903694655602),(445,1062978718636040331),(447,1058473471284396146),(450,8120885280),(451,9150666051479267508390),(452,14630740083),(453,7718420534),(457,999531),(459,10537099379),(460,1085494518420791410),(461,115461405687922),(462,65288783413198209518993543),(465,1117012560395837527),(468,544997684231725112),(470,131957100691578),(472,2039918),(473,128653330300961),(474,16108044410),(475,1777696),(477,15705358458),(478,1974445),(488,7674638261116592070796),(489,14563278880),(492,544999332492271641),(496,128658296397854),(497,999527),(499,131956832059503),(503,65288783476248604570755208),(506,66528037625873),(525,109407313256470),(527,66528238559257),(534,103915124400275),(537,544999334170386520),(539,74962255937876061015900216),(540,8892371099301170503857),(542,770182610449481754),(546,1121530461661241528),(549,8892371095450262151313),(561,1040450825364299978),(569,14351864145614343323654),(570,8671005660219421368459),(572,1794261),(574,3318037),(578,3186995),(579,1085497268072161425),(580,80273610948638),(581,1638557),(582,8634112134683976319087),(583,1058472919313989746),(584,16376488109),(585,1058466323049865370),(586,56628540211242),(587,1080944184179867760),(591,119861197521010),(594,101166680875153),(595,10470162465),(597,396364600662482975),(601,537328847096122237376208683148),(606,120409946284167),(608,10470228001),(613,129758144512172),(618,136904970092658),(621,1053922586415644778),(630,128652525133840),(636,74962256289207965280682014),(641,1040455773166665935),(645,8523368657784717566090),(646,927821796849270862),(647,131957100691567),(648,614091105900292572029304602831),(649,981864992377716859),(650,391858252256043039),(652,8523413693231168536710),(674,128653330440220),(686,131955220676623),(687,1017933926738837618),(689,981902372550991895),(691,981868287690530839),(695,14698086433),(699,103365435662481),(705,119860592492571),(708,62129789829137),(710,101716369547399),(714,126458467934310),(715,1777873),(717,16108011631),(719,9187577530382676279444),(720,1117024659184681049),(721,94017909022854),(722,1058459725644046478),(724,119311441690777),(726,15704481859),(729,972895730972352647),(730,1040449725315334286),(731,977397681265098894),(732,116562259992721),(734,1085494517682487497),(735,517963990765625375),(736,15705260155),(737,131955220938833),(740,8486470663288824971398),(741,118211527385238),(742,8855418989583281020960),(744,12416606354),(745,132506923630800),(749,707150362641645626),(750,1040449725382910154),(751,517946396431925270),(752,124806650757288),(753,1794248),(754,136353803870262),(755,8855491076866481774624),(759,968388282987126926),(765,15436726383),(766,1080912294382583840),(769,986407629298909323),(773,1085494518957547689),(774,79173092532240),(776,4243161012903638130719),(777,16108044399),(779,131955691233424),(780,517946946456313882),(781,6494024117452704669832),(782,126458467663911),(787,1085481323207401670),(788,455612715245090992391564951686),(791,495422349840211985),(794,132505379938511),(796,1058466322848465038),(797,129207784038539),(798,132506923581610),(799,132506923171921),(800,8707709946598781632562),(801,127008761233542),(804,129207784521866),(805,4501523521823851372599),(806,16107815023),(807,252231819058208793),(808,544965794837291033),(809,517946396499173398),(810,1040455773166624934),(811,896276805899272230),(815,7969961830324536705174),(818,114363102093451),(820,1085485721589465289),(821,118211594494102),(822,986402131404865678),(823,9150670557827942711496),(824,118211594518678),(829,119310837670039),(831,302092130298515737634545066010),(833,1058466322915647686),(837,136905573990569),(839,553991138517336086),(840,120410617782426),(841,132506923524303),(842,127007620407462),(845,468430991934480439),(847,1040449725517127830),(850,129207784661197),(851,129207784562893),(853,62679277158430),(854,1053941280395296874),(855,55616491349509745386070151),(858,118761685926023),(860,8486466158589753508040),(863,126457662259239),(864,50033282474015),(866,132506722099345),(871,8671005660219488985293),(872,50032745603101),(874,1040450275608510671),(875,14563532854),(878,1058466322848006215),(880,15705358447),(881,1022384193340588082),(883,1040450275608486038),(885,1040449725651321031),(887,1040450275608436886),(888,132506990485703),(895,103915124400267),(896,118207567044679),(898,127008291610823),(899,127008761258150),(903,1085496717242679497),(909,1085496717980852429),(910,1121523315976560841),(911,136903761952921),(914,14228791496),(916,15705161839),(918,8486479672687237652682),(923,119860592861262),(924,11275657359),(925,14564286664),(926,1058466322915647623),(927,1058460275534078091),(928,1058460275534569670),(929,132506923507916),(931,12685041810),(935,9150666051479267909830),(936,130306356682952),(939,972895731106570441),(946,1085496716705767594),(948,132505849700559),(950,1022377595532795942),(952,116009685147786),(955,132504909906065),(956,132506923524272),(957,1085496716772876464),(958,1022377595465416742),(964,101716369547318),(965,1040451924674601159),(967,1098998170074448028),(968,13824901135),(971,70126183868681498328629382),(972,1085497268072161446),(973,968388282986668167),(974,127008760782983),(975,9150666052579047956630),(977,1049465171377447046),(978,1035947225669755014),(980,810742502202245148),(981,62871706577752443885592712),(982,1080962878159519856),(983,98967590600762),(984,127008760709191),(985,98967590600734),(989,119861130453138),(990,65289410570967669760229511),(992,85765799551007),(998,1085496716369961130),(999,932325396946477086),(1002,119856432111632),(1003,927827290380050463),(1005,1117024664621359272),(1008,128656685883470),(1009,15235260584),(1011,15704481822),(1013,15704481846),(1016,14630739998),(1018,119856968982552),(1019,14630740022),(1020,981883686357368922),(1021,132506923622569),(1022,136349643120698),(1023,98967925956720),(1026,1058470171944542346),(1027,981888633891168346),(1030,132506923581612),(1031,596757829619378413292138127536),(1034,6789194545029046280331),(1035,1080981568514555993),(1037,131949650665584),(1039,1117024663345430617),(1040,136347697217651),(1041,136353803870266),(1042,119857236893723),(1044,8855473063568490938479),(1046,86321931624585),(1049,56825306493165181198278796),(1050,113257952993358),(1051,131956026073200),(1052,120410953367702),(1053,1085484072322023622),(1055,8670956116774760267930),(1063,12416606359),(1066,1080983771161509969),(1070,131955220422686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253289,get4 s2253289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xf020fdc1970c85 0x168c12f82430ea2 0x24c097806d036a 0x2ec0fd824b03aa) (w 0x4be01182f505f2 0x9dc10a81d70889 0x97c31d83c10352 0x75403681b50b46)) (q (w 0x2ec12582f9025e 0x20543c7412f8046 0x6a40b687e3035e 0x18ec0d8803d0782) (w 0x4dc09c813304be 0x92c0ea8093025e 0x4be01182f90176 0x20a41df83c50b11))) (q (q (w 0x49c095800f092e 0xa6414b825f0c6a 0x24c05d81fb025e 0x92c01181d505f2) (w 0x274171828a801f 0x84247824b0b36 0x16cc0ea82f90c6a 0xbd4049800f017a)) (q (w 0x54c244400f8046 0x49e16d826a813b 0x8c17a82f9001e 0x4be2cd8098801f) (w 0x54e279810f098d 0x5b627d810f0999 0xa6c19e84a7041d 0xafc34185b90d06)))) (q (q (q (w 0x3e01182f9001e 0x1f43b886550759 0xbe441d83b483f7 0x8c0a7807d057e) (w 0x9740fd4241801e 0x53c007819f0482 0x123404c41fb8046 0x7ec31a834d0487)) (q (w 0x195403e82bf0126 0x67c120825d0ee2 0x7ee011814f001e 0x9b2120c3e10131) (w 0xfc3b8850b0d2a 0x49a01fc2f905ea 0x7ec01182f505f2 0x92e2e08098824f))) (q (q (w 0x92a12fc6950e49 0x7ec0ea81b10c26 0x8c17c8127001e 0x9ae31a834c84cf) (w 0x24c121801b0201 0x3c0fd85c105f2 0x49c0ea8267007e 0xc4c2db400f8046)) (q (w 0x3d4199402385ee 0x3c3ab403f84ba 0x49e00782fa8203 0xc05f81010915) (w 0x166c197839a8203 0x46c08480c70bba 0xfe0288257007e 0x6c401f803b0045))))) (q (q (q (q (w 0x34406785a90626 0x3c08082f70196 0xfe00180bd017e 0x127a063c1ab093d) (w 0x193419e80cb865e 0x33e001803f017e 0x46c0e9818b0091 0x8bc07a849e81a3)) (q (w 0xeac02886430212 0x19ec18c85a9062e 0xc17883f907de 0x44c1f74051814a) (w 0x31a017c003005e 0x38c11e82fb067a 0x1440178211062e 0x63c0c3800b014a))) (q (q (w 0xbe37f811b102a 0x1043e687290195 0x13c084804301ea 0x1bfc01780c9035e) (w 0x46c01f80cf01a2 0xbe00180bf017a 0x127a01fc3970131 0x4ac2e8803f0abe)) (q (w 0xbc05d850d07d6 0x2fc0ee858c8083 0x19540ff40418082 0x1e2409285e1017e) (w 0x7340e180ab000e 0x1aaa020c04103ba 0x452021c3e507d2 0xd2a027c54b016e)))) (q (q (q (w 0x16b4105820707ca 0xd72028c537075e 0x3c37340bd816e 0x32e18880c98daa) (w 0x33e0cb871b060d 0x192a068c2e11075 0x3d6104820b089a 0x1d6103820500e9)) (q (w 0x96c064822701a1 0x324144874281a3 0x2f42a58101844e 0x152205ec0510a9e) (w 0x33a03ac0bd00ea 0x2f606880c90712 0x2a203ac07509e9 0x19c2067c25b0cd2))) (q (q (w 0x199412a80f7011e 0x33e0a780cf0926 0xa7a068c0f50a6d 0x3d62a6820b040a) (w 0x814141407580ea 0x1d42a88549040e 0x65c14240758502 0x324165850281ef)) (q (w 0x1fc1694115832e 0x45407a407f8bc6 0x144068854f009e 0x13e03a854909ea) (w 0x8a2028c2590c91 0x118c06440758536 0x13e027852281a3 0x6ea07ac1970569)))))) (q (q (q (q (q (w 0x87404d4125821e 0x56204dc1e70602 0x6ae10b82270956 0x6be2e0814f1071) (w 0x6c610a83070ddd 0x6c41e6826f0581 0x6be0d7819704e2 0x1d020d8c1d505f9)) (q (w 0x5d41b041d58462 0x7ee2dc873e83bb 0x2620ffc2270e9d 0x10f41e142059036) (w 0x39428783e704b6 0x14c42a1819b1036 0x81e40d80990472 0xe142b5809b0bc5))) (q (q (w 0x23c04c80610b1e 0x434280409b840e 0x166c04d420789d6 0x184a04dc0f3040e) (w 0x15aa104c09b047e 0x193416485310cfe 0x150c280808f01ca 0x82610484650136)) (q (w 0x26c11f82e90132 0x26e1048205012a 0xc0c18a83d90b1d 0x72421b858e8413) (w 0xf9c1d884d30b1e 0x85410482cd06e6 0x134c0c9841d05ca 0x1a4419280b90122)))) (q (q (q (w 0x184a104c1df0136 0x18404c864d0926 0xe120efc1df0136 0x15ac2c7833d040e) (w 0x77e29881df0412 0x8262c3833b0a85 0x206c00486e31009 0x82424982b903be)) (q (w 0x77c2a1819b0136 0x11e02386828137 0x2a204dc09b0a61 0x8140ef42098e3a) (w 0x81604d864c83bf 0x82e0e981cd0f59 0xd120efc20503bd 0xc0c40b820583ae))) (q (q (w 0xac3d642118376 0x8a60eb80e306f2 0x1eb40a881570b3d 0x6241e8422f885a) (w 0x1c7c02a82a9045e 0x28441b80eb0452 0x12ec27581d7094a 0x43c088810d09a6)) (q (w 0x14040ef82110216 0x8460f9857680ab 0x8a625d81110375 0x1eb40a881750371) (w 0x2841148211085a 0x15440f835b09d6 0x54628081df0aea 0x18a4101808f02d5))))) (q (q (q (q (w 0x54409a84a503de 0x13ac08d80a1000a 0x15d402a881f06b6 0x1e209ac50103be) (w 0x14c084808f105a 0x6ec08884bb030a 0x4d40e9820b085a 0xd6c27580a10236)) (q (w 0x77c2ba8055103e 0x49426941358a02 0x140402a881f026a 0x127c34f812e80ab) (w 0x79c05c81df106e 0x140408784d300aa 0x2e417e41358376 0x4d418185a102a3))) (q (q (w 0x20a09ac05503ce 0x79c18182fd0122 0x542041c13500aa 0x20c09284d30632) (w 0x140402a81e7026a 0x6027800080ab 0x482041c04f08e5 0x85c3be404f809e)) (q (w 0xbe004802e8123 0x8b2063c0c70f75 0xf74143412187b6 0x4d612e866c824b) (w 0x54611386030191 0x177a0b5c25d0685 0x9d425641df816e 0x165c14941e78a62)))) (q (q (q (w 0xfd4282420b8f4a 0x8a628084a909fa 0x1a4116c33d094d 0x1b8401b422f826a) (w 0x34411c8015047f 0x572068c25d046a 0x2416883bb0f16 0x97419982db01a2)) (q (w 0x145410b862682bb 0x1fac3f385e30bce 0x8bc09a806902ba 0xccc15c80d102b2) (w 0x195c41d415d84ba 0x10c27e82dd027e 0xe1429a423589e2 0x20ec02387a3087e))) (q (q (w 0x20411a81590c6a 0x541b281a904f6 0x57401e83c106a6 0xb4419982b905b6) (w 0x1a411780d10012 0x206001825d026a 0x2040f381b3008d 0x541b2823502b2)) (q (w 0xb6c0ae803d06a6 0x2416883330572 0x4d4034822f01a2 0xec0b5400984ba) (w 0x63c3bd40098012 0xdec12a40158562 0x1ae201ec2a70792 0x102c1a340478c4e))))))) (q (q (q (q (q (q (w 0x20c184819d01de 0x27c23d847d090a 0x30c008808b05ae 0x6fc0d3810f018a) (w 0xc3c056864f083e 0x15840e484c88023 0xabc0c7817280d3 0x13fc27b85010103)) (q (w 0xfac1f280c1022e 0x1402041c10f07be 0x88a045c4bb0222 0xf9427f809f83fa) (w 0x16408440ad84fe 0x5842448765011e 0xa8c0528629005e 0x42c0568203030e))) (q (q (w 0x13fc1f584f7022e 0x89202cc27f07ca 0x6e43b282e504d6 0x61c1518161014a) (w 0x1632056c0030406 0x140d280ad06ce 0x45c085827f00b2 0xf9427f83eb09ee)) (q (w 0x13fc27e87fb0086 0x12e202cc3e907ca 0xfa425b83e50ff6 0x7bc0f58128815b) (w 0x1d041a682248187 0xfe42658383036a 0x44c0a640c587f6 0x29406285d30556)))) (q (q (q (w 0x42c10181870252 0x30c04f80c3022e 0x12e425b84b1015a 0xfa404580590222) (w 0x129c1f283eb07be 0x27e0cb832080b3 0x42056c19b0ca1 0x29c10a401186b6)) (q (w 0x3163e084f28187 0x3460f28263098d 0x3be087805b0981 0x131a041c0830131) (w 0x44e01884d3020e 0xfa42688115099d 0x15bc3fa411587ca 0x454264413581de))) (q (q (w 0x3bc09a809907d6 0x134209ac107022b 0x134c0c783930446 0x130c0688117026a) (w 0x133408a83890066 0x3460a980ef0ade 0x92077c44d0131 0x8440684025832e)) (q (w 0x25c06b82fc822b 0x34029883300f2 0x122a03cc0b90142 0x165c3d5407b80f6) (w 0x25e03d85a901ae 0x41406385b90111 0x29c06a80d305fa 0x80c0e68079012e))))) (q (q (q (q (w 0x144c0be87ac812f 0x2ec01780410262 0x80c0e68079012e 0xcf408a810b01a2) (w 0x2ec357404183e6 0x3741a085a880f3 0x31e05280b9012f 0x31c099802f012d)) (q (w 0x1e60e680a500f2 0x17843d781070329 0x25c2898098812f 0x2c003800d07be) (w 0x42c06880790ffe 0x360208185022a 0x1063d4810d0f65 0x16a406b859700ad))) (q (q (w 0x8dc1ea821480af 0x12c30d808902de 0xbf417d8131019a 0xb8c07c404b8d6a) (w 0xda40254079829e 0x1e417e80b9109e 0x80c1de80570282 0x10408584df030a)) (q (w 0x43400680d10aee 0x1e61e582648097 0xfac27583b309c2 0x43402583df07ca) (w 0x3442bb8041030a 0x1e427b404b801a 0xf7c1f584ff0a02 0xb0a03cc18507ca)))) (q (q (q (w 0x48427e40978e0a 0x1fc41618097042e 0xcc02b80ef0132 0x1e410181d70a0a) (w 0x10408580c5030a 0x12c00680d10aee 0x15c1de850080af 0x3442bb80410096)) (q (w 0x15e0fb804b801a 0x3b203cc1f10095 0x28c3a340c78632 0x28e04680e306d2) (w 0x177405c879f0f2d 0x1e6c04380390f9e 0x62414d885d04a2 0x178c3f840398056))) (q (q (w 0x10c05183170132 0x3408587b30056 0x34402b80790096 0x11e4181808c819b) (w 0xe430c88250436 0x1ecc062802b03ca 0x1e4025800d0216 0xcc06680d100ae)) (q (w 0x20343fd82388073 0x1a2c214808c81ab 0x13fc06a80390632 0xac06280cd0676) (w 0x42c02b80790f66 0x50401cc00d01a2 0xe4c1d94057801a 0x15c0d180d505d2)))))) (q (q (q (q (q (w 0x12c0f8800d0082 0x50c001827880af 0x3361d28155054a 0x3561e681970995) (w 0x33406a85450131 0x31c18b85a907be 0x62401581d30146 0x43427581f10082)) (q (w 0x12c00680d10216 0x28a01cc0570072 0xac0e987770b52 0xe40c780790082) (w 0x344085804b00ae 0x7b4101402b801a 0xac0e6810b031e 0x5f4103403981a2))) (q (q (w 0x38a020c00d0072 0x53c0168193035a 0x312025c1750bc6 0x16a402580f908a6) (w 0xe40a0801304f6 0x34401581cd03da 0x36085800d0082 0x1fc42f183170095)) (q (w 0x42c020800d06de 0x36068802b039a 0x8e2da80230191 0x4e409b80290321) (w 0x3425381eb0406 0xae08580d1039a 0x34405c802f0139 0x262017c00d094e)))) (q (q (q (w 0x2ec3de403980b2 0x8f417f4041862e 0x10401780db0097 0x34408580a9062e) (w 0x12a02bc00d094e 0x129c068848b062e 0x1b2025c02f001a 0x1cec2cb82950cca)) (q (w 0x16a413e8109062e 0x3640fb84a701b6 0x344006802f0096 0xe2401c406d8216) (w 0x15c202806d093e 0x36c2d4827b0b2e 0x34085802f0096 0x10043ed405781a2))) (q (q (w 0x3640eb81d300ae 0x36c2d4827b0b2e 0x344017810b0096 0xbc02580d903fa) (w 0x122a025c0d10216 0x344085804b0082 0x4a2020c00d094e 0x62c0c382a30222)) (q (w 0x1c005809c8097 0x7cc1de820303a6 0xac02584a70216 0x129c06880410142) (w 0x2ec0174007801a 0x16c253400b81a2 0x8740da402b801a 0x122c24f81c70b96))))) (q (q (q (q (w 0x4442578107045a 0x1c005808b0056 0x1e068800d094e 0xc02005c1450395) (w 0x1702006c2ff05b2 0xbe1d9802b867a 0x161a00dc01b017d 0x16e41bb855b0652)) (q (w 0x80c0c783b48083 0x42c02986ad039a 0x12e0f98577005e 0xa5a00dc01b0965) (w 0x1dc27f820b0356 0x14bc00d80d9004e 0x2fc06e401b8662 0x156a029c4a50292))) (q (q (w 0xc0c2cb801b0652 0x2942c3883300a6 0x129410186ad031e 0x15dc003802f0216) (w 0x94200dc04b03e6 0x136a029c59701ae 0x1bc04280fd0076 0x12c085883300a6)) (q (w 0x5640eb858b060a 0x7343568185000e 0xee0f985770036 0x29c06980410111) (w 0x73435681850076 0x15dc017810b0036 0x1ea00dc04b03e6 0x734356818500a6)))) (q (q (q (w 0xbb40ab403b8aee 0x1ab418182130372 0xec252822501ba 0x23c27f8573016e) (w 0x28441980f3012a 0x7cc2bb804b0036 0x14bc00381590216 0x6c04184d08037)) (q (w 0xecc0178039005e 0x8fc06487288037 0x7c2ad402f806e 0xc4c0cf807d0a06) (w 0x1f41f1402f805e 0x15fa017c02f0afe 0x6542e0403987c6 0xe61b6802f0072))) (q (q (w 0x54415b80b90255 0x53c39480230d3e 0xbc1cc4023832a 0x26401186130072) (w 0x25a011c039005e 0x8c2e085e3062e 0x6ea011c039005e 0x8142c5402f8036)) (q (w 0xbc1818039860a 0x150201dc0230ad2 0x15cc01d82bb0d82 0xee27f80230ad2) (w 0x7041c281e90015 0x39c0818619015e 0x15ec28b833d09d2 0x15a405b80c10036)))))))) (q (q (q (q (q (q (q (w 0x1f401d84ff0046 0x2e29785410336 0x2c01180390ad1 0x322005c02f0606) (w 0xc43094023876e 0x6ea017c0610132 0x1344017858b061e 0x60a005c01b0016)) (q (w 0xbb429e402f832e 0x56408e83a28073 0x10619385808077 0x6ea025c1f50a8d) (w 0x71429240539046 0xe142b04057816e 0x4ec000849880b7 0x9c04980be8003))) (q (q (w 0xb52013c0e301ba 0x1c4148406d860a 0x6f41ab824d0536 0x324411406f8576) (w 0xec30840718606 0xee29a838902b2 0x1d0203bc3d30191 0x1de03b85a90536)) (q (w 0x56203cc1ff0191 0x30c06f407b870a 0xc1c0cb837f0e0e 0xaa4022832a8107) (w 0x21619e84e0808b 0x2261e384870bc5 0x3242ee83030461 0x65c122408b84b6)))) (q (q (q (w 0x87c1568290811f 0x25612d80a90127 0x56204bc3850a8d 0x27605580b7064a) (w 0x2862dc85ef0429 0x28e1b682710a21 0x852053c23b0cdd 0xf410e87430362)) (q (w 0x174a006c0a3001a 0x19ba051c3c7014e 0x139a053c3c70e1e 0x86402040af867a) (w 0x17436e4041860a 0x1da437880468173 0x96c03f83c70bc6 0x2ee03f807a808f))) (q (q (w 0x14e205fc5a90cbd 0xbac29c40b18162 0x20340b182228183 0x1732061c1650c7a) (w 0x155404c85c1005e 0x3fa063c2e30746 0x208c29c824b005e 0xec424f8159018e)) (q (w 0xafc37540c7865e 0x1832066c2fd05fe 0x1f405882a10112 0x31c0778099041e) (w 0x22441a80988113 0x2240d7801e8113 0x3ec05580b702b2 0x2ac05b8159035e))))) (q (q (q (q (w 0x76c0e040b18112 0xc02840d182f2 0x4f43838519042a 0x65c047819501a2) (w 0x178a001c4510016 0xa84276818f0566 0xbac10781970a86 0x19c0018053032a)) (q (w 0x2c40638089025a 0xb40ee808c8007 0xae40e18069023e 0x93c34781bf0b86) (w 0xc14383813d067a 0x1a940ac8307042a 0x65c0478249032a 0xc2b080990fc2))) (q (q (w 0xec406380890162 0x17f2028c38b0007 0x179404c87eb0492 0xc02881470a4a) (w 0x1f2001c3b1018e 0x14600180990116 0x56404c83851041 0x1461d8832f00a2)) (q (w 0x2643fb80f70fd5 0x2a034c0510006 0x22604c845101ee 0x56404b80510006) (w 0xbba045c0030046 0x65c15e879d0f62 0xc18280990b82 0x15e403480b700a2)))) (q (q (q (w 0x1a60ac808b05c6 0x1cc00282cf013d 0x1a9c061833f0106 0x7cc2e0811b032e) (w 0x91c02580990fea 0x1a40ac80510006 0xbcc16340058116 0x89c06485c1017a)) (q (w 0x14404580050132 0x14d2001c3b10006 0xf94005400580f6 0x39415c84928097) (w 0x5c41b281e3081e 0x77c0258465050a 0x140cd81590006 0x1407b804a800b))) (q (q (w 0x1601180530006 0x1400183eb00b5 0x182c012402382b2 0x9243944051872a) (w 0x14326405b8c9a 0x8403940698006 0x88c2f182010f32 0x1fec3a187e3019a)) (q (w 0x1ca419c83c706d6 0x1a4001805b0046 0x17415e4005800a 0xe8c182803a8047) (w 0x134a01dc1590376 0x3242c780ad00ee 0xf7c0a5819f044e 0xc01d80c90dae)))))) (q (q (q (q (q (w 0xf7c2a1403b800a 0xd5201dc0030076 0xc1a02dc15907be 0x16c00140698426) (w 0x16c1af807880b7 0x14a201dc03b0006 0x56429085e500de 0x18441c2857880b7)) (q (w 0x1bc2df83a280df 0x1be0ac800500b6 0x2dc03780710071 0xe6002815900b6) (w 0x67c21c8231101d 0x1408080c90606 0x30a01cc0390076 0xf94005805b832e))) (q (q (w 0xe601c803b0006 0x60c1b287e30c81 0x1ca423283c70ff6 0x1429c819b0c9a) (w 0xe400183eb0a4a 0x193401787288077 0x1400180390076 0x7430b825e800b)) (q (w 0x4ac115873d00d6 0x184c1ef82850136 0xc32680030012 0x32c18181d4805f) (w 0x16fc0ac80c9044e 0x184c1ef85750a86 0x19340028003005e 0xbe00280310006)))) (q (q (q (w 0xe61af82850c25 0xbc1af84d50c25 0x140188003000a 0x1630980368007) (w 0x18e441f806b0bb5 0x44425781ab0126 0xc8c0198071018a 0x8aa017c0ef04b6)) (q (w 0x26c24b805900d6 0x24017803787be 0x15d2002c0050006 0xcbc1ef85430b7e) (w 0xc0038159000a 0xc6c2db80e0800b 0x190c0108017003a 0x2540cf4017871a))) (q (q (w 0x31408884af0412 0x184a00ec00301de 0x14001801d006e 0xec400240098012) (w 0x85c0ec8016803b 0x43c08981d70a2a 0x150c2ba82070576 0x564085801d07be)) (q (w 0x140018033000e 0x113407540058012 0xe5c0754009800a 0x140018009018a) (w 0x261f2801a800b 0xabc36283830d05 0x5c05484a6802f 0x2412d82850b7a))))) (q (q (q (q (w 0x5e002800301de 0x70c0b881e10405 0x138200dc65303be 0x164086818f0896) (w 0x1407783eb002e 0x7440b640178006 0x42c07887f9100e 0x2dc085801a803b)) (q (w 0xcc226800702b2 0x6c00e80e88037 0x6340c782650796 0xc00280ef0012) (w 0x164077401d802e 0x160c00d40218006 0x5c010818f003a 0xc00280ef07d6))) (q (q (w 0x5c01f80c4802f 0xabc0b9401b8006 0x6c00483eb0a72 0x5c08884af031e) (w 0x2a002c0050006 0x14044401788a2 0x190a00dc0050072 0x192408c806b051e)) (q (w 0xcfc02281fb042a 0x170407c8197003b 0x14001809908a6 0x4443ea40218036) (w 0x6c00180210132 0x17440d680268043 0xc1c1a881a1013e 0x164269804500aa)))) (q (q (q (w 0xd7c30983df021e 0x1400180070216 0x26200dc01b0042 0xcf43eb4021802e) (w 0x1c1c09e80d100ce 0x23c04c86a5042a 0x1c0ac8033016e 0x840cb801b0006)) (q (w 0x1ce40434027800a 0xe1c1398185009a 0x15dc0b48375004a 0x5b416287d502ea) (w 0x3e40f9833f0222 0x9c04c806108a6 0x1c0858021032e 0x193400d80050006))) (q (q (w 0x65c028401b8036 0x1402d8020804b 0x3d410a40218036 0x240128059002a) (w 0x8400d80050006 0x5419e80c4802b 0x24125801b8006 0x7425740218006)) (q (w 0x65c00180c50222 0x7600a80050042 0x190c02681c30739 0x85c247829d04a6) (w 0x5f4030822100d2 0x6c29e801d0a72 0xcc05b810b0a86 0x540a9800702b2))))))) (q (q (q (q (q (q (w 0x1401081970006 0x1401081970186 0x1600b83ad0007 0x12540c0817f009d) (w 0x60918000802b 0x4ba00dc5a50141 0x1fc2e4401d8006 0x53c33580a9069e)) (q (w 0x5640558003013a 0x1c041ab4021816e 0x155442a8067024a 0x5e40ad8000804b) (w 0x6c3ea402786fa 0x94013805d00be 0x159c30e839104c2 0x842ca883702be))) (q (q (w 0x2dc05980b502b2 0x114c22683af0156 0xc002859b003a 0xd2417586be8037) (w 0x15642ab80148043 0x194031855d03b6 0x5606881c100ce 0x86226807f0042)) (q (w 0x5418f80410d7d 0xe0405c80d0802b 0xe141b28585063e 0x840ac8015050a) (w 0x200ac0610b36 0xdf403280630332 0x18741c880d10382 0x542ca883702be)))) (q (q (q (w 0x166c00283af0036 0x74229844d0006 0x14d40a3807a8003 0x113403080010fee) (w 0xcf41454001803a 0x114c2328003094e 0x15c200ac001003a 0x1cda00dc003015e)) (q (w 0xc2c1194021810a 0x960db8639042a 0xcfc2dc841b052d 0x169401280f90746) (w 0x34402e80670042 0x43400a801b027e 0x1c0ac80b70006 0x114c03084650066))) (q (q (w 0x60028001003a 0x30a002c3930015 0xc00280010472 0x5603a80ce8017) (w 0x3417f828d0145 0x3c03a80a6801b 0x540188743001a 0xc04c85fb007a)) (q (w 0x2e0058001000a 0x5641c280310b09 0xc04c83e90016 0x2404c400b8002) (w 0x16404085fa8013 0x400180050132 0x15c2b140058016 0x1d0c006400b82b2))))) (q (q (q (q (w 0x6e0238562801b 0x53c2e4866b0979 0x127c0558003064a 0x114c226800b089a) (w 0x18400a800c8017 0x2c00d800d807a 0x114c22680030156 0x187403380d08017)) (q (w 0x114c23287f70e6e 0x1f8c00985e08037 0x30c3bc818b030e 0xc00d8013878e) (w 0x1400b800b089a 0x24417d401b8002 0x187400780c30e86 0x119400a800d0b2a))) (q (q (w 0x8c068400f807a 0x11c3fb861d0746 0x2c00d800f02b2 0x18422684650006) (w 0x4002801708a6 0x14fa000c0010052 0x16000800307c6 0x2e11c82850711)) (q (w 0x2fa007c76d0509 0x85410e85a9024e 0x1ff40e48010802b 0x462a38509098e) (w 0x14c35382710029 0x14f4008837d06ca 0x184232800b001e 0x304008c53f027e)))) (q (q (q (w 0x1842a385430722 0x429f8521000a 0x65402940158006 0x541b685c100fa) (w 0x1403080010006 0x59c0e184a4802b 0xe5c20e8175039e 0x73439680e28037)) (q (w 0x117413483b9014a 0x854016801b058a 0xcfc2bb85b90d9e 0x119409f800f03e6) (w 0xc29f85430722 0x1840a9810b0a8e 0x4442578521000e 0x400a80c5072e))) (q (q (w 0x86429c401b800a 0xc29f801b003b 0x56405b80610a8e 0x400a8521000e) (w 0x54062802b000a 0x56200ac0050002 0x148405580b7001a 0x1400580150002)) (q (w 0x10c419b400b8006 0x5ec201829b037e 0xe3c36284af0c5e 0x14fc09f800b0022) (w 0x151c23285210006 0x54000800500c2 0x5ec31f81f88017 0x14fc09f879102ee)))))) (q (q (q (q (w 0x1423285210006 0x2e000800b002a 0x2dc25780810039 0x2c00381590222) (w 0x151c29080030a7e 0x54000800500c2 0x56403080968017 0x1403e85c1032a)) (q (w 0x4001800b06da 0x2ea000c0150052 0x43f3850506de 0xe00087f100c2) (w 0x1600083df0a01 0x12c00180990d26 0x13f2005c0030132 0x1b40ac400d87d2))) (q (q (w 0x13ec40682390202 0x10c00080310a0a 0x2640008005077a 0x264025800b0006) (w 0x7c27b40038006 0x16000836f0006 0x428082eb09ed 0x2c00980348017)) (q (w 0x262005c0010032 0x43f380010032 0xe00180050016 0x3a002c00702b1) (w 0x14041c883db027e 0x2e00084fd0a0a 0x14005869b09ed 0x13f428285010722)))) (q (q (q (w 0x1362005c0030002 0x834368817b0092 0xefc32483c5049a 0xdf423a836502c2) (w 0x124409f822909f2 0xea421981c3083a 0xf6c1c8800b09f6 0x13cc003810b0a02)) (q (w 0x4282830509fa 0xa002c003000a 0x262002c0050052 0x40028061001a) (w 0x1400b8240800b 0x5f2002c00109e6 0x400282df06de 0x140148500800b))) (w 0x22002c0010006 0xc00080050fce 0x401980028003 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h23 h48 h59 h91 h95 h96 h97 h110 h112 h114 h126 h143
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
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
  have u212 := (R u143 Z3464 143)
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
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2253289 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 (R u95 Z1640 95) 96),(R (R Z2909 u119 119) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨Z401,Z1958,Z3489,Z401⟩,⟨(R u110 Z706 110),(R (R Z2222 u111 111) u123 123),(R Z3977 u79 79),(R u110 Z706 110)⟩,⟨(R u23 Z1189 23),(R (R Z2620 u59 59) u179 179),Z4154,(R u23 Z1189 23)⟩⟩,⟨⟨(R u65 Z128 65),Z1780,(R u126 Z2992 126),(R u65 Z128 65)⟩,⟨Z486,(R u48 Z2020 48),Z3866,Z486⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2271 u112 112),(R (R Z4034 u91 91) u93 93),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1282 u91 91) u93 93),Z2692,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),(R u65 Z237 65)⟩,⟨Z565,Z2093,Z3918,Z565⟩,⟨(R (R Z964 u87 87) u91 91),(R u126 (R u110 Z2375 110) 126),(R Z4060 u93 93),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2750 u119 119) u125 125),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u23 Z310 23),Z1898,(R u63 Z3234 63),(R u23 Z310 23)⟩,⟨Z616,(R u110 (R u98 Z2154 98) 110),Z3949,Z616⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R u48 Z2460 48) u176 176),Z4112,(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z1471 u31 31) u157 157),(R u63 Z2817 63),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1668 1) 34),Z2919,(R u65 Z28 65)⟩,⟨Z405,(R Z1984 u167 167),Z3613,Z405⟩,⟨Z718,Z2233,(R Z3985 u93 93),Z718⟩,⟨(R u96 Z1225 96),(R Z2643 u119 119),Z4159,(R u96 Z1225 96)⟩⟩,⟨⟨Z176,Z1790,(R u126 Z3003 126),Z176⟩,⟨(R Z510 u66 66),Z2041,(R Z3897 u79 79),(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2300 u46 46) u173 173),(R Z4040 u91 91),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1316 82),(R Z2696 u114 114),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z275,(R u98 Z1841 98),(R u63 Z3135 63),Z275⟩,⟨Z594,Z2103,Z3928,Z594⟩,⟨(R u82 Z998 82),(R u63 (R u48 Z2390 48) 63),Z4079,(R u82 Z998 82)⟩,⟨Z1404,Z2782,Z1404,Z1404⟩⟩,⟨⟨Z330,(R u34 Z1906 34),(R u63 Z3244 63),Z330⟩,⟨Z622,Z2170,Z3956,Z622⟩,⟨(R u82 Z1109 82),Z2513,Z4119,(R u82 Z1109 82)⟩,⟨Z1508,(R u63 (R u23 Z2824 23) 63),Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u98 Z1736 98),Z2946,(R u1 Z91 1)⟩,⟨(R u65 Z446 65),(R (R Z2005 u111 111) u119 119),Z3661,(R u65 Z446 65)⟩,⟨(R u48 Z786 48),Z2252,Z3996,(R u48 Z786 48)⟩,⟨(R Z1231 u87 87),Z2652,Z4165,(R Z1231 u87 87)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1795 u97 97),Z3091,(R Z191 u66 66)⟩,⟨Z522,Z2053,Z3906,Z522⟩,⟨(R u82 Z902 82),(R u110 Z2311 110),(R Z4046 u91 91),(R u82 Z902 82)⟩,⟨(R u82 Z1325 82),Z2719,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z282,Z1875,(R u63 Z3139 63),Z282⟩,⟨Z601,(R Z2114 u97 97),Z3935,Z601⟩,⟨(R u82 Z1011 82),(R u63 Z2398 63),Z4095,(R u82 Z1011 82)⟩,⟨Z1436,(R u126 Z2793 126),Z1436,Z1436⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R u98 Z1937 98),(R u63 (R u48 Z3272 48) 63),(R (R Z351 u79 79) u87 87)⟩,⟨Z634,(R (R Z2196 u59 59) u171 171),(R (R Z3964 u79 79) u91 91),Z634⟩,⟨(R u23 Z1142 23),(R (R Z2539 u97 97) u114 114),Z4127,(R u23 Z1142 23)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z2881 u184 184),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1763,(R (R Z2961 u123 123) u125 125),(R u65 Z118 65)⟩,⟨(R u65 Z452 65),(R (R Z2010 u111 111) u119 119),Z3774,(R u65 Z452 65)⟩,⟨Z814,Z2259,Z4008,Z814⟩,⟨Z1247,Z2681,Z1247,Z1247⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1827 98),(R (R Z3096 u59 59) u188 188),(R u65 Z227 65)⟩,⟨Z542,Z2064,Z3913,Z542⟩,⟨(R u82 Z910 82),(R u126 (R u110 Z2363 110) 126),(R Z4053 u93 93),(R u82 Z910 82)⟩,⟨Z1337,Z2732,Z1337,Z1337⟩⟩,⟨⟨(R Z296 u66 66),Z1886,(R u126 (R u110 Z3222 110) 126),(R Z296 u66 66)⟩,⟨Z612,(R u98 Z2145 98),(R Z3940 u79 79),Z612⟩,⟨(R u23 Z1025 23),(R (R u48 (R Z2456 u46 46) 48) u176 176),Z4108,(R u23 Z1025 23)⟩,⟨Z1440,(R u63 Z2808 63),Z1440,Z1440⟩⟩,⟨⟨Z391,(R u98 Z1944 98),Z3328,Z391⟩,⟨(R (R Z670 u79 79) u93 93),Z2211,(R Z3970 u79 79),(R (R Z670 u79 79) u93 93)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u151 151),Z2594,Z4131,(R (R (R u23 Z1155 23) u31 31) u151 151)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z2898,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u96 Z1658 96) u128 128),(R (R Z2910 u119 119) u128 128),(R u65 Z24 65)⟩,⟨Z402,(R Z1979 u167 167),Z3496,Z402⟩,⟨Z714,Z2223,(R Z3978 u79 79),Z714⟩,⟨(R u23 Z1192 23),Z2623,Z4155,(R u23 Z1192 23)⟩⟩,⟨⟨(R u65 Z129 65),Z1781,Z2995,(R u65 Z129 65)⟩,⟨Z489,Z2021,Z3868,Z489⟩,⟨(R u18 (R u1 Z840 1) 18),Z2276,(R Z4036 u91 91),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1283 u91 91) u93 93),Z2693,(R (R Z1283 u91 91) u93 93),(R (R Z1283 u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1838 98),(R (R Z3120 u123 123) u128 128),(R u65 Z238 65)⟩,⟨(R Z588 u140 140),Z2096,(R Z3919 u79 79),(R Z588 u140 140)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R u110 Z2377 110) u112 112),(R Z4061 u93 93),(R (R Z969 u87 87) u91 91)⟩,⟨Z1394,(R (R Z2752 u119 119) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R u23 Z314 23),(R Z1900 u97 97),(R u63 Z3235 63),(R u23 Z314 23)⟩,⟨Z617,(R u98 Z2157 98),Z3950,Z617⟩,⟨(R u82 Z1103 82),(R (R u48 (R Z2461 u46 46) 48) u176 176),Z4114,(R u82 Z1103 82)⟩,⟨(R (R Z1473 u31 31) u157 157),(R u63 Z2820 63),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1669 1) 34),Z2922,(R u65 Z29 65)⟩,⟨(R u1 Z414 1),Z1988,Z3632,(R u1 Z414 1)⟩,⟨Z777,(R u48 Z2235 48),(R Z3986 u93 93),Z777⟩,⟨(R u96 Z1226 96),(R (R Z2645 u119 119) u123 123),Z4160,(R u96 Z1226 96)⟩⟩,⟨⟨Z184,Z1791,(R u126 Z3004 126),Z184⟩,⟨Z512,Z2043,Z3899,Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2302 u173 173),(R Z4042 u91 91),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1319 82),(R Z2697 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z276,Z1850,(R u63 Z3136 63),Z276⟩,⟨Z595,Z2106,Z3929,Z595⟩,⟨(R u82 Z1000 82),(R u63 (R u48 Z2392 48) 63),Z4081,(R u82 Z1000 82)⟩,⟨(R Z1420 u32 32),Z2783,(R Z1420 u32 32),(R Z1420 u32 32)⟩⟩,⟨⟨Z333,(R u34 Z1911 34),(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191),Z333⟩,⟨Z625,(R (R Z2191 u59 59) u171 171),Z3957,Z625⟩,⟨(R u82 Z1114 82),Z2525,Z4120,(R u82 Z1114 82)⟩,⟨(R u96 Z1538 96),(R u63 (R u23 Z2826 23) 63),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1739 98),Z2947,(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R Z2006 u111 111),Z3697,(R u65 Z447 65)⟩,⟨(R u48 Z790 48),Z2253,Z3998,(R u48 Z790 48)⟩,⟨Z1235,Z2678,Z1235,Z1235⟩⟩,⟨⟨Z194,(R Z1796 u97 97),(R (R Z3092 u59 59) u188 188),Z194⟩,⟨Z524,Z2056,Z3907,Z524⟩,⟨(R u82 Z903 82),(R (R Z2328 u111 111) u125 125),(R Z4047 u91 91),(R u82 Z903 82)⟩,⟨(R u82 Z1329 82),(R Z2722 u181 181),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z287,Z1880,(R u63 Z3140 63),Z287⟩,⟨Z605,(R Z2115 u97 97),Z3936,Z605⟩,⟨(R u82 Z1012 82),(R u63 Z2399 63),Z4103,(R u82 Z1012 82)⟩,⟨(R u96 Z1437 96),(R u126 Z2794 126),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R u98 Z1938 98),Z3317,(R (R Z352 u79 79) u87 87)⟩,⟨Z651,Z2198,(R (R Z3965 u79 79) u93 93),Z651⟩,⟨(R (R (R u23 Z1151 23) u31 31) u151 151),(R u34 (R u18 Z2551 18) 34),Z4128,(R (R (R u23 Z1151 23) u31 31) u151 151)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z2883 u184 184),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1768,(R (R Z2964 u123 123) u125 125),(R u65 Z125 65)⟩,⟨Z460,Z2011,Z3823,Z460⟩,⟨(R u96 Z815 96),Z2265,Z4010,(R u96 Z815 96)⟩,⟨Z1248,Z2682,Z1248,Z1248⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1828 98),Z3111,(R u65 Z231 65)⟩,⟨Z547,Z2076,Z3914,Z547⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u110 Z2364 110),(R Z4054 u93 93),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2736,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R Z298 u66 66),Z1892,(R u126 (R u110 Z3223 110) 126),(R Z298 u66 66)⟩,⟨Z613,(R u110 (R u98 Z2148 98) 110),Z3942,Z613⟩,⟨(R u23 Z1037 23),(R (R u48 (R Z2457 u46 46) 48) u176 176),Z4109,(R u23 Z1037 23)⟩,⟨Z1465,(R u63 Z2811 63),Z1465,Z1465⟩⟩,⟨⟨Z395,(R u110 (R u98 Z1948 98) 110),Z3412,Z395⟩,⟨(R (R Z694 u46 46) u142 142),(R (R Z2217 u111 111) u123 123),(R Z3971 u79 79),(R (R Z694 u46 46) u142 142)⟩,⟨Z1182,(R (R Z2615 u59 59) u179 179),Z4143,Z1182⟩,⟨(R u96 (R u95 Z1635 95) 96),Z2904,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1663 1) 34),(R Z2911 u128 128),(R u65 Z25 65)⟩,⟨Z403,(R Z1982 u167 167),Z3553,Z403⟩,⟨(R u110 Z715 110),(R u48 Z2229 48),(R Z3979 u79 79),(R u110 Z715 110)⟩,⟨(R u96 Z1222 96),(R (R Z2641 u119 119) u123 123),Z4156,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1782,(R u126 Z2997 126),(R u65 Z130 65)⟩,⟨Z497,(R u48 Z2031 48),Z3895,Z497⟩,⟨(R u82 (R u65 Z859 65) 82),Z2293,(R Z4038 u91 91),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1287 u91 91) u93 93),(R Z2694 u114 114),(R (R Z1287 u91 91) u93 93),(R (R Z1287 u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1839 98),(R Z3121 u123 123),(R u65 Z239 65)⟩,⟨(R Z590 u140 140),Z2100,(R Z3923 u91 91),(R Z590 u140 140)⟩,⟨(R u18 Z972 18),(R u63 (R u48 Z2385 48) 63),(R Z4062 u93 93),(R u18 Z972 18)⟩,⟨Z1398,Z2753,Z1398,Z1398⟩⟩,⟨⟨(R u23 Z317 23),(R Z1903 u97 97),(R u63 Z3238 63),(R u23 Z317 23)⟩,⟨Z618,(R u110 (R u98 Z2160 98) 110),Z3951,Z618⟩,⟨(R u82 Z1107 82),Z2488,Z4116,(R u82 Z1107 82)⟩,⟨Z1500,(R u63 (R u23 Z2821 23) 63),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2934 u59 59) u185 185),(R u65 Z31 65)⟩,⟨(R u65 Z434 65),Z1991,Z3633,(R u65 Z434 65)⟩,⟨(R u48 Z781 48),(R u48 Z2240 48),Z3994,(R u48 Z781 48)⟩,⟨Z1227,(R (R Z2646 u119 119) u123 123),Z4162,Z1227⟩⟩,⟨⟨Z185,Z1792,Z3007,Z185⟩,⟨Z518,Z2044,(R Z3901 u91 91),Z518⟩,⟨(R u18 (R Z900 u2 2) 18),(R u110 Z2307 110),(R Z4044 u91 91),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1322 82),(R Z2699 u114 114),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z277,Z1852,(R u63 Z3137 63),Z277⟩,⟨Z599,Z2109,Z3930,Z599⟩,⟨(R u82 Z1007 82),(R u63 Z2394 63),Z4091,(R u82 Z1007 82)⟩,⟨(R u96 Z1432 96),(R u126 Z2787 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u98 Z1932 98),(R u63 Z3269 63),(R (R Z347 u79 79) u87 87)⟩,⟨Z628,(R (R Z2193 u59 59) u171 171),Z3958,Z628⟩,⟨(R u82 Z1115 82),(R (R Z2537 u97 97) u114 114),Z4121,(R u82 Z1115 82)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z2859,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2959 u123 123) u125 125),(R u65 Z116 65)⟩,⟨(R u65 Z449 65),(R (R Z2008 u111 111) u119 119),Z3756,(R u65 Z449 65)⟩,⟨(R u48 Z792 48),Z2257,Z4006,(R u48 Z792 48)⟩,⟨Z1236,Z2679,Z1236,Z1236⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z1802 34),(R (R Z3093 u59 59) u188 188),(R u65 Z221 65)⟩,⟨Z529,(R Z2058 u112 112),Z3908,Z529⟩,⟨(R u82 Z906 82),(R u126 (R u110 Z2361 110) 126),(R Z4048 u91 91),(R u82 Z906 82)⟩,⟨(R u82 Z1331 82),(R Z2724 u181 181),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z288,Z1881,(R u126 (R u110 Z3220 110) 126),Z288⟩,⟨Z607,(R u34 Z2125 34),Z3937,Z607⟩,⟨Z1021,(R u63 Z2401 63),Z4104,Z1021⟩,⟨(R u96 Z1438 96),(R u126 Z2799 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z382,(R u110 (R u98 Z1942 98) 110),Z3318,Z382⟩,⟨Z653,Z2200,(R Z3967 u79 79),Z653⟩,⟨(R (R (R u23 Z1153 23) u31 31) u151 151),(R u34 (R u18 Z2557 18) 34),Z4129,(R (R (R u23 Z1153 23) u31 31) u151 151)⟩,⟨(R u126 Z1546 126),(R Z2884 u184 184),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1777,Z2965,(R u65 Z126 65)⟩,⟨Z472,(R u48 Z2016 48),Z3847,Z472⟩,⟨(R u96 Z817 96),Z2269,Z4012,(R u96 Z817 96)⟩,⟨Z1260,Z2690,Z1260,Z1260⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1829 98),Z3112,(R u65 Z232 65)⟩,⟨(R (R Z559 u79 79) u91 91),Z2088,Z3915,(R (R Z559 u79 79) u91 91)⟩,⟨Z917,(R u126 (R u110 Z2365 110) 126),(R Z4055 u93 93),Z917⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2747 u119 119) u125 125),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z300,Z1893,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z300⟩,⟨Z614,(R u98 Z2151 98),(R Z3944 u91 91),Z614⟩,⟨(R u23 Z1038 23),(R (R u48 (R Z2458 u46 46) 48) u176 176),Z4110,(R u23 Z1038 23)⟩,⟨(R (R Z1469 u31 31) u157 157),(R u63 Z2814 63),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨Z398,(R u110 (R u98 Z1949 98) 110),Z3418,Z398⟩,⟨Z702,(R (R Z2219 u111 111) u123 123),(R Z3975 u79 79),Z702⟩,⟨(R u23 Z1185 23),(R (R Z2616 u59 59) u179 179),Z4145,(R u23 Z1185 23)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z2906 u119 119) u128 128),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1666 1) 34),Z2912,(R u65 Z26 65)⟩,⟨Z404,(R Z1983 u167 167),Z3582,Z404⟩,⟨(R u110 Z716 110),(R u48 Z2230 48),(R Z3984 u91 91),(R u110 Z716 110)⟩,⟨(R u96 Z1223 96),(R (R Z2642 u119 119) u123 123),Z4158,(R u96 Z1223 96)⟩⟩,⟨⟨Z172,Z1789,(R u126 Z2998 126),Z172⟩,⟨Z498,Z2040,Z3896,Z498⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2299 u46 46) u173 173),(R Z4039 u91 91),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1297 18),(R Z2695 u114 114),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z244,(R u98 Z1840 98),(R (R Z3122 u123 123) u128 128),Z244⟩,⟨Z593,Z2102,(R Z3924 u93 93),Z593⟩,⟨(R u82 Z997 82),(R u63 (R u48 Z2388 48) 63),(R Z4063 u93 93),(R u82 Z997 82)⟩,⟨Z1403,(R u126 Z2781 126),Z1403,Z1403⟩⟩,⟨⟨(R u23 Z320 23),Z1905,(R u63 Z3239 63),(R u23 Z320 23)⟩,⟨Z621,(R u110 (R u98 Z2161 98) 110),Z3955,Z621⟩,⟨(R u82 Z1108 82),Z2499,Z4118,(R u82 Z1108 82)⟩,⟨Z1506,(R u63 Z2823 63),Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1735 98),(R (R Z2938 u59 59) u185 185),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z443 65),Z1997,Z3644,(R u65 Z443 65)⟩,⟨(R u48 Z784 48),(R u48 Z2242 48),Z3995,(R u48 Z784 48)⟩,⟨(R u96 Z1228 96),Z2647,Z4163,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1794 u97 97),(R Z3015 u114 114),(R Z190 u66 66)⟩,⟨Z519,Z2047,(R Z3902 u93 93),Z519⟩,⟨(R u82 Z901 82),(R u110 Z2309 110),(R Z4045 u91 91),(R u82 Z901 82)⟩,⟨(R u82 Z1323 82),Z2700,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z281,Z1866,(R u63 Z3138 63),Z281⟩,⟨Z600,(R Z2112 u97 97),Z3934,Z600⟩,⟨(R u82 Z1009 82),(R u63 Z2396 63),Z4093,(R u82 Z1009 82)⟩,⟨(R u96 Z1433 96),(R u126 Z2788 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R u110 (R u98 Z1936 98) 110),(R u63 (R u48 Z3270 48) 63),(R (R Z350 u79 79) u87 87)⟩,⟨Z633,(R (R Z2195 u59 59) u171 171),(R Z3962 u79 79),Z633⟩,⟨Z1126,(R (R Z2538 u97 97) u114 114),Z4122,Z1126⟩,⟨(R u96 Z1540 96),(R Z2880 u184 184),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1746,(R (R Z2960 u123 123) u125 125),(R u65 Z117 65)⟩,⟨(R u65 Z450 65),(R (R Z2009 u111 111) u119 119),Z3771,(R u65 Z450 65)⟩,⟨(R u48 Z795 48),Z2258,Z4007,(R u48 Z795 48)⟩,⟨Z1242,Z2680,Z1242,Z1242⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1826 98),(R (R Z3094 u59 59) u188 188),(R u65 Z226 65)⟩,⟨Z531,(R Z2063 u112 112),Z3912,Z531⟩,⟨(R u82 Z907 82),(R u110 Z2362 110),(R Z4051 u93 93),(R u82 Z907 82)⟩,⟨(R u82 Z1334 82),(R Z2726 u181 181),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z289,Z1882,(R u126 Z3221 126),Z289⟩,⟨Z611,(R u34 Z2137 34),Z3938,Z611⟩,⟨Z1023,(R u63 Z2402 63),Z4106,Z1023⟩,⟨(R u96 Z1439 96),(R Z2802 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨Z385,(R u98 Z1943 98),Z3327,Z385⟩,⟨(R (R Z665 u79 79) u93 93),Z2205,(R Z3969 u79 79),(R (R Z665 u79 79) u93 93)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u151 151),(R u34 (R u18 Z2561 18) 34),Z4130,(R (R (R u23 Z1154 23) u31 31) u151 151)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z2897,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1778,(R Z2990 u62 62),(R u65 Z127 65)⟩,⟨(R Z484 u2 2),(R u48 Z2019 48),Z3848,(R Z484 u2 2)⟩,⟨(R u96 Z820 96),(R Z2270 u112 112),Z4014,(R u96 Z820 96)⟩,⟨Z1271,Z2691,Z1271,Z1271⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),(R u65 Z233 65)⟩,⟨(R (R Z564 u79 79) u91 91),Z2091,Z3916,(R (R Z564 u79 79) u91 91)⟩,⟨(R u23 Z935 23),(R u126 (R u110 Z2374 110) 126),(R Z4059 u93 93),(R u23 Z935 23)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2748 u119 119) u125 125),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u23 Z308 23),Z1894,(R u63 Z3232 63),(R u23 Z308 23)⟩,⟨Z615,(R u98 Z2152 98),(R Z3945 u93 93),Z615⟩,⟨Z1059,(R (R u48 (R Z2459 u46 46) 48) u176 176),Z4111,Z1059⟩,⟨(R (R Z1470 u31 31) u157 157),(R u63 (R u23 Z2815 23) 63),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨Z400,(R u98 Z1950 98),Z3488,Z400⟩,⟨Z703,(R (R Z2221 u111 111) u123 123),(R Z3976 u79 79),Z703⟩,⟨(R u23 Z1186 23),(R (R Z2619 u59 59) u179 179),Z4153,(R u23 Z1186 23)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z2907 u119 119) u128 128),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

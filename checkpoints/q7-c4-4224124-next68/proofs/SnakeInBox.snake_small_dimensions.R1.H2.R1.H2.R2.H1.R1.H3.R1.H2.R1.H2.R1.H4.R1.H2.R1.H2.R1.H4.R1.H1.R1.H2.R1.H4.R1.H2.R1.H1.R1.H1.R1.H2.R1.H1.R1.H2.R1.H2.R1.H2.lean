import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2241724 : Store4 := (node (node (node (node (node (lf 286739) (lf 3825655861) (lf 1657386792527724592) (lf 16241279011)) (node (lf 48932092846103) (lf 1876173) (lf 139104597409980) (lf 133057014022256)) (node (lf 368675) (lf 7852433491) (lf 3293509) (lf 368675)) (node (lf 1071953480082866342) (lf 860261) (lf 3408255) (lf 1071953480082866342))) (node (node (lf 900812294652502150) (lf 11585104750433446215706) (lf 111830139851395719213236274) (lf 12214362166)) (node (lf 50031738724379) (lf 6107537483) (lf 3449251) (lf 50031738724379)) (node (lf 96218610196615) (lf 53332287234073) (lf 3473755) (lf 96218610196615)) (node (lf 32439284441139) (lf 130857051930790) (lf 1876112) (lf 32439284441139))) (node (node (lf 1204243) (lf 8389107757) (lf 139104664576213) (lf 133053390143546)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 3408159) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 68725987057749) (lf 3342697) (lf 15637749927)) (node (lf 8929061900174174208146) (lf 1071986469458690250) (lf 131951596797976) (lf 8929061900174174208146))) (node (node (lf 29138736029715) (lf 175925887369248) (lf 8389615675) (lf 15369764960)) (node (lf 6509830173) (lf 123709085524113) (lf 3473723) (lf 6509830173)) (node (lf 8633859947400709554314) (lf 53332555800657) (lf 3424627) (lf 8633859947400709554314)) (node (lf 65424767508531) (lf 139104396091597) (lf 1425443) (lf 65424767508531)))) (node (node (node (lf 1335431) (lf 3825541145) (lf 1085498367919587504) (lf 12215238710)) (node (lf 84628054252200188107210760) (lf 179225227747394) (lf 1007735) (lf 84628054252200188107210760)) (node (lf 827437) (lf 14832804051) (lf 3342663) (lf 827437)) (node (lf 1450033) (lf 1908965) (lf 3539327) (lf 1450033))) (node (node (lf 909820593553113227) (lf 103366643826858) (lf 134706483585203) (lf 15369420854)) (node (lf 10404369013426366930962) (lf 15705137290) (lf 3383707) (lf 10404369013426366930962)) (node (lf 12282355879) (lf 12765696388745191374922) (lf 3318163) (lf 12282355879)) (node (lf 102816619602099) (lf 16175145161) (lf 16912613500) (lf 102816619602099))) (node (node (lf 5570256915) (lf 139100906021045) (lf 16443416757) (lf 15704342595)) (node (lf 270363) (lf 14832738445) (lf 3522847) (lf 270363)) (node (lf 1400875) (lf 139103322218709) (lf 3506539) (lf 1400875)) (node (lf 4094074901) (lf 1941613) (lf 10940022812) (lf 4094074901))) (node (node (lf 1237015) (lf 680003) (lf 8255266907) (lf 138553498501216)) (node (lf 123705863905425) (lf 1008921229187940496) (lf 3350935) (lf 123705863905425)) (node (lf 4094042157) (lf 1585320401323032608) (lf 3252619) (lf 4094042157)) (node (lf 11437512781245968695318) (lf 9298240007368016167116) (lf 12483584058) (lf 11437512781245968695318)))) (node (node (node (lf 89070240874630) (lf 12416639145) (lf 1990771) (lf 15033811040)) (node (lf 720660063086346376) (lf 5973286983) (lf 3162371) (lf 720660063086346376)) (node (lf 1417385) (lf 14967005383) (lf 3490127) (lf 1417385)) (node (lf 97318524526737) (lf 15638225063) (lf 1335440) (lf 97318524526737))) (node (node (lf 112710479126669) (lf 1548349) (lf 134156727763122) (lf 138550679928886)) (node (lf 102265051635858) (lf 7315497035) (lf 3211543) (lf 102265051635858)) (node (lf 1384489) (lf 12765696388194831515674) (lf 3490145) (lf 1384489)) (node (lf 133603213615283) (lf 16175145129) (lf 11678187544) (lf 133603213615283))) (node (node (lf 12013707411) (lf 139100905971869) (lf 16443580601) (lf 15033172058)) (node (lf 2214830105) (lf 6510223437) (lf 3326245) (lf 2214830105)) (node (lf 129204361732267) (lf 139103053717661) (lf 3285391) (lf 129204361732267)) (node (lf 16443154611) (lf 68727060930637) (lf 10469531676) (lf 16443154611))) (node (node (lf 1252030384833749010) (lf 827465) (lf 68727329235005) (lf 16108003440)) (node (lf 352291) (lf 63228026183699) (lf 3473729) (lf 352291)) (node (lf 12684992683) (lf 123709958095008) (lf 3375485) (lf 12684992683)) (node (lf 101717107957911) (lf 16175194347) (lf 15033172003) (lf 101717107957911)))) (node (node (node (lf 13356032135) (lf 833265998702641304) (lf 65428660183123) (lf 16107552880)) (node (lf 1269787) (lf 14027399367) (lf 3260675) (lf 1269787)) (node (lf 1876149) (lf 14899888278) (lf 3293523) (lf 1876149)) (node (lf 132503030849681) (lf 130857454813382) (lf 1179715) (lf 132503030849681))) (node (node (lf 792721505079361672) (lf 8389107771) (lf 13724936101521842143284) (lf 12483076154)) (node (lf 85837127663781805736280084) (lf 14027432139) (lf 3522841) (lf 85837127663781805736280084)) (node (lf 7046897705) (lf 68725987057755) (lf 3309923) (lf 7046897705)) (node (lf 133602945163411) (lf 13355992207901063921706) (lf 123155503644696) (lf 133602945163411))) (node (node (lf 12013756563) (lf 4094107697) (lf 1900728) (lf 16107044954)) (node (lf 6509830169) (lf 132506252353741) (lf 3424567) (lf 6509830169)) (node (lf 129205167055019) (lf 1135030266232471708) (lf 3482023) (lf 129205167055019)) (node (lf 16443220149) (lf 132507057873069) (lf 128653330300956) (lf 16443220149))) (node (node (lf 12282159251) (lf 1679561) (lf 14020088513050138345532) (lf 16913309820)) (node (lf 1400995) (lf 14295916691) (lf 3178821) (lf 1400995)) (node (lf 15906250925) (lf 13060808269526108487714) (lf 3506557) (lf 15906250925)) (node (lf 101167352135830) (lf 16040943791) (lf 15704342563) (lf 101167352135830))))) (node (node (node (node (lf 141841429446674) (lf 3825655849) (lf 1657386792259289136) (lf 16241680498)) (node (lf 48932092846101) (lf 1876181) (lf 139104597278908) (lf 138554572243056)) (node (lf 434211) (lf 6241853525) (lf 3342661) (lf 434211)) (node (lf 130853696299178) (lf 893029) (lf 3441023) (lf 130853696299178))) (node (node (lf 11476885643) (lf 11585104749883086422042) (lf 111830139851395168316571698) (lf 12214550582)) (node (lf 3959644179) (lf 7181393995) (lf 3482023) (lf 3959644179)) (node (lf 11745435815) (lf 51133398278219) (lf 3490139) (lf 11745435815)) (node (lf 32439284424723) (lf 1908841) (lf 15704653930) (lf 32439284424723))) (node (node (lf 1543675923) (lf 8389107741) (lf 139104664576181) (lf 138550948364346)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 3440927) (lf 8117414157133615939724)) (node (lf 12416589993) (lf 68725987057741) (lf 3359083) (lf 12416589993)) (node (lf 1482805) (lf 1071986469458690218) (lf 133051108442136) (lf 1482805))) (node (node (lf 10182981059645553156114) (lf 175925618933792) (lf 8255332459) (lf 128657893703776)) (node (lf 6509830169) (lf 132505178546321) (lf 3506491) (lf 6509830169)) (node (lf 8633913990596238000266) (lf 53332287299617) (lf 3506547) (lf 8633913990596238000266)) (node (lf 65424767508503) (lf 139104396091565) (lf 1425571) (lf 65424767508503)))) (node (node (node (lf 1204363) (lf 101717107974297) (lf 1085498367919390896) (lf 12483674170)) (node (lf 101715094462613) (lf 1646791) (lf 25636585590) (lf 101715094462613)) (node (lf 827445) (lf 16443416787) (lf 3359055) (lf 827445)) (node (lf 7583703085) (lf 1941733) (lf 10201727000) (lf 7583703085))) (node (node (lf 95117487743115) (lf 103366643826842) (lf 133605898215603) (lf 128655075131446)) (node (lf 102814874558611) (lf 1679437) (lf 3326217) (lf 102814874558611)) (node (lf 11745419399) (lf 12765561280206010400794) (lf 3375457) (lf 11745419399)) (node (lf 100617462112403) (lf 1908937) (lf 85772107743256) (lf 100617462112403))) (node (node (lf 5570453523) (lf 103916399599773) (lf 139104664330421) (lf 16107044931)) (node (lf 221207) (lf 8707854109071898132620) (lf 3178789) (lf 221207)) (node (lf 1342104577746755618) (lf 123709890928797) (lf 3539307) (lf 1342104577746755618)) (node (lf 12416622771) (lf 68727060930667) (lf 11678220316) (lf 12416622771))) (node (node (lf 1677910035) (lf 811075) (lf 8255266875) (lf 15704342629)) (node (lf 123156108116120) (lf 1080978823225868432) (lf 3375425) (lf 123156108116120)) (node (lf 7315267629) (lf 1585320401054597152) (lf 3449251) (lf 7315267629)) (node (lf 11437512781245968597014) (lf 8855504637150434525356) (lf 548899) (lf 11437512781245968597014)))) (node (node (node (lf 11208302727) (lf 12416639129) (lf 65428794531939) (lf 1425509)) (node (lf 828750302635278484) (lf 7047028807) (lf 3187075) (lf 828750302635278484)) (node (lf 1482921) (lf 14967005335) (lf 3539279) (lf 1482921)) (node (lf 132503030849709) (lf 16040927431) (lf 1425552) (lf 132503030849709))) (node (node (lf 112711552868493) (lf 4094124085) (lf 133605831098546) (lf 12482797626)) (node (lf 102265051635850) (lf 7315529805) (lf 3277079) (lf 102265051635850)) (node (lf 3825606697) (lf 1810525) (lf 3514795) (lf 3825606697)) (node (lf 133602810945683) (lf 15638012073) (lf 100065759117336) (lf 133602810945683))) (node (node (lf 10403111059) (lf 139100905906333) (lf 1999080) (lf 827482)) (node (lf 270365) (lf 6510223433) (lf 3326251) (lf 270365)) (node (lf 102815948431499) (lf 139103053652125) (lf 3375473) (lf 102815948431499)) (node (lf 12685090997) (lf 110016382146554406048989228) (lf 10469720092) (lf 12685090997))) (node (node (lf 10268893331) (lf 827469) (lf 68726792364093) (lf 16241279077)) (node (lf 417827) (lf 12470404363979179180050) (lf 3506497) (lf 417827)) (node (lf 11611234445) (lf 123709957996704) (lf 3391869) (lf 11611234445)) (node (lf 101717107859607) (lf 1974511) (lf 15033720928) (lf 101717107859607)))) (node (node (node (lf 145140367032329) (lf 1531963) (lf 65428660052019) (lf 16241770610)) (node (lf 1946378259) (lf 15638077641) (lf 3293443) (lf 1946378259)) (node (lf 1026919682631073954) (lf 14094483606) (lf 3342675) (lf 1026919682631073954)) (node (lf 132503030833297) (lf 130857454813350) (lf 1179738) (lf 132503030833297))) (node (node (lf 936845490254913676) (lf 68723570860061) (lf 16980549875) (lf 15369453626)) (node (lf 85837127663781805736280076) (lf 14832738507) (lf 3244315) (lf 85837127663781805736280076)) (node (lf 11879653543) (lf 53332555816989) (lf 3342691) (lf 11879653543)) (node (lf 133603213598867) (lf 13355992207901063725098) (lf 10201374744) (lf 133603213598867))) (node (node (lf 14161240211) (lf 4094107681) (lf 8389615731) (lf 16241279066)) (node (lf 794657) (lf 123709085556881) (lf 3522871) (lf 794657)) (node (lf 129204361715851) (lf 1135030266232406172) (lf 3506545) (lf 129204361715851)) (node (lf 16443154581) (lf 139104127639757) (lf 131951865233436) (lf 16443154581))) (node (node (lf 12282159239) (lf 1745097) (lf 139104664527069) (lf 131957099724906)) (node (lf 1466531) (lf 16309182611) (lf 3195205) (lf 1466531)) (node (lf 15906349229) (lf 16309379299) (lf 3539325) (lf 15906349229)) (node (lf 101167352037526) (lf 1958063) (lf 15704809578) (lf 101167352037526))))) (node (node (node (node (lf 1138823) (lf 3825655833) (lf 132507057856721) (lf 16912449571)) (node (lf 84626873552489231146975240) (lf 125358554317000) (lf 139104060407996) (lf 138554706460786)) (node (lf 368681) (lf 7852466261) (lf 3162439) (lf 368681)) (node (lf 130853696299174) (lf 958565) (lf 3473791) (lf 130853696299174))) (node (node (lf 13624369291) (lf 103916399648939) (lf 134706483716307) (lf 123157516910646)) (node (lf 6107127827) (lf 15705145547) (lf 3514795) (lf 6107127827)) (node (lf 12282306727) (lf 51133398212635) (lf 3539291) (lf 12282306727)) (node (lf 63225878470707) (lf 1621353596925313064) (lf 16107307120) (lf 63225878470707))) (node (node (lf 1812111379) (lf 95509714816837451367415836) (lf 16980549845) (lf 737347)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 3473695) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 68725987057693) (lf 3391851) (lf 15637815465)) (node (lf 7852171315) (lf 1071986469458493610) (lf 138548666662936) (lf 7852171315))) (node (node (lf 99516339658901) (lf 581699) (lf 8255332443) (lf 131956428636256)) (node (lf 88521223381137) (lf 132506252353681) (lf 3522875) (lf 88521223381137)) (node (lf 1417261) (lf 1585320401323098192) (lf 3309941) (lf 1417261)) (node (lf 65424633258007) (lf 132507057627309) (lf 12214255651) (lf 65424633258007)))) (node (node (node (lf 1335435) (lf 12416639157) (lf 1085498367650955440) (lf 1425475)) (node (lf 101715631349911) (lf 1630343) (lf 1958111) (lf 101715631349911)) (node (lf 10773348927599370633250) (lf 16443482325) (lf 3408207) (lf 10773348927599370633250)) (node (lf 7583703081) (lf 2007269) (lf 10470162460) (lf 7583703081))) (node (node (lf 95118293049483) (lf 103366643761306) (lf 134156727894226) (lf 131953610063926)) (node (lf 102814874558603) (lf 5436448843) (lf 3424531) (lf 102814874558603)) (node (lf 12282290311) (lf 12765696388745191374874) (lf 3408225) (lf 12282290311)) (node (lf 133602945179827) (lf 1908905) (lf 10200834072) (lf 133602945179827))) (node (node (lf 82814444134824463330082835) (lf 139100906021037) (lf 9298262528114529304756) (lf 16241279043)) (node (lf 157232310468630) (lf 183623811153990) (lf 3260709) (lf 157232310468630)) (node (lf 102816082665643) (lf 139103322218701) (lf 3244397) (lf 102816082665643)) (node (lf 12685058227) (lf 68726792478797) (lf 100066027552796) (lf 12685058227))) (node (node (lf 3691192343) (lf 598083) (lf 8255135803) (lf 15705350250)) (node (lf 123156108116112) (lf 1728595) (lf 3408193) (lf 123156108116112)) (node (lf 7315365933) (lf 123709890896033) (lf 3187075) (lf 7315365933)) (node (lf 11437512780695877238806) (lf 9298226494919463764140) (lf 737315) (lf 11437512780695877238806)))) (node (node (node (lf 11208417415) (lf 12416622745) (lf 65428794531923) (lf 1876142)) (node (lf 828750302635278472) (lf 5973352521) (lf 3195139) (lf 828750302635278472)) (node (lf 1482925) (lf 14966907031) (lf 3162451) (lf 1482925)) (node (lf 97318524493969) (lf 15637995687) (lf 12214992950) (lf 97318524493969))) (node (node (lf 112711552966797) (lf 4094124077) (lf 2007157) (lf 12482986042)) (node (lf 1286173) (lf 5436448781) (lf 3375385) (lf 1286173)) (node (lf 3288670217) (lf 53332555817045) (lf 3539297) (lf 3288670217)) (node (lf 102816619585683) (lf 1925227) (lf 102264782405656) (lf 102816619585683))) (node (node (lf 12013723795) (lf 851282596235411612) (lf 16376463544) (lf 1876058)) (node (lf 6509830173) (lf 7583965257) (lf 3178801) (lf 6509830173)) (node (lf 129205167038635) (lf 1135030266232471756) (lf 3408241) (lf 129205167038635)) (node (lf 12416622741) (lf 110016824868412175078228012) (lf 123155772080156) (lf 12416622741))) (node (node (lf 10268893319) (lf 827477) (lf 14020088513050675347548) (lf 16242221170)) (node (lf 811043) (lf 12470512450370236071954) (lf 3522881) (lf 811043)) (node (lf 15906218155) (lf 1859683) (lf 3416479) (lf 15906218155)) (node (lf 100617327796375) (lf 16175194287) (lf 827427) (lf 100617327796375)))) (node (node (node (lf 84122371432583) (lf 11585104750433446281258) (lf 111830139851395719213367378) (lf 16912859260)) (node (lf 3959660571) (lf 14027399305) (lf 3326211) (lf 3959660571)) (node (lf 1368103) (lf 14899789974) (lf 3359067) (lf 1368103)) (node (lf 132503030800529) (lf 127558517047462) (lf 15033565280) (lf 132503030800529))) (node (node (lf 936845490254913672) (lf 4094074909) (lf 16443662549) (lf 128655343566906)) (node (lf 121508719730843) (lf 15906480331) (lf 3490077) (lf 121508719730843)) (node (lf 12416524455) (lf 68725718605909) (lf 3211625) (lf 12416524455)) (node (lf 6863008549520194945170) (lf 13355992207350703931434) (lf 15369175064) (lf 6863008549520194945170))) (node (node (lf 14161436819) (lf 4094042145) (lf 8389615723) (lf 16912449626)) (node (lf 2214830105) (lf 132505178579089) (lf 3359035) (lf 2214830105)) (node (lf 129205167022219) (lf 1135028616360984732) (lf 3539313) (lf 129205167022219)) (node (lf 9002857885867424759956) (lf 139104127639725) (lf 133051376877596) (lf 9002857885867424759956))) (node (node (lf 819738705199775878) (lf 1876169) (lf 139104127525053) (lf 133056611369066)) (node (lf 1859747) (lf 133055135768722) (lf 3227973) (lf 1859747)) (node (lf 8707709976289488486540) (lf 1089999767986790562) (lf 3359103) (lf 8707709976289488486540)) (node (lf 100617260679318) (lf 1974385) (lf 16107044899) (lf 100617260679318))))) (node (node (node (node (lf 1204359) (lf 3825639449) (lf 1085498367919587536) (lf 16912769148)) (node (lf 84628054252200188107210772) (lf 1630279) (lf 1139544861982818492) (lf 84628054252200188107210772)) (node (lf 827433) (lf 7852433429) (lf 3211591) (lf 827433)) (node (lf 130853629149350) (lf 1876195) (lf 3506559) (lf 130853629149350))) (node (node (lf 13624500363) (lf 103916399583387) (lf 134706483716275) (lf 12214640694)) (node (lf 6107389979) (lf 13691871370) (lf 3547567) (lf 6107389979)) (node (lf 100617059360903) (lf 50033349713947) (lf 3244381) (lf 100617059360903)) (node (lf 92484965266054652776169490) (lf 1974505) (lf 16241524850) (lf 92484965266054652776169490))) (node (node (lf 3422740499) (lf 103916399665309) (lf 16980549813) (lf 15033172035)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3490079) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 105181121517887267174711324) (lf 3457387) (lf 15637881001)) (node (lf 7852204085) (lf 1071985919098699946) (lf 10469269532) (lf 7852204085))) (node (node (lf 954862087519248530) (lf 614467) (lf 8255332411) (lf 133055940280416)) (node (lf 123705863938193) (lf 1080987069898653896) (lf 3326269) (lf 123705863938193)) (node (lf 3288703019) (lf 1585320401323098144) (lf 3342709) (lf 3288703019)) (node (lf 11437512781245968695334) (lf 139104127393965) (lf 12215148598) (lf 11437512781245968695334)))) (node (node (node (lf 1335443) (lf 101717107875993) (lf 1085497268139327664) (lf 1425498)) (node (lf 101715094462601) (lf 1646665) (lf 1949918) (lf 101715094462601)) (node (lf 1417379) (lf 16443416725) (lf 3457359) (lf 1417379)) (node (lf 1369155862660481064) (lf 15638225095) (lf 1179683) (lf 1369155862660481064))) (node (node (lf 95118293082253) (lf 102816283967642) (lf 134156727894194) (lf 133053121708086)) (node (lf 85772310036618) (lf 6241755211) (lf 3178773) (lf 85772310036618)) (node (lf 6715398561535624495238) (lf 12765696388745191309338) (lf 3473761) (lf 6715398561535624495238)) (node (lf 102816485367955) (lf 16175145161) (lf 10939990040) (lf 102816485367955))) (node (node (lf 10403094675) (lf 139100906021021) (lf 7986896951) (lf 16912449603)) (node (lf 1318945) (lf 1712209) (lf 3309861) (lf 1318945)) (node (lf 96218878664843) (lf 123709890863261) (lf 3309933) (lf 96218878664843)) (node (lf 12148170901) (lf 68726792478765) (lf 102265050841116) (lf 12148170901))) (node (node (lf 3691175955) (lf 696393) (lf 2072701) (lf 16107044965)) (node (lf 319523) (lf 63228026200147) (lf 3440961) (lf 319523)) (node (lf 11879686315) (lf 123709958095056) (lf 3219847) (lf 11879686315)) (node (lf 101717107957927) (lf 9298240007367613317292) (lf 1335386) (lf 101717107957927)))) (node (node (node (lf 13355901063) (lf 12416524441) (lf 64329148555347) (lf 15704899690)) (node (lf 828750302635262088) (lf 7047159881) (lf 3227907) (lf 828750302635262088)) (node (lf 1876141) (lf 14899888326) (lf 3277139) (lf 1876141)) (node (lf 132503030849705) (lf 16040878279) (lf 12483428410) (lf 132503030849705))) (node (node (lf 918828892453707914) (lf 4094124061) (lf 13724904574675183108148) (lf 123157785346106)) (node (lf 51131384569883) (lf 7315628109) (lf 3424537) (lf 51131384569883)) (node (lf 7046832169) (lf 53332555817037) (lf 3162467) (lf 7046832169)) (node (lf 133603213631667) (lf 13355992207901063921738) (lf 10201284632) (lf 133603213631667))) (node (node (lf 14161207443) (lf 1135011022027194524) (lf 1999032) (lf 15704342618)) (node (lf 270361) (lf 7584096337) (lf 3277107) (lf 270361)) (node (lf 102816082649227) (lf 1008927826794610844) (lf 3457393) (lf 102816082649227)) (node (lf 16443187381) (lf 139104396091627) (lf 15369207836) (lf 16443187381))) (node (node (lf 12282175639) (lf 11953940565911115726914) (lf 14020088513050675216444) (lf 16912449637)) (node (lf 1368227) (lf 16309199059) (lf 3547567) (lf 1368227)) (node (lf 12685025453) (lf 13060772240729089523746) (lf 3473789) (lf 12685025453)) (node (lf 101167352135846) (lf 1958123) (lf 1335397) (lf 101167352135846)))) (node (node (node (lf 900812294115631238) (lf 11585104750433446281242) (lf 111830139851395719213367346) (lf 102266795671606)) (node (lf 6107144219) (lf 1663051) (lf 3350935) (lf 6107144219)) (node (lf 100617059377319) (lf 53332287332377) (lf 3391835) (lf 100617059377319)) (node (lf 1466419) (lf 130857454583974) (lf 1179749) (lf 1466419))) (node (node (lf 7674638256168252833928) (lf 8389107765) (lf 16443662517) (lf 131953878499386)) (node (lf 121508719730837) (lf 13758980237) (lf 3359007) (lf 121508719730837)) (node (lf 11342766217) (lf 68725718605853) (lf 3309929) (lf 11342766217)) (node (lf 8929043885775664726162) (lf 130307900334251) (lf 128653061865496) (lf 8929043885775664726162))) (node (node (lf 7748434236364146507923) (lf 175925887434784) (lf 8389615707) (lf 15033213024)) (node (lf 53328528777241) (lf 132506252353737) (lf 3391803) (lf 53328528777241)) (node (lf 6862972516324592599178) (lf 1843423) (lf 3391859) (lf 6862972516324592599178)) (node (lf 1499191) (lf 130307900154029) (lf 138548935098396) (lf 1499191))) (node (node (lf 1253401) (lf 1745101) (lf 139104597410012) (lf 138554169589866)) (node (lf 335907) (lf 5973385299) (lf 3260741) (lf 335907)) (node (lf 96768768688294) (lf 827491) (lf 3383707) (lf 96768768688294)) (node (lf 1515577) (lf 1657386792527921232) (lf 16107462768) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fa343c2d70599 0x1a2e27586898afe 0x15fc275468d819a 0x13d625384f48d1f) (w 0x14aa348c0db06d5 0x15f424546938d12 0x15fc29546958952 0x14ac2bf857c8d2f)) (q (w 0xdac34dc48b0d33 0x13762bf84dc8d3b 0x132234fc57f0aa5 0x15a42a644c9894e) (w 0xf5613b83d509fa 0x176a2a6c159030d 0x122a350c6590676 0x11ac31a45878b0e))) (q (q (w 0x36c2ce446b88d2 0x3ec0dd80108d47 0x4e00980208d4b 0xfd4353c1930811) (w 0x1aa61e483cb0cb2 0x544355c1930305 0x1abe0e581bc8d5b 0x1ac60b881750901)) (q (w 0x101a359c4dd09d5 0xe9c20446b587ae 0x1ae6094839a8d6f 0x14b235dc43b0861) (w 0x14c235ec5730aea 0x1b0627986bf8a66 0x156428746c386d2 0x144629985108a1f)))) (q (q (q (w 0xda2250c4a109b1 0x15d427644d98d26 0x15fc28e46c58ae6 0x190a364c52b0d8f) (w 0x138a365c63508be 0x15d426f46cd894a 0x1b36366852289bf 0x2b42f7c5ef0021)) (q (w 0x15c2367c6350156 0x181c00846d18d8e 0x17ce2f980108c0f 0x140a2f4c5e90021) (w 0x1b4e2688277093e 0xa122c1c5830915 0x6021a4c34d0692 0x2c05846d58252))) (q (q (w 0x67c10f40b18166 0xe2c1c6847e8167 0x12fe34f84be8daf 0x7f22f3c5e70021) (w 0x15d42b946d98252 0x131e25284c68ae7 0x1296252853106d1 0x9da36dc45b08ed)) (q (w 0xe3424046dd89f2 0x127c26846df8716 0x10ec22b449f821a 0x1b861c6842e89a3) (w 0x8c11446e3870e 0x1b0413046e58456 0x1ba60ac81808dcf 0x10ba375c1590789))))) (q (q (q (q (w 0xdec1e146ed8876 0x1bc609481848ddf 0x147a379c57f0a15 0xe9c34146f58aea) (w 0x1be621d84528def 0x195a37dc3a70c31 0x11ae235863d08da 0x1bf609483fb073d)) (q (w 0x177a37fc129030d 0x15f2380c239046e 0x1a3e24582610d1e 0x1902381c45b0486) (w 0x1872382c5dd046e 0x61a383c5cb0486 0x42384c48d02ae 0x73c033470b8bc6))) (q (q (w 0x175404f865080cf 0xe1c1c6842c839f 0x1c3e0ab81828e1b 0x115217cc2f90631) (w 0x155a388c389071a 0xf141be47138946 0xcfc3284715804a 0x150a38bc5d50cd2)) (q (w 0x15ac2b047198afe 0x1c6e1e484088ac3 0xfb238ec6c504bd 0x74c115471f8716) (w 0x1acc10f47218396 0x15b424846b384be 0x43400184cb0e47 0x157e2ba855e8e4b)))) (q (q (q (w 0x124624984910005 0x124e25485430771 0x58a2a1c5730aa9 0x129c272416382de) (w 0x139626e8570894f 0x960118025078d 0x13c2285c69f0a15 0x5240c344a38946)) (q (w 0x128e25185568aab 0x155e21a82310905 0x108a34fc3d708fd 0x15642a34727834a) (w 0x13861de84e10e53 0x1cae24281d908fd 0x1cb60b881770305 0x1512397c1a5043d))) (q (q (w 0xea420345458aea 0x1cce1e484068e63 0x145627c856d0a29 0x100239ac3cb08f1) (w 0x10d422947378796 0x1cee0bb82548e73 0x113239ec3090509 0x1cfe229845903ae)) (q (w 0xeea39cc3a30e71 0x16bc00847418e52 0x12a42b884788b5f 0xc39184f88953) (w 0x68c392472384ee 0xc241b841a18342 0xb7c14241a38632 0x1d160db81fc8e87)))))) (q (q (q (q (q (w 0x1d1e1b982c106e1 0x4323a4c1b7045d 0x8c424246d38da6 0x1b9e37383668e97) (w 0xd661ac827f06b5 0x10b21adc5330ab5 0xecc229455b861a 0x114c0a384568767)) (q (w 0x1bbe1fb86ee8e9b 0x13023a7c1b70865 0x1a6c1b345758aea 0x1d4637a85808d37) (w 0x1c8a3a9c48b0652 0xa641cf42a18542 0x39c17547558536 0x9fc13d836f06e2))) (q (q (w 0xbae16383ec81cf 0xca41f6c4a90a39 0x11741e583b68953 0x1d5e1d3840c8a3b) (w 0x147a3acc0a70199 0xcbc3ac851f8aea 0xb643a14575814e 0xa8c04f832e85b3)) (q (w 0x5e4175474388d2 0x1482175c40d080e 0xef419485470ab2 0x53c08d45478546) (w 0x156609581230022 0x1d6e0e881d90451 0x332349c69306d5 0xce4197475d813a)))) (q (q (q (w 0x14cc2b1475f88be 0x14c23b0c523083a 0x6dc217435b86b6 0x1d8e22f860e8a63) (w 0xffa349c6930199 0x1604245476585ae 0x1d9e21e842c8b03 0x1a6a3b4c24f0b95)) (q (w 0x140c13b476b8672 0x1db61bd87668a07 0x11e23b5c45f0ed5 0xb3c1b446c58d8a) (w 0x1dc620284528edf 0x1a5e2be869706c9 0x57a3b9c15d0d49 0x16223bac1bd0016))) (q (q (w 0x122c1118777894e 0x136e27b84da8ef3 0x7a624581e90b12 0x5e18b80170631) (w 0xd9218cc1cb08ad 0xffa3bdc3ff06b6 0xb5c343877d8a16 0x62401d85928eff)) (q (w 0x1dcc3ba4781819e 0xe641cd8019024a 0xf1c0e8811b075a 0xdec1fb842d0866) (w 0x1db414282bd07be 0xda23b9c6150bc6 0x15b427c47758d92 0x7ea27cc2770a6e))))) (q (q (q (q (w 0x4f422c45378286 0x1e161d6839b0f07 0x10fc14283df0235 0x1e1422b87878616) (w 0xa123c4c3f706f6 0x72c08d83df05ee 0x13f413b43df885e 0xdec3c2878689fb)) (q (w 0x178c30a877307ee 0x1e2e1fb848e8f0f 0x1e1c3c283df0f11 0x18543b983f706f6) (w 0x150c23a43df8bc6 0xe9c229477387fe 0x1e26053860a8f0f 0xda23c6c43b08fd))) (q (q (w 0x15fc295878f81b6 0x117c2bec48b0afa 0x29c197457f8672 0x140628082768f23) (w 0x122a3c9c45f0915 0x1da430546978d2e 0x9da3b4c0a7013e 0x14cc29145158a2a)) (q (w 0x1dde3bb848a8a47 0xf0c1e08027054d 0x1dde3bb821e8f2b 0xce43c9869906d1) (w 0x122c3a8832c8d33 0x8940b8815e8ea3 0x1e4e1af836e82bf 0x1d9c14282bb0572)))) (q (q (q (w 0xdec1fb83c10c2a 0x139423b479787be 0x5543058239043a 0x18542f183ad0236) (w 0x7440cf84350292 0x1e140dc812e89cb 0xe641cd80190022 0x187419c845f09ca)) (q (w 0x9c0af842d090a 0x18442f186ef0866 0xa1430782bb0f2e 0xdec1e086150eda) (w 0x101a013c3f707be 0x4fc009415f874e 0x19e02880668027 0x4ba09fc0fb0381))) (q (q (w 0xe34226412f81ee 0x70607e837c8373 0x5820dfc0fb037d 0x3ec0de416181f2) (w 0xdf61c583ea837b 0xfa21f5c38b07dd 0x3ec35743e98716 0x58e07c816287df)) (q (w 0xe92144c2650511 0xe1421c43a58702 0x10de1c284368873 0xf4a0d3c0f3034d) (w 0x9a417943d38706 0xbd613482f485e7 0xde20a5c0f10295 0x3d41bb437981ea))))))) (q (q (q (q (q (q (w 0xbe603982f886ef 0x39a226c3f50d59 0x3e42ac40e78696 0x1566236857489cb) (w 0xa822bac0fd0e29 0x117c25442a184ce 0x126e24d80028953 0xa24ec49d0005)) (q (w 0x125c0014495892a 0xe24c8002892f 0x432026c4ad0099 0x133408644998996) (w 0x436267810c895b 0x9da265c4fb04ed 0x1624245427789fe 0x122e2c2848a899b))) (q (q (w 0x13225bc56b096d 0x14cc25e404d8ad6 0x12e627b84b8897b 0x1252267c56d0a09) (w 0x15bc26544958ade 0x125e2b484968997 0xa27bc56909f9 0x154425640038aa2)) (q (w 0x9de2a88276895b 0x126a27dc5290a31 0x14a4280449b8a52 0x12ae27484aa89fb) (w 0x139a269c4e909a5 0x13a424e44e789d2 0x3de07b8010893b 0x4207ec0fd0021)))) (q (q (q (w 0x3ec00840f981f2 0x43e087801081f7 0x42274c5f70021 0x17fc00844ff8c06) (w 0x14162e480108a03 0x4228cc5fb0021 0x2408d40118b22 0x36006811a8013)) (q (w 0xde2007c00f0235 0x9ac1bb411b84d6 0x46e1bf811a86ef 0x7021bbc37f06ed) (w 0x8c2ba41c1870e 0x14a61af878a86f3 0x3ea0f8c1f107dd 0x13aa299c00d0012))) (q (q (w 0xc242ad45518d2a 0x15a61f9848e8ab7 0x156c18b838f08a5 0x123a2b5c309061a) (w 0x1c7a1cbc317072e 0x15b6203840d02f2 0x14742b7c7290915 0x1d9a2bac6170c32)) (q (w 0xe5e30a8285072e 0x120c2c2c17b06f9 0xa1417b83968b13 0x90424f43978c2a) (w 0x10f621e87868b23 0xe5a2e4c33f0e85 0x90c23c439786be 0xf2c3a186c70ae2))))) (q (q (q (q (w 0xd3c2e5833308d2 0x178c2b486188bc7 0x17ee16d85928bef 0xeda2fbc5f706de) (w 0x1d0a2ffc71906ea 0x172c383833f07da 0xe5a1f6c46f08d2 0x17de29486170bee)) (q (w 0x17da301c6c504c1 0x127429d45f786be 0x154413146ad8236 0x3c004870a8aa3) (w 0xbb421846af801a 0x1e4a38ac19f0d8b 0x18741a6878d0586 0xbaa1a6c3970bee))) (q (q (w 0x6243014397874e 0xe9c203840d0792 0xd361a6860e8bef 0x3321cbc3f3072d) (w 0xa82301c587098e 0xa1c16642a185e2 0x1e5e1e484748edb 0x12a61e582a30951)) (q (w 0xd7c18b8393091d 0xa14186830908a6 0x1a2c12f43938c2a 0x142c166468b819a) (w 0xf2c1f6450b87fe 0x1e66127848287db 0x14fa3cdc3c907fd 0x13f42a7479d89fa)))) (q (q (q (w 0xffa0b6c16d07a6 0x74c35743d38796 0x115c23f848307ba 0x153e30a84450e9a) (w 0xa1430c80e707d9 0x1612073c5690c2a 0x111423f84830ee2 0xe4c1b780e70c3a)) (q (w 0xd7c30b8615050a 0x11fa073c60f0a52 0x10221c9c4450b12 0x10d422b43ed87b2) (w 0x98c25184028b0b 0x27c19f832c8947 0x16260ec8484867f 0x1d8623287610651))) (q (q (w 0xbd2357c6150d5d 0xa8c3a945158a2a 0x1dc614486868ea7 0x142234bc2d70d2d) (w 0xca43b882f1093a 0xd4c142477188ca 0x172c242835186a2 0x1da630a809f0ed2)) (q (w 0xbb41e0829f0651 0x9e013837b07ee 0x97a3cfc19b0d5d 0x15c17e47a181c6) (w 0xe6217ec31d062e 0x1e8e14583f30752 0xe623d2c1d10455 0x9e43ca47a78516)))))) (q (q (q (q (q (w 0x1eae1bd87a28f53 0x10223d6c04905e9 0x14e23d7c40b0536 0x12408d82f509f6) (w 0x1c643af8329076e 0x13ee23a85710d8e 0xca229cc18904c5 0xb323d6c75f0f5a)) (q (w 0x14e420547b18512 0x143c3d882cf06c6 0x1eb4292852109ea 0x132c13b85070a2e) (w 0x183430984fb079a 0x9a13bc2a307e6 0xd8e1fb837b0f52 0xca41db80490d59))) (q (q (w 0x9bc3d84539865e 0x125428b850705ea 0xcbc19480490006 0xd9429586f30d8e) (w 0x141e1bd83c084df 0x1ab622082f70859 0x7ea3d4c443085d 0x94435747ad824a)) (q (w 0x13dc29383468f67 0x13de1f886b4868f 0xc5a293c49f0a81 0x9e41f546b58516) (w 0x141c1e383df02ea 0x1e523dac3f706f6 0x141e1bd85070576 0x6fa3dbc28d0639)))) (q (q (q (w 0x1ee6117822d039a 0x8b226cc4d90199 0x5760ae87bb815a 0x8b23dec2390d1d) (w 0xa6417e47bf82aa 0xa2c17e429984f6 0xea42b647c184f6 0x7da3e1c27907e6)) (q (w 0x127c2b347c5836e 0x63403587248f8f 0x98c0668169047a 0x1f2627a84c904be) (w 0x115238dc1890e35 0x97c23b81ff086a 0x14d429684f50ae6 0xe9c2fb82cf06d2))) (q (q (w 0x1f2e25285868bef 0x4ba3cec79d0749 0x661cd83990032 0xba23e6c1ff04c5) (w 0x102420381430f3e 0x1f3e1d782848f3f 0x1eda3d3c3ab0f4d 0x13d43e647b780f6)) (q (w 0x1f46186873e8f9b 0x1cfa3e9c3a70f0e 0x1cfa3eac27b075e 0x50c35747d78756) (w 0x111c22c81770fb3 0x1a7c1d384850812 0x1aba3edc3f707ae 0x8e412f47dd83a6))))) (q (q (q (q (w 0x14fe29f83a48fbf 0x98209bc1370f39 0x1d2c12f479d8472 0x4f40f9812e8e97) (w 0x1f8618e839d002a 0x1f8e223820d08a9 0x1f9622382490905 0x8a41168059037d)) (q (w 0x9ec14d873e837f 0x160c2b0841c8fcf 0x1fae1d183988fd3 0x112413f87970f3d) (w 0x1e1c39f8459086a 0x1e5e30e8615074e 0x1abc22782110c11 0x1e7c2b883d90d2a))) (q (q (w 0x1164224879704fe 0xe9c3c387d50e7e 0xce43c5848d0c2a 0x183c23286110c3a) (w 0x1ce41ff47978c36 0x15cc297871308ea 0xbb418d47398a5a 0x1f56066832d00d2)) (q (w 0x1e4118815d0e15 0x105418d86db00f6 0x576227860905da 0x1124385c20d08ad) (w 0x182c12587be8fdb 0x27c2e580a70d5e 0xeb41c787d50132 0xbc0aa817c8f7f)))) (q (q (q (w 0x98c2c9860b0312 0x1abc11882390e0e 0x10d40ff82110db6 0x1fb43df845308b2) (w 0xa12383c61d08ca 0x18543ca87070fae 0x1c1e246860f0c36 0xa1c2e5815d0c15)) (q (w 0xcbc343809f014e 0x1bcc19c84650652 0x14b42b9852b0d8e 0x91c0d4822a82bb) (w 0x182c0aa86af0f7f 0x26404f80a70b96 0xf141e0838f0faa 0x1cfc1d6815d053e))) (q (q (w 0x1ce41e4870704fe 0x13d426486c70ae6 0xda429a852b0a5a 0x123419c84650c2a) (w 0xb5c2bf844f0c12 0x186c30e860f0c32 0x18443c5879701b6 0x15fe3c286ae82bb)) (q (w 0xf74383c2530909 0x1e7c17185928f2f 0x101c22c84470582 0xf5c3ed83a70f0e) (w 0x1d343d947db87ee 0xf6c3a547b38906 0xa2c34a828509d6 0x16c41cf844f01c6)))))))) (q (q (q (q (q (q (q (w 0x84410b813d0c12 0x1abc1d6845903fe 0x172c3cb87b3088e 0x1854199833b0a9e) (w 0x15f22a7c3f708ca 0x18642a782d708ca 0x183c308815d0fb6 0x844357457d8c36)) (q (w 0xffc1d184590fc6 0x11623a5c3c907ba 0x1fb61d687b38422 0x1da41a987c90b95) (w 0x18343098615050a 0x97c11884850bc2 0xc9c3ea47c989ea 0x1194147828b0ee2))) (q (q (w 0x11140ff87c8864f 0xe3c038845308b2 0xa7c00183c10966 0x1da406687d5065e) (w 0x178430682f1064e 0x1bcc29a84c907ee 0x1c4c3a5852b0d8e 0x119406d83690a5e)) (q (w 0x113c304860f0a9e 0x184416b861b0afa 0xc9e0ae87db0c32 0xf143f181550d5d) (w 0x29c14f83ab0c16 0xc9c19683290ed2 0x1b1c389874b0fda 0x36c1b4852b0a5e)))) (q (q (q (w 0x153c2be844f0c12 0xfdc3ed861905ae 0x184430d860f08ca 0x50c22c415d82ba) (w 0xf5c1f883b10812 0x9ec13f80e6864f 0x576294815c8783 0xb5c1e584170ee5)) (q (w 0x1d4c15186190aea 0x186c30784650672 0x105e1d183a70c2e 0x154c20987190a39) (w 0xb5c1e583ff0ee6 0xe8c20b83a70c32 0x185c151861b08ca 0x1e7a209c60f0672))) (q (q (w 0xf2c30c841787e6 0x10d422484750792 0x114c22c827b04fe 0x185434a85710e7e) (w 0xce430b861b08ca 0x184430e84130c1e 0xb3c25244b382ba 0x11d41f9840d0af2)) (q (w 0xfa61e483e902f2 0xf2c252c73906d1 0xfa420b861905ae 0x84c35785b101c6) (w 0x9fc21a84490fda 0x114c22c860904f6 0x1854259844f0e7e 0xce430b861b08ca))))) (q (q (q (q (w 0x184430e84130c1e 0x94c35743e982ba 0x172c242841384a2 0x1dc220bc3330676) (w 0xf2420b86970522 0x186416b868707fe 0x178430683a7075a 0xe8c1f486110546)) (q (w 0x148c28886950aa6 0x11940ae86170b0e 0x1e22259c61b0c1e 0x5241988099045a) (w 0x1c641db83bb0832 0xf241ff85530d8e 0x186c30b82a308ca 0x104c242861905ae))) (q (q (w 0xe8c199833b0b96 0x1dc220cc3ad074e 0x154c14886f30d8e 0xa8c3bf83ff0ef6) (w 0x1da4197452985ae 0x15d628686f50a9f 0x153c37a852d0f1d 0xb5c20c85290792)) (q (w 0x12cc1d383ab0c32 0x11942f0860d0746 0x57430b82a30c36 0x10661f486110c1e) (w 0x12ce1f983e30afd 0x10041ff8293026d 0x12cc30c82d70d0e 0x4de30686130792)))) (q (q (q (w 0x101c1cc82cf0ed9 0x4f41ce44b387e6 0x18643438287082e 0x116422381370966) (w 0x144419a833708a6 0x119434a85870aa6 0x185c15181c10c36 0xfa4308860f02ba)) (q (w 0x12343d3439d8832 0xf9c24244178f82 0x1abc20b82850a53 0x111422387ed0826) (w 0xe7422784530c12 0x1854199833b0b96 0x5740e0860f0c36 0xe7620c83e90c22))) (q (q (w 0xa1415581370a9d 0x144429182ef082e 0x1a542c387530aa6 0x70430d84650c2a) (w 0x183c0ae86170546 0x111c222839d0c22 0x4de1f4841908a6 0x1abc1f385750965)) (q (w 0x111414284470fda 0x153a259c61508a6 0xb5c1b4852b0d8e 0xf9c07184b30c32) (w 0x84c14286af0b62 0x113c30484170fda 0x11642228447026e 0x186c232861508a6)))))) (q (q (q (q (q (w 0x57430b82a30382 0x10641f486110c1e 0xb3c2854137873a 0x178c17e8793050e) (w 0xe9c30c83cb06be 0x1f5c39f80e70746 0x57430b82a30c2a 0x187409b83c10c1e)) (q (w 0xd242fd879285fb 0x70430a841701ce 0x39e17e813702ba 0x1b9a09bc2ef0541) (w 0x29c196415d8472 0x100c3c083688543 0xafc15c87130a5a 0xb5c3ca85210dea))) (q (q (w 0x18643da83df004e 0xdec1fb83a70756 0xe8c30e83390912 0xafe21f870a804f) (w 0x11da013c02701cd 0x55411442ef8e3a 0x8c411c860b036e 0x1abc2d880e305de)) (q (w 0xbf60ff82110426 0xdec1fb87850031 0x116421a843f05fa 0xce4013848908a6) (w 0x1844307861d01ce 0xf7c283878c804f 0x114c17ec3f70756 0x9e07380270876)))) (q (q (q (w 0x10fc29a87cd08a9 0x67407186af06ce 0xfcc20681890336 0xb3c16b86190b26) (w 0x10442f0860d04de 0x103a1cec48901ce 0xfa61f283df8336 0x172a207c2390bed)) (q (w 0xccc19d84830826 0x1b1c064832e8833 0x1ce41ff83690aa6 0xce415182d70796) (w 0xe8c30b84890df6 0x1b1c17f83288193 0x11d41b2857109f6 0x122416b83cb0e72))) (q (q (w 0x1aba259c3390546 0x15b4203821707ca 0x9bc1ce82cf0b62 0x39c20885e10c1a) (w 0xce430b82a30912 0x9da137c3f30c3a 0xc8418f84fb0792 0xce415180e70822)) (q (w 0x98c38d83b684ef 0x14d429584f50e32 0x15b41f48592873b 0x36c1ce8369059e) (w 0x85c00c86af06ea 0x9bc13b85b10426 0xce4151848907e6 0x186422c81ff087e))))) (q (q (q (q (w 0x32422984350966 0x39c20886170c3a 0x9be1e484808193 0x1b1c389879b0a9d) (w 0xb5c244852b0a5e 0x104c07085ca84ef 0x154c2ff855a873b 0xf2416383ff050a)) (q (w 0xda41ce84830902 0x185416b83ab04ee 0xe8c3a682a30912 0x1bec073843b08a6) (w 0x32421d84530c2e 0x10ec3a6841901ce 0x9c30880e70192 0x32603680cc804f))) (q (q (w 0x8aa13bc4f90235 0x9c30743e9836e 0xf4e16b83d2804f 0x104e21f81b10861) (w 0xd9423a82cf0e65 0xce422f852b0ae2 0x1e1c1f984350d2a 0x9c34b8619074e)) (q (w 0xd96308833908be 0xffc30b83c906c5 0x154c29182d707a6 0xe9c34a85870c32) (w 0x117c01380e70746 0xb3220cc6110672 0x12428a82d30522 0x1d4c1e6875f05fe)))) (q (q (q (w 0xf241b186170546 0x148c229843508ea 0x1a542c385710a22 0x39c208860d0c26) (w 0x184419c845f004e 0x12630e841906ca 0x101c20683d90fb1 0x124307436387e2)) (q (w 0xffc1ce826e8093 0x9be295855306d2 0x183c23482fd0c2d 0x9bc34a843b08a6) (w 0x1d34013861105ae 0x39c21d84530746 0xf8c24040278092 0x114c01386fa84df))) (q (q (w 0x9e07380490876 0x1e34241817b0fb9 0x1d3422b80270666 0x9e07380490876) (w 0x9c07383ab0699 0xdec1fb87a68093 0x9c073834d05fb 0x1b1c38c853886cb)) (q (w 0xf2c15184750ae2 0x178430683650c2e 0x114c21a861d0822 0x1d8c30780e70092) (w 0xd8c3e140498c3a 0xebc2298459087e 0x1854024861905b2 0x9c073834d0782))))))) (q (q (q (q (q (q (w 0xdbc17085928093 0x9c1a6833306be 0x114a024c04901ce 0x1241b1c43b0756) (w 0x9e0738027069a 0x107421181c50871 0xf640cd840a8093 0x7161c9828481cf)) (q (w 0x8aa1b2c0550455 0x9ec1ab436f83b2 0x62c0c6849e8727 0xf062648758873b) (w 0x1d9a20cc7c7086d 0x50c206443785ee 0x6ce0d98430893f 0x11620d3c4d7034d))) (q (q (w 0x100a259c3ad042e 0x1a9411544d786b6 0x13ee366822089f3 0x120a285c44708ad) (w 0xeac1a44539888e 0x15b622184808a9f 0x1e1a2bac5110a91 0x129c110457d888a)) (q (w 0xa6614c83488aff 0xee22c9c1d908a9 0x161423b43b98292 0x172e29685730b63) (w 0x3da2f0c0a10659 0x61202bc01500ae 0x93c2e645e38256 0x17ee19c833b0c62)))) (q (q (q (w 0x8b20aec33902b9 0x1b0c3ce45ff82ae 0x117439a46098672 0x97c0e384768c17) (w 0x11b43c841c7847e 0xda4364832a8c23 0xd3c1a582848657 0x8cc103825e8c27)) (q (w 0x8b40e6822e8c2b 0x3c00685e68c2f 0x1faa2f3c0090c52 0xe9c27b461986ea) (w 0x1a5e12784848c3b 0x120a357c1590459 0x58c0c346e7839a 0x48c1cd4163830a))) (q (q (w 0x1c2e36483288df7 0xf1c1e182bd054d 0x1c7623087bc8e37 0x31a2f3c6290bcd) (w 0x10ba027c0c3009e 0x602399c1b1087e 0x1f4422947358246 0x1d4e08e81868e97)) (q (w 0x95a174c2b905d1 0x6f20e6c177039a 0x95e219842d03a2 0x7ea3afc1570f71) (w 0x3dc0c347638252 0x5d4204476781f2 0xe840a0812e8ed3 0xb1c1ab476d8732))))) (q (q (q (q (w 0x10823b8c4830902 0x6940f344218abe 0x1dee1d3839a8abf 0x1202298c43b0a61) (w 0xe2429983dd049a 0x1d3422983ef0396 0x10bc216805d08ae 0xaf41e3477f8876)) (q (w 0x2427f42bd8786 0x17a21e3c675001a 0x17a631d800d0012 0x2407c80f70301) (w 0x3c2f44781801a 0x1e0600787808bd3 0x1aaa3c4c14d0305 0xb0c38f46ab87ea))) (q (q (w 0x8aa38fc409081a 0x8a23c7c22f02e2 0x4f40c0479183a6 0x9340df479b8286) (w 0x61c0a881628f3f 0x534396822c8f6b 0x1e460e587908f73 0x1ef619c833b0bbd)) (q (w 0x14ca3e1c2a30599 0x1f1e33685a30322 0x1c6a3e4c12703f9 0xd1432e47cd87f2) (w 0xd723dec7bd0ba6 0x12023e8c3710e8e 0xb1401b47d58876 0xdf201ec039007a)))) (q (q (q (w 0x5643e642c5858e 0x15361fc854c86fb 0xd72362c4350d89 0x1c5a3e6c27904f6) (w 0xb1424147178f7a 0x4840c242c58902 0xb6c17082848243 0xa6c20282e685b7)) (q (w 0xd241ab42e18586 0x101618683510582 0x12340ba81790301 0x1f5e16b83688f7b) (w 0x1f660a1813d0309 0x16261eb85890d3d 0x121234fc3f30e61 0x1022202c481080a))) (q (q (w 0x5dc204c3a707e6 0x57e1f9815e8e63 0xe6a2f0c46d0bc1 0x11640e087db827a) (w 0x1d3421d83b1064e 0xf5c24047dd87e6 0x1fae151832e8fc7 0x120a3f7c2e30509)) (q (w 0xeb41cd47f184a2 0x1bbe35886ee8fe7 0xa123fac3330909 0x94c24347f78756) (w 0x8142a8448786a2 0x10a402e813e8ff3 0x7440fb47fb83a2 0x7dc02a813e8ffb)))))) (q (q (q (q (q (w 0xfe424747ff83f6 0x5140a081849003 0x32606880c89007 0xa12068c3fb091d) (w 0xfe4375444b8896 0x14ce00785328dd7 0x1f2239ac3fb0e69 0xe1c1bc47c980f6)) (q (w 0x1456134851486f3 0x178a243c117090d 0xfcc2fb45e387f6 0xcfe22f833e8bef) (w 0x141a3afc00b0ebd 0x18ec2f4450787ee 0x1bfe1fd86fe8bd3 0x1e52402c2b9054d))) (q (q (w 0x201e14087958716 0xe9c22c4809870e 0x20361d384549017 0x60a407c12903ed) (w 0x149c1d248118046 0x11540e881f88a4f 0xf0c15e83ea88ab 0x1d9e007876687d7)) (q (w 0x60a409c2a30779 0x1dc0fc481582b2 0x20660ba8228902f 0x5fe0bf81ef0451) (w 0x24006800f01f9 0x6a4299481b870e 0x207e00780f6903b 0x342185c30b0371)))) (q (q (q (w 0xfe40c1482186be 0x26c24e482382b2 0x182c2a18736904b 0xfd40cc81828a87) (w 0x8b4125881c904f 0xfdc1e24829845e 0x20ae0db822887ef 0x7e2416c07903f1)) (q (w 0x560db87c5002a 0x1162417c7130ec9 0x1cb4114429b8536 0xfac0bc83c29063) (w 0x20ce09487c487d7 0x1b1619686c508ed 0x86241ac3ad08b1 0xe7c0eb813d03e6))) (q (q (w 0xfcc18a84590f0e 0x84440d41f3874e 0x86422b4837841a 0x3400785ae9073) (w 0x16be2de80090b7a 0x3c00680090a31 0x47c0fd45bd8cda 0x2407c466d841e)) (q (w 0x2742e9483b801e 0x20fe1518650907b 0x156241ec0a71079 0xfcc00c45598546) (w 0x5240c04019874e 0x5e39e80169083 0x3400780090be5 0x210e04f85ce8e7b))))) (q (q (q (q (w 0x42422c0d90b39 0x198439e4011801a 0xf1e00783c68cc3 0x97a39ec09d0191) (w 0xcfa423c20501ae 0xe24229433f8a3e 0x6dc218451f871a 0x11b427d832e9093)) (q (w 0x8fe11f859089f7 0x140a2c8c1490775 0x1ffa1a0c3430682 0x6bc115484b8822) (w 0xf5615b83d4835f 0x213624e85090511 0x1c7a3f9c1230fe5 0x133238fc40902ea))) (q (q (w 0xd2c16d457f8afe 0xb62427c37306e2 0x1bd43624851887a 0x14ac3eb46c58ae6) (w 0x215608e818090a7 0xc1c02182950e45 0xd9c1b48477056a 0x15c405d80b9019a)) (q (w 0x137425e84c70d7e 0x2741a2821f09c6 0x1362021c4610476 0x98a05cc0a70672) (w 0xf243fa40bb8d86 0x1c4c35f840106d2 0x10e211dc4f109e6 0xec422c42958602)))) (q (q (q (w 0x119c39742b5842e 0xd1621d8482860f 0x10e612f81e1043d 0x57a25ec3c90ec9) (w 0x1242271c3c9059e 0x1cbe24c87238146 0x108a3fac06f0921 0x1dfa14ac41f052a)) (q (w 0x1d5434f442386f6 0xfc4205469f87e6 0x29c362477f87ae 0x29c05984610672) (w 0xa8c308485788c2 0x216e0a883c490b3 0x21760b781790789 0x102c20683e50f9d))) (q (q (w 0xb7616e87ee8f9f 0x1ebc20247ef8f9e 0xdec0d687a890bf 0xea4171840c835b) (w 0x1ea608f87fe8753 0x117622e845f0cad 0x1eea22dc45b0cb5 0x3dc0fe47bb82ae)) (q (w 0x20740078009001a 0x125c25d80a890c3 0x125e0ba822c8153 0x117c36244bb82f6) (w 0x4740c280268d8b 0x117c23b48638312 0xdec15e48658672 0x116e22f845a857b))))))))) (q (q (q (q (q (q (q (q (w 0x1cc2433c2010931 0xe9c316473182f6 0x21ae16b85a490d3 0x116c32e84650d09) (w 0x21b61d6839e88b7 0x21be1d8819d0819 0x534438c1910305 0x65408f818490e7)) (q (w 0x47c29b818490eb 0x20ee006883a823f 0x111c43bc21508ad 0x1bb43a6881a90f3) (w 0x34057487b8876 0x11a433e487d801e 0x82c430487f88ca 0x93440c4881841e))) (q (q (w 0x220644081f89033 0x220e11486e502c1 0xf0a1e3c675078d 0x2216246881b1076) (w 0x1f3a24bc24d092d 0x9bc0b7844510be 0x12341268497045a 0x3407b81f684df)) (q (w 0xd5c36b44978012 0x1f5a141c2810506 0xd6c3b247cf86b6 0x135c3eb435b8fae) (w 0xce42cd44d785ae 0xc3c033485f8b52 0x176c1218682910f 0x176c04f86589113)))) (q (q (q (w 0x12ec0cd84089117 0x1e9612387a48977 0x2236299883b045d 0x8ba3d2c0990f49) (w 0x220243ec83b10fa 0x11b43014881903a 0x118432e488f814e 0x21ee299887a9123)) (q (w 0x11d423b82b302d9 0x1dfc0cd888482db 0xab419742b387ae 0xcdc2c087cb0dea) (w 0x195c231865a855b 0x54c116446390fe 0x21fe01780c282a7 0x54a43ec53310f9))) (q (q (w 0x3c00841538496 0x74429940118012 0x12340cd83ec9127 0x94c1a9852887db) (w 0x13440a087fe86a7 0x14cc24b452988b2 0x1ffe2368890892f 0xaca038c4b100e1)) (q (w 0x13ac21c42b3864e 0xc9e260868909be 0x10e61ee82530fa9 0x39a258c20f0f59) (w 0x2ac2f940e7891a 0xeac1a847ad815a 0xf1244ac4531123 0xd4c0aa83dd054e))))) (q (q (q (q (w 0x51c3ed4897891a 0x6943bb4147891a 0x123438d47db889e 0xcbc09b832c8e37) (w 0x226621f8456826f 0x117432e84690cfd 0x1b0636087d688bb 0x34004800f0a09)) (q (w 0x2400785008a0b 0x192c369489b801a 0x195a369c5fd0cde 0xfba44ec67f0672) (w 0x176216842f00ba 0x1d0a44fc43f1019 0x15d428e47438676 0x228636884748aeb))) (q (q (w 0x13fa451c16f1075 0x24006800f089e 0x1f940df48a58bce 0x22a62ae8736914f) (w 0x1f6a24bc00f092d 0x1ffc36547db88ce 0x1c6c403883a8d97 0x12c23ffc81b091a)) (q (w 0x1b9405744b180ee 0x11b432040af8456 0x119c32d480788ca 0x1e12403c8070c6a) (w 0x242f748ab891a 0x226a456c00f001a 0x11a43f546718ce2 0x226e32a88ac8fd7)))) (q (q (q (w 0x42456c20d0a15 0x1c4424b40118b42 0x36606c858a892f 0x37e2e080df0bb5) (w 0x1a72388c37b0c79 0x29c32e48af85ae 0x29c2cb48b18c86 0x1e403d80fc9167)) (q (w 0x22de16b8680916b 0x207e0068009103d 0x173c45cc09f0c69 0x1d743ac85d29177) (w 0x14162eb8504917b 0x822ebc60b0cb1 0x8601c803b053a 0x1ae201cc0ad02a5))) (q (q (w 0x113c2af415387f6 0xea61f983a8853b 0x151a08fc48d023d 0x83422a454788d2) (w 0x157e1fd86f088ab 0x225a35cc48d0309 0x9f43f348978072 0x149e1c0852684fb)) (q (w 0x213a1eac38307a9 0x45c13747e781ca 0x14a6108852884df 0x682021c0d50085) (w 0x45c3f740d581e6 0x103e230840e8343 0x10b209bc465026d 0x44c29447ef86f6)))))) (q (q (q (q (q (w 0x66e0cd81a08a53 0x16320d0c3f3081d 0x20ea207c59b0676 0xf2c33148bf82ea) (w 0x177e05085de9183 0x69a07dc1b501f5 0x1c542f040038006 0x69e26e86c7043e)) (q (w 0x87a089c1130f51 0x68c16d45e1813a 0xb6e35a82848347 0x8235ac14d1075) (w 0x3e20b9c18302e6 0x1c56116822b036a 0x2423d4c2f70861 0x17fc38a48c381da))) (q (q (w 0x1b9e0e886e68bff 0x16602c805b0865 0x215a02dc55b06a9 0x1ad238ac4df0472) (w 0x1ad60c281870286 0x101a220c4410f51 0x2102203c3890716 0x86422c47a98312)) (q (w 0x1e1c3c283a70892 0x8e427d484187e6 0x19fc3f5865c90af 0x231e26e8220918b) (w 0xa922efc5df0cb9 0x175c32b42a58576 0x1bd4462832d0baf 0x101c1cb48c98ae6)))) (q (q (q (w 0x145c09984ac9197 0x1e740e38167070a 0x97c23b830105ea 0x34c2c6404b8096) (w 0xbac1d7861282cf 0x1682175c36d080e 0xdca16cc2d905ca 0xb961a582d905d6)) (q (w 0x36606c88450b71 0x182a175c0db0cc5 0x20fc11c86110da2 0xbd633286510cc6) (w 0x16aa1b6c0d30ba5 0x38c2df440781ae 0xc041e78418895b 0x11e409985fd0cde))) (q (q (w 0x71c3ef860b10ca 0xa8c194815d0472 0x14ac363853509ea 0x5761b3852d0ae6) (w 0x1962180c2390bad 0x156c1ae451790b2 0xd76283837b058e 0x147c21e82d9072d)) (q (w 0xfd401342d986ba 0x1a32172c35f05ca 0x1e521cbc84700da 0x2cc36245a1870e) (w 0x16843d586128167 0xb641a782e507e2 0xb9621f878685b3 0x232c160843d06a9))))) (q (q (q (q (w 0x16a2d0c3f305b2 0x16e283837b058e 0x13ac27684dd0165 0x13b60ff85b08167) (w 0xb6616c805b0b41 0xb6a2d8c3b10f65 0xa1c3e142db8e1a 0xbb42b883170de6)) (q (w 0x12a616b84a90c16 0xd3c28f87f708a5 0xe2c309468d8696 0x141c17e835d00b6) (w 0x1b16068802685fb 0xfec3f046d186be 0xa2c21284590732 0x1a3430982db0756))) (q (q (w 0x1eae1a58795869e 0x2324110804b043d 0x1f5c29a852d094e 0x1f5c35e821b0d96) (w 0x145616985148097 0x1b1c35f832906d2 0x10623d9c4eb09e6 0x1f7c3ce81c70266)) (q (w 0xa8c0ae83050f66 0x11e423b83cd079e 0xbfc1688514860b 0x1b1c35f832906d2) (w 0x57418285710af2 0x11c10f415d8546 0x13043ac815d094e 0x29c38a80db0a4a)))) (q (q (q (w 0x10442fe866f0a2e 0x12a17fc4a902bb 0x19ec05380db0166 0x86c36584110bf2) (w 0xf4c14386188097 0x1c6438987c3076e 0xb5c2b885770de6 0x2ce151860b0796)) (q (w 0x12c17f848d02ba 0x1b4402d823905ea 0xb6410d86cb0666 0x57602a81f08097) (w 0x7c61e588a10fd5 0xea143c213102d 0x10b217ac2c10592 0x16da17fc453071e))) (q (q (w 0x157c07486230e7a 0x1e740c480270b36 0xbfc18b4305819e 0xf3e1af856a879b) (w 0x15ec27a84c90609 0x174c1ae87d10602 0xd7c1e787950666 0xc16025865505b2)) (q (w 0x15e435f80db0fad 0xc14328805b0602 0x12c16c86590666 0x97c06787d08097) (w 0x1bfc31881e1079e 0x16040a4821f004e 0x1bd427d84f5094e 0x19fc46282a30a4a))))))) (q (q (q (q (q (q (w 0xccc1ae85df0e02 0x12c32e821b0d96 0x1f841fd87a683c3 0x1eac0f0430588b2) (w 0x18420f0c04b0cf2 0xa8c1aec0db0eea 0x19a402d82d70cfe 0x197419981e100b7)) (q (w 0x78616c804b0d06 0xccc0f0835f00b5 0xb6402586830cba 0x16e06984068097) (w 0x19620f0c8c10cc9 0xa8c28e42d985ae 0x101e2568662879f 0x106606d80d30ba9))) (q (q (w 0xea2254c1990309 0xc441cc43a98332 0x12341c383890e1a 0xf5c1f887ae8713) (w 0xb1c356835687e3 0xe4a256c50706f6 0x11b4150439384f2 0x13ac20c825e8543)) (q (w 0x17540508237034e 0x11ac21d80a18ca2 0x147c2a741a78436 0x43a27dc43b08a6) (w 0xb2410c87b70052 0x21ac41e84d88053 0x1a4047808d007e 0xfbc376838f063a)))) (q (q (q (w 0x5dc35880290426 0xb0416481d304aa 0xbec18483570ee2 0xa943a683a7079a) (w 0x114c26881ff034e 0x13ec05883330876 0x13ec20c821b0096 0x114c28f88910096)) (q (w 0xa63c5804b0876 0xfe189815d0d75 0x5dc3588181004d 0xc243b881d304aa) (w 0x1741c8838f0636 0xc6a02ec35f091a 0x13d412f408d85fe 0xbd443583690a6a))) (q (q (w 0x1dc4118825502ee 0x3ac046830906ae 0x28402e82bf0426 0x10ec2298333074e) (w 0x11ac268803f03fe 0x22441af84190436 0x12c21d84530a3e 0xd7c256403f8052)) (q (w 0x236363885280bb 0xa401f889100b9 0x12c21d851f08a6 0x1f34068834c8053) (w 0x14ca01fc35906be 0x13e2025c1b1029a 0x12c115408f8f76 0x1ec3a2404b845a))))) (q (q (q (q (w 0x2ac07e40a1825a 0x4b63dd808f0163 0x184c1d5828b0609 0x1a3416d851f084a) (w 0x5761af834b069e 0x154c3eb825d0e6d 0xb5c2a487190d7e 0x14ec269814a834f)) (q (w 0x69c28e83bb0236 0xa8c05983cb0482 0x18f4321863f0c6e 0x53440d411b87f6) (w 0x4ac1cf83ad030e 0x3f20a5c3fb051a 0x1e6c18a815700be 0x1d3422c839f084e))) (q (q (w 0x92c40d8123075a 0x52c09680bd017e 0x1f5a02fc3fb0826 0x151c331867b080e) (w 0x206c36382150a56 0x2640a4814d065a 0x2fe1ba822b0452 0x2fc123824b1035)) (q (w 0x10ac212874d08ae 0x574199805f05da 0xfec091886c80bf 0x46c02f80d0817f) (w 0x17e199841102ba 0xfec146812b0741 0x2ac07c8228825b 0x23e3dd808f0d4a)))) (q (q (q (w 0x2234055c3fb0fe5 0x4b404780bd0496 0x156c39983550502 0x1044199811b00be) (w 0x5742d0845d0052 0x2c202fc027007e 0x78433440b1815a 0x20dc09281f6817b)) (q (w 0xe4006411b836e 0x52e35f87d68073 0xe8c3b280db0f9d 0x23c146812b073e) (w 0xdd41dc408f87f6 0x48c05587190302 0x150c44d85710312 0x8c4123824b0bae))) (q (q (w 0x195c1e583fb011e 0x1944307865905ae 0x17c32e863502ba 0x117401f80290666) (w 0x6240c1403f8b42 0xb1c15d86ea80bf 0x104c3a68838811f 0xfa095c309061a)) (q (w 0x57627d803f85fa 0x14ac3eb87870c7d 0x173c07087430d8e 0x10ec31b86350666) (w 0x18ec01f843b112a 0x386014863d02ba 0x98a0aec03f0846 0x36c312405f80be)))))) (q (q (q (q (q (w 0x90621d874c834f 0x924126874d10f9 0xa0c21d812b0ee2 0x5e40c1412b86be) (w 0x21f4126814d0faa 0x4ac43c80270e9a 0x1b14246835f0506 0x4ae01f843b02ba)) (q (w 0xd42056c0ad0181 0x4ac12786df06c6 0x20aa060c03f02ba 0x382095c3e90046) (w 0xafc2f4415d8f16 0x10ec21c83510766 0x1740ae425d8c76 0x30401480e104ba))) (q (q (w 0x46c40d4029807e 0x3f40958249049a 0x212417d85310142 0xfc06080290876) (w 0x1f2403c80f88053 0x148c2c3403f83fa 0x9a050c5c900bb 0x1d6442140c18d6a)) (q (w 0x27c32d40e1819a 0x5761fd861a8237 0x132413080b70199 0x128c2ae81e309ea) (w 0x2de16b840309ae 0x11da12ec33b0cb5 0x1242140c4890486 0x80406684990136)))) (q (q (q (w 0x5340be420183c6 0x80412f82310e0a 0x111c14288a50066 0xf241408685088a) (w 0x1324389857307fe 0x14d4297852d09ea 0x62c0c6825d0fae 0x199c16b80b70312)) (q (w 0x169c07280e90bba 0x180432686730cea 0x202c34084b3019e 0xeac1d18457086a) (w 0xc9a05bc1df08b2 0x78c35940e98912 0x274074875d03ca 0x190424485dd0e0a))) (q (q (w 0x3a607285a6813b 0x199c38b87d70d01 0x3440df835f0e62 0x13cc35f814d0f3e) (w 0x57404e814d00be 0x19d40ef84b3114a 0x7fc10a80e902fb 0x2de30d80cf016e)) (q (w 0x6e2074c3390cb5 0x24c22b81db061e 0x31c017801e8403 0xc3c118828d0122) (w 0xbbc3a5831b04f6 0x10d4228830b0372 0x22940ff846f0912 0x31e0ef84b3042a))))) (q (q (q (q (w 0x1f7c33e88230c81 0x1ce40c484f50796 0xb5c3eb84d70a6a 0x1e1c22986810746) (w 0x7fc10a817d018e 0x9c32d83390402 0x11bc05b84890cea 0x97c3608680818f)) (q (w 0x2b20bec4890bee 0x8e42ee8641005a 0x3a40be82310486 0x85410b808b114a) (w 0x2dc0ef867503fe 0x31c03a807309fe 0x17743dd8640805b 0x22e11882430472))) (q (q (w 0x22c24485cb0fad 0xb44058681004e 0x31c03a807309fe 0xe540c3402d81d2) (w 0x9c18b84ff02ae 0x184c18482f9013a 0x1d2c13e8017050a 0xd7c1b883730e8e)) (q (w 0x19d4237802d0cce 0xdca00bc0b702ba 0x19d41af83710532 0xd7422688b6805b) (w 0x225c1fb8641053e 0x9c32d839302a2 0x85423d88a50f82 0xeac0e0845908a6)))) (q (q (q (w 0x12cc0ae86750f4e 0x1a14016866703be 0xb619980b7002e 0x274045c14d0f3d) (w 0x19d40138879114a 0x5c34281df0966 0x5c342802d06a2 0x1cc4242402d8cea)) (q (w 0x1114452828507ce 0x77c33a8787088e 0x94c126809c815b 0x121423f81d9114a) (w 0xb404ec1df0cea 0x2de00b86850966 0x2dc1f383dd0389 0x21e4452802d015a))) (q (q (w 0x77c00b86850966 0xf7404e40ad8cea 0x57405687a70382 0x12cc43c88a5005a) (w 0x19d40ef80170d0a 0x17741af87e6802f 0x36c06986670b4e 0x186a00bc675002e)) (q (w 0xefc3cd402d9042 0x210422481c10432 0xb0c14287871016 0xea40cc8409081a) (w 0xfec00b8675074e 0x21204ec1df004e 0xe7424e801b00c2 0xc7c19085030956)))))))) (q (q (q (q (q (q (q (w 0x13cc25b86bf0d22 0x35c102806d09de 0x140a030c18d05ae 0x1c92056c31f0642) (w 0x12e404381c9008a 0x1b4349836b0a6a 0x5640e08784816f 0x17741a981bf114a)) (q (w 0x8cc11e86850c82 0x2b41ce823f0386 0x1844238231016e 0x19cc33a818b031a) (w 0x35c10286010c9a 0x9c1fd80170b86 0xb433382d703be 0x2941a340c78556))) (q (q (w 0x1cfc412849d08de 0x1a4418f8321015a 0x1a2435f80cd0fae 0x128c27584f30746) (w 0x9fc15580c704c6 0x180432686730cea 0x170c06b820500da 0xb433382d7002e)) (q (w 0x13f4098853e818f 0xadc18f83210432 0x10043eb869103ae 0x1c4c35f845908a6) (w 0x128c27884f30746 0x3a616b80d704c6 0x5340e080ab1149 0x8cc32081bf02b2)))) (q (q (q (w 0x211c1ce82310386 0x9c3008061015a 0xb4333867501d2 0x77c00b85c3040a) (w 0x1902030c6730c9a 0x111434288230fbe 0x1d340e0828b050a 0x170c1028785017e)) (q (w 0x2ae33a83fb002e 0x8fc1a083d10949 0xac43b240bf8912 0x14bc37987130f62) (w 0x1ec2098c2d70a56 0x1f5c15782b70efa 0x14242a083a50262 0x22c320413185ae))) (q (q (w 0x2fc3428233114a 0xb5c01388470156 0x4c41ce81c30312 0x3a430080d7031a) (w 0xb433386810cea 0x77c00b85c3040a 0x212045c6730c9a 0x33424e801b008a)) (q (w 0x13ac2778689096e 0x18409884ab0116 0x35c03686010642 0x199c06380e9031a) (w 0x5c2e18205005a 0x1a04339864d03be 0x14d427a88468037 0x63400d836b016e))))) (q (q (q (q (w 0x1a0416b80e90316 0x18043268673013a 0x5c2e180d7040a 0x5e0ef802d0cce) (w 0x169a00dc1d70431 0x157c0134017802e 0x115a016c2610312 0x20b2030c20d0ffa)) (q (w 0xcdc1b4408b8356 0x1e427f409d85a2 0x5c31780ab80f6 0x55c030813e816f) (w 0x2c09481f70dfe 0x1d8c00b862f016e 0x1ed205bc0170c5e 0x7bc10883c707f6))) (q (q (w 0x5c31780b7041a 0x18bc05581fc817f 0x2fc055c129002e 0x98a05fc0170c5e) (w 0x6240bf40c78476 0x1aac34082d7018e 0x7fc05f814d049a 0x38c108820d078e)) (q (w 0x18bc05b82130b86 0x2fe3688667002e 0x31e00b86ff0c5d 0x8341e380bf029e) (w 0x5c31780b70422 0xf1c0a786fe817f 0x18bc05b8211041a 0x1ac24e40e9802e)))) (q (q (q (w 0x8740cf80aa8263 0x8e43ef84eb09ba 0x31c0a4814d0c82 0x122405f868501d2) (w 0x84410683c703fe 0x2dc10985c301c6 0x1b4433380170c5e 0x2ae0a18112802f)) (q (w 0x2de10687fd1019 0x1d5a00bc0170c35 0x31e16780bf87e6 0x3a60af8179017d) (w 0x332089c1390a4d 0x1160358087008a 0xfda09cc0a70cb5 0x1b24197413f8586))) (q (q (w 0x23c1bc82a6829f 0xce4194408f8dd6 0x6d4029822e82bb 0x5fe0e9845682fb) (w 0x120a060c48d0181 0x6ae223845703a6 0x6d600680090ecd 0x6e60c987690d55)) (q (w 0x6fe10b82151075 0x1c1a0ebc19f0445 0x38431a41d987c6 0xf5c20240e1917a) (w 0xfd40c987888403 0x111c3c88456842f 0x8be06b8396843b 0xaf211dc15110e1)))))) (q (q (q (q (q (w 0x10842c0423d891a 0x32604f80c8847f 0xd9a13dc7410915 0x74c2c9427d8672) (w 0x98c0ff845884ff 0xa0e04c80cc8503 0xe9c140c4f50501 0x33404c804a851b)) (q (w 0x98c13081e30462 0x1162025c4f50992 0x208a00dc4530036 0xb5c1b5417982f2) (w 0x45422382c48533 0x9243ad8480854b 0xabe2888586854f 0x9ee23482a304f5))) (q (q (w 0xac612582470f01 0x4d40b481c90e49 0x2241318045010e 0x21e1bd871a808b) (w 0xf0a044c0db0cc9 0xfec0c341c987f2 0x97a15bc12902ae 0x34c3814045808a)) (q (w 0xaf62b783bc8577 0xb062e986110b9d 0xb0e32c80a70c7d 0xb1622781a50ef1) (w 0x1cd2064c33f0191 0xedc32442c9832e 0x126216dc26704d6 0x32c3fa821f0466)))) (q (q (q (w 0x7a43918866843f 0x129c06a821f0c06 0x9ec32d40d5899a 0x8d410180d483d3) (w 0x1a54275826104c6 0x14e029836481ab 0x80e1e384651135 0x153210fc8010c35)) (q (w 0x5641fc81830276 0xd7c10f84628467 0x201c3f2845a843f 0x6d437f879e85df) (w 0x19d422d823305de 0x201c231815907f2 0x208c0134233804e 0x118c403818905df))) (q (q (w 0x118c177880685eb 0x65410e820285df 0xbd43608260843b 0x8cc199821f0cce) (w 0xbe430e868085f3 0x13cc35f8369059e 0x199c231845b04c2 0xbd41198333043e)) (q (w 0xfe404781c885eb 0x8742d3408f82b2 0x8c4357808f07ba 0x201c013815905ea) (w 0xbbc119846308b6 0x23e10f866701b6 0x80c3c8875b08ad 0x20542cd81950322))))) (q (q (q (q (w 0x23c232815907f2 0x23e013880708c6 0x35e06d80d70b71 0x3ea09fc2b9027d) (w 0xfcc3bd40fb80f6 0x9c15b80fa8407 0x123418a83a081f7 0x87e435859c843b)) (q (w 0xae002802b0041 0x21aa0e4c1590391 0x1a0a119c2cf0816 0x5240eb42b785ae) (w 0xae609287c483af 0x214407442ef8422 0xfec43942f5822e 0x20ea17cc0270b2a))) (q (q (w 0x227a17ec13d0e42 0x3ec0fd42ff841a 0x5f40b8805281f7 0xc2e40d86e0860b) (w 0x6dc3a4817105fa 0x3e217ec1d3027a 0xfa2029c82b00a6 0x6dc0fc81fd05fa)) (q (w 0x3ee07d81f681f3 0x118c441820d1065 0x92422e41f7822a 0xbbc2de41f783ee) (w 0x7f60fb846302e2 0x1d1406e80690d15 0x7fc107813d0b7e 0xae423187490132)))) (q (q (q (w 0x93412785bd0bb2 0x7dc23181fd08ba 0x8442de40dd8462 0x20ac0fb814d1066) (w 0x376013846301ba 0x582029c12b00a5 0x3f4094817d060a 0x15e23180570e9e)) (q (w 0x92412681250019 0x14c02b845d0caa 0x118c00a87c503f2 0x1a2a00ac0dd08d2) (w 0x86c367823106da 0x20ac3a4807b0132 0x7fc06e846908c6 0x22fa02bc069002a))) (q (q (w 0xc2c41d41258716 0x14c0e981710422 0x54231805700f6 0x1e44126889a80a7) (w 0x5d43ea40579056 0x15c011822702c2 0x543a2813d08ba 0x11a4231805301f2)) (q (w 0x4a43a2401581ba 0x11ac00a846300a6 0x8e21d842c802b 0x204a029c3fb0df5) (w 0x5e40e4405788d2 0xae088802a81bb 0x68a07cc6df0809 0x11a40f8412b86be))))))) (q (q (q (q (q (q (w 0x5ce088817282c3 0x5ca059c4690165 0xce405941738322 0x5d60c485e28167) (w 0x5e612682491035 0x1f5204bc0ed012d 0x5e41428483058e 0x3b621d83ad0756)) (q (w 0x12120bcc1790905 0x6240c2417d824a 0x1bb407686f88347 0x1b8c22e844108d6) (w 0x6dc23540ed88c6 0x20240064015802a 0x22e20e4c48d0ffe 0xe8c1e941f1907a))) (q (q (w 0x1ec03c810e83ef 0x1ee373853280f3 0x110c24181d309a1 0x83e16481c883fb) (w 0x89e2db806d0c45 0x2312124c02f0189 0x10a422b424f9162 0x1f445582190636)) (q (w 0x9a03ec1bb036e 0x1f400d83950e12 0x1f60db88ab0d4a 0x21cc15cc01f1185) (w 0x1a9418a8039110e 0x1e9c1af80270732 0xe244558533091a 0x221c00f8096858f)))) (q (q (q (w 0x9c246803910e6 0xce43b9401f8a66 0x181c28083cb05ae 0x114400f85190bde) (w 0x10d422e82c70746 0x1e9c0dd842d0046 0x14cc10b80dd091a 0x1f401383891156)) (q (w 0x19c15c401f86be 0xc4c352803910e6 0x22ac3d38533003e 0x9c1c48437091a) (w 0x1cd200fc35f00fa 0x1672029c053028a 0x55c029853310e6 0x17cc1c4848d004e))) (q (q (w 0x7e0dd835f003e 0x7e00f812d004d 0xda442f8873004d 0x14e37b82d701b6) (w 0xd416782a90595 0x22241e4832b0dca 0x219423a80890462 0x15c4029833907a6)) (q (w 0xa8c19886c70a56 0x1e3c04c83a3091a 0xf4c32c405381da 0x14e1d180530cba) (w 0xbac33d808d0659 0x2640298657113a 0x17a029c0ed0f1e 0x78c0138067829a))))) (q (q (q (q (w 0x132406d80cd05f2 0xa14029855d09ea 0xa43d386ed074e 0x26421784350712) (w 0x123418883990f1e 0x1f61af843305da 0x22612688190909 0x1f434a855300a5)) (q (w 0x1e9c142843501da 0xd7c176842f0712 0x10cc1888399074e 0x14e0148089091a) (w 0x12340128155010d 0x1ca42c8822880fb 0xcc438b85210496 0x78433182a302c2))) (q (q (w 0x117432886690cca 0x2340fc8052811b 0x2241d3845100fa 0x50440f878f0132) (w 0xc4421a83990742 0x10cc21782ed0626 0xa41af848d003e 0x166a00fc389086e)) (q (w 0x21ac2cb85a90c12 0x6240c880538d46 0x207c002876d0306 0x43c1d083990282) (w 0x7e4376812d09ca 0xe9c189842f08a2 0xe241cc8141103e 0x10cc17d83110742)))) (q (q (q (w 0x9c246835f003e 0x8f40a8802680fb 0xf3c16a82768113 0x1484389872907fe) (w 0x20fc0b08331067a 0x29c04481e10cc6 0x194431b86690cca 0xaac03e865f0c8e)) (q (w 0x1bb41d382850d96 0x10dc1af84110f4e 0x10bc21a82ed003e 0xe640a0881f0746) (w 0x10cc18883a10712 0x7bc22b407d891a 0xbec0de83a10ff6 0x123400f807d0622))) (q (q (w 0x114418a81fa8113 0x236246839b0742 0xc6c04bc39508b1 0x10b404681f503de) (w 0x8a046c08900fa 0x27c0b040238112 0x190c31e863f0b9e 0x1c0435940dd8c6a)) (q (w 0x1c5c20c80dd107a 0x1cb406240dd8d96 0xd7c24680dd006a 0xd60ff812f0052) (w 0x1a9a043c151010d 0x25c043803507ca 0xd6246812f072a 0x25e013848d02c5)))))) (q (q (q (q (q (w 0xd404b8087004d 0x1e9c29982850636 0x14402a80231156 0x95c003800b00b2) (w 0x2242168435011a 0xe2400f807d033e 0x14da003c437091a 0x12340dc400b8276)) (q (w 0x198c05e827a803f 0x217c3e540238ca2 0x217c0a78368806b 0x12c45440518546) (w 0x14432e86230cb2 0x6ec3e386a3006a 0x21ac22e8189036e 0x206c0c883870b3a))) (q (q (w 0x12343c4821706f6 0x109c0bc881b06be 0x8b404c8029000e 0x12e0fb8658806b) (w 0x9a01ac035004d 0x1c40d8035029a 0x6041c88452806b 0x734112848d004e)) (q (w 0x92c014842702f2 0xd6003881b006a 0x1234013814d1061 0xd6003881b006a) (w 0x1e3202ac217004d 0x206c02cc34502f6 0x19fa03ec029000e 0x21e32e88b100a2)))) (q (q (q (w 0x64c0c880530b39 0x22cc02840538312 0x22638a863c80a3 0xce41b4852d00a2) (w 0x11ac043846b0b36 0x882028c59d0466 0x29c0c1814909c2 0x18dc33182a30472)) (q (w 0x21e23586510cd2 0xb0404c80e510fd 0x2242e487eb0546 0xda4295852d0d8e) (w 0x15cc18040898672 0x2361b4852d0812 0x13c061881101f9 0x18d2017c0e5005e))) (q (q (w 0x1b1c1278089011a 0x282027c3690a56 0x176c2ac804303ca 0x192c33785fd0cf6) (w 0xadc16b863f0c5a 0x13c167840b05b2 0x14c028846b010e 0x1442f1802f0e2e)) (q (w 0xba021c05306ea 0xbe35184190bc6 0x10c027c1250305 0x14c014848d005e) (w 0x206c01a802700fa 0x60a017c35f000e 0x5c4021c027091a 0x1f4029802f0113))))) (q (w 0x9c01a80071036 0xbe003837b06be 0x14203ec0531035 0x123403e837b009e) (w 0xd4003802701b2 0x27c35f005e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949416089176902293798930),(3,133605831205044),(4,1026919682631073927),(5,100617193595030),(6,1026919682631073931),(7,1026919682631073939),(8,98967590600848),(9,109962371203209),(10,133606367748219),(11,16241320050),(12,1085491767225467048),(13,127555564011672),(15,1085495068511821997),(16,53198934889711963091337350),(17,76171182126842484617904170),(18,1071985919098314891),(19,174),(20,1990877),(21,6494033124652429222027),(22,175934141857824),(23,8966122022607384805529),(26,1094497317548359848),(28,8412557569709195894923),(30,53199082463666751790989448),(31,6752310067930112245898),(33,14966718634),(34,435608955238972847604703857335123000369174),(36,7545972485668694524207276902482002),(37,111230030891108704493248602),(38,127242468005662085500534803),(39,76171292757744245391294608),(41,9298167921732606091437),(42,16174768301),(43,1630361895557619754),(44,139104530170029),(45,10470228001),(46,23287775350),(47,11806988160104103608352),(48,12282405030),(51,96722847061618768919068704),(56,1765440742353985554),(60,100616925012106),(61,9335079442970366541992),(67,5111756550309346214412687365652576),(68,122608231514285),(69,101167352160403),(71,1982587),(78,1585320401255899168),(84,27203266172774358056132626),(85,8929061901823307538601),(86,123314123386405014953541657),(87,846779546229506194),(88,1022419930287661190),(89,71935698462054451558178876),(91,132503433552038),(92,37782510941179011878092822),(93,3579082725449594699808),(95,16174940336),(96,8412719703145212969126),(99,16174678097),(100,4612095891077146583065),(104,1818799),(106,2474746155720355867792517684805664),(107,15033630753),(108,123155504037921),(111,8855139800492855271457),(112,1288131758478589974),(115,8892389112049942503569),(116,16174940333),(118,15704932475),(123,91819019944070),(124,1139540462124204220),(125,102816686727334),(134,14905419600110310195234),(137,3874140545991747928098),(141,133048557608987),(143,1004403333962997910),(144,1071953480082858119),(149,8412728722437417648273),(151,819750800968704134),(152,1842008533760155671),(155,856689267492560266759206354970),(156,133048557854747),(159,129206643695786),(163,124259780731049),(165,1932106369059225632),(169,127558516924591),(174,104576695632176337960714314),(175,16175169744),(179,10470162465),(182,4237311749177358838688117838567301463753162818),(185,71937543406706940905136262),(186,11745157169),(190,9335043396581228634280),(191,16376111285),(205,1085498366308491409),(208,8891893646813913636896),(209,130853629116465),(211,123157516566561),(213,16980345013),(214,1139544312159592629),(215,846779546430816403),(217,1099011913835520147),(218,8781677098768579002536),(223,1026922431410167961),(224,16242262243),(226,76473413581748347780825288),(227,114859759342613975515176992),(228,1058468520059568296),(231,123155772080155),(235,11585361516639329673242),(236,1139543211641249949),(244,8928755619110864117802),(248,102265050603547),(249,132506117669015),(254,139104530170037),(256,76473450479740094089068732),(257,16175087782),(263,72846451605897735960887466),(270,124259780575383),(271,131956428898385),(275,100065759412247),(279,32989040033817),(285,1071985915675910289),(287,4501537042520552914994),(288,16980533417),(292,66497856833785376934101137),(302,1089933788496764957),(311,9335137991415326679194),(317,531484136839012394),(318,12987070831177367224352),(319,15570804917),(320,238059837063200),(321,157240564908054),(323,12282380441),(324,21878079559),(326,238060441042976),(330,7545972485668694524207276902219826),(332,1585329197751664672),(333,14027399352),(334,11437499272096421175334),(336,1558296054712647739),(338,1139542662825083061),(339,1139540460647653546),(342,36876591366746782084366362),(343,22482468982),(344,589328374445270574476238848157),(345,626470506330030858474769252497),(346,16174620825),(349,563014832325263389),(350,4501537037571609673770),(351,16308953269),(353,131953878499355),(354,4501523500381562552346),(364,131947905630289),(365,1630431716156735555),(366,1085492868750647441),(368,130307766091985),(370,16309428405),(372,1008921229120831632),(377,1522266157712302098),(378,133606837854381),(383,133606837510325),(387,11585073225236054728730),(396,16376045747),(416,123315045737123898500644930),(418,139104530170044),(420,1139536065151606984),(424,1139536064882999453),(425,139101979648157),(429,4169450606599229636640),(433,16980533449),(439,1103484725191131290),(443,23757406307),(446,1058470169796796554),(457,123160135016604),(466,197919140020264),(480,1950108670390173718),(483,1089970077414260850),(487,13356005721448725102683),(490,307042076882487431396084695084),(495,8892393620597372199057),(501,76171182144862937689759914),(502,8892389116998751461521),(504,1139543212648112304),(516,16175169712),(519,85771571437661),(521,133604757168309),(523,16242196681),(524,15033663521),(529,139104530292918),(542,16309428437),(549,9335156008563756302517),(550,132506923163821),(554,127555631227030),(561,16242262139),(565,15704998011),(579,9335151509361906786461),(581,28455157878),(584,213859441066002),(585,15237560103419438186538),(586,216058464321554),(587,828762948831117480),(588,14315123789751604543522),(589,222655534088210),(590,224854557343762),(591,8892402627796627038377),(592,3449143),(593,4169432579003828797472),(595,3547451),(596,1085498363825406097),(600,12282306713),(601,1384601),(605,1085470326144581777),(606,1657454962584387681),(607,3023135),(611,3514655),(612,3547423),(613,14499591248083033849922),(614,28992028790),(615,3187015),(616,16980533432),(619,4169432588352093552672),(620,3579082725447983906838),(621,3547447),(623,3416379),(625,16174129233),(627,3350845),(628,80273610948709),(630,14020088513049064341561),(634,3547457),(635,1139543212648366288),(638,14942313105852063088706),(641,15052993570294320398402),(642,810742502202245148),(645,16980050101),(647,3481935),(648,3514703),(654,13356005721448725102666),(655,229),(657,3514715),(660,139100704661673),(668,139102986404021),(674,3416427),(675,3948044635120968810538),(678,129205167055014),(680,549504029483728928),(682,130853629116459),(683,139102985822269),(684,3948017612971300880406),(688,3449203),(692,1974494),(694,1139544312226742453),(697,3416445),(698,12359881541468409315402),(702,16980517077),(703,4501537011730468913178),(704,27918286966),(705,28186722422),(706,1507445),(707,28723593334),(708,1139543212648267957),(727,810742502202212376),(728,16174735529),(752,11585104750433446281245),(753,11812593799),(755,819754099772031030),(761,1008886590141939808),(765,57128644878783260614418486),(767,6936818045462168944774),(769,549504027872935958),(778,1441184319908610073),(779,102816485294234),(816,1008905284121591904),(822,824254950418882710),(824,1080962878159519856),(835,1504264404458881094),(836,3383583),(839,549504029752164384),(840,193520556769360),(842,27716960374),(843,1139540462862295197),(844,4612217496515839131680),(845,4501537032073648996384),(846,4501537032073380495392),(847,132506990485670),(848,1080949679992873053),(849,15033565217),(850,1094477525801844870),(852,70124154677265752803598426),(856,139104596893867),(859,132507124990128),(860,122607359090854),(862,3121505),(863,3514721),(865,1445708812874547232),(867,3383643),(869,16912957563),(870,2842939),(873,594245071879327059109264850984),(874,1071957328440713386),(875,16980418780),(876,100617260753046),(877,14020088509752073224252),(878,14315123807345938333762),(884,8781708627814328426662),(887,9335151513212613910701),(888,130854166069423),(889,3383631),(890,3416411),(891,138554102481008),(892,16980533480),(894,127556637876399),(895,12282355882),(896,138548934582331),(898,1089973374874959933),(900,1004405532986228875),(901,13023950805777125097546),(903,1071959527463968907),(904,1094499516503900218),(905,3481969),(907,138553498763357),(908,3383659),(910,563014828567167008),(911,76171219038350535755694251),(913,1751936542890541083),(915,916112505662629218849355423799),(916,3481963),(917,139104060407989),(919,247607957310049708431498297371),(920,16174784685),(921,133605830910133),(922,96768768688297),(925,851282596235452572),(929,1558304301452582941),(934,1999017),(936,4501537029324802768922),(937,130853629149223),(938,130855911104678),(940,1288079525166710806),(941,134702725243050),(943,8929066404873044705419),(944,292188912363311109422581432394),(945,101167352111254),(946,1657386792527921249),(949,4612217496515839197216),(951,1585381974309830688),(952,9335151502765642449052),(954,1562802403186180128),(955,4501537011730468978714),(956,4501537011180109119514),(959,1139543212648169648),(961,15570641063),(962,15973761193),(963,1999089),(964,1071959527463968941),(965,1925342),(966,139104530301148),(969,15101296848),(971,1139539913106366621),(972,1139544860908806301),(976,1441205211099496473),(977,16175087817),(978,1103484725190959131),(979,15973761225),(980,1071952929722081323),(982,8264983604474263158880),(988,1071959527396843674),(989,846779546028187787),(990,1067475718978773158),(991,842273747780214938),(993,1504261105521393734),(997,4501537032073648930848),(1001,1135040163179430109),(1002,139104530301116),(1003,1585329197751697440),(1004,130854300278953),(1005,517946946456313882),(1006,16980517033),(1007,1441220604195176480),(1009,1139544862318485692),(1012,4501537042520553046098),(1013,1558304301117038618),(1014,1499305),(1015,134156727967954),(1016,1139544860908757149),(1018,1751936542622105623),(1020,4501537008980951564313),(1024,15772401839),(1025,130857521504425),(1026,14027415690),(1029,1974456),(1031,101167352135855),(1037,124806650757288),(1038,8412557571359201657000),(1039,1026919682631073959),(1040,1843375),(1041,129205167063215),(1043,132502896590993),(1044,68915671624569631903293594),(1047,1914091971288039521),(1050,1507497),(1053,1026919682631098536),(1054,10469466139),(1061,6863017558368784269427),(1062,324298210262925330),(1063,8412728729584243286161),(1066,1071953480082866215),(1067,37782326473734976247775258),(1069,8781713157803979694253),(1070,1071985917487882413),(1071,138548129570909),(1072,68915671624575129729958038),(1073,15972311079),(1076,128105319366710),(1079,1085498366040023185),(1081,1071959527396843665),(1082,1071957328373555345),(1083,16376045721),(1084,16980025497),(1085,9335147001362890719400),(1088,68915671624570731414888598),(1089,8633923006042299809964),(1090,71335294353921087464898728),(1093,131951865233435),(1095,531474787768467478),(1097,1103507265045233832),(1099,9335110969817562456221),(1100,16308961461),(1101,98967590600794),(1102,1135035756072149085),(1105,1026919682966642856),(1106,73148424621736776397291639),(1107,76473487305652255388516522),(1110,16980041909),(1111,4501537040870077562912),(1114,124806851911818),(1115,1090003058870198353),(1117,102265050841115),(1123,15237560077027937435674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2241724,get4 s2241724 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2241724 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1f5c2958719079d 0x1aa424940518672 0x1e8405c84eb0cae 0x1f611c820500da) (w 0x2362df80b30b6d 0x1f431180b30c55 0x1f616b8239011a 0x1f431a80510c79)) (q (w 0x1b41e0854a80a3 0x190c33f85c500ae 0x156203ec65d0c62 0x196433d806d0672) (w 0x14431f862d0b82 0x52400f808700fa 0x12340c281830722 0x1b2c017837506be))) (q (q (w 0x206c0c8837b006a 0x35c0138007009e 0xa402c835f005e 0x162017c0071036) (w 0x1bc4013404f8052 0x4a4029818480a3 0xd7c246804f004e 0x1c40d8035005e)) (q (w 0x9c3ec8834800f 0x7f2003c007091a 0x312017c0070052 0x152c01884c90506) (w 0x199414283cf0b3a 0xdec17283ab0cc6 0x35c03680c90baa 0x75410a86250b72)))) (q (q (q (w 0x114c22b82bf03a6 0x10c41ba82ed05ee 0x1c21f8119085e 0x194401786690052) (w 0x1c21f831906be 0x10fc43b80068063 0xbec0d94035800e 0x32c196404f800e)) (q (w 0x1a2436380e1044e 0x74c12f80af09d6 0x10c4176845703fe 0x10fc02780350832) (w 0xd7c0178717000e 0x14e003843f0632 0x1c042e782430c85 0x21c0d880ae810f))) (q (q (w 0x13c01780530462 0x2ba029c007087e 0x14c36581b102fe 0x1c21f802f009e) (w 0x8a40ac8026805f 0xbc00386cb048e 0x110c3f8404f81da 0x1b2c0d8804e80a7)) (q (w 0xa4003802f00a6 0x1c0e88318809f 0x624146867a810f 0x14ac0ac85e30fae) (w 0x151c29286c7004e 0x2361ba8149065a 0x89c26c82e505b1 0x104c1768733011a))))) (q (q (q (q (w 0xb5c0ba84a2811b 0xe8c1bd86f71106 0x11cc4178658812f 0x33411782e5098a) (w 0xce431182270b6e 0x8a408a808d012e 0x7fc399822b0132 0x114c1d18457042a)) (q (w 0x8ac39980b1087e 0x14c0278087048e 0x1c018802f0052 0x1f7c0ff8898811b) (w 0xa4029865d0c6a 0x25e0468007005e 0xa8419482a30e21 0x2be172863e8143))) (q (q (w 0x21a410a806d0b81 0x1d6422b845305ca 0x132429587d7015e 0xbb405085250d8e) (w 0x13c043842f0862 0x10fc04680070062 0x52c32c404f800e 0x18d404b81a109e6)) (q (w 0x14c018804f0cba 0x2340148007005e 0x114c172804a809f 0x10bc389837b113a) (w 0x197404b843f09e2 0xbc029804f010e 0x12e0188029000e 0xe44013855500f9)))) (q (q (q (w 0xdec22b8453042a 0xce421f842f06ea 0x1234046804f0096 0x1c01780530062) (w 0x35a017c0870052 0xbe1af802f006a 0x1e01782bf000d 0x18ea017c2d70805)) (q (w 0x108a018c65508da 0xd4412a4035835a 0x23c23580350062 0x23c21d846b0dde) (w 0xc243f7404b88fa 0xd441a4804b0ee2 0x23c21d846b0062 0xc41b1808e8063))) (q (q (w 0x1c04740318d96 0x23c12086ca8097 0x13c01a887a809f 0x1b2c02c86d708d6) (w 0x61a018c08f0062 0xb4c1a0403582b6 0x1262027c36706d6 0x4cc23c81c702d6)) (q (w 0x1faa029c26104be 0x754048407d80ba 0x20f445d4087812a 0x24610285b6811b) (w 0x3b204ac66d1101 0x21ea04bc4630362 0x1344120851f03a6 0x2132050c059068a)))))) (q (q (q (q (q (w 0x1b1c166832905e2 0x13da057c2a30de6 0x48435240b18402 0x3b42318097103e) (w 0x1c3c4118873030a 0x2ce0538330812f 0xdca00ac015011d 0x59c1af851f0256)) (q (w 0x16c20c80cf00ee 0x207c40d820280b7 0x5c00385688173 0x127c22c40bd889e) (w 0x15c2fc40c38762 0x198a02bc0f101ea 0x1743a1407d80fa 0x17632d808f002e))) (q (q (w 0x208a062c6150e5d 0x3260ac83f907d6 0x140a06ec35f0ccd 0x1a6c34e833505a6) (w 0x161c35f809d015a 0x3b608d85dc81c3 0x772078c3f50951 0x5643ad40fd842a)) (q (w 0x5c11c857e821f 0xfc4100411b88c2 0x496407862e8243 0x170c223806501f9) (w 0x15440ff8125040a 0x64c0cb83c70e0a 0x8c430d821b0312 0x1ada07ec19f002e)))) (q (q (q (w 0x7a2092c61b07ea 0xf5c33e83c9002e 0x1de42bf80fd024a 0x23c00b811b0d0a) (w 0x49614b84bc81fb 0x34c16b825d0f95 0x37606e80170096 0x127424281250a05)) (q (w 0xab43e583030666 0x22bc2a980470462 0x1de42bf865b05ae 0x1a0402586950c06) (w 0x190408d80fd0d0a 0x5c339864d0c02 0x1a1207ec35f0cce 0xccc19c83c90d2e))) (q (q (w 0x1743f5827b0bba 0x160437a80170cb6 0x3f40ac84630cfa 0x199c30d80170292) (w 0x1e64342405d86be 0x1d6c34c83330bba 0xf1c16b87d701ba 0x209c0ca88730d02)) (q (w 0x196c29580430b4e 0x186c00b804b0d2a 0x1741af8667091a 0xccc03d81f881bb) (w 0x1f5c34281ff0c5e 0x1a0438e826301aa 0x209c0c481950322 0x14ac03480430b4e))))) (q (q (q (q (w 0x12c34a860309d6 0x19d4339864d0c02 0xd7c333861b002e 0x17606e864100ba) (w 0x186c33a80970061 0x4e43204031891a 0x199c06d805d00f7 0x48c158409786be)) (q (w 0x7b40cf80970456 0x61408e80990cea 0x160c250848d0c36 0x199c06d805d0062) (w 0x1ea018c01706be 0x18bc43a83c70f7e 0x264246861b0062 0xd7c33380db00ba))) (q (q (w 0x199c06d805d0196 0x17407685a706be 0xc61af866701b6 0x5c22c81ff0aa1) (w 0x154c0c484030746 0x199c06d80170d2a 0x6642d3401786be 0x23c30d80170d02)) (q (w 0x66445b40178062 0x199c018861b0b4e 0x190200bc01706be 0x27c05385dd0562) (w 0x5dc32d861b0cea 0x199c06d805d091a 0xc600b811106be 0x123430d878900f5)))) (q (q (q (w 0xd7c33380db00ba 0x8b403d4097802e 0x5c018809702de 0x199c06d805d0132) (w 0x72c36c401786be 0x17609880ac8063 0x1dfa03dc3a70e3d 0x5c06840978242)) (q (w 0xabc3e140178c36 0x8e427687de81bb 0x3f619c885681db 0x46e19a83370db9) (w 0x123a090c0db0b71 0x10443e94125800e 0x4b61c688928257 0x2fa099c423002d))) (q (q (w 0xb9405c41398332 0x6440da413b81d2 0x1b520a5c48d032a 0xdec00b414f891a) (w 0x58620881c082b7 0x5a0b1c1b7002d 0x10f400b41678f1a 0x5c6208841682d7)) (q (w 0x5a0bac4110ebd 0x104445241798faa 0xa6014801682f7 0x5a055c4110155) (w 0x1044453417f8df2 0x61e17f80168303 0x23a0d6c2f5002d 0x1044231408f8822))))))) (q (q (q (q (q (q (w 0x16602c80168363 0x5a003c007002d 0x49400b40a18142 0x6ce2b68016824b) (w 0x1f0a00bc13b002d 0xd6c37980af0526 0x18c41b483cb0a56 0x1894311862d0c56)) (q (w 0x6c422786210bca 0x120c1f0844a8277 0x18aa08cc119090a 0x18442541b184f6) (w 0x38e071812080c3 0x69a069c0d30b99 0x34c0678629109e 0xd7c0d340d38b2a))) (q (q (w 0x56c06440d381a6 0x16601480588193 0x4861d782e307bd 0x45c090835103b1) (w 0x64c00c412187c6 0x58400cc1110812 0xf8c0bc81df0f2e 0x14402415b84a6)) (q (w 0x58434f885d025e 0x102400c83510326 0x4440ef80e907e6 0x94c1f18179022e) (w 0xb7c1c9400582b6 0x1cc40b080b1090a 0x45c00c83a702be 0x16400281df07c6)))) (q (q (q (w 0x6603a85f2800b 0x79a02cc8030369 0xb1412d81490ea6 0x137c2c184a1060e) (w 0x1d60d2844f0b02 0x51c39a815902c1 0x9e400940b18286 0x5cc010803d006e)) (q (w 0xda2009c5e3030a 0x1b3419840218e16 0xef201bc0a7060e 0x147c142403d8aaa) (w 0x3e28f800e822f 0x22006c51f0019 0x147c09540098a3e 0x4be28f81c48257))) (q (q (w 0x20720a3c51f06a1 0x147c414415b8a3e 0x5ce28f886082bf 0xaca0bcc51f1109) (w 0x147c41d41a78a3e 0x5ee28f817a836b 0x30201cc51f0071 0x147c0df40c18a3e)) (q (w 0x6e628f82dc836f 0x207a0ddc51f1145 0x147c04a41bd8a3e 0x2e628f80b8812b) (w 0x25a0a5c51f0295 0x147c00b40978a3e 0x16628f8058802f 0x60a0dfc4690c89))))) (q (q (q (q (w 0x9ac13382bd0292 0xb3427182da8307 0x161c2c085110a8a 0x7061da826704ca) (w 0x7020e2c44f000d 0x191205ec1bf017a 0x12140d983330ec2 0xf5c0cb843502f2)) (q (w 0x99c00280970fc6 0x160e2826904d6 0x3f204bc1990b31 0x10c0a48645014e) (w 0x143278267012e 0x208a002c0bd0c92 0x19240028633012e 0x91c1074005817a))) (q (q (w 0x18ca04bc44d02b2 0x1c0258097006e 0x2f4324826904ce 0x191432380050462) (w 0xcec04f8750800b 0x142e8804b0c8a 0x183432381c504d2 0x1e2c324400586be)) (q (w 0x1c9a002c005017a 0xde134826b08ce 0x25e13482670165 0xdc2b185230c8a) (w 0x99c0ae403788ce 0x11b404b40b384d2 0xccc1948644812f 0x117c32240bd82ce)))) (q (q (q (w 0x3f60ef81330c9e 0x19120aec1c5091d 0x4cc0644167812e 0x3f40df86488193) (w 0x4ce2c380fd811e 0x6540de82a70c9d 0xf428e83c90292 0x192416d82bd0306)) (q (w 0x3f4245872904d6 0xdc319859910e6 0x14325860d07f6 0x191c1af880104ce) (w 0x192c13382650d0e 0x4cc288860d000a 0x4cc2918166806f 0x183401b80c90c66))) (q (q (w 0x193a01ec1df000a 0xb6c28e83c9017a 0xf4324848b0e52 0x3f40998523006e) (w 0x192c134826b04ce 0xfec0ae4005800a 0x216a002c60d000a 0xce43ba403787b2)) (q (w 0xb3c32380d90166 0x5c22f81ad0336 0x16c432782130172 0x61c0b5817f1016) (w 0x19140028621074e 0x99c010401787e6 0x15d4166402184d2 0x1e4c05082cf0c9e)))))) (q (q (q (q (q (w 0x192c135826704ca 0x193a01ec029002e 0x38c01083390142 0xa401e864705ae) (w 0x5c3258645050e 0x188400a864902c6 0x12343c54015800a 0x191a00ac125002a)) (q (w 0x5c32586871042 0x25c290850f0c1a 0x99400a86330c8a 0x8dc2f0401584ce) (w 0x860478014802f 0x154c1de87a90805 0xb5c28686f30a8a 0x994101864b0d0e))) (q (q (w 0x4a4323826b04ce 0x5840a983a307f6 0x143108015076a 0x68c13140298c1a) (w 0x12a42cc403d89ea 0x144c047c6870c96 0x4a4323826704ca 0x18341fd80050c42)) (q (w 0x99c132808e812f 0x192c089802e811f 0x98411a82630386 0x2ac0c481bb0952) (w 0x15340c285990c66 0x36c13685eb0dfe 0x25c27a80290c92 0xfec04786f30aa6)))) (q (q (q (w 0x1884323860d0252 0x20840108015000a 0x5609880058c1a 0x8602186170295) (w 0x1532014c247035d 0x1234374402f8252 0x25e3c18184811f 0x440c983e30815)) (q (w 0x28615a848d10f2 0x67405c827f0a71 0x2ce07480bf074e 0x12341be802502e9) (w 0x46c14880dc804b 0x3ea05ec00506c2 0x21d40da40c98282 0x1234013802110e6))) (q (q (w 0x1a8406f836681b3 0xce436187de81bb 0x38e00a80cc81bf 0x3f600287f50235) (w 0x1272089c0050935 0x1427e4125800a 0x4ce00286dc8263 0x12420a0c0050995)) (q (w 0x1424a415d800a 0x59e002834082c7 0x1c8a0b5c0050fe9 0x141ea4175800a) (w 0x5b6002816c82f3 0x2b2054c0050151 0x1402240ad800a 0x35600280d4808b))))) (q (q (q (q (w 0x2ba027c005009d 0x1407040af800a 0x31600280c481c3 0x46a001c0050005) (w 0x1402e411b800a 0x17605a81f0800b 0xda05ac3f90475 0xfcc03d403787ea)) (q (w 0xd61fc803480f7 0x1a441b483370159 0x4b6096836e82ff 0x46a05bc129016d) (w 0x324294418382ba 0x4ba064c21108b2 0xda2097c1610f4e 0x23a0c3c4750d7a))) (q (q (w 0x8b2012c0250722 0x1d8a047c16f02ee 0x4a410e80318062 0x5de0dd86fe82df) (w 0xfa01ac0351169 0x4a40a6815702b6 0xa9c107403f829e 0x56e226815907ae)) (q (w 0x46612881470231 0x12040a7824d0e75 0x4a43de86b1090e 0x58401a8762832f) (w 0x1e201ac0070252 0x1c0fd884b0e12 0x1efc01c4079822a 0x66e09280e08073)))) (q (q (q (w 0x180c0cec0a50249 0x179431380e1002a 0x167c2c7819a8347 0x6b610281a28337) (w 0x1fc0d680910c45 0x47608e803c8123 0x68c013806d03d6 0x9a036c4cd09b6)) (q (w 0x89c31181eb023a 0x1fc246809100da 0x212036c4cd09b6 0x314257813500c6) (w 0x17430a80a302ea 0x5a409385ff0c6a 0x97c01e831f0462 0x17b4329804504c6))) (q (q (w 0xc840b340458132 0x8d432e8053009e 0x13ac02580a90a16 0x57432985710a56) (w 0x82027c5ed024a 0x3dc027805d02ae 0x4340b284970116 0x2642f686530226)) (q (w 0x81c0ff859b10ea 0x131c30180450412 0x1a5427584b50b0e 0x9c093848d099a) (w 0x18d2027c04b00da 0x28c07b85d30072 0x49c02780410136 0x166c43a86030132)))))))) (q (q (q (q (q (q (q (w 0x12c036848d004e 0x10607d80608073 0x9c02281ff0072 0x13ac266848d0c06) (w 0x161c2638695096a 0xe6003804b00da 0xa6432c812901e1 0x1974456817c808b)) (q (w 0x8c419983430086 0x98c12f87cb0312 0x114002808105a2 0x1a42cd8027023e) (w 0x13ac32985ed0072 0x12c03686950a56 0x116052815c8073 0x722027c0150c06))) (q (q (w 0x8340cd86d301ce 0x1d3422b87d7059e 0xa5421a83390d32 0x3fc0818057083e) (w 0x3cc07a81010002 0x4c40998565009e 0x1ca42c1856101c2 0x1a54295809d0916)) (q (w 0xa000c321063e 0x13540c74003911e 0xc040815d04c6 0x1d9420f87e905e2) (w 0x424083810b0bea 0xe141c0837f0706 0x1a542a984eb0002 0x60ef85830ac2)))) (q (q (q (w 0x19dc33780b30b3d 0x69a001c2cf0666 0x18142fe858f0b12 0x384099804f00ae) (w 0xcd416782d30006 0x1a6c14c836b0666 0xe404e80010ed6 0x122c295872900da)) (q (w 0x602580070d2a 0x1e8a001c48d10dd 0x1c2c4811902c2 0xc22a80b88073) (w 0xe1d380e903e6 0x12343cb8353025d 0x6ac338404f800e 0x374341804f0192))) (q (q (w 0x32401c80b880a7 0xc207885f03b2 0xd9c13e833300a6 0x2c05c400380fe) (w 0xe9c07481f308aa 0x60c09b400b817e 0x4da01cc0cd00d6 0x1fc0054053813e)) (q (w 0xb0c3df80d880bb 0xb4c01c40618132 0x186030888a8073 0x1742fe85a50072) (w 0x14d429584c90d8e 0xe00382cf0006 0x4a4018814b0309 0x12340668069004e))))) (q (q (q (q (w 0xe61b585350992 0x922031c5a500c2 0x4ac05c830f0e62 0x11542d887870afa) (w 0x2c1d381f30372 0x1ea036c099000e 0x57c047826f02aa 0x165c3df87ed0172)) (q (w 0x1b604c80a700da 0xe9c05b801f0171 0x3340348027023e 0x14d4264807f00da) (w 0x12ec0b9408586d6 0xe9c0f984550fda 0x1fc01c8099011a 0xba401b80268117))) (q (q (w 0xa3c2d187ed0022 0x7cc029874308aa 0x103c2c6800b074e 0x18c042808b0b1e) (w 0xc1b5852b0d8e 0xe1af807f000e 0x9c01780170b2d 0xe419685a30836)) (q (w 0xb5c19d809f0e86 0x14ac3638535094e 0x6a406c40178532 0x8c404c808d0456) (w 0xb5c2c6802d0072 0xbe14c853509ea 0x7fc0a5803502dd 0x9c094803d030a)))) (q (q (q (w 0xd614c8535091a 0x9c3f681bb007d 0x29c2cb87bf045a 0xd401682310132) (w 0x1c0258017005e 0xa6429a84f50002 0x1bfc0dd8184802f 0x9c018811f0252)) (q (w 0x123400b80cd00d2 0xc14c85350992 0x1f0c0bc84008007 0x91200bc5130aba) (w 0x98c10380810eb2 0x5c27a84c904c2 0x100c25f80cc802f 0x5409283a5014a))) (q (q (w 0xa2400b8101020a 0x50426784e70a7a 0xcec19b811b015a 0xb5c190831f0672) (w 0x14d41d18280802b 0xb5c00a836909ae 0x540c486f0802b 0x13200ac48d004e)) (q (w 0x7fc041880f033e 0x4a40c2818904c6 0xbc4261868909d6 0x9c002815d019a) (w 0x114190811b066e 0x1c24683210236 0x6ac05c40058006 0x163c2e380c90242)))))) (q (q (q (q (q (w 0xcec00286050bfa 0xc00a83330672 0x5e03085a4800b 0x202c10683ed0a09) (w 0x16342ec83a70b62 0x4dc029801700da 0xc8403f804b015e 0x1b1c0038003002a)) (q (w 0x5e00283690a56 0x202c10683ed0171 0x163c02b83a70b62 0xc00a80170bfa) (w 0x141b4852b0e32 0x554111863e800b 0x7241ee83c50292 0x19ec34187ed115a))) (q (q (w 0x106c14f816d00ba 0xcb43f5832f082a 0x130426f86f50ae6 0x2b4167848d01c6) (w 0x54002836105a2 0x4001831f0642 0x2b40ce80070096 0x5e001800505a2)) (q (w 0xb3c00b800b0bf9 0x1fc0018015000a 0xf2419c81868007 0x1f7420482cf0c62) (w 0x6c21a81430186 0x18b443487871016 0x4ec411861e800b 0x624227846f0fbe)))) (q (q (q (w 0xa940bd401584c6 0x12343c488230162 0x4340358112802f 0x5c30f86150eb2) (w 0x62c11880150c62 0x97c0138189031a 0x113c2f281ff04c6 0x2242f3401787fa)) (q (w 0x6e14d850b01f2 0x18c436d82590029 0x100c0c480270036 0x10d41d183ad05c2) (w 0x15cc00b845708b2 0x14b427a84c90e26 0x113c1b485350a5e 0x231a00ac2d707fa))) (q (q (w 0x97c30f84eb014e 0x3e40a482310bf6 0x1d5417383db027e 0x11640b081ff027a) (w 0x13c0bd83ad0f0a 0xcec31885cd0356 0xff400a83330672 0x42278003000a)) (q (w 0x12c03f835f000e 0x38c0bf4015891a 0x13cc05386890d7e 0x17ec12f861f09d6) (w 0x45c1ed84850462 0x584222839f0516 0xeb43c2874d027a 0x179419981ab0432))))) (q (q (q (q (w 0x113c001800505ae 0x12c03f80070002 0x5a00dc1ff091a 0xda429a84f50992) (w 0x6c318401785ae 0xc00280170672 0xd7c0038001089e 0x5e246804b00fe)) (q (w 0x9c07680250c3d 0x14b40c484f50ae6 0xda426b813b0a6a 0xff422786310672) (w 0xea00dc3a305ae 0x135c2ca81890066 0xd4c2e680eb0676 0x142c22285e7022e))) (q (q (w 0xe8c1d583ad0036 0x5400b845708b2 0x1fc025848d000a 0x1c000844f0006) (w 0x2d4013400386be 0xff416b813b0b2a 0x1622786310672 0x54c0cb845100f1)) (q (w 0x12343d381150252 0x5e09486b8802b 0x454088802702ee 0x1c000844f0c46) (w 0x84444d40258006 0x4a4020402d841a 0xc6013802f800e 0xc3118025005a)))) (q (q (q (w 0xe0038001089e 0x3c006800909d1 0x83401840098fda 0x422780030c4e) (w 0xc4313400d800e 0x1c0018001089e 0xb5c0c484a2801f 0x11340a8866f029e)) (q (w 0x7fc013801502c2 0x340048381001e 0xc000844f0c4e 0x1dbc0054009800e) (w 0xd6c2bc86d30d7e 0x2433b833908ea 0x9c413a86270ca6 0x9cc08481070216))) (q (q (w 0xc1c283810706 0x1c03f8001089e 0x84c01740018096 0x62405d4003804e) (w 0xb3c24284090666 0x7fc005873107c6 0xc4108820d0b5e 0x9a004c0030002)) (q (w 0x51c14583ab0dfa 0x84410685af009e 0xc00080090062 0x52c01580128013) (w 0x2407580270b16 0x8342d7835f091a 0xc00080310422 0x16d427a80668013))))))) (q (q (q (q (q (q (w 0x1f5c06f8535004e 0x2e19c848d05ae 0x17040d080550b69 0x242e283390016) (w 0x7fc10682110b5e 0x400185b70062 0xb5c06385c08013 0x2c0cc80268017)) (q (w 0x2e2c582d70b82 0x3630180fd026d 0x16bc0a58059012d 0x2f42df87970356) (w 0x180c0b580270b16 0xccc2d685bb091a 0x60a007c33b0b56 0x29419282cd0522))) (q (q (w 0x1a742e2800f0027 0x144400586990f96 0x16ec2d6844f0b0e 0x7b2005c5b30b6e) (w 0x136c0d280d510c6 0x4b402c400f899a 0x6dc22c84571006 0x18d400ac7b90042)) (q (w 0x4c065859b001e 0x2c013848d0132 0x1f2c00380010012 0x12c2c385110d3a) (w 0x123400a8026801f 0x24c0728716802b 0x115c02c81db10f2 0xd7c013848d08b2)))) (q (q (q (w 0x7fc0db805e8043 0x123401388730042 0x1c00080090016 0x12c3e5869509d6) (w 0x10d4241865c804b 0xc1c11f823108e2 0xbcc0128635034a 0x133425380070b36)) (q (w 0x1a743e583030666 0x12c301806f00d2 0xddc02440258a36 0x2f414882cd0646) (w 0x159c01286990236 0x1bc092815d0a76 0x1444003800f0c06 0xc0c2c185610b0e))) (q (q (w 0x3e025869d0f96 0x5240ac83c90361 0xccc2fd8181090a 0xae0b18070804b) (w 0xbc43bb8557047d 0x9430f802b008e 0x1a6400986310c06 0x24013800f0c46)) (q (w 0x144434e80070002 0x12c3e583330b0e 0x107c0ff8584801f 0x3bc07a85e503ce) (w 0x4e025800701e6 0xedc31c815b0cd5 0xc8c0d286d30cee 0x107420f87650d32))))) (q (q (q (q (w 0x42c13886270ca6 0xe0c1398109020e 0x3c1c2838106fe 0x158439483030026) (w 0x1f2c34e855309b6 0x1a5426685830916 0x1c0258009004e 0x4e0ec804e801f)) (q (w 0x18c42e688790bce 0x188c19983390676 0x96003844f0966 0x1d0c2ca80b50c55) (w 0x29c44b861e8057 0xa3c0b8813702c2 0xac2e68013028e 0x179401388790bce))) (q (q (w 0x113c31184b30c4e 0x941b4852d0dea 0x12c000800b001e 0x7a009c009000e) (w 0x188c002862d10d2 0x6c4344005889e 0x140bd821508b2 0x113c31184b30026)) (q (w 0x240058027001e 0xd7c003804b0002 0x66405f862c800b 0x18b41678595004e) (w 0x3e004800505ae 0x115c2cb87a50b19 0x85407682bb026e 0x284008885f0b52)))) (q (q (q (w 0x64c0cc859f0b1e 0xb4c16780270312 0x1a542b884eb000a 0x3c22785870a46) (w 0x4004800b056a 0xb3c05f80070096 0xb4c0064011800a 0x3622785870a46)) (q (w 0x3404c80150585 0x4410f866f0bfa 0xb5c00080090016 0xd7c003800f000a) (w 0x4e42cd40018096 0xb140a480428013 0x400482d88017 0x60138005059e))) (q (q (w 0x113c005818901a9 0x16053865f0be2 0x644330820d005d 0x18dc00286250156) (w 0xd7c003804b0ca2 0x5c31240098002 0x1c0258651000a 0x1672002c35f0002)) (q (w 0x431b80050012 0x142002c02706be 0x1ec0114009891a 0xf2403e83330e56) (w 0x19440a4866304f6 0x73a005c625089e 0x198400580990052 0x55c2f181230be6)))))) (q (q (q (q (w 0x10c0c28823029a 0x24005c027091a 0x4025835f000e 0x8340604009800a) (w 0x9c0028129005e 0x115c087807c801b 0x52c2a881ff0042 0x334034859d0322)) (q (w 0x240c480050ca2 0x113c2c384c7004e 0x1c000800d0c4a 0x6ea007c04b06be) (w 0x8ac22b814503a2 0x8c40ff8459045a 0x3c04c868f0aa2 0x240c480050096))) (q (q (w 0x40068625089e 0x16e2002c35f000e 0x189422780050ff2 0x40048189001a) (w 0x6025835f000e 0x136c0a488550539 0x1f6c12d84cd058a 0x1944013848d014e)) (q (w 0xd7c00380010096 0x18dc0058006800b 0xd7c02581df000a 0x53c0eb86d8800b) (w 0x189401384cd094e 0x252004c651014e 0x1dc00486370f12 0x9c24680050c4a)))) (q (q (q (w 0xd7c025800101ae 0x113c0018624800b 0xd7c003800101ae 0x82c03280928007) (w 0x12c435181910cc2 0x9c067805b00ee 0x141af800101ae 0x123403a40098006)) (q (w 0x24069804b004e 0x1c32880a70002 0x644351400786be 0x2e0ca86a28013) (w 0x21a006c0730031 0x1eec00680cf003a 0x10640038637048e 0x2400586610d46))) (q (q (w 0x35c0018005004e 0x17ca006c35f0002 0x1eec00687ad0052 0x10640038637048e) (w 0x14004800b0cc2 0x41af80270006 0xc06d80008007 0x2701a2)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h15 h31 h32 h39 h55 h64 h79 h95 h96 h97 h107 h108 h109 h115 h124 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2241724 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u32 Z1395 32),(R (R Z2883 u55 55) u64 64),Z4011⟩,⟨Z575,(R u98 Z1740 98),(R (R Z3225 u125 125) u128 128),Z4162⟩,⟨(R u18 Z886 18),(R u34 Z2125 34),Z3639,(R u18 Z886 18)⟩,⟨(R Z1177 u95 95),(R u34 (R u18 Z2557 18) 34),Z3882,(R Z1177 u95 95)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1471 u31 31),Z2935,Z4036⟩,⟨Z628,(R u39 Z1854 39),Z3333,Z628⟩,⟨Z949,Z2241,Z3738,Z949⟩,⟨Z1236,(R (R u115 Z2646 115) u123 123),(R Z3911 u8 8),Z1236⟩⟩,⟨⟨Z406,(R u32 Z1515 32),Z2997,Z4062⟩,⟨Z718,(R u98 Z1942 98),Z3462,Z718⟩,⟨(R u82 Z1000 82),Z2341,Z3800,(R u82 Z1000 82)⟩,⟨Z1286,(R Z2747 u125 125),Z3936,Z1286⟩⟩,⟨⟨Z462,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z3128 63),Z4134⟩,⟨(R u32 Z793 32),Z2055,Z3594,(R u32 Z793 32)⟩,⟨Z1072,Z2446,Z3837,Z1072⟩,⟨Z1345,Z2793,(R Z3981 u23 23),Z1345⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1411 32),(R Z2907 u128 128),(R Z4017 u23 23)⟩,⟨Z590,(R (R (R Z1770 u3 3) u43 43) u51 51),(R u63 Z3237 63),Z590⟩,⟨(R u18 Z896 18),(R u98 Z2148 98),Z3651,(R u18 Z896 18)⟩,⟨Z1182,(R u98 (R u82 Z2583 82) 98),Z3886,Z1182⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1495 u95 95) u125 125),Z2948,Z4043⟩,⟨(R Z643 u5 5),(R (R (R Z1904 u97 97) u103 103) u109 109),Z3341,(R Z643 u5 5)⟩,⟨(R u115 Z961 115),(R Z2297 u47 47),Z3756,(R u115 Z961 115)⟩,⟨Z1262,(R u115 Z2679 115),(R Z3917 u8 8),Z1262⟩⟩,⟨⟨(R u1 Z424 1),Z1533,(R u124 Z3007 124),Z4093⟩,⟨(R u15 (R u7 Z726 7) 15),(R u98 Z1949 98),Z3467,(R u15 (R u7 Z726 7) 15)⟩,⟨Z1023,Z2367,Z3808,Z1023⟩,⟨(R u18 Z1305 18),Z2753,Z3942,(R u18 Z1305 18)⟩⟩,⟨⟨Z512,(R u34 (R u1 Z1668 1) 34),(R u63 Z3138 63),Z4140⟩,⟨Z821,(R Z2059 u103 103),Z3613,Z821⟩,⟨(R u18 Z1087 18),(R (R Z2459 u47 47) u64 64),Z3854,(R u18 Z1087 18)⟩,⟨(R Z1364 u31 31),Z2800,Z3986,(R Z1364 u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u124 Z1429 124),Z2912,(R Z4025 u23 23)⟩,⟨(R Z613 u108 108),(R u34 Z1801 34),Z3317,(R Z613 u108 108)⟩,⟨(R u82 Z906 82),(R u107 Z2207 107),Z3686,(R u82 Z906 82)⟩,⟨Z1211,(R u115 Z2624 115),(R Z3899 u8 8),Z1211⟩⟩,⟨⟨Z288,Z1500,(R (R Z2961 u123 123) u125 125),Z4049⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1911 34),Z3424,(R (R Z667 u79 79) u109 109)⟩,⟨Z970,(R Z2302 u47 47),Z3762,Z970⟩,⟨Z1268,(R u124 Z2691 124),(R Z3922 u23 23),Z1268⟩⟩,⟨⟨(R u65 Z440 65),Z1545,(R u124 Z3112 124),(R Z4124 u109 109)⟩,⟨(R u15 Z778 15),(R u39 Z2013 39),Z3496,(R u15 Z778 15)⟩,⟨Z1053,Z2374,Z3823,Z1053⟩,⟨(R u82 Z1323 82),Z2767,Z3947,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z536 u3 3) u43 43),(R u34 Z1721 34),Z3196,Z4146⟩,⟨(R u18 (R u1 Z836 1) 18),Z2083,Z3617,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),(R (R Z2484 u108 108) u128 128),Z3873,(R u82 Z1107 82)⟩,⟨Z1370,(R u127 Z2834 127),Z3999,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1441 u96 96),Z2926,(R Z4030 u23 23)⟩,⟨Z618,(R u98 Z1826 98),Z3323,Z618⟩,⟨(R u82 Z914 82),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3704,(R u82 Z914 82)⟩,⟨Z1218,(R (R u115 Z2641 115) u123 123),(R Z3904 u8 8),Z1218⟩⟩,⟨⟨(R Z400 u71 71),(R u32 Z1504 32),(R Z2991 u60 60),Z4057⟩,⟨Z694,(R u98 Z1932 98),Z3439,Z694⟩,⟨(R u18 Z985 18),Z2332,Z3773,(R u18 Z985 18)⟩,⟨Z1277,(R Z2722 u55 55),Z3931,Z1277⟩⟩,⟨⟨(R u65 Z449 65),(R u32 Z1617 32),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),(R Z4129 u109 109)⟩,⟨(R u15 Z784 15),Z2051,Z3575,(R u15 Z784 15)⟩,⟨Z1064,(R Z2378 u109 109),Z3830,Z1064⟩,⟨(R u82 Z1332 82),Z2783,Z3956,(R u82 Z1332 82)⟩⟩,⟨⟨(R u107 Z554 107),(R u98 Z1735 98),(R Z3201 u64 64),Z4152⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2094 107),Z3632,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1115 82),(R Z2512 u51 51),Z3878,(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 Z2847 127),Z4007,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1399 32),(R (R Z2884 u55 55) u64 64),Z4012⟩,⟨Z581,(R u98 Z1742 98),(R (R Z3226 u125 125) u128 128),Z4164⟩,⟨(R u18 Z887 18),(R u34 Z2128 34),Z3641,(R u18 Z887 18)⟩,⟨(R (R Z1179 u71 71) u95 95),(R u34 (R u18 Z2560 18) 34),Z3883,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1473 u31 31),Z2938,(R Z4040 u109 109)⟩,⟨(R u15 Z630 15),(R u39 Z1866 39),Z3335,(R u15 Z630 15)⟩,⟨(R u115 Z950 115),Z2281,Z3739,(R u115 Z950 115)⟩,⟨Z1247,Z2647,(R Z3913 u8 8),Z1247⟩⟩,⟨⟨(R u1 Z408 1),(R u32 Z1516 32),Z2998,Z4064⟩,⟨Z721,(R u98 Z1943 98),Z3463,Z721⟩,⟨(R u82 Z1007 82),Z2343,Z3801,(R u82 Z1007 82)⟩,⟨Z1288,(R Z2748 u125 125),Z3937,Z1288⟩⟩,⟨⟨(R Z484 u2 2),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z3135 63),Z4136⟩,⟨(R u32 Z796 32),Z2056,Z3595,(R u32 Z796 32)⟩,⟨Z1074,Z2453,Z3840,Z1074⟩,⟨Z1351,Z2794,(R Z3982 u23 23),Z1351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1423,(R Z2909 u128 128),(R Z4018 u23 23)⟩,⟨Z594,(R u115 (R u107 Z1780 107) 115),(R (R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63) u64 64),Z594⟩,⟨(R u18 Z898 18),(R u98 Z2151 98),Z3680,(R u18 Z898 18)⟩,⟨(R u32 Z1197 32),(R u98 (R u82 Z2586 82) 98),(R Z3895 u8 8),(R u32 Z1197 32)⟩⟩,⟨⟨Z276,(R (R Z1496 u95 95) u125 125),Z2958,Z4045⟩,⟨Z650,Z1905,Z3359,Z650⟩,⟨(R u115 Z962 115),(R Z2298 u47 47),Z3758,(R u115 Z962 115)⟩,⟨Z1264,(R u124 (R u115 Z2681 115) 124),Z3918,Z1264⟩⟩,⟨⟨(R u1 Z426 1),Z1534,Z3010,Z4095⟩,⟨(R u15 (R u7 Z735 7) 15),Z1955,Z3488,(R u15 (R u7 Z735 7) 15)⟩,⟨(R (R Z1044 u5 5) u23 23),Z2368,Z3809,(R (R Z1044 u5 5) u23 23)⟩,⟨(R u82 Z1316 82),Z2755,(R Z3943 u23 23),(R u82 Z1316 82)⟩⟩,⟨⟨(R u15 Z513 15),(R u34 (R u1 Z1669 1) 34),(R u63 Z3139 63),Z4143⟩,⟨(R (R Z826 u79 79) u96 96),(R Z2060 u103 103),Z3614,(R (R Z826 u79 79) u96 96)⟩,⟨(R u18 Z1089 18),(R (R Z2460 u47 47) u64 64),Z3861,(R u18 Z1089 18)⟩,⟨(R Z1366 u31 31),Z2802,Z3989,(R Z1366 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z1430 124),Z2914,(R Z4026 u23 23)⟩,⟨(R Z614 u108 108),(R u34 Z1802 34),Z3318,(R Z614 u108 108)⟩,⟨(R u82 Z907 82),(R u107 Z2209 107),Z3688,(R u82 Z907 82)⟩,⟨Z1212,(R u115 Z2626 115),(R (R Z3900 u8 8) u23 23),Z1212⟩⟩,⟨⟨Z289,(R u32 Z1501 32),(R (R Z2964 u123 123) u125 125),Z4051⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1917 34),Z3427,(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z981 18),Z2329,Z3763,(R u18 Z981 18)⟩,⟨Z1271,(R u124 Z2693 124),Z3923,Z1271⟩⟩,⟨⟨(R u65 Z443 65),Z1546,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),(R Z4125 u109 109)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u39 Z2016 39),Z3525,(R u32 (R u15 Z780 15) 32)⟩,⟨Z1057,Z2375,Z3826,Z1057⟩,⟨(R u82 Z1325 82),Z2776,(R Z3951 u109 109),(R u82 Z1325 82)⟩⟩,⟨⟨(R u107 Z542 107),(R u34 Z1724 34),Z3197,Z4147⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2086 u43 43),Z3618,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1108 82),(R (R Z2486 u108 108) u128 128),Z3874,(R u82 Z1108 82)⟩,⟨Z1375,(R u127 (R u115 Z2837 115) 127),Z4000,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1447,Z2928,(R Z4031 u23 23)⟩,⟨(R u15 Z619 15),(R u98 Z1837 98),Z3325,(R u15 Z619 15)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3706,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1224,(R (R u115 Z2642 115) u123 123),(R (R Z3908 u8 8) u109 109),Z1224⟩⟩,⟨⟨(R Z403 u71 71),Z1510,(R u124 Z2992 124),Z4058⟩,⟨Z695,(R u98 Z1936 98),Z3445,Z695⟩,⟨(R u82 Z997 82),Z2333,Z3774,(R u82 Z997 82)⟩,⟨Z1280,(R Z2724 u55 55),Z3932,Z1280⟩⟩,⟨⟨(R u65 Z450 65),(R u32 Z1618 32),(R u63 Z3125 63),(R Z4130 u109 109)⟩,⟨(R u32 (R u15 Z787 15) 32),Z2052,Z3579,(R u32 (R u15 Z787 15) 32)⟩,⟨Z1065,(R Z2379 u109 109),Z3831,Z1065⟩,⟨(R u82 Z1334 82),Z2787,Z3957,(R u82 Z1334 82)⟩⟩,⟨⟨(R u107 Z558 107),(R u98 Z1736 98),Z3220,Z4158⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2106 107),Z3633,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1120 82),(R u115 Z2525 115),Z3879,(R u82 Z1120 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u115 Z2850 115) 127),Z4008,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1400 32),Z2897,Z4015⟩,⟨Z586,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3227 u125 125) u128 128),Z4166⟩,⟨(R u18 Z890 18),(R u34 Z2131 34),Z3642,(R u18 Z890 18)⟩,⟨(R (R Z1180 u71 71) u95 95),(R u34 (R u18 Z2561 18) 34),Z3884,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1478,Z2946,Z4041⟩,⟨(R u15 Z631 15),(R (R (R Z1899 u97 97) u103 103) u109 109),Z3337,(R u15 Z631 15)⟩,⟨(R u115 Z952 115),Z2285,Z3741,(R u115 Z952 115)⟩,⟨Z1248,(R (R Z2671 u51 51) u60 60),(R Z3914 u8 8),Z1248⟩⟩,⟨⟨(R u1 Z411 1),Z1525,(R u124 Z3003 124),(R Z4083 u109 109)⟩,⟨Z722,(R u98 Z1944 98),Z3464,Z722⟩,⟨(R u82 Z1009 82),Z2345,Z3803,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R Z2750 u125 125),Z3939,(R u18 Z1297 18)⟩⟩,⟨⟨Z497,(R u34 (R u1 Z1663 1) 34),(R u63 Z3136 63),Z4137⟩,⟨Z814,Z2057,Z3596,Z814⟩,⟨Z1076,(R (R Z2456 u47 47) u64 64),Z3848,Z1076⟩,⟨Z1357,Z2795,Z3983,Z1357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z1424 124),(R Z2910 u128 128),(R Z4020 u23 23)⟩,⟨Z597,(R u115 (R u107 Z1792 107) 115),(R u127 Z3260 127),Z597⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2160 98),Z3682,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1200 32),(R u98 (R u82 Z2587 82) 98),(R Z3896 u8 8),(R u32 Z1200 32)⟩⟩,⟨⟨Z281,(R (R Z1497 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4046⟩,⟨Z652,(R u34 Z1906 34),Z3405,Z652⟩,⟨(R u115 Z963 115),(R Z2299 u47 47),Z3759,(R u115 Z963 115)⟩,⟨Z1265,(R u124 (R u115 Z2682 115) 124),Z3920,Z1265⟩⟩,⟨⟨Z429,Z1535,Z3016,Z4097⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3493,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1051,Z2369,Z3813,Z1051⟩,⟨(R u82 Z1319 82),Z2761,Z3944,(R u82 Z1319 82)⟩⟩,⟨⟨(R u15 Z518 15),(R u34 Z1714 34),(R u63 Z3140 63),Z4144⟩,⟨(R (R Z827 u79 79) u96 96),Z2064,Z3615,(R (R Z827 u79 79) u96 96)⟩,⟨(R u18 Z1094 18),Z2476,Z3866,(R u18 Z1094 18)⟩,⟨(R Z1367 u31 31),Z2804,(R Z3997 u109 109),(R Z1367 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z1436 124),Z2915,(R Z4027 u23 23)⟩,⟨(R Z616 u108 108),(R u34 Z1810 34),Z3319,(R Z616 u108 108)⟩,⟨(R u82 Z910 82),(R u107 Z2214 107),Z3697,(R u82 Z910 82)⟩,⟨Z1214,(R u115 Z2630 115),(R Z3901 u8 8),Z1214⟩⟩,⟨⟨Z293,(R u32 Z1502 32),Z2965,(R Z4055 u109 109)⟩,⟨Z671,(R u34 Z1918 34),Z3432,Z671⟩,⟨(R u18 Z982 18),Z2330,Z3764,(R u18 Z982 18)⟩,⟨Z1273,Z2700,Z3924,Z1273⟩⟩,⟨⟨(R u65 Z446 65),(R Z1547 u96 96),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z4126 u109 109)⟩,⟨(R u15 Z781 15),(R u39 Z2017 39),Z3545,(R u15 Z781 15)⟩,⟨Z1058,(R Z2376 u109 109),Z3827,Z1058⟩,⟨(R u82 Z1328 82),Z2778,Z3952,(R u82 Z1328 82)⟩⟩,⟨⟨(R u107 Z547 107),(R u34 Z1726 34),(R Z3198 u64 64),Z4148⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2088 u43 43),Z3619,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),Z2488,Z3875,(R u82 Z1109 82)⟩,⟨Z1381,(R u127 Z2841 127),Z4001,Z1381⟩⟩⟩,⟨⟨⟨Z172,(R Z1469 u31 31),Z2933,(R Z4033 u23 23)⟩,⟨(R u15 Z621 15),(R u98 Z1838 98),Z3327,(R u15 Z621 15)⟩,⟨Z917,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3733,Z917⟩,⟨Z1227,(R (R u115 Z2644 115) u123 123),(R Z3909 u8 8),Z1227⟩⟩,⟨⟨(R Z404 u71 71),(R u32 Z1512 32),(R u124 Z2994 124),Z4060⟩,⟨Z707,(R u98 Z1937 98),Z3456,Z707⟩,⟨(R u82 Z998 82),Z2335,Z3794,(R u82 Z998 82)⟩,⟨Z1282,(R Z2726 u55 55),Z3933,Z1282⟩⟩,⟨⟨(R u65 Z452 65),(R u32 Z1620 32),(R u63 Z3126 63),(R Z4132 u109 109)⟩,⟨(R u32 Z789 32),Z2053,Z3589,(R u32 Z789 32)⟩,⟨Z1069,(R Z2380 u109 109),Z3832,Z1069⟩,⟨Z1337,Z2788,Z3958,Z1337⟩⟩,⟨⟨(R Z559 u79 79),(R u98 Z1737 98),Z3223,Z4159⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2115 u97 97) u109 109),Z3635,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1126,(R Z2539 u97 97),Z3880,Z1126⟩,⟨(R (R Z1393 u95 95) u123 123),Z2859,Z4009,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1406 32),(R Z2906 u128 128),Z4016⟩,⟨Z588,Z1746,(R Z3229 u128 128),Z588⟩,⟨(R u18 Z893 18),(R u34 Z2137 34),Z3644,(R u18 Z893 18)⟩,⟨(R (R Z1181 u71 71) u95 95),(R u98 (R u82 Z2577 82) 98),Z3885,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1481,Z2947,Z4042⟩,⟨(R u15 Z634 15),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3339,(R u15 Z634 15)⟩,⟨Z960,Z2294,Z3745,Z960⟩,⟨Z1256,(R u124 (R u115 Z2678 115) 124),(R Z3915 u8 8),Z1256⟩⟩,⟨⟨(R u1 Z420 1),Z1532,(R u124 Z3004 124),Z4085⟩,⟨Z723,(R u98 Z1948 98),Z3465,Z723⟩,⟨(R u82 Z1011 82),Z2354,Z3806,(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),(R Z2752 u125 125),Z3941,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z510 u66 66),(R u34 (R u1 Z1666 1) 34),(R u63 Z3137 63),Z4138⟩,⟨Z818,(R Z2058 u103 103),Z3604,Z818⟩,⟨(R u18 Z1077 18),(R (R Z2458 u47 47) u64 64),Z3849,(R u18 Z1077 18)⟩,⟨(R Z1363 u31 31),Z2799,Z3984,(R Z1363 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1428,(R Z2911 u128 128),(R (R Z4024 u23 23) u109 109)⟩,⟨Z599,Z1799,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z599⟩,⟨(R u82 Z902 82),(R u98 Z2163 98),Z3684,(R u82 Z902 82)⟩,⟨(R (R Z1205 u8 8) u23 23),(R u115 Z2623 115),(R Z3898 u8 8),(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨Z287,(R (R Z1499 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4047⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1910 34),Z3412,(R (R Z666 u79 79) u109 109)⟩,⟨Z964,(R Z2300 u47 47),Z3761,Z964⟩,⟨Z1267,(R u124 Z2690 124),Z3921,Z1267⟩⟩,⟨⟨(R u65 Z437 65),Z1536,(R u63 Z3031 63),Z4101⟩,⟨Z777,Z2011,Z3495,Z777⟩,⟨Z1052,Z2370,Z3816,Z1052⟩,⟨(R u82 Z1322 82),Z2762,Z3945,(R u82 Z1322 82)⟩⟩,⟨⟨(R u15 Z524 15),(R u34 Z1720 34),Z3177,Z4145⟩,⟨(R u18 (R u1 Z833 1) 18),Z2070,Z3616,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),(R (R Z2482 u108 108) u128 128),Z3868,(R u82 Z1103 82)⟩,⟨Z1369,Z2805,(R Z3998 u109 109),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u124 Z1440 124),Z2920,(R Z4029 u23 23)⟩,⟨(R Z617 u108 108),(R u34 Z1813 34),Z3321,(R Z617 u108 108)⟩,⟨(R u82 Z912 82),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3703,(R u82 Z912 82)⟩,⟨Z1215,(R u115 Z2632 115),(R Z3902 u8 8),Z1215⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1503 32),(R Z2989 u60 60),Z4056⟩,⟨Z681,(R u34 Z1922 34),Z3434,Z681⟩,⟨(R u18 Z983 18),Z2331,Z3765,(R u18 Z983 18)⟩,⟨Z1274,(R Z2721 u55 55),(R Z3930 u109 109),Z1274⟩⟩,⟨⟨(R u65 Z447 65),(R Z1552 u96 96),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),(R Z4128 u109 109)⟩,⟨(R u32 (R u15 Z783 15) 32),(R u39 Z2019 39),Z3559,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1063,(R Z2377 u109 109),Z3829,Z1063⟩,⟨(R u82 Z1329 82),Z2781,Z3954,(R u82 Z1329 82)⟩⟩,⟨⟨(R u107 Z548 107),(R u34 (R Z1729 u2 2) 34),(R Z3200 u64 64),Z4151⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2093 107),Z3620,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1113 82),(R Z2511 u51 51),Z3877,(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u115 Z2843 115) 127),Z4003,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z1470 u31 31),Z2934,Z4034⟩,⟨(R u15 Z622 15),Z1852,Z3328,(R u15 Z622 15)⟩,⟨Z948,Z2236,Z3735,Z948⟩,⟨Z1235,(R (R u115 Z2645 115) u123 123),(R Z3910 u8 8),Z1235⟩⟩,⟨⟨Z405,(R u32 Z1513 32),(R u124 Z2995 124),Z4061⟩,⟨Z716,(R u98 Z1938 98),Z3460,Z716⟩,⟨(R u82 Z999 82),Z2339,Z3799,(R u82 Z999 82)⟩,⟨Z1285,Z2733,Z3935,Z1285⟩⟩,⟨⟨Z455,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u63 Z3127 63),Z4133⟩,⟨Z790,Z2054,Z3591,Z790⟩,⟨Z1070,(R u127 (R u107 Z2414 107) 127),Z3835,Z1070⟩,⟨Z1341,Z2789,Z3960,Z1341⟩⟩,⟨⟨Z565,(R u98 Z1739 98),(R (R Z3224 u125 125) u128 128),Z4161⟩,⟨(R u18 Z885 18),(R u34 Z2119 34),Z3637,(R u18 Z885 18)⟩,⟨(R (R Z1176 u71 71) u95 95),(R u34 (R u18 Z2551 18) 34),Z3881,(R (R Z1176 u71 71) u95 95)⟩,⟨Z1394,(R (R Z2880 u55 55) u64 64),Z4010,Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

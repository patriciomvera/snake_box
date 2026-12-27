import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133056611369066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416524425) (lf 5436465225) (lf 3359007)) (node (lf 113811198697611) (lf 1089970077883973778) (lf 136903762043093) (lf 3506535)) (node (lf 84628054252200188107210772) (lf 12953559227) (lf 1612345298024710182) (lf 10469269532)) (node (lf 1318945) (lf 1646665) (lf 1666395641519816754) (lf 14362001462))) (node (node (lf 10134610055) (lf 11879686315) (lf 1080978823225868432) (lf 3522881)) (node (lf 7674638247921714299016) (lf 16443154581) (lf 1558295504352788506) (lf 3359091)) (node (lf 85231410240267290920763402) (lf 483375) (lf 108807456308923179341512744) (lf 10940039198)) (node (lf 106113677910173) (lf 58829174317131) (lf 16443662549) (lf 126456320278586))) (node (node (lf 5033271307) (lf 96768768688270) (lf 1089990970819895442) (lf 3539279)) (node (lf 14161240211) (lf 106115288703129) (lf 121510733389981) (lf 86871082516496)) (node (lf 8043618172539944263818) (lf 614467) (lf 129758144512170) (lf 442403)) (node (lf 1859747) (lf 1053955576194228362) (lf 1693419987324829752) (lf 14362001475))) (node (node (lf 918828892453707914) (lf 132504104607919) (lf 1540279456911376406) (lf 3539291)) (node (lf 47832446984211) (lf 103916399648923) (lf 1053968771944571042) (lf 86871619387416)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 1657386792527921232) (lf 105564793733166)) (node (lf 127005338443943) (lf 15906480269) (lf 3227907) (lf 133055269191766)))) (node (node (node (lf 1204363) (lf 102816082665643) (lf 62127843434513) (lf 3309861)) (node (lf 113811198828687) (lf 7852171315) (lf 136903762026649) (lf 3391851)) (node (lf 119307817394327) (lf 12685107373) (lf 15504007367) (lf 102265050841116)) (node (lf 4362346527) (lf 14564270279) (lf 16443662547) (lf 15435874358))) (node (node (lf 13355901063) (lf 12685025453) (lf 63228026200147) (lf 3342661)) (node (lf 5570207763) (lf 3825655831) (lf 120960977617098) (lf 3342709)) (node (lf 120407194837147) (lf 385055) (lf 136905372803241) (lf 105563719991326)) (node (lf 106113677893785) (lf 50033081278475) (lf 2040051) (lf 136351925076026))) (node (node (lf 10403029131) (lf 26941189365777) (lf 14832804051) (lf 3424597)) (node (lf 15944596496403) (lf 136902151184553) (lf 995415378645057692) (lf 102264245534736)) (node (lf 85837127537679366701088780) (lf 696393) (lf 1941613) (lf 12885426211)) (node (lf 1482921) (lf 5167996941) (lf 1121530463204868280) (lf 119860592590926))) (node (node (lf 43432789811215) (lf 106114751733905) (lf 14564384919) (lf 3440993)) (node (lf 87421443301523) (lf 103366643826858) (lf 860261) (lf 10200989720)) (node (lf 2080563215) (lf 56630151012359) (lf 132507057856721) (lf 119858445107246)) (node (lf 1384489) (lf 1504246261309063182) (lf 3350935) (lf 126458467762266)))) (node (node (node (lf 1105927) (lf 129205167055019) (lf 114912858316945) (lf 3309863)) (node (lf 9346855575561) (lf 12685058227) (lf 1117012018962530456) (lf 3539307)) (node (lf 7969822186296669536392) (lf 106115557073053) (lf 1908841) (lf 117658213859356)) (node (lf 2214830097) (lf 15638077641) (lf 16309313715) (lf 16643981366))) (node (node (lf 13745036271623) (lf 3288719399) (lf 63228026183699) (lf 3424585)) (node (lf 5570256915) (lf 1515577) (lf 120410617757850) (lf 3449251)) (node (lf 120407194820755) (lf 106115557171361) (lf 1630362445917470794) (lf 15369224222)) (node (lf 864779649745649816) (lf 99740291233316286277107722) (lf 1990871) (lf 119859653066816))) (node (node (lf 13624270987) (lf 62126769446929) (lf 14564368533) (lf 3473751)) (node (lf 954848893111279762) (lf 1116998273120764056) (lf 193520221159456) (lf 119856431841296)) (node (lf 103914654638235) (lf 1745097) (lf 16175177963) (lf 14630469667)) (node (lf 1876149) (lf 14832738507) (lf 15906611389) (lf 131955220676686))) (node (node (lf 87420906365063) (lf 8855301943827363070096) (lf 972895731106496662) (lf 3539297)) (node (lf 118208171532435) (lf 1548349) (lf 1941733) (lf 117657945423896)) (node (lf 88521357582479) (lf 113812943986823) (lf 132506990739664) (lf 128654538260526)) (node (lf 7046766601) (lf 114912858267791) (lf 3383707) (lf 136354072559706)))) (node (node (node (lf 9597689991) (lf 8633859947400709554314) (lf 132505178546321) (lf 3522871)) (node (lf 82209907429036952849055752) (lf 12416622741) (lf 51133398278219) (lf 3457393)) (node (lf 32437539397651) (lf 532535) (lf 66527500754985) (lf 128653330300956)) (node (lf 4362346521) (lf 15638012041) (lf 66528306159701) (lf 117660227125306))) (node (node (lf 900812294115631238) (lf 97318524510351) (lf 120410953375891) (lf 3408207)) (node (lf 10403111059) (lf 66524279119897) (lf 6241755165) (lf 3416479)) (node (lf 120409073868947) (lf 106115490054304) (lf 130307900334251) (lf 133051511095326)) (node (lf 811043) (lf 129207314800843) (lf 66528306077785) (lf 128655746220096))) (node (node (lf 15944059559947) (lf 106114751783081) (lf 1761367) (lf 3391835)) (node (lf 30238650343447) (lf 4094124083) (lf 63229100089443) (lf 131951059927056)) (node (lf 6936696433977169445004) (lf 1876181) (lf 16175177933) (lf 15704809578)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 15839494332) (lf 15369683030))) (node (node (lf 113810124972175) (lf 102816485367955) (lf 5973401625) (lf 3359079)) (node (lf 963857191877664902) (lf 35738221912093) (lf 57731273252903) (lf 131951596797976)) (node (lf 87971601793174) (lf 127007486173319) (lf 1990771) (lf 12482723894)) (node (lf 15637749927) (lf 114363102445710) (lf 3326231) (lf 128658296356966))))) (node (node (node (node (node (lf 1138823) (lf 136355146301546) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 44535523123217) (lf 3440927)) (node (lf 96217938911367) (lf 1089973376418857106) (lf 119311441764505) (lf 3178857)) (node (lf 84628054252200188107210760) (lf 103916399665309) (lf 128108608643239) (lf 10940022812)) (node (lf 2214846493) (lf 4899528713) (lf 1666395641519685682) (lf 14630469686))) (node (node (lf 11208351879) (lf 12684992683) (lf 1728595) (lf 3547567)) (node (lf 7674638256168252850316) (lf 9002857885867424759956) (lf 121510733439179) (lf 3391859)) (node (lf 87421711769747) (lf 483359) (lf 108807751488355205353373736) (lf 95668115193886)) (node (lf 88521357598865) (lf 58829979623499) (lf 16443662517) (lf 128655343566906))) (node (node (lf 1812062219) (lf 96768768655502) (lf 1744981) (lf 3293523)) (node (lf 14161436819) (lf 136902151184565) (lf 14832853149) (lf 10939924496)) (node (lf 8043618171440365453450) (lf 680003) (lf 129758144315562) (lf 1335350)) (node (lf 10773348927599370633250) (lf 1053962173263995018) (lf 16712114393) (lf 14630469699))) (node (node (lf 1171471) (lf 132503030849681) (lf 1540278906820018198) (lf 3318163)) (node (lf 47832447049751) (lf 103916399583387) (lf 1089997568963535010) (lf 10200834072)) (node (lf 1302559) (lf 56630687899719) (lf 1657386792527921200) (lf 11677491246)) (node (lf 127005338427527) (lf 1695823) (lf 3260675) (lf 136353804124246)))) (node (node (node (lf 1335435) (lf 129204361732267) (lf 7583965257) (lf 3326245)) (node (lf 7600770206283894702214) (lf 4094074901) (lf 136903761928345) (lf 3441003)) (node (lf 101715631349909) (lf 12685107357) (lf 15504007335) (lf 105563585773596)) (node (lf 18143888220177) (lf 15638012103) (lf 16443662515) (lf 15704342582))) (node (node (lf 13356032135) (lf 15906250925) (lf 63228026216531) (lf 3260743)) (node (lf 1812127763) (lf 3691405351) (lf 120960977617050) (lf 3252619)) (node (lf 102814874558611) (lf 1581121) (lf 9150634525732254580904) (lf 113260301500446)) (node (lf 106113677893777) (lf 58829174300683) (lf 2040039) (lf 12885450816))) (node (node (lf 13624254603) (lf 62125695688721) (lf 16443416787) (lf 3359063)) (node (lf 29139004497941) (lf 136901614182553) (lf 193520221225040) (lf 105562780467216)) (node (lf 85837127663781805736280084) (lf 696397) (lf 62129722712141) (lf 12886237248)) (node (lf 1876137) (lf 6241787981) (lf 16443613405) (lf 15369617486))) (node (node (lf 43433863553039) (lf 132504104607913) (lf 14430134471) (lf 3473761)) (node (lf 87421443301511) (lf 103366643826842) (lf 958565) (lf 102264782405656)) (node (lf 10551681742394114621454) (lf 98531217785703672605851654) (lf 132507057856689) (lf 11677769774)) (node (lf 3825541159) (lf 1504246261309030414) (lf 3482023) (lf 128657491050586)))) (node (node (node (lf 1543626759) (lf 129204361715851) (lf 132505178595529) (lf 3522863)) (node (lf 82209907356971112272592904) (lf 12148170901) (lf 1117012018962432152) (lf 3285391)) (node (lf 7969822190145161560200) (lf 12953559213) (lf 66528037642343) (lf 119857237147676)) (node (lf 4362346525) (lf 14027399305) (lf 16309182643) (lf 105565599039546))) (node (node (lf 22541666230281) (lf 3154436111) (lf 102158438020455122562727954) (lf 3342667)) (node (lf 10134659219) (lf 35737953558553) (lf 1810525) (lf 3506553)) (node (lf 102815008776331) (lf 106115557105825) (lf 1630362445917470762) (lf 126454441230366)) (node (lf 864779649611399312) (lf 120410416455883) (lf 1892567) (lf 12885729344))) (node (node (lf 11476885643) (lf 106114751783085) (lf 16443482325) (lf 3490135)) (node (lf 954862087519273109) (lf 1116994424494424216) (lf 193519952724000) (lf 15369109520)) (node (lf 121506840682651) (lf 1876169) (lf 132507057873069) (lf 14631067738)) (node (lf 1026919682631073954) (lf 15906480331) (lf 16376496348) (lf 133054732320846))) (node (node (lf 96216999387271) (lf 1466419) (lf 1777753) (lf 3162467)) (node (lf 118208171532423) (lf 33539064504349) (lf 2007269) (lf 119856968712216)) (node (lf 87421577519247) (lf 127007083520135) (lf 132506990739632) (lf 131953073193006)) (node (lf 11879653543) (lf 113813078204559) (lf 3457297) (lf 15704342629)))) (node (node (node (lf 10134560903) (lf 8633913990596238000266) (lf 941365585509941392) (lf 3211577)) (node (lf 114909770817679) (lf 16443187381) (lf 1558296054712647754) (lf 3482023)) (node (lf 50029725442067) (lf 532527) (lf 57731273269289) (lf 131951865233436)) (node (lf 4362346513) (lf 8560262142083443769480) (lf 66528306159669) (lf 119859250413626))) (node (node (lf 900812294652502150) (lf 96218744414351) (lf 133605361344659) (lf 3440975)) (node (lf 12013723795) (lf 66524816023577) (lf 14832853205) (lf 3383707)) (node (lf 120409073868939) (lf 106115489988768) (lf 130307900137643) (lf 136350046027806)) (node (lf 1368227) (lf 120410416439435) (lf 1693419988130267224) (lf 131954281152576))) (node (node (lf 24740957921293) (lf 97318524493969) (lf 47834326425623) (lf 3440987)) (node (lf 47830836387863) (lf 3959840795) (lf 106993846205060452603936802) (lf 133050571571216)) (node (lf 8117414157133615939732) (lf 125358554317000) (lf 16175177901) (lf 16241680498)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 3162371) (lf 126458199326806))) (node (node (lf 113811198713999) (lf 133603213615283) (lf 66526426882073) (lf 3408231)) (node (lf 1253401) (lf 106115557187765) (lf 1612345848116297798) (lf 133051108442136)) (node (lf 87971601793166) (lf 1035945575865450695) (lf 64329148555347) (lf 12885426230)) (node (lf 12416589993) (lf 113813011087502) (lf 3522841) (lf 133056342933606))))) (node (node (node (node (node (lf 1204359) (lf 133057014022256) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 7583965263) (lf 3178789)) (node (lf 113810124955783) (lf 1482805) (lf 136903762043081) (lf 3309929)) (node (lf 84628054252200188107194376) (lf 12685107381) (lf 15638257831) (lf 95667980976156)) (node (lf 2214846489) (lf 99135754527527676485877768) (lf 1666395090623021106) (lf 827446))) (node (node (lf 13355835527) (lf 11611234445) (lf 50033618231379) (lf 3178821)) (node (lf 7674638256168252850312) (lf 3825655859) (lf 121510733439131) (lf 3506547)) (node (lf 87421711769739) (lf 450607) (lf 136905372803303) (lf 10603642910)) (node (lf 106113677910169) (lf 50032947060747) (lf 16712114357) (lf 131953878499386))) (node (node (lf 5033287691) (lf 96218677297294) (lf 102762974726248130400632852) (lf 3342675)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 14832803997) (lf 95667175669776)) (node (lf 1286173) (lf 811075) (lf 1062978719843958954) (lf 12482723875)) (node (lf 1384611) (lf 6241755211) (lf 16712114361) (lf 16241279043))) (node (node (lf 43431850270731) (lf 106114751766673) (lf 14564384979) (lf 3375457)) (node (lf 47832446984199) (lf 102816351084699) (lf 1089999767986790562) (lf 10939990040)) (node (lf 2080595991) (lf 56630687948871) (lf 1657386792527724592) (lf 113261375242286)) (node (lf 1035920284480454790) (lf 43435743043599) (lf 3293443) (lf 14630559834)))) (node (node (node (lf 1335443) (lf 129205167038635) (lf 7583965201) (lf 3162407)) (node (lf 7600842263877932630150) (lf 7852236853) (lf 1117012018962530504) (lf 3457387)) (node (lf 119309428072601) (lf 106115557138589) (lf 15503777959) (lf 10469531676)) (node (lf 35736342732825) (lf 13490512009) (lf 134706483716275) (lf 16107044918))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 50033618214931) (lf 3342663)) (node (lf 3422740499) (lf 3691307031) (lf 120960977551514) (lf 3375481)) (node (lf 120409073885339) (lf 11806208974138999439392) (lf 9150666052578913616040) (lf 117658348077086)) (node (lf 106113677861009) (lf 58829979607051) (lf 2040023) (lf 113262583201856))) (node (node (lf 10403045515) (lf 62125695672337) (lf 14832836821) (lf 3408215)) (node (lf 46731190542357) (lf 864792845361676440) (lf 1585317652275527712) (lf 113259361976336)) (node (lf 85837127663781805736280076) (lf 11953940565911115726914) (lf 62129722712109) (lf 13825761358)) (node (lf 1482925) (lf 100344827939109294114947084) (lf 16443613373) (lf 126457662455886))) (node (node (lf 87420906365067) (lf 132504104607889) (lf 14430134423) (lf 3490145)) (node (lf 118208171548823) (lf 103366643761306) (lf 1876195) (lf 105563317338136)) (node (lf 88521357615255) (lf 118211393167559) (lf 132507057660081) (lf 15369355310)) (node (lf 7046766631) (lf 1504245711217672206) (lf 3514795) (lf 131956025983066)))) (node (node (node (lf 2617434119) (lf 129205167022219) (lf 114912858284177) (lf 3277107)) (node (lf 82209907429036952849072140) (lf 16443154611) (lf 1117012018828214424) (lf 3375473)) (node (lf 1269787) (lf 12953559197) (lf 62129454243913) (lf 15369207836)) (node (lf 35736342700049) (lf 15638143177) (lf 1099011914909499570) (lf 12482797626))) (node (node (lf 40133852274697) (lf 11142049619144025096206) (lf 120410819158163) (lf 3457357)) (node (lf 10403094675) (lf 66524816023607) (lf 6241869853) (lf 3187075)) (node (lf 120407194820747) (lf 106115288670369) (lf 1630362445917274154) (lf 128653464518686)) (node (lf 319523) (lf 129206509478091) (lf 136355684073686) (lf 15369502784))) (node (node (lf 13624369291) (lf 97318524526737) (lf 14832803989) (lf 3539287)) (node (lf 1237015) (lf 1116998273120665752) (lf 1585317652275527712) (lf 126453501706256)) (node (lf 103914386186381) (lf 1745101) (lf 15906726093) (lf 1876131)) (node (lf 1368103) (lf 13758980237) (lf 16376496316) (lf 136353267253326))) (node (node (lf 113809185431687) (lf 92484965266054652776169490) (lf 5973401673) (lf 3309923)) (node (lf 963857191877664914) (lf 33539064438813) (lf 1892455) (lf 15369175064)) (node (lf 720663361889681550) (lf 127008023109831) (lf 132506990543024) (lf 133052584837166)) (node (lf 12416524455) (lf 114363102478534) (lf 3522833) (lf 15705350250)))) (node (node (node (lf 11208302727) (lf 7315365933) (lf 1080978823360118928) (lf 3359035)) (node (lf 114910844690577) (lf 12685058197) (lf 1558296054712647706) (lf 3506545)) (node (lf 50029725442059) (lf 532511) (lf 66528037642313) (lf 133051376877596)) (node (lf 88521357631641) (lf 1663051) (lf 13724904574675183108148) (lf 12483076154))) (node (node (lf 900812294652559497) (lf 792729753094504590) (lf 981902380739747986) (lf 3457359)) (node (lf 14161207443) (lf 66524279021593) (lf 121510733455517) (lf 83572547584016)) (node (lf 8043492070650799079562) (lf 106115221553312) (lf 129207851638955) (lf 11677319203)) (node (lf 1400995) (lf 129206509461643) (lf 1693419988130267192) (lf 133053792796736))) (node (node (lf 42333143965709) (lf 132503030849705) (lf 1540279456911474758) (lf 3473755)) (node (lf 47830433718279) (lf 11584825526706189451290) (lf 106994141370980030466244642) (lf 136349106503696)) (node (lf 8117414157133615939724) (lf 1630279) (lf 8855504637150434525356) (lf 11677384750)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 3187075) (lf 128657222615126))) (node (node (lf 96217938911371) (lf 133603213598867) (lf 8120901657) (lf 3424615)) (node (lf 13745439023113) (lf 106115557187757) (lf 1612345848116297766) (lf 136349643374616)) (node (lf 87971601760398) (lf 963883583378350214) (lf 64329148424243) (lf 548918)) (node (lf 11879653513) (lf 1712209) (lf 3244315) (lf 136354877866086))))) (node (node (node (node (node (lf 1335431) (lf 136355683172466) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 5436465169) (lf 3195173)) (node (lf 113811198697607) (lf 3825639475) (lf 119311441666201) (lf 3359083)) (node (lf 101715631349911) (lf 103916399599773) (lf 128108608413863) (lf 10469425180)) (node (lf 2214846481) (lf 14027399367) (lf 16443662563) (lf 1876022))) (node (node (lf 11208417415) (lf 15906218155) (lf 63227757764691) (lf 3293509)) (node (lf 1204243) (lf 31339772796951) (lf 121510733373595) (lf 3309941)) (node (lf 102815008792731) (lf 450591) (lf 132506789404841) (lf 102265185058846)) (node (lf 106113677910161) (lf 58829979639883) (lf 9150688575524852891828) (lf 133053390143546))) (node (node (lf 5033385995) (lf 1450033) (lf 14564368595) (lf 3391829)) (node (lf 1220629) (lf 106115288604825) (lf 14832738461) (lf 9664118800)) (node (lf 85835946946058649289785356) (lf 630857) (lf 129207784521898) (lf 12483584058)) (node (lf 1417385) (lf 7315497035) (lf 16712016057) (lf 117661569302606))) (node (node (lf 43431850270727) (lf 132504104607917) (lf 14564384967) (lf 3408225)) (node (lf 84022336846697872777953286) (lf 846779546229620890) (lf 827491) (lf 95667712540696)) (node (lf 2080595983) (lf 47834057990151) (lf 1657386792259289136) (lf 117659421818926)) (node (lf 1035923583015338118) (lf 1504246261309063238) (lf 3326211) (lf 15369715802)))) (node (node (node (lf 89070240874630) (lf 102816082649227) (lf 132505178595533) (lf 3211559)) (node (lf 1187857) (lf 12416622771) (lf 977398781112287384) (lf 3506539)) (node (lf 7969822190145161576596) (lf 12953559221) (lf 1044962122311188646) (lf 113260167282716)) (node (lf 2214830105) (lf 14564335817) (lf 134706483585203) (lf 16241279030))) (node (node (lf 1122313) (lf 1433647) (lf 63227757748243) (lf 3375433)) (node (lf 5570224147) (lf 11437233557518980268054) (lf 990912328639266970) (lf 3424633)) (node (lf 102815008776339) (lf 106115557171377) (lf 1925227) (lf 119857371365406)) (node (lf 725166411895472272) (lf 99740291179273090748661770) (lf 1990887) (lf 117660629778496))) (node (node (lf 11476787339) (lf 62125695639569) (lf 16443449557) (lf 3424599)) (node (lf 99516339626131) (lf 1116998273120764072) (lf 193520221224992) (lf 117657408552976)) (node (lf 85837127663781805736230924) (lf 1679561) (lf 62129722466349) (lf 14362632278)) (node (lf 1876141) (lf 14027432139) (lf 16443482301) (lf 128656685744206))) (node (node (lf 96216999387275) (lf 8855234388183685070992) (lf 14430036119) (lf 3514795)) (node (lf 118207768879239) (lf 102816283967642) (lf 1908965) (lf 113259898847256)) (node (lf 88521357615247) (lf 127007486189767) (lf 132506789224625) (lf 126455514972206)) (node (lf 7046897705) (lf 114912858300559) (lf 3547567) (lf 133055537627226)))) (node (node (node (lf 4764917767) (lf 8633913991695816810658) (lf 132505178595473) (lf 3309875)) (node (lf 82209907429036952849072136) (lf 12685090997) (lf 1794139) (lf 3441009)) (node (lf 50029859676187) (lf 532539) (lf 66527500755017) (lf 126454307012636)) (node (lf 2214797329) (lf 14564270217) (lf 2007157) (lf 113262180548666))) (node (node (lf 900803498022609030) (lf 97318524510375) (lf 133605361377491) (lf 3359055)) (node (lf 12013707411) (lf 66524279136281) (lf 6241820701) (lf 3219847)) (node (lf 120409073901723) (lf 106115490054320) (lf 1630361895557480490) (lf 131951999451166)) (node (lf 417827) (lf 129207314784459) (lf 2039929) (lf 126456722931776))) (node (node (lf 13624500363) (lf 132503030849709) (lf 16443416725) (lf 3359067)) (node (lf 47830433718291) (lf 1531963) (lf 1859683) (lf 128652524994576)) (node (lf 121508719763613) (lf 1876173) (lf 15906726061) (lf 15704342563)) (node (lf 56628540203047) (lf 14832771277) (lf 16376365244) (lf 119861129461846))) (node (node (lf 96217938927759) (lf 92487031319405306755432466) (lf 8120901719) (lf 3342691)) (node (lf 963853893275631750) (lf 35738221977629) (lf 57731273482311) (lf 128653061865496)) (node (lf 720663361889681550) (lf 118211393151111) (lf 132506722107568) (lf 136351119769646)) (node (lf 11342766217) (lf 114363102478478) (lf 3277079) (lf 16242221170)))) (node (node (node (lf 13355786375) (lf 7315234829) (lf 1080978823360086160) (lf 3350935)) (node (lf 6493974569610265067656) (lf 16443220149) (lf 1558296054712582170) (lf 3539313)) (node (lf 50031738724379) (lf 483383) (lf 66528037642281) (lf 136349911810076)) (node (lf 88521357631633) (lf 50033081294923) (lf 16712114419) (lf 15369453626))) (node (node (lf 1138699) (lf 96768768688294) (lf 1089988771796639890) (lf 3490127)) (node (lf 12013756563) (lf 94298575369917379513745432) (lf 14832853197) (lf 85771570872336)) (node (lf 8043618172539944263826) (lf 581699) (lf 129758144512202) (lf 11678277678)) (node (lf 1466531) (lf 981897982156300426) (lf 1693419988130136120) (lf 136352327729216))) (node (node (lf 918828891648401546) (lf 106114751783057) (lf 1540279456911474710) (lf 3490139)) (node (lf 47832447000599) (lf 103916399648939) (lf 133606435250403) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 1974385) (lf 102266258800686)) (node (lf 96218610196615) (lf 14832738445) (lf 3195139) (lf 131955757547606))) (node (node (lf 113810124955787) (lf 1089973376486105250) (lf 66526426767385) (lf 3457383)) (node (lf 31337759301641) (lf 106115557187741) (lf 1612345848116068390) (lf 86871887822876)) (node (lf 87421510402190) (lf 1035945575462789254) (lf 1666395641519816786) (lf 13825065014)) (node (lf 15637815465) (lf 44535523155985) (lf 3522845) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfda404c38f06b5 0x19e2405c3fb070e 0x1aec30046798d76 0x203605c82ea8c03) (w 0x1aba310c5ef0c41 0x1ac434b480f8d62 0x121c1ad48118d5e 0xc6c18c875c890f)) (q (w 0x180630086ac9027 0x1abc40ac6b10cd1 0x16fc40bc4d30d5f 0x206e0c484d29033) (w 0x187240ec5130b75 0x198c304461d8d76 0x207e1a681c30c4e 0x202233fc5eb0cfd))) (q (q (w 0x1a52410c3f9079e 0x10541ad48238d76 0x17b435944118822 0x209610882448bdb) (w 0x209e3f684b50e35 0x134a414c0eb02f9 0x1ca2415c40d032e 0x1de2416c77b064e)) (q (w 0xfea417c3170632 0x67438848219042 0x11f43eb86f1096a 0x60426984d108ee) (w 0x6fc13e800e9063 0xe2c283852a9067 0x20d600e803a8717 0x20de11182270ba9)))) (q (q (q (w 0x5722b8c5510ae1 0x154429f415d862a 0x20ee16081d29073 0x20f618a830b0f25) (w 0x5f241fc30b05d5 0x2240bd484181da 0x21163a7800e9087 0x211e3ae80890efd)) (q (w 0x1d743a1807d001d 0x212e337866c9093 0x18fa31ec69b0c79 0xc7c393463f8cde) (w 0x195e35d8656909b 0x1d4c007484f8cca 0x1d2e3a5800e8ea7 0x20ea428c747001d))) (q (q (w 0x120c243483b858e 0x1da404487c88907 0x504004813e890f 0x5063aa800e827f) (w 0x174a2f6c5ed0b7d 0x193a3aac4f109e6 0x1aec32548538d62 0x174a42bc6ad10ab)) (q (w 0x21661ad85a707b2 0x216e18b83230e51 0x184a42ec743001d 0x17b432945ef8bde) (w 0x184e429863a8bdb 0x194e18982530675 0x1ebc3c082b50fc5 0x218625f835a90bf))))) (q (q (q (q (w 0x218e3c084770f21 0x74a432c8550cc9 0x1d74433c2fb04b2 0x8a43bc87870e86) (w 0x1d3c433876690d3 0x219e11487990fb2 0x1d7a435c0890481 0x1de441d832504a6)) (q (w 0x74a436c7470f3e 0xd323a7c7d90e9e 0x6fc17447d98c4a 0x13cc2ea486f837a) (w 0x21bc41d887189e2 0x74c189833a9077 0xb1c3a3879f10da 0x17a430547478582))) (q (q (w 0xc6439245e98386 0x21be05e84aa8c17 0x1d84439c07d02f5 0x1dec3a583250266) (w 0x3a40bc48758f26 0x21d443cc12f10ef 0xc0417548758f26 0x21f6180833890f7)) (q (w 0x1de43a18879001d 0x21fe09b817e8e87 0x220603f807d0ec9 0x4dc099812f0ea5) (w 0x221603e817e9107 0xc943b048878266 0x1eb43bd80891113 0xc6c18c88469117)))) (q (q (q (w 0xc6442e488b9116 0x2236099812f0e96 0x5fa447c2110a85 0x98419b48918112) (w 0x225609881789127 0x199444bc6bb0c6d 0x196244dc3eb1133 0x227632686598d72)) (q (w 0x99c19d489f893a 0x12a2451c3131143 0xc6c39148a58776 0xca43b048a78e52) (w 0x3a453c8a7063a 0x1d34007473f8e7e 0x1ce426c87348e9b 0x22ae10782409153))) (q (q (w 0xe4429548ad8102 0x90a457c5750ae6 0xe542bb48b184b2 0x17ac34c48b3871e) (w 0x1d9c23b87768bd7 0xd441aa84208d33 0x22de35d8686916b 0xb4616a81c905a1)) (q (w 0xb560e381cd05a5 0x22e61ce84230961 0x15ca350c6bb0d41 0x73416748bb8a92) (w 0xf441e048bd838e 0x22445fc4ab0962 0x230e11784871183 0xfea462c6a10d29)))))) (q (q (q (q (q (w 0x1abc26a48c786ee 0x232635685c089ab 0x232e36d85b10d9d 0x2336147829705d5) (w 0x176a420c1a51081 0x430288cf8d6a 0x16642df48d18386 0x235623e85be91a7)) (q (w 0x230a351c6b90d45 0x20c3a681310872 0x121e44084870eca 0x22062c086a10d59) (w 0x1f8a243c4870e55 0x1f6a3fec7fd0b66 0x1ff63fe85ab0b5a 0x230e2d485ad0fc1))) (q (q (w 0x230c40385b10fc5 0x1e042d8878e900f 0x17742ed80009187 0x17761c3837e8bb7) (w 0x235e001800901ed 0x236617e8221066d 0x17c62f886870a65 0x5fa343c2610aed)) (q (w 0xa41fc48db91ae 0x4c4437817e91bb 0x237e09a88da90df 0x17761fd85dd07ed) (w 0x90c470c2210435 0x6f412248e3848a 0x238e47188e58376 0xace15982b50df9)))) (q (q (q (w 0xd6a15ac1370955 0x16b43ea48e78826 0xee429f48e98f8e 0x235615b88d491d7) (w 0x5fa26ac47d09aa 0x13b427148ed81aa 0x2140be48ef8382 0x14c02a854691e3)) (q (w 0x23d61dc83fa91e7 0x15cc2ba83910835 0x1034125856691ef 0x23ee2a8854091f3) (w 0x174a411c8230c6d 0x84412048fd8b2e 0xe5c0fe803c91ff 0x1082480c467005a))) (q (q (w 0x1722481c3d90aa2 0x16b43c049058732 0x138a484c791120f 0x2182485c5ab0b52) (w 0x10e425848618976 0x243e05e8178921b 0x24460e685a7106d 0x175a489c44f0b4d)) (q (w 0x152447e4915852a 0x244410c48fd8afe 0x245e09c84aa9223 0x11ac1b688611149) (w 0x1a321b6c3bb07f6 0xa7c2e9446b8d36 0x8ac12049198bb2 0x8a4120491b844e))))) (q (q (q (q (w 0x246c2ec891d8446 0x247e0f982409237 0x9140f9802703c9 0x1ae434449218482) (w 0x5fc23684b08d13 0x15242cb85d488db 0xadc0d286f09247 0x112c21f485f90be)) (q (w 0x249e20983f8924b 0x2182494c56d0ab9 0x136429b492b882a 0x1ff426c8806925b) (w 0x24be2a485d88ffb 0x1cfa498c4530bb1 0x12c2499c0850112 0x21441449358772))) (q (q (w 0x24de288850e9053 0x1efa49cc3010bad 0x9c0bf493b856e 0x1ac433e493d810a) (w 0x24fe1ba83fa8cfb 0xfda4a0c4d90a01 0x4c40bf49438112 0x251e2d587be928b)) (q (w 0x16fa4a4c2eb0f25 0x23f4298494b88f6 0x2536109824491fb 0x3a4a7c08907f5) (w 0xa5c19d46e58dca 0x233c3124951867a 0xc4467c34d0002 0x40c06680c9006a)))) (q (q (q (w 0x3a4a9c18b0202 0x7ec16941c5838a 0x5ea4aac33b0672 0xbf4176495780da) (w 0x256e22785d292b3 0xdf2270c4ed09c1 0x1034269495d8712 0x2586337869c92bf)) (q (w 0x258e25883d10955 0xce01982bd0205 0x138e2d885b309c5 0x25961cf83a9119d) (w 0x12ac25480550781 0xa542c785a692cf 0x25ae09b82ea92d3 0xc8419487790e4a))) (q (q (w 0x25be135857292db 0x25c6230886509a5 0x25ce2168425119d 0x25d61d38117093d) (w 0x1a36346869b0cb9 0x25de1d385370936 0x25e614a829f05d1 0x205e23e88170b81)) (q (w 0x247c122497b8a26 0x15402683f6923f 0x127442784ce92fb 0x179c30f863292ff) (w 0x5f21d7c001075e 0x258433649818346 0x260e094817a92c3 0x2616269889907cd))))))) (q (q (q (q (q (q (w 0x133a4c3c3150671 0x133a327c64f102a 0x18a41a6481588fa 0x2626193875c8c53) (w 0x18624c5c2b70b81 0x941fa46198c46 0x80c19e498d87ee 0xcda4c7c26b0aee)) (q (w 0x26341bf499184d6 0x15541ad498d87ea 0x265642784d09327 0x265e3af81370e45) (w 0xd3433986b50c49 0x19a4429845e8c4b 0x26661ce85468ce7 0x265e18f8327132d))) (q (q (w 0x266e23088650995 0x16ea1a6c6270699 0x226426846278d5e 0x267e034899d87d2) (w 0x54216842512c9 0x14041f3845d0a2e 0x1a0431b864b09f6 0x19b4332866f0d76)) (q (w 0x18de1b284cb1336 0x197a325c89b09a5 0x4ec258465f8cde 0x19be18f875e8cdb) (w 0xf9a340c9890e45 0x14442dd46bb86ca 0x7de0fb88348b77 0x79a270c1c109c1)))) (q (q (q (w 0x13cc2d341e78376 0x13960e084e48b4f 0x85a140c1bf0501 0x6f410d4217837a) (w 0x8660de82188437 0xa0a0f2c1bb03c9 0x13bc1c54283837e 0x9fe0df827e8717)) (q (w 0x14b22aec4f10ab9 0x13bc295452d89de 0x1c8e03f89328a57 0x242a41ac4f31225) (w 0x6f4470489b8382 0x242e279896891c3 0x265a271c1c109c5 0x13a42904913864a))) (q (q (w 0x13ae275859c8a43 0x148a1d8c3410761 0x6dc13b452389d2 0x6de0db827484ef) (w 0x10ca0ecc1b503b1 0x6d40ee42758686 0x6d60da81da83bb 0x136a0edc33f06d5)) (q (w 0x6e426e436b8372 0x136e27889288867 0x20ea26ec07d1299 0x217c3f1459d8602) (w 0x217e47289209077 0xeba46fc07f11bd 0x21d441643af8682 0x2396234890090eb))))) (q (q (q (q (w 0x25ca1a0c34112c9 0x6f448843438686 0x1d563aa88589203 0x231bc4770c6d) (w 0x179c00045e58bca 0x177e2ef80008bcf 0x22f0c5e10001 0x18140e140018bc6)) (q (w 0x181630381c28bc7 0xe120e1c6090385 0x18bc1c246078c62 0xf3631a83cc870b) (w 0x1112304c6470889 0x1ae430444458c92 0x181e35886068c13 0x17ca222c6b10889))) (q (q (w 0x1a6c1e645f38d36 0x17d631185f4879b 0x17fa2fdc6230bf5 0x1ad430645ff8c46) (w 0x177e35b85de8c1b 0x1782302c6b70c09 0x1a4c31545e18d56 0x634980008c47)) (q (w 0x1792315c6630c85 0x198c1a645e58cc6 0x17e630f85f8869b 0x3a2f3c61f0bcd) (w 0x70400741bb8376 0x6f60de800e8383 0x3a0dfc1bf001d 0x1d6c007461f8e42)))) (q (q (q (w 0x18c6381800e8c5f 0x3a31ac759001d 0x1c0e9400f8d86 0x2e00581d2800f) (w 0xdaa006c00d03a5 0xd1421941d3868a 0x74e27381d286d7 0x13921b5c4e706d5)) (q (w 0x7e41c5443389da 0x1396225890a8717 0x25b226dc3d909b5 0xd741fa4643864a) (w 0x192601581ba8c8f 0x18e2331c3a70d75 0x1c0df46938cb2 0x146440f469b8016))) (q (q (w 0x14c10c46ab8a2e 0xbac11182188d63 0x215c22f46b585de 0x184c1f646b78b7e) (w 0x1aee44e84a08d73 0xfe41fa80510785 0x1b0e188833a87eb 0x19da381c0bd0879)) (q (w 0x13c10c47218bce 0x34003873e8eb3 0x140a1475b8016 0x242e18085d890b3) (w 0x2446033836907d5 0x126a218c4310681 0x227422f49218d26 0x37c35b4929893a)))))) (q (q (q (q (q (w 0xb0c164875a8d6f 0x18f41f649338eda 0xc1bf83f892cb 0x14fa4b4c3c300a2) (w 0x112c2eb496d8a92 0x25ce06f845e8897 0x1ada4c4c0230375 0xd3434246b7856e)) (q (w 0x1c8639081d28d0b 0x14c44cbc46b0ca1 0xe9c1b284d908ba 0x1c40be49a18856) (w 0x269609b84ac9347 0x269e13382fd0675 0x169a2a9c5530ae5 0x17ec4a949a9853e))) (q (q (w 0x174c4d485d892a7 0x26ae1e8853e9353 0xd6a3adc76d0eb5 0x256a4d6c4c5098e) (w 0x26be4d4895b889a 0x15ca4d8c3150675 0x15da4d9c5750722 0x137c29f49b584da)) (q (w 0x26de2d7876e89bf 0xf2e1e583c507cd 0x179a4dcc1d90a01 0xfac1f380450026) (w 0x2bc13a86450027 0xf02057c45d08c2 0xa9c0db49bb87a6 0xf9c02283b0836f)))) (q (q (q (w 0xa542d3404587d6 0xec62cb8938854f 0xbb20dac6110369 0x163c17546118602) (w 0x15c1e0458f8bae 0x19ce33984ce937b 0xa024dfc12d05d5 0xbbc17689c18522)) (q (w 0xe3c1ca85709387 0x12b4060843e8ae3 0x271e1b2845c938b 0x83617e820d05d9) (w 0x3044e4c3c10959 0x272e4b3843f0012 0x4dc25689bd05dd 0x17a62f486a8937b))) (q (q (w 0x12f626084bd06b5 0x12b4211839d11f9 0x12041ad44c18956 0x12241ad4481890a) (w 0xf5c40444858916 0x27142544489889a 0x169418285d68d53 0x23f603080a09013)) (q (w 0xba417680bf0501 0x1b9c06f875c938b 0x10c62148430939b 0x273e267884f093d) (w 0x13424e3c42b138d 0x15242ea49d192c2 0x2756425868e93a7 0xd6a4ebc84b09a5))))) (q (q (q (q (w 0x4dc17649d987ae 0x26de1b289b693b7 0x1752312c62506d5 0xbf419b49dd8ab6) (w 0x191e1ce864693bf 0x278603c819f02f5 0x195c22e86470935 0xed41ad464790aa)) (q (w 0x18b41a381da93c7 0x11c05585e7075e 0x117424d849d002e 0x155c2ea40ab88be) (w 0x18b623c8972875f 0x25ce206819109a1 0x13444f2c9610ac9 0x2ae21580aa93cf))) (q (q (w 0x133a4f4c04f07ed 0xd4426446af8d5e 0x27b618082e893d7 0x191a1b7c36f10c1) (w 0x4e425846478856 0x103c47349ef8876 0x15c44ad835a91cf 0xd5424645718aa2)) (q (w 0x149c4b7495b869e 0x27ce13e82ee93e3 0x862262c4c50bad 0xbb42c589f5906e) (w 0x195c05549f785d6 0x2ae267866510aa 0x15844fcc96109a5 0x27ee1bc83fa8ac3)))) (q (q (q (w 0x1dda4fec3d30bb1 0x189c26949ff8b5a 0x28061aa855c8c4f 0x257c4b0c9610acd) (w 0x10ac22f4a03881a 0x5de0918176940b 0x159a503c42b08b9 0x22742314a098a26)) (q (w 0xe241fa4a0b8936 0x127a1fac34f0ae2 0x16942ea4a0d8cae 0xe9c4908662941f) (w 0x18fe31f868e9423 0x1752509c0c3087d 0xa6c2ea4a158456 0x10344f2895e942f))) (q (q (w 0xf561ea805e9433 0xaf628f82bd0b81 0x102e205851d0acd 0x1c1a28ec1a50d01) (w 0x1b1a28fc4b50616 0x217250dc707033e 0x287e0268a1d8246 0x1ba2510c2bb0f21)) (q (w 0x6443834a2381da 0x289e10882ee944b 0x1e44431847d1445 0x28760928a1c9447) (w 0x1c1a514c21505dd 0x28ae36384b5033e 0x3c437484790f01 0xe9c3c14a2d81d2)))))))) (q (q (q (q (q (q (q (w 0x1b1c131878c945f 0x4dc2584a31880a 0xc7421187251467 0x28d642a845d105e) (w 0x206c0c0817d0e49 0x21fc392481b89a6 0x1e3251bc82f063a 0x28e647f8263080a)) (q (w 0x1e341308a370ef5 0x23fc51c86c70812 0x1a51cc21110be 0xbb4177891d0522) (w 0x28ee120824503e6 0x217251ec4db0bb1 0x28fe3c3800d0016 0xbb2520c4070d8d))) (q (q (w 0x98411f4a43825a 0x291e25a897e948b 0x8fa524c007147d 0x1cc12145058a0a) (w 0x293610882ec9497 0x912527c4470879 0x227a528c91f03ca 0x12a2529ca070856)) (q (w 0x8fa52ac4ad0182 0x98c1214a578436 0x113422384aa94b3 0x297604483f894b7) (w 0x28d4031839d07d9 0xd9423080d5146e 0xdfa51ac89708e6 0x28dc1c48a5f8052)))) (q (q (q (w 0xcac3bf888b14ba 0x298618e87251026 0x12ac0c084b3099d 0x199406a842302f2) (w 0x11cc51a846108ba 0x20bc18e8725026e 0x29041f54a3586ca 0x298e0bf806300ee)) (q (w 0x18c4ad8a391379 0xf9c1f685a90b26 0x12b405e839d087e 0x298c1f18a5b0956) (w 0x1dc363495b826e 0x6040cd89bd82f6 0x19944ad84b3099e 0x28d432888550c7a))) (q (q (w 0x20bc09b881308e6 0x116427a831d0e4a 0xe3c52f495b86ca 0x222c5308a371042) (w 0x1e1c22c895b0efe 0x20bc09b8a5b0656 0x256e27a831d0e4a 0x6cc1e081571499)) (q (w 0x120c044807700fa 0x12ac258817f02f2 0x4dc232846912c6 0x8e4102800c946b) (w 0xbbc18483050476 0xe7425880c305d6 0x134c332889707d2 0x101c1ca8397021a))))) (q (q (q (q (w 0x11cc3c3848d0922 0x604031813714b6 0x20c42480770d8e 0x4dc0bf8179108e) (w 0x12c410883c0821b 0x2ec05e82ef12c6 0x22403e80831092 0x4242484397826e)) (q (w 0x4341cb817b146f 0x1e044ad87890b56 0x1e1c09b8a5b146a 0x204c18d882f0656) (w 0x1c0a086c31d0e4a 0xc1451f4397888e 0x16bc219850f03c2 0x11842cb85ec8e07))) (q (q (w 0x20841c7837e8bdb 0xe741d3877f1286 0x117c328846b0a6e 0x1e3c3c4842b09b2) (w 0x1e1c51b85a90b56 0xc74392881308e6 0x3543c0810d0f06 0x25dc3bf48218f16)) (q (w 0x10ac26c894f0a3e 0x16ac3c7878906fe 0x256e1a887810b52 0x25de27085950b69) (w 0xd541e1895b0925 0x8443c5882106a2 0x2ec17582ef040e 0x204c41780050012)))) (q (q (q (w 0x5ec084810d0f06 0x2322410c31d0e4a 0x117c28888c990aa 0x1e3c219842b0a1e) (w 0x974003495b8b5e 0x144c175878d04f6 0x1ab419685c105e2 0x1e1c32a88550c42)) (q (w 0x28d61238813105e 0xfec51bc3cf0785 0x265c29b4a3994ba 0x1e3c3c484d9138e) (w 0xe9c23985a90b56 0xd9451a8460932f 0xaec4ad87890b6a 0x28e43bf89970f22))) (q (q (w 0x81c10482110f16 0x9c0148a3b0486 0x1ba441080f70006 0x1e1c0bd81810212) (w 0x1c94409882f08e6 0x1e040868783063a 0xd942f6410981aa 0xaec4ad878912ee)) (q (w 0x28e43bf89970f22 0x81c17282110f16 0x9c01486e9048a 0x4cc05c885d01d6) (w 0x204c41784730212 0x1e043c1831d0e4a 0x426086839701aa 0x17b64bb844f0921)))))) (q (q (q (q (q (w 0x265c3c882bb12b6 0x81c11d82110f16 0x1d0c05d86e905de 0x5c4424817312ba) (w 0x224423807d0106 0x11cc06a83970212 0x204c18d8317105e 0x4343c1831d0e4a)) (q (w 0x15cc3c641098f02 0x170412885490a22 0x203c178832d0a6a 0x65417586210d12) (w 0x4bc32086390c76 0x8e41f686c71066 0x18c03b80831092 0xc74392831b08e6))) (q (q (w 0x81c0868783074e 0xaec409882f041e 0xb9452785ec832b 0x1ba40ca817f025e) (w 0x20bc084831d0e4a 0x81c4cb85b50f22 0xd9408687830f16 0x26120cac7810f12)) (q (w 0x6040d186c7080e 0x20c3a1439788e6 0xd940ca839702fa 0xc7439283170f12) (w 0x1e0c1d381090f02 0x20bc107878b021a 0x213c24d41959026 0x1c1c25a85ed899e)))) (q (q (q (w 0x20c3a18181033a 0x60452387069043 0x5fc0be8115024e 0x248c2df48219042) (w 0x196c235880f0a6a 0x45417184a10cba 0x4343c1882f08e6 0xe54249484f840e)) (q (w 0x20c11d895d0a1e 0x1ba415d884f02fe 0x1e3c219842b1042 0x265c3c881950b5e) (w 0x20bc2398207041e 0xc743928813062e 0x1dfc1d381090f02 0x6563c5810d0f06))) (q (q (w 0x3438181ff0a09 0xe563c385b50612 0x14161b286b9138d 0x14143c485ab0729) (w 0xbbc176878f04f2 0x21244ae812f13e6 0x20bc23980630106 0xc7439288130636)) (q (w 0x1e0c3bf83a70f02 0xe560ca878b021a 0x1ae621586bb138d 0x1aee250889d08b9) (w 0xc14381c27b05d1 0x1e1c259891b000e 0x14642f484ea9043 0x13fc2df82f705f2))))) (q (q (q (q (w 0x188433f880f065a 0x127c330865d0cb6 0xaec35d84251042 0x1ae43c785a90f22) (w 0x1e241b283970dd2 0x7cc383885d03c6 0x4bc0c0824703aa 0x91408a8133024e)) (q (w 0xe540bf817d0482 0x1d043bf83a7032a 0x204c41784730f0a 0x4343c1831d0e4a) (w 0x6563c581090f02 0x16a42ca844f0919 0xbde25985d68577 0x1e3c2da8a530b86))) (q (q (w 0x91417282e30576 0xe241bc802b09c2 0x28e4527885d06ba 0x5fc08a8133025e) (w 0x20bc23981950112 0x1e0c18e87251026 0x6560848781021a 0xf3c04e856d0841)) (q (w 0x29741fd8541071e 0x21740f1802b11de 0x23fc1228133025e 0x844044817f02fa) (w 0x23bc4cc86b88577 0x91408a81e30f12 0x8443c380831476 0x4bc42e42f98af2)))) (q (q (q (w 0x2664282438f8266 0x15e4239878911de 0x15041e983be872b 0x257c3c643978a8e) (w 0x8a44258a3f04ba 0x142c2c2823f0d4a 0x1b1c1ca839709ae 0x21240c0827304f2)) (q (w 0xbb4031807700fa 0xe3c0bf817905de 0x10ac15d877f05f2 0x1c9418d84730af2) (w 0x1e040868783063a 0x204c0ca82110212 0xc1400342f9905e 0x23fc122891d03e6))) (q (q (w 0xba4177838f0106 0xe5610887870b22 0xe5c03e805502fd 0x8441ca844f8a8e) (w 0x195c332881a872b 0x20841fe839d093e 0x4540158a5d07f6 0x29440bf8245123e)) (q (w 0x1e3c2d783950112 0x4240ca821105f2 0x1c94409882f08e6 0x4260868783063a) (w 0x65610882bb089d 0x12d40c08473139d 0x28e4383877f074e 0x5f408a8133024e))))))) (q (q (q (q (q (q (w 0x1e2c233878302fe 0x1e1c2718469032a 0x22641f442bb8b62 0x11cc203851f099e) (w 0xe3c0bc82ed0302 0x1dc04183a70d8e 0xc6c15d8063108e 0x11a40ca878b0f06)) (q (w 0x4342d8878709c6 0x20bc409831d0e4a 0x4bc42442bb8212 0xbe60be81790106) (w 0x14dc20389d70d1d 0x211c03b83a70d8e 0x1a3424f439588e6 0x1c1c1d384b50a6e))) (q (q (w 0x28e408a81270efe 0xbe40c0839502fe 0x136415d8207041e 0x230c3c481950f16) (w 0x16cc271846908ce 0x1e0c08484590b62 0xc6c4098725021a 0x4263c3831d105e)) (q (w 0x43624883510925 0x55619d8155013d 0x28720cac7871491 0x1c9437489e11052) (w 0x64c0c481990e0e 0x28744f042bb8302 0xe56163833c85f3 0xc3451f444f84d2)))) (q (q (q (w 0x99451f44678622 0x119c19c833b0582 0x6143744469889e 0x60417c872508d2) (w 0x266a17cc2bb0ef6 0xd741bf85ab1446 0xfec1fe8415096a 0x4d402a897d0f06)) (q (w 0x354074878110ba 0x1e40bd817d1082 0x63c0c186e90e4a 0x1dec0c082f90e0e) (w 0xb0419c40798576 0x99436142f9861a 0x60c38382f9000e 0x1e1c22788290e4a))) (q (q (w 0x1e415d877b0302 0x97c190875c882b 0x49c00d877902aa 0x1c9438389e102fa) (w 0x10543748185031e 0xaec3bd807900ea 0x9f4175401b8302 0x16ac2d9886280eb)) (q (w 0x556186833880f3 0xaee23e84791211 0x1056188830d0329 0x3da227c50d03c9) (w 0x792234c02908de 0x69c19e446f83f2 0x12460f0823e891b 0x124e17e82fb0329))))) (q (q (q (q (w 0x141617680bf05d1 0x18c04383e90efd 0x211c03b8a408b87 0x102436345e98eba) (w 0x25f442e468d8f1a 0xb1c0ca46b98172 0xc4c19e86bb8582 0x226c2a046c38676)) (q (w 0x206e111822d117a 0x14ca410c8610955 0xa5414048298a92 0x22762a48564909f) (w 0x22f605d8021037d 0x6fa491c0f11289 0x11244ec49458176 0x256e1c384b1095a))) (q (q (w 0x29440f281c70435 0x2944029895d91c6 0x265e51b83f892fb 0x270a44ac0f11129) (w 0x6ec1224999841e 0x9840d949c3837a 0xdd402b8a5093af 0x5f24f0c3f907ee)) (q (w 0xbec1404a3581e6 0x5e251bc2ed05de 0x256c1fb4a3b81e2 0xf74264495b87f6) (w 0x108251fc5d70baa 0x139c4684a4987ae 0x1a2433d4345868a 0x19ee148891489cf)))) (q (q (q (w 0x5fa48ac43f0961 0x12b2527c131017a 0x19b6336843f0892 0x10fa52dc92f0a69) (w 0xdc44934a5f8892 0x12ec225882086e3 0x81c282444b86a2 0x249e26c85329043)) (q (w 0x16602c805b11a1 0x1b32530c36507d5 0xdec0164a63880a 0x2996204856686f7) (w 0x222640988890ef5 0x1c922b0c4050ac1 0x127a533c329064a 0x29a625a8995932a))) (q (q (w 0x1fdc00580070c5d 0x1524259890a8c5f 0x964129800694d7 0x964129869a94db) (w 0x2c003885094df 0xc7c4284a718f3e 0x3ac041817c94e7 0x29ce539885c94eb)) (q (w 0x29de3cd831f0f05 0x21da426c84d0e49 0xc943374a798262 0x127c34983e88cdf) (w 0x6f40dd823e8d27 0x1cc253dc00b000e 0x83c005824100fa 0x1cc40d28a7494fb)))))) (q (q (q (q (q (w 0x50453d4a7f800e 0x6541938a7f14fa 0x1cc40d288788283 0x6541938141001a) (w 0x29f623b897e8283 0x90411f804d1311 0x25fa53fc2091313 0x141453f4a818856)) (q (w 0x29fe10482ed0412 0xb1c160814105fa 0x694533851c8283 0xbf4192875a8a3b) (w 0x50428e833b0926 0x1de20a0c2c70582 0x1b0a28ec3270646 0x50428e884d034a))) (q (q (w 0x1b0c18f87468d87 0x50428e884d034a 0x1aec129875c8283 0x29a2361c31f0642) (w 0x94c2ce4747874e 0x2a0e0a086c310da 0x1752340ca670d01 0x141417482810b16)) (q (w 0x2a163ad82210456 0x1e2a543c4b30bb1 0x1a4c1ce83a70a86 0x1dfc204832500d6) (w 0x1e0c0758a8711e2 0xbb408a8137071e 0x269c132878d0d8e 0xc9435d82210456)))) (q (q (q (w 0x21b45418681150a 0x50419a832f0d86 0xbb20a0c2c70582 0x147442646bb8266) (w 0x21b628289888d87 0xbb24d3c00d14f5 0x29fc4d3486d90da 0xc743054a7b8e62)) (q (w 0x1124220431d905a 0x2c30f460b894a 0xfa2416c731000e 0x344164a7f9046) (w 0x114c2d3482d8e62 0x16f2541c5d90baa 0x343a548819102 0x8241078007150b))) (q (q (w 0x2c5424a898f6a 0x2622542c7b5000e 0x50418e4a8b84ae 0x2a3e041874a951b) (w 0x2a46074812f02fd 0x2a4e1d3840714d1 0x6f2547c07d151d 0x2a4c3d64a958106)) (q (w 0x1c2c36587b11472 0x6740d18115026e 0x14bc53a817f0302 0x2a5e07580830006) (w 0x16fa54cc11f1525 0x6445494a9b8d5e 0x4bc099874a953b 0xa3c14b8948953f))))) (q (q (q (q (w 0x25263bd82cf063e 0x2a860fa828f059d 0x78c18f8a9f0f25 0x12c2551c8890ef6) (w 0xe9c4ce4aa58186 0xd943d74aa7880e 0x16bc2d88aa98f6e 0x247417687929557)) (q (w 0x1dec542831f0416 0x2ab60a082c50596 0x2abe3c9831f0ef5 0x5041228ab18422) (w 0x2ac60a08ab09567 0x7d40a08aad1291 0x167c1404aad9566 0x2ade1748ab58baa))) (q (q (w 0xb1454283090456 0x2aee14b82e89573 0x4bc55c8aa1059e 0x1dec18f8793155a) (w 0x2ac41208141151a 0x8fa550cab303ea 0x2ac60fd8aad83ea 0x141414b8309150a)) (q (w 0x1dec18f87930422 0x5045468aa1151e 0x268a550c1411112 0x19e427e4ab38346) (w 0x29f62158a7c9573 0x2af60318aa71115 0x2a5c3d683770f5d 0x45454f8a9314fa)))) (q (q (q (w 0xb1414b82eb0f7e 0x222455087b9051e 0x6043bd831f0f26 0x1c2c25a81a30d96) (w 0x2afe0a08a8d033a 0x91412181fb1511 0x2b0e14082e89583 0x2a24562c3091389)) (q (w 0x2b1e56081f5150a 0x1b2c25a8abd157e 0x6040ce81a30e16 0x222455087b9151a) (w 0x1ef43bd831f0f26 0x20c43a4abf8282 0x2b263bd831f1112 0xb144a48a75153d))) (q (q (w 0x1e4c4448a8d0392 0x2afc0a0877b063e 0x2b2c5648ac69597 0x1e4c4448a8d157e) (w 0x2afe0a0877b063e 0x1c2c0c884b51579 0x20cc36582eb107a 0x20c03e8077153e)) (q (w 0x1dec18f87931112 0x167c50a82409593 0x2a141678a890612 0x2a5a560cac103ea) (w 0x112421e4a978056 0x136c1e18942887b 0x175c2ea87ad07ba 0x2acc0c086cb1526))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c54b824302fa 0x45454f812701d6 0xa5c1748949041e 0x734147829b058a) (w 0x2afc5648ac10392 0x2a843dc8a8d0f62 0x1dec18f87931112 0x2a3c56049498282)) (q (w 0x31254bc28f04fa 0x21d4074843b0216 0xa5c5608083151e 0x4dc4448a9705d6) (w 0xc7c3c98a8d1292 0x1eda54bc1410ef6 0xfac1ae83650a1e 0x11dc2698665112e))) (q (q (w 0x31420384390f5e 0x1efc0c0810b05be 0x21d407486cb047e 0x7ec165820303ea) (w 0x20c54780771116 0xc245638a8500c6 0x252409b8889052e 0x1dec18f8793151a)) (q (w 0x5045508a970866 0x30c4608ac68217 0xbac107828f0502 0x4dc54b810b05da) (w 0x1dec18f87931292 0x2a840a08a8d1112 0x21d649885a68217 0x2a9a498c837044e)))) (q (q (q (w 0x155c2a04949896a 0x20c0bf4a978416 0x82448e82ec9543 0x23bc1238490957f) (w 0x206c1cb832d032a 0xbb44f988cd05e2 0x1e2c33882110c42 0x125c25a8abd09a2)) (q (w 0xc5c3bc81410562 0x2242f4807d0f0e 0x2a3440980831092 0x206e08583190636) (w 0x6543c482030a1d 0x82411d83650866 0x10e417787810422 0xe7425889ef0186))) (q (q (w 0x18c1f583e906ba 0xb2c0ca49ef919a 0x10e417788630412 0x134c25984ab0186) (w 0x27bc44b866509a2 0x212440d8783119a 0x222c2f487070d8e 0x6040ce81a30106)) (q (w 0x2a340a0817902fe 0xc643bc88130636 0x5ea165c10b062e 0x3ac07481071092) (w 0xc6418d8a8d0596 0xa3c55d41078216 0x218c211897e8597 0x65414d82c512ee))))) (q (q (q (q (w 0xde41bb824303f6 0x2a4c3bf8a390056 0x84417282090f16 0x6040418133022a) (w 0x12d40758ab30d8e 0x1c1c1c7881314ea 0x1de409b8783024e 0xc640838a8d062e)) (q (w 0xb2c3bc42c58216 0xb140858319062e 0x7ec0fa823c8637 0xbc42a48ab69037) (w 0x18842f5832d0aca 0x103426886710cd6 0xb3c545878d04a2 0xb1418d881b032a))) (q (q (w 0x2acc0c086c7096a 0x20c3c1870714ea 0x4dc097812701d6 0xac44098779071e) (w 0xc6418b8a8d0282 0x1f42083c1070216 0x1e6a085c407081a 0x1e5c36487091526)) (q (w 0x4cc09a81418f46 0x4c40a04251822a 0x220a0a0c115025e 0x1d3431888511526) (w 0x9440a0800f0c6a 0x27442b34141822a 0x109428b862484a3 0x127427f85010856)))) (q (q (q (w 0x18e431d86590cfa 0xd9434983eb073e 0x257c53184d2858b 0x92e1258a18859f) (w 0xc6e382818f0dcd 0x1b7a312c47d148d 0x1dc2409c71f08fa 0x189437348839526)) (q (w 0x18963bb87690e0a 0x192a4e8c40912f5 0x10344bd464b880e 0x1dcc531c19713df) (w 0x1ddc37386c50ede 0x2abe4178aae956f 0x29ca2f8c5f10cc9 0x65255dc08300fa))) (q (q (w 0x1c22538ca71063e 0xc7c3cf4abd896a 0x19c2560c00d032a 0x20ac1cf895392a6) (w 0x1dfc204847d14d2 0x1e143be81e5127e 0x1e3406a87910e82 0x91438386c70316)) (q (w 0x90453b826104be 0x14c09a80551036 0x45450e8a73007e 0x5f40bd80f101e6) (w 0x41c3748aaf0562 0xc7c190875d0b5a 0x20ae44b83e8807f 0x1e2c2b383a714fd)))))) (q (q (q (q (q (w 0x1e2427183970a26 0x10242d980630f0e 0x91c13082390f1a 0x1e4455782970676) (w 0x211c03e80890b5a 0x20c424889514ee 0x1d7401f80770d8e 0x1e2244ac31f0642)) (q (w 0x29fe18f85b313a2 0x1e32563c5510ae5 0xc7c10d8ac714fe 0xb4c12c8203155a) (w 0x287c383818b112a 0x211c07886c702f2 0x20c424807700fa 0xb5455782b1007e))) (q (q (w 0x16b43c881070dd2 0xfe18f83210eba 0x22563c489ef0f19 0x79250fc0830481) (w 0x8fc0fa8a7f8b66 0xfc5578335143e 0x287e18f83210eba 0x2b1c2a489270f15)) (q (w 0x203c2e085110ae6 0x249e3328669116e 0x90c3bf838b14b9 0xff42f484070aee) (w 0x249c269438b8eba 0x1e244f7878d0716 0x287c10385b31186 0xcd40d386c708fa)))) (q (q (q (w 0x1ba43c8803f0302 0x41c158831f0642 0xfe2d68aaf08b2 0x8fc04181f503c9) (w 0x1444563438b8482 0x134c334880f0b82 0x1f43cb821b080e 0x287e23e866f0112)) (q (w 0x22bc00185510435 0x287c12181f503ca 0x1e844f787a50716 0x1e7c16a82b10b66) (w 0x16b43d487790cde 0xe2e083803f0dd6 0x1e944f785b30f41 0x2abc158838b04c2))) (q (q (w 0x16b43d487790cde 0xe2e083803f0dd6 0xfa250fc3a707cd 0x48c51d4aad874e) (w 0x1bac0cb838a9593 0x9021c5c03f020e 0x3c4079885100a6 0x97c03b817d02f6)) (q (w 0x19bc1c586c9034e 0xfe557803f0ef2 0x2a7c12f81bd0481 0x4cc1c7800f0632) (w 0x5f40bd80f101e6 0x4bc51d438b807e 0x1dc03e800e8cdf 0x19bc1c58a3b8106))))) (q (q (q (q (w 0x69c3a5438b807e 0x2b2e42e800f0632 0xb34147829705cd 0x83c40d8241066a) (w 0x41c079816d1596 0x2b3651d838b007e 0xb42567c4050e8d 0x2b4608382d18b5a)) (q (w 0x1b3433283a71419 0xac23e8a39099e 0x1b5c2d682430dba 0x12d409981150422) (w 0x4dc36881270d7e 0xcd40d386bd0482 0x6040838acb15a2 0x2b340bf81330716))) (q (q (w 0x14da506c03f1476 0xe9c26789d593aa 0x22fc3684acb896a 0x30c23e84d91596) (w 0x232c17586dd0daa 0x84436b85ad0b66 0xcc435f82ed040e 0x1b1c18c86cb0342)) (q (w 0x22403b86bd0d9a 0x2409780f102fe 0x41c1c58181141a 0x2a821c5c03f08b2) (w 0x230449146d581e6 0x4dc36a81bd0872 0xb42460c211041e 0x1f4a465c2eb0662)))) (q (q (q (w 0x28363f7871d1292 0x22dc3f688bb0a65 0x1bcc3f8866513de 0x41c1588aa709a2) (w 0x20d423848bb880e 0x11f432585d706ba 0x12cc2d686f30fe2 0x14dc31f83e89597)) (q (w 0x101c45d8acb074e 0x20a231fc5ad020e 0x1f443328573116e 0x11f44f784b5099e) (w 0x23a437784870e1e 0x116408382b10c7e 0x18c50684d900c6 0x1f344a48716890f))) (q (q (w 0x16cc03184870fd2 0x225c1a083e8890f 0x19942cc836106d2 0x11f426984d50c96) (w 0x20043f58407096a 0x1c643fc88030dee 0x1d5c3f987cf0f16 0x16cc1698203090e)) (q (w 0x8bc0b181070b5a 0x230410882070716 0x2240318181007e 0x232c16f88330472) (w 0x5fc0538107119a 0x83c36a81bd01e2 0x27bc3ff4369807e 0x121e3fc88030dee))))))) (q (q (q (q (q (q (w 0x18fe3dc83190f15 0x6ca3ffc9650cb9 0x23c08382eb0662 0x6f41b480c30716) (w 0xda601f820f0daa 0xe2c04781070365 0x232e54987149177 0x259616182c9000d)) (q (w 0x1fb44b289ef0fe1 0xac43f386f30fd2 0x25944f787d4941b 0x1f2c37787cd0fa2) (w 0x19e42804acb8562 0x1344523857b0cca 0x101c25a847d09aa 0x1fac3fc88011006))) (q (q (w 0x2b363e787190dee 0x101c54988131309 0x139c2804ad3874e 0x22bc26c85490a66) (w 0x41c3f48a0d0fde 0x2b562a485f089cf 0x12d445784d9099e 0x1f3456587d308fa)) (q (w 0x23a4377870f8e1e 0x41c56684e715a6 0x1bbc38787c889cf 0x127a387c10711d2) (w 0x170232fc65f05ee 0x136427b86fb08fa 0x1c5a474c1070562 0x14dc3fe88e91526)))) (q (q (q (w 0xe9c32f86b30d1e 0x197e2d985b108b2 0x22bc26c8ad509a5 0x1fbc3f8840708fa) (w 0x197c37987e9141a 0x16c422c81070e1e 0x25fa32fc5b30b5a 0x11f41b08a690862)) (q (w 0x20044018407096a 0x1c6437b87eb0ff2 0x197c3ab87f30f9e 0x16b42d88011020e) (w 0x2a4c3bf44318b66 0x139c38387830f16 0x28e40e8829b0862 0x7540fa802b05a6))) (q (q (w 0x16c42d685b30486 0x81c1c58459020e 0x23041088209041e 0x22ec19a81bd007e) (w 0x4540b7812f05c6 0x60401f820f06d2 0xda40d082d086d3 0xc644244369820e)) (q (w 0x10c61178083151e 0x5f40bd80f31119 0x2a52273c66f0862 0x6f232fc20f0cde) (w 0x19bc32f817d01e6 0xda601f820f06d2 0x904197894505d1 0x5f40bd80f30266))))) (q (q (q (q (w 0x50232fc03f06d2 0x49c318818b072e 0xe2c04782d7026e 0x41c37281c106d2) (w 0x197c03e80830112 0xda4308803f0cde 0x23e01f84e7007e 0x10c440d82cb0599)) (q (w 0xb36083803f06d2 0xcc4120816f05d9 0xda404782cd066a 0xcc428242cd807e) (w 0xb3401f8369011e 0x24ca047c10705a2 0xb241618195064a 0x1d944418704859b))) (q (q (w 0xbaa168c6c50ed2 0x2340bf43698502 0x24841f6408d928a 0xda646683688717) (w 0x197e3b483250f05 0x1c3e39f832510b9 0x4cc38bc5b106d1 0xcc4047803f0e1e)) (q (w 0x22543c8475795a2 0x2adc19286c70dd2 0x16cc10c8203158e 0x233417682d505a6) (w 0x4bc00481070562 0x16b4047803f0eae 0xcc40d383350302 0x2a4c36e475795a2)))) (q (q (q (w 0x1b763ea871f1006 0x15441ce88c705a1 0x165c32b85d5093e 0x12d42678a9b0cca) (w 0x1c143bb8ab708fa 0xb4608382b10dce 0x249c10382cb1585 0x12d44f784cf0f1a)) (q (w 0x1e443c482bb1186 0xc9436386e90e0e 0xda408a816f05a2 0xac42d885b30cbe) (w 0x16b40478459020e 0x69c19a81a10302 0x1d5c0028ad10662 0x4dc38b42d1807e))) (q (q (w 0xcc43ab800505a2 0xbb2168cad1007e 0x1c5e099817b009e 0x17542d8829b10e9) (w 0x88410c826f0aa2 0xb2c169475783f6 0x3cc0be80710eae 0xcec0fd87170e1e)) (q (w 0x2b4404781070602 0xfc168866f0b5a 0xb4618d8624807f 0x18963ba83250f1d) (w 0x1c3e211842b0b2a 0x1d5e3c683250ee5 0x1d9e3c083250ecd 0x1d9c38785390ba9)))))) (q (q (q (q (q (w 0xd02168c2d10cbe 0x196427d849f0a2e 0x1184328864d0cfe 0xfec3c4877f06ca) (w 0x14e429e878f09be 0x10ac212842d09ae 0x11ec17b89290e1e 0x1e143a086e90f22)) (q (w 0x1d9c10c82d1064a 0x49c08a88d701aa 0x4409b865f02e6 0xba405c80f70052) (w 0xa3c14d82c3119a 0xfc0838889039a 0x5ec45e82e682e7 0x5ec45e82ea85a3))) (q (q (w 0x1d6c2cf8a1489bf 0x41c19d81fb05a6 0x8843ad44fb9112 0xba4387c33b03f6) (w 0x137c05c84fb0502 0x5cc01f88d71112 0x167c2ea44fb820e 0xba405c8ab48f9f)) (q (w 0x654110822b05a2 0xc9419d81fb05a6 0x235c444817309f6 0x1f3a0b9c03f020e) (w 0xbb444482cd044e 0x13ee4db876485a3 0x14ec1fe83fb12e2 0x2adc34c896f0aee)))) (q (q (q (w 0x1a6610181070562 0xfec4b883650efd 0x25bc2bb853b07fa 0x218c3c489ef0f1a) (w 0xc9437486c70f22 0x86410185af0d32 0xa416882d505a6 0xbb405d80f706d2)) (q (w 0x3543b382b105d6 0x233444483350302 0x281234cc10711ae 0x1dd423c864f8c9e) (w 0x5b434c47e98dce 0x22240b981a702e2 0x171441b4173807e 0xee448082190d33))) (q (q (w 0xda40278005011a 0x12c4225817f05d6 0x1fa432f813713b6 0x37c3b68173034e) (w 0x199442a862d0846 0x1d9c23c8181099e 0xc943738889007e 0x13ac54d47e9820e)) (q (w 0xb4431587770d4e 0x18b424b813704ea 0x32c064866510aa 0x19c42fd8101019a) (w 0x1d9c06f8479099e 0x1c140c082b1007e 0xc9437388890342 0xb463f48579020e))))) (q (q (q (q (w 0x5fc03a872309f5 0x199442a846102e6 0x37c23c8181099e 0x1d9c08383250dce) (w 0x1d92275c7e9007e 0x127c1ce834107f6 0x1dac275811502de 0x33406486570e7a)) (q (w 0xd40d087050202 0x19c42fd81030062 0xd740d386c50562 0x133c332885508c2) (w 0x37c44484790302 0x1d9c08383250dce 0xb46168865f007e 0x13ae2c780c31249))) (q (q (w 0x4dc25585d705d6 0xb4425984b50cbe 0x22240d083250e0a 0x13ac2eb42d1807e) (w 0x197c09b86430956 0x13ae3ae84b3096a 0x13ee1b285af0f11 0x2174042877f0c96)) (q (w 0x69c363858f86d2 0xb4437484790302 0xbb402780631112 0x5fc083803f0ece) (w 0x13643c4462b82e6 0xb5429b85ab0c87 0xee41ce82190f16 0x30c046878f0962)))) (q (q (q (w 0x69c315800500ea 0x13ac2678665116e 0x11e40c081a10e0e 0xbac44482d10dd2) (w 0x1d9c176804f040e 0x5cc0bf8107007e 0x16ac16a82188c57 0x1df43c480ab0a5e)) (q (w 0x1ba423c83e30e82 0xb343c846a7820e 0x13dc3c585c1041a 0x281c2c286a709b2) (w 0x1d4046878f0856 0x21540d382b1000a 0x19a440786650d42 0x68438384eb099e))) (q (q (w 0xb4437484790302 0x13c17582731112 0x41c01f876705da 0x18ac32f817302fe) (w 0xbb4031804f0b1e 0x69c363818102fe 0x5cc16886e908f2 0xfc44481070ece)) (q (w 0x127401a8342841b 0x18e42fa8659012e 0xfac1d4839f0c82 0x1e3454384090d26) (w 0x1e143a082670456 0xe12168c18b048e 0xd428b83eb112e 0x1ffc24f43858806)))))))) (q (q (q (q (q (q (q (w 0xd0c44f845c89d7 0xe1427583a9073e 0xa6c3c882f708f6 0xd94168800712ca) (w 0x1d043c381070dd2 0xb460fd80110f0a 0x259416182211585 0x774306868289d7)) (q (w 0x8d42e081ed0a42 0x198432d85ef101e 0x294c2af849d06be 0x11ec13782f7040e) (w 0x1e4416a829b0596 0x1e3c21584eb05a6 0x222416887890b5e 0x1ba401f87670562))) (q (q (w 0x4543c3875d020e 0x1c1c1c78011025e 0x1a0409b8783024e 0x1dfc36381fb048e) (w 0x5f4478806300e2 0xe3c44481730676 0xf6c03040718d02 0x1c2052c09f014a)) (q (w 0x5ca038c8890602 0x1c40bc81738602 0xcea038c6811112 0x5cc47841dd8602) (w 0x127c1c183410eca 0x215432b810308c2 0x109433886650bf6 0xc6c49484cf085a)))) (q (q (q (w 0x1dac158888908f2 0x41c37380df0e7a 0x49c08a803f0ece 0x1cfc00889130cbe) (w 0x4bc03883250266 0x197c38284b50d02 0xc943408913024e 0x1c3c308417380e2)) (q (w 0xc9444488cd0602 0x137a038c17300e2 0xc0444441738e2e 0xb4603586c683db) (w 0xbde36283250d8d 0x222403881ed0671 0xcec171823c80e3 0xc6e17d833883db))) (q (q (w 0xe0e1d4839f0685 0x8441edc3dd0ab9 0xb2c26fc5d70baa 0x29b4290c29b09d7) (w 0x7b419c826104a6 0x1bb437a80270602 0x20c0bd8a7502fa 0xcf20f6c0710632)) (q (w 0x29a22c7c33910d2 0x18ae1d38a931462 0x1c40f68a750dd1 0x1ba4546858e83db) (w 0x1c411782d70c83 0x29b2330c1ed063a 0x2a3419e87310636 0xc7433083270dc2))))) (q (q (q (q (w 0xc720f6c07103da 0x20b2330ca8d067a 0x198412c82530636 0xc7403886e1151a) (w 0xc6c19386408637 0x1c411782d7063a 0x190603e87428637 0x1c4320838f02f5)) (q (w 0xc6c0f686e905ae 0x1986099817a8c83 0x1a0e330887d0e95 0x1a0c09780e902e9) (w 0x8e43084683820e 0x21f42184693867a 0x1a0c43c8071020e 0x1a9e0c88aa68d07))) (q (q (w 0x21ea37ac1911291 0x25140bc470f825e 0x1f4372812f0e1e 0xc6434186ed00e2) (w 0x1c3e0f6831b0c82 0x21ea38bc1f50485 0x5d609781750176 0xc6434186610dc9)) (q (w 0x1c3c0f6831b0c82 0x1a0c376870f02ea 0x7b418d86410632 0x2174193861e82eb) (w 0x20b4193819483db 0x56c1ef805e8637 0x10c40bd415982b2 0x187e093807107bf)))) (q (q (q (w 0x190619d823905d9 0x49c30f82ff02f6 0x8441cb461f80e2 0x3dc04786928cc3) (w 0x3ec038808302f2 0x652047c17b02ea 0x1c2a341ca850632 0xf7a349c7070632)) (q (w 0x1dfa047c071011e 0x4cc51c82430c56 0x18fc014877b031a 0x1e0c0be8027104a) (w 0xe3c0ba8115026e 0x2aac3de418d80e2 0x214c23c8461140a 0x4540ba849f0cb6))) (q (q (w 0x28e43d684b5074e 0x14bc099817d0052 0x4dc3d8817501be 0x63418c84e70f5e) (w 0x9c0be43df80e2 0xf7c31f84e7904a 0x1a4c0c683190e96 0x4cc30f80710862)) (q (w 0xb2c19c418d811e 0x8442a343df85f6 0xf7e1ef8a6c8c57 0x270a273c08309cd) (w 0x139c0e083970e46 0x8f20e0c22f0422 0x200211ec08307be 0x12d453e84870b5e)))))) (q (q (q (q (q (w 0x16bc4bb43979006 0xac44b2839687bf 0x1f743fa80fb0672 0x98436b81750316) (w 0x824171824304be 0x5f40798027047a 0x18d43fa87eb0106 0x187c03881c10e32)) (q (w 0x23c09b8133022a 0x63c54941c1831a 0x1641f28094872f 0x118422f85350152) (w 0x215445b81010066 0x1a7c34a85f50bf6 0x102423d89d30aca 0x1fc43eb87c90316))) (q (q (w 0x1f0c3f286d10fda 0x2862243c7130ea2 0x1b72273c9d3048e 0xe5c3e8463588fa) (w 0x18d4273469f8e36 0x97c2978175032e 0x9840ba869f00e2 0x63c56744e780e2)) (q (w 0x139c35f86cd0db2 0x28e411e8207090e 0x5f406a8029004e 0x4cc08a861f02ea) (w 0x704297808f026e 0x97c12380830022 0xfc158828504c2 0xce414d825312ca)))) (q (q (q (w 0x1c40c68a6d05f6 0x121e06f8970847b 0x108446589430f95 0x62c369835706a6) (w 0x1c5436987e70786 0x97c130823d06ae 0x4cc08a861f02ea 0x14bc0c6808f026e)) (q (w 0xcea11ec0710382 0x8f44c484e785c6 0x8f6038818d011e 0x62c4e180890281) (w 0x1c416b825f001e 0x704297818d02ea 0x4cc11e861f0c62 0xe5c3a64635811e))) (q (q (w 0x1d4c08a80891476 0x9021cbc133026e 0x18c431a839709ce 0x4cc0c681c1047a) (w 0x5d4038861f011e 0x1e0c18c87b0811f 0x23c097817a82eb 0x1b1c18c86ca831b)) (q (w 0x23c097883e8383 0xe5e25a8692847b 0x139e004890f117d 0x139c0ba83970d4d) (w 0x4bc17782110c7e 0x222c0448063011e 0x1c40c680770382 0x5e20bac23d0d26))))) (q (q (q (q (w 0x23c09781750176 0x1c4180864082eb 0x5d40c6808f025e 0x1e341938736811f) (w 0x636164833c82eb 0x70604781dd0639 0x165410885af09c1 0x8f603a80c10a0a)) (q (w 0xe5e2ea83db0bad 0xb5c2c743db8536 0x23c18e8071045e 0x98427544e7864e) (w 0x139c14d81cd00e2 0xcec047831d05f6 0x139e047831d05f6 0x70412982590635))) (q (q (w 0x23c18e807109ce 0xbec29083388383 0x10f6252843c89cf 0xc6a252c5950b62) (w 0x94c130825909ce 0x1c6047831d00e2 0x20b4275c1df1495 0x1486104820f037a)) (q (w 0x8fc039806f0375 0x772290c5210482 0x1c6047831d00e2 0x23e01080270485) (w 0x77612e82571059 0x107a2c7c45313b1 0x206220ec41d069e 0x106a20fc72d08ee)))) (q (q (q (w 0x1014268461f86aa 0x90c027821a8c6b 0x7d40e38ab10c7f 0x144c2b1464183f6) (w 0x117430983e68ac7 0x1a4e1858a428c27 0x2b614380ad036d 0x17620dbc301066d)) (q (w 0x229a143c5d50b1e 0x156c4d9825704ce 0xc4c42d87268b1f 0x1cc42c782870612) (w 0xc142ea458f8ab6 0xcdc18e469f8b4a 0x1a9e18285770b8e 0x172436bc2c30639))) (q (q (w 0x1b7639885690912 0x1cbc1fa89a10e55 0xce44da81af0986 0x12141ad83190e52) (w 0x1b5c2e48473089a 0x1c9439687390e66 0x1cc42d685a90b56 0x1b74353856b0b4a)) (q (w 0xf742a485510e6a 0x169440483050d3e 0x7760ee868087eb 0xc74353c2c9036d) (w 0x21341fa882d03ba 0xfd62a885d483bb 0x86236bc417035d 0xba417580530d0e))))))) (q (q (q (q (q (w 0x1a02343c5d50aa2 0x1cba36ec28f1126 0x14d4430872b074e 0x6bc45b8419082e) (w 0xcec26581530cca 0x1b961d3849e8a6b 0x1a1c13083fd0a69 0x14c10c847d063a)) (q (w 0x1cc417482eb040e 0x12cc37081dd0e76 0x154439a85490bae 0x12aa0eec3050baa) (w 0x11ec35b4535825a 0x163e2c785748d0f 0x282a35bc3b907ed 0x41c087470f8856))) (q (q (w 0x1ea423d86ea821f 0x1cc615d86e88e37 0x1cfe3c8847b0dd1 0x14b23a1c31f0e61) (w 0x11e437e43918722 0x11f4378452d88ee 0x4c409a81ba8dfb 0x14b437e87e28ea3)) (q (w 0x94c18983368ea7 0x1b0420682508f87 0xcdc39b824704be 0x13c11f42519126) (w 0x288c48280388e6f 0xa7414f810f0226 0x29d40838473032a 0xcf412c825304be)))) (q (q (q (w 0x1d7455781a50672 0x41c18f832105ae 0xc8c426410f8e86 0x2782087c2d7021e) (w 0x1cdc12141138102 0xb24161882c853b 0x7fc0fc8242853f 0xd3c1e1880a8e6f)) (q (w 0x9041878a3c8e87 0x77c48d821b000e 0xff44ca47c991c6 0x2244a783f9073a) (w 0x1f9603e88aa8fbb 0x5fa3f3c36512e1 0x4bc0dd47e98266 0x25123f4c7e902fe))) (q (q (w 0x1fae17582ed041e 0x1fce3c083190f5d 0x6523fac92f0ac9 0x1e0a3fcc26504d2) (w 0x3ac42e47fd90c2 0xd54247481b81d2 0x20b646b83c3069e 0x138a41fc4ed1135)) (q (w 0x8ac26d44e389da 0x7060e0851c89b7 0xf52276c0c10c15 0x222c18e404b8096) (w 0x42618c810887ab 0x113a17cc1a905f1 0x11dc37e444f8056 0x182e006869a8a3b))))) (q (q (q (w 0x222234dc0eb1565 0x2aec36144318862 0x21365608a708dfb 0x44a0dcc1b90689) (w 0xd6422541138006 0xd660e684e6868b 0x1aaa225c1911531 0xd841c244e789d2)) (q (w 0x3d400280f8870b 0x3e6218831c81eb 0x266211ec27d0479 0xa4436e44318012) (w 0x1aae0448a3889d3 0x15721c2c47f0709 0x6b407a447f844e 0x1ac1f540f5834e))) (q (q (w 0x22c20d6c365080e 0x83c30581ed03be 0xc7434082ed157e 0x142c2c888ee8dbb) (w 0x21a616a89de90b7 0xf0a153c58b054d 0x39a43ec055094e 0x41a185f7070a)) (q (w 0xe9c24c82c5002a 0x4c43c183a9073e 0x1d043be8323022a 0x1184053831f0f0a) (w 0xfac31d885308ba 0xc10f06ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1773120242777694370751253092860736999579066382),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,8296332496021207130562548075782162),(13,113809184702497),(25,693282995252667918627511648273),(31,14429921439),(34,827043686533867342118183862342),(37,111611974123661),(44,16616688715103144019930474951534026758),(56,1532064),(58,1094478076094660755),(60,15502876726),(70,510085402036187522577743298694),(71,96768768532615),(82,435806883542358030672054009992),(85,156547503123609431374476603121202731696160),(86,1378133375638200343),(87,3813882065134267505692918882532686877061300258),(122,963876433935130769),(124,12886098063),(131,1515673),(132,1777729),(133,131955220422673),(134,136354006220952),(135,729147),(137,968388282986913931),(159,981886983952629915),(160,4746593926611233867846538387472416),(170,869295895300276381),(172,465517444485211665817465389194),(174,8117436675131752792204),(185,6936818032816711483543),(186,16107421808),(187,5903674262249538740366),(198,1121502421899878560),(202,98967590600758),(214,12322888959833657434129),(218,14905428604010761609222),(219,106115422945456),(220,29922832695026112912244742),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,1310751),(225,14905419600110310195234),(226,92918531571846),(233,194620672491619),(236,10846928735012546469894),(237,12027736546106405347334),(238,40546342506615116365144808078355660830),(242,126455112851590),(243,126455515504774),(246,86871217619078),(251,109962371203209),(262,56826413437432737964482714),(267,1053944579064430763),(268,1053937981860438154),(269,1053944578930204810),(286,9003105586046356021395),(293,4169450597799780679697),(296,3914970574576588469129843851919390),(314,12470512453668838203410),(315,11289920815357093109778),(319,133053390684339),(320,133052988022930),(321,133053390676114),(323,1062974870412394684),(334,96768768655499),(335,9187347845151808798750),(339,136355885252787),(345,1116976274834137143),(346,990912328639144095),(349,5973131289),(350,13872496541112807530521),(357,102816753819818),(358,1121502422503899308),(359,12987435648587183882272),(360,648561780674912271),(362,136351858401432),(379,11678122000),(380,106115020071065),(397,98967590600862),(398,1573022),(416,2028466290842674116885172300431366),(417,2028466291749516060052333485178886),(418,120410818969754),(422,14942313105852063088706),(428,8855306452925152616608),(436,8929070911222122234002),(437,194621209395299),(438,8412701704141342359691),(439,8523422704279586726087),(440,1085481323139809415),(445,4665484109443757495728421985124487),(449,2028466291749516073564784185065478),(453,27808651527896491276943374),(455,842260551895662646),(456,1117024664621293736),(458,869291496448458905),(459,1099010266178748588),(471,134156190711981),(472,120959232598133),(485,1504253408134668358),(486,128452353245149422426865676),(490,12886073422),(493,8855491101059899105452),(495,74962403921718345767469234),(506,134156593750204),(517,1657391190909722672),(520,1026937277300465809),(522,869298643206905910),(526,131955422773392),(527,529886093848652062887936000030),(536,1089973925906169995),(537,16242262243),(542,995413179554291858),(546,127243722573444371188432916),(549,3948013102774603718673),(551,13356040359),(563,7121294485150973870134),(564,109411608748178),(565,3481963),(566,8080642289266014240910),(567,128108541042822),(575,1080994218401956011),(576,1121521666105204940),(577,1026940026482163865),(578,1121521666105114777),(579,26599578125317124093378585),(580,125359158403281),(582,869295894964723857),(584,1040428282691272873),(585,869298644482064438),(594,73753441132047226266411154),(606,1026942225773822109),(608,916185044975410292786373419106),(610,134154714316957),(618,36574286102342783025283097),(621,130307833077937),(622,1058442130840871051),(623,73753330280427306270163115),(624,15705358563),(625,1859799),(626,136355885244595),(627,2454431560583041301546289728946210),(628,1085473625216540830),(629,792729753027223687),(630,133055739748507),(637,1094422543509020726),(642,103366643761299),(654,117657945710681),(655,851283140152090678),(656,463043982848657011876903919646),(657,13282196226605859799080),(661,1117020816129196200),(662,136349643120727),(666,990912328639144093),(681,1085496718383251629),(686,1080994218401956012),(688,4169450606598625550368),(689,13577348635934797389872),(696,1085496718115152076),(711,8892393589808697688094),(718,869297544836251801),(723,1117027414004367540),(733,1693481561117065304),(737,100951762942336303549202486),(749,14351864145614343323654),(750,8486466158039661658246),(751,14499438098204019736582),(752,14647012050793696149510),(753,14315123789751604543522),(754,14942159955973048975366),(755,15089733908562725388294),(756,716150961269555246),(757,3481969),(758,3394610785512663367712),(759,3547439),(760,1589830049271136298),(761,3481873),(762,3547409),(764,3350807),(765,3547417),(767,3547421),(768,3088671),(770,14499591230488700059682),(771,127243279833567804797796360),(772,126034796753829742013726740),(773,1026919683100868776),(774,3186983),(776,106115422830746),(777,26599578134329822517215302),(780,3547447),(782,3383611),(783,959381633421082768),(784,3547457),(785,3285319),(786,16241770610),(787,4464634540574997348384),(788,15052993570294320398402),(789,1058470170803527855),(790,1540278906819895321),(791,8929034874177625145458),(792,702641815480746012),(794,1585329197416046624),(795,164713781428663571529655473856521785851938),(798,3481935),(799,70729023428980979902275750),(800,1053944579802652841),(801,1035891143395270710),(803,1022601344229814078840305811543),(804,109412615340170),(805,3246982779828497948686),(807,34760011924706101771370518),(809,106114617548960),(811,3383643),(812,3416411),(815,14631157850),(816,71032730812578761746538634),(817,100949254004974105169363023),(822,599229175598864247485581377675),(823,968376734960574611),(825,3394597274164025098262),(828,3383655),(829,14765433011),(830,3449191),(831,3481959),(832,1425566),(833,105565197271208),(834,13318999627365622546498),(835,4464634531228745654297),(836,3416427),(838,1080943080842584118),(841,120409073991837),(844,136901614215339),(845,87421443252359),(847,136905036882101),(848,3383667),(849,3416435),(851,1121502422638133417),(852,8929215044004330766538),(853,70730204160225930347012234),(855,207264116572192),(856,1053937981860438171),(858,8633918497494601515146),(859,1058466322915647630),(860,7674777865008324853814),(861,846779545692659851),(865,1523870),(874,968370137823658119),(875,72845492303137862524829848),(878,4624854911611275860724989773889678),(882,12765628834750780792858),(890,3948013102772590354446),(894,102266326630543),(897,1094478076094881962),(903,34760011924705551143452694),(907,833262699832221838),(909,9150422813659485626426),(912,262474119589653374185372729350),(913,932332543839166510),(920,10201276470),(923,128104850071694),(927,1116976276444995638),(929,8634058125027780444298),(931,32342123342444148608442394),(933,864771402066083904),(934,927821796849270862),(935,963869287847886934),(936,986380138286637190),(937,136353804386393),(938,74962330031147164536209588),(939,16107552880),(940,1053937981860438159),(941,810743601982406702),(947,14362722390),(993,106115221545133),(996,38884543810855212644216180015862202503),(999,136905507045564),(1004,14315123807345938333762),(1006,512567024549294906675122405402),(1010,842269899086880907),(1011,31133086873890827477975062),(1012,6899834472126385078406),(1013,6936818041062713122950),(1017,14362869846),(1018,13577794533529928466480),(1020,869293696008462390),(1022,1026942224497852470),(1023,1562792506373488654),(1027,8053997654),(1028,136903963140277),(1029,113813011112078),(1030,846779546229465235),(1031,3449209),(1032,3088753),(1033,1116978479696125980),(1034,1585333595462172697),(1035,4464580484183181492249),(1036,4464634531778367258656),(1037,716156463526002742),(1038,13872496542763753201752),(1039,2028448957264014187371642338213922),(1040,103366643572779),(1041,3023183),(1042,1058448728514674830),(1043,1080983767806247005),(1044,1630433364417462314),(1045,1860030631871332366),(1046,70730204205270724592730263),(1047,1523777),(1048,106393515870362346353270864),(1049,1094477525801844870),(1050,1117027414004408500),(1051,16375980203),(1052,132506923581642),(1053,74961296747737513472761911),(1054,103914385440826),(1055,2040035),(1056,968380033428299918),(1057,932341340871843994),(1058,963850593868234838),(1059,716150961068228654),(1060,5866722219609307922478),(1061,3514721),(1062,102266662387880),(1063,134706416214162),(1064,837749804301860922),(1065,3449175),(1066,3383639),(1067,3088727),(1068,8043618171440365387911),(1069,15235178663),(1070,80273610948662),(1071,1035924132972388494),(1072,125359158419656),(1073,136353803870262),(1074,2892119),(1075,64684652643872754857623598),(1076,9150454358104169881752),(1077,932341891634380959),(1078,846779546095444138),(1079,990912325216264334),(1080,1876156),(1081,788217906391629963),(1082,9150688575525389566132),(1083,720663361889706131),(1084,842261101920067731),(1085,106115422896282),(1086,1053963822531436699),(1087,986391133402873998),(1088,36574286205938771480215602),(1090,788217356300238987),(1091,842269348257251467),(1092,1573038),(1095,1062978718233223343),(1096,932341340804694166),(1097,1085473625686343855),(1099,3383631),(1100,2892111),(1102,1657454962584191024),(1104,1085473625686253728),(1105,132504104575136),(1106,990912328639307915),(1108,8929278060856559296542),(1110,932347939015483531),(1111,74962293209726508034556072),(1113,132505715417264),(1114,131955691233424),(1115,3383659),(1116,120406858686539),(1119,8634062630277010899082),(1120,8080642281020750913695),(1121,7651115062),(1122,3039601),(1124,1544801199621603384),(1126,102816753819802),(1127,2028448957264014187361744988487686),(1128,2028404384168011861222355525255174),(1129,13872496542212319518776),(1130,1693419988129865753),(1131,117657945956491),(1132,869297544769151147),(1133,7895922620561037049995),(1134,936862532081139847),(1135,8080637788415165923467),(1136,1053944579265749130),(1137,8633913992245169733770),(1138,537330963343554408828233695367),(1139,1085492868750647503),(1141,1062978719844098255),(1142,87421510336535),(1143,16242229475),(1144,932333094467453063),(1145,129207784136843),(1146,1058466322848465038),(1147,8892393606303452627088),(1148,1657386792259018769),(1149,132506923581610),(1150,4219246330294658328979492876402824),(1151,1058448728581857422),(1153,1067482318330462352),(1155,16710811702),(1156,8053768246),(1157,129757137608891),(1158,986406529451376787),(1160,12322888955985366491143),(1161,120408201453623),(1162,73148092724476231900414098),(1163,990912328639144083),(1164,15839494325),(1165,120958024523918),(1166,103915594293390),(1167,96218677321870),(1169,986406526565638286),(1173,8412710713539755106449),(1174,13355960682153647882282),(1176,9150675035035935285419),(1178,1058466323049865370),(1179,1040455772025438313),(1180,134155184119995),(1181,9150449786876590481433),(1182,932336942758183047),(1183,1040449725315760270),(1184,13208386729563971436582),(1185,936862535503962271),(1186,98416425255046),(1187,127006478893120),(1188,32342123337914710256394254),(1189,13872496542762007986201),(1190,1058442130840731787),(1191,932356186829086879),(1192,106115020226720),(1193,3936217655110472940055403155513522409217073162),(1194,9150454358654194024600),(1195,720663361889640587),(1196,869297544030929050),(1197,8412701699742960402574),(1198,70730646787495460602986630),(1199,1585329197147226129),(1200,1589832797848731696),(1201,120410617782426),(1202,9187505475537685807239),(1203,8634067138824709456076),(1204,4746653365566915466453483746058440),(1205,986391685037965471),(1206,129207784521837),(1207,1085497268139204777),(1208,3247018814125625311254),(1209,1585329197415637009),(1210,104576031414278396255133725),(1211,74962403881183750097879218),(1212,134702725243050),(1213,36574175471417936736157721),(1214,70730646787495461475434630),(1215,3394610785512663023642),(1216,716156463458951310),(1217,986376289995956366),(1218,3246987288378746650656),(1219,106115221422237),(1220,792729753094414482),(1221,13872496536165005320217),(1222,8486466158589753508040),(1223,1085481872358973600),(1224,1085473625686343849),(1225,1067482319605629128),(1227,70730204160228680669446282),(1229,3394597274163891191830),(1230,3394561240968422752270),(1231,27808245686013319186735121),(1233,720663361621205127),(1234,990912328102273183),(1235,8412526042313250930856),(1236,1117025764334338260),(1237,1062978719844114637),(1238,125359158263965),(1239,1117025764334338265),(1240,106114684551325),(1241,132506990485680),(1244,7261830577983853547571568783458310),(1245,1067481768373346442),(1246,6457081089160231960592),(1247,986391685037965469),(1248,133053592002706),(1249,788210208669253766),(1250,1089974476467503274),(1251,103367400792108542938767439),(1252,70730278001249820706291850),(1253,599233709292125307270466224332),(1254,783709903885025303),(1255,3394610785512126152730),(1256,299615645461851234142976679953),(1258,1589829498911146026),(1259,72844311567401956903420048),(1261,986391685037899935),(1262,134156593365165),(1263,869297544769175725),(1265,8670996651920655474888),(1266,1589832798117167152),(1267,4169450600001018658848),(1268,936862535503929483),(1269,995415378108162204),(1270,106115422896298),(1272,1085497268072095913),(1273,1094477525197996179),(1274,1099006963617194122),(1275,73450877464594764394610826),(1276,202865801560096),(1277,1040445326933213319),(1278,120960038035644),(1279,118209177911342),(1280,1080994218402029740),(1281,4169432583401338306577),(1282,12618090910408166268950),(1283,12618090910408166268998),(1284,13577348635934461657136),(1285,27808651550416138681237526),(1287,136905036890293),(1288,264950301641537240492568870991),(1289,1089988771796639923),(1290,134153036505261),(1291,129754990059701),(1292,4169450597799847788561),(1293,725166954805166096),(1294,716158662817660982),(1295,12322906976431257542726),(1296,1116928445541433369),(1298,85765531115537),(1299,1058448728716075162),(1300,1058448728715903115),(1301,5940567715208625569808),(1302,716155363745538102),(1303,981843547941068854),(1305,986403780672577695),(1306,968361891486351495),(1307,8929093429219252453522),(1311,1098998170074448028),(1312,79170273665078),(1314,1085473624813813926),(1315,3357703783264471457818),(1316,1080985420631179408),(1317,792729752825897095),(1318,1058449279075868826),(1319,986404327542382734),(1320,1035924132972314758),(1322,120960977551507),(1323,70729023428980979902234762),(1324,1085463728604979342),(1325,13356433604645011144746),(1326,936862535235526815),(1327,1089992620221554834),(1328,12322888959833724805134),(1329,4464621029224211488785),(1330,13577312602188029493265),(1331,1294383),(1332,3357667750069405982746),(1333,106115422330973),(1334,8412584591307564245127),(1335,68915892971992665942253714),(1337,102264380407942),(1338,788217906391621767),(1339,14631256154),(1340,986376289995923603),(1341,465521978694990563564387024926),(1342,36574249208860685067616282),(1343,118208775643270),(1344,34760011924706101771370522),(1345,1117025764334076084),(1346,864790096045736000),(1348,58035339234529919429312576),(1349,8892118868581959295122),(1351,7084337941660231131200),(1352,842260551761551502),(1355,129207784300717),(1357,4464634533977927385120),(1358,3948013102772590428177),(1359,7084391984856363483200),(1360,788217356300238983),(1361,8523260545002160480320),(1362,986399381082292371),(1363,32342160285471891928522766),(1364,8486466149785069477952),(1365,1094480267869478976),(1366,12322906976431257542670),(1367,1573050),(1368,101716571013289),(1371,614090803521011477914552041518),(1372,1860043827621675046),(1374,837755298839748666),(1375,842269349196808334),(1378,1089973926241869994),(1379,132506923630768),(1380,968361891486474387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40bc84b11061 0x16a43c885b1073a 0x118406a88970cca 0x18ec429845d0846) (w 0x16bc3c4836507d6 0xc7c461810f0f1e 0x43c0c084d28003 0xce412c8466858b)) (q (w 0x1ba43838107067a 0x43c26981970322 0x1b1c0418aaf058a 0x1b0c190875d00ee) (w 0x26c2191c31f05ae 0x63c363870704be 0x10545124385832e 0xce412f82590d8e))) (q (q (w 0xe143748107067a 0x43c33282c509a6 0xb5c190875d155e 0xc3c19c4385863e) (w 0x964426839f820e 0xc7c190875d04a6 0x213220ac2d7155e 0x126612c8467861e)) (q (w 0x2abc190875d04a6 0xce22fbc31f05ae 0x28642a485f7142e 0x213420a86e9032e) (w 0x94c12c86c70f1a 0x43c123825f04c2 0xb5c190875d155e 0x247442645f7863e)))) (q (q (q (w 0xcec14b87171107 0x1d7455785f7067a 0x17de18f82d70642 0x174c53b839b10c1) (w 0x234c4b78341083a 0x16fc00085390b2e 0x19043c8810d0a1e 0xb240fa82010922)) (q (w 0x1e1c557810f0406 0x29c1f487850e82 0x41c158835d0d8e 0xd943c4836706be) (w 0xb5c361803f0f02 0x1d741c2889707d6 0x291a100c31f0642 0xc4c42645d38856))) (q (q (w 0xcec14b82010e2f 0x1bf40448aaf067a 0x211c031875d00ee 0x203c16b86c30642) (w 0xc7c2fb83230cd2 0x10410f88d08403 0x25c04a803103e2 0x15942b38285032e)) (q (w 0x10543c6884d0dd2 0x91c130825304b2 0x19ac2fa85eb0402 0xfa405386c70ce2) (w 0x211c37e80770646 0x1b0c55785f700c6 0x1df4190875d05ae 0x225c18f87850e82))))) (q (q (q (q (w 0x48c0ac41f1870a 0x33e004830d019e 0xd020acc37514a1 0xd9c1f54201884a) (w 0x146c4dc432380ce 0xdae1b585af0f12 0xd7c30786750c0e 0x8042ef85e5006a)) (q (w 0x127c21583a90f1e 0x112c25a811f12fe 0x1d043be810f0642 0x60433c86570f0a) (w 0x68438381a50dd2 0x1b1c19182c50cd2 0x1b0c55781f1034e 0xe1444b831f05ae))) (q (q (w 0x18c4764201814e 0x178a20ac64b12e2 0x5340a4821d0516 0xccc47b878c8bef) (w 0x166c0e185d50a9e 0x17dc16d85810b2e 0x1f6402e83cd0a92 0x1e3c3c884270066)) (q (w 0x16bc0e989630b56 0x1e143a0877d0a5e 0x69437481810d42 0x68438381a70d8e) (w 0x19c42ff85fb0cd6 0x1b0c55781f1058a 0x19d418f878905ae 0x43c1c2885508be)))) (q (q (q (w 0xb6c25984aa85b7 0x176c2f280d5117e 0x1941f28a4f02fe 0xf8c3a0877d00c6) (w 0x241c288970646 0x10541b2835f014e 0x1b1c1008a770262 0x60418f8aaf034e)) (q (w 0x43c16b86c303e2 0x42cc879085b7 0x12dc06686090b56 0x1b1c0d286e9021e) (w 0x199c0d08707034e 0x1b0c55781f1058a 0x225c1f4831f05ae 0xb642c24001870a))) (q (q (w 0x16bc07e878f029e 0xf141e481d30126 0x179433a87d90742 0x1e143a0877d0bb6) (w 0x69437481810d42 0x68438381a70d8e 0xb1433885ff0bea 0xb5c55786c303e2)) (q (w 0x225c1f4831f0f12 0x12cc0a4414f870a 0x10404980fd14aa 0x117c000814f008e) (w 0xb6c1f4839d1172 0x10541af83650f12 0x29c1008a770262 0x1ba40c08855021e)))))) (q (q (q (q (q (w 0x17d40d08707034a 0xc8c16286710bfe 0x2abc0f881a70d8e 0x225c18f82d70d86) (w 0xaf43c84001870a 0x1e3414285ab00b2 0x91c1308a6d0132 0x78c0168243005e)) (q (w 0x5fc3c4813514e6 0x35406b835d06ca 0x1e1c087845f08ba 0x21543c287410efa) (w 0x1c1c0d286e90302 0x203c33885f50342 0x1b1c19182c50cd2 0x225c55781f1034e))) (q (q (w 0x1d7400086fd070a 0xb5c361831f0642 0xbc1b9839a8083 0x16404c85d910c2) (w 0x4342a48511057a 0x16ac2b285670f22 0x29b43c6841d050a 0x90c12382610666)) (q (w 0xc843ae810f03c6 0x1e143a0877d0f0e 0x1b1c0d286e90302 0xc7c0d08707034e) (w 0x19ac2f586710bea 0x7c41628669101e 0xb5c3618459155e 0x93c2a8878c808f)))) (q (q (q (w 0x23bc2f180990a7e 0x15e414582f501fa 0xf2413a814d0292 0x14bc022834b0796) (w 0x69437481810f0a 0x68438381a70d8e 0xb1433885ff0bea 0xb5c55786c303e2)) (q (w 0x18cc1f3839d092e 0xe1444b80130c8a 0x24e18f877d0e82 0x4140f581ef09fd) (w 0x16c04882f30bc6 0x12dc06681490296 0x24c3c583a10fb2 0x25c41f380650bb6))) (q (q (w 0x11c3c483650c96 0x43c08a813514e6 0x19e43c287410efa 0x1c1c0d286e90302) (w 0x19c42ff85fb0342 0x1b1c19183e3058a 0x1b0c55781f1034e 0x437e8385112e)) (q (w 0xc7c190875d05ae 0x11c3c440918082 0x10540bf836501ee 0x6940c0810f0122) (w 0x1b1c191845907c6 0x225c55781f1034e 0x1d7400086fd070a 0xb5c361831f0642))))) (q (q (q (q (w 0x118427d878e8123 0x10404880d7085e 0x1ba41c28855021e 0x2abc36181f1034a) (w 0x127a020c31f05ae 0x12d408f897f0706 0x1d0408780410f06 0x1c1c0c086570f0a)) (q (w 0x69c36383230342 0xb5c3618aaf03e2 0x1061c28897063e 0x112c503836b0f1d) (w 0x1c1c33c88550642 0xb1433486070342 0x183c0098677006a 0xc8c32580650bbe))) (q (q (w 0xe1444b81a70d8e 0x25c406b87410efa 0x604087804106be 0x1b0c0f881a50dd2) (w 0x24618f82d7155e 0x1e2428d84d91371 0x105409a8a73008e 0x24453b80af008a)) (q (w 0x4c2ef86330c1e 0x25c4303806501ae 0xd2401a835f0c96 0x437e8041068e) (w 0xc843ae810f0646 0x215444b87410efa 0x1ba40c083850cf2 0xc7c0d386c7034a)))) (q (q (q (w 0x1b0c0f882c50cd2 0x61f182d7155e 0x15dc2b983d90835 0x14543c682610027) (w 0xf8c1b086070a22 0x16cc3c040418702 0x1043c480458002 0x1b1c0d286e9006a)) (q (w 0x7c40d382c50cd2 0x43c16b8aaf0d86 0xd618f83210eba 0x12dc25c821d103d) (w 0x4640648149028e 0x11618f80448083 0x1143c485131211 0x91c130878d0ace))) (q (q (w 0x19ac2f583210eba 0x455781f1058a 0x6e2022c2d7063e 0x13f41f4804100ca) (w 0xd340ec83c700ba 0x9342f181c30c1a 0x244453285610b32 0xaf4289881d0572)) (q (w 0x16cc3c8878913a2 0x43c19089071186 0x225c3c287410efa 0x1ba40c083850cf2) (w 0x1c1c0d386c7034a 0x17ac33885ff0342 0xb14334880f0cd6 0xb5c55786c303e2))))))) (q (q (q (q (q (q (w 0xd418f80010f02 0xd541eb8754806b 0x23dc4d985750392 0x5bc1204041915e) (w 0x29dc29984c1040e 0x15443c5844b09b2 0x1e2402085490ba2 0x16c448388c30b66)) (q (w 0xe1435088b70f0e 0x68438381a70d8e 0x11419b83e303e2 0x2abc0008781007e) (w 0xd43c682d70d86 0x618f83210eba 0xd6087811f1501 0x5fc020c00310b1))) (q (q (w 0x25c440580d506fe 0x1f7424f835d073a 0x195c0878783023e 0x6843838181070a) (w 0x16c44238aaf03e2 0x1b0c000877f0b5e 0x230c190875d05ae 0x1e32022c31f0af2)) (q (w 0x11e12382611412 0xee4048c4a70f91 0xac49e894f07f2 0x1e2402382430f0e) (w 0xb1433585eb0f22 0x1d743bf8aaf03e2 0x1b0c1908001108e 0x256a049c31f05ae)))) (q (q (q (w 0x2be3a8895d0772 0x237c02382430126 0x16bc3c88789008a 0x6943c385b10b52) (w 0x7c4162866b0bd6 0xb5c3618847155e 0xc843ae80010efe 0x248c5394045863e)) (q (w 0x189a082c6c306da 0x17402d857d09ce 0x53416e84290196 0x1e0c08f897f0296) (w 0xc3c4d381df020a 0xfc19b82f1123a 0x1e1c08787910b6a 0xe1430e87410efa))) (q (q (w 0x1b1c0d286e90302 0x17fc0d08707034e 0x2abc0f882c50ce2 0x90c3c480450f1e) (w 0x1b0c4238241040e 0x1d74000877f05ae 0x1e2a02dc31f0642 0x253c1ce83b9125a)) (q (w 0x29dc46f80af0056 0x16c48385ad006a 0x1e1c1218241040e 0x6940c08385116e) (w 0x2abc0f881a10e0e 0x1dfc16b86c3108e 0x1e3c190875d0002 0x16e18f8789008a))))) (q (q (q (q (w 0x253c1fc80911279 0x8dc22781e50a82 0x152412c88470f0e 0x91c130878d0aca) (w 0x694000877f11be 0x1e2402387910b5a 0x7c4162866b0bd6 0xc7c55783210eba)) (q (w 0x238a02ec2d70d86 0x29dc46f805d11d6 0x241c2d68549006a 0x11c3c687910aca) (w 0x23bc02d824704c2 0x1c1c0d281810f12 0xb1433585eb0342 0x1b0c4238aaf03e2))) (q (q (w 0x1d74000877f05ae 0xc7c022878f0642 0x1594284896c808f 0x9841dc878d07f6) (w 0x17ac12188e3048e 0x1d7442382c50cd6 0xd453b88df0642 0x1c1c022878f0f02)) (q (w 0x43bf81810342 0x2abc0f881a5063e 0xb5c36180470b66 0x15342a5881e80b7) (w 0x21342058565050a 0x91c13082530f1a 0x17ac3c287410efa 0xee43c581e10cd6)))) (q (q (q (w 0x1ba4019850d129e 0x1e440d386c7034a 0xb1433885fb0b56 0x5fc06a845f084e) (w 0xd453b81e30ea2 0x60455781a10e0e 0x211c02d875d03e2 0x1b0c000877f0642)) (q (w 0x43c1c2885505ae 0x16cc3c080450f1e 0xcda048c31f008e 0x86c11180af85aa) (w 0x253c1dc80910482 0x29dc46f805b0a1a 0x16cc2d58781006a 0x604022878f008e))) (q (q (w 0x7c40d08707034a 0xb5c3618847155e 0xc843ae80010efe 0x237c5394035863e) (w 0x11636185b303c6 0x86c01583b9129d 0x237a023c6c314e6 0x20fc02e405b86da)) (q (w 0x11402380930482 0x16c539875d1236 0x21bc3c381a50efe 0x68438384b514ee) (w 0x44238aaf03e2 0xd4259831f0642 0x1e32022c2d70d86 0x91c13083330fea)))))) (q (q (q (q (q (w 0xd425980450486 0x19ac2f58001108e 0x1d7455781f1058a 0xc7c16b86c30642) (w 0x1b1c206878c8003 0xd6121825f04c2 0x11612f82610d19 0xc843ae8035155d)) (q (w 0xd6000831f05ae 0x2902023c4050001 0x1cdc4268951034e 0x15d42bb8241044e) (w 0x2abc02280470f1a 0xb5c36183210eba 0x11600083fd063e 0x11e015850708dd))) (q (q (w 0x16e0d3840d0d8d 0xcec4a881f51105 0x15dc3c6805b067a 0x1d741fc8047155e) (w 0x1dfc00083fd0642 0xb5c361831f008a 0x1ae40bd405d806a 0x9843c6805b02fa)) (q (w 0x1dfc1fc802b00ba 0x1b0c5578035008a 0xc7c190875d05ae 0x42f4800107fa) (w 0xc7c19082d70d86 0x15c113821a8003 0x13c42b940358a76 0x1d0c1bf404589de)))) (q (q (q (w 0x42c36c405b8d56 0x1c2a02ec4d3059e 0x14c4c44091831e 0x144c46484608127) (w 0x10143f3410586ca 0x181430d82be821f 0x47e02c80988233 0x17520a3c1a1130d)) (q (w 0x6840aa414f865e 0x70e25a89ce82ab 0x270a0e9c08711b9 0x29b400581d9801a) (w 0x22720f5c25304b2 0xe9c25041f18bd6 0x8761d385368403 0x9840db424d916e))) (q (q (w 0x9d6108886c849f 0xbb2145c47d1535 0xaf600282091516 0x144425986af0b81) (w 0xac414d81dd0bae 0x1b8423e80010e4e 0x165c40c41dd820e 0x15dc0a983fd0bae)) (q (w 0xb4c2908203035e 0xac40c082e503ba 0x1cec23e80010e4e 0x1cba15fc1070dc2) (w 0x175c25984c3154e 0x1cac1fe88190b2e 0x6bc03180870aee 0x148436e82030d82))))) (q (q (q (q (w 0xafc46682eb05a6 0x21b414f873b08fa 0x6040228005057a 0x1cd408386e10562) (w 0x1c9c130833104ea 0x26b40af42c58002 0x22c02f81af0826 0x15dc12185590136)) (q (w 0x80c0fa80b70ae6 0xbac10782d303da 0x41c02282ed119a 0x26c09581ae859f) (w 0x2ac42bb8243057e 0x4393820303ea 0x13a40ee42bf820e 0x1cec16782bf14f6))) (q (q (w 0xcc40c08261053e 0x77616280010e4e 0x9840ee855b0b1d 0x6dc000872700e2) (w 0x77613080010e4e 0x6da08bc1170e8d 0xea14fc261020e 0xa7c36142bf8732)) (q (w 0xb6618086c2858b 0x175c2e184c3145d 0x20643328597112e 0xff40d7847d09a6) (w 0x259410187910aee 0x1dfc16c88930562 0x84404380730f16 0x71c0ef823f0486)))) (q (q (q (w 0x7040c08261008a 0xc9c16286e90d86 0x54c0d742d983ba 0xb6e14d85d7119a) (w 0xb6a16ec407102d 0xb4c0e0824300e6 0x98402282bd12ca 0xb642498893058a)) (q (w 0x1ce0ee83270d86 0x10642eb81170ff9 0x1e2c022857707fa 0xd3c47e42db864e) (w 0x6bc16d852b0ad2 0x11445781810e0e 0x13dc2f842f3864e 0x11f4203864b09a6))) (q (q (w 0x6ac363806905ba 0x81c108878b05e6 0x1e2445782410a92 0x1cc0f18023003a) (w 0xc37481c10302 0xb4c14d87910562 0x98402282bd12ca 0xb642498893058a)) (q (w 0x1ce0ee83270d86 0x1142bb84c511cd 0xbd61b8852a85e7 0xbd42bb82f30dad) (w 0x1dfc043824303c6 0x2594169829b00e6 0xb642498893057a 0x7041938261008a)))))))) (q (q (q (q (q (q (q (w 0x1ce16286c303ba 0x28215ec3e100c1 0xafc15e81af00f6 0x70436b85770aea) (w 0x1cc1078261058a 0xaf60ee86c30412 0xb0c15e812b059d 0x114249800d1126)) (q (w 0x77419381c104c2 0x1b0c10781ed0412 0xb2416742bd80e6 0x98417f812b1126) (w 0x7b410481dd0382 0xafe03986c3041e 0x1b5c2bb8203049d 0x70413082bd057e))) (q (q (w 0xaf636181dd058a 0x195c3c184b512e9 0x170446686ad0272 0x34161879108fa) (w 0x144419382b10406 0x1b0c1308045049e 0x1cc0f682c50dd2 0x77419387070efe)) (q (w 0x4e421a84ae849f 0x10643c185cb06b6 0x1140d7811705b6 0xc9c383878b0302) (w 0x15cc2bb83d907fa 0xf6418083c10d86 0x98412785730aee 0x8243c582c50382)))) (q (q (q (w 0x1cc361820f03da 0x77419382bd0efe 0x3416182ce822f 0xbfc09582bf1126) (w 0x83c10481ed022e 0x1b0c0e08261008a 0xbb208bc07303ba 0x184215ec6c3009a)) (q (w 0xbfc15e81ed0256 0x98412080730d86 0x1ee03d81ae8257 0x904361804d0c21) (w 0x21a215ec261022e 0x15dc127846f0a4a 0x1ec15e808b0136 0x45c11f82410256))) (q (q (w 0x70419382610f16 0x1cc16286c303ba 0x14140fc849280f7 0x1bc04d81ed0aee) (w 0x1cc0ee81c1064e 0x1ec1088241047e 0x4ac0d782610d86 0x704361807b0422)) (q (w 0xbaa039c2c503ba 0x1cc340407b8d62 0x26e2a8890a8117 0x45e2ad887513b9) (w 0x1c1a095c25313bd 0x1e0a0e0c6ff064e 0xcda0eec72f064e 0x4f20f6c2c904b2))))) (q (q (q (q (w 0x93e28282ed00aa 0xaf63bf83270e55 0x271215fc73f0f01 0x1a04361831b0412) (w 0x1ccc1938788858b 0x4e455282ea859f 0xb6e04389fa85b3 0xadc06f847b0209)) (q (w 0x1b84392873b0e5a 0xbce18e808b02ea 0x1e2a17ac40d13cd 0x5d218fc735064e) (w 0xc8618e808b080a 0x52c06480cb00b1 0x98c12040c9829a 0x52e0e683da8197))) (q (q (w 0xb3c4c682f30579 0x175c2d385af0b62 0xd541ec83d307ba 0x1a04039855d069e) (w 0x11ec54d414d863a 0x21d425985b10e5a 0x5342ea890b0b2e 0x29ec0e386a70e76)) (q (w 0xcd419882750296 0x1a0403880730302 0xac40008727063a 0x28120a6c1070dc2) (w 0x28042d342f388f6 0x2062197c3971506 0x2ae21a3c47d081a 0x16f444086ad0556)))) (q (q (q (w 0x5d439285131152 0xe5c2d187390b2e 0x1f0c18d80730602 0x439381b704b2) (w 0xd2618e8681029a 0xd2420f85b30e65 0xe5c2cb873b0302 0x103410887c30602)) (q (w 0x6dc12f86c100e2 0x5d40a680010e4e 0xd2618e868100e6 0x25c4313835d126d) (w 0x6042d9872d08ee 0x10cc2cb82370e76 0xc6c18083970b46 0x103410882590f86))) (q (q (w 0x6dc12f86c100e2 0x5d40a680010e4e 0xaa418e868100e6 0x16021a5c7250692) (w 0x144c4548567118a 0xd24152834b059e 0x165c2d18739081a 0x5d43928211072e)) (q (w 0xc6c123830100e6 0x97c36082590f86 0x5340008727036e 0xa9639d8681063a) (w 0x25ca127c4a7049d 0x1cc0ba86a51096 0x942167c31d0d02 0xb3c2c08a190b72)))))) (q (q (q (q (q (w 0x704127854709ae 0x152425981530e72 0x175c1cb827304f6 0x25e417682e90baa) (w 0x1cc0ba873b054a 0x91c18080710302 0x1b0412c87c30636 0x439381b704be)) (q (w 0x706340831d029a 0x20242a484b305e9 0xc6c36081c10d3e 0x1f0c123825f04b2) (w 0x1cc0ba8181036e 0x1c9c18e868100e2 0x2a0a039c14d0002 0x47a0a6c32f0456))) (q (q (w 0x964248411f81fe 0xc1417541c18422 0x403886ea84a3 0x3400381bc854b) (w 0x2c003874c859f 0x1d7a17ac7cb001a 0xc943bc43498002 0xd361a4834b8002)) (q (w 0x86400480571229 0x6bc1a689db026e 0x22a1b0c44d0992 0x12142eb8361028e) (w 0x15ac2e485a90b5a 0x175427885510ab2 0x99c13688930672 0xba4539426d866e)))) (q (q (q (w 0x340058007037a 0x9b427985a50c16 0x9b619b82671322 0x9b418783010e2d) (w 0x79c044895c86c3 0x4c0d78037040a 0xde0048005158e 0x3d44b3813f0189)) (q (w 0x111c01b8417034e 0x22cc242835b08a2 0x17342ac85d10b92 0x16ac2b9857704fe) (w 0xc5418085a90b5a 0x63456381cb061e 0xd84135826d0a52 0x17242458012806f))) (q (q (w 0x4fe2e6896e81eb 0x14a40c681af01ea 0x9b418a836104d6 0x173424285c881eb) (w 0x3d42bb840f0ae6 0x6340e58315035e 0xd84294826b04da 0x5fc23483fa81eb)) (q (w 0x79e0e28143010a 0x79c001807f0bb9 0xfbc416817e83cf 0x79e0f383c300aa) (w 0x12e41b186850a45 0x19f4064846109fa 0x1a4434585ff10a6 0x13640eb80df0a62))))) (q (q (q (q (w 0x1e8436487990dd6 0x1e743ca87090ef2 0x43d187a70e8a 0x4544c480110692) (w 0x12ac1ce821b038a 0x111c0f384a9114a 0x16b4239848f0886 0x17342e885ab0b92)) (q (w 0x103c20985730a92 0xbc42db855f0aee 0x7a418a83130602 0x16a401b8181158e) (w 0x14a40c680f5034a 0xde1b0826b04da 0x4fc2e488b30025 0x14a4135826d006e))) (q (q (w 0x69c045401386c2 0xd84135818d0026 0x6f452282cc8027 0x2c00680070376) (w 0xb2416184f10ab6 0x53c2b940378026 0x4c2e385c5006e 0xde18085d48027)) (q (w 0x11e450288650999 0x36437840f581be 0x63c35e40d981c6 0x12402f40e38322) (w 0x902024c16102b6 0x4fe00180230436 0x36437480db0f01 0x1e2c556877e81b3)))) (q (q (q (w 0x3e005800e81b7 0xcea0a7c00d0c5d 0x1c43cb415b84be 0x1dc06541618002) (w 0x75e132833a838b 0x79e0bd81251089 0x5e20f4c2110d25 0x21da0b9c12702e6)) (q (w 0x1dc0bd42058246 0x9fe109824084db 0x1d3a166c12512ad 0x5da12bc25d04ae) (w 0x18fc248417781d2 0xa64024436183c2 0x94c147874e8093 0xa6619d833904b2))) (q (q (w 0xd8e148828f1125 0x21821b5c527158d 0x43cc436d9366 0xe162cf85d686e7) (w 0xe664058a4907ed 0xe6e1018ac70c81 0xd6a1cac1a50729 0xd6e2ba88b307ba)) (q (w 0x1cb21e2c2c30671 0x11341ad43c781b2 0x165406084a486b7 0xf2614b85d48183) (w 0xf221cdc25d0735 0xa7452b43c98536 0xf362d283968797 0xc1e18183070329))))))) (q (q (q (q (q (q (w 0x8b6116822705d9 0x247a1ebc0870485 0x10044b843d98102 0x1eea1edc35f08ea) (w 0x21c12240cb8196 0x1b3420286d887c3 0x11e4376410b8216 0x82412a824087cb)) (q (w 0xacc51086e88803 0xacc49d86ec8817 0x36406f86e08567 0x2c167440f88b2) (w 0x264c4f1853e859f 0x1ee03d82e88827 0x8620a7c7f7029d 0x8b425780570a76))) (q (q (w 0x175c17585d909ca 0x1a4c261830b025a 0x105629d89ba845b 0x105e3d6806b0d95) (w 0x106620289610c69 0x107625c84b70c51 0x3e003800d001d 0x176220fc2950c15)) (q (w 0x17f409044278aba 0x1afa058c0b10bc2 0x1402090c1930336 0x34318442989ae) (w 0x1c2a006c00b000e 0xc24542442f907a 0x111e25a870a8887 0x45a225c221059d)))) (q (q (q (w 0xc3c1cb41178626 0x734137444f839a 0x1c41a644518392 0x124e34081a50917) (w 0xcda0ebc2fd03ad 0x61437644a584ce 0x66437044af8312 0x49c46644b78312)) (q (w 0x6140c186de8973 0x1b840c786fe8307 0x11f43ea41838306 0x11f43d444c18dde) (w 0x133616789ec898b 0x139637881970d9d 0x1afa007c6d3001d 0x38e07186df032e))) (q (q (w 0x1f32262c4c50dd5 0x1f5436687d114c6 0x73408b44e98dde 0xbac1a28a12822f) (w 0x4b609684c30a6a 0x1b6a277c3550929 0x20aa27bc7d3080e 0x129227dc665080e)) (q (w 0x28541cb44a58626 0x21d418983ae89fb 0x1e6a1d7c3130aae 0x8ac1374507957a) (w 0x142628988f884df 0x1e62006c7150019 0xea28ac6eb08f2 0xee04f80a30726))))) (q (q (q (q (w 0x5fa04fc3111141 0xf4443e407f80fe 0xc4624988888147 0x5da0a5c2970295) (w 0x4c08b4177833a 0xa5e0e683ae822f 0x2032166c19f0599 0x73406743938176)) (q (w 0xebe02288ae819f 0xd1a16ec19705b9 0x8343404347832e 0x4b6185812c841b) (w 0x502127c24f05d9 0x62c06441418002 0x33e0d080ce8193 0xd6a0c5c20d00e1))) (q (q (w 0x101c1f4420d808a 0x124e1a8861e86b7 0x10fc22483551391 0x281c3e0451b917e) (w 0x1afa19fc33f0f8a 0xb3a290c6d1096a 0x182c2664523844e 0x14d62898a02899b)) (q (w 0x152e36481970dd5 0x1e622a6c2210431 0x1024530454f8e36 0x158c408881c8aaf) (w 0x1e8429a86c88ac3 0x299a29ac0010f4a 0x8e41fb4563807e 0x15ae12c833c8ad3)))) (q (q (q (w 0x14d6123825f0a69 0xb3a2c0c4b50fe1 0x1bc13f458f8412 0x904112803a80df) (w 0x12bc25b8728844b 0x12be0cb86ca84ff 0x12de3c981990dd5 0x193a2cdc1a310f1)) (q (w 0x94454445b9896a 0xc2c0b945bd85de 0x108c25986728b87 0x159a2e2c4b1095a) (w 0x130c25545c793f2 0x8043d645cd8846 0x20a2100c7b90f62 0x15c4f445db840e))) (q (q (w 0xdb62e8836c8bbf 0xf022f0c4070d91 0x4422f1c8851122 0x8721c4c389071a) (w 0x1ec43dc87ad09b2 0x644365421d8f7a 0xbba090c1210e16 0x4ec336438d841e)) (q (w 0x17de1dd85f18012 0xf1a2fec8b70a61 0x99c16743c7881e 0x181607989a2881f) (w 0xcf2303c8c105dd 0xacc3bd460983ea 0x183616181548567 0x1342307c0f31289)))))) (q (q (q (q (q (w 0x101c03584fb89f6 0x15ae163856a8c37 0x56a30ec34f13d5 0xe9c30d41ab8356) (w 0x9ec104860a8c37 0x18be203899e8c3f 0x1b9402180670161 0x225c32b83e90936)) (q (w 0xe9c20384d10cca 0xbb430f82ea8087 0x187e0f18a4a8163 0x18ce17f81a102e5) (w 0x18ba31fc1a905a5 0x49c36a462f830e 0x191610781bc8c83 0x19b61ee83d1111d))) (q (q (w 0x21a233ac0ed1301 0x19de180839709fa 0x103a27cc4f90f11 0x964305440f84d6) (w 0x8444f6886d04f6 0x1dc2305c30110e2 0xe9c3174685864a 0x19403383428c5f)) (q (w 0xe9c33183ed07fe 0xf1c392406786ca 0xc9c37440d981b2 0x7921ffc6e1078f) (w 0x269a011c2410046 0x2712345c2c90586 0x1a360db83010586 0x1a3416182090e9d)))) (q (q (q (w 0x163a348c1b70d4e 0x1a9c34682c310e2 0x5e22c7c1b70602 0x1e9a346c127033e) (w 0x28a2349c00100e2 0x2404946af8266 0x1ae642785d68127 0x111a360c1a502f1)) (q (w 0x1ffc10046cd8d1a 0x5961f1816502d2 0x19641f681670401 0x118c328864d0c7a) (w 0x111a0b2c3e302ca 0x594394817b033e 0x18f41f680631416 0x80408a83a70ca2))) (q (q (w 0xd94231864d0cb2 0x59e29783e3092e 0x59c0b4c4070d95 0x118c328863d143e) (w 0xe1410e416786ca 0xbb43df8689040e 0xc2c09384770c72 0x101c38586130cc6)) (q (w 0xf8c0008793096a 0x14bc1d381650e52 0xfb62598365092e 0x1e4c1f686cd0d95) (w 0xe9c0b287290002 0x3541b284970a5e 0x68c1f243ed82ce 0x14bc0b2872902fa))))) (q (q (q (q (w 0x18c0b380d5092e 0x196c429845d0716 0xd941d383ed0936 0x5961f68a1102d2) (w 0x1eb40c0840709a1 0x10ac24e86570cca 0x1ec408a87af0f7a 0x1bb423c85d282cf)) (q (w 0x1ef40b386cb0346 0x1ec43d781150302 0x5140028003027a 0xf6c06f877a827b) (w 0x11e44bf81c30706 0x1d243d981370f62 0x45400087930302 0x51400880fb0362))) (q (q (w 0x1bb40d1831c82cf 0x265c1fd416782ce 0x4e405e88be82d3 0xba418284428363) (w 0x5921c1c0010f26 0x215c4a5438b8856 0x59433087b887b7 0x43c984970856)) (q (w 0x84452843e58f5a 0x1e4c3db83e500b6 0x222422c831d0002 0x24ac52e43ed8f62) (w 0x199442a846106ba 0x1ed40d98479099e 0x12cc0c086ed063a 0xbac10881b102ae)))) (q (q (q (w 0x2406a891705de 0x222405e80bb025e 0x43c9807101d2 0x16ac1f64443863a) (w 0x2400287bd0866 0xc740978a270b52 0xfb600087931112 0xd743558aab0f59)) (q (w 0x16fc356885508c2 0x116418e83df0b2e 0x1c2a223c7bf1112 0x111c3de883d0b72) (w 0xfb43df82b308f6 0x1c40c086ed0012 0x4bc4448a270f62 0xbac0008793063a))) (q (q (w 0x3a403881710886 0x1e4c09780bb017a 0xfb606a831d0002 0x110e1d38aab1415) (w 0x1eec13d825d1511 0xacc23d8105088e 0x16a442f808f0f7e 0x3ac37680f901aa)) (q (w 0x1d2c01486ab0f5a 0x1e4c444831d07da 0x111e2d787b70002 0x1ee406a84430846) (w 0xa435587ad0f62 0x222418e83ed0e96 0x214c17989468887 0xe2c24d87b70cb6))))))))) (q (q (q (q (q (q (q (q (w 0x35422187bd0856 0x1eb41d380eb0dda 0xfb43a580290d56 0x1ee43d88889063a) (w 0x16f418286b88887 0x2afc2878737000e 0x1ef4219838b0f6e 0x1ee407c88890f6a)) (q (w 0x5922dfc0010f26 0x16bc22387b70846 0x110c25985bf0f72 0xa444486ab0f5a) (w 0x5b43d8874b004e 0xc74000879300e2 0x2afc005444387da 0xbbc13d8447923e))) (q (q (w 0x1e4c10787b50b7f 0x222422184310002 0x1c40b683ed01f2 0x110e18e80010f26) (w 0x128c25e8371117d 0xc0c175829302be 0x1e4c3da800704e2 0xbaa025c04b0002)) (q (w 0x12c0e48281107a 0x1d2c07c8abf011e 0x1e4c038816d0862 0x6cc444831d0002) (w 0x5b4218874b01d6 0x2224000879300e2 0xd5421f404b863a 0x27452e88bf0782)))) (q (q (q (w 0x11e42e2808f0096 0xa40c080d508b2 0x10c43a580eb0dda 0x1e4c038816d0886) (w 0xc741f688890002 0x21542e6862c8097 0x6cc23c84d30cca 0x74c04783fd013a)) (q (w 0x5b40c088890ef6 0x43c9844300e2 0xfb43a580eb0dda 0x98c3dd4371863a) (w 0x134c20384050d96 0x18b442a808f0cca 0x604444877b08f2 0x1bb4000879300e2))) (q (q (w 0x22fc211831d01d6 0xfb43a583710f5a 0x110c18e807102da 0x111a1b8c0010f26) (w 0x83c2df4443841e 0x22243da804b06e2 0x1c40b683ed01f2 0x12e18e80010f26)) (q (w 0x6ec4e0827b0015 0x289c55f891f004e 0x12c1088825149a 0x222403880f902da) (w 0xc7400087930f6a 0xf4c2b9404b87da 0xdb429489a51396 0x1614155850086db))))) (q (q (q (q (w 0x18e431d86a30cfa 0x16f41b687bb0aae 0x10ec3de84d90b6a 0x1ee445f8423086a) (w 0xbbc1758a270472 0x3e43bd80630f6a 0x1dc365889100fa 0x116455487b71112)) (q (w 0x1e4c09b817f07aa 0xaae18e804b0002 0x84452685d10a81 0x30c4778917117e) (w 0x1f407c82ab04fa 0x12c444889102fe 0x43c9831d026e 0xdb620384fa8557))) (q (q (w 0xfb62598371873a 0x289c06189170962 0x3e40bc818100c6 0x222403b86cb07aa) (w 0x43c9813702fe 0x111e3d8831d0096 0xd7c15488d3119d 0x192c2e2880f002e)) (q (w 0x11dc33483ab0742 0x128c20384d106da 0x1eac3a487b30966 0x1dec0bc818100c6) (w 0x1dc36580a707aa 0x16ac3df87bd0f72 0x224403e88bf0876 0x4dc0bf844701f2)))) (q (q (q (w 0xc7402580010f26 0x5e3d882ab1112 0x26944e583d31351 0x10d421d85ab002e) (w 0x22441558447117e 0x5fc44480f900fa 0x43c987b1026e 0x5e0258459063a)) (q (w 0x128408a883102f1 0x18e444b86590cca 0x12c22c831d07d2 0x101c00b842b092e) (w 0x403887928553 0x185c05685828557 0xd042f288d30b32 0x1dea056c3a90002))) (q (q (w 0x203c50280ad01c2 0x19a41af836710aa 0x604418864b0cca 0x1d243d984770556) (w 0x125c22c831d0f56 0xaa420380170856 0x20c403842a98d46 0x116418e80010f26)) (q (w 0xaa43338017092e 0xd7c05642a9880e 0x2154350880f140e 0x17b426786650cd2) (w 0x174c25a811b01ba 0x1bb423b870b0b72 0x1ecc0c081a3033e 0x10ac18e87ab0e92)))))) (q (q (q (q (q (w 0x43c98071002e 0x1ee43f484dc81bb 0x23bc1c583e50006 0xc7400087930f6e) (w 0xf8c2bc80170096 0xea60f187e88717 0x43c98a9f02fd 0x296a21ac04b063a)) (q (w 0xb8c100865d08d6 0x43c9817f022a 0x10ac24b804b063a 0xe9c10387b9002e) (w 0xea441282450f72 0x18c20b87610716 0xf8c06e86cb0552 0x12c18e80010f26))) (q (q (w 0x20943554201802e 0x221c04483a906f2 0x105e23b8a468553 0x49c0be870b0302) (w 0x1e4c4488089022a 0x5c215804b0002 0x8043d68889063a 0x2a3c2d5838a8403)) (q (w 0xc740008793025e 0xab44a087b8888f 0xe743bd870f104a 0x29744a1835d0056) (w 0x6043db84d107fa 0x111c3d688f10552 0x197432b867f0cca 0x2a3c38584b5093a)))) (q (q (q (w 0x4540978a9f024e 0x12c18e80010f26 0x222400b842b092e 0xe2c03e83e4855b) (w 0x5c18e87b711de 0x22442d587ad0af2 0x2224025831d055a 0x806100838b8f7e)) (q (w 0x199433086790851 0x101c54e84d10f72 0x1c2c25a81670d96 0x43c98115024e) (w 0xf8c00b8497063a 0x2aa40bf80030302 0x7541d487e90f6e 0xc74025807108b2))) (q (q (w 0x1ef21f2c0010f26 0x10ba214c2010b52 0x2092217c001096a 0xf96000879307ca) (w 0xf9407c816f13e5 0x43c988890422 0x1e4c03883e5863a 0x10bc55344478002)) (q (w 0x1dc07c86cb00ea 0xc74000879300c6 0xc740bf88890302 0x111c3dc80170096) (w 0x128610087bd093b 0x45409381c30e15 0x60418e80010f26 0x1ee41d380710942))))) (q (q (q (q (w 0x10a43df8477088e 0x1ef400b80010f26 0x145c31344298402 0x250c1a1859707fa) (w 0xe741d683a307be 0x11dc20b81c30846 0xb942d487bf08b2 0x1ee40b4802b07c2)) (q (w 0x4540c087490f66 0x1ef4155816f0266 0x49c38580110402 0x1eb444482a90f6e) (w 0x5c24b8a9f0852 0x43c9831d0096 0xe741fe8a688403 0xac4a78a5d0553))) (q (q (w 0x5c4448201104a 0x5bc54f81150302 0x1c2c21487ad0556 0xc740008793024e) (w 0x80444888888403 0x12c18e84290f5a 0xc7455088888403 0x12cc55342ab8096)) (q (w 0x1e4c03881810402 0x37436580170002 0xc7444488910f5a 0x174444740dd8096) (w 0x19b42188a4d077e 0x10d403180dd0f72 0x80400b84970556 0x22443de80010f26)))) (q (q (q (w 0xe2c444804b063a 0x22443d6849d0f7a 0x43c9888900e2 0x108206ec04b063a) (w 0x297454289dd013a 0x16843d6827b05c2 0x187426483e50706 0x247c12080710056)) (q (w 0x2a3c108866d104a 0x4bc1008017092e 0xc7406e8127153e 0xaae44480010f26) (w 0x18f4331840300cd 0x59c0b2865d0d96 0x1edc35587ad0dca 0x1d243d98aa30056))) (q (q (w 0x8042598017092e 0x1c2c54f8133022a 0x1ee418e80dd024e 0x1e4c03888890556) (w 0xb8c14340678002 0xfdc1f0824309b6 0x125c3da87ad0e86 0x28c54f8133002e)) (q (w 0x3e444482010556 0xc740008793025e 0x1b2a033c06701ba 0x1c40338167153a) (w 0x12cc00b82ab0f72 0x1c2c54f81150402 0x43c980dd024e 0x4f40384067863a))))))) (q (q (q (q (q (q (w 0x8042598a9f07c6 0xc7406e81270e16 0x19c22c8017092e 0x1efa09ec0010f26) (w 0x12cc00b82ad14fa 0x19c3de81150402 0x4f43d688f10302 0x1e4c06e8a9f0096)) (q (w 0xfe200bc31d0002 0x1d2a025c37702de 0x1ebc18e80f301e2 0xa442214067802e) (w 0x5b407987b50fd6 0x1e4c307807102e2 0x1ebc18e88890002 0xe9c3dc40dd802e))) (q (q (w 0xe7425887b10cc2 0x16cc4778891110e 0x9f444483d50186 0x5c3d7817f01f2) (w 0x43c9831d01ba 0x10bc410821c827b 0xad434487b10cc2 0xdb41f484b30c72)) (q (w 0x16cc3db88ef027a 0x9f406186cb080e 0x18c07c83d500ee 0x1c40c0817f1122) (w 0x1ebc06e8889110e 0xc740008793002e 0x1b2c20280ca81f3 0x6041d38a9d14d2)))) (q (q (q (w 0x1c40b781151112 0x1ec4093870b05ca 0x1e4c18e80f9026e 0x216c41240cb8002) (w 0xf8c06587b90cc2 0x4dc06e8889110e 0x1e4c03880f902de 0x253a065c31d0002)) (q (w 0xddc02580dd8552 0x1c2c3d880cb0f5a 0x45454f8127026e 0x1c40c0888901f2) (w 0x1e4c18e80170f5e 0x3743d840cb8002 0x4dc1bb804b0e16 0x60408a8a9f024e))) (q (q (w 0x2224000879300e2 0x12e18e80170f5e 0x27434183030365 0x22b408982e70452) (w 0x3b4033820f07b2 0x1eb41ea804b02fe 0x2224000879300e2 0xc7400b87af0196)) (q (w 0x10c21782ea8097 0x6040b187ab0e92 0x222451387b90096 0x67c36581450196) (w 0xc74000879300e2 0x1dc37a86ca81bb 0x289c3dc804b00c6 0x181c3d880dd0e16))))) (q (q (q (q (w 0x5c3d780cb1112 0x3760008793063a 0x3740bf838d00cd 0x32c44480010f26) (w 0x16a410e4067863a 0x1edc0e287bf040e 0x1bb42d987bb102a 0x19d4202846b0cca)) (q (w 0x1b2c534865d0cae 0x14bc54e83a70dca 0x12c1f188890302 0x1ebc038816f022a) (w 0x49c38584b5002e 0xc7403381370f62 0x1982065c0010f26 0x4dc06587b909c6))) (q (q (w 0x12c1f180670266 0xc7400b87af1112 0x10fa00bc0010f26 0xf441df404b949e) (w 0x2c00381d880cf 0xf0c2b48218800f 0x2712005c2210bbe 0x8c11f40cb8596)) (q (w 0x86402b85f08047 0x3b620582b281bb 0x222206ec0dd042d 0x154c3a740f9845e) (w 0x95c11f84910a06 0x63c37841138422 0x211209ec711058e 0x51634d82cd0b36)))) (q (q (q (w 0x1cb20b2c1930f5d 0x63c0c287110972 0xbec19c82c10de2 0x4f20b3c3730302) (w 0x9a419d833d05fe 0xdcc0eb81670e9e 0x5960b2813d8302 0x62437881450e59)) (q (w 0x1ebc0b287110332 0x79a09ec13d06e6 0x61c396818102ee 0x139436781910e22) (w 0xbfc1764145827a 0x2114026804f06e6 0x61c3968205028a 0x66c3d781910e22))) (q (q (w 0x60409e84e50d9e 0x1b040938372809f 0x1c44396804f01d6 0x64427281870f5e) (w 0x13e09e86cf0336 0x236a09ec5270aed 0x21b20a2c2190eb2 0x59610482fd04a6)) (q (w 0x1592012c02506f9 0x30c140416794d6 0x61620684d082ef 0x32a0c3c9310195) (w 0x626110822b0f9e 0x25aa0c9c40509a5 0x75e25a87d70602 0x59e20681670309)))))) (q (q (q (q (q (w 0x75c3f1883b0515 0xe5c2cb82950b4a 0x1bc40d08711009e 0x1d3c193872d034a) (w 0xb5c12c886704a6 0xd1a0ebc22f0abe 0x1f8c33b81d98b2e 0x157c19b82b10d22)) (q (w 0x69c36781a50de2 0x1c40eb83270e5a 0xdcc3c087670af2 0x79e3f983730602) (w 0xcdc158897b100d 0x1bc4367840d0602 0x75c39681a5034e 0x1e040278071064e))) (q (q (w 0x1d9c3f085af0fb6 0x75e3f981e706e6 0x1d9c0eb81650c15 0x9120f3c3730fe6) (w 0x1cb40b6816f0752 0xba414c8a4d064e 0x108452e42018422 0x5bc122861d0056)) (q (w 0x2114253824f00ce 0x80447788f30a8e 0x97c33d81530cda 0x141443689c50532) (w 0x79c1808a4d05d2 0x1e043f981d70422 0x75e1b987670abe 0xa5419781ed059d)))) (q (q (q (w 0xf320f3c209072e 0x20c3964201839a 0x15dc1f8850e840b 0x149c0f082178486) (w 0x2a10ec74f04ae 0x175211fc2430ada 0x1e0212bc30512f2 0x84447d42918632)) (q (w 0xaa61e48a828533 0x146a155c5b70b69 0x106c30e813705b2 0x14442cb85771272) (w 0x147416e84071032 0x22c0d381a10d9e 0xa7c378833b009e 0x15641e087c70562))) (q (q (w 0xa642db83370552 0x984180886d041e 0x4dc286823e853f 0x28c0458089129e) (w 0x874466829b1272 0x21b408b8299053e 0x98419b82a90ab2 0x1ebc15585b70602)) (q (w 0xdcc0eb87df0522 0x143c1c38024843b 0x149c0f0813d0486 0x1f7c00987f2804b) (w 0x87610e87e303ae 0x44c108855104ad 0xdcc10e843311de 0x44e3b381d70fbe))))) (q (q (q (q (w 0xb2c46685510d61 0xc9c102421d8792 0x20642cb823d108a 0xff43f1804f0ea6) (w 0x4c121829d0aee 0x7d410182c70562 0x1d9c180826b066e 0xdcc08987810e9e)) (q (w 0xeba027c1d70fbe 0x71c2ad82670b5e 0x75c3ef80130226 0xf7c11e843c840b) (w 0x24e402985510432 0x168c4f68251006e 0xc04102804f04f6 0x44c0eb87df0026))) (q (q (w 0x1de2027c7f306e6 0x652089c00100e2 0x1c1c4c7809f05f2 0x6443bd878d0dd2) (w 0x1b1c0cd840d032e 0x133c1fe81810036 0xf444b4401b8996 0xb6c340409f931a)) (q (w 0x14144ed84a710ba 0x214340419b85da 0x75e16c83fb10ba 0xee410c81cd1261) (w 0x17dc0eb85af0b56 0x10dc14041d78b5e 0x15ec4ea42058872 0x13c23c8673099e)))) (q (q (q (w 0xe740c084b31182 0x86a11ec2070f1e 0x1ba411e8597106e 0x129c2f180d51036) (w 0x27d41e880570f16 0x66a11ec0570b2e 0xd2c18085b303ae 0xfcc04488471112)) (q (w 0x75c51b423f87c6 0x251405d89c10052 0x16bc25388890d6a 0x1de41e883c10b66) (w 0x16ec28741d78002 0x1fac0cd8027047a 0x16bc2198791094e 0x19a440783d10782))) (q (q (w 0x16ac40d82bf099e 0x66e0c084b30b66 0x12ec18084110365 0x1e1c1fc819b02ae) (w 0xdbc40d83d10782 0x1e1c000877903ae 0x129c0bf83d10782 0xf0411f84a702f6)) (q (w 0x10c4188419b87a2 0x235c0d2877b105e 0x66c028817f02f6 0x1462d785b3094e) (w 0x209451380271289 0xce40fd844a8337 0x136c04741d78676 0xfe41fd853b13ee)))))))) (q (q (q (q (w 0x215423083650efe 0x24e425984cf0cca 0x16bc2c587890baa 0x1e1c13d81d70302) (w 0x11e4014861101aa 0x183c02789450042 0x206c374830105d6 0x5141b184fc847b)) (q (w 0x15442284145839a 0x6dc2ea81450336 0x183c1b48281109e 0xbac05d8611047a) (w 0x1ac4a441458602 0x1d743c5877f0f06 0x83c10a83fb08da 0x11a40a2805711ae))) (q (q (w 0xc0430882eb0176 0x69c36381710302 0x5160d281a10e0e 0x1de20b8c2bb099d) (w 0x10c442e423d8002 0x8fe2d880f301e2 0x83c21885af10bd 0x16c2e782b484a3)) (q (w 0x2242d785a907be 0x212c51684ce8523 0xe7429b84b30d1e 0x16c2ee84d9056a) (w 0x81c0bd81810f12 0x2f4148878f05de 0x8fc3f5894510ba 0x224128819b0f16)))) (q (q (w 0x256a02dc38f1122 0x1e0a028c78700a2 0x55c38380510b72 0xcb2028c17b0302) (w 0x19541218621048e 0x1e0c3558a050a1a 0xafc0768051056a 0xa443c7805b0b56)) (q (w 0x2514178877b017a 0x13c0cd881b10ba 0x9443f58181028a 0x22440bd80d5047e) (w 0x28c089071e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,59),(3,8412526041763293757582),(5,70730204164734479723012267),(6,810742502202245148),(7,810742502202146832),(9,16712081601),(11,1572928),(13,1585380874462625846),(17,1035924683063902376),(18,596756922740528242234702028969),(25,693282995252667918627511648273),(26,130305752514731),(27,134156257861819),(29,435805674616520401644369838214),(31,14429921439),(32,981886983818403975),(33,145656141010008077302787823518537167896593),(34,16175112368),(35,15637995687),(36,4462635249165735560861499163648144),(37,73148092724476232504434830),(39,1753174),(40,7637794315864011489334),(44,16616688715103144019930474951534026758),(46,12987588805061455314976),(51,995415378242396298),(55,1058442681200550027),(56,1532064),(57,1294366),(58,1094478076094660755),(60,15502876726),(61,8633923006042299809964),(63,932332544376094859),(69,16174817438),(70,510085402036187522577743298694),(71,96768768532615),(72,864776894657339417),(73,96768768565387),(77,1085496717578084539),(79,579425459774628592790428836040),(81,128657693171867),(82,435806883542358030672054009992),(85,156547503123609431374476603121202731696160),(86,18883790203997072347231975723149800294658798571201947991425030),(87,9150454358653925695640),(88,73450656103665879947215002),(96,9003105606939358675099),(100,3166841946425577600608726120151796729356886022),(101,1089974476467544234),(103,7121258451406152687760),(108,117658348617751),(109,100953939941839588544659470),(110,73148646149317538956542123),(113,85772108693537),(118,136352327991353),(122,284754017687187878264692801561),(124,1572911),(130,299615645461891783585207615510),(131,1515673),(132,1777729),(133,131955220938833),(134,136354006220952),(135,34155954829757059619356694),(137,1310774),(139,133057081778349),(140,2028399433919380983149711151349784),(143,13659586434286900092619819494492933210510885010524690633072646),(144,105563586428961),(149,869297544769167533),(150,1089991520709730461),(158,1085494517749383337),(159,70729023428980979902242951),(160,579418203932035384258610642976),(162,58337570603856386568937526),(163,106115221414045),(165,131957100322997),(166,74962330121231250302075057),(167,1089970077414260850),(170,869295895300268189),(172,64987400652645378418655366),(173,869298093920878737),(174,8117436675131752792204),(176,13825736782),(178,106115422871725),(179,911230261507451417400963235857),(180,8634058125027579117706),(184,1585317649993433113),(185,846779545021571229),(186,16107421808),(187,133055068405939),(193,86871888822305),(194,1585329197415661585),(195,74962329887018230954229933),(196,9187325328254056145069),(197,846779546699415706),(198,1121502421899878560),(201,1585329197147611168),(202,98967590600758),(205,71031291772857638706069642),(213,869298093920854161),(214,12322888959833657434129),(216,70730241049204429214081162),(218,14905428604010761609222),(219,106115422945456),(220,29922832695026112912244742),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,8671010152272834715817),(225,3357703778866424946714),(226,1085463728873529489),(233,936862533691826311),(235,8412584595705812050080),(236,9039449593798757392401),(237,12027736546106405347334),(238,14631026778),(242,126455112851590),(243,40214015230223435834807905427721150635),(244,1058466321506099357),(245,8412584591307564245134),(246,1121502422705234089),(248,1914160141344309296),(251,109962371203209),(256,1121528264315601077),(258,986406530055569587),(262,1085489020795486384),(267,596757225156504630374375481510),(268,1053937981860438154),(269,1053944578930204810),(270,8892172918375295860908),(274,3570137421548684402711922130141318),(278,1117013116661907613),(286,1523766),(287,64986662674787241813008438),(293,4169450597799780679697),(294,15237492543926395592746),(295,66800641758581733673123996),(299,129754922918058),(310,788217906391629969),(311,8855504605810728960144),(314,1058449279075877039),(315,11289920815357093109778),(319,105563720712225),(320,133052988022930),(321,133053390676114),(323,1062974870412394684),(325,4464634533975779704857),(331,1117025764267008173),(332,1085496717980688559),(338,10738663448),(339,136355885252787),(346,990912328639144095),(349,5973131289),(350,13825720398),(351,1117010365533331510),(354,1089974475997642910),(358,87421711687819),(359,1026919682631098536),(360,648561780674912271),(362,136351858401432),(364,986399381686542483),(366,4464580483633425621009),(377,103367622207080622914215958),(378,927840490828922958),(379,11678122000),(387,851283145185796150),(392,1425561),(397,98967590600862),(398,1573022),(399,15704768618),(400,10603864143),(401,12322816898391328563207),(407,74962330121231250302075052),(415,12618662935181008764995),(416,2028466290842674116885172300431366),(418,120410818969754),(419,4464634545520651739153),(420,12483674158),(421,1523759),(422,1523886),(428,8855306452925152616608),(429,1504245711217238030),(432,70730683680984159992774825),(433,1085473625216540847),(436,8929070911222122234002),(437,1085496718316142761),(440,7489792468524652961806),(441,14362820694),(445,4665484109443757495728421985124487),(450,136905506914492),(452,7416487435122425118868),(454,842270998598467723),(455,842260551895662646),(456,1117024664621293736),(457,103366643605651),(458,869291496448450713),(459,1099010266178748588),(460,8855432564711244300430),(461,1085469777194246313),(463,106115020095641),(468,69822365953250156893880462),(471,9150670557827942449320),(472,120959232598133),(482,1121502422705283232),(483,10200801304),(484,15839207605),(485,8633913992795529773222),(491,932341891634348167),(493,12655011433897177579545),(496,932341341542989959),(502,8154375154736834945038),(506,134156593750204),(511,10604445720),(512,842269349196734606),(519,8892357570357997478059),(521,8670996659617572446408),(522,1067466375008968842),(524,4169432585602442068000),(526,15052993575241854238749),(527,1103507265045233832),(531,8855491118653360275628),(536,1089973925906169995),(537,16242262243),(546,127243722573444371188432916),(551,1099010266178789557),(552,1080963428250927248),(563,869298644414988456),(564,109411608748178),(565,3481963),(567,128108541042822),(575,1080994218401956011),(576,1121521666105204940),(577,1026940026482163865),(578,1121521666105114777),(579,26599578125317124093378585),(580,125359158403281),(581,1425568),(582,869295894964723857),(584,1040428282691272873),(585,117112015798416),(588,7121294495047921033388),(594,132504104665261),(599,864770297587572761),(603,864793393237540897),(608,1117005967486820430),(610,1116994972370542650),(614,8412584595156056244392),(618,36574286102342783025283097),(621,130307833077937),(622,1058442130840871051),(623,73753330280427306270163115),(624,15705358563),(625,1859799),(627,2454431560583041301546289728946210),(628,614090803521155593102628077624),(629,792729753027223687),(630,133055739748507),(631,1117012018358452376),(635,1089984369185931345),(636,1035885643420844071),(638,1099010266178748593),(642,103366643761299),(643,981886983817895994),(644,13577348635934461386769),(650,963872585039945786),(653,599233709255209296722970951818),(655,851283140152090678),(656,981870490338172944),(657,1067478468093370536),(661,1117020816129196200),(662,136349643120727),(666,4868347815632005959108420971462688),(677,837753103238774817),(678,1053939631262097546),(679,9150548933144977547322),(686,1080994218401956012),(688,36574286196933771584536624),(689,14429921327),(693,869290946692645017),(696,1085496718115152076),(704,1117012562409136157),(711,9187568525932603244719),(718,869297544836251801),(723,1117027414004367540),(732,34759975017706602023329814),(737,102815075917981),(738,66196141802109452939427862),(739,4169432583403485921312),(745,34759975017706602023329818),(749,1630433368712503394),(751,114363102224523),(752,837748700964577338),(754,14942159955973048975366),(755,15089733908562725388294),(756,716150961269555246),(757,3481969),(758,3394610785512663367712),(759,3547439),(761,3481873),(762,3547409),(764,3350807),(765,3547417),(766,1860046026913366090),(767,3547421),(768,3088671),(770,968361891486376071),(772,869291496448516256),(774,1121502422235340957),(776,106115422830746),(780,3547447),(781,32342160285471892935278609),(782,121510666248348),(783,1040428282691068039),(785,3285319),(786,16241770610),(787,4464634540574997348384),(788,15052993570294320398402),(789,1058470170803527855),(790,1540278906819895321),(791,3948017612972643049489),(792,702641815480746012),(793,106115422740637),(794,1585329197416046624),(795,164713781428663571529655473856521785851938),(799,74960522092584359104356509),(800,7932942221043364503687),(801,1035891143395270710),(802,842269349062525062),(803,1022601344229814078840305811543),(804,109412615340170),(805,3246982779828497948686),(807,34760011924706101771370518),(809,106114617548960),(811,3383643),(815,14631157850),(816,71032730812578761746538634),(817,100949254004974105169363023),(822,1058467422225785007),(823,968376734960574611),(827,74962403908207545475883160),(828,3383655),(829,14765433011),(830,3449191),(832,1425566),(833,105565197271208),(834,128654538260535),(835,4464634531228745654297),(837,75264044855604722401665196),(838,842260552030011537),(841,16241655922),(844,136901614215339),(847,136905036882101),(848,3383667),(851,1121502422638133417),(852,8929215044004330766538),(853,70730204160225930347012234),(855,1058448728715944075),(859,1058466322915647630),(861,846779545692659851),(865,1523870),(874,968370137823658119),(882,12765628834750780792858),(894,102266326630543),(897,1094478076094881962),(909,9150422813659485626426),(912,262474119589653374185372729350),(913,932332543839166510),(920,10201276470),(923,128104850071694),(927,1116976276444995638),(929,8634058125027780444298),(933,864771402066083904),(937,136353804386393),(939,16107552880),(941,810743601982406702),(947,14362722390),(993,106115221545133),(999,136905507045564),(1010,842269899086880907),(1011,31133086873890827477975062),(1013,6936818041062713122950),(1020,869293696008462390),(1028,136903963140277),(1029,113813011112078),(1031,3449209),(1033,1116978479696125980),(1034,1585333595462172697),(1036,4464634531778367258656),(1037,716156463526002742),(1041,3023183),(1042,1058448728514674830),(1043,1080983767806247005),(1049,1094477525801844870),(1050,1117027414004408500),(1051,16375980203),(1052,132506923581642),(1055,2040035),(1056,968380033428299918),(1057,932341340871843994),(1060,5866722219609307922478),(1061,3514721),(1062,102266662387880),(1063,134706416214162),(1064,837749804301860922),(1065,3449175),(1066,3383639),(1069,15235178663),(1070,80273610948662),(1072,125359158419656),(1073,136353803870262),(1074,2892119),(1077,932341891634380959),(1078,846779546095444138),(1079,990912325216264334),(1080,1876156),(1081,788217906391629963),(1085,106115422896282),(1087,986391133402873998),(1090,788217356300238987),(1091,842269348257251467),(1092,1573038),(1096,932341340804694166),(1097,1085473625686343855),(1099,3383631),(1100,2892111),(1105,132504104575136),(1110,932347939015483531),(1114,131955691233424),(1115,3383659),(1119,8634062630277010899082),(1120,8080642281020750913695),(1121,7651115062),(1126,102816753819802),(1129,13872496542212319518776),(1130,1693419988129865753),(1131,117657945956491),(1132,869297544769151147),(1136,1053944579265749130),(1137,8633913992245169733770),(1138,537330963343554408828233695367),(1143,16242229475),(1144,932333094467453063),(1145,129207784136843),(1146,1058466322848465038),(1151,1058448728581857422),(1153,1067482318330462352),(1155,16710811702),(1157,129757137608891),(1158,986406529451376787),(1161,120408201453623),(1164,15839494325),(1165,120958024523918),(1178,1058466323049865370),(1180,134155184119995),(1182,932336942758183047),(1183,1040449725315760270),(1184,13208386729563971436582),(1185,936862535503962271),(1189,13872496542762007986201),(1190,1058442130840731787),(1191,932356186829086879),(1192,106115020226720),(1193,3936217655110472940055403155513522409217073162),(1194,9150454358654194024600),(1196,869297544030929050),(1197,8412701699742960402574),(1199,1585329197147226129),(1205,986391685037965471),(1208,3247018814125625311254),(1210,104576031414278396255133725),(1211,74962403881183750097879218),(1212,134702725243050),(1213,36574175471417936736157721),(1214,70730646787495461475434630),(1215,3394610785512663023642),(1217,986376289995956366),(1218,3246987288378746650656),(1220,792729753094414482),(1221,13872496536165005320217),(1229,3394597274163891191830),(1230,3394561240968422752270),(1234,990912328102273183),(1235,8412526042313250930856),(1237,1062978719844114637),(1239,1117025764334338265),(1241,132506990485680),(1246,6457081089160231960592),(1247,986391685037965469),(1248,133053592002706),(1249,788210208669253766),(1250,1089974476467503274),(1251,103367400792108542938767439),(1254,783709903885025303),(1259,72844311567401956903420048),(1261,986391685037899935),(1266,1589832798117167152),(1270,106115422896298),(1272,1085497268072095913),(1273,1094477525197996179),(1278,120960038035644),(1279,118209177911342),(1282,12618090910408166268950),(1283,12618090910408166268998),(1287,136905036890293),(1288,264950301641537240492568870991),(1292,4169450597799847788561),(1293,725166954805166096),(1294,716158662817660982),(1295,12322906976431257542726),(1299,1058448728716075162),(1301,5940567715208625569808),(1305,986403780672577695),(1306,968361891486351495),(1311,1098998170074448028),(1315,3357703783264471457818),(1318,1058449279075868826),(1319,986404327542382734),(1320,1035924132972314758),(1324,1085463728604979342),(1326,936862535235526815),(1327,1089992620221554834),(1328,12322888959833724805134),(1329,4464621029224211488785),(1330,13577312602188029493265),(1332,3357667750069405982746),(1334,8412584591307564245127),(1335,68915892971992665942253714),(1338,788217906391621767),(1339,14631256154),(1340,986376289995923603),(1343,118208775643270),(1345,1117025764334076084),(1352,842260551761551502),(1355,129207784300717),(1357,4464634533977927385120),(1358,3948013102772590428177),(1367,1573050),(1371,614090803521011477914552041518),(1378,1089973926241869994),(1379,132506923630768),(1380,968361891486474387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e2b7873704e1 0x55e2d784330a1d 0x2c2096c12d0365 0x1e1c12e81b3060e) (w 0x6cc531878c8367 0x4b42d4879101da 0x5a402d81570f12 0x1ba4448819b028a)) (q (w 0x2240bd809d0d8e 0x134c4328a0480b7 0x16c11e412d88f2 0x23c0e983e10442) (w 0x24f407980eb0052 0xe4202dc0031122 0x16ac287856f0e6e 0x16c0b6811281d7))) (q (q (w 0x202c21089428367 0x17642aa853b0aa2 0x50c0a9819f02a2 0x5f402d80050006) (w 0x22441283e10366 0x94618b877a82a3 0x3442c485930545 0xe6445a84a90096)) (q (w 0xccc0d28a6d066a 0xddc04e825104c2 0xee409488f50d6e 0x90c412877902a2) (w 0x5f402d80050f0e 0x24e204ec0890366 0x29b445a89790992 0x50c10888ff04c2)))) (q (q (q (w 0xc3c381a1034e 0x4545344129800a 0x1e0c1fe839d0302 0x49c38388f507f6) (w 0x2740158a5d00b6 0x2abc04481b302fa 0x297447a83b50252 0x16c04e802b07f6)) (q (w 0x27604481b302fa 0x65409f84db1231 0xc47181df1236 0xfec52e8169094e) (w 0x16c00188e30056 0xa1a094c09d0112 0x1d0c3c3815189b6 0xf8417180890486))) (q (q (w 0xc09b86ab0056 0x65602d8129013a 0x2c1fb809f13f9 0xf8412182e3032a) (w 0x1d0c1bb83790056 0x27409481370d56 0x2e044800300b6 0x2e00580510479)) (q (w 0x25dc230859707b5 0x1ba43c882bf01da 0x10ec45f4051809e 0x16e42038a1a80b7) (w 0x2814432818109a6 0x35c05685ec813b 0x69438386e9096a 0x1d043be87850342))))) (q (q (q (q (w 0xd7c04e842b0302 0x147c557409f86ce 0x165c24d84b30bae 0x35c469894b0682) (w 0x1d043c286e901da 0x2b2094c7910856 0x12d44bf85ed0236 0x27c094819d0e0e)) (q (w 0xd7c1b385ab0f22 0x203c4e38a070f12 0x19a442a86570d42 0x1d043be87850cca) (w 0x27604e842b0302 0x134c26784071455 0x10c204ec181013a 0x1de43c5866111e6))) (q (q (w 0x12d420380011422 0x6740d187070d8e 0xaec3c488ef0dd2 0x125c215809d00f2) (w 0x2762bc800b0efe 0x12c425684490095 0x1de41ce8063026e 0x225c00083e714c2)) (q (w 0x12e1b284590af2 0x289c00a89410f15 0x29c061846301ce 0x20c42488530cfa) (w 0x206c1f3887f0c76 0x26942188423073a 0x58c1178137056a 0x1dfc1b286e90af2)))) (q (q (q (w 0x10742fc8aaf0016 0x12c33284d10966 0x68c38386c7080e 0x1e24374819d034a) (w 0x1e1403c82bb08ea 0x604005877f0efa 0xfb200ac09d0f06 0x21fc25884ab00c6)) (q (w 0x289c4e080bb0186 0x189a03cc137149a 0x179c28886290b32 0x8ec1d083ab0a1e) (w 0xbbc1ad835d06be 0x108c061806308ba 0x10cc45f80a7149e 0xc8c03c878b0a36))) (q (q (w 0x43bc81370862 0x15e43a0877d0f0a 0x1e4442a889708b2 0x199402587890b56) (w 0x101c0c0801509a6 0x2c3bf809d0f06 0x66c0d8851a802b 0x2abc09b887f0862)) (q (w 0x5436381a700ee 0x15e4005809d0f06 0x21244c1401588b2 0x1ba43838a7914ea) (w 0x12e11781970322 0x8f200ac0150225 0x3c44244079871e 0x8bc03c817b02f2)))))) (q (q (q (q (q (w 0x28d203cc015009e 0x5402780790106 0x1e340e286c680f3 0x14dc31a8a9d040e) (w 0x197432b846b0cca 0x1e2c1d384d90dca 0x4dc3c18661096a 0x1e2427180010ef2)) (q (w 0x604005877f0b66 0x5fc08a800300f2 0x20c00a804f01e6 0x49c0d08aae813b) (w 0x3cc0bf809d0e0e 0x1e400a804f0106 0x175426c85da813b 0xa64185878b05da))) (q (q (w 0x165c45b80010ef2 0x1e3426988190cca 0x1b1c15d8a63080e 0x67c50e86e901da) (w 0x1e44271819d0342 0x13c2d98789120e 0x604005877f002a 0xad204fc09d00f2)) (q (w 0x12cc25a87830872 0x1e0c33080da815b 0x225c1ad839d121a 0x1b1c05684d10cca) (w 0x5fc03185e900ee 0xe3c218823f10ba 0x27c38380010ef2 0x138c03c8181013a)))) (q (q (q (w 0x8bc2bc8015009e 0x132a00ac00b0efe 0x14203cc6631132 0x5fc06a8145017a) (w 0x1e42f4817b1522 0x1e2c02d87830a3e 0x27cc13e80750422 0x218c1178009025e)) (q (w 0x1e241b285b10b52 0x2c3bf878f0b5e 0x182028c0151186 0x14ac050868d069e) (w 0x21740ef801d004e 0x98c10782430aee 0x1b1c3c68401038a 0xff42f48407080a))) (q (q (w 0x16bc005877f045e 0x14400a878f0b52 0x18dc26b8660803b 0x1c1c1d384b50f16) (w 0x5fc0c08127130a 0x1d043be878502fa 0x16c42d488630f22 0x1e3c2d7878906ca)) (q (w 0x54461800b0efe 0x21740418783003a 0x5cc383405b80a2 0x25c425a851f0302) (w 0x221c02d40799336 0x218c3c1807901aa 0x1e241b285b10b52 0x2c3bf878f0b5e))))) (q (q (q (q (w 0x16e00e80151186 0x221c43f808310b9 0x26f2028c05b00a2 0x3544b881810096) (w 0x7402d813700a2 0xd942d885a910c6 0x1dfc3c785af0f12 0x8f400a88c30016)) (q (w 0x6c32386648017 0x134c2f9866a802b 0x52c197401b812a 0xf0c1e9890a803b) (w 0x734562404b8146 0x71c2ad83ae80a3 0xdc29c89ec80b7 0x16bc2c3859109c2))) (q (q (w 0x1e9c06f812c812b 0x1ca04ec79b0dd6 0x23340eb409f864e 0xc2c17681a1028e) (w 0x25e44e240a1824e 0x113451f40ad8bae 0x39e10a86ba8187 0x832076c40512f5)) (q (w 0x13c401b411b8912 0x193c3f6412989e6 0x6560d2833c82e7 0x65e0fa88cd059d) (w 0x1244287853902ad 0x67e4f881e10a4e 0x197a0d1c163013d 0x6c6000875f1466)))) (q (q (q (w 0x90c0d382610731 0x2144014802b11e2 0x28cc25481350262 0x2244a780010962) (w 0x1bac28a84868367 0x13c4788181034a 0x4d442883770052 0x5c000879f12b6)) (q (w 0x22420e2c35d0632 0x1c409b81a508d2 0x253c0d98a4f038a 0xc6400b894307fa) (w 0xe7c00b41b38112 0x294449f80f70632 0x270c049805303d6 0x210c0be80b90052))) (q (q (w 0x253c0448319002e 0x1182029c0010f3e 0x71623c809381be 0x25f427189030a7d) (w 0x69c044880b0082 0x21540e2804f06ea 0x6cc28384d10cca 0x6044a183fd0342)) (q (w 0x5c02981a50dd6 0x44a7835d0632 0x22440788468841b 0x21540e2804f041a) (w 0x141c37584d10cca 0x14c0c081a1034a 0xd7418c80170002 0x6cc4a183fd129e))))))) (q (q (q (q (q (q (w 0x56446b405380e6 0x14b20acc029041e 0x13c1bf89710b56 0xa40ac89c301e2) (w 0x6041ae808901aa 0x5c0398071034a 0xe642ec41598632 0x2094171826109b6)) (q (w 0x270c01582450486 0x5640bf8887025e 0xff44a780891016 0x1cc03881a71286) (w 0x14e0298319002e 0x96417580b103cd 0x23c0cd824504c2 0x2243f58003127a))) (q (q (w 0x23c0dd415982da 0x66e0448243115a 0x74c1a983570841 0x98419987eb02b2) (w 0x5660b681a70336 0x1c40ac83010725 0x12a0acc319002e 0xc6400b802b104a)) (q (w 0xba433d8a6e8097 0x10841a9861d0422 0x84443582610666 0x12c52e8169079e) (w 0x221c09b812f1386 0x69c0d0815902fe 0x22418c801700e2 0x1040d088f08097)))) (q (q (q (w 0xef4428893d004e 0x3da0acc0010772 0x454448893d14fe 0x1c241ce879b14d2) (w 0x436487a5081a 0x3dc1d9842681ef 0x6040d081a50666 0x97c130825304b2)) (q (w 0x5a618c801702b2 0x1540cdc02710a1 0x40b4884302fa 0xc3402441698112) (w 0x126421814302aa 0x27429a85a90f51 0x74c027851501d6 0x224420680f30052))) (q (q (w 0x6040d081a50082 0xee41da853d0092 0x91402b885111c2 0x1e7c0f5825302d2) (w 0x1b2413087a50112 0x418c801704be 0x210c05c817c8083 0x29a43cd40498112)) (q (w 0x2e600081150262 0x1ea42d4886f0139 0x134c334880f11aa 0xa8c02785150b2e) (w 0x224405d80f10166 0xcd419986eb0172 0x10340c88049034a 0xe7402080cf0e12))))) (q (q (q (q (w 0x1e94044879f03d6 0x5c12f86c904c2 0x802020c0010632 0x13241ae87a911ea) (w 0x165c22981c509aa 0x3c405982a3009e 0x199444888550176 0x10340c280b90dd6)) (q (w 0x6040d283350666 0xe7406780490e12 0x1e94044879f03d6 0x5c12f86c904c2) (w 0xf4425980010632 0x66c47140b38082 0x2ee00083b90776 0x9142ef81d30379))) (q (q (w 0x2ec30e80f70842 0x22440c081a1034a 0x964130808902f6 0xf4418c801704be) (w 0x1ea205dc0b30082 0x143c3d085130c1a 0x74c1fe85670a22 0x5f429e85eb0052)) (q (w 0x127c0d082450cba 0x1e6c0a1885102b2 0x45425380550146 0x10425980b30176) (w 0x91c13081eb0f4a 0xe740448319002e 0x1762014c0010f3e 0x24f411382230146)))) (q (q (q (w 0x40ac88510436 0x15c1218319002e 0x10604480290482 0xfe43d280470aed) (w 0x1ea2023c3fd081a 0x144423785251316 0x76a02ac0010ae6 0x9dc01886150c46)) (q (w 0x298c081857d0512 0x415b88d5055e 0x16a41dc809c8063 0x16ac0f281c70436) (w 0xc43d480570002 0x1543d284210702 0x203c1e7862d006a 0x29742fd861910aa))) (q (q (w 0xd7433886650cd2 0x13c28a897109a6 0x2e444880d501e2 0x1b2438486eb008e) (w 0x6040d381a1034a 0x10400280a70092 0xa4121824103aa 0x224029839d0096)) (q (w 0xc6400b80730002 0x19842d588ee8053 0x39c17489db04f6 0x80417a40318422) (w 0xd612c82530666 0x8043e7852310d9 0x5c180858f0d4e 0x1e5c3e580350632)))))) (q (q (q (q (q (w 0xc6400b81610002 0x1e5c1808274806b 0xc417a40418002 0x59402082590666) (w 0x58418c8017006a 0x2092018c0010f2e 0x29340b7816d0752 0x7040b282f505f6)) (q (w 0x165c33b80010f2e 0x130415b881909d2 0x1e5c08580310faa 0x1bbc0d381810002) (w 0xc6400b8161034a 0x418087968063 0x175c2598814806b 0xbd4359829b1096))) (q (q (w 0x10628882030b82 0x165c51f81370b89 0xff424984151032 0x21b402085770ae6) (w 0xfc16a804f01be 0x130415b80351126 0x6840d381810faa 0x1f940b081a50dde)) (q (w 0x1e5c18c801704c2 0x5c00980310002 0x1cc01480310632 0x165c15b828a8053) (w 0x4c1fa84b30eee 0xc44373809b0602 0xc6400b80710302 0xc600083250ebe)))) (q (q (q (w 0x108c32f83b90361 0x37c31682f3006b 0x16bc2d98775009e 0x1b9c3bb82b7156e) (w 0x1d7c03881a70622 0x5c01883250002 0x3d401a40418632 0x16a402787750c5a)) (q (w 0x199442a80410b5a 0x60418886e7030a 0x1b140188773081a 0x43af8071034e) (w 0xc618c8017064a 0x12d432f83b91349 0x1c1401880358966 0x43af80710342))) (q (q (w 0xc61928319002e 0x9ac03d827b0eb5 0x1d9a020c2670666 0x1b9c23c847d13fe) (w 0x103c0a640478622 0x17f2024c301138a 0x13641fb8665073a 0x1dbc2a484db099e)) (q (w 0x16cc39185d50966 0x1ec13c82950cf6 0x1dd42d68049039a 0x1dc403881810eda) (w 0xc0401f8337008e 0x1262d880010ebe 0x1043b981d909f9 0x106000875f0602))))) (q (q (q (q (w 0x133c1d183ad12a5 0x4dc3b484b50386 0x1040db818b022a 0x1dac3b1873d056e) (w 0x1b140c083110dce 0x1c40d08705034e 0x43af83010ee2 0xc9418c8017008e)) (q (w 0x1042d487768083 0xc4024804f01be 0xc443738319002e 0x62c46c4041864a) (w 0x197c48989db01ba 0x37c02087750b72 0xc040238049009e 0x6040d087050062))) (q (q (w 0x1d9418880710dce 0xc9400b80290ebe 0xa603980010632 0x45409385d30e09) (w 0x1d72018c0010ebe 0x153430840418052 0x62a024c301066e 0x44c024804b8662)) (q (w 0x14e00480010ef2 0xee41f780150f05 0x92c0098756802b 0x44c0c0853f0a92) (w 0x15641f82bb01f2 0x1540a2801502fd 0x241c3c78053006a 0x43bc82bb0b52)))) (q (q (q (w 0x69c36383110dd2 0x3e408981a10e0e 0x34c22b859480a7 0x1d4062853d05f6) (w 0x156004883313e6 0x1e2428485710ead 0x543b385b308e2 0x17b421180550f1e)) (q (w 0xee41da83f30f06 0x1e1c0008779073a 0x19ac2f5879108fa 0x3e4089818102e2) (w 0x15443ab40158dd2 0x138c3c4853f0a12 0xb6202ac7910b66 0x13d405587830602))) (q (q (w 0x15e402a87810b6a 0x1df4000877901f2 0x14bc08981810e82 0x1e3c180807480ab) (w 0x19ac2f5801500aa 0x1b1c0c0803502e2 0x11f40d08707034e 0xc4437480530f22)) (q (w 0x43bc814502fe 0x1043bf80f90226 0x12c02480730052 0x44c00480010ef2) (w 0x56014804101f2 0x5442e814500fd 0x44c000877901f2 0x1cc01480410efe)))))))) (q (q (q (q (q (q (q (w 0x2140a2817e802b 0x1dfc0008779002a 0x10401480f90226 0x8cc04b401580e6) (w 0x170427f80ff0462 0x12615c811e806b 0x1640a480fd0131 0x3240248a9b051a)) (q (w 0x6e41d284e68093 0x14041588a9b051a 0x91c1188249066e 0x146406482f10092) (w 0x1e3c2d48791006a 0x174c03c842d084a 0xddc1bc87810f12 0xfdc1fd83fd06ba))) (q (q (w 0x17d42ff8679101e 0x19c43328669073a 0xaec0b881c3148e 0x5bc0088783096a) (w 0x5408a838f026e 0x69c0d086c70e0e 0x1dfc08986e90302 0x1de43c2877d0e82)) (q (w 0x402080f90622 0x1ca008c02900e6 0x4600880290016 0x93a00ac08110b9) (w 0x27b4308867b02a6 0x7d416940298602 0xcdc083868b0296 0xd618082370422)))) (q (q (q (w 0x216c0148547072d 0x14144368a6f052a 0xc04045803513da 0x5201ac31d02ca) (w 0x561f082450a0a 0x106405815107ed 0x28c48583d308fd 0x7ac14a82eb0082)) (q (w 0x59410883970486 0x18040b540418602 0x230c06c81151296 0xcbc2bc85b100ea) (w 0x1a2c0a586e90f22 0x217419b82b1020e 0x10403180870472 0x83c10883970b2e))) (q (q (w 0x1e1c0458035002a 0x59408981810602 0xca43ae8163063a 0x1dfc19380010ef2) (w 0x113a008c011064e 0x1442ae40158b4a 0xe4c0bf403588fe 0x12e27885228093)) (q (w 0xc72029c30b137d 0x15e0ba80558116 0x4202cc3210021 0x192c0084075953a) (w 0x1fe16e801080f3 0xa1a040c0450235 0x1f9c008408590e2 0x2260828010810f))))) (q (q (q (q (w 0x872045c10f0021 0x8a40c44097839a 0x9612e80248133 0x61a051c1c70449) (w 0x8440f340a78612 0x2ce11783108157 0x29a051c2550145 0x18bc02140a7839a)) (q (w 0x24e404a80c08087 0xe3204ac30105d6 0x21c426640b98276 0x24e436140bb8602) (w 0x82c01140c1863a 0x31644b8a1e8047 0x12c2064c2b701d9 0x1922067c4ad14be))) (q (q (w 0x1a1a069c825025e 0x150c40040e78856 0x4f2075c39d074e 0x13643d040ed84d6) (w 0x190c3c540f58f46 0x3e617d870281ef 0x5ec439808310a1 0x90c30481e481fb)) (q (w 0x1412f8077034e 0xadc288807e81ff 0x1afc0218718820b 0x1e3a021c7010e1a) (w 0xc04087c7bd0632 0x46e00087a705d6 0x1e3c05583250ee9 0x157c3fb82df021e)))) (q (q (q (w 0x46e08d80010f4e 0x1e9c08d8611021d 0x7c4335411b8002 0xcdc0c280eb048e) (w 0x1b6c3f784b514d2 0x69c09b810b0e3a 0x32c04f81810342 0x441f1878f0d26)) (q (w 0xb8417281150abe 0x43c08d80010f4e 0x200410889ec81d7 0x1c7436d87ef00ea) (w 0x6840d38775026e 0x1e3c3498325013e 0x46c08a80eb021e 0x2002075c0010f4e))) (q (q (w 0x5bc3f788ff00ea 0x43d38115026e 0x69c36d81a10e3a 0x1dd413080550d26) (w 0x3ac402878f064a 0x43d3887b0237 0x46c087411f821e 0x46e06f8086821f)) (q (w 0x943f087530ff6 0x10cc0a7803f0d16 0xb7c10882091126 0xd8c13081810fee) (w 0x13dc0d286fb023e 0x441f180010f4e 0x1e3c18c87bd034e 0x3ac40280550d26)))))) (q (q (q (q (q (w 0x1e3c18c87bd0c22 0x189408780010f4e 0x43e22881b681d7 0x118208fc3c503ad) (w 0x2672093c36508ee 0x12c4255839d0966 0x235c47988848277 0xc52885b30a16)) (q (w 0x1f603e821309ba 0x18ac4e2802906b1 0x29644eb40298422 0x97410b413d8486) (w 0x20920a1c52703c2 0x24a010c0270042 0x8444bc402788f6 0x21604285748127))) (q (q (w 0x5160e381f90795 0x3aa0a4c2610329 0x48c0de414d8b5e 0x16a40754123824a) (w 0x53e0c082a4824b 0x3aa0a8c4c302b9 0x19940b341558b62 0x16cc01241598d2a)) (q (w 0x29c169832f0286 0x1d437940258866 0x18cc4b586df014f 0xa541758115013e) (w 0x1ba418086f709fa 0x12cc4f281848287 0x24c12b89390a92 0x91c20681430422)))) (q (q (q (w 0x60412f86bd0df2 0x94c12c80bb06b2 0x25ac053414384c2 0x9d437b86bd035e) (w 0xffa053c6df022a 0xc040a1833b034e 0xa6c49c8153014e 0xcdc19d88cd051e)) (q (w 0x16d2053c3010286 0x941e386e1007e 0xcdc13a858f014e 0x21ea053c3010286) (w 0x50e0b780831066 0x203c4a581a30f21 0x604158816b0c06 0x165c08a80630676))) (q (q (w 0x13c13a8055072e 0xcdc43881650d16 0xffc03980d90602 0x102440c40d98b62) (w 0xac41cb878d0b2e 0xc0419d8181066e 0x1cfc3c886c700aa 0x13c438868b064e)) (q (w 0x1cc18083370b62 0x20cc27583d7057a 0x8ec06c887b0162 0x594436820f04ea) (w 0x252058c30110e2 0x7d417280bb0b46 0x3661808871032e 0x36412181430161))))) (q (q (q (q (w 0xcdc0b2886d041e 0x1dfa058c3010676 0x2c2034c6c700d2 0xc0419b81650b3a) (w 0x3e42d184de81b3 0x98412c82530176 0xfe206cc30101b2 0x5bc51f88b501a6)) (q (w 0x18ac01484a700ce 0xc04526815311e6 0x216c4a640679272 0x8441748a4d009a) (w 0x2864363404d8602 0x11cc069c057013e 0x5bc00c81af0222 0x6fc01081e3104a))) (q (q (w 0xa4c03388ef009a 0x8440a982e90a0a 0x24e41cb8549149a 0x91c06c8301006e) (w 0xd6419a818104be 0x6613082590176 0x6c50c821f0231 0x1b1c0348a9b03de)) (q (w 0x10643a087850f22 0x1cc0088057013e 0x27c431401b8656 0x6bc07d801b0043) (w 0xd744b8401b8302 0x2c4e1802d01be 0x1d4c30e804d807a 0x4dc0b6812f014e)))) (q (q (q (w 0x12cc0a9801b034a 0x6e0c0804f01b2 0x4bc05387530099 0x13c06c81a502da) (w 0x84069404d8302 0x15242ae834f009a 0x91c085801b1216 0xd640c0828504be)) (q (w 0x8e410785a50b2e 0xa541758979046e 0x6404982610602 0x10200dc2590176) (w 0x8dc00d830110e2 0x2ec00c89790472 0x270a00cc26104b2 0x5bc097824303c6))) (q (q (w 0xcec01288cd00aa 0x84400e859d041e 0x6419b858f0196 0x163c2da830101b2) (w 0x14200cc0d90032 0x6606c80190412 0x1dfc3c1861b0eb9 0x2a0a00dc78b0d8e)) (q (w 0xcdc0e682270d32 0x8618080510442 0x20dc110859f015d 0x2644aa40258602) (w 0x73418083390676 0xe1413780ae8083 0x1360e383011216 0x1a12028c0190621))))))) (q (q (q (q (q (q (w 0xf8c021801b00ea 0x151400882f70cbe 0x6bc4ed84c907a2 0x12cc0a985a10b1a) (w 0x994115804d0baa 0x6416b81b7094a 0x256408a80410302 0x84028802505d2)) (q (w 0x16a4169401b8602 0x71c01080510036 0x64340401b839a 0x115405a80d08043) (w 0x10616182a2804b 0x7ec0ff844d0b91 0x10405d8a3f0d4e 0x284175896b004a))) (q (q (w 0x30a012c30110e2 0x7fc29d85c91466 0x27140bb86a703f6 0xdc43880a10176) (w 0x1060098301072e 0x6dc19c81a704dd 0x9402081c9051e 0x960098301006e)) (q (w 0x1322020c9350119 0x2410c80411356 0x213c0bb82e5000a 0xdec0de404188a6) (w 0x5b430e85ab0826 0x25ac357812f02de 0x69c02082eb00f6 0x75c35381f303fa)))) (q (q (q (w 0x172c22980bb138a 0x8405080250b4a 0x641808871107e 0xc2012c5a90036) (w 0x92a018c769008e 0x1d5c17b83250e62 0x13c4b580310083 0x6042a480eb0026)) (q (w 0x1a9c134887103ae 0x6400d82eb0176 0x9440489c51216 0x6434083010b52) (w 0x2341f180108087 0x155402f815f035e 0x1400480b70432 0x9a4021884f05ca))) (q (q (w 0x2ec4e281d70d4e 0x9449c890b1012 0x6418088710b52 0x32c08740098036) (w 0x2552012c301138a 0x16d2021c33b08a2 0x255414d828f012a 0x13600483010672)) (q (w 0x1462d1827b0129 0x1d637c80df0f19 0x2363b783250f11 0x23404381ad1399) (w 0x69c33282f7112e 0x1d5c3408193080a 0x1d4c00c804f0022 0x24e02681810012))))) (q (q (q (q (w 0x101c03589cd010d 0x69c1b282f700f2 0x6040088055011a 0x21e25983b080f3) (w 0x1d4c02680790125 0x1360048019009e 0x1ec1978295072d 0x4dc16c80ce80f3)) (q (w 0x3342cc84448127 0xd7c06b845b0682 0x1e0c25a812d06ce 0x1d0402780eb0126) (w 0xe7426986690f0a 0x225c1f587910b5e 0x225c1ad84d30cca 0x1c1c20384d30cca))) (q (q (w 0x13418088710142 0x1ba4004804f0e7e 0x4400c875d00d6 0x25600c86810302) (w 0xce44aa80970085 0x6418086c7012a 0xca439240438012 0x1d740218071034e)) (q (w 0xd740ab40438032 0x640d38680812b 0x39c043864e812f 0x197a043c71f0e26) (w 0x21c405080870b72 0x16e437940878602 0x21c405080870dbe 0x10c00c804f0602)))) (q (q (q (w 0x3ac00487530302 0xda043c0510042 0x24c14a80dd0a76 0x84043896b13b6) (w 0x6c00c830100a2 0x7d404a89708043 0x149c1b5833707fa 0x8405d826b01da)) (q (w 0x60400d8301009e 0x860048753009a 0x8406f83250dcd 0x860218019009e) (w 0x1464af8521099d 0x21e42584cf104e 0xc0417583250061 0x209c0b940318302))) (q (q (w 0x474390407580ea 0x39407086e30dbe 0xcfc316897f0b0a 0x13c32f842b140a) (w 0x1fc204ac0eb0ea6 0x160c21586f311aa 0x25425989390b2e 0x13d4028866510aa)) (q (w 0x6c03c852f009a 0x1a9435983010032 0x1d40218097010e 0x84004875301d6) (w 0xc4139804f0302 0x21c402786810142 0x3ac02180190602 0x14ec15385d48063)))))) (q (q (q (q (q (w 0x4dc4b58093068a 0x94018822d035e 0x6c00c830100f2 0x16bc01080970012) (w 0x213a00dc071009a 0x6a012c0bf0b16 0xe200cc0190622 0x11c40888389003e)) (q (w 0x7e279841e8037 0x71c252863f1145 0x1ea018c013039a 0x15e45414039822e) (w 0x1362d980188087 0x1463bf87f905a1 0x14203ac09f0f21 0x15e42d34051864a))) (q (q (w 0x1ee41980ea80f3 0x1102043c5790501 0x15e414140938af2 0x25e2bc88ee812b) (w 0x1aa204cc5791069 0x15e44d740af8af2 0x2de2bc84ec816b 0xb1205dc57906d1)) (q (w 0x15e419740bf8af2 0x3362bc89c48187 0x45a067c579052d 0x15e406540d18af2) (w 0x2b62bc80ac8197 0x2aa04ec5790139 0x15e401a40ab8af2 0xa62bc8028806b)))) (q (q (q (w 0x29a00ec5790039 0x2c407540a78af2 0x19e2bc80668163 0x12ba01cc5790071) (w 0xc6400b40d38332 0xc1bb86aa802f 0x35e00b800a8007 0x24e405b808108e1)) (q (w 0x2c44d381b70536 0x210436a8261008a 0xac0b281df0106 0xcda015c0d701e6) (w 0x262417180b1003a 0x140b285ad1082 0x20c06b86d50056 0xba401286768103))) (q (q (w 0xac0408333046e 0x35c42086d50b5a 0xae04180f302fa 0x11c401e83510125) (w 0x200a002c005005a 0x135433287f1018a 0xf6085801109a2 0x17446a85811025)) (q (w 0x1a7434b884b101e 0x17642a488270aca 0x29c2cb803d0966 0x2394002835d0cee) (w 0x42c2d6800b02aa 0x4f4171824704b2 0xc01582450486 0x60436a81370c82))))) (q (q (q (q (w 0x5f406b81a71082 0x19a001c08301e6 0xba40aa84e3004a 0x84447f833304c2) (w 0x5f406b81a70006 0xe36a808301e6 0x28fa002c1bf13d9 0x22442bb849300f2)) (q (w 0x230416780f10406 0x16c46680bb01fe 0x4c3088301036e 0x1140aa85b30142) (w 0x2ac03d402584c2 0xc04438887b041e 0x9601280030c22 0x4bc09986450009))) (q (q (w 0x5c001c003004a 0xfc36140058016 0x1ac232813a804b 0x22240d386c7080e) (w 0x4400281370eba 0x72015c0710302 0xc040db827505aa 0x1a0418e81af04be)) (q (w 0x125430e802b00aa 0x1e2a015c071089a 0x1e0c039803d92ea 0xc4425f80050cda) (w 0x1c1c3c3802b0906 0x133c33286570022 0x1c40c084730966 0x1cc336803c8057)))) (q (q (q (w 0x43bc80110d02 0x13e411a403d8966 0x171c1f582070b66 0x144066878d0216) (w 0xc0400981a7048e 0xfc3ae8889036e 0x1a7c3c1803d000a 0x1e1c24083dd097e)) (q (w 0x43bc801107c6 0x195c44b86710bde 0x11cc25984cf0cca 0x1dea01ec1130302) (w 0x14600c80458212 0x43bc8707007a 0x40288778807b 0xc040f680be80a3))) (q (q (w 0x1b1a02ec005063a 0x69c2a4878d0496 0x1a04444890b0026 0x2024028805d0eba) (w 0x43bc8473007a 0xc7201ec1130302 0xc4408640518032 0x43bc80510016)) (q (w 0x26c228809880cf 0x1e0c06d8939036e 0x225c1f4839d134a 0x101c03584d30cca) (w 0x22242b181a70d8e 0x1de4239875d0d02 0x60400883e30002 0x16cc3c440738226))))))))) (q (q (q (q (q (q (q (w 0xa6c0db82470ac2 0x242c2cb80990a92 0x1402b831d0182 0x1e44033802b00e6) (w 0x11cc0008779007a 0x7b402580cc8057 0xf6180890b1012 0x2ba025c34f09dd)) (q (w 0x19e1aa83b7097e 0x90a028c0510d85 0x1e60f0825b00ee 0x44a03dc66509a5) (w 0x99c00b40818302 0x73c430855b1366 0x8a40a6805a8127 0x4942ad80930bb2))) (q (q (w 0x16c068801680b7 0xc6018801680b7 0x156c2ec861d0109 0xc402d831304ce) (w 0x16e25984d08063 0x1e84001c0030031 0x2163c48001013e 0x64049c0010e11)) (q (w 0x26e04f80808133 0x4245815b0a95 0x29e18a80190302 0x2ae0538001096d) (w 0x29c13f81810b85 0x18143a540a78156 0x53c0698ac9059a 0x2ae053818104fe)))) (q (q (q (w 0x26c053803f028d 0x53c0cc80aa8137 0x664048409b8136 0x24a048c09b029e) (w 0x29e0c781810cde 0x1b40bd81330125 0x60430280a70c62 0x60c0c78099031e)) (q (w 0x60415280910136 0x32036c09b01c6 0xc42006c00f0322 0xc4c187800d0ad6) (w 0x48403681810672 0x432006c06d020e 0x154007c19d0b66 0x684022406d8226))) (q (q (w 0x2460898055008b 0x293410881530159 0xc740d5806901b6 0xf8c08987250d02) (w 0x43bc830b0022 0x64c3328897001e 0x11cc036878d080a 0x44c008802b0102)) (q (w 0x1a60028888801f 0x1b60ce80a1021a 0xa431385970ced 0xc7402c84830a26) (w 0x144340805500ae 0x3c3c4809700da 0x1e1c04084730f22 0x43bc830b0226))))) (q (q (q (q (w 0x2c444400f8056 0x121400480510017 0x43bc800f0902 0x1a2004c7830f0e) (w 0x7a401a400f8342 0x3c34084c3016a 0x24408987870902 0x2400087790056)) (q (w 0x2402280508013 0x123a004c02b0226 0x1d741aa834f0166 0x1cc2d6800f8012) (w 0x2401584c7001e 0x674002848e801f 0xf40d4804a806b 0x1de401a831d098e))) (q (q (w 0xd3c01580010226 0x26007800906aa 0x3e04181e30489 0x294030834f03ed) (w 0x187c12180a30076 0x35c00c88888057 0x29e407e40358032 0x341b8403b834a)) (q (w 0x54425584b10966 0x18c364805f017a 0x5ec136817901fa 0x17940da82ae801b) (w 0x117c05480650afa 0x2154080803306b6 0xd9c2fd8619112e 0x25c440c86710cca)))) (q (q (q (w 0x1714203839d09a6 0x1e540c081a70d92 0x1bac15b80df0e8a 0x32019c3490076) (w 0x1c6c033803300fa 0x441a483730076 0x134a006c0010f52 0x1b24008854b080e)) (q (w 0x2154332803b8002 0x1bac38d82f3007b 0x5e407e80d501d2 0x11600087a904da) (w 0x69c0d285e10139 0x3453b80450302 0x1de4008837309ea 0xd2455785ab0002))) (q (q (w 0x78c016400d806a 0xd740818851005e 0x2744b885fb0262 0x101c33880df056e) (w 0xec364807d0dd6 0x6940b7816d0ea6 0x441b98181034e 0xa8a016c0010f52)) (q (w 0x143c29c830f0792 0x23c0f1800f03d6 0x214404a80c702fa 0xd742cb81010dfa) (w 0x14442fd8131026a 0x19c404e89711032 0x152c01d840700fe 0x443cf8aaf0d92)))))) (q (q (q (q (q (w 0x1bac15b80df0e36 0x3e00087790f52 0x1bc12081230055 0x97c03b80790c3e) (w 0x1de40168373001e 0x2142007caaf0002 0xce2015c131026a 0x3c083856b08ce)) (q (w 0xd242d5800d005a 0xd40008779155e 0x4094879e801b 0x73c0e581d10d06) (w 0x1a2a003c007001f 0x3c08f402d801e 0xfa444b807a801f 0x1e8406487a4805f))) (q (q (w 0x443bc86eb0f52 0x71c01140358002 0x11608381488047 0x4c56381050f51) (w 0xd940e2404b8002 0x5540a6804f0f42 0x402286eb0ef2 0xac019405f8022)) (q (w 0x21341e58951027e 0x29dc042819f001a 0x714502812706ba 0x8bc008804f01be) (w 0x1de401886eb04c2 0x15402284c50f52 0x29da015c0010026 0x14c41ce83a7095a)))) (q (q (q (w 0x15242e8814101ea 0x22dc2b9813f03c2 0x19940a287a30796 0x152c01d884d0096) (w 0x12340a3830f0d92 0xf8c01580251126 0xc437582610022 0x15402284c50ef2)) (q (w 0x15402f80010026 0x25441cd80068057 0x9840d38077091a 0x131401e802a800f) (w 0xc40038013008a 0xc02a80010ef2 0xc94374400380aa 0x4ea003c3110dce))) (q (q (w 0x1e0c2c281370846 0xe407b80db04e6 0x199441c88970d42 0xaec01784d3073a) (w 0x6041f1832500d6 0x440d382f7080e 0x1340aa8301000e 0xc44010805509c6)) (q (w 0xae001834d0916 0x81c1d389db0ed1 0x152426c85330a62 0x22dc1fa80370ee2) (w 0x134c40c86650b2e 0x1d740238777056e 0x554026808d0056 0x69c17b84070302))))) (q (q (q (q (w 0x4c18080070022 0xd3424583110042 0x122001c0550006 0x814043813b00c6) (w 0x4dc0c0830110f6 0xf8c0d3810b069a 0x1a0424580030022 0xd3401f81a7021e)) (q (w 0x1e00186810916 0x3bc2bf84230035 0x4e40de81af0d42 0x2e402981590542) (w 0x1b1c18d887b13da 0x97c12c8597003e 0x1f0c0db8397048e 0x2402b80710302))) (q (q (w 0xc0404b802901ee 0x142d9809f0006 0xa6c02e4009800e 0x32c1048397003a) (w 0x24009c3010006 0xc042d980970052 0x260038003000a 0xcf200dc2591099)) (q (w 0x763e183390932 0x6040d285ad0069 0x1c00185b3003a 0x1e00480250d86) (w 0x91c12f8a650d91 0xc00087a50022 0x7e0c080348013 0x6040d285b30069)))) (q (q (q (w 0xd34012801d0006 0x11a010c5ad0d86 0x10c2a48a190082 0x6dc17b824708a2) (w 0x1d5c188803f034e 0x1c40c080030d02 0xae01085ad0602 0x159c103824d0d29)) (q (w 0x30c1cb824712f2 0xc7c07b812b036e 0x21401485130026 0xc040018011012e) (w 0x77402c809f00ae 0xac0028075000e 0x162d985ad0042 0x15241f388230ac9))) (q (q (w 0x442a38541073a 0x175c0c0805a800f 0x3e18785a5001e 0x9c37581a5073d) (w 0x2154425800f0f52 0x1c3bc86950d3a 0x91c12f86c90812 0x44027808506ca)) (q (w 0x1440e6800d012e 0xc00087a50696 0x1e0028019069a 0x144c2a48a0f0f51) (w 0x102400380090aca 0x44123825f0d92 0xc3c00180010f4a 0x1440e6800d010a))))))) (q (q (q (q (w 0x1400c834d0696 0x41c161801e800f 0x3400383370676 0x14400181cd061e) (w 0x1e00280190696 0x153c15b80df0111 0x21412c83950dd6 0x1ea4067800d109a)) (q (w 0xd341a5804f00a2 0x643bc80030f4a 0x260038001000a 0x1bac08584790235) (w 0xe542468181001b 0x8c426802d031a 0xc00883e3010a 0x43bc804f00a2))) (q (q (w 0x6a007c019069a 0x16ac04b800f152e 0x641a680070012 0x94c00d4007800a) (w 0x340424009869a 0x16ac1ca8181034e 0xc00883e3031a 0x1de41a6804f00a2)) (q (w 0x212006c0010032 0x11e406f808b0b56 0x194c08381810dd6 0x13c006884d0f86) (w 0x1de400187a5069a 0x1400c80090002 0x1f0c08382d2801b 0xd84042400f838e)))) (q (q (q (w 0x153c15b80df0112 0x3c42683950dd6 0x144004800d0f52 0xc3d2834d009e) (w 0x400280190ef2 0x52c19b4009800e 0x2418780070006 0xd1c2cb844e801b)) (q (w 0xadc006825f0d92 0xc3d2834d0dd6 0x1ea400480070ef2 0x3600080050032) (w 0xd3408381a50039 0x3c00a800c801f 0xc00c80070012 0x62002c00500a2))) (q (q (w 0x222003c00502aa 0x49401a40098a9e 0x3c0028003029a 0x3600386c30302) (w 0xc3d280090f51 0x9402780df0562 0x1bac3bc800d003a 0x21400086c3001e)) (q (w 0x1c1a68005029a 0xb0c164884c8003 0x34329801d0002 0x2a000c007069a) (w 0x831d002e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h91 h95 h97 h112 h123 h125 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4159,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1010 82),(R u48 Z2016 48),Z3460⟩,⟨Z342,(R Z1285 u91 91),Z2252,Z3791⟩,⟨Z588,(R u126 Z1530 126),(R (R Z2620 u55 55) u59 59),Z3941⟩,⟨Z777,Z1799,(R (R Z2934 u59 59) u61 61),(R Z4039 u91 91)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1103 82),(R Z2063 u112 112),Z3619⟩,⟨Z402,(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3833⟩,⟨Z639,(R u63 (R u31 Z1568 31) 63),Z2670,Z3962⟩,⟨Z806,Z1855,(R u126 Z2997 126),Z4059⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1179 u95 95) u119 119),(R Z2115 u97 97),Z3688⟩,⟨(R u65 Z450 65),Z1432,Z2364,Z3897⟩,⟨Z668,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3983 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1901 u97 97),(R (R Z3096 u59 59) u64 64),Z4081⟩⟩,⟨⟨(R Z298 u66 66),Z1217,(R (R Z2195 u47 47) u59 59),Z3741⟩,⟨Z528,Z1479,(R Z2537 u97 97),Z3919⟩,⟨Z723,Z1752,(R (R Z2880 u55 55) u64 64),Z4019⟩,⟨Z950,(R u98 Z1950 98),Z3321,Z4121⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1051,Z2021,Z3495⟩,⟨Z346,(R u18 Z1297 18),Z2265,Z3803⟩,⟨Z598,(R u126 Z1535 126),(R u123 Z2634 123),Z3945⟩,⟨(R u48 Z787 48),(R u98 Z1827 98),(R u123 Z2941 123),(R Z4044 u91 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1113 82),Z2070,Z3641⟩,⟨(R u1 Z415 1),(R u31 Z1347 31),(R (R Z2323 u111 111) u125 125),Z3849⟩,⟨Z648,(R u63 (R u31 Z1573 31) 63),Z2691,Z3966⟩,⟨Z815,Z1867,(R u127 (R u123 Z3045 123) 127),Z4063⟩⟩,⟨⟨(R u65 Z225 65),Z1185,(R u98 Z2148 98),Z3710⟩,⟨Z460,Z1438,(R Z2377 u112 112),Z3902⟩,⟨Z693,(R u34 Z1720 34),Z2753,Z3987⟩,⟨(R u82 Z907 82),(R u34 Z1912 34),(R Z3123 u128 128),Z4104⟩⟩,⟨⟨Z309,Z1225,(R u123 Z2206 123),Z3760⟩,⟨Z539,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),(R Z3923 u91 91)⟩,⟨(R u31 Z741 31),Z1765,Z2897,Z4024⟩,⟨Z970,(R (R Z1982 u47 47) u55 55),Z3328,Z4127⟩⟩⟩,⟨⟨⟨Z88,Z1064,Z2041,Z3505⟩,⟨Z354,(R u82 Z1319 82),(R Z2272 u112 112),Z3809⟩,⟨Z615,Z1540,Z2647,Z3950⟩,⟨(R u48 Z792 48),(R u98 Z1837 98),(R u123 Z2953 123),(R Z4048 u91 91)⟩⟩,⟨⟨Z146,(R u31 Z1134 31),Z2083,Z3654⟩,⟨(R u1 Z424 1),Z1394,(R (R Z2328 u111 111) u125 125),Z3861⟩,⟨Z657,Z1644,(R (R Z2721 u55 55) u61 61),Z3974⟩,⟨(R Z826 u112 112),Z1877,(R u127 (R u123 Z3056 123) 127),Z4069⟩⟩,⟨⟨(R u65 Z233 65),Z1202,(R u98 Z2158 98),Z3721⟩,⟨(R Z507 u66 66),(R Z1443 u91 91),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3908⟩,⟨Z700,(R u98 Z1736 98),(R u126 Z2781 126),Z3997⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),(R u126 Z3223 126),Z4110⟩⟩,⟨⟨Z331,Z1234,(R Z2218 u111 111),Z3764⟩,⟨Z551,Z1500,(R u98 (R u82 Z2586 82) 98),Z3929⟩,⟨Z755,Z1779,(R (R Z2906 u119 119) u128 128),Z4029⟩,⟨(R u18 Z986 18),Z1991,Z3341,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1072,Z2056,Z3579⟩,⟨Z379,(R u82 Z1328 82),Z2281,Z3829⟩,⟨Z624,(R u63 (R u31 Z1560 31) 63),Z2656,Z3956⟩,⟨(R u48 Z796 48),(R u98 Z1841 98),Z2968,Z4054⟩⟩,⟨⟨(R Z190 u66 66),Z1158,Z2103,Z3682⟩,⟨(R u65 Z443 65),Z1410,(R u48 Z2344 48),Z3875⟩,⟨Z663,(R (R Z1655 u95 95) u128 128),Z2733,Z3978⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,Z3085,Z4074⟩⟩,⟨⟨Z249,Z1213,Z2170,Z3735⟩,⟨Z518,(R u31 Z1448 31),Z2499,Z3914⟩,⟨Z718,(R u98 Z1742 98),(R u126 Z2793 126),Z4008⟩,⟨Z938,(R u98 Z1943 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4117⟩⟩,⟨⟨Z335,Z1267,(R u48 Z2230 48),Z3784⟩,⟨(R Z563 u91 91),Z1514,Z2604,Z3936⟩,⟨(R (R Z773 u95 95) u111 111),Z1791,Z2912,(R Z4034 u91 91)⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3430,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),Z2018,Z3463⟩,⟨Z343,(R Z1287 u91 91),Z2253,Z3793⟩,⟨Z590,Z1532,Z2624,Z3942⟩,⟨(R u48 Z781 48),(R u34 Z1803 34),(R (R Z2935 u59 59) u61 61),(R Z4040 u91 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1107 82),Z2064,Z3620⟩,⟨Z403,Z1337,Z2307,Z3835⟩,⟨Z645,(R u63 (R u31 Z1569 31) 63),Z2673,Z3963⟩,⟨Z808,Z1860,(R u126 Z2998 126),Z4060⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1180 u95 95) u119 119),Z2117,Z3704⟩,⟨(R u65 Z452 65),Z1433,(R u126 Z2365 126),Z3899⟩,⟨Z669,(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),(R Z3984 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1903 u97 97),(R u123 Z3100 123),Z4083⟩⟩,⟨⟨Z300,Z1218,(R (R Z2196 u47 47) u59 59),Z3756⟩,⟨Z531,Z1481,(R Z2538 u97 97),Z3920⟩,⟨Z724,Z1754,(R (R Z2881 u55 55) u64 64),Z4020⟩,⟨Z962,Z1958,Z3323,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1053,(R u48 Z2028 48),Z3496⟩,⟨Z348,(R u18 Z1305 18),Z2269,Z3805⟩,⟨Z603,(R u126 Z1536 126),(R u123 Z2635 123),Z3946⟩,⟨Z788,(R u98 Z1828 98),(R u123 Z2942 123),(R Z4045 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),Z2076,Z3647⟩,⟨(R u1 Z417 1),(R u31 Z1352 31),(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z650,Z1606,Z2697,Z3969⟩,⟨Z817,Z1868,(R u127 (R u123 Z3049 123) 127),Z4065⟩⟩,⟨⟨(R u65 Z227 65),Z1192,(R u98 Z2151 98),Z3716⟩,⟨Z471,Z1440,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3903⟩,⟨Z694,(R u34 Z1723 34),Z2756,Z3988⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),(R u126 Z3220 126),Z4107⟩⟩,⟨⟨Z310,Z1226,(R u123 Z2210 123),Z3761⟩,⟨Z543,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨(R Z746 u47 47),Z1769,Z2898,Z4026⟩,⟨(R u18 Z972 18),(R (R Z1983 u47 47) u55 55),Z3335,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1065,Z2043,Z3543⟩,⟨Z375,(R u82 Z1322 82),(R Z2274 u112 112),Z3823⟩,⟨Z617,(R u126 Z1541 126),Z2652,Z3951⟩,⟨(R u48 Z793 48),(R u98 Z1838 98),(R u123 Z2954 123),Z4050⟩⟩,⟨⟨Z158,(R u31 Z1146 31),Z2089,Z3670⟩,⟨(R u65 Z434 65),Z1400,Z2329,Z3863⟩,⟨Z658,Z1646,(R (R Z2722 u55 55) u61 61),Z3975⟩,⟨(R Z829 u112 112),Z1880,(R u127 (R u123 Z3061 123) 127),Z4071⟩⟩,⟨⟨(R u65 Z237 65),Z1210,(R u98 Z2160 98),Z3722⟩,⟨(R Z511 u66 66),(R Z1444 u91 91),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3911⟩,⟨Z701,(R u98 Z1737 98),Z2783,Z3998⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4111⟩⟩,⟨⟨Z332,Z1235,Z2223,Z3765⟩,⟨Z556,Z1506,(R u98 (R u82 Z2587 82) 98),Z3930⟩,⟨Z761,Z1782,(R (R Z2907 u119 119) u128 128),Z4030⟩,⟨(R u82 Z997 82),Z1997,Z3395,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1074,(R Z2059 u112 112),Z3582⟩,⟨Z388,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3830⟩,⟨Z625,(R u63 (R u31 Z1562 31) 63),Z2657,Z3957⟩,⟨(R u48 Z797 48),Z1850,Z2969,Z4055⟩⟩,⟨⟨(R Z191 u66 66),Z1167,Z2109,Z3683⟩,⟨(R u65 Z446 65),Z1413,(R u126 Z2361 126),Z3881⟩,⟨Z664,(R (R Z1656 u95 95) u128 128),Z2736,Z3979⟩,⟨(R u82 (R u65 Z859 65) 82),Z1893,(R (R Z3092 u59 59) u64 64),Z4075⟩⟩,⟨⟨Z261,Z1214,Z2185,Z3737⟩,⟨Z519,(R u31 Z1459 31),Z2511,Z3915⟩,⟨Z720,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2794 126),Z4012⟩,⟨Z940,(R u98 Z1944 98),Z3317,Z4118⟩⟩,⟨⟨Z336,Z1268,Z2233,Z3786⟩,⟨Z565,Z1527,(R (R Z2615 u55 55) u59 59),Z3937⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1793 u97 97),Z2920,(R Z4035 u91 91)⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3439,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,(R u48 Z2019 48),Z3488⟩,⟨Z344,Z1288,Z2257,Z3799⟩,⟨Z591,(R u126 Z1533 126),(R u123 Z2629 123),Z3943⟩,⟨(R u48 Z784 48),Z1824,(R (R Z2938 u59 59) u61 61),(R Z4042 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1108 82),Z2065,Z3632⟩,⟨Z404,(R u31 Z1342 31),Z2309,Z3840⟩,⟨Z646,(R u63 (R u31 Z1571 31) 63),Z2678,(R Z3964 u91 91)⟩,⟨Z809,Z1861,(R u126 Z3004 126),Z4061⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1181 u95 95) u119 119),Z2140,Z3706⟩,⟨Z455,Z1436,(R u126 Z2374 126),Z3900⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R Z2751 u125 125),Z3985⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),(R u123 Z3101 123),Z4097⟩⟩,⟨⟨Z304,Z1222,(R u123 Z2199 123),Z3758⟩,⟨Z532,Z1490,(R Z2539 u97 97),Z3921⟩,⟨(R u31 Z736 31),Z1763,(R (R Z2883 u55 55) u64 64),Z4022⟩,⟨(R Z967 u91 91),Z1971,Z3325,Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1058,(R u48 Z2031 48),Z3498⟩,⟨Z349,(R u18 Z1306 18),(R Z2270 u112 112),Z3806⟩,⟨Z610,Z1538,(R u123 Z2640 123),Z3947⟩,⟨Z789,(R u98 Z1829 98),Z2947,(R Z4046 u91 91)⟩⟩,⟨⟨Z139,(R u82 Z1120 82),Z2077,Z3651⟩,⟨(R u1 Z420 1),(R u31 Z1358 31),(R (R Z2326 u111 111) u125 125),Z3858⟩,⟨Z654,(R Z1632 u64 64),Z2699,Z3970⟩,⟨Z820,Z1872,(R u127 (R u123 Z3050 123) 127),Z4067⟩⟩,⟨⟨(R u65 Z231 65),Z1198,(R u98 Z2154 98),Z3718⟩,⟨Z472,(R Z1441 u91 91),(R u48 (R Z2457 u47 47) 48),Z3906⟩,⟨Z695,(R u34 (R Z1729 u2 2) 34),Z2757,Z3994⟩,⟨(R u82 Z910 82),Z1929,(R u126 Z3221 126),Z4108⟩⟩,⟨⟨Z328,Z1228,(R u123 Z2212 123),Z3762⟩,⟨Z545,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3925⟩,⟨Z751,Z1777,Z2901,Z4027⟩,⟨(R u18 Z974 18),(R (R Z1984 u47 47) u55 55),Z3337,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1069,Z2044,Z3559⟩,⟨Z377,(R u82 Z1323 82),(R Z2275 u112 112),Z3826⟩,⟨Z618,(R u126 Z1542 126),Z2653,Z3954⟩,⟨Z794,(R u98 Z1839 98),(R Z2963 u125 125),Z4051⟩⟩,⟨⟨Z159,(R Z1152 u55 55),Z2097,Z3675⟩,⟨(R u65 Z437 65),Z1401,(R u48 Z2333 48),Z3866⟩,⟨Z659,Z1649,(R (R Z2724 u55 55) u61 61),Z3976⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R u123 (R Z3068 u91 91) 123),Z4072⟩⟩,⟨⟨(R u65 Z238 65),Z1211,(R u98 Z2161 98),Z3724⟩,⟨Z512,(R Z1445 u91 91),(R (R u48 Z2461 48) u64 64),Z3912⟩,⟨Z705,(R u98 Z1739 98),(R u126 Z2787 126),Z4004⟩,⟨Z917,(R u98 Z1938 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4112⟩⟩,⟨⟨Z333,Z1256,(R u48 Z2228 48),Z3773⟩,⟨(R Z561 u91 91),Z1508,Z2594,Z3933⟩,⟨(R Z771 u95 95),Z1789,(R (R Z2909 u119 119) u128 128),Z4031⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3399,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1094 18),(R Z2061 u112 112),Z3589⟩,⟨Z399,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3831⟩,⟨Z627,(R u63 (R u31 Z1563 31) 63),Z2664,Z3958⟩,⟨Z804,Z1852,(R Z2990 u62 62),Z4057⟩⟩,⟨⟨(R Z193 u66 66),(R Z1176 u95 95),(R Z2112 u97 97),Z3684⟩,⟨(R u65 Z447 65),Z1414,Z2362,Z3895⟩,⟨Z666,(R (R Z1657 u95 95) u128 128),Z2745,Z3981⟩,⟨(R u82 (R u65 Z862 65) 82),Z1894,(R (R Z3093 u59 59) u64 64),Z4076⟩⟩,⟨⟨Z262,Z1215,(R (R Z2191 u47 47) u59 59),Z3738⟩,⟨Z521,(R Z1472 u61 61),Z2513,Z3916⟩,⟨Z721,Z1746,Z2802,(R Z4017 u91 91)⟩,⟨Z941,(R u98 Z1948 98),Z3318,Z4119⟩⟩,⟨⟨Z340,Z1280,(R u48 Z2242 48),Z3787⟩,⟨Z567,Z1528,(R (R Z2616 u55 55) u59 59),Z3938⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1794 u97 97),Z2922,(R Z4036 u91 91)⟩,⟨(R u82 Z1008 82),Z2011,Z3445,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4165,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u48 Z2020 48),Z3489⟩,⟨Z345,(R u18 Z1290 18),Z2258,Z3801⟩,⟨Z597,Z1534,Z2630,(R Z3944 u91 91)⟩,⟨(R u48 Z786 48),(R u98 Z1826 98),(R u123 Z2940 123),(R Z4043 u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1109 82),Z2067,Z3639⟩,⟨Z406,Z1344,Z2311,Z3848⟩,⟨Z647,(R u63 (R u31 Z1572 31) 63),Z2680,Z3965⟩,⟨Z811,Z1866,Z3015,Z4062⟩⟩,⟨⟨(R u1 Z212 1),Z1182,(R u98 Z2145 98),Z3708⟩,⟨Z459,Z1437,(R u126 Z2375 126),(R Z3901 u91 91)⟩,⟨Z692,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z3986⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R u123 Z3106 123),Z4103⟩⟩,⟨⟨Z307,Z1223,(R u123 Z2204 123),Z3759⟩,⟨Z533,(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3922⟩,⟨(R u31 Z738 31),Z1764,(R (R Z2884 u55 55) u64 64),Z4023⟩,⟨(R Z969 u91 91),(R (R Z1979 u47 47) u55 55),Z3327,Z4126⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1063,Z2040,Z3500⟩,⟨Z353,(R u82 Z1316 82),(R Z2271 u112 112),Z3808⟩,⟨Z614,(R u126 Z1539 126),(R Z2643 u119 119),Z3949⟩,⟨(R u48 Z790 48),(R u98 Z1836 98),Z2948,(R Z4047 u91 91)⟩⟩,⟨⟨Z141,Z1129,Z2080,Z3652⟩,⟨(R u1 Z421 1),(R Z1365 u59 59),(R Z2327 u125 125),Z3860⟩,⟨Z656,Z1643,Z2700,Z3971⟩,⟨(R Z825 u112 112),Z1875,(R u127 (R u123 Z3055 123) 127),Z4068⟩⟩,⟨⟨(R u65 Z232 65),Z1201,(R u98 Z2157 98),Z3719⟩,⟨Z491,(R Z1442 u91 91),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3907⟩,⟨Z697,(R u98 Z1735 98),Z2769,Z3996⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),(R u126 Z3222 126),Z4109⟩⟩,⟨⟨Z329,Z1231,(R u123 Z2216 123),Z3763⟩,⟨Z547,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3928⟩,⟨Z752,Z1778,Z2904,Z4028⟩,⟨(R u18 Z985 18),Z1988,Z3339,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1071,Z2047,Z3560⟩,⟨Z378,(R u82 Z1325 82),Z2276,Z3828⟩,⟨Z622,(R u63 (R u31 Z1557 31) 63),Z2655,Z3955⟩,⟨(R u48 Z795 48),(R u98 Z1840 98),Z2965,Z4053⟩⟩,⟨⟨(R Z189 u66 66),Z1156,Z2102,Z3680⟩,⟨(R u65 Z440 65),Z1404,(R u48 Z2342 48),Z3868⟩,⟨Z660,(R (R Z1654 u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,Z3071,Z4073⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R u98 Z2163 98),Z3733⟩,⟨Z516,Z1447,Z2488,Z3913⟩,⟨Z713,(R u98 Z1740 98),(R u126 Z2788 126),Z4007⟩,⟨Z935,(R u98 Z1942 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4114⟩⟩,⟨⟨Z334,Z1260,(R u48 Z2229 48),Z3774⟩,⟨(R Z562 u91 91),Z1512,Z2597,Z3935⟩,⟨(R Z772 u111 111),Z1790,(R (R Z2910 u119 119) u128 128),Z4032⟩,⟨(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),Z3427,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1095 18),(R Z2062 u112 112),Z3613⟩,⟨Z400,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3832⟩,⟨Z628,(R u63 (R u31 Z1566 31) 63),Z2665,Z3959⟩,⟨Z805,Z1854,(R u126 Z2992 126),Z4058⟩⟩,⟨⟨Z194,(R (R Z1177 u95 95) u119 119),(R Z2114 u97 97),Z3686⟩,⟨(R u65 Z449 65),Z1415,(R u126 Z2363 126),Z3896⟩,⟨Z667,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1900 u97 97),(R (R Z3094 u59 59) u64 64),Z4077⟩⟩,⟨⟨(R Z296 u66 66),Z1216,(R (R Z2193 u47 47) u59 59),Z3739⟩,⟨Z522,Z1478,Z2525,Z3918⟩,⟨Z722,Z1751,Z2859,Z4018⟩,⟨Z949,(R u98 Z1949 98),Z3319,Z4120⟩⟩,⟨⟨Z341,(R Z1283 u91 91),Z2243,Z3789⟩,⟨Z573,Z1529,(R (R Z2619 u55 55) u59 59),Z3940⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1796 u97 97),(R (R Z2933 u59 59) u61 61),(R Z4038 u91 91)⟩,⟨(R u82 Z1009 82),Z2015,Z3458,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

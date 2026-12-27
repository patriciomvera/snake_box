import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 14362001475) (lf 548871) (lf 548871)) (lf 58827831861259) (lf 63228026183699) (lf 3195139)) (node (lf 43433863553039) (lf 106114751733905) (lf 66526963769369) (lf 3260741)) (node (lf 14429642887) (lf 1482909) (lf 893029) (lf 3309943)) (node (lf 53328528777233) (lf 129206375243915) (lf 16175194287) (lf 14630469662))) (node (node (node (lf 9597689991) (lf 14362083414) (lf 9597689991) (lf 9597689991)) (lf 7315234859) (lf 6241820755) (lf 3277077)) (node (lf 927820697673220230) (lf 133603213615283) (lf 1558296054712647754) (lf 3162451)) (node (lf 972861642219094152) (lf 827469) (lf 130857051930790) (lf 9664225296)) (node (lf 811043) (lf 14832738507) (lf 1990771) (lf 14362632278))) (node (node (node (lf 900812294115631238) (lf 16643981408) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360112928808026126) (lf 5973401671) (lf 3195173)) (node (lf 5570207763) (lf 11946737814) (lf 53332555817037) (lf 3440993)) (node (lf 102814874558611) (lf 13893165191) (lf 59930565173323) (lf 113259898847256)) (node (lf 1482921) (lf 122609439695047) (lf 136905641320661) (lf 11677491246))) (node (node (lf 13624500363) (lf 35737416605713) (lf 122609976533143) (lf 3309875)) (node (lf 86321931657363) (lf 12550824091) (lf 122610177982670) (lf 3539307)) (node (lf 1288047087694561294) (lf 14027399305) (lf 13429720636300764741676) (lf 117658213859356)) (node (lf 3288670247) (lf 62128917192781) (lf 13872496542763149099064) (lf 12483076154)))) (node (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 133605361361107) (lf 3326211)) (node (lf 25840603750407) (lf 8855301943827497320616) (lf 136903762043081) (lf 3211591)) (node (lf 48929945346057) (lf 175926222979120) (lf 15638225063) (lf 3187075)) (node (lf 53330676293649) (lf 129207314768011) (lf 1958095) (lf 16107044894))) (node (node (node (lf 11208351879) (lf 133055269191766) (lf 11208351879) (lf 11208351879)) (lf 1417387) (lf 6241820693) (lf 3424537)) (node (lf 82209907429036952849072140) (lf 133603213598867) (lf 122610379350227) (lf 3539287)) (node (lf 17044376608787) (lf 1745097) (lf 13282196222757233557544) (lf 9664462864)) (node (lf 1859747) (lf 15906513101) (lf 13651113095330339110962) (lf 1335392))) (node (node (node (lf 1812062219) (lf 16643981413) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 5839151127) (lf 3326245)) (node (lf 3422773267) (lf 66524816023605) (lf 12839352759550854397980) (lf 3539297)) (node (lf 120409073868947) (lf 5973286983) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 1324080283297005574) (lf 8191291231262545068174) (lf 16712114389) (lf 11677728814))) (node (node (lf 9887797121271134789642) (lf 106114751783085) (lf 999917878962077846) (lf 3473723)) (node (lf 1237015) (lf 12953542813) (lf 53332287299617) (lf 3285391)) (node (lf 18144022470673) (lf 50033081294923) (lf 132507057873069) (lf 128653330300956)) (node (lf 7046897705) (lf 132505178595533) (lf 16712106200) (lf 136351925076026)))) (node (node (node (node (lf 89070240874630) (lf 119860592590926) (lf 89070240874630) (lf 89070240874630)) (lf 102816082649227) (lf 133605092909203) (lf 3547567)) (node (lf 96216999387275) (lf 8855301943827363070096) (lf 136903761928345) (lf 3195211)) (node (lf 84628054252200188107210772) (lf 12953460897) (lf 16040878279) (lf 83572547584016)) (node (lf 106113677861009) (lf 1679437) (lf 1657386792527921232) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 14295916693) (lf 3522845)) (node (lf 6493974569610265067656) (lf 3825639445) (lf 999920078253867210) (lf 3391835)) (node (lf 32437539397651) (lf 12027628456416746422278) (lf 16712016073) (lf 136349106503696)) (node (lf 434217) (lf 1695823) (lf 133605898215603) (lf 16107044899))) (node (node (node (lf 10403029131) (lf 133057014022256) (lf 10403029131) (lf 10403029131)) (lf 1071953480082833550) (lf 119311441748167) (lf 3326247)) (node (lf 12013707411) (lf 11511308765289616048152) (lf 121510733389981) (lf 3178857)) (node (lf 981886983751221386) (lf 7047159881) (lf 129207851638955) (lf 10469228572)) (node (lf 11342766215) (lf 8781650092016033906830) (lf 991319) (lf 133052584837166))) (node (node (lf 112710479093899) (lf 97318524493969) (lf 53332287348809) (lf 3375425)) (node (lf 47830836371475) (lf 12550774941) (lf 1585320401054597152) (lf 3506545)) (node (lf 35736342749209) (lf 58829174300683) (lf 16175177933) (lf 286750)) (node (lf 15637749927) (lf 132505178595473) (lf 2007277) (lf 119859653066816)))) (node (node (node (node (lf 4764852231) (lf 131955220676686) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 1089990970819895442) (lf 3457297)) (node (lf 113811198713999) (lf 11289920812058490978322) (lf 1794139) (lf 3457359)) (node (lf 119307280507017) (lf 680003) (lf 130857454813382) (lf 10939924496)) (node (lf 105563922038928) (lf 5436448781) (lf 1085498367919587536) (lf 1335363))) (node (node (node (lf 84122371432583) (lf 827488) (lf 84122371432583) (lf 84122371432583)) (lf 26941189349391) (lf 16443482325) (lf 3473695)) (node (lf 7674638256168252850312) (lf 2007221) (lf 990912328639266970) (lf 3244381)) (node (lf 50031738740763) (lf 14430052551) (lf 136905372803241) (lf 95667712540696)) (node (lf 10773348927599370633250) (lf 1504246261309030414) (lf 133605831098546) (lf 16643981347))) (node (node (lf 11476787339) (lf 35737416622121) (lf 119311441649815) (lf 3457327)) (node (lf 12013756563) (lf 172627285393434) (lf 995415378645057692) (lf 3359083)) (node (lf 10478164982626875817996) (lf 15638012103) (lf 1071985919098699946) (lf 102265050841116)) (node (lf 1433767) (lf 53331750412361) (lf 8121032793) (lf 113262180548666))) (node (node (lf 1171471) (lf 132503030849681) (lf 66526963769429) (lf 3547567)) (node (lf 10268893319) (lf 1581237) (lf 16309379299) (lf 3277173)) (node (lf 53330676293663) (lf 129206509478091) (lf 1080994218401956012) (lf 12885426206)) (node (lf 1400875) (lf 941365585509941392) (lf 1958111) (lf 131954281152576))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469699) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 102158438002440724053245970) (lf 3227907)) (node (lf 25840603750411) (lf 132504104607913) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 963853893275631750) (lf 1417373) (lf 958565) (lf 3342711)) (node (lf 53330676293661) (lf 129207314800843) (lf 1958123) (lf 786462))) (node (node (node (lf 11208302727) (lf 14362124374) (lf 11208302727) (lf 11208302727)) (lf 3288702989) (lf 7852433491) (lf 3162391)) (node (lf 927837190347636870) (lf 12550824083) (lf 1558296054712647706) (lf 3277139)) (node (lf 972865490711134344) (lf 827477) (lf 1908841) (lf 113259361976336)) (node (lf 1368227) (lf 15906480331) (lf 7718330451) (lf 14630469667))) (node (node (node (lf 900812294652502150) (lf 15704342629) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524510375) (lf 48934106488855) (lf 3227941)) (node (lf 1812127763) (lf 1360022) (lf 53332555816989) (lf 3473761)) (node (lf 120407060603027) (lf 14430036103) (lf 59930564976683) (lf 117657945423896)) (node (lf 1482925) (lf 113813078204559) (lf 136905641320629) (lf 113261375242286))) (node (node (lf 7453250302387237781643) (lf 62126769446957) (lf 999917878962176198) (lf 3211577)) (node (lf 99516339658901) (lf 102816283967642) (lf 53332555800657) (lf 3244397)) (node (lf 1288046537603203086) (lf 15638143177) (lf 13429734148748914294828) (lf 119857237147676)) (node (lf 2751782921) (lf 62128917192777) (lf 136905641238745) (lf 128655343566906)))) (node (node (node (node (lf 1204363) (lf 16241279043) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 133604958691475) (lf 3350935)) (node (lf 43432789794823) (lf 8855234388183685070992) (lf 119311441666201) (lf 3293511)) (node (lf 48932092846103) (lf 175926222979104) (lf 16040927431) (lf 3219847)) (node (lf 88521223381137) (lf 981897982156300426) (lf 1958063) (lf 16241279006))) (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 14564368595) (lf 3277083)) (node (lf 82209907429036952849072136) (lf 8929061900174174208146) (lf 121510733439131) (lf 3178841)) (node (lf 17044376608779) (lf 1745101) (lf 16712081641) (lf 128652524994576)) (node (lf 368675) (lf 15906611405) (lf 134706483716307) (lf 1335397))) (node (node (node (lf 2885902347) (lf 131957099724906) (lf 2885902347) (lf 2885902347)) (lf 792729753094504590) (lf 5839052823) (lf 3162407)) (node (lf 5570256915) (lf 35737953443865) (lf 14832853205) (lf 3162467)) (node (lf 120409073868939) (lf 7047028807) (lf 1630361895557480490) (lf 131951596797976)) (node (lf 11745435815) (lf 8781587041621250719886) (lf 16712114357) (lf 11677769774))) (node (node (lf 86321394720907) (lf 97318524526737) (lf 999917328870719638) (lf 3506491)) (node (lf 17044108140563) (lf 1581243) (lf 1585320401323098192) (lf 3375473)) (node (lf 35736342749213) (lf 58829174317131) (lf 15906726093) (lf 131951865233436)) (node (lf 7046766601) (lf 114912858316945) (lf 136905574121688) (lf 12885450816)))) (node (node (node (node (lf 2617319431) (lf 13825212494) (lf 2617319431) (lf 2617319431)) (lf 129205167055019) (lf 133605361344659) (lf 3211529)) (node (lf 113809185431691) (lf 1466419) (lf 1117012018962530504) (lf 3244363)) (node (lf 119307280507029) (lf 12953452704) (lf 16040878247) (lf 85771570872336)) (node (lf 88521156264080) (lf 5436448843) (lf 1657386792527921200) (lf 12482723875))) (node (node (node (lf 7305658333200028598407) (lf 131956025983066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417357) (lf 14832836821) (lf 3359007)) (node (lf 7674566190327676371080) (lf 1482931) (lf 8191345281055680184474) (lf 3473755)) (node (lf 50031738724379) (lf 12027664485213765386246) (lf 16712016041) (lf 85772107743256)) (node (lf 827433) (lf 44535523139599) (lf 134156727894226) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 1071952929991475342) (lf 119311441748119) (lf 3309867)) (node (lf 10403111059) (lf 1531963) (lf 14832853149) (lf 3211625)) (node (lf 1286173) (lf 5973286921) (lf 1071986469458690250) (lf 10469269532)) (node (lf 1384615) (lf 1712209) (lf 942167) (lf 136351119769646))) (node (node (lf 112710479126669) (lf 132503030849705) (lf 66526963769431) (lf 3473729)) (node (lf 47830836371463) (lf 1532077) (lf 1859683) (lf 3539313)) (node (lf 53328528793625) (lf 99739700883462732043010058) (lf 16175177901) (lf 1335326)) (node (lf 15637815465) (lf 132505178579089) (lf 2007261) (lf 12885688384)))) (node (node (node (node (lf 2617434119) (lf 133054732320846) (lf 2617434119) (lf 2617434119)) (lf 8633859947400709554314) (lf 1089990970954113170) (lf 3490065)) (node (lf 113811198697611) (lf 12550840499) (lf 51133398278219) (lf 3490127)) (node (lf 720660063086346376) (lf 811075) (lf 130857454813350) (lf 95667175669776)) (node (lf 319523) (lf 7315628109) (lf 1085498367919587504) (lf 13825064995))) (node (node (node (lf 92918464454791) (lf 15704342624) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899417126) (lf 9003002018649834406036) (lf 3490079)) (node (lf 7674638256168252833928) (lf 12013854871) (lf 999919527894007962) (lf 3318163)) (node (lf 50031738707987) (lf 13490512007) (lf 136904835670185) (lf 102264782405656)) (node (lf 1384611) (lf 1504245711217672206) (lf 2007157) (lf 16644333688))) (node (node (lf 13624270987) (lf 35737416622097) (lf 122609976631495) (lf 3506479)) (node (lf 14161240211) (lf 172627285327898) (lf 14967070935) (lf 3391851)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 1941613) (lf 105563585773596)) (node (lf 11745419399) (lf 62128917192783) (lf 8121032761) (lf 117660227125306))) (node (node (lf 17043571204107) (lf 106114751766673) (lf 53332287332377) (lf 3178821)) (node (lf 118207768879239) (lf 12953428125) (lf 133056612294818) (lf 3162487)) (node (lf 35736342732825) (lf 113813212455051) (lf 16175194347) (lf 548894)) (node (lf 32438747504683) (lf 1080978823225868432) (lf 1949918) (lf 133053792796736))))) (node (node (node (node (node (lf 1138823) (lf 786499) (lf 1138823) (lf 1138823)) (lf 102816082665643) (lf 120410953392339) (lf 3260675)) (node (lf 43432789794827) (lf 132503030800529) (lf 136903762043093) (lf 3342661)) (node (lf 1253401) (lf 864793395117523100) (lf 16040927459) (lf 3424633)) (node (lf 53328528744465) (lf 120410416439435) (lf 16040943823) (lf 827422))) (node (node (node (lf 13355786375) (lf 128657222615126) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 6241853525) (lf 3211543)) (node (lf 1187857) (lf 16308986035) (lf 1558296054712582170) (lf 3342675)) (node (lf 972865490711117960) (lf 11953940565911115726914) (lf 66528037642313) (lf 117657408552976)) (node (lf 1400995) (lf 13758980237) (lf 7718330419) (lf 14631067738))) (node (node (node (lf 900812294652559497) (lf 16107044965) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524510351) (lf 5973401623) (lf 3260709)) (node (lf 3422740499) (lf 11946737814) (lf 53332555767837) (lf 3490145)) (node (lf 102814874558603) (lf 963883583378350214) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 98967590600866) (lf 122609439662223) (lf 16443662549) (lf 117659421818926))) (node (node (lf 1155085) (lf 62126769446953) (lf 999917878962176150) (lf 3359035)) (node (lf 117108525703317) (lf 12953542837) (lf 53332555800609) (lf 3309933)) (node (lf 1318945) (lf 15638012041) (lf 16175177963) (lf 10469769244)) (node (lf 7046766631) (lf 62128917192721) (lf 136905574121688) (lf 131953878499386)))) (node (node (node (node (lf 1335435) (lf 16643981379) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 133605361377491) (lf 3482023)) (node (lf 43433863536647) (lf 8855301943827497320592) (lf 136903762043033) (lf 3342663)) (node (lf 48932092846101) (lf 175926222913568) (lf 16040927399) (lf 3416479)) (node (lf 106113677893785) (lf 1053955576194228362) (lf 16040714415) (lf 16643981342))) (node (node (node (lf 11208417415) (lf 14630518874) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 14832804051) (lf 3391773)) (node (lf 114910844559497) (lf 1482805) (lf 122610245066907) (lf 3277145)) (node (lf 32437673631771) (lf 14228750536) (lf 16175145161) (lf 131951059927056)) (node (lf 434211) (lf 15906480269) (lf 134706483716275) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 133056611369066) (lf 5033385995) (lf 5033385995)) (lf 1071953480082866342) (lf 12617969311018801217558) (lf 3211559)) (node (lf 5570453523) (lf 66524816023593) (lf 121510733455517) (lf 3309923)) (node (lf 837755303000948874) (lf 5973352521) (lf 131407546245323) (lf 133051108442136)) (node (lf 96218610196615) (lf 8781650092566125297806) (lf 1117027414004367540) (lf 128654538260526))) (node (node (lf 95117487743115) (lf 132503030849709) (lf 1777753) (lf 3522875)) (node (lf 17044108140551) (lf 12550840477) (lf 1585320401323098144) (lf 3457393)) (node (lf 53328528793629) (lf 58829979639883) (lf 15906726061) (lf 133051376877596)) (node (lf 11879653543) (lf 132505178595529) (lf 16712007896) (lf 113262583201856)))) (node (node (node (node (lf 1543626759) (lf 13825253454) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 981902380739747986) (lf 3293453)) (node (lf 96216999387271) (lf 63225878454323) (lf 977398781112287384) (lf 3359055)) (node (lf 88520954929289) (lf 581699) (lf 15235342503) (lf 9663922192)) (node (lf 105563922071704) (lf 6241755211) (lf 1657386792527724592) (lf 12483584058))) (node (node (node (lf 13745036271623) (lf 133055537627226) (lf 13745036271623) (lf 13745036271623)) (lf 1941677) (lf 16443449557) (lf 3408159)) (node (lf 7674638247921714299016) (lf 12148170901) (lf 999920078253867162) (lf 3490139)) (node (lf 50029859659795) (lf 118211393167559) (lf 15638012073) (lf 10200793112)) (node (lf 827437) (lf 1504246261309063238) (lf 134156727894194) (lf 16241279011))) (node (node (node (lf 13624254603) (lf 136355683172466) (lf 13624254603) (lf 13624254603)) (lf 1450033) (lf 122610110881991) (lf 3359023)) (node (lf 12013723795) (lf 1414162721943142426) (lf 14832803997) (lf 3309929)) (node (lf 51129237069837) (lf 14027399367) (lf 1071986469458690218) (lf 10940022812)) (node (lf 11342766215) (lf 53331750412365) (lf 205616728391766) (lf 105565599039546))) (node (node (lf 112711552868493) (lf 106114751783057) (lf 53332287348761) (lf 3506497)) (node (lf 10256777027746147745798) (lf 1532061) (lf 13060772240729089523746) (lf 3391859)) (node (lf 35736342749201) (lf 99740291179273090748661770) (lf 132507057627309) (lf 11677319198)) (node (lf 15637749897) (lf 132505178546321) (lf 1941725) (lf 12885729344)))) (node (node (node (node (lf 4764917767) (lf 136353267253326) (lf 4764917767) (lf 4764917767)) (lf 8633913990596238000266) (lf 1744981) (lf 3522833)) (node (lf 113811198697607) (lf 12148170899) (lf 51133398212635) (lf 3539279)) (node (lf 7969714099905612644488) (lf 696393) (lf 127558517047462) (lf 102264245534736)) (node (lf 352291) (lf 6241755149) (lf 1085498367919390896) (lf 13825761358))) (node (node (node (lf 92919001391241) (lf 16107044960) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417102) (lf 1761367) (lf 3522847)) (node (lf 1204243) (lf 1458342) (lf 1810525) (lf 3375457)) (node (lf 50031738707979) (lf 14430101703) (lf 1117024664621220008) (lf 105563317338136)) (node (lf 1417379) (lf 122609573945543) (lf 13724918087123332661300) (lf 102266258800686))) (node (node (lf 11476885643) (lf 62126769446959) (lf 122609976631447) (lf 3522863)) (node (lf 14161436819) (lf 1414162721943142426) (lf 14967070927) (lf 3457387)) (node (lf 1288047087694594070) (lf 14564335817) (lf 62129722712141) (lf 10469531676)) (node (lf 1368199) (lf 53331750412305) (lf 8120901689) (lf 119859250413626))) (node (node (lf 25840603766799) (lf 132504104607917) (lf 66526963769417) (lf 3195205)) (node (lf 14429659287) (lf 1581229) (lf 827491) (lf 3252619)) (node (lf 53328528777241) (lf 129207314784459) (lf 1974511) (lf 13825064990)) (node (lf 32438747488267) (lf 1728595) (lf 3162371) (lf 136352327729216))))) (node (node (node (node (node (lf 1204359) (lf 15704342595) (lf 1204359) (lf 1204359)) (lf 96218878664843) (lf 133605092925651) (lf 3293443)) (node (lf 43433863536651) (lf 132504104607889) (lf 119311441764505) (lf 3162439)) (node (lf 31337759301641) (lf 1581121) (lf 15638225095) (lf 3449251)) (node (lf 53330676293657) (lf 129206509461643) (lf 16040943791) (lf 15704342558))) (node (node (node (lf 10134610055) (lf 131955757547606) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 5973385237) (lf 3277079)) (node (lf 82209907356971112272592904) (lf 16308920467) (lf 1558295504352788506) (lf 3424599)) (node (lf 1269787) (lf 1679561) (lf 66528037642281) (lf 119856431841296)) (node (lf 1466531) (lf 14832771277) (lf 7718199347) (lf 786467))) (node (node (node (lf 1138699) (lf 16241279077) (lf 1138699) (lf 1138699)) (lf 97318524477583) (lf 5839151175) (lf 3309861)) (node (lf 5570224147) (lf 35737953542169) (lf 53332555702301) (lf 3514795)) (node (lf 120407060603019) (lf 1646665) (lf 1630362445917470762) (lf 10201333784)) (node (lf 1368103) (lf 8781650092566125297862) (lf 16443662517) (lf 119858445107246))) (node (node (lf 9887797121270329483274) (lf 62126769446929) (lf 972895731106496662) (lf 3391803)) (node (lf 954862087519248530) (lf 12953542829) (lf 53332555735073) (lf 3342701)) (node (lf 18144022470681) (lf 1663051) (lf 132507057873101) (lf 10469810204)) (node (lf 3825606697) (lf 101553901283135817486237712) (lf 16712106216) (lf 133053390143546)))) (node (node (node (node (lf 1335443) (lf 117661569302606) (lf 1335443) (lf 1335443)) (lf 129204227498123) (lf 120410953375891) (lf 3514795)) (node (lf 43433863667727) (lf 8855301943827497287824) (lf 136903762026649) (lf 3162443)) (node (lf 48932092846089) (lf 1441187618644951072) (lf 15637995687) (lf 3383707)) (node (lf 106113677893777) (lf 1053962173263995018) (lf 1974385) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 14630559834) (lf 13355901063) (lf 13355901063)) (lf 1450157) (lf 16443416787) (lf 3490077)) (node (lf 114910844690577) (lf 3825639475) (lf 120410684874907) (lf 3359067)) (node (lf 50029859676187) (lf 1630279) (lf 16175145129) (lf 133050571571216)) (node (lf 368681) (lf 8707854109071898132620) (lf 134706483585203) (lf 15704809578))) (node (node (node (lf 9597722763) (lf 136355146301546) (lf 9597722763) (lf 9597722763)) (lf 1071953480082866318) (lf 122610110882003) (lf 3309863)) (node (lf 82814444134824463330082835) (lf 66524816023577) (lf 14832853197) (lf 3342691)) (node (lf 981870491076804746) (lf 7047094345) (lf 130307900137643) (lf 136349643374616)) (node (lf 11745435815) (lf 8781650092566125265038) (lf 991347) (lf 131953073193006))) (node (node (lf 112709673787531) (lf 106114751783081) (lf 53332287348821) (lf 3350935)) (node (lf 47830836387863) (lf 1532085) (lf 1585320401323032608) (lf 3482023)) (node (lf 18144022437905) (lf 50033081278475) (lf 130307900154029) (lf 136349911810076)) (node (lf 11342766217) (lf 114912858284177) (lf 16443613405) (lf 117660629778496)))) (node (node (node (node (lf 2617368583) (lf 128656685744206) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 1089988771796639890) (lf 3326221)) (node (lf 113809185431687) (lf 63225878437907) (lf 1117012018828214424) (lf 3408207)) (node (lf 119307817394327) (lf 614467) (lf 16040648871) (lf 9663963152)) (node (lf 105563922071696) (lf 7315497035) (lf 1657386792259289136) (lf 12886237248))) (node (node (node (lf 9740205152083657170950) (lf 136354072559706) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1433647) (lf 14564368533) (lf 3440927)) (node (lf 7674638256168252850316) (lf 16443154611) (lf 999920078253801626) (lf 3539291)) (node (lf 50029859659787) (lf 13893181639) (lf 136905372803273) (lf 10939990040)) (node (lf 827445) (lf 1504246261309063182) (lf 134156727763122) (lf 16241680498))) (node (node (lf 10403045515) (lf 35737416622125) (lf 122610110881943) (lf 3408175)) (node (lf 14161207443) (lf 172627285393450) (lf 14832738461) (lf 3342697)) (node (lf 10478164982626875818004) (lf 14564270279) (lf 1071986469458493610) (lf 95667980976156)) (node (lf 11745419399) (lf 62127843434573) (lf 2039929) (lf 12482797626))) (node (node (lf 918828892453707914) (lf 132504104607919) (lf 66526426882073) (lf 3522881)) (node (lf 10268893331) (lf 12953493661) (lf 13060808269526108487714) (lf 3539315)) (node (lf 53328528793617) (lf 120410416455883) (lf 15906480301) (lf 12482723870)) (node (lf 1044931881915957384) (lf 1080978823360118984) (lf 16376496348) (lf 128655746220096)))) (node (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 5973385299) (lf 3424531)) (node (lf 783705509597364358) (lf 16308936883) (lf 50033349713947) (lf 3211601)) (node (lf 972865490711134356) (lf 827465) (lf 130857454583974) (lf 105562780467216)) (node (lf 417827) (lf 14027432139) (lf 1085498367650955440) (lf 14362001443))) (node (node (node (lf 110511187435657) (lf 16241279072) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899384334) (lf 5973401683) (lf 3178789)) (node (lf 1543675923) (lf 1458326) (lf 53332555817045) (lf 3408225)) (node (lf 85232590957988797898440714) (lf 118211393151111) (lf 1925227) (lf 10201096216)) (node (lf 1417385) (lf 122609573945487) (lf 16712114419) (lf 105564793733166))) (node (node (lf 13624369291) (lf 62125695688721) (lf 118211661586583) (lf 3162419)) (node (lf 10182981059645284720658) (lf 12550824107) (lf 14967038159) (lf 3506539)) (node (lf 1288047087694594062) (lf 15638077641) (lf 62129722712109) (lf 113260167282716)) (node (lf 1384489) (lf 62127843434513) (lf 66527500640313) (lf 12483035194))) (node (node (lf 43432789811215) (lf 132503030833297) (lf 53332287234073) (lf 3227973)) (node (lf 14429642899) (lf 1581213) (lf 860261) (lf 3277175)) (node (lf 35736342732817) (lf 120410282221707) (lf 16175194319) (lf 14362001438)) (node (lf 58827831894059) (lf 63228026200147) (lf 3187075) (lf 13825065027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2242bc40d08c5 0x158242cc72904be 0x99c3df485b8a02 0x97438f485d84be) (w 0xed242ec85d0e36 0x16bc232485f87b6 0xd741964861857e 0xf441aa83cc90c7)) (q (w 0x219e387863290cb 0x1c3c33848698ce2 0x21b6434830c90d7 0x214c41e84810e95) (w 0x21c609c815c90df 0x20dc3c687e902f2 0x21d602c809e90e7 0x19d233bc6110ced))) (q (q (w 0x21de31d830f0c1e 0x1f7a382c7070e09 0x13e428c48798272 0x21f6245832c90f7) (w 0x13c243fc70f0ca9 0x219c35e488182f2 0x2202442c1611107 0x1c3c33248879106)) (q (w 0x1e241f287148ccb 0x1a0c35d86469113 0x2236192888b8372 0x1952447c18909e1) (w 0xe0c258465590d6 0x224e0f8853c9123 0xf3a44ac40d0961 0xe7c4314897804e)))) (q (q (q (w 0x226e38786ea9133 0x22761f583ef0659 0x18f244fc37b0659 0x1bf4371463d8c22) (w 0x158619285610cfe 0x1bc430dc6c70c35 0x228e10982529143 0x154a452c1d70585)) (q (w 0x97418748a78b56 0x20cc261876a9153 0x196437786389157 0x22be2e88852915b) (w 0xafa458c5d11081 0x17443fe48b381d2 0x22de09c815e916b 0x17443e248b982f2))) (q (q (w 0x7fc11e48bb8fa6 0x22fe3ba8777117b 0x23060bc81750e51 0xc3c27885df0b2d) (w 0x177e33886bd0dd6 0xaa60d382a90021 0xa6431f87090cbd 0x8c021465f8372)) (q (w 0xd541ae84689187 0x17ec28b8468918b 0x2326456815e918f 0x1662465c6650ce1) (w 0x10ac44c48cd8aca 0x23460ec851a919f 0x1fe43df857d0a56 0x12342f648d38ffa))))) (q (q (q (q (w 0x235e2df85b691ab 0x2366186886902c1 0x236e17f82f50fa9 0x1b1246ec7a10021) (w 0x238633a88df8d8e 0x1a62471c30d09de 0x1b1c34d46998dde 0x13ba472c65b0d37)) (q (w 0x1c3c35748e79106 0x19aa474c6bd0d5f 0x1c3433348eb8c1e 0x1ad2477c63511db) (w 0xbd43ef48eb91d6 0x1e963d2801091e3 0x423cbc7970021 0x1e5400847a98f52))) (q (q (w 0x188437486448f2b 0xf1a06fc0df0372 0x7fc3c34621867a 0x133c1bb84b68c8b) (w 0x21f6243887c91e7 0xc3247ac1d90499 0x183432c48f791c2 0x23e6339823f0cb3)) (q (w 0x18ca353c7070d4d 0x184437946339136 0x184432e48fb8b2e 0x23fe267832c91fb) (w 0x1e0a307c60f0c75 0x190231dc77911c6 0x19060dc86630e16 0x712331c8b11041)))) (q (q (q (w 0x1e840e248b184d2 0x240633d83248f43 0x240e3ed85d10fd1 0x24163bf85d10f19) (w 0x182e0dc860b0c91 0x192619282b11115 0x22c2445c5bf0bd1 0x15c42cc48b184de)) (q (w 0x1ff42e787fa920f 0x1fbc2e987fa9213 0x24362df85b49217 0xc32487c4f90aa9) (w 0x1c3c34a491191f2 0xee448ac6bd1227 0x246638686b0922f 0x179248dc33d079d))) (q (q (w 0x1a6431c491d8b7e 0x209a490c3b9123f 0x15c42ce49238a56 0x68c0d382bc924b) (w 0x24a64908160924f 0xf3c1e3805b013d 0x24b615982bc9257 0x22c649381d91162)) (q (w 0x147a493c3850961 0x94a497c1d90b16 0xf34030893183b2 0x582499c09b0b1a) (w 0x1904168493590ee 0x1e4400842d19092 0x24de34c83b88c83 0x39a3cec79d0021)))))) (q (q (q (q (q (w 0x4bc4164939856a 0x22b40b0493b8eca 0x7c42cf493d847e 0x250615182be927f) (w 0xd8c2cf494381ee 0xe7c1fd494586ba 0x252630686ec928f 0x11cc3e9494b8b2e)) (q (w 0x8d42ab494d8f8a 0xcac1fd494f8452 0x1c3c36c49518652 0x254e1a083ce8e1f) (w 0x2c247cc8f9061d 0x1b62029c05300b2 0xe3236cc30b10d6 0x21ae25a84bb0742))) (q (q (w 0x18fc4aac7090bf9 0x1bd24abc1b90006 0x195418646f58e1a 0x17f40014959847a) (w 0xbc1e745fd8bfe 0x256e113821c8bff 0x199c4aec70d0cad 0x232e46582da8ccf)) (q (w 0x257e3f481ff0fa5 0x19b24b0c3ed0659 0xe0c1e846118c22 0x16402d85588cdb) (w 0x25962b2855492c7 0x19ca34ac89b0d29 0x17da306c6ed0c1a 0x132c47f46ed8aca)))) (q (q (q (w 0x1b7247fc4b11137 0x8bc12749678dde 0x7b412749698452 0x25b60ff854892d7) (w 0x105a4b7c70d0db5 0x14b42cc4971885e 0x1b6e4ae86da92e7 0x1a824aec55b0b31)) (q (w 0x1a3a350c67b0e12 0xd640fb468f8e12 0x167c3fc497586b6 0x1f3c12d872c92ef) (w 0x25ee11b825d12f3 0x12ea4bcc85d12f1 0xcf41e8497d881a 0x1624310497f8b12))) (q (q (w 0xb4018846a8c43 0x260e219832c9303 0x23161d388c508ca 0xa424c2c335078d) (w 0x233c23449878386 0x26261178304919f 0xb124c5c33f08d5 0x7fc3ea498d8526)) (q (w 0xa3c0df828c931f 0xa3e29185ec851b 0x4232ec8fb0cb9 0x255433d47378e6e) (w 0x4233dc3250006 0xa9416241bb8376 0x255629185e691f7 0xc4a4c8c2a505c5))))) (q (q (q (q (w 0x10d42fb4993845e 0x207c0998760932b 0x26661ab8344932f 0x13c24cdc8f709d9) (w 0x1b1c378499d87ca 0x26862068464933f 0xf1a4d1c4390b65 0x17924d2c5850706)) (q (w 0x243a29dc53b0912 0x220c276490f8b06 0x49c25e89a782ba 0x136c4be89a98962) (w 0xe8425a49ab881a 0x3bc0ae49ad8976 0x26c615285b8935f 0x19ea4d9c70d0c69))) (q (q (w 0x147a4dac36906de 0x16ca4dbc35f06aa 0x23bc16d49b989f2 0x26f609689af1377) (w 0x12d4258805f0719 0x2706141859a937f 0xf6c1db891509d5 0x941ad80429387)) (q (w 0x2716295859e804b 0x26cc35849c78bf2 0x4e425288710d63 0xdb409784a49367) (w 0x1b7437786b29393 0x1b7644184f08d67 0x1fc1ee89cb82be 0x273e096815c939b)))) (q (q (q (w 0x274619684050715 0x2ec05b80210085 0x137c19e846a8043 0x16344b5825293a7) (w 0x17c02b83cc92d7 0x275e47484ec93ab 0x267c36249d98946 0x267e15285b48d8b)) (q (w 0x276e27889150769 0x16424eec6dd02b9 0x14bc28d49df87b6 0x17142d949e183a6) (w 0x13c24f2c4f913c7 0xa0418949e787b2 0x27ae1ed87ce93d3 0x1d5a4f6c1730e71))) (q (q (w 0x27c626189ef85ea 0xc924f9c1d10585 0x27d61ea86858d0a 0x5724fbc0fd0e71) (w 0xbc23249f99106 0xac1e349fb88c6 0x9c1e849fd879a 0x13aa4ffc98b067e)) (q (w 0x1642500c5910d8a 0x4e44ee4a038d2a 0x281e1ed8594940b 0x2794504c56b0659) (w 0x282e47484ee93cb 0x1efc38d82870625 0x28360b2817902ee 0x17b2507c0d7057d))))))) (q (q (q (q (q (q (w 0x74c28d4a118a66 0xa7c2da4a138a66 0x10ac2f44a158b86 0x27942b585bf065a) (w 0x19fe33f8324942f 0x146428d80310689 0x286e1a085209433 0x279450484071175)) (q (w 0x224c29049e5942e 0x14ac2f248938a32 0x28762df85f6942f 0x155a4f6c9ed0ee9) (w 0xb7250fc1f906ce 0x62438d4a218272 0x170c14f85b69447 0x289e09c84a4944b))) (q (q (w 0x118c23580fd092d 0x1a0e34183249453 0x17ea515c1790ee9 0x24542774a2d8af6) (w 0x1fc518c3b7145f 0x4bc4f787bc9467 0x1a8419249ef8272 0x245e48b84f08d43)) (q (w 0x5dc3df82870e35 0x1b1c35a4a3582f2 0x28de0a584ba8d6b 0x17da51cc0e50875) (w 0x16142fd4a3b8996 0x154c030838a947b 0xb3c4fb4a3f8aaa 0x12f42fb49f78f7e)))) (q (q (q (w 0xcbc07484669483 0x291634d83b89487 0x862523c55107a1 0x118a524c2df0452) (w 0x1845244a4b867a 0x154c3c8890f0b72 0x1e462c189e509f2 0x57a524c52b0b31)) (q (w 0xcbc1dc4a4d80fe 0xafc01682bc949f 0x2486490815e94a3 0x7bc4614a5380fe) (w 0x34606889389187 0x13ea155c1a70555 0x69410c44fb8352 0x8760d2821c8433))) (q (q (w 0x23ca10dc1a50435 0x136c4be48f389ba 0x188626f86209273 0x256a4bcc30712f1) (w 0xc54199495b834a 0xdd618b83748667 0x14a21b9c31706e5 0x140c2de452989fe)) (q (w 0xa660cf82988a07 0x100a2b1c5010ac5 0x67410144038632 0x7260cd81c8833b) (w 0x13da101c3150661 0x68427a43318342 0x13de26e892689eb 0x27ca2dec4df1315))))) (q (q (q (q (w 0x1374448492781f2 0x67e0cf865e9123 0x26d2168c7b905a1 0x181c001465f862e) (w 0x182630480028c0f 0xa300c6010005 0x181400146038c06 0x33e30f80ce8007)) (q (w 0x6e2302c63f0371 0x191c0dc461f8c86 0x18fe33e83248373 0x1752192c6810649) (w 0x1c042ea46438dfe 0x19f638185d48c8f 0x18b22eac6fb0ba9 0x1c1c314462d8e1a))) (q (q (w 0x33e38380ce8c53 0x18ba30cc6ef0c31 0x19e430e462f8d8e 0x18c633c86308c3b) (w 0x1a1a33cc7090d95 0x1c2431146818e12 0x192e384864a8c47 0x1a422eac7090ba9)) (q (w 0x1c2c30046878e16 0x18fe385863e8c03 0x187a301c6fd0c05 0x1bf433f461f8dfa) (w 0xe37480028cff 0x1852192c6e90649 0x1aec34546158d76 0x181e35d86068d17)))) (q (q (q (w 0x185a341c6bb0d05 0x19bc32846178cde 0x182633786088ca3 0x420d1c1a30021) (w 0x69400841a98352 0x69e0d38010834b 0x420dec1bd0021 0x1eac008466f8f32)) (q (w 0x1aee3b980108d23 0x42363c7b70021 0x1d5400846cb8f66 0x1bbe3dd80108dd3) (w 0x4237dc7af0021 0x240e240118e32 0x3600681c48013 0xcc2007c00f0389))) (q (q (w 0xc6c27a41c58636 0x71627e81c48663 0x26f2198c4fd0661 0x5dc4e644f582ce) (w 0x3400481a68dfb 0x1c061d5859c8dff 0x86e17182290435 0x1c0e14c86070cc1)) (q (w 0x268a383c37f096d 0x10bc2dc4709885a 0x247c0af470b8b6a 0x17ea38cc3bb0e1b) (w 0x57c3ba47558afa 0x1e6602d838e8ee7 0x129a3d5c3cf078e 0x8d42bc47af8d62)))))) (q (q (q (q (q (w 0x3cc07886088f67 0x170450b40f182c2 0x1ede06b841481e7 0x16e23ddc0dd0829) (w 0x1824367497d89e6 0x182435246cf838a 0x3c00486409317 0xff42db49a3801a)) (q (w 0x1c341db49b58526 0x26f603f83df0e1b 0x25f614983fd12f9 0xafa4d7c12f135d) (w 0x25bc2a249cd8526 0x29561a1864093e7 0x197a52bc34308d5 0xcbc1da4a598802))) (q (q (w 0x297633b830a94b7 0x128a4f9c9f30d2d 0x21a41854a5f8d62 0x164434a83b494c3) (w 0x29960ae877494c7 0x1642533c0e908d1 0x68a534c5f70ab6 0xa4c4594a6b8052)) (q (w 0x29be34186d494db 0x1902538c05b0c81 0x29ce23289fb01a6 0x12d4069805f0c81) (w 0x101423289fb0962 0x27544fe864094eb 0x8bc14544af895e 0x17242f4428b8626)))) (q (q (q (w 0x29de3d985f693fb 0x49c25b4a798b92 0xd9c2584a7b86ce 0x29fe2b4859a94fb) (w 0x2a06187860d0b2d 0x2a0e2fb82b90b99 0x171452089e50f65 0x644c547b3865a)) (q (w 0xedc10080cb0806 0xed43de84a1094a 0x13cc152836d0a96 0x1e442d985b70f9a) (w 0x1c3c45d85d1080e 0x13ac35e89130d5e 0xcb420e85c50f66 0x1f443e9878f0f82))) (q (q (w 0x27724c5c7cf07b6 0x290e1ed89db1486 0x5e4542c2ff0f7d 0x16ac4f78a42950f) (w 0x13cc2a2855b0bee 0xcbc35e88930e1e 0x1dd454389db09e2 0xdb43e783db0bf2)) (q (w 0x3f44f689da9487 0xf6c2318465065e 0x1abc4f784a693db 0x1dd454384f10d7a) (w 0x1d5c52189ed07fa 0x1f3c1ed84bd0986 0x100a4f6c7c706da 0x1a343528333063a))))) (q (q (q (q (w 0x6402480cb0c12 0x290e42f84a1094a 0x270c35e89130d5e 0x1f041b689ed09d6) (w 0x1f3c1ed87d10f1e 0x29524f6c43d0f8e 0x10442a988930702 0x27943c884f90b06)) (q (w 0x1f4445d89ed0f9a 0x262e3e187c71316 0x12944f6c9ef0ee9 0xfcc511830c94ab) (w 0x288e2cd859904aa 0x27c418182190aa9 0x130c52087570b56 0x1514110856293e3))) (q (q (w 0x17e44304a898a96 0xbfc3df89f71446 0x130c3ab85711482 0x1c6c46f888e90c3) (w 0x166451183f30cea 0x268c297859907a6 0x171c17f83030f7e 0x1d5c2be85711482)) (q (w 0xb3c52e488f8986 0x1efc39c86e1030e 0xbfc27980e50a8a 0x29042d9843b0ab6) (w 0x223c19685c5080e 0x39625e84c30eae 0x1efc21dc1831335 0x95411789a305f2)))) (q (q (q (w 0x16642ce87570a5e 0x15f42fb83a709ae 0x1abc52a4a238ae2 0x268a545c4eb0d7a) (w 0x16642ce852f045e 0x2a362be8a8b07a6 0x15c45118a8f8b8e 0x1a842014a9186da)) (q (w 0x32c1ec83d50d43 0x237c25084a509d6 0x156c2a286df0d6a 0x16dc279829f151a) (w 0x10742e284070b66 0xdb40728a91065a 0x10f43e887c10f96 0x16ac1c08552951b))) (q (q (w 0x1bb22d5ca4113e2 0x154c1b383a1151e 0x101c19685ab09f2 0x1f344f287910af6) (w 0x27c63e887d3151a 0x22ea546c36d0941 0x1f1c3e1898b13e2 0x27c600c83329317)) (q (w 0x2a3e1ed83b710be 0x28d62ce8a350ee9 0x2a4627584ed07a6 0x1f4c3e485cf1315) (w 0x2a4e2e787d29317 0x2a5600c86090d19 0xedc54784010092 0xf6c25084a510be)))))))) (q (q (q (q (q (q (q (w 0x135426b832c952f 0x5e454287569533 0xc343df4a8582da 0x167438d8255050e) (w 0x2a6e27783d307ba 0x1abc23383fd0941 0x298c07e86eb065e 0x1f341b685d90b22)) (q (w 0x120439c855b13ca 0xd9c2504a6387b6 0x13e42c183fd0aa6 0xdb452a4a9d8f22) (w 0x1dd254fca9d0f9a 0x2a8e2778aa1950a 0x2a7c552c9190d7e 0x298e3e383db14c6))) (q (q (w 0x1b7c35a89ef0949 0x16cc27987750a8a 0xcb41b685c5080e 0x156c4f285710f9a) (w 0x1afc5508a9a954f 0x2a7c35b89190cee 0x298c3e78aa70afa 0x1f4c4a687c70f86)) (q (w 0x2a3a531ca930fa2 0x1f341b685d91406 0x11cc23e855b13ca 0x1e442c185aa9407) (w 0x1a7254dc7d10f66 0x1774547830b0cee 0x1efc54d87cd06da 0x11cc3e78a0305fe)))) (q (q (q (w 0x1d5c27184e50fa2 0x130431f86890986 0x11f423c87c10f96 0x17142038a389537) (w 0x1e442bd85aa9473 0x7d409145ab8ae2 0x268c185886113ee 0x1efc1818a410b8e)) (q (w 0x130c3ab857105fe 0xedc4f883b490c3 0x21843388913154f 0xcb42d587cd06da) (w 0x1d5c3448a9b1472 0x139427184c30c7e 0x1f4453184bd0982 0x11e424087391526))) (q (q (w 0x262c4a6847d08e6 0x1f4c3e487c10f96 0x18222d5c7c70f86 0x64430c68d0196) (w 0x1284252898b8096 0x15244e18a8f10be 0x28043e6852506da 0x1e3c3e0855b13ca)) (q (w 0x174454f8a6387b6 0x1af438786af1226 0xf6c27585cf0fa2 0x1f4c3e787c908da) (w 0x2a3c0e289f29553 0x18fc34186890d9a 0x13c4543877493e7 0x14942c886f111be))))) (q (q (q (q (w 0x27943e6836d13e6 0x1f4c3e087cb0ab6 0x1f4421e87cf07b6 0x2a1e0e982c293e7) (w 0xc0c4d18a8f81fa 0x124c4f98a410b8e 0x1f443d9832b092e 0x12fc26187571526)) (q (w 0x1f0c3e48aa90982 0x10cc4ca47b388da 0x147c22a8754932b 0x15f44d1852f03a6) (w 0x10ac45d85b70566 0x15c42b9832d0b8a 0x2aa622785fa93e7 0x1c6c142827f1345))) (q (q (w 0x2a2c1e983dd0b3a 0x2aa43c887cd06da 0x11b42be8a230b8e 0x124c4f98995065a) (w 0x2a4c3e889f3132a 0x16ac3d987c30f92 0x1b642a244938f8e 0x1ce42798187059e)) (q (w 0x22ec36cc87d0b66 0x171421582ff0f7e 0x15c43e6832d06da 0x1f0c3e9855b13ca) (w 0xcb24f9c7d10f8e 0x1f444f98995111e 0x124c26187571526 0x1f242d5846d0f66)))) (q (q (q (w 0x1a244f844938f8e 0x138c31f83b7076a 0x61c18545ab88fa 0xcbc1fe84628f67) (w 0x10624f8c85f0942 0x27ce234846301ae 0x15f4511c52d0a31 0x28343ba4aa98672)) (q (w 0x1bc446f8aa2941b 0xf6c2ad85d90b22 0x2a7c0b28a0a9547 0x1f4424c83b10926) (w 0x13e451f4a0b9526 0x1abc250836d0f9a 0x1dd454284ef0d7a 0x11a423385f907fa))) (q (q (w 0x3f450583270672 0x11b424c83b11546 0x1ce454987d1129a 0x1f3c1ed87d30902) (w 0x2aae1938a3e9547 0x1662556c4f91551 0x166a557c35906aa 0x2792558c59d06be)) (q (w 0x14541614ab3955a 0x171420385b308ce 0x2ad607e8571065a 0x2ade23385b1057d) (w 0x1f4455a8aa90672 0x7742904ab581fa 0x10443208ab98686 0x154c51f87910702)))))) (q (q (q (q (q (w 0x2aee2be84f9155a 0x954143830f0f7d 0x1adc2ce871b0cee 0x2a7c1e984e907ba) (w 0x15f42ee87d11416 0x120439c8aa3156a 0x2a4c236894d0fa6 0x2abc55b8aa889d3)) (q (w 0x15f407e8ab509d2 0x2a4c3e8894d08da 0x2a8c3e984810e72 0x21ee2c1887a89d3) (w 0x129442f898b154d 0xdb42a489c30942 0xce4291887b0f9a 0x156c5318a01068e))) (q (q (w 0x15261ed878f0f82 0x160c27c8aab1539 0x290c4e1498b8932 0x15244c587cd06da) (w 0x1af448986af0e1e 0xf6c27588bb0ba2 0x1f4c1d8878f0f82 0x15262748a930fa2)) (q (w 0x262e20e85710659 0x1b3a505cab31575 0x151402480190196 0xed41db84a50942) (w 0x1af448986af0e1e 0x1a82367c36d09d6 0x129425080cb1316 0x124a4c5c7c10f96)))) (q (q (q (w 0x246435f84ed02ca 0x13b24c5c4991316 0x151436f88df141a 0xf544c58aa909e6) (w 0x1f042ad86cf07b2 0xdb42e884e90f1e 0x22ec3e98a0b0f9a 0x2a4c3e885490f9e)) (q (w 0x2a9a367c3b10932 0x1a8c3448403063a 0x6406580030c02 0xedc25284a10092) (w 0x1af448986af076a 0xa7c15f431d89d6 0xa1c2f089a313ee 0x1674291852f04fe))) (q (q (w 0x1c142be87d30b32 0x1a842118a910d82 0x1f2c25284a10196 0x1f341b6857d0f82) (w 0xec424c87d11416 0x28d427686bd0d5e 0xf641ea83dd0e36 0xdb4367831d07a6)) (q (w 0x17442be8a0b0f9a 0x13a42a487cf1176 0x1f4c1d8878f0f82 0x108e54987d10932) (w 0x160c274c4f90aa5 0xd9c1b687cd0a93 0x13043e087cb0b56 0x4722f0c473097e))))) (q (q (q (q (w 0xd940c589a301c6 0x15b443d871b0a6a 0xdb424e87cd149a 0x18f448985ab0eea) (w 0x164419c86f30dd6 0x130c3ab855b1406 0x138c272847308da 0x18fc34484810e72)) (q (w 0x13043e087cb08fa 0x27b4253411d897e 0x2a6c19c846707fa 0x165c112885b06da) (w 0x244c48c86eb0b22 0x1f3c08e85e10d2e 0x1b8c3e884e308da 0x1f043e5847d0cfe))) (q (q (w 0x2a2208ec4bf0982 0xdb42d5869712de 0x4742c78a0b0f9a 0x1b342ec81c501fa) (w 0x19fc34187390dc6 0x253423e84730902 0x1f4c1d887c10f96 0x130454987d10932)) (q (w 0x16ca08ec423097e 0xcb421a81c5880e 0x15142798aa901ca 0x156c55987cd06da) (w 0x74c28f4225911e 0x7122d5c33909cb 0xfc09141c58b8a 0xb3c39c848b0316)))) (q (q (q (w 0x1efc18787bf13ee 0x14b42cf8255050e 0x1b643df45e18afa 0x124c2e28407031e) (w 0x1c6c2f080e5065a 0x1d5c1e983dd09ce 0x1f341b6888f0986 0x156c1d884991416)) (q (w 0x22ec11286e10cee 0x2a4c3e88423023a 0x3f423440e58fa6 0x39450684f089cf) (w 0x47411286df11be 0x1f443e988bb0846 0x14bc2d540e59526 0xc042e289a3065a))) (q (q (w 0x15f40728a410606 0x108c2618757111e 0x22ec08e8a930fa2 0xa7c2e385b481cb) (w 0x13c448a8aa6844b 0x21ec3e68a2b06da 0xc043df89a30a6a 0xce41a3830305fe)) (q (w 0x1f2c1a3863f0d12 0x14d63e783db0f82 0x2174167818b0e71 0x1b2433b830d0616) (w 0x59417f84f10f7e 0x1d5c24c87d30926 0x1f3c1ed85350986 0x47445d85d101ca))))))) (q (q (q (q (q (q (w 0x130425f84c30eae 0xec454987d10846 0xa044d140e58fa6 0x1c6c17e831305f2) (w 0x5940c181810f7e 0x19fc35c84c8823b 0x159c1be85528847 0x103c0a386408927)) (q (w 0x132626d84b1096e 0x23321d2c3a50165 0x40452b45358af6 0x11ac28a82c08b57) (w 0x190406c80ff0b72 0x12c425a805f0b56 0x1f4c2e787d1081a 0x1f1c45d84db097a))) (q (q (w 0x182c36b45e181ca 0x1a8e19c84628cff 0x1ae618588e109d9 0x118a360c4db0ea9) (w 0x1e4419c887b06c6 0xd9c52d8a288d9b 0x26fc25883270656 0x2642367c4db0762)) (q (w 0x26ac09387bd00c2 0x19040b9815d139e 0x3a407f87390eea 0x1d5c231846b10fa) (w 0x226c26784d30672 0x18f448986cd0d9e 0xf6c27586c90d7a 0x10342d586c10f9e)))) (q (q (q (w 0x22ec26d85cf0fa2 0x178407287c70fa6 0x1f4407e89a08bc3 0x120426d87390b9e) (w 0x1f1c2f0846d129a 0x7da072c7d301ca 0xe2425c45e1807a 0x160c2fd44b98296)) (q (w 0x14841ac851a8d83 0x159445386ec86b3 0xe8451f46cd8af6 0x11a21d0c4f909d2) (w 0x239c0ae46cf8686 0xd741b185348daf 0x12dc06d84168db3 0x148c19785188dc3))) (q (q (w 0xe2c00584148e0b 0xca419c89f28e37 0x229e1c684b6911f 0x26fc20b800b01b6) (w 0x262e15282bc919b 0x5724d0c91f076d 0x3943e449ab94be 0x1344266832c81cb)) (q (w 0x27b65378528899b 0x13c24fbc5710bed 0x12242344a0388da 0x11b42f44a0b8672) (w 0x28ae29b832c941b 0x28d624484850659 0x2862521c1010d9d 0xcb250cc51906ae))))) (q (q (q (q (w 0x218a52bc491091e 0x17b2431c433074e 0x1b842584a5f8a56 0x1f1426d86c08dc3) (w 0x298e3e387d10ba6 0x582537c5d30f89 0xb0a084c0ab0212 0x17b4544c4690a1e)) (q (w 0x5cc39c8a9181fa 0x2a6e0a184b49527 0x13241bf8641081e 0x29f44ed44c989b6) (w 0x136c236832f08a2 0x1ce42468a6e94fb 0x29ca54fc0e502e6 0x136c25884b506fe))) (q (q (w 0xa5e14b895694e7 0x57c16c82af0116 0x19dc31e86110616 0x16a414a82969547) (w 0x217c1dc85410116 0x2c214ac55f07b6 0x11a407e81950086 0x1a7437b8295065e)) (q (w 0x1ef4132812d1546 0x8cc17987bf10ba 0x16ec2e589a305fa 0x156c2af82550bee) (w 0x1f043e585910b2e 0x1f241ed80e50f1e 0x3a454442958eae 0x1bcc3de863d139e)))) (q (q (q (w 0x12dc02b82950296 0x103c320804706fe 0x13243ab8a7307fa 0x148c2988533065a) (w 0x136c5498a4314ea 0x1f3c2f680e50f92 0x174c3e284db0eaa 0x298c3e687750fa2)) (q (w 0x166214ac7c701ca 0x121425885711132 0x286422884db146a 0xa5e2be852b0a32) (w 0xf6c2368a9f09e1 0x148c2f18a688a83 0x1bde2e585e68b77 0xc3413282011545))) (q (q (w 0x1efc3de812d05b6 0x268c10f82fd05e6 0x74c26487570dee 0x29f42dd851d03ba) (w 0x28d4246873902e6 0x18444a485d30f8a 0x150436486c30cee 0x1f2c14b87cf07b6)) (q (w 0x3941d8878f0f82 0xa5e303864e8403 0x1f1c3e882010529 0x1f3427d87750f92) (w 0x14c42f6420194c6 0x133c2e987c5146a 0x1f4407282011136 0x136c2fd42018f8e)))))) (q (q (q (q (q (w 0x132603c80b4852b 0x119a2a0c2a30589 0xb0c21787cb8a1e 0x298e07e85ed0bd2) (w 0x128c07483fd08cd 0x174c3e84a6982ba 0x29f652f80e494e7 0x17a42e58a111345)) (q (w 0x2a2626187570606 0x2a4e2ad828f0b21 0xd9c2a985070bd9 0x160c4f78a69094a) (w 0x1af435786c90c7a 0x13bc36189491526 0x1f145448775150a 0x1f241ed820114e6))) (q (q (w 0x29a60728a7d0f9e 0x48a53ec5390bd9 0xc0c4d14a89807a 0x4e40ce4a938602) (w 0x2a4c3ab419d8eea 0x2a8e2998a9f8986 0xf6c5518aa514a9 0x1f341b6852b0f9e)) (q (w 0x3943e4820114d2 0x14641e98a5a94ab 0x39252dc57d0b32 0x296252aca550bda) (w 0x3a453243ff87fe 0x299628482c294b3 0x181c2a586530339 0x6402484010b46)))) (q (q (q (w 0x1c3c1da84a50942 0x157c35e89130d5e 0x1f044e18a0109d6 0x2a7c00cc3db0f1e) (w 0x14cc3e786c10f9a 0x11b410085230a56 0x295407287d10f92 0xed41a58a96833b)) (q (w 0x6435e89130d5e 0x174c3c787c109d6 0x147419789da8033 0x2a4c3df81d3030e) (w 0x11b4261875705fe 0x296a1a5c48d0e72 0x1af43e789130ae2 0x11b41a584eb0032))) (q (q (w 0x662e987c5146a 0xf6c3e7857d120d 0x1f3427d801907a6 0x1f24100819d0d82) (w 0x1f442e987c5146a 0x2a2a00cc0e514aa 0x1b0c4a485bb097a 0x14ac3e783db09e2)) (q (w 0xc0c3ab419d88da 0x23a4252434b8986 0x268c4f7834b09da 0x67437b851f03a6) (w 0x17e422a8775150a 0x1f2423682010032 0x3943e885d30f8a 0x1b043e6401994aa))))) (q (q (q (q (w 0x676100801906da 0xd2e0e9894f1345 0x115c53286f70a3e 0x15ac2a9819d08aa) (w 0xd9c1b687cd0b06 0x174c3e28a350032 0x39452a82010fa2 0x67601789988033)) (q (w 0x24641ed86bf09d5 0x27942958a9d0f9e 0x286422887908403 0x21ec27c858306ae) (w 0x194e2e185e888a3 0x80235fc4130b71 0x11b41b189e51482 0x8062df83b108a2))) (q (q (w 0x14c44f283a11439 0x126410085e50b06 0x8062df87c90762 0x2794228c89b1439) (w 0xd5c1b1887a8e73 0x241e29885e48f23 0x8043e387390f22 0x80607280190b7e)) (q (w 0x1f0418e852b13d5 0x10f42f38aa30f1e 0x11b43e6836d0b42 0xc7600c80e50b7e) (w 0x1abc42f84470941 0xf6c27586bd1226 0x14ac29987cf153e 0x16fc18e87c50bce)))) (q (q (q (w 0x1f24072801908da 0x80610087cd06da 0xc7648986af13e1 0x39400c82011115) (w 0xeac1d184b08403 0x111c2678a1c888f 0x1ce620684db146a 0x28741ed855b1401)) (q (w 0xd8c295889b0f9e 0x16fc2f3846d0a46 0x8043e387c901ca 0x237c36f42018032) (w 0x47446f84f08f1f 0xf6c2dd87570de2 0x14ac29987cf1526 0x12f42df85e708da))) (q (q (w 0x643e480e50402 0x8061d3832c823b 0x39400c811d1115 0x3961e9895c8033) (w 0x4762d987bb0b69 0x16ee2c4833d0a31 0x13ec28f83790695 0x16242dd833d0dee)) (q (w 0x1e43b9434b946a 0x27cc21785e88de3 0x174c3e28a4b067a 0x225c23447738fa2) (w 0x10bc19647bb867e 0x240434783748f9f 0x1a3e2e4832c86eb 0x225e2b4827f0b39))))))))) (q (q (q (q (q (q (q (q (w 0x17ea4aeca790659 0x643e189a38b12 0x1eec53883ce93cb 0x3c24f5c33d0c42) (w 0x1bc2078c15f0256 0x133425b46f1824e 0x27ac06b846893e3 0x58a4f5ca4b067a)) (q (w 0x1641e641638272 0xe0c37884b69403 0x12dc06d84ae9483 0x12be1c185851122) (w 0x190420280ff13a5 0xddc1c28029065a 0x27ac31083cf06c6 0x13624f5c33d0b12))) (q (q (w 0x9943054a558652 0xabc0cf4a5b84c6 0x29c6205832c94d3 0x29e620880ff08c9) (w 0xf1a545c5c10b65 0xfa44b04a9786f2 0xfb61f6898487d3 0x159436c89950659)) (q (w 0x18843cc83ce8db3 0x14bc4e04799867a 0x26160fc854a92c3 0xa944d882e309e6) (w 0x5743de8127093e 0x18f41fe844910e2 0x127e35e870f0d92 0x1f0c26f8a730f89)))) (q (q (q (w 0x10ac4fe47bd8032 0x16fc27c85b3023a 0x137c26e87bd1176 0x27064f280190f86) (w 0x13b424f89ef13b1 0x11b4445894c893f 0x1f144e087cd093e 0x13743e3877509be)) (q (w 0x27943de80190f86 0x1f243ba8a850f92 0x164436284f0893f 0x1f3623984f08f7b) (w 0x286a4a6c52b0b75 0x104c54d49c183ba 0x7741a0851e93cb 0xd2c2998a9293df))) (q (q (w 0x1f442e787d30ee6 0x10ac20c434b89be 0x11a406b8a4a8ee7 0x8623e9c33d09be) (w 0xd2c3e24a73870e 0x130c3ab80190f86 0xd2e3e4849f0f8e 0x1d5e28c83631125)) (q (w 0x2a1619585711505 0xd2e3e885d30695 0x9c35e8a030d9d 0x15c520864110ce) (w 0xf4c20784b707a2 0x1f2425788910706 0x162426e849f097a 0x12be00c87c3067a))))) (q (q (q (q (w 0x12d44e9812714b1 0x1bc41e846cf89ba 0x1014196837711e6 0xcf42c484dd0d9e) (w 0x190402b83d08d9f 0xcb4016837711e6 0x11b453a87d308d2 0x1b3c43386bd09e2)) (q (w 0x14844f583d306be 0xcf425784fb0b76 0x137424f84bd0f92 0x643e185890696) (w 0x268a1a5c7d114de 0x13742fd44af89ba 0x1b3e1d4832c8c83 0x2a7c378c5330bcd))) (q (q (w 0x127c1a588bb0b7e 0x643e184df0f92 0x17ea1a5c7c70bf6 0x16241a5449f89be) (w 0x27721a5c0190f86 0x19041a547c787a6 0x6600c87c30b12 0x26741a5c6c50b2d)) (q (w 0x2a8400c464187ca 0x23ac16d40198f92 0x1f0e14982bc8d8b 0x17923e4c5cb0bd1) (w 0x16622f2c5f710c6 0x22ee2b885f70bc6 0x128a475c34b09e1 0x148c2cb49eb8266)))) (q (q (q (w 0xb406b81a29407 0x296619f84689483 0x109c15880c101bd 0x128c0f38223021a) (w 0xc2c186815902ae 0x1af433b86310d5e 0x109c32440df8d92 0x55c0f382230732)) (q (w 0x13e42ac422382b2 0x9d613a82508c93 0x1ae624082cf0d71 0x181612b82590c09) (w 0x29be09a81370c0d 0xc2a53ac4c30875 0xfcc4924a93858e 0x95c12c81b8924b))) (q (q (w 0x2a7615982e29537 0x10d621a842b0b65 0x10d204ac09504a1 0x9b41274a9f89f2) (w 0x2a8e04d83d09543 0x1662552c42b0829 0x256c1294aab8a0e 0x36c258495b84a2)) (q (w 0x9e41284ab3896e 0x2ade25e84ec956b 0xe3a3dbc42b0f6d 0x23a42504abb873e) (w 0xe8c1c54abd89da 0xeda55fc5590aaa 0xd940104915922a 0x932560c0bb03ea)))))) (q (q (q (q (q (w 0x1af42764ac3839e 0x2b1e097815e958b 0x23cc564c3370659 0x6060c0875091e7) (w 0x8fa565c89b0969 0x2b3e47e8acd838e 0x118e2318a4108d1 0xfe232ec65d047d)) (q (w 0xd5c5654ad1873e 0xc32569c46b08ca 0x3540d348cb9196 0x12dc216820095ab) (w 0x2b5e1aa82018976 0xf3a55dcabb079d 0x10342dc48cf919e 0x2b6e0ec82c295b3))) (q (q (w 0x94a259c3a70965 0x166a56ec1a50346 0xfc43934adf845a 0x2b8612e825b1066) (w 0xc32571c1870e89 0x38408f4ae582fe 0x16f4215846895cf 0xfc4394433f867e)) (q (w 0x2ba612e825b107a 0xb5a4a9c58912a5 0xd8c28f4aeb8cce 0x2bbe19e852095db) (w 0x2b5e1e88ad70799 0x233e4bf88cf13a5 0x195411d4af1867a 0xc6c27e89568cab)))) (q (q (q (w 0x255e19e851e89fb 0x2bce014802b0a41 0x12da57ac33908d1 0x10b425b4af789a6) (w 0x1f0a57cca37082e 0x10b420b47c3838e 0xcb42048aca95f7 0x2bfe295851a95fb)) (q (w 0x2bb2580c5571061 0x2632576c589066e 0x16fc4cf4b03838e 0x15541d18558933f) (w 0x2040478714960b 0x1df403e8722960f 0xf7c2cb4b07960e 0x1ef61ed87bc9613))) (q (q (w 0xf6c48ac91509e1 0x1de40bb871e9617 0x4b43af4b0d8fe6 0x1daa587c7d90efa) (w 0x2c463f28789025a 0x1fb2589c3db076d 0x16442c983db04ba 0x2c560c187508b23)) (q (w 0x2c5e3f6808f0ef1 0x2c6600680090d8d 0x9a613782690dfd 0x2c6e00680090f29) (w 0x240d281a30499 0x15c5354b1d801a 0x2c6a535c24f049a 0x3c58e4b1b801e))))) (q (q (q (q (w 0x2400686ba963b 0x3c3cb4b1f801e 0xb12590c009001a 0x932591c1d701f2) (w 0xd040194b258b02 0x2ca61ac8344964f 0x146a595c4f90a41 0xcbc2904b2d89f2)) (q (w 0x2cc62168414965f 0x256a599c2350bed 0x155259ac2530412 0x160c27d4b378ada) (w 0x206259cc51f0a3a 0x1cca59dc3dd07ca 0x1d1259ec76f0902 0x17ea59fc8370902))) (q (q (w 0x130c3ac4b418b16 0x15942cd4b438fbe 0xed61b683b4968b 0xb125a3c36d076d) (w 0x160c28f4b4983ae 0x228e2c388a29697 0x1e2a04ac1cd0129 0x1dfc48285d3143a)) (q (w 0x9c0168250839b 0xaf456a85f9169b 0x51c25b4b4f8586 0x4c01b4b518712) (w 0xf6c277401386a6 0x94402c821c806f 0x2d4e2e9878a843b 0x25ca5aac2b90dd9)))) (q (q (q (w 0x8bc55849738afa 0x67a5abc5730afa 0x79c15880c10b4e 0x2764185815705b2) (w 0x37c33b86310c22 0x4cc277863b0d92 0x60c3c287710986 0xcb2060c7790f06)) (q (w 0x10342e284b1073e 0x15f42cd40df89b6 0x173c3c682b18a56 0x30606087808c63) (w 0xf4c2f981cd01be 0x17dc44d80c081bf 0x1d44318878b01be 0xc0c11782fd0eee))) (q (q (w 0x15cc10f83d305e6 0x37e2be859c8183 0x2d5c0608573045e 0x73602f814c8183) (w 0x179a318c57d0b3d 0x115c1614b578a72 0x1dfc2be81d30bf6 0x2d5c2df878b0ba6)) (q (w 0x1bdc58f85390bda 0xdb42524b578a56 0x2d6e1fa832c96b3 0xa625aeca351549) (w 0x193c33081c90362 0xb6c00b80c90c0e 0x199411d823d05ae 0x7fc184867110fe))))))) (q (q (q (q (q (q (w 0x8f402482da96bf 0x19c45b0c87f0cca 0xc260ff830916be 0x151a5afc1ff16c1) (w 0x74c58f454783fe 0x2d8627c85b30b86 0xcb41bc856b0a91 0x2c7a5b1c337153e)) (q (w 0x2c7a5b2c5c31422 0x2d942da829f1426 0x2d8e27c858316c6 0x13a435d837914e1) (w 0x160c5b1822d041e 0x1aea274c3370682 0x2c141c3832d0816 0x13e42c184e90ab2))) (q (q (w 0x146a205c3370682 0x2d8458f84e98a66 0xcb41bc85490ade 0x102c2d985c10b86) (w 0x241419b84f90b06 0x136c569440b867a 0xbc01882c28b83 0x18415386bb0063)) (q (w 0xcb420489e294e3 0xd14003841493c7 0xd0c20886ba96c3 0xcb41be8b6096c7) (w 0x28fc20986ba96c3 0x2d8c5b083270676 0x18453885b90e16 0x102c27c85830a9e)))) (q (q (q (w 0x104c1c486ba8a9f 0x17c42d9471b8e36 0xca419c833b0e36 0x153c58285550816) (w 0x278c19dc4f90b06 0x13e42c1854f160a 0x140e283448e37 0xcec196871b0716)) (q (w 0x13e42c1854f160a 0x13e40e2433b8816 0x241419d85491412 0xe2e12a80b48677) (w 0xcee19d83391209 0x102e2b68229121d 0x16d414f8a13163e 0xcec27c85830b7e))) (q (q (w 0x153e1128b1e8677 0x160c29081f1041e 0x1c6e19d887b09f2 0xa8435d81db0431) (w 0x171c2d985b501ba 0xcec27c85210386 0x1aea150c5830e36 0x278e29082a703ba)) (q (w 0x16d42df84111209 0x160c38d89e30b72 0x1e0a504c33b09f2 0x21fc375859707ca) (w 0x2d438a825f0476 0xd7c1b286bb15e6 0x3043c4853d1412 0x1dd44f185b50b7e))))) (q (q (q (q (w 0x2c7c113822b0412 0x148c0fc871b0542 0x160c29081f1038e 0x8ae19d887b09f2) (w 0x14840f8856d0a9d 0x8ac2aa833b10f6 0xf32115c58309f2 0x17e41e542a18706)) (q (w 0x15fc2cf433b8792 0xf2e1af853c8793 0x11de23984770e8d 0x11dc3a784751081) (w 0x2084240874288ef 0x16bc06e82aa8a9f 0x153c415471b856e 0xadc15e447788ee))) (q (q (w 0x1dd62c589308a9f 0x24c63a68475107d 0xaaa4f1c0590499 0x282616182bd01aa) (w 0x942538c5870bf5 0x9f458f49e393c6 0x8ac3c54b618506 0x7c41284b638b9e)) (q (w 0x40e44b6583e6 0x1b44369864b0c7e 0x627f81e50a52 0x230438a81890f05) (w 0x230607181248c97 0x2d9e04783db1395 0x12525b4c0730609 0x1eda5b5c3270656)))) (q (q (q (w 0x136c42b47b788a6 0x124e2bd849290af 0x25fa524c57d1491 0x192c586497f89be) (w 0x4e0f18012961b 0x292a4b0c57d12c1 0x171451d4a4b89be 0x2a5e2c28a969477)) (q (w 0x1bfa1f6c4df07d9 0x137c19f46ff801e 0x2db62c58ac2867f 0x2bba5a2c57b1689) (w 0x4045a44aef8b12 0x27fe26f89fe9693 0x1eea51cc4871471 0x59c4d747bb89be))) (q (q (w 0x6860d084fc935f 0x1e6227ec3190d41 0xc5c1ba46a189be 0x1e6626f8af086eb) (w 0x2b5a531c48514c5 0x1d45b44ad789ba 0x269626e89a480eb 0x28e21f6c57f07d9)) (q (w 0x16243504a3989aa 0x1e662c487988d43 0x1ae21d0c5830741 0xea41fc46b9830e) (w 0x13b21fcc59f0b36 0xacc15f4af191be 0x2dbe01382c296d3 0x29aa5b8c5bf0bcd)))))) (q (q (q (q (q (w 0xd6429e4a6b80ba 0xbf43d0453d8a36 0x2bf444d870696e7 0x154c03082188e0f) (w 0x89c10c4afd8aaa 0x866487854900c2 0x16d233fc67f0a51 0x7b45044b758a26)) (q (w 0x1ca41ef881296ef 0x27404d86ba96f3 0x179c15b82be96f7 0x2dfe0ec82bc96fb) (w 0x3c56e4b81853e 0x3400786ee9707 0x2ca42904b858012 0x2e1e2e988209653))) (q (q (w 0xdb42a54b89907e 0x26861b689a09717 0x1da5c6c3650085 0x3f415f4077875a) (w 0x2e3e2b9859c875b 0x2aa359c6b30a95 0x3c0d448a19142 0x1bfa5c8c009001a)) (q (w 0x3c0d14b938536 0x2e5e26e84ba972b 0x18225ccc40d0b65 0x1822094c12b0252) (w 0x9e4127412b81da 0xbc45c94b9b8b02 0x160c2ab4b9d85c6 0x9ec1408b92973f)))) (q (q (q (w 0x262c01682be9743 0x2e4c15f4ba3854a 0xb601681d1174b 0x119423583571305) (w 0x2dbe0148b6e9307 0x278a5d3c1d704a5 0x161c2ac4ba9845e 0x2eb60f9853c9757)) (q (w 0x2e4a5d7c0ff057d 0x2ec615f82c303a6 0xb0a5d9c1d31651 0x8ac3c34bb58202) (w 0x115c2f64bb78f16 0x13741a24bb98a56 0x18449c4bbb89b6 0x3c39b4bbd80ba))) (q (q (w 0x58239bc009001a 0x2437d4bbf8896 0xb0a37dc00f001a 0x240d24bc18396) (w 0x137c4084bc3801e 0x243ce4bc589b6 0x1d8a5e3c00f001a 0x57c45b8bc9825a)) (q (w 0x151436d823e9797 0x2f360d182bc8db7 0x3c5e7c00d0012 0xbe417e8bd18dfe) (w 0x179c2f8896097a7 0x20b25eacbd30a72 0x2f225ebc81306da 0xdb44d94bc98272))))) (q (q (q (q (w 0x2f660fc824c9367 0x3400780090f51 0x4cc09c875097b7 0x2f7e097875897bb) (w 0x2f860b781730e51 0x22da5f1c5cf106d 0x425f2c23d115a 0x3c58c4be7801a)) (q (w 0x8f447283b69633 0x2fa603e8be491cb 0xf225f5c1ff02ee 0x103456943c987e2) (w 0x23c4424ad389b6 0x2cde1068b3697db 0xc325f7c22f0499 0xb41614bf184ba))) (q (q (w 0x2fd60f2852897e7 0x24f25fbc08f1025 0xe541ba4bf9811e 0x96c03e893486eb) (w 0x25ec42e87f897f7 0x2ff615285b692f7 0xa82362c6c50949 0xc22150c58509ba)) (q (w 0x57a5ffc5cf0592 0x2fa2600c13900fa 0xb3c3d94be983fe 0x9ac13887a09807) (w 0x279e23e89e6980b 0x301e0ee80f90585 0x286a604c5a11411 0x7645d64a1b83b6)))) (q (q (q (w 0x5c0e44bad91a2 0x216a605c23b047a 0x2d9429e4c0d8442 0x11b44404b658a36) (w 0x30460fc82dc981f 0x19443728c0d1815 0x11e41cd86850d06 0x13c427785270a4a)) (q (w 0x252446f85970b2a 0x32292c6730cea 0x13e441446e585e6 0x254a606c82b0b9e) (w 0x17642784c13812e 0x19d44a488df0b2e 0x296c3464c158ce6 0x15861cd856094b7))) (q (q (w 0x57a346c68d0665 0x2744ad4c17811e 0x306e1c28a409833 0x152a60ec5dd15e1) (w 0x199438782db14f6 0x24c1c283cc94f7 0x308629585e6983f 0x161c27c81cf09d1)) (q (w 0x308e096876089d3 0x3096139826d0f41 0x309e2b383790aad 0x1052614c2671611) (w 0x13f2615c5b90e16 0x1e41284c2d869a 0x295c079832c985f 0x3ce4e383f307ea)))))))) (q (q (q (q (q (q (q (w 0x1e82618c34d0cf5 0x2d12619c3010606 0x1ac44e44c358a5e 0x226a61cca4d186f) (w 0x14ac5b84c3b9562 0x12a625485b6987b 0x1e8261fc4c313d5 0x15941584c418b96)) (q (w 0x14e452b85ec9887 0x4b416c4c458ae2 0x31262998b70988f 0x203a0d0c5270341) (w 0xfcc51f4527811e 0x25141d5832c9897 0x248c1e449458b3a 0x17241f44c4d904e))) (q (q (w 0x1b7e57886de989f 0x8fa5b9c2f916e5 0x2c4c4074c5184aa 0x2572629c3670706) (w 0x3156194832b0e12 0x15ee2b2857b0b39 0x8f24a2c4331289 0xdb43624c57915a)) (q (w 0x316e27c8b2898b3 0x190a62ec36d144d 0x8242ab4643864a 0x89c118855698bf) (w 0x167c2ba8a2a98c3 0xfcc5ad45758b3a 0xb0a2bac5751457 0x3a443f8acd959a)))) (q (q (q (w 0x2d6e18688d90ce2 0x1e82631c1ff05ad 0x1c94632c28504fe 0x319e12a89590102) (w 0xb6c16b80c914d1 0x31a6074887094d3 0xaf44f18b4d15a9 0x314a635c1d915b6)) (q (w 0xb62293c3830a4e 0x19944388a6d94da 0x4e4186867110ce 0x31b62e7882898a7) (w 0x31aa5a7c9e3169d 0x20ac6368b81184a 0x248c37b4c6f904e 0x31bc6358827184a))) (q (q (w 0x31ac6068bac984b 0x1902606c58f0f8a 0x305418785db0bba 0x2e04602872507ca) (w 0x31ac12a8bad09f6 0x1fbc606882b0b1e 0x2eb63e28c251042 0xa3a606c2b31411)) (q (w 0x19043924c1588da 0x2dc4602846d0a46 0x303412a8b811116 0x2eb40ec8c6b057a) (w 0x2eb641087c5184a 0x892602c22f0f41 0x287c2524c0d89f2 0x19c433286af05b6))))) (q (q (q (q (w 0x2a6440f8997061a 0x31b250fc4bd1136 0x8a43d04c25981a 0x159410c890f186a) (w 0x301411b8b770433 0x25942848a0896ef 0x2d1461a87a10452 0x8dc612821916ee)) (q (w 0x152210ccbad1056 0x156c407890f14e6 0x2524292859307b6 0x2004338867310fe) (w 0xc3429f82371046 0x1e840e9851b0a46 0x102c60684f904ba 0x86463688271056))) (q (q (w 0x20ac5d687ef1042 0xecc34383728433 0x29d42a5864d0726 0x2d7c46f8c0b09e2) (w 0xb342ee887f0e1e 0xc243b086710cea 0x2004619830d12b2 0x13cc3ed81ff0f3e)) (q (w 0xece2d081c1044a 0x237c27880e50a8d 0x19c433a85dd0e1e 0x158a072c30d0612) (w 0xe5e2a3854b072e 0x74c28d84f301c9 0x20041d987a10a5e 0x1f6c41588210f3e)))) (q (q (q (w 0x199453440e58b42 0xc341848671059a 0x39410f82cd83fe 0x1e7c41188010b42) (w 0x20ac63687db1056 0xb6c098819e81cb 0x259c1cb413185ae 0x1d8437381310cd2)) (q (w 0x894180860b09e6 0x7fc3cf8823055a 0x7da098c5a10fb6 0x147c4db83450076) (w 0x14bc0e9859f0792 0x14b41fa859e8077 0xec09887a0833f 0x12f462c41318b1e))) (q (q (w 0x28ec2fb881f132e 0xc0c407832d0b8a 0x15cc2ce83f107e6 0x67c3ed81ff0262) (w 0x96412b872518da 0x20ac072825504b6 0x176c2c940e5904a 0x252416683090abe)) (q (w 0x97418686730b9e 0x1e7c3ed882b104e 0x209407288011046 0x3965d687ef0432) (w 0x7e42f688990aad 0x17241f4880f18ce 0x159429a8b450bca 0x19f2098c52b0dee)))))) (q (q (q (q (q (w 0x146c30484fb0b42 0xb5c0e380170192 0x19945af823b05b6 0xc344ac867110fe) (w 0xec3d0421983fe 0x96c15887250ae6 0x1e7c400821904aa 0x14ac37b85d70fb6)) (q (w 0x287201dc131104a 0x266c2c984bd0ab6 0x222c5b8846d0a46 0xc3433989490263) (w 0xebc1bc880e859b 0xcb41e983db00ea 0x26542f9835709e2 0x28442f3851f08da))) (q (q (w 0xa240e0853303a6 0x19d446f8237051a 0xec413825d061a 0x3943f78821175a) (w 0x125401e8724851b 0x11b44ca8975133a 0x74c508851f03ee 0x17da184c8210a66)) (q (w 0x1bdc2e58531143e 0x237c14683090f42 0x209c12e830d0cea 0x1f6c3f78bad0076) (w 0x25542c9428d81ca 0x2524146855b0be2 0x209c12e830d0ce6 0x1fbc5d680e50076)))) (q (q (q (w 0x1f6c096877e851b 0x149c3bf43098ec2 0xb642d38c3f103e 0xc0c4a787610612) (w 0x1abc1668829051a 0xc3433886651226 0x209c12e88210fb6 0x2eb43f780e50076)) (q (w 0x1d840998372851b 0x30cc2a5855d07b6 0x14cc2d285930b2e 0x1a4c10c86470a46) (w 0x5c06486070c06 0x252411d82db05ae 0x21fc332870f16be 0xc344ac86710ce6))) (q (q (w 0x9742eb879f1002 0xa343ed882503fe 0x2eb4072803b104e 0x17b201dc7ef1042) (w 0x1dfa072c5310922 0x208401d821982f2 0xa362c5803b8fde 0xd442ae84250cf5)) (q (w 0x165401b84f10192 0x237c16b82db0b2e 0x21c04686651292 0x256433886730cea) (w 0x203c12e83db061a 0x20042be8589104e 0x1f140ff879f1046 0x160c41287db051a))))) (q (q (q (q (w 0x8643f788210076 0x22da01dc7ef1042 0xa9c35f428d811e 0xc261b6896c859b) (w 0x28221a2c1cb1411 0x3a416143738b96 0x2b44604397838e 0xece02d8c60875f)) (q (w 0xec189828116e5 0x17442e988548817 0x149e44284f08a4b 0xb122a3c6770619) (w 0x3c004800d0346 0x22b412045639726 0x3a40fc858f82c2 0xaf415f82e3038e))) (q (q (w 0x2c1c26e87268b97 0x11b4562460380fa 0x13b422489f88c9b 0x11144d5444993b2) (w 0xee221fc449087e 0x1af431e8913177e 0x110449444498d92 0x112622484f1088a)) (q (w 0x19f62e98c070d8d 0x2362343c09b12d5 0x8bc158469380fa 0x27412946bf846a) (w 0x1a4e12d86928dcf 0x20fa411cc211079 0x226615288858ba6 0x1cb2456c0f90f51)))) (q (q (q (w 0x230659d872307b6 0x32494c1f10a41 0x4bc4d349658572 0x25b6299851e92d7) (w 0x179c21983630929 0x9ac12749758bd2 0xb1c54d4995840a 0x269e0478160932f)) (q (w 0x72c12849ab81de 0x345e149f984e2 0x3c006814e943f 0x29ce097843e94d3) (w 0x1db441a8ac58986 0x13740b285d3107e 0xa945a982a505ea 0x7c437281a29677))) (q (q (w 0x294408b87c90bda 0x250c59d82bf057a 0xbcc1778bda9677 0x2d7e3068592968b) (w 0x28445bbc2f30f41 0x18925d6c4df0536 0x266a312c0f50c02 0x130c12e8bad08da)) (q (w 0x59426e881f0ec2 0x31946264bad89be 0x65c14d8bad104e 0x20843f7801905ea) (w 0x1b925d6c4df1676 0x23743e485ed03e2 0xafc15e8a51022e 0x137c59d8bad1286))))))) (q (q (q (q (q (q (w 0x2eb612d85469677 0x2f0e4298565109d 0x301639685650e55 0x20da612c2a50a49) (w 0x2cec26e8c4d8ba2 0x1e34562876e98b3 0x130c4b54c6182ca 0xbd42e88c6092d7)) (q (w 0x137c3318b3b18b2 0xbd40cb4c599676 0xc34032838a98c3 0x24c316867102b2) (w 0x237431a886707a6 0x3e407b815d0dae 0x130c0b280e9022a 0x207c0c58761025e))) (q (q (w 0xafc26f877f09ba 0x31842e78829054a 0x316441087ef1056 0x1bca032c4df1676) (w 0x148c2c9838b8a8e 0x9742df855b0bce 0x16fc2548a1c9677 0x14e4142859a8953)) (q (w 0x2f1c40c8c598bf2 0x319e6228c5898cb 0x206a637c4911135 0x9745034c718ba6) (w 0xe2e12e838b140f 0x45c16181f10ac5 0xbbc2f885e90bce 0x4c463845f185e6)))) (q (q (q (w 0x97418686731292 0x13c2098c2ef18ca 0x252446f8597182a 0xf6c18686730cea) (w 0x29443654c6584ba 0x2142639c14b05c2 0x31cc2e582a50ba6 0x31ce4a18789011e)) (q (w 0x31cc62c8b93179d 0xbbc179813118ca 0x644a181650be2 0x17c607c8bf28263) (w 0x52c2e582a51215 0x2c5c17985f10f2e 0x10f40b281310ef2 0x2d6a098c0191286))) (q (q (w 0x2d14633883d04ba 0x1e0c3f98813011e 0xbd40cb81650262 0x19400c843d09c2) (w 0x166e622859a8263 0x21042f8c5cf107d 0x10f403284e097e7 0x29442e886ee98b3)) (q (w 0x207263ac14b05c2 0x23c2e54c778ba2 0xa9463b890518f3 0x31d4292843d02ca) (w 0x4c403289430032 0x97458b413198b2 0xf6c1a5803698b3 0x1dac097883298f7))))) (q (q (q (q (w 0x31fe47088a898fb 0x287c1714c81806e 0x20bc2114c838dfe 0x31142b98bda8847) (w 0xbbc6338b76988b 0x30de61b8ac696ef 0xa3c2cb4c858986 0xb8a644c949190f)) (q (w 0x1a12645ca1f14d2 0x2c02263c4c7098a 0xd9c24e855b0a86 0x57c5898a07006e) (w 0x219c489894911be 0x19c4339867503f2 0x17e412e830d12b2 0x12f42774543811e))) (q (q (w 0x298c20c87ca9603 0x3f446a82a50586 0x323626d83ad091a 0x2ddc647cc65104d) (w 0x59441087ef101e 0x3184098801900ca 0xb0a5bbc943191a 0x31863648acf959e)) (q (w 0x172c646c2a518d9 0x249c4a188dd0296 0x59417982ef0f42 0x138400c877f011e) (w 0x4c4032880f1056 0x2d8c3c3406596ee 0x172e1978a448263 0x2ec2522c63d158d)))) (q (q (q (w 0xb0a5bbc0fd05e6 0x24fe2fc8285127e 0x192648c5cf0f15 0xa9415f406596ee) (w 0x325609c843e9927 0x325e42580f31099 0x32663c480c116ad 0x299408e4c9b84ba)) (q (w 0x222c5b88117091e 0x13742e987e70b7e 0x31844404c9d8076 0x1f9a630c46d022e) (w 0x1ddc63085d31116 0x32743ec83dd0102 0xec00c871d04b6 0x2d0c5394c6180ca))) (q (q (w 0x59426e87dd193b 0x27d264fc7590076 0x183c34d83b901e2 0x8fc5fc865b0886) (w 0x110e2378471011e 0x95412e85750fc9 0x71c0f88b1b0886 0x222c3e485c91412)) (q (w 0x17e423685ed0bd2 0x1f843eb87930032 0x13b41ec84c68887 0x183c46f80f11102) (w 0x15d633a830c81e3 0x30842ba825d0fc9 0x1f9c22185bf01e2 0x327c3ec808f0ba6)))))) (q (q (q (q (q (w 0x31840c587590eee 0x5943c987d70fc2 0x1a6e032803b0032 0x30842958c4f0b31) (w 0x27d62fc872d180a 0x25e42e98c3d0e5d 0x59403e860318a6 0x7fc4fa4bf98032)) (q (w 0x18d414988ed05ba 0x45c09c88b7057e 0x217412d8a5f0e4e 0x5945fc8b5b12f2) (w 0x1a6c032803b0032 0x29b44e7485d89ba 0xc3433888670cca 0x20ca536c12d13eb))) (q (q (w 0x95412e8ae1138e 0x1d8c53684dd0032 0xfc44e34a6d89ba 0x314c12a825d0ed6) (w 0x271e5368c950986 0x640b2885d0316 0x217634d80650076 0x2d6a536c0f30ed9)) (q (w 0xc0437f4ae1960e 0xfe429c85e31666 0x297c08b8491057e 0x134c570825512f2) (w 0x13840b285f9032e 0x27d21fcc85d0032 0x2d6a248c75f161e 0x206a248c491011e)))) (q (q (q (w 0x23c40c85d301e6 0x24324fac25d04aa 0xa4c428884b09f2 0xb6c16c85d303fe) (w 0x2c440af863511da 0x7fc6218c9697f3 0x23b4536812d05b6 0x30f43b64a6d8c6a)) (q (w 0x174c536815f025a 0x9744fa801917f2 0x62c4fac49104aa 0x640b2885d07f2) (w 0xfe634d80650076 0x2dc423685230c81 0x2d5a34dcb531116 0x1c5434d87890606))) (q (q (w 0x1e2a34dc165032e 0x29d423685d31116 0x326c34d818b0ea2 0x1d7a34dc4dd0f02) (w 0x326242ec8110266 0xfe434d877d18ca 0x19401d801902ca 0x15c452b87c887f3)) (q (w 0x97441e859d188a 0x20b4629825515d2 0x640b285f909ba 0x1a6e03283f90fbe) (w 0x594394825b16b5 0x20f42e98a6c97f3 0x2d6c0af825504ba 0x2fe40c58765025a))))) (q (q (q (w 0x59434d8813011e 0xfe43ef803b0032 0xfe61fc878300ca 0x1a6e1fc80651205) (w 0x3002536c1d31411 0x1744338873110ce 0x1cc25fccc4d061a 0x313e12d8c458ba2)) (q (w 0x17443b74bf997f2 0x325464bc4c318c3 0x1a6c5fc818b189a 0x19401d801902ca) (w 0xfe433184dd07f2 0x22045d686c88d37 0x32660b2871d07ba 0x313c583816516b5))) (w 0x641fc869b0076 0xc4f80ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4427691501835755520039),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,1188999232510689289),(12,1425454),(16,515043509127709532471063355532),(18,109412682498185),(22,102815881289863),(24,1630343),(27,12987016787981905813536),(29,117660630597718),(41,6494024117452704669832),(50,8228112650818930614425),(58,7564029863616033464461),(59,1067447680156934282),(74,8781442908838773792903),(96,16174653470),(103,127242468005662085500534803),(104,116560246309013),(111,132506990543024),(114,16711753881),(120,39187627820238942663536384255086930921579285291022),(121,75264598474120606522744977),(132,47525417885100442990887960881211252750),(142,9003105606939157643476),(148,123615100178952994481725446),(149,1012654900665982928595003260938),(152,8121040926),(177,10551947470165627813902),(192,702614870398582801),(206,977398780709626007),(207,1085498365570318481),(208,2454451368228686071661726022057990),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(226,133605831139541),(228,161630893957126),(230,914332989407846546),(256,8191340771957957787802),(257,1468216364308684806),(268,963823652343128097),(269,8633918497494601515146),(270,589330187723269991831885406374),(273,25942769225122153660684405521057138665577108447258),(274,16309305525),(277,16309379102),(308,7121253958802984001682),(314,8781519470032237764750),(325,8855306445777454497936),(326,86441553765684210439553055),(327,16711876713),(330,15973703895),(331,10883876259756947619846),(332,1378164161628233746),(336,1058466322915647630),(340,1094477525801844870),(341,1089973376486105234),(344,136905372827824),(358,133605831172243),(360,74957828291418468139728920),(388,109411771653779054783848495),(398,68625898512183373512982781257176440906),(402,14794739153262386675778),(408,23757406307),(409,1468220762355195910),(413,936862535504150670),(415,968391031765778567),(418,1089973376486072489),(421,1589832797848731696),(428,130857051955366),(441,1121531013631525030),(442,262473514905463726972644950026),(453,34156139337725794375295008),(459,319511),(464,8966180598542350631118),(466,62871706699349633019265160),(470,14429864089),(471,534853270023877722919169892497),(473,8781708622316568699019),(474,12322906976431257542726),(484,1085495067438088337),(485,1117024664621293736),(500,132505379938511),(502,1085485721589465289),(508,616561545074634142820714356801),(511,2332724719933924086383570313297926),(513,12470512451469814947858),(517,963872585577275478),(529,539769967974524117407022727196),(538,133605831155925),(541,3579082729848245190685),(543,29319845736439717038383130),(545,186344292493318614780323798856860233552814590753234973),(547,1067475172176052429),(548,29319661219454985995280398),(552,1121529913717514440),(561,8191327264457341853834),(571,136353804386393),(584,4178636939197363576234285742686239),(585,1085496717980950733),(591,15973671119),(596,9187573053174146883762),(599,1794255),(601,67103463608387038451679386),(604,8670960626972128403595),(611,123314123386407213708361757),(612,7674638247921580048399),(614,121510733349021),(626,130857454583977),(627,999917878962077849),(628,1121529913650045097),(634,3209999204295301636121),(635,990912328639307915),(637,16242262243),(638,282280555275775397087943393298),(641,1675405039931916340),(658,16644980823),(659,29319698112917294823948302),(660,1621361843598065704),(666,132506923630800),(669,1121530462063894697),(670,9150666055327558205606),(672,102815478497427),(673,4523517117627184358623774737956895),(675,238048629882912),(676,133606502392010),(679,16443154598),(688,269902968788200383292715319340),(689,842272097908883606),(698,235299850813472),(701,132506923434160),(711,14206428078128464511811598),(712,911186135677808726171221499951),(717,75264524673638460604883097),(725,122060220809351),(733,127558517186767),(734,968389382498336903),(736,986406529988247702),(741,1932153646918262798),(746,213863065600086),(751,1020099166546597742856454406176),(752,8560081976655523029137),(754,1121530463473434833),(760,16241336416),(766,14351864145614343323654),(767,71939277558301695017074823),(768,14499438098204019736582),(769,8227896424701978992655),(770,117269494144196338226946082),(771,14942159955973048975366),(772,15089733908562725388294),(773,15089887040847405711394),(774,3023169),(775,3514655),(776,3547451),(778,3318029),(779,3350797),(780,3481873),(781,3514641),(782,3547409),(783,14647165183078376472610),(784,118211460325578),(785,3186967),(786,212945635287595744712930181126),(788,3449113),(790,3416349),(791,3514653),(792,132506722107568),(793,3023135),(797,7083964099453872504862),(798,3547423),(799,14499591248083033849922),(800,34155991763778151360233489),(801,297140067504086453401722355778),(802,1053874751552184350),(803,222109402808406),(804,1094505567106973866),(805,9664208929),(806,1855602349998571552),(808,3350823),(809,136905506881717),(810,1445681871819456550),(812,3481903),(814,34155991687194967395319822),(815,2028466290842674116885172300431366),(817,16644751456),(818,3383611),(819,2580783),(822,71939757236704607076925582),(823,80273610948675),(827,3547457),(828,3187043),(829,2028448957264014187361744988487686),(830,1089955232262209623),(831,297137347420929252496962289698),(832,3187015),(833,14942313105852063088706),(834,15052993570294320398402),(835,932341341543014539),(837,3318087),(838,1837515931799576582),(839,136905641001160),(840,80273610948709),(841,2398288416358994722833),(842,3023183),(844,3481935),(845,4523507242520132145794114237505567),(848,8634058129426297249996),(849,999917878962176201),(851,3449175),(855,3383643),(856,2842911),(857,1562807901146923050),(858,3514715),(860,544988887400325145),(861,80273610948638),(863,16712081581),(864,1925342),(866,3394610777814538207258),(867,1089951383434608754),(869,1080944184179867760),(870,8966203116540420317386),(871,130306356682952),(875,29319845686869884500394006),(876,132506923507916),(877,267427390867211961919565250574),(878,1292586425275514912),(879,1634859997224173600),(880,73148203431966121018425546),(882,102816418168971),(883,8781582520427289559175),(884,702641815480746012),(886,134156593750236),(887,1116972981198831736),(888,16712106153),(890,3416435),(891,16712007861),(893,1053941280395296874),(894,3579064710499651502097),(895,98968060395688),(896,8892402621749313249456),(897,282270278151781429998077952006),(898,130857051168839),(899,8966117539350064611467),(900,133605831188693),(901,133605831123122),(902,24181431311140196295327758),(903,3383659),(908,23879015370781403396653070),(909,134704335896755),(923,810742502202212376),(924,1121529912576647383),(938,1974494),(939,9150666055327558607046),(953,1089990971155439762),(954,11745443982),(967,2974049),(968,133606435135689),(970,837749804301860922),(971,864771402066083904),(972,118211392749710),(974,927821796849270862),(976,963869287847886934),(978,981864992377716826),(980,80273610948704),(981,589330189051624734467613622470),(983,1292583126337929242),(985,1441205211435040793),(987,119861331779735),(989,8781623074816718921863),(990,34156139369260888915304480),(993,417831),(995,63169953139549035506647062),(996,16711876789),(997,8597155634079757295766),(998,12987052816778589241376),(999,134704336044232),(1001,118761685901459),(1041,136905573138528),(1067,1094495120471548102),(1068,783705507583754289),(1069,1639370194860736556),(1070,8043708243427744768027),(1071,12322934001327489499206),(1072,98832748210268439733944326),(1073,14832836817),(1074,8781650092016033931406),(1075,3383583),(1076,2629919),(1077,70730351788228314701971594),(1078,157784281055264),(1079,1117024659184681049),(1080,10551947470165694996502),(1081,708176663915671775896394014742),(1082,783720353071489158),(1083,1292568830941724704),(1084,837722313356206107),(1085,133606435258566),(1086,119311441690777),(1087,3383599),(1088,12986944725439260139551),(1089,2892063),(1090,16241131607),(1091,10588867995857018429471),(1092,1080943081916342302),(1093,16712098008),(1094,2028448957264014187371642338213922),(1095,8929224050653963935945),(1096,1058466873409683663),(1097,9150666055327558467782),(1098,8966117539901095993546),(1099,8892402629445894381713),(1100,102816350470231),(1101,14832853192),(1102,116562259992721),(1103,954876934080757899),(1104,111526358554691710335696904),(1105,1058448728514674830),(1106,11745280135),(1107,579423041886100374585972310154),(1108,11806425149669892284448),(1109,8855419025868775497821),(1110,689133765914607712),(1111,136355548889175),(1112,12953460911),(1113,1458199),(1114,136352327458880),(1115,10551947470165694996494),(1116,86441775180659589822799886),(1117,75264524673631866286899405),(1118,11142315338119512449038),(1119,91280762353385084899541006),(1120,1080977169931051089),(1121,109962371203209),(1122,8191349782456284356758),(1123,999917878961823894),(1124,1364608281359892494),(1125,2398342468351354470426),(1126,4908922547125590342974219367334092),(1127,71939277589826895562850446),(1128,130857454813359),(1129,8338793078423386849326),(1130,136904768675993),(1131,136905506832562),(1132,2398292919958622093326),(1133,10536615994),(1134,963850593868234838),(1135,3514721),(1136,2892097),(1137,3579082725450198679584),(1138,24181431311148993462222862),(1139,1292586425543950368),(1140,2892123),(1141,34155991763778153507848224),(1142,3416379),(1143,2580767),(1144,10536878138),(1145,986404880519848090),(1146,130853696299178),(1147,194068164771872),(1148,19647110820272602746191886),(1149,133603213492374),(1150,3547439),(1151,999919527894008008),(1152,14315123807345938333762),(1153,136353804664890),(1154,16644751390),(1155,136905573990601),(1156,136355683762240),(1157,133055269830720),(1158,136905506963634),(1159,133606502391978),(1160,2398292928205429145614),(1161,3383631),(1162,29319698112943136232964110),(1163,29319698112943135964528654),(1164,3416411),(1165,8781650096414483144846),(1166,136905507012824),(1167,2744607),(1168,24181431293125797785845774),(1169,1121524414682103894),(1170,1085498365838753937),(1171,11342651527),(1172,1071984819587039401),(1173,589326561757607511420547760262),(1174,1482918),(1175,15570878639),(1176,1089954680358510679),(1177,999913480378507403),(1178,19647110820264355939139598),(1179,1914073827399745550),(1180,1094495120404332698),(1181,981870487116439579),(1182,14508844000472858901004302),(1183,8892335060605459415185),(1184,12550586515),(1185,12550611091),(1186,8892402621749917253808),(1187,1080978823158759568),(1188,3481969),(1189,1914091971019407408),(1190,1121528813534765263),(1191,130857655943341),(1192,131955691233424),(1193,999913480378237063),(1194,16712106089),(1195,1071984269093101734),(1196,2398292928205697581070),(1197,71939720181062681064751242),(1198,9187559541275551695048),(1199,9150422825756194070571),(1200,132506990420137),(1201,1071985919098216587),(1202,134701718503563),(1203,3481963),(1204,130853629173902),(1205,29319808829410534100279318),(1206,1121527162387898534),(1207,3416427),(1208,1103514963975757970),(1209,132506990543049),(1210,1121530462466654360),(1211,71939646493174924548374592),(1212,1080959577744744497),(1213,8855301942176215605295),(1214,133597307232307),(1215,118211393175694),(1216,999917328870465671),(1217,8191349782456284315798),(1218,1630397080533745738),(1219,8855301946026721869968),(1220,864793395117564060),(1221,16308986022),(1222,11141300275),(1223,7084387452663326171179),(1224,133603213525146),(1225,12953428128),(1226,8781492448434943303822),(1227,1000285777286411089550051131417),(1228,977398780709625990),(1229,3579082729848245190688),(1230,12987016787981636993041),(1231,136905506963643),(1232,10588913033502559690766),(1233,1818831),(1234,1058466322915647686),(1235,10551893420373096783894),(1236,36890519250730488161581304996241334294),(1237,86441406191725022686732313),(1238,999919527894032538),(1239,10551947485558790660121),(1240,133605831098555),(1241,264946977058585753522872246294),(1242,134156726722611),(1243,130855911104678),(1244,134156727967954),(1245,157783878352922),(1246,34155069322960886986653713),(1247,70730351792736862400528588),(1248,130857052004487),(1249,34155733486843123370377230),(1250,1121528814340014256),(1251,22747106045834526512885426210358885848257965326367),(1252,104576031414278396255133725),(1253,29319698112917294823981070),(1254,1228851),(1255,10551803340134145040406),(1256,64987548258139110620332170),(1257,118211594543254),(1258,8781650092566124912779),(1259,1562802403186245664),(1260,29319845736440270149648410),(1261,29319698112943136233275424),(1262,29319698112917294823981078),(1263,13577312604388730871887),(1264,132507124908201),(1265,1071953480082833547),(1266,8966117539901095518355),(1267,12987052816778052313120),(1268,106114214789265),(1269,12765561280206010277917),(1270,297137347420983308888509530152),(1271,130857454657671),(1272,8191340768109532520602),(1273,73148203422957272563351750),(1274,186344292716342405138890540679253894152761452265734175),(1275,134156593627341),(1276,1071952929924194446),(1277,999917878962176135),(1278,16711876821),(1279,8781618568468245332103),(1280,71939277558301698439864459),(1281,1657452763560935472),(1282,240187873930747283524966146070),(1283,111225344855148633803726895),(1284,133053390684326),(1285,1121518367435989142),(1286,16712106073),(1287,14161428627),(1288,16711876777),(1289,136905171419305),(1290,136905506963637),(1291,136905574195416),(1292,8781695138458674839758),(1293,1071980970021085319),(1294,136905507045596),(1295,98967590625448),(1296,11584965138294637936671),(1297,1085498367248244934),(1298,136905506832565),(1299,12765561280205473407007),(1300,74961592138866218084401350),(1301,132505379938449),(1302,16175161566),(1303,1508759207657734176),(1304,29319845686895725909377038),(1305,240188175867049786649616834577),(1306,136903762043084),(1307,8191340772507713495179),(1308,1094492921246490777),(1309,133606502260949),(1310,15772401871),(1311,71939794188743398680805580),(1312,116009685147786),(1313,122060287959175),(1314,15975290212992829071374),(1315,589330491467565092710152233102),(1316,136905372827856),(1317,118761685926095),(1318,10551893412126692425745),(1319,1504311682318065678),(1320,1458311),(1321,24181431293125797785845777),(1322,995415378108162204),(1323,136903761952921),(1324,8191327264457945694343),(1325,98833855168052293745909794),(1326,238048629948448),(1327,16712081624),(1328,157784281120800),(1329,136903627808921),(1330,15638225046),(1331,999917878962077719),(1332,8043591158639566749851),(1333,8781442908837834277003),(1334,133053390684329),(1335,122407096840658888262115334),(1336,15772401839),(1337,29319845736439717038383133),(1338,3579078226248617820189),(1339,1099010266179010764),(1340,1094496769738989715),(1341,1022605575950266458566918889514),(1342,136905372663977),(1343,8892402629447505019053),(1344,34155991687204313848217632),(1345,1117025764334338260),(1346,1117025764669882573),(1347,1384598),(1348,7969754636150751019153),(1349,1121529913046376658),(1350,12765628834750780817487),(1351,14429790361),(1352,1121518367503212697),(1353,1441187618443493401),(1354,98832305488410670100766730),(1355,8670969628123868012742),(1356,14832697501),(1357,122105197422654854925770786),(1358,102816485294234),(1359,133606435135701),(1360,8892402596458196713614),(1361,71939277553795349765021835),(1362,981904030141407378),(1363,100957333602311148436799560),(1364,132506319511753),(1365,8892402629996925550791),(1366,1094507216374522057),(1367,1085498367919333575),(1368,1085498367919333552),(1369,999920078253801619),(1370,8892402596457726746766),(1371,1585388571379564576),(1372,130857052070023),(1373,4827792908710909820252891741536394),(1374,29319845736440270149992480),(1375,71939757254718455763255434),(1376,70427603630808318149271692),(1377,1071953480082866345),(1378,3579078225696647274525),(1379,10551947455322220896270),(1380,116562125750471),(1381,999919527893991578),(1382,1360169554059583502),(1383,1950141105245118478),(1384,941365585442832528),(1385,1094495120403939478),(1386,98416425255046),(1387,8781636581217151434894),(1388,1094498968963571890),(1389,1433750),(1390,8781438389294415822982),(1391,8892402627794479456427),(1392,62264992665206998060761119),(1393,8043465016613079097377),(1394,1441187618107924497),(1395,7969714102104837243027),(1396,7711671320714378879023),(1397,166579971440682),(1398,119310904795302),(1399,124259244040358),(1400,1932097572630626336),(1401,130857051480199),(1402,999917878962102422),(1403,999919527356768410),(1404,4908892835657731691631724427624587),(1405,1089992620221554834),(1406,71939794188743396533059756),(1407,1121528814340161702),(1408,1585388571379499040),(1409,10066747431),(1410,1071985919098724522),(1411,113259361722383),(1412,13577312602188029493265),(1413,34155733468823776722681870),(1414,12886081569),(1415,927843788289327131),(1416,1080966175620202523),(1417,12322934001327489499150),(1418,702614872546091038),(1419,927847080649941007),(1420,1089970077414260850),(1421,837768498281513018),(1422,8781460923787441963176),(1423,98967590600734),(1424,864790096045736000),(1425,97868280176775),(1426,1085464278964977830),(1427,7637699726526800527495),(1428,8781668110263102259334),(1429,1094505567106941094),(1430,1094505567107219622),(1431,130857051668551),(1432,995415378779332754),(1433,16376365229),(1434,71937949244090909535092874),(1435,1071985919098577069),(1436,133056477839526),(1437,75264598456045727423782944),(1438,9150287705671201398812),(1439,9150566928848098377817),(1440,1818799),(1441,837755298839748666),(1442,12550733920),(1443,12322906976431257542670),(1444,118209446797447),(1445,129208187142310),(1446,1071953480082710663),(1447,1071979318673268902),(1448,8670969634721742692491),(1449,16241057822),(1450,132506923532469),(1451,136905372303390),(1452,12765628834750780792858),(1453,2398292928205026484238),(1454,9187460452737296728210),(1455,1445717610041507888),(1456,1085473625149415454),(1457,15771574302),(1458,74962256325243357290086542),(1459,279803768576604364068803043354),(1460,1482902),(1461,119311374590104),(1462,96768768688297),(1463,1171591),(1464,16712098024),(1465,117660697559126),(1466,1099011915781652647),(1467,14429937817),(1468,927820695659610193),(1469,932341339932188702),(1470,136904768397462),(1471,1458351),(1472,16308936879),(1473,589313866818858806467603021958),(1474,1116991675178483832),(1475,14362239072),(1476,16242098272),(1477,13355924648408021327914),(1478,1049431082355728518),(1479,1085498366040080557),(1480,124806650757288),(1481,102816351092904),(1482,6641602578041531351174),(1483,986403781008244890),(1484,1099011914909573335),(1485,1085463728873414798),(1486,842266600082219162),(1487,129758144315562),(1488,869297544433639569),(1489,16308985991),(1490,102815881298070),(1491,1071952929991278727),(1492,1071952930192801931),(1493,1058470170803429546),(1494,1950094375933706257),(1495,14429864083),(1496,12550766742),(1497,8781668110263102283910),(1498,14429765767),(1499,7651278878),(1500,1121528813333438615),(1501,1004423126850265222),(1502,1094495120404078731),(1503,10551929462364255281166),(1504,11745435798),(1505,1117023007769755754),(1506,122609975640142),(1507,927840490828922958),(1508,981870484633411611),(1509,86446239585456102966550542),(1510,97866333896838),(1511,810745801005662354),(1512,12081004712),(1513,1581224),(1514,16712081601),(1515,981897975645864011),(1516,1071953480082833451),(1517,98967590600800),(1518,85768014356507),(1519,6862891406993494630427),(1520,79167052046361),(1521,136354072518746),(1522,225322920576877649162462814222),(1523,54408008319304680359378960),(1524,264946673646399610962649014289),(1525,264948488215770193770485899281),(1526,13023757126250176700438),(1527,1071952930192834726),(1528,1441214007527989280),(1529,16644980832),(1530,1621361843598065703),(1531,927794302950825999),(1532,5030577367087282223300664614977567),(1533,19647110815760756311769105),(1534,134156727763131),(1535,2454436501159933558788927737159714),(1536,86441553675605619815735313),(1537,1441218407722131481),(1538,1067432284041068560),(1539,1253511),(1540,102266662338675),(1541,11143157505202449629224),(1542,16309379253),(1543,12987485162342346924063),(1544,1414224295198343194),(1545,999913480378261639),(1546,16710967385),(1547,10551893420373096783898),(1548,589330188498078278923557355655),(1549,8080624277619236724887),(1550,15827851404130195546144),(1551,71939277607841844432085131),(1552,16712106225),(1553,7895909072372517560347),(1554,136351992668247),(1555,8892402629445827535018),(1556,13577312602188029632529),(1557,8966135553199758000274),(1558,2312442309725920209139147519655954),(1559,1071953480082833423),(1560,16617155289764583561958757454873444358),(1561,117659019747414),(1562,132506923172009),(1563,264946977058585738679398146062),(1564,2170445636063934371261629612638225),(1565,8892402629996522987696),(1566,16712098033),(1567,12765583798204147130397),(1568,9187582048275350749270),(1569,136905372819632),(1570,136349106233360),(1571,1414162721943052317),(1572,16712097961),(1573,4888650045274046758093280920584337),(1574,136354072313943),(1575,4523507237985996180901407482191903),(1576,1360184397399375886),(1577,3357600187829731983391),(1578,9187573055373908394197),(1579,1292559484488859662),(1580,7600923311622486089743),(1581,73451025250231382111993990),(1582,104576031414278396255363103),(1583,8781713157803979694253),(1584,136349911539740),(1585,1414189110826254383),(1586,75259801672063923410821152),(1587,9187564038824442142865),(1588,10552217703737335218207),(1589,15973351599),(1590,133055269249110),(1591,1121517817948741785),(1592,133054732099662),(1593,4868320579136535173429207488651296),(1594,9150571451693072007255),(1595,136353266982990),(1596,56523849801471930996621343),(1597,34155991763780352463994912),(1598,8855419025868774957083),(1599,13023910258534722691104),(1600,279803768724178326555694850080),(1601,842272097908883610),(1602,264948488215860256965866528782),(1603,13577925153312284999728),(1604,15680853977715173883952),(1605,65893357062026658399453340),(1606,963873136607961174),(1607,5050914267209233323180780675260448),(1608,16241336350),(1609,16308986006),(1610,29319845736439718850330655),(1611,9150287675434363215959),(1612,30907816726501532976249720668873416735),(1613,1121432044631875614),(1614,3772914452891276562421185457152029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c0af812d18c1 0x31da630c30d0ce2 0x31866308c9f811e 0xc2c16882af05b1) (w 0x219c4768671055f 0x1dbc096815f0c6a 0x96464f85d105a3 0x313c0c58c6104ae)) (q (w 0x640b281051206 0x1a6c1fc80650076 0x1a6c1fc89048d37 0xafc08b8a5e87f3) (w 0x19241e085208d37 0x242c0fc81c709f2 0x22f43fb823d047e 0x18e432c807d0bf2))) (q (q (w 0x59426e87f11802 0x309c52b8a5e8783 0xb740fc81ff0fee 0xf044bd869b0526) (w 0x1c7c600863511da 0x1fc409c81650bf2 0x130c64a43c189ba 0xf040c5875b0d37)) (q (w 0xf060b284dd0fe2 0x59438f83dd0891 0x45c4454c018fe6 0x8fc3fd81c70586) (w 0x57c31c86590ba6 0x1fe2627c165025a 0x242c22483db01e6 0x62c3ad8c4f04aa)))) (q (q (q (w 0xf043f68b171802 0x1fcc01d801902ca 0x22d403283f90faa 0x1de403283f90076) (w 0x172c32d43c187f2 0x71c38d823f08ce 0x3f416182bf0bd2 0x1f641ee825b091a)) (q (w 0x165c3f243f989be 0x119c3f185d90d9a 0xcbc1b3836d097a 0xee41db84ef0fce) (w 0x1a7436486f30b9e 0x3f464c8bad08da 0x96c1ee83f90fd2 0x5943ec87dd0e3a))) (q (q (w 0xfe626f8b0709b6 0x17a4161871b0f95 0x123407e83ad11aa 0x108e23c84228b97) (w 0x1b3631c86591599 0x2f1439188b904b6 0x108a3e5c4df160e 0x279c2778881073a)) (q (w 0xf7430d88df0152 0x96c41b85751006 0xe74366828c873b 0xc24602439d84b6) (w 0xdb439544238ab6 0xf4c56883b70a92 0x25e42118ab10b3a 0x1cbc566825504ba))))) (q (q (q (q (w 0x25bc32c86990b9e 0x1cc414686350c72 0x3f43e5839d0e4e 0x5942fc83f90b96) (w 0x6426f8b0709b6 0xf040cb815300ca 0x196407e8acc82a7 0x1ca4146825b0c72)) (q (w 0x54c3ef8813105a 0x19400c8165160e 0x54e1e084db09be 0x15ec1cec2550619) (w 0xdc3f183d30fca 0x19c435e89c909de 0x2b1c31a88671232 0x1f743ac808f1686))) (q (q (w 0x8e416d43f98fb2 0x8e633a866b061a 0x109c05f83991861 0x56443884ef09da) (w 0x18bc30788df02ae 0x21743af84c30472 0x1ffc3cd8815178a 0x137c044808f0106)) (q (w 0x169c61640bf89b6 0x13b420f80cd0732 0x30fc0ac82d909de 0x2f1442e875f0986) (w 0x136c26f843d102a 0x7f41ea806682af 0x131c16a84ef02b2 0x2a6c30582930c2a)))) (q (q (q (w 0x95c12c82c9075a 0x279c096830d0616 0x20bc3d188030ec6 0x23b43168837178a) (w 0x219c35e86710c6a 0x19e26d80bf1796 0x2464476862d02ad 0x2f2c43386bd0c6a)) (q (w 0xeb20abc4db017e 0x4e40acc2d90526 0x18d447685cb00ce 0x5941fc80bf1796) (w 0x136c26f80650032 0x54c0c580a50782 0x18d44768158817f 0x20b449d8159851a))) (q (q (w 0x62c05f87df1026 0x19400c816502a6 0x2fe1e084db09be 0x4c20a9c25b0619) (w 0x54c338887f117e 0x2c1c12d85cb0f1a 0x6426f81650e2a 0x4c61e08065017e)) (q (w 0x319446a852b0f11 0x19aa0a9c4df0efa 0xeb414982d9183a 0xb6c5b1864483fb) (w 0x7f418586710cca 0x2f7426181530f1a 0x1e04098818b0ea2 0x59405f87830eee)))))) (q (q (q (q (q (w 0xf0426d80650032 0x21ec4948b20817f 0x175c4848c0d09f2 0xc9435683030906) (w 0x1bf42778349097e 0xcbc3f587f50bf2 0xdb43fb83dd14a6 0x65c1ee83b706d2)) (q (w 0x10f40b281050e3e 0x137c3f687790fe6 0x1922098c4db0fe2 0x242427e80cd1822) (w 0x1ab424185d70b9e 0x13b41ec841f064a 0x4e43f587f509de 0x1fdc1b383690986))) (q (q (w 0x130c61f89c9144e 0x1af4098818b0eb6 0x219c47689190d32 0x22dc09c86350c72) (w 0x1de43f68b170fe2 0x136c05f87f30faa 0x641e0843d09be 0x4142fc816500ca)) (q (w 0x2fe0bc8b5a80cb 0x262a066c07d04b6 0x3114392413183a6 0x15d43078ac682a7) (w 0x7f60668018832f 0x2ff2164c6710619 0xb562df888b154a 0x1c943938ac50e25)))) (q (q (q (w 0xd260bc84dd03fa 0xbd41a481fd0e45 0x11b42718c8683fb 0xbcc6338bc68693) (w 0x29cc3b6436985de 0xe6626e85d3106a 0x174c41a84c30ed9 0xe6626e81790732)) (q (w 0x11b43e48a110019 0xbcc5d880e912d6 0x207c3b08c0711ba 0x250c17a82d50732) (w 0x2c9a1ccc4dd02f2 0xe407c809703ba 0x1494636882a8783 0xbcc1778a688847))) (q (q (w 0x7cc28f442789ba 0x2c41de84fd83da 0x144213803d0166 0x17e44a1814f0126) (w 0x1940fe82f509ba 0x46c21b80d0877b 0x3e452880d18246 0x74c50f44278072)) (q (w 0xa944c582e305de 0xbbc006443785e6 0x10de21b84228c2b 0x10da317c6ff1915) (w 0x2f1a1ccc399077a 0x82e1768b9d0416 0xef60a581490f39 0x31c41528b3b0951))))) (q (q (q (q (w 0x138440783691032 0xe6400c817903fa 0xb8c0f6805286d3 0xf429282a51316) (w 0xda417982ef178e 0x109c1de89430f3a 0x1940fe880f05ea 0x196a029c39909c2)) (q (w 0x23c05f41fd95e2 0x240078be6817f 0xbbc1798c8286d3 0x4412d85748733) (w 0xb0c01180d08023 0x42068c0f914a2 0x49c0a5815f0c1e 0x14e42cd401182f2))) (q (q (w 0x2e4c05f825512f2 0x17e40088c7905e6 0x138400c808f02f2 0x3444a180530762) (w 0x19f2008c06505ea 0x12b40a581a91362 0x319c63943bd9286 0x441de839918ca)) (q (w 0x640bc806501a2 0xbd402983b109c2 0xef60a48c748023 0x640bc8c2518f1) (w 0xec42708011077a 0x5540af401180a6 0x186c30784ef0152 0xf745d685750d92)))) (q (q (q (w 0xef6047817904b6 0xef43928c67191d 0x31e414d82f30f42 0x250c06888dd0296) (w 0x2e92068c76102f2 0x237407c892705e6 0x31e21dec14b0292 0x20ac1de8179191a)) (q (w 0x138417a801101a2 0x6403280530762 0x3c00681508023 0x17e413f8a7e80a7) (w 0x1cc52b812481a3 0x384007815b007a 0x38e071811a807b 0x17a42e480e50659))) (q (q (w 0x7c4504415194ae 0x1f1a1dec5ed1116 0x3124536443781d2 0x14e26e80530953) (w 0x282400680090345 0x2f3a29cc88b077a 0x7c45b8459b8dfe 0x44c15f82c30556)) (q (w 0x249c0dd807102b6 0x1c626b85390b36 0x3c16181ef0235 0x38603880e101ee) (w 0xc0c0a8830100a6 0xf601e807080a7 0x5e4391825b15c1 0x51c0a1879c80e3))))))) (q (q (q (q (q (q (w 0xc045e38927007a 0x134c181815100e2 0x64032805309c2 0x8c071403d8022) (w 0x3e449382c30012 0x14e0d38bcc8047 0x382038c1470286 0x54401180710602)) (q (w 0xec427080238606 0xf60088065007a 0x1d6412d807d032d 0x1c60bc871d0fba) (w 0x334393869b0e25 0x13740bc801900e2 0x1f7464e875880e3 0x137403889c702f2))) (q (q (w 0x1c72038c1790032 0x15cc15840cd819a 0x17dc15c830481c3 0x3840a884cf0ae2) (w 0x124412a897901c7 0x3360bc8019019a 0x95412e80e30fc9 0x23c22180f10aea)) (q (w 0x1f5c3f087d90eb2 0x6406681790f26 0x1c427080cd13ea 0xec0bc8019007a) (w 0x257c427403d8022 0x20dc0bc8c5280e3 0xc045c240cd89ba 0x15cc1e4852f01c7)))) (q (q (q (w 0x97442983f10b3a 0x130c3b780cd04aa 0x2fe42fc8837192a 0x17440bc801909ba) (w 0x4401e803b1206 0x6405f881c819b 0xb442b980e281e3 0xf4c2ce859f0a5e)) (q (w 0x95c12c88530892 0x23c078825504ba 0x5e408285f9103a 0x3342e880191206) (w 0x46008803b007a 0xf63ce81450415 0x1892066ca390659 0x2ddc00840e38036))) (q (q (w 0x44e2e7881a81e3 0x8fc09b813501c5 0x19c4433887f02be 0x20da071c30d11b2) (w 0xeb208dc4db0b96 0x9641574143853e 0x1b34476867104ae 0xa34047863510ce)) (q (w 0x172c3f4881d0272 0x64082811b01fa 0x3c400884df02f2 0x28e4492832c8237) (w 0x96c3938067033e 0x173c41a80bf04aa 0x1f745e285431066 0x175c26d81790bf2))))) (q (q (q (q (w 0x2fe2fc892480cf 0x1f9c0cf8a39065a 0x95412d871d0b9e 0x23c2a180e30fca) (w 0x1e4c3eb87d907f2 0x10f40bc81050bf2 0x6403384db09be 0x206c0cf80cc82a3)) (q (w 0x95412e8819017e 0x17e40ab87cb18a6 0x173c0bc80fd09be 0x19c0a8813902b2) (w 0x3c408d81790032 0x22cc34940118022 0xb5444240679132 0x4442089431042))) (q (q (w 0x52c44c8c78819b 0x1ca417a84270f52 0x204c4a1882100ce 0x194066801909ba) (w 0xbd43b240678022 0x1744008806702d6 0x225a033c0111042 0xab454d40cd8bf2)) (q (w 0x46e03580b281e3 0xc045ed8c491109 0x4441086630606 0x16fc12e882282a3) (w 0x198c2e9883f18a6 0x20b40a8876502d6 0x1f7c410801909ba 0x1ca20a8c01100ce)))) (q (q (q (w 0x97412d883d01e6 0x174c41f8b5b04aa 0x544409808f0cc6 0x3ce00c80111042) (w 0x55e16b87c30481 0x5ac3b280230cc5 0x1940a884e101e6 0x2eca033c01100ce)) (q (w 0x21f2079c5f909f2 0x13cc597415187e6 0x17e45eb854b0776 0xc0c5d841599026) (w 0x20b43668ac70eca 0x137c409808f09b6 0x21020cbc0fd0032 0x23c43b241ef8b9e))) (q (q (w 0x19c3ef819702d6 0x54449f41978022 0x2d140a8c0fd1512 0x97412d883d0e52) (w 0x19c00c8065032e 0x312a0cbc0110fbe 0x20ec2b480cd09f2 0x259c12081c702b2)) (q (w 0xb6c33486590d32 0x243c41d41598bf2 0x8d4114815903fe 0xc045438bda82b3) (w 0x38c0b587650606 0x20143d3810501fa 0x137c409808f087a 0x19c26d882d0032)))))) (q (q (q (q (q (w 0x5645ed40e38022 0x17c426d84df0286 0x23c2e581511082 0x4e416984df1026) (w 0x97441e84db105a 0x38c00c825b0e52 0x1940088067032e 0x1df426e87808023)) (q (w 0x1d7c1b6876880cf 0x5662fc8abe81c7 0x6260c181890e25 0x128a0cbc0f70d75) (w 0x2412105c4a507fe 0x3c37442af9936 0x1da168c00d0012 0x167405d80b9009e))) (q (q (w 0x174c624878a80ef 0x2e63bf8905163e 0xbcc05c80fd1761 0x443bb801105de) (w 0xb560ff82da8177 0x34004800f0d95 0xfce0c1875e860b 0x1ec442288091119)) (q (w 0xffe01f811a87f3 0x17e42aa822915f9 0x441578018884f 0x295c03780b0855f) (w 0x142408e41198232 0x110e2f485e7091e 0x1d4414f83030171 0x1e042218a75057a)))) (q (q (q (w 0x2414445846d0b7e 0x114458a8b3a8887 0x30843c484430046 0x241407282d30b7e) (w 0xec2e982af0f16 0xb4c03280110032 0x54458f40238176 0x96c3c487150182)) (q (w 0x3042cd415184ba 0xeb416182a703a6 0xabe3c5814301fa 0x152c2cb813b0341) (w 0x23b44b786eb05ba 0x8ec10f865710fe 0xa9c0e381d30b36 0x3f41d682c30526))) (q (q (w 0x21c046814303fe 0xabc3c483db11ca 0x1dec3b8815117fe 0x2d8c3c3836d03fe) (w 0x137c3be84db0f02 0x1e342e7878b0286 0x2ec16980230b96 0x8e00880650032)) (q (w 0x4601180110f05 0x14d2011c32f126d 0x21e29585650bca 0x1c7a046c5f9166d) (w 0xf4c1ee859d04fe 0x297c62a40bb8bf2 0x16cc08e80dd154a 0x1fc20a8c5bf121a))))) (q (q (q (q (w 0x179a0d0c7ef09b6 0x5b43ad42af8b5a 0x110e0ff8a2085a7 0x2ec44a1830301cd) (w 0x3f42e587c9023e 0x1384073ca63091a 0xc043ad411f80ca 0x1fe43de8b2102da)) (q (w 0x2ccc29185330ab6 0x2dc42288c3d08da 0x1fcc44d888b0b7e 0x47c26d890b0ef2) (w 0x47e00887ed01ca 0x25aa248c0e71215 0xc0c3ad853582da 0x14cc0748a251642))) (q (q (w 0x5442368a650f6e 0x39c248888b16e2 0x1de403287f30fe2 0x546008811f09ba) (w 0x222c2df848f0239 0x1374073849109f2 0x44032811f02a2 0x39e311890080cb)) (q (w 0x1ff408fc5d10fdd 0x1246008806502a3 0x7fc22186670481 0x173c3fd82a50faa) (w 0xeb41618293038e 0x1de407e80650ffa 0x136c3f887bf162e 0x15cc05d45398022)))) (q (q (q (w 0x272205dc3db0ff2 0x14e424845438986 0x289a248c0110fee 0x47a29cc1ff0d66) (w 0x1943fe849109be 0x4448444918022 0x15b4213455580ca 0x13e46068b21011a)) (q (w 0x17e46038bb3011b 0x12442aa84f90022 0x3f4543808c884f 0x442488555084e) (w 0x23426f8150811b 0x287a008c01100ca 0x2d643c34065844e 0x546096815e811b))) (q (q (w 0x291435b442782da 0x26f2248c54302da 0x109a2aac36d025e 0x205c3c38769011e) (w 0x5b45e544278fc6 0x20443c08763011e 0xbe45c845758fba 0x239c56345cb85fa)) (q (w 0x5dc38945e58986 0xbe45c2462382da 0x1bfc615462585fa 0x15d656385748c8b) (w 0x199e3f281ff1095 0x18be31784db0f41 0xa4c15f80f70b35 0x23c58f459b85ae)))))))) (q (q (q (q (q (q (q (w 0x166c3348659047a 0x2f1c37d8b1b03fe 0xc4c12a82fd05f2 0x11cc09686fc8b37) (w 0x1e1c39588250ed2 0x19f63f18817109e 0x240c0ff8aeb1179 0xa4c5b88b070cfa)) (q (w 0xb0c15e8a0901fa 0x166c4f481f303da 0xbfc18982f904aa 0x19f426d88308d5b) (w 0x1cac3b483dd0bca 0x7da33ec8170f0e 0x74c543852f022a 0xbf417c8bd1022b))) (q (q (w 0xc4400880190d5a 0x7de00880190d5a 0x252435e8349006d 0x4b431c88670dfa) (w 0x1da4213867d04be 0x205c42587870e56 0x2a1a188cb070fc6 0xd265e883bd022e)) (q (w 0xa4c0b088ef05ad 0x74c54382bd01d2 0x240c0ff890517a2 0xd240b283110032) (w 0x2c1c0fb82fd05f2 0xbfc00c86ad0322 0x74c5e841f78022 0xbf40fb80fd0586)))) (q (q (q (w 0x1c520fbc01105f2 0x1dda0c0c6230302 0xb0a188c7d9011e 0x7fc0ab434983da) (w 0x18e432c863511da 0x19f6175801082af 0x4b452641f783ee 0x5940c687650f06)) (q (w 0x6443948b0702ae 0x166a0c6c8130626 0xb6a2cdc19113d2 0x1d9447686ad825a) (w 0x1e0c45e82ff0cae 0x9542cd87290102 0x443ef81ff031a 0x7dc00c88131076))) (q (q (w 0xf6c2f240818cfa 0x7de0b689ce831b 0x2f2c2bac5750eb1 0x2e4450f81588b37) (w 0x1ace0c889e88cfb 0x42366c1690ec9 0x308c3ed46e997a6 0x1ba454784e08f47)) (q (w 0x7040798a088f87 0x1f0c26d81d3124e 0x4417586e90102 0xf9403e85e48103) (w 0x2e223e1c8270e4a 0x10fa3e3c4df1892 0x207a21fcc9517be 0x1f143b0877f0f86))))) (q (q (q (q (w 0xa0c08a83128f87 0x2e208ac0110dd2 0x31243b640b989be 0x1f1621f85d30986) (w 0x1f2e4ce88831795 0x1f7441987270c06 0x7041de846d0f8a 0x1acc17f82eb0302)) (q (w 0x10fe64b843e877b 0x1c9c30184730f95 0x10fc3ee8833106e 0xef4175818109ba) (w 0x6fc0e084dd0172 0x4437482ff0d66 0x1f0c00c8081022a 0x1ba43598181022a))) (q (q (w 0xbfc04084dd09be 0x1f1c04040118022 0x137c33186e90022 0x1fe2008c0810022) (w 0x1cf2040c74b030e 0x1cd205cc17902e6 0x1cd208ac179030e 0x1d043a2873b051a)) (q (w 0x8d41808b20877b 0x325446d443f943a 0x1ff4624843e8c07 0x242c30185d1097a) (w 0x3bc23a896b0eb6 0x1de439e80b90fde 0x137411b80110fe2 0x2e44322443f89be)))) (q (q (q (w 0x243d24603801e 0x1d3a322c00f001a 0x1ba63a186b38ba2 0x2f4c17582f90951) (w 0x20dc4b5876e8f87 0x1d844b5881e8f8b 0x2f4a3e2c7c50ba2 0x1f143e3c0e9150e)) (q (w 0x8dc00887c308ee 0x1f1626e82ff09be 0x1f143e5c7c31209 0x5b439947c589be) (w 0x5f43a847f582e6 0x1f14411c7f50e6a 0x10fc11b801105fe 0x240c4af84f4887f))) (q (q (w 0xf6c36e44f58ba2 0x13d43af47c59356 0x22bc3e28c7689eb 0xf6c09689ca910b) (w 0x1d2c3a0873b011e 0x4423b88850e66 0x1e8c5b34885846e 0x11dc442880f104e)) (q (w 0x240a442c2370022 0x13d404789ab02ae 0x55e11b80110d66 0x17e427ac52f0b3d) (w 0x1e8c60b46b38506 0x30d42138157101e 0xf4c27886c90c7a 0x11dc44282830d66)))))) (q (q (q (q (q (w 0x2f4c17582370022 0x120440e41578f86 0x23c0c646b38e82 0x2f143e3896a831b) (w 0xa0c27a47c78ebe 0x13c41e983db1156 0x166c43386bd09da 0xbac2fc87c7011e)) (q (w 0x13d60ab84db17a6 0x15ec5e184810e91 0xf6c43782830b3a 0x23c64285e507a6) (w 0x13d459e86b3167e 0x8dc00885f917a6 0x55e3e1815709b6 0x1abc04642838f96))) (q (q (w 0x4cc27686bd16c6 0xa0c26d87810986 0x1ddc39a878d0902 0x55c3be875105d6) (w 0x2f4c25482370022 0x4441182eb05f2 0x1744407408d846e 0x1f144294157903a)) (q (w 0xa0e23b874f1056 0xa3427ac4810fd1 0xef659f86b3077a 0x166e3a48481109d) (w 0x422046c2ff0119 0x1f52084c63d0c3a 0x136c3f888b705e6 0x1b2431e89ab0fde)))) (q (q (q (w 0xf4c1ed89768f87 0x136c3f747c78bf2 0x12043e487fc8f97 0x22dc46d488588da) (w 0x26ac3f784db0fe2 0x14bc3e3488d8c7a 0xf743fc871f050a 0x2e43f684f107b6)) (q (w 0x1ff244bc0110ef2 0x225c23684811422 0xc04590888d0d92 0x2c5c39e87ed0606) (w 0x10fc04687790172 0x1f2a446c2370022 0x1f2e27887f108ea 0x1cf405d85e50f86))) (q (q (w 0x2ee11b80110172 0x6864d58ac70341 0x1f543fb812d05a9 0x12f417787f916aa) (w 0x23b427884ed07b6 0x68443386bd0c6a 0x2c5c05c888d0eb6 0x1fb411b80110e7a)) (q (w 0x221421f808d0ef2 0x4421f808d0e7a 0x7d403b47c3846e 0x1fe438f82850f8e) (w 0x17e41e983db07ba 0x1dc2f287ca80ef 0x219c35e87c31642 0x1d6c0ca80bb0342))))) (q (q (q (q (w 0x1cf458b80b9111a 0x10fc04687790fda 0x207a03bc2370022 0x8b42a4408d989a) (w 0x137c3d040bb8c92 0x2d8c21341a1978e 0x2f741468b590f1a 0x1af435786c90c7a)) (q (w 0x1ddc1888574884f 0x126436484270c7a 0x10fe27a873a884f 0x2cfa27acbc5101d) (w 0xc4a2bac47709b6 0x21ba3e1c281031e 0x13b427786b307b6 0x5dc0c287348f8f))) (q (q (w 0x1c540b98710830b 0x5f43af4185830a 0x22bc41347118e82 0x1d2c0be876a8f97) (w 0x22364968a08910b 0xd9c1b680bb0fed 0x7860f081c88177 0xa0e3c687550505)) (q (w 0x1dc0ab843d0ba2 0x243244bc43d060e 0xbe42e588998dfe 0x2142457c5bf1666) (w 0x11d40b9881b0f8a 0x16fc4ba88ae8f8b 0x225c5ea87c5117f 0x174c21e8173020a)))) (q (q (q (w 0xc1c03b85fb0b12 0xa0e1418156912f 0x174c5ea8c490f89 0x41418380770506) (w 0x225c2e8843d02e6 0x1f160e08a6c8507 0xc1c03b89a30505 0x57444187c68507)) (q (w 0x220e2588127097a 0x225e15e85130b71 0x215a157c505055d 0x11aa285c5ed0a16) (w 0x147246ac2c30a2e 0x142c2f182bb08b2 0x103444b82af1732 0x142e44184ba855f))) (q (q (w 0x5840ae808f161d 0x9ec11980b49107 0x64e17d8192816b 0x11a2119c71b0bcd) (w 0x4e438e427b8eae 0x5840ae807d0e4e 0x3fc08081a891b7 0x26b41bf89a891bb)) (q (w 0x23be2e7873091cb 0x23c640d83dd0e5d 0xcac37f83f70169 0x11940128339092e) (w 0x2c06e80a308d6 0x2c2a012c2bf0556 0xcf413d40b5811e 0x223c60d862084f7))))))) (q (q (q (q (q (q (w 0x1d5c44983cb1496 0xf2e29e833d0b76 0xfde04783db0a4d 0x214a293c827101e) (w 0x2496428888f8b9e 0x11a2089c1131039 0x1dc3aa4929867a 0x245ca4937860e)) (q (w 0xabc3db493f801a 0x141445f82c30b66 0x2dc444585330a1a 0x17c56a42af8b7e) (w 0x103444b850b096a 0x1d7a285c10101d2 0x22ac1ed881112d6 0x13c425e850b0f6f))) (q (q (w 0x220c43386bd09da 0x268c074852705fe 0xc1c03b85fb055e 0x22fe20688d48a17) (w 0x1bfa4afc36d0169 0xa7c0e9896785fa 0x142e28582bf0586 0x193c12081e10479)) (q (w 0xdc4364860711fa 0x23c1ed80b509e2 0x203c07580ed03fe 0x209c29387db104a) (w 0x2d60b9879f1002 0xd5c28881c5092d 0x142a0f0c46508d6 0x24dc1418173020a)))) (q (q (q (w 0x20dc0c6876e86e3 0x125a0c6c81d10a6 0x1446232846b06ae 0x1a2c34c836b154d) (w 0x175432386391202 0x231c161436b82c2 0x23c1ed836b01d2 0x2034424884f0d66)) (q (w 0x1684157886f08ee 0x268c360846d0bf6 0x5cc082830700ee 0xdc4240847f08f6) (w 0xdca1b5c9370506 0xdc62f685e90a1a 0x28d456588e50299 0x17ec1b8848908a6))) (q (q (w 0x44a1b9c0ff01d2 0x1edc1b9892507b6 0x219c35e84ed09e2 0xc1c03b82ff1106) (w 0xa0c0b9852701d2 0x268c074836b126e 0x8ca1b9c30700ee 0x2d42fd88d50a1a)) (q (w 0xa0c18380770d82 0xdcc16182bf126e 0x940c9828a8467 0xafc3e282f90dfe) (w 0x8dc11982c303ba 0x2d41b9836b020a 0x24dc18380770d82 0x257c37d40258506))))) (q (q (q (q (w 0x2d65e38645060a 0x64e18380770bf5 0xc1c03b89a30049 0x11b41b885fa804b) (w 0x8ce24087c50c4a 0x23c59f89a10779 0xce453342838d66 0x1dc11980248517)) (q (w 0x1f72012c36b060e 0xbac01242339686 0x37c1d187aa804b 0xdae19e857f0c42) (w 0x2c7a157c2af0bf5 0xabc3e282fd05f2 0x941838077020a 0xdce5ee82d886e3))) (q (q (w 0x103444b829318c5 0x17ec36087870eee 0x1e042618426877b 0x184417f8751077a) (w 0x120427886c9120a 0x1df41ed83710f1a 0x17ec2be87890b12 0xef6012830700ee)) (q (w 0xef4213c2ff1045 0xdc43c68c91020a 0x2f42012c2eb004a 0x266217bc2f705f6) (w 0x1bfa1b8c02f08b2 0xeb40a182c303a6 0x123454843bd81fa 0x1a2e2e7874e8a4f)))) (q (q (q (w 0x1e7e1838077055d 0xa0c31c802310ad 0x1d0404783db02be 0x142c2c4874908da) (w 0x1fd42e887430d82 0x1cd417f8733025a 0x17ec49b874b0e76 0x1e7c3a7830700ee)) (q (w 0xbe439b4023804a 0x9401187c505fa 0xc1c03b86c08047 0x47444d88ae804b) (w 0x14c4282848f091a 0x2dc444585bf0a66 0x20ac07e88be8507 0x63404783db0892))) (q (q (w 0xc1c03b89a3103a 0x17ec3aa828310a6 0x1dbc0b6830700ee 0xc1c03b85fb0506) (w 0x57a0c6c02305fe 0x1e8c04781ff1376 0x2d2285c157104a 0x231c206846d05fa)) (q (w 0x50c16188d503a6 0x2d64d185fb01fa 0x268c05a850b1205 0x1dc01182ff004a) (w 0x174449b85d7060e 0xef43b04025831a 0x940b2816d1326 0x63401182ff0ba2)))))) (q (q (q (q (q (w 0xbe414082d0804b 0x23c1ed8448816b 0x6362e988511036 0x1892140c7c516e5) (w 0x16240c682810a4e 0xc1c03b87c50326 0x21c43b1418d926e 0x940c64193939e)) (q (w 0x1e64089418d8046 0x19641208079011e 0xa4c0e382dd0cd2 0xeb40ff812d0586) (w 0x1f9c426876d01fa 0x1b042eb85cf0846 0x8c17f830700ee 0x2d2012c18d004a))) (q (q (w 0x5b4311831305fa 0x9617f802502ca 0x2d4c05ac2830bf5 0x1dc01185270efe) (w 0xef20c6c025060e 0x3244482828185fa 0x94011818d0f1a 0x74c0f9851a8047)) (q (w 0x636464823c804b 0x1dfa011c2eb0045 0xe1402942838ba6 0x2dc1b08042877b) (w 0x7d45c640438162 0x2de11b897a8163 0x19220fac57d13c1 0x137433643618b06)))) (q (q (q (w 0x188e2c588d08a17 0x309a0cfc57d033d 0x163437346258b0a 0x19a62c58c6a8c93) (w 0x19fa336c5f9169d 0x14042b0467f89fe 0x1a4e0ba86928ac3 0x1552373c17517f5)) (q (w 0x6b45ff455582d2 0x9ee26f827a835b 0xf2a084c16f0211 0x161428543cb89be) (w 0x12a60e084a88a17 0x4622f2c16d0bc9 0xf741db4117822e 0x10b419588a68233))) (q (q (w 0x1c4a3cfc86b082e 0x287a3d1c7270986 0x251c1e8422d845a 0x1fd6360883a8f6f) (w 0x273a435c0230cc5 0x2d4157488381de 0x8c41085d3107e 0x2d4c3bf40b590d6)) (q (w 0x21ae17e8bda855f 0x14f244bc2a3034d 0x1f7a453c1d90b16 0x1e0a3edc7db08e6) (w 0x6060c087290d9a 0x299a366c07f1035 0xbec5ed48af865e 0xb644da89ea85f7))))) (q (q (q (q (w 0xd1245fc6650d5e 0x7c41e543458382 0x16242dd8aef04f6 0xf2e351832c84f7) (w 0x31a2351c26f0cd1 0x23b416a48c78c7a 0x110a464c1390c6a 0x87412648d18526)) (q (w 0x1f6e3ed87e8843b 0xdc46ac8e916b1 0x2fca472c1330986 0xa32474c0190046) (w 0x1ab43b249379192 0x196411e8859031e 0x58431a863911da 0x20b420681e101d2))) (q (q (w 0x204c3c1808f126e 0x23a42fd82810b12 0x20f43fa87df03fe 0xbac00c8023016a) (w 0x8c2f8418f82ca 0x21644f4886a8be3 0x10340f046ad85f2 0x24dc0b0882d01d2)) (q (w 0x7862c48813011e 0x27a417dc2fb0ec9 0x183c0f08be102ce 0x23c35688bd0cb6) (w 0xa042c487471026 0x21043c185f10bf6 0x2d441e87f50fbe 0xbe417580190046)))) (q (q (q (w 0x23245e540b5831e 0x1d545a080b4831f 0x7861518bae816b 0x278a140c1771339) (w 0xa9c5d745f18396 0x2e408a87788d5b 0x8ec62c82408feb 0x1f540c3873a8477)) (q (w 0x23a60a389f090d7 0x262a30ac2f30c29 0xbcc0a58a690396 0xa9410882e305de) (w 0x257e1f7833a928f 0x2e5c25b845f1136 0x25624b5c093070a 0xc324bbc2e303f2))) (q (q (w 0x19dc45446558caa 0x13c447586c90bb6 0x1834454497b84ba 0x9742ec85dd0b2e) (w 0xc0c180800e9327 0xb4e16987789343 0x3d420e81050a21 0xc35286270806)) (q (w 0x22dc00a80c70c12 0x1b241fe863d10e2 0x100e09c84ed13b2 0x4e42518a5d0d6d) (w 0x1a962c683d08a23 0x176e18785db0b2d 0x26a60c181790ea1 0x5e43be42d385a6))))))))) (q (q (q (q (q (q (q (q (w 0x134c25a49ad8fda 0x1e5c0bc86ba9377 0xfe01f80b2937b 0x2fc24e3c07105b5) (w 0x18450049e18cee 0x27ae151821a93cf 0x17c24fac57f07a1 0x9cc56145f184e6)) (q (w 0x17d461d4a018b02 0x37606e8a0e8beb 0x16e2507c3e9078d 0x1df206dc0d901b6) (w 0xcb2510c78716b2 0xfc460f4a398856 0x3fc5694a458afe 0x19ac4e682d894a3))) (q (q (w 0x2742c6895a939b 0x15bc5cf41d783ae 0x10642de456f841a 0xb0219fc007067e) (w 0xb8a529caef0b62 0x16c1e74a5d8422 0xa9c20885b894c7 0x2c0a58af894cf)) (q (w 0x29b61bf84b094d3 0x29ce1bf814b096d 0x1f4c23181a915dd 0x29b44df4463867a) (w 0x29b612a8bd88fa7 0x26fa534c38514d1 0x286253fc32b0812 0xe0c3704a198a56)))) (q (q (q (w 0x5d40b587128dc3 0x23c13a801882eb 0x4e4251427580f2 0x2a3e43886b11513) (w 0x205c4088beb0e45 0x1e0a391c8130efa 0x6160c2874717c2 0x1fc24d6c9ad1025)) (q (w 0x1ad44e64abf82f2 0x2afc3c04ac381d2 0x1cf40b38778957f 0x5c43994ac58eb6) (w 0x2b3657187f09597 0x2b864198c5d0f11 0x318c2a5897d0941 0x1abc332836d03fe))) (q (q (w 0x239c526497d8e1e 0x9fc3224ae387ba 0xe9c3804aeb850a 0x290c4f180528e03) (w 0x2b0c5ac4af183b2 0x2be609c883b1366 0xa1c13b87230031 0x23442da472384aa)) (q (w 0x14e435b84f30c22 0x14e609c836d16b2 0x2b2a468c08f0031 0x2a343c34acb82d6) (w 0x20441ed8832951b 0x2b86570884a95fb 0x2c2e416828d0f05 0x275e0bc89d7144d))))) (q (q (q (q (w 0x2a3e4088a8f0ef9 0x1b1258ac05d0ee9 0x1d945eb81ff0266 0x264c4bd4b279076) (w 0x1d6c47287f8965f 0x2d0400c48e58fee 0x100c2ee8510966f 0x1e74232804707fa)) (q (w 0x1d045218a7901fa 0x20743be89ad0d72 0x204c3ff879b0fda 0x1e0a201c5a1087a) (w 0x1ae43a4451195f2 0x1af43578b59109e 0x177418549ad8f8e 0x19dc35e803710a6))) (q (q (w 0x128c4ec86b70d5e 0x26b407e846507fa 0x2be65ee851111ca 0x1fcc3b2816b0f05) (w 0x2be420142d385a6 0x3a44e6440385a6 0xf6c01b86d711be 0x20b43c088331792)) (q (w 0x1d5416984031022 0x289c3c14403897a 0x26ca57cc83b17ae 0x20ec3c18a990516) (w 0x2a6259dc4bd1026 0xa2e25e8a8f0516 0xcb2546ca891519 0x1af43e380fd15ea)))) (q (q (q (w 0x2cec1458a8d0d5e 0x135c26a83cb07fa 0x139c3a3428b897a 0x1e0c54c81710672) (w 0xce427343cb8fe6 0xa2c1e587f51532 0x2bc2145c7550806 0x95412e80190b16)) (q (w 0x19dc4a48a790bb6 0xf6c01b86c90d86 0x1fc44168833157e 0x1d541458811106e) (w 0x1444409428b897a 0x9b46178bca8797 0x2f044e681a10c1e 0x440a180fd03b2))) (q (q (w 0x20743be86b90e82 0x6862fc843d0fda 0x1ad439a80fd1399 0x1e343c38b590d72) (w 0x2c72201cbdd0ef2 0x2f04288c24d0452 0x50c07e81d904f2 0x1cac35c87490022)) (q (w 0x6235ac5f9109e 0x2bc60748a8f95b6 0x2b8c35a89b3126e 0x76455a46b597ba) (w 0x1dc248801900f2 0x1ad43fb875b0e3e 0xf2c0d0840315c6 0x6865ee85f9097a)))))) (q (q (q (q (q (w 0x44201c0fd15b5 0x207435c87410d6b 0x8a45f74b3b8fda 0x2f040ec88a71722) (w 0x17e4008814301fa 0x2cf44d688e4967b 0x12f40d083cb1676 0x9e40cf41a197ba)) (q (w 0x239613f87148797 0xff436488c708cd 0x231e09c89d909da 0x4459e852d125d) (w 0x2a6419c88c70d66 0x1ace25e88130efa 0x76416285b10a41 0x3a400c833908ce))) (q (q (w 0x1e0c54c89b3126e 0x1b7a4d6c4bd1076 0x7fc39a854b0902 0x24bc27980190022) (w 0xdb419c852d1552 0x12f43c687871532 0x4449b859a8dbf 0x14b4463892f0032)) (q (w 0x26b425e86df0672 0x296c553459b8bf2 0x244c4a48a930bb6 0x1af436187350cee) (w 0xf6c01b8b3d0d92 0x1dc43c3878906da 0x10f43bc878d0f0a 0x1eb4421865e8bb7)))) (q (q (q (w 0x289c045841f018e 0x1b5c45b8a8916b2 0x1af41ed863d0d5e 0x2cf43e3886f0d92) (w 0x166c2ed8139118e 0x12f454c83470672 0x6842fc86b3135a 0x9e455840c78516)) (q (w 0xf2c008441f8bf2 0x5c43a383cb967a 0x2c343f987831532 0xf2c54c459b85a6) (w 0x2c34169859b0fea 0x1442063c28b018e 0x17e459e81d915d6 0x4407e8bc10286))) (q (q (w 0x2b8c35c87270e8a 0x1e0441688371792 0x15d40fe82408797 0x440e381ff011e) (w 0x17e4497851f0032 0x1446334801883fb 0x31ec4bd859b84aa 0x2cf4419857507b6)) (q (w 0xce40fe85230a5a 0x1e0455f83cb1532 0x20dc3f8882d1062 0x12f414580c71022) (w 0x13620fec6c1018f 0xe8427c83ab038a 0x7c41128bda8517 0xce42b6835910f6))))) (q (q (q (q (w 0xa2c54c83a109f2 0x89606381fd0bf2 0x1e222edc32714a9 0x20ca32fc77d07b6) (w 0x2524544881113be 0x1f1c35e86c30d5e 0x117437f82b50242 0x7c4291836507fa)) (q (w 0xd6443d89b90b6a 0xce42ad856d0bde 0xe8427c822b155a 0x17e426a832d097a) (w 0x8940fe828b09ae 0x159420f4121818e 0x8943fa8011167a 0xb4c26b84d5065a))) (q (q (w 0x31c09081fd161a 0x14e43c140c79116 0x48641d882d1026 0x7f6454860d0b21) (w 0x191437d849117b5 0x9f45b08b0705a2 0x258438082870e46 0x2d406342258afa)) (q (w 0x171c11284d88457 0x172a112c5c50bde 0x1c0426c87090d46 0x48213bc5f904ee) (w 0x9dc00c82250046 0x2f2a090c28b097a 0x89631e81d904ea 0x2be42aa86b70e52)))) (q (q (q (w 0x204c3b2883d0f06 0x76412842759076 0x1d1c0b3827484ef 0x129213ac7650f06) (w 0x1af435788bf01c6 0x17cc13a88230f8e 0x38e25e8bdd0bf2 0x50c5e08967057d)) (q (w 0x894393414381fa 0x1f1c5e486fd0d92 0x20b43c085751046 0x12f40a180e31022) (w 0x59c0c740e38bf2 0x1d943c18747011e 0x1dc41d882d1026 0xc1c07180190022))) (q (q (w 0x8ac06381210516 0x2c4c54a8aa681c7 0xdb41da813d0276 0xc643b887871442) (w 0x38a090c3db151a 0x31e44580c705fe 0x62071c3f30fd9 0x2c9c24b813b8806)) (q (w 0x31c21984bd0bb6 0x13b446f89cc827b 0x29d20c7c85d01c6 0x1fdc3b4884b04ba) (w 0x2f7446a84ec844b 0x2d0400c822505a6 0x12f409e80fd031e 0x176c24b875508da))))))) (q (q (q (q (q (q (w 0x4f614580c70866 0x20cc21d825d0275 0x4f43f8882d0ec6 0x11b425e85db092e) (w 0x4ee3aa80c70866 0x643c18171126d 0x1d1c409883b125e 0xd8c1ab813d8f22)) (q (w 0x31c3f98a9910fa 0x620c7c13b09ae 0xb3c49784ed18fe 0x207440c8741030e) (w 0x48457042258fda 0x18f448986af051a 0x45427686c90d7a 0x270a115c4bd087a))) (q (q (w 0x1fdc3fc836d162e 0x89449780190456 0x125c1a3836306ae 0x21f4219846d097a) (w 0x4ec26b8755018e 0x1e4424b418f831e 0x31c0c7887d0866 0x620c7c13b09ae)) (q (w 0x9d6640822b925e 0xd5c5668745059e 0x20cc54c887d06c6 0x204441b87f1105a) (w 0x1d5409d84d7031e 0x68209dc0c7097a 0x63e09d82d30516 0x63c40883cb0fe1)))) (q (q (q (w 0x63e09d84bd05a6 0x4f61b1813d0fe5 0x147c0f6829f1721 0x17bc11885b30b6e) (w 0x68643189450b32 0x2b84090828d0455 0x17e421e81a1044a 0x1b2431e8363068e)) (q (w 0x13b435e86af1226 0x21f409e846d0fea 0x113c0c78a9909ae 0x12f4063813b08aa) (w 0x31c0c78a990f22 0x251413a88328243 0x1b2433b830f04aa 0x2afc3a284ed059e))) (q (q (w 0x204441b87f1105a 0x2a6443e83630242 0x1154431818f09ae 0x11b425e813b0bf2) (w 0x50c0084121818e 0x10cc2ed8497016a 0x48417f80c70242 0x16dc2278b408243)) (q (w 0x184400c82d90526 0x2d6436286b703fe 0x20ec3b28bd70266 0x292209dc5bf1026) (w 0x10cc26c83ab074e 0xb6a09ec0c70242 0x1af4308897d10ba 0x2020c7c1ff0d92))))) (q (q (q (q (w 0x13b427580e307b6 0xdcc4da84a28103 0x1abc364861117ba 0x292404040e38d7a) (w 0xe9c246846d01c6 0x10cc09d84d90756 0x12f406381210b7e 0x1c440c784ec8103)) (q (w 0x4cc45f40e3902e 0x4ce35e818f0ed2 0x13b427583db1109 0x1bfa071c13301c6) (w 0x2d0422788d70de2 0xbe417e80e30032 0x12f409d808117aa 0x4842df848d08da))) (q (q (w 0x9742884081818e 0x95409e883301c7 0x11b425e87f11336 0x12343a2876302fa) (w 0x31c0908081105a 0xbf462486448267 0x484040813305f2 0x31c09084891532)) (q (w 0x4842448a990516 0x4bc61c4081818e 0x1f8c3ac87770e3a 0x5ec3a840c78fb2) (w 0x4865628acb0e6a 0x19a2099c3dd1465 0xaa410d413b84f2 0x77408088fa827b)))) (q (q (q (w 0x74c22e88fa82f7 0xf6c425417d97fa 0x162c0e7896c831f 0xd0c0ed85208343) (w 0xdb40c7421b8b16 0x320c7c3bb0772 0x5dc099422585e2 0x8ae10881a48267)) (q (w 0x9d6216843917f9 0x1f643bb83110921 0x2a6451a8906850f 0x99c49a42a989ae) (w 0x5fc38a42b580fe 0x5e43c6417f8ea2 0x14145b842d19082 0xf2e5c8889886cb))) (q (q (w 0x1f921f9ca351115 0x1abc35e80370276 0x31c14389c90032 0x60c3ec87e30eee) (w 0x12f43ef87d50eb2 0x21aa063c0810fba 0x1af4277833909ce 0x2cda18ec3db063a)) (q (w 0x1cec43582cf1902 0x1d543f2831d0916 0xc763ef87d50fd2 0x71c12a808f0db5) (w 0x67c27980190ab6 0x14b409d89730a3e 0x17e41fa83391552 0x1f8c3bb81330e3a)))))) (q (q (q (q (q (w 0x22c430413b8fbe 0x2a9c5ac84a1010a 0x1af448986af1626 0x4ec3f283db006e) (w 0x10f418e877702f2 0xdb43ea87d70f26 0x2a641a387df0fc6 0x12f43ee87d9018e)) (q (w 0x2dd44c540c78102 0x31c2fd82a50be6 0x1b9435681bc8277 0x5ec29782ef0c5e) (w 0xe9c2fc843d0b32 0x2374449431d8756 0x7644a388fb08c2 0x17cc0be43a78bf2))) (q (q (w 0x3fc0a7417d8dca 0xbbc0be813d1926 0xc742ed817b074e 0x31c13a813b09b2) (w 0xa2c063c0c705ea 0x4f636080c68277 0x1f9421f85230f79 0x2ab459e887b0ab6)) (q (w 0x1f7c3ec83390742 0x5e409d8a990102 0x1f5409e87df0eee 0x2fc2063c0c70102) (w 0xbd409d413d90d2 0xbfc3ac40c7818e 0x13b435e86af0a86 0x50c39d843f02e6)))) (q (q (q (w 0x1f7c3bb80770032 0x1f6418384bd016a 0x4ec14587e28277 0xbfc04080c70fba) (w 0xbac063413b818e 0x278436440c78276 0x11b43aa84ed0fca 0x12f45a080191116)) (q (w 0x1f7c3ac8183018e 0x16fc15480810faa 0x8b42ce413b818e 0x11b413c8b9b0ca6) (w 0xdc27683d30fca 0x1e435e89f909de 0x272424880190d5e 0x1ddc099871d050e))) (q (q (w 0xfca099c7d906da 0x5e4099875909ae 0x4ec2fc87df0eee 0x1f7406384bd0fc6) (w 0x4ce14580810faa 0x28d429d86531635 0x16fc26b83031532 0x4ce06380810266)) (q (w 0xbbc17981311721 0x1a8c58d413b933e 0x8c17c82fd0032 0x31c09d81330fbe) (w 0x5d40bf40818102 0x2d2407f81a4818f 0x9c5d34133858a 0x50e2fc8ba88277))))) (q (q (q (q (w 0x1d620a7c24f0031 0x1f743ec87e3186e 0x5744388bde82eb 0x5f603f816082f7) (w 0x5fe26182951069 0x56a127c8af0771 0x172450b427580d6 0x11ec23f8684850f)) (q (w 0x5fe0bf876c8517 0xaa612a80510085 0x144217fc5710561 0x166a18ec25504be) (w 0x23621d0c30d17e2 0xe9e12e808f01de 0x17a21d5c0e902f9 0xeac16143f38a9e))) (q (q (w 0x197437981c70c7a 0x14721d5c08f1612 0xfd62998a111332 0x4b4572886902bd) (w 0x107e04983ce8807 0x219c489824f02c1 0x23c48d881a849f 0xa745d7443380f2)) (q (w 0x8c12e87fa853b 0x322431c4439907e 0xbd43b6443f82ba 0x4e409787e7089f) (w 0xf9418e8177087e 0x122e41f8a5f10a2 0xf344a983850d8d 0x27b2248c4dd0b12)))) (q (q (q (w 0x2ac277839b03d6 0x186435e85950b2e 0x58431c88671292 0x12ca0f5c3e502ee) (w 0x105c4db83fb077a 0x162426e849112a2 0x3e456a805d0d9a 0x7643ba8adb057a)) (q (w 0x7ac03c807d0032 0x1cbc18e848b106a 0x214441f880b108e 0x85427d431d94be) (w 0xaf407c8ad51652 0x162c0ec877515b6 0xef640d808f0032 0x1dd410883f31411))) (q (q (w 0xf3419d80110a1e 0x1a3a20bc5ed0b12 0x1a3a245c6c706f6 0x394245841707d6) (w 0xc741e086c70bd2 0x1494498846f088a 0x10f42e8883f08e2 0xbda072c46d0f16)) (q (w 0x5b43fd876d13d2 0xbde41f816502f2 0x8c18988b10031 0x19c41d041918322) (w 0x584245c867082f 0x1fec17b8a5f10a2 0xef20c8c83f0322 0xc740c8807901ca)))))))) (q (q (q (q (q (q (w 0x11c42e8878b08da 0x10f4222883f08de 0x1652072c5251262 0x1af437584ef0736) (w 0x62c57342f787c2 0xbdc43389cf0eda 0x22404185fd1202 0x1ed440588470322)) (q (w 0x10e44a187e7017a 0x1fec0bc8a5f10a2 0x3dc56d87d10046 0x1f40f540bd907e) (w 0x1f4421c80bd0e5e 0x214407280f715b6 0x24c4237844514be 0x211c2e884710a4a))) (q (q (w 0x1e2c236883f1016 0x6c06180f4817b 0x3960b0823f02be 0x41424185d50d55) (w 0x29620c8c5d7017a 0x1e620f5c4df0202 0x1e2c047881b00f2 0x21c44b5883485ef)) (q (w 0x206c26f807d0e5e 0x5740938829011e 0x8c3fd817901d2 0x2784379431d907e) (w 0xe6e41f80230ff6 0x16542ae8a3d1099 0x137c41f83e10736 0x27c422f895e8737)))) (q (q (q (w 0x1db441a8385146e 0x1a142fe8129026a 0xc743f3839b1202 0x3fc0ae86c7024e) (w 0x211c43382f701d2 0x1fec0bc87b51016 0x22403c883f0046 0x137c03e872f0106)) (q (w 0x1e2c047881b03d6 0x19c45f841299052 0x20fc01187fb05ef 0x2fd41f0894a863b) (w 0xc3c36889010ce6 0x3b4085804b0bfa 0x8fc0af823d01d6 0x219c43f812902c2))) (q (q (w 0x175c0c8874d063a 0x11b43da880b108e 0x8c3fd8179017a 0x24a2094c83f0f16) (w 0x1d3440d80fd0022 0x21544c9848107b6 0x2f4414846d0252 0x8c3fd8179046e)) (q (w 0x39a094c83f0f16 0xeec072824f0726 0xcbc19e881b011e 0x11a4433887f1226) (w 0xc3c07e80110ce2 0x215424085dd0e9a 0x20a4236880b108e 0x1fec0bc8237017a))))) (q (q (q (q (w 0x39641f878b0046 0x17b42f485370f9d 0x64604783b881cf 0xc762bf83f11389) (w 0x3941c9c46d14bd 0x13ba072c12910a2 0x19a2094c3d50982 0x20fc01180191162)) (q (w 0x3fc363439b8ff6 0x2ac08784f0877b 0x99c15a86190d7a 0x23c440d863910ce) (w 0x24404d81610e5e 0x43e1cd883f00f2 0x2232133c91f1625 0x26c0ec87750422))) (q (q (w 0x11be22c85ec856b 0x28121dec1010779 0xcec3f3883507a6 0x13ec2a88b930a16) (w 0x4ec0d08521044e 0xaf456a8b6f0682 0xef441480bd03b2 0x5e4334858d056a)) (q (w 0x3a441f839b0f16 0x89c4968008856b 0x2b54017813b0342 0x19a42c581d9057a) (w 0x58447888868277 0x8543ba80790122 0x162c0ec8b2909f6 0x1e2c0bc8829017a)))) (q (q (q (w 0x120e002883f0736 0x14ac52f8459125d 0x148422c83f28923 0x84410a82ab09f6) (w 0x1244428810f0eea 0x5e42c581d9057a 0x2c41f839b0f16 0x4ec24180fd0e9a)) (q (w 0x43e56d80e9056a 0x2a8209dc0eb0c11 0xb3c49a42ab8b02 0x3f43c587f50e9a) (w 0xc1c41f8adb01d2 0x1e442a84230736 0x162c12682550eea 0x1cba15ac10f03b2))) (q (q (w 0x229c40d807f04f2 0x9544bf82cf126a 0x1d343fa834509f6 0x8544f180610f16) (w 0xef407e80590422 0x76415a8adb01d2 0x43c21188550b16 0x43e1cd8307107e)) (q (w 0x1f415acc5702c1 0x1400581028907 0x125e0bc878a8923 0x13c2250c39b107e) (w 0xf241e9881b17da 0x43c3e8883f0b3e 0xf263c584a101d2 0x9fc14286f71631)))))) (q (q (q (w 0x108c2be852b0792 0xe6a1e4c829017a 0x128421c84b391ee 0x19ea26ac10f0fa2) (w 0x20d2065c4210196 0x1a2426e8601026a 0x202c1978203079e 0x1aa2101c81b0f6a)) (q (w 0x32c101844d0a8e 0x58403c80890106 0x1ed4405884702ba 0x206c2c484390736) (w 0x43c3e880e907ee 0x13c41f083e309da 0x12843c580bd09aa 0x12841cd886d107e))) (q (q (w 0x32e08787d10872 0xf4c101c8f709e1 0xf2442884390196 0xe6c41f8829017a) (w 0x32e250810f0fa2 0x28d43238a6f087d 0x20d427d827b0bae 0x202c4bf8385070e)) (q (w 0x10f425080e90f6a 0x206c0448079077a 0x214421c878b011e 0xfc41f5810f0fa2) (w 0x23c40d80cb07a6 0xf263c5810f0fa2 0x20fc23f847b01c9 0x210c10f0fa2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4427691501835755520039),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14966702233),(9,1188999232510689289),(12,1425454),(16,515043509127709532471063355532),(17,12952805423),(18,130857051758761),(22,102815881289863),(24,1630343),(27,12987016787981905813536),(29,117660630597718),(30,62266579549128028729688142),(31,62871558931738411075223692),(33,435805674616520401644369838214),(41,9799024774),(50,98967926169768),(51,122601586933790),(56,9150639005139001606187),(58,7564029863616033464461),(59,122602056581167),(64,1094496220117393614),(67,136905574195435),(70,136354073329754),(74,8781442908838773792903),(88,128103306305670),(90,16644817089),(91,1080969473349263407),(92,864774697848676383),(93,601710797263290781109953585216),(94,133048558100567),(95,1085490119501545617),(96,16174653470),(99,85771571175457),(101,1089988767702458482),(102,8892389112049942503569),(103,127242468005662085500534803),(104,8892389116998751461521),(109,133605830647955),(110,1728659),(111,132506990543024),(112,136905372336301),(113,96764607078449),(114,73144218345200422004064303),(115,1121528812863643852),(120,122108185952827929656680482),(121,73450914515723744326262918),(132,1072082975572320985181528924174),(135,16241778802),(137,136355683876942),(138,83569393803297),(139,616559730283776518244101374091),(140,12322861933837510909966),(141,62870046285209169762017416),(142,9003105606939157643476),(143,117660630065216),(144,105563586494497),(148,12986944727088460570656),(149,1012654900665982928595003260938),(152,16308986025),(153,7932901688647523549322),(157,1012654900665982928595003195398),(158,1292595219824762912),(161,1004398935782244491),(167,1071953479747092526),(168,10551803340134145040398),(169,136353804320784),(171,136353804828750),(172,71032730835103358228185226),(177,10551947470165627813902),(186,38884340952089902338576044580126580750),(189,86445058993852977741291542),(190,10551893412126692392977),(191,73148793705223840259121245),(192,10470162465),(194,10201727009),(196,702640713217089569),(198,14508844018487257410519054),(199,827016490425324027076103684110),(200,12322785372643577421855),(201,86446239585456102966550550),(203,689133765377703966),(206,977398780709626007),(207,132504641470609),(208,136902486646953),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(214,299613830707999702000601530415),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(226,133605831139541),(228,161630893957126),(230,914332989407846546),(235,8634008573885262413959),(240,14429937811),(245,118761685901447),(247,16643940448),(250,16175087785),(251,10551974491763392094230),(254,34231515393912578560979619022712987680),(256,8191340771957957787802),(257,3579064711051689197600),(261,57491443542417847953778846112267059206),(268,963823652343128097),(269,124259243778183),(270,71939720181063231424790694),(273,25942769225122153660684405521057138665577108447258),(274,842272097640358027),(277,842269349062525062),(278,130304208887976),(281,981886983817895994),(284,129357461041233122621079567),(285,91281500304216125042147366),(295,8377184876975509313405343580282894),(307,10588940058398791647246),(308,7121253958802984001682),(314,66496823744058005491163275),(315,130853696299150),(317,9150675063626324959439),(320,12987016787981636984849),(321,14362239006),(323,136905372664021),(325,123314123386405014953541657),(326,86441553765684210439553055),(327,16711876713),(330,15973703895),(331,10883876259756947619846),(332,1378164161628233746),(334,14429888659),(336,1058466322915647630),(340,3407841001077535926276414782881841),(341,1085463729074946190),(343,16242098206),(344,136905372827824),(346,14508844018487257410486286),(356,226503757791264),(358,133605831172243),(360,136347495440417),(361,12886179873),(362,1414189110826229786),(379,1855545173246074912),(381,869293695404081180),(383,136905372573872),(386,1080962878159519856),(388,109411771653779054783848495),(392,927843781712404495),(398,1121528812259377297),(402,14794739153262386675778),(408,23757406307),(409,1468220762355195910),(413,936862535504150670),(415,8929206034605582499975),(418,133053390643369),(420,11879653526),(421,1589832797848731696),(428,130857051955366),(432,133606435012778),(434,136905507070179),(436,810742502202146832),(437,596757829287337019965366198448),(440,119310837670039),(441,1414216051008692274),(442,262473514905463726972644950026),(453,34156139337725794375295008),(457,16712081497),(459,319511),(460,12550733978),(461,16241279040),(462,175933739245600),(464,175929444278304),(466,62871706699349633019265160),(467,279800745929950883774311161881),(469,2292169800922241311058070801211409),(470,14429864089),(471,534853270023877722919169892497),(473,8781708622316568699019),(474,12322906976431257542726),(478,1089989317458215026),(480,113809722318983),(484,8929165467020403032079),(485,1121529909959033000),(500,132505379938511),(502,1085485721589465289),(505,136903694655654),(506,75263971163215564140494982),(507,279803768576604364068803043350),(508,594245071879327059109264850984),(511,515043810768819082324989821067),(513,160950038533970314825782403086),(517,963872585577275478),(523,226506979156000),(527,71939277558301698171216011),(528,1089933787959525401),(529,16644980950),(531,106113073422369),(537,4908932450645720108981098907951119),(538,133605831155925),(539,63171945428472179177283610),(540,1089933789570146351),(541,3579082729848245190685),(545,94904624852840169098043423),(547,1067475172176052429),(548,29319661219454985995280398),(551,133053457252380),(552,1121529913717514440),(561,8191327264457945596038),(567,1121523864994111639),(571,136353804386393),(577,14508844018487257410486289),(581,157787502420000),(584,117657945956491),(585,1085496717980950733),(587,1089933788496535585),(591,15973671119),(592,16241279009),(596,16711631017),(599,1794255),(601,1589903717019549728),(604,8670960626972128403595),(611,123314123386407213708361757),(612,7674638247921580048399),(614,121510733349021),(626,130857454583977),(628,1121529913650045097),(634,1004415972641783886),(635,990912328639307915),(637,16242262243),(638,130855172710569),(641,1675405039931916340),(645,1058466322848465038),(648,1441838),(659,136904097587353),(660,1621361843598065704),(666,3579078226246335963158),(670,9150666055327558205606),(672,102815478497427),(673,104576031436796394391986205),(675,238048629882912),(676,133606502392010),(688,32947139713123221101887532),(689,842272097908883606),(695,1058458625931436205),(701,132506923434160),(711,14206428078128464511811598),(717,401454),(725,122060220809351),(733,127558517186767),(734,968389382498336903),(736,986406529988247702),(746,213863065600086),(751,1020099166546597742856454406176),(752,8560081976655523029137),(754,3579078221848289452046),(760,1085498363825430667),(762,1085498366912848048),(766,14351864145614343323654),(767,71939277558301695017074823),(768,14499438098204019736582),(769,8966099522201434030248),(770,117269494144196338226946082),(771,14942159955973048975366),(772,15089733908562725388294),(773,15089887040847405711394),(775,3514655),(776,3547451),(778,12550733963),(779,3350797),(780,3481873),(781,3514641),(782,3547409),(783,14647165183078376472610),(784,118211460325578),(785,15571108015),(786,1085496716705767594),(788,3449113),(790,3416349),(792,132506722107568),(793,3023135),(797,7083964099453872504862),(798,3547423),(799,14499591248083033849922),(800,34155991763778151360233489),(801,297140067504086453401722355778),(802,981883686357368922),(803,222109402808406),(804,932341341542989959),(805,9664208929),(806,1855602349998571552),(808,3350823),(809,136905506881717),(810,2398292928205697630240),(812,3481903),(815,1080977166776803358),(817,16644751456),(818,3383611),(819,8855491099955487432747),(820,1441967),(822,122607359090854),(823,80273610948675),(827,3547457),(828,3187043),(830,581899224122280501407271682186),(831,36271648728982117673140258),(832,3187015),(833,14942313105852063088706),(834,15052993570294320398402),(835,932341341543014539),(837,136349643333656),(838,1837515931799576582),(840,80273610948709),(841,292759816382890001),(842,3023183),(844,3481935),(845,29319808824921777947009053),(848,8634058129426297249996),(850,8191286724913870004366),(851,3449175),(855,3383643),(856,2842911),(858,14967038105),(860,544988887400325145),(861,80273610948638),(863,16712081581),(864,1925342),(866,3394610777814538207258),(867,1089951383434608754),(869,1080944184179867760),(871,130306356682952),(875,29319845686869884500394006),(876,132506923507916),(878,1292586425275514912),(880,599234011597371693571138814159),(883,2398328957001978265617),(884,136353804386328),(886,134156593750236),(887,1116972981198831736),(888,16712106153),(890,3416435),(891,16712007861),(894,3579064710499651502097),(895,98968060395688),(897,282270278151781429998077952006),(898,130857051168839),(899,8966117539350064611467),(901,133605831123122),(902,24181431311140196295327758),(903,3383659),(908,23879015370781403396653070),(909,134704335896755),(923,810742502202212376),(924,1121529912576647383),(938,1974494),(939,9150666055327558607046),(953,1089990971155439762),(954,11745443982),(967,2974049),(968,133606435135689),(970,837749804301860922),(971,864771402066083904),(972,118211392749710),(974,927821796849270862),(975,4908922547125553426963671872061578),(976,963869287847886934),(977,8043483056850581823504),(978,981864992377716826),(980,80273610948704),(981,589330189051624734467613622470),(983,1292583126337929242),(985,1441205211435040793),(987,4868367631438195402748009397747854),(989,8781623074816718921863),(990,34156139369260888915304480),(993,106114214764689),(994,16241868969),(996,16711876789),(997,136355549724784),(998,12987052816778589241376),(1001,70730351792736862400528523),(1005,1117010367815032890),(1018,105563317608481),(1041,85772108308513),(1067,1094495120471548102),(1068,783705507583754289),(1069,1639370194860736556),(1071,12322934001327489499206),(1073,14832836817),(1074,8781650092016033931406),(1075,3383583),(1078,157784281055264),(1080,10551947470165694996502),(1081,708176663915671775896394014742),(1082,783720353071489158),(1083,1292568830941724704),(1084,837722313356206107),(1086,119311441690777),(1087,3383599),(1088,12986944725439260139551),(1089,86441406101644783734988825),(1090,8855139800492855271457),(1092,1080943081916342302),(1093,16712098008),(1094,16241868966),(1095,136355548913776),(1096,1058466873409683663),(1098,8966117539901095993546),(1099,102816350814342),(1101,14832853192),(1102,116562259992721),(1103,954876934080757899),(1104,111526358554691710335696904),(1105,1058448728514674830),(1106,11745280135),(1107,1117024664151253160),(1108,11806425149669892284448),(1109,8855419025868775497821),(1110,689133765914607712),(1113,1458199),(1114,136352327458880),(1115,10551947470165694996494),(1116,86441775180659589822799886),(1117,75264524673631866286899405),(1118,11142315338119512449038),(1120,1080977169931051089),(1121,109962371203209),(1122,8191349782456284356758),(1124,10588913033501150142495),(1125,2398342468351354470426),(1126,4908922547125590342974219367334092),(1127,71939277589826895562850446),(1128,95662813470735),(1129,8338793078423386849326),(1131,136905506832562),(1132,2398292919958622093326),(1133,708167595791243854139286085654),(1134,124808999395466),(1135,3514721),(1136,2892097),(1137,3579082725450198679584),(1138,1085464828585426960),(1139,1292586425543950368),(1140,8191340768109532520587),(1141,34155991763778153507848224),(1142,3416379),(1143,136349106462736),(1144,8929151952371149709393),(1145,986404880519848090),(1146,130853696299178),(1147,194068164771872),(1148,19647110820272602746191886),(1149,133603213492374),(1150,3547439),(1151,999919527894008008),(1152,14315123807345938333762),(1153,136353804664890),(1154,16644751390),(1156,136355683762240),(1157,133055269830720),(1158,136905506963634),(1159,133606502391978),(1160,2398292928205429145614),(1161,3383631),(1162,29319698112943136232964110),(1163,29319698112943135964528654),(1164,3416411),(1166,136905507012824),(1167,2744607),(1168,24181431293125797785845774),(1169,1121524414682103894),(1170,136355684155504),(1171,11342651527),(1172,999917878962151574),(1173,589326561757607511420547760262),(1174,1482918),(1175,15570878639),(1177,999913480378507403),(1178,19647110820264355939139598),(1179,32342123337929554871451679),(1180,1094495120404332698),(1181,981870487116439579),(1182,14508844000472858901004302),(1183,98967590600871),(1184,12550586515),(1187,1094477525533556875),(1188,3481969),(1190,1121528813534765263),(1191,130857655943341),(1192,131955691233424),(1193,999913480378237063),(1194,16712106089),(1195,1071984269093101734),(1196,2398292928205697581070),(1197,71939720181062681064751242),(1198,9187559541275551695048),(1201,1071985919098216587),(1202,134701718503563),(1204,130853629173902),(1207,3416427),(1208,1103514963975757970),(1210,1121530462466654360),(1211,463043377573595008880301309966),(1212,1080959577744744497),(1213,299615645240530850851462701088),(1215,118211393175694),(1216,999917328870465671),(1217,8191349782456284315798),(1218,1630397080533745738),(1219,8855301946026721869968),(1220,864793395117564060),(1221,16308986022),(1222,11141300275),(1223,7084387452663326171179),(1224,133603213525146),(1226,8781492448434943303822),(1227,1000285777286411089550051131417),(1229,3579082729848245190688),(1230,12987016787981636993041),(1232,11275575443),(1233,1818831),(1234,1058466322915647686),(1235,10551893420373096783894),(1236,85768417058849),(1237,86441406191725022686732313),(1239,10551947485558790660121),(1240,133605831098555),(1243,130855911104678),(1244,134156727967954),(1245,999919527893639322),(1246,7084207325725359611937),(1247,70730351792736862400528588),(1248,130857052004487),(1250,1121528814340014256),(1251,777501306705948911337808027674),(1253,29319698112917294823981070),(1254,235305555157018),(1256,64987548258139110620332170),(1257,118211594543254),(1258,8781650092566124912779),(1259,240188176272918688670088126495),(1261,29319698112943136233275424),(1262,29319698112917294823981078),(1263,13577312604388730871887),(1265,1071953480082833547),(1266,8966117539901095518355),(1267,8781650092566125043851),(1268,106114214789265),(1269,8633918495294236024970),(1271,130857454657671),(1272,8191340768109532520602),(1273,73148203422957272563351750),(1274,8892330556458291216526),(1275,134156593627341),(1276,1071952929924194446),(1277,999917878962176135),(1278,16711876821),(1279,8781618568468245332103),(1280,132502896591017),(1281,1657452763560935472),(1283,111225344855148633803726895),(1284,133053390684326),(1285,1121518367435989142),(1286,16712106073),(1287,72846562281876172924600518),(1288,16711876777),(1289,136905171419305),(1290,136905506963637),(1292,75264524673635164821831886),(1293,1071980970021085319),(1294,136905507045596),(1295,98967590625448),(1297,1085498367248244934),(1298,136905506832565),(1300,74961592138866218084401350),(1301,132505379938449),(1302,16175161566),(1303,1508759207657734176),(1304,29319845686895725909377038),(1306,136903762043084),(1308,119311173255368),(1309,133606502260949),(1311,71939794188743398680805580),(1312,116009685147786),(1313,122060287959175),(1314,8892330563055696093323),(1315,589330491467565092710152233102),(1316,136905372827856),(1317,118761685926095),(1318,10551893412126692425745),(1319,1504311682318065678),(1320,1094495120403939475),(1321,8966086009755096367254),(1323,136903761952921),(1326,842270998598467723),(1327,16712081624),(1328,157784281120800),(1329,71939277558301698507194507),(1330,15638225046),(1331,133605831139475),(1332,73148203427459772142018699),(1333,8781442908837834277003),(1334,1071952929722081323),(1336,15772401839),(1337,8191345281055344517259),(1338,3579078226248617820189),(1339,1099010266179010764),(1340,1094496769738989715),(1341,1022605575950266458566918889514),(1342,136905372663977),(1343,73450877617735296687448270),(1344,34155991687204313848217632),(1345,1117025764334338260),(1346,1117025764669882573),(1347,1384598),(1348,12765561280206010277919),(1349,1121529913046376658),(1351,1228846),(1352,1121518367503212697),(1353,1441187618443493401),(1355,8670969628123868012742),(1357,122105197422654854925770786),(1358,102816485294234),(1359,133606435135701),(1361,71939277553795349765021835),(1362,981904030141407378),(1364,132506319511753),(1365,8892402629996925550791),(1367,1085498367919333575),(1369,999920078253801619),(1370,8892402596457726746766),(1371,1585388571379564576),(1372,130857052070023),(1373,4827792908710909820252891741536394),(1374,29319845736440270149992480),(1376,70427603630808318149271692),(1377,190769227055127),(1379,10551947455322220896270),(1380,116562125750471),(1383,1950141105245118478),(1384,941365585442832528),(1385,1094495120403939478),(1386,98416425255046),(1387,8781636581217151434894),(1388,1094498968963571890),(1389,1433750),(1390,8781438389294415822982),(1391,8892402627794479456427),(1393,29319845682366284873023505),(1394,1441187618107924497),(1396,7711671320714378879023),(1398,119310904795302),(1399,124259244040358),(1400,376855),(1401,130857051480199),(1402,999917878962102422),(1403,999919527356768410),(1405,1089992620221554834),(1406,8855419053355559501905),(1407,1121528814340161702),(1408,1585388571379499040),(1409,10066747431),(1410,1071985919098724522),(1411,113259361722383),(1412,13577312602188029493265),(1413,86446239315251122252668960),(1414,12886081569),(1415,927843788289327131),(1416,1080966175620202523),(1417,12322934001327489499150),(1418,96217670467723),(1419,927847080649941007),(1420,1089970077414260850),(1422,8781460923787441963176),(1423,98967590600734),(1424,864790096045736000),(1425,97868280176775),(1426,1085464278964977830),(1428,8781668110263102259334),(1429,1094505567106941094),(1430,1094505567107219622),(1431,36574175444396339576037408),(1432,995415378779332754),(1433,16376365229),(1434,71937949244090909535092874),(1435,1818670),(1436,133056477839526),(1440,1818799),(1442,12550733920),(1443,12322906976431257542670),(1445,129208187142310),(1446,1071953480082710663),(1448,8670969634721742692491),(1451,136905372303390),(1452,12765628834750780792858),(1454,9187460452737296728210),(1455,1445717610041507888),(1458,74962256325243357290086542),(1460,1482902),(1461,119311374590104),(1462,96768768688297),(1463,1171591),(1464,16712098024),(1466,1099011915781652647),(1468,927820695659610193),(1469,932341339932188702),(1470,136904768397462),(1471,1458351),(1472,16308936879),(1473,589313866818858806467603021958),(1474,1116991675178483832),(1475,14362239072),(1476,16242098272),(1477,13355924648408021327914),(1479,1085498366040080557),(1480,124806650757288),(1481,102816351092904),(1483,986403781008244890),(1485,1085463728873414798),(1486,842266600082219162),(1487,129758144315562),(1488,869297544433639569),(1489,16308985991),(1490,102815881298070),(1493,1058470170803429546),(1496,12550766742),(1497,8781668110263102283910),(1498,14429765767),(1499,7651278878),(1500,1121528813333438615),(1501,1004423126850265222),(1502,1094495120404078731),(1503,10551929462364255281166),(1504,11745435798),(1507,927840490828922958),(1508,981870484633411611),(1509,86446239585456102966550542),(1512,12081004712),(1515,981897975645864011),(1517,98967590600800),(1518,85768014356507),(1521,136354072518746),(1522,225322920576877649162462814222),(1524,264946673646399610962649014289),(1528,1441214007527989280),(1530,1621361843598065703),(1531,927794302950825999),(1537,1441218407722131481),(1539,1253511),(1540,102266662338675),(1541,11143157505202449629224),(1542,16309379253),(1543,12987485162342346924063),(1545,999913480378261639),(1546,16710967385),(1548,589330188498078278923557355655),(1552,16712106225),(1556,13577312602188029632529),(1557,8966135553199758000274),(1561,117659019747414),(1567,12765583798204147130397),(1568,9187582048275350749270),(1569,136905372819632),(1571,1414162721943052317),(1572,16712097961),(1576,1360184397399375886),(1577,3357600187829731983391),(1581,73451025250231382111993990),(1583,8781713157803979694253),(1585,1414189110826254383),(1591,1121517817948741785),(1597,34155991763780352463994912),(1598,8855419025868774957083),(1609,16308986006),(1610,29319845736439718850330655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c1e485890865 0x43c3e8808f1036 0x10821e4c0cb0f16 0xfc427888510872) (w 0x162419e83cf07a6 0x1f4441f84df0126 0x3f43a683bd021e 0x58443386bd0196)) (q (w 0x1e2c25080e90792 0x135623d8642887f 0x13bc1ca848108fe 0x13521cac3b709e2) (w 0x300c32344d58902 0x58443386710736 0x12841e4878b01d2 0x32c21e80fd0e9a))) (q (q (w 0x114c52f44d7907e 0xb3c42a84db1376 0x20d43b68111028e 0x1a0c25f84c50852) (w 0x214426a84ed09ae 0xe541ed83d907aa 0x202c423843f1036 0xef421e839b107e)) (q (w 0x18a406580fd0e9a 0x1af431c86990c6e 0x3a41e4816110ce 0x1cba065c78b0942) (w 0xe6c3c580cb0d26 0x32e08787d101d2 0x13c2088c30d0735 0x1b1a1cac83f0966)))) (q (q (q (w 0x32c04b80931282 0xc7618e8422877b 0x32c1de83c98f32 0x1f4412d872f04aa) (w 0xf221dec39b021e 0x96c39782550196 0xf261cd810f0fa2 0xc74214c40f13a5)) (q (w 0x24c45c86c7106a 0x1f9c1e48079012e 0x954065883f077a 0x43c3e8825b0e5e) (w 0x2a4c07a431d8736 0x17f400186050c4e 0x30c5df801d009a 0x269c0c883b702be))) (q (q (w 0xe5418e881b011e 0x1af433b863d1226 0x202c42384f10d92 0x1f441cd883f0f6a) (w 0x15f44e2401d821e 0x2c6434180f0809b 0x15c4196852f083a 0x16740cf859f0ae6)) (q (w 0x1ed440588470afa 0xf4c08787d10736 0x206c1ea83d911e2 0x3c612a883f003a) (w 0x1a1426384bf027d 0x12c00186090c56 0x8f445e80c30036 0x21fc4d3815f047e))))) (q (q (q (q (w 0x2134088867110ce 0x1ed440588470aca 0x43c3e8808f107e 0x6c02586088007) (w 0x57c11f823d0186 0x23c433887f134e 0xf541ec80028097 0x3c441f801d1036)) (q (w 0x10745248a828007 0x444338804b0d0a 0x202c42384bd0006 0x43c3e883d30f6a) (w 0x7440d83d507b2 0x3c44cd80f1107e 0x2c62001c39b107e 0x15cc37b84fb1426))) (q (q (w 0x12e524852b0aca 0x2bb427d86250659 0x71c0fc842b15de 0xcf411f823d08d2) (w 0x1f4426f843313a6 0x3c62bf80cb021e 0x21fc078804b0845 0x741e981110ce2)) (q (w 0x3c63c580030afe 0x137c214857b06d5 0x1b1c065804d0846 0xf243978093012e) (w 0xc078825504b6 0x1f441cd801d07a6 0x24a2001c78b021e 0x11b4065801d89be)))) (q (q (q (w 0x3c600180bd1052 0x392025c57d0095 0x12c42a847d08f2 0x12e08787d1107e) (w 0x3960e9852f0bc1 0x1f9c20289371069 0x15c45d8884d065a 0x206c3c5857b0b3a)) (q (w 0xce4232857d01e2 0x11b4065801108d2 0x12043a680bd1052 0x1f4441f804d10aa) (w 0xc0258255021e 0x15f40258255171e 0x5fc277404b8006 0x4412786bd0606))) (q (q (w 0xac442a84810e9a 0x2f4414846d107e 0x3c440d808f0006 0xf4c3c5810f0fa2) (w 0x3d62b9857d0096 0x1d34008824f0591 0x20a4236839b0842 0x43c3e8808f017a)) (q (w 0x4a434141118f16 0x1af415688351536 0x11941278b19080a 0x11f43a6801101ca) (w 0x3d414388550902 0x20fc3da880b108e 0x2f4414846d0196 0x107412a878b011e)))))) (q (q (q (q (q (w 0x44412d872f1456 0xc078881b07a6 0x12c1cd810f0fa2 0x2924118804c8007) (w 0x3962b482b08097 0x20a2078c1ff10b5 0xe5205ec0bd003a 0x1f4400188510872)) (q (w 0x7a433f40f5821e 0x12fc1c18834827f 0x21344058561173e 0x7fc0fc883f0ab6) (w 0x2c620bfc10f0fa2 0x29d43b686f70606 0x8fc03c82a1106a 0x148c33f81e503be))) (q (q (w 0x7fc426817f0b26 0x1f4421c839b0f6a 0xf8c1e98855021e 0x20fc07a83db1036) (w 0x1c0a0efc00310a2 0x256402480c9002e 0x77c16d82d70caa 0x20fc4cd87b51016)) (q (w 0x19c4332887f0872 0xe6c5f886731292 0x43c3e8800310a2 0x32400b829683bf) (w 0x19544ac8c0b0092 0x1b8200bc2db05ae 0x107425f883509ba 0x1b4c2ea863f087a)))) (q (q (q (w 0x21342c985290da2 0x6c400b81ff02fe 0x1ed4405884703be 0xf6c40d83e107c6) (w 0x20fc4cd84bd01ea 0x19c4332887f0872 0xe6c5f886731292 0x43c3e8800310a2)) (q (w 0x6bc0fd80168093 0x10e43da880b0092 0x2fc4338866510fe 0x1f4400188510736) (w 0x26bc2274017821e 0x20a43a6878b106a 0x268c26f801109ba 0x219c00b87e7021e))) (q (q (w 0xf6c40d8bf10ce2 0x21441cd883f01ea 0x5e08787d10006 0x2bb416781c711f1) (w 0x21f4215832d0e9a 0x7427d8079152e 0x137c3cc89d3067a 0xf4c1ed881b04f6)) (q (w 0x5c2eb897b0846 0x10e4065839b107e 0x43c3e8800310a2 0x20fc1ed8110802f) (w 0x1f4400188510872 0x206a001c017021e 0x5c2368003017a 0x20fc1cd84970196))))) (q (q (q (q (w 0x5e1d48b9e8007 0x29aa024c0930235 0x18f40b040bd8016 0x32e2b58b9e8193) (w 0x3d61ed825d0405 0x32a087c48109d9 0x9744cd40cb86f2 0xd5c4d241118986)) (q (w 0x26c0d3411b86ba 0x2aec352417f8c92 0x9341d982528363 0x161c10882bb1726) (w 0x7960ec852083bf 0x1e32101c0770fe5 0x245c1423d96ae 0x2b7c155424f801a))) (q (q (w 0x2fa43c1429784da 0x18a155c7291076 0xe144ea89e70136 0xab6069879680c7) (w 0xb5e1db891f1499 0xc7609c87af116d 0x5ee0c9817b0fb9 0x64e2a9839f147d)) (q (w 0x2a021abc1cb0cd9 0xcbc59c436b84ba 0xe560fc8b9e86f3 0x676161819d0bd9) (w 0x102a1cdc383172d 0xb9617283b382ca 0xb9c17289e90f41 0x2082172c1650766)))) (q (q (q (w 0x86617287ef0432 0x1c9441081770efd 0x14bc31842198432 0x5d6119817485cb) (w 0x1382119c52316e1 0x4424a42e78762 0x1e4527851e8767 0x162c5b6825303e6)) (q (w 0xddc56443bd839e 0xdde44e83cd079e 0x2c721e4c3db09e1 0xb5a205c2f105da) (w 0x73425a42d780fe 0xba43fc41cd8962 0x20f40b681790ed6 0xbbc179830482db))) (q (q (w 0x5040a286ca85d3 0x162c57987748283 0x94c0488290828b 0xa94492442193c6) (w 0x7644c5442b96fe 0x3fc08086ca8867 0x10e42e988268873 0x10fe219885115b6)) (q (w 0x113e50883710341 0x10fc1088adb0d0e 0x10ae21f86150856 0x10fe41981390fc9) (w 0xfea234c0b90fe5 0x1514403435d86ba 0x2eaa23cc3170636 0xe9223ec387042a))))))) (q (q (q (q (q (q (w 0x23c1dd43a5873e 0x128603e893c892f 0x2c94259c26d0dfd 0xc4a263c29b1402) (w 0x5c423443139742 0x11a63fa87470f06 0xc4e0b281850626 0x2ce429982f31721)) (q (w 0xa6c15285f90a42 0x135644b802f0576 0x12dc4b8854d0bed 0x17cc4ba44d7896a) (w 0x1e7a26bc2e109ae 0x17ec26b858905c2 0x40407c82a3054a 0xa170c89709aa))) (q (q (w 0x174c3f744d78ba6 0x1a641b68b1289b3 0x135c31c8923104a 0x203a273c08f134e) (w 0x139c40d84eb8ba6 0xe9c3f842af855e 0x1e04408881f1066 0x16242c182af0e8a)) (q (w 0xc4c2fd87551672 0xbc26a82e101f2 0x3a415d88970202 0xa940808b89054a) (w 0xabe26a8b37112e 0x92e13482df0495 0xa9400c80231711 0x2dbc157824b0202)))) (q (q (q (w 0xa8c14d82bb112e 0x5e1cf80168497 0x13ec134c57d15fd 0x297a14dc2bb054a) (w 0x15945cf83810db2 0xa6e125829b042e 0xabe51a8a570205 0xecc4ba832b12b9)) (q (w 0x8443ba42e18bc6 0x92c22786148627 0x284430a43a78032 0x113e23085208767) (w 0x185226ac5f91652 0x139e2f985e70a66 0x141600884db0205 0x141453982af0765))) (q (q (w 0xecc1254505800a 0x1dac29a88328a4b 0xbdc3f9452d907a 0xbde4d383f710ce) (w 0x1d7c40985351021 0x1e0217bc52d05ee 0x1e0c3bc87510222 0xbac16982f70f12)) (q (w 0x1414074852508da 0xa6c1d3823709ce 0x44617a82a30496 0xa6e4d3891f092d) (w 0xbde4608b791079 0x2bbc4bf838709f5 0x4426f8102874f 0x1a1c282c9a309cf))))) (q (q (q (q (w 0x44400282df0c2a 0x10a088c2a30496 0x202036c00500da 0x92e2fc8295093e) (w 0x9be5e8826f06ad 0x1c3214ac4410771 0x149641d849f86da 0x9be17c82fd04dd)) (q (w 0xbf417584a917a1 0x14de01187828a5b 0x6160b289e90309 0xaf4476829306e5) (w 0x20b458581d30c6a 0x198c26f84db1026 0x2f6c0c287df0f86 0x64296802305fa))) (q (q (w 0xdce137801105d6 0xeac15585231659 0x204c5bc882d03a6 0x173c26f84db107e) (w 0x1ca442085f90cc6 0x2f6c0c2837310b2 0x8c3ef883d05fa 0x6429685370022)) (q (w 0x7d2155c2eb04de 0xbea1b9c7c509f2 0x6429b8167030a 0x61613780110e8e) (w 0x9f42b4819301bd 0x20ec1b984f917b6 0x20fc409882d126e 0x198c2e784df09b6)))) (q (q (q (w 0x17e43ef8841030a 0x9bc00c852d0a6e 0x6401182ab05d6 0x57a011c2f904de) (w 0xee206fc1391192 0xd3c09f418587be 0x64e04d8ad4827f 0x3082064c0790191)) (q (w 0xe7c1e7426f8b86 0x444161427d87a2 0x3fc23542ab857a 0x24b217dc33d0822) (w 0x2f1a1a7c2b916ea 0xd3c17985890262 0x2a121a7c2a50bf6 0x5244f54373899e))) (q (q (w 0x2ec422c8b388293 0x162429981d307ea 0x5221d5c1bf1422 0x74415541498016) (w 0xfd62bf8a0e83a3 0x10462e284090b6d 0xb4a20fc41f1255 0x2dfc008445989a6)) (q (w 0x1de40b4871e8a5b 0x65a063c0c70eb6 0x16042f8416981f2 0x14de26e8a44832f) (w 0x2cb229cc4db1129 0x59c441453b8b06 0x15362c68aa282cf 0x29a22a7c4f70fa5)))))) (q (q (q (q (q (w 0x1634031455189ba 0x155600589ea80c7 0x118a036c1bf00d9 0x5dc571446389be) (w 0x6c62c681b08ae3 0x2c520b5c16b0805 0x1420f440380ae 0x7f618381fc883f)) (q (w 0x3c2183ca5313a5 0x4c41d540f18442 0x14741b885ec8263 0x74c28d85890586) (w 0x137403142218a66 0x96c436815e80c7 0x96c24143ab80fa 0xbcc1778b908907))) (q (q (w 0x146e0a58a5c85df 0xf32133c26702c1 0x2d22bac8650d9e 0x3433e40238046) (w 0x2f442548022816b 0x8e17582f905fa 0x20b45eb813905ad 0x80216bc7290762)) (q (w 0x39a17cc05700b6 0x6f2073c00b055e 0x1d220dec10101fe 0x7fc445884f059e) (w 0x273416d830b08ae 0x1b12157c0230406 0x2f740ff836d0986 0x1e0c3c387510eee)))) (q (q (q (w 0xaba17ec77d0f02 0x219c30788ed0ce2 0x5d45e48bcb0c6a 0x136c26f801905fa) (w 0x1e320bac02305a6 0x2d5a087c783021e 0x43c3c48a1d0ae6 0x277a157c783006e)) (q (w 0x8d45ab87890466 0x1b0c4a48a1d0ab6 0xbf601187788467 0x19dc119878d1806) (w 0x130c3be82af0d92 0x208c3c087830ea2 0x136c26f87350f06 0xacc37f42338496))) (q (q (w 0x128c358815e855f 0x6404781748af7 0x1d5c23341758466 0x29dc19685af0672) (w 0x24fa119c24b0bf2 0x146429081f105e6 0x17e415285b908b6 0x204409c87d88b23)) (q (w 0x117415f45998efa 0x1f922cfc5b908bb 0x16d6419884b126e 0x14840e98b330dfd) (w 0x92c2fc845b0e36 0x8ca22dc59f0b22 0x15dc2b6853d0576 0x8ce0df85f90ae6))))) (q (q (q (q (w 0x1d7c3a084c30d71 0x80c4088813103a 0x137c008801902ea 0x23d40bac02309b6) (w 0xc0c114822f121e 0x8a62fc85bf0466 0x1bfc0e9844f0585 0x16440e285f90452)) (q (w 0x8a622d85b30b3e 0x81e4ad820704a5 0x1f7a119c5f9052d 0x1e0c409883b05ae) (w 0x81e2fc8206852f 0x1e003800b0141 0x2f020b6c16d0f11 0x1ff216bc01101fa))) (q (q (w 0x149440942d185a2 0x8a2227c783105a 0x2dc0c642ef85de 0x25bc5c5445b960e) (w 0x20ec58581ff0c6a 0x149641688130fbe 0x19a211ac2351439 0xc0c0ba453d845e)) (q (w 0x92c11a84f90a7a 0x5d61148b9105de 0x25613885f90129 0x1e0a177c4f90451) (w 0x2a1c0ba457797ee 0x1e242da88188b23 0x1d04167881c8b3f 0x156c2cf838b03fa)))) (q (q (q (w 0x16b429282030bee 0x278c15e898b0032 0x147c291852f03e6 0x115c23088dd1422) (w 0xb5c0e984690b22 0x92c26d84df0bf2 0x8a4177817509e6 0x68422a85ec82eb)) (q (w 0x1e2404788188343 0x5d6011817483fb 0x1172114c4810e79 0x16da125c175053e) (w 0x5d414f824b0b8e 0x92e13984b282eb 0x94a16bc1750bf5 0x2bec25d417f82fe))) (q (q (w 0x8b42ac4253896e 0xe14474422d8aa6 0xee011803a85df 0x11763fc83db0fd9) (w 0x16e2240c3db0fc9 0x12d456a80d30352 0x10344fd838908ca 0x16da232c1750a72)) (q (w 0xace2e382b31472 0x1bfc5c8870b0659 0x85421042b38566 0x88e1a682228843) (w 0xcd41f48a6307d9 0x9cc1ab43358afe 0xbac17a812084e7 0xbee0ba82fa8243)))))))) (q (q (q (q (q (q (q (w 0x1f740978bdd0eb1 0x23c0a7434d9792 0xaaa0a7c5f900f2 0x9742ca43ed83a6) (w 0xf3c02d84628967 0xea292c7bb0c42 0x154e26b84230556 0xc2c277822309d9)) (q (w 0x18b433886bd061a 0x2b6a111c63510ce 0x4b40ae855981d2 0x1d3a2c8c76f0fd2) (w 0x137c415801102ce 0x164400c808f103a 0x59e3b787e902a2 0x165a2c8c5d917e9))) (q (q (w 0xd4e1a883531142 0x1e0c3f9816b0fbd 0x13e406d459f8eca 0x16ce0ba875481b7) (w 0x2caa2dac5cf0ff9 0xa401585c58b06 0x243c2b68b208053 0x28c15b8249039e)) (q (w 0xe6c4dc85b91652 0x258c3cb841301b6 0xa421e858309f2 0x35406d8ad28057) (w 0x13e44b18ad90f2e 0xac3f780290b06 0x2a7c3c8832c8053 0x3562c489ee8057)))) (q (q (q (w 0x2744d182030031 0xd040ee80230066 0x2d3412a86408067 0x80c3f9801908ea) (w 0x14ac3fc85230b12 0x1ff4603873d01aa 0x254a06dc0230ba2 0xcc01380db0f6e)) (q (w 0x301c39e804502de 0x14cc29883410b12 0x17443fe80d50a56 0x13c2019c0230e3e) (w 0x11a42a584750f1e 0xf4c1b381ff0fe6 0xf443ea895b0032 0x13cc1d8834f1826))) (q (q (w 0x1cf404b85890a42 0x7742e287f70782 0x256a022c0230682 0x11410180190866) (w 0x17143bc8033012e 0x242c2c481dd0682 0xce01187970fde 0x2702022c139094d)) (q (w 0x2e8c27d40db8b12 0x1714211424981b6 0xaac12481dd0682 0x14ac06a424983ba) (w 0x2374183833e856f 0xc1e06d81dd000a 0x1eac1fd809707a1 0x301c24a832b071e))))) (q (q (q (q (w 0x14c41a08589000a 0xadc257830701aa 0xcfe1a081dd0b8a 0xcfc6038c1905c1) (w 0x92406a85310b12 0x1415b84af060e 0x222c1a081dd0b8a 0xc1c124803b09ae)) (q (w 0x9c2ff40d5895e 0x75e00281d6856f 0x16f2170c25d11d5 0x35c64943078202) (w 0xcfe15289b11856 0x261a1a0c02305a5 0x76c5b243c18382 0x174c3b041db95e6))) (q (q (w 0x22a447083c88867 0xb5e16b800289af 0x9a22dcc88b0005 0xcb22dec93f1722) (w 0x292c203833d04fa 0x162c0f245c782ea 0x91c1bc83b883cb 0x1a54584424780f2)) (q (w 0xd2e1a584ee86f3 0x196416e8b030481 0x57c31a863911da 0x172e30086128483) (w 0x12d41b384bd1461 0x2c0425845d58976 0x1c3443383670d7a 0x12c62ea812702be)))) (q (q (q (w 0xbfc5248243002d 0x1840d840178ace 0x4ec14541b18d4a 0x90e0308ad68277) (w 0x2dfa2b3c1d913c5 0xef2263c1d9098e 0x31c1ef817d123e 0x2440ef82f50e3e)) (q (w 0x2b6c5b780e900a6 0xa8c0bf87ed0ef2 0x1fe40ec88a30b16 0x2dfc0118213098e) (w 0x84e02b82ac83bf 0x1945908231121d 0x14ec14f866903e6 0x8c65bf81d90046))) (q (q (w 0x2822156c2af16fd 0xd140ec82ad0386 0x8c3df81df0462 0x1efc122866883bf) (w 0xdc43e442318046 0x2bbc48542ad83ca 0x7640ef84fb055a 0x5f2156c0230f7e)) (q (w 0xab4484416f82de 0x8c412880650586 0x1efc2c581d90f8a 0x2422032c2df0046) (w 0x1945bf42318046 0x242a032c0230f7e 0x612156c02301fe 0x2443f6871f06f2)))))) (q (q (q (q (q (w 0x234c15687970136 0x188c29182310bae 0x13ec0a281e5065e 0x9543ba807903be) (w 0x162c0ec8065049a 0x1efc56d80230f7e 0xa9c5bf40658046 0x1efc04e809b0f2e)) (q (w 0x92a048c0650046 0x2765bf8669053e 0x51601180650f7e 0x1a7431e8b0d02f9) (w 0x1fb41ef8779077a 0x2b6c07481450ff2 0x1c7c0488669048a 0x1fba118c0230f7e))) (q (q (w 0x24e40c282810882 0x219c3f886990d7a 0x99c0be80bb0c72 0x8c459087f3161a) (w 0xa7c074821300b6 0x2dfc56d8b6f00a6 0x1de400381450ff2 0x1efc2c580910fda)) (q (w 0x1e011871f00ca 0x17443f889390fdd 0x17ac4b787fd1716 0xec40c283710d2e) (w 0x2dc43fe4091865e 0x1fbc05dc0230ba2 0x18404887ed067a 0xc456a85ad00ba)))) (q (q (q (w 0x7cc279892f16fe 0x1fe414880250692 0x1c7c03281df0fee 0x9443ba822703f2) (w 0x1efc2c581d9000e 0x25fc08f40078046 0x274003403180c2 0x1e01187bf00ca)) (q (w 0x47a048c07f0fd9 0x9bc148411f8046 0x2ea0a2c0231642 0x47c3fe814503e6) (w 0x1dd411380650fde 0x764003807904a2 0x2ee01187bf0b16 0x24bc3bc833d0121))) (q (q (w 0x1e4128802303e6 0x1de2048c58b03b2 0x4cc01887ed00fe 0x2c840a2829f0ffa) (w 0x94411380bb0122 0x1c7c00380790eea 0x8c3df858b03b2 0x2e04590400780ca)) (q (w 0x8c3df826b04e2 0x1efc334800700ca 0x23240b140078046 0x1962c489568063) (w 0xcd2048c58318b5 0xcf429240bb8652 0x1714001411f8b12 0x12fc2608900828b))))) (q (q (q (q (w 0x61656c800282c7 0x77e398807f1039 0x84e00183651219 0x28b2118c8d70005) (w 0x20450e424589b6 0x80e10180068497 0x266008809909c1 0x17e4138826b049d)) (q (w 0xa062fc88f484cf 0x5f2156c4f90845 0xa16fc3dd11ce 0x10340014335921e) (w 0xa7e14f8002868b 0xa1b2c5c30005 0x13e400143798b6e 0xf7e2d085cc877b))) (q (q (w 0xa206c5a109f5 0x16c400144418b5a 0x10662d08418898f 0xa279c5bf0005) (w 0x10240014407880e 0x106e2d0841a8813 0xa209c4130005 0xa9400144f98b5e)) (q (w 0xa9e1538002854b 0xa27dc9390005 0x287400145259362 0x16b647d80028a77) (w 0x27ca2d7ca250005 0x71400145b18b42 0x16de51d8002838b 0xa2a4c5490005)))) (q (q (q (w 0x168446645bf90ae 0x171639c80028b87 0xa08ec11d0005 0x194c00145cd94f2) (w 0x10d621a80028bab 0xa2ecc9e50005 0x1c1c00145db921a 0x17864c580028bbb)) (q (w 0xa2f5cb710005 0x114400145ef977a 0x17c6569800288a3 0xa2f9cc0d0005) (w 0xd8400145ff942a 0x13a6274800286c3 0xa211c5a10845 0x168413d40f381e6))) (q (q (w 0x44e2d0811284f7 0x1f12300c5a11119 0x299c00146058b42 0xb3616680028c1b) (w 0xa1b9c5a106e5 0x29440014613928e 0x15462d085508c4b 0xa040c0810005)) (q (w 0x14e4001462794fe 0x18a62d08b388a73 0xa315c9910005 0x247400146038c06) (w 0xd3e1a780028c5b 0xa137c26f0005 0x16843b9462f9926 0x104620880028c63))))))) (q (q (q (q (q (q (w 0xa1d3c5a1074d 0x168412946419516 0x154e2d0855284a7 0xa11ac2350005) (w 0x119400143cb8796 0x5d60ba800288cb 0xa17dc2fb0005 0x16cc00142b38566)) (q (w 0xae01580028b67 0x91a014c0290005 0x171c00142478b42 0xcfe19f80028b43) (w 0xa04ec09d0005 0x312400140918122 0xe12580028b8f 0x2d92125c50d0bd9))) (q (q (w 0x30fc3b746438b16 0x4fc2c946479082 0xd9c5cf413f8b2a 0x11d436e464983f2) (w 0x8bc2fa46539356 0x2abc51145f5846a 0x19762e982188cab 0x862339c5d105a1)) (q (w 0x8c23442198ba2 0x2fc412e8b5e8cf7 0x16dc32a832c8cfb 0x124e1de84930aca) (w 0xea2b2c57d1431 0x7642a945b78ba6 0x7b415586048aa7 0x1bdc5ed46558512)))) (q (q (q (w 0x1a1e2c58a1a8cff 0x1ea2344c4bd006d 0x2c34049868f937a 0x9c5bd85048d2b) (w 0x154420d450581ae 0x2542351c3b1069e 0x2412073c32b01ce 0x1a9606b810301aa)) (q (w 0x105421785e91209 0x35c26e86a9954a 0x1aa606b86a88d57 0x5a435484030485) (w 0x162406b8b7b0eea 0x1a1c52381d68487 0x90c0818249005e 0x162406b8b7b0eea))) (q (q (w 0x14141e842438d56 0x5a41c286ab0b12 0x232a343c6a50d52 0x141412d8ad7024e) (w 0x7fc1c285890e2a 0x26a45db82430032 0x1a1c19b82ef0f06 0x8c3bc86a90506)) (q (w 0x1a940b486a30eee 0xdda121c0d70d56 0x1aa420482430126 0x1a940b486ab0b12) (w 0x17a43c641698506 0x114c203842f0b9e 0x227c1fa424382d2 0x47a343c4df0176))))) (q (q (q (q (w 0x1e32352c4df113a 0xd7c00c862d165e 0x1a94444811f0eea 0x18402d832d0832) (w 0x137c3bc837b070a 0x3f401184690f06 0x1aec12186870f12 0x117c06b845303d6)) (q (w 0x14144bf424382d2 0xcea0b4c1690486 0x29da121c093113a 0xfac2c2842f085a) (w 0x27d419d83d1113a 0x24c231435f89be 0xd7e22981eb06be 0x6ec0de82910499))) (q (q (w 0x163404d8a41034a 0x114c0f5802301ae 0x252450180648377 0xad431c81c70cce) (w 0x11a41e98161127a 0x3a41a7811f06c2 0x7ac43a807901fa 0x6ec00c80b708a6)) (q (w 0x5a41af80230762 0x802126c4df07ea 0x137c2c4811f136e 0x16c4586893d038e) (w 0x27c05b824d00ae 0x3a41fa81bb0032 0x114c0f584df0046 0x27e03c816906be)))) (q (q (q (w 0x1fc43f985e50eb5 0x1bb42068aee8377 0x24f40e3840707f6 0xca4195842f085a) (w 0x64074835f013e 0x1e40b484df0a9a 0x47e26f8453023e 0x31e0b2815b018d)) (q (w 0x2ba412d87a309dd 0x6641e9815b0376 0x2dc35e857f078e 0x31c0b0811f10ce) (w 0x153402b804f0032 0x3f426f802301d2 0x101403c816906be 0x14c04f842d0862))) (q (q (w 0x25fc22981eb01ae 0x27e09c87ae809f 0x31e393871d11b6 0xd3c2d880e70b69) (w 0x1fc403e831d0faa 0xd9c1fe83b10e3e 0x8c5868463070a 0x5a426f8589079e)) (q (w 0x39e027845303d6 0x47e1d389b70b41 0x31a0ccc25b0941 0x71c15d819905c6) (w 0x18402f80e7023e 0xd9c1fe8463070a 0x16241e78023161a 0x5a422981eb009e)))))) (q (q (q (q (q (w 0x21c2073c4df01d2 0x1843ba409f813e 0x7ac2c48add00c3 0x39c00c80d708a6) (w 0x16c02940e7809e 0x114c0f580d701ce 0x27c3ea40e7809e 0x17a413d411f8fe2)) (q (w 0x101c206842f08a6 0x137c1e7889d07e2 0x13c1c380e70126 0x114c0f580530b12) (w 0x1024196404f81ae 0xadc13e840d136e 0x162429084dd0a16 0x13c433140e7804e))) (q (q (w 0x219c1e986bd08ee 0x240c1c788710676 0x106c1958145011a 0x9c07c80e7082a) (w 0x14840d480d50492 0x5a406b80e90b12 0x11a2013ca41009e 0xcc0138179115a)) (q (w 0x13c0b4802301ae 0xcec1f78200804f 0xd040a38695161a 0x1401184dd070a) (w 0x39e2c483d08067 0x2c34035815b00be 0xb4c0b280050d2a 0x17c0ad40f98046)))) (q (q (q (w 0xebc006419980aa 0x1ac0ad8969017a 0x1a5458689f90676 0x66407c85f90022) (w 0x2cc420a843105a6 0x8c0b28033154a 0x2b40924033800a 0x124400885f90ace)) (q (w 0x65c0208124815b 0x2a9400280ad12a2 0x35c20a84310652 0x9c02784910022) (w 0x2b604e89508083 0x10405680af0cd1 0x35c20d84150676 0x13c24880110136))) (q (q (w 0x4404d8061004e 0x10602780270922 0x186013805b00c1 0x129c41882d50fb9) (w 0xd3431a88ed1232 0x1a4c08f40ad82f6 0x2b40cc818b018e 0xd9c1c380610032)) (q (w 0xcc01183fd01d2 0x10c459881690922 0x9c02086a3082a 0x39a030c0d7009e) (w 0x1a4c38e40ad8126 0x153400c87d5015a 0x120c01887f0815f 0xc600c807d03fe))))) (q (q (q (q (w 0x6401886930fed 0x4e416d40bd8a9a 0x2f4395872703fe 0x8c46d863511da) (w 0x8c057854d0032 0x21d41b040af815a 0x2b4057858507a2 0x240a056c54d000a)) (q (w 0x2be2dc88370c8e 0x10435180610159 0x124401980e90836 0x35c0b4804f004e) (w 0x18602b80e68083 0x1e4277859f0e51 0x162420f83d107a6 0xfd42a68019016e))) (q (q (w 0x1b2406483d0815b 0x12dc25e80ad0b12 0xe1412184dd00c2 0x1840a38af680c3) (w 0xcc01180e90812 0x35c35181690922 0x10426e8385009e 0x1a8c01d85d3004e)) (q (w 0x35c013804109ba 0x1c42414027809e 0x17440a987fd06c2 0x11b42dc80418076) (w 0x6431b86a7089a 0x24c04d805902c2 0xcbc01183fd00f2 0x2b5a027c03b070a)))) (q (q (q (w 0xe1402780598b12 0x124586404f8956 0xd04177835506b6 0x1374011804f02ca) (w 0x15d429d80408093 0x64169858906ee 0x100c02b805d028e 0x8c2048049096e)) (q (w 0xec2e9838509ba 0x5a407484dd0d46 0x126013845f01ae 0x42027c18b04e9) (w 0x5ec1a7862b0456 0xec40ae8127009e 0xd3c189801080c3 0x2b205bc03b015b))) (q (q (w 0x271c48140ad8762 0x1741b085b9017b 0x2b4093840300be 0x2ba02fc5d10126) (w 0x2b42e8805f009e 0x16e4168404f8126 0x10c41fe804e80bf 0x105404983b1016e)) (q (w 0x13e5528b310836 0x18f402fc05f00c1 0x1744011804f0d6e 0x24c05b8431154a) (w 0xec4598841b082a 0x19ac307805e809f 0x24c05b85d1009e 0x2cc455280230762))))))))) (q (q (q (q (q (q (q (q (w 0x13e20a841b0862 0x240c0208367013d 0x24cc4f38019011a 0x131c5bf40418046) (w 0x441e281d90c86 0x16241fe89510082 0xdd2020c023161a 0x212404f803108e2)) (q (w 0x2340a986631512 0x1a9c22687db0ba2 0x236c31a86371232 0x10404e803b0032) (w 0x11c19783fd0762 0xc60118b0d083a 0xec41a783c50159 0x1042dc80308083))) (q (q (w 0x2a9420a841b009e 0x40c0b480e90092 0x9c22f80d7005e 0x35c013802f00a6) (w 0xbe43987fc804f 0xdec02a803f0659 0xc644e80930486 0xaaa01fc46d0b71)) (q (w 0x1260e18041805a 0x2a40af815500d1 0x8fa027c61b0c1e 0x1b4c027865b0b22) (w 0x1574342863f0c2e 0x16542cb85010abe 0x13e12f8353084a 0x6c06185cb0025)))) (q (q (q (w 0x5840af80ab0336 0x18f430e8109047e 0x13bc02786f311fa 0x722009c25f133a) (w 0x30c0f186070c9e 0x57c055819b0036 0x18f430e823f02c2 0x97c00986c911fa)) (q (w 0xbac5f887ea8027 0x19c42a581ff0fae 0xc5c32b887f12de 0xe5c46c401b8636) (w 0x2032027c2eb0fd6 0x13c11f40538b9e 0x6e00d88bd0fae 0x7652580270039))) (q (q (w 0x112027c1791009 0x1b5a022c319062e 0x1dea02ac8c501d2 0x28ba027c7eb009e) (w 0x1d7442f83db0306 0xc5425e84d3100a 0x7fc465405f862e 0x51c16987d700c3)) (q (w 0x8c3f581270296 0x132c4ae40a9900e 0x2be25787fe815b 0x15142ad805f0a75) (w 0x25bc01187eb0636 0xc5c402885f0d2e 0x102432040b7862a 0x19bc0ee8359065a))))) (q (q (q (q (w 0x17fc116837d0712 0x160c1de82cd0442 0x203405780b7100e 0x2de40488010ba2) (w 0x19bc3bd8c0f0b99 0x8c3f5805f0a9e 0x16ac48986bd07b6 0xc5418b880510be)) (q (w 0x2dc1a281751012 0x17bc1c4836080bf 0x17c1de82cd0cde 0x2dc1a281750b56) (w 0x12f41e9805480bf 0x1734433864c80ab 0x275403c866f02be 0x1dec0bc80550542))) (q (q (w 0xe6c4ff84bd024e 0x1fac2c283831122 0xd140ba88050046 0x30e02f87ff016e) (w 0x18c3e0825d0151 0x51c3bd82d300aa 0x153c27d812700a2 0xbec183866f070a)) (q (w 0xd1402f87ff0186 0x1fac40480b702ea 0x1dea02fc8050046 0x62409389d500aa) (w 0xe1427b82ef09f6 0x1fac2bf80bb0a6e 0x5d402f88050046 0x2e6c3e04055868a)))) (q (q (q (w 0x1c8438c808f00c7 0xc5409380570ae2 0x1dec0bc805f062e 0x2a640280230fd6) (w 0xb7c390829b00c5 0x17c427d80e900b6 0xc543bd81790152 0x201401187eb062e)) (q (w 0x1543ff85ef00be 0x2d4425c81cc80ab 0x2c02a84bd0a9e 0x1b6202ac34502ea) (w 0x14e402f846506fa 0x5d41a285aa80b7 0x111c1cf8aaa80c7 0xb342be838d08d6))) (q (q (w 0x18c33782fb01fe 0x5d402f853900b6 0x53202dc055068a 0x17c42d6898309a2) (w 0x5d433789810202 0x15602d8055068a 0x15407f84cf1305 0x1561a2817500b6)) (q (w 0x317a02dc75500bd 0x3bc14d40638ad2 0xc543e080110e7e 0x27426e87ff062e) (w 0x17c02a880100b6 0x8c3f5877b02f2 0x17444004055900a 0x17e40685b300b7)))))) (q (q (q (q (q (w 0x17e02f852b0bd5 0x276a054c4350239 0x20141ed8115007e 0x1fac18b8315075a) (w 0xa9402f88090046 0x178201fc5f9069e 0x15401f833f0a26 0x17ea02fc2d7007f)) (q (w 0x17c173403f807e 0xafa01fc03f00aa 0x1ffc1528231004e 0xa6c3e0403f807e) (w 0x1dec17a81210c26 0x3f408080ff0cde 0x16c0748317062a 0x1d7202dc03f101a))) (q (q (w 0x2004239853505ea 0xd3c26f88050ef6 0x203402a88030ffe 0x18bc02d80e9007e) (w 0x180c1e18b34807f 0x7942ff822d08fa 0x7642c483bd09d2 0x4e4561809e80b7)) (q (w 0xc5c3bd804f008a 0xfc3eb80230632 0x202201fc0551006 0x174c40040458eaa) (w 0x1562e9803e809f 0x3a403c8799009d 0xc6418b809f063a 0x1fac3bd8179007e)))) (q (q (q (w 0x19ba02fc8050046 0x10a4310811b05f2 0x200406a801d12fe 0xfc2e785d3101a) (w 0x17c40184dd0706 0xf4c3108800813f 0x49c25e86d70ba6 0x3a4013839b1122)) (q (w 0x1dec0bc803f013e 0xe0c40280230fd6 0x9e3eb805f1006 0xe241be89d10969) (w 0x1d7450589f1099a 0x49c096880309b6 0x1c6418e880d1002 0x23c2e785d301d2))) (q (q (w 0x1f5c01387ff0536 0xfc18c8317062a 0x8c3f5877b02f2 0x9144044027900a) (w 0x1a74567880104ba 0xc5424b808f0ba6 0x1fac3bd803f062e 0x218c310405f8046)) (q (w 0x17c057409f803a 0x274c0f0863080bf 0x2022057c03f003a 0x2b3c12a825d1886) (w 0x23c2e7869d101a 0xfc18b8315092e 0x2de01187eb0ef6 0x2dc3ff80af009d))))) (q (q (q (q (w 0x17e01f802700be 0x107c3aa809306b9 0x137c1c380cb07a2 0x85c2c1801d067a) (w 0xc5c18a829a815f 0x8c3f5877b02f2 0x2bc33740b7900a 0xfc027810101fe)) (q (w 0x2dc3ff8027046e 0x112013c05f01d2 0x107c29183d305c2 0x137c2dd866f08da) (w 0x200407f801d067a 0x1fac3bd817900aa 0x162411b88050046 0xfc013840d01b6))) (q (q (w 0x5e412e801a808b 0x201401187eb0ef6 0x20244a680528037 0x201c3cc80790036) (w 0x114027803f081a 0xac2022c027007e 0x9a42ad81c718a2 0x23f44b7880908f2)) (q (w 0x1a7434b801b101a 0x1ffc24b808f0b9e 0x9c403840d008a 0x1dec01f8317062a) (w 0x152c53685968037 0x1a5c489896f0dd6 0x20243ff885f07b6 0x20344008269067a)))) (q (q (q (w 0xc5c18a85cf0ba6 0x162c0ec88050636 0x1034311852303ca 0x6c3e0803f0a7e) (w 0x11646e8a64804f 0x1e404d83bb0ffd 0xc5c18a82150eea 0x2bbc0228064809f)) (q (w 0x2ad4390404583b2 0x217c03f80791012 0x13c02287ff0776 0xc5434e85d31002) (w 0x1dec402803f062e 0x6c3e0858b03b2 0x942013c027100e 0x1dec0bc8079073a))) (q (q (w 0x162c01386770fd6 0x201400d87c103b2 0x15640b0403f8046 0x1fac3bd8179007e) (w 0x6c3e088050046 0x57a00dc0270c7a 0x4aa013c085026e 0x99a01fc01b01d6)) (q (w 0x11603c814f153a 0x86010822f0511 0x572027c17509c1 0x21dc0af405394c2) (w 0x17e21587e480ab 0x85c106802d0349 0x196202832c805b 0x2be25b8ab30299))))))) (q (q (q (q (q (q (w 0x85c01684390585 0x43c39a402d83c2 0x2ee2e7878c816f 0x17e40e9819d0a3d) (w 0x5d405440c38a66 0x31e07f84288153 0x5d4196802b15e9 0xd0c0ee81448193)) (q (w 0xe0430681a48197 0x324582856b0a92 0x32c2c183bd038a 0x19b412a816a8193) (w 0x4411b81d9000e 0x1e0c3b287df00fe 0x32e26e88130e52 0x18f435e87cd02cd))) (q (q (w 0x1cb206bc69d1226 0xea073cb110dfa 0x35c14a40f98ba2 0x77c09683dd0dfa) (w 0x1fa43c6876f0e62 0x60426d803b09ba 0x136c01d85d10196 0x35e26d84dd02ae)) (q (w 0x3a415f8293188d 0x18f430880ff83ee 0x4561c984f0821f 0x12f452f88bb14ad) (w 0x4541e9839309da 0x174c2dc41158bf2 0x46e17b84f108da 0x1d7c08786c9022a)))) (q (q (q (w 0x137424c80670fb2 0x32c0c084db0076 0x137408d406781ae 0x27dc52b410f8302) (w 0x12f42e984f30b72 0xec06580d7021e 0x9b45c7411589b6 0x29f42fc87c906d2)) (q (w 0x13bc23683d307ba 0xec087811509da 0x32c008818109b6 0x1c4a06bc06701ae) (w 0x3fe38e871501fe 0x2b92087c55902f9 0x8dc003866904aa 0x184407f86770022))) (q (q (w 0x32c06b86c90c7a 0x4540878750822b 0x1b2431e861101fe 0x44065806701ae) (w 0x1bdc2de40678302 0x12c026852b050a 0x8c1d082028197 0xaaa06bc6c90cee)) (q (w 0x287a07fc5ed03e2 0x64022899513f2 0x1162fc8079011e 0x268a087c5f9129d) (w 0xcf43ab411582ea 0xbc40ca83a48237 0xe0448a80a305ee 0x74c49f856f06ce))))) (q (q (q (q (w 0x29945a58b7d1186 0x20640b6846d08aa 0x7f40088023107a 0xc9c26f842b0032) (w 0x1b2a051c5f9160a 0x2e942a0856f0702 0x28c2338a110a2a 0x28e36085f9160a)) (q (w 0x2c2a0851502b1 0x4741d986ca823b 0xb40518a3508ce 0x28e36084db09be) (w 0x12416282f30dfd 0x1260ee810103a2 0xbcc17181111761 0x11b41d984388223))) (q (q (w 0x1af41fe84ed0146 0x57c45588670af6 0xb408881270282 0x1240fe8833107a) (w 0x643c484df09b6 0x36406982be805b 0xde427987ca8093 0x12420982a70c4a)) (q (w 0x103c21c85c08147 0x2c05185d3104e 0x2d1c42540498092 0x221427640a39032) (w 0x14242f540d39156 0x6c30340d98bb6 0x47600d86088223 0x1a0a08fc01b0649)))) (q (q (q (w 0x6c48041218036 0x4ae00d8684824b 0x17f20a0c01b0c7d 0x6c0d641458036) (w 0x53e00d8560829b 0x88a0a9c01b0515 0x6c0b141558036 0x4ee00d813a82af)) (q (w 0x214a009c01b0025 0xa9416785e101b2 0x269a00dc0230ff2 0x6c31780e914c2) (w 0x643a5878902e2 0x45440c842b01fa 0x6e01187f90c5e 0xb7a08ac0230405))) (q (q (w 0x1604031415982ee 0x4c60e8813080c7 0x3ca0adc1730ca5 0x16340bf40f382ea) (w 0x59e2c581da82c7 0x54a0b4c5870841 0x5ae44084ef0982 0x1cb444e858913a9)) (q (w 0x8c3fc87890756 0x5b62018019024e 0x19c4332853b0179 0xec2e8801917e2) (w 0x1fcc03e801282e3 0x4e38f87f70ef2 0x15d41bb83d302e2 0x11c2c48361079a)))))) (q (q (q (q (q (w 0x15c02e8127070a 0x8c169816d0956 0xec41a78409028e 0x13741a284030032) (w 0x15fc1f483cc80bb 0xe1426e805700ba 0x23cc1fa405d8812 0xe1426e84bb0812)) (q (w 0x1c7c1f2801280fb 0x1c56b80930052 0xe1402387f30b12 0x4e03e80230ff2) (w 0xbbc035835b0165 0xb4c0198695113a 0x4c0b28b0d0172 0x2c00287790fe6))) (q (q (w 0x12ec20484fb0046 0xffa009c38509ba 0x192c2348695113a 0x13740b282d305de) (w 0x2442014c00b000a 0xf1c4db8033838e 0x644bc8589066e 0x162023c0790136)) (q (w 0x24c0234059870a 0x4c014807d00b2 0x13741c284bb0812 0x4e26e85dd0046) (w 0x15c1c2858910c9 0x17447f84dd0026 0x4e1c284dd0026 0x12da014c46f16f9)))) (q (q (q (w 0x15440a58047813e 0x166009838509ba 0x2c26e804704a5 0x25fa005c013070a) (w 0x16dc0058057070a 0xc72005c0590026 0x48436a401387fa 0x6c3e540478a52)) (q (w 0x12643c4843f0b9e 0x1e240b980530bae 0xf9a029c0230ff2 0x51434f807b010a) (w 0x12fc26081570282 0x1764c787f680b3 0x12c2035cb910459 0x24d4101407b87b6))) (q (q (w 0xf74472865e80fb 0x2f0412740938efa 0x24bc12384610052 0x148c3c680230caa) (w 0x1e2432f8c7b0b9e 0x1df426d804f0bf2 0x244c12a878309be 0x173c11e40298d7a)) (q (w 0x136c26f804f013f 0x297c05b40298052 0x197c38a82790022 0x13b4277846d07ba) (w 0x1e0c26f877d0052 0x24c011863a8053 0x9543c184df0052 0x2c7c0f686008053))))) (q (q (q (q (w 0x1d4411782f50602 0x13c3c187810986 0xa626d802909be 0x173c23687c90f19) (w 0x1e043a884c30876 0x137c26d804f0f06 0x115c54340938602 0x137c02780bb1422)) (q (w 0x24e0498b1f09b6 0xdc26183030ea1 0x1e0c3c0867511be 0x24c0608789061a) (w 0xbf426f877d09b6 0xbf40718788806f 0x27a014c029006e 0x136c014804f0182))) (q (q (w 0x28d452f402989be 0x7cc0d0403785fe 0x146400b840c8127 0x297c22a8a350c52) (w 0x136c26f804f0bf2 0x135456d40178a56 0x302205bc1d9013f 0x5a446e40b983b2)) (q (w 0x8445c981328177 0x30614081d9040a 0x136c02780170225 0x86c04f401789be) (w 0x137c02781d9081a 0x86c05b409f89b6 0x8bc14040b789be 0x24c05d40e38412)))) (q (q (q (w 0x2dc071866915b6 0x44c01181d9013e 0x24e26f84db009e 0x27e16181430379) (w 0x206200bc0170125 0x24e12a825d009a 0x237c0b583d318a6 0x2054074803f139a)) (q (w 0x166403b81130f36 0x13d400887410fb2 0x204c26d804f087a 0x64014808309be) (w 0xfcc60440b7802e 0xb0c099c4570177 0x57430782388287 0x1f642cc8077016e))) (q (q (w 0x5c00c84db0052 0x5aa05bc4df1026 0x95c049860b07a6 0xc343cd881504b2) (w 0x219c33886bd1526 0x44c03b80b7116e 0xa426d804f0fb2 0x64409843d09ea)) (q (w 0x137c00b80110e82 0x641868076816f 0x52e26f8813002e 0x95412e80371031) (w 0x1de26f881300ee 0x5a611f81c70555 0x1dc0a5867110fe 0x1de05b80170032)))))))) (q (q (q (q (q (q (w 0x7840ee81d30079 0xf605b84df0556 0x440ca822f00d9 0x115c2f4406d802e) (w 0x1e740368bb112ca 0xaac0f081dd03a6 0x2c1c03c8023016e 0x5c00c84df00ee)) (q (w 0x136c0278113007a 0x4d40a2401789be 0x2e1414282e4807b 0x1dbc181830100db) (w 0x137c02785cf0196 0xfb4254407789b6 0x2dc1808304816f 0x173c42980d30606))) (q (q (w 0x32e26d84df009e 0xc0c05b83010b79 0x32c03b88ef0f46 0x13c08284ed0986) (w 0x16f2065c4db09be 0x12c5dc8b7d0692 0x82a026c04d0a56 0x57404580eb00b2)) (q (w 0x130c03b405982be 0x416045820a81a7 0x2e720a5c12f158e 0x49c3f485a3130a) (w 0xdb45ac89d7157a 0x173c206884f03ea 0x4e417687e882db 0x416082815e82e3)))) (q (q (q (w 0x334082817100d9 0x34c0a5876f02da 0xa402687b90e62 0x137c02785cf002e) (w 0x1b6011820309b6 0x63c076803f0d19 0xbb4022802d02c2 0x49c09c843f00be)) (q (w 0xa400b8027087a 0x13c2e788530f62 0x162066c4db09be 0x33463e405987b2) (w 0x1ec43968059019b 0x244c357870f00da 0x32c36486bd0c7a 0x137c02783d307b2))) (q (q (w 0x16600b802909b6 0xbb4022802d0145 0x49c09c843f00be 0x5c01484db09be) (w 0x5740478af0805b 0x13c4364863d1396 0x17c0168c7c80bf 0x5c01488530e5a)) (q (w 0x136c26f804f0b9e 0xb627886bd1226 0x1345158485050d 0x1ac29784e480db) (w 0xcbc1b3884f021e 0x1141dc83b7168e 0x17e403681710fd2 0xa409c8127002e))))) (q (q (q (q (w 0x2dc17985bc808b 0x114477871d05da 0x13c2e780290272 0x17c022c4db09be) (w 0x1af448980170052 0x9fc070406b89e2 0x2ee45be80b70ac6 0x4bc1a6876f0a56)) (q (w 0xa400b85cf00be 0x17e26d84df009e 0xda456880630031 0xd1c047872b016e) (w 0x52c563854316fa 0x1c4c026852b1772 0x17c47787170f46 0x18f4357802d00d6))) (q (q (w 0x16427886c90d7a 0xa426d84df009e 0x19dc1d0402d802e 0x17e06b83c880b3) (w 0x2aa016c02d002e 0x2a3a031c30f020e 0x564074806304b6 0x1b2424e86770c3a)) (q (w 0x1fc37e84f1122a 0x5c014802d07ba 0x282016c0230406 0x76412889e3114a) (w 0x95412d80e90032 0x17e431e810902de 0x294011820309be 0x18e014801700fe)))) (q (q (q (w 0x2ac053826100d1 0xccc31c80350c32 0x127430b8681149a 0x13bc0b5836f024a) (w 0x1b2408c83b90252 0xf7403f85e50d3a 0xa421e83dd00c6 0x11ec0118203002e)) (q (w 0xc2a01ac02d08fe 0x19dc31e81610216 0x14a40a789de80c7 0x19c4186826504c6) (w 0x1274369815f10ce 0x2d1c09484ef0282 0x1a7436486f3076e 0xf6c23f847b00c6))) (q (q (w 0xed40a7859480c7 0x1a62a3869d0de6 0x4d42cb863302b9 0x6bc01f811d0a52) (w 0x1b4c19980690356 0x55c0a981410d02 0xf6c23f847b0982 0x238c031808b010a)) (q (w 0x95413b406987b6 0x1e4047801900d2 0x1a62e785f900c6 0x4345bf8293019d) (w 0x7641288255061e 0x100431b88670ce2 0x6409d814502ba 0x130403c808f010a)))))) (q (q (q (q (w 0x1ae490847f02ae 0xccc03581370079 0xf623f81570d02 0x2dfc28182930b51) (w 0x8fc02a8019058e 0x645498a9a80d7 0xcc403582550cd2 0x2d1c00f849b093a)) (q (w 0x1a6433883b9076e 0x18e443386f50cb2 0x22c07681610c6a 0x80c2e785f9007a) (w 0x13c01480170046 0x48421e84db09be 0x47c37c81570cf2 0xb423d847f0982))) (q (q (w 0xc0c3e485bc803f 0x1ec43a987b9016e 0x11b42e784c3003e 0x8c101802d00d2) (w 0x137c0278029002e 0x1cb200fc43d09b6 0x18f401484db019a 0xf635e89130d92)) (q (w 0xf40228a5f0edd 0x11b42e781050296 0xb4034803508fe 0xa400b80230406) (w 0x10f426d84df009e 0x1abc48986c90c7a 0x7e00f84ef0d7a 0x7c3d88a5f0f71)))) (q (q (q (w 0xb4034846d0b9e 0xa400b80230406 0x10f426d84df009e 0x9c01f815c803f) (w 0x1cc40aa8076804f 0x137c02785cf009a 0xf6011820309b6 0x7e410682dd0fc9)) (q (w 0x1f2405a856d0aae 0xf4429884b1422 0x2d6425285a706ce 0x18d447689190946) (w 0x11b42e785f9004e 0xf540a983d3006a 0x80c034801f09c6 0x5c016843d0046))) (q (w 0x136c26f804f0052 0x95454d8510804f 0x19c418582c7061a 0x474045816110ce) (w 0x9c09b8135007e 0x48401480230406 0xf540a9847f08f6 0x9e0168017003e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4427691501835755520039),(1,9187541518080613662834),(3,524334),(4,98967590600839),(5,14698537099),(6,98967590600843),(7,98967590600851),(8,14966702233),(9,63774194625391914270318606),(11,122609975541792),(12,1425454),(13,1080982120619196528),(14,14497276111),(15,552186240973869602862063157273),(16,39881059109979086308279635356167577740),(17,193),(18,130857051758761),(19,552186240973869602858976149529),(20,122609975164958),(21,129207180558450),(22,552186240973869602862600028185),(23,708176663915698833779585720342),(24,64080706283422559432220811),(25,6161505280986202767374),(27,136905372655792),(29,14362820694),(32,136901748424839),(33,435805674616520401644369838214),(35,36271648855100501573304360),(36,131956093378672),(37,136905372598445),(38,1121528813333438672),(39,122610177917042),(41,594247792995533446190446354454),(42,19647110820264355939172366),(44,238051851247648),(45,616565171999766036633336799346),(46,8633941019883402027051),(47,8227756816964573061152),(48,32341164017159682113404954),(49,1338198536159003219052619829314122733402136590),(50,986406530055766216),(51,8228234247457905778832),(52,20370961516972622099125056136775144573852922929177),(54,1121528813333438609),(56,9150639005139001606187),(58,7564029863616033464461),(61,4503237213220652761497982344617998),(62,552179288026872631437245464590),(64,995415378846400626),(67,136905574195435),(70,136354073329754),(72,8670933598224585375858),(73,75263307044329737853214767),(74,1004398935513636999),(76,8228229759251239805071),(78,16174669938),(79,1004420926149075110),(84,9003029044096224927858),(86,75264487762128770334032072),(87,67103500542403732950974602),(88,128103306305670),(91,2039977),(92,102266662412403),(93,1121515066954662003),(94,777501306706075018728068546586),(95,1085490119501545617),(96,8228216233610494468264),(97,1121518917124735145),(99,120410953343123),(100,129207045898354),(104,8892389116998751461521),(106,16711803015),(108,136901144404082),(109,15168299143),(110,1728659),(111,32342123247850964247633934),(113,129207582974125),(114,1121528814138425517),(115,4868238865724435194929859432931359),(120,13429720619805338624043),(121,8670974130621433036914),(122,34155733468823776118824992),(124,14362820729),(127,136903694704809),(136,1823976541990764550),(137,136353267212366),(138,1826880),(139,616559730283776518244101374091),(141,74962256325243360109060303),(144,1824012830304206920),(149,1837523629186318408),(152,1121527714022908073),(153,75263860487243726192828531),(157,16617317561419300461217300369379508230),(158,1292595219824762912),(159,7464223873909382364845528995692578),(161,9187482969634243919987),(162,1751918947952836614),(164,1053962721878720659),(166,36573953939340721308172335),(167,4021867640762111950892),(168,10551803340134145040398),(169,15052993577442018426905),(170,5821299173575732107044830612529178),(171,14315123814493904920648),(173,29319661219454987001913369),(177,7637758287067730985106),(179,1117024664151253127),(180,11142954919635343237134),(194,1017933926738837618),(198,14508844018487257410519054),(200,12322785372643577421855),(201,7637758287066455728262),(207,132504641470609),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(216,579423041812259350695613128846),(220,14905419600110310195234),(230,67103500542408130997485714),(235,1053956124741853319),(240,14429937811),(242,15168225455),(247,16643940448),(254,1080977167783157775),(257,14966849600),(259,70730388533078430749868174),(265,136905238134898),(268,14362288161),(270,71939720181063231424790694),(272,16711958697),(274,842272097640358027),(276,7084234337974791905344),(278,8781708649256550039720),(281,8892375601248845799566),(282,136903963025522),(285,91281500304216125042147366),(288,371399845175636509957378228238),(292,117661637238919),(293,136905238446247),(311,136905372377202),(313,132506117857449),(315,130853696299150),(317,9150666048729750560883),(321,14362239006),(326,86441553765684210439553055),(327,16711876713),(331,579421832443623273013118107680),(332,1378164161628233746),(334,14429888659),(335,12148170866),(338,12550824050),(339,12013690994),(340,3407841001077535926276414782881841),(341,16711639206),(342,136355214287062),(343,12013895848),(345,8006805772276635861106),(346,14508844018487257410486286),(356,226503757791264),(358,124259511984242),(360,136352327729185),(361,12886179873),(368,279805884528870633537433624608),(370,132505111232681),(372,131953946067056),(379,131955220938833),(381,118211392725106),(386,1080962878159519856),(388,109411771653779054783848495),(392,927843781712404495),(398,27506087995559712257204238),(410,129758144053362),(418,120410953375858),(421,34155991763780352531103776),(423,122058340974670),(427,122607359090857),(434,136905640812658),(437,34155991687204313848209440),(440,119310837670039),(441,1117025213437550707),(453,34156139337725794375295008),(458,129758144315435),(460,12550733978),(464,175929444278304),(474,12322906976431257542726),(478,15772442738),(480,1080969475833340048),(484,12987016787981637378080),(485,1121495274805854322),(495,1117027411990839411),(507,279803768576604364068803043350),(508,594245071879327059109264850984),(517,8781492448984833523869),(518,15705333875),(520,120410818887794),(523,226506979156000),(527,71939277558301698171453579),(529,16644751475),(531,106113073422369),(537,117658214096924),(539,63171945428472179177283610),(540,1080982118203474032),(543,8855419042361449373723),(544,134705409581170),(545,94904624852840169098043423),(548,29319661219454985995280398),(551,579421832443217913857987264526),(552,1121526064285810802),(556,121510733283361),(557,4868288394206338693908301862920218),(558,8855365002463449587776),(564,12886147105),(571,136353804386393),(576,8855274878243026100282),(581,157787502420000),(585,1085498367852372082),(591,264946674421302465400494309390),(600,4503237213220062389126429973667854),(601,13577312604387119996975),(612,7674638247921580048399),(619,279803768576604373966018437152),(620,117660630016064),(627,8228180197664971964550),(629,117661569540174),(633,16712114290),(634,1004415972641783886),(636,134704335839346),(638,130855172710569),(653,986391134678147211),(658,124258908332146),(659,136904097587353),(662,14966735001),(666,3579078226246335963158),(669,136905037152370),(670,1433773),(675,238048629882912),(679,8634076146574324023435),(681,14362730611),(682,1053945128820097171),(690,9187564040476931309774),(699,113256140496911),(701,27808651527870649867649038),(711,14206428078128464511811598),(716,981897980947316763),(717,401454),(725,122060220809351),(727,136903292002418),(728,67103426741923787801411699),(730,136352327688256),(731,14362820723),(732,16711876722),(734,1121528810447405224),(735,986407080079966322),(737,4746633559130934304641483720458355),(738,1121516718302879858),(739,16711491698),(746,136903694655602),(748,8191345281052122964082),(751,1020099166546597742856454406176),(752,12550717554),(754,3579078221848289452046),(757,16712007794),(759,986406527370879090),(760,986406526230118514),(761,15772065906),(762,9187564047074134958194),(767,136904365744242),(769,8043744285425212391538),(770,12483633267),(773,15089887040847405711394),(778,12550733963),(783,14647165183078376472610),(784,118211460325578),(785,15571108015),(787,70730351792736862601855090),(788,127556637737075),(789,102815746965618),(791,12550586482),(792,981904029939548275),(798,3547423),(802,981883686357368922),(804,129758143275051),(808,3350823),(812,3481903),(814,14362239009),(815,1080977166776803358),(817,16644751456),(818,3383611),(819,8855491099955487432747),(820,1441967),(822,122607359090854),(825,136352327458849),(827,3547457),(829,1245217),(830,4169450606597081784352),(831,1121523862108176480),(836,12987503185538090393632),(837,136349643333656),(839,864771402066083873),(840,80273610948709),(844,3481935),(845,29319808824921777947009053),(848,8634058129426297249996),(858,14967038105),(863,16712081581),(864,1925342),(869,1080944184179867760),(883,2398328957001978265617),(884,136353804386328),(887,1116972981198831736),(888,16712106153),(891,16712007861),(898,130857051168839),(902,24181431311140196295327758),(903,3383659),(923,810742502202212376),(938,1974494),(939,9150666055327558607046),(954,11745443982),(970,837749804301860922),(971,864771402066083904),(972,118211392749710),(974,927821796849270862),(976,963869287847886934),(978,981864992377716826),(980,80273610948704),(985,1441205211435040793),(990,34156139369260888915304480),(996,16711876789),(997,136355549724784),(1073,14832836817),(1075,3383583),(1080,10551947470165694996502),(1084,837722313356206107),(1086,119311441690777),(1087,3383599),(1088,12986944725439260139551),(1095,136355548913776),(1101,14832853192),(1107,1117024664151253160),(1108,11806425149669892284448),(1109,8855419025868775497821),(1113,1458199),(1114,136352327458880),(1115,10551947470165694996494),(1125,2398342468351354470426),(1127,71939277589826895562850446),(1128,95662813470735),(1132,2398292919958622093326),(1134,124808999395466),(1135,3514721),(1141,34155991763778153507848224),(1142,3416379),(1147,194068164771872),(1153,136353804664890),(1154,16644751390),(1161,3383631),(1163,29319698112943135964528654),(1171,11342651527),(1174,1482918),(1179,32342123337929554871451679),(1181,981870487116439579),(1183,98967590600871),(1188,3481969),(1194,16712106089),(1196,2398292928205697581070),(1197,71939720181062681064751242),(1198,9187559541275551695048),(1210,1121530462466654360),(1211,463043377573595008880301309966),(1212,1080959577744744497),(1215,118211393175694),(1220,864793395117564060),(1222,11141300275),(1227,1000285777286411089550051131417),(1229,3579082729848245190688),(1232,11275575443),(1233,1818831),(1235,10551893420373096783894),(1237,86441406191725022686732313),(1247,70730351792736862400528588),(1253,29319698112917294823981070),(1257,118211594543254),(1262,29319698112917294823981078),(1272,8191340768109532520602),(1278,16711876821),(1283,111225344855148633803726895),(1286,16712106073),(1288,16711876777),(1300,74961592138866218084401350),(1306,136903762043084),(1313,122060287959175),(1327,16712081624),(1336,15772401839),(1338,3579078226248617820189),(1341,1022605575950266458566918889514),(1347,1384598),(1351,1228846),(1352,1121518367503212697),(1353,1441187618443493401),(1364,132506319511753),(1371,1585388571379564576),(1372,130857052070023),(1376,70427603630808318149271692),(1383,1950141105245118478),(1389,1433750),(1399,124259244040358),(1406,8855419053355559501905),(1411,113259361722383),(1413,86446239315251122252668960),(1414,12886081569),(1415,927843788289327131),(1416,1080966175620202523),(1419,927847080649941007),(1423,98967590600734),(1425,97868280176775),(1428,8781668110263102259334),(1431,36574175444396339576037408),(1435,1818670),(1440,1818799),(1442,12550733920),(1443,12322906976431257542670),(1445,129208187142310),(1454,9187460452737296728210),(1460,1482902),(1461,119311374590104),(1463,1171591),(1470,136904768397462),(1471,1458351),(1475,14362239072),(1480,124806650757288),(1486,842266600082219162),(1496,12550766742),(1497,8781668110263102283910),(1498,14429765767),(1500,1121528813333438615),(1501,1004423126850265222),(1507,927840490828922958),(1512,12081004712),(1517,98967590600800),(1521,136354072518746),(1522,225322920576877649162462814222),(1528,1441214007527989280),(1540,102266662338675),(1541,11143157505202449629224),(1546,16710967385),(1556,13577312602188029632529),(1561,117659019747414),(1568,9187582048275350749270),(1577,3357600187829731983391),(1585,1414189110826254383),(1591,1121517817948741785),(1610,29319845736439718850330655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9c3d8804d0f71 0xb4034801f07a6 0xa421e80230406 0x137c02785cf002e) (w 0x11fc0a7401f89b6 0xf242778a0708f6 0x9742a386c90de6 0x38c00c402787b6)) (q (w 0xb610f853f004e 0x165a01ac1d9013d 0x1a7437983b90e0a 0x64047825d0a8e) (w 0x17e4016840d006a 0x137c02781150052 0xb600b83db09b6 0x148c56d82e10031))) (q (q (w 0x1f2437b846d08ae 0x5c1ed802d0c8a 0x7c41b80b7022a 0x136c26f804f0b9e) (w 0x2df435f8644805b 0xb44198bb90a56 0x7c2e78837016e 0x7e26d84df009e)) (q (w 0x76456d82ab0265 0xb626d84df009e 0x3c00680090d21 0x115c5b4400f816e) (w 0x7c2e788490f92 0xd626d84df009e 0x1d9c02683d30bc9 0x11b43de830307f2)))) (q (q (q (w 0x140427f80170052 0x6dc0d981b50642 0x3c4178323063e 0x7c2e78849006a) (w 0xf626d84df009e 0xf6c2f283030ecd 0x23c01e8a5f108a 0x5c014802d0032)) (q (w 0x212401a800f105e 0x137c027801f0b9e 0xb4008400f89b6 0xc041818736803f) (w 0x1d141ed85e50e66 0x5c047800f09b6 0x1afc49f40358052 0x2ee429582c316fa))) (q (q (w 0x6405b80350e96 0xd6007801f005a 0xf63f881390fa9 0x13c01a86b50d15) (w 0x3e00784db09be 0x13c2e7802d1081 0x3c016c4db09be 0x8fc0e38142806b)) (q (w 0x2c2c31c86590aee 0xd400c85cf1082 0x137c02780170fbe 0x113a01fc00f09b6) (w 0xf4c05b867f01a2 0x20f4394804d0a56 0x210401f825d04b6 0xd400c85770b9e))))) (q (q (q (q (w 0x1f7c09c80230fe6 0x20b401484df009e 0x113a01ac4db001e 0x20f402680e507a6) (w 0x3045ed801904ba 0x8c3f98035016e 0x137c02785cf1082 0x6201fc00f09b6)) (q (w 0xdc060883d04ba 0x173c420803f0382 0xd426d84df009e 0xde00780230fe6) (w 0x96c41e806d0e51 0x3c01187f304ba 0x641ab840a807f 0xa449d85f9007e))) (q (q (w 0xd401b84db001e 0x2f6c1028b9c806f 0x13c01b81ee807f 0xde00784db09be) (w 0x8343d4840d1571 0x2dc5ed8b9d044a 0x25dc2e782a31082 0x1fcc26f804f0bf2)) (q (w 0xa449d82ed0046 0xd409384db001e 0x641ab803e808b 0x49c49d82ed008a) (w 0x3c01a802909b6 0x8fc00c403f806e 0x21041558669038e 0x57c31c86590b9e)))) (q (q (q (w 0x137c0278037007e 0x3c01a84db0052 0x23c13b8018806f 0xa42fc803700f2) (w 0x19640b44017802e 0x57c2e786391082 0x13c00c8577008a 0x136c007802909be)) (q (w 0xb400b8255006a 0x7c420400f801e 0x13c007867b0b9e 0x48a00bc4df09b6) (w 0x109c234401f8072 0x3e35a8017001e 0x2c3200bc37f13e1 0x59433d80fb003e))) (q (q (w 0x2dbc059401f8046 0x2c34169807302ca 0x8c586887d0072 0xa60118469003e) (w 0x21f41d488630bed 0x8c0148469003e 0x3ec0ea82c08053 0x11ac27c802308d2)) (q (w 0xf7c18180090686 0x3ec16980290572 0x11a400f8487091a 0x3200fc00f0046) (w 0xb4c54383030602 0x7c347846901fa 0xb4c54389a10046 0x36011846901fa)))))) (q (q (q (q (q (w 0x14ea00fc00f1521 0x15dc22740298ad6 0xd600788ce805b 0x13ca01bc24903ad) (w 0x3c3a184770ba6 0xe60078477141a 0x1e8401fc2f30075 0x11dc01c84750f92)) (q (w 0x11dc07f800f08da 0xe423a803b08da 0xe60078b87001e 0x3c23685b908ed) (w 0x3c21140398072 0x14d4074862e808b 0xe43bf82f50ec2 0x114007803b103e))) (q (q (w 0xaf415384e6809b 0x940e986690586 0xab418180db17a2 0x96180800f0bf2) (w 0x2b6c5bf82a70205 0x3c01280bd006e 0x4e431a876f11da 0x234481802f0a6a)) (q (w 0x8c01c800f0ba2 0x1340778045009e 0xde0078904804b 0x23429a82f50edd) (w 0xdc07780250ba2 0x960268039001e 0x24fc2b6820f0669 0x3c2f9809101e6)))) (q (q (q (w 0x59c00c4005800a 0xb3442986ef07ee 0x17e41de80050926 0x3bc3c684dd103a) (w 0x16007882b0f1a 0xb942b9892d17a1 0xf4c0e382550b3a 0x23c0ad858f056a)) (q (w 0x17e404e801900e2 0x3bc26e881d000a 0x3c41580390f1a 0x1402f8852800b) (w 0x137440e80450072 0xa945bf4005804a 0x23644cb87b2809b 0x1af427684c50242))) (q (q (w 0x219c1ea83d90ce2 0x6404789ab02b6 0x212417a876f009a 0x207401187fd0f72) (w 0x20ac3c680ef09ba 0x11401c8005001e 0x67c1964005804a 0x1f43928255017e)) (q (w 0x22cc00787ef0dce 0x6404784d70f96 0x1fbc01c841116fe 0x126427a877f0046) (w 0x3c01d82a509ba 0x8c3f782cf004a 0x1744022800f000a 0x3c3314005800a))))) (q (q (q (q (w 0x92002c005004b 0x160028115030e 0x1ba2012c1270731 0x30ca002c00f000a) (w 0x208429a8433016e 0x3c2e980050072 0xbcc6208086808b 0x3c26e80c30076)) (q (w 0xf6c01289dc80bf 0xe402f8025904e 0x203c00280c30076 0x17e007882109ba) (w 0x3c29585650bd9 0x17c206802509ba 0x14061803b0072 0x207c41084dd101e))) (q (q (w 0x9600785d3008a 0x3a401f8bb10075 0x9600785d3004a 0x16bc5b580dd16b9) (w 0xe6002800f0baa 0x13cc01fc9750469 0xe43018005001e 0x9401cc5c7001e)) (q (w 0xd8c1594045800a 0xf2c2ea86f716d6 0x30a02fc005001e 0x1a600284dd001e) (w 0x13cc034803f00bd 0x11401fc005001e 0x3c2704025804a 0x940078282808b)))) (q (q (q (w 0x17e29182e0804b 0xfe012803f0089 0x9426e80390009 0x160118469007e) (w 0x14008800f0aa5 0xe643c882c804b 0x2ca201fc605114d 0x3c2fc8009127e)) (q (w 0x76414f82bc8013 0x1a6c3b74045804a 0x174433187e9106e 0x89c0b140698076) (w 0x2dfc3348603054e 0x76402280690b8e 0x140088025001e 0x1ae012826e80d3))) (q (q (w 0x8ca036c0250139 0x12e025852b077e 0x1a60128069009d 0x72c62982550cd9) (w 0x1f6007890280ef 0x234181807717a1 0x440228115001e 0x81a03bc07d000a)) (q (w 0x2dfc56d86030326 0x1dc06a85c700b6 0x9400781d9008a 0x13c03480050022) (w 0x12c301405b804a 0x942e3800f00d6 0x264018895a8097 0x142410e83c10316))))))) (q (q (q (q (q (q (w 0x123c05485e70a0e 0x70c2ea83650be6 0x13c025800f0bf2 0xc60028011004a) (w 0xc601883030c05 0x16c00786730075 0x3c01882d28097 0x9402585c700b6)) (q (w 0x4201bc0370063 0x2c7a022c005008a 0x1400880450a7a 0x9401b85c70062) (w 0x9402640318046 0xc600280110062 0x229c5c8826b0cd9 0x2201bc1d900da))) (q (q (w 0xdc00840099722 0x114018800500ce 0x16e46378234806f 0x2401b8025000a) (w 0xde01884dd008a 0x9c404a80910439 0x3c2fc81bf039e 0x13740028011004a)) (q (w 0x1403380370062 0x11618080378062 0xc426e83030011 0x17da004c037008a) (w 0x2eec193857909a6 0x19a4048844109fa 0x249c1398bb30a5a 0xc426e80250bf2)))) (q (q (q (w 0x440e781bf001e 0x260048037000a 0x69429284ad0c55 0x18ba007c0250352) (w 0x146c591800f01ee 0x140088025054a 0x112c48b40058062 0x14004400f888a)) (q (w 0x1fa2004c755000b 0x6c43ba40118b9e 0x75c0f281a90136 0x4c5144025800a) (w 0xc9c195836700f2 0xcf43508621079e 0xbec0124013800a 0x342114025867a))) (q (q (w 0x10340028a708063 0x4f44474037807e 0x44c01b8019051a 0xde004801117c6) (w 0x1e644bf838711b9 0x1e424588b6808b 0x20dc13d840d008a 0x242e78423111e)) (q (w 0x16d40188011006e 0x11649b8a8e806f 0x3a4025c0c91096 0xdc3a582cf00a6) (w 0x1f2c41e88330fca 0x12a026c00910a6 0x20643e5804d01fa 0xdc00488330fca))))) (q (q (q (q (w 0x1360028b408097 0xf6c597804f8032 0x14e3ec87e90fbe 0x2a3a02dc48b10e1) (w 0x32401d800f011e 0x16c0748045109e 0x3e40e884107b6 0xf6c597859b0bbd)) (q (w 0x1d1a02dc87110ce 0x20ec16780c901fa 0x13400c89371152 0x21c4433867100b6) (w 0x14c00785d10076 0xf6c5978a8e80b7 0x19c022883a80cf 0xec02d80e90192))) (q (q (w 0x116029800f0ba2 0x16e0dc84bf0241 0x31414c81110cc1 0x9740418443029a) (w 0x32440b8adb0032 0x22dc438801501d2 0x1e6c20b88670cca 0x3c2e8803b008a)) (q (w 0x14360400f80a6 0x2bf45978b36802b 0x140078837105a 0x3e02580370012) (w 0x277403c80e90069 0x4c00c83d301be 0x1d5c1de884b004a 0x20f400e833d08da)))) (q (q (q (w 0x16243f2843f0f96 0x1c7404b8794806b 0xf4c1f283cf083e 0xef40128019165e) (w 0x7419e82fb0eae 0x16243f487df1206 0x46c00e4045800a 0x14e12e88ca8097)) (q (w 0x3a456d801900e2 0x4e4420848b005e 0xdc0078035008a 0x20ea017c0150012) (w 0xf4c12e8b2f00c2 0xec01280130032 0x4e400a802f0ba2 0xdc0048035008a))) (q (q (w 0x1e92009c00f0b12 0x107c1e78727012e 0x6459783d307ca 0xef4012882d000a) (w 0x7419e82fb0eae 0x4c41b8833011a 0x3c2c480370012 0x4e2c4804a801f)) (q (w 0x1fcc1e480fd0451 0x219c01d86bd0192 0x24dc14685d10fee 0x1fb43ea87f1000e) (w 0x3c3fc87fd006e 0x10dc3f940258012 0x37c03c8799079e 0x4c23683bd0fee)))))) (q (q (q (q (q (w 0x1c2c4801d067a 0x1fc401b80f9000a 0x3c3fe87d5007a 0x198a007c0250012) (w 0x3c009c179001a 0x960068218803b 0x3e007801d0ffa 0x234200ec0050bf5)) (q (w 0x4b40aa815103ca 0x1ee4420876f0672 0x173c21181131092 0x5420680111136) (w 0x3c269800f097a 0x108a008c00f08b2 0xcb2017c00f080a 0x26fc01785c31552))) (q (q (w 0x54206800f06e6 0x192008c011000a 0x140a384b5002e 0xbe22f82c2802f) (w 0x1c4047825d12b1 0xd600c881d10a6 0x54206803f0b9e 0x462da80310022)) (q (w 0x36c37780c70845 0x54007800b081a 0x2bbc06381a28063 0xc201bc0db0016) (w 0xd2008c0110b9e 0x5416880091682 0x23744e94031800a 0x2e0058345006e)))) (q (q (q (w 0xc401ac0051345 0x1dd42f7895a8063 0xc4400c858b03b2 0x1f641a284b100f2) (w 0x1f941ed8903000a 0x543ec87df0012 0x55201bc00f0022 0x2c440e68151097a)) (q (w 0x1ec442280490ed6 0x1404784b107b6 0x20640ff8052807f 0xfe01f8817161e) (w 0x153c0d381a90309 0x141a284d30bb2 0x141a285ab007e 0x3c026801901f2))) (q (q (w 0xdc0188011002a 0x49c2f8403f8012 0xad40c6866301d2 0x13c2bb81ff04ba) (w 0x2401f883b107a 0x4400a800f006e 0x2c07c40138026 0x3c00880130017)) (q (w 0xd1401d40138062 0x2422e88b50962 0x1fb43f9800f0022 0x140098007162e) (w 0x2c00987fd004a 0x4c3fe800f0022 0x3e260812a8017 0x1409384b70079))))) (q (q (q (q (w 0x4e002807a8023 0x142d8850f1811 0x2c2f487c90b92 0x2c2f685d30076) (w 0x23ac21f89ca804b 0x151c3798c288063 0xc44098729107a 0xbdc00c8979160e)) (q (w 0x11b400485231682 0x23da018c005004a 0xa5c311888112f2 0x11b40188015081a) (w 0x9600482f7004a 0x15ea018c7c90171 0x79c2d383f9097e 0x2a4c185830d05b2))) (q (q (w 0x18d443388ed0ce2 0xf541ec828d043e 0x1f94182874b03fa 0xde57e843f1032) (w 0xc7447685a70885 0x7f4146836d0c6a 0xfe40c87e51096 0x1f642cc8061102d)) (q (w 0x5400c83db04ba 0x5401f800b0062 0x2457e80310032 0x1b8c07840318016) (w 0xb1c2c980458c3e 0x151c02a86f30596 0x642bb825d031a 0x2f6c3a3821f0172)))) (q (q (q (w 0x14cc29187c9003e 0xe441c87a70fbe 0x204c41e83d7107a 0x16dc004800b0062) (w 0x1af455b85f68063 0x57c01f88670ad6 0xf6c047843f065a 0x13240c6404995fa)) (q (w 0x205c2d581ff0162 0x2f1c14e86c10c62 0x1d7c18180730512 0x16640498a3514ea) (w 0xf4c57e80490fb2 0x178c23685330a62 0x13400c848d090a 0x4fa024c0050016))) (q (q (w 0x7ec16582c7008a 0x18e40c680551292 0x1d1c45b83d704ba 0x204c4168039107a) (w 0x15dc3ef87a71072 0x13400c8049008b 0x123401280090bae 0x962db80310016)) (q (w 0x4ec0a2815709d9 0x219c46f887101d6 0x19c433a80830112 0x1e6c2cc874100aa) (w 0x97445488150fb2 0x17b2018c3db07c6 0xb62024c00b004a 0x2d2c4768371131a)))))))) (q (q (q (q (q (q (w 0xfc14681d30c6a 0x10fc40c87e5006e 0xde57e800b0dee 0x232c4cd81fb00b5) (w 0x1d0401882cb058e 0x20543ec879b0b32 0xf6c1f083e304ba 0x1142368afd006e)) (q (w 0x242eb804d0032 0x2c024848d004a 0x18c07a40258b6e 0x23c3f087e50e76) (w 0xcbc4fe85b08063 0xa3431c86990772 0x23c00f85d70062 0x7fc15a4031800a))) (q (q (w 0xdac12e80270216 0x1d14419821f05c2 0x23c01887dd0c8a 0x9e00f87c91422) (w 0xb1c1a5860b001d 0x87c23f847b0596 0x2f1c170836b04ba 0x205440c879b0e82)) (q (w 0x1f2450880271022 0x2f92007c28f003e 0x9742b68367072a 0x20f45ed802d0e1a) (w 0x1f7c409882d0072 0x2e400c800f0aee 0x272a007ca110f92 0x19dc5f8843f03fa)))) (q (q (q (w 0x7e23688810d92 0x9745f2856b0c91 0x15dc51a802d0e1a 0x204c4168039107a) (w 0x13400c801f0fbe 0x2401285b7001e 0x12043ec400f8016 0x24dc014884a804b)) (q (w 0x2d042dc8019146a 0x9e00288190102 0x8d418085c70795 0xec64a84bd1156) (w 0x255433e4027804e 0xc5a0855b0032 0xf2a001c00509e6 0x8d43af80298602))) (q (q (w 0xec64a84bd0986 0x9401383db0006 0xe27986f115fa 0x20b441e813d0519) (w 0x16e2013c7df1026 0x640138003003e 0x2c004800f009a 0x17d437885bc8007)) (q (w 0x3e137857d09e6 0x1bcc4408c150b2d 0x6412e85470d92 0x1f9400580051682) (w 0x2b0200fc009004a 0x5c0378255032a 0xb0c0748439056a 0xf6c333801d0a1a))))) (q (q (q (q (w 0x23c29383d305ee 0x226c4ae8b410032 0x96002800b0a62 0x15c028804308b5) (w 0x5c25b8b11032a 0x1433386cb06fe 0xb0c22980ba804f 0x94258801d0a1a)) (q (w 0xc5a08019011e 0x140058009002a 0xc0c0ca8020804b 0x17b2010c95d00ea) (w 0x84182402d8912 0x861e982f707b6 0x2c4401381010481 0x199c18283031312))) (q (q (w 0x257437b82210032 0x2c5a0802d1136 0x145c0174027800a 0xbc019851c805f) (w 0x103c013825d003a 0xb444d80210962 0x103411080250dee 0x64293808f002a)) (q (w 0x7c00580031682 0x862db80050012 0x199453d85a518c5 0x206444d83a10ce2) (w 0x96002881703fe 0x94013c5310059 0x540028b410032 0x2c00480210b6e)))) (q (q (q (w 0x16e200fc01f0006 0x16e2010c00b0b8a 0x17fc116837d0056 0x962c183bd0442) (w 0x39c1608057022d 0xc0406c84b7015e 0xf2c14482af0746 0x8d44ae80f5092a)) (q (w 0x94228889b0c4e 0x16e423684f30de2 0x14005804d0032 0x9429885ea804b) (w 0x84005800f0016 0x266a010c003003e 0x148c33e4025897a 0x14ec5e3855b0dee))) (q (q (w 0x6412e8025046a 0x16e4378804d08da 0x84007881909e6 0xe001800b003e) (w 0x5441d81ff12b1 0x2d0400c857704ba 0x1f7c0048005107a 0x3432e40038006)) (q (w 0x661978628801f 0x290a00fc005096d 0x141a74021800a 0x160028526804b) (w 0x522015c2370aa9 0xc3bb402d846e 0x62017c0230faa 0xca40564019838e)))))) (q (q (q (q (q (w 0x237c344853a8063 0x2fc41c586750ab6 0x1de43c187890efa 0xc619580308067) (w 0x241201bc02300b9 0xc0c014400d801a 0xee2014c4f30de2 0x4a00cc23f0032)) (q (w 0x15c1544039868a 0x4400f818d08b6 0x1e5c00b837f032a 0x1fe4009840f006e) (w 0xd43f687f3162e 0x54018832d1136 0x4601187790016 0x44009c1dd1769))) (q (q (w 0x136401380050442 0x8c3bc800b000e 0x1fc2008c015081a 0xd43f6803d093e) (w 0x2c5c00880178046 0x1fcc3fb845d000e 0xd400a80230ef2 0xdac1658c0a800f)) (q (w 0x11fc0a980010ca2 0x3d4000c25d08f6 0x2cbc44d895d0722 0x402f401187b6) (w 0xc24197855d0a3a 0x71c0088781076a 0x244c38787350476 0xb24002802710fe)))) (q (q (q (w 0x2cbc12e878d0506 0x1e1c1ed804f03fe 0x1e143be87890f06 0x103401780070006) (w 0x601a80150046 0x112400b80390075 0x1fcc3fb845d162e 0x8c00187f90fda)) (q (w 0x13c0008035002a 0x2cbc019878c8007 0x1df43c4878307b6 0x402780030ef2) (w 0x34000c0350046 0x2001c0230016 0xc1698029001e 0x600480230002))) (q (q (w 0xa94000400385ea 0x1e1798000800b 0x2005c5e10001 0x1854000400d968a) (w 0x5e0f080008023 0x200fc02b0001 0x4c40004025804a 0xa61558000804f)) (q (w 0x2015c62f0001 0x104000402d805a 0xc61748000805f 0x62000c01b0001) (w 0x19c4291887f1226 0x6612e88a906d6 0xb400880210f2d 0x2d1c1e487f108da))))) (q (q (q (q (w 0x8c3fb869d0d92 0x4400987968037 0x18f40af8127003e 0x16d2009c0230036) (w 0x117426c8013016e 0x8c3f68b170fe6 0x11b412580288027 0x1b24006801b8792)) (q (w 0x3600e840d004e 0x18f456780e9134d 0x13c12e808f001a 0x1e74003802e801b) (w 0x103401380170022 0x13c009800d003a 0x23dc00d400d802a 0x13ac12e85d31042))) (q (q (w 0x54009801d001a 0xd44023400d809e 0x165c212855d03d2 0x6427884ef0966) (w 0x151c1ed86c90de6 0x173c42788491082 0x34089825d011e 0x3600a804f0026)) (q (w 0x103400e80270061 0x34447800d002a 0x1f240038b1e801b 0x16436483c908da) (w 0x2dc3c480230ef2 0x1e0c32f8b2f0f1a 0x1e2401187790efa 0xd4004804f001a)))) (q (q (q (w 0x3a40154007801e 0x1c012804f134e 0x11b42df87f0801b 0x6442788b47065e) (w 0x1172007c007009e 0x13c047800f0012 0x18e434c8007004a 0x3e00688670d7a)) (q (w 0x97411f81c70015 0x2005c007009e 0x72000c0070012 0x1f2a002c0050426) (w 0x196400540118012 0x13c006808f0c72 0x12005c007004a 0x3c3f74005800e))) (q (q (w 0x1fcc3fe87f70ba2 0x1400380250762 0x2c0008010801b 0x600a8005001a) (w 0x243c4865f165d 0x1c01283b10f1a 0x1de43c18005009e 0xc16940018002)) (w 0x230002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h79 h91 h92 h94 h95 h97 h112 h114 h115 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4081,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1043,Z2083,Z3319⟩,⟨Z310,Z1225,Z2242,Z3637⟩,⟨(R u91 Z558 91),(R u126 (R u94 Z1545 94) 126),(R u34 (R u18 Z2560 18) 34),Z3856⟩,⟨Z792,Z1888,(R u127 Z2841 127),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4115 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1083 18),(R u34 Z2122 34),Z3417⟩,⟨(R Z348 u79 79),Z1268,(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨(R Z615 u92 92),(R u34 Z1724 34),(R (R u115 Z2646 115) u123 123),Z3904⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z2912,Z3996⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4139 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R u59 Z2178 59),Z3489⟩,⟨(R u1 Z415 1),(R (R (R u91 Z1391 91) u92 92) u123 123),Z2331,Z3760⟩,⟨Z650,(R u115 Z1791 115),Z2706,Z3928⟩,⟨(R u82 Z907 82),Z1995,Z2994,Z4020⟩⟩,⟨⟨(R u65 Z239 65),Z1196,Z2214,Z3560⟩,⟨Z486,(R u94 Z1479 94),(R (R Z2430 u79 79) u112 112),Z3809⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1838 98),(R Z2778 u62 62),Z3950⟩,⟨(R u18 Z971 18),Z2025,(R Z3097 u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1053,Z2096,Z3327⟩,⟨Z317,Z1230,Z2257,Z3644⟩,⟨Z574,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u115 Z2624 115),Z3866⟩,⟨Z797,Z1898,(R u127 (R u115 Z2849 115) 127),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u34 Z2135 34),Z3434⟩,⟨Z377,Z1280,Z2303,Z3724⟩,⟨Z619,(R u98 Z1736 98),(R Z2671 u51 51),(R Z3909 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),(R Z2937 u61 61),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4149,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,(R u59 Z2186 59),Z3496⟩,⟨(R u1 Z423 1),Z1407,(R Z2354 u62 62),Z3764⟩,⟨Z663,(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨(R (R Z941 u27 27) u51 51),Z2006,(R u126 Z3003 126),(R Z4025 u112 112)⟩⟩,⟨⟨(R Z272 u2 2),Z1210,(R Z2221 u123 123),Z3594⟩,⟨Z512,(R u94 Z1529 94),Z2453,Z3823⟩,⟨Z779,Z1854,Z2783,Z3956⟩,⟨(R u18 Z985 18),Z2040,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4104,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1063,Z2106,Z3339⟩,⟨Z329,Z1234,Z2269,Z3663⟩,⟨Z588,(R u94 Z1646 94),(R u115 Z2632 115),Z3895⟩,⟨Z820,Z1905,(R (R Z2880 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),(R u98 Z2152 98),Z3458⟩,⟨Z400,(R u18 Z1302 18),(R Z2323 u125 125),Z3735⟩,⟨Z624,(R Z1769 u51 51),(R u115 Z2681 115),Z3916⟩,⟨(R u18 Z891 18),Z1958,Z2958,Z4009⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4162,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1180 u95 95),Z2198,Z3506⟩,⟨(R u65 Z440 65),(R Z1418 u27 27),Z2364,Z3793⟩,⟨(R Z670 u79 79),(R u34 Z1813 34),Z2745,(R Z3940 u79 79)⟩,⟨(R u91 Z951 91),Z2010,(R u63 (R u59 Z3024 59) 63),Z4031⟩⟩,⟨⟨Z282,Z1214,Z2228,Z3614⟩,⟨Z525,(R u94 Z1534 94),(R (R Z2460 u47 47) u64 64),Z3831⟩,⟨Z783,Z1868,(R u126 Z2793 126),(R Z3961 u79 79)⟩,⟨(R u82 Z1000 82),Z2047,(R u126 (R u94 Z3221 94) 126),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4110,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,(R Z2115 u97 97),Z3395⟩,⟨Z336,(R Z1259 u27 27),Z2276,Z3684⟩,⟨Z600,(R u34 (R u1 Z1668 1) 34),(R (R u115 Z2641 115) u123 123),Z3899⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1918 34),(R Z2906 u128 128),Z3991⟩⟩,⟨⟨⟨Z172,(R Z4133 u112 112),Z172,Z172⟩,Z1132,(R u98 Z2160 98),Z3464⟩,⟨Z404,(R u94 (R u82 Z1332 82) 94),(R Z2327 u125 125),Z3745⟩,⟨Z634,(R u115 Z1780 115),Z2691,Z3922⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1983 u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z4013⟩⟩,⟨⟨(R u65 Z232 65),Z1187,Z2205,Z3540⟩,⟨(R u65 Z449 65),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2377 u112 112),Z3801⟩,⟨(R Z695 u30 30),(R u98 Z1828 98),(R Z2752 u125 125),Z3945⟩,⟨(R u115 (R u91 Z961 91) 115),Z2016,(R u59 Z3079 59),Z4053⟩⟩,⟨⟨Z300,Z1218,Z2235,Z3620⟩,⟨(R u91 Z546 91),(R u126 (R u94 Z1539 94) 126),(R u115 Z2525 115),Z3847⟩,⟨Z787,Z1881,(R Z2802 u114 114),(R Z3966 u79 79)⟩,⟨Z1023,(R Z2059 u112 112),(R u127 Z3260 127),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4083,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,Z2088,Z3321⟩,⟨Z314,Z1226,Z2247,Z3639⟩,⟨(R Z560 u79 79),(R u126 (R u94 Z1546 94) 126),(R u34 (R u18 Z2561 18) 34),Z3857⟩,⟨Z793,Z1892,(R u127 (R u115 Z2843 115) 127),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1088 18),(R u34 Z2125 34),Z3422⟩,⟨(R Z352 u79 79),(R u91 Z1273 91),(R (R Z2299 u47 47) u61 61),Z3703⟩,⟨(R Z616 u92 92),(R u34 Z1726 34),Z2647,Z3906⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),(R u59 Z2926 59),Z3997⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4143,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1156,Z2179,Z3491⟩,⟨(R u1 Z417 1),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2333,Z3761⟩,⟨Z651,(R u115 Z1792 115),Z2710,Z3929⟩,⟨(R u82 Z910 82),Z1997,Z2995,Z4022⟩⟩,⟨⟨Z244,Z1197,(R Z2217 u123 123),Z3582⟩,⟨Z497,(R (R Z1499 u95 95) u125 125),Z2446,Z3813⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1839 98),(R Z2779 u62 62),Z3951⟩,⟨(R u18 Z973 18),Z2028,Z3111,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4097,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,Z2100,Z3328⟩,⟨Z318,Z1231,Z2258,Z3649⟩,⟨Z575,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u115 Z2626 115),Z3868⟩,⟨Z814,(R Z1900 u97 97),(R u127 (R u115 Z2850 115) 127),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),(R u98 Z2145 98),Z3446⟩,⟨Z378,Z1286,Z2309,Z3725⟩,⟨Z620,(R u98 Z1739 98),(R u115 Z2678 115),Z3913⟩,⟨(R u18 Z886 18),(R u98 Z1948 98),Z2946,Z4003⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4158,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1176 u95 95),(R u59 Z2190 59),Z3498⟩,⟨(R u1 Z424 1),Z1411,(R u126 Z2361 126),Z3765⟩,⟨Z664,(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3936⟩,⟨(R u91 Z948 91),Z2007,(R u126 Z3004 126),Z4026⟩⟩,⟨⟨Z275,Z1211,(R Z2222 u123 123),Z3595⟩,⟨Z513,(R u126 (R u94 Z1530 94) 126),(R (R Z2456 u47 47) u64 64),Z3826⟩,⟨Z780,Z1855,(R u126 Z2787 126),Z3957⟩,⟨(R u18 Z986 18),Z2041,(R (R Z3121 u92 92) u123 123),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4105 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1064,Z2109,Z3352⟩,⟨Z330,Z1235,(R Z2270 u112 112),Z3665⟩,⟨Z595,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u115 Z2633 115),Z3896⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1906 34),(R (R Z2881 u55 55) u64 64),Z3985⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,(R u94 (R u82 Z1119 82) 94),(R u98 Z2154 98),Z3460⟩,⟨Z401,(R u94 (R u82 Z1319 82) 94),Z2324,Z3738⟩,⟨Z628,(R Z1770 u51 51),(R u115 Z2682 115),Z3918⟩,⟨(R u18 Z893 18),Z1962,(R (R Z2959 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1181 u95 95),Z2200,Z3524⟩,⟨(R u65 Z443 65),Z1447,(R u126 Z2365 126),Z3794⟩,⟨Z671,(R u34 Z1814 34),(R Z2747 u125 125),Z3941⟩,⟨(R u115 (R u91 Z952 91) 115),Z2011,(R u63 (R u59 Z3030 59) 63),Z4032⟩⟩,⟨⟨Z288,Z1215,Z2229,Z3617⟩,⟨Z530,(R u126 (R u94 Z1535 94) 126),Z2488,Z3832⟩,⟨Z784,Z1874,(R u126 Z2794 126),(R Z3962 u79 79)⟩,⟨(R u82 Z1009 82),Z2053,(R u126 (R u94 Z3222 94) 126),(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4111,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1072,(R Z2116 u97 97),Z3397⟩,⟨Z342,(R u91 Z1262 91),Z2281,Z3686⟩,⟨(R Z612 u92 92),(R u34 (R u1 Z1669 1) 34),(R (R u115 Z2642 115) u123 123),Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R Z2907 u128 128),Z3993⟩⟩,⟨⟨⟨Z173,(R Z4136 u112 112),Z173,Z173⟩,(R (R Z1151 u31 31) u55 55),Z2166,Z3465⟩,⟨Z405,(R u91 Z1381 91),(R Z2328 u125 125),Z3756⟩,⟨Z637,(R u115 Z1782 115),Z2693,Z3924⟩,⟨(R u82 Z901 82),(R (R Z1984 u47 47) u55 55),Z2965,Z4014⟩⟩,⟨⟨(R u65 Z233 65),Z1190,Z2207,Z3542⟩,⟨(R u65 Z450 65),(R (R (R Z1471 u30 30) u31 31) u61 61),(R u127 Z2420 127),Z3803⟩,⟨Z719,(R u98 Z1829 98),Z2753,Z3946⟩,⟨(R u115 Z962 115),Z2019,(R u59 Z3080 59),Z4054⟩⟩,⟨⟨Z302,Z1222,Z2236,Z3632⟩,⟨Z547,(R u94 Z1540 94),(R (R Z2539 u97 97) u114 114),Z3850⟩,⟨Z789,Z1882,(R u127 Z2834 127),(R Z3967 u79 79)⟩,⟨Z1025,(R Z2063 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4085 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1051,Z2091,Z3323⟩,⟨Z315,Z1227,Z2252,Z3641⟩,⟨Z565,(R u94 Z1547 94),(R u115 Z2621 115),Z3860⟩,⟨Z795,Z1893,(R u127 Z2846 127),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4119,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),(R u34 Z2128 34),Z3424⟩,⟨Z353,(R u91 Z1274 91),(R (R Z2300 u47 47) u61 61),Z3706⟩,⟨(R Z617 u92 92),(R u34 (R Z1729 u2 2) 34),Z2664,Z3907⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1938 98),(R u59 Z2927 59),Z3998⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4145,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1158,(R u59 Z2180 59),Z3493⟩,⟨(R u1 Z420 1),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2342,Z3762⟩,⟨Z652,(R Z1794 u97 97),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2002,(R u126 Z2997 126),Z4023⟩⟩,⟨⟨Z247,Z1200,(R Z2219 u123 123),Z3589⟩,⟨Z498,(R u94 Z1527 94),Z2448,Z3816⟩,⟨Z777,(R u98 Z1841 98),(R u126 Z2781 126),(R Z3952 u112 112)⟩,⟨(R u18 Z974 18),Z2031,(R (R Z3118 u123 123) u128 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4099,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,Z2102,Z3335⟩,⟨Z319,Z1232,Z2259,Z3651⟩,⟨Z581,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u115 Z2627 115),Z3875⟩,⟨Z815,(R Z1901 u97 97),(R u127 Z2852 127),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4124 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),(R u98 Z2148 98),Z3452⟩,⟨Z398,Z1288,Z2315,Z3729⟩,⟨Z621,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u115 Z2679 115),Z3914⟩,⟨(R u18 Z887 18),(R u98 Z1950 98),Z2947,Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4159,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1177 u95 95),(R Z2192 u47 47),Z3500⟩,⟨(R u1 Z426 1),Z1412,Z2362,Z3773⟩,⟨(R Z665 u79 79),(R u34 Z1810 34),Z2729,Z3937⟩,⟨Z949,Z2008,(R Z3015 u114 114),Z4029⟩⟩,⟨⟨Z276,Z1212,Z2223,Z3596⟩,⟨Z517,(R u94 Z1532 94),(R (R Z2458 u47 47) u64 64),Z3829⟩,⟨Z781,Z1866,(R u126 Z2788 126),Z3958⟩,⟨(R u82 Z997 82),Z2043,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4106,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,(R Z2112 u97 97),Z3378⟩,⟨Z332,Z1242,(R Z2271 u112 112),Z3680⟩,⟨Z596,(R u34 (R u1 Z1663 1) 34),(R u115 Z2636 115),(R Z3897 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1910 34),(R (R Z2883 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨Z146,Z4130,Z146,Z146⟩,(R u94 (R u82 Z1120 82) 94),(R u98 Z2157 98),Z3462⟩,⟨Z402,(R u82 Z1322 82),(R Z2325 u125 125),Z3739⟩,⟨Z631,Z1777,(R u115 Z2683 115),(R Z3919 u79 79)⟩,⟨(R u18 Z896 18),(R (R Z1979 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4165,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1182,Z2201,Z3536⟩,⟨(R u65 Z446 65),(R (R Z1468 u30 30) u31 31),(R u126 Z2374 126),Z3799⟩,⟨Z680,(R u98 Z1826 98),(R Z2748 u125 125),Z3942⟩,⟨(R u115 Z953 115),Z2013,(R u59 (R (R Z3042 u27 27) u51 51) 59),Z4050⟩⟩,⟨⟨Z289,Z1216,Z2230,Z3618⟩,⟨(R Z536 u27 27),(R u126 (R u94 Z1536 94) 126),(R Z2511 u51 51),Z3835⟩,⟨Z785,Z1875,Z2795,(R Z3963 u79 79)⟩,⟨(R u82 Z1012 82),Z2056,(R u126 (R u94 Z3223 94) 126),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4112,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1074,Z2117,Z3399⟩,⟨Z345,(R u91 Z1264 91),Z2285,Z3688⟩,⟨Z613,(R u34 Z1720 34),(R (R u115 Z2644 115) u123 123),Z3902⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1923 34),(R Z2909 u128 128),Z3994⟩⟩,⟨⟨⟨Z184,(R Z4137 u112 112),Z184,Z184⟩,(R (R Z1153 u31 31) u55 55),Z2170,Z3467⟩,⟨Z406,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2329,Z3758⟩,⟨Z638,(R u115 Z1789 115),(R Z2699 u114 114),Z3925⟩,⟨(R u82 Z902 82),Z1989,(R Z2991 u62 62),Z4018⟩⟩,⟨⟨(R u65 Z237 65),Z1191,Z2209,Z3543⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),(R u127 Z2422 127),Z3806⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1836 98),Z2756,Z3947⟩,⟨(R u115 (R u91 Z963 91) 115),Z2020,(R u59 Z3081 59),Z4055⟩⟩,⟨⟨Z308,Z1223,Z2240,Z3633⟩,⟨(R u91 Z548 91),(R u126 (R u94 Z1541 94) 126),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z790,Z1886,(R u127 (R u115 Z2837 115) 127),(R Z3969 u79 79)⟩,⟨Z1037,Z2064,Z3317,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1052,Z2093,Z3325⟩,⟨Z316,Z1228,Z2253,Z3642⟩,⟨Z573,Z1606,(R u115 Z2623 115),Z3861⟩,⟨Z796,Z1894,(R u127 Z2847 127),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4120,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),(R u34 Z2132 34),Z3427⟩,⟨Z375,(R u91 Z1277 91),(R (R Z2302 u47 47) u61 61),Z3719⟩,⟨Z618,(R u98 Z1735 98),Z2665,Z3908⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),(R u59 Z2928 59),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z194,Z4147,Z194,Z194⟩,Z1161,(R u59 Z2184 59),Z3495⟩,⟨(R u1 Z421 1),Z1406,Z2344,Z3763⟩,⟨Z653,Z1799,(R (R Z2722 u55 55) u61 61),(R Z3931 u112 112)⟩,⟨Z917,Z2005,(R u126 Z2998 126),Z4024⟩⟩,⟨⟨(R Z270 u2 2),Z1202,(R Z2220 u123 123),Z3591⟩,⟨(R Z510 u66 66),(R u94 Z1528 94),Z2450,Z3817⟩,⟨Z778,Z1852,Z2782,Z3953⟩,⟨(R u18 Z981 18),Z2034,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4103,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1059,Z2103,Z3337⟩,⟨Z320,Z1233,Z2265,Z3661⟩,⟨Z585,(R (R Z1631 u31 31) u64 64),(R u115 Z2630 115),Z3881⟩,⟨Z817,(R Z1903 u97 97),Z2859,Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2151 98),Z3456⟩,⟨Z399,(R u18 Z1290 18),Z2320,Z3733⟩,⟨Z622,Z1746,(R u115 Z2680 115),Z3915⟩,⟨(R u18 Z890 18),Z1955,Z2948,Z4008⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4160,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1179 u95 95),Z2197,Z3505⟩,⟨Z429,Z1413,(R u126 Z2363 126),Z3774⟩,⟨(R Z666 u79 79),(R u34 Z1811 34),Z2736,Z3938⟩,⟨(R u115 Z950 115),Z2009,(R u63 (R u59 Z3019 59) 63),Z4030⟩⟩,⟨⟨Z277,Z1213,Z2224,Z3613⟩,⟨Z519,(R u126 (R u94 Z1533 94) 126),(R (R Z2459 u47 47) u64 64),Z3830⟩,⟨Z782,Z1867,Z2789,Z3959⟩,⟨(R u82 Z999 82),Z2044,(R u126 Z3220 126),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,(R Z2114 u97 97),Z3380⟩,⟨Z333,Z1254,(R Z2275 u112 112),Z3682⟩,⟨Z598,(R u34 (R u1 Z1666 1) 34),(R u115 Z2639 115),Z3898⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64),Z3988⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4131,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1129,(R u98 Z2158 98),Z3463⟩,⟨Z403,(R u82 Z1323 82),(R Z2326 u125 125),Z3741⟩,⟨Z633,(R u115 Z1778 115),Z2690,Z3921⟩,⟨(R u18 Z898 18),(R (R Z1982 u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z4012⟩⟩,⟨⟨(R u65 Z231 65),Z1184,Z2203,Z3538⟩,⟨(R u65 Z447 65),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u126 Z2375 126),Z3800⟩,⟨(R Z694 u30 30),(R u98 Z1827 98),(R Z2750 u125 125),Z3943⟩,⟨(R u91 Z960 91),Z2014,Z3071,Z4051⟩⟩,⟨⟨(R Z298 u66 66),Z1217,Z2233,Z3619⟩,⟨(R u91 Z541 91),(R u94 Z1538 94),(R Z2512 u51 51),Z3841⟩,⟨Z786,Z1880,(R u126 Z2799 126),(R Z3965 u79 79)⟩,⟨(R Z1021 u92 92),(R Z2058 u112 112),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u34 Z2119 34),Z3405⟩,⟨(R Z347 u79 79),(R u91 Z1265 91),Z2294,Z3690⟩,⟨(R Z614 u92 92),(R u34 Z1721 34),(R (R u115 Z2645 115) u123 123),Z3903⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),(R Z2910 u128 128),Z3995⟩⟩,⟨⟨⟨Z185,(R Z4138 u112 112),Z185,Z185⟩,(R (R Z1154 u31 31) u55 55),(R u59 Z2173 59),Z3488⟩,⟨(R u1 Z408 1),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2330,Z3759⟩,⟨Z643,Z1790,Z2700,Z3926⟩,⟨(R u82 Z906 82),Z1993,(R u126 Z2992 126),Z4019⟩⟩,⟨⟨(R u65 Z238 65),Z1192,Z2211,Z3553⟩,⟨(R Z483 u2 2),(R u94 Z1478 94),(R u127 Z2425 127),Z3808⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1837 98),Z2757,Z3949⟩,⟨Z970,Z2021,Z3091,(R Z4056 u112 112)⟩⟩,⟨⟨Z309,Z1224,Z2241,Z3635⟩,⟨(R u91 Z554 91),(R u126 (R u94 Z1542 94) 126),(R u34 (R u18 Z2557 18) 34),Z3855⟩,⟨Z791,Z1887,(R u127 Z2840 127),(R Z3970 u79 79)⟩,⟨Z1038,Z2070,Z3318,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

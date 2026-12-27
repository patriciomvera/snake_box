import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107552880) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 102158438002440724053245970) (lf 3383707)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 778331) (lf 3162443)) (node (lf 50029859659787) (lf 4094124061) (lf 58830516477995) (lf 3391859)) (node (lf 88521290481808) (lf 58829979639883) (lf 134156727763122) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 12482797626) (lf 11208302727) (lf 11208302727)) (lf 11879702699) (lf 1540282755446358038) (lf 3195173)) (node (node (lf 98966248267922) (lf 138555109113976) (lf 98966248267922) (lf 98966248267922)) (lf 11437233557518980268054) (lf 1859683) (lf 3408215)) (node (lf 120407194820747) (lf 139100905906333) (lf 62129722712109) (lf 3391869)) (node (lf 1482925) (lf 129207314768011) (lf 136905641320629) (lf 10940039198))) (node (node (node (lf 10403029131) (lf 16107044931) (lf 10403029131) (lf 10403029131)) (lf 132503030833297) (lf 1794139) (lf 3277107)) (node (lf 87421443301523) (lf 66524279136281) (lf 1612345848116297798) (lf 3440993)) (node (lf 8117414157133615939732) (lf 175925887434784) (lf 1135039063399415980) (lf 100065222246416)) (node (lf 3825541159) (lf 5436465223) (lf 136905574121656) (lf 1425571))) (node (node (node (lf 1216014781417340934) (lf 128657222615126) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 133602945179827) (lf 120410617757850) (lf 3408193)) (node (lf 119307280507029) (lf 32439015923739) (lf 66527500755017) (lf 3342697)) (node (lf 2214846489) (lf 98530627489893313900199942) (lf 132506722107568) (lf 11678187544)) (node (lf 1400875) (lf 5436416017) (lf 139104060407996) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 133605092909203) (lf 3490073)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 6376087639) (lf 3342667)) (node (lf 85231410240267290920763402) (lf 68723570860061) (lf 1630361895557480490) (lf 3178869)) (node (lf 417827) (lf 12175256455500754599946) (lf 68727597867123) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 12483076154) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 119311441748119) (lf 3326245)) (node (lf 17044108140551) (lf 1396146124410372118) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 6862900449933387776138) (lf 1532079) (lf 13429788191944845590572) (lf 3359103)) (node (lf 56628540137479) (lf 1941707) (lf 138554908754100) (lf 10603749406))) (node (node (node (lf 13624500363) (lf 117661569302606) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 50033349713947) (lf 3359031)) (node (lf 118208171548823) (lf 8120639513) (lf 128108608643271) (lf 3539297)) (node (lf 1302559) (lf 614467) (lf 62129722499121) (lf 117657408552976)) (node (lf 3288670217) (lf 114363102478534) (lf 2072701) (lf 12483584058))) (node (node (node (lf 114910844559497) (lf 138552827412566) (lf 114910844559497) (lf 114910844559497)) (lf 133602945163411) (lf 6241869853) (lf 3522881)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 108807456308923179341512744) (lf 3178861)) (node (lf 2214830105) (lf 118211393151111) (lf 64329148555315) (lf 113259898847256)) (node (lf 10994736873683535806474) (lf 14027448465) (lf 3187075) (lf 16644333688)))) (node (node (node (node (lf 1105927) (lf 119858981978166) (lf 1105927) (lf 1105927)) (lf 11611234445) (lf 133055538421906) (lf 3490077)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 6376054815) (lf 3539279)) (node (lf 87421711769739) (lf 8389107741) (lf 129758144512202) (lf 3252619)) (node (lf 1466531) (lf 15772278987) (lf 68727329415221) (lf 10469810204))) (node (node (node (lf 92368641532038) (lf 133053390143546) (lf 92368641532038) (lf 92368641532038)) (lf 7583703081) (lf 118761685926038) (lf 3309863)) (node (lf 30238650327059) (lf 828762948696850582) (lf 133056612294818) (lf 3490139)) (node (lf 1286173) (lf 1433759) (lf 132507057873069) (lf 3473791)) (node (lf 127005875314855) (lf 1712269) (lf 206716307144808) (lf 10604027934))) (node (node (node (lf 10537246859) (lf 128656685744206) (lf 10537246859) (lf 10537246859)) (lf 63225878454323) (lf 12765570287405265141786) (lf 3522871)) (node (lf 118208171532423) (lf 136901614280857) (lf 127558852821158) (lf 3342691)) (node (lf 10551960966121102983190) (lf 1459221260487163970) (lf 1657386792527724592) (lf 128652524994576)) (node (lf 12416524455) (lf 13893189830) (lf 1711436585663037500) (lf 14362632278))) (node (node (node (lf 936845490254913676) (lf 131956025983066) (lf 936845490254913676) (lf 936845490254913676)) (lf 8929043885775664726162) (lf 8389369885) (lf 3227973)) (node (lf 7969822190145161560200) (lf 12550824107) (lf 132506789404841) (lf 3285391)) (node (lf 270361) (lf 126457663250566) (lf 1666395641519816754) (lf 126454038577176)) (node (lf 129204227498123) (lf 50033618231379) (lf 3285391) (lf 12483674170)))) (node (node (node (node (lf 581639) (lf 131953610063926) (lf 581639) (lf 581639)) (lf 12684992653) (lf 6241820693) (lf 3440927)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 193520355475488) (lf 3277139)) (node (lf 102814874558603) (lf 103916399599773) (lf 1062978719843958954) (lf 3506553)) (node (lf 10773348927599370633250) (lf 15772246155) (lf 112434528969722038816768052) (lf 133051376877596))) (node (node (node (lf 352267) (lf 14362001475) (lf 352267) (lf 352267)) (lf 132503030849709) (lf 136903762043033) (lf 3326251)) (node (lf 47830836371463) (lf 3825655849) (lf 958565) (lf 3342685)) (node (lf 103914386186389) (lf 4094042145) (lf 16980517101) (lf 86871082516496)) (node (lf 6715398561535624495238) (lf 1062970472298791052) (lf 136905641238745) (lf 133051511095326))) (node (node (node (lf 2080514055) (lf 138552290541646) (lf 2080514055) (lf 2080514055)) (lf 63225878437907) (lf 990912328639266970) (lf 3522875)) (node (lf 31337759301653) (lf 1531963) (lf 1908841) (lf 3178857)) (node (lf 18144022470681) (lf 56629748359175) (lf 132506990739664) (lf 138548129792016)) (node (lf 11879653513) (lf 7583965263) (lf 139104664395965) (lf 15436374118))) (node (node (node (lf 1812111379) (lf 15435874405) (lf 1812111379) (lf 1812111379)) (lf 3825639475) (lf 139103053766813) (lf 3162439)) (node (lf 50031738724379) (lf 846779546229620890) (lf 136355080093864) (lf 3482023)) (node (lf 88521357598865) (lf 7047094345) (lf 134706483716275) (lf 136349643374616)) (node (lf 6862972516324592599178) (lf 50033618214931) (lf 3449251) (lf 14631157850))))) (node (node (node (node (node (lf 1138823) (lf 16241770610) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 102158438020455122562727954) (lf 3211535)) (node (node (lf 5570256915) (lf 16912449637) (lf 5570256915) (lf 5570256915)) (lf 4094074901) (lf 778327) (lf 3195211)) (node (lf 50031738740763) (lf 8389107771) (lf 1630362445917470794) (lf 3424627)) (node (lf 1335331) (lf 50033081278475) (lf 1099011914909499570) (lf 11678220316))) (node (node (node (lf 13355786375) (lf 113262180548666) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 1540282755446259734) (lf 3227941)) (node (lf 98966516703378) (lf 1396146674501828646) (lf 63229100089443) (lf 3424599)) (node (lf 120409073901723) (lf 851282596235411612) (lf 68726792478765) (lf 3416479)) (node (lf 98967590600866) (lf 1053962173398212746) (lf 139104664576181) (lf 11678236702))) (node (node (node (lf 13624254603) (lf 16241279043) (lf 13624254603) (lf 13624254603)) (lf 132503030800529) (lf 51133398278219) (lf 3309875)) (node (lf 118207768879251) (lf 3825639449) (lf 1612345848116297766) (lf 3473761)) (node (lf 8117414157133615939724) (lf 175925887369248) (lf 1974385) (lf 102264245534736)) (node (lf 2751782921) (lf 5302214727) (lf 136905573990584) (lf 12214255651))) (node (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 133603213615283) (lf 1810525) (lf 3440961)) (node (lf 101715094462601) (lf 11584825526706189451290) (lf 66527500754985) (lf 3359083)) (node (lf 2214846481) (lf 98531217785703672605851654) (lf 1085497268139327664) (lf 100065759117336)) (node (lf 58827831877675) (lf 7583965201) (lf 1139544861982818492) (lf 16241279011)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 133605361344659) (lf 3244315)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 6376087631) (lf 3359055)) (node (lf 85232590831888008332066826) (lf 8389107765) (lf 130307900334251) (lf 3277173)) (node (lf 811043) (lf 12175328513094792527882) (lf 66528306159701) (lf 113260167282716))) (node (node (node (lf 891803995751907463) (lf 126456320278586) (lf 891803995751907463) (lf 891803995751907463)) (lf 3288702993) (lf 119311441649815) (lf 3162407)) (node (lf 30238650343447) (lf 101717107957927) (lf 133606435250403) (lf 3359067)) (node (lf 8043618172539944263826) (lf 1532063) (lf 13429788193594314358828) (lf 3383707)) (node (lf 10846928731713944436742) (lf 1663117) (lf 138555110105268) (lf 113260301500446))) (node (node (node (lf 909820593553113227) (lf 119860592590926) (lf 909820593553113227) (lf 909820593553113227)) (lf 32439284441139) (lf 12765570287955625001034) (lf 3408183)) (node (lf 118207768879239) (lf 136901614297269) (lf 128108608643239) (lf 3162467)) (node (lf 18144022454295) (lf 680003) (lf 62129454063665) (lf 119856431841296)) (node (lf 7046832169) (lf 114363102478534) (lf 68727329366109) (lf 13825064995))) (node (node (node (lf 792721505079361672) (lf 14630559834) (lf 792721505079361672) (lf 792721505079361672)) (lf 133603213598867) (lf 68725718605853) (lf 3547567)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 2214830097) (lf 127007486173319) (lf 64329148424243) (lf 117657945423896)) (node (lf 129204361732267) (lf 132505178595473) (lf 3195139) (lf 16912449571)))) (node (node (node (node (lf 73735) (lf 12214640694) (lf 73735) (lf 73735)) (lf 15906218155) (lf 6241820755) (lf 3522845)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 6375989279) (lf 3244369)) (node (lf 120407194837147) (lf 95509714816837451367415836) (lf 129758144512170) (lf 3375481)) (node (lf 1859747) (lf 13893197963) (lf 68727597867093) (lf 126454307012636))) (node (node (node (lf 1138699) (lf 136351925076026) (lf 1138699) (lf 1138699)) (lf 7583703057) (lf 972895731106496662) (lf 3162411)) (node (lf 47830836371475) (lf 1515577) (lf 827491) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 102266796621982) (lf 16980484331) (lf 3506559)) (node (lf 127004935774343) (lf 1941725) (lf 1693419988130267192) (lf 126454441230366))) (node (node (node (lf 95118293082253) (lf 131955220676686) (lf 95118293082253) (lf 95118293082253)) (lf 32439284424723) (lf 121510733439179) (lf 3359035)) (node (lf 6715326495144419672198) (lf 136901614182553) (lf 1044962122311188646) (lf 3424615)) (node (lf 10805829787) (lf 1630279) (lf 1657386792259289136) (lf 131951059927056)) (node (lf 11342766217) (lf 1712209) (lf 1711436585662906428) (lf 14630469667))) (node (node (node (lf 936845490254913672) (lf 133055537627226) (lf 936845490254913672) (lf 936845490254913672)) (lf 8929061900174174208146) (lf 12839492372788973043740) (lf 3260741)) (node (lf 1269787) (lf 12550824091) (lf 136904835915945) (lf 3375473)) (node (lf 270353) (lf 126458200121478) (lf 1666395641519685682) (lf 128653061865496)) (node (lf 102816082649227) (lf 63227757764691) (lf 3293443) (lf 1425475)))) (node (node (node (node (lf 2617434119) (lf 133053121708086) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 1761367) (lf 3490079)) (node (node (lf 46732801122323) (lf 138554572243056) (lf 46732801122323) (lf 46732801122323)) (lf 31339772796967) (lf 1585318752055590944) (lf 3293523)) (node (lf 120407060603019) (lf 139100906021037) (lf 129207784521898) (lf 3187075)) (node (lf 1482915) (lf 129207314800843) (lf 112434676543674628493180980) (lf 136349911810076))) (node (node (node (lf 614411) (lf 14630469699) (lf 614411) (lf 614411)) (lf 97318524493969) (lf 16644776150) (lf 3211569)) (node (lf 47832447049751) (lf 3825655833) (lf 1892455) (lf 3318163)) (node (lf 103914386186381) (lf 3825606689) (lf 139104396091565) (lf 9663963152)) (node (lf 8486322021408760414342) (lf 1695823) (lf 136905641238713) (lf 136350046027806))) (node (node (node (lf 5301854225) (lf 119861129461846) (lf 5301854225) (lf 5301854225)) (lf 92484965266054652776169490) (lf 120960977617050) (lf 3277117)) (node (lf 10330428900450345598996) (lf 33539064487979) (lf 66528037642343) (lf 3211625)) (node (lf 2214846493) (lf 56630687948871) (lf 132506990739632) (lf 86871619387416)) (node (lf 15637815465) (lf 5436465169) (lf 139104597410012) (lf 15704342563))) (node (node (node (lf 1812127763) (lf 15704342629) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 16980353181) (lf 3211591)) (node (lf 32437673615379) (lf 1548349) (lf 136355549880488) (lf 3506545)) (node (lf 88521223381137) (lf 5436416009) (lf 134706483585203) (lf 138548666662936)) (node (lf 8633913990596238000266) (lf 63227757748243) (lf 3482023) (lf 1425509))))) (node (node (node (node (node (lf 1204359) (lf 16644423800) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 133605361377491) (lf 3244303)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 778319) (lf 3244363)) (node (lf 50031738707987) (lf 68723570860085) (lf 1630362445917470762) (lf 3506547)) (node (lf 319523) (lf 58829174300683) (lf 133605831098546) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 117660227125306) (lf 11208417415) (lf 11208417415)) (lf 11745452199) (lf 12617996332616565440534) (lf 3260709)) (node (lf 1237015) (lf 1396146674501828630) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 120409073868947) (lf 1135011022429913260) (lf 68727060930605) (lf 3441021)) (node (lf 1368103) (lf 1712331) (lf 139104933028021) (lf 100066161770526))) (node (node (node (lf 11476885643) (lf 16643981379) (lf 11476885643) (lf 11476885643)) (lf 797232803100295312) (lf 51133398278171) (lf 3326259)) (node (lf 87421443301511) (lf 8120639541) (lf 1612345848116068390) (lf 3490145)) (node (lf 8117414155484147122316) (lf 175925618933792) (lf 62129722695761) (lf 9664225296)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 1121530463204868280) (lf 12215148598))) (node (node (node (lf 3288604689) (lf 133055269191766) (lf 3288604689) (lf 3288604689)) (lf 133602810945683) (lf 6241869909) (lf 3473729)) (node (lf 119307280507017) (lf 1414163272303001642) (lf 66528037642313) (lf 3391851)) (node (lf 2214846481) (lf 98531217821732469624815622) (lf 1990771) (lf 102264782405656)) (node (lf 58827831861259) (lf 12396716465226540187664) (lf 3129438) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 113261912113206) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 119861130453138) (lf 3277083)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 6376087583) (lf 3457359)) (node (lf 85232590957988797898440714) (lf 4094009373) (lf 130307900137643) (lf 3309941)) (node (lf 1368227) (lf 12175328519691862294538) (lf 66528306159669) (lf 117658213859356))) (node (node (node (lf 84122371432583) (lf 128655343566906) (lf 84122371432583) (lf 84122371432583)) (lf 7583703085) (lf 118211661586583) (lf 3211559)) (node (lf 47830836387863) (lf 101717107957911) (lf 128658297348258) (lf 3391835)) (node (lf 8043618172539944263818) (lf 1499311) (lf 139104396091627) (lf 3408255)) (node (lf 10847144904496058220550) (lf 1810641) (lf 2039929) (lf 117658348077086))) (node (node (node (lf 86321394720907) (lf 13825253454) (lf 86321394720907) (lf 86321394720907)) (lf 63225610018867) (lf 12765570287955625000986) (lf 3424567)) (node (lf 118209782161559) (lf 136901614297257) (lf 128108608413863) (lf 3228003)) (node (lf 2214846487) (lf 811075) (lf 1657386792527921232) (lf 9664503824)) (node (lf 7046897705) (lf 13960339658) (lf 68727329235005) (lf 13825761358))) (node (node (node (lf 936836693155217544) (lf 126458467762266) (lf 936836693155217544) (lf 936836693155217544)) (lf 6863008549520194945170) (lf 8389369941) (lf 3178821)) (node (lf 7969822190145161576596) (lf 12685107371) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 270365) (lf 127008023044231) (lf 63228563054643) (lf 119856968712216)) (node (lf 102815948431499) (lf 16174948497) (lf 3227907) (lf 16912769148)))) (node (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 12685025453) (lf 7852433491) (lf 3359007)) (node (node (lf 14161240211) (lf 138554169589866) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 6241787937) (lf 3260753)) (node (lf 102814874558611) (lf 103916399665309) (lf 1062978719843958954) (lf 3424633)) (node (lf 368681) (lf 15772377291) (lf 68727597867061) (lf 128653330300956))) (node (node (node (lf 106507) (lf 138550948364346) (lf 106507) (lf 106507)) (lf 11216124826914660876304) (lf 118761685827734) (lf 3244331)) (node (lf 47832446984211) (lf 3825655861) (lf 860261) (lf 3244381)) (node (lf 85837127663781805736280076) (lf 4094107697) (lf 139104127639725) (lf 3539327)) (node (lf 127005338427527) (lf 1810573) (lf 206716307144760) (lf 128653464518686))) (node (node (node (lf 10537279629) (lf 133054732320846) (lf 10537279629) (lf 10537279629)) (lf 63225878470707) (lf 120410684874907) (lf 3391803)) (node (lf 7896026205551422750854) (lf 833265998702641304) (lf 127558852591782) (lf 3457383)) (node (lf 87971601793174) (lf 47834058006599) (lf 132507057856689) (lf 133050571571216)) (node (lf 15637749927) (lf 5436465225) (lf 1711436585126035516) (lf 14631067738))) (node (node (node (lf 7674638256168252833928) (lf 136354072559706) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929061901273685835922) (lf 16980353243) (lf 3293509)) (node (lf 32437673631771) (lf 12550758555) (lf 136905372803241) (lf 3408241)) (node (lf 88521357631641) (lf 5436416071) (lf 1666395090623021106) (lf 131951596797976)) (node (lf 129204361715851) (lf 63228026200147) (lf 3326211) (lf 13825851470)))) (node (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 47834326425623) (lf 3522847)) (node (node (lf 86321931657363) (lf 136355683172466) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796951) (lf 193520355377184) (lf 3342675)) (node (lf 120409073885339) (lf 139100906021021) (lf 1941613) (lf 3219847)) (node (lf 1417385) (lf 120410416439435) (lf 112434676557187076642734132) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 132503030849705) (lf 14564376728) (lf 3244337)) (node (lf 47832446984199) (lf 8120639543) (lf 57731273482311) (lf 3375457)) (node (lf 6936696433977169445004) (lf 1441184869865881632) (lf 16175177901) (lf 10939924496)) (node (lf 1384489) (lf 44535523139655) (lf 136905641107641) (lf 138549069316126))) (node (node (node (lf 5301854219) (lf 14362124374) (lf 5301854219) (lf 5301854219)) (lf 92487031301390908245950482) (lf 120960977551514) (lf 3350935)) (node (lf 10330428900450345598984) (lf 33539064487963) (lf 62129454243913) (lf 3260777)) (node (lf 2214846493) (lf 47834057990151) (lf 1085497268139327664) (lf 10200834072)) (node (lf 15637881001) (lf 62127843434513) (lf 139104597409980) (lf 15704809578))) (node (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 138553297944732) (lf 3342663)) (node (lf 50029859659795) (lf 4094124085) (lf 1925227) (lf 3539313)) (node (lf 88521290514584) (lf 12101532530700077023240) (lf 134156727894226) (lf 86871887822876)) (node (lf 1417261) (lf 63228026183699) (lf 3514795) (lf 15436464230))))) (node (node (node (node (node (lf 1335431) (lf 16912859260) (lf 1335431) (lf 1335431)) (lf 3288702989) (lf 120410953375891) (lf 3211543)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 93091568025198314593337364) (lf 778271) (lf 3293515)) (node (lf 50031738707979) (lf 68723570860077) (lf 1630362445917274154) (lf 3539315)) (node (lf 352291) (lf 58829979607051) (lf 2007157) (lf 102265050841116))) (node (node (node (lf 13355901063) (lf 119859250413626) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 119311441748167) (lf 3309861)) (node (lf 17044108140563) (lf 1396146674501730326) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 120409073868939) (lf 1532087) (lf 13429734148749317144620) (lf 3506557)) (node (lf 56628540153895) (lf 1810635) (lf 136355885498548) (lf 102265185058846))) (node (node (node (lf 13624369291) (lf 16912449603) (lf 13624369291) (lf 13624369291)) (lf 1080961229026328744) (lf 51133398212635) (lf 3391797)) (node (lf 100615985504407) (lf 8120639529) (lf 1612345298024710182) (lf 3514795)) (node (lf 8117414157133615890572) (lf 581699) (lf 62129722695729) (lf 113259361976336)) (node (lf 3825606697) (lf 114363102478534) (lf 136904768684216) (lf 12482723875))) (node (node (node (lf 97316510998665) (lf 136353804124246) (lf 97316510998665) (lf 97316510998665)) (lf 133603213631667) (lf 8389369947) (lf 3506497)) (node (lf 119307280490633) (lf 1414163272303001626) (lf 66528037642281) (lf 3457387)) (node (lf 270367) (lf 127008023109831) (lf 64329148555347) (lf 10201096216)) (node (lf 10994520700901422022666) (lf 16174948559) (lf 3162371) (lf 16643981347)))) (node (node (node (node (lf 89070240874630) (lf 117659958689846) (lf 89070240874630) (lf 89070240874630)) (lf 12684992683) (lf 133055269986450) (lf 3293467)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 6376054863) (lf 3490127)) (node (lf 87421711769747) (lf 8389107757) (lf 129207851638955) (lf 3342709)) (node (lf 1400995) (lf 14698537163) (lf 68727329415253) (lf 119857237147676))) (node (node (node (lf 92919001391241) (lf 131953878499386) (lf 92919001391241) (lf 92919001391241)) (lf 3288670225) (lf 118761685926086) (lf 3260711)) (node (lf 47832447000599) (lf 12416639143) (lf 133056343859362) (lf 3440987)) (node (lf 8043618172539877081226) (lf 1499295) (lf 16175177963) (lf 3441023)) (node (lf 127005338443943) (lf 1941713) (lf 66528306077753) (lf 119857371365406))) (node (node (node (lf 9731940491) (lf 126457662455886) (lf 9731940491) (lf 9731940491)) (lf 32439150206995) (lf 12765570287955624935450) (lf 3506487)) (node (lf 118208171532435) (lf 136901614297241) (lf 127558852821190) (lf 3309923)) (node (lf 2080595991) (lf 696393) (lf 1657386792527921200) (lf 126453501706256)) (node (lf 11879653543) (lf 13960339654) (lf 1711436585663037532) (lf 14362001443))) (node (node (node (lf 936845489248239752) (lf 128657491050586) (lf 936845489248239752) (lf 936845489248239752)) (lf 8929061901273753084066) (lf 6241820701) (lf 3195205)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 136905372803303) (lf 3342701)) (node (lf 2214797329) (lf 117661570228358) (lf 1666395641519816786) (lf 10201374744)) (node (lf 129205167038635) (lf 1728595) (lf 3260675) (lf 12215238710)))) (node (node (node (node (lf 319495) (lf 128655075131446) (lf 319495) (lf 319495)) (lf 15906250925) (lf 7852499029) (lf 3408159)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 16443220149) (lf 193520355475536) (lf 3162451)) (node (lf 120407060603027) (lf 139100906021045) (lf 129758144315562) (lf 3449251)) (node (lf 434217) (lf 14698504331) (lf 66528305913909) (lf 131951865233436))) (node (node (node (lf 221195) (lf 13825065027) (lf 221195) (lf 221195)) (lf 97318524526737) (lf 118211594469526) (lf 3309867)) (node (lf 30238650327047) (lf 66524279136309) (lf 893029) (lf 3277149)) (node (lf 86322065875085) (lf 4094107681) (lf 15906726061) (lf 85771570872336)) (node (lf 127005875298439) (lf 1941645) (lf 206716307046456) (lf 131951999451166))) (node (node (node (lf 2080514059) (lf 136353267253326) (lf 2080514059) (lf 2080514059)) (lf 63225610002451) (lf 120960977617098) (lf 3506491)) (node (lf 1253401) (lf 1116994424628740264) (lf 127008761233574) (lf 3506535)) (node (lf 1318945) (lf 56630151028807) (lf 132507057660081) (lf 136349106503696)) (node (lf 12416589993) (lf 62127843434569) (lf 139104664527069) (lf 15435874339))) (node (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 14832853149) (lf 3342661)) (node (lf 50029859676187) (lf 102816351084699) (lf 131957033582760) (lf 3457393)) (node (lf 88521357631633) (lf 7047028807) (lf 134706483716307) (lf 133051108442136)) (node (lf 129205167022219) (lf 63228026216531) (lf 3350935) (lf 14362722390)))) (node (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488486540) (lf 1540282755446358086) (lf 3178789)) (node (node (lf 99516339658901) (lf 138554706460786) (lf 99516339658901) (lf 99516339658901)) (lf 31339772698647) (lf 193520221159456) (lf 3359063)) (node (lf 120407194820755) (lf 139100905971869) (lf 68727060930667) (lf 3375485)) (node (lf 1482921) (lf 129206509461643) (lf 139104933028083) (lf 10603487262))) (node (node (node (lf 5033517067) (lf 15704342595) (lf 5033517067) (lf 5033517067)) (lf 132503030849681) (lf 16644776088) (lf 3162419)) (node (lf 84023517546404981246148614) (lf 66524279136297) (lf 57731273482279) (lf 3408225)) (node (lf 8117288054694580748428) (lf 175925887434800) (lf 16980484269) (lf 11678122000)) (node (lf 3288670247) (lf 5436465227) (lf 136905574121688) (lf 1425443))) (node (node (node (lf 5301854215) (lf 126458199326806) (lf 5301854215) (lf 5301854215)) (lf 92487031319405306755432466) (lf 990912328639266970) (lf 3375425)) (node (lf 84122774184073) (lf 33539064422427) (lf 62129454243881) (lf 3309929)) (node (lf 2214846489) (lf 56630151012359) (lf 132506990543024) (lf 10939990040)) (node (lf 15637749897) (lf 7583965257) (lf 139104597278908) (lf 16107044899))) (node (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 6376087631) (lf 3424585)) (node (lf 32437673615371) (lf 4094124077) (lf 59930565173323) (lf 3359091)) (node (lf 88521290514576) (lf 1663051) (lf 134156727894194) (lf 10469269532)) (node (lf 3288703019) (lf 102157552558725185994768402) (lf 3547567) (lf 15704899690))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfa451c4b70a51 0xf641e248a58466 0x226443a885708fe 0x229e24283c488ff) (w 0x62c26148a987b2 0x1cac30a48ab830a 0x544456c65f0c2b 0x22c6395865e915f)) (q (w 0x59c459c10302a1 0x21d43dd88330902 0x22de1f483cc916b 0x1c52334c5ff0cd1) (w 0x22ee33188b98e2e 0x1b0245ec4ab099d 0x127245fc7150e2e 0x16c2460c167090e))) (q (q (w 0x40c41548c389b6 0x185435e48c590da 0x180439485e4918f 0x232e39587129193) (w 0x1af4466c72b0e51 0x234624e88cf8bca 0x1af4469c72b0ca5 0x1edc1f1873891ab)) (q (w 0x19d435d862691af 0x127246cc3510332 0x17ec36a48db82e6 0x1c4a46fc4c711bb) (w 0x23862f288cd919a 0x232c32448e39186 0x23961cd84569197 0x13ea473c35307a1)))) (q (q (q (w 0xda41e848e983aa 0x23b61d283ce91d7 0x1baa477c5ff0c39 0xd4429486710e22) (w 0x23c61e983ce8a53 0x1cd2479c7330bc9 0x187630e85e50bfe 0x120c0b380bb1165)) (q (w 0x23de180879691eb 0x107c47cc353079d 0x23b647683d091f7 0x23f624084870f5d) (w 0x3a47fc6bd0939 0x18fa480c19104d6 0x97430f863f8e36 0xaf4151425d8332))) (q (q (w 0x2416181833e9207 0x241e2ca83050ba1 0x9b2484c3e706e1 0x84c2ee490b8512) (w 0x234c32f490d841e 0x24462968558921f 0x1602489c4390b8d 0x1c8c35f49158b3e)) (q (w 0x1f4400749178e42 0x246e36386c49233 0x1be4346491d8cce 0x1a3e363868e8d1b) (w 0x126a326c5f90c99 0x1c8c330491f918e 0x12243d749218e42 0x45c08d800e9247))))) (q (q (q (q (w 0x249e39586aa924b 0x17f432b49298d7a 0x195639186549257 0x24ac35846178c2e) (w 0x1f2449288269257 0x1f563ea800e924b 0x249408e81150232 0x24b63f6800e924b)) (q (w 0xf1a3e4c7c9001d 0x1cbc2f2492f86ce 0x24ce1c7845c9263 0x24741a1493588ea) (w 0x4b4004812a926f 0x1eac24888488257 0x124c24787ac825b 0x1cac324412d825a))) (q (q (w 0x24e645d85b48c93 0xb9a49dc6490cbd 0x1c5c351493d8492 0x108c4a0c619127f) (w 0x2516395869e9287 0x3a4a3c64d0c31 0xaf443347c58f8a 0x251435e4949901e)) (q (w 0x253639187209297 0x170a30dc5fd0c35 0x1b1424d494f8872 0x17c432045fd8bfa) (w 0x68a2f8c62504be 0x19b41a847d18fa2 0x1fb63f681a292a3 0x17de0cc85f70c51)))) (q (q (q (w 0x127a314c59f0b85 0x167c2bf449f922e 0x2556022800e92a7 0x126a4abc4ab0a25) (w 0x1cac34549598906 0x1ab24adc6bd0d17 0xd9c1e7495d8e46 0x25862cf85be92bf)) (q (w 0x258e43184ef10bd 0x13524b2c5390abd 0x1e8a4b3c1af09e2 0x1eb2249c7f50926) (w 0x123442d49239246 0x21b2491c9230922 0xc043ce496987ee 0x22c4394496b8606))) (q (q (w 0xc44458c5e50686 0x25be3e0800e92db 0x1eb23e6c7cd001d 0x1ed24b8c483090e) (w 0x25d63dc89738946 0x121c3d04977890e 0x7ac29b851492f3 0x7542b045158722)) (q (w 0x13e42ad497b839e 0x1cce363873292fb 0x145a4bfc5fb0ded 0x1b8a4c0c20f0436) (w 0x1182371c7130e56 0x1c5c381498387de 0x1bfe39586fe8e07 0xb5a4c2c369079d)))))) (q (q (q (q (q (w 0x1bca4c3c19d0342 0x1c8c32546ff8dfe 0x17e439249898e02 0x3a2fcc7150ba6) (w 0x239a38ac0d1019e 0x243c173472586fe 0x179a4c5c34111cf 0x430f898d8e36)) (q (w 0x162c2da498f8332 0x264e2c487ba9323 0x157a380c7230e01 0x264c3de49958452) (w 0x17a42f380009327 0x17a64a686f48bcf 0xf424cbc027079d 0xaf43bc437386e6))) (q (q (w 0x243c17449998576 0x267615e87ee9337 0x19624cfc38f07a1 0xc242e945ff8bfe) (w 0x128428849a188e2 0xb0616085b49347 0x12ba4d2c39b11d5 0x11c28d44af8326)) (q (w 0x12fc15149a7808a 0x26a61cd83d0897f 0x19924d5c52d0a25 0x121c3d545fb8bf6) (w 0x23f41cd8665890a 0x26be2c385da935b 0x1bda4c5c3011315 0xbec2ef45fb8bf6)))) (q (q (q (w 0x14b42ed49b18b0e 0x262e12a898a9367 0x15d24dac4870eb5 0x11d422b49b784aa) (w 0x25e64bc800e9373 0x26ba4ddc93b0549 0x1e8a4dec56f0a3a 0x121c3da49bf890e)) (q (w 0x1b9e37c86e69383 0x270e2f082970bb5 0x1b924e2c25505cd 0x128c28446e58e46) (w 0x27262ff82e4938f 0x15824e5c51d0ab1 0x1c6c34b49cd8452 0x1a024e7c66d0d2f))) (q (q (w 0xe6c23046818e36 0x2296452880093a3 0x1bca4e9c51f0ba9 0x101423049d5928a) (w 0x276628f855093af 0xf424edc7170da5 0x76c27c49dd86ce 0x10da27cc5590abe)) (q (w 0xa542d449df86d2 0xc8a4f0c5bf0b8e 0xeb422e49e38516 0xe3c1e449e5879a) (w 0x26f64de85028793 0x16fa4f3c0470799 0x27ae26c89e98b0e 0x13da144c28905a9))))) (q (q (q (q (w 0xb562df85c303ba 0x3a4f6c6e70a0d 0x1c7c2ea475f8ebe 0x263433646018c02) (w 0x263a336c3510002 0x16aa4c6c24b04a6 0x8a42b149ef852e 0x27ce17d85e093e3)) (q (w 0x27d63fa848f0fed 0x27de3fb84890ff1 0x12624fcc4850fe9 0xf8c24e49fb926e) (w 0x27fe36386fa93fb 0xf1a500c4050861 0x7742e14a038736 0x177c4034a058b7e))) (q (q (w 0x17c62f88198940f 0x116a504c3a90bb5 0x542505c461074e 0xba2506c491015a) (w 0x23342da4a0f8612 0x28462c488cd8bca 0x1cb2509c8cf0931 0x17942258a1592ba)) (q (w 0x28662408467142f 0x15f250dc3830cd9 0x185c1744a1d8956 0x287e18883408c2f) (w 0x15d249cc9390681 0x1aaa510c50905c2 0x16c2355c44b0c02 0x133c2be84d90b0e)))) (q (q (q (w 0x289628f85029447 0x1272513c4ef0ac1 0x19b24a5c4231296 0x107c0598a2987e2) (w 0xfe45144a2b8846 0x1cc639885e49453 0x1b5636a86f98df2 0x16dc11484d90ac1)) (q (w 0x113a516c2c9068a 0x1562517c38101ee 0x1b1c4794a318766 0xcdc2da4a338d62) (w 0x231c24e4a358932 0x28de07a8150918f 0x113a51cc367086d 0xdfc1e64a3b88ce))) (q (q (w 0x162451a85d2947b 0x28fe4948498946b 0x19743444a41889a 0x290e000838b0bea) (w 0xe44522c5330a21 0x27fe4ff86c4948f 0x292626e83df0a99 0xf12525c1570681)) (q (w 0xa924adc49d12b6 0x293e0a88a4d928e 0x1532463c8c702a1 0x11a45094a5187b2) (w 0x250e4a1815094a7 0xf5424e4a558176 0x12741ec880094af 0x296e0b0876094b3))))))) (q (q (q (q (q (q (w 0x1cce2f287330d4d 0x18744594a5d8846 0x298635f849894bf 0x284a531c72d0bc9) (w 0xc743c14a6588e2 0x119c234880714cf 0x281e2338a0714d3 0x281a535c4671425)) (q (w 0x1c8c3964a0788c6 0x29be2f28a6d8e42 0x19dc1a84a718b9e 0x29ce38f85d08cef) (w 0x130230ec61d02a1 0x1b5640084db0daa 0x175253ac0cd0ec1 0xf4c24d49219242))) (q (q (w 0x29e618187f094ef 0x2972353c6c70d4d 0xc0c3004a5d8176 0xcac2f287f10e52) (w 0x29b42ea46018f46 0x7dc4804a7b8bca 0x1b5636a87fc94fb 0xbac53fc5ff0e69)) (q (w 0x238c4004a818bca 0x2a1619587a29507 0x287e3648669143d 0x1cd4328c66b0ca1) (w 0x10c2543c5e5054a 0x284a544c42f004e 0x233c24b4a8b82e2 0xf34547c3d3151b)))) (q (q (q (w 0x1e8c1958a789523 0x29e61938a789527 0x29b62f28a6d0ba1 0x1fd254ac30905cd) (w 0x27fc24b4a97879a 0xf6454b4a998a9a 0xbde17b81f89537 0x2a765448371085d)) (q (w 0x55c11480710e7d 0x125a032c55100ca 0x2a7e394872b0d7a 0x1fd4550c3d91519) (w 0x120440083cd1547 0x14bc1d783a908ce 0x1542552c533100e 0x11417b4aa787b2))) (q (q (w 0x2aa64ed84c085ef 0xea455284570ff1 0x24a424d4aab8766 0x40c0b3844d155b) (w 0x2ac61678760955f 0x1bda559c3af0799 0x1be62a686f78df2 0x27562a689d5083d)) (q (w 0x127255ac3cf0fe9 0x1cac35e86f300ca 0xf64241841f0d3e 0x2ade05d815080cb) (w 0xf343fa835b00c9 0xebc1db88010752 0xfbc20287f70ffa 0x2a943fc852f0a3a))))) (q (q (q (q (w 0x1ccc20f40659556 0x19d435d870c954b 0xa0455cc3510b36 0x292455dc5b10b6e) (w 0x2af626d86f30e26 0x242a55fc4db0981 0x171a155c5c50556 0x2b0627984d103a2)) (q (w 0x2b0e2d085370345 0x2b1627981b109a1 0x2b1e2d082610afd 0x1cfa558cab10fdd) (w 0x12641f1815700ea 0x1c8439186bf092e 0x2b2624084670b9e 0x1fe4205895508b9))) (q (q (w 0x6cc0e981cf1592 0xebc1db84d10a36 0x201c27983a90766 0x1f042c3859f1586) (w 0x1942558aab0a3a 0x109c53e82aa83a7 0x136426784d106da 0x146c3fa83d91532)) (q (w 0x10341d483af125e 0x15fc04b851d0f82 0x2aac03284ab03a6 0x2004220848108ce) (w 0x146c17b845c8557 0x12ac1d483b30a6e 0xaac2bf87f905ef 0x200403284ab03a6)))) (q (q (q (w 0x74e3e08533100e 0x125a155c67106a1 0x1c8439186bf1536 0x119c24085870b9e) (w 0x24bc5514671900e 0x19c42bf8097081a 0x119c25584810882 0x17a42e74671900e)) (q (w 0xebc33845e98a9a 0x2aac28e83a90a66 0xdba338c80100ca 0x1c8626784d10052) (w 0xdac26b495589b2 0x2a8e0ab849c9537 0x23a626788e909ad 0x161c2d883cd12a9))) (q (q (w 0xebc20282f70afe 0x1cac38984ab0752 0x1fdc241841f0d3e 0x1f0433887f9080a) (w 0xd4c4028aab07de 0x19425581d311d2 0x74e27785be80cb 0x19217bc39f0799)) (q (w 0xf4c51e40658a5e 0x1a7e0818a928ce3 0x176a555c2e505d6 0x119c5464ac38b3e) (w 0xeb456188071593 0xe4424083cd07a6 0x296e52d87a29597 0x1f0400787150186)))))) (q (q (q (q (q (w 0x2b360b9873e8e2b 0x145a565c0651595 0x12045644acf86fe 0x20043fa83d91593) (w 0x1e0c0b48a1295a3 0x2b4e561846308f6 0x10e43b08ad1100e 0x1942408acb153a)) (q (w 0xbd450787f09597 0x1b1c32b851703c2 0x27e41ec84970d8a 0x1e0c40383cd0fea) (w 0x118c23b83ad08ea 0x282c1ca80f308ae 0x20040328acb0ff2 0x2b2e1c883cc941f))) (q (q (w 0xf6454fc483153d 0xfa4566895895a3 0x1af41c883cd07a6 0x1ca4568872b0fea) (w 0x120c40084670bca 0xb403649598fee 0xf6454f85e495a3 0xeb41e68a9f8fea)) (q (w 0x1fe41ca845708c6 0x1fdc400848312b2 0x27dc54f4959941e 0xe9c1d68475079a) (w 0x25644038ac308c6 0x1944008a0f0fee 0x286c080844e92b3 0xfe41f880b91456)))) (q (q (q (w 0x1c8c356841f0846 0x1cbc38b86a30e5a 0x1cb62c385d28d5b 0x13021e5c3530795) (w 0x40c22749f78942 0x28ae1a988ec941f 0x1cbc38b86d30982 0xe4428884a10bca)) (q (w 0x136c369c48100ca 0x6842d54a9f900a 0x49404981f90b02 0x1fe45058045001e) (w 0xe444758517153e 0x2a7e2e480650f82 0xd5c56ac67506a1 0x128431384c10d76))) (q (q (w 0x16540e3857d0332 0x16dc2a985870b26 0x1c6436b86fb1186 0x125c29286c50d8e) (w 0x1b161ec84db1532 0x119c3fc839508ad 0x1fd44fc86c508c6 0x1fec3df87f3153e)) (q (w 0x256440288010ffa 0x1c66250857c8daf 0xa3c2d54a9f8b0e 0x16da56bc57d0b0a) (w 0xe4454848e191c2 0x1fcc23386c50fea 0x1ff440287fb0f7e 0x256440087f70912))))) (q (q (q (q (w 0x27d43624a918dae 0x118c1d683cd0fea 0x2a443fc839508ae 0x1fec3df87f30dae) (w 0x256440288010ffa 0x230c23189ae8d8b 0x232435e8713092e 0x120436987f507b2)) (q (w 0x256440284db00ca 0x1b1440387fd1002 0x1b5e1ca89b88da7 0x1fe24acc5fb0685) (w 0x1b1440386d70da6 0x14a610485288d8b 0xf32369c8bf0b61 0x27d61c889af87ce))) (q (q (w 0x2a4621c8a8b0ec1 0x119c3fa848b153a 0xa04386859895b3 0x174c35d87f1120a) (w 0x1e8c54986750656 0x157c35683510452 0x107c1e983d507e2 0x1fec3df87f3092e)) (q (w 0x197c233848b0b5a 0x1ca4395871f0d7a 0x19d639787170d46 0x130426381c509d9) (w 0xd6c33a85e48d47 0x1ff42b28ad90fee 0x1b144fa87f50916 0x2a3c27c467580ca)))) (q (q (q (w 0x1b14032848108ce 0x13d40d146758cea 0xeb414589810ab2 0x2b0c2c085dd074e) (w 0x5cc1a046ad8b3e 0x40c3d1832f133a 0x19ac32f865905d2 0x179439487350e56)) (q (w 0x78417682fb0fe2 0x145c4fc85e10e7e 0xf9c1d283ad07da 0x201c356880509f2) (w 0x1b1403287c10cea 0x3dc53387f08cb3 0x8342af46758206 0xbd402283ad03f2))) (q (q (w 0x145c3e08a0b08ae 0x273c1a846ad872a 0x196435687f88e53 0x1fc232cc0650d8a) (w 0x9240f082f11556 0x1b1636386b08d5b 0x1792397ca850fe1 0x2ec15249cf94fe)) (q (w 0x29fe54187fc94cf 0x1cba541c8f1092d 0xb9a397c0f701f2 0x235417349cf939e) (w 0x59c46ac1030932 0x287e50f8498950b 0x29d64ce82c914e9 0x201a45dc8bb0681)))))))) (q (q (q (q (q (q (q (w 0x118c2338aab8bb6 0x179450a844c95b3 0x2b6e1ad83c4942b 0x7e256ec35b1151) (w 0x16c256fc2ef041e 0x2b86402872109b2 0x1ac42e9869f1475 0x195c39586c70e3e)) (q (w 0xbc435687f10ca6 0x10ba329c4670902 0x194c403469f86ce 0xe541d387f90bc2) (w 0x2b7c1bf857d0b0e 0x12ac2c285110092 0x1f04032865912ae 0x196627785588ca7))) (q (q (w 0x9ca256c1930959 0x6340dc42738322 0x12c60c984b08373 0x7e2138c19104e1) (w 0x63c0fd41f9831e 0x6ee0c681ba83f7 0x9ba13ac19104e9 0x644136426f8322)) (q (w 0x1ab60c8890a84db 0x13a20f4c18703d1 0x12e42cd44e9896a 0xd961a383648b37) (w 0xe2a1c6c3490719 0xd241c4438b8692 0x13ae25a84ea8713 0x1672276c4b509d9)))) (q (q (q (w 0x12e42cc459d8972 0x97e0c4825e8b33 0x6aa12dc18904b5 0x12dc29541ab830a) (w 0x149e25b85268a57 0xffa201c34b0805 0xd2c20043ff8696 0x79e0c381e68803)) (q (w 0xd8a0d6c1850359 0xd1c1b04363868e 0x129e0c584a686c3 0x12a2252c18b0949) (w 0x123445944a98316 0x1cae2408a3a8d63 0x290a12ec18904b9 0x120c4a547c18692))) (q (q (w 0x242e1a48a1a9167 0x29aa4a5c48512b5 0xd2c514495b8902 0x231e24388c69437) (w 0x2514c4811481 0x17d400045f38be6 0x17ae2f580008beb 0x22f6c5ed0001)) (q (w 0x187c0cc40018bde 0x187e31081988bdf 0x662310c6230331 0x189c0cc46238c4a) (w 0xa1e32382868333 0xd42312c66f06a1 0x19fc1be43518ce6 0x179639a85e486fb))))) (q (q (q (q (w 0xdf2143c723050d 0x1b1c304437d8e2e 0x184636386108c13 0x1b2a309c66b0c25) (w 0x1c6c33c46278e36 0x18ae38d862a8c8f 0x1a0a319c71b0c65 0x1c742f5466b8e3a)) (q (w 0x187e38e861e8bd7 0x1b32312c71d0c49 0x1c442f6466f8e22 0x188638886208bdb) (w 0x18ba155c7110555 0x1bc434a462f8de2 0x19e637886dc8ce7 0x188a000c6f10001))) (q (q (w 0x1bc41a846238de2 0x183e35d860e86a3 0x1a6a33fc6bb0d0d 0x1aec2f946838d76) (w 0x1a1e35d8ad48be7 0x191231cc65d0c71 0x19742fa46458cba 0x6360c6800e8beb)) (q (w 0x3a0cdc19b001d 0x60c00741938326 0x63e0c7800e8307 0x3a0c8c191001d) (w 0x1f64007465d8f42 0x1a6e3f2800e8d2b 0x3a35dc7e1001d 0x1fa400746c78f02)))) (q (q (q (w 0x1b363ee800e8d97 0x68a007c73d001d 0x2c0d14007800e 0x3600681a28017) (w 0x12920d1c34d094d 0xd3425444a5869a 0x68e25981a2894f 0x129a252c4b30949)) (q (w 0x124455b44a78966 0x1b762488a5c8953 0x25c0c8836d0819 0x1c461c08ada8de3) (w 0x64238bc0f91529 0xf3238dc00b000e 0xe9c1e6471d8726 0x1cd618083408e47))) (q (q (w 0x15fa39ec0f90f05 0x157a3c0c40d012e 0x14e427c47a18766 0x1f76464865e8fb3) (w 0x1e8a3f0c6f70aa1 0xcbc3f747e5865e 0x17cc32147e98f46 0x29061c9896e9477)) (q (w 0x290e18080f505cd 0x286a52ec38f0799 0x4140f34a6b806e 0x28943738730952b) (w 0x179a55bc7ff1002 0x1a1c4a88637152a 0xe41ae83550406 0xf14281850908a2)))))) (q (q (q (q (q (w 0x23cc34686e70d8a 0x1efc3f987fb0e62 0xc3c2fb4a958702 0xd741aa866c95ab) (w 0x2566181895895b7 0x140a38cc3ef0e31 0x1f741a24adf8942 0x2486490834295c7)) (q (w 0x1032572c4a112a9 0x72c2fb4ae78122 0x2bae4af87f495d3 0x2c006800712dd) (w 0x2bbe1f7858095db 0x78c46c4af18492 0x200428f8a7a95e7 0x13bc5184af58ffe))) (q (q (w 0x1474114892095ef 0x248627785590ac2 0x25ba57cc51f0fc1 0x2bf621b8afb86da) (w 0xe2257fc5591001 0x116a580c505007e 0x242a581c0f307de 0xd4c1e24b0587fa)) (q (w 0x2c2653785d2960f 0x1aae28f83810d55 0x174a3eec7dd0681 0xd4c2124b0b8ad6) (w 0x9545274b0d87a2 0x176c28e854c949f 0x2c4601b8450961f 0x1b7a589c5870add)))) (q (q (q (w 0x2b942d84b158d0e 0x1a1c3764ae58ade 0x1b6c27446ed8a4e 0x1b8c5124b178c3e) (w 0x1b8e2c484a31186 0x10c4544808d12dd 0x115c22d80471633 0x2c761a989a89637)) (q (w 0x29b258fc4550799 0x149446c4a6d8a3e 0x48408f896e9643 0x2c9628f854c9647) (w 0x116a38bc5ff0e2d 0x12a45584b2781e6 0xfbc1bf84569563 0x24fc3478425078a))) (q (q (w 0x10c2594c93111e6 0x161c2e14b2b87de 0x17a2597c2b3165b 0x16245554b318b0e) (w 0xa5c2f04aab8b0e 0x2cd614b85a69667 0x51c0a180870141 0x16c426c8558966f)) (q (w 0x1c0c45c8ae49673 0x1782572ca7f1262 0x286a59ac5db166a 0x1424454835d0072) (w 0x1efc3fd8381152a 0x1a3c53186e507b2 0x12ac5704a9591e6 0x1b3c0d18a950ffe))))) (q (q (q (q (w 0x125c27284650d0e 0x23cc45c891b0b62 0x1fcc3fd87f71262 0x1fd41ec8803100a) (w 0x19ec1b24a958976 0x22a427280190c4a 0x23cc45c868f0b62 0x24a42284ae19262)) (q (w 0x1fc43d181031182 0x2b8259dc327065e 0x20043f987fb08ca 0x106c4028a7f0976) (w 0x100259ec7f90702 0x19f434e8365069e 0x6401b80830bea 0x249c454844b089e))) (q (q (w 0x2cf424b86bd0d16 0xf643df87f30702 0x29fc25d87f91002 0x2bea1a7c41b100a) (w 0x102428888e90732 0x1ffc03286530956 0x201453f8a95069e 0x1fd43fc88011006)) (q (w 0x8a403888a4869f 0x14741db83af0aa2 0x246c379849715b2 0x20041ec88f31192) (w 0x22961f7842e8cfb 0x2a56454844b06a6 0x144257dc68b124e 0x161c33e4b3d874e)))) (q (q (q (w 0xd3e3fc87f5069e 0x8a41f68acd0685 0xbec59fc55b0ab2 0x2d0e1e985589683) (w 0x14aa5a2c53915b1 0x14245a3c5030406 0x2d2e59e89b29693 0x118c29c8b410bc1)) (q (w 0x2b7e28e8ade9683 0xf4c5a6c5390ab1 0x16c426c8b41092e 0x23cc33488b91236) (w 0x236a5a0c5e51262 0xfb4333873f1236 0x15641e98559167e 0xbec1908aed09e2))) (q (q (w 0x14e456c85e10b46 0x236e234878308c6 0x8a45a7c16d13f5 0x11ec17d855f0f06) (w 0x14e42ed85dd075a 0x2d4e394840096a3 0x2d425a0cb411009 0xd3c5a08587168a)) (q (w 0x17821a7c8070ff2 0x2b92534c46314d2 0x1ec2fa4ae59556 0xe042838451007a) (w 0x242c58885f49683 0x2d04252857500fa 0x19dc3678ae50a3a 0xd7423184650d0e))))))) (q (q (q (q (q (q (w 0x108424b835b06aa 0x2574372891b083e 0x298c479893f0e06 0x1fec40083d91262) (w 0xfdc3fa87bf0fe6 0x118c59a490b8fee 0x285a572c5390aca 0xef424b4a178702)) (q (w 0x257448d841f0896 0x24c453188f3127e 0xfdc4858ae51623 0x2d0640287f50fee) (w 0xd96454801906c9 0x1fc417d81ff05d1 0x163450385df0332 0x118c3df87fb0b0e))) (q (q (w 0x2d14221856e968b 0xd941c08447094a 0x1894343867b0d9e 0x154426d84e709ca) (w 0x11943f987fb0a9a 0x1c0c2f285ff07b2 0x1bcc479868f1262 0x147459a43659192)) (q (w 0x20142b28365168b 0x13425aac4630836 0x16dc48184d9034a 0x1fbc4ce87f104aa) (w 0x2d5e3d1832f0656 0x20025acc5651669 0x2d043fa8b5515ca 0x2d5648d849695cb)))) (q (q (q (w 0x16c45adc1cd09d1 0x159c5afc8cd16bb 0x2d2449888b90946 0x189415586db0dd6) (w 0x1b941c08a1707ea 0x29d421a4b4994c6 0x13645ab85b70992 0x14b42ac84f902ce)) (q (w 0xf4c1ea8b490ffe 0x194445c891b092e 0x179449888f31426 0x200440387f30ff6) (w 0x1fba53ac8051542 0x2d5e19787f104aa 0x1fd45a08ae514e9 0xfdc5884a75900e))) (q (q (w 0x1fe453a834e95cb 0x29d60648430869f 0x11345a0c0f302a9 0x1e8c0648a7507de) (w 0x257448d849b02ce 0x112a5b0ca6311e6 0xfbc5b1c51106fe 0x20025b2c6530956)) (q (w 0x106c4854b679542 0x1fd4400880506ca 0xd962318565168a 0x19f455e858715c1) (w 0x20043f987fb1192 0x147403287ff0702 0x242e401841b100a 0x1ffc17481e112ad))))) (q (q (q (q (w 0x2b842ff8381088e 0x11943f987fb0bca 0x161c17d8a7f0976 0x29a456c85e10fe2) (w 0x200c21d841b1216 0x2d9c231846506ca 0x201c3fa88051002 0x242e29c880686cb)) (q (w 0x161c3c1831f0bb9 0x136457685b102da 0x157c2ac82430482 0x125c1e983db0e7e) (w 0x24c4509891b1172 0x242c55ec80711e6 0x5c424c4ae1900a 0x2da65b284f8968b))) (q (q (w 0x1fd25b5c24115d9 0x1fe41a7836515c2 0x2db629c8b3495c3 0x136459f4b6f8aca) (w 0x24c433488b90b62 0x17842c382fb0bca 0x2b84231890b15b2 0x1fe4402834f06ca)) (q (w 0x2884228434f900e 0x2b860b8876086cb 0x2cfe24b83d51691 0x16ca5a4c1710681) (w 0x2dc62738553038e 0xd3a5b9c4671541 0x2a8c5b984410776 0x2dd61ec88f31236)))) (q (q (q (w 0x10d421780910821 0x2de6375852696ef 0x2af6403852d1579 0x173c5bdc4d91395) (w 0x2af42c48b7d8b62 0x298c4a689311172 0x23cc48d849707a6 0x7342918198957b)) (q (w 0x16c42e785d304fe 0xfd42c48a110d0e 0x2af43ff8a17167e 0x22e44a6849707aa) (w 0x23cc4988a631236 0x20143df87f30ff6 0x15c255ecb751002 0x3340dc4b3f8942))) (q (q (w 0x28b43b04025804a 0xf4c1ed873f02f6 0xeec1a78157093a 0x2014479891b0882) (w 0x2dfe0ab834e945b 0x24c433488b91459 0x119c23487830bca 0x28b65ba8801157a)) (q (w 0x1b3a55ec0cd0869 0x1a0e0d184010d06 0x242a5bac0651005 0x2e0628e84150b9e) (w 0x125c04183d516a6 0x25744a6891b089e 0xe0450b8a6311e6 0x1fcc3fd8b750ffe)))))) (q (q (q (q (q (w 0xf4c5b44b758836 0x23cc4ae891b092e 0x28b44018b7514c6 0x2ce25b4caa11002) (w 0xf4c1ea8b53082a 0x246c22784970106 0x298c47988b912ba 0x1ffc1c08a171262)) (q (w 0x1fec20d8b7516d2 0x200451688050fe6 0x12ac56b4b399542 0xd7400a842296d3) (w 0xfbc329880296eb 0xdc2f34b839622 0x125c1ea895116ea 0x24fc4ae891b089e))) (q (q (w 0xe044988a6311e6 0xfe41f88b830ffe 0x1fec59c87f71622 0x28b651687bf0fe6) (w 0x55259cc1670fc9 0x2e160ba8b838192 0x166a5c3c4ab0a21 0xd3a5c4c5b70502)) (q (w 0xf64479891b1546 0x119c22083bb1002 0x2e242d8434f945a 0x242e233890a9547) (w 0x12741a183d313e1 0x161c2d884d916fe 0x242c2f08ad905f6 0x23cc33488b91236)))) (q (q (q (w 0xeec1a785e51262 0x201c2318441100a 0x22a21a7ca2d08ce 0x17d2485c41f0886) (w 0x27c61ea867700ba 0x70c009829f0355 0x13841be84c50b6e 0x1fec317835107aa)) (q (w 0x70e45c89db0fe6 0x9fc343830f0331 0x16c42e881cd09c2 0x1a6420185891422) (w 0x147429c88070386 0x22e43df87f30ff6 0x1fc2098a63129a 0x24c449f841f0846))) (q (q (w 0xf4c27c437d86b6 0x542fa462f8976 0x18bc516c3c50076 0xd6c211841f00fe) (w 0x19dc3f987bf0fee 0x201c2c485b109c2 0x1a642018565166a 0x104c03f837d0386)) (q (w 0x22e4347841f0846 0xd6c49888f3127e 0xd3c40287f30ff6 0x23320e1c7f708c6) (w 0x13a40cb81cd0b36 0x1a1c36d870d1546 0x65e49888b90c4a 0x9dc18682c70331))))) (q (q (q (q (w 0x90c5768343068a 0xc363df87fb0452 0x107c211807f0805 0x1ffc28183bd06fb) (w 0x200c274c1a300ca 0x2d74508459b8a3a 0x1b3c34b859b0b12 0x189434389510db6)) (q (w 0xf5429c880708da 0xd3c40287f30ff6 0x24fc0e185430fee 0x298c37289311172) (w 0x2d405987e88b37 0x108c1fd8a2c8c5f 0x1ae41558355083e 0x55235cc4730d6a))) (q (q (w 0x5343d187e98226 0x100c516869c96bb 0x100e20f842300fe 0x12ac3ff83c30a05) (w 0x24c445c83ef1446 0xd4c4018a630dca 0x1ffc1c285028787 0x108431785f500ca)) (q (w 0x19dc36781a30786 0x100c1aa835d0d0e 0x1efc3f987fb1006 0x1b94498893f0ffa) (w 0x1474479868f14c6 0x284419b85d086bb 0x201c236835d0b12 0x20142cd849d0a72)))) (q (q (q (w 0x25340e187f7069e 0x1474479891b14c6 0x1b3c34b84e886bb 0x1fec1ea868712a2) (w 0x13a6401851d0fe6 0x166e1ea83550805 0x18be49888b916bd 0x288e052815716b9)) (q (w 0x172c1e18a2d8842 0x1e0c1e0849d0c5e 0x1a5c23881a306fa 0x25440cb86db0d9e) (w 0x150c3fd86250d0e 0x166c3fc891b0ffa 0x24c449f88f30d1e 0x18ba0cbc7f30f7e))) (q (q (w 0x108a1e1c6250db6 0xf541aa849d1446 0x11c42c487830786 0x65c2b28b35100e) (w 0x1fe440287f30ff6 0x150c3fb8463069e 0x246c498893f0386 0x2bb20cbc35d11e6)) (q (w 0xc8418f84d5039e 0x17841a984d90ab6 0x1e0c403841f0b62 0x11bc2368413082e) (w 0x24fc45c835d032e 0x1fdc23188051262 0x2e1a0cbc1c30ffa 0xe8422e41c3872a))))))))) (q (q (q (q (q (q (q (q (w 0x1ca41be435d8236 0x288e1f786528e53 0x2d7e4018b5d883e 0x16d2186c2410619) (w 0x25ba5adc5b116b6 0xcac0fc40918122 0x15bc2508513041a 0x116c22e83ef0742)) (q (w 0x12740b387a30226 0x2dfe2ac855b07a6 0x14942a882050ba1 0x12942b882790332) (w 0x16c427286870d9e 0x1c0c2c48a1116e2 0x298c4a689311172 0x16c25b8c73112fe))) (q (q (w 0x22f25c4c54d0b96 0x2dc44018b5f06a6 0x1efc3f987fb09fa 0x2e2e3fe8931127e) (w 0x79a5c6c33b1421 0xe140ff8199120e 0x2e340d18ab70a0a 0x2e2c3ff851f0aa2)) (q (w 0x253437287bf0ff6 0x2004398897f14c6 0x1a1c31a84db0d9e 0x136427384e50556) (w 0x1fcc3fd846d1712 0x1cc44bf89311172 0xf64479891b093a 0xcec2a84b899002)))) (q (q (q (w 0x1fec0b686b89717 0x2bb235cc7bf0fe6 0x24fc35c4b8f863e 0x246c24e868f1262) (w 0x11ca35cc3d911e6 0x5b435ac2ab0d6a 0x2e4e3f987fb1723 0x2e4a5cac3ef0af9)) (q (w 0x1efc3f986b90b36 0x12743478931127e 0x20041ec88f31236 0x20143fb81971712) (w 0x28b43c146b9869e 0x127435c846f0826 0x24c4479893f1236 0x1fdc0cb880107b2))) (q (q (w 0xffa0cbc34f0ff2 0x1ae62b8856f010a 0x1442516c4050ca5 0x2e4e2978b89872a) (w 0x25ba5bfc52f16fd 0x115c22e84070236 0x12c4267836d172f 0xddc1e2837f16fe)) (q (w 0xf0c2d883d509b2 0x1fcc3fd85650b12 0x1a3c49888b90e06 0x12ec2a188f31236) (w 0x2e66065843696ff 0x2c644b7843f06da 0x115c22d8397022e 0x20145bf8803080a))))) (q (q (q (q (w 0xd3c3fc819708c6 0x2dfe238878308da 0xc3c2e882090685 0x1fec24a82c50332) (w 0xec1c64b9b8f7e 0x12f4251838d878a 0x1a1434b8b9b0d72 0x1384155868712a2)) (q (w 0x28442c485b109c6 0x179433487f30ff6 0x253449888b90e06 0x11b4479868f14c6) (w 0x2e6e1d5806c897b 0x29c011876102f6 0x17405285f5086e 0xf5424a867702a2))) (q (q (w 0x1efc3f987fb07a6 0x44238878308da 0xd4c5cc8760973b 0x2e7424e83c502c2) (w 0x1e8c4b7805b0e7e 0x3cc0898047022e 0x101422b845b06fe 0x2e76238878308c6)) (q (w 0xf541ec84bd0785 0x162423687f30ff6 0x2dfc25e87fc8787 0x2e74401841b100a) (w 0x23bc479868f1236 0xd3c3fc81970bca 0x147c5c68550897b 0x12f440088c316e2)))) (q (q (q (w 0x200c2c483c3093a 0x1fcc3fd846d173a 0xd3c3fc88050f7e 0x179447781970836) (w 0x246c34789311172 0xf0e398897f11e6 0xf0c403846316d9 0x13945c844bd8aca)) (q (w 0x1fcc3fd85b11187 0x246c24e89311172 0x230c2a64b7191e6 0x1fec5b88aab0a3a) (w 0x1cc44bf84630fe6 0x23cc48d83d9093a 0x2cd428e8b8a9187 0xf6424e88c31322))) (q (q (w 0x20142b284bd1002 0x246c49888b908c6 0x201c398897f11e6 0x158a25ec34f0786) (w 0x2a8c26c8539061a 0x1fec35a86870e1a 0x1b2186c8070fe6 0x10dc21f802302f6)) (q (w 0x1e8c0a880a50756 0x1e0c08b811312de 0x200439f830d08de 0xf541ec83db092a) (w 0x2c64079880507a6 0x118c22d8457008e 0xc363fc8803080a 0x1c5406880cb14b5)))))) (q (q (q (q (q (w 0xf141a984370d6b 0xdfc023830d093a 0x200c202845708b6 0x1a3c48d83c3097a) (w 0x23cc33488ef1172 0x65c23185e51262 0x25ba0cbc34f0ff2 0x14a42a9430d880e)) (q (w 0x101458d43c38a9a 0x14a62788b6a897b 0x246c51a8b6d100d 0x298c47988b9129a) (w 0x2a8440088051262 0x1e0a38ac565032e 0x201c23c88c382da 0x22e44a6891b146a))) (q (q (w 0x24c453188f31426 0xd3c3fc88050e2a 0x1940e14715832e 0x26461a98b5e8387) (w 0x1ff440181c30ff1 0x148c13f85f6946b 0x174c2d881cd0dc2 0x22e4466862f0b9e)) (q (w 0x9fe531894d1262 0x156426c82c70b6d 0xef428185230332 0x1b3c34b81a306fa) (w 0x164c274868712a2 0x28d43ff827f0b2a 0x20143df87f30ff6 0x2a8440087f7069e)))) (q (q (q (w 0x24c445c893f0e2a 0xf541e98a630dca 0x65c479891b092e 0x233419b85d284ff) (w 0x1ca2317ca63129a 0x9fc1ad862f0b26 0xd3c40287f30ff6 0x24fc50987150fee)) (q (w 0x246c24b83d51262 0x267213fc19711e6 0x233438ac1670fca 0x1f942c38b508fcb) (w 0x20044038a130fcb 0x65c402827f1542 0x1c5638a85b484ff 0xe5c04986b515f9))) (q (q (w 0x1b251ac45708b6 0x10bc21b80e5076a 0x1d8451a8a310992 0x28d6202815702e2) (w 0x160451a86530959 0x162440184050afa 0xf4c509862f0b0e 0x18be479891b092e)) (q (w 0x2db251ac4751365 0x156252dc56508ea 0x1f9440345d78bae 0x125c1ed873f0c5e) (w 0x20044798a131236 0x9fc0cb88051542 0x12620cbc34f0ff2 0x247424c427f922e))))) (q (q (q (q (w 0x1945c3434f8682 0x1e0c06287e88c5f 0x55c0b8816d0ec2 0xc045a747e58f46) (w 0x2aae1d38b868fd3 0x54257ec36d0869 0x197c1a2491f923e 0x117404a840e9633)) (q (w 0x1604079893c969f 0xb1c4824b6d88b6 0xc0c4584b718462 0x2e2e1ad841e96ff) (w 0x1ff25c6c3ef083d 0x8c419f4b91917a 0x16542c98b21058e 0x2caa5cfc5d50ba6))) (q (q (w 0xfbc2b94ba1814a 0x22e45be4ba388b6 0xdfc22e4b7d929a 0x23344d88340974b) (w 0x2e9e297855e9363 0x23425d4c91b0939 0x2eb64008bab87b2 0xe840aa80c50121)) (q (w 0x1d84089845b08ba 0x55c0b681710f06 0x2a4c15983408123 0x11dc3c14baf8b86) (w 0x7841724bb182da 0x1fbc28e82550a26 0xcac19786010fe2 0x298c32a87a31526)))) (q (q (q (w 0x14425dac4af1767 0x161c2e04bb78766 0x25341a085d30566 0x126c36486bf0cd2) (w 0x7a2490c92107a6 0x7fc5dcc6210c6a 0xd0c01e81c7056a 0x19a417282e70682)) (q (w 0x95453185e50caa 0xcac19787f10fde 0x200c3df87fb1526 0x2eee40384fd0f46) (w 0x2eea5dec0d115f9 0x24825ddc7a30122 0x2a4c5da892189de 0x126a5dac803032e))) (q (q (w 0x2f061ec8bbf919e 0x118c4038bb51002 0x2ed65dd8bb11776 0xc8c08983a508b9) (w 0x15642ad85a5042a 0x14b44d984ef0bc2 0x65c3d18bad0656 0x2e262968b889777)) (q (w 0x1fbc12a830105cd 0x2f0e195832f0fe2 0x23cc48d8b8914b1 0x2443fc8bbb095e) (w 0x2ed423a87f90f46 0xe944bd40918ff2 0xa459181b908ba 0x13bc26784d1065e))))))) (q (q (q (q (q (q (w 0x2c5658a84ea976b 0x2eb60cb8bb51759 0x9541738b030ae9 0xcac19787f10fde) (w 0x140a581c7a31526 0x19545814bbb8b96 0x128c4988a630e06 0x1fe45d68bc58ffa)) (q (w 0x2eb640387ff0f46 0x17525e3c42708b1 0x11c4184849b122e 0x12c45d68802922f) (w 0x2ed45e24bad8122 0x1e8c0cb83d91002 0xa8a5e4c8070ffe 0x1fbc2b481a50676))) (q (q (w 0xcbc58184d10ba2 0x154426c87a31526 0x19544a6897f0a9a 0x298c398864d0e06) (w 0x1ffc400851f1262 0x201c3d18197176a 0x201c3ff8bc51792 0x12c43fc8803175a)) (q (w 0xa40dc4b038122 0x133c197897b175b 0x176a5dac4ef09a2 0x15c42c38bc58a72) (w 0x2d5e1958b569793 0x11741f7837f1379 0x2d5c5e449bd88b6 0x1ff425189310e06)))) (q (q (q (w 0xf4c1ec8801176a 0x133a5dac1970ffe 0x23425d6c4d1175a 0x2ed62588803176a) (w 0xfbc2b985871411 0x2d5c591845b08ba 0x24c438187a30fca 0x1e8c5818bb51006)) (q (w 0x1cfa581c0910ff2 0x5cc2ad8bad0486 0x2bd428e84ef1242 0x1e8c549832f0c02) (w 0xf6457b88008c03 0x18040cb4b2387a6 0x282a300c80708c6 0xb9c2ba80f307de))) (q (q (w 0x2a4c1958b570fe2 0x24c438184a30f46 0x1ffc3fe8a630caa 0x284a300c8070c02) (w 0x118c5094bb582da 0x11e45da87829793 0x12c458184630c02 0x2463fc88030122)) (q (w 0x1562300c4ef13c1 0xabc5d64b03874a 0xabe2688ac10b8e 0x2ed629783ed0ab1) (w 0x65c277805b0e7e 0x2f360b3849a9797 0x20045e7c3d91181 0x2f2e479891b1796))))) (q (q (q (q (w 0x2f461fd80b30849 0x27c25e9c52f0a21 0x2f4420f83c507e6 0x2e4a4f8c35b16ea) (w 0x53424e4bd5895e 0x23cc48d835b1652 0x1ad424e414d87b2 0xe844548353086a)) (q (w 0x153428e851106fe 0x2ca61ec89e109b2 0x10e43b081610939 0xf640a687f71652) (w 0x1ff42578bd51002 0x1a344bf891b1796 0x2440cb873111e6 0x1140fc414d8ff2))) (q (q (w 0x2f2e23684969653 0x13bc5ebc3ad1461 0x2ca25edc19717b3 0x2f6c5ea42f585ea) (w 0x174c59783409653 0x2f5619387f10606 0x5342318b2916cd 0x75c576414d8ff2)) (q (w 0x156c2d285c7042a 0x14b44d984ef0bc2 0x2d3e5a784569653 0x17825edc29115d9) (w 0x17825eec5351302 0x246c4604bdf8a66 0x2f8e1ec8be191e6 0xf4c49bc9370939)))) (q (q (q (w 0x15640b382fb0452 0x14b427785e10ab6 0x2f9e5f1880097cb 0x146a5f4c19717ca) (w 0xbd622e8bdd05ea 0x2fa42578b8917cd 0x2e260a687f90122 0x11e43c1815d1791)) (q (w 0x1fe40a68b891793 0xc34217414d8122 0x2e261818340861b 0x2f9a58ac1cb1629) (w 0x2fa60cb86018c02 0x101c5f5c11708b5 0x1e0c5cb839712de 0xdb44038a1308e2))) (q (q (w 0x65c25884ef099e 0x2fb61818342972f 0x10e43b08161172d 0x65c1dd84ef0e42) (w 0x15325cbc4b117d2 0x10e446486f312aa 0x65c1dd81610ec2 0x200428f8bab07b2)) (q (w 0x1ffc2588be9172e 0x1742f34955900e 0x15c25cbc61d0102 0x17dc0f3859104a2) (w 0x2fa63df87fb0c72 0x19dc236858f0b9d 0x15440ff84df17d2 0xe1452485050a9a)))))) (q (q (q (q (q (w 0x200455b83d90a3e 0x1bcc25187f30ff6 0x24c438188c90e3e 0x2fa63ff8a630dca) (w 0xd6c1de8bbb0d71 0x254436f86970d46 0x284c1ea846d0d0e 0x232435e84a3093a)) (q (w 0x1b94498870313b6 0x2fa42a1816714c6 0x1fec40389550ffa 0x200c0cb85ad0fe6) (w 0x5343ff80910ff2 0xabe27782ae8d47 0x1ae6353868f13e1 0x117c0798a0d1561))) (q (q (w 0x15bc1f786b906fe 0x13642e385bf0b0e 0x1fcc3fd835b0982 0x13024aac61b0f7e) (w 0xfbc1a9856f13d6 0x18740528431086a 0x25543fb89bd01e6 0x1c0c4ed88f3032e)) (q (w 0x128c53186e51262 0x65c15787fd02ce 0x25564f98340855f 0x12c435182af14b1) (w 0x1af440187f90122 0x59c0a687ff1192 0x14e458142af8122 0x133c390842708ae)))) (q (q (q (w 0x16e458749eb89de 0xb2c2e049f189b2 0x27ac5f349f38b4a 0x18c24f5c1970776) (w 0x71400d81ab0be6 0x2f4436e8423070a 0xd6c35c84c1098e 0x128c3df87f30ff6)) (q (w 0x104c33b41c58d4e 0x1742b783d50bea 0x127450980a9014e 0x176c0b3861d0b0e) (w 0x1af43df87f30ff6 0x1ae649887031192 0x1ae40b0853914b1 0x10e44de876101e6))) (q (q (w 0x1c0c37281c50fee 0x24c453186bd13b6 0x1ff425188c911e6 0x65c35182af13d6) (w 0x12c404887f91006 0x2f82157c14d0ffe 0x2e5a351c1971646 0xd4c1af8435014a)) (q (w 0x13641ea84c112a2 0x15d44f0849b0b1e 0x1e0c1f7815d0ade 0x7143fb8477153a) (w 0x24c435e89db0e06 0x1ff425188c911e6 0x1efc3f987fb0d46 0x1ffc40181970776))))) (q (q (q (q (w 0x2a32351c80708c6 0x1ae623181971646 0x7143b084390fed 0x24c450989db02c2) (w 0x1a8c35c87fd11e6 0x118c3ff8803032e 0x1fe40a682af1792 0xe5452240918122)) (q (w 0x169418b85de829b 0xabe2a485d4838b 0x17bc351c63303cd 0x24c4381856e8d73) (w 0x201c2338ae493d7 0x29d2506c8030122 0x5c42ba876107de 0x2ecc5ab8a130942))) (q (q (w 0x200c49887030f46 0x1fdc403809108ce 0x65c3008a59941a 0x28641bf8bd28c03) (w 0x201c1dd8a9d07de 0x2f32546c4af0122 0x1804546880107b2 0x1fdc52c88c90d7a)) (q (w 0x2444038467141a 0x283616585c28c03 0x2b3a52ccac115d9 0xc842f04a8d841a) (w 0x2442567c5351563 0x2ca42778b0f875a 0x16fc2528b129653 0xf0c34384d90d9e)))) (q (q (q (w 0x1fec232890b06aa 0x12ec2e484fd0fe6 0x2ca440083d907ee 0x1a3c353870315ca) (w 0x232447989310de6 0x18044018091032e 0x2ca65948196972f 0x2e3e2ef8a05171d)) (q (w 0x232432f853312a9 0xacc169876102e2 0x169457684f30b8e 0x11a43c18acf171e) (w 0x2d843b0495588c6 0x1af424d815702e2 0x2e5c3fb89551192 0x20041ec81970122))) (q (q (w 0x2bb24aac6011652 0x13642e389f3059a 0x2ca628e85350a9a 0x171a5b0c3f71715) (w 0x14b427a855b03ae 0x9ec25f85709717 0x5c411683410332 0x171c15982d30ec2)) (q (w 0x15343f7868709b2 0x14745948a490aa2 0x6f43df87f30ff6 0xba225fcb8b1002) (w 0xe0c223863303d2 0xd5c45188a90dd2 0x171c26c83c30a9a 0xd041a182b3045a)))))))) (q (q (q (q (q (q (q (w 0xf6423287f30ff6 0xb4c01780ee8707 0x1e8c3b0873f0192 0x55c0b3817102e6) (w 0x17843f882fb0706 0x20041ec84bf14d2 0x161c2d28aed1716 0x2b3c5b087f7171e)) (q (w 0x118c23284690f06 0x18040cb85c909fa 0x1a3c46486f30cbe 0x1c0c32688f30d4e) (w 0x24453186551262 0xe0e4aa87fd1006 0x26cc10685a515d9 0x144c1d283a70abe))) (q (q (w 0xf0e2968b8b0a22 0x111e57682d315c1 0xe0c25783c316cd 0xe0e0cb860112aa) (w 0x154a1e1c20d0489 0x67c2d444bf92b2 0x2bc3f7460189ee 0xdfc28c46338ec2)) (q (w 0xb3416986329147 0x147c2b385e88c67 0xe044008ab707b2 0x200c0488467142e) (w 0xf433645e98ffe 0x1304284835f06ae 0x17a427787fd0946 0x1b144ed86e50e56)))) (q (q (q (w 0x24c453183f507fa 0x1fcc3fd8a1711e6 0xe0440181970f7e 0x136404884670ffe) (w 0x17a44f081968bd3 0x17f24aac383100e 0xc8457645fd87a6 0x1e0c2f08959863e)) (q (w 0x2a84594c46308d2 0x20041ec854d0a3a 0x25540cb84ef09e6 0x24446486f309b2) (w 0x7941fe85f4971f 0x29a433b87f106ca 0x1efc3f987fb08ca 0xd96281851d0a12))) (q (q (w 0x1fdc1b288a5142d 0xd4c1ad835f06ae 0x2e3c3fe84a30982 0x1b144ed87030dca) (w 0x200c479893114c6 0x2441c187ff0702 0x2962452c4d912aa 0xddc58a4a598a76)) (q (w 0xf6445485510a9a 0x1fec28e8a591002 0x296625d85ad0fe6 0x156426783d3160d) (w 0x2ca40e884d2960f 0x2c1c40088a906a6 0x16fc2e385a514b2 0x2d243b04b2988ca))))) (q (q (q (q (w 0xb6c12a87ef059e 0x171c2c382b30ae2 0x147453487f10b7e 0x1ff425185030a12) (w 0x1a3c38186e51652 0x24c4531865f0de6 0x12c440188c911e6 0x2441c187ff0702)) (q (w 0x2ca6452819712aa 0x2a54583cb071001 0xfdc1fa87f714b2 0x285c379868f0d8a) (w 0x12c440188c911e6 0x2441c187ff0702 0x22942df85a51652 0x42252cc955032e))) (q (q (w 0xbe430786750e5e 0xb843f881e70c6e 0x16fc2c385710492 0x3cc0f08203007a) (w 0xff422785030a12 0x285c36287030dca 0x128c479893114c6 0x22945948a590ffa)) (q (w 0xe04401819712aa 0x42604883830ffe 0x256a0f3c3f51609 0xe0e21c876102e2) (w 0x200c0cb8ae50fee 0xff604884670212 0x1b233ac30313f5 0x25642ef472f82ae)))) (q (q (q (w 0x229623184690f06 0x118c2348acf0f05 0x1e0c4ac85e292ab 0x153423184690a3a) (w 0x200437983d91542 0x16e427784f31192 0x201c084809109b2 0x2f9252cc19707fa)) (q (w 0x2f8c4008911075a 0xff44038a59032e 0xf644888800952b 0x5c44684b0587a6) (w 0x65c08484390ec2 0x41c3364b29960a 0x114403d80bd06aa 0x1a9c3628421083e))) (q (q (w 0x128423285750e0a 0x1fdc39083f715ca 0xcac3f787f11652 0x2a543d1832f16ae) (w 0xeec3df87f30ff6 0xff440388030122 0x14fc583407b94b2 0x2b141a98aed1152)) (q (w 0x201c0cb89f3099e 0x23cc3478a5907fa 0x27ce1e9856086ab 0x73c45483c51002) (w 0x133c2688bad06a6 0x12c4479868f06aa 0x298a03dca5900f6 0x12842ba83558e02)))))) (q (q (q (q (q (w 0x2ca43fb872107ee 0x1ffc54a87a316ae 0x2441dd807b0702 0x29641fe88071006) (w 0x1d8456c8b4480f7 0x232435e84390a66 0xff440385b90122 0x2d1252cc1970212)) (q (w 0x13041af835706ca 0x17a41c084a3100e 0x1af426c8a590ffe 0x1c0c4ed86c51192) (w 0x1d8453186e51262 0x1a9c5b087f70872 0x24403d87fd11e6 0x17a608481971006))) (q (q (w 0x2c1452cc1710939 0x232435e83fd100e 0x2d843fb84390ec2 0x1ec3fe88f30d4e) (w 0x4240cb88030122 0x2a443fb45e98bd2 0x1ff447986a716c2 0x424401809100f6)) (q (w 0xd5c1b24109832e 0xd7e251838106be 0x131c1ea801706c9 0x201c084835f078a) (w 0x1ffc1c084a307fa 0x276c38186e50bd2 0x24c4531868f0d8a 0x24403d87fd11e6)))) (q (q (q (w 0x109c329407b9006 0x24645e84ab0e42 0x1262084c3d30abd 0x1684506435f82ce) (w 0x157c120873e87fb 0x2eb22f4c3d307b6 0x102c2c24a0d9582 0x1945558ac2952b)) (q (w 0x2c1623a8ac295cb 0xc0c4904b0780ca 0x2ca61ec8b3a9243 0x2bb259dc21b0bbd) (w 0x14742ee4b618a7a 0x230e4ac88c2971f 0x115a5cbc0ab02a1 0x10145d9c3b30752))) (q (q (w 0x1bec0b68ba89777 0x25641ec89f10f06 0x1bee27784f31002 0x20042be851f1661) (w 0x2a7459184ef0992 0x201c3ff83bb09b2 0x1d824f8c42f08c6 0x65a52cc2cf14b2)) (q (w 0xf545354b238706 0xe0424b8b750e56 0x1ffc35e86a70d8a 0x1fec32988c911e6) (w 0x2c441f7807b0f7e 0x29ae2338b230fee 0x2c441f7865300f5 0x1a3c5ce8a8a9623))))) (q (q (q (q (w 0x232447986bd0c36 0x1fe40cb84390ec2 0x1302591c07b14d6 0x107c35288dd1346) (w 0xe545c387fd06b6 0x1fe4329806507de 0x2c961ec8b249347 0xd6c598cb8d0af9)) (q (w 0x13bc5bac7fd095a 0x1bcc3538b251002 0x268c3ff88c911e6 0x29ac0cb84d90b72) (w 0x268e59187f700f6 0x1a3c353846d0805 0xf641ad88f31542 0xd6c3998b5c971b))) (q (q (w 0x1ec1dd80910ffa 0x1cce4d18b230fee 0x2f2c2a8859b1629 0xf6428f8b25171a) (w 0x1a3c46486f30d7a 0x2c0a2cdc8f30d4e 0x1f92581c4571766 0xb4c3f781b90176)) (q (w 0x1d8421085c1059e 0x2c0c0b883ef0aee 0x118c201835309aa 0x1fcc24b849d1796) (w 0x1f963fc85650f7e 0x11b41de8b81083d 0x156428e84e90a06 0x1c8425087e507a6)))) (q (q (q (w 0x1fdc2b283bb0ffa 0x100a3f2c7ff100e 0x272c2e74b159796 0x2d761e988c90e3e) (w 0xf545ae846d0e51 0xfbc2be8587162a 0x12ec1ad84ad083e 0x1b942cd88010fca)) (q (w 0x1af438f868f0d4e 0x1ffc46488f314c6 0x2c8c3fb89a30e66 0x1fcc3fd880714d6) (w 0x1ec2b285ad0f7e 0x2b4c3b04733832e 0x1ccc0cb84390a66 0x237426047e580f6))) (q (q (w 0x107c2bf86a50942 0xfbc206835b012e 0x136457286530ffa 0x242a4d1c7f70b3e) (w 0x23cc588868f0d4e 0x268c04887fd06b6 0x1ec0cb87330882 0x2463f287f70776)) (q (w 0x24423189b31001 0x1ccc0cb859f1622 0x2463f287f700f6 0x65c0488b070ff1) (w 0x2a82048c07b0e66 0x13bc2798801114a 0x1ec39981970b3e 0x2a845a888008fcb))))))) (q (q (q (q (w 0x1ec39981970b3e 0x19f417d8a4a9217 0x242c23188db0bbe 0x167c3f285c10566) (w 0x197c03d8733032e 0x2ca4136467d9192 0x229429c819f1002 0x102450b8ad9140e)) (q (w 0x12b42be857f07de 0x1ccc0cb859f0cfa 0x2443ff838100f6 0x1fdc33e8b748fcb) (w 0x167c47986a70fca 0x24403d8733032e 0x1f965dd8b048cfb 0x25141528af10841))) (q (q (w 0x5c41a0865f0c92 0x18cc16687610fde 0xacc1488aed05a6 0xbec10d86fb0b82) (w 0x242c2318ac30bbe 0x1fe43f287f70b3e 0x65c03d87330cfa 0x15f41f78aa48c67)) (q (w 0x18cc3fe84ad06b6 0x19f43fc87e50fee 0x1ec399859f0122 0xf4c4e54091832e) (w 0x1af438f84970b9e 0x161c464863388ce 0x2a8440084ef03a6 0x19f62338091032e)))) (q (q (q (w 0x15343ff851d16c9 0x1bcc36283d9164a 0x13bc46488f31002 0x119c03d819709b2) (w 0x12b45ca8a168df7 0x2a1c3f747338ffe 0xb4457042ad855a 0x50c39e48a595da)) (q (w 0x26040f782110fe2 0x13da108c0f30a2e 0x24450288070cfa 0xeb42af473d832e) (w 0x2294108820d1217 0x13041de849b02ae 0xdfc28885170942 0x1941f7844d0896))) (q (w 0x281439e87330ca6 0x2440cb807b0b86 0x1b1446486bd08ce 0x1ff449889db11e6) (w 0x19626c88070cfa 0x194c1f7857716c5 0x423 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(18,7932883670400454828183),(50,76171329696263985265598543),(61,133052584673359),(72,119308689326159),(132,132506990280785),(149,981886983952629915),(150,117661569892447),(166,139103993348315),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(203,136351119556687),(204,14905419600110310195234),(205,99515601338502),(209,194621209362531),(213,1324087979945549830),(214,1324114368224616454),(220,819750800968704134),(221,1035927981128999046),(225,1094503917571236014),(226,1139547609687875765),(233,1121530463808970968),(243,2332724719933924086383570313297926),(244,1342130966025822218),(252,837765199746654346),(253,1053944578930204810),(264,7018320386933679266253539040264283),(301,11289668611578937106450),(302,282280554095039643588122443794),(303,11289920815357093109778),(310,837769598330101906),(311,1089973376620331187),(312,1089971177462849682),(313,1089973376486105234),(314,1089973376620322962),(319,209463274078240),(323,126034796609696959604080660),(324,833265998635532440),(341,1787984033285210178),(342,458091920386165489243705982998),(343,114852565058365539849044017),(352,1693419988129865753),(362,1121530463741853912),(378,76473229078274415552708782),(379,129206576603275),(390,66196658585723573055340678),(423,423388946534694944),(424,1805998431794692162),(426,3039326),(430,1058466873409249419),(431,193520355475487),(432,12027664488512367419398),(433,12027736546106405347334),(434,276899940508884174517193856664947793233092460054904838),(441,1035945575932575878),(446,846853145309238580850876645446),(449,9187455948035674054747),(452,1486237360290619402),(453,1486246156383641610),(454,827043686533885362014318616646),(481,797232803033186448),(484,120410483581126),(485,114363102478407),(510,1121529912375042229),(511,12470404365078758055954),(512,12470512451469814947858),(513,3813882065134348640283093646355903765662941218),(547,9187311813606145097761),(575,827018908498869183998549639238),(585,113261375897695),(591,209463139762208),(594,194620672491619),(595,194621209395299),(596,10551929453568162258970),(598,15705358563),(599,16242229475),(600,16242262243),(606,8966108532151884112046),(607,37783101295536165739692064),(628,4036900426593899429116311063101504453232697423),(629,13282196222757367775272),(630,13282196226605859799080),(636,1117025214578606288),(650,1058470171138973869),(659,1639371844329750572),(660,72846377854950238275879057),(661,1639378441600868396),(716,13724918087124272185396),(717,1393959929388077113978103660444248706952740898),(718,13724936103172250435636),(747,9335156015712461103312),(754,3539038),(755,14351864145614343323654),(756,8892393588709185429583),(757,14499438098204019736582),(758,14647012050793696149510),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,1697925786780794940),(765,3023169),(766,1932159145416032288),(767,3547451),(768,9298262528115334783206),(772,3514649),(775,3318043),(776,3514653),(777,3547421),(778,3383583),(779,1292566082363932698),(781,3514655),(782,423355959239458838),(783,14499591230488700059682),(784,14647165183078376472610),(785,14794739135668052885538),(786,1769969634775728194),(787,3187043),(788,1139547611231617208),(789,3186983),(791,1094503917571096750),(793,124528251795854173810704475),(796,3350827),(799,3186995),(802,3350835),(803,3187015),(804,3383607),(806,3449143),(808,3547447),(809,133606435078318),(810,3416379),(812,1121528814205984976),(814,711649014735487006),(818,13825720415),(820,3547457),(821,3219787),(822,247613397955916365074981273606),(823,3252579),(824,13892198475),(825,3285329),(826,4612109407373855424544),(827,1837523629186285634),(828,3285353),(830,8523179457114761027663),(831,3318091),(832,3187019),(833,34458149440711615975153682),(835,1824012830304174146),(837,3383631),(838,3481935),(839,3514703),(842,1035908187906162790),(843,3187027),(845,1089951383434608754),(847,1040450275608510671),(849,1751932143837470730),(851,3514711),(853,2535581007247571375893920432644156),(854,837771247731761298),(856,10551947470165694996502),(858,968369587530842145),(860,247605539200120032794440384522),(861,1080944184179867760),(866,3514715),(867,702641815480746012),(869,1116972981198831736),(870,1053922586415644778),(873,194071923425384),(874,72544035462844519069499462),(875,139103993290962),(878,47833453879327),(881,37783396492999086157127754),(882,3416427),(883,3481963),(886,277331515939669829995897307180),(888,8523377662784412475530),(891,3022942),(892,508966138500857936),(893,70428452172009264187662415),(895,3039601),(896,3416435),(897,3449203),(904,826976288808761382545797021775),(906,1693449125524045857),(907,15975443367817631907869),(908,134156726853715),(909,810746350761476242),(910,13960339595),(912,1044962122311319758),(913,14832763087),(914,13892149319),(916,56826809262116390791708873198683078722),(917,1558314196654440474),(918,1711502556964552764),(919,936828446482432033),(920,3473502),(921,4949509652880747011664461785948239),(922,1441184320109936669),(943,684627416971264024),(960,9003105606939157643475),(976,132505983910064),(992,32039412249651836778266630),(994,819735405792378934),(996,837749804301860922),(998,927821796849270862),(1000,963869287847886934),(1002,981864992377716826),(1004,1139547061341700304),(1006,51681073496096),(1008,508966137829654576),(1010,1139547611231641815),(1012,423388946467520541),(1014,1135006073687965820),(1105,1062978719843696715),(1106,9187311810307475963937),(1107,1504246261309063238),(1108,1504264403250921542),(1109,196819561537571),(1110,2629919),(1111,11843233051280771596310),(1112,51681073430560),(1113,391857152744226838),(1114,86447346669393529881427990),(1115,13893189777),(1116,3449209),(1117,207261968826400),(1118,1094503917638443206),(1119,3088737),(1120,23622975519),(1121,1139514621251878945),(1122,8486484160886587252763),(1123,360305564456271894),(1124,3383390),(1125,3088695),(1126,66528238878776),(1127,2891870),(1128,6308888608),(1129,3383611),(1130,232760536037080297983782944799),(1131,1080950781651853342),(1132,247613397955916374972330999842),(1133,626471111014315078527067332699),(1134,3481959),(1135,1914086473058533414),(1136,66527433572408),(1137,544999334170386526),(1138,1058466873409683663),(1139,1445688469694595098),(1140,1117024664487215302),(1141,118211393175687),(1142,1695942),(1143,3547423),(1144,13893156945),(1145,3506270),(1146,10551947485560669921311),(1147,1080949679992578107),(1148,13960339527),(1149,12618509808945588789330),(1150,14631026783),(1151,226505704210464),(1152,1094477525801844870),(1153,1396182408629731366),(1154,1441220604195176496),(1155,14020088512500382261301),(1156,1085493968060866694),(1157,132506990649520),(1158,139104596893867),(1159,2629947),(1160,1139543212648366288),(1161,1121523864993988761),(1162,1139547611231568050),(1163,37782916783059432370339869),(1164,963850593868234838),(1165,3514721),(1166,2892097),(1167,28413151322158912619364374),(1168,616566985867709921997995073568),(1169,119861130018911),(1170,707150362641645626),(1171,3383643),(1172,2892123),(1173,2842939),(1174,1134987379708313724),(1175,1040449725382910154),(1176,3440734),(1177,120960977592474),(1178,139102919450778),(1179,423382349464862752),(1180,544999330613231648),(1181,2629943),(1182,1414228693312036890),(1183,3449175),(1184,2810143),(1185,28412966809682179250143254),(1186,3383639),(1187,2547999),(1188,1117010367546572857),(1189,360331405865566240),(1190,3416445),(1191,1121530462063755417),(1192,1747451636638875714),(1193,1139547611231699122),(1194,9335110942878587396187),(1195,1094504467595583658),(1196,1139514621251879069),(1197,8389353504),(1198,3416411),(1199,127008023118031),(1200,1139547611231748312),(1201,9187528005075795230806),(1202,139104395854000),(1203,1085494517078286505),(1204,8486484121853924925523),(1205,138548934582331),(1206,563001633689305117),(1207,95667310641286),(1208,14362591327),(1209,8633787858466026315806),(1210,8929278060856559296542),(1211,8929278060856559296607),(1212,711649014735487071),(1213,132505111175335),(1214,9150670557827942449320),(1215,3481969),(1216,129206173802669),(1217,120410080493651),(1218,118211460325511),(1219,136351858475181),(1220,3039543),(1221,34758794281953104350126106),(1222,16616688732438838669006218255830958086),(1223,2028404384168011861222355525255174),(1224,103371828443077428936163415),(1225,9298275992726473170974),(1226,132506990542897),(1227,114363102060679),(1228,136349642858551),(1229,1445688469694529562),(1230,100067236061241),(1231,14698537158),(1232,1711436585662636061),(1234,1058466323385409671),(1235,129207784136843),(1236,129207314800838),(1237,1139543212648317098),(1238,129206240657503),(1239,16174932170),(1240,96723400612530075793293344),(1241,1139544862318485724),(1242,86871619919896),(1243,13651108582383788974135),(1244,139102919475402),(1245,1445686270402904086),(1246,7505387898412236316570225952514146),(1247,11678236767),(1248,128653464518751),(1249,139104060407989),(1250,11585073225236054728730),(1251,13355960682153647882282),(1252,1950091627960090666),(1254,132506722107441),(1255,423371354281492506),(1256,1058466323049865370),(1257,14020088508102268911676),(1258,279807093712971690645738094662),(1259,1094495120404332698),(1260,13577366650333239574576),(1261,3449191),(1262,127008023109834),(1263,968389382498336903),(1264,1135044011537268952),(1265,851282596168302748),(1266,120410416431258),(1267,114363102093451),(1268,136904768684149),(1269,522480785271013458),(1270,1914089222441615402),(1271,138555110105277),(1272,343046003006879736731450632602268590260303),(1273,132506721845329),(1274,16175161551),(1275,1612413468148555846),(1276,13825851487),(1277,423388946534629408),(1278,1585329197549879313),(1279,3023201),(1280,1094495120471548054),(1281,1058466322915647686),(1282,136905573990569),(1284,139104597278923),(1285,14698561690),(1286,75264192600716640590938286),(1287,104575551798932479471476767),(1288,563016481593081912),(1289,6308986912),(1290,423388948615282714),(1291,3948026620722459328591),(1292,68725584314442),(1293,247615514129579594972783525894),(1294,1099011915513651410),(1295,4612109407373653966877),(1296,7505387856700126030729720984199195),(1297,133606434783315),(1298,13356005721448725102666),(1299,1121528813870252208),(1300,414381199000338458),(1301,1695815),(1302,1094503916765896878),(1303,856686849419560108616812060701),(1304,132506722214096),(1305,2842718),(1306,1139544862318485723),(1307,86441664356061815668711446),(1308,1040449725517127830),(1309,11326598117525976858630),(1310,13960339531),(1311,190771576406048),(1312,932356734974050438),(1313,1414162721943052317),(1314,139103993348298),(1315,139103993348303),(1316,1657386792527913033),(1318,1292563883072307222),(1319,2332709854981049872613224501952534),(1320,1657386792527921231),(1321,51683153674269),(1322,28412966809694823701012506),(1323,1585318751183118368),(1324,106394659437902622786043984),(1325,1139547061341610099),(1326,14698545359),(1327,3468397745861227175958),(1328,228704727564320),(1329,3407966),(1330,68725785231389),(1331,11437373169657520209951),(1332,9335115453625107456091),(1334,4612208498113751269436),(1335,3121246),(1336,563013732344250460),(1337,1855551773738893372),(1338,972895731106177177),(1339,1585381974108504096),(1340,100616991907901),(1341,563009333358198844),(1342,8966176068551625236614),(1343,8855473078960512729182),(1344,423370803921633306),(1345,1585380881576214620),(1346,28413151371713903562473503),(1347,423369154989801494),(1348,118761685926023),(1349,6308986905),(1350,1062978716555386955),(1351,14026522716),(1352,9187455948035673800796),(1353,95665900724254),(1354,1094498968963268755),(1355,114362766704718),(1356,4169450606599028310096),(1357,1040455772629418119),(1358,1035946675981140174),(1359,133604756594787),(1360,62128715956303),(1361,113652751979878864227467348),(1362,51682885648454),(1363,1657386792527716400),(1364,1896072624640639046),(1365,1094504467595583709),(1366,1562800753918738464),(1367,28413151371725999599738911),(1368,1139540462862180509),(1369,15906496714),(1370,114362498269262),(1371,72544183036799307769167946),(1372,307044495029306091031178526772),(1373,7626493056676983223133022244634690),(1374,972895730301067417),(1375,13208413754460270772294),(1376,1121523315976634537),(1377,1139547611231781084),(1378,1121523315976364201),(1379,1121529913046130869),(1380,8389353552),(1381,15772287183),(1382,11678122017),(1383,1139539913106366621),(1384,7674566194725924208775),(1386,123617277192007761833295906),(1387,1135043461848514770),(1389,2028456387322359815825276063072266),(1390,12322934004626561294410),(1391,1630433372470599754),(1393,51680804995104),(1395,119861130453143),(1396,123616539322239865447612450),(1397,1040449725382639694),(1398,98967724851368),(1399,134156727500883),(1400,134156726722611),(1401,17780452892579304667063722362439794722),(1402,72544183036799307500716092),(1403,1121528813870358736),(1404,4612194984015461744688),(1405,8377170021389043361204896317169738),(1406,1040450275608019079),(1407,1062977069368328304),(1408,896368328807712184897381187659),(1409,1085495068310855890),(1410,1139547611231781083),(1412,563013731404709948),(1413,114852565067372739238002739),(1414,103370795438876117806235670),(1415,1139543212648366301),(1417,1666466560019808338),(1418,32156849903346826643273650172882561767462421413922),(1419,2271889873848535090615370251567138),(1420,226503153811488),(1421,8117553799512282775726),(1422,129207314800711),(1423,986404330831208603),(1424,20771479616325677961960456857401491490),(1426,13577366650333239771215),(1427,120960977616923),(1429,118761685434451),(1430,136903694680181),(1431,136903694131257),(1432,103372160682657725272481862),(1433,1139545411738632373),(1434,1139547061408858332),(1435,66497856865312223794495628),(1436,12282347553),(1437,1139544862049927341),(1438,129758144512221),(1439,1666456664482406450),(1440,87971601760283),(1441,132506990739537),(1442,193520355475481),(1443,901329760961728956335557001259),(1444,175925887434777),(1445,9335151512113102282978),(1446,139104396050640),(1447,1089992070801309898),(1448,9335151512108940378204),(1449,282280555275775397087674908690),(1450,235851553144912),(1451,95668182868019),(1452,1139547061006073971),(1453,113652309244507547402813512),(1455,103371828330454451560833094),(1456,1085497814405202088),(1459,1080959574389522511),(1460,9298276039463637147858),(1461,8892141388779387945105),(1462,777500098112323837167787278395),(1463,1139547061341618291),(1464,11806479223655571611689),(1465,563012082137260111),(1467,1089990971088363718),(1468,1783487032405606444),(1469,132505110683753),(1470,1042471552487252477534620516444),(1471,563001634427633696),(1473,968361891486449817),(1474,968361341596418201),(1475,1094504467595583690),(1476,1441220604195176480),(1477,9335174030111171870889),(1478,20771499908639708991294591789894746146),(1479,139104597016685),(1480,8966176093291911954534),(1481,132506923581659),(1483,86441664338047417159204889),(1484,968389381894381703),(1485,936860333661888648),(1487,517282369375258677201055587897399556145186),(1488,118761684885527),(1489,111833755868118619438080050),(1490,120960977158219),(1491,132506923434160),(1493,62128715849760),(1494,8560329705972183711912),(1495,792356889777898367757238665246),(1496,121510733135905),(1497,15906595026),(1498,132506923630737),(1499,129207784677578),(1500,262473513392650549699564290058),(1502,1040450275608092807),(1503,51683221176352),(1504,508958441114034208),(1505,11585338992043653046298),(1506,139104597450972),(1507,66499000730108219589451930),(1509,1585335794620080208),(1511,193521630437407),(1513,132506923581642),(1514,7708108006276379493180797289725984),(1515,16175136989),(1516,136905372786909),(1517,851282046076944552),(1518,1139539913106604205),(1519,139103993299132),(1525,990912328638898323),(1526,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc50b83ef1539 0x161c2e7851d0422 0x24403d83bb00ca 0x232438f87f708ce) (w 0x201c33e88f30d8a 0xef65b9880680cb 0x19f603d84670421 0x158c39f81d716d5)) (q (w 0x1cf624b83d307b6 0x173c28e83bd1002 0x16fc2e385870b42 0x232435e871f00ca) (w 0x119c048819700f6 0x12845984065900e 0xdc00b866c877b 0x1cac1f883f907aa))) (q (q (w 0x119c1c08a170e22 0xfe647986c50d1e 0x161c2e7851d0421 0x13141fc87ff077a) (w 0x1b144ed835b0982 0x24c43fe871f0d4e 0x136437d88c911e6 0x1ec3df87f30ff6)) (q (w 0x16fc0cb421188ce 0x147433e43bd8122 0x8441de85870b9e 0x1b1423388c90e3e) (w 0x18cc40043f991e6 0x173c1fc87ff0a3e 0x232438f83bd0b0e 0x201c032821108ce)))) (q (q (q (w 0x12f451689f080cb 0x28b43fc4211880a 0xfe603d8065077b 0x12b42c282490559) (w 0x1ffc28f880117b2 0x161c15985cf07f2 0x29410885bf0b8e 0x65c25e84050862)) (q (w 0x1943fc88070122 0x846464871f00f6 0x1ff41ad89f71725 0x65c5b384d909de) (w 0x24c44ed80650ff2 0x1ea156c2110fee 0xf121fcc35b1662 0x2bb428e84ff0bd2))) (q (q (w 0xfe42c385a10b9e 0x1ff4256835b0982 0x2c9440084ef09ea 0x65c26c82ad0ffe) (w 0x1c7c379880700f6 0x23cc353868f1192 0x8443fb893113b6 0xd4c1ad8b90855b)) (q (w 0xf1454688a487f3 0x156c1e981d70936 0x161c2e7851d0ab2 0x2a8440085bf0b8e) (w 0x201c048819707f2 0x232438f86bd00f6 0x8443fb88f30d1e 0x27a42e74211855a))))) (q (q (q (q (w 0x201c04881970a3e 0x1ffc15688c90e3e 0x147439e42118422 0x171c2c385a10b9e) (w 0xab410888010b7e 0x1ec46486bd0e3e 0x8464038091032e 0x1ffc0e18b8d0ff9)) (q (w 0x15943df87f3164a 0x1fdc46486f3100e 0x1fe41088463097a 0x1364048807b00ca) (w 0x1efc3f984028387 0xd6c403846d0aca 0x12f43fb84ef0ffa 0x1a3c353821108c6))) (q (q (w 0x24403287f911e6 0x65c0e1880100f6 0xab41ea8728855b 0x200427787fd06b6) (w 0x15943f987fb0386 0x201c23688f30d4e 0x84423184bd0fee 0x1ec03287f9032e)) (q (w 0xfe45af41c38122 0x166c3ff42ad8aca 0x1efc3f987fb055a 0x23cc35385650b5a) (w 0x118c25e87f7100e 0x1943fc81970422 0xab60e1809100f6 0x6745d685771605)))) (q (q (q (w 0x12741ad84470ffa 0x15943df87f3162a 0x1af452c85a10ff2 0x20042e385bf1192) (w 0x12f43fb81c3055a 0x1a3c353880708c6 0x2443fc821111e6 0xfe603d8065032e)) (q (w 0xdf41ad84e90ab1 0xf4c1ea83510d32 0x70c156880107f2 0x118c23684bd0fee) (w 0x298c10886a70dca 0x15943f987fb11e6 0x24403287f9100e 0x14c035406580f6))) (q (q (w 0x15344618b8e8387 0x232435e86f30936 0x16fc26c8a0507b2 0x19403d80910b3e) (w 0x14ec2ee4211832e 0xfe645288c3055b 0x84440084ef0e65 0x1ec048859f0b7e)) (q (w 0x2f6a223c19700ca 0x12f629685dd0bd2 0x13a623a85391585 0x12f427484470ff1) (w 0x20041fc88cf0936 0x167c2e18a050422 0x65c03d809100ca 0x177c10d8bda8423)))))) (q (q (q (q (q (w 0x170c10884631586 0x244032859f140a 0x15f2032c19700f6 0xdfc1e5407b8f02) (w 0xfdc50c841f0123 0x8461b388ec832f 0xf2e357893f11f5 0x249c20f80910895)) (q (w 0x2edc5a743f9928a 0x12f61cd83cc888f 0x1a9c24b83d3032d 0x1fdc46488f30d7a) (w 0x13a60328a96832f 0x65a27fc367099d 0x65e03287f50706 0x1943fa838f09d1))) (q (q (w 0x1af424b83d30707 0x201c0cb87f91192 0xf4c04841979006 0x1b1424b841f0896) (w 0x232447986bd0d4e 0xfdc274c0650fea 0x200c54887f70b37 0x18ce21388ec8bd3)) (q (w 0x1fd423a838f08ae 0xe3c5a7467d80ca 0x19f4394c4750df7 0x1943fa85e90ff2) (w 0x84c0fc4197832e 0x286435a8b2a8bd3 0x19f61e6837f073e 0xd4c3fe84a30981)))) (q (q (q (w 0x1cf61e3892f0e67 0xfbc34f8733085d 0x1cf41bf8a190e67 0x1ffc33e8a128f03) (w 0x136403287f50f02 0x19f6401893113b6 0x1e0611a861f0c75 0x19f64f0867d100d)) (q (w 0xe4449784af1489 0xdfc399844a914b 0x59c50947338e7a 0x128c2b88b570f46) (w 0x16fc27f85870ffa 0x1ffc258873309b2 0x19f403287f5114a 0x1c0c4ed88f30d8a))) (q (q (w 0x135a33ec8031262 0x13fc2798435004a 0x2a3c33e402586ce 0x9f42ce467d832e) (w 0x200a399c56f0aea 0xf2c225459b8b36 0x19f42cd87f68797 0x1944d487f48b37)) (q (w 0xe3c53b873c8cfb 0x136435e89db02e2 0x13fc46489310ec2 0x19f43ff84b1004a) (w 0x1fd440187f706ce 0x11d45a7402580ca 0x12a45e187a28cfb 0x118423b80f30f06))))) (q (q (q (q (w 0x1cb2452c39b11ca 0x1b243348baf1526 0x2c32461c6bf129a 0x22941f788c30176) (w 0x1fd41cd8bd50fde 0x17fc477866900ca 0x253435e89450d92 0x2ec45a748a58d7e)) (q (w 0x106c40388a51187 0x1943fa80250736 0x65c2cd87f91006 0x2294461849a914b) (w 0xe6c25e83d30cfa 0x9420d80650fea 0x19f60cb859b0ff2 0x22962e382cf1419))) (q (q (w 0x2bd428f83390a9d 0x229426c84ef1002 0x1bcc50981710ec2 0x1ca440387ff1192) (w 0x9420d867d0962 0x1fe40cb80650fea 0x2acc28840258b36 0xd4c186467d8736)) (q (w 0x128c39e84c1073a 0x11d458d430d930a 0x27842c3856f07de 0x128c18684d90b7e) (w 0x125c1e988030ffe 0x24c435e89db0e06 0x1fd43fb867d1192 0x19f2186c7f900ca)))) (q (q (q (w 0x23e4260473d895e 0x2784461c4d9114b 0x276c25180650fea 0x23e640187ff1262) (w 0x128c03288c30fe9 0x263a461c93113b6 0xa9c0d481a7006e 0x1e8c05d81670c3a)) (q (w 0xfec5ab81fd049a 0x15bc2b88aed0fde 0x169415982cf05a6 0x230c2df85c70b0e) (w 0x1fec47c8b450ec2 0x1af425187bf0fe6 0x24c4381864d1192 0xc3439e88030ffe))) (q (q (w 0x1fd43fc87fd095e 0xf4c24b430d80ca 0x232435e830d0e7b 0x960cb859b004a) (w 0x17120cbca3d1431 0x111a186c5870566 0x11dc22e459b8736 0x230e0328aea8ec3)) (q (w 0x108420f801d06c5 0x23e61e98aca86c7 0x1943fa89a3892e 0x230a4e5c8f31236) (w 0x2df436049e9951e 0x27d43fa49f18d7e 0xe445e949f780ca 0x283625e87f8940f))))))) (q (q (q (q (q (q (w 0x941b383e711d1 0x1fd44e584b11186 0xdfc1e548c380ca 0x1943fa83cd07ee) (w 0x1c9422543cb8ff2 0x1af44a28927083e 0xfdc1e583d3092e 0xf2e03287f50ff2)) (q (w 0xf2a392c0651569 0xe0e40187f70706 0xe0a1e5c5890ba5 0x12621c1c8c3151e) (w 0x19ec1b048bf917e 0x162c2618625003e 0x1b5453f84db07be 0x1943f987fb1002))) (q (q (w 0x230e49889db0ffa 0x1474522ca3d0a05 0x125c46184f91497 0x1af425180650fea) (w 0x1ff453186e51192 0x1cf4401841b100a 0x1412461c8c90d7a 0x664290854f03fe)) (q (w 0x16dc26186870382 0x136c1ef858b0b1a 0x1fcc3fd880114fe 0x1c4c37984a30f7e) (w 0x1b9449889db1192 0x19b252cc7fd14c6 0x14742818505007e 0x6c26c84e10ab2)))) (q (q (q (w 0x108c26083f307f6 0x2a0c1a984c7083e 0x1fdc24b83d314b2 0x1efc3f987fb1186) (w 0x1af425180650fea 0x276c47986a71192 0x1ff453186e51262 0x230e40187ff100a)) (q (w 0x230a535c6250cf5 0x9601289cb0706 0xe0e11682310bed 0x230e27181a70985) (w 0x65a4e5c56b0549 0xef40cbc65307de 0x1943fa8807004a 0xef6467849707a6))) (q (q (w 0x13a253bc3910c5d 0xef43fb8a0d1446 0x94467849707a6 0x112a1dec0650fea) (w 0x257a38cca250e32 0x28f438c4a0d87a6 0x1a1c38685988e33 0x101438c87f89447)) (q (w 0x1b942e785870afa 0x23cc531871f0d8a 0x1fd44af84ad1192 0x20043ff851f00ca) (w 0x288c20a88fa947b 0x1c7c35385cf050a 0x1fec57a88c911e6 0x147c03287f50fe6))))) (q (q (q (q (w 0x28f43fb88010ffe 0x233c24b83d307be 0x942b28807077a 0xe445c343bd9002) (w 0xf341d38a0891f7 0x1fd424b83d30b3e 0x2a9251ec8cf00ca 0x1943fa83cf06a6)) (q (w 0x201451e83bc9507 0xfbc27443bd804a 0x1c6251ec7f716d2 0x125c2e783d30b0e) (w 0x1af438f86c50dca 0x147c46488f314c6 0x201c4008a3d0ffe 0x18ba38cc0650fea))) (q (q (w 0x2c0455b462f8736 0x254431386810346 0x125c2e783df0b26 0x298c35e871f0dca) (w 0x18bc3ff851f1192 0x12ec4f487190ff2 0x1943fa87f30ff6 0x201c2d688010aca)) (q (w 0x2bd2317c025077a 0x16dc1e98197066e 0x232435e8713092e 0x136c03287f512b6) (w 0x29fa0cbc8010ffa 0x28b4256857d0b0e 0x201c0cb87f9080a 0x65e3178025077a)))) (q (q (q (w 0x6642ea82050a9d 0x130c34381c11642 0x125c2db84a107be 0x1c4c38f89db0afa) (w 0x161c2ca86bd0de6 0x232449883ef07e2 0x1fcc3fd84e914fe 0x20043fe84db0f7e)) (q (w 0xf4c4c883c68d03 0x23cc35e86a7092e 0x1fd43fc839b1192 0x17da38cc56500ca) (w 0x153c2db8205038e 0x1bcc38983df0cee 0x2bd454c85950b26 0x1ffc28f8a7f1192))) (q (q (w 0x65c3fb86810e32 0x201c31787fd09b6 0x943df87f30ff6 0x23a20cbc3bd1002) (w 0x29dc3fa462f8956 0x1514522468180ca 0x189c38581a31546 0xf4c1ef895106a2)) (q (w 0x1af438986e5092e 0x13a44648a6307e2 0x1fcc3fd86810ffe 0x12ec2e488010aca) (w 0xd463fb80650fea 0x125c1f8c3d314b9 0x27a41a887f9119e 0x65c1de80650fea)))))) (q (q (q (q (q (w 0x26742db4197804a 0x126459c88c90e26 0x20043fe84db119e 0x29fc54f86d486a3) (w 0xef40cb835089d3 0xd461c888b6832f 0x24bc1dec3a90ab1 0xf32340c3e709de)) (q (w 0xf9c2ac86d58752 0x65c27780650fea 0xf9c1c883c68e33 0x194c1f7841f06a6) (w 0x268c3fb86bd128a 0x15642dc807a8ca7 0xfac1e683a914ba 0x12b450981730e7e))) (q (q (w 0x2a4403287f50ca6 0x194e0cb80250e32 0x25bc38cc4090861 0x26141e683930d6a) (w 0x232435e849707a6 0x1943fa80251426 0x75c5b046b58ca6 0x171c2ac85610b42)) (q (w 0x1ea3dfc4ef03a6 0x29741af8a930e5a 0x12b446486bd0e3e 0x1943fa89f70f7e) (w 0x194c35a8a8f100e 0xd7e4028197004a 0x2d42329c1d70ac1 0x94402835f0b3e)))) (q (q (q (w 0x2ec358435f832e 0xcbc54287a28d6b 0x1fba396c99d0606 0x3cc53c8a930952) (w 0x2e223dfc45b16da 0x9243df87f90e5a 0x299c3d1472d8b02 0x99c19587ef133a)) (q (w 0x1604124872d0fe2 0x1efe1f3895e8e5b 0xfac3f8c6d509f1 0x16b450981730e7e) (w 0x233e03287f50f7e 0x28c24c8c28b04d9 0x161c2be872d0992 0x23bc334880713e2))) (q (q (w 0x126436485ff0ca2 0x29743fc47258e4a 0x1c941f783f90e5b 0x1943fa84990d7a) (w 0x17e62fc871487f3 0x161c2be84c90779 0x59c1e68a930bf2 0x273419f43bd900e)) (q (w 0x59c2db8a9309b2 0x25143348713133a 0xef41f7841f0d52 0xfe459c83cf06a6) (w 0x201c3fb80650fea 0x16b403287f50fe2 0xfe623b845a877b 0x944678a8f0779))))) (q (q (q (q (w 0x1f621dec35f032e 0x14a22fcc3cf06ce 0x15642af84f90b46 0x1cfc1f5853916a2) (w 0x1fd42d68a1302e6 0x65c1af83bd00ca 0xf9c52e4025804a 0xd7e124857e832f)) (q (w 0xef62a689ff0939 0xf42294c35311e1 0xfc424e471586d6 0x119c3fc88c90d7a) (w 0x1943fa8807004a 0x1c960f2850887e3 0x13523f8c40b17d5 0x283424e48cf86d6))) (q (q (w 0x1943fa88c90d7a 0x73c26a48f18fee 0x2540468a38933b 0x19456587f49347) (w 0x232435e849d07a6 0x130c00f84c093d3 0x110c28183650a8a 0x17242518a590e66)) (q (w 0x1b9447986c50ffa 0x24c44ed8a630e02 0x20041ef86870e1a 0x9423287f30ff6) (w 0xd944f487fe86cb 0xfc446486bd093a 0x144c1cf81f886cb 0x14b44aa8a690a22)))) (q (q (q (w 0x136452585588e1b 0xf4c1e783530982 0x1af437289db093a 0x128c4648a631262) (w 0x12bc1b2870d0ffe 0x1fe440188f10ffa 0x1943fa802507e2 0x1b4e369849c86cb)) (q (w 0x107a386c2fb0685 0x1af4353849d0a52 0x1943fa88c911e6 0x1fe4401836507ee) (w 0xd941b3899e86cb 0x115a294c0650fea 0x118c478c3ef071e 0x1943fa8365004a))) (q (q (w 0x14a454187f692ab 0xf4c468452992aa 0x2bfa294c52912ab 0xd4c26084d90a8a) (w 0x140c1e983cf0a3a 0x1af437289db093a 0x128c4648a631262 0x115c472837f0ffe)) (q (w 0x1943fa802508c6 0x200c29487fd06ca 0xbd61cd82f48a8b 0x12744de83d3163d) (w 0x298c35e86e50e02 0xbd43ff84a31192 0xd941f8802508c6 0x1ff425780650fea)))))))) (q (q (q (q (q (q (q (w 0xbd62a288030a52 0xd4c2cf84e91009 0x1fd41e683cf1412 0xfc417a846300ca) (w 0xd9624e83d3004a 0x14742a4870d0bc1 0xf340d1837f0a06 0xf4c1ef89510c4e)) (q (w 0x246c32f86e5093a 0x200447988c914c6 0x1943fa87f30ff6 0xfc417a856508c6) (w 0x236c3ff802508ca 0x1fe41f882f50976 0x2902274c9e9004a 0x107c3fb840906d2))) (q (q (w 0xfbc1e783cd06a6 0x1943fa82f506ca 0x13e21b2c49d07a6 0xf4c1b285391586) (w 0x23cc353891b093a 0xfc417a846309d2 0x152c1a242f5804a 0x22e432f849d0b6e)) (q (w 0x23cc49888c91236 0x24d458f845686cb 0x13a60128463071e 0x1943fa82f507e2) (w 0xd9c1e442f592aa 0x201c233872c8793 0xfc603287f5004a 0x1943fa83e90e7d)))) (q (q (q (w 0xfc617a817307e2 0x2562294c3f70841 0x1516038806d03b2 0x1782386c3f7083d) (w 0xf341d483ab0a8a 0x11a43c1815708c6 0x1fd417a83f1004a 0x1fd43fc83e900ca)) (q (w 0x9617a8acd00ca 0x9403284e90fe9 0xe744b7402587e2 0x1fd41f4802487e3) (w 0x9617a8acd00ca 0xba2032c5891271 0xecc2ee42f59256 0x151629c85e089d3))) (q (q (w 0x176a396c3ad0bb5 0x17fc174473f8b72 0x14e439f85588f07 0x16542c98b208e7f) (w 0x1ff607c844c8ff7 0x11a440f831d0f09 0x119c33a47ff88ce 0x43e08787c48ceb)) (q (w 0x2072400c471143d 0x12ac28d48078592 0xda422a83d091b7 0xda4476445593be) (w 0x43e088810e9257 0x8d22fdc5fb13b1 0x18ee30f863b00b6 0x256607d80ff0be9))))) (q (q (q (q (w 0x26f6162830b0681 0xc2c1a082810ba5 0xc0c4cd8bec93d3 0x3f408085f29337) (w 0x1fa623487e893e3 0x1f124fbc3ed12c9 0x27fe003800d0016 0x1e92504c05b1019)) (q (w 0xebc28b4a1f8662 0x1f0601d87c0945b 0x28f622e809508ad 0x177a2c1c2650b05) (w 0x6bc2684a41863e 0x1961818064948b 0x112a084c51d0211 0x51a494c4991252))) (q (q (w 0x6ea043c143010e 0x240454a4a4b83aa 0x16842bf4a598f8a 0x8542af4a6984c6) (w 0x29e61e6866494ef 0x29fe47e838f0cc9 0x2a0e33288eb12e1 0x89a542c3ad0799)) (q (w 0x1992546c1a50452 0x23f253cca7907d2 0x1c7c4d04a8f88ae 0x1604174858711a6) (w 0x268628b84af03c2 0x199447e838f14f1 0x2a461e7866494f3 0x127e1f1849f13a5)))) (q (q (q (w 0xe3c3328a85151d 0x15c2547c66511fa 0x180416a4a9384aa 0x1bfc2a6460193c2) (w 0x1eec4c984db0ade 0x25e4484871c8dff 0x2a3c20384bb06d2 0x1c76332897111fa)) (q (w 0x199438e83e71521 0x17162c385c48e3b 0x1df41848471093d 0x5bc093811b0f4e) (w 0x10e454189b512f2 0xe3c1d6845d0c02 0x1ef453c87390cca 0x25c447e8405080e))) (q (q (w 0x1bfc25d8a910f6e 0x147c53c873907c6 0x1c743db89c10f7a 0x23f420287b912ee) (w 0x5be54783ef12e2 0x1bfc0b784270c01 0x1c743db83e30a3e 0xfbc20287b912ee)) (q (w 0x23f44b889c1151e 0x1ef425d8a790e72 0x127e1d782f682df 0x14444b8836912f2) (w 0x280a37fc9ad0cca 0x12bc28886ff075e 0x19944b88407080a 0x239237fc9ad11fa)))))) (q (q (q (q (q (w 0x1c7647e8665075a 0xc245d989a10a21 0x25e409280930f4e 0x11dc3be871d13ce) (w 0x2394475846101e6 0x1ef40b789ad0dfe 0x12ec47e866512e2 0x11861e8866482df)) (q (w 0x89a342c6210d09 0xc8c0ce82150376 0x178419685a50dff 0x279c1d785db166a) (w 0x114093811b137e 0xda44bc847508ba 0x5bc25d866508c2 0x23f44b88405080e))) (q (q (w 0x118647e8665071e 0x11d447e8a7f08ad 0x5be47e816f08c2 0x19940b789dd0f65) (w 0x5be243897114fe 0x9b2230c08f0321 0x19962c2857d051e 0x10da38ec5230ba1)) (q (w 0x10142c248fd86e2 0x15f414785849213 0x9b42c24971880a 0x2fb24b8c40512e2) (w 0x5ba2fdc2330bf6 0x7540dc49778662 0x1fe2267c4cf09ae 0x5c43b6497992ee)))) (q (q (q (w 0x25e624089789343 0x17a628d85e90a21 0x3b24d6c36709ad 0x1d7c36584390146) (w 0x1d7e15982bb057a 0x1a6c3af816d1315 0x1b1c0c9819b12e2 0x1fd20cdc7c50f92)) (q (w 0x12144bb819b08aa 0x44c079832b065e 0x5bc4bc81550242 0x66e24189770fee) (w 0x115624189770fed 0x25bc1ce812113c9 0x66c22a87f501a2 0x12144bc897702de))) (q (q (w 0x55406787f68337 0x25dc0b7819b023e 0x133a0cdc48312f2 0x13a42ef46c786ce) (w 0x1d7e12a857289d3 0x54e0cd815302dd 0x5be1a38a6b06c1 0xa8a0cdc7010ae5)) (q (w 0x101c1f8436184aa 0x24ac3fc8a0b13ca 0x54e0a989770902 0xfc61a684b3131d) (w 0x54e4bb815313f1 0x11523fcc7010ae9 0x13bc268415382a6 0x92c18282e488ab))))) (q (q (q (q (w 0x25be251886e860b 0x9b24bbc4a30ae1 0xe9c145851905de 0x25c29985db0bba) (w 0xbbe2cf857f0afa 0x146628983a90a35 0x214c3a9805b0f6d 0x16c25f87bc92f3)) (q (w 0x266a4c5c3dd0466 0x266e3a388590466 0x208c3a1805b0f4d 0x135c1b6843c936b) (w 0x6840c781f9036a 0x26fe04b82f104da 0xbdc267842706dd 0x1d024e0c00303ea))) (q (q (w 0x262c39c87490dba 0x55c4bc89b51336 0x1ab40f089bf01d2 0xdb40138353051a) (w 0x884011806f079a 0x135c378845d01e6 0x7e4198818f036a 0x25c178826d0342)) (q (w 0xedc29784f71382 0x67c1d983af0752 0x25c28c82f104da 0x135c27b428d89b2) (w 0x109c11082250abe 0xe641d2807b03f2 0x17041468511072a 0x9b4356819f0342)))) (q (q (q (w 0x25c177851905e2 0x92146c57f0afa 0xf641de44938926 0x25e605d8420877b) (w 0x20bc3db80f50f2d 0x266e0a980249317 0x170c35689b58652 0x15fc2be8097051a)) (q (w 0x2edc22e807a851b 0x1792356c049008a 0x1a6a4dfc3031392 0x1f2234dc00b000e) (w 0x2706006800b000e 0x34003800b0cb9 0x156c1d785609393 0x280e45f85b493f3))) (q (q (w 0x1342535c4ab09ad 0x2cec2ed4a798956 0x7ac29a851294ff 0xf6c1f188529507) (w 0x119c234879c951f 0x2a5623487869523 0xf1254bc52d0ab5 0x102447e43c58702)) (q (w 0x1e3c23888769533 0x167c2ee4a919522 0x2a8e1ad880c953f 0x1ca55ac4a31029) (w 0x3a255bc06b0762 0x161c57740a38146 0x2b3628f87b49597 0x2722569c3b30bbd))))))) (q (q (q (q (q (q (w 0x8e44e44ad98426 0x46c22e4ae1847a 0x2bae1ec849a95cb 0x2bbe12082431391) (w 0x2bd62968b331365 0x156a57fc3ad0bc1 0x14ec53b4b0189de 0x2c0e0a988d094ef)) (q (w 0x1ce40b58b0787a6 0x14ec57f83210efa 0x2c36023812882d7 0x17720b5c3ed02d5) (w 0x15d218bc5a5062e 0x54c5454b118e06 0x7141d98316962b 0x194e27a8652862f))) (q (q (w 0x175c2e04b1b875a 0x175e27a83ad1636 0x199c48d8b430939 0x8a42ad4b1b82a6) (w 0x1df40b68b1b0686 0x14e42f082fb063a 0xd561aa85709637 0x27242eb84f51635)) (q (w 0x25d41aa4317862e 0x13443d287b304aa 0x171c25881d1059a 0x1ee42c384f51716) (w 0x54c18b87a70b3e 0x246c24c41d1940a 0x1df4180834e859b 0x5c42ef846308f6)))) (q (q (q (w 0xa44168875b02a6 0x17721a7c5a50566 0xd3c2e143558a5a 0x1e9c0e889c90b4a) (w 0x16e45e241d1862e 0x14e44ca87e8869f 0x11ec1d687af0efa 0x1e9c0a9834f08ea)) (q (w 0x2d320e8c1d1062e 0x1e8a18bc1d1075a 0x24da1a7c56115c2 0x2bfc17d815302e6) (w 0x2bbc2ab873907a6 0x156a1a7c34f0452 0xd3e0e8834f0a72 0x17022abc5a50bb5))) (q (q (w 0xd3c2d285df0522 0x113a0e8c1d1062e 0x47422d43178702 0x2ddc0028370869f) (w 0x147c37c45d78822 0x19d60a986748df3 0x1e8a3f4c1730e71 0x119c3d74937865a)) (q (w 0x2b8634688a8932b 0x1ebc1bf848b0e62 0x2b5c299814d170e 0x242f44b1b8956) (w 0x27240d881af04da 0x15f42c285a114fa 0x1ab432e41b18956 0x2a92356c0970af6))))) (q (q (q (q (w 0x14640d883ef02a6 0x2e1c29b87ad0956 0x1ab42bf4aa58722 0x2a9426846ad8afa) (w 0xd4c25586ad0b72 0x2722356c36b06ce 0x2a9625585a11582 0x19741cf849f170d)) (q (w 0x1ab4552857f012e 0x23ea24fc36b0956 0x12ac28c849f0426 0x1ab627984d0893f) (w 0x2e1c29b81b11392 0x15f42d085190722 0x127e1b584ab093e 0x173c38f8945083d))) (q (q (w 0x248c0a2877d08d6 0x1eb420580950f5e 0xbdc32e446b87de 0x16ac14b846a8a6f) (w 0x102c045807b0b0e 0x14cc3de8ad70a6e 0x14741d983b7075e 0x11ae2558391170e)) (q (w 0x6740f584fb1759 0xdac24f846a8a6f 0x2c6a235c35306ce 0x1edc23587ab06a6) (w 0x7e40d784d109e2 0x127e02484ab1392 0x83c55585e115ad 0x12ac04b8265093e)))) (q (q (q (w 0x8544e4449f8a1a 0x16ae27885e10abe 0x13ec0ce832d03f1 0x1ec2d1826d0b56) (w 0x2aac1d286f115ae 0x19741b687210a1a 0x12ac2358049093e 0x1032178c2f1072a)) (q (w 0x197224fc36f000a 0x127a2d5c36d0812 0x16142d585cf872a 0x11ac255804905e2) (w 0x102c1d0865c85e3 0x12ac17885188de3 0x23ee0fa87a285e3 0x2a9625582f10a36))) (q (q (w 0x16ac58dc53315ad 0x2c7e1788b870956 0x2c7c255849f1635 0xbc45c3846b154a) (w 0x1ce41ee89d4893f 0x2b5c0ed83ef00de 0xebc29987b709f6 0x13640118b93076e)) (q (w 0x1eb4096872106de 0x147423587ab06a6 0x127c25582f1170e 0x275c0228b1e87bb) (w 0xbc428d849f07ba 0x13cc56c42f18956 0x173c3908519170e 0x168423584ab0b56)))))) (q (q (q (q (q (w 0xa40d843dd85e2 0x84c4e484f309a2 0x6c617884ab170e 0xa40d78a7d03f1) (w 0x12ac4e484f309a2 0x1c5c348449f85e2 0x2240a288a90efa 0x1eac1a9865d0126)) (q (w 0x24dc13644d18492 0x7bc3d384d1000a 0x19643db849f041e 0xe9c1d483ab0f5e) (w 0x6c41bf8395074a 0xbc42d0846b0a32 0x1ef41ee84ab0b0a 0x15fc130828c8363))) (q (q (w 0x17a21eec4ab03df 0x25c136832d0b9e 0x127e255857d0afe 0xf7424f82670519) (w 0x6c42be857f0b56 0x6c6178846b0956 0x272429a890d12ad 0xbbc2bf8261158a)) (q (w 0x1462133c4ab0b3e 0x99c0d888fb0956 0x14bc27d41b185e2 0x9842bf85a104cf) (w 0x7c45c384cf1392 0x754001804903ea 0x6c445e84ab09ae 0x25c0da865c84c3)))) (q (q (q (w 0x29a42be857f03f2 0x6d40fc42f18b42 0x15fc04b82630cba 0xbc413342638afa) (w 0x135c0ea82131392 0x9840d888bd0956 0xf76233844a84cf 0xf7435788b90b61)) (q (w 0x1bc420487af1246 0xfbc3d181b50cba 0x161c2d18ad70f7a 0x68417882630f76) (w 0x22f426c84ab09ae 0x2e1c1bf82610362 0x5ac2af426184ce 0x27240f587a282d7))) (q (q (w 0x12ac26b81d504c2 0x12ac28c81b1117a 0x756023812e8363 0x98623d83210bc5) (w 0x98e0b882bb15c5 0x99e25188df0e61 0xa3c2bd809704e5 0xbc6379854c84e7)) (q (w 0x1ee21eec6850715 0x13d44fc446b8362 0x134611987e0893f 0x1a220acc159172d) (w 0x59c3f444fb8c72 0x173e52e880c8b57 0x18e640c83d91019 0x3c2344c3a51459))))) (q (q (q (q (w 0x28243a040f1813e 0x2bfa357c3cd0d23 0x3143e246f1875e 0x10a457340c58182) (w 0x31606380c48853 0x1c6a063c48d141d 0x12444bc4717801a 0x14a624485288e37)) (q (w 0x1c423d1c48b145d 0x120c5e547118916 0x1f8624388f28907 0xfc21dec4850779) (w 0xd2c5a943f18316 0x237e25c8a228fd3 0x1fea47dc4b71641 0x122438647fb896e))) (q (q (w 0x1c362428aea8913 0x285a486c4851541 0xc0445849378916 0x17b4302806092f3) (w 0x2756231845a8c0b 0x2792504c4a30985 0x13345254a0f8736 0x14c03840298052)) (q (w 0x144402481f8942f 0xa5c2e045138a26 0x2c00686ca9447 0xdbc26b4a2f800e) (w 0x29f61c0850894d3 0x16da550c3b70ab1 0x14ec0b548bf917e 0x15be1fb856e82d7)))) (q (q (q (w 0x64a552c5a70559 0x2b66003800b001a 0x1ae2573c00d0319 0x188c32d4aeb8402) (w 0x2c6e2c4881c8cb7 0x15f258fc059131d 0x10145444b21880a 0x2ca608e845c9647)) (q (w 0x157a595c5a70bb9 0x1c042b8453d8a7a 0x27561f789d49663 0x174a599ca6f0795) (w 0x1c7c565c44d1596 0x2ce647988c90d8a 0x100a59dc35b0f55 0x6c43da440386b6))) (q (q (w 0x95415241b18f72 0x11402489d69687 0x2c00386cc93af 0x1c0c74b45801a) (w 0x1c3e64b4d801a 0x157a3e6c00d0016 0x2d4e29c8b5195fe 0x2eb25abc0f50f1d)) (q (w 0x167c2e04b5d89de 0x2d5e0818b5696bf 0x1daa2ddc5bb0bb9 0x1df25b0c0bb0156) (w 0x203a5b1c0f90206 0x2b65b08763015a 0x2c00680070d29 0x1a6e006869a96c3))))))))) (q (q (q (q (q (q (q (q (w 0x282a5b2c3eb0ac1 0x2ec1534b67880a 0x56607a815896d7 0x2db615d815f0681) (w 0xb94173803d03d1 0x704140819896e7 0xb2c0694b758972 0x34e004800305a2)) (q (w 0x177a165c3f70ebd 0x21a442d878d08f2 0x2df6004826c8ebf 0x1c403681d9048d) (w 0x2b8e15e8ae283b3 0x2e0616882d30f99 0x293e40780ad149d 0x87610e821700e1))) (q (q (w 0x2d225c6c4630285 0x11b43434b8f8cd2 0x2e561648b489723 0x2b525cbc3d30979) (w 0xe0c3874ad58616 0xabe1578bbe973b 0x237a5d4c8c90e3e 0x17441a0846d0502)) (q (w 0x19da5d6c51f13a6 0xe0c5098baf88da 0x1c7c5248bad0616 0x147c464865f0de6) (w 0xa045ce8598975b 0xd7e2c3835e973b 0x2a6a5d8c3a10a35 0x25241a04a9b836a)))) (q (q (q (w 0x2f0e00d81ac9777 0x2f262a785af0ba1 0xf4c1ec84bd1091 0x23825e6c85b1797) (w 0x1b9c2824bd189b6 0x2f56233849a97a7 0x12f25edc39b1479 0xb3432b4be187d6)) (q (w 0xc0c233810305d2 0x179a166c167090e 0xba42f78be381fe 0x17fc116823104a6) (w 0x20e42f28b7f137e 0x121c18187cf10ba 0x13bc2e04be582ce 0x25f45e8886297cf))) (q (q (w 0x217c0cf88671292 0x13dc4aa855e97d3 0x121c0b38be90b82 0xc0c3ee419f833e) (w 0x67a27bc167090e 0x142c27b82b30442 0x67e430857f0956 0x218c42d8bcb11a1)) (q (w 0x25242e084f5059a 0x67c3e884f70566 0x121c43081eb03c2 0x252449c419f82ce) (w 0xb360b3830310ce 0x12ac285c1af0d59 0x119c0818b388d5b 0x263a49cc4870606))))) (q (q (q (q (w 0xba410480ff00be 0x1c7c2ff82530ba2 0x23242f289bf16fe 0x1f3c42e88391092) (w 0xad40b384870606 0x445f2886292ab 0xe6c25e837307ce 0xad449c885b12aa)) (q (w 0x1ab443081e109ee 0xb342d087d1037a 0x7ac407819f0b0e 0x18845bc419f90c2) (w 0x219412a89be89ef 0x7844078487033e 0x25243ee419f8f5a 0x24e60b384870606))) (q (q (w 0x12ec431896313f1 0x147c5e9873092c7 0x10f416887d096f3 0x2f9c0e9823d0472) (w 0x24e45bc886312c6 0x179249cc1e1090e 0x24e43d647838f06 0x15fc27e84ad0942)) (q (w 0x157a49cc825033e 0xae44aa851d07ce 0x2eb41a085d110c6 0x2dfc32f871f0452) (w 0x217441c885f1192 0x59c24383030f9e 0x8f411c87d092ab 0x2554536886312c6)))) (q (q (q (w 0x121c16685ad0b42 0x15940f08303101e 0x20940cf87ad0b0e 0x59c3ee419f9272) (w 0x54c4df42cd890e 0x219412a81e11273 0x67e412880f033e 0x258e18182cd0f59)) (q (w 0x145a536c9490599 0xe5442d4bcb8722 0x14bc0b3895b0a2e 0x256c5e64be58f5a) (w 0x218c0a9816711a2 0x2f3643087ad17ca 0x2f9629783950a2d 0x7fc310863516e5))) (q (q (w 0x26fc0b385ff16fe 0x1f3c42e81530bca 0xf8446846358606 0x17dc31e8baf046a) (w 0x78c2e98bad0c42 0x59c4aa871f16fe 0x217441c81531192 0x161c42f83030f9e)) (q (w 0xaf415c82b50afe 0x13f440784ad12c6 0x19624aac7ad0aca 0x23025b9c3cd0752) (w 0x2dce5b98be987a6 0x8fc3a483db1181 0x2fae5f484ef0ac2 0x2f3e5f58bcf10c5)))))) (q (q (q (q (q (w 0x1744236870f0b31 0x218c28f8ba90706 0x1c7c5e7884916e6 0x1f844648b7f1236) (w 0x159418187cf10ba 0xaf45b9c16702a6 0x25544b18949056a 0x25565e687ad101e)) (q (w 0x188c2c7869907fd 0x3ec08185710aea 0x26fc4e7870103c6 0xd022c7c30314c6) (w 0x273c543865f0296 0x5c1544ba99192 0x3ec1f880b7179f 0x163c32881e503c6))) (q (q (w 0x54c2f289bf139e 0x95418187cf10ba 0x258c15c82b50b1f 0x67c5e6895510ca) (w 0x67e3d68825101e 0x216c4918103139d 0x10342c249558f5a 0x67e198819e979b)) (q (w 0x2b2e4a6895d1595 0x27425eac3e317a9 0x54c2f24beb822e 0xd0c5f8c66917df) (w 0x2fd605b85e697e7 0x8bc11582b5163d 0x2c7e1818b7f059a 0x6945fbc1e1044d)))) (q (q (q (w 0x234c15082e517f3 0xaec5b6865f0c92 0xa86407876b015a 0x18f442f8bad0469) (w 0x18d43108b1f16e6 0xae415a80fb01fe 0x273c0ff8949057a 0x20e45bf89bf059a)) (q (w 0xc0c40787cf10ba 0x67c12484870aca 0x1eb40b388250f5a 0xad42c78634846b) (w 0x8d443289630572 0x67c124880f0f5a 0x1f420cfc331104a 0x2a5a11ac31f0642))) (q (q (w 0x2b8c433458f89e2 0x8d40ed81d716be 0x2a7a310c22910d2 0x29b231ac59f15a6) (w 0x67c434863d8b3e 0x258e412878d0602 0x177c334859f1775 0x26ca4dfc1530bca)) (q (w 0x13bc256852d1216 0x25245af859f12a6 0x54c310490b8566 0x167c16088668c43) (w 0x11e431085df0b0e 0x185445c86b110b6 0x21a41a2865f0cc6 0x219a160c2290576))))) (q (q (q (q (w 0x54c2c3859f119a 0x40c22e885a8c43 0x54c3ee4ad381e6 0x12b25b9c2fb163f) (w 0x2b0c5d6c4f30a66 0xacc4a4895316be 0x28a25ddc23516e6 0x216c2c0810307de)) (q (w 0x2eec23184790bb2 0x54c46645d98f5a 0x167c4338949119b 0x1602514c5df0b0e) (w 0x28cc22683ef0c7a 0x1eb442d81031246 0x176423d8a288c7b 0x17660cf8869104a))) (q (q (w 0xb0640782c10f59 0x20943c6830117e5 0x28a62ec82291247 0x1f725ddc4690ff9) (w 0x2122485c1531216 0x13641de83a9116e 0x29b41198b5f0e92 0x248c148890b10c6)) (q (w 0x176c28e821b0646 0x21a43c68301137e 0x28a44b18825033e 0x18f21dec7ad0bb2) (w 0xef4231830108ea 0x17643c6819f10d2 0x10542ce43bd904a 0x176631585ee8b3b)))) (q (q (q (w 0x2c405b80390bcd 0x18ae08186b11502 0x218c3a483e309a1 0x85c3e8823d0476) (w 0x1d7c2d285e10a3a 0xd1415c85ef0c56 0x2b8c30d866910ce 0x20e40a987e10bca)) (q (w 0x95443487cf10ba 0x8a4098880f10ca 0x134617e82ff05f6 0x54c11488b10f5a) (w 0x273c1d48ad28c7b 0x176c407886504aa 0x1c040798ba28e93 0x161c4aa8a63139e))) (q (q (w 0x219412a87ad0e92 0x21a40a98825101e 0x6941514749833e 0x17bc0f082b9044e) (w 0x186c081862b1502 0x18ae2f2865111e6 0xfc40d282b906c1 0x2dc0f08039044e)) (q (w 0x3cc30e8a810162 0xfbc315885b08b6 0x1c0432885710ae6 0x217441c8a630bca) (w 0x161c43282550f9e 0xbec17f82fd0bbe 0x20940a9863d0e92 0x1eb40cf8869101e))))))) (q (q (q (q (q (q (w 0x54c53143f1877a 0xb9c31ec6550c57 0x9543d680f50ebf 0x1f46180880f10ca) (w 0x20941de83f10f1a 0x22c61148bf287e3 0x242e145828f0bbd 0x203c41289491751)) (q (w 0x2eb42be49238492 0x9b4169809716be 0x2b0c2ef831f046a 0x54c3a489230b3e) (w 0x67c1f887ad10d2 0x240c5fc82e2846b 0xd0432f864911a6 0x3d440788671292))) (q (q (w 0x177c10d89e28e93 0x1f443a4859f1586 0x1eb443482350f1a 0x67c1f888b10492) (w 0xedc2f14235904a 0x24c044828f028a 0x512137c27504de 0x19940498089076e)) (q (w 0x177c2f0857904e6 0xbec180878d04de 0x21a441283f1046a 0xef44324145833e) (w 0x203c412824904aa 0x8a44dd833c846b 0x1dac15d87ad015a 0x9be3d682a1101e)))) (q (q (q (w 0x1eb405682c109a1 0x9bc180878d0ed6 0x21a431085de84eb 0xbec407876b0576) (w 0x67c11a814504de 0x2c9c527428f904a 0x217c0da82268543 0xbac48c84a303c2)) (q (w 0xe6c079811710c2 0x4b422d8457073a 0xa843d686b110b6 0x161c2b8857307de) (w 0x1c04358885b0bbe 0x193c325861b0caa 0x9d414788651686 0x9bc17d83010f1a))) (q (q (w 0x5143b580ad0576 0x67c434880f104a 0x216a096c2350f5a 0x1eb40a9847911aa) (w 0x3d4473414588c6 0x2dc01a85e684df 0x81c2f78a370162 0x195c308861b026a)) (q (w 0xd0415c82b505ce 0x1f3c42e88390686 0x9bc07a8463101e 0x54c3d681450f1a) (w 0xc0423d878c806b 0x209411a812d006a 0x1eb40b3819f10d2 0x4b62cf85de806b))))) (q (q (q (q (w 0x13b201ac3310069 0x4d626184c706ee 0x2f8a01ac0350fed 0x2c45fa414581f6) (w 0x81e25384c2833f 0x8d62b8859d0ae9 0x17dc313870f094a 0x12ac177426f8bde)) (q (w 0x12942c6857084eb 0x9b2147c6cf0332 0xde427542a1812e 0x81410585510a9e) (w 0xbbe296855e8583 0xcf623381031595 0xef628d804513c9 0xcf21f8c39b0bd2))) (q (q (w 0x31a19ec103127a 0x85c28b44d18702 0xfb429e44eb841a 0xd419687f689db) (w 0x17a60a98b7e8b3b 0x184614a82910bb9 0x4b2310c4a30ae9 0x1694274462788f6)) (q (w 0x1d2637081348caf 0x97a3b5c2bd0f09 0x119c43a425f9476 0x17342da478d9142) (w 0x13523e7c7130682 0x182c08647d186a6 0x13d440c410d8bda 0xd2c21245ed93fe)))) (q (q (q (w 0x20412f460b868e 0x8bc1a2425f8312 0x12a2412c2b9101f 0xc4a42fc0bb149a) (w 0x196e13d83138cb6 0x17ba430c05b10b1 0x8545804867856a 0x13bc40c48698436)) (q (w 0x21843ac48d5902a 0x1d1c1ec875290c3 0x13cc26a48e7951e 0x248e2338b089233) (w 0xfac27a82430ac1 0x26644038762927b 0x25260058b4c900f 0x25562d282d10b85))) (q (q (w 0x2f2a4b1c59f00f5 0x1bdc2a949998a66 0x26ee1a984888def 0x26fe3ab82bd0e81) (w 0x145a4f1c4d913e5 0xe0439543a18742 0x1d64233874a93e7 0x26564ca87bc9453)) (q (w 0x20fa51dc5e70dd1 0x29361a5883b126e 0x16c2527c249139d 0x1f72536c4b9096a) (w 0x1f763dd87a5057a 0x2042547c4ef0b8d 0x285a42dc85b0176 0x14c0a14a178482)))))) (q (q (q (q (q (w 0x2b4e56a8bae9597 0x207a50bc3eb142d 0x40c4044b0992b6 0x2d3602a813e964f) (w 0x752565c3211595 0x5025d1c3b9010e 0x15825d4c09f063e 0x181c05f4bad89e2)) (q (w 0x181e114806a817f 0x1b246fc37911bd 0x2e8c0a14bcb809a 0x273e12a89ce9747) (w 0x1cde0b681730e6d 0x11325f1c3d5092d 0x170a0f3c44f03ce 0x16da5fac2d10b42))) (q (q (w 0xd6c2634bfb857a 0x2ffe01c85f297fb 0x3006428851f10a5 0x215a3b5c76b0f35) (w 0x28ba601c80d057a 0x1702602c9ff057a 0x2702603c2d309e6 0x1782604c321063e)) (q (w 0x3435d4c0b88f2 0x1e2a606c00b000e 0xfdc2ba4c0f82da 0x5b44bc4c1184aa) (w 0x21f442088d892f3 0x14c10f48d98fbe 0x304e1208756843f 0x8661928219027d)))) (q (q (q (w 0x156a60ac3a50cb1 0xfbc22f4adf95be 0xfce1f9866c88bf 0x1e8a60bc5390cb1) (w 0xe1c2284c1988d2 0x8344a443878202 0x1e1a60dc1db041b 0x15d260ec82d1832)) (q (w 0x345e64c1f8892 0x1c5c5e64c218e2e 0x1a403383b8979b 0x308e0ae8a3680cf) (w 0x30963ac805b0f79 0x1d6a613c1710ee9 0x2f32614c16702e2 0x1f525e6c00d15b2))) (q (q (w 0x1f56006800b000e 0x300642c8c010ba9 0x2aea615c71712a5 0x14b42894abb882e) (w 0x14a44a086b0985b 0x30c61d3804a985f 0x30ce41a810310ed 0x23a261ac3a90abd)) (q (w 0xd9c21a4c3786ce 0x2c0038ae69873 0x2a5654a882695cf 0x243446485cb05e1) (w 0xbc61ec84db11c6 0x238c38983df1575 0x136c46488d11426 0x9c215836e91a3))))) (q (q (q (q (w 0xdbe1ec8768804f 0x2762215c4db0ded 0x16c3ab46f787c6 0x1ac43c749d990ae) (w 0x147c5384abb946e 0x30f60c7851a9877 0x21c2223c395088d 0xebc10e4c3f93a6)) (q (w 0x4845b3421d8a82 0x2dd60c28b749883 0xf12604c31d1811 0x12045dd43c58916) (w 0x308e2438c229777 0x295a1c3c48d070d 0x12045ea448d890a 0x2a960d08aa494af))) (q (q (w 0x2baa35cc1870d71 0x12dc3764aeb830e 0x13de25b84f68ddb 0x247a248c49114a9) (w 0x6541604487890e 0xb060c4898c832b 0x2f8a19ec4810679 0x122c18b4485890a)) (q (w 0x13b612084ec862f 0x2002240c4811245 0x122c0f3480182da 0x100e247840283cf) (w 0x158a245c2131291 0x2cec3d9448f89b2 0x248e3058838923f 0x26363c980f910d9)))) (q (q (q (w 0x9245fc8bf1065 0x7c0b74a55865a 0x101422b416f8986 0x208c02d87429677) (w 0x2f8e234887497ab 0x14620b2c16513f9 0x5c43b249fd831e 0x1dd41818b949887)) (q (w 0xf325cac89b105e 0x20fc47d40498092 0x2edc51e4c458fb6 0x5ec0744c478736) (w 0xc7c0064c49813a 0xbc23d8acb0282 0x7d45d84c4b813a 0x5b40b3877c9763))) (q (q (w 0x313e0b387aa989b 0x1eca628c47908b5 0x59c32e4c5382ce 0x66400a8bfe8cbb) (w 0xc0c23382ae97ff 0xabe464871f16fe 0x1e6a5bfc2ff0bed 0xcb44024c5588f2)) (q (w 0x6240c5857498af 0x18861fb862098b3 0x26c2407c2c7101d 0x30b24d8c8c90cbe) (w 0x2fb2616c9ab041e 0xf9c1e34c5b8452 0x9760ff825c98bb 0x9262fc2c70f01)))))))) (q (q (q (q (q (q (q (w 0x2542c24c618662 0x45c32e4c638126 0xfec1f94c658236 0x1954181833c87e7) (w 0x9a42048584867b 0x319e1cb845684d3 0x2d3a634c1190095 0x147c6224c6b8752)) (q (w 0x1c660678718988b 0x15fa4fec19313f9 0xa262e18a050512 0x282390c4ef0e41) (w 0x12fc404408b8116 0x21ba050c81f1032 0x54c3ee44bf987e 0x30fe02d874a8fbb))) (q (q (w 0x1ebc3d589370f69 0x54c081844c98db 0x31c618189d298df 0x2c564ad8b150ed9) (w 0x31ce0a981570935 0x1d1a63ac3030fb9 0x274c3a9474782e6 0x1d2a63bc30302e6)) (q (w 0x5cc3a84c7982e6 0x31f60b387ae98f7 0x124a63fc1670f69 0xb7c4e94c81847e) (w 0x1b1438f8507062e 0x1cc447988c90dce 0x12fa641c1530a3e 0x2d5439344bf8606)))) (q (q (q (w 0x2d5625f83d90e4f 0x19d2642c15310e2 0x19d642c884b189e 0x274a643c1531425) (w 0x59c3db83d90e4e 0x321c63f81530606 0x21c426887b68e4f 0x54c5278b3889a3)) (q (w 0x22ba59cc0f9149f 0x22be0a98b6d0156 0x74a644c15318c1 0xfbc49b4c8b8b42) (w 0x13240618664991b 0x31ba647c42f0862 0x54c23183ef1466 0x28cc6478a9c9467))) (q (q (w 0xb642318c75162a 0x2fb2519cc890b56 0x157c35982290cd2 0xfbc63683b318de) (w 0x28c45198af7153a 0xeb42318c890b56 0x1d2c1ed8bbe8d67 0x16ac23186b31096)) (q (w 0x9419681531912 0x40c52746b382a6 0x28ce0a98a549463 0x29ea58ac463190d) (w 0x54c231855f0a3a 0x1fa624287e894f7 0x29ee11f83ad14f5 0xccc0668c8d0861))))) (q (q (q (q (w 0x118c3da8c2914f6 0x2c5462786b305b2 0x2c540b383031912 0x1ace6448b1518fa) (w 0x272253dc3b31555 0x15842af84f50a62 0x147439e84f88a63 0x23cc4a6891b0baa)) (q (w 0x54c181846314c6 0x2bbc1fe83328e7b 0x6941134c8d847e 0x12844e484c303d6) (w 0x281414682d109b2 0x276c2c385c30b7e 0x1ecc19689310902 0x14c2647c15314f6))) (q (q (w 0x323c19983fd075a 0xb64614873d191a 0x16ac18186b314f6 0xc0c5188c8912b6) (w 0xefc06343fd88c6 0xeb43d0453192ba 0xff463e8c868d67 0x1fa21fecc8908c6)) (q (w 0x120448d81050b26 0x15944798c6d149e 0x31ba082c1530f62 0x13e217ac10305ea) (w 0x1aca39ec3ad0766 0x2efa275c3a709d6 0x1ef443b8a630a62 0x2164231816702a6)))) (q (q (q (w 0xff61fe8c890f7a 0x3002298ca7b0e79 0xc0c52747e98606 0x30061c08c829463) (w 0x1aaa636c7970f2a 0xd7c2e946ab82a6 0x29bc25f435f85ce 0x2efc63b8c7a897f)) (q (w 0x54c531894d11ce 0xfbc53a8c2698df 0x2e7a63bc9370a3e 0x1f6c4478893090a) (w 0x2e5263dc5d5096e 0xfbc3db889914ea 0x175463d89370a3e 0x40c3f48a4d0606))) (q (q (w 0x28c4334894d1236 0xb642f28a6311e6 0x118c25f846302a6 0x2ce225fc15307fa) (w 0x300426843098612 0x1edc5c28b9489a3 0x1f2c1ee4a4d85b2 0x121624287fa87bb)) (q (w 0x22ac2424b398fae 0xd241ee8b3909b6 0x41c54e83ef0896 0x54c2928595096e) (w 0x3cc0818a4d16e2 0x19a452785d50ba6 0x298c4a6895d0bca 0x24c44ed88f31236)))))) (q (q (q (q (q (w 0x1de21eec30302a6 0x5c407987bb1706 0xabc527833d02ae 0x22640a9830314c6) (w 0x118c23e8a7b07ba 0xf7625f84fd07fa 0x121615f81a7054d 0x21b433f83570719)) (q (w 0x14942ca8aab0332 0x17542e983d70a3a 0x25343478b71173e 0x179453188f30cd2) (w 0x21ac41d84fd08c6 0x54c181884b0fa6 0x212a1abc87510e2 0x12fc53d886d05e2))) (q (q (w 0xf7443a83fd10e2 0x31dc4ad438d82a6 0x298c4a685d5111e 0x2e0c3b943dd82a6) (w 0xf7428f82af02e2 0x253418185d502ee 0x1ed2157c15314c6 0x31b463782af09a2)) (q (w 0x40c4ae894d0fd2 0x28c4531830901e6 0xabe0a983fd08c6 0x15dc5db430994f6) (w 0xfbc225837f05aa 0x298c4ae8463153a 0xff41c68309055e 0x2b343db42af82a6)))) (q (q (q (w 0x118c53d8b548613 0xabc1fe88711096 0x54c5df438d82a6 0x10d4568837087bb) (w 0x31f463c89a10192 0xeb41da83dd02ae 0x212c1ec838d08c6 0xabe1fe82af10e2)) (q (w 0x54c0b38aad018d 0xd1415d881e871b 0x1b241198669065e 0x5dc639877b0eb2) (w 0xe343de815702ea 0x21641ec88950702 0x54c57d44bf90ee 0x554064877a89a3))) (q (q (w 0x134435e870d02e2 0x2ef44968111097e 0xe041c687bd0e32 0x11f453d83d9112a) (w 0x226c43b885908c6 0x2e0a1c6c3fd055e 0x5c4226877b01e6 0x298c5df895d02ae)) (q (w 0x1ef225fc15308c6 0xf641f784bf155e 0x216443b8463153a 0xe341fe82af1136) (w 0x300c47042af82a6 0x8a426c8675065e 0x54c42b87a10ab2 0xe3453787e8871b))))) (q (q (q (q (w 0x29ec1d983ad08c6 0xc0c082438d82a6 0x3cc0818b850f76 0x11f4231841b1462) (w 0xabc1c6843f14f6 0xcf40b38a60820b 0xaf4470438d8f76 0x31f4197881107fb)) (q (w 0x156411484d913f6 0x54c43a84630f42 0x212c1818c85097f 0xecc1d68463020a) (w 0x5c413f410594f6 0x5c60a987690fd2 0x2bdc0b88c610e4d 0x118c53d81050872))) (q (q (w 0x4160a982af075a 0x298c4a684f90fd1 0xbc4442417182a6 0x9fe49b8153111e) (w 0x226444983030d55 0xd7a13fc4f904fe 0x25340ab8c7d1682 0xc0c5318a130caa)) (q (w 0xfbc214817104fe 0x5c60a984ad15ae 0xc0c2318b41149d 0x29820bac1750192) (w 0x5d43d58c4f067a 0x10fa13fc15308c6 0xa6c263417582ea 0xe360a9838c86bf)))) (q (q (q (w 0xbc4531833d0f6d 0xe3427c895b18a6 0x118c13f817502a6 0x5d621f83b3075a) (w 0x5c40ba84f906ad 0xecc1d6847d08c6 0x284a082c105055e 0x41421c8c891852)) (q (w 0x4160a982af08c6 0x21c20b8c02f00e9 0xff20bac84b07b2 0xcbc2ac881f09b2) (w 0x31a13fc1531142 0xcf60a98167147e 0x1ef413f890d1135 0x216444a8381067a))) (q (q (w 0x13e444d427f90ee 0x118c13f8a7b121a 0x4141d983ad10b2 0x10e4545877a84ff) (w 0x414157827f08c6 0x1ff43ca410582a6 0x298c4ae8153126e 0x29455d427f82a6)) (q (w 0xc5c1f787b50862 0x298c4ae8b6304fe 0xabe0a988f30c36 0x1e3a18bc1531191) (w 0x2eec3c5433d82da 0x313c50943579096 0x3134157438d82a6 0xe3623182af871a))))))) (q (q (q (q (w 0x1d2c1fecc8113ed 0xe3442587af00b6 0x21c21c6cc89020a 0x3134157884b1782) (w 0x54c6448463071a 0x19940478584855f 0x11ec157438d8862 0xf643db42af820a)) (q (w 0xb142f7447d8f56 0x14b4555873c89a3 0xd5c486879689f3 0x54c47986c50ffa) (w 0x29ec54e83ef067a 0xabc58a846309f2 0xcf6082847b020a 0xe9c14889810645))) (q (q (w 0x18a42cf82d909d2 0x41419e82af08f6 0xcf65b182e6855f 0x168c2d88c130e2d) (w 0x13242be85850b0e 0x1f642ac84d909e2 0xfbc21b83ad0f42 0x125c607827f07b6)) (q (w 0x2324509891b0e26 0x32423183b311e6 0x54c1578105087e 0x54c2318a13189a) (w 0x1e3c18084be84ff 0xeb41d9853104fe 0x1e5a13fc10508f6 0x284c607890d02da)))) (w 0x11ec13f846302a6 0x27f820a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(18,1425502),(19,119310837670039),(20,128106460790951),(26,117660227911766),(36,114363102224523),(50,4612231017208178212896),(51,8707854105771483734153),(61,1099011914909565142),(67,8117414157133615882380),(69,116010557571221),(72,114363101438023),(80,5111761487560843624708091140243488),(81,455616342022563348727372857480),(86,963870386016215063),(95,118477903405421912725274630),(98,716156463526002742),(99,12765561280205473407007),(105,9187311814154826997899),(120,65288783476248604570755208),(130,76171292748756839694975035),(132,132502963200081),(134,1825580289944514897476308764278790),(135,6715331001493094449206),(149,981886983952629915),(150,1139547611231649980),(154,891425031574052344718489354278),(162,117570471193471488694116358),(166,139103993348315),(169,95),(172,86441664356074460052430873),(178,1585329197549871121),(181,9335137965575863779358),(183,59485062437019639940397353020015837255),(184,62870636635070971071570060),(186,1080983771161509969),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,111234457600773039487164461),(203,16175030479),(204,14905419600110310195234),(205,1878064824006098994),(207,117570471175457090184601610),(209,194621209362531),(213,1324087979945549830),(214,1324114368224616454),(216,1040418382992457758),(220,819750800968704134),(221,1035927981128999046),(225,6494033124652764766344),(226,1139547609687875765),(232,9335174030106943537182),(233,1121530463808970968),(234,8043694749126906568850),(236,72543223806133317556904076),(243,57491443542417847953778846112267059206),(244,1342130966025822218),(247,9187577560622870315189),(252,837765199746654346),(253,1053944578930204810),(259,108211921663782136115421222),(262,98967926169768),(264,15503909071),(268,5111711970866114490478215791067284),(270,9298240007368015610001),(271,71333560125763489681875089),(282,921139219441970303187357696050),(301,11289668611578937106450),(302,2312442299146564760276648040136722),(303,282270278373146871828672757766),(304,1139544861982433437),(305,51680737886233),(307,4243233078744483151910),(308,1094498968694874259),(310,837769598330101906),(311,4125806661722910743014263376384913609589063714),(312,1089971177462849682),(313,134704335896755),(314,9335174031210683621558),(319,74962366929142210520268859),(323,126034796609696959604080660),(324,75264635376617605148623000),(326,9187577560622870315190),(327,549957784193497929607120731413282958934050),(336,950361788171845811),(341,1787984033285210178),(342,1139544862318100653),(343,73450397984372782437875771),(352,2028404386284037923462673126735878),(357,111829918476942290041921591),(358,4026990623),(362,1121530463741853912),(375,1139543212648169648),(376,4612231016111619686479),(378,27808651527886044909617183),(379,129206576603275),(386,11585118260682304167978),(388,8855491084563197567006),(390,1121523865060548665),(393,2515266397298923014271456770277404),(395,413),(414,94906506713487256108621874),(423,990912328639144093),(424,15772278929),(426,1139544862318485692),(430,1058466873409249419),(431,108202661326179745518772275),(432,11437499272096421175334),(433,846849518089057877544720253000),(434,544997683627491360),(439,927825093705998360),(441,1035945575932575878),(446,846853145309238580850876645446),(449,15089945614031377539106),(451,12765628834200420605963),(452,1486237360290619402),(453,1486246156383641610),(454,73450582442805770187129014),(464,1062978719373934731),(478,8670987648569691422859),(481,797232803033186448),(482,12322906976431257542726),(484,1040451924875935951),(485,14020088512500852293692),(494,6174670880),(504,8670987648569691291822),(505,2332724718724998235238793394339846),(508,120410617389210),(510,1139543210701602961),(511,12470404365078758055954),(512,12470512451469814947858),(513,465561775529117575924014466722377843097634),(532,119861331779735),(533,4464621029226762076208),(547,1090000317608321238),(554,1121528813870399654),(559,990912328102002771),(560,98416425255046),(565,1058472916629209118),(574,1080977170870444062),(575,827018908498869183998549639238),(576,68727262109756),(577,1585335794150318160),(578,11437526317883373985814),(579,3394561215127013769238),(580,1540294300586926150),(581,130304208887976),(582,193519348686880),(583,1085497266528452713),(584,3210048751038095417370),(585,13825851550),(591,136905372336297),(594,194620672491619),(595,194621209395299),(596,10551929453568162258970),(598,15705358563),(599,16242229475),(600,16242262243),(606,129207314809039),(615,8523413684433464967302),(616,117270269065076169429549090),(628,16980541628),(629,132506923540653),(630,16174653585),(635,33853944816827836330737698),(637,2711851),(639,1044962122311327951),(645,1121523315976298665),(649,8707921672960638042284),(650,1058470171138973869),(652,15772434602),(659,1639371844329750572),(660,1540294300586926102),(661,1639378441600868396),(664,1117026314425819357),(667,614090803705735664514888999083),(670,132505111232685),(674,139104395952316),(683,1139547610761887925),(695,13651113095330339184727),(705,9003105606938620502163),(711,9335137998015349260457),(716,13724918087124272185396),(717,8929282601847367581903),(718,14362820694),(725,10604380193),(733,9335174027362258354361),(738,1121523865061097589),(743,986402679817879606),(747,73148498570862451916169422),(748,10884029392041627942946),(755,14351864145614343323654),(756,68723436552224),(757,14499438098204019736582),(758,75264229273503114548084790),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,9335169526510202257615),(765,37783101309046964621672465),(766,1932159145416032288),(767,3547451),(768,9298280542513844240600),(770,23576488605835282576654342),(771,720655664368648241),(772,3514649),(773,1540282755446235158),(775,3318043),(776,139104060121269),(777,3547421),(778,3383583),(779,1292566082363932698),(781,3514655),(782,423355959239458838),(783,14499591230488700059682),(784,111829881547431942942285874),(785,14794739135668052885538),(786,1769969634775728194),(787,1139547611231387805),(788,1139547611231617208),(789,416),(791,9150679567226556440774),(793,119311441748175),(794,139104933011644),(796,1080977172481056822),(797,2271877487495047783010237644292127),(798,315),(799,3186995),(802,3350835),(803,3187015),(804,3383607),(806,3449143),(808,3547447),(809,1121528812326559913),(810,3416379),(811,139104932561077),(812,1121528814205984976),(813,2515266397298923009767857142906908),(814,711649014735487009),(818,8966135548799832473746),(820,3547457),(821,3219787),(822,247613397955916365074981273606),(823,3252579),(824,13892198475),(825,3285329),(827,1837523629186285634),(828,3285353),(830,129207784661199),(832,1121528813870309583),(833,34458149440711615975153682),(834,12212194965348715659298),(835,1824012830304174146),(836,15772295338),(837,3383631),(838,3481935),(839,3514703),(840,927841588460568607),(842,1035908187906162790),(843,3187027),(845,1089970077414260850),(847,1040450275608510671),(849,1751932143837470730),(851,3514711),(854,9187573052624927580329),(855,7674755361853124558879),(856,10551947470165694996502),(857,16175046832),(858,86441553801713007995387935),(860,30225285546889652440727562),(861,1080944184179867760),(866,3514715),(867,69823804979453883109982342),(869,1116972981198831736),(870,1053922586415644778),(873,4464634540575400001568),(874,15906504911),(875,139103993290962),(878,47833453879327),(881,37783396492999086157127754),(882,3416427),(883,3481963),(886,33853944816845430396043308),(888,16980254908),(891,13577366650333239312401),(892,4612194984016132948048),(893,1089992070801309903),(895,4665422206396500108919018169270406),(896,3416435),(897,3449203),(902,1585329197416046624),(904,100949254004974105169363023),(906,127007486197895),(907,98968060395688),(909,1540278906819895327),(910,14020088509751536091181),(912,9187564043226314358990),(913,14832763087),(914,13355924648406880313355),(916,1139543761330290895),(917,1558314196654440474),(918,139104597410001),(919,936828446482432033),(920,3473502),(921,921139219441970303187357958226),(922,1441184320109936669),(923,10470162465),(927,9335174030110165246160),(931,113259361976353),(932,1010267275345448851108805279782),(943,32989308665882),(944,120410080518298),(949,1116992773615460380),(960,277328793864097631546246447120),(961,423371354281426970),(966,1135043460169924701),(976,132505983910064),(977,104576031414278396255133725),(991,132506655056079),(992,3911061065631327731718),(994,819735405792378934),(996,837749804301860922),(998,927840490828922958),(999,124531165899530459224145952),(1000,127558852329543),(1002,981883686357368922),(1004,1139547061341700304),(1006,9150404802557564420126),(1008,3506207),(1010,1139547611231641815),(1014,1135006073687965820),(1016,1094495670428213395),(1020,1878064273109434418),(1021,2535600817311215543840439949131810),(1023,6973711533054328791094),(1024,68725785427997),(1027,136351656902713),(1031,1441218403963764753),(1042,1441182120080048145),(1069,8043744286519219970071),(1071,26296202859679909463449626),(1072,1135020365459718175),(1075,117269494108169190139822114),(1076,1121528813870096557),(1105,1062978719843696715),(1106,13208805619304965660770),(1107,1504246261309063238),(1108,1504264403250921542),(1109,196819561537571),(1110,2629919),(1111,2213857004418918203417),(1112,11878760480),(1113,391857152744226838),(1114,86447346669393529881427990),(1115,13893189777),(1116,3449209),(1117,207261968826400),(1118,1094503917638443206),(1119,614074478373506852884576665632),(1120,23622975519),(1121,13208413748962376736809),(1122,8486484160886587252763),(1123,360305564456271894),(1125,3088695),(1126,8121122872),(1127,1044962121035858055),(1128,2515318406800869481699318094643232),(1129,3383611),(1130,9187527987483609186358),(1131,1080950781651853342),(1132,72539681625892216029675560),(1133,1094503917571096746),(1134,3481959),(1135,297140974715045566830726365236),(1136,66527433572408),(1137,544999334170386526),(1138,1058466873409683663),(1139,131955220938833),(1140,1117024664487215302),(1141,118211393175687),(1142,1695942),(1143,3547423),(1144,120960977592403),(1145,3506270),(1146,10551947485560669921311),(1147,1080949679992578107),(1148,15772278865),(1149,2535581007851665260734022372622370),(1150,8486470663288824971398),(1151,226505704210464),(1152,1094477525801844870),(1153,1396182408629731366),(1154,1441220604195176496),(1155,14020088512500382261301),(1156,1094498968963571890),(1157,139102986346675),(1158,7584055375),(1159,2629947),(1160,1139543212648366288),(1161,1121523864993988761),(1162,1139547611231568050),(1163,37782916783059432370339869),(1164,1121523314097201318),(1165,3514721),(1166,2892097),(1167,8486430102296889712670),(1168,616566985867709921997995073568),(1169,1540348726613663766),(1170,707150362641645626),(1171,3383643),(1172,3468402267056396386336),(1173,14430101639),(1174,1134987379708313724),(1175,1040449725382910154),(1176,3440734),(1177,120960977592474),(1178,139102919450778),(1179,481935743771099215),(1180,68723436568618),(1181,2629943),(1182,1121528812259319953),(1183,3449175),(1184,2810143),(1185,28412966809682179250143254),(1186,3383639),(1187,2547999),(1188,98967590625448),(1189,360331405865566240),(1190,3416445),(1191,1121530462063755417),(1192,1747451636638875714),(1193,1139547611231699122),(1194,1139547609419391129),(1195,1094504467595583658),(1196,123615100291544634567647238),(1197,8389353504),(1198,3416411),(1199,127008023118031),(1200,1139547611231748312),(1201,9335174031210079535318),(1202,139104395854000),(1203,1085494517078286505),(1204,8486484121853924925523),(1205,138548934582331),(1206,563001633689305117),(1207,8634058074443668545626),(1208,73450582456316567458594962),(1209,8633787858466026315806),(1210,8929278060856559296542),(1211,13651113095330943262770),(1212,51681006321693),(1213,132505111175335),(1214,9150670557827942449320),(1215,3481969),(1216,129206173802669),(1217,120410080493651),(1218,118211460325511),(1219,136351858475181),(1220,3039543),(1221,8855274911783164182555),(1222,8486484144393913065499),(1223,2028404384168011861222355525255174),(1224,851282596369686674),(1225,9298275992726473170974),(1226,1135026963468754974),(1227,114363102060679),(1228,139103993192618),(1229,174),(1230,1044962120431968425),(1231,14698537158),(1233,1040449725315375251),(1234,1058466323385409671),(1235,129207784136843),(1236,129207314800838),(1237,1139543212648317098),(1238,1040455773166624934),(1239,16174932170),(1240,9335043359741816799264),(1241,1139544862318485724),(1242,187),(1243,13651108582383788974135),(1244,139102919475402),(1245,1540340481685938263),(1246,1441220608355901472),(1247,1116992772810154000),(1248,837768498281513018),(1249,139104060407989),(1250,11585073225236054728730),(1251,13355960682153647882282),(1252,810742502202261534),(1253,93696068076206599713513494),(1254,132506722107441),(1255,4243174508307478405146),(1256,1058466323049865370),(1257,14020088508102268911676),(1258,120406858768467),(1259,1094495120404078731),(1260,1117005966950203423),(1261,3449191),(1262,127008023109834),(1263,968389382498336903),(1264,1135044011537268952),(1265,132502963167313),(1266,120410416431258),(1267,114363102093451),(1268,14020966716625668972576),(1269,522480785271013458),(1270,1914089222441615402),(1271,138555110105277),(1272,122407096840658888262115334),(1273,12765709907790410670106),(1274,16175161551),(1275,139104395591825),(1276,16175136944),(1277,423388946534629408),(1278,129202415288454),(1279,819754099772031030),(1280,1094495120471548054),(1281,4464634535077707448352),(1282,136905573990569),(1283,132506923581647),(1284,13208386729564038815782),(1285,14698561690),(1286,127008023109713),(1287,129207314800794),(1288,563016481593081912),(1290,423388948615282714),(1291,8892262983769364078737),(1292,68725584314442),(1293,247615514129579594972783525894),(1294,1099011915513651410),(1295,100067302621214),(1296,7505387856700126030729720984199195),(1297,1121523863249158325),(1298,13356005721448725102666),(1299,1121528813870252208),(1300,1135026962529230864),(1301,1695815),(1302,129206643671210),(1303,1116991675178483832),(1305,183),(1306,1139544862318485723),(1307,86441664356061815668711446),(1308,1040449725517127830),(1309,13466420430076284846086),(1310,120960977551507),(1311,190771576406048),(1312,1139544860908757149),(1313,1414162721943052317),(1314,1044962122311000233),(1315,139103993348303),(1316,1657386792527913033),(1317,1049465169229701254),(1320,1657386792527921231),(1321,51683153674269),(1322,1499230),(1323,12987070839973459787793),(1324,601707171482019217629267410998),(1325,1139547061341610099),(1326,14698545359),(1327,3468397745861227175958),(1330,68725785231389),(1331,11437373169657520209951),(1332,8523413693231168536710),(1333,1094503917571063974),(1334,25233924197),(1336,563013732344250460),(1337,1855551773738893372),(1338,972895731106177177),(1339,1139543210836074669),(1340,1094503917638443174),(1341,133606435250397),(1342,13355924648408021327914),(1343,139104597278893),(1344,423370803921633306),(1345,1139539913509036205),(1346,14832754890),(1347,423369154989801494),(1348,118761685926023),(1350,96218676338727),(1351,1121528813870317752),(1352,138553096110173),(1353,13651113095330338922551),(1354,981886983817895994),(1355,1139543212648366256),(1356,73450730012249808406995078),(1357,1040455772629491847),(1358,1035946675981140174),(1359,1139547611231781052),(1360,132506722107533),(1361,7600878270131204579382),(1362,9335169527061702738093),(1363,1657386792527716400),(1364,1896072624640639046),(1368,1139540462862180509),(1369,15906496714),(1370,8486321992267675230262),(1371,96767761850504),(1372,307044495029306091031178526772),(1374,972895730301067417),(1375,13208413754460270772294),(1376,1121523315976634537),(1377,1139547611231781084),(1378,1121523315976364201),(1379,1121529913046130869),(1380,8389353552),(1381,76472675437228434505547921),(1383,1139539913106366621),(1385,309515236398254127625273671714),(1386,15089999657227509891106),(1387,1135043461848514770),(1388,124806650757288),(1389,2028456387322359815825276063072266),(1390,12322934004626561294410),(1391,109416679050727388246532170),(1392,1914091969341636678),(1393,544987235649716256),(1394,990912328102027403),(1395,98967590600871),(1396,123616539322239865447612450),(1397,30225396254380090508771338),(1398,98967724851368),(1399,8892141388778314014750),(1400,134156726722611),(1401,17780452892579304667063722362439794722),(1402,1139543212648267957),(1403,1121528813870358736),(1404,4612194984015461744688),(1406,1040450275608019079),(1407,139104060317884),(1408,1121528814205984944),(1409,655392),(1410,1139547611231781083),(1411,1712160),(1412,1135007167762841632),(1413,114852565067372739238002739),(1414,7490215850328657715346),(1415,1139543212648366301),(1416,1896078671618916402),(1417,1666466560019808338),(1418,1810464),(1419,2271889873848535090615370251567138),(1420,226503153811488),(1421,9150404784419448447030),(1422,129207314800711),(1423,4026990624),(1424,1099011914909573335),(1425,1094495120471548039),(1426,13577366650333239771215),(1427,6863008500583537827867),(1428,990912328102273181),(1429,9335169527061367193780),(1430,136903694680181),(1431,136903694131257),(1432,1878064824006230066),(1433,4612231017210527318076),(1434,1139547061408858332),(1435,66497856865312223794495628),(1437,1094495670428688586),(1438,129758144512221),(1439,1666456664482406450),(1441,11437499272096421175318),(1442,1053941280395296874),(1443,901329760961728956335557001259),(1444,175925887434777),(1445,9335151512113102282978),(1446,8117288054694580748433),(1447,1089992070801309898),(1448,1139543212715114672),(1449,139104395690160),(1451,981870484633411611),(1452,1139547061006073971),(1453,113652309244507547402813512),(1454,75264524642109965081100456),(1455,1139547611231748280),(1456,1035926881885814886),(1457,711654509138894875),(1458,1085495067438088337),(1459,133605361377434),(1460,9298276039463637147858),(1461,11437373169657520111647),(1462,1441184869798633497),(1463,1139547061341618291),(1465,12684034080),(1466,1819518574713471015),(1467,1089990971088363718),(1468,4612194984015730294826),(1469,132505110683753),(1470,837769598330101899),(1471,123616354679162591376637986),(1472,9187406391946964574286),(1475,1094504467595583690),(1476,1441220604195176480),(1477,9335174030111171870889),(1478,6936696433977169379421),(1479,238048294404121),(1480,14942425704639981224002),(1481,132506923581659),(1483,129207314800721),(1484,968389381894381703),(1485,936860333661888648),(1486,2434178864865948503441732438204450),(1488,118761684885527),(1489,39216688545572549826014866463673000076),(1490,120960977158219),(1491,132506923434160),(1492,76472675473257231524511897),(1493,62128715849760),(1494,1085494517749383337),(1495,15053106169082238533698),(1496,1058470171944280203),(1497,15906595026),(1498,132506923630737),(1499,129207784677578),(1500,262473513392650549699564290058),(1505,1324114368224616471),(1506,139104597450972),(1507,66499000730108219589451930),(1508,7708226811039945284971416212938800),(1509,7674566196924947456136),(1510,8966099522201434030248),(1511,1396146124410241031),(1512,544997684231782456),(1513,1914089222441812010),(1514,927843787483856927),(1515,16175136989),(1516,136905372786909),(1517,1058466873409659027),(1518,1139539913106604205),(1519,139103993299132),(1520,1085496717511090321),(1521,1117012562409136157),(1522,132506923524266),(1523,1121530463808970936),(1524,23624032287),(1525,8670956118424497135763),(1526,1441220604195110944),(1527,432),(1528,321),(1529,4026925088),(1530,1121529912375025817),(1531,96768768655403),(1532,96768767647783),(1533,206716307046455),(1534,13208332681419566997542),(1535,2028404384168011874736454016098322),(1537,1117005969499996217),(1538,9150404814659709632569),(1539,1121530463137374361),(1540,1139514620849135674),(1541,1139540462795194525),(1542,1080962878159519856),(1543,113260167282721),(1544,111829881506892948957519927),(1546,1121528814205984971),(1547,1139547611097522384),(1548,12765628834200219279389),(1549,128105185681579),(1550,856725236208822013031818412063),(1551,111829881506892948152139803),(1552,73450582451812417672675496),(1553,1288061931101593622),(1554,1134993977180651599),(1555,131951596797985),(1556,10604445729),(1557,76473745663672969002844328),(1558,76473450479738993235148974),(1559,34759975013187609233186838),(1560,995388986473152651),(1561,9298140900131283918875),(1562,132505111453872),(1563,9150666051479267893455),(1564,1040450275608486038),(1565,4612208498113751269468),(1566,8670987639219748421766),(1567,981863889644412959),(1568,1094495120403980427),(1569,102264782405665),(1570,579393721486876025016562384936),(1571,1058470171944542355),(1572,55616380669045303061651592),(1573,626446022704158281875865084041),(1574,10604478497),(1575,113260301500449),(1576,1139531116342124698),(1577,126454441230369),(1578,9335169515515353694236),(1579,16644497528),(1580,203417369329699),(1581,1441249195926708256),(1582,132505044336838),(1583,2454448890835900699883448677187600),(1585,133605830647955),(1586,8080385559347973898273),(1587,120960977617035),(1588,7453326872378002735243),(1589,1090001416717295830),(1592,14020088508102268911675),(1594,74960116142587303669530654),(1598,119857371365409),(1599,128653464518689),(1603,753696),(1604,159),(1605,9187573055923462799541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c19182150f41 0xb6432c84ad12a6 0xeb4082859f09d2 0x309a1abc27f0766) (w 0x126424b8c0f07b2 0x2bc422644bf82a6 0x1b242ff8b63067a 0xcc40a986bd124e)) (q (w 0xd5c226c4bf004a 0x167c27482fb0872 0x118c08282af04fe 0x8a4359435782a6) (w 0x118c3c7816913f6 0x4142cf84e905f6 0xabc13f84390eda 0x295440844f982a6))) (q (q (w 0x1b243348b490576 0xbec23184990a4b 0x5a4082859f09d2 0xd5c21c876d0f1e) (w 0x11ec0a982af04fe 0x55c4fd4169820a 0x8840fc804502aa 0xfbc21482f503a2)) (q (w 0x2b640f0828b0b02 0x144428b89810452 0xb6448882ef09ea 0x11340a982fb0b3e) (w 0x54c17d84390b3e 0x13e429284be85eb 0xbd421c876d05f6 0x13a41d683b3074e)))) (q (q (q (w 0x118c08281690b3e 0x11ec0a982af04fe 0xca44134105820a 0x9fe4ad883482d3) (w 0x9fc0b383310f4d 0x4140b48329020a 0x90412189c082d3 0x54c0b48024855f)) (q (w 0xbd60d7891882d3 0xd5e1b681b509ad 0x10a61b681b309a9 0xcc43d38a3f1831) (w 0xaec5c7444d82a6 0x13a43b286c905f6 0x5b423184390932 0x9225fc1530f0e))) (q (q (w 0x118c3c3816d089a 0x5a423d8153104e 0x1136082882d1046 0x14c441784db117d) (w 0x1e1c0b6883308c6 0x54c0828a7b1056 0x20cc40482bd089a 0x11ec0b444d7820a)) (q (w 0x17f417744d789ae 0xc8c1a082150cce 0x14b454f861105f6 0x5b431482d50566) (w 0x167c2318787097e 0x9d4404847b02a6 0x5a4082844d09ae 0x5a60a98ae2820b))))) (q (q (q (q (w 0x1fba13ac3290fe9 0xca4012444d8652 0x1baa012c153020a 0x59c3dd41058cde) (w 0x135e0b387a4897f 0x30aa27cc1531429 0x13d42ac452595b2 0x9651980248a63)) (q (w 0x174e01285d71539 0x19441a28a8d054d 0x54c50145d78cd2 0x5460a981508bcb) (w 0x127220fc153083d 0x54c24c449d82a6 0x113e0a9844e8933 0x126a225c1530895))) (q (q (w 0x54c24b449b82a6 0x108e0a98422892f 0x1082212c1530849 0x54c228442182a6) (w 0x17f60a988fe88a3 0x27ea337c15312d9 0x54c508467582a6 0x1aae0a98a368cff)) (q (w 0x24c2375c153150d 0x54c479471982a6 0x1cc60a987308e4f 0xdf239ec1531501) (w 0x54c30e437d82a6 0x1d2e0a989208c3b 0xd8a3d0c153122d 0x54c37c436382a6)))) (q (q (q (w 0x99e0a982668df3 0x1b4a3f4c15313d5 0x54c13146d382a6 0x1ff60a988e284c7) (w 0x2cca45fc15314e1 0x54c0ac48c982a6 0x238e0a98b7882b3 0x2002479c15315f1)) (q (w 0x54c3c1480182a6 0x182e0a9860a8f07 0x273a47fc15312f1 0x54c468491782a6) (w 0x24660a98bd091a3 0xbc2490c1531875 0x54c47042f182a6 0x24c60a98a6491c3))) (q (q (w 0x2eaa491c1531245 0x54c1b2496d82a6 0x10ae0a9842a86cb 0x297a4a1c1531285) (w 0x54c0b2497982a6 0x26060a98a5282cb 0x24a24d0c1531361 0x1a9c211415382a6)) (q (w 0x1ec2d08c209253 0x25064a0842480f7 0x266a4d8c37f0895 0x13409f49cf844e) (w 0x27ee5d0845093d7 0x170c158832704e5 0x104c041866c84e7 0x106403c866c9407)))))) (q (q (q (q (q (w 0x19b62038a388833 0x284632c8217144d 0x29c06d807902a1 0x284e18b86bc80f3) (w 0xcc44014497892e 0x1d250ac1670f72 0x39c0364a31875a 0x25343154a37828e)) (q (w 0x4fc0738074947f 0x44409f4a4d80aa 0xfdc27c4111809a 0x294e1fb8450949f) (w 0x14aa52ac1d10f75 0x8e44cd4a3b9476 0x25942aa85ba94bf 0x16ee12a882e8aab))) (q (q (w 0x12a4b2c6530b8d 0xf9c60b404b8092 0x7940f18a3a94c3 0x298e111899a9477) (w 0x82e105820305d1 0xaa20f3c05f03cd 0x74c54e4a6584aa 0x29c611e899a94df)) (q (w 0x27da53dc23f0d65 0x14ec5584a81847e 0x2b045c584b0950f 0x1fd24b0c4f512c2) (w 0x1f3429d8b010472 0x29840e985a512c2 0x298618b8b1892c3 0x2bb411f800f02e6)))) (q (q (q (w 0x1694006800b000e 0x8a429d82b30ca6 0x15842ac85c70b7e 0x13040488502801f) (w 0x1c6431589db0dca 0x2d844a9869b0946 0x14b456c8717168a 0x13d426c851d0a76)) (q (w 0x276c4524091801e 0x1a6c25184d90e32 0x1b3456c871712a6 0x1c4a48b611356) (w 0x13d456c800d0016 0x1c8c2f045c7801e 0x24604885c714ee 0x16942e182910aa9))) (q (q (w 0xf9c4b0800f0122 0x2462968afe801f 0x17822aac3a50a21 0x14ec4d584eb041e) (w 0x3c19687f489d7 0x107421988488b8f 0x13043758353014a 0x16fc2e184d90566)) (q (w 0x161c1f7871913b6 0x213c12a85710aea 0x171c40687190e06 0x208a20ec00f12c2) (w 0x3c42a841d04ea 0xab418d826c84eb 0x15fc4aa8b81012e 0x18a42cf82890afa))))) (q (q (q (q (w 0x9d2144c00f0b8e 0x12b414488550946 0x2584007884f09fa 0x21442968b4a84eb) (w 0x2fca144c00f04ea 0x2a5c1f682290e8e 0x83c3e684f50a62 0x16941d385e105f6)) (q (w 0x14b44d585110512 0xa26007827510a2 0xd0456c8261181d 0x2a7c159861105f6) (w 0x12bc5c586290b3e 0x9d4428852d0512 0x258400783170cbe 0x9d60af88ae84c3))) (q (q (w 0x7a2144c97f0e61 0x80401f838b09f6 0x1b1417582e708a2 0x15d438387050bfe) (w 0x1a9c212403f8206 0x66e0cd862a883b 0x13ee0c3818b0a11 0x1ca298c3eb0abd)) (q (w 0xcac3d645bf805a 0x1cc22e3c1670b3a 0xb4397461193da 0x1a6e23384988ca7) (w 0xb5e2de829505ad 0x16f602a83ed00e9 0x288a38bc09d027d 0x1b9c398472f8522)))) (q (q (q (w 0x1eb618b8a728e8f 0xfa452e47f58a3e 0x22961f1849a9093 0x1272457c27b0be1) (w 0x8cc37b496187b2 0x27b60e58b168def 0x1c9a511c29b0269 0xe043084a738d1e)) (q (w 0x15ec179845a8c23 0xd419487f685e7 0x15ee1c08450806b 0x2044406881707ee) (w 0x2a2e51f85d48fef 0xe400a81e3131d 0x18ac32a861d05d2 0xdc00c85f2951b))) (q (q (w 0x29cc3884aab9152 0x2ab623883dc8e23 0xd6c494c9290e4d 0x814141898e955f) (w 0x1e406d81c90026 0x2a2a03cc0dd068a 0x162445f41c98606 0x8ac11784d08507)) (q (w 0x107a268c3430682 0xf844a848bf9436 0x115c586845a931f 0x2a2e0ad87349437) (w 0x142203cc0790681 0x216c3d747478e8e 0x20ca558c4890846 0x40c4174abb857a))))))) (q (q (q (q (q (q (w 0x16242b84acd90e2 0x2b8e01d85e695a3 0x25f60ce853b12f9 0x2e22576c2550e79) (w 0x20fa49dcb431276 0x2bc61a4834d0a06 0x227415e8a1506c9 0x27ea57cc32d1036)) (q (w 0x21ca4fdc6b10206 0xdfc50a89fb071e 0x25e443949fb879a 0x10e43bb838f0156) (w 0x2fbc4ae88ef13f6 0x2be41f483cd0c56 0x20c4196881b142a 0x27ee19887b90652))) (q (q (w 0x124109850d03f5 0xd9c5258049844e 0xf341e785610abe 0x225c1f5823f130a) (w 0x7ee196832913f6 0xf8c58142139336 0x84e1098755142a 0x116c44f846318e1)) (q (w 0x12f41f7889118a2 0x3d443984250f32 0x12a435a80bb01e6 0xcb4198881b0f72) (w 0x10961e78353142a 0x84c43288311336 0x1c6449f862b129a 0xb32109cbef11de)))) (q (q (q (w 0x1ee421c87770576 0xc0c196881b1912 0x289c44b450d9006 0x8a424e83d307b2) (w 0xc5c32f86bd17da 0x219405d8aaf1112 0x200c196881b0a1a 0x143650a8c890f72)) (q (w 0x7242e884170b31 0x166618b871f0606 0x321a109c3d30425 0x2a9a3bbc463142a) (w 0x1bcc17d85e10a3a 0x17a418b8bf3113e 0x1ddc4188a1510aa 0x147410985508f33))) (q (q (w 0x227c37982fb0bc2 0x28542f4831717e6 0x84e3cc87771062 0x7ec4328be90849) (w 0x6620fdcc890f72 0x21fc42182b51556 0x67c37544258fc6 0xd0417e82dd0bde)) (q (w 0x3ec22e837f084a 0x21fc42180f301fe 0x32243dc8a150fc6 0x1c9c34783170cbe) (w 0x1dde17e8198884b 0x17416085f305ce 0x17fc30e80b1016e 0x118c386479997de))))) (q (q (q (q (w 0x1e640818873084a 0x23bc35381fb10aa 0x2fbc39386bd0e3e 0x1f8c43f8843062e) (w 0x206c64487b9142a 0x8b44018755065a 0x20c410982310466 0xf3c014804883f7)) (q (w 0x8fc5b28531079a 0x266c014c3eb065a 0x17ba024c1fb112e 0x53c0cf82e705fa) (w 0x1bac0a288668427 0x17fc16082130c3a 0xbfc5f9421397de 0x197c41282130456))) (q (q (w 0x210c02b8059062e 0x1ee450a87e310fe 0x266c196881b1912 0x12602487551062) (w 0xe7e1cf81f50a35 0xe941d386591669 0x26ac257852d0a2e 0x2c042578554884b)) (q (w 0x21ca298c2ef0a5a 0x16cc0818587146a 0x198c46988b905d2 0x227415e83410cbe) (w 0x136404882fb0a62 0x7841108a9705de 0x32243dc8a15084a 0x13da212c32d1036)))) (q (q (q (w 0x1c362e885318412 0x227428685c30b0e 0xacc0e382b5057a 0x197c38f8bed1712) (w 0xc5c1818a150fc6 0xcb440d8425113e 0x266c27e8855112e 0x3cc5d28872884b)) (q (w 0x82417486110a0e 0x2fbc2ff820503fe 0x84a283c62b0dca 0xbfc15c805d00be) (w 0xc5c32f8343068a 0x2e244fb889e8a1b 0x1e6402d81c70eaa 0x143411483170cbe))) (q (q (w 0x1f8c50a8c890f72 0x30d22e1c84310fe 0x40c439845d074a 0x1acc28385c301e6) (w 0x32243dc850d0452 0x210c43f87e3142a 0xa8c16d83408a0f 0x206a2e1c1bf038e)) (q (w 0x2244401832d0a0e 0x225c0248855084a 0xef2024c83103f6 0xe945cd41fb8736) (w 0x10960558978877b 0x4f2283c09105dd 0x27542104611822a 0x1ace38c893f190e)))))) (q (q (q (q (q (w 0x1e523aac97710dd 0xe6428b479992ee 0x55c03585aa8fc7 0x25d4598862a9037) (w 0x20723dcc7b90f66 0xfbc20f4831865a 0xda61b4899e9087 0x158242ac23f0ac1)) (q (w 0x8fc4cd486589ea 0x21ce6288c4c90cf 0x442444c59f0af9 0xecc635411182ee) (w 0xece0c38bb882ef 0x280a448c4b513d9 0x5ec52648978696 0x25d620d8ab0913b))) (q (q (w 0x28ea1f9c34b07e5 0x5b44c04977830e 0x27562548034933f 0x4324f6c4391645) (w 0xebc513410d806e 0xaf43d249f79602 0x280e48e849893f7 0xdb40c94a158682)) (q (w 0x31045b38437023e 0xfa44c24a35880a 0xc1e183871c930b 0x114422580f31719) (w 0x1c7628f87a08897 0x11c422e89250f0d 0x4ca3d0c44108c6 0x306c2ac40d981b2)))) (q (q (q (w 0x146429785550abe 0x1db405588108267 0x4ac02081469477 0x8640a04041825e) (w 0x212c08188228257 0x40c2bd42198f56 0x7e65be81f89497 0x9ae204826b0b09)) (q (w 0x2022526c9fb0f75 0xaf444c4aa79576 0x25b444c4aab9032 0x4b410d8ac29563) (w 0x2be615e8b889577 0x8cc39c4afb90ea 0x30c62447398f6e 0x2c361198bf295ff))) (q (q (w 0x2162051c17f0145 0x30c04c417f88ce 0x1e1c1888834962f 0x168c520431192d6) (w 0x106020814092d7 0x107a0bfc17f1095 0x122c28d4b1986b6 0x95444f448b8a22)) (q (w 0xba617482eb0606 0x227e40a80bb0f65 0x122a598c3d9105d 0x2192245c4ab1582) (w 0x16840f74865847a 0xb40bc80ea83df 0x25404989149583 0x1c6c551889e8127))))) (q (q (q (q (w 0x107c48f8421083e 0x12741ea8bae922b 0x8242f74aa38932 0xd040e385d513d2) (w 0x7fc1d94b338686 0xb9c172803d166b 0x1df4180833c9673 0x151623d8544867b)) (q (w 0x2d0611b823b1391 0x70a308c09d0c21 0x1ce45f941c3805a 0x10c42668272968b) (w 0x9ce06682cf086a 0x3aa167c3310f6d 0x1e1a075c0ef0526 0x2d5c41380f716c6))) (q (q (w 0x2d262cf8a0481ef 0x1db25a5c3010f15 0x2c9c4084b558576 0x2d5e11e858e964f) (w 0x2d863db815b0f2d 0x215a0b7c16f0981 0x1454c4ab19562 0x7340e084c29533)) (q (w 0x2d241488524839b 0x318a148c12d0c52 0x241462146298956 0x128c4154b49868a) (w 0x2ad440b4b63905a 0xdee1bd8418956b 0x2cf2148cabb0521 0x24448844198a5a)))) (q (q (q (w 0x2cf608184508123 0x29825b2c2890aa5 0x15bc42e4b718452 0x12e4259886b10fe) (w 0x1ebc31087b48adf 0x59c3db47b58f66 0xe4c027804a90bb 0x15240e4404b93ce)) (q (w 0x1f3a027c5e907ba 0xe4e35489450cd2 0x1f3e409880b1519 0x9e40c3807d053a) (w 0x1e0c3af861d045e 0x8be18185e9163e 0x28d408f812312e1 0x2b6422a427996ce))) (q (q (w 0x24ac363487f95ce 0x251621c8a748d8f 0x25922c1c4090b05 0x10244c8496589ea) (w 0x15fe2cf88890afe 0x34406781210325 0x33e20282791416 0x286a13cc57f0259)) (q (w 0x33e2028971019e 0xe3621784c90719 0x1604264808f086d 0x1324135408f8afa) (w 0x23c2dc842f071a 0xe361e98b7a811f 0x61c0c58a7d0fb5 0x15fe38785988afb)))))))) (q (q (q (q (q (q (q (w 0x141449c83830ad2 0x1cc4373851f060a 0xc0c3fa8bef0bfe 0x15fe1c1857e8b33) (w 0x2e243af814b0549 0x194433482b50496 0x19da0a5c30317de 0x52c4c8c38307be)) (q (w 0x15a446f854e93cf 0xc1428289390b32 0x17fc39886e712fe 0xc0c3fa841717de) (w 0x2bca182c51f0392 0x153c15c830506f2 0x1cc44bf890511e6 0x1fd420b8bef0cd2))) (q (q (w 0xc1628f81c90606 0x215c46fcc370b39 0x14042b388a7083e 0x108a20fc6a70d1e) (w 0x20c1ff85f3002a 0x107c2ba8a250886 0x19dc1bb84dd1116 0x1a9c44088450fce)) (q (w 0x1c0439886e70e4e 0x1fd420b85430c56 0x79428f81c90606 0xe0c2a5869d1066) (w 0x664419851f0afe 0x220411887e7045a 0x107e19887ba86ef 0x12c41bb86f913ce)))) (q (q (q (w 0x266c2b28255138a 0x1f9c18285990afe 0x2fbc2ff8881108a 0x72418187f5082e) (w 0xdde41988930a3e 0x52c20fc41f1009 0x5120a5c83306ee 0x14121bbc15100b2)) (q (w 0x1b4a221c1870316 0x12226ec5470a92 0x14ec2f040498652 0xf5433b45018636) (w 0x159e6438b0308ca 0x3f430e807f08a1 0xa922ccc7270d8a 0x1944055861d05ba))) (q (q (w 0x12440149e797de 0x200e1ec8aac8093 0x2c7a50dc4631341 0xe0c56a87f50502) (w 0x2b5415e8b1e8503 0x29d61bc8890946b 0xf840cc8b91190d 0x197c4de880f0456)) (q (w 0x76c4ce43e1862e 0x2c7c16e86ea933b 0x16bc58f4aad8c3a 0x2bce434832495cf) (w 0xfbc22e837f1441 0x28860798c5108f2 0x23a2086c10d02a1 0x16243fa48e98942))))) (q (q (q (q (w 0xf1653983c496f3 0x29ce11981630bd1 0x66a5bdc4ab1725 0x9544648917088a) (w 0x29ac0244b7d8b12 0x229c24a844e94d7 0x2e0e23289509703 0x72231ac6350091)) (q (w 0x24240244b858a3a 0x1dd405788189213 0x2e2e36c8134815f 0xb922c2c5850091) (w 0x9456142c18582 0x107c07a879a971b 0x2a6654c8048883f 0x2e3e526873914c1))) (q (q (w 0x20bc47b8b6117e5 0x13e438f8b0a972b 0x21fa585c3170ebe 0x23825cdca111916) (w 0x13941eb85530676 0x2f221ebc3170de6 0xcfc16282c711f6 0x266a2a9c6770706)) (q (w 0x59c5a048fb90ca 0x1ef448287a6973f 0xfdc2c487e8920b 0x95415a8b38974b) (w 0x57438e4bab838e 0x255e4ab80488e3b 0x122202c4050091 0x1684024426584ca)))) (q (q (q (w 0x168e2d180488b43 0x1222c0c5810091 0x15942d344ab8956 0x16a62b285a88b4f) (w 0x12c2480c9010091 0x15e402444b18aca 0x15de2bb80488af3 0x1042138c56504e1)) (q (w 0x167c02444118aca 0x103e2b2840e8b3f 0x122205c40b0091 0x159425744098812) (w 0x27862b289e0895f 0x12256bcad70091 0x2da40244ac39586 0x2dde2b28b7696d3))) (q (q (w 0x12245ec8bd0091 0x1f940244b87970e 0x2d3e2b28b4e8fcb 0x166a317c62f0091) (w 0x1fc4024459b8aca 0x25c64b880488fe3 0x122146c28d0091 0x254c0244a5994b2)) (q (w 0x2c8e591804892a7 0x2a92590cb210091 0x2a7c0244aa58aca 0x2cae2b28b2a953f) (w 0x1225afcb5f0091 0x275c02446658cca 0x2c16582804893af 0x1225b3cb670091)))))) (q (q (q (q (q (w 0x189c024412d825a 0x2b1e56380488c4f 0x12246dc8db0091 0x287402446ad8d5a) (w 0x111e2b28446943b 0x5da134c2690091 0x318c02441778aca 0x9601280489773)) (q (w 0x180259dcb3b0091 0x2f3402446018aca 0x258e4b180489777 0x12203dc07b0091) (w 0x29e402448899112 0xbce179804894f3 0x1ca237dc5650df5 0x27b402447298aca))) (q (q (w 0x1ee62b287b893db 0x12255dcabb0091 0x149402440938126 0x122e24580488a4b) (w 0x1224b5c96b0091 0x159417441ef83de 0x9ae135804885d3 0x12213cc2790091)) (q (w 0x160c02440cf819e 0x18a631480488b07 0x1222b2c5650add 0x280402442918522) (w 0x23e04780488adf 0x122500cb7b0091 0x2e6c0244b7b971a 0x1265fa8048971b)))) (q (q (q (w 0xbfc17181ff0685 0xae415a829d0bde 0x20ba171c5ff0cd2 0x128c53e4b9b91ee) (w 0x2efe15d8b1e977b 0x8ee11d82370015 0x2f0639884a317a5 0x292a5e4c3030ba1)) (q (w 0x25342ea4bcd87de 0x20b4133882a97a3 0x21c097814297a7 0x2fa626d8a08810f) (w 0x321c17e84651321 0x2fd65308b1f1606 0x208a4a5c3d91295 0x1baa600c82f12da))) (q (q (w 0x206415d8c0f84aa 0x296c40c4c138eea 0x11a423788111322 0x23fc6438b03058a) (w 0x1f0c409881d163e 0x5b440483011016 0x1cfc40c4c198f0a 0x2c0c161899107a6)) (q (w 0x1f0c4098b1f11fe 0x118c0b683011016 0x1d8c3c2880908de 0xb0e4da8c190872) (w 0x287c07a80d91845 0x19a447786130682 0x1d8c16184990d92 0xc040b68c190872))))) (q (q (q (q (w 0x266c4da88090f0a 0x5b449840d9903e 0x36606c82c38f0a 0x11be406896d1031) (w 0x10ea309c8490e81 0xf4c40c873f01b2 0x203247fc463093a 0x36447f89610df6)) (q (w 0x1e14234881108c6 0x1bee1ca8b4e81b3 0x1e140b68a1301b1 0xe5423a8b4e81b3) (w 0x1e140b68c8691ff 0xb0c40f40d981b2 0x1741f940d981b2 0xfce49f87188587))) (q (q (w 0xeac0a14b4f8a52 0x4fa60cc0d9023a 0x306418a808b0756 0x36408e8b29069e) (w 0x22e3b18161162a 0x16c440c8229091d 0x2c6c5bc816717e6 0x1c4c17d831d103e)) (q (w 0xeac18b88170286 0x20741d283950752 0x47421c84770ec2 0x1c5a1a7c08b01b2) (w 0x11dc3b0840f0756 0x474045834f1416 0x14cc40b408b81b2 0x1ffc2f385e1070e)))) (q (q (q (w 0xdd440f84631706 0x59c460895b190e 0x1af440587c31026 0x25d439386c5062e) (w 0x1c9c05c80b30d4e 0x1e9401a83f7169e 0x15451b434f9022 0x2dbc40c81650e82)) (q (w 0x207c1e984630ffe 0x59c4ad8b03190e 0xd3c21c87271236 0xd3e40887a501b2) (w 0x17840e283b7166d 0x36421f831d08f6 0xd3c3b181611612 0x22e3d2808b1022))) (q (q (w 0x7163d281671629 0x1fa41b184a111bd 0x17dc33d86770826 0x20341a182ff0c3e) (w 0x1ff44b0854b102a 0x202c3e188131032 0xc5c35e865f1012 0xde464387270d4e)) (q (w 0x20742d782c7058a 0x19dc5bf8342869f 0x20421dbc3df1322 0xb9408185691442) (w 0x103e0f182ff0f06 0x20344ba85f90b39 0x11cc1ea83750882 0x188c2fb86b70cee))))))) (q (q (q (q (q (q (w 0x20644d98817081e 0x162c2c4881f076e 0x16c416282c70b0e 0x202c3e188130b6e) (w 0x207440480d90262 0x1c9c35387130cbe 0x2fbc2ff87190e06 0x321c1e987310dce)) (q (w 0x59c18b86bd1182 0x2ba453043b78f4a 0x2b9c2d7867705fe 0x2ad2207c58b0b1a) (w 0x207c25d87e91222 0x19dc5d78b5b0826 0x204c30f85f70db6 0xc5c389880b0f86))) (q (q (w 0x27341a144738a86 0xb1c1a7847305fe 0xde420788cd058a 0x321c1e983b709b2) (w 0x197c35e81671182 0x1f0c409881d062e 0x22c40487a51016 0x157c40c408b838a)) (q (w 0x71658183d312da 0x3121a7c3a51675 0xede0aa806d009a 0x1a9c40a87d10845) (w 0x73c01a8727155e 0x91c05280c903b6 0xfb41988acb02aa 0x1bc2064c3e9101a)))) (q (q (q (w 0x3a2064c0c90272 0xc8406289ff03ae 0x3240a38111063e 0x4ec37840c980d6) (w 0x32402680c502aa 0x177c0eb82d68193 0x4ec0628ac101d2 0xedc026810f026e)) (q (w 0x316064807300da 0x43c5658ba913fd 0x316062802d005e 0x8a4064cbf1067d) (w 0x135c19887ee821f 0x4de10a83248223 0x2c7a09cc2490b01 0x2024088881f0606))) (q (q (w 0x91e50f87ee8277 0x2fba16bc3951675 0xacc530432591de 0x19844a685d0867f) (w 0x103e23383dc876f 0x3cc2548c8902d5 0xd4543873708ba 0x29dc1f683a51676)) (q (w 0x11d42f082150532 0x5ae5f788ef0a76 0x15c2239c0f3122d 0x2d8c5048b1f0536) (w 0x1c0c4ed882b105a 0x3cc22f448f8e32 0x117e12a89170ae6 0xe9422f8737091d))))) (q (q (q (q (w 0x161c5438a7709da 0x26ac26c87190e06 0xbec434820f095e 0x5ac280853b0bc2) (w 0x8542ad847514fe 0x296c29d84750bc2 0x9540cd416b82d6 0x68418d8b2a88bf)) (q (w 0x135e23d8a86891f 0x16aa280cc891899 0x135c280454b9912 0x2c0411c8b5c8a03) (w 0x118c1ee4569833a 0x160646e87308ae7 0x162e5b583610f4d 0x1e2c4118301163d))) (q (q (w 0x1b8451182348b5f 0xae431185f70e16 0xbec5a845f9856a 0x1f1c2fc8b71163e) (w 0x7f42e485431052 0x1c0c4ed85010a76 0x2f5a311c9b50e32 0x297c5a8467b8b72)) (q (w 0x2d8c18d853b0d6f 0x12bc27585ad0c46 0x123c5538b728c47 0x2d4236dc53b154a) (w 0x1bc618d853b16e2 0x25a43d989450069 0x21b449b87a307de 0x1cdc33d82608e6f)))) (q (q (q (w 0x118c37882bb0ee2 0x1e4c18d85e10bba 0x13ac311882b110a 0xa64315895d0db6) (w 0x5ac26b85010a76 0xc0448b431b895e 0x17e2311c98d0f26 0x78443589ab12de)) (q (w 0xb9415e80f9030e 0x150c1808735138a 0x12bc28081fd0b92 0x2fbc2ff866904aa) (w 0x188c38c870313b6 0x3e60b584d70636 0x1e6233dc4a30f29 0x14ec2ee858709d6))) (q (q (w 0xaf433d85f88db7 0xbec1078b1f1356 0x3e43bf87910db6 0x1c644ed87030c46) (w 0x150c257831b04aa 0x135c28081fd0b92 0x8a458040f982d6 0x83e58f8bf30ed6)) (q (w 0x2a942c38b3f0ad1 0x16ca18dc53b0bba 0x15cc53f8587057a 0x156c1e984d9083e) (w 0x21a410a8a77138a 0xa6412a831b05f6 0x3e426b85010a76 0x1c0c45c8bef0bfe)))))) (q (q (q (q (q (w 0x244258431b8e32 0x14ec2b484ef10d2 0x176c231849a883f 0x22e448d85b30b0e) (w 0x2a9c1a086630cce 0x15a62ad84d91066 0x15a22b9c8bb0b65 0x85453b83d30636)) (q (w 0x107c552848f05f6 0x140429d829901f2 0xc6e15e857281f3 0x118c2af83d307b9) (w 0xc6c5f1820e883f 0x14040b5829907ba 0xf4c2ad84d909ae 0x83e29d897d0abe))) (q (q (w 0xeb429d8a77153d 0x297c07c820f1576 0x176c10a841e81f3 0x3e42c382ad0a76) (w 0xbec35b40f98a02 0xa8a07cc53b01f2 0x3132107c2a51786 0x19445f742ad88f6)) (q (w 0x25c45dc8b668637 0x24241798b20883f 0x5f403642f3883e 0x10dc4ef80230d22) (w 0x1e940888151014a 0x126435e81230c2a 0x29641d683b513da 0x2d9c079811d024e)))) (q (q (q (w 0x107c202811115ae 0x8e179847508c6 0xdb408ec3950959 0x2cec0118405086e) (w 0x34430e87a48247 0x3cc09180a50222 0x2062068c40508b6 0xdc426485591296)) (q (w 0xe945d9838f101a 0x1f14046843706a6 0x116c1bf804701a2 0x8c20281111676) (w 0x3462c381388047 0x8c2318111190d 0xf640888b028047 0xeec1f686908247))) (q (q (w 0x128426084d90ab2 0x1c644ed8b930a5e 0x48c40c8a01102a 0x5f62968b048273) (w 0x12ac5c981231031 0xd409c835b102a 0x1b7c5ad41238046 0xbce1fb83628273)) (q (w 0x204c5c88b1b0271 0x22a09cc81d1016 0x36423d817b018a 0x90c0e2408b887e) (w 0x14e42f0831f13fe 0x4441ec8819150e 0x27da062c0d908f6 0x46c3e241c5847e))))) (q (q (q (q (w 0x22742df8363822e 0x20643a0823f02f6 0x321c231896d07b6 0x173c0888b0307a6) (w 0x10f41dac7ef01b2 0x123e0888b0307a6 0x2cc4a88ae314a5 0x11940818375003a)) (q (w 0x123c4088975169e 0x18ac581893f12ba 0x204c01a8c870e32 0x1e94088880b0f86) (w 0x205a00ec44d1012 0x11441a8856d0e8e 0xec3a0880d05d6 0x40c02b805d0072))) (q (q (w 0xbae315895d0caa 0x179c2b3898f0c09 0x2a405382eb0bea 0x321c581897908ca) (w 0x44440587c31026 0x202400e84390ec6 0x207a054c7a5089a 0x17406285f51546)) (q (w 0xda4053880d0d22 0x3cc1b181510022 0x36440587c31026 0x7421c87630f4a) (w 0x44458180a91022 0x1c9c30d83170d7a 0x157c1d48760814f 0x212440640c5847e)))) (q (q (q (w 0x444062881912da 0xe3c5e383c6818b 0x3143a083db101a 0x11dc58183d3014e) (w 0x44400e80a91022 0x10fa00ec7ef01b2 0x7458183d3076a 0x22c35740a78222)) (q (w 0x207c3d28b0307a6 0x74053881112b6 0x16642f340a98222 0x2a43a0837f131e) (w 0x119400a881f0116 0x20444bc895b05d6 0x746438b03014e 0x204c3d2844d1012))) (q (q (w 0xcc4088880b0f86 0x444237401d8fde 0x29e38187188117 0x10ea054c95d0c55) (w 0xa5443f40c593ee 0x8f411c8a8f03a6 0x8e61e08b0281b3 0x1c9a14ac2bd0681)) (q (w 0x41429342eb883a 0x17340cd4105894a 0x9541fb8917149e 0xda651f89d286c7) (w 0x2f021daca030529 0x138c2d943c18a3e 0xf6e48e8344878f 0xf7220ec2bd06c9))))))))) (q (q (q (q (q (q (q (q (w 0xfcc210443b9322 0x10c023813e889b 0x11e0bd89ea8087 0xfbc052844d0069) (w 0xca4410444d9466 0x135e15e8aac891f 0x10e0ab80431899 0x128c38c82551621)) (q (w 0x138e36686950f92 0xf3a280c0df1795 0x11342168527960e 0x15a61f485aa8acf) (w 0x113421683cf0ace 0x242c136442d9912 0x1136554871884db 0x50a2b3c4110049))) (q (q (w 0x244a028c0511862 0x11dc2b344f589ea 0x2fcc20b8b9c8ae7 0x17363fa8369163e) (w 0x2ec54588ad0d55 0xdec06e415b82b6 0x1ce41a140db81b6 0x20e405d892286f7)) (q (w 0x1a7c2168c388b9f 0x229c0848af08c47 0x1c9c315868f0dca 0x42627e8349068e) (w 0x1d14198805b0f51 0x1ea2084c109047e 0x4244cd467b8656 0xcc43d44109906e)))) (q (q (q (w 0x1a9c30580bb0d3f 0xd3412a85750e0a 0xb741a046ab8696 0x1abe53381670952) (w 0x211c0b38c5b0189 0x21142778a8f16be 0x194435782b3057a 0x182c354866911de)) (q (w 0x1aac64487a90176 0x26d44cd88210836 0x3141088838818b 0x2e9c41f40c58212) (w 0x1d1411f83ed018a 0x2eac5f6410980b6 0x141a305c3031712 0xd1414a822905f6))) (q (q (w 0xd344db4507857a 0x12ac50346a98696 0xd9c1cd8c5c8d5f 0x1aac01f88391076) (w 0xd2c1a686af04aa 0x42441b80c5107e 0xd2459e403f891e 0x29c35441098696)) (q (w 0xbae05d82ea814f 0x12f201fc03f0fe5 0xfc33d46a987ce 0x4cc0d085128cf7) (w 0xfc3d483310a5e 0x19ec062883f0956 0x19ee0d08132818b 0x1a06296868116b1))))) (q (q (q (q (w 0x2082062c0a70189 0xfc3d480c50656 0x101423b88e4807f 0x424354883a818b) (w 0x25743d483291042 0x1ea405d89230d42 0x1d12350c8390662 0xf4c26c86a990aa)) (q (w 0x237445384c100b6 0x2ec49186a50d1a 0x20e41a68349068e 0x20dc34f803f107a) (w 0xf4c35446a18d42 0x31441b88a700b6 0x424545883b0f12 0x1c9c5f786c50cd2))) (q (q (w 0xd241a387310d1a 0xca441083310f52 0xd1c22684d90d42 0x31601f883d069a) (w 0x312226c1090d3d 0x2082062c48f014e 0x3143f940a7814e 0x13644898922818b)) (q (w 0x276c26384c1053e 0xaec42287670e32 0x20f41a68347057a 0xfcc247c2b3007e) (w 0xe3428140c5818a 0x1a3437384c1114e 0xd1c38c873113b6 0xfc41e834d0692)))) (q (q (q (w 0xd121c6c0c5107e 0x19a449f848f02e6 0x1d142ad822917de 0x130426c855907d6) (w 0x14741a3871913b6 0xd3439886e70a06 0xfc41e80c5107e 0xfe1c688370692)) (q (w 0x1cc2062c1670f51 0xe361a4834715c2 0x2a641d80a90211 0x4221f5c3290fe5) (w 0x107c05441098d8a 0xa6425683291042 0x1af40b240a98fe6 0x21041a88745062e))) (q (q (w 0x1fcc34f80a9007e 0x59619887f28153 0x20e40b282eb0f51 0x2a61a583470152) (w 0x2a4053c3eb014d 0x5962e7869e8153 0x2104054838d106d 0xbec60540a9807e)) (q (w 0x59c54582950f12 0x1fcc15e83310f52 0x2fcc2a483dc868f 0xcc417d8463018a) (w 0xd1c4228a9f1586 0x19a43738af10a3a 0xfac4108bef0e62 0x31601f88410fe6)))))) (q (q (q (q (q (w 0x1c9c41081090f51 0x592084c3290662 0x1a9c226883b083e 0x208425587270d8a) (w 0x1fcc05480a70652 0x42441d40a98532 0x1b9c5128847018a 0x29c054883f0e62)) (q (w 0xfc420834d0692 0xcb4405403f8fe6 0x167c5e2403f807e 0x2a63fc862a814f) (w 0x1fca062c3ad125d 0xebc5c3403f807e 0x29e01280a68213 0xd020b2c3ed0abd))) (q (q (w 0x2982198c151115a 0x10ca0b1c23302c6 0x13042ba835307de 0x16d42c68890868f) (w 0x101c50543498b6e 0x117451e81288697 0xd36204818e8253 0x10821c6c61702a1)) (q (w 0xf6c45243eb912e 0xce421d417382e6 0x8c41898469007e 0x119455c4313845a) (w 0x1b7401a43db807e 0x5321f9c35306ce 0x2bf41a644338956 0xaf4470434d8862)))) (q (q (q (w 0x119c3c6881f0877 0x10ec408415382a6 0x157a0a9c15310ea 0x54c0ab83bd0786) (w 0x14bc5c3855506fe 0x136425585190c5e 0x16e41464153917a 0x17841768c2c851b)) (q (w 0xa3431781530a5a 0x6cc1f784050ace 0x10dc28c81b70042 0xd5c10888bd14d6) (w 0x12ac0028afd06da 0x144c0d789488043 0x54e26689110a6e 0xb9423f8aa70b65))) (q (q (w 0x1b042ff868b1172 0xbec24e86c90d7a 0x7840378bdf11ce 0x13ac29b406f8a32) (w 0x3a40ab806e835f 0x13c40ef81db03ba 0x29e426c81af1292 0x2241a9858702a6)) (q (w 0x10dc50e824904ca 0x102413582690b0a 0x2dec1a6818f087e 0xe441d58399074e) (w 0x14cc5c3837f074a 0x8425584330a32 0x2262048b6880df 0x2240c781f51335))))) (q (q (q (q (w 0x22625585190042 0x12ac5628ac70015 0x109c0f7848a81d3 0x7dc07484cf0cca) (w 0x241cc81f503e2 0x22425585190042 0x6740fc40e980de 0x29e413282250372)) (q (w 0x9ac134808f0b0a 0x224074818f0812 0x1bc25585190042 0x1be27085b08043) (w 0x87a044c41915e9 0x2ff43eb408f8642 0x2e0a074c1850316 0x321c1ea805d033e))) (q (q (w 0x4ca0a9c03f1606 0xfc56d40898112 0xa944a381508267 0x6e619587b6835f) (w 0x76e3118439186d 0x20620eec4f30851 0x2e6c58f41df9466 0x7fc0e38bfe83e3)) (q (w 0x1e0c0f88b9504a2 0x21f43ef861d0ebe 0x2d845cd882f0f6e 0x2ec30e41f7807e) (w 0x1d7a10fc86303f3 0x20bc30e81f1053a 0x10e42b741f19736 0xcb40f88818844b)))) (q (q (q (w 0x1edc09280f31336 0x47e08f811716c2 0x92620581259416 0x24a20dcc1670371) (w 0x25c09242398472 0x2dd40d485f2812f 0xfc05d8a670552 0x99622989e4824b)) (q (w 0x24ca0fbc98b03ed 0x2f3a132c11f04ca 0x17bc0a287190c9a 0x21f43ef82b9056a) (w 0x303c01f882f0f6e 0x274444781e304aa 0x18f417382e5105e 0x32241248255014a))) (q (q (w 0x994628889b0606 0x24ea134c82f023e 0x57e15d80ab02be 0x9a404c809d0eea) (w 0x32243db882f0492 0x994628889b012e 0x1dc64481f7023e 0x266c19481df0492)) (q (w 0x214c0b382388133 0x1edc43180bb0132 0xfe43cb41df83be 0x186c3db877502b2) (w 0x7da0acc8190e4e 0x28cc0ac8b17013a 0x26d4417811f00ee 0x77c20380970492))))))) (q (q (q (q (q (q (w 0x5660ab8154812f 0x5e40efc8e71605 0x30404c815902aa 0x25a060c11f012e) (w 0xd2c4314097865e 0x30404b8c13015e 0x9244da882f023e 0x2b3412a81ae812f)) (q (w 0x2ec19840af905e 0xe045a38a7c8183 0x206455580c0823f 0x20640b3821e8183) (w 0x55664487b71466 0x126434d827d07b5 0xdd445c86bd0b6a 0x231c42f86190c2a))) (q (q (w 0x56605d84a90922 0x206443e8aab02ce 0xde41ed41799132 0x16dc24c869b04fa) (w 0x185445c86bd0b6a 0x54446381af0c32 0x17402b83e483ef 0x2e0c155819f0d26)) (q (w 0x2382124c03f08ca 0x1f7c24e824906f2 0x7dc509887110fa 0x21f404b88711132) (w 0x28cc40c8c890f6e 0x59c5198c871556 0x10c2132cc890f6e 0xbec13a42698186)))) (q (q (q (w 0x1a6c231889b025a 0x54430a86bd0932 0x9a2135c1610156 0x99413587750872) (w 0x28cc40c81550812 0x32243db809710e2 0x9962048b1682ab 0x17ca000c03f0001)) (q (w 0xfc2fa427d807e 0xa9601f8686851b 0x19da155c03f12a1 0xfc31242ed807e) (w 0xd2e01f85e6865f 0x27c21a6c03f0bd5 0xfc3fd43c3807e 0xfe601f895887b7))) (q (q (w 0x2e4220cc03f0dd9 0xfc2014427807e 0x10a601f8bae8807 0x5120cfc03f033d) (w 0xfc12f4145807e 0x10ce01f88d084bf 0x2a3221fc03f12ed 0xfc109444d807e)) (q (w 0x1e601f80788427 0x1812229c03f0a19 0xfc4c8447f807e 0x123e01f8aa28917) (w 0xdda182c03f0609 0xfc1f04377807e 0x43601f810c87c3 0xb02248c03f15a5))))) (q (q (q (q (w 0xfc5c142c1807e 0x133e01f8552899b 0x36a275c03f17e9 0x344375403f807e) (w 0xb642ce40d1919a 0xa6194802881b7 0x103207bc14901ed 0x5744c042d98ace)) (q (w 0x270c37f85e082bb 0x46c19484751566 0xe744ee8a33008a 0x4443e7440d8006) (w 0x94412c87a5102e 0x6f43af89170312 0xc0d281bb17a6 0x22c411341bd86a6))) (q (q (w 0xf4425781fb037a 0xca4206831101e6 0x27745198045189a 0x6f608d8121073a) (w 0xf340de83ad1675 0x6f61ce89e5073a 0x28e05180ad1285 0x202440f85fb0e81)) (q (w 0x12a2056c819102e 0x2d1405680bb1282 0xfa41d6845707de 0xf341e983d106a6) (w 0xe740de8a33006a 0xc440908c4d01e6 0xf341f381270236 0x1ca458240ad873a)))) (q (q (q (w 0xe741e680ad075e 0xc405140ad837a 0x2e3c191819d130e 0x2acc1f489c30bc2) (w 0xf9c01a80d5079a 0xf341e8835308ea 0x2409380f3073a 0x46c0908c4d0006)) (q (w 0xc651981bd015a 0xd2051c39d135d 0x293450a40d59166 0x205c1b4881e833b) (w 0x3540ce80c10176 0x1c7440f40d5806a 0xbac40b88090f0a 0xfbc3ee83110182))) (q (q (w 0x28c06a846308ae 0xd4c05680310622 0xe741e683d307a2 0x3cc51981bd006a) (w 0x46c0908c4d024e 0x1141ce83cd145a 0x224a018c39d13ca 0x225440b882d15f2)) (q (w 0xc6018899a8147 0x64c0188bdb1879 0x2242056ca3d0062 0x29841ea8285040a) (w 0x2c0c46688e1059a 0xaf43f580c182ce 0x101422d40d5903e 0x49e1a582aa8243)))))) (q (q (q (q (q (w 0x28220cec1670f79 0xdd444b41bd8b02 0xaf44e585b483f7 0xc3c16385ee85d7) (w 0x197c4de8bf314c2 0xe143924323862e 0x26c12782868653 0x187c17e82c50b2e)) (q (w 0x6ac316834d065e 0x17bc0cf82ce8137 0x1f7c43e882f05fa 0xb9401e82e68357) (w 0x27401686ba807b 0x93e0bd80ed01de 0xa1e3af829d0c39 0xbfc46e87030bf1))) (q (q (w 0x1cc438c8a610946 0x223c0b485e917e6 0x2ba167c7df10fa 0x1672197c2bb0156) (w 0xe41d9439d8422 0x9543af8aed05fe 0x84a1e8c2b50572 0x197c32881e50b86)) (q (w 0x103618b8bef15da 0x1f7c43e8887059e 0x10342294457911e 0x21f422b81db10a6) (w 0x76e258888f0fbe 0x1dd40ed82ff163d 0x167405780b7065e 0x20bc12a8acd10be)))) (q (q (q (w 0x2b3448b882e815f 0x15c127875283b7 0x2940cf84390066 0x1f7c25481510b3a) (w 0x2aac2f7824f864a 0x1f7c43e82b30572 0xcbc3ba8acd0532 0x76c5cd82ff05fa)) (q (w 0x2b341274325905e 0x2e6c43e87df0bde 0x2bc23d8ace849f 0xb441698c0d0c4e) (w 0x226c5cd82fb049e 0x189a127c82f0606 0x226c1278775065e 0xbec4178b9b0606))) (q (q (w 0x4c080803e849f 0x3740a88499093a 0x584304861b1236 0xd2c2f740138156) (w 0x3760b387a6807f 0x5460298321028d 0x1e7c526867f0805 0x1c9c36e868f0d4e)) (q (w 0x1ca0b0c35b1592 0x16ac614802f07da 0xe82039c157047a 0x16ec40c41f583ea) (w 0x118c2f08994865f 0x103635e89608743 0xa5222dc03908fd 0x1332286c9c5121e))))) (q (q (q (q (w 0x246c02e848d033e 0x14de23387eb1106 0x15122a9c8910b65 0x90c5d64559863e) (w 0x187412481e68ab7 0x2fe1a680be83cf 0x92602e86b100be 0x79a141c4670505)) (q (w 0x1c9c36283d507b2 0xbfc0df878083cf 0xa540b4890305fa 0x8de11b85aa8acf) (w 0x3ae065802d01d5 0xd822c0c40717d5 0x544006431b8636 0x40c5854151813a))) (q (q (w 0x16ce21c89548b2f 0x6622dac3970ec1 0x11dc16b45b9884e 0x16ee2028bb285af) (w 0x30a464486530b55 0x322461445cf9912 0x173c02a85aa8bcf 0x173e6448c4d1912)) (q (w 0x32242a5802d1851 0x23cc28b8c7e805b 0xef41e985e1033a 0x8541068229075e) (w 0x3ac07781d7000e 0x32c1f6885d156e 0x16ac2e78c29005a 0x2a242b98c8902ae)))) (q (q (q (w 0x16ac62683e9000a 0x10aa075c5cf1912 0xdb455b8c530452 0x12fc01683d302ae) (w 0x3ac1f6885d0872 0x32242e785ab1852 0x32245cc8c28841b 0x12fc178819c8857)) (q (w 0x21741f48c4f0872 0x16ac61480eb07da 0x2ada2b9cc890b9e 0x4bc09f809f026e) (w 0xec4626802d02ae 0xebc2ed80030b56 0x30a400285cf075a 0x23a43f4412f9912))) (q (q (w 0x314c0978b3b0b12 0xfbc2ed819d0ae6 0x12fc1d6820d0856 0xfb41d783a50872) (w 0x173c2d58c2901d6 0x1c4c2d8412f9912 0x6cc26984d9062e 0x30a40758439097e)) (q (w 0xdb421b85771912 0xc8400387fd18a6 0x161c14b89ef0b4e 0x12fc0658c4d025e) (w 0x3ac1f6885d0872 0x32242e785ab1852 0xdb40d9802a825f 0x12fc01682f118a6)))))))) (q (q (q (q (q (q (q (w 0x313c1f6885d0872 0x173c07585ab07d2 0x30a4065831d033a 0x4bc18a8319000e) (w 0x112a015cc89189a 0x31fc1c087270d8a 0x10dc1f784110212 0x31f41788c5306da)) (q (w 0x142f08b29033a 0xe9421c84bf0196 0x313c1f6885d075e 0xeb401585ab07d2) (w 0x31342e783b102ae 0x166448c2901d6 0xfbc088845f154d 0xdb426a842b036e))) (q (q (w 0xbc42d88c5309b2 0x674389867f0b12 0x2cec2d385e3062e 0x51c04f8005010e) (w 0xebc627885d0056 0xfb41f483a50762 0x3ac1d68439097e 0x173c6148c4d0b56)) (q (w 0xe0ab80031912 0x16203811708b1 0xc0028ae50cb9 0xae6268477189a) (w 0x101c08b88730339 0x8ec4cd402d989a 0xe5c32e40cb80d6 0xb60158003005a)))) (q (q (q (w 0x11c0a1809f026d 0xa2c0954047809a 0x101c58b84770282 0x55c1cb865d013a) (w 0x17246268c290006 0x3134015802d18ca 0x2282015cc890006 0xcdc607402d8296)) (q (w 0x1c5c20840eb922e 0x2a084c3ad0762 0x104208bc321063e 0xa42084c109012a) (w 0x307c453412b8872 0x1c64576868f0e06 0x95434481e10e4e 0xebc2aa84a10956))) (q (q (w 0x28cc08883c518fe 0xf4c001835306e2 0x313c0158c7d01ba 0x110c267412f9912) (w 0x1bcc38f86e718fe 0x16542c985470cbe 0x1cc41eb80210972 0x233447080c9062e)) (q (w 0x10e425f82bd16fa 0x4420a0c3031852 0x314c0a081439466 0x31f40ce885d05e2) (w 0x5066148439097e 0x45c064802f0c0d 0x23342c385e305f6 0x31346148157057a))))) (q (q (q (q (w 0x19740a081430b56 0x55c21b81090812 0x10e425f8c4d0006 0xec42d583ed075a) (w 0x206a084cc29075e 0xaf417d80c90452 0x30c07081110082 0x55c08480e5019a)) (q (w 0x313c06e8c4d0056 0xeb421c84bf025e 0x3866448c290762 0x1140648229139d) (w 0x426020813f05f6 0x42404f80df0195 0x31340268c2902ae 0xaf415381a50b56))) (q (q (w 0x194408880a5097e 0x34c07840cb97de 0x31fa034c23b00d2 0x89c1c081bb12ae) (w 0xebc079804508a2 0x1ac01780df027e 0x313c614815700d2 0x266c2d58c4d009a)) (q (w 0x31f439386c50196 0xc32e8c29157a 0xb645bb83ef086a 0x4bc64480e1085e) (w 0x30c21a40698056 0x30a409780e100d2 0x32242b440699912 0xa44cd406980d2)))) (q (q (q (w 0x32e02a807080d7 0x10c2069c04b0cb9 0x1b8c42e40e18812 0xc7c14b8583033a) (w 0x8fc11b8087001a 0x31fc256837f005e 0x22dc03680710e46 0x12c32e899b06a2)) (q (w 0x314c015800302ae 0x1a42d58055097e 0x32246148c89189a 0x15c412a8142810f) (w 0x18ac3808c7f0946 0x144a078c4bf0b12 0x21742b1823f0482 0x1a42d887fd09b2))) (q (q (w 0x14742c485ab095e 0x67425f828301e2 0x31f462983170e26 0x3c664480dd0056) (w 0x1c2084c5f705d9 0xee418f83a30476 0x140c28e899b1746 0x55c63f84a30702)) (q (w 0x16ac02a8c4f18fa 0x14cc5ac412f989a 0x1b94078847b025e 0xac6268c530c56) (w 0x3c604380691912 0x2172097c0c31531 0x14cc297819d05e2 0x50625f83990772)))))) (q (q (q (q (q (w 0x28cc44e8a4d021d 0x112c22882fb01e6 0x50463f83811496 0x314c39386c502ae) (w 0x10d2087c5ab009a 0x23f41f7810f06e2 0x31f406e802500d2 0x4bc32e8c4f0056)) (q (w 0x313400180870bce 0x1b2087cc8901e2 0x119c27c414181be 0x52e0ce8c7d07de) (w 0x45c0a580e51539 0x51c079806d005e 0x1340878501027e 0xc0ab85ab0cba))) (q (q (w 0x946448c4d00d2 0x179c078812f0056 0x161c4904087810e 0x285c0ce82d510ba) (w 0x31fc017800b08f6 0x30a40ab82f71796 0x3c623185ab189a 0x3c432e80c301c1)) (q (w 0x10e400180250092 0xb4400640e19852 0x30c04e80ed09da 0x180449e80d30872) (w 0x16ac626800308f6 0x3840ab8c290872 0x34e61484390ba6 0x27421880951699)))) (q (q (q (w 0x104421840e18186 0xa5c08b813681db 0x38c06f894f0082 0x2f2c038802f01da) (w 0xc070865d009a 0x30a421c85ab189a 0x1a4043815701a6 0x19a071c02b1912)) (q (w 0x11c00581d5042e 0x1345e58071005e 0x313461481570cba 0x4dc03840478b56) (w 0x124070804680cf 0xc06980e30522 0x10e42d58c4d0056 0x32240ab80691852))) (q (q (w 0x29ec42e4047810e 0x3146278463121a 0x34e1d380879336 0x1a0a071c0471912) (w 0x113c22885030826 0x1c9c31586c50dca 0xe8c1c083b90a3a 0x2425d862918fe)) (q (w 0x313c63e80f300ee 0x67429c81d880ef 0x245c088832d0506 0xbec0ab851d0436) (w 0x1a3c3628b8081e3 0x245c088410f8e4e 0xee41bf810e826f 0x313c1a9807701e2))))) (q (q (q (q (w 0x37463e84bf086e 0x10e407980951346 0x154070813f028e 0xac0ab841b01c6) (w 0x11c06180691912 0x313464485ab013a 0x9cc09b40779912 0x232425f409593c2)) (q (w 0x118c63e8103012a 0x11ec0ce80dd0606 0x11c0158623004a 0xeca04acc89189a) (w 0x24e410185910462 0x724240836916ca 0x1364139811104aa 0x1ec4181846313c2))) (q (q (w 0x12fc5ec885d08fa 0x37418180951192 0x1dc32e803318fa 0x11ec0ce84630006) (w 0x11c0158623004a 0x266a04acc89189a 0x37c21840c3973e 0x3b206fc4111796)) (q (w 0x33603b802b019a 0x10407982fb122d 0xac0ab80df027e 0x197402680dd00d2) (w 0x16ac626800300ee 0x33408880951912 0xee4433821c819b 0x1c446d802f022e)))) (q (q (q (w 0x10c020804500da 0xac0348157027e 0x1dc32e804d008e 0x32242d58c4d0006) (w 0x502020c0cd012a 0x1974026806902ae 0x1042d5800300ee 0x3ba022cc89189a)) (q (w 0x1d6017807503ae 0x11403a811700cd 0x1974026806902ae 0x27c2d5800300ee) (w 0x1166448c4d0082 0xbc00582171745 0x27c022806d00e2 0x197402680950082))) (q (q (w 0xc0ab8c4d0b56 0x1dc0348c890056 0x31340ab8a368083 0x21c2d540458b56) (w 0x11c0348045074e 0xc03b865d009a 0x322402085ab189a 0xee44338540808b)) (q (w 0x13401280210086 0xa0a033c5ab189a 0x10c1dc40758a3a 0x34c2d58c4d009a) (w 0x45c0ce806700ea 0xbc07280e7042a 0x114108806d00e2 0x31f432e84bf009a))))))) (q (q (q (w 0x10421c8c4d0b56 0xac001815700ee 0x30a402380691912 0x274132402b9912) (w 0xc32e8901022a 0x1066268c290056 0x1040268c690055 0x4f2021c5ab189a)) (q (w 0x266a022c09f062a 0xac020804783e6 0xbc1d2806c80cf 0x2c18c805080d3) (w 0x114033804300d2 0x55c0208119009a 0x16ac6268c290056 0xc9c13882f88083))) (q (q (w 0x197408c81ed0087 0x68402983190c22 0x30a4015800302ae 0x13602085ab189a) (w 0x55c01580450085 0x14612185bc8087 0x16d43f1807518f9 0x1440dc8b7918fe)) (w 0x1040ab8439097e 0x134005802f0232 0x67417d85ab1852 0x14e626802b063a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,14429511713),(2,8117553798961654112403),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,9335174030109896728654),(9,1062182780209906294825939099673),(14,119309226369078),(16,1058472920454709362),(17,986406528108871734),(18,995415378846400626),(19,119310837670039),(20,132505044115601),(21,14429929505),(22,76171477274726773384159287),(24,14698537099),(26,14362787926),(30,1414163272303001611),(31,247603725516224686323537100806),(32,118208104120353),(33,35726815900672169976064990208360079393),(34,56523960509000859153277068),(35,12550758539),(36,1121515066619011186),(37,114363102011531),(38,118209111113761),(39,563012082002780192),(40,8892091839836496994440),(41,537330963786339326888590270497),(50,4612231017208178212896),(53,16174932113),(55,1693419988130259017),(57,1085463728806412321),(60,435608955238972837932116600709331397296138),(61,75263971181234360897831026),(68,139104396075234),(69,131955221250102),(71,76473265746556739791331473),(72,1139543212648366268),(73,1139547605325471858),(75,131956093378672),(76,1080984320984899696),(77,4649870087176035086122671622458606651657240582),(80,5111761487560843624708091140243488),(81,792357796619918102712984354848),(83,76473745654661374050680946),(84,63228495937586),(86,8670960626971927199878),(87,39881586497192807100286866479332458527),(95,212942008510136900825406062598),(96,36574138573425639933886495),(97,810745250310135841),(98,1040453024387555530),(99,12765561280205473407007),(100,4026990640),(101,936845490255011985),(103,4685781378257442996875009803305074),(104,7748177509188844838934),(106,623976790499961651590985277471),(108,9187564043225642967215),(109,14362001467),(110,102265185058849),(112,544758907212647124888466907281),(116,1612415116274950179),(117,4243016879569996300310),(123,981886983817388059),(124,139104395567159),(130,4132561623151285133356),(132,30226244867657875998441506),(134,47521726409786392713951341594420592646),(142,126459072700619),(143,901329760961728956335557140559),(144,990912328974418034),(145,71032472395981558443851807),(146,421969577030705656456758333513648002187274),(147,30226244867647978648715270),(148,66499000662538279307149450),(149,9335174018564957085810),(150,1139547609687883890),(151,8486470661086244921458),(153,247614305093061500953086279690),(154,891425031574052344718489354278),(156,62478746290120709115741044169283010614),(157,1135009372893020214),(161,442401),(162,14351832620417824284678),(166,139103993348315),(168,5131994377749018893908951772061841),(169,247615513834305568113009352727),(170,1080944732324888602),(172,20106885878557182997556400210248458266),(173,3209999211993493659677),(174,6107160605),(175,4612203964823819771929),(176,337590351127405301552367908716395069300791),(177,62126165319697),(178,132506990280849),(180,66524144861216),(181,1139543211574140983),(183,7261360160768999016161786257326152),(184,62870636635070971071570060),(185,508957339186233361),(186,1080983771161509969),(187,130306826485875),(188,5030631847934802402238495008743450),(190,9335174030111171895410),(191,1135026966689980494),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,111234457600773039487164461),(203,16175030479),(204,14905419600110310195234),(205,63779392602162),(206,138549069316129),(207,14351814606019314769930),(209,194621209362531),(213,39880612835046621321395870992745816074),(214,1324114368224616454),(215,16926990841650492131721238),(216,1040418382992457758),(220,131953945608225),(222,517972787999858726),(225,53199119357155449502834823),(226,1121528813869981841),(228,68726725247035),(230,1612345298024603689),(232,9335174030106943537182),(233,1121530463808970968),(237,594277112176858300195380060191),(238,1121523315238051975),(239,131955220938784),(243,19109680905698101652654307808546906138),(244,1342130966025822218),(247,1121525514999603314),(248,594267439663483196602566565914),(250,1062978719373975691),(251,20106885878557181853853751396178018326),(252,391843406298734618),(253,2028471242300673572443619741220870),(259,108211921663782136115421222),(261,1414190210337841178),(263,93702598165047054264844328),(264,15503909071),(265,16616546745664767841152858179516841990),(268,8043708259925788049435),(271,72543444887774695153459226),(274,9187464955233519714418),(279,450647957179610338971116322833),(282,921139219441970303187357696050),(284,47834057670678),(291,12214255646),(292,389298149470488493894053819065873750753298),(295,22747295617143131117063090150218298031348463697951),(301,11289668611578937106450),(302,2312442299146564760276648040136722),(303,34456525915544701768908806),(304,1139547611097399374),(305,3691380761),(307,517972787932479526),(308,972895731106128019),(309,5050914236986641257642064309600281),(310,9335043395481851289746),(311,4125806661722910743014263376384913609589063714),(314,270246216292581401),(316,626472923849592661209804882034),(318,1823976541990764550),(319,1135009366786129952),(320,8295815047059457006195102043095072),(321,563016481593196635),(323,18136064266755552825303066),(324,369),(326,1841990940500246534),(327,549957784193497929607120731413282958934050),(328,1139547609688113266),(330,1441218405239021600),(336,950361788171845811),(338,222657816199240),(341,213311967363144),(342,139103053266977),(343,8892168412026620747834),(352,52174227224088951577941800193437548550),(353,2332724718724998266767289320988678),(357,111829918476942290041921591),(358,4026990623),(359,4868357695575536308212293714706464),(362,1121530463741853912),(363,1058466323385000050),(369,71952335094390630085134960507564015639),(372,94909974516707936260407322),(373,113650464570099624745295894),(374,224307083640904),(375,1139543212648169648),(377,846849518568709254457546358856),(378,1121523314097250473),(386,20771621603098540048358049804645171234),(387,14020088509751536082989),(388,8855491084563197567006),(390,1121523865060548665),(392,138550948626493),(393,20605326094566922687566959117091610658),(395,413),(397,517946396499173414),(401,117270416733627991049125920),(402,4868318102952823195198904185651231),(404,13355924648407215857675),(407,8855274924974552252467),(408,2213861508018545573910),(414,94906506713487256041439262),(415,12415533088),(419,61484056442545548688442607980019204146),(420,62476170258213150600646983293805625378),(421,1751918947952836614),(422,1769933346462318598),(423,990912328974868594),(424,15772278929),(426,1139544862318485692),(427,1040455773166362759),(430,1058466873409249419),(431,108202661326179745518772275),(432,11437499272096421175334),(433,37783175023969513712836634),(434,66528037240864),(436,563012083009683516),(439,927825093705998360),(441,1035945575932575878),(443,963203790936997240536834424849),(445,96722920717973624549802014),(446,103375628089504463476916294),(449,15089945614031377539106),(451,12765628834200420605963),(452,1486237360290619402),(453,1486246156383641610),(454,18136064199188913963876374),(457,12655029451044868784160),(462,127007486066774),(463,1058470171138973835),(464,8707845090874372104222),(473,32040223802813787805122570),(474,544986136473690144),(475,1445724207648178236),(478,111611168825480),(480,4612203994514123972650),(481,14942272545964605792262),(483,13872496542763081728041),(484,1040451924875935951),(485,14020088512500852293692),(488,34760528474056617353469978),(493,309521584144435491191459741730),(494,6174670880),(496,309521583517102044509360095249),(501,56826525291048662833821779714289778694),(504,8670987648569691291822),(505,8523328116590299766815),(508,15089702383366206349318),(510,1139543210701602961),(511,12470404365078758055954),(512,12470512451469814947858),(513,56831271426894235342286922207321514018),(514,120410953375858),(517,120410684416114),(518,226506979270688),(519,68725584298016),(520,119860928594035),(524,4132561623150076952620),(526,66528037232672),(527,8338914727845095194738),(528,188022327492630),(529,188022327394326),(530,3357573164031870754841),(531,1824026575273435208),(532,1837537374155546696),(534,14161666199),(537,37481165033591828967620640),(541,8121024567),(543,307042983687595643459164323846),(545,199018853261347),(547,1058470171944599667),(550,145657469609199642671983077534381105168402),(551,1558296054712582170),(552,1558295504352788506),(553,247611886318976968973818789919),(554,1121528813870399654),(555,2676407966336750408623241684538087876373725190),(557,2877885748975572746246),(560,98416425255046),(565,1058472916629209118),(567,1080977172480835616),(569,698121168188039223),(574,1080977170870444062),(575,2877845207782699122694),(576,68727262109756),(577,1585335794150318160),(578,11437526317883373985814),(579,3394561215127013769238),(580,1540294300586926150),(581,34155844131274918505881634),(582,193519348686880),(583,15054128499942016802848),(584,37782621630646255477915682),(585,13825851550),(587,753744),(588,23623073824),(589,193520221159456),(590,23622975520),(591,136905372336297),(594,194620672491619),(595,194621209395299),(596,10551929453568162258970),(597,129208120270962),(598,15705358563),(599,15436898419),(600,15705333875),(606,129207314809039),(607,136350046027809),(614,1747451637243011144),(616,960738189015586722443776229393),(619,4464377808454443851798),(622,4464634545524208705568),(625,4746653355892999837050313785360439),(628,16980541628),(629,34155844162788021537882144),(630,16174653585),(634,9187564034427402395801),(635,33853944816827836330737698),(636,50583642456090),(637,199018785882147),(639,1044962122311327951),(643,96723400707168341942788128),(645,1121523315976298665),(646,36574249064727902658232346),(650,1058470171138973869),(652,15772434602),(658,9335173996571838972018),(659,13893156896),(660,1540294300586926102),(661,1639378441600868396),(664,33853944816827836666282018),(667,8701777669857249412808072690393111),(670,132505111232685),(674,139104395690141),(677,1179681),(681,511804786775564539324151757568452537450530),(683,1139547610761887925),(684,139104395632797),(685,1085494517749325969),(690,1666451723256750181),(691,435612939698086789559169020407340656230416),(695,986407080079573106),(700,134705409581170),(701,12765628834200420999194),(702,1630431714076123171),(703,20771621605576233810990787261303758882),(704,8670956121173276205203),(706,124258908258418),(709,767579045237236939775961128998),(711,9335137998015349260457),(715,37783175028475312430604319),(716,409868250168680467),(717,8670987648570161225843),(718,14362820694),(719,139104933027954),(720,136905640812658),(721,139104664068210),(724,138554908246131),(725,10604380193),(727,7600896313666168094752),(729,1139547609352282265),(730,120407060594827),(732,309515236398254119927551426594),(733,130306826494066),(735,7674638256168789745799),(737,792375319070627035314632597536),(738,1121523865061097589),(739,14362001441),(742,2535598340524442599377111775199264),(747,130872677099352133174820886),(748,10884029392041627942946),(754,544999332760715296),(756,68723436552224),(758,75264229273503114548084790),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(763,15089887040847405711394),(764,33801217365467661710479232388333880489371964375074),(766,27649507360),(767,3547451),(772,3514649),(773,6491148537296380846006412010512416),(775,3318043),(777,986402130061869072),(781,3514655),(782,17594266632214),(783,14499591230488700059682),(784,111829881547431942942285874),(785,127008090284239),(787,1139547607540146290),(788,1058472916428152946),(789,416),(793,119311441748175),(794,139104932561010),(796,1080977172481056822),(797,2271877487495047783010237644292127),(799,3186995),(802,3350835),(803,3187015),(804,3383607),(806,3449143),(808,3547447),(810,3416379),(811,139104932561077),(812,1121528814205984976),(813,2515266397298923009767857142906908),(814,711649014735487009),(818,8338874179505261527154),(820,3547457),(821,3219787),(822,8523382168583599734931),(823,68722698223645),(824,13892198475),(825,3285329),(826,50581561802784),(828,3285353),(829,132506923581613),(830,129207784661199),(831,68727597850680),(832,626470506330044367624853905523),(834,12212194965348715659298),(839,3514703),(840,927841588460568607),(842,1035908187906162790),(843,3187027),(845,193522435842080),(849,1751932143837470730),(851,3514711),(854,9187537021625127215218),(856,10551947470165694996502),(857,986372986628210710),(858,86441553801713007995387935),(860,30225285546889652440727562),(861,1080944184179867760),(866,3514715),(867,8523413693780991590574),(869,1116972981198831736),(870,1053922586415644778),(873,544999333566218272),(874,15906504911),(875,139103993290962),(882,3416427),(883,3481963),(885,30790016974870),(891,1657393389933256721),(892,563012083009781840),(893,1058466873409716339),(896,3416435),(897,3449203),(902,63140865388219903369871250357873868834),(904,3948067152569081397327),(906,127007486197895),(908,420),(909,1540278906819895327),(912,9187564043226314358990),(913,14832763087),(915,428),(916,1139531116610969715),(917,1558314196654440474),(918,139104597410001),(919,136904768463029),(920,424),(921,921139219441970303187357958226),(926,32438948806682),(927,9335174030110165246160),(931,58830449360938),(932,1010267275345448851108805279782),(933,75264524642054433703157792),(938,916146359274931756155043266610),(943,32989308665882),(944,120410080518298),(955,122105197404644304371384354),(960,277328793864097631546246447120),(961,32989308600346),(966,1135043460169924701),(976,66196141946249932333359162),(982,68727262249020),(986,7505070978810781734718419558088734),(988,70730646661362233630933022),(991,132506655056079),(992,3911061065631327731718),(994,819735405792378934),(996,837749804301860922),(998,927840490828922958),(1002,981883686357368922),(1004,1139547061341700304),(1008,3506207),(1009,129758144053387),(1010,1139547609620996210),(1012,63779392733266),(1014,1135006073687965820),(1016,990912325082046578),(1018,563013732679901244),(1019,7018293144695921571928420030791706),(1022,66528239034471),(1024,8389066781),(1025,563012081130143773),(1027,136351656902713),(1031,1441218403963764753),(1042,1441182120080048145),(1048,136351186878518),(1057,188030649032774),(1060,14698537105),(1069,8043744286519219970071),(1070,131951999451169),(1072,1135020365459718175),(1074,1121528812326477993),(1075,16174686353),(1087,9187564043223227007144),(1092,1139547610090717298),(1096,277330306866150144393750085666),(1099,247616118444865889210602700806),(1103,8486322015906839584791),(1105,1062978719843696715),(1108,1504264403250921542),(1109,196819561537571),(1111,2312442301262406305528384630046738),(1113,391857152744226838),(1114,86447346669393529881427990),(1115,13893189777),(1116,3449209),(1119,6936831699963000815044237310640134),(1120,23622975519),(1121,13208413748962376736809),(1122,8486484160886587252763),(1123,360305564456271894),(1125,3088695),(1126,8121122872),(1127,1044962121035858055),(1129,3383611),(1130,9187527987483609186358),(1131,1080950781651853342),(1132,72539681625892216029675560),(1136,8121024568),(1137,563012083009732650),(1141,118211393175687),(1142,1695942),(1143,3547423),(1144,120960977592403),(1145,563012083009585200),(1146,10551947485560669921311),(1147,1080949679992578107),(1148,15772278865),(1149,136905372598441),(1151,1139539913039593587),(1153,1396182408629731366),(1154,96723363565939879458504734),(1155,14020088512500382261301),(1156,1017933926738837618),(1157,139102986346675),(1158,7584055375),(1160,1139543212648366288),(1161,1121523864993988761),(1162,103371644007166290231484498),(1163,517946946456313882),(1164,66528037625912),(1165,3514721),(1167,8486430102296889712670),(1170,707150362641645626),(1171,3383643),(1172,5839044630),(1173,14430101639),(1174,1134987379708313724),(1176,8388870173),(1178,139102919450778),(1179,481935743771099215),(1180,68723436568618),(1181,37783174879837282938126358),(1183,3449175),(1190,3416445),(1191,1121530462063755417),(1193,1139547610090455154),(1197,8389353504),(1198,3416411),(1199,127008023118031),(1200,193521630437408),(1201,9335174021863693795442),(1202,1121528812863619241),(1203,1085494517078286505),(1205,1139531664151781490),(1206,7583948832),(1209,8633787858466026315806),(1210,103371201177208933120139334),(1212,409860003831472150),(1213,132505111175335),(1215,3481969),(1217,120410080493651),(1218,118211392708743),(1220,3039543),(1221,8855274911783164182555),(1225,9298275992726473170974),(1226,1135026963468754974),(1227,114363102060679),(1228,139103993192618),(1229,174),(1230,127006882013353),(1231,745501),(1232,1139531660124422176),(1233,1040449725315375251),(1234,1058466323385409671),(1235,129207784136843),(1236,129207314800838),(1238,1040455773166624934),(1240,1558357077675171922),(1241,1139544862318485724),(1242,187),(1244,139102919475402),(1245,1540340481685938263),(1246,1441220608355901472),(1247,1116992772810154000),(1248,837768498281513018),(1249,139104060407989),(1250,11585073225236054728730),(1251,13355960682153647882282),(1252,810742502202261534),(1257,14020088508102268911676),(1258,86446092128594904578514970),(1259,986406527370879090),(1260,1117005966950203423),(1261,3449191),(1264,1135044010866049139),(1265,132502963167313),(1266,120410416431258),(1267,18438295717155610491609113),(1268,14020966716625668972576),(1270,9187464955233519591538),(1273,12765709907790410670106),(1274,16175161551),(1275,136905372786864),(1276,16175136944),(1277,819742001720664094),(1278,129202415288454),(1280,1085496718316494962),(1282,136905573990569),(1283,132506923581647),(1285,14698561690),(1286,127008023109713),(1287,129207314800794),(1288,1121528813870252205),(1292,68725584314442),(1293,1139477232419799072),(1298,13356005721448725102666),(1299,1121528813870252208),(1300,1135026962529230864),(1301,1695815),(1303,1116991675178483832),(1304,8154253602084701175944),(1305,183),(1306,1012672735531866478068896120864),(1308,1040449725517127830),(1309,8043600154838469697559),(1310,120960977551507),(1312,1139544860908757149),(1313,1414162721943052317),(1314,1044962122311000233),(1315,139103993348303),(1316,1657386792527913033),(1317,104576031409769848825667615),(1318,1116992773749678110),(1320,1657386792527921231),(1321,12765664862997775466522),(1322,9335137963375833579550),(1323,12987070839973459787793),(1325,1139547061341610099),(1326,14698545359),(1327,16174686381),(1328,3758489632),(1329,1450151),(1330,11437499272096353927190),(1331,11437373169657520209951),(1332,8523413693231168536710),(1334,25233924197),(1335,75264635367604908268863694),(1336,16174686377),(1337,563012079787958289),(1338,277330306866190676790396420130),(1343,139104597278893),(1344,139104395583633),(1345,1139539913509036205),(1346,14832754890),(1347,1139543211641249949),(1349,1441184320109928477),(1351,1121528813870317752),(1352,138553096110173),(1353,13651113095330338922551),(1354,981886983817895994),(1355,1139543212648366256),(1356,8486470661086043594866),(1357,1040455772629491847),(1360,132506722107533),(1363,1116994974383554617),(1365,1117024661197946937),(1366,2176968032515577339926),(1367,56630687948822),(1368,1117024662808625184),(1370,8634112154473641828406),(1373,1139547609687761010),(1375,13208413754460270772294),(1377,1139547610761887858),(1380,8389353552),(1381,76472675437228434505547921),(1382,8855419042361449373723),(1383,1139539913106366621),(1384,13651153631026661310514),(1386,15089999657227509891106),(1388,124806650757288),(1390,12322934004626561294410),(1391,109416679050727388246532170),(1397,30225396254380090508771338),(1398,517946396431958042),(1399,8892141388778314014750),(1401,76171514199764861837590708),(1402,1139543212648267957),(1403,1121528813870358736),(1404,11806479223651947700256),(1405,792356586586802898517040226336),(1407,64986551913254707258335368),(1408,1121528814205984944),(1409,655392),(1411,1712160),(1412,1135007167762841632),(1414,62126433763345),(1415,1139543212648366301),(1417,1666466560019808338),(1418,1810464),(1420,1540287703248683087),(1422,129207314800711),(1423,4026990624),(1425,986407080079450226),(1426,13577366650333239771215),(1427,8043618185727237677083),(1430,136903694680181),(1431,136903694131257),(1432,1080966170586767418),(1433,7870515857365382719099762496520224),(1434,32040223802816536584192010),(1435,66497856865312223794495628),(1436,6368939089060312379133258705018920),(1437,990912328974811250),(1440,6641625099887354978334),(1441,11437499272096421175318),(1442,8855148803290573307934),(1444,11806753960276076724272),(1445,927827290380279867),(1447,63228026216470),(1448,1139543212715114672),(1449,139104395690160),(1450,981868287690743863),(1451,9335137998015349252265),(1455,1139547610493157490),(1457,8634112156672665083962),(1458,62129386946608),(1459,120410952908914),(1461,11437373169657520111647),(1462,1441184869798633497),(1466,1819518574713471015),(1467,981903480452595827),(1468,4612231017211802509372),(1471,123616354679162591376637986),(1474,130300517253179),(1476,1441220604195176480),(1477,960749673774033640112840310822),(1478,75264524642104469267742834),(1481,132506923581659),(1483,129207314800721),(1488,118761684885527),(1489,39216688545572549826014866463673000076),(1490,4612231017210795745367),(1491,132506923434160),(1493,6368961373795883989433495803322417),(1494,1085494517749383337),(1496,1058470171944280203),(1497,15906595026),(1498,132506923630737),(1499,129207784677578),(1500,124255217016946),(1501,8043744285425212391538),(1502,109412029908202684592807978),(1503,32989040082969),(1504,517973337956999210),(1506,139104597450972),(1508,1711436585663037499),(1510,104579868404599722252656671),(1512,1878069771338743868),(1514,927843787483856927),(1515,16175136989),(1518,1139539913106604205),(1519,139103993299132),(1520,1085496717511090321),(1522,132506923524266),(1523,1121530463808970936),(1524,108203325485551235583762470),(1526,1441220604195110944),(1527,432),(1529,4026925088),(1531,96768768655403),(1532,96768767647783),(1533,206716307046455),(1536,1080977172749303840),(1537,1117005969499996217),(1538,9150404814659709632569),(1539,1121530463137374361),(1540,1139514620849135674),(1544,111829881506892948957519927),(1546,1121528814205984971),(1547,1139547611097522384),(1550,856725236208822013031818412063),(1554,1134993977180651599),(1556,10604445729),(1559,34759975013187609233186838),(1561,9298140900131283918875),(1563,9150666051479267893455),(1567,981863889644412959),(1570,579393721486876025016562384936),(1571,1058470171944542355),(1572,55616380669045303061651592),(1573,626446022704158281875865084041),(1574,10604478497),(1575,113260301500449),(1576,1139531116342124698),(1577,126454441230369),(1578,9335169515515353694236),(1579,16644497528),(1580,203417369329699),(1583,2454448890835900699883448677187600),(1587,120960977617035),(1594,74960116142587303669530654),(1598,119857371365409),(1599,128653464518689),(1603,753696),(1604,159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31fc3f1851d0f59 0x12fa033c58916f2 0x6e40208067140a 0x2c614802f00a2) (w 0x55c62685ab009a 0x1040ce85a90056 0x10c17d831d00a6 0x46402280090082)) (q (w 0x55c0158c29189a 0x28c2004c02b008e 0x340178aff03ae 0x45404e8045027e) (w 0xc0ab80090cba 0x16ac6268c290056 0x31342d58055009a 0x1dd2001c02b0656))) (q (q (w 0xc489876912da 0x14cc56140098566 0x10d431984368017 0x125410285d4801b) (w 0xa942a6854f0332 0x1532015c59307b6 0xac1ef84970b96 0x1c4c15f82b70b62)) (q (w 0xc5c470894d0de6 0x322463f402b8c56 0x1061f983ce805f 0x10e30e8ba109f1) (w 0x11613e863703d1 0x1272023c15312f1 0x136214842306ea 0xfe2028c0f30d65)))) (q (q (q (w 0x278c470405380be 0x6413340679606 0xbd44cd4069802e 0x1c6557886c80db) (w 0x21d203ac303177d 0xdc03c40778a52 0x21e50d8c8680f3 0x29b204ac4ab0111)) (q (w 0x40c30c81f71172 0xbac210409d8d62 0x27e45c864d127e 0xdd400c803707d5) (w 0x24a430e8c870d4e 0x1f4c4358b030e4e 0x1f2c0fd40cd969e 0x8e46438b03109a))) (q (q (w 0x108430e80370032 0x34e49487270d4e 0x182430d865f00f1 0x1c9c18b861d16aa) (w 0x1e63e9886b1022 0x1f4c435828d0099 0x246c6438c33088a 0x18742108083006e)) (q (w 0x1c9c35384230032 0xbcc32384cc809b 0x2c0c353848906ea 0x289a06fc727190e) (w 0xaaa071c3d30452 0xf541be80e58d2e 0x321c581893f08da 0x247c49440e78e32))))) (q (q (q (q (w 0xb0c58c40ed81a6 0x2c0c05c893f07aa 0x1dea077caaf0e32 0x9f431840f192b6) (w 0x1f04529410f835a 0x2eaa088c7270d8a 0x45e5a18115866a 0x1de49f809f00ed)) (q (w 0x198c57c850710ed 0x2ec617807710ea 0x232c1b0407781b6 0x299206dc4d90b6e) (w 0x2ec11c41198176 0x19e1148066826f 0x1eec52683650f6d 0x1f0c077880c827b))) (q (q (w 0x3be05d88130176 0x4fe427896d110d 0x1b620a0c0ef01d9 0x3bc09f414b8696) (w 0xce417240ed81da 0x197c30540ef84aa 0x4fe3158655062e 0x21dc40f86b51069)) (q (w 0x1c042b280de8343 0x29a20d9c0350c56 0x12a43fb4007800e 0x216c0ae8784836f) (w 0x3dc2ce861d0176 0x21d415e815a8373 0x5620adc8110f1e 0x7c44b41bb857a)))) (q (q (q (w 0x1c6c153849d06ea 0x3fc324891b0846 0xcc432f86670726 0xaf41818af9076a) (w 0x204c219881c83ab 0xc0c2e641d7902a 0x7a626d802a83b3 0x6744ca830306d1)) (q (w 0x7ce4cf877c83db 0x1ef40fbc995009d 0x83646b83dc83f7 0x8562d1831f06a9) (w 0x206210bc23f02c9 0x1f0c404881703b2 0x48c406421b9026 0x176410741238176))) (q (q (w 0x89e63a87bc843b 0x8de253828d0da1 0x204211dca6d1101 0x113a0aec78502ba) (w 0x1e6a120c3dd077e 0x9543bf87910ace 0x19a41208a9508d2 0x1432132cbef0ca2)) (q (w 0x209c43a878f0602 0x16c196815d04ca 0x150c315899b12ba 0x99607b8149189a) (w 0x11a42008a4b0f29 0x90434c8a9508ca 0x1b942be805d0002 0x2ec05b80b112ba)))))) (q (q (q (q (q (w 0x524626861d0c56 0x82138c15d01ee 0x3dc30e81b9014a 0x19a4180829484e7) (w 0x2fbc41388750f1e 0x31340ae827304e2 0x99651982650292 0x2a9c419806714c1)) (q (w 0x270c56c42718206 0x2245ab847b150e 0x54c40442738a5a 0x2f3421842979052) (w 0x21ea152c01d102e 0xade37484b3023e 0xa5c152819f02a6 0x15f430e80a500ba))) (q (q (w 0xb0e12a8566857f 0x9cc0db82bf0b39 0xeec2a185c904e2 0x186c31586e512ba) (w 0xafe132832d0e4e 0x2984246830f0aa5 0x20cc14a8589137a 0x2c9c61987c7154e)) (q (w 0x19a4393891b0206 0xb6618b871317de 0x9042338537103d 0xb64175c7270c3a) (w 0x25742a184bb057e 0x159a15fc32d0c56 0x204412a82d980b6 0x1f4c435882710ea)))) (q (q (q (w 0x19a42a1832d057e 0x41215fcbef0ca2 0x6741418ba50416 0x40c5258c7f04e6) (w 0x31f406e84bf07ee 0x12ec15f80030b8e 0x257432a82650a86 0x4164cd81490c56)) (q (w 0xd2a105c9f31059 0x205c15583810b32 0xada139c05d1026 0x12341398047033e) (w 0x15f448d824108ca 0x1c9c02f861d00ba 0x9c430e82970483 0x25742e48543065a))) (q (q (w 0x25431586e50afa 0x9c2139c99b020a 0x257419682eb065a 0x9ce4cd82730c56) (w 0x90c4cd8adf1489 0x31fc5dd838109e2 0xab404a896b150e 0x18ac37285ab0006)) (q (w 0xefc56440958292 0x18ac4ae81030e56 0x9cc06e8095033a 0x25608282650292) (w 0x4160b482bd00cd 0x31f443a8a331022 0x271204ac0950292 0x90e40e88a10606))))) (q (q (q (q (w 0x1432132c8131669 0x842ce42738606 0x2032141c0a50176 0x312155c8570a0e) (w 0x6cc062c681074e 0x19a404a84bb0556 0x84a155ca3317de 0x2dc17f81bf03ca)) (q (w 0x14340b48aed06c2 0x21444068c0312f2 0x1f2c411821910ae 0x2fbc3288149109a) (w 0x6cc583895e855b 0xab415fc4bb056f 0xaae04a8a330556 0x215c4068af910b1))) (q (q (w 0x19fc41a42eb9046 0xbaa178c833154e 0x28cc5f78669056e 0xaae04a84bb0556) (w 0x134440782ff0eed 0x151215bc34b04fa 0x300c2d78b1f05f6 0x97a179c0951466)) (q (w 0x1bac02b805904f6 0x6e213dcb1f0c3a 0xbcc51987bf08f6 0xbde11e8bac85eb) (w 0xbcc51987bf0371 0x15645438bba85f3 0x1efc17a82f705f2 0xbcc51981490666)))) (q (q (q (w 0xbce17983e70556 0xc0c5198c03163d 0xbcc04a882310b2 0x72c2f842f58f7e) (w 0xc3c1a28a6717f6 0x165433486511172 0x1b2436083b501fa 0x1a6c23381590bca)) (q (w 0x20cc3e388290b3a 0xaac41a8809154e 0x207a0acca3305e6 0x256c45088830376) (w 0x28cc2ce82f30206 0x56615582f502b2 0x25442580c500ed 0x5645198811104e))) (q (q (w 0x13fc0d280da80ef 0xde41a440c5935a 0xaf43e98bfb093a 0xa541a282ff10ea) (w 0x192448d865f0e26 0x3142ce8a670c9e 0x150c25d80770962 0x21d415e80951096)) (q (w 0x209c519881104aa 0x19443b407782b2 0x204415e882700ee 0x1de0ac88751466) (w 0x2eb41a983d31165 0x25ac3ea8967047a 0x167442d815b08f6 0x52407c83330f7e))))))) (q (q (q (q (q (q (w 0x204441380951096 0x1de03b81591466 0x75206dca0d0939 0x246c06d859d10b6) (w 0x1dc43b8af90cce 0x209c43a8a331022 0x5643e9886b1096 0x17ba03bc167012a)) (q (w 0xe41188095833e 0x114c4bc82ff05fa 0x226412a875f0e7a 0x40c44087e7103a) (w 0x10c4070841081b7 0x21f4023415982f6 0x25b403b88190fbe 0x6ee601836482b7))) (q (q (w 0x30040ad885310ae 0x21c20adc0771466 0x1dc0ad884b12da 0x7561f185fc82b7) (w 0x8f64198aa706c9 0x28cc0ad83bb057d 0x21c420e88108557 0x28cc03b82ab10ea)) (q (w 0x11c40c42ab82ce 0xbce11e882e857f 0x27217aca3300ee 0x226440c8aab0506) (w 0xbd41558a3300ee 0x20741418978813b 0xbe615582f51466 0x26fc624817b1895)))) (q (q (q (w 0x5740ea80a5103e 0xacc18b897912b6 0x1f143148807057a 0x27417a8a33057a) (w 0x56c1cf8a9b05f2 0xd944cd82ab0956 0x167204ec09d05f2 0xaac03b821102f2)) (q (w 0xbd40818a3302b6 0x57605d839c80ef 0x11320bcc81d12f2 0xf7c05982ed16fe) (w 0x321c581897908ca 0xb1c40987c3102e 0xd9408182bd058a 0x1dc0bc82110b3a))) (q (q (w 0xbd404e8a3302b6 0x2ab4108885a80ef 0x209c43a8811057a 0x59c0ad8a3300ee) (w 0x524196849280ef 0x56e52d8076813b 0x5e62f48169103d 0x83a155c19f06ed)) (q (w 0x83e318828f1312 0xaf4139814f1275 0x27640a48691184a 0x9ce04e8bd502b6) (w 0x2134406813f10b1 0x2f5404e84fd04e6 0x163c4e0415b82b6 0x5ac23a8af5055e))))) (q (q (q (q (w 0x27403b880905e2 0x2d5c517427382b6 0x5ae40e816b1336 0x2a5c1e984d90da5) (w 0x5ac4cd823f05de 0x11d44d98af50b0e 0x220427e813e82d7 0x4e2147c81d1142)) (q (w 0x22e448d83cb091a 0x19843318667129a 0x1e0410487ac855f 0x26f45f68b89038e) (w 0x207c1818589055e 0xabe25d88130f86 0xba2176c3950ec1 0x1e7417680f317ee))) (q (q (w 0x234c4818a43034a 0x9541a2865f0c92 0x6fc18d42ef857a 0x150c17f82fd0f02) (w 0x220c3f582bd00c6 0x7fc13e820e85eb 0x2d0c172801b037e 0x197c32488d31206)) (q (w 0x3fc07d82f5052a 0xaf412a84fd0976 0x112107c8830fd6 0x192c32a82e900ba) (w 0x2dc3c081bf06c2 0x6bc17f82fd0162 0x220c177820f0a1a 0x18c2a184fd0fd6)))) (q (q (q (w 0xaf412a899b047e 0xa3c15782bd00ca 0x56c031827302d6 0x18e03b8543013a) (w 0x18c601806510b1 0x56c139816b051e 0x8f2031c077013a 0x18c04ec82f1466)) (q (w 0x9bc17e8b1e82b7 0x8c42ff8701022a 0x114c5f7862b045a 0x1f9c40e889904aa) (w 0x1294054416b9102 0x1aec00883f90da2 0x314423c835d07de 0x13f40a480f31316))) (q (q (w 0x2f7a054c0970fbe 0x143417d88f708f2 0x1dc19788190152 0x12ec27e85c902d6) (w 0x56c0318a3312da 0x266c19681ba8153 0x18c054885310ae 0x207409f88a08153)) (q (w 0x19444d416b9102 0x25b427e816b1556 0x2a40ad80631466 0xcb409f880c80c7) (w 0x18c42688591336 0x18e0ad84fd0152 0xbfc17e82310439 0x2a655380c080cb)))))) (q (q (q (q (q (w 0x84a060c1230471 0x8b4118805d00be 0x6be44c815b88a6 0x3042ce420f903a) (w 0x12ac03b8a33083e 0x280403b40c180c6 0x28cc20e880c847b 0x30442b823d10a6)) (q (w 0x3cc507406380c6 0x27e05d809e8183 0xe6c58a87150159 0x18e03b8063047b) (w 0x135a137c0bb01a5 0x59c03142738176 0xa3e09b881c80c7 0x290a157c11b0b69))) (q (q (w 0x20cc40e879b04aa 0xad40f1863a85df 0x114c5c48939038e 0x20cc40e88a104aa) (w 0xbac2a188810fce 0x18c18b865f0146 0x220c16142f59466 0x317a161c81f0fd6)) (q (w 0x26f418388130f86 0xb0c2c48af91712 0xc5c38f865f00b6 0xbc40bc87190c9a) (w 0x296c17580a305ea 0xc5c32f854300ee 0x20ca17ac0631466 0x22043f38857041e)))) (q (q (q (w 0xbf40df821c841f 0x5a414a836105fe 0x21f440c8aab065e 0x193418b865f0fbe) (w 0x12dc52842f98e32 0x25b417c4315896a 0x95403243198976 0x300c40682cd068a)) (q (w 0x197c18c884d0f96 0xbe438c864d062e 0x19414a42f98976 0x83c17c8c0080cb) (w 0x83e0b382f51466 0x2a6c052866d0d95 0x26b40d286c70552 0xb9217ac81d0062))) (q (q (w 0x84c17f82f983c6 0x299c07f80170572 0xbd42ce81190952 0x95430d864d0bfe) (w 0x2074393871917de 0x1f9c41988931466 0x18c25880771102 0x8142c68a7485eb)) (q (w 0x5a414a88cd11c2 0x1f1c4048aa71606 0xaf406243198976 0x16c2062c623003a) (w 0x207c2c4813906f2 0x2c0c24c809f14b6 0x1af438c85430976 0x3142ce83170e26))))) (q (q (q (q (w 0x19a451983190962 0x1dc2a182f517de 0x12a2062c20f00c6 0x186c40e80bb00a2) (w 0x75430941398e4e 0x1c6404f881905eb 0x16745198139062e 0x12c403b80c5186e)) (q (w 0x27e0b3820f00c6 0x102062c3d30791 0x2a2a020cb0307a6 0x197c07a8301050e) (w 0xd3c2af4139862e 0x2d9a107c4790a72 0x2e2418cc28701e6 0x197c10788a10606))) (q (q (w 0x1f9c2298229062e 0x4e43cd88571102 0x83c147859c841f 0x52425f809f00ee) (w 0x215c62b881d1066 0x1f9c4408857035e 0x20744198149097e 0x31446341af98ae)) (q (w 0xf4c4cb40c581ea 0x1b2c07988c7041f 0x1e6c23b87f10242 0x101451c80a5018a) (w 0x31603b80311066 0x2ec028c0510c39 0x2074062859d051f 0x12fc62b81af00ee)))) (q (q (q (w 0x2422062c09f0292 0x1fc463381910326 0x208a0c8c40508f2 0x31425d87c70152) (w 0x2d42054c5431466 0xb3411482fb0b76 0x6be01182bd02d2 0x1fac246889111c1)) (q (w 0xc0c17e891b10b2 0x5e416687e1040a 0x6bc18dc023057a 0x1a420d7c5430976) (w 0x118c4d082bd1502 0xc760628a33190e 0x1f0c16383f90899 0xc0c5c489bd0852))) (q (q (w 0xf5405d80b30172 0x28c11d823901aa 0xc5c32f871305d6 0x28cc25d8c871606) (w 0x35603180c50b3a 0x1dc05481af063a 0x150c51980c5013e 0x6be5b3859c8153)) (q (w 0x28cc0a480a90665 0x7c211cc09d0153 0x3cc1b683650322 0x2ab40528b67086e) (w 0x64601182bd080a 0x6442ce82730115 0x31404f80770472 0x20ba0c8c0a91466)))))))) (q (q (q (q (q (q (q (w 0xc6a0f8caa706ca 0x22a11cc023083a 0x7c411c80d5083a 0x27c03b84bb0322) (w 0x59c0548a33018a 0x31455380868153 0xaf404340d59466 0x168c60241918046)) (q (w 0x7c62f085df0a76 0xbec226814509a1 0xb1c16282f703e2 0x1f0c40b874108c6) (w 0x8ec05980b907a6 0x2c0c1398499010e 0x1c4c0c8859d00a2 0xa418b865f0d7a))) (q (q (w 0x524031833301aa 0x27c51980a9018a 0x29406840b980ee 0x8c20282bd1472) (w 0x266c014874081a3 0x1f0c40f817907c2 0x2c0c11d80bb1012 0x1c4c068859d00a2)) (q (w 0x1dc04f80b9062e 0xa651980a9018a 0xbec18085450f09 0x231c10781928173) (w 0x2d9c05280f31346 0xc420f84051472 0x206418b82f4818b 0x1dc0548a330052)))) (q (q (q (w 0x2a4062859d051e 0x59c03b809f1466 0x14e029861c8053 0x14c05b80b10519) (w 0x27e1d6872280ef 0x2a64138c1d1045 0x902062ca331011 0x28cc408880d164e)) (q (w 0x18ac36286e5018a 0xa425780890e4e 0x31652d85430b92 0xa4068c4af0111) (w 0x1e3c3c8804681ab 0x2bb409c8b4b030e 0x1b1407b80a9138a 0x2a65f785ff0e4e))) (q (q (w 0x230c37581ff0cb5 0xa5c0b48295177a 0x20b4553882b16c6 0x20a43e388231066) (w 0xc5c32f8299104e 0x18ac372871913b6 0x2a605481310052 0x1c9c36281030481)) (q (w 0x21ac16c887481ef 0x197c14c80f70fa6 0x95438c864d062e 0x3dc156884a81ef) (w 0x18ac37282990152 0x172406280d514b6 0x12bc50340c58a86 0x5a206ac0c50052))))) (q (q (q (q (w 0x28cc4048aa700ce 0x166421f40679066 0x25e400a87470a06 0xdfc58383cc81ef) (w 0x3de31586e501ee 0x21d444588930946 0x3da0c8c5430052 0x28cc4088817156a)) (q (w 0x3142a185c90052 0x266a07bc06701aa 0x83e57681f197ee 0x4140c842398206) (w 0x3dc06a80c50b92 0x315422e406780ce 0x19a062c0f301ea 0x27604e806794b6))) (q (q (w 0x22a06aca331039 0x3de033899b065a 0x36e43a80db10ad 0x2b340a283150bdd) (w 0x2bb2082c1490432 0x6c0df810517ee 0xbf417f81a5030a 0xa544818229155a)) (q (w 0x266c06d8169057a 0x19c07b829904aa 0x193418b86f30cbe 0x2cc08840db8e32) (w 0xe417f804481ef 0x207457689170162 0x22d408180151466 0x186c0a487e710ea)))) (q (q (q (w 0x1bc0b741058e4e 0x1cf4232856d0ad6 0xec01c80c708a2 0x1c9c36283170e26) (w 0xe2a063c71913b6 0x1842cc86030cd6 0x3dc063806188fe 0x136c4bc81d5002a)) (q (w 0x1f0c4088b271032 0xa418b88151026 0x51443585ee818f 0x6fc10780f78206) (w 0xbfc0d281850036 0x240c1148aad05fa 0x9540b482bd052a 0x197c0828a33018e))) (q (q (w 0xeec38c864d062e 0x27427e806701b6 0xcb40ad881c8037 0x1f9c44088571336) (w 0x20c204ec8991066 0x146c06281e115da 0x20cc04e83f10736 0x19c600409d895e)) (q (w 0x31e5cb854c818b 0x8cc0b941058de6 0x147418b81048223 0x136c062839b0a22) (w 0x274257882f1056 0x31601480670036 0x28cc40c832f05b1 0x197c42987df10fa)))))) (q (q (q (q (q (w 0x41638c864d062e 0x21e43eb815b1029 0x25b40dd416f909e 0x274082899b065a) (w 0xa406280670036 0xd4c421859c820b 0x1aec4d488eb1372 0x5ce1cd80310132)) (q (w 0x646257832d07e1 0x6ee40a80c115d9 0x6440dd84db018d 0x146c28e81e102e6) (w 0x1a9c082839b0a22 0x31418b87270de6 0x19c00d809d095e 0x2a4404401b8052))) (q (q (w 0x28cc06d801b0b92 0x11fc4128212813b 0x2c457681e303ca 0x22d440e8103016e) (w 0x22043f388751126 0x186c18b865f0292 0x2bc40c40a98e4e 0x28ac55f40af9556)) (q (w 0x1c644ed8815156a 0x28cc17980a9015e 0xa400d809d0776 0x2a4057841d00ce) (w 0x2741dd8a3305e6 0x6aa04ec0670036 0x2c7c461832905fe 0x2aac40c84a3155a)))) (q (q (q (w 0x276c4298887111e 0x266c31586e50e32 0x7c04d40a98052 0x2afc194822d0462) (w 0x2fa424683d916ca 0x205c4068813156a 0x22ac37283170d7a 0x107438c89db09b6)) (q (w 0x300455880a902de 0x19c00d862b1466 0x23c42ba401f8052 0xbbc251825508f2) (w 0x1c0c4458893103a 0x26e5f785ff0e32 0x9540b482bd00c9 0x221c43c87d7102a))) (q (q (w 0x1c6432683170cbe 0x299c495859c80cb 0x2aac19788190d76 0xc438c864d0132) (w 0x2afc1a985268153 0x1c644ed8065156a 0x26c054841d0052 0x6c00f8a3305e6)) (q (w 0x6e04e802900ce 0x202455383c71469 0x208c2c4848f1466 0x1f1c41988351056) (w 0xc5c38986bd1052 0x18ea00fc0290036 0x240c17e82ff037e 0x220c3f58255052a))))) (q (q (q (q (w 0xb1c2984067903e 0x2e244de85d10f86 0x19c2c48af90606 0x28cc175816b02f2) (w 0x1c7c32f8543003e 0x6c38c864d062e 0x1e342cb401f89fa 0x20c2033c8a110ea)) (q (w 0xc0c03383f1027e 0x13f444088331142 0x209c0c882f080cf 0x25204dc83512b6) (w 0xbf417f80390b86 0x5e440f829505d2 0x220c3f589791466 0xc5c32f88771866))) (q (q (w 0x2fbc2ff87190c9a 0x8243e984f6812b 0x26f42e88481058e 0x162418185e91712) (w 0xc5c38f865f012a 0x2a60a285ee813b 0x203c11582fd016e 0xb0c14a811705d2)) (q (w 0x2be44187eb103e 0x78405785891791 0x144428d81790a3a 0x26c04e839b0322) (w 0x197c27e84af00ce 0x1c6432683170e3e 0x6c0148bef0bfe 0x1ff200fc01f0a86)))) (q (q (q (w 0x20bc41a882b0b12 0x26944fe40679066 0x254623859b0062 0x228444d896d10b2) (w 0x35204ac067095e 0x2aaa04dc881027e 0xc0c58f80650ffa 0x25404d8a330b12)) (q (w 0x13f400d802900ce 0xf841f2401f803e 0x109c247832307ba 0x190c322863f0ce6) (w 0xa6417840658c82 0x15c4042806504b6 0x1c4c38189bd00de 0x1c642a186691236))) (q (q (w 0x162439387e9062e 0x20ac5b1806717de 0x20a43e38833106a 0x8e434e83fe80cb) (w 0x69405884150bee 0x15d42b882fd05fe 0x230c11486eb14ce 0x95415e829506c2)) (q (w 0x1c0c519881f02f2 0x1c64334865113b6 0x1fac44a8bef0946 0x19444688a11106) (w 0x19e014801b003e 0x2160f185230a09 0x3fc2f782ab0f01 0xcb440e8243056a))))))) (q (q (q (q (q (q (w 0x1b940e380851336 0x17a458f861b0bfe 0x1c9c2518bef0c56 0x22043f3888b1126) (w 0x19403383030a86 0x256014801b003e 0x1c7c16282c70e19 0xc0c18b85e9163e)) (q (w 0x1bc084409b8fb6 0xc1c40a88130f86 0x11b415e82c5058e 0x2c7c04d87130e3e) (w 0x16241818317190e 0x150c03380951466 0xa400d801f00ca 0x28cc20e881e80cf))) (q (q (w 0x10a204ac8a11136 0xa0428f809b9492 0x224c44c89d3013b 0x1bcc44087e71116) (w 0x223a057c3170e3e 0x1bc46c40c589ba 0x8240628b79110e 0x26f464385d108da)) (q (w 0x2e240e380af0b12 0x1c7c04a83030bd2 0x19c18b865f0e26 0x7c00d802900ca) (w 0xb6c29585048037 0x17dc377870f046a 0x1c6438182fd05fe 0x78c1048504803f)))) (q (q (q (w 0x72c0df81bc80cb 0x128c58f8a61003e 0x5401d827c80cf 0xb7416d861d0e8e) (w 0x664387823504b2 0x1c0c17e82ff0bee 0xedc1a0403b8e32 0x944226406f8a3a)) (q (w 0x25630e875f00fa 0x2b32057c22903e1 0x28cc13840c58866 0x20cc41480c5104e) (w 0x316014801b1056 0x240a063ca33164d 0xb7405b80f7034e 0xa54556820505fa))) (q (q (w 0x40c3e98169057a 0x1c6432683170cbe 0x40c43a886d018e 0x12b2062c029018a) (w 0x31e011841f0a0e 0x48206ac0bb1559 0x53c35940db962a 0x3cc06d859d020b)) (q (w 0x2aba062c01b018a 0x2ec0d740db829e 0x8a417d8b528213 0xcb44048169052a) (w 0xc5c32f88351336 0x28cc5538918822f 0x20ac4198117105e 0xf9c3ec41178052))))) (q (q (q (q (w 0x90429682168243 0x1b1442b880513b2 0x28cc2a188750e4e 0x53e45081211142) (w 0x174118822d0425 0xa740b1416988a6 0xd440f087570e7a 0x67c171416b9332)) (q (w 0x18745f7816300ae 0x1b2c5dc8c4a82df 0x11fc45b8033077a 0x5ec42b87e71256) (w 0x5ac256816f0eae 0x53c44c816910ae 0x2dc3cd87790b3a 0x109437280bb0162))) (q (q (w 0x2074315861d0272 0x1f9c45088751466 0x31400d80291102 0x85c348414f822e) (w 0x52429685070666 0x5ce15e89a082d7 0x204440b857b1019 0x12b433283ef02e6)) (q (w 0x197c0128a9902d6 0x1c9c05286c5062e 0x123445f416b8c3a 0x1f0c406835b00ba) (w 0x216c254889f1026 0x1af40a4816b0b3a 0x186c00a86a7062e 0x6c519861d0e4e)))) (q (q (q (w 0x15c15b416b8052 0xa4090816a82e7 0x21f415f88708243 0x10ca0b5c96d0fbe) (w 0x5ac429884f109a 0x48400d80291466 0x5ae0628117029e 0x2c4019817308fd)) (q (w 0x21f440c81550d76 0x24ac00a83bb0fbe 0xe9c0bd8ba28067 0x1dc417d83a90756) (w 0xa541f488b70f26 0x20543a781390156 0x55618b865f0292 0x55455f84b30865))) (q (q (w 0x1c644ed800d06a6 0xcc18b81d5014a 0x45c0a781210036 0xc5c32f861d02d6) (w 0x3606280291466 0x167425481d71031 0x53c090801b001a 0x28cc393861b018a)) (q (w 0x11c42c400d8052 0xce43b87eb1106 0x5ec01983e90195 0x1e740b9877b0eb2) (w 0x4e405880ab0452 0x197c519881f02f2 0x1fac18b861d002a 0x3140a7800d1106)))))) (q (q (q (q (q (w 0x2464417400d822e 0x2a9c05d859d018e 0xa4419882b1012 0x47459d40338036) (w 0x1e6c2ce8479083e 0x11e40e81390176 0x1742468413024d 0x12640a48c03122a)) (q (w 0x205c05c844c822f 0xb141638117097a 0x1f0c581808707a6 0x167425480b31026) (w 0x5435386bd018e 0xcc02387270c36 0x31430e83170cbe 0xa400d800d1466))) (q (q (w 0x107c36b84ac8173 0x10cc40c40c7880a 0x1674254889f1026 0xcc02380b9018e) (w 0x197c00d800d0292 0x1874393861b062e 0xce06280291466 0x167420f82d70959)) (q (w 0x207c09c80bb0f3a 0x28cc30e8033106a 0x34062801b0052 0xce10b899a801b) (w 0x1d02023cb970939 0x2c7a05cc4bd07d2 0x28cc062c81d050e 0x20cc18188750206)))) (q (q (q (w 0x256c41340c7801a 0x197c5938af9022f 0xa5c413411d862e 0xb1c13241218f8e) (w 0x5e45c48af90f06 0x13f402e81210606 0x187418b865f137a 0x172451980c7023a)) (q (w 0xf4c2074121801a 0x49e4138391079a 0x1f0c03e8039017d 0x2be43af87830592) (w 0xbac09383031712 0x47430e80150242 0x106c51983170cbe 0x2fe063800d0b92))) (q (q (w 0x299c08081a904bd 0x202455384a916d6 0x6c014882b104e 0x1e0c059825c8203) (w 0x2c9c409861d0ebe 0x5e45c48af9058e 0x26f451981010606 0x1c6432f861b0c9a)) (q (w 0x2fc2ce83170e4e 0x342e4801b018e 0x31e08b800c817f 0x476593810315f5) (w 0x5423f82491021 0xa1c0c4807d0072 0x8bc30e875f0f06 0x2e2440380d7023a))))) (q (q (q (q (w 0x186c20d80c70606 0xc5c32f80a30e4e 0x28cc05f800d0b92 0x20cc4de81008147) (w 0x12a44ad8810817f 0x28c2ce80bf023a 0x1c6432f861b0c9a 0x3451983170e4e)) (q (w 0x12e425b85d08147 0x6c5b380a2817f 0x121445740c781e6 0x1bac326830f0102) (w 0x167405d8719163e 0x20a400d800d018e 0xa441588330f8e 0x2065198aa71012))) (q (q (w 0x200459d84770f0d 0xa420f84ad072a 0x2a9c051800d0036 0x7e42ce40c79466) (w 0x202404080c701af 0xc6401140819466 0x412063c303163e 0x204063859d01e6)) (q (w 0x6c00680a31466 0xb1403e825c8147 0xa1c3af87830c3a 0x1c7c05f80a3018a) (w 0x17a418b8b1f038e 0x3451980810606 0x275c5f2400d8036 0x1f606084a88037)))) (q (q (q (w 0x242006c1670019 0x2a5c1148bf305f6 0x2c1c29786588103 0x219c5134091801a) (w 0x25ec11182448147 0x11545838a11144e 0x24600680910962 0x31654883110ce9)) (q (w 0xfb400680a30121 0x14e439640918122 0x2e32051c59f182e 0xc445e840c792ca) (w 0x2d240a386611522 0x1cbc2e082b30526 0x2cdc06241018b42 0x2bdc0c0810115e6))) (q (q (w 0x147451382291542 0x31627780a30cb2 0x4062d082d10b81 0x1c842bc82b10665) (w 0x26740e78be7004e 0x40443f82d310ca 0x31c43080c50872 0x13bc0a48a11144e)) (q (w 0x244583800d0146 0x168419f85c0804f 0x289c2ad822910fe 0x3404884ef1422) (w 0x9e01383ed004e 0x21f40f3409183be 0x5d456688530fbe 0x1da423181588147))))))))) (q (q (q (q (q (q (q (q (w 0x109402180a50f16 0x208c10c89790272 0x5d40a480a307b2 0x3145198638818b) (w 0x28a048c0270122 0xcb40d9863907b2 0x24425d81751336 0x10941b74091804e)) (q (w 0x7460081750146 0x9c00684391466 0x28cc00e40a38122 0x28c2ce80cd0176) (w 0xa2418a40918122 0x2460488b028147 0x245a062c2310689 0x226c41788190606))) (q (q (w 0x103c41a40c7959a 0x256c42c4101904e 0x4765988822820b 0xa4421c826b0ee9) (w 0x1da2090c21f004a 0x4b421c82fb04ea 0xf6406b80250522 0x5d408e81030242)) (q (w 0x9409540d78c72 0x20440ad88708243 0x49e3e9886b1096 0x35e51980d71605) (w 0x4ae1ec895b1135 0x214c42c817f009d 0x4ae0ba811d0256 0x2cca062c2b90189)))) (q (q (q (w 0xd2c36f8199032a 0x3f607e89e90786 0x3f41058283090d 0x253402e80c500be) (w 0x1afc334892712fe 0x126c36486bd0d86 0x208c417880908ce 0x12ec41487c7106a)) (q (w 0x1fac441815a81fb 0x226c42c840f028f 0x16b407e8b09081e 0x209a06bc0d70256) (w 0x9c04880d7024e 0x1ba2013ca33001a 0x140c08f82030d46 0x18ac3a386e500ba))) (q (q (w 0x208c5b1882d0702 0x73400f809481af 0x128c4ed86e500ce 0x1f2c42887190c56) (w 0x342d6884f109a 0x47e251803a81fb 0x1fd45c484d90619 0x2e9a095c3030df2)) (q (w 0x9fc413414f87da 0xa8c1148bf882ab 0x9541e8845305d2 0x216444187eb1336) (w 0x1934081895b103e 0x5665f785ff0e32 0x21ac408813f10ed 0x13f4044815502b2))))) (q (q (q (q (w 0x170c1274155895e 0x114c57682fd05fe 0x21f440c832503b6 0x193418b865f0fbe) (w 0x5544b6800d0e32 0xe401f41598206 0x2bb405882fd05fe 0x1f2c40680c5138a)) (q (w 0x540ac884d10a6 0xc5c32f89790206 0x5660aa8bef0bfe 0x49a076c0ed0b39) (w 0x9c0aa8c0102b2 0x8fc0a741559466 0x208c02d8743029f 0x16c4ad875882b3))) (q (q (w 0x53e053814f187e 0x207c231852d1585 0x5ae47a895b190e 0x5ac038c85b00e1) (w 0x53c2ce87270c36 0x16740908104829f 0x25e421280bb0ed2 0x5640a7884b101a)) (q (w 0x28cc01381490666 0x5a2090c155001a 0x207c44d88830fd6 0x4144bc895b002a) (w 0x53e012800b020b 0x16744bc80bb0115 0x30040938c01029e 0x28cc00681550242)))) (q (q (q (w 0x209c08b80d68243 0x12cc0a940d78a86 0x1dc17e870f046a 0x1742be8255138a) (w 0x16744ad80fd054a 0x40c4bc81b7014a 0x1c9c362861b0b5a 0x2fbc2ff87190e06)) (q (w 0x150c006862b0dca 0x1e43b6405d81ae 0x29bc1ff84390162 0x1e61f788110836) (w 0x1e42ce83fb0249 0x1dc2c384150d3a 0xca403287550aea 0x21bc22982550946))) (q (q (w 0x1f4c435884b1022 0x193406b805d10da 0x18ac37287190e06 0x28c0b4405d801a) (w 0x271417f845700ef 0x1c9c36282a50afa 0x2940818bef0bfe 0x271203cc979002a)) (q (w 0x203442880c5023e 0x213c42688530f96 0x6dc2ce895b00f2 0xc5c32f85ad0206) (w 0x17fc39386c50c36 0x174600812717de 0x9c006862b0dca 0x9fa02ec1211466)))))) (q (q (q (q (q (w 0x2ec2114079814e 0x1a9c03c859d06b6 0x20ac41188090e4e 0x220c3f5815280f3) (w 0x25e44ad881f10b2 0x1e4256802504f2 0x186c4b181a080f3 0x35e2ce895b0e4e)) (q (w 0x1f5203cc4ad00f2 0x12427a80f703fa 0xa1c15c82b50872 0x1d45c4876d0566) (w 0x1f4c05388770606 0x212c02f83170cbe 0x29c038859c814f 0x1e4413884b1022))) (q (q (w 0x9413c810480e3 0x35c0388c01095a 0x1c46008127095a 0x9c006812100ba) (w 0x118c22c40279466 0x2fb411489f680bb 0x29e5db845c80f3 0x195c2f0853f0f99)) (q (w 0x11b42c8848a81af 0x3f643389f681ef 0x34411805b0e86 0x115411189f6820b) (w 0x13bc19980810962 0x161c0378b008103 0x74c06c83030566 0x1be00e881f151e)))) (q (q (q (w 0x216402d81c50eb1 0xccc18b865f00f2 0x41400681490102 0x16c1fe874280f3) (w 0x17e2040c1491046 0x196251806700ca 0x1cec229814d0ea2 0x16c3a0874f0e9a)) (q (w 0x1c0c4ed84af0a86 0x1cfa06cc5c90e32 0x984460847507a6 0x1af42d68a8101b2) (w 0x206040899b062e 0x3660a481411055 0x1e431586e50101 0x20600680271466))) (q (q (w 0x2bac35c81ff17e5 0x140c0de8385034e 0x147426c82771782 0x59427685611382) (w 0xfb4414823f10ca 0x1d0c4168b630926 0x208c404805b1726 0x41625781491056)) (q (w 0x13b42f682770f01 0x27842f48085039a 0x205c09d8741156a 0x204c3e1801d103e) (w 0x1c644ed8543102a 0x48615a8780823f 0x2e242518085038e 0x1d3439d87510bd2))))) (q (q (q (q (w 0xc5c32f87590e9e 0x21ec09f8894824f 0x19c0f185f8829f 0x22344418bc10946) (w 0x110c38c870313b6 0x71c0ff812082a7 0x17a45c48939017e 0x53c22181530606)) (q (w 0x49c11f81650a3a 0x16b45c9811f04aa 0xc5c38f865f0a86 0x41402d899b095e) (w 0xacc2c3894e80b7 0x57c5c485710ed2 0x203442c84a304aa 0x2e4c02d8851109e))) (q (q (w 0x1c0c18b865f020a 0x205202dc4af0e32 0x4160a481370282 0x17a449c81a5015d) (w 0x203442c82550232 0x16c2ce80d9020a 0x18ac32686e50102 0x9c00680790e32)) (q (w 0x1e6600805b9466 0x2b62040c0f5118d 0x1b5a057c19303ba 0x1284258857507de) (w 0x114c206887c81b3 0xabc35d40f5862e 0xd5c4b680970f2e 0x1c0c12a80d90272)))) (q (q (q (w 0x35a082c99b0e32 0x35e28587cd0642 0x266c06b85a51481 0x364082878b08f2) (w 0x1c0c237813904aa 0x16c51980790e32 0x167206bc00d004e 0x167404580bb01a6)) (q (w 0x16c51980d701b3 0xb541f78b1281af 0xaec26c8008820b 0x62c3eb83610986) (w 0x1c644ed864d030a 0x1de02f8076823f 0x21f44478065059d 0x16b40a68077110e))) (q (q (w 0x1c6438189db0b92 0x34257862b0dca 0xfbc5d985da80cb 0x4862b885750b0e) (w 0x11e40a688510946 0x47c032884f0f16 0x22c03c813904aa 0x9c38c870300b6)) (q (w 0x3406b84af1466 0x28cc0a480d701da 0x2fdc1c6406580b6 0x2043c2876101e6) (w 0x28421a8229014a 0x278426c84cb0992 0x207c181801d072a 0x20631c84b11012))))))) (q (q (q (q (q (q (w 0x101c218808d1415 0x1742050cbb113fa 0x19a44a68b89165e 0x136459286fd0dea) (w 0x35e28f830313c2 0x205a076c4070f89 0x2041ab80a101ae 0x7440f88191336)) (q (w 0x16c013880d1012 0x2060068a3300ca 0x226c176830308e5 0x4fc0a340a18f2e) (w 0x4e427e80a10146 0x7fc07d803e8143 0x245c01e82b9056a 0x3d41818b891272))) (q (q (w 0x197c3ef887d1136 0x17c5f785ff062e 0x238c3f540a384aa 0x35e0c3818b0fb6) (w 0x1e405080a300ee 0x9c02d80650102 0x10e4245812a80ef 0x2e242368769056a)) (q (w 0x57c09f804f0bd2 0x208c3e5885910a6 0xc5c32f8077109a 0x34032805b0102) (w 0x1de02d8a3301b2 0x22c600896d0145 0x206140809a80f3 0x13c2f480c50139)))) (q (q (q (w 0x2164429813f0137 0x213c42688230f96 0x1bcc32f808b00f2 0x16c0328077062e) (w 0x305459d40779466 0x10142778bd71766 0x121c23180ce80f3 0x282c0798925011a)) (q (w 0x11042b78b23014a 0x3cc463408d880a 0x10e43b28a0b0156 0x8c202811d011a) (w 0x2764f68192811b 0x1e5c03a82af0eea 0x5a204bc0971136 0x17c04b80d7062a))) (q (q (w 0x1f9418b81390de6 0x76442840978956 0x21343e5885910a6 0x12ac03c808d012e) (w 0x16b4011841f0fca 0x3403b8a33004e 0x714147869080f3 0x9c51981490666)) (q (w 0x23603c859d001a 0x1674046828f0115 0x1e6519802700f2 0x22244a9840b04d9) (w 0x39c40f408b88ea 0x167440984410116 0x2abc09184ad0046 0x2034011859d06b6))))) (q (q (q (q (w 0x6140874023902a 0x3c451d408b8382 0x22c154408d8872 0x22e12a8b4301f6) (w 0x2ac2ce82250ed1 0x204204bc0a50176 0x11842c240a18366 0x11e462640a3885a)) (q (w 0x274c1f7805c819f 0xb8416f837f0aea 0x205455a83c1144a 0x137c01f405d81e6) (w 0x15c41a3807f050a 0x1c0c4ed82e70aea 0x2945f785ff0e32 0x49407283fe807f))) (q (q (w 0x1d542ba8085082a 0x1c0c32682550946 0x3fc31586e50e32 0x40c43587d301f6) (w 0xc5c379851f1492 0x21b44ad888c80ff 0x230c3c68c8681b3 0xa1401f85ef011a)) (q (w 0x7942b8819f0972 0x95457684a30402 0x1c6438189db122e 0xfe30e80ab016e) (w 0x61c01c82010089 0x5448b8aed0162 0xe60c58236802b 0x208a022cb1d098d)))) (q (q (q (w 0x107c41387c7052e 0x12b440480bb0b3a 0x20d452b882e811b 0x2b2055c8270e86) (w 0x47408040ad950a 0x3c6203826881cb 0x3d63d5896d0f6d 0x2b2073c95b01cd)) (q (w 0x25cc2b840ad8e2a 0x188c16a87b30b0e 0x2222087c7190e06 0x167208ec9530542) (w 0x264c549411f883e 0x48e3d387b312e6 0x266a093c51d1145 0x6d44cd414183d6))) (q (q (w 0x536110899a828f 0x266a0a9c5151335 0x175c4cd41558d5a 0x5a6285899a82bf) (w 0x266a0b5c3571335 0xe7c4cd41739506 0x5e6522899a82eb 0x266a0bfcb411335)) (q (w 0x7d44cd41819536 0x1ce039899a8317 0x266a0c8cb571335 0x1bc4cd415982b2) (w 0x65600185c680df 0x1ec43cf81e90f79 0x1e56c8006834b 0x6c4252825515a1)))))) (q (q (q (q (q (w 0x264c0d141ab8976 0x241c0cc8085060e 0x109c36781ab0a3e 0x1394273871f0e06) (w 0xac18b87190dce 0x12ec3d5890d0e62 0x1ef43db87b10f3e 0x3044255402b8f76)) (q (w 0xd442d541a38942 0x293448c87b68357 0x343dd87b30532 0x592068c0d1035f) (w 0x31342d5821515de 0xc5c32f85070a5a 0x343dd81af01a2 0xc0c0d28b1e81a3))) (q (q (w 0x1ef20b2c7a70f7a 0x246c02341a58cfe 0x1e9c5268b890cce 0x2f842d54047801a) (w 0x138420c4047808e 0x23840e482090b26 0x265418180c90902 0x1eec27e80470f5e)) (q (w 0x1e9c3de8a4d0f66 0x1572023c00d0f6e 0x5841e98495170a 0x2c6426c88cd082a) (w 0x1a9c0ca822917f6 0x1c9c58f80c90e26 0x1edc02387ab062e 0x3443de830302ca)))) (q (q (q (w 0x1e9c3dd87b3149a 0x11e644800d0532 0x161c26c8b0f1365 0x291a064c8cd11c2) (w 0x27c00540d1895e 0x3cc50780cc813f 0x1e9c0b0c4a90176 0xa6401a8bef11de)) (q (w 0xa640b0803482cb 0x1af447c849c82c3 0x1943d341af862e 0x6d64b687aa8367) (w 0x6de0d7806501e9 0x9600587e50049 0x9401a826f01e9 0x11c14c81af036e))) (q (q (w 0x118c17d812c804b 0x14740778550835f 0xdfc28d851103c2 0xd443d5847d15ba) (w 0x16ac0ca84af02ce 0x1bcc315865501ba 0x2174393868f062e 0x6de01280ef98a6)) (q (w 0x31340db847b0015 0x2e6448047004a 0x9625c84b30ae1 0x2a20dbcc890f4d) (w 0x4642548017030a 0x58c1a887428153 0x209c1f1806082c7 0x3cc01b8a0f0202))))) (q (q (q (q (w 0x13f414f81a90c3a 0x1861dd882b0f8e 0x13140cd84d90b89 0x10d4218835307de) (w 0x2fbc32882a9014a 0x45a0cdc71913b6 0xa7430e80f3141e 0x1d9421c80610336)) (q (w 0x5940b182b30576 0x2c41a87a700ee 0x3224417882b008e 0x17bc0a2801480c3) (w 0x2ab410282fd016e 0x1c0c01282cd14c2 0x18720b1c2550e32 0x17bc14f81a9028a))) (q (q (w 0x2fcc21c82ff0336 0xad408a877b02c2 0x3140b182b30576 0x1fac446889b00ee) (w 0x1c0c012813f0f7a 0x1c6432f88ef0bfe 0x11c27e831717de 0x322403082550016)) (q (w 0x7240f0812680c3 0x40c4ca89391432 0x65463e83f706c6 0x182093c255033a) (w 0x1872030cc8901de 0x4fc3de8c33002a 0x95438c8703004a 0x26943d08c86802b)))) (q (q (q (w 0xd2077c39b106a 0xa64077807d80fa 0x45c00587270c36 0x1e9c600800b106a) (w 0x16044d2892c81df 0x4e43ce807d0062 0x2fbc47782990f7a 0x306060828680fb)) (q (w 0xa6c06080450f65 0x2fc0e382b51672 0x1f418185e91712 0x197c27e867d0942) (w 0x2fbc2ff83170e3e 0x1d62022c71913b6 0x226c619816f06a2 0x2c3de87eb1106))) (q (q (w 0x6600c84c480fb 0x2c342bf847f0a8e 0xa1c01b8acd118a 0x2fc2f4871913b6) (w 0x2e2415a871f0606 0x1eda060c3170cbe 0xa6c12980c103ee 0x71c15a8b390312)) (q (w 0xc0c2f48b89017e 0x13f41dd804500fa 0x3bc030800b0b5a 0x17fc18b871f0cbe) (w 0x2162022c04717de 0x213a03ec89b12da 0x56c23f85470032 0x1c644ed8a730afe)))))))) (q (q (q (q (q (w 0xad438f80bf0bd2 0x197c5c4828701fe 0x1d2200cc303062e 0x214c02f80530072) (w 0xa1c07f8019110e 0xa6c0c4871913b6 0xad459c8253053a 0x17a40e38bef0bfe)) (q (w 0x1c7c05f865f1712 0x1eaa00cc303062e 0x643db805392c2 0xc5c35e84fd00fa) (w 0x11c00585ad008a 0x6664480ef00c2 0x100a022cc890356 0x6540b3847d0906))) (q (q (w 0x1a3c18b86bd0882 0x314c0ce87270d4e 0x1c644ed8c4f01d2 0x2ec557407d832a) (w 0x21744ca890c8183 0x2c627807d02ce 0x3224022801900c2 0x37200cc9f50017)) (q (w 0x16c3d34045824e 0x216409b87bc80b7 0x12bc5c94061827e 0x5402d407d8016) (w 0x12bc03e808909fa 0x22402280190016 0x3224257800b00fa 0x32240ac87a6808b)))) (q (q (q (w 0x1e2c07982ec80fb 0x1eac04b81390c3a 0x272044c0470032 0x6e20f801b025e) (w 0x25e3de80c11119 0x2ce43d9891f06bd 0x2fc15c82b5026e 0x25c18185e91712)) (q (w 0x6c01a8b930942 0xc5c38f865f09fa 0x1c644ed8bef0bfe 0x5f400c807d0112) (w 0x11c0058c890532 0x98c3bd401b808a 0x279c5b6409d8bd2 0x197c3de877b0576))) (q (q (w 0xa6c5c540c1862e 0x3fc07d81450072 0xad4143805f1672 0x1d743b7875b0572) (w 0x1d41818b890ee2 0x13f400d809d0182 0xc5c32f85430b5a 0x1c644ed8bef0bfe)) (q (w 0x5f400c807d0112 0x114023800b1912 0x3e401381d08037 0x1ef44ad87ae8073) (w 0x6400d8039004e 0x6e023800b1912 0x2f408580010c19 0x1bac3af803d016a))))) (q (q (w 0x2722000cbef0bfe 0xe664481ef0cf6 0x128426084d91769 0x32240b380730072) (w 0x313c1ad871913b6 0x6c0ca8c530b56 0x11c00580451912 0x322409e400b8032)) (q (w 0x6614c800b00c6 0xbf40df81850439 0x2c7c530836105fe 0x1c0c0128bef0ca2) (w 0xdc2550e32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14955579670786459701862723332285382684),(1,1761313),(2,8117553798961654112403),(3,69823362217048873356296358),(4,75264487753119371585069080),(5,129208052826167),(6,16644522015),(7,9335174030109896728654),(9,1062182780209906294825939099673),(10,5111707018198229673814347408138272),(12,9150666053675605483552),(13,4243210536554540228640),(14,119309226369078),(15,4036603680928788265304912132200573380002644002),(16,1058472920454709362),(17,41376886865294350178043729655256842271),(18,203417369485362),(19,981897980946939935),(20,136354945515551),(21,41875712499087597534570497652312776734),(22,76171477274726773384159287),(23,15704342561),(24,14698537099),(25,16175169681),(26,14362787926),(29,1382809556954843590091062144868479267229663263),(30,1414163272303001611),(31,188588702612368905185677804622401246348244473321087002),(32,8523328107235927916575),(33,65289926773522866186215450),(36,1121515066619011186),(37,114363102011531),(38,76170370253855136965451798),(39,563012082002780192),(40,986336149297684502),(41,12987435656283764817950),(45,72845381528096175938813984),(46,284383559821217172344920345452291851139774541633863707),(48,41874860434827015183231494411369504800),(49,1117021915707818015),(50,9334980345082570604575),(51,4036603680928788265304912242890043921801691168),(52,63229100089351),(53,16174932113),(54,136904701427881),(55,5111783787106088913473426736726048),(56,338961285193281095766812555645094738526239),(58,562982392705581081),(59,927843785537486879),(60,1040444776102756383),(61,75263971181234360897831026),(63,318540519436469501580852173003409827553307),(64,4103507276490631332923736871337207408441442336),(66,13356005718149585920045),(67,139096341544992),(69,51509917566327511716459643920892116998),(70,38884584341005147117950902971840847895),(71,76473265746556739791331473),(72,69823509791004757741273119),(73,1139547605325471858),(74,19109822904841900322993826641530314778),(75,76170812849632461084811319),(76,1080984320984899696),(77,500948815763033822100907027720424246231072),(79,1139547610694672498),(80,539806541374907995384617287712),(81,8338860649461973041266),(83,1058470171944501402),(84,3457004807909685036328169793717562286308327455),(85,871585958838962477530587021344),(86,1058472920723611850),(87,616563963405992304086214656138),(92,8670956116773551128592),(95,208915598712892),(96,76168156491464247265910816),(97,810745250310135841),(98,1441214006856851488),(99,623994323392626722030972960799),(100,1139543212647456824),(101,936845490255011985),(102,8043298377925415657494),(103,1139532216457740321),(104,1139539913777733747),(105,927789354141868054),(106,3209999211993493667871),(107,138554169499683),(108,1135033564565127200),(109,463918595676823579),(110,102265185058849),(111,34760380900121621876555808),(112,544758907212647124888466907281),(113,1121528813869211697),(114,76171182054774999538417696),(115,37783138171013764282368032),(116,1612415116274950179),(117,4243016879569996300310),(118,66196621674212228617781302),(120,986407080079597715),(122,1080977170870042654),(123,2535590913186438310470075401248802),(124,139104395567159),(126,136905372786833),(128,9298140900128331350048),(130,916150893558925516147774087266),(132,66195551506313385737445399),(134,47521726409786392713951341594420592646),(135,41377089726531611257882184406868049950),(136,62128581443601),(138,777461105199692869254003482673),(139,981886981737234464),(140,93695994163116321102151711),(142,76473745587089785239273586),(143,8338914711901907599446),(144,111834973357766817956511794),(145,61481906586361469475084013708197158942),(146,421969577030705656456758333513648002187274),(147,5111749120251037375838562650873889),(148,66499000662538279307149450),(149,6490987632594705109214010131570720),(150,1139547609687883890),(153,247614305093061500953086279690),(154,891425031574052344718489354278),(156,265742616732360733),(157,1135009372893020214),(158,9150666024536668110878),(160,15772000427),(161,442401),(162,14351832620417824284678),(163,15503515783),(165,1625818158386462726),(166,1450155),(167,76170960229920369300398112),(168,5131994377749018893908951772061841),(169,129207784562861),(170,1121525515335049330),(174,8523328109434951163927),(175,15975646010559141511190),(177,2332739565541992721744220328820767),(180,136904701657257),(181,127008761372807),(183,2292159891054180968264889194987537),(184,62870636635070971071570060),(185,139103993348269),(186,129207784562827),(187,130306826485875),(188,127558852821161),(191,810745250310135838),(192,127008761307271),(193,80273610948643),(197,129758144454795),(198,91819019944070),(199,94018043199622),(200,1139543212648358057),(201,124804368777350),(202,704545),(203,16175030479),(204,14905419600110310195234),(206,138549069316129),(207,14351814606019314769930),(208,5801393134317497750423480742182943),(209,916146661986501892092209881143),(210,9297870648418910011422),(214,1324114368224616454),(215,1139547602573566013),(216,1040418382992457758),(217,76472158986940063462932512),(218,927828392240480286),(219,12482723870),(220,65894353213230434427863071),(225,53199119357155449502834823),(228,68726725247035),(230,1612345298024603689),(232,9335174030106943537182),(236,2535598340524442599377111708090400),(246,623987672086680748717123051550),(249,86871888322590),(253,76170370127768642862186526),(259,108211921663782136115421222),(262,8855148803292720791582),(264,15503909071),(265,16616546745664767841152858179516841990),(269,4868357717036552249655011769237536),(275,76171477040524195503800350),(279,450647957179610338971116322833),(282,921139219441970303187357696050),(286,1058472920723611680),(291,12214255646),(304,1139547611097399374),(307,517972787932479526),(311,927789355685380127),(317,282267860447734166629275320337),(318,1823976541990764550),(323,18136064266755552825303066),(326,1841990940500246534),(327,986336150841196575),(328,1139547609688113266),(341,7890565455356656166736593024065546),(343,14698127499),(352,52174227224088951577941800193437548550),(357,111829918476942290041921591),(359,4868357695575536308212293714706464),(362,1121530463741853912),(380,11585037196439035723821),(386,20771621603098540048358049804645171234),(388,8855491084563197567006),(393,20605326094566922687566959117091610658),(395,413),(404,13355924648407215857675),(414,94906506713487256041439262),(422,1769933346462318598),(424,15772278929),(432,11437499272096421175334),(436,563012083009683516),(441,1035945575932575878),(445,96722920717973624549802014),(449,15089945614031377539106),(451,12765628834200420605963),(452,1486237360290619402),(464,8707845090874372104222),(473,32040223802813787805122570),(481,14942272545964605792262),(484,1040451924875935951),(488,34760528474056617353469978),(517,120410684416114),(518,226506979270688),(527,8338914727845095194738),(541,8121024567),(547,1058470171944599667),(553,247611886318976968973818789919),(554,1121528813870399654),(557,2877885748975572746246),(565,1058472916629209118),(579,3394561215127013769238),(584,37782621630646255477915682),(591,136905372336297),(596,10551929453568162258970),(597,129208120270962),(598,15705358563),(599,15436898419),(600,15705333875),(607,136350046027809),(625,4746653355892999837050313785360439),(628,16980541628),(629,34155844162788021537882144),(637,199018785882147),(652,15772434602),(658,9335173996571838972018),(670,132505111232685),(677,1179681),(683,1139547610761887925),(702,1630431714076123171),(703,20771621605576233810990787261303758882),(709,767579045237236939775961128998),(719,139104933027954),(720,136905640812658),(725,10604380193),(729,1139547609352282265),(732,309515236398254119927551426594),(735,7674638256168789745799),(737,792375319070627035314632597536),(742,2535598340524442599377111775199264),(756,68723436552224),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(764,33801217365467661710479232388333880489371964375074),(767,3547451),(775,3318043),(782,17594266632214),(783,14499591230488700059682),(784,111829881547431942942285874),(785,127008090284239),(787,1139547607540146290),(789,416),(794,139104932561010),(808,3547447),(810,3416379),(811,139104932561077),(814,711649014735487009),(820,3547457),(823,68722698223645),(824,13892198475),(828,3285353),(830,129207784661199),(834,12212194965348715659298),(839,3514703),(842,1035908187906162790),(851,3514711),(856,10551947470165694996502),(858,86441553801713007995387935),(860,30225285546889652440727562),(861,1080944184179867760),(866,3514715),(870,1053922586415644778),(874,15906504911),(882,3416427),(885,30790016974870),(891,1657393389933256721),(893,1058466873409716339),(897,3449203),(904,3948067152569081397327),(908,420),(909,1540278906819895327),(915,428),(916,1139531116610969715),(918,139104597410001),(921,921139219441970303187357958226),(927,9335174030110165246160),(931,58830449360938),(933,75264524642054433703157792),(944,120410080518298),(960,277328793864097631546246447120),(986,7505070978810781734718419558088734),(988,70730646661362233630933022),(994,819735405792378934),(996,837749804301860922),(1012,63779392733266),(1014,1135006073687965820),(1016,990912325082046578),(1018,563013732679901244),(1025,563012081130143773),(1042,1441182120080048145),(1060,14698537105),(1070,131951999451169),(1075,16174686353),(1087,9187564043223227007144),(1108,1504264403250921542),(1115,13893189777),(1122,8486484160886587252763),(1126,8121122872),(1127,1044962121035858055),(1130,9187527987483609186358),(1136,8121024568),(1142,1695942),(1143,3547423),(1145,563012083009585200),(1149,136905372598441),(1151,1139539913039593587),(1154,96723363565939879458504734),(1157,139102986346675),(1158,7584055375),(1160,1139543212648366288),(1163,517946946456313882),(1173,14430101639),(1174,1134987379708313724),(1176,8388870173),(1178,139102919450778),(1179,481935743771099215),(1180,68723436568618),(1191,1121530462063755417),(1193,1139547610090455154),(1197,8389353504),(1201,9335174021863693795442),(1205,1139531664151781490),(1209,8633787858466026315806),(1210,103371201177208933120139334),(1212,409860003831472150),(1217,120410080493651),(1218,118211392708743),(1226,1135026963468754974),(1231,745501),(1235,129207784136843),(1240,1558357077675171922),(1242,187),(1244,139102919475402),(1245,1540340481685938263),(1248,837768498281513018),(1249,139104060407989),(1251,13355960682153647882282),(1252,810742502202261534),(1258,86446092128594904578514970),(1261,3449191),(1266,120410416431258),(1274,16175161551),(1275,136905372786864),(1276,16175136944),(1277,819742001720664094),(1298,13356005721448725102666),(1300,1135026962529230864),(1301,1695815),(1305,183),(1310,120960977551507),(1312,1139544860908757149),(1315,139103993348303),(1316,1657386792527913033),(1318,1116992773749678110),(1321,12765664862997775466522),(1322,9335137963375833579550),(1326,14698545359),(1327,16174686381),(1328,3758489632),(1329,1450151),(1331,11437373169657520209951),(1336,16174686377),(1337,563012079787958289),(1343,139104597278893),(1370,8634112154473641828406),(1373,1139547609687761010),(1381,76472675437228434505547921),(1382,8855419042361449373723),(1383,1139539913106366621),(1386,15089999657227509891106),(1388,124806650757288),(1398,517946396431958042),(1409,655392),(1423,4026990624),(1427,8043618185727237677083),(1430,136903694680181),(1442,8855148803290573307934),(1447,63228026216470),(1450,981868287690743863),(1455,1139547610493157490),(1457,8634112156672665083962),(1466,1819518574713471015),(1467,981903480452595827),(1468,4612231017211802509372),(1476,1441220604195176480),(1497,15906595026),(1499,129207784677578),(1501,8043744285425212391538),(1503,32989040082969),(1506,139104597450972),(1515,16175136989),(1518,1139539913106604205),(1522,132506923524266),(1523,1121530463808970936),(1526,1441220604195110944),(1527,432),(1529,4026925088),(1533,206716307046455),(1539,1121530463137374361),(1540,1139514620849135674),(1544,111829881506892948957519927),(1547,1139547611097522384),(1556,10604445729),(1561,9298140900131283918875),(1570,579393721486876025016562384936),(1574,10604478497),(1575,113260301500449),(1577,126454441230369),(1580,203417369329699),(1598,119857371365409),(1599,128653464518689),(1603,753696),(1604,159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd3430f82ff0079 0x16342c581ad0c5a 0x194405e80b509ce 0x1bac47088cd0caa) (w 0xe612a862b17de 0x27ec00c81950976 0x1e9c3db82990f76 0x2c03187b10f3e)) (q (w 0x3240d240199912 0x18c14c87bb13f6 0x6664480190016 0x11aa022c1130ec1) (w 0x6400580631912 0x11e52380648033 0xa6401a80bb0199 0x1edc52381b480bf))) (q (q (w 0x2f740574047808e 0x62c4e18129000a 0x2c2998475072a 0x1602388ff0032) (w 0x18e00582110121 0x17a039c47b1481 0x6a02fc00500c6 0x12ec2d9875b0576)) (q (w 0x6c15d800880c7 0x12ec279806d06ce 0xe9c56781f28013 0x2b6429a81410a2e) (w 0x263d780630012 0x169418f85330bb9 0x1b64dd806c80c7 0xc841d089b10a2d)))) (q (q (q (w 0x1b456c85350282 0x1a9c362833d00c6 0xfdc38387050bfe 0x95400480350346) (w 0x1402f87a70f5e 0xa6400c800b008e 0x21fc2d2872c800b 0x3e429681911222)) (q (w 0x2c00c800509de 0x59c4e440059912 0x5a40b98c4d00c6 0x1400580191912) (w 0x11e00188fe8013 0x2b6429a8141011d 0x68c38286a700da 0x18c061804718fa))) (q (q (w 0x322406e85ab189a 0x140ca800b0032 0x169403940058012 0x11e13787a68013) (w 0x28f44d3816b031d 0x146422380a7176e 0x260a02fc00b072a 0x954576857501e6)) (q (w 0x1e9a031c7190e06 0x374023406d80ee 0x1427e8060808f 0x1c0c0238255004a) (w 0x143c03140478e32 0x1b2030c4a103c2 0xe54056406381ba 0x1143c340738016))))) (q (q (q (q (w 0x20d4411806d1006 0xc0028061105e 0x32246268046808b 0x11401a86fb08ee) (w 0x17c14c851700e6 0x32240364045872a 0x1c64381857504aa 0x2ecc00183c907de)) (q (w 0x2c0228177075e 0x27da022c05f0942 0x640228be5029a 0x322406e40458016) (w 0x5627e8014808f 0x17e644800501ca 0x31f2030cc8900c5 0x1ce0ca81270346))) (q (q (w 0x57424380590785 0xc3c64481990f4e 0xad415c86690686 0xf8c08882330d92) (w 0x209c3a184670156 0x1f1c414882f106a 0x1400a40598016 0x1141a88059002b)) (q (w 0xd442a58c89000a 0x1c64381807280b3 0x18464480050016 0x16022805900be) (w 0x166644806313ea 0x5602c80450029 0x52022c4670e95 0x3f42d540159912)))) (q (q (q (w 0x1400a80599912 0x1ea002c0190016 0x5d4051802102a6 0x12ac33e81550302) (w 0x2c0028019002b 0x1427e81b100f2 0x6c200ccc890016 0x2c00284fd02ce)) (q (w 0x4f2002cc890032 0x26e2005c299001a 0x22dc3a14019871e 0x20d451286f706fe) (w 0x20bc3e484070032 0xc5c3798b63105a 0xc4002862b0dca 0x101c27140219256))) (q (q (w 0x1b3202fc00507de 0x1a5435d81830136 0xc5c379865f125a 0x1ce21c80f080c3) (w 0x17a40e480810ee1 0x314060851f00ea 0xc5c379865f029e 0x1c643818255004a)) (q (w 0x18404c807301ae 0x954012805f0032 0x1c64381892b0042 0x86018800b000a) (w 0x14840af82b50d71 0xdfc3a3850303c2 0x12a4079803713ca 0x20bc3d380c50176)))))) (q (q (q (q (q (w 0x197c4148b63105a 0x1b945f788ef062e 0x8401a80050c56 0x8439440378532) (w 0xdfc0f189c680bf 0x5c1b982130116 0x2ec254811901fe 0x1b945f7865111de)) (q (w 0x9414c80350c56 0x1ce38c870304aa 0x16440428a490b71 0x1ee43de8309009e) (w 0x1cc03dc7b312e6 0x26406b814f018a 0xc5c379865f00c2 0x94018862b0dca))) (q (q (w 0x1f638c870304aa 0x84c25180850469 0x3fc04582b50e12 0x2ec2548a67028a) (w 0x1b945f7865111de 0x1c0c12a80250c56 0x31403d80818e32 0xc5c379865f01ae)) (q (w 0x954012862b0dca 0x1ee0a787190e06 0xb3c49c85c30101 0x1f7c443889b0f6e) (w 0xc5c32f814f00f6 0x22612a8bef0ca2 0x17c044801100f9 0xa640108035006e)))) (q (q (q (w 0x8600585ad000a 0x8401bc07701e9 0x1d9415d80128043 0x4e41487c70872) (w 0xfd458f831314c1 0x15c43f4829b049a 0xb541a9858704ce 0x1c0c393801316ee)) (q (w 0x20ac41487c70e32 0x20bc002882d16c6 0x1c6a009c5c9104e 0xa64009803507ee) (w 0x4e41387270d4e 0x20d408086711449 0x20b441787a70026 0x1431586e516c6))) (q (q (w 0xf42009c0210016 0x1f6c0b1886f0206 0x1c643818255004a 0x40c21c8b5480bf) (w 0x161c04a8b1f05aa 0x16b425185710076 0x1c643818255004a 0xc5c32f80c50b92)) (q (w 0x2c405b845a80fb 0x23143588aed02de 0x2fbc477807d10da 0x1c643818255004a) (w 0xc5c32f80c500be 0x1124576407d800a 0x61c62c84fb0fa6 0x197c062805f00fa))))) (q (q (q (q (w 0x1b9438c8703062e 0x245a02fc0050c56 0xb3c5668067066a 0x1b943ef8887111e) (w 0x1c0c12a80250c56 0x17a03ec0050e32 0x16b42e4807d0776 0x614040886e80bf)) (q (w 0xd408c86b5002e 0xa6403e80c500be 0x194447783170cbe 0x17242d6800517de) (w 0x13ac15d875a80bf 0x1ed401a810f0872 0x17c3db87af0f3e 0x94010800b0532))) (q (q (w 0x1c64381801304aa 0x1fc619405f800a 0x1406b8299007e 0x4403d403f81b2) (w 0x31401f803500e6 0xa640a780c701ae 0x16b400283170cbe 0x17c00980210016)) (q (w 0x440fd87b68023 0x46010801300be 0x84008802701e9 0x49407f80ea8023) (w 0x194405d8119030a 0x4e12a819517de 0xc0c182833b0001 0x164400987b70f3e)))) (q (q (q (w 0x18ac3728589010a 0xfec01285711822 0x1c6438184a30aea 0x482010c19504aa) (w 0x31f4010819d019e 0x128c12a81311822 0x31fc6298047189a 0x1c643818011032a)) (q (w 0xd2008cc89000a 0xc0c1bd40218152 0x5c045403f8f7a 0x46405d84a901fe) (w 0x44108806c802f 0x1ca4413405f9912 0x1e9c03680bb169e 0x17c6448299006a))) (q (q (w 0x1eac20687b680bf 0x4418b821100ee 0x1ca406f87ae80db 0x1c0c12a80250776) (w 0x14c14c80350e32 0x1b401a80170f6e 0x23bc18b86bd0532 0x17c25d8bef0ca2)) (q (w 0x1eda029cc890022 0x12fc526879f0072 0x4425d82990052 0x11c12a8025032a) (w 0xa638c870300a6 0xa643948a2b12e9 0x1c9c35381950006 0x46c32e403980a6))))))) (q (q (q (q (q (q (w 0x27240bf8acb0386 0x33c004815102ce 0x31342d5815718fa 0x4cc45440099852) (w 0x2d45298417020e 0x2d3c2be8381126e 0x217400483f70596 0xbc0148c4f02d2)) (q (w 0x1a3c0ca80110962 0x18ac37287270d8a 0x14c0238255004a 0xe400287190e06) (w 0x10403140099912 0xa600887a70532 0x1edc02788491329 0xd400b87bd007e))) (q (q (w 0x197c14c80370422 0x2fbc32888ef062e 0x4401484bb0012 0x2de401640119912) (w 0xc0c002802f10ba 0x24008819d008e 0x422081ec8053 0x1644182833b14ce)) (q (w 0x2fbc32881950fea 0x4c438c8703004a 0x24e40c38303189a 0x16b442e8255033a) (w 0x24002802f0052 0x266448011008e 0x6da008cc8910b9 0xa2c32b4029801a)))) (q (q (q (w 0xa64016c953023a 0x30240dc40378012 0x253c6038635126a 0x2c7c5df82b30eca) (w 0x275201cc59f0532 0xacc3b280f3129e 0xa6458f8bbf0072 0xe62cf8bef11de)) (q (w 0x1e401c82fb09d1 0xa401b84ad0b3e 0xe60db8009000a 0x321c24883df1605) (w 0x1f1c01485ad0b9a 0xc5c32f80c51052 0x20bc01c88350012 0xa60238005105a))) (q (q (w 0x1ecc3dd84db0875 0x1eda01cc00d1912 0xe4006803f9912 0x2e644800a8073) (w 0x11ec2ed83a9116d 0x17e466858700a7 0xebc4e480c302e1 0x29fc2ed896b00aa)) (q (w 0x313c486846302ae 0x2934466858700be 0x31342d58c29097e 0x2c0048c890532) (w 0x156006803f001a 0xdc25682990081 0x10e4311405f800a 0x12b402f807880c7))))) (q (q (q (q (w 0x1b602a8005006e 0x1ce10681af1689 0x1df44cf88490f5d 0x6d4644859f00a6) (w 0x240368c8900e6 0x17c3db406d80aa 0x1b464487b700f2 0x1540028037095a)) (q (w 0xc8418f800680bf 0x1e5af86270996 0xb44292847b1575 0x30a40298c07000e) (w 0x17c0018c4d0b56 0x12b4004859f1912 0x1e0028055006e 0x16aa01bcc890f79))) (q (q (w 0xbc64481ed1092 0xa4003800d0016 0x14e0058011000a 0xe40298c890055) (w 0x2c00680070052 0x12c07080608017 0x118c1f4898502f6 0x21dc0b780431452)) (q (w 0xa6420f84391866 0x1fac25680090016 0x4e43ce889b1106 0x1c01481490182) (w 0x1440d0402b800a 0xa6401580350176 0xae0038bef11de 0x216420f80970069)))) (q (q (q (w 0xa6401580270073 0x1425680070012 0xd64262402b8292 0x31142a388850352) (w 0x76423683b30582 0x35c027822d0afe 0x1c644ed8bef0bfe 0x1c7c18180bf0bd2)) (q (w 0x197c5c482b9056a 0xa3c08f4043862e 0xa1c07f8043159a 0xa6401583031712) (w 0x2c2d680290012 0x1c18b865f095a 0x1c01b402b800a 0xa6c103404b8056))) (q (q (w 0xf42a386d1110a 0x10c2bf838303b2 0x276c5f785ff01ae 0xc0c05f85e90e32) (w 0x197c5c482b50e3e 0x16b4025803f062e 0x2401480070016 0x39a015c02b000a)) (q (w 0x1e2021c03506b6 0xac14c80418082 0x2c0a01bc007006e 0x16b406b857f0a92) (w 0xc5c38f80bf0bd2 0xa3c566404b8606 0xa41818b1f050e 0xa640318035007e)))))) (q (q (q (q (q (w 0x2c7c15a804b0eea 0x24005802b0606 0x1c014803700ea 0x1e401f4051800a) (w 0x2c7c15a804b00a2 0x2c00280070012 0xa401b83030056 0xde644819c8057)) (q (w 0xcec2bf824b0001 0xda424a846711e6 0x5b40b380d70a3e 0xc5c38f8303017e) (w 0xbc01b8011032a 0x24014800b0b5a 0x1e0158005000e 0xa6452680870f75))) (q (q (w 0x1582004cc89001a 0x219c47084d907da 0x322452687bb0b56 0x1c00682990012) (w 0xa6402087a68013 0x118c39f400b9912 0x3c5818c8707a6 0x2400381b30776)) (q (w 0xa64256802d1912 0x460058009000a 0xa658180e314c1 0x742015c0830215) (w 0x19c0b140379912 0xd8400d8185034e 0x18ac3728bef0ca2 0x1c643818255004a)))) (q (q (q (w 0xbfc21c80208037 0x1942298bf3001e 0xa643ed81150ee6 0x2fbc2ff865111de) (w 0x1c643818255004a 0x6c15c82bb056a 0x16b400880f914aa 0x1c2a185c90012)) (q (w 0xbe42fc4021800a 0x17fc251803b007f 0x95401289db17de 0xee15c87190e06) (w 0x19421c83bb001d 0xa643b88017006a 0xaec5f7865111de 0x4407c8a550036))) (q (q (w 0x150c2e480090b5a 0x19e409a400f800e 0xec11a81850e16 0xae4010800f0946) (w 0x150c52a801b056a 0x276c2d680f90b92 0x2400387190e06 0xfa007c01104aa)) (q (w 0x2fbc2ff84a3003e 0x9431586e513b6 0xae438c870304aa 0xb4644800e8023) (w 0x240028299095a 0x2c0c1e98c16801f 0x3e0048007001e 0x21fc5eb85390aad))))) (q (q (q (q (w 0x3e400284b102f2 0x5e003800909de 0xda00fc047001d 0x194400f825514ce) (w 0x3e4007819517de 0x314a010c0070012 0xb9464481870022 0x7c12a8021066e)) (q (w 0x1c2a18bef0bfe 0xbc00485ad0b92 0x258a00fc00f000a 0x254c08e890b08ea) (w 0x1414c84ad003e 0xe00780030012 0x2f5c5e2400f802e 0x13bc00780178b3e))) (q (q (w 0xe00380090006 0x1c0c0068c890245 0x2600280030e32 0x9f40cf82570dd5) (w 0x17bc37081350352 0xc2c1878ad50332 0x276c18b865f0682 0x8ac337400f8e32)) (q (w 0xfec034810d024a 0x253c01a86210176 0xa642b885750b0e 0x1c0c5f7865111de) (w 0x52a00fc0570e32 0x95c14d813500d2 0xacc15d8765003e 0x1d0c4128057001e)))) (q (q (q (w 0x150c3d3805b00d6 0x1c644ed83170cbe 0x1f1c00380090b5a 0x145b1882d1052) (w 0x322400188351056 0x2e2400d87bc801f 0x223200dc3170cbe 0x15d2008c7eb0022)) (q (w 0x25cc4ad89310056 0x1e0430782ab0f66 0x61c0ff81990bde 0x17a449c8917007a) (w 0xad415c80110606 0x23bc2a1814f0036 0x942d68bef0bfe 0x322438c870304aa))) (q (q (w 0x140018007001e 0x3e02380098012 0x245c5ba860f0215 0xc0c009800104ce) (w 0xfec074832906b6 0x2142b88575189e 0x128c310813100d6 0x6746298c4d0b56)) (q (w 0xbc0ca80071912 0x1c6438189db0012 0x14001862b0dca 0x45a000c00f04aa) (w 0xa645338035083e 0x45f78651095a 0x260018835000a 0x209413d80b10be1)))))))) (q (q (q (q (q (q (w 0xa9a007c3170cbe 0x1e0403581a7011a 0xc3c004800f0e86 0xa641a08a610616) (w 0xc5c32f80010a86 0x1f1c0028bef0ca2 0xc41a882b1052 0x297c29e4009800e)) (q (w 0x297405d804c801f 0x462d0894f006a 0xf9c47d800f1382 0xaec3b280030532) (w 0x1c00080090566 0x36c01a4009801a 0x1c4411861d083e 0xa640068009011a))) (q (q (w 0x400284ad000e 0x89a004c1b71056 0x4e0018299001a 0xf9c024800f0fd9) (w 0x127c20f843900e2 0x298406a8229006a 0x400284ad0532 0x6e00180070012)) (q (w 0x23ec00780110fd9 0x1c001829907ce 0xe4038400f8002 0x30400d82b3001e) (w 0x1425680030532 0x2400380130002 0xf9c36a855e801f 0x42406980348023)))) (q (q (q (w 0xa640088027083e 0x8a40008007095a 0xc0c14380f30bd2 0x1418b865f1712) (w 0x1eaa007c00f0012 0x1ebc008841f0086 0x1ec42f4895b0452 0xa6400787bd0f66)) (q (w 0x140018001095a 0x2664480070012 0x2ecc157840b0cb9 0x55c1f680330b7e) (w 0x16ac4338c29189a 0x1c441e980ca801f 0x219c627800f18fa 0x31342d58c5300d6))) (q (q (w 0x3224017819502ae 0x240028001000e 0x2fec26c89f88003 0x241411483170e26) (w 0x3414c8a4d0f76 0xc00383170cbe 0xa400340099912 0x2007c0090002)) (q (w 0x298c4fb400b8016 0x1c00284b108aa 0x1fb2002c0090002 0x8a452f8a710bd2) (w 0xacc5f385a113ee 0x24001800b001e 0x1640028001000e 0x600480070002))))) (q (q (q (q (w 0x1152001c147119d 0x11dc3f88193031a 0xe27780030062 0x340008a330f49) (w 0x119c02740059912 0x202440c881f1022 0x19f406880078002 0x62004ca33095e)) (q (w 0x1ca4018892b01da 0xa34387400b8002 0x2cc23283870e66 0x1c643818c8707ee) (w 0x414218400f92f2 0x25e4052800f006a 0x1724005881100d2 0x743e188090b5a))) (q (q (w 0x1c9c3628ab5102e 0x1438c8703102a 0x2e00087a50012 0xc0c02e81cd0129) (w 0x2c40f80070276 0x206440987c30f4a 0xc5c38f8ab5102e 0x276c0008809102a)) (q (w 0x18ac37287190e06 0x265198c890012 0x24016809f0959 0x29cc05c400b800a) (w 0x1e9440c8809000e 0x86c000800b103e 0x207c00480050b5a 0x322451980010016)))) (q (q (q (w 0x4ac07b87f4800f 0x207c18185e9009e 0x205c18b865f0e52 0x206440987c3047a) (w 0x188c050801d0c46 0xeec0008809003a 0x28cc00384bb000a 0x24d404987c48013)) (q (w 0x2e01888ed06d6 0xc7c5dd8c070879 0x4b41488abb0f0a 0x2044643846308d2) (w 0x167c00082110016 0x2e00280070012 0x16b4005821b103d 0x140038009002a))) (q (q (w 0x50a002ca330002 0x50c00240078002 0x264fa80058002 0x1a12005c00d048d) (w 0x1424172838904a2 0x2cb42b8400f810a 0x71c081800f05c2 0x2fb4181822f0566)) (q (w 0x4ec2ff87030dca 0x18ac02b865f103e 0xc5c1308bef0e32 0x1f0c404801d156a) (w 0x3400088171026 0x8bc0cb8b26801f 0x1d04007802d103e 0x141dd800d00d6)))))) (q (q (q (w 0x425688171012 0x2600082470012 0x2c00e826100dd 0x440480050776) (w 0x235400b800b8012 0x1e9400684bb0a86 0x3e00480050002 0x204423880030f09)) (q (w 0x3c40f80450e96 0x2c0048809000a 0x322400087a5001a 0xe00081431466) (w 0xc00080770f49 0x1e401140059466 0x43d2800d004e 0x32240028a330006))) (w 0x9b5000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h32 h44 h48 h55 h59 h61 h95 h97 h102 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u114 := (R u102 (R u98 Z1740 98) 102)
  have u38 := (R u102 Z1905 102)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4030 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),Z2088,Z3341⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),(R u63 (R u48 Z2385 48) 63),Z3661⟩,⟨Z633,(R u32 Z1503 32),Z2719,Z3835⟩,⟨(R (R Z828 u96 96) u112 112),Z1866,(R (R Z2961 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u95 Z1157 95),(R (R Z2193 u44 44) u59 59),Z3489⟩,⟨⟨(R (R Z509 u66 66) u106 106),Z4167,(R (R Z509 u66 66) u106 106),(R (R Z509 u66 66) u106 106)⟩,(R Z1362 u31 31),Z2488,Z3718⟩,⟨Z659,Z1546,Z2757,Z3874⟩,⟨(R u82 Z910 82),Z1898,Z2995,Z3962⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4095,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1224,Z2276,Z3559⟩,⟨Z539,Z1404,(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨Z720,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2801 u114 114),Z3901⟩,⟨(R u18 Z972 18),(R u7 Z1965 7),(R (R Z3119 u123 123) u128 128),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u23 23),Z4119,(R (R u7 Z323 7) u23 23),(R (R u7 Z323 7) u23 23)⟩,Z1265,(R (R Z2328 u111 111) u125 125),Z3615⟩,⟨Z595,Z1464,Z2655,Z3800⟩,⟨(R u48 Z784 48),Z1768,(R (R Z2910 u119 119) u128 128),(R Z3922 u23 23)⟩,⟨Z1023,(R u48 Z2029 48),(R (R Z3227 u125 125) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2106,Z3437⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),(R u63 Z2394 63),Z3670⟩,⟨Z639,Z1510,(R (R Z2726 u55 55) u61 61),Z3842⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1874 u38 38),Z2966,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2200,Z3496⟩,⟨Z517,(R (R Z1367 u31 31) u59 59),Z2513,Z3724⟩,⟨Z665,(R u127 (R u95 Z1594 95) 127),(R Z2778 u38 38),Z3880⟩,⟨Z937,(R u102 (R u98 Z1937 98) 102),(R (R Z3016 u106 106) u114 114),Z3967⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4103,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2294,Z3572⟩,⟨Z545,(R u32 Z1413 32),Z2623,Z3764⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),Z2875,Z3907⟩,⟨(R u18 Z982 18),(R (R Z2006 u71 71) u111 111),Z3177,Z3986⟩⟩,⟨⟨⟨Z398,Z4123,Z398,Z398⟩,Z1277,(R u48 Z2333 48),Z3619⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),Z2670,Z3810⟩,⟨(R u48 Z790 48),Z1790,Z2921,Z3928⟩,⟨(R Z1046 u23 23),(R u102 Z2041 102),Z3318,Z4014⟩⟩⟩,⟨⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u82 Z1108 82),(R (R Z2115 u97 97) u106 106),Z3456⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),(R u63 Z2401 63),Z3688⟩,⟨Z646,(R u32 Z1516 32),(R (R Z2747 u119 119) u125 125),Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u102 Z1881 102),Z2972,Z3953⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4062,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u32 Z1200 32),(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨Z524,(R Z1391 u123 123),(R (R Z2539 u97 97) u114 114),Z3739⟩,⟨Z671,(R u127 (R u95 Z1599 95) 127),Z2783,Z3884⟩,⟨Z952,(R u102 (R u98 Z1944 98) 102),(R (R (R Z3092 u44 44) u59 59) u64 64),Z3973⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4109,(R u102 Z282 102),(R u102 Z282 102)⟩,Z1242,(R Z2302 u61 61),Z3579⟩,⟨Z556,Z1436,(R (R Z2642 u119 119) u123 123),Z3774⟩,⟨(R Z747 u31 31),(R (R u34 (R Z1729 u2 2) 34) u38 38),(R (R Z2883 u55 55) u64 64),Z3913⟩,⟨(R u82 Z998 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3199 u61 61) u64 64),Z3996⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4129,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1285,(R u48 Z2345 48),Z3635⟩,⟨Z617,(R u95 Z1484 95),Z2680,Z3823⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z1795 u97 97) u100 100),(R (R Z2934 u59 59) u61 61),Z3934⟩,⟨Z1059,Z2065,Z3324,(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1119 82),(R u34 Z2135 34),Z3463⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,Z1341,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3703⟩,⟨Z652,Z1534,(R Z2751 u125 125),Z3863⟩,⟨(R u18 (R Z900 u2 2) 18),(R u102 Z1888 102),Z2989,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4081,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1212,Z2259,Z3525⟩,⟨Z530,(R u32 Z1399 32),(R u34 (R u18 Z2561 18) 34),Z3749⟩,⟨Z703,(R u32 Z1620 32),(R u102 Z2793 102),Z3897⟩,⟨Z964,(R u102 Z1955 102),Z3111,Z3978⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4113,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1254,(R Z2324 u111 111),Z3596⟩,⟨Z568,Z1447,Z2647,Z3793⟩,⟨Z778,Z1756,(R (R Z2906 u119 119) u128 128),Z3917⟩,⟨(R u82 Z1008 82),(R u48 Z2019 48),Z3222,Z4006⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1290 18),Z2365,Z3642⟩,⟨Z628,(R Z1498 u125 125),(R (R Z2697 u100 100) u114 114),Z3830⟩,⟨Z808,(R u34 Z1811 34),Z2947,Z3938⟩,⟨Z1070,Z2077,Z3333,(R Z4024 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4031 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),Z2089,Z3384⟩,⟨⟨(R u1 Z424 1),Z4151,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1305 18),(R u63 (R u48 Z2388 48) 63),Z3663⟩,⟨Z634,(R u32 Z1504 32),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨Z830,Z1867,(R Z2962 u123 123),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4053,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u95 Z1160 95),(R (R Z2195 u44 44) u59 59),Z3491⟩,⟨(R (R Z510 u66 66) u106 106),(R (R Z1363 u31 31) u59 59),Z2499,Z3719⟩,⟨Z660,(R Z1547 u96 96),Z2762,Z3875⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1904 u97 97),Z2998,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4097,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1227,Z2281,Z3560⟩,⟨Z542,(R u32 Z1406 32),(R (R Z2616 u55 55) u59 59),Z3761⟩,⟨Z721,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2859,Z3902⟩,⟨(R u18 Z973 18),(R u7 Z1971 7),(R (R Z3120 u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨Z353,Z4120,Z353,Z353⟩,Z1268,Z2329,Z3616⟩,⟨Z599,(R Z1468 u31 31),Z2656,Z3801⟩,⟨(R u32 Z785 32),Z1769,(R Z2911 u128 128),Z3923⟩,⟨Z1032,(R u48 Z2031 48),(R Z3229 u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),Z2109,Z3445⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),(R u63 Z2396 63),Z3680⟩,⟨Z640,(R u32 Z1513 32),Z2733,Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1875 u38 38),Z2968,Z3949⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4059,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u32 Z1196 32),Z2205,Z3498⟩,⟨Z518,Z1369,Z2525,Z3733⟩,⟨Z667,(R u127 (R u95 Z1595 95) 127),(R Z2779 u38 38),Z3881⟩,⟨(R Z938 u23 23),(R u102 (R u98 Z1938 98) 102),(R (R Z3017 u106 106) u114 114),Z3969⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4104,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1236,(R Z2297 u61 61),Z3574⟩,⟨Z547,Z1424,Z2624,Z3765⟩,⟨Z725,(R u34 (R u1 Z1668 1) 34),Z2878,Z3908⟩,⟨(R u18 Z983 18),(R (R Z2007 u71 71) u119 119),Z3194,Z3993⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4125,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1280,Z2339,Z3620⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),Z2671,Z3813⟩,⟨(R u32 Z791 32),Z1791,Z2922,Z3929⟩,⟨Z1053,Z2047,Z3319,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3458⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),(R u63 Z2402 63),Z3691⟩,⟨Z648,Z1525,(R (R Z2748 u119 119) u125 125),Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u102 Z1882 102),Z2977,Z3955⟩⟩,⟨⟨⟨Z194,Z4063,Z194,Z194⟩,(R u32 Z1202 32),(R Z2220 u123 123),Z3517⟩,⟨Z525,Z1394,(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨Z694,(R (R u95 Z1600 95) u96 96),(R u102 Z2787 102),Z3885⟩,⟨Z953,(R u102 (R u98 Z1948 98) 102),(R (R Z3093 u59 59) u64 64),Z3975⟩⟩,⟨⟨⟨Z287,Z4110,Z287,Z287⟩,Z1247,Z2307,Z3589⟩,⟨Z559,Z1440,(R Z2644 u123 123),Z3787⟩,⟨(R u95 Z753 95),Z1746,(R (R Z2884 u55 55) u64 64),Z3914⟩,⟨(R u82 Z999 82),Z2011,(R (R Z3200 u61 61) u64 64),Z3997⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4130,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1286,(R Z2354 u38 38),Z3637⟩,⟨Z618,(R u95 Z1485 95),Z2682,Z3826⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z1796 u97 97) u100 100),(R (R Z2935 u59 59) u61 61),Z3935⟩,⟨Z1063,Z2067,Z3325,(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),Z2170,Z3465⟩,⟨⟨Z469,Z4164,Z469,Z469⟩,Z1343,(R (R u48 Z2459 48) u64 64),Z3704⟩,⟨Z653,Z1535,(R (R Z2752 u119 119) u125 125),Z3866⟩,⟨(R u82 Z903 82),Z1892,Z2990,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4083,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1214,(R (R (R Z2270 u100 100) u106 106) u112 112),Z3546⟩,⟨Z531,(R u32 Z1400 32),Z2594,Z3756⟩,⟨Z705,(R u32 Z1623 32),Z2794,Z3898⟩,⟨Z967,Z1958,Z3112,Z3979⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4114,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1256,(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨(R Z588 u44 44),Z1452,Z2652,Z3794⟩,⟨(R u32 Z780 32),Z1763,(R (R Z2907 u119 119) u128 128),Z3919⟩,⟨(R u82 Z1009 82),(R u48 Z2020 48),(R (R Z3224 u125 125) u128 128),Z4007⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),(R u102 Z2375 102),Z3644⟩,⟨Z630,Z1500,(R (R Z2699 u100 100) u114 114),Z3831⟩,⟨Z814,(R u34 Z1812 34),Z2948,Z3939⟩,⟨Z1074,Z2080,Z3335,(R Z4026 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2102,Z3385⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),(R u63 (R u48 Z2390 48) 63),Z3665⟩,⟨Z637,Z1507,(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,(R (R Z2964 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u95 Z1166 95),(R Z2196 u59 59),Z3493⟩,⟨Z512,(R (R Z1364 u31 31) u59 59),Z2511,Z3721⟩,⟨Z663,(R Z1548 u96 96),Z2768,Z3876⟩,⟨Z917,(R u102 (R u98 Z1932 98) 102),Z3004,Z3964⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4099,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1229 u96 96),Z2283,Z3561⟩,⟨Z543,(R u32 Z1407 32),(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨Z722,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2871,Z3904⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),(R Z3121 u123 123),Z3984⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4121,(R u7 Z361 7),(R u7 Z361 7)⟩,Z1271,(R u48 Z2330 48),Z3617⟩,⟨Z600,(R (R Z1469 u31 31) u61 61),Z2664,Z3803⟩,⟨(R u48 Z786 48),Z1770,Z2912,Z3924⟩,⟨Z1043,(R Z2034 u38 38),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),(R (R Z2112 u97 97) u106 106),Z3446⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),(R u63 Z2398 63),Z3684⟩,⟨Z643,(R u32 Z1514 32),Z2736,Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1877 u38 38),Z2969,Z3950⟩⟩,⟨⟨⟨Z172,Z4060,Z172,Z172⟩,(R u32 Z1197 32),Z2211,Z3500⟩,⟨Z519,Z1370,(R (R Z2537 u97 97) u114 114),Z3735⟩,⟨Z668,(R u127 (R u95 Z1597 95) 127),Z2781,Z3882⟩,⟨(R Z940 u23 23),(R u102 (R u98 Z1942 98) 102),Z3071,Z3970⟩⟩,⟨⟨⟨Z275,Z4106,Z275,Z275⟩,Z1239,(R Z2299 u61 61),Z3575⟩,⟨Z548,Z1429,Z2630,Z3769⟩,⟨(R u7 Z729 7),(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),Z3910⟩,⟨(R u18 Z985 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3196,Z3994⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4127,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1282,(R u48 Z2341 48),Z3632⟩,⟨Z614,(R u95 Z1475 95),Z2673,Z3816⟩,⟨(R u48 (R u32 Z793 32) 48),Z1792,Z2932,Z3930⟩,⟨Z1057,(R u102 Z2053 102),Z3321,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3460⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),(R u48 Z2450 48),Z3692⟩,⟨Z650,Z1532,(R Z2749 u119 119),Z3860⟩,⟨(R u18 Z890 18),(R u102 Z1886 102),Z2978,Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4064,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1205 u23 23),(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z528,(R u32 Z1395 32),(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨Z695,(R u32 Z1617 32),Z2788,Z3886⟩,⟨Z962,(R u102 (R u98 Z1949 98) 102),(R (R (R Z3094 u44 44) u59 59) u64 64),Z3976⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4111,(R u102 Z288 102),(R u102 Z288 102)⟩,Z1248,Z2320,Z3591⟩,⟨Z564,(R Z1441 u96 96),(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R (R Z772 u71 71) u111 111),Z1751,Z2898,Z3915⟩,⟨(R u82 Z1000 82),(R u48 Z2016 48),(R (R Z3201 u61 61) u64 64),Z3998⟩⟩,⟨⟨⟨Z405,Z4131,Z405,Z405⟩,Z1287,(R u102 Z2363 102),Z3639⟩,⟨Z621,(R u95 Z1487 95),Z2691,Z3827⟩,⟨Z804,(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z3936⟩,⟨Z1065,Z2070,Z3327,(R Z4022 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),Z2185,Z3467⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,Z1344,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3706⟩,⟨Z654,Z1536,Z2753,Z3868⟩,⟨(R u82 Z906 82),Z1893,Z2991,Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1215,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3547⟩,⟨Z532,(R u32 Z1401 32),Z2597,Z3758⟩,⟨Z718,(R u32 (R Z1627 u31 31) 32),(R u102 Z2795 102),Z3899⟩,⟨Z970,Z1959,Z3113,Z3980⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4116,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1259,(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨(R Z590 u44 44),Z1453,Z2653,Z3797⟩,⟨(R u48 Z781 48),Z1764,(R Z2908 u119 119),Z3920⟩,⟨(R u82 Z1011 82),Z2021,(R (R Z3225 u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),(R (R Z2378 u106 106) u112 112),Z3651⟩,⟨Z631,(R u32 Z1501 32),Z2700,Z3832⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1824 u44 44),(R (R Z2959 u123 123) u125 125),Z3940⟩,⟨Z1076,Z2083,Z3337,(R Z4028 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4033 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1088 18),Z2103,Z3424⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1311,(R u63 (R u48 Z2392 48) 63),Z3668⟩,⟨Z638,Z1509,(R (R Z2724 u55 55) u61 61),Z3841⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,Z2965,Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1178 u71 71) u119 119),Z2198,Z3495⟩,⟨Z513,(R (R Z1366 u31 31) u59 59),Z2512,Z3722⟩,⟨Z664,(R u127 (R u95 Z1592 95) 127),(R Z2776 u38 38),Z3878⟩,⟨Z926,(R u102 (R u98 Z1936 98) 102),(R (R Z3015 u106 106) u114 114),Z3965⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4101,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1230 u96 96),Z2285,Z3564⟩,⟨Z544,(R u32 Z1412 32),(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),Z2872,Z3906⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨Z391,Z4122,Z391,Z391⟩,Z1274,(R u48 Z2332 48),Z3618⟩,⟨Z606,(R (R Z1470 u31 31) u61 61),Z2665,Z3806⟩,⟨(R u48 (R u32 Z787 32) 48),Z1789,Z2920,Z3926⟩,⟨(R Z1044 u23 23),(R u102 Z2040 102),Z3317,Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4039,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1107 82),(R (R Z2114 u97 97) u106 106),Z3447⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),(R u63 Z2399 63),Z3686⟩,⟨Z645,(R u32 Z1515 32),Z2745,Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),(R u102 Z1880 102),Z2971,Z3951⟩⟩,⟨⟨⟨Z184,Z4061,Z184,Z184⟩,(R u32 Z1199 32),(R (R Z2217 u111 111) u123 123),Z3503⟩,⟨Z522,(R u95 Z1372 95),(R (R Z2538 u97 97) u114 114),Z3737⟩,⟨Z670,(R u127 (R u95 Z1598 95) 127),(R u102 Z2782 102),Z3883⟩,⟨Z950,(R u102 (R u98 Z1943 98) 102),Z3086,Z3971⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4108,(R u102 Z277 102),(R u102 Z277 102)⟩,Z1241,(R Z2300 u61 61),Z3578⟩,⟨Z551,Z1430,(R (R Z2641 u119 119) u123 123),Z3773⟩,⟨(R u7 Z735 7),(R u34 Z1720 34),(R (R Z2881 u55 55) u64 64),Z3912⟩,⟨(R u82 Z997 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z3995⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4128,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1283,(R u48 Z2342 48),Z3633⟩,⟨Z616,Z1478,Z2678,Z3817⟩,⟨(R u48 Z795 48),(R (R Z1794 u97 97) u100 100),(R (R Z2933 u59 59) u61 61),Z3932⟩,⟨Z1058,Z2064,Z3323,(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1115 82),(R u34 Z2134 34),Z3462⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1332 82),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3697⟩,⟨Z651,Z1533,(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨(R u18 Z891 18),(R u102 Z1887 102),Z2981,Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4079,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1211,(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨Z529,Z1398,(R u34 (R u18 Z2560 18) 34),Z3746⟩,⟨Z702,(R u32 Z1618 32),(R u102 Z2789 102),Z3896⟩,⟨Z963,(R u102 (R u98 Z1950 98) 102),(R (R (R Z3096 u44 44) u59 59) u64 64),Z3977⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4112,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1251,(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z565,(R Z1442 u96 96),(R (R Z2646 u119 119) u123 123),Z3791⟩,⟨Z777,Z1752,Z2901,Z3916⟩,⟨(R u82 Z1007 82),Z2017,Z3220,Z4005⟩⟩,⟨⟨⟨Z406,Z4132,Z406,Z406⟩,Z1288,(R u102 Z2364 102),Z3641⟩,⟨Z622,Z1490,(R (R Z2696 u100 100) u114 114),Z3829⟩,⟨Z805,(R u34 Z1802 34),Z2946,Z3937⟩,⟨Z1069,Z2076,Z3328,(R Z4023 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1126,(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨⟨Z497,Z4166,Z497,Z497⟩,Z1349,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3716⟩,⟨Z657,Z1545,Z2755,Z3873⟩,⟨(R u82 Z907 82),Z1894,Z2992,Z3961⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4093,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1218,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3553⟩,⟨Z536,Z1403,Z2598,Z3759⟩,⟨Z719,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u102 Z2799 102),(R Z3900 u23 23)⟩,⟨(R u18 Z971 18),(R u7 Z1962 7),(R (R Z3118 u123 123) u128 128),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4118,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1260,(R Z2327 u125 125),Z3614⟩,⟨Z593,Z1455,Z2654,Z3799⟩,⟨(R u32 Z783 32),Z1765,(R (R Z2909 u119 119) u128 128),Z3921⟩,⟨(R u82 Z1012 82),(R u48 Z2028 48),(R (R Z3226 u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),(R u48 Z2384 48),Z3654⟩,⟨Z632,(R u32 Z1502 32),Z2706,Z3833⟩,⟨(R (R Z827 u96 96) u112 112),Z1852,(R (R Z2960 u123 123) u125 125),Z3941⟩,⟨(R u18 Z1077 18),Z2086,Z3339,(R Z4029 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

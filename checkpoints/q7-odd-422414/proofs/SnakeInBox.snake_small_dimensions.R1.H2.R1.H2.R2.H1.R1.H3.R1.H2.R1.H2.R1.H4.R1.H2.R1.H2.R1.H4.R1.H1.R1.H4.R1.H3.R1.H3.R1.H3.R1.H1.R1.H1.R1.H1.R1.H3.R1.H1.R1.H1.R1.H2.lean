import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131955220676686) (lf 141838208024582) (lf 141838208024582)) (lf 129204361715851) (lf 8855446076609772716176) (lf 1121530463204868280)) (node (lf 96216999387271) (lf 102266662445202) (lf 136904298930377) (lf 3457327)) (node (lf 118208171532423) (lf 68723570745373) (lf 194620672491619) (lf 3457387)) (node (lf 88521357598865) (lf 15772246155) (lf 1135039063399416012) (lf 131951596797976))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 14295916693) (lf 139104060407996)) (node (lf 114909770817679) (lf 34638441930803) (lf 68725718556701) (lf 3522875)) (node (lf 7969822190145161560200) (lf 1679561) (lf 1908841) (lf 3473779)) (node (lf 30239724216359) (lf 44535523139599) (lf 132506990739632) (lf 1294366))) (node (node (lf 1138699) (lf 792729753094504590) (lf 119311441748167) (lf 3293443)) (node (lf 15944596496403) (lf 66524279136297) (lf 139103053717661) (lf 3457359)) (node (lf 837756402579685514) (lf 118211393151111) (lf 59930565173291) (lf 3416479)) (node (lf 1035923583082487942) (lf 113813011087502) (lf 68727597867061) (lf 128654538260526))) (node (node (lf 1171471) (lf 132503030833297) (lf 53332287332377) (lf 3473695)) (node (lf 47830836371475) (lf 11584834534455804051498) (lf 106390194929471084095537184) (lf 3514795)) (node (lf 87971601760398) (lf 14027399305) (lf 68726792478797) (lf 113259361976336)) (node (lf 15637881001) (lf 123709085573321) (lf 2039929) (lf 128655343566906)))) (node (node (node (node (lf 9799024774) (lf 126458199326806) (lf 9799024774) (lf 9799024774)) (lf 1053944578930204810) (lf 5839151123) (lf 68727329235005)) (node (lf 113811198713999) (lf 7852204085) (lf 9150593986187843240136) (lf 3359031)) (node (lf 1253401) (lf 139100905971869) (lf 57731273482279) (lf 3244397)) (node (lf 123705863938201) (lf 7315497035) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349391) (lf 16443482325) (lf 210015311609918)) (node (lf 7674638256168252850316) (lf 11437260579116744491030) (lf 16980386013) (lf 3195205)) (node (lf 12550643859) (lf 1630279) (lf 66527500754985) (lf 3277173)) (node (lf 56628540137479) (lf 12322848423588720623686) (lf 7852548179) (lf 126454441230366))) (node (node (lf 1155211) (lf 1450033) (lf 14430134471) (lf 3449251)) (node (lf 99516339658901) (lf 11511025036863824265240) (lf 6510338079) (lf 3359063)) (node (lf 12684894365) (lf 1035945575865442438) (lf 1630362445917274154) (lf 3383707)) (node (lf 3825541159) (lf 53331750412361) (lf 136905641074869) (lf 117659958689846))) (node (node (lf 43431850270727) (lf 1466419) (lf 103972048137830297449857048) (lf 3178789)) (node (lf 47832447049751) (lf 1414164371814629418) (lf 123709890961617) (lf 3342691)) (node (lf 53328528793629) (lf 1663051) (lf 68726792233005) (lf 131951059927056)) (node (lf 58827026571307) (lf 123709085573265) (lf 66528305946681) (lf 1687630)))) (node (node (node (node (lf 4764852231) (lf 126458870415456) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 14430134419) (lf 14020102025498287898684)) (node (lf 96217938911367) (lf 16443154611) (lf 1810635) (lf 3506487)) (node (lf 48932092911641) (lf 4228341807) (lf 1612345848116068390) (lf 3375473)) (node (lf 1008894837821505680) (lf 14027432139) (lf 13577380161132188991536) (lf 117658213859356))) (node (node (lf 92919001325703) (lf 11142112670088899674126) (lf 1761367) (lf 8658034801)) (node (lf 5570224147) (lf 12416639127) (lf 16980353229) (lf 3342661)) (node (lf 1532061) (lf 47834057990151) (lf 136905372803303) (lf 3408249)) (node (lf 100616656707719) (lf 12322848423038629232654) (lf 203416228479026) (lf 138549069316126))) (node (node (lf 13624270987) (lf 62125695688745) (lf 1777753) (lf 3383707)) (node (lf 1237015) (lf 101717107875993) (lf 1843297) (lf 3490135)) (node (lf 10551960966121102950414) (lf 5973352521) (lf 129758144512202) (lf 3506559)) (node (lf 7046897705) (lf 62127843434513) (lf 138554908508340) (lf 131953610063926))) (node (node (lf 25840603750411) (lf 32439284424723) (lf 123709622509769) (lf 3326245)) (node (lf 87421443301511) (lf 103366643826858) (lf 123709823844560) (lf 3457383)) (node (lf 18143888220177) (lf 1486230763086635018) (lf 139104396091627) (lf 86871619387416)) (node (lf 58827026554891) (lf 132505178579089) (lf 13872528070710125199416) (lf 1917034)))) (node (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 6241820693) (lf 139104127525053)) (node (lf 7600770206283894702214) (lf 12685058197) (lf 68725987057749) (lf 3359035)) (node (lf 7969714099905612644488) (lf 4228243487) (lf 128108608413863) (lf 3539313)) (node (lf 1482921) (lf 15906513101) (lf 132507057856689) (lf 136349911810076))) (node (node (lf 756688309946753158) (lf 97318524510351) (lf 12617996333166656897094) (lf 3187075)) (node (lf 1237139) (lf 1515577) (lf 123709890928797) (lf 3342667)) (node (lf 1302667) (lf 127007486189767) (lf 136905372803241) (lf 3187075)) (node (lf 127005338427527) (lf 114363102478534) (lf 8121131061) (lf 113261375242286))) (node (node (lf 24740957921293) (lf 132503030849709) (lf 53332287348761) (lf 3522841)) (node (lf 30238650343447) (lf 1116994424628740264) (lf 53332555800657) (lf 3375457)) (node (lf 10551960982613777367054) (lf 15638012103) (lf 129207784521898) (lf 86871082516496)) (node (lf 15637749927) (lf 62128917192721) (lf 1892567) (lf 113262180548666))) (node (node (lf 43433863667727) (lf 11289668611578937106450) (lf 119311441666201) (lf 3309867)) (node (lf 118207768879239) (lf 33539064438813) (lf 123709555343520) (lf 3342697)) (node (lf 10625756950164884619280) (lf 15772262603) (lf 139104127639725) (lf 113259898847256)) (node (lf 129204361732267) (lf 132506252353681) (lf 16712114393) (lf 117661569302606))))) (node (node (node (node (node (lf 1138823) (lf 136353267253326) (lf 1138823) (lf 1138823)) (lf 837765199746654346) (lf 1728595) (lf 2072701)) (node (lf 113809185431687) (lf 1482805) (lf 123709622395033) (lf 3506479)) (node (lf 118209782210711) (lf 139100906021045) (lf 1884387) (lf 3506539)) (node (lf 123705863954585) (lf 1053955576194228362) (lf 1080994218401956012) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 14832836821) (lf 1056863)) (node (lf 114910844690577) (lf 11437260579666835947558) (lf 68725718491165) (lf 3350935)) (node (lf 10671595667) (lf 1745097) (lf 66528037642343) (lf 3539315)) (node (lf 56628540153895) (lf 44535523106831) (lf 132506990543024) (lf 113260301500446))) (node (node (lf 2885804043) (lf 96768768688270) (lf 14564384979) (lf 3326211)) (node (lf 10182981059645284720658) (lf 66524279136281) (lf 139103053652125) (lf 3490127)) (node (lf 51131384602653) (lf 127007486173319) (lf 59930564976683) (lf 3441021)) (node (lf 1035927981128999046) (lf 1712209) (lf 13724936103172250435636) (lf 102266795671606))) (node (node (lf 17043571204107) (lf 132503030800529) (lf 66526963769417) (lf 3490079)) (node (lf 47832446984211) (lf 1414164371881812018) (lf 106390194929471084095471648) (lf 3539297)) (node (lf 1318945) (lf 15638143177) (lf 68726792478765) (lf 123154966773776)) (node (lf 8560118009301034123400) (lf 132505178595529) (lf 70926621122649) (lf 131953878499386)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 1522263958689046546) (lf 14020102025498824900700)) (node (lf 96217938911371) (lf 12416622771) (lf 9150562459341049888920) (lf 3408183)) (node (lf 13745439023113) (lf 139100905906333) (lf 57731273252903) (lf 3309933)) (node (lf 123705863938193) (lf 6241787981) (lf 62129722695729) (lf 102265050841116))) (node (node (node (lf 40133852274697) (lf 138554572243056) (lf 40133852274697) (lf 40133852274697)) (lf 26941189316623) (lf 14832803989) (lf 8658067577)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 15101304989) (lf 3227973)) (node (lf 1286291) (lf 47834058006599) (lf 66528037642313) (lf 3342709)) (node (lf 10847144907794660253702) (lf 12322785372643846045710) (lf 203417436569682) (lf 128653464518686))) (node (node (lf 13624254603) (lf 26941189365777) (lf 14430134423) (lf 3482023)) (node (lf 117108525703317) (lf 11511308765289616048152) (lf 6376054863) (lf 3408215)) (node (lf 14832345237) (lf 1646665) (lf 1630361895557480490) (lf 3408255)) (node (lf 7046766631) (lf 62127843434569) (lf 139104664330421) (lf 123157516910646))) (node (node (lf 25840603766799) (lf 3691421747) (lf 123709622509781) (lf 3195173)) (node (lf 47832446984199) (lf 12685107379) (lf 123709890961569) (lf 3359079)) (node (lf 18144022437905) (lf 58829174317131) (lf 13429734148749316948012) (lf 136349106503696)) (node (lf 58827831877675) (lf 132505178595473) (lf 70926621024345) (lf 1753174)))) (node (node (node (node (lf 2617434119) (lf 128657893703776) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 117661972979858) (lf 14020088509751603462204)) (node (lf 113810124955783) (lf 12685090997) (lf 1728715) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 4228341791) (lf 1612345298024710182) (lf 3441009)) (node (lf 1008894837687255184) (lf 14832738507) (lf 13577380161132188794928) (lf 123155772080156))) (node (node (lf 110511187370119) (lf 11142112670088899641358) (lf 48934106587159) (lf 8658034785)) (node (lf 5570453523) (lf 12282388647) (lf 14832738461) (lf 3211591)) (node (lf 12550660243) (lf 56630151012359) (lf 132506789404873) (lf 3424633)) (node (lf 127005875314855) (lf 114912858300615) (lf 2007157) (lf 100067235512366))) (node (node (lf 1400971) (lf 62125695688721) (lf 53332287348821) (lf 3244303)) (node (lf 17044108140563) (lf 136901614297241) (lf 53332690051161) (lf 3539287)) (node (lf 10551960982613844549654) (lf 7047159881) (lf 129758144512170) (lf 3539327)) (node (lf 11879653543) (lf 62128917192781) (lf 2040039) (lf 136351656640566))) (node (node (lf 43432789794827) (lf 3959873587) (lf 136904298930391) (lf 3162407)) (node (lf 100615985504407) (lf 1548349) (lf 1013430876934635680) (lf 3506535)) (node (lf 53328528777241) (lf 1486246156249423882) (lf 132507057873101) (lf 100065759117336)) (node (lf 58827831861259) (lf 132506252353737) (lf 13872528070710125068344) (lf 1966192)))) (node (node (node (node (lf 13355786375) (lf 128658296356966) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 14564368595) (lf 139104597410012)) (node (lf 26939175854093) (lf 16443220149) (lf 53332555767837) (lf 3391803)) (node (lf 7969822190145161576596) (lf 630857) (lf 15504007367) (lf 3359091)) (node (lf 1482925) (lf 15906611405) (lf 132507057660081) (lf 95668115193886))) (node (node (lf 900812294115631238) (lf 97318524477583) (lf 12617996333166656897046) (lf 3195139)) (node (lf 14161207443) (lf 31339772813337) (lf 139103322218701) (lf 3359055)) (node (lf 1532063) (lf 113812943986823) (lf 1117020816129196200) (lf 3219847)) (node (lf 127005875298439) (lf 936862535504150670) (lf 8389566549) (lf 117659421818926))) (node (node (lf 95118293082253) (lf 97318524493969) (lf 66526426882121) (lf 3375389)) (node (lf 47830836387863) (lf 1116994424494424216) (lf 53332555800609) (lf 3408225)) (node (lf 10805829783) (lf 13490512009) (lf 1941613) (lf 100065222246416)) (node (lf 12416589993) (lf 123709085573325) (lf 1892535) (lf 117660227125306))) (node (node (lf 81605370723237347941498886) (lf 102816619602099) (lf 136904298930389) (lf 3359023)) (node (lf 100615985488019) (lf 68723570860077) (lf 1013430876934635680) (lf 3359083)) (node (lf 88521357631641) (lf 15772278987) (lf 139104396091597) (lf 117657945423896)) (node (lf 129205167038635) (lf 8855446076609906966728) (lf 16712114361) (lf 123159127523406))))) (node (node (node (node (node (lf 1204359) (lf 138552290541646) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 5839167571) (lf 68727329366109)) (node (lf 96217938927759) (lf 7852171315) (lf 136904298930329) (lf 3522863)) (node (lf 118209782145159) (lf 139100906021037) (lf 1917155) (lf 3539307)) (node (lf 123705863954577) (lf 5436448843) (lf 1135037413930401964) (lf 138548666662936))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 16443449557) (lf 1056831)) (node (lf 7674566190327676371080) (lf 11437260579666835947542) (lf 15101305045) (lf 3547567)) (node (lf 10671595659) (lf 1745101) (lf 62129454243913) (lf 3178869)) (node (lf 30239724199943) (lf 52232104534087) (lf 132506722107568) (lf 117658348077086))) (node (node (lf 5033287691) (lf 96768768655502) (lf 14564384967) (lf 3350935)) (node (lf 86321931657363) (lf 66524279119897) (lf 6510338135) (lf 3539279)) (node (lf 10478020867438799912972) (lf 1035945575865450695) (lf 1630362445917470794) (lf 3539325)) (node (lf 1035927981531652230) (lf 53331750412365) (lf 139104933028053) (lf 1490998))) (node (node (lf 25839664226315) (lf 797232803100295312) (lf 53332287234073) (lf 3522847)) (node (lf 30238650327047) (lf 1414164371881812010) (lf 106390194929471083827036192) (lf 3162467)) (node (lf 18144022470681) (lf 14564270217) (lf 68727060930637) (lf 126453501706256)) (node (lf 1400875) (lf 114912858284177) (lf 66528306077785) (lf 136351925076026)))) (node (node (node (node (lf 1543626759) (lf 136353804124246) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 14430150867) (lf 14020102025498824900668)) (node (lf 113810124955787) (lf 12685058227) (lf 14832787659) (lf 3424567)) (node (lf 31338296188951) (lf 851282596235411612) (lf 1612345848116297798) (lf 3342701)) (node (lf 123705863905425) (lf 7315529805) (lf 70926084153393) (lf 1277980))) (node (node (node (lf 84122371432583) (lf 138555109113976) (lf 84122371432583) (lf 84122371432583)) (lf 25841409253391) (lf 16443416725) (lf 8658067569)) (node (lf 1204243) (lf 12416639155) (lf 16980353237) (lf 3260741)) (node (lf 12550643851) (lf 56630151028807) (lf 66528037642281) (lf 3252619)) (node (lf 100617059377319) (lf 12322848423588720623630) (lf 203417436569650) (lf 131951999451166))) (node (node (lf 1171595) (lf 62125695688749) (lf 14430036119) (lf 3514795)) (node (lf 810733705035423890) (lf 101717107974297) (lf 6376054815) (lf 3424599)) (node (lf 1302559) (lf 5973286983) (lf 130307900137643) (lf 3441023)) (node (lf 3825606697) (lf 62128917192783) (lf 138555110105268) (lf 126456051843126))) (node (node (lf 43432789811215) (lf 3959857203) (lf 136903762043093) (lf 3260709)) (node (lf 87421443301523) (lf 12685107371) (lf 123709890896033) (lf 3408231)) (node (lf 53328528793625) (lf 43435877294091) (lf 13429788191944845393964) (lf 138548129792016)) (node (lf 32438747488267) (lf 132506252353741) (lf 70926620893241) (lf 1835104)))) (node (node (node (node (lf 4765048839) (lf 131956428636256) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 1744981) (lf 139104664527069)) (node (lf 113811198697607) (lf 12416622741) (lf 14765670602) (lf 3211577)) (node (lf 84628054252200188107210760) (lf 4228309039) (lf 15638257891) (lf 3482023)) (node (lf 160532187676712) (lf 15906480331) (lf 13577380161131920359472) (lf 128653330300956))) (node (node (lf 92919001391241) (lf 11142112669538808283150) (lf 48934106488855) (lf 8657969249)) (node (lf 10134659219) (lf 12282290327) (lf 16980353181) (lf 3342663)) (node (lf 1302675) (lf 12027664488512367419398) (lf 132506789404841) (lf 3449251)) (node (lf 100617059360903) (lf 114912858300559) (lf 8389599349) (lf 102266258800686))) (node (node (lf 1663115) (lf 62125695672337) (lf 53332287348809) (lf 3375377)) (node (lf 30238247673875) (lf 136901614280857) (lf 53332690051153) (lf 3211609)) (node (lf 10551960982613844549646) (lf 14027399367) (lf 1062978719843958954) (lf 83572547584016)) (node (lf 12416524455) (lf 62128917192777) (lf 2040023) (lf 138550679928886))) (node (node (lf 43433863536651) (lf 3691405331) (lf 123709622509721) (lf 3211559)) (node (lf 118208171548823) (lf 33539064504349) (lf 123709823844512) (lf 3211625)) (node (lf 53328528777233) (lf 13893214411) (lf 132507057873069) (lf 102264782405656)) (node (lf 10994520702001000833034) (lf 123709085524113) (lf 13872528070709319761976) (lf 2031736)))) (node (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 14832804051) (lf 139104597409980)) (node (lf 82209907429036952849055752) (lf 16443154581) (lf 68725987057741) (lf 3440955)) (node (lf 7969822186296669536392) (lf 696393) (lf 15503777959) (lf 3391859)) (node (lf 12081004712) (lf 15906480269) (lf 132506789224625) (lf 100066161770526))) (node (node (lf 900812294652502150) (lf 792729753094504590) (lf 12617996333166656798742) (lf 3227907)) (node (lf 1466515) (lf 66524279136309) (lf 123709890863261) (lf 3408207)) (node (lf 1532051) (lf 118210990497927) (lf 1117024664621220008) (lf 3375485)) (node (lf 819750800968704134) (lf 114363102478478) (lf 8389566517) (lf 123156980039726))) (node (node (lf 112710479126669) (lf 132503030849705) (lf 66526426882073) (lf 3408159)) (node (lf 47832447000599) (lf 1531963) (lf 53332555735073) (lf 3440993)) (node (lf 10805829775) (lf 14564335817) (lf 68727060930667) (lf 102264245534736)) (node (lf 11879653513) (lf 132505178595533) (lf 1761463) (lf 123157785346106))) (node (node (lf 113809185431691) (lf 102816619585683) (lf 123709622493337) (lf 3408175)) (node (lf 118208171532435) (lf 68723570860061) (lf 1859683) (lf 3391851)) (node (lf 88521357631633) (lf 13893197963) (lf 139104396091565) (lf 123155503644696)) (node (lf 102816082649227) (lf 8265082710607389065360) (lf 16712016089) (lf 126457662455886))))) (node (node (node (node (node (lf 1204363) (lf 123159664394326) (lf 1204363) (lf 1204363)) (lf 1053937981860438154) (lf 5704933395) (lf 68727329366077)) (node (lf 113810124972175) (lf 4094107701) (lf 136903761928345) (lf 3162419)) (node (lf 7896026205551422750854) (lf 139100906021021) (lf 1892455) (lf 3178861)) (node (lf 88521223381137) (lf 6241755211) (lf 1135039063399170220) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 138554169589866) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 14564368533) (lf 778303)) (node (lf 7674638247921714299016) (lf 11437260579666835849238) (lf 15101305037) (lf 3178821)) (node (lf 1302685) (lf 14228750536) (lf 66527500755017) (lf 3195253)) (node (lf 56628540203047) (lf 43435743043599) (lf 1085497268139327664) (lf 123155906297886))) (node (node (lf 5033517067) (lf 96218677297294) (lf 14564384919) (lf 3416479)) (node (lf 117110136283283) (lf 66524279021593) (lf 6510338127) (lf 3277139)) (node (lf 10478164998020239958028) (lf 1035945575462789254) (lf 1630362445917470762) (lf 3359103)) (node (lf 1384489) (lf 62127843434573) (lf 139104933028021) (lf 113261912113206))) (node (node (lf 43431850270731) (lf 1080961228892078224) (lf 66526963769369) (lf 3211553)) (node (lf 47830836371463) (lf 1414163272303001642) (lf 106390194929469984315408416) (lf 3309923)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 68727060930605) (lf 128652524994576)) (node (lf 32438747504683) (lf 132506252353743) (lf 66528306077753) (lf 138550948364346)))) (node (node (node (node (lf 2617368583) (lf 138552827412566) (lf 2617368583) (lf 2617368583)) (lf 3020251149) (lf 14295916691) (lf 14020102025498824769596)) (node (lf 113811198697611) (lf 12148170901) (lf 1810643) (lf 3473719)) (node (lf 48932092846103) (lf 4228341815) (lf 1612345848116297766) (lf 3285391)) (node (lf 725166411895472272) (lf 7315628109) (lf 13577380161132188991568) (lf 113260167282716))) (node (node (lf 92918464454791) (lf 11142112670088899674150) (lf 9003002018649834406036) (lf 8658067553)) (node (lf 3422740499) (lf 12416639143) (lf 14832803997) (lf 3293509)) (node (lf 1286283) (lf 56630687948871) (lf 13282196226605859799080) (lf 3375481)) (node (lf 96218610196615) (lf 12322848423588720590862) (lf 203417436438578) (lf 136350046027806))) (node (node (lf 11476787339) (lf 26941189333009) (lf 972895731106496662) (lf 3547567)) (node (lf 954862087519248530) (lf 136901614297269) (lf 6375989279) (lf 3473751)) (node (lf 18144022421519) (lf 7047028807) (lf 129207851638955) (lf 3473791)) (node (lf 7046832169) (lf 53331750412305) (lf 136355885252788) (lf 128655075131446))) (node (node (lf 43433863553039) (lf 3557187603) (lf 119311441764505) (lf 3309861)) (node (lf 118207768879251) (lf 12550824107) (lf 123709622460577) (lf 3424615)) (node (lf 53328528793617) (lf 58829174300683) (lf 13429788193594314162220) (lf 85772107743256)) (node (lf 58827831894059) (lf 123709085556881) (lf 13872528070710125199448) (lf 1884262)))) (node (node (node (node (lf 9597689991) (lf 136354475212896) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 7852433491) (lf 139104664527037)) (node (lf 113811198828687) (lf 16443187381) (lf 1810525) (lf 3277113)) (node (lf 6789122479188201341064) (lf 4228309023) (lf 15638257831) (lf 3506545)) (node (lf 1417385) (lf 14832771277) (lf 132507057856721) (lf 131951865233436))) (node (node (lf 110511187435657) (lf 97318524510375) (lf 47834326425623) (lf 3162371)) (node (lf 1220755) (lf 828762948696850582) (lf 139103322218709) (lf 3162443)) (node (lf 12550660235) (lf 118211393167559) (lf 136905372803273) (lf 3539321)) (node (lf 127005875364007) (lf 113813078204559) (lf 8121131093) (lf 1425454))) (node (node (lf 13624500363) (lf 97318524526737) (lf 66526963769431) (lf 3178773)) (node (lf 17044108140551) (lf 136901614182553) (lf 53332690051105) (lf 3318163)) (node (lf 86441664369572614550765582) (lf 14564270279) (lf 129758144315562) (lf 85771570872336)) (node (lf 11342766217) (lf 53331750363153) (lf 2039991) (lf 1523770))) (node (node (lf 25840603750407) (lf 3959840787) (lf 136903762043081) (lf 3326247)) (node (lf 100615582834823) (lf 68723570860085) (lf 123709823778976) (lf 3309929)) (node (lf 53328528744465) (lf 129206509478091) (lf 139104127639757) (lf 1245208)) (node (lf 102816082665643) (lf 132505178546321) (lf 16712114409) (lf 2064508)))) (node (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 16443416787) (lf 139104597278908)) (node (lf 97317584773263) (lf 1499191) (lf 68725987057693) (lf 3473723)) (node (lf 7969822190145161576584) (lf 178126521466952) (lf 1044962122311188646) (lf 3424627)) (node (lf 1368103) (lf 1695823) (lf 132506990739664) (lf 102265185058846))) (node (node (lf 900812294652559497) (lf 96768768688294) (lf 12617996332616565440534) (lf 3260675)) (node (lf 1728659) (lf 31339772715033) (lf 139103322218653) (lf 3440975)) (node (lf 1532043) (lf 127008023109831) (lf 1925227) (lf 3391869)) (node (lf 1035927981531660455) (lf 114363102445710) (lf 68727597867093) (lf 126455514972206))) (node (node (lf 918828892453707914) (lf 132503030849681) (lf 66526963769429) (lf 3440927)) (node (lf 30238650327059) (lf 33539064487979) (lf 106390194929471084095537232) (lf 3490145)) (node (lf 10671546511) (lf 15638077641) (lf 62129722712141) (lf 1179664)) (node (lf 15637815465) (lf 114912858316945) (lf 136354878636214) (lf 126456320278586))) (node (node (lf 87420906365063) (lf 100067639189650) (lf 136903762026649) (lf 3440943)) (node (lf 100615985488007) (lf 68723570810909) (lf 7181492323) (lf 3441003)) (node (lf 123705863954589) (lf 129206509461643) (lf 132507057627309) (lf 128653061865496)) (node (lf 129205167055019) (lf 8855378520966094717072) (lf 136905641238745) (lf 128656685744206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20be3af82530f6d 0x20c61e684c70751 0xef2419c35d064d 0x165241ac3c106aa) (w 0x1d243754837905e 0x20e639a867e8dd7 0x20ee4088523102d 0x1cca1efc3df0779)) (q (w 0x1cd4389483d8e6a 0x21062ca883f8e66 0x19ea421c479064d 0x1cd436e48458e92) (w 0x148c2f748478e66 0x19443a386289093 0x21363a4872e9097 0x1d1a427c7490db1))) (q (q (w 0x18a436c88518e92 0x1cba42ac4e510a7 0x148c424850d0dd6 0x215e3a486988dd7) (w 0x192c37848598db2 0x1cba42ec51310b7 0x217e314885190a2 0x1252426c84d0d11)) (q (w 0xe44419486186f6 0x1c42432c3bf10c7 0x21a63a388678e92 0x1992435c8470be5) (w 0x1cb4384486d8c9e 0x21be18f856d0d56 0x8ba438c1ff048d 0x21044244873834e)))) (q (q (q (w 0x211642287109083 0x1d4a43ac7510c51 0x199633286290c9e 0x21de34087150cc1) (w 0x1e7a43cc329077d 0x1eda43dc79b03fe 0xc5c3d0487d8622 0xf02440c7c510ff)) (q (w 0x148c41b486590ca 0x220e0f78230906f 0x582442c3e9077d 0x1ce43434887830a) (w 0x170417b860c8d0f 0x20fc2c848898c56 0x18ac2ae85230bea 0x223643b81549117))) (q (q (w 0x223e3f684a90fed 0x1542448c5710b3d 0x1d0436d48938ae2 0xf9c27c48958e7e) (w 0x226607a8160912f 0x45a44dc6510e79 0x1b8436f489d85a2 0x1b0638a86c0913f)) (q (w 0x1b0a450c3f309f1 0x1a0e34186c38dc2 0x22451c6490d19 0x229e09588a5825e) (w 0x1ac2454c7410d35 0x22ae338831f0c8a 0x12dc456c3e1064d 0x22be27a84f90976))))) (q (q (q (q (w 0x18a2456c4a71159 0xf6c27b474d8e9a 0x120c23e83270976 0x12dc19348b1915e) (w 0x11bc42148b38976 0x22d632586809087 0x22de004808d0ff5 0x1fe445cc08d0011)) (q (w 0x201a45bc8b7098a 0x22de45b84c70996 0x1ef63fd80970f79 0x22ee3f684c50fd5) (w 0x13143fc80970f75 0xf6c19347bb8f7a 0x1faa45ec7e90f7b 0x2245fc7a1099a))) (q (q (w 0x230e09a88c18272 0x197c366c7350d99 0x1b22463c43d118b 0x228c32f46c98e92) (w 0x165432787189193 0x232e18987a08e33 0x18a434087150e9d 0x1a12466c2330d03)) (q (w 0x1b3435f48cf8c9e 0xc9a468c3af087a 0x9cc15448d38962 0x235e36486d891ab) (w 0x198a46cc7410e7d 0xc3c46a464d8c9a 0x1a5439d866a8cc7 0x129419348db832a)))) (q (q (q (w 0x237e463815091bb 0x91a470c6a7063d 0x191433848e3856a 0x1c742d74645832a) (w 0x239636586718c8e 0x239e26684c50f4d 0x23a6046808b0f71 0x1fa2475c1ff047d)) (q (w 0xc543db48b99172 0x1fa43e2809711db 0x4dc099800891df 0x23ce0ff855691e3) (w 0xaa417188a90d15 0x139a47bc27311eb 0x9cc171486b90d6 0x23ee09a800891f3))) (q (q (w 0x1fd247ec7490d75 0x18c43fa48ff8c56 0x240e36086609203 0x18cc3fa4905875e) (w 0x20e434649078fda 0x242646381569073 0x1252485c7350d7d 0x6dc123490d86fa)) (q (w 0x1e8418c87b6921f 0x244e29185109223 0x2dc215814b019d 0x1fac46887e88297) (w 0x201c26487a491a3 0x13243d448e791ce 0x13fc3d549159022 0x246627f8812922f)))))) (q (q (q (q (q (w 0x139a48dc9170992 0x1e9c3c387b1093e 0x8cc43b8156923b 0xd7c29d43198632) (w 0xa0243bc5a30b42 0x1b843a8491f8522 0x248633281568ea3 0x248e1ae83630b49)) (q (w 0x1bea492c3990b0d 0x24a639789278e92 0x163c41fc83f0be9 0x24b61a183be9257) (w 0xbf4497c1ef05c9 0xca4201844e9263 0xbc405e827e9267 0x24de39a871e926b))) (q (q (w 0x1c6a49cc8670df5 0xe642c247498e92 0x169249dc5a50b42 0xc841cc893d8a76) (w 0x113a49fc8770b0a 0x16d43074941881a 0x2516323873f1287 0xa24a3c1db04c9)) (q (w 0x24c00449498682 0x252e3f684c70fd2 0x113a4a6c4c70fd1 0x148c2c7494f9086) (w 0x19443d687110aba 0x16ac193871b07c6 0x113c1e18403081a 0x188c1a080f9077e)))) (q (q (q (w 0x1e7a4a8c8430b6a 0x1c6c2d682730262 0x119c2f9872f0ca2 0xf041ba89510ee2) (w 0x131c3d186230682 0x13242da85dd0f3a 0x239c2ec8915114e 0x1c743a0868a92a7)) (q (w 0x1e7c13985ad0546 0x2543cd81a70262 0x1e8c3138953114e 0x24542ee879d098e) (w 0x132447385b50bb2 0x183c44d871a92a7 0x188c13982fd0b5a 0x226e1a083c08e37))) (q (q (w 0x5cc43549558012 0xefc3b883c308ce 0x1e8c311834112a2 0x127c26485b5098e) (w 0x1c6e24f871a90d7 0x17d24a8c1e106cd 0x24e42a449578e5e 0x19243a149598b26)) (q (w 0x224adc7330c1e 0x24aa4aec10101fa 0x24ae311855d0a46 0x257e05c81011181) (w 0x2364398496182c2 0x23de17e88f68e63 0xa8a4b1c5d51175 0x9cc0f782351072))))) (q (q (q (q (w 0x1ce431b48398c4e 0x654000866912cb 0x7c60f481f112cf 0x1fd22dbc5b70be5) (w 0x119c2f9496392c6 0x25ae09d87d692d3 0x1f5a4b6c5b50f5d 0x1d0438e496f827a)) (q (w 0x25ce04888fa92e3 0x25cc3dc49758116 0x24c47d47b991d2 0x1fba3dcc7b911d3) (w 0x174c40649738bb2 0x25de40788090b6a 0x1bb24bcc5dd0f89 0x1e824bdc71d0e82))) (q (q (w 0x25fe026897d91f6 0x24c3eb871b0f1d 0x1e84263813b024e 0x1c6e3f684c912fe) (w 0x1c6a4bfc4c90f41 0x1faa38dc7f709fe 0x1fb4262871b12e6 0x25ce2da87f68e37)) (q (w 0x25b43d8498192c6 0x1fc44c0871a92db 0x1c6c4bc88ba8e37 0x18e431b80008e37) (w 0x260e1aa83469303 0x261607f80fb0011 0x26024c3c025077d 0x6540a286690182)))) (q (q (q (w 0x92c127809b00ca 0x196313822f046a 0xef204dc5b50b5d 0x152a125c3c11306) (w 0x864104424f89fe 0x26263a0867c9307 0x262e12389830489 0x24aa4c6c2730549)) (q (w 0x1fbc3f987770586 0x17643f889630fee 0x22ec2ee87c51176 0x25241b0803e9257) (w 0x7bc3eb41bf837e 0x113c228892a9293 0x64c24983c307d6 0xd044b083c1077e))) (q (q (w 0x4d409380090202 0x24ae45d871b0272 0xf041ba8493129d 0x4e409a80090682) (w 0x22ec38d892b01ea 0x205c263880281eb 0x201426388189257 0x258e4a687ec929f)) (q (w 0xdd41e040f581ea 0x5cc36e84e6931f 0x1ccc3c38649093e 0x1dc416185f312a6) (w 0xefc1ba83c31086 0x188c22884450782 0x17743ce84c70f46 0x13242ea87af0b6a))))))) (q (q (q (q (q (q (w 0xbcc24f860e89cf 0x1e7c09882f10f0e 0x1324311826904e6 0x69c123879a8e67) (w 0xca4227479b833e 0x1bb4154851301a2 0x1c74323879b0d16 0x1e7431387330b5a)) (q (w 0x17543d785b50bba 0xbf43cf47338992 0x243078787027a 0xd040298497114e) (w 0x152c1b483c1092a 0x1bfc3a1873303ca 0x1e8c2ec89150c46 0x17543d785b5098e))) (q (q (w 0x1dc2399c4e70992 0xdd407c886b0586 0x1e1c1a083c1089e 0x4f4098813f0012) (w 0x1c7c2d682730f3e 0x176448a87330c92 0x17743ce84c70f46 0x13242ea87af0b6a)) (q (w 0x15743d644e789ce 0xc9c37f83e30a8a 0x1c7c1b483750c92 0x10342d583c1077e) (w 0x16d427384030892 0x1e8c3d887ab0f5e 0x246c3f684c70992 0x17542ec80f5122a)))) (q (q (q (w 0x80a07ac71b1176 0x247409888a7012a 0x182c26b84d509a6 0x16d431186d90e7a) (w 0x156c3d885d50f5e 0x15640278551043a 0x140c26387a306f6 0x3d447385d90992)) (q (w 0x13561f1832689a7 0x7426bc0b90011 0x189c13982e889cf 0x21ec0d382348e37) (w 0x194433d86990e36 0x1e74313806109a6 0x15640f289150bba 0x3d41bd85d90a06))) (q (q (w 0x239c26484c70f46 0x193e32786a089a7 0x182c3cf87450e36 0x12540048497027a) (w 0x14c1e084490682 0x16d42ad81e509a6 0x1e743d785510ab2 0x17542ec837b0a06)) (q (w 0x239c3d187b10bba 0x132426380f50c46 0x15442ad861089a7 0x1e44281849f05fa) (w 0xf041a08343101e 0x24aa350c4c50c46 0x175424f82fd1286 0x1a843fc894f0f1e))))) (q (q (q (q (w 0x188c09a81270012 0x134c26284c701ea 0x127c17e860e8d43 0x16d449547338c46) (w 0x253c3c785d50e66 0x1a841bd81270ff2 0x131426380f500a6 0x1a64328873d09a6)) (q (w 0x1cce28185508d43 0x13c3dc474386f6 0x1d1626984c70d42 0x1d0a3c8c37b0aa1) (w 0x69c10187fd043a 0x17643a28227046a 0x79426380f50c4e 0x1a6c323867d05ba))) (q (q (w 0x1d0e350804f00c2 0x8742d684fd0aa1 0x69c1bd820312ee 0x1eec3fc8227046a) (w 0x131426380f50c4e 0x9cc16e81e509a6 0x1c7c34d86470cfa 0x13c030869d0c92)) (q (w 0xb0c4b446a18d42 0x1c6c3a186a08e8b 0x4ec3ed46a183ca 0x226a3a1c4d3098a) (w 0x1f64004837b0126 0x3d409d8053026a 0x1a843a184d3098e 0x2404b889a8d43)))) (q (q (q (w 0x4ec02981350406 0x140c1bd8551043a 0x22ec2ee85d90f8e 0x3d435084c709a6) (w 0x1d0e0d385128d43 0xf040498135116d 0xdec2ac85030a36 0x131426380f50ff2)) (q (w 0x2532269c4d30d42 0x140c2ac879b86f6 0x3d435084d30bb2 0x134e42b873c81eb) (w 0x1562350c09302c1 0x1eee02987b980aa 0x91207ac0f50fd9 0x87410189250b36))) (q (q (w 0xff23e3c5590aa2 0x1f6e2d085a306be 0x1fe602780510ab1 0x1652422c8450465) (w 0x17d2435c3d904a6 0x15c42a9487b8a46 0x1aee43386ba9137 0x91a3cdc79b0fd9)) (q (w 0xa8c174819f03ca 0x219e31386890d32 0x187a45bc0270489 0xb8c2d988e785e6) (w 0x191c397869b0e8a 0x188c344868b0ca2 0x77401f47458c4e 0x2456222802906ca)))))) (q (q (q (q (q (w 0x186a41fc83f0b29 0x5744aa491b8ae2 0x25fc3f6491d826a 0x1fa409c891c924b) (w 0x1e6c3f688bb098e 0x244004491d924a 0x4ec09a82031257 0x15442bc8961009e)) (q (w 0x1fac2ec85030ab2 0x1e6e07a879b123a 0x24762ac80530405 0x1e6e262879b1249) (w 0x140a4a7c5d30a05 0x1e6c3f649538bb6 0x234e25688d28f37 0xcf44614955892a))) (q (q (w 0x25de21285ce92d3 0x1c7241cc1a71071 0xc140ce497f9312 0x264e1a080089323) (w 0x112419b88d31219 0x234a486c37d0782 0x26561e08495066e 0x1a7c38ac7150e01)) (q (w 0x7bc38d854b132f 0x188414d861a9333 0x87411082429337 0x86c10f8242933b) (w 0x90a4cec99d0c42 0x26860e1899f83a6 0x91c0e980230385 0x11244ca49a38486)))) (q (q (q (w 0x14c12349958782 0xc9a4d3c98b134b 0x125425684b112d2 0x26a6224892501ea) (w 0x188430d829b0b9d 0x124419283951357 0x17543cd80f50706 0x4d44c989ad80aa)) (q (w 0x264e49289a900aa 0x192c3da869f11f1 0x8242cd87010486 0x156c11185830a8a) (w 0x109430f861b05e6 0x189c080844f10c6 0x3d4492813b0f36 0x124c4d683bf06ea))) (q (q (w 0x264c1b480550922 0x249402a81350012 0x2bc0f880648f6b 0x17cc15382a30b72) (w 0x196c397867d0d16 0x6fc3288647038e 0xfac37d86fd0eba 0x156c11185830a8a)) (q (w 0x187c30d82c305e6 0x210c43184250eea 0x58c005844f08a2 0x1f944b0800912ba) (w 0x89c0d389990f16 0x1e6c31386230f6a 0x4ec2ec85d50bba 0x3d44928127026a))))) (q (q (q (q (w 0x124c4d683bf06ea 0x264c1b480550922 0x69c12187c080cb 0x160c15182090b36) (w 0x186c16187450446 0x218c212877f0c3e 0x2574139844f1086 0x19441281bf8fc2)) (q (w 0x4ec2ea879b0c4e 0xefc1ba80f5124a 0x124424987ed135a 0x1ed2032c99300aa) (w 0x19440d87df1332 0x4ec1b485d90f36 0x7bc2a44065924a 0x90c32587bf0e02))) (q (q (w 0xb8c104859b0d3e 0xbcc2ad82230b06 0x218c212861f0c36 0x1f7c4ae8273089e) (w 0x17643cd862709fe 0xdd407a89250276 0x124424989ad077e 0x1944c9836900aa)) (q (w 0x20940df881a80cb 0x17543cd862700ca 0x3d4492813b0bb2 0x1fb44d683bf06ea) (w 0x264c02a84910926 0x15244cb82e480cb 0x1ecc34f892e837f 0x166c38082430c96)))) (q (q (q (w 0x88c2c185450412 0x187c30d82f30ab6 0x13fc2278863084a 0x1f3c3e687c312ba) (w 0x26b41ba83bf00ca 0x15409d84910926 0x24943cd80f50c4e 0xda44c985d90bba)) (q (w 0x3d63a086fc80cb 0xf044a641f18d16 0x22ec3f6899300ca 0x1bee20f841280cb) (w 0x223a2c3e3077d 0x18823bfc0f101da 0xb942a482f30ab6 0x1e6e37e869b0c4e))) (q (q (w 0x151438f87350dfd 0x193c170471f8b56 0x1ed6299859e8f67 0x1bf23dfc19f0a3d) (w 0x152c11887c19312 0x156c2a247e58c4e 0x25362ad859e925f 0x18824c4c1351249)) (q (w 0x252c03249978852 0x2344b1494b924a 0x26244a58065124a 0x2496290850c80cb) (w 0x1dda35bc7390d6d 0x24c461494b8306 0x22fc4a581610fd2 0x37406884cb00ca)))))))) (q (q (q (q (q (q (q (w 0x252e313868b054a 0x13e4456c4a51159 0xf9c278496389ea 0x25aa4ccc4a91313) (w 0x1e824a5c94b04e6 0x1fca4a5c94b099a 0x25c3db49a98b4a 0x21ea4d7c8bf135b)) (q (w 0x17543f5487b8c46 0xb0c06e87f51363 0x26ce31382a30552 0x26d624a80bf1181) (w 0x26de45f80271185 0xf841ed88dd1369 0x26dc1e083b90126 0x1fa445f88bb06f6))) (q (q (w 0xee24dcc7eb0996 0x1294253832707c2 0x1fa445f88bb136a 0xf024ddc7eb0996) (w 0x1fa445f89bb0126 0x1fca4ddc7eb0996 0x26dc4dd49bd8b3e 0x164c2ae87f6936f)) (q (w 0x194432387110f36 0x7bc117867b0cfa 0x189c31187b7105e 0x82413382428f37) (w 0x26fe16187f49377 0x26ec4ce88f70fed 0x6d40d787c501ba 0xf0c1f387f30f36)))) (q (q (q (w 0x1fc40cf8627077e 0x1fa41be83691372 0x26dc24880270996 0x1f5c093878d030a) (w 0x60c3bb87eb0276 0x22fc45d802302c2 0x1f5a3cdc8bf1186 0x18340f782f3126a)) (q (w 0x188c2da855d0a92 0x13c44bb861a91ef 0x1bf447b888f0fee 0x19f432886470e7a) (w 0x160c41782330cf6 0x1fd410385a50fe6 0x174c0cb819903a6 0x189c0e281bd0a2e))) (q (q (w 0x1fc426288bb033e 0xdd41be83691372 0x21c049809700c2 0x1e6c1da89af117e) (w 0x26dc3f584cb0fd2 0x1f9412987f2837b 0x74c0ec81ef0b4a 0x1fbc0e087d709fe)) (q (w 0x1fc40de85db0276 0x25c03083691372 0x26dc04983b5135e 0x1fa43cd80870ebe) (w 0x6f645f87eb0996 0x1bbc2a583a50a25 0x19fc32386490dfa 0x13fc0f782350cfa))))) (q (q (q (q (w 0x211441b41c18c4e 0x15742c943a5905e 0x1cd639a86ee8dfb 0x22f23cdc33f0781) (w 0x13c23f2c7e907c2 0xcdc2208327094e 0x10343f283b9081a 0x129c19344418fd2)) (q (w 0x11ac25284f0908b 0x23de2538494917b 0x1e324d7c5dd0379 0x129424a49b785fa) (w 0xc9a4dcc39f0fca 0x26e403249bb8846 0x270604b83bc9373 0xcdc45e88f7064d))) (q (q (w 0x6f44dc80650772 0x258427584949373 0x7c0118027089e 0x131c3d087ed1186) (w 0x6f44dc87e9099e 0x1f9419b83b889d7 0x24c45c49b98fd2 0x11040de48b98fd2)) (q (w 0x123c4da444189d6 0x13ac22084cf0f42 0x16cc30f87f69387 0xb8c2d782f305fa) (w 0x1a2c323869b0e3a 0x1e343bb82731366 0x4ec09381830fae 0x270c00f8961091e)))) (q (q (q (w 0x189c22084cf0f42 0x26bc3e281bd033e 0x110603284eb0806 0x1104121805711f5) (w 0xdd445e832689d7 0x1e8426487ed0b5f 0x7140e181d309d6 0x6f419f83b3066e)) (q (w 0x13ae0138441135e 0x1e820e2c9a10389 0x13ac3f484cf1186 0x4d43d044eb804e) (w 0x1fa400484cf0e3b 0x9c27583b700a2 0x17640de44eb8882 0xfd407e8098917b))) (q (q (w 0x11c41b3844f076a 0x2427581bd00ca 0x75c0ec844100a2 0x10444d788bd0386) (w 0x11040288009037a 0x1fa41da85ae81fb 0x6f426484cf0fda 0x2407e871d0882)) (q (w 0x113a07ec44100a2 0xefc3f2846b0172 0x133c3f687e90822 0x6f447d87a10992) (w 0x75e00480fd09d6 0x75c02b85d90389 0x6f44d780fd0882 0x7160cd826681fb)))))) (q (q (q (q (q (w 0x6f43f2846b1281 0xe7c07e802309d6 0x15042c841d780ca 0xefa264c22f0a1e) (w 0x3f400f84eb03ae 0x21ec29089bc83af 0xe54328872f0bea 0x13bc4d983270d12)) (q (w 0x9cc228846b08e2 0x1ddc3eb844f0586 0x1fbc0c1813b0926 0x17542ec89610fea) (w 0x133c26387a10fda 0x7c01181d70fd2 0x1f1422084eb01fa 0x188c0cf81bd135e))) (q (q (w 0x1bc0e087f081fb 0x1edc1bc87e9034e 0x13bc1228327077e 0x113c48a836508d6) (w 0x17743e280fd0052 0x230c0c185d90fde 0x1944b081850ebe 0x1eda0dec13b0fae)) (q (w 0x79403781c1848e 0x1a6c35f871b0756 0x1a2c34686470c92 0x75e2ee87c501fa) (w 0xbe404e810b0289 0x18e4334819500b2 0xeac03380010c6e 0x1a6c14186470d7a)))) (q (q (q (w 0x195432d871b033a 0x7940fc824904ba 0x219c12382450ca2 0x68c0d380d50f6e) (w 0xe0c0eb89b3054a 0x13c41e1839107fe 0xd0419e84450fd2 0xb0c13981bd0652)) (q (w 0x1e343bb800b0fae 0x230c248813b0ebe 0x6140bf818300aa 0x3f4313896102c6) (w 0x17743e2806506d2 0x17643f785d50fea 0xcdc46e84f080b3 0x19e1ba84450766))) (q (q (w 0x113c1df846b0fc9 0x1e8426787e900ce 0x166249806500b2 0x18843fb855d12b1) (w 0x6644178583061a 0xf9c01f87f3032e 0xefc01483c307c2 0x1edc0f780fd0c46)) (q (w 0x14ea033c7d70fe2 0x2762cf85a303be 0x15242ad855d0fe6 0xb9434f864b0e02) (w 0x6fa06ac62705fa 0x186c30f855b05e6 0x11ec21280d50fee 0xcec1d9832709e2))))) (q (q (q (q (w 0x1edc0f780670686 0xdd43eb87f11316 0x4ec0c2878d06f6 0x1fa402a88c30922) (w 0x132c0b0817f0306 0x19402c87eb117e 0x1661b480fd0c4e 0x19e2358471064d)) (q (w 0xc9a06ac21f0619 0x19c227410b8902 0x75e13987c4837b 0x13c4033815d117d) (w 0xed41ba849109ee 0x230a1d5c06500b2 0x1e8402c84418042 0x13ae1d587e9099e))) (q (q (w 0x14ee1c9848d0379 0x6f41c8815d09ed 0xe943f945418a76 0xc9c3db83f3034e) (w 0xf0c1c880a10122 0x104427884f50012 0x14ec2a08443081a 0x1f143fa87ef09d6)) (q (w 0x1fac2ee85d50bb2 0x131c26587a10fda 0x1441d587e9099e 0x189c311805900c2) (w 0x26d40ae802880b3 0x26e41b084cf0f42 0x19c19384f109ea 0x20e2050c05901fa)))) (q (q (q (w 0x262c16187b700de 0x4e409d87770fae 0x1e843f8815d0306 0xfbc26785510ebe) (w 0x1fbc28187e50732 0x13c427a87c50fea 0x17742ea85d90886 0x1034050840d01fa)) (q (w 0x28602c849500b2 0xf043f2840f1171 0x12541d2c7e90772 0x2843f588bf0996) (w 0x6f2050c06500b2 0x1941cb87e5083a 0x129c03343ab8142 0x1fa41d583b8883b))) (q (q (w 0x123c0de43ab80b2 0xeac26387ed094e 0x1f941dc41bd8142 0x22ec26587e9094a) (w 0x16405081bd0fd6 0x8bc28485468143 0x1c4433e87010b22 0x1a7c32886470c96)) (q (w 0x157417286990d36 0x7bc313862305fa 0xeae2528844837b 0xeaa0dec82f0379) (w 0x132c3d087eb12d2 0x17ca275c0a1099e 0x15062da853b88ba 0x13ac3f484410779))))))) (q (q (q (q (q (q (w 0xeaa220c0a100b2 0x1fa422088bf066e 0x26d219bc0a109d6 0x132c3f483bd0042) (w 0x13c422287eb117e 0xcde0508059066e 0x1fc44d381bd0f6d 0x1f5c07e86030f8e)) (q (w 0x24741338244837b 0x88c18685830332 0x6f43fb861b0c3e 0x107c3f785030fe6) (w 0x1e341ed83e907ce 0x1fa43f288b90686 0x26d409c813b024e 0x2fc3f588bf0996))) (q (q (w 0x16407e84950892 0x237202cc3370142 0xcdc1aa8059072e 0x264c05040598142) (w 0x1fc202cc0591176 0x6f63f780a189fe 0x1c4433f86f10991 0x1a3c32886490c96)) (q (w 0x148c15386890d1a 0x69c31386230586 0xdfc4ae433784a6 0x79403585590f42) (w 0x194433d822f0466 0x1fcc12988370e22 0x188c1f483e70ebe 0x140c03280590c4e)))) (q (q (q (w 0x69c11385d50fea 0x17743e285d90fde 0x257c3d044418786 0x112602c8445899e) (w 0x1104264c37b0771 0x16422684490fd2 0xcdc07c87768883 0x2e43af87f30012)) (q (w 0x124427883e907ce 0x111c03280d106fa 0x1fd42ee87c500b2 0x1fc42ec87ef0baa) (w 0x13b41dc43378882 0x1944b18337092a 0x164223844b089a 0xcdc22287e8866f))) (q (q (w 0x14c4d1433780b2 0x177402c895d0116 0x110619b87b70bb2 0x11161e0808f09cd) (w 0x2409880f9031d 0xfa41da80b9134e 0xdec1be849109e2 0x133c3f48963088a)) (q (w 0xcdc3db84410f42 0x3f4032844d088e 0x22a44a5406580b2 0x7bc3fa82c30e36) (w 0x269c4b187b708f6 0x1ddc1bd87f101fa 0xdf44c287c50efe 0x1f5c02c815f02b6))))) (q (q (q (q (w 0x1fa43f288bf0276 0x19445d87eb0996 0x57c26587e9077e 0x22fc3f588c3004a) (w 0x160a07ec05900ca 0x186c30f83378446 0x125401283a4876b 0x1fac26580fd136a)) (q (w 0x16403288bb117e 0x57c01283ba874b 0xe9425287e51186 0x1fa445f88bb00b2) (w 0x3f403287eb0996 0x1961f087bc80b3 0xee207ec0970781 0x1c64342415f87ce))) (q (q (w 0x44b286a6874b 0xfcc1934441863e 0x111e4558194888b 0x1252224c4250c35) (w 0x18bc3fb444d8836 0x13ae1ec84e489cf 0x187a2d7c6e10e2d 0x36c0a946238952)) (q (w 0x21442f94637899a 0x191e2da86398c52 0x140a324c85309c1 0x88c30d464b8bb2) (w 0x125402a83828ca3 0xa9446481568cab 0x13d40c583fe8cf7 0x19f6192832309e2)))) (q (q (q (w 0x151233fc39b0b09 0x235c27246858aba 0x11f41934689887a 0x14842d2468d8906) (w 0x42e23d810a8d33 0x19fa222c3ed0889 0x19fe2d2859f0442 0x91a189c31302a5)) (q (w 0x1341de469b933e 0x15dc2a8469f80aa 0x58235ec3770d4f 0x16bc36f46f18302) (w 0x1b7e46482a48b5f 0x54a380c3cd0b1d 0xf242724719918e 0x18a43a886d08e37))) (q (q (w 0x1d2c314471d887a 0x1ef624f86488ea3 0x18a439f87410e95 0xc7a3a0c60b0e7f) (w 0x1cf430646b18d62 0x1d1c42784de8e97 0x1b4637086d08e8f 0x1b8607483170e39)) (q (w 0xba438ec64f0ea5 0x1a9434947c78c52 0x18a415287530d27 0x213e06e82c31073) (w 0xee2428c3c30771 0xf9c433c3bd0042 0x22ae0b184f690f7 0xd1a45cc6930551)))))) (q (q (q (q (q (w 0x212245dc3b910ce 0x3a40a9485f90be 0xe6c1cc84f0917b 0x21a64348628917f) (w 0x1562463c5230a19 0x1aac18f48c986d2 0x235e1bc88f68d57 0x21ba357c6af063d)) (q (w 0x211c2f7486f842a 0x144c0e5852e91bb 0x1d1c31448f78a1a 0x1c7638e86288e8f) (w 0xb8a48ac0e90549 0x242c377471d8e3a 0x242e25288608ddf 0x167a418c32f1061))) (q (q (w 0x1b40aa491d8a62 0x1b448281549283 0x21263188848920b 0x13aa375c6310dd5) (w 0xc5c45e44eb8c6a 0x19f625c867c917b 0x19ea47ac30f11e9 0x1314344467b862e)) (q (w 0x241626789048d13 0x2468c05911a1 0x190c00046418c82 0x18ee31d80008c87) (w 0x231ec63d0001 0x19a40ca40018c7e 0x19a633581948c7f 0x652335c66d0329)))) (q (q (q (w 0x1aa418f41958cde 0xc7e356831e8cdb 0x18a2337c7530c51 0x1a9432c46298e9e) (w 0x1a9639c86e48cb3 0x1c9a339c7390ce5 0x1cec31d46a98e76 0x19a639d86688c77)) (q (w 0x18f2336c73b0cd9 0x1cb4355463d8e5a 0x638780008d57 0xc7a335c70f0cd5) (w 0x1b5c320431f8e1e 0x1ab636b86ae8c83 0x190a33bc6a30ced 0x133445e46438d46))) (q (q (w 0x1abe18889308d47 0x1b8236bc631106d 0x65c49e46e1899a 0x1832372c5850442) (w 0x14a422344d389a6 0xdd445d470f8a4e 0x1cb62bd809c8e4f 0x167c2d282210b09)) (q (w 0x1cee0c584f68e73 0x81a3a7c4bd07de 0x19340a94753809e 0x24dc35f483790ea) (w 0x1a419983ae917b 0xc1a383be80d3 0x8742c3405180a2 0x24c62a885590667))))) (q (q (q (q (w 0x17ca49ec01f0011 0x1ab437b494b92b6 0x256632186f88def 0x1c2a4adc9710b55) (w 0x85c2b5870b8d5a 0x257603f81608ad7 0x13fc42489290d09 0x1b446f49298b6a)) (q (w 0xdec1e048df865e 0x1a7c433800892bf 0x19944a049618926 0x258e0b586368ccb) (w 0x58244cc1831131 0x3440b0496581fe 0x159c2b2844692d3 0x264e434858e888f))) (q (q (w 0xed24cfc2930339 0x171430d49a18b8a 0x100c1b484949347 0x24c61bd8930935f) (w 0x1d1a14dc29b0c41 0x13fc2a24747879a 0x26d632186b49367 0x130626084c3064d)) (q (w 0x1122261c6450e19 0x26e64d584498846 0x14b42ca81cd0be1 0x26f62ae860a839b) (w 0x16b24a6c5211299 0xd542cf49c38a02 0xd7c2d049c586b2 0x15ec32a49c78b46)))) (q (q (q (w 0xe1c1d449c98ae2 0x3432149cb8716 0x27361d783a9008a 0x6724e7c0bb0011) (w 0x15424e8c5790612 0x22924e9c57306f2 0xdca208c4950822 0x27561d783a9008a)) (q (w 0x163c2ca838f10dd 0xe1c2a2486f8a46 0x225427049d7871e 0x16d44de49d98c1e) (w 0x276e01a81e2937b 0x27761ae83631121 0x235c4efc0bf0825 0x111427b48d7864a))) (q (q (w 0x15962b2858e93c3 0x278e4f0846b09e9 0x279619085330e71 0x33a4f3c9df0ca9) (w 0x2d608f8121016a 0x12be25984af064d 0x15442ac839b0665 0x214e42984e28667)) (q (w 0x1ade4ea86b711c1 0xbf427188950c21 0x15ec30d4895893e 0x1024070843e93ab) (w 0x27ae29b832693d3 0x11b623b846d064d 0x11fe243847f064d 0xe5e21183971065))))))))) (q (q (q (q (q (q (q (q (w 0x672419c5730b3d 0x277c24a49ed83b6 0x1a9e1bc86a693bf 0x27be2bc83050c41) (w 0x27c62e383030c3d 0x27ce0b680db0d11 0x27d63a689370b55 0x9924fbc035023d)) (q (w 0x111441949f98432 0x27ee13085a69067 0x12524fec0d902a5 0x18724ffc39b072a) (w 0xc944ef4a018afa 0x277a501c9310666 0xd5c45d4a058836 0x106c4304a078772))) (q (q (w 0x282e1ba89de9413 0x1432506c21d0405 0x170a507c32909fe 0x28462d585b1050a) (w 0x284e214841f10c1 0x282a4d0c9a1064d 0x268c1934a15864a 0xdec50149a391a6)) (q (w 0xc9c2bb89aa9407 0x28262118a088aef 0x258643080bf12c1 0xcd2423c84709c1) (w 0x143c33680150d66 0x14a40d1850e802b 0x285e07481568d67 0xf7a50cc3931375)))) (q (q (q (w 0xf7426a43df86ee 0x286e224832689ab 0x122250ec57113ba 0xe543724a1f86c6) (w 0x16bc27246e5813a 0x115c27245af8b1e 0x143429087389443 0xefc1de832906ea)) (q (w 0x28961a183c09447 0x1392513c1f30a95 0x15ec4d548dd91ba 0xe641934a29864a) (w 0x186c1cc83369457 0xc942c143378c3e 0x28be2918594945b 0x277a505c4a71415))) (q (q (w 0x28c60858473094e 0x188a2bbc8b30aed 0x12044594a338b66 0x186a51ac4f909ee) (w 0x256c36545f98bf2 0x28de32782e492b7 0x195247ac27311e9 0x42a51cc3270836)) (q (w 0x17fc2cf4a3b87b6 0x1b6a51ec57b0c36 0x27624a2c4e1128a 0x5824ecc49f02ea) (w 0x148c4204a3f81e6 0x101c15082789083 0x1a1c28085ab0b5a 0x111c322863f0dd2))))) (q (q (q (q (w 0xa860f2854684f3 0x17062e085bf088d 0xbf4296852b04f1 0x17bc424830105fe) (w 0x183c4de860b0be6 0x1b643a486250b6a 0x1b7441e86db11b2 0xbfe091800884f3)) (q (w 0x111a180c0530011 0xc9a295c52b0a5a 0x15ba296c4bd0972 0x12dc3104687871a) (w 0x145e28b823e8db7 0x90a374c0810489 0x166c1214a4184be 0xf02479c1ff11e6))) (q (q (w 0x70c1234a43811e 0xa3430f4a458d36 0x21162118844948f 0x2422524c0bf0929) (w 0x20cc085490981b6 0x97c1224a4b88f6 0x293e3648956949b 0x13da528c25f1245)) (q (w 0x14740e14a5387d2 0x87c110862094ab 0x29660ec81c294af 0x168a52dc0bd05e1) (w 0x67c1234a5d843e 0x29860ba878694bf 0x298e1a08083077d 0x22532c2730b59)))) (q (q (q (w 0x16aa533c08f012a 0x7a43224a6992f6 0x152c49c859494d7 0x96443b49398a46) (w 0x4f40044a6d832e 0x8ca538c13f14df 0xe441fe43a5874a 0x29d62b1860c94e7)) (q (w 0x259253bc2730545 0x28342a849658126 0x1f042a44a0d8ab2 0x29e61bd85588a93) (w 0x155253dc4030b61 0x233c11745558a06 0x1cc6398860c94fb 0xefa3a2c33b0e89))) (q (q (w 0xd661f1873906b2 0x1a6239cc3e3068d 0x13fc2a346998786 0x28ec51a4a7f83de) (w 0xd1e1ab8346946b 0x156251dc5370b3d 0xeba540c553072a 0xf442ca4a83865e)) (q (w 0x23b647687c4950b 0x16be31a83cd0b5d 0x1d7a543c0e90875 0x2a263f687a102de) (w 0x19ea545c5750aa5 0xf343f4467b81d2 0x1c0631a8700951b 0x1e823d9c7b30cdd)))))) (q (q (q (q (q (w 0x19e2547c7e900f2 0x5820fac1f50c82 0x2a4607886798122 0x90c11f804d1279) (w 0x2a4e0fe8008927b 0x173a54aca5b1279 0x2a5e310861d0852 0x17c254cc5030aa5)) (q (w 0x672398c6250e62 0xab41784a9b83ee 0x220416682d11536 0x2a7646587d71222) (w 0x67446587d7060a 0x2a7e44082cd05a2 0x1cc62ae85230e61 0x16d43988a6d0fe5))) (q (q (w 0x1fdc15c87ef0fea 0x1cc454c87f08e63 0x87c111823f036e 0x67454f8a9d05e6) (w 0xb4c16887d71536 0x232c4888881059a 0x1f14187896a85a7 0x22c495473185a6)) (q (w 0x2a7610e88769257 0x269a54fc13505a5 0x1f5c18887b71256 0xb4c54f853f0276) (w 0x211e42385f2953f 0xc44550c1b50f6d 0x4ec09c87d70012 0x115c3f54aa3826a)))) (q (q (q (w 0xb4c5518730954b 0xaac16c4731953e 0x1f5a155c1d50516 0x6ec3db88f10622) (w 0x23c43eb41b7836e 0x23b43e281b9061e 0x21f43eb41b7836e 0x2a7e1a180288373)) (q (w 0x1f12551c98b0f6d 0x2aa61878aa78bb6 0xab42a9822305e1 0x1f5c0ce81fb12a6) (w 0x23b418882cd05a2 0x7ee39887f10f6e 0xab63f7832f0fd5 0x67418782cd0f89))) (q (q (w 0x7e40ed83118fae 0x2aae123824503fe 0x8842ab805511f5 0x1fc416681b5033a) (w 0x8dc16981d50e62 0xbc43eb4aad83f6 0x1f1416c830f0526 0x7540fd8237155a)) (q (w 0x7e418842ab8556 0x88454c431183fe 0x6dc15582d5033a 0x754188824305a6) (w 0x7ec39887f11556 0x6de16981fb12ea 0x154a0fdc29305e1 0x75411f42ab92a6))))) (q (q (q (q (w 0x6044ae42d383b6 0x9140ed8a9a8623 0xc1449a4731848e 0x265e4cb85ce9533) (w 0x2aae12381f91315 0x7ea556c57d14d9 0x265c2e641fb8516 0xf3c1ec88008517)) (q (w 0x265e0c181608b9b 0x2abe3cc84670edd 0x1f12558c4450b49 0x2ad63eb8ab3861e) (w 0x188a55bc5710b41 0x13fc3e64ab98526 0x2af6037875a9577 0xbc255fc39b0b05))) (q (q (w 0x7541224ac18606 0x2b160ff85589587 0x187a563c55d0f55 0xa5c55fc61d157e) (w 0x1ba60d786e89593 0x96c0d780810479 0xfbc1fa83269597 0x74011824487df)) (q (w 0x2b3e12c819c959b 0x234c3104ad184ba 0x2a2e0fc8a8a95a7 0x82256ac3cd09c5) (w 0xb4c027c245009e 0x7560ed81d5032e 0x46256bc5230b21 0x11144f24ad9806e)))) (q (q (q (w 0xa6c48d49e58646 0x14c42d0429b8ae2 0x2b7602a814095b7 0x2b7e2e383030c39) (w 0x1872570c44509e1 0x165c30d4ae38ae2 0x2b9e2e3861a95cb 0x1432574c3f7064d)) (q (w 0x29a42864aeb8dde 0x18b42ae899294d3 0x2bb60f785469327 0x1882341c6830465) (w 0xdec1de4aef892e 0xfa404483bc95e3 0x139e27387ec95e7 0x217627f885d0c51))) (q (q (w 0x1faa57ac1b70235 0x2be63e28af78bba 0xc3c57c845d0fe9 0x175c3e24af98eee) (w 0xc3e1878af915f7 0xa21afc35f0a79 0x14f604880ff036a 0x1df622b845d0ef9)) (q (w 0x1df43c18459102d 0x201c233877a8efb 0x14344bd85b08f07 0x2be629b83aa92f7) (w 0x2bf6191832507fd 0x1df63be87831019 0x1fd23c1c3c309e1 0x20362eb85dd154a))))))) (q (q (q (q (q (q (w 0x2a9616e8ab50fda 0x265c57a80b71255 0x6e40c18ab501e6 0xc3c16e8451154a) (w 0x1a34450430f9196 0x7641224aa58642 0xc841ac4ab583be 0x27f60b289fc86b3)) (q (w 0x13e2344c32f0d11 0x172c1934af580ce 0x23be477888095ff 0x1bf252ac02714a9) (w 0xf8c51d46fd8c5a 0x250e31589429603 0xc42543c4cd150d 0x133c4a040f181e2))) (q (q (w 0x250626689e88623 0x16ba4f4c4cd142d 0x18d456a45af898e 0x27ce22c89f2942f) (w 0x217a4a5c6251295 0x18ac323485f8c62 0x1c9e19087268c8f 0x7323a3c6350e8d)) (q (w 0x18bc4ec41cd8c62 0x2426266890893b3 0x237a46ec63311b9 0x11ec51848df8996) (w 0x27a618b89e89463 0x26f250bc4c7142d 0x131c3a349bd8c62 0x225631788948e8f)))) (q (q (q (w 0x160a437c63110dd 0x140a04ad5843a 0xdec57941418006 0x2c1601181609607) (w 0x2962583c4ff0a1d 0x1db228cc0270a32 0x1e3a584c805079e 0x1442585c757079e)) (q (w 0x4d44654b0d865e 0x270439c80fc961f 0x90c0da83008e73 0x6e4587892b048a) (w 0x2c3e55982dd1196 0x92a4ecc5b513b1 0x134c1734b1180ae 0x5cc3c642e78c4a))) (q (q (w 0x148c527843c89a7 0x293e3138625065e 0x1a261e686250d11 0xb2633486950591) (w 0x276234ac4a90c41 0x2766187862705fa 0x80a1b6c36d0ad9 0x15e2a9855100ae)) (q (w 0x15b631f86a51385 0x22352c0930e89 0xdec09a89a7036a 0x232c43e808505ba) (w 0x1fa44e0869f1566 0xf3443e88cb0ebe 0x13e24e1c3c307b2 0x96c052803d06ca))))) (q (q (q (q (w 0x27043f483d10ebe 0x58402a804901e6 0x12604580030786 0x1fa2589c5d70fe9) (w 0x6143af83d10d3e 0x2c3c55987ed0092 0x12643e89c30786 0x2c563b183d10ff5)) (q (w 0x76c140c281056d 0x5840c282670332 0x240da80ff1556 0x2144434b179256) (w 0x1fb409a8b16910f 0x2c3c55982dd0092 0x1264e1858910fa 0x232a4c3c095130d))) (q (q (w 0x2a042c340498092 0xad44d349c38aa6 0x1eec00442b582c2 0x58415a80fb01fe) (w 0x13943f642b592a6 0x227c15a8163030a 0x148c04285950e2e 0x66c3f787f504ce)) (q (w 0xb7431386250332 0x21f45878249061e 0x176c46580490b12 0x187a58bcab30bae) (w 0x1fdc4478a57061a 0x21243f685b502fe 0x1c4c44f883d09ca 0x1fd429185950e2e)))) (q (q (q (w 0xb7431386250fde 0x1245878249061e 0x2acc2eb85db1196 0xada313cb1702c6) (w 0x24ac11d80fb017a 0x2acc16e8627056a 0x8ee465887d161e 0x18943f788410fe9)) (q (w 0x1245878249061e 0x16cc55985d70bb6 0x189441f423b8476 0x1245878249061e) (w 0x8ec3f782b90a46 0x175c3fa8ab30bb6 0xdfc12540499566 0x13c43f6423b8006))) (q (q (w 0x1fdc2cd89d9056b 0x124c48d841b0aa2 0x1d7c37d8413091e 0x21f402487f304be) (w 0xfc29e4413961e 0xd9429e4627868a 0x12542a689c515c2 0x9a417347138646)) (q (w 0x154415c855b056e 0x1c4c24b84911296 0x16d43f689970c4e 0x2aa418789d905fa) (w 0x1fcc12f875f04ba 0x91c0f28b0f0092 0x175c3fa878d0826 0x262c4a985dd01fe)))))) (q (q (q (q (q (w 0xb740018ab3036a 0x230c002887d0122 0x15c4248855085cf 0x67417387f70536) (w 0x1243f9825d04b2 0x254c16e898b161e 0x21f40488003036a 0x1542173cab31186)) (q (w 0x1a941bd88bb0b36 0x254c2ee812705ce 0xc04881b51316 0x2acc16e87f31186) (w 0x2aa4024887d161e 0x234c30f40499196 0x17e1ce805e85cf 0x1882187c089014d))) (q (q (w 0xa2c500439d8afa 0x9ec0ce428b8afa 0x189e2da882a8827 0x1c4e04a88b70781) (w 0x281a38bc4ff118d 0x148c2f8483f89de 0x21f604a8a249083 0x138245bc1ff1529)) (q (w 0x66c564427984f2 0x252e0fd89349197 0x2afc54b8a2d0b9d 0x289655f829713b3) (w 0x2a5a516c1b5048d 0x154a54ac9d90442 0x1bf2554c9c30442 0x1cfc4a146fd8d76)))) (q (q (q (w 0x4f449e473f8c56 0x14ac22d85ee9567 0x2bd2223c62b088e 0x194430f445b894e) (w 0x7bc2a488828a57 0x15143e082328a93 0x1f7c27f8315034e 0x1242a446518f86)) (q (w 0x8ba328c6510a93 0x197a3e0c5ad12fe 0x6fa4bfc5ad126e 0x13d20dfc04903de) (w 0x7c41514ac99166 0xc5427f81a715da 0x105c37b41f184e6 0xd3c0e7852f0712))) (q (q (w 0x144c2a585b10b5a 0x7bc0f8822f0a1e 0x1c5442d88b509fe 0xa8c34589710d1e) (w 0x7c618a81a704e6 0x1a2e07480d90ef5 0x1bde3e181ef0f9d 0x1d523bdc63310a5)) (q (w 0x2152587c17502e6 0x12453b4b178c66 0x7c104824294ef 0x36c3e44b198006) (w 0x19ba345c68b0ee6 0xfac2d247c994fa 0x2c6e07482a694fb 0xaa238ec0490e39))))) (q (q (q (q (w 0x171c483427184e2 0x1e418c4b1d89ce 0x2c7e41787f28633 0x220c3e781a71035) (w 0x2145204b218466 0x6be0d782449647 0x1592592c5b510bd 0x126435843d387a6)) (q (w 0x118c38d4565893a 0x2c9e0cf8a768e37 0x1912009c0130355 0xefa594c2c1057a) (w 0x20c4964b2b80c2 0x2cb638a8546925b 0x912597c37b1491 0x219a598c095036a))) (q (q (w 0xdf41de4b3386f6 0xb6a59bc07d166b 0x21ea0fdc2d303f6 0x28dc33742db86f6) (w 0x28de1f484f890f7 0x282a59cc3db0e4d 0x3944c04a0b864a 0x2cf61ed868c9677)) (q (w 0x41a59fc535156d 0x7c52c4b41818a 0x2d16024884a9687 0x170a5a3c3990d19) (w 0x106406145c3882e 0x106629b8ab08187 0x2ac64f0847b09e9 0xfba47cc04911f1)))) (q (q (q (w 0x2d2627a84f708fa 0x21025a5c2730e39 0x63427c48418c62 0x248c1cd8326969b) (w 0x12942224b4f8b46 0xb040d082a296a3 0x1f1e02487c696a7 0x1eca59dc0df1675)) (q (w 0x22823d9c04903de 0x42c27c4b558216 0x12e425e806516af 0x13e425e810a8973) (w 0x171426a44bd89ee 0x16b42e185b096b3 0x2cec15e863e8b87 0x2d762b885a296b7))) (q (q (w 0x6145afc3f909ed 0x1cee1fc873a96c3 0x2d3a3d2c68b0f49 0x2d1c4dc4b4f8846) (w 0x2d1e25484f709ea 0x277a5b1c3e70b49 0x14c2ac4b6590c6 0x2da612f85a296cf)) (q (w 0x2dae10c82210aad 0x168c2d2857f13d5 0x27ae1f88ae88aff 0xf241d4457f8afe) (w 0x1ae43588373065a 0x2a602d80a8865b 0xdce14b82930c39 0x1692261c4c30add)))))))) (q (q (q (q (q (q (q (w 0x268a299c53307ee 0x3d42a54ae987e2 0x13d25b6c4ff0ea2 0x6345a44b6f8216) (w 0x115c1e788029693 0x29f25b8c4e109c6 0x9143db4b738a6a 0x67c115c22b16eb)) (q (w 0x1a8a5bbc24900c2 0x1a6a36fc0e90dbe 0xcbc3a14b79811e 0x2df601a811c96f7) (w 0x2dfe111821f15b5 0x1e843db8a8f1241 0x2e0e04a82469703 0x2dc427084570ed5))) (q (q (w 0x1e645858a2096e3 0x20b45848a208f33 0x1e665b88799093e 0x17343b083cd0ed1) (w 0x14e413185a48b9b 0x95c121476187d6 0x26fe4df877684af 0x10c434580dd0ee1)) (q (w 0x96c0d682448ee3 0x23360d388cc9443 0xe725b8c3cd10a9 0x1bc3af4b85860a) (w 0x2e261198b878fd2 0x33a5c5c263167d 0x1c1a216c0b7085a 0x1a0c5414b8d9302)))) (q (q (q (w 0xc2c1ce4683834e 0xe764e38a728617 0x182c307838d0ad5 0x2a613080a88ad7) (w 0x3dc04181bb153d 0x32408b41bb805a 0x182e16889f68193 0x2dca340c6810469)) (q (w 0x69c58649f784c6 0x1ffc2ae8800953f 0x11541e48854961b 0x236e46d82ca96e7) (w 0x1e325c7c4050881 0x8640ce4b9182d2 0x2e560d38b069727 0x5be0b4816f0ead))) (q (q (w 0x5be0b78a610eb1 0x223acc1670f25 0x5b43bb43818702 0x1de4233880282db) (w 0x1dac23387548ef3 0x13842718779079e 0x1dbc0bb87568eab 0x119c416476b961e)) (q (w 0x127c40247798f0a 0x127c3cb47858f1e 0x2c3440248039056 0x21e643c843c94c3) (w 0x8ea02bc57100ad 0xdd41dc4b0f8ff2 0x10a621485d0972f 0x138427283cd0f09))))) (q (q (q (q (w 0x1e1642589568ba3 0xcfc43249578a46 0x94c4348a849733 0x21ae291886a90d3) (w 0x93e1b481ef049d 0x1b642e888030c91 0x127c4de45d19096 0x223644682309007)) (q (w 0xc941bc833313bd 0x2c2424f8b0a86f3 0x257607f895c937b 0x10b202fc22500bd) (w 0x89c58f4225853a 0x10b614f8770853b 0xb92171c04905c5 0x12417442e58092))) (q (q (w 0xb8602482e085d3 0x2a0a3b8c0491105 0xa4c46544cb8996 0x232e18b89fc9107) (w 0xf4a18cc4cf0631 0x131c38d43d38c5a 0x27f63188ad68e37 0xa2a435c63110d5)) (q (w 0x133433d428b8336 0x10661918418899b 0x233233dc3170dbd 0x12459046df862a) (w 0x21ee024887a919b 0x1e62267c4cf0cc9 0x2bc451144c5898a 0x1e6618b8b1a8ccb)))) (q (q (q (w 0x1c6a4c6c0491319 0xc545a9471b8c66 0x245618b89149447 0x1a0a2bfc2610afd) (w 0x274c1bc4683862a 0xcb6263832c86f3 0x20a440586270a75 0x28a457f44c78f02)) (q (w 0x204a29dc8d30c3e 0x1aec26546278aba 0x12a427846bb8b2a 0x13c45098afc9017) (w 0x12a431189770b9e 0x25de09280088b9f 0x284e3d681650f2d 0x2782541cb6509ed))) (q (q (w 0x132a56bc4f508fa 0x88c4e14aff87a2 0x270e25484f68447 0x1e9a475c1ad11d5) (w 0x5be0b787630eb2 0x203a11dc08f0475 0x1e023acc81908ae 0x12ac27a47819426)) (q (w 0x1ad635a8334901f 0xef23c9caaf0f25 0xb8a2aac5550472 0x13c11f4a1385fa) (w 0xcd64da8334809f 0x9e24dac19f1315 0xf342654279893e 0x2409b8910955f)))))) (q (q (q (q (q (w 0x4b434f85d0826f 0x1df458b83c30012 0x4ec3d045d189a2 0x4dc2e8816d1613) (w 0x2c2e0b687a08ba3 0x1fcc3fb82790f19 0x2c6e59287f684f3 0x174258fc1770ebd)) (q (w 0x2c6c3f945d1827a 0x6e60dc8b1b8fde 0x4de4888133026d 0x13443be85d10371) (w 0x2409682788373 0x21e2096c4d10efa 0x1cbc3af86c90112 0x237442483c307b2))) (q (q (w 0x1a2429185b50fd2 0x1fbc3f987f701b6 0x4b21ecc7eb0eee 0x1df41ec87a10266) (w 0x2c2a096c1b909a2 0x1df458d41b991e2 0x4b60dc812d09a2 0x4b40dcc0490fad)) (q (w 0x4b6268877d1636 0xf663eb80491635 0x16bc46e88510fd1 0x4b62ee812c8b5f) (w 0x1bac1b483290b5d 0x16d449484ff0aba 0x1fbc3fb87f10a46 0x2aa4094893c8b5f)))) (q (q (q (w 0x140c13c85af03fe 0x582094c7f3026e 0x4cc0b180f31256 0x9e6098878c8267) (w 0x4a409987a102d2 0x2c6c406812d026e 0x115c57b4129901a 0x4ce04286f0825b)) (q (w 0x4a6096812907b1 0x4de0248a710fad 0xef21ecc2d116f9 0x1dda03ec07d06fe) (w 0x61c08b437f963e 0xdec50645af818a 0xeec50787f08ba3 0x2dc41e187e900fa))) (q (q (w 0x1d3439a8523162e 0x1c44435875f101a 0x1343f787b71096 0x93c3f8407d80aa) (w 0x125c3f488611492 0x3d405f864916e2 0x1f4004880d0ea2 0x1f63f787d70f6e)) (q (w 0x1e3407981730eed 0x1340b1812502c2 0x5a4097878c817f 0x1f405fc0bf0f42) (w 0x5ce5c887a081e7 0x3cc00481350256 0x1fcc09b8a7100fa 0x3ce10087b880fb))))) (q (q (q (q (w 0x231c2d4843915ed 0x1d7c04483bf0652 0x2dc427583c30fd2 0x212c36c885f162e) (w 0x1d3439a88750da2 0x1f409b87ef101a 0x93e05f88fa80fb 0x274405044eb80fa)) (q (w 0x130428784490c3e 0xd401b819f0912 0x17742d782b70236 0x255c42f82b90b66) (w 0x58c291874d0e6a 0x5cc2688a891616 0x2e405b880d0fde 0x2fc2758009017a))) (q (q (w 0x1f603e81370252 0x194c5b983d700f5 0x384321863d0d62 0x1f43f9407b801a) (w 0x21743f8407d8fea 0x1cb419340a18fde 0x226c10d828a816f 0x6b411f40bd80ae)) (q (w 0x86c02b40bf84ba 0xa4452341299136 0xd5c1ad811c826f 0xd6e15687e88523) (w 0x1e321ebc4d50771 0x1924244c7f7093e 0x13ae09781b90983 0x6e4004812b0981)))) (q (q (q (w 0x13060968a7109d6 0x10e2275c85905c9 0x1a7c24a840306b6 0x125c3f5800900aa) (w 0x21541e188750da2 0x16a653881b90c92 0x1f5c3f881ef16d9 0x1ea2d7c7b70fde)) (q (w 0x20dc0aa849b03e6 0x1fc43d0878d16da 0x19343f587ef0fae 0x192442a838b10ea) (w 0x29241b485af044e 0x4ac0dc8649092e 0x1ee53885a9026a 0x6e602a804d0495))) (q (q (w 0x1fc43f78a7f0fad 0x16a6149830c8717 0x1ee09685dd00f5 0xa6c310812b0619) (w 0x154453684910012 0x1ec2b880bd0f76 0x1f428184c114e2 0x1e340ba875e80f7)) (q (w 0x93c4538172825b 0x10245c7407b80f6 0x13061f58b36849f 0xada2d7c3750215) (w 0xbb4311463d8526 0x194e1bd85591262 0x1a260da80951315 0xd9a375c8b309e1))))))) (q (q (q (q (q (q (w 0x7bc17240398072 0xc941ca89de8e5b 0x11ac23880b68f73 0x26e205bc3e708e6) (w 0x214623980670732 0x1e9242cc1ff0f6d 0x12341dd442d885a 0x2136426898c8f4b)) (q (w 0x1f0a235c46b0aed 0x1abe3e787890d5e 0xe0a43cc18309e9 0xae430043838722) (w 0x23761cc8550914f 0x1f12425c0591095 0x18ac41548f1937e 0x18b441449298c62))) (q (q (w 0x1b43b649b98c56 0x1ddc0b287a08edb 0x69c34041658f1a 0x18b43f9468180b2) (w 0x274656387ac937f 0x2052494c9291059 0xfd45a646278c4e 0x240648087f2941b)) (q (w 0x16447888390f89 0x5ce0b987ec941f 0x1fca523c571138d 0xdfc3f64a6d8c6a) (w 0x1fa43a387f286ff 0x23fe47f87f694e3 0x1d6a494c9b91251 0x151a3adc765034e)))) (q (q (q (w 0x26e640287ff161a 0x1fda313c6271031 0x61427c4819937e 0x1bc1d249bf87ea) (w 0x1fcc3af829d07a2 0x29fe2b88ad2874b 0x211a563c5390b3d 0x1640a9484780b2)) (q (w 0x55e02c815682a7 0x139221cc0590871 0x16427044e580b2 0x55602c815489c3) (w 0x5620a8c05902a1 0x164271415980b2 0x137e02c84de89c7 0x10fa21ec0590879))) (q (q (w 0x16421d443f80b2 0xeb602c83ac8877 0xea21d7c059075d 0x1641d843a980b2) (w 0x248602c89208763 0x191a324c0590c91 0x164189464780b2 0x20e602c88388627)) (q (w 0x18e2427c059109d 0x164337463980b2 0x1d3602c874c8cdf 0x21d23a8c0590ea1) (w 0x164314487580b2 0x273602c89cc8c53 0x20da3e3c0590f8d 0x164034483780b2))))) (q (q (q (q (w 0x272e02c89ca80d3 0x1ada44ac0591129 0x1645a246b780b2 0x215602c8854961b) (w 0x21724c9c0591325 0x1644fa485d80b2 0x214e02c885293eb 0x232a42fc05910bd)) (q (w 0x1643a048cb80b2 0x1cfe02c873e8e83 0x1dea38ec0590e39 0x1643d9477b80b2) (w 0x2c5e02c8b6c8f67 0x1b7a3e4c0590f91 0x16434146df80b2 0x2c6e02c8b808d07))) (q (q (w 0x1d5243dc05910f5 0x1645a5475580b2 0x223602c888c963f 0x21a24abc05912ad) (w 0x1643c2486980b2 0x1ef602c87bc8f0b 0x1ea4a2c0591289 0x164050407b80b2)) (q (w 0x1f602c807c8143 0x1c62590c05916e1 0x74516405980b2 0x189406d80588e33) (w 0x28b6368843c80b3 0x10b6345842d0f39 0x11cc1f385af140d 0xcbc57583b08d17)))) (q (q (q (w 0x2316462843e95d7 0xd9a01cc3490071 0x1f321a4c021002e 0x133640487a9099a) (w 0x1e7a404c3ab09e1 0x193c0ab879d11f2 0x189426586c510da 0x90c00f81c2964b)) (q (w 0x1f7c13984cc803f 0x292c30044cd8f9a 0x8fc5a182429497 0x2d0e0368156966f) (w 0x118623084650d61 0xeba232cb4f09f1 0x15f452e4b459206 0x14d416889da94bb))) (q (q (w 0x227c26f41b38366 0x137e319845710ea 0x56429ac86d0cdd 0x13d40a5811893b7) (w 0x2d2e1cc85568297 0x1f1a01ec3650079 0xd5c2644b4d83de 0x1e0c1d44b4f86ba)) (q (w 0x2d4e0da88708f07 0x220c3f7888b0fed 0x1fcc15c87f10bb6 0x1fac22e82cf0fea) (w 0x97c16785dd0fea 0x220412287310492 0x6dc3bb891110e2 0x91413380490fae)))))) (q (q (q (q (q (w 0xe2422048839222 0x16dc031802b0182 0x454089854b0a8e 0x196438a872f02a2) (w 0x1b4c36786c910da 0xa2015c16b0c4a 0xac21e83290562 0x1fa40058745007e)) (q (w 0x4f446f878d0012 0x97c3af816b0262 0x91c12281e503fa 0xb3c3fa84ff1106) (w 0x1fc444081990336 0x244443887ef0572 0x1ddc06d80490fae 0x1f5c39887a1036e))) (q (q (w 0x1cc2015c9110092 0xac22e87f5059e 0x220448880490fae 0xab2015c1b70eee) (w 0x5ac3bb40c18bb6 0x9f405c82b68227 0x6b45c18b790012 0x1243eb88811222)) (q (w 0x6b417782b6822b 0x244402487d71102 0x1f5c0128a6e82a3 0x1f5c0fe81510092) (w 0x1fca0a8c9110092 0x9741e183691272 0x2b344c383c10492 0x29bc4888625012a)))) (q (q (q (w 0x1243eb81fd03ca 0x175c3fa87ef1222 0x77401442b19102 0x9f40048095035e) (w 0x1fbc27f82b1056e 0x6b43f881510bb6 0x1243eb81fd1102 0xf4446841519222)) (q (w 0x1d7c3f9845d00da 0x3dc510825d0eee 0x24443d0801d159a 0x3443f487eb1102) (w 0x175c3fa813d0012 0x1fa406082ef056e 0x24440d681fd02a2 0x54602487d71102))) (q (q (w 0x231c3af86ef15fd 0x1fd427f825b00c2 0x175c3f7823f048e 0x1fcc3f480c10bb6) (w 0x1fc40a880bf022a 0x1fac4408911035a 0x164c2ad82aa82a3 0xf441d788fd0e22)) (q (w 0x1fcc3f480c10ebe 0x454030824904b6 0x7fc43888eb017e 0x1243eb862502a2) (w 0x17744408911035a 0x4fc3eb40c19102 0x1bf43fb41158092 0x2a5c1e88aff0fe2))))) (q (q (q (q (w 0x8843af87f30aa6 0x204124821f04b2 0x2a6c123823f00c2 0x9f420980090fd6) (w 0xadc2ee85d704f6 0x1243eb81150182 0x24442ed85030fde 0x6d453741519102)) (q (w 0x1f5c08a815104b7 0x54644089110092 0x1d7c1e1806d0995 0x14842ad825f0b3e) (w 0x231c28685470fe6 0x1b3c360885b0e2a 0x79427f845d087a 0x2b343f7835b0fea))) (q (q (w 0x1fc42ed85d70e32 0x7407b88710eee 0x1fac09e8009036a 0x4540a880d10bba) (w 0x1e8402487d7073e 0x1fb20a8c8811222 0x99c0b583e709ca 0x1fca155c3c30ebe)) (q (w 0x1c4415583eb145e 0x1c0c493845d113e 0x13fc2eb854b0fea 0x1ddc12483690fde) (w 0x7dc1e085db0786 0x261c07b8acd03ca 0x6d45c18095004a 0x1fa406087a10c4a)))) (q (q (q (w 0x1fc42ee87eb02a2 0x1243eb89111102 0xac61f386648557 0x22155c2ab09ad) (w 0xaac0ff80b90e32 0x220448880490fae 0x135e03d87f48557 0xaac0fe808f11c5)) (q (w 0x220448880490fae 0x2e0a155c1510fd2 0xace13e80090566 0xacc12dc25b056d) (w 0xaac08a81510fd2 0x220402487d71222 0x7dc209825a82a3 0x304155811502a2))) (q (q (w 0x220448880490fae 0x456024896e8183 0xf0c42d89250b49 0x10f446887f30d9e) (w 0x2543f4835b149e 0x1fc427f81150012 0x1840fd81ff0472 0x1fd406d802b08ba)) (q (w 0x175c15787ef0fd6 0x1243eb85db0bba 0xae444089110f42 0x4fc06081b70eee) (w 0x1f5c09d80490fae 0xfdc574402b8092 0x456139867a8183 0x20920a8c3c30751)))))))))) (w 0x9743db41b789fe 0xca4030890883f7 0xafc15f077a 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(10,59485062437019035034756677438475403335),(15,69519950035413760916914343),(21,63),(28,315820256189040086022676158314906763001990),(30,977373488317800582),(36,516155),(39,8633913992795529773222),(40,69521130771167260804972683),(43,76473450479738993033724076),(44,38991104701380416401301529),(47,130302598029450),(50,123709286916303),(51,123709622509772),(52,12322888955985366491143),(61,74961887142613322904313953),(62,74962256289190918019350625),(77,1666400589724663858),(78,9150670557827942711496),(80,8634112124783807676454),(84,72845455256526777952116878),(90,534854176828936409132123234440),(91,76473450457220447221768399),(94,76473708761182573218447534),(95,1085468127255675049),(96,9335174030111238922385),(97,10183021592041931055122),(100,55617266144289887205113992),(106,851282596235452572),(120,87421443252359),(121,129207784300683),(122,3416427),(126,932356186829086879),(133,136904298930380),(137,83565098557457),(138,3209999211993493667871),(148,76473450479738993235148974),(150,85771571437601),(153,788217356233130129),(155,139102986346675),(160,102265185861767),(165,68010047157498637729317000),(168,1504317179809054790),(169,1288063580436160534),(170,1288063580436160526),(171,10551816850933027094542),(172,1288063580368977934),(175,328069590468419895327431046095632238632985),(178,86871888822305),(182,83569393541151),(183,1008893188419747873),(185,123155906789409),(202,222104838832168),(215,792729753027199111),(217,72846303851798961763590289),(219,1117021358502240355),(220,1035945575932059782),(221,8523328107792261324935),(222,15705358435),(223,3984978645767349035055),(224,93469629595694),(226,1080963428250878096),(230,113652604392412726822567977),(234,1053944579802652841),(235,12214296627),(248,297139463299507610567496359983),(250,17531121683048928624328710),(253,132503030800430),(273,76171182140359338062487722),(274,16442949781),(277,6494001589552519897103),(285,8671005660219421614219),(293,8486466158039661658246),(295,3210107309380807507974),(299,788225053955334286),(312,93694038682141518159069203),(316,1531932),(320,56221839838157080735432850),(325,1139547061341356205),(328,7416487435122425118868),(333,1139543212648267957),(334,131951059410991),(336,1630397080600928354),(342,126458199138375),(344,886441239347312065718925451362),(346,120960776274016),(356,2103172047373022330904),(361,101716571013289),(365,1085496717913743495),(368,1414163272303001642),(369,172627352576050),(370,172627352576042),(371,139104597115068),(372,172627285393450),(383,87421711630470),(384,11476811910),(389,1139543211641249949),(391,62871780364736984255660168),(392,10551893428619433992209),(393,1288061931168718870),(396,23878056036510077672480790),(399,220457719136328),(406,8276050094276458852956317082550282),(409,9298240006267967611082),(410,25994783138088232987738118),(411,9335151511563212128465),(419,1035947225669755014),(420,8560262142083443318919),(428,9298244509316563935374),(429,126458200178759),(431,1117024664621293736),(438,901257829322032526695904673803),(441,139104060121269),(444,1135036313881985229),(447,123155504037921),(448,129206240559238),(449,1053957225595887754),(453,13356496678134840393775),(459,14832836817),(462,596758433823993266230007300240),(466,594254744909323559267631226918),(468,1504246261309063238),(469,15101305032),(470,1504246261309063182),(471,1504246261309030414),(472,1504245711217672206),(474,9335151511563212128460),(489,13577366650333038387277),(491,1085484072322023622),(492,65288746528713412862705809),(495,1058459725644046478),(503,123709286916241),(520,990910129078771846),(521,842273747646120104),(524,1121528813467541680),(526,123709890961623),(532,138554908582068),(534,963870386419859479),(540,1540279456911474758),(541,1540279456911474710),(542,1540279456911376406),(543,1540278906820018198),(544,3099395317538511470598),(546,132506252378321),(547,62476251402708055010567876863376916520),(548,139104060383445),(550,120960843423946),(557,1013431426623340704),(560,1837521980254421017),(562,8892344074954157195424),(565,76473708734155477292343496),(566,136903762043084),(575,136903761952921),(580,138548934877277),(599,14832697501),(604,9187491980133442781341),(606,1121520016233332893),(608,132505043869835),(609,37480832969660159670714408),(610,58491143595836943550005854831098126368),(611,7626810007715084128178996790558776),(612,129206576603334),(613,12322888959833724805134),(614,4665484103398464278813431497490446),(615,4722722301327215681553),(617,85768416796697),(618,132505379938511),(619,9150620989088540393569),(623,4464548965584940433470),(624,12987084341976316444704),(625,12987084341976316379168),(626,12987084341976047943712),(627,16913268865),(629,194067829317674),(651,1049465718582927530),(652,128106460790951),(661,139104597278893),(662,123709890822301),(665,1085494517279621265),(666,19261292606),(669,9335169526509195460789),(670,7305734908138730094727),(672,113643749973274491781316633),(676,32644945066125572801159182),(682,584378731421040985658298343599),(690,1837537373954220104),(693,63140926257732844179407098236942032968),(694,916110691831119367050493263912),(699,9335169523212338495688),(703,1121528812594897041),(724,851282596570955932),(727,1121520016837697739),(736,37783396502006285545832488),(737,112443752373287389384572978),(742,1080977169931051089),(743,626472622134714151108481548432),(744,8670987641971212140682),(764,1139547610761887961),(773,65288746528717261354746001),(785,139104597319868),(787,9298240005718076661856),(788,28455206974),(795,10551929457416452956185),(796,4722911482202137542712),(797,216055242899462),(798,6973693518111768363158),(799,213308745809960),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,563016479780880440),(804,4722803382616941117472),(805,1859799),(806,3514655),(807,3547451),(808,4665414777544608130081524262756366),(809,604187283391430103769481314491),(810,1053963273178300620),(817,1396148323769171990),(820,216057524879400),(821,220455571390504),(822,216059672625224),(823,28992077886),(824,229255959691314),(825,3186983),(827,3350823),(828,788217906391597191),(830,8855450584058294812829),(831,9298244509318241820880),(832,38689426536200734379425806),(833,255041945181199821217651351566),(834,13356005721448725102666),(835,13429788193594314203180),(836,70729798237272470224715911),(837,9187564042676491460815),(838,123709622419609),(841,3547447),(842,139104060448956),(844,132502963167313),(845,96218677321870),(847,13960339595),(848,932333094467453063),(849,1288077325875019807),(850,1085481323139948679),(851,139103993348301),(852,3219829),(853,218258695880776),(854,222656742391880),(855,777497073694674804765800972335),(856,224306009833544),(857,13208413748962376736809),(858,15052930516600733884422),(859,826975985876267147094949167174),(861,2596428235152164041324071425015822),(862,1139539913509298381),(864,3481935),(865,3514703),(870,3449175),(872,3514711),(875,111227595520068409375907920),(877,1139540463198052540),(879,4722830383871055749134),(880,4722762847470307696671),(882,623996742093032377856596467912),(884,792729753027223687),(885,1139534415280079048),(888,716156463458951310),(891,8633913996085943459883),(893,134704537428114),(896,13577312604388730871887),(901,200666509836360),(903,36573880323514957748928556),(905,932356185352691847),(906,3481963),(907,13208413754460539248710),(909,12987052816778052313120),(910,70372771192882),(911,4280131072690821414986),(915,1035945575999725773),(918,1414189110893436975),(920,6899915548466227757198),(921,129758144544970),(922,3449191),(924,596756620066319953411897024646),(925,1085491220019650705),(927,563016480049315900),(928,4722929496601989447742),(929,13208332681418425950255),(930,1085481323139809415),(931,4169401060405654708286),(932,3383667),(933,15200693646216236204092),(934,28186771518),(935,123708816728209),(936,27918336062),(937,1053937981860438159),(938,7140022261010161706786314215194656),(940,9298167937122211668057),(941,8486322008206566809616),(944,1121528812259319953),(949,702645114417979425),(950,9297807599670978142223),(952,11142315338119512449038),(956,9298275989428407902297),(957,4464548965584470523936),(958,1117015867252736089),(959,87421443301514),(960,8855148809893817745441),(961,100953607963565375965708358),(962,4722911475605067776056),(968,129758144512207),(969,9150593952648576835612),(972,11437373169657520111647),(973,1040449725315760270),(978,8154411254464099434638),(985,4722848401019082522671),(986,1085497268072218825),(988,130306893594829),(989,15772434571),(990,38690238350584107506073629),(991,1044962122311188519),(992,287231710084410253704163573798),(995,70372704010282),(996,4722645732437975711782),(1005,72846488503903778604712080),(1010,123709286916174),(1020,129207784038539),(1025,114852565094405883485233181),(1028,123709555343560),(1029,139103322177744),(1030,12281716825),(1031,123709554950301),(1036,16913399937),(1047,95667176218673),(1048,100949475365906288218857546),(1049,8892389116998885998797),(1050,113813011112078),(1051,576494839311622166),(1052,4722645736836559159318),(1053,9150621011627119288416),(1054,3449209),(1055,69521536640073127620591777),(1056,13872496542763753201720),(1057,119311441690777),(1058,123709890961608),(1059,316949224343182217754622492704),(1060,13872496542763753201752),(1061,27717009470),(1062,1697889498870243350),(1063,38690090731581227435180057),(1064,9335065932174034919633),(1065,4722803382616404246560),(1066,4722803380417380991008),(1067,3383611),(1068,129205167022126),(1069,3481959),(1070,4722848424659320815654),(1071,4464634545523806371902),(1072,129207381934287),(1073,119311240405195),(1074,977397681265098894),(1075,114363102478471),(1076,38689795660246588066226193),(1077,111225640025575111036100625),(1078,3547423),(1079,61147003124512628533347499552801423432),(1080,1058448728514674830),(1081,91277699689437103546294314),(1082,28723642430),(1083,9150670557827942449320),(1084,1013430876934234265),(1085,70372771192874),(1086,1040445326933483655),(1087,10603716663),(1088,12215107647),(1090,1013423728900579470),(1091,1013406134097330321),(1092,14020088512500382261301),(1094,18740121303150102703235086),(1095,14832074848),(1096,1139543212648366288),(1097,1139543212648317130),(1098,37782916796570231252451357),(1099,1085491219751624864),(1100,1013428124329910414),(1101,1139543212648317098),(1102,55314591967526261657600136),(1103,3514721),(1104,1085491219751575712),(1105,3449143),(1106,10537287814),(1107,1121530463204868153),(1108,3416379),(1109,123709823778849),(1110,123709890896079),(1111,1139534415280070816),(1112,1139534414675706009),(1113,139103322218696),(1114,3481903),(1115,1058449279075877039),(1116,15975159621249294188566),(1117,8486466158589753508040),(1118,3039567),(1119,130307229155533),(1120,10671505542),(1121,1302662),(1122,1292580927314640918),(1123,13208413754460270772294),(1124,129207784259659),(1125,1288059732078338073),(1126,747786514375139103323181146126),(1127,3547439),(1129,16980353224),(1130,11437260581316103290902),(1131,129207717511373),(1132,3416445),(1133,4427475311459307946008),(1134,1058470171273437386),(1136,213310893555784),(1138,188574029463602),(1139,139104597278781),(1140,113810124955786),(1142,12215238719),(1143,100065155334207),(1144,136351656902713),(1145,72846451542859436610936974),(1146,270248416926547990),(1147,891425031574052344718489616454),(1148,172627352576055),(1149,10671440006),(1151,16913465473),(1152,16644964481),(1153,2744607),(1154,24181431293142290527412241),(1155,16644833409),(1156,217903743633626957657296543758),(1157,1058469621786099919),(1158,1139528917117419659),(1159,1040432130981970062),(1161,13208413754460270542886),(1162,11437373169657520209951),(1163,1053929181136314398),(1164,1053965465020031072),(1165,1139544862318485724),(1166,1121528814205984976),(1167,134702658117778),(1168,4722645723640808783886),(1169,132505715417264),(1172,138555110064257),(1173,96217938935951),(1174,1040445877024596103),(1175,1630433364417462346),(1176,9298240006267967496396),(1177,972895727079022663),(1178,846779546498138282),(1179,3449203),(1181,9298244509318241452204),(1182,96768768688274),(1183,623996742093032377854448730280),(1184,1540278906014392339),(1185,1711436585998450748),(1186,316950433453469273120892747808),(1187,833263249520951440),(1188,102261762416683),(1189,846779546699481258),(1190,132505110683753),(1191,2040035),(1192,65289669010057027776749704),(1193,1859767),(1194,139102315430088),(1195,38690090848697359949873208),(1196,198463056855046),(1197,188574029594706),(1198,824246703410520199),(1199,129206509420686),(1200,129207381917903),(1201,10551929457416385798161),(1202,932345738918355079),(1203,1918659564040838266886),(1204,87971601694743),(1205,1302586),(1206,1135043456143368222),(1208,3416435),(1209,16912425077),(1210,11745353871),(1211,87421711696006),(1212,1761334),(1213,3837386691974779158578),(1214,9262120990),(1215,157787704016946),(1216,213856219643910),(1217,1053944579265749130),(1218,100615985488010),(1220,1085491220020134095),(1221,8633913992245169733770),(1222,1396148323836420118),(1223,113813212414094),(1224,1139514622124392616),(1225,4612194984016132833342),(1226,1139528917117911182),(1227,1013397337601654926),(1228,1139543211977146575),(1229,139104060407989),(1230,1139531663749259406),(1231,103916265373864),(1232,76473745650166570851860680),(1233,1139547610761756872),(1234,96218408665227),(1235,1053944579131490446),(1236,127557308907632),(1237,1139547061006074068),(1238,113810124955694),(1239,14764630091),(1240,2039894),(1241,1630362445917511754),(1242,8633913992243559088167),(1243,85770296074299),(1244,896344759624742151614636867626),(1245,121510599164104),(1246,76169927396920719559073873),(1247,1013428676904345745),(1248,936862535503962271),(1249,139103322112160),(1250,132506990485703),(1251,132506990485680),(1252,9335137999114122969294),(1253,1504253408134668358),(1254,123624987840968476690931730),(1255,116008611299462),(1256,8855491084563197567006),(1257,132506923581645),(1258,1139544862318362829),(1259,1630361895557636173),(1260,76473708756678421285077164),(1261,576494839244439566),(1262,1139543212648243401),(1263,120960642089162),(1264,1085491220020101280),(1265,1085491220020125856),(1266,9298244509318174744777),(1267,8634067136076064604364),(1268,10551929453568162258958),(1269,132505379938449),(1270,101716906614956),(1271,1139539913106481325),(1272,1139547609687875765),(1273,38689205287875585987829785),(1274,576524530555174974),(1275,1085494517682217105),(1276,797232803033186448),(1277,8892393620597372199057),(1278,13577348635934797389872),(1279,15906521293),(1280,1139544862318100653),(1281,9298240006267967553743),(1282,990911229396148426),(1283,8486479672687237652682),(1284,129207180632271),(1285,123709421117645),(1286,1013428676904296593),(1287,74960116115567355374223382),(1288,112443752373287389384835154),(1289,1414199006430904349),(1290,120960642048205),(1291,12987016787981905813536),(1292,121510599155912),(1293,1139540462661107912),(1294,1139543212648243404),(1295,9150634522432981614804),(1296,824254950418817166),(1297,11437526291494759424041),(1298,76473708756678421285118124),(1299,13355924648406880313355),(1300,1139547061341618381),(1301,130306356682952),(1302,1932092624492609558),(1303,111225898316026437949849648),(1304,136904298930378),(1305,139103321948277),(1306,9335174021313870815392),(1307,1013428677307007121),(1308,8634067137724929376456),(1309,1121528814205796553),(1310,76473745654662473696542925),(1311,824246703410585742),(1312,1085463728873414798),(1313,932356186829086859),(1314,8486322025257252274310),(1315,1139543212648112304),(1316,14765605011),(1317,75264635367615354770301112),(1318,1085463728604979342),(1320,1085486820698218641),(1321,1013430876330262673),(1322,109413622153383),(1323,139102986313901),(1324,1049465169229701254),(1325,103366643761299),(1326,1139543210836074669),(1327,96218677100583),(1328,9298240005716868702286),(1329,968388282986668167),(1330,1666395640378646583),(1331,113811198722191),(1332,4280113056093288677446),(1333,15089918566044998656040),(1334,16107184225),(1335,12550488198),(1336,8855364950236311781438),(1337,8265082710607321956496),(1338,114852675792886373519163437),(1339,1396148323836420134),(1340,129207784562858),(1341,203423811911730),(1342,1085495067438088337),(1343,1139543212648104124),(1344,129207784546474),(1345,8302025744398694383776),(1346,111225898279992691517685777),(1347,12617969311018801094687),(1348,123155906691105),(1349,1085496717980590253),(1350,113257281757265),(1351,113260301246479),(1352,788217906391621767),(1353,842269349062525062),(1354,76473708756678421285077169),(1355,1139547061005811892),(1356,9334894774494990540970),(1358,74962293182675219765354664),(1359,108202698242195238399959087),(1360,100616522227758),(1361,8633913987295756763182),(1362,1085491218744606873),(1363,1892406),(1364,9298240006267967250602),(1365,6862977020473640075402),(1366,9335169526511208620205),(1367,100949475365906288218857486),(1368,1121528813467697312),(1369,102816149790890),(1370,128104850071694),(1371,1139543212648366256),(1372,1139544861244334261),(1373,1035927977034801206),(1374,6715263404610951700495),(1375,9335151511563211866284),(1376,1139513522210095274),(1377,833262699832221838),(1378,1058470170803527855),(1379,1121528814205796521),(1380,1139534415280013472),(1381,788223404620783751),(1383,1085466478122492072),(1384,132503232192687),(1385,139104060244156),(1386,1080994218401956011),(1387,1085491220019675289),(1388,65289410570967669760229521),(1389,1121528814205984944),(1390,914332989542072466),(1391,1139547610761617589),(1392,1085491220020134100),(1393,1139544862318485692),(1394,9335151512112900833489),(1395,1139547610761887925),(1397,31435871780660140250316814),(1398,13355929156955920621615),(1399,139104060145757),(1400,129206576603278),(1401,1013423729169260689),(1402,1013428127618662560),(1403,1499222),(1404,1121528814004609245),(1405,2039862),(1406,1080981022584717456),(1407,100949475365900790123339790),(1408,1121528814205788361),(1409,1058469621383159953),(1410,752189109372567687),(1411,1612347497450889254),(1412,1531934),(1413,86871619936289),(1414,27717009467),(1415,8671005666816961405067),(1416,69521130766643865874161798),(1417,1499256),(1418,8265069165717538734161),(1419,4722848424659589251114),(1420,70729023428980979902242951),(1421,62266099888730167451058198),(1422,134705208270977),(1423,70372771192887),(1424,38689795628726339617931296),(1425,1085463728873529489),(1426,2074217055281335997997127872605210548623294478),(1427,1396207697665654839),(1428,1842038771873669164),(1429,114363102445583),(1430,1914089222441812010),(1431,129207381909651),(1432,932345739992227975),(1433,129206576603271),(1434,114363101986955),(1435,8597218666330316988586),(1436,1035951623716331725),(1437,1751930493697449994),(1438,1013429227197423769),(1439,9335137998015349260457),(1440,529893348768813499840763961478),(1441,86441110967250403264217105),(1442,1292577078822617102),(1443,1139547060267384985),(1444,123709823328401),(1445,1058460825156141226),(1446,576519580135342127),(1447,129207180583113),(1448,132506252452049),(1449,8670811988390866698375),(1450,9187564039926302974112),(1451,1121520016233693344),(1452,9335174032310597722319),(1453,299598718729331563475295723530),(1454,1139543212648169648),(1455,1085491220019675281),(1456,1085491220019667089),(1457,1085495068646301872),(1459,129207784521867),(1460,1085497266528444561),(1461,129206173704365),(1463,1121520017038999712),(1466,96768164479022),(1467,3288653839),(1469,108202661326189092844003375),(1471,1121528813870096557),(1473,932341341542989959),(1474,1139543211641364653),(1475,113259361722383),(1476,91281500088015305449005094),(1477,9335137998015349203089),(1478,200662080110598),(1481,98967926169768),(1482,13208350699117684908079),(1483,114363102503110),(1484,8523373161384681005198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235a12dcb8d0add 0x139c47f810b08e6 0xfb41ba815e8557 0x1edc5b4875e82bf) (w 0xd6c484807900da 0x58c0af87e9123a 0xfb424083ab09ee 0x11cc3f584850eee)) (q (w 0x206422888ff0216 0x11cc3dc862509ce 0x23fc08584810756 0x37447a415f89ce) (w 0x240cf81b50f8a 0xbf409c81351316 0x2e1c3db813b0fae 0x1ddc23987eb00c2))) (q (q (w 0x5fc3c68b61090a 0xeac27b815f0f42 0xaac08583ed0902 0x139c47f88190fee) (w 0x2bac290859e82bf 0x57c5188369072a 0x11cc3f587ef09fe 0x42c1f682ab0fe2)) (q (w 0x1fa4273881911fe 0x42c50588ff0ba6 0x57e27388ff08e6 0x6640ed84291495) (w 0x27c11c89f88557 0xabe1bd8af10ab2 0x225c5b1867f0556 0x26242e9850307ce)))) (q (q (q (w 0x139c47f881902be 0x23fc40c898915f2 0x1e82159c15f09ce 0x37407487770306) (w 0xbf4309442989ce 0x292c2d987f70f1a 0x228c39e898d0572 0x794174869d10ae)) (q (w 0x174c28184970ab2 0x10a429b8a3b0ab6 0x1f5c13987eb09f2 0x13c41d585d70f8a) (w 0x23fc40c815f09ce 0x6452a83668b27 0xc643d041c38386 0x1edc13281a7030a))) (q (q (w 0x174c3f784f902c6 0x92447f815f09ce 0x21c42a685928633 0x10a40e18319048e) (w 0x175c2ba82ab0f8a 0xeac29b8a3b0832 0x13e415987e90fd6 0x57c27384f10ba6)) (q (w 0x13c425588ff1032 0x19fa18cc15f09ce 0x57c27384f115f2 0x2622bac8ff1032) (w 0xaac04f80390306 0x1fe429b84190692 0x140c2ba83190756 0x206427c84f10ba6))))) (q (q (q (q (w 0xacc0af84e711fe 0x20645a884e68133 0x10fc2148afa8557 0xcbc26586bf0d9a) (w 0x1fa43f588ff0fde 0xaac27a83c30566 0xc66273815f00c2 0xc622bac2330f6d)) (q (w 0xc6604c88ff0ba6 0x164e362886d02a9 0xda40ae83ad0f42 0x58c18c8403092a) (w 0x139c31282ab09ea 0xf0c15987e902be 0x262155c0610132 0xc66273881916a2))) (q (q (w 0x1b441d489af087d 0x16de34786910d82 0x16740ce85c91495 0x1edc1228a8b04ba) (w 0xaa415c819f034e 0x189413985b7131a 0x11141e182b30fd2 0x140c3f782ab0132)) (q (w 0x1f1421488190ba6 0xc6427a88ff0bae 0x17263f584e702be 0xda41d489030d45) (w 0x23cc3db4613892a 0x132c1d48b8706d2 0xf0c15987e90fd6 0x1966273881907f2)))) (q (q (q (w 0x100c09d86130f41 0x196435f86cd087e 0x1f1421485c90fae 0x23fc2e987ef0bae) (w 0xf0c15987e90fd6 0x13d40b182ab0132 0xaae273815f0632 0xcbc3f785d311fd)) (q (w 0xacc3f487eb0556 0x1f5c0eb85b08557 0x1e8409d84030bae 0xebc03683ab0caa) (w 0x1bcc37686c312e2 0x1fbc19784ff0a1a 0x1fac47f85210a62 0xfb41e182b30fd2))) (q (q (w 0x2641fc875f07e6 0xaac3f884e71032 0x1f5c5a18b0883af 0x16dc369898d10da) (w 0x175c3e28429087e 0x107c0b186010572 0xeac32a84f50806 0x1fac0af88ff0c4a)) (q (w 0xfb41e182b30fd2 0xfe43af844507e6 0xaac27388190132 0x174c3f7409983ae) (w 0x1fac47f8099065e 0x2d0a04cc2b30fd2 0x57e312806d168a 0x26647f85d50131)))))) (q (q (q (q (q (w 0xef4053804b00bd 0x29e12f830e8097 0x1f120ebca6d0fd9 0x7c63f787f103e2) (w 0x264430e42ab8f6e 0x2662159c09915be 0x17544838901016e 0x2402187c0990bb2)) (q (w 0xc6604c89071332 0x2c42214c7e503ad 0x8141048003011e 0x172629c82b289cf) (w 0x81c3a980031621 0x66413387128cb3 0x45608a87c48ccb 0x175c0f8894b0fad))) (q (q (w 0x8fa33dc2b90bc2 0x1edc169801f803e 0x19fe2c485d70cf6 0x1a3e29c81db0b49) (w 0x1a4604c8a5d133d 0x233c11781a70f89 0x1edc0f7838b0e0a 0x6743f887ef04ba)) (q (w 0x171c30b89350fae 0x166430085d70ba6 0x18942ad857d0ae2 0x672364c0990492) (w 0x264310899b14ba 0x80c332830c8da7 0x156432981490012 0xdec2bc861f1492)))) (q (q (q (w 0x26844d185c5161e 0x13d459c83e10852 0xe7c0eb84a909e2 0xc3c4a785d30132) (w 0x29ac39542038632 0x28442d88547050a 0x3d44b884ff0b56 0x10b43db81530cba)) (q (w 0x4ec5598a890f42 0x264301862505da 0x1f5c0ea82aa850b 0x100c14241d58572) (w 0x10ba142c09912aa 0xa1409e8493019a 0x71c16b81d50262 0x166c3008293033a))) (q (q (w 0x16242eb85e10b2e 0x105418785d30fde 0x268c2ad852b0c3e 0x246c3f883250646) (w 0x80c4cc83190b8a 0x1a3c30040cd8132 0x10b40ab41c78a72 0x10ba0abca890f42)) (q (w 0x674142c2990926 0x14ac06688bb038e 0x174c19185c50c3e 0x2641018319061e) (w 0x2c7416a8600819b 0x1b2415c81148557 0x1f5c4c18a890f42 0x1d121f0c13d026a))))) (q (q (q (q (w 0xf8400484298692 0xc9c58085370b4a 0x13541ba837d06f6 0xc642eb80cd13be) (w 0x26410189990fd6 0x4543eb40cd861e 0x270409e8a890f42 0x180415c87eb0bae)) (q (w 0x1694132869f0012 0x15f430a81c7061e 0xc6429b84291602 0x266406688d307c6) (w 0x33424882030132 0x240424081d6819b 0x80e0ae818e822b 0x13dc1ab832310ca))) (q (q (w 0x120c04c84a906ba 0x4c43eb4319819a 0x18412487b70a92 0x1526095800887c3) (w 0xc643f883e1012a 0x156c19188651246 0xdf41b483570992 0x4541ae83630b3e)) (q (w 0x18940ab4319819a 0x241c347869082af 0x1edc09d865087c3 0x1c144368157012e) (w 0x174c3f784ff0a8a 0x241c3f884870bae 0x92418783690632 0xd8c2cf855b1246)))) (q (q (q (w 0xc8c08a886500c2 0x3341ab835d0992 0xc8c1ab811507ae 0x23a40ab4319819a) (w 0xdf418783bf00c2 0x11fc18c832708f6 0x1eda328c0cd06ea 0x139c0df8653927a)) (q (w 0xda409a813b0fae 0x54a332c37b0fe2 0x199454487a1085a 0x18942eb86510b36) (w 0x11242be855b061e 0x11fc23d861f05e6 0x109404c88d30ba6 0x33418c8375064e))) (q (q (w 0x2a240aa87a082a7 0x197407a89b28ca3 0x174c3f887ef02a6 0x11242ad837b06d2) (w 0x33418c8375064e 0x52410141538132 0xf9c27b868d077e 0x109430f8153120e)) (q (w 0x3341ba832711a6 0x262a0a9c0990632 0x6fc00487b7004e 0x63c09a813b0fae) (w 0x1fc427b868d0292 0xbcc224855b120e 0x80e04c84250c3e 0x1f5c10481bf0381))))))) (q (q (q (q (q (q (w 0x1dda332c7f10276 0x199454487a100b2 0x1fac2e98347004e 0xedc101847b08fe) (w 0xbcc0a983290766 0x112430f855b0afa 0xc3c4698327084a 0x26418c80cd08a2)) (q (w 0xdec1be837506d2 0x240408581d682a7 0x54e066837502a6 0xc3c4698a0512a9) (w 0x54c04c8319019a 0x1641948b96819b 0x42c3d087770fd6 0x58c278845108e6))) (q (q (w 0x33427b818d030a 0x122c04f8b9880b3 0xc84192857b0b46 0x80e3da8a1a82a7) (w 0xd5c04fc09f10c9 0x1eda187c3270a66 0x17c1b481bf014e 0x17e2ad84c1092a)) (q (w 0x187c17983030fae 0x67418784250836 0x28743f882030afa 0x24044fb803d02a6) (w 0x13c404c892d00b2 0x33427b818d0316 0x17c0cc803c80b3 0x6143eb830d0282)))) (q (q (q (w 0x15f4066818d0316 0x187c17987f10892 0xc9450e84f7084a 0x240404c84f10836) (w 0xbc131804a814f 0xc0c004819d0106 0x187c2be80a7027a 0xc8c212844900a2)) (q (w 0x2dc41f80cd0316 0x13dc27889010132 0x27c491402f80b2 0x2dc017848b06ae) (w 0x63427880991202 0xbe02c80cd09ee 0x10ec20185af0929 0x36c31b865f0d9a))) (q (q (w 0x11cc3d087770fd6 0x58c0c2818d005e 0x189427884f708a2 0x97c120402f819a) (w 0x1edc01e80190112 0x662ad81bf00be 0x21942eb80870859 0x106c21c843b0652)) (q (w 0x1b3400c84510806 0x139c1b485450dfe 0x11fc23687eb140e 0x27c43eb857b0ab6) (w 0x1fc427f830905e6 0x187c2e987ef0ae2 0x1b4c2be819d163a 0x3340eb87610132))))) (q (q (q (q (w 0xefa00cc02f120e 0x24041804b0036 0x22ec2178051081e 0x14dc2cc85d5064e) (w 0xa642e980190c02 0x2c7430f83e10612 0x1b4c2be857b033a 0xbc48381d70ec2)) (q (w 0x75a00cc099019a 0xbe06683eb07d2 0x18043db86590cf5 0x224430c861504be) (w 0x2c042bf85d30b4a 0x26446984ad0a6e 0x1624483802f019a 0x1754017801903ae))) (q (q (w 0x12441eb403d920e 0x2642bd832706ae 0xbc00c803d0846 0x17f42cf404b83ae) (w 0x241c0eb803d0096 0x26400c84a9005e 0xbe3f48019805e 0xf60f981eb04b5)) (q (w 0x12e4698a3d1471 0x1cd43b88b7b1579 0xe2c38286ff119e 0x75c131825d0f6e) (w 0x1fbc27f82dd005e 0x2562028c2490fe2 0x23dc03a800f0812 0x1cd43b8822f0872)))) (q (q (q (w 0x1c1437f88cf0d9a 0x178431281ef0716 0xb740eb8589120e 0x1fbc19787f109fe) (w 0x25d40b04059805e 0x19a202fc0d1085a 0x151c0e586f503d6 0x1c54286851311ee)) (q (w 0x17c21e86cf10b6 0x6741418a510326 0x16242f085d700a2 0x121c3f884ff03ae) (w 0x12d401787ef065e 0xc8c190801913ce 0x1fac02c87b70132 0xd2c124890708ee))) (q (q (w 0x28ec2ad857d08a2 0x6404c804b1246 0x1cca028c1d7120e 0x28742b88a3d0726) (w 0x75c483809900a2 0x2b1c2ff82b280a3 0x241c04c85711122 0x17fc2e4405983ae)) (q (w 0x27e0eb89070b3e 0x72c37a81e90cd1 0x143428988f70a8e 0x10b2053c85b0e2a) (w 0x29c367843d0276 0x9a42e140a78f6e 0x1bd40f286a905e2 0x1c544b888f70a8e)))))) (q (q (q (q (q (w 0x10f436786cb10b6 0x29c528819300be 0x178422886030506 0x1fac19781d70b12) (w 0x4c42eb834b005e 0x1fc448384ff0132 0x29e09f820680bf 0x17c0ce893504ba)) (q (w 0x642eb89e70c32 0x11b423f857d0ab6 0x241c04c81d70af6 0x18544f3405f8646) (w 0x12c02f8922816f 0x1443eb8059013e 0x241c00c80990fde 0x12e48385d303ae))) (q (q (w 0x146134897f02a9 0x18940d382730f81 0x17e00c8b8680b3 0x241c0eb859b0bf1) (w 0x27e02583970132 0x106c066ca1d0ca9 0x2644f583f101b7 0x12c1cb81d70032)) (q (w 0x6fe312865082a7 0x6fc09d872d0fad 0x16ac391886d0c9e 0x100c17985b309fe) (w 0x1254569861b0fe2 0xff41cc8a7313a6 0x140c04c81d70032 0xff41cc8adb0fde)))) (q (q (q (w 0x241c00c809f02a6 0x12c1ae839703ae 0x27c0a9805e813f 0x974573819c813f) (w 0x75c483809904b2 0x16842ff89d4837f 0x54c1fe8399037e 0xe5c1ae809f0f6e)) (q (w 0x26448381d70096 0x33404c404b8032 0x12c1f684e90032 0x336222804a813f) (w 0x27e066841b013d 0x3363bb80dd0f89 0x264192842301b5 0x84417241538032))) (q (q (w 0x12a44f341bf842e 0x12c04c806703d3 0x12ec51442038032 0x81c50e8202840f) (w 0x80e02581530132 0x54c00c81e90131 0x54e025820308e6 0x26425d809f1479)) (q (w 0x54e025820302a6 0x22442ff88b31235 0x120404f809902a6 0x10e204fc04b0406) (w 0x1ee42fc415392b6 0x11ec19384bb08e6 0x26402581151202 0x100c462404b813e))))) (q (q (q (q (w 0x1fac07486130d46 0x174c2ea87c506b6 0xf0c48080190bae 0x223c27a816309e2) (w 0x12c04c860314da 0x18945c4409f83ae 0x33446a41158032 0x4543db853d0f8a)) (q (w 0x1a4c39a85110b1a 0x1e0c36286bf119e 0x1fac0cf87ef06b6 0x1f5c22780290ba6) (w 0x4e40ad84930012 0x18940ae81350276 0xd841b481830fe6 0x6141c883ff06aa))) (q (q (w 0x6404f87a109ea 0x12c0eb84a909e2 0x277a08ac0991202 0x61457e81150baa) (w 0x26425484f109ea 0x75c480804b0032 0x2b2204fc09f0f42 0x2ae208ac185137e)) (q (w 0x3a40af415d8b8e 0x12fc0bf84f482bf 0x7a64508ac883af 0x111457086150b3d) (w 0x21da101c5c50bee 0x295c44d8ab70a2a 0x1b6c186821b032e 0xe4432a85710536)))) (q (q (q (w 0x125409d8ae109e2 0x26448381d70952 0x1952108c04b0032 0x641f684ed1236) (w 0x7a420182110406 0x202c04c804b013e 0xe72101c0990096 0xc3452e821f0afe)) (q (w 0x186c4cd86210b8a 0x49c4e480190132 0x26400c84950276 0x90602f8682845f) (w 0x26458e83730c01 0x9043f7425b8096 0x1edc2ea85d30fd6 0x906124809f04ba))) (q (q (w 0x7bc3f784ff00b1 0x1663db87f10ba6 0xda42d688bd0759 0x16444d855709fa) (w 0x1edc30e805f0b66 0x67412c821f0432 0xfdc12482730482 0x28ec4e387c50786)) (q (w 0x14dc12d87d70bae 0x80c04c822f11a6 0x4ec04f84030422 0x166c0e1824680bf) (w 0x7c433f87b71256 0x4e43eb81d50412 0x175c15c81350276 0x186430a85d30c02)))))))) (q (q (q (q (q (q (q (w 0x14dc02f857d0ae2 0x1784101822f11a6 0x12c04c84030422 0x262a02fc09f0b12) (w 0x1edc2cd81c31256 0x19ec33f85d703aa 0x185410485d30c02 0x17842c4857d0c32)) (q (w 0x264483804b0a6e 0x18742d9805883ab 0x9040ce821f04b2 0x1f141e183f70492) (w 0x96c2eb8a3b138e 0x8bc469853703aa 0x4d404c8907013e 0x75609d87d70272))) (q (q (w 0x15c40f8c94f0aa1 0x264483809f03aa 0x241c248822e83ab 0x82656887b68407) (w 0x7560ea8203013d 0x4ec30f85a90c01 0x12c19388d30b8a 0x80e04c8127120e)) (q (w 0x642ea848f13cd 0x80c19189070ae2 0x80e04c857d0af6 0x1f5c197827312f5) (w 0x27c427f87c50fd6 0x6743f785d7081a 0x14e4298832711a6 0x1fc410185210a6e)))) (q (q (q (w 0x27c2be857b0ae2 0x75404c890700be 0x234c2fb89d48407 0x26448385371346) (w 0x90610f85a0845f 0x26425882b38c42 0xace1598098861f 0x92412c8b6b00b1)) (q (w 0x16cc2eb89c70f8a 0xacc24682410c3a 0x264483830f1346 0x7c402c42b38fae) (w 0x271c2d9824904ba 0x123425a830d0c3a 0x175c3e287d711a6 0x26412d82b3033a))) (q (q (w 0x49c1864059920e 0x96c15980590c42 0x27c0ea8203045e 0x16609d8099120e) (w 0x75629b85970dd5 0x1804149813b0619 0x12a457085c50c46 0x12c0eb857d03aa)) (q (w 0x75604f80590132 0x2b842e284b70c35 0x16402580990952 0x1efa0eac1d5013e) (w 0x33421f82a70652 0x1b3431287c511e2 0x1bd447b41f19146 0xdac390866d10b6))))) (q (q (q (q (w 0x1c7c2d585eb06a6 0x13fc1978a6902a6 0x79411681c082a7 0x144c2a38061033e) (w 0x1b0442d87150996 0x178c3fa4203865e 0x54c10186cf0872 0x17c2c4832f09fe)) (q (w 0x1f5a0a9c09f03aa 0x7c434e813b11f2 0x54c3f785db0f8a 0x1fc4282855b0b2e) (w 0x246c30d87eb05e6 0x105420f840d0c46 0x8442788ae10786 0x7a40c1805f0952))) (q (q (w 0x264025809f03aa 0xfe4405405980b2 0x264254890680bf 0xeb4481831082a7) (w 0xf0c206849506d2 0x1b40a984f115c2 0x1643d086250ebe 0x27c0f4818d02c6)) (q (w 0x75648380990096 0x10344e481490c41 0x13c457083f9031e 0x16400c81d502a6) (w 0x12c04f890703d2 0x164c1d641538132 0x1b520eac49506d2 0x17b423482750c76)))) (q (q (q (w 0x1e640748a870552 0xdbc2ed819f0f8a 0x1b043f783ad0a3e 0xcac08488a30d9a) (w 0x1984194832f0662 0x554482818f0cbe 0x54c3f584d10292 0x100c20a83f90ebe)) (q (w 0x246c3f885050c3e 0x75420f861b0b2e 0x1643d081630786 0x7a427684450c4a) (w 0x27c04c804b120e 0x13fc2ed87ee8293 0x241c0a4880a82a7 0x1d7a0a4c0990096))) (q (q (w 0x1e840a4806d00be 0x27c0258099120e 0x2b0c0ce405f80b2 0x171445387988293) (w 0x3044f585b70b2e 0x2c620eac0e90786 0x14e452c819d13e2 0xcbc0ea85a516ba)) (q (w 0x1f143f787eb033e 0x174c2ea899d048a 0x1d7c12f80610bae 0x1e8403c87b700da) (w 0x16404c804b00be 0x14dc2d241d5813e 0x75425688d313d6 0x1b43db875f04be)))))) (q (q (q (q (q (w 0x27c04c87a100f2 0x8120eac05f00b2 0x180430c867b014e 0x174c0ce8b1d04b6) (w 0x97c13082630f6e 0x14dc2d288910b12 0x12a425884ad064e 0x264025809f00be)) (q (w 0x175405b89c4814f 0x251c0ee860106ce 0x1694448801904ca 0x12c425683270a6e) (w 0x264025809f00be 0x7bc44640b7814e 0xbc20f8c1d50c4a 0x16cc0f887d700a2))) (q (q (w 0x15f412082191402 0x174c3f784ff016e 0x1e840ea86250f6e 0x1fc402c84b502e6) (w 0x14dc2d282491122 0x17c25884ad064e 0x14604c84a9013e 0x197412380f50541)) (q (w 0x13fc01c81570692 0x174c0e187ef0baa 0x6742ad82ab0bae 0x14412e82591476) (w 0x22443f885a5014e 0x14dc0ea80590032 0x27c25884ad064e 0x264254805f0096)))) (q (q (q (w 0x1fac197815e8073 0x174c2ea87c50fde 0x1643d0805f0bae 0xe41e183f70ebe) (w 0x12d42568173064e 0x16404f84a90962 0x175c02f40398132 0x10fc4d783b080a3)) (q (w 0x197c33086cd0d82 0x1f12053c9e901d2 0x1fbc19780a700a2 0xe40ea805f0ba6) (w 0x17c4d880590f42 0x29e58587ec80a3 0x48408f80231681 0xb5c01a85d503c6))) (q (q (w 0x2de29c85d704c6 0x67458e83090c3d 0x5cc18580a7016e 0x12c02881631512) (w 0x26402f8059013e 0x14ac0ce40518072 0x268c2cb860102ba 0x171427883ed07e6)) (q (w 0xe404f804b15c2 0x2de04c805f00a2 0xc1c3f58b250999 0x2dc16b842d031e) (w 0x180420685d70572 0x187c2cb89c905e6 0x58c2e285d31346 0xf0c1f683f307f2))))) (q (q (q (q (w 0x14427884f515c2 0x12c00c80990072 0x75402f8059013e 0xe657286008033) (w 0x55200cc019005d 0x1b7c3e1402f80d6 0x2482025c8cd0fbe 0x22bc3f640518032)) (q (w 0x12a02cc1631616 0x18a430b8a5b116a 0x1edc4a386010012 0x25c0468093010e) (w 0x92400c806111de 0xc9c2e281c680bf 0x4d40048745033a 0x175439383bd06fa))) (q (q (w 0x14e402f85a48133 0x26404b8659033a 0x15c42e985d50bae 0x2360468b3480bf) (w 0xc9c469828505cd 0x171c47d86a510ce 0x2342ea872700be 0x2c044d1405f8ba6)) (q (w 0x27c41848140811b 0x17140e3861f033a 0x103c21740998afa 0x2640ce82990012) (w 0xdf42e2861f038e 0x15f445d832711a6 0x2662ea8727011a 0x185c04fc1c70339)))) (q (q (q (w 0x10b441b40b78afa 0x2a240958191016a 0x240ce876103ba 0x1a7c05b861f0bf6) (w 0x22042ea89990032 0x16942be87a10bae 0x2d430a809e816b 0x184028409f8afa)) (q (w 0x10b402c8491077a 0x180414982d50c3e 0x14dc214809f0b8e 0x22043d080990646) (w 0x1c9c046857d00be 0x1662e985d70baa 0x17e00c88530fd9 0xfac1f38a890786))) (q (q (w 0x1dda046c0590056 0x6743f5845905ae 0x17543f6801910aa 0xf9c54483c30a56) (w 0xe4149802b07d6 0x23424b8b590c3e 0xf8c469408d80b2 0x27e00181b88133)) (q (w 0x1fb205acb590c3d 0xb5c02f81270ed6 0x23b41e183e7033a 0x89c05a80390526) (w 0x175c5ac861b0afa 0x52202fc09907d6 0x17ec30d857d0b36 0x25c5ac80390526))))))) (q (q (q (q (q (q (w 0xe402f87b68073 0xe2a02fc099016a 0x643a880f50276 0x2d6448d861b0ab6) (w 0x2d401c88ed0f6e 0xe62eb805f092e 0x23202fc45910a9 0xe62e980590072)) (q (w 0x1662d689370e99 0x1c4201cc0390fd1 0x95a046c5951096 0x1b4421f409983f2) (w 0x2de00c8874816b 0x562090c6710ea1 0x59c267414180f2 0x55e36086288293))) (q (q (w 0x2b5a0acc3eb0b45 0x22720aecaa50a5a 0x33a018c03101ee 0x1c5431440cf8856) (w 0x18b4425874a82bf 0x60c458418f8aba 0x6e60438af08323 0x22cc0e1c4831419)) (q (w 0x6442541c79692 0x77625f84f483ab 0x5720f8c1ff1135 0xb0c31c415d8312) (w 0x80e1e1885483f3 0x13d2102c5710d29 0x231c3f742118756 0x340f58966845f)))) (q (q (q (w 0x20dc0aa82e50086 0x1d4445488750c9a 0x115435842418092 0xf1c358425788a6) (w 0x14d40aa425b8796 0xa164af898a84cb 0x147c2ce8ab506bd 0x127c42942998ba6)) (q (w 0x9740d742a18c5e 0xcbc51688748557 0xb0e17e873e8567 0x1d0216ac01910a9) (w 0x11c423542d78b6a 0xb9e56e849485cb 0xc1e00c802b0ea1 0x57c2a5430f92e2))) (q (q (w 0x2d240e1884482bf 0x5b43f64319946e 0xc8645c866e82db 0xcae0cb857d10ed) (w 0x21d21a3c2730f8d 0xdec5b343498c5a 0xce019811c86a7 0xfea0c3c18715b1)) (q (w 0x77c44843578cfa 0xdec41a41df96ba 0x90c0e9887086bb 0xd944dd41d383fe) (w 0x15da08bc1170236 0x8fa121c47d0906 0xd7e13d80bf159e 0x10ea02cc4ff00b1))))) (q (q (q (q (w 0x2464408436591ca 0x1d3c0c58b6e86e7 0x27442c843758a5a 0x22ba1c5c7ad0f62) (w 0xe445a54393946a 0xac00c8b1a8723 0x6401588748733 0x20521dbca2d073b)) (q (w 0x154a1e3c5cd162a 0xf441d743cb83fe 0x80e10183be875f 0xf860a6887f13b5) (w 0xf8e22c80dd0879 0x2e604b80b902c1 0x261411d8201121d 0x270a081c0970206))) (q (q (w 0x100c21c423b87ce 0x2a244c286a087e3 0x2c5a1fdc1630006 0x1643f743fd86d2) (w 0x285202cc0190fe2 0xbb4559440f8962 0x108e09b827e882b 0x2b82214c19b1531)) (q (w 0x2122216c4a900ce 0x10a42c1442f88ae 0xd044c7444595aa 0x115c2704449812a) (w 0xfc619783f088d3 0xada235c5390b49 0x11b607b81b105a2 0x270c21288511505)))) (q (q (q (w 0xd0432a442589ea 0x3e40194477889e 0x1e840b3875e88f7 0xc94419447d8f1a) (w 0x5b6084816c88ff 0x6ca240c4b11451 0xc5443941b384c6 0x12602481548907)) (q (w 0x1ee203dc63300f5 0x18ac2a0439b8736 0xc660c68318890f 0x2821bcc6a706f1) (w 0x18cc42340a18056 0x123600c84d68917 0x1602121c4850485 0x24a42634445888a))) (q (q (w 0x12c631787bc895b 0x55225bc62b1289 0xc8c1ab4317862e 0x166015805886af) (w 0xe9225dc019141d 0x21c1de43a58056 0x178403d44bf87d2 0x131e318895680f7)) (q (w 0x1a02050c0190141 0x18ac16b44cd862a 0x133e31a8b2085af 0xd5a172c47305c9) (w 0xac25d4357864a 0x6be04a81ae88e7 0xef2245c4570915 0x29d225dc8351456)))))) (q (q (q (q (q (w 0x103421644d785f6 0x139e1b48150885b 0x36a274ca290ca9 0x36e4e189e107da) (w 0x2bfa1f6c76d0f61 0x26f4324415782ae 0x4dc0ce44ed90aa 0x7860f082d88a27)) (q (w 0x1e411485470ffd 0x21d407a864d02aa 0xcbc21c42298ea2 0x5f60be895c8873) (w 0x1fda298c12312ed 0x28c1508b19133a 0x3f41df84910786 0x262c3c68193004e))) (q (q (w 0xac09d81271186 0x14ce3f6809702c6 0x14d604b84930779 0x11dc3f580dd11a9) (w 0x1f5c3bb853309de 0x263c1df819f02b6 0x228c01380fd0922 0x262c0da87c50e9a)) (q (w 0xac00c813b012e 0x17ec112803281bb 0x1fd401c83b50802 0x114422787eb08ae) (w 0x1fb427188550912 0x1b6406e80f10306 0x263c42584910786 0x262c01380fd077e)))) (q (q (q (w 0x25c1cf802b0032 0x56c0b181270276 0x79427584e28067 0x1fdc12387ed05fa) (w 0xf0c0138497115a 0x257c430883512aa 0x58c019837b15e2 0x4ec3eb80970032)) (q (w 0xa12019c1270f1a 0x1a8406ec023004a 0x230c04b813b0066 0xc3431189308067) (w 0x99c20f81990a06 0x56e16d806507b6 0x1cca112ca150801 0x28c0ad82250b36))) (q (q (w 0x9c122898b1556 0x20d41e083410686 0xcc249848f0a6a 0x4ec09388c30272) (w 0x4e406e4027812e 0x9c0b0813b1186 0xfec2984027812e 0x1d7c0ba878d1512)) (q (w 0x8dc14c40338fda 0x69c0e040dd8a9e 0x4b43f6415b833e 0x5d654687f2825b) (w 0x1ada112c25d08d5 0x159214cc3a9070e 0xe1e27084e50792 0xb0407580e312cd))))) (q (q (q (q (w 0x2d240e183aa8753 0x63e2da818e87f7 0xdd625e83f506e9 0x28dc5a481c31431) (w 0xfe41ab43f595e6 0x2bd403383e907de 0x1a2c40443578e9e 0x11ae29186ba883f)) (q (w 0x1be03782530d05 0x1fcc3f78a2f0fe9 0x1b041d842538032 0xcbc38b44778c52) (w 0x47c14a8118897b 0x13ae0f7887a852b 0x16212ec25d167d 0x9a44f785b30bb6))) (q (q (w 0xc14310821d05e2 0x19a10ec4a90a56 0x54286447f88fe 0x7b403a84cc802b) (w 0x9c6071827080eb 0xe161c2838d0a89 0xe360e881c90a1d 0x2152277cabb0f9d)) (q (w 0x7bc241453188ae 0x28245a783268907 0xac00c866e8a67 0x11bc1bb83d68a6b) (w 0x10341eb45399086 0x14e41a0844f06f6 0x3b418043d78682 0xc060998b231522)))) (q (q (q (w 0x11da1d8c6c30761 0xab60158019055a 0x28223bc2cd0339 0x10c419782ad1192) (w 0xeaa29cc5070a06 0x5940b989e3154a 0x4c43d0822902c6 0x1f5c29187f30276)) (q (w 0x13fc0f78b950a86 0x216c1b485590fe2 0x140c36f802b0c52 0x1fac2ea87f50a0e) (w 0x6426681e50a72 0x26a2114c7e9034e 0x1e8229ec5210a46 0x6141cc877701b2))) (q (q (w 0x1fb457a8163031a 0xf0c1138175053a 0x114426c82b48733 0xb5c2da84970bde) (w 0x156c1cc889b0fee 0x2e543f885531502 0x8a41d683c30a7a 0x14e43f585d50fea)) (q (w 0x1b7c0f282490a06 0x216c36087e9099a 0xac425872f0c52 0x8a60d385070032) (w 0xad609681271511 0xaa447880d10de1 0x25ac1ccc27314ee 0x8a40308a8f170e))))))))) (q (q (q (q (q (q (q (q (w 0x17743e281a70baa 0x17643f7866f0d26 0xaa226cc02b0032 0x7b453b8a2316b6) (w 0x133436f86930416 0x643eb82730cde 0x1fba105c1a70056 0x17743e285d90452)) (q (w 0x20c23e453980c2 0x13409e81310012 0x14e443a864d02aa 0xac00c80610416) (w 0x17743e285d50fea 0x82e3d085d90fde 0x1fc43f985231729 0xd04531895f07d6))) (q (q (w 0xefc1f587f28a73 0x21745ca83290a46 0x17543fa802b0032 0x1f142ec87ef034e) (w 0x29bc2e8453d8bba 0x14e429e87f10f76 0x1fbc2ea87f50c96 0x89c2ee87c50bb2)) (q (w 0x16841b4892e8a73 0x2e5419485210782 0x29e43f880a109fe 0x1b7c0f28249053a) (w 0x14e43af806b099a 0x64314885b0e2a 0x1fbc0d3864b0056 0x1e842ee87c50bb2)))) (q (q (q (w 0x2a3c11440a18416 0x1f142ec87ef0142 0x21c1cc40a18bba 0x1642f38b948417) (w 0x230a114c7ef0fe2 0xaa406888f107ae 0x19bc3498a770452 0x64314885b034e)) (q (w 0x1f5c13987ef0056 0x1f1405084d90276 0x17642ea87f50bba 0x1fb403088988453) (w 0x1fcc14e886b0dbe 0x23c4105875f0452 0x19bc388869314ee 0x136409d87d7161a))) (q (q (w 0xac00c81a70142 0x17643f785d50fea 0x44a050c5dd0f8a 0x2152089c75f02ba) (w 0x17a0bbc3cf02ee 0xac07b8777014e 0x82e3f6814d0032 0x17e00c816d00bd)) (q (w 0x156c2c589a304a5 0x1a142a2850f0fee 0x1fbc01484ff033e 0x17c3bb81bb005a) (w 0x18a4388885b0e2a 0xda400c802b1096 0x20c3f9820b0fda 0x17c1bd87f080bf))))) (q (q (q (q (w 0xf0c1f583e507d2 0x20c4c783c1077e 0x25342a2405f8012 0x18a442d87150a1a) (w 0x1fc20ddc01909fe 0x219c1b481bb15e2 0xac04187ef07d6 0x82e0418af08377)) (q (w 0x15e408e83d908ed 0x14cc4aa85510842 0x27cc3bb83271406 0xf0c1f483b30fda) (w 0x1fac00c83df0416 0x940dd80830a06 0xca41a1833b0036 0x216c4638b128417))) (q (q (w 0x82c3f884ff0c52 0xd0c3f781bb0fe6 0x64015805f0652 0x219a02fc7eb0012) (w 0x1fc41e181ef07fa 0x1edc3eb85d110aa 0x6401580270276 0x11641a187ef0a06)) (q (w 0x80c3f580f10eee 0x6143bb87ed08b2 0x1e844b280f102c6 0x20c00c802b00be) (w 0x215202fc7eb0012 0xf9c3f68033101a 0xce1e180190056 0xcc14e85d704a5)))) (q (q (q (w 0x212c38888670786 0x1eda019c0190056 0x176c01980838d12 0x7bc0a9815e8067) (w 0xac1b480190fae 0x2401980830fe2 0xadc1668b928067 0x1ddc13480f708da)) (q (w 0x21b4327896305d2 0x9c3d0866f03ca 0x1f5c3af80190056 0x2540da82451706) (w 0x254c2e840838012 0x2d4a019c0330106 0x193405b4083812a 0x11f43d0806b02aa))) (q (q (w 0x20c3db81310276 0xcc3af80090056 0x1e82041c7eb00be 0x4c409d847d005e) (w 0x1edc1ce864d0ebe 0x1fac02f80330056 0x1ddc166873082a7 0xbbc0128963056e)) (q (w 0x21d41b4864d0782 0x1e842ed87ef162e 0x6d45c181e5004e 0x20c3f88153012a) (w 0x2402f875f0066 0xce00c802b0fd6 0xca02fc41b0231 0x20e2ee8003000a)))))) (q (q (q (q (q (w 0x3220a9c5dd0065 0x108402f40c9859a 0x6ee001868880bf 0x6d40fb8259047d) (w 0x59418c81728407 0x70c108420b88fa 0x7160cc81c48387 0x13d2108c2230aa5)) (q (w 0xd5a111c4f7167a 0x2aa445b418b8316 0x2b5a108c1ff0422 0xeaa114caa50756) (w 0x94e55884a716aa 0x13da174c3530ba1 0x115c21e431988ca 0x74438433b865e))) (q (q (w 0xf3415040238046 0xd5e5238a7e8687 0xe660fb821d0851 0xada1d9c1e50479) (w 0x3dc0da8281026e 0x14641df4137800a 0x2541e043d7848a 0x16921ecc37b0682)) (q (w 0x166459b43d787ae 0xac00c878487bf 0xede22e83b687fb 0x1aac13784070b61) (w 0x130c38387091302 0x8540e7858b0ade 0x1f241a780450022 0x19bc4678b07046a)))) (q (q (q (w 0x1d444b8862910b6 0x73e27f815f0712 0x1c7211ac02b10bd 0x2d32137c62d05fa) (w 0x18cc272438984e6 0x7a425480da880f 0x6c01d40db8476 0x6e227811d0522)) (q (w 0xef201dc0d90eed 0x9b4171411d87ce 0x12a414d41e985ea 0xdec11c88348477) (w 0x1b457f429194f2 0x1be1e8806e80db 0x1fca0a4c0190291 0xbd63fb87f1031e))) (q (q (w 0x8a20e1c4850385 0x106e0b9816502c6 0x111c27983c30399 0x183424b84a10d1a) (w 0xbd42da894311ae 0x17743f581c30fea 0x1c4439e826d0f8a 0x212c38e8b1f107a)) (q (w 0xac20d87f30e9a 0x71c3fb82fd02c6 0x1e340b9816508fa 0x1e413241c38032) (w 0x70c3eb40798032 0x23600c808c8387 0xc820e6c22f0fe5 0xc541a38273045a))))) (q (q (q (q (w 0x64270422d8032 0x99600c85f2845f 0x17ba18ac0190be9 0x642f843218032) (w 0x108600c858e8837 0x1642214c0190c21 0x6430644478032 0x119600c84e288b3)) (q (w 0x165223bc0190c1d 0x6432444a18032 0x133600c8838894f 0x1b8226cc019109d) (w 0x643a644e18032 0x139600c862889c7 0x20da279c0190f8d 0x6458645338032))) (q (q (w 0x14f600c885c8a73 0x2a122a0c01913e9 0x6442945438032 0x153e00c871c8a97) (w 0x2c5a2b7c0190f65 0x642b545778032 0x15e600c887a8ad7 0x1d52262c0190989)) (q (w 0x6458f457b8032 0x160600c88688aff 0xe9203ec01900f9 0x6402543a58032) (w 0xd1e00c83468097 0xaca120c0190481 0x640af42b38032 0x11a600c846882bf)))) (q (q (q (w 0xe2a1f0c01907c1 0x64276438b8032 0x48600c812089db 0x135a0abc01902ad) (w 0x6423544d78032 0x160e00c8b4c88d7 0xe1a0fcc01903f1 0x6403a43878032)) (q (w 0x13ae00c84ea80eb 0x14c20bbc01902ed 0x640e745318032 0x6600c8388839f) (w 0x152a1c4c82f0ae9 0x8045224575879e 0x1fa2045c0030116 0x13fc59642018aea))) (q (q (w 0x1ff43ff857589ca 0x148c583458d8056 0x1f7c5ca87c28b1f 0x9cc02c45918fc2) (w 0x1f122cac7c50b27 0x165e3f787f1172a 0xb0a2ccc55b08b1 0x11344ef459d893e)) (q (w 0x16960c188f0889b 0x45e192842b022d 0x14642c283950775 0x9141f58a7d02b2) (w 0x9843af41598112 0x152c1e183cf0b4e 0x234c01c87ed0a6e 0xac2be84970952))))))) (q (q (q (q (q (q (w 0x114411787ec8073 0x1b6424b84a90072 0x27ea01cc02b03aa 0x4b401c432587ee) (w 0x15f44698537064a 0x1f5a01cc4b50952 0x16cc281889b0b26 0x2e142958b7f0436)) (q (w 0xe62be80390c42 0x1f5c139856f0fe1 0x140c55680bd0f6e 0xe4145830505e6) (w 0x15bc28b87b6864b 0x86c17982730fe2 0x87c2be83250b42 0xc143eb80390516))) (q (q (w 0x154a1cac0390516 0x15f42d0821b0a2a 0xa2c10f8395064a 0x7dc00f40398072) (w 0x15a4214401f832e 0xa9400982a2832f 0x98402d80aa8027 0x87e22b84c68437)) (q (w 0x1fb2130c22d07c1 0x4b2145c77709a6 0x94411942a38952 0x53c59d863f0342) (w 0x8ce25481728343 0x20bc128c0f10011 0x2d405b42a5844e 0x2de17a87f4816b)))) (q (q (q (w 0x1fda022c0450751 0x15742ba42f5936e 0xe564ae8008864b 0x1fb21d4c1bb00f5) (w 0xac028442b80fa 0x134e3d284f080a3 0xce22580bb0065 0x82a111c4ab0445)) (q (w 0xac299420b825e 0x1e8410580d10a2b 0xac05a40338066 0x9424983c0816b) (w 0x2ec083801d0417 0x1d6441640338066 0x1fb429887f48177 0xbd43eb41078056))) (q (q (w 0xce225803285eb 0x196206806509a5 0xede3bb83b70fe9 0x82a225c1390065) (w 0x112c01989cf0126 0x24e2da88408067 0x272105c1830451 0x27745704229938a)) (q (w 0x57a225c3230952 0x134e29f802b037a 0x16c228bc9eb0b45 0xbc228cc50d1266) (w 0x12ac27d452b8c7a 0xdec46e8b328a63 0xdec4ca45339262 0x15a623384a68a6f))))) (q (q (q (q (w 0x1ddc3af816b0f41 0xcfc27087ea82d7 0x17643f5433f8652 0x14341a683208afb) (w 0x115c203434d8a4e 0x149e326839c880f 0x12da0eac02b03a9 0xb5225bc49f05fa)) (q (w 0x104c56042d58056 0xfec3b44413833a 0x1e040b48167102a 0x13320b3c7970f5a) (w 0xac15044cd8056 0x161627f88228543 0x88a253c02b094d 0xac11841898312))) (q (q (w 0x55601581548447 0xaa2118c02b054d 0xac31b42a78056 0x164e01586468553) (w 0x1d1a26cc02b09b1 0xac27145a18056 0x139601584e489c7 0x264a188c02b0621)) (q (w 0xac29e45a78056 0x150601585408a7b 0x1cfa2a5c02b0a95 0xac3bd45a98056) (w 0x15de01585768b5f 0x1602263c02b098d 0xac25845818056 0x133e01584ce8963)))) (q (q (q (w 0x137a2dbc02b14e1 0xac0a444df8056 0xb5e01582d68293 0x57a159c02b0565) (w 0xac1a4415f8056 0x13b601584ec8693 0x55a090c02b0241 0xac0fc41578056)) (q (w 0x9c6015827083f3 0x232017c02b005d 0xac0bb408d8056 0xd0e015834282ef) (w 0x1e20e7c02b039d 0xac1c440798056 0x63e015818e8713 0x87a2cec02b0b39))) (q (q (w 0xac100421f8056 0xc9601583248403 0x502161c02b0585 0xac2ba41418056) (w 0x68601581a08aeb 0x4a05bc02b016d 0xac2b440138056 0x1f5c29380488057)) (q (w 0x1716218809e8ad3 0x44e544811308f9 0x17162ed85c515ed 0x17263eb857f0f89) (w 0x5cc23e83f502c9 0x14c52243f582c6 0xc1be879b0b8a 0x14744d245cd811e)))))) (q (q (q (q (q (w 0x23c2e6824b1486 0x1a8a047c37d0006 0xd4a28ec0e9118a 0xa843d845cd8a06) (w 0x1d922e8c7a70f0e 0xbc3b3875b0a7a 0x25541ce864d0ba2 0xca41e184d5081a)) (q (w 0x5bc41a83bd0496 0xc26083c1023a 0x13409785c506fa 0x23c3db85cd0272) (w 0x1ae42af8370805f 0x1f0c3218aed02be 0x13bc3e787d10dee 0xc1c07a80e901c2))) (q (q (w 0x1abc48687d481c3 0x14d4327804d025e 0x1edc2e685c5027e 0x1ad429e4371811e) (w 0x16440d386430a4a 0x135600c87e30fbe 0x1fac1b880df0fe2 0x1cd40aa800d01c2)) (q (w 0xe7427185150c9a 0x23c3db8041073e 0x171409f85cd005e 0x1eac00c879e81c3) (w 0x9d415343718f3a 0x1f8403b81a709aa 0x1a4c13083e10fbe 0x1de27187350a6a)))) (q (q (q (w 0x1e5412681e90341 0x53c26a804b0fc2 0x10c403b80df01ca 0x233c3278735013e) (w 0x1f140b3853509c6 0x1734017837101c2 0x1edc2e28041073e 0x4e409f812f011e)) (q (w 0x5a41f487dc805f 0x8b4035878b0eba 0x4740b7404187c2 0x134097837d0982) (w 0x4fc02040778272 0x23c3db812f077a 0x1e6c3f587c501d2 0x1714026837d005e))) (q (q (w 0x13f453d89548083 0x9bc49b83530f62 0x6413984e30f56 0x59c02087870f3e) (w 0x23c3db87c500ee 0x20d409c813f025e 0x1062e2804d06fa 0x242c3d888950f4d)) (q (w 0xc3c2d8840312aa 0x155c27e855b0976 0x6413987ab06a6 0x20d4029808f0f6e) (w 0x1e7402083bd0786 0x1e1c026837d0b8a 0x4fc09c879f025e 0x1f0c473857880a7))))) (q (q (q (q (w 0x100c37d851d0dee 0x1edc003895511a6 0xf041948835011e 0x1e6c3f580530082) (w 0x1714026837d005e 0xbf42bc4007827e 0x1bdc3c487c30faa 0x3a428a40778f6e)) (q (w 0x23c0038077013f 0x14c020813f025e 0xdf4017879b0fd6 0x552003c5c5009a) (w 0x146c1a940418a4e 0x13401783c1000e 0x2cbc004400786fa 0x216c272402f800e))) (q (q (w 0x272c12b404d960e 0x14e0718435139a 0x1fcc3d0806d0ebd 0x204526406d8fde) (w 0x23e554823e80ef 0xe74361806d0fd1 0x176c04a80910102 0x15a2070c5dd0fd6)) (q (w 0x24407087a10226 0x672070c0610102 0x80c05f835f0a56 0x254c10840e3836a) (w 0x714169819d043a 0x8fc040801d01c6 0x59e0da80e103fe 0x140c10882eb0b9d)))) (q (q (q (w 0x59c2ed82b70bae 0x7fc11f80e3038a 0x6d400e808101c2 0x9144f6828081c3) (w 0x1fd404987f681c7 0x75439784ad0fde 0x188c2ee85db0127 0xb341678293052e)) (q (w 0xc55580e30572 0x259a0b3c1b5000a 0x250417d8073058e 0x1fdc156877705c2) (w 0x1f5c3f487a106b6 0x1b4429a864f0fd6 0xda404987f5073a 0xde431185870aa2))) (q (q (w 0x9a448f828d07f6 0xadc2eb89530bba 0x2c58181670bb6 0x221c141824703ca) (w 0xc55580e3038a 0x384122800510e2 0xd8c2cf4093836a 0x13c4226854d013a)) (q (w 0x4844b987f4813b 0xb9c15b840304d2 0xfc0ae820b059a 0x2741f983450052) (w 0x176c03b8199048e 0x8ec16d85dd0bae 0x140018aab01c6 0x24c0da80e110e2)))))))) (q (q (q (q (q (q (w 0xbd42bc87d68053 0x24c11d80290956 0x21c4555800501c6 0x38412381e50006) (w 0xc4c3d04003836a 0x34429a886d0fae 0x384438800301fe 0xd6c1db4029836a)) (q (w 0x5941ba88850bb6 0x344014816302d6 0x1fac07b802501fe 0xe0708003020a) (w 0x1fc2012c36f144d 0x2c1400440299292 0x24e12f87f2807f 0x113a04eca9105fd))) (q (q (w 0x156c2ba40e181a2 0xcbc1d8839c81c7 0x416349853481ef 0x19020b3c5090b59) (w 0xb414a40d381a6 0x41453b416981f2 0x29dc08682a6820b 0x11d4407410d84e6)) (q (w 0x4160d3810482df 0x52a0ccca230ad9 0x49c096414b88ea 0x6820dac07f0343) (w 0x40400b807f0296 0x11d40da414b82c6 0x4040b1814b052a 0x4040b18161002e)))) (q (q (q (w 0x113c24784f4802f 0xe4427b414b8202 0x278c14e822303ca 0x58c29a88cf083a) (w 0x19e1bf806700c2 0x1edc03085dd0095 0x278c14e813b0122 0x14d446784710756)) (q (w 0x52c04887b700ce 0x1fc1bf81630042 0x1e3200bc5d9002e 0x582010c75f02e2) (w 0x5e0808163002e 0x47c1b385d503c1 0x11e42ee833d02d2 0x2a2407c84af005a))) (q (q (w 0x5c0b180a702e6 0x19e455816308b6 0x17743258a810095 0x233c11181e50bb2) (w 0x92403081310a6a 0x29404087b70156 0x58c0b9884300ba 0x19c54480a7005a)) (q (w 0xcf44a8404b802e 0x17402d8327033a 0x76c2ee82d880b7 0x32c02d80ab0baa) (w 0x12c0b48119023e 0x5cc54480f9005a 0x5c0b18067014e 0x16e0c5816a8097))))) (q (q (q (q (w 0x14b427a405d82ca 0x5ac544847d08ea 0x12c1b0801702c6 0x29c0c5816480cf) (w 0x19e00b8067005a 0x5bc02ec01700b9 0x33c27a407f82c6 0x11d414a811900fe)) (q (w 0x140b1805d01f2 0x2843db400580ce 0x175416c81db0dd2 0x3e408f81690bba) (w 0x2a24053806702c6 0x125202ec017000a 0x1742378863072e 0x5c0258005014e))) (q (q (w 0x1044002c05d0886 0x14452401782e6 0x210c0c3404b82e6 0x12c07780c5095e) (w 0x5cc05380170966 0x4ac0b940179512 0x12c02a80088097 0x13d200bc017000a)) (q (w 0x5c255816308ea 0x11f2025c01700b6 0x12c02ac16507f6 0x1600288c3002e) (w 0xa7200bc2f50afd 0x1dda025c2490b46 0x8f43db40218042 0x17612f87b680b7)))) (q (q (q (w 0x10a2033c11707dd 0x111c0ca84dd0426 0xf4c2e086ad0842 0x1814210407f8b7e) (w 0xc8403f83d509be 0x1c4439782c1057a 0xc1c0ea83fd11b2 0x65c18f407f88ae)) (q (w 0xb2c46d869705f6 0xa1c14484768103 0x114c1b240818102 0xa9a048c4050b76) (w 0x1443498061136a 0x1a641fe40518a6a 0x4429e40a185aa 0x9643db4011801e))) (q (q (w 0x2ae0fb87b6814b 0x8c2062c1d30f6d 0x8943db40cb833e 0x93c0398154819f) (w 0x1b044e583c90872 0xb54073886d0d9a 0x14d427184e5094e 0x1eda073c32f0566)) (q (w 0x1cc1f040ef958a 0xb040d586750c76 0x1a4c139898d054e 0x3a433140f98a6a) (w 0x7e12c801e8203 0x145a08bc3d505a9 0x2a40ac411984be 0x2a61f5808904be)))))) (q (q (q (q (w 0x1192095cb3b0c7d 0x1faa0a5c3c5093a 0x1f140acc5d9013e 0x41c2be41698bb6) (w 0x5c63f6816f82ea 0x12a444782f51285 0x61e26884970956 0x5020c5c1c70ebd)) (q (w 0xee20a0c39d0c9a 0x17a0cbc33907ca 0x277c019805f805a 0x65c2578861005e) (w 0x2d7c089403386f6 0x10ea089c163029a 0x1b442b580d1080a 0xe7426f80c90e7a))) (q (q (w 0x16840d9819d0a72 0x15aa0cbc5b508ae 0x16d429c84df0e7a 0x1f1407482730122) (w 0x1fcc1fb821b032e 0x16841a580370fee 0x58c24b84af096a 0x115c0a68a89014e)) (q (w 0x1fa400287eb0fda 0xc2c5c5819c806f 0x50407c41978536 0x138409083310812) (w 0x16d413980e908ae 0x176c3e281970fee 0x2a2400287eb0a0e 0x70c01b87e90fda)))) (q (q (q (w 0x5a43eb87f5029a 0x17c00441218a7e 0xda44ef8a49092a 0x2a3c0a083ad01a2) (w 0x53454480a702c6 0x143f4839d0d86 0xcc420480f880bf 0x1f1407484e1150e)) (q (w 0xe74368805f0bb6 0xdc097812102ea 0x1f5c29f85070fd2 0x1fac3f684570386) (w 0x5a40a687f5000a 0x70c00281630066 0x5340b48a89014e 0x11cc34684f48067))) (q (w 0x176c3e280e904e6 0x12ac3f587d702c6 0x1446b814d0386 0xe1a019c03302d2) (w 0x11a42be403784ae 0x5f892e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,1058469619772547207),(2,1761313),(3,1695883),(8,58830784421895),(9,767611684168065468537604784168),(10,7261360160768925175141195976376392),(11,1135009371148214327),(12,58827831959599),(13,4381532852081048213366829793575056),(15,8892366574258851537069),(16,85772108693537),(17,1058448728514551943),(18,13355924648407215857675),(19,13892968607),(20,128655343083563),(21,544988887400054809),(23,129207381909638),(24,6752269527285920596103),(25,1117021915707818015),(27,1010265462141119307110360383520),(28,139104395567159),(29,83566574952471),(30,2515296122368783587787465577086982),(31,6161933183980342984842),(32,2147737614),(34,2454386986278150071790719528525839),(36,1288061931168718862),(37,1062963870932803631),(38,58830852251686),(39,8633913992795529773222),(40,4746544413844701197895758948589590),(41,6774564996098088503714114320130071),(42,123705662603297),(43,76473450479738993033724076),(44,128658296438834),(45,792727004046802990),(46,132503030603822),(47,12987548280909602758688),(50,68010047315152665858064526),(51,557139818541522605079736270993),(52,12322888955985366491143),(54,100954161410891702050938959),(55,34155954825249060334985233),(58,3800385095994014294027),(59,1085463728604979335),(60,43433863675935),(61,1035928528602734689),(62,9150666050926625734753),(63,309521583996820999609073983521),(64,63140865398117378243453527212329074712),(65,13893034119),(69,8671005642625087955083),(70,62129386946608),(71,76171182131347187582714022),(72,4612122915425703313430),(73,97318524297328),(76,1058442131310518414),(77,1666400589724663858),(78,6457081089160434098314),(79,47832447057951),(80,72844274430684240670031904),(82,132503030833198),(83,123155906756641),(84,5111763977948954719380881364197521),(85,102815948431406),(90,47834259308566),(91,1135043461647253564),(92,932341340871843987),(93,9298276029016866521177),(94,76473708761182573218447534),(95,1085468127255675049),(96,9335174030111238922385),(97,10183021592041931055122),(98,1058448728111824942),(100,55315034689386229911437448),(101,1396207697464320022),(102,100065759387671),(103,1121528812326428718),(105,14942002325038624227334),(106,851282596235452572),(109,139104395993248),(110,4766938248330156740082952647827598),(112,972895731106496535),(113,130299309383722),(115,31133418919791602167971871),(119,1058470170803527726),(120,87421443252359),(121,129207784300683),(122,3416427),(123,463918595677175822),(124,20106642437638784940331754355576422406),(126,932356186829086879),(128,11437373171306787553311),(129,8670902060383414247575),(130,463903200970727471),(131,1117015858729320480),(133,136904298930380),(134,11437247068317057032217),(137,1085491220018634783),(138,1139534415279677585),(139,508960090112991264),(140,1085497266796880017),(142,1085491219147604110),(148,76473450479738993235148974),(149,16624648679265192862998538),(150,123155772473377),(153,788217356233130129),(155,626464157661498782072014315655),(164,43432789909521),(165,12987070831176561827872),(168,1504317179809054790),(169,113811735593098),(170,157232310509582),(171,4169428079254035374094),(172,126997284257823),(173,765690008891220007),(174,132506251927705),(175,58830449360938),(178,86871888822305),(179,13651113089833116254247),(181,86871620321313),(182,123147517157401),(183,74962256293717062466674720),(184,9150666051479133601824),(185,123155906789409),(186,131955220553809),(187,436897547668365329),(190,824246153520488583),(195,1711491568291496057),(196,123708950945945),(197,139103321661456),(199,563016481458970684),(200,1139534414675697817),(202,222104838832168),(204,503669413082284387587133374349276860506156),(215,932341891634372743),(219,1117021358502240355),(220,1058460275534192785),(221,8634008573885799587975),(222,15705358435),(223,172630640910381),(224,93469629595694),(225,102265185861665),(227,139103321661585),(230,13208949747138566045766),(231,307042076919425948391274004518),(234,413),(235,1139534415279677597),(238,1139534415279685789),(239,1139543212648169641),(248,9335137998015013806255),(250,17531121683048928624328710),(252,544999332492271641),(253,132503030800430),(256,927794855726546961),(258,1139543212648308924),(259,1139547061341659341),(260,132503232192558),(261,132506251944089),(264,9298240006267967332527),(269,72845455256526777952116872),(270,1139534413333717165),(271,4464621029226963460152),(273,1360113478899417102),(276,9150670557827942711495),(277,6494001589552519897103),(279,1585320401323098144),(281,1139532212364083233),(282,544999334170386520),(285,1139543212648308917),(288,264937304471315608136763826194),(289,1139539913442271385),(293,8486466158039661658246),(295,3210107309380807507974),(296,716156463190515850),(297,136905372737696),(301,1837530776011939919),(302,9335137998015349252265),(306,1693419988130136120),(311,563012079788113949),(312,11437373171306787553299),(316,1531932),(322,62569216913475997873062026),(325,123155772538913),(328,8670987641972218798255),(332,826975986208326555370187718726),(333,1139543212648267957),(334,131951059410991),(336,563003285104230429),(337,1139532212229767201),(338,48060446690969484299477039),(339,1396146124410372118),(340,1288077324331507737),(341,1085463728806281351),(343,71032730767543314557501601),(344,886441239347312065718925451362),(345,463919145969901590),(346,15033565217),(353,563016480049291293),(356,2103172047373022330904),(362,53332220182560),(363,68727597793372),(368,1414163272303001642),(369,172627352576050),(370,1139539913442271447),(372,1058470171139063982),(378,138550948626493),(384,8892118861434395500689),(387,416),(392,1288072926284996625),(393,1288061931168718870),(394,1693419987324829752),(395,1288059732145463310),(396,1085491219214500000),(400,1693419988130267224),(402,563012083009773610),(405,9335169526511208628397),(406,8276050094276458852956317082550282),(409,9298240006267967611082),(410,25994783138088232987738118),(411,9335151511563212128465),(413,103367622153040725921095702),(415,8523328116583991533599),(417,4612194978516896579613),(419,3959873578),(420,28723617905),(422,113652235457531251960594505),(427,1139543212648005808),(428,9298244509316563935374),(429,126458200178759),(430,129206509445262),(438,901257829322032526695904673803),(441,1053968771675086944),(442,1121520013012082833),(447,123155504037921),(448,129206240559238),(449,1053957225595887754),(450,1630361895557537869),(451,123323420671523352985853984),(452,11142617126028152455182),(453,911200040096166688525549699102),(454,1612345298024603689),(457,1139547610023583904),(458,6752228994339048661130),(460,1139534413333651629),(461,15906554061),(462,428),(466,8855085730906832756774),(468,579425459257975626493840007265),(469,15101305032),(470,1504246261309063182),(471,12322933991431280402446),(473,792729752825872427),(474,9335151511563212128460),(483,1080987069696835665),(485,1062978719843836079),(489,13577366650333038387277),(491,72845455409661261185933454),(492,1058464123825021063),(495,72846525437937515333279914),(496,30238650318862),(497,12618009843414642122777),(502,9297870661063897899023),(503,123709286916241),(504,12618523262569463603279),(506,932341340737601569),(509,15100747921),(515,12987052816778589241376),(519,139102583906509),(521,9334894775044209459368),(522,103916399624367),(524,1121528813467541680),(525,1693419988130267192),(527,75264524637605817443016904),(528,1657386792527921232),(529,1139531664219070610),(530,1139545411000434848),(533,9150666050929377599622),(534,9335137992516717666508),(535,113643491678320666228826199),(540,12618036865563303231567),(542,1540279456911376406),(543,1540278906820018198),(544,3099395317538511470598),(546,8855504637148823773366),(548,968387733096882311),(549,1139543212648308937),(550,120960843432138),(556,1711436585663037500),(560,1837521980254421017),(562,1585320401323032608),(564,12987052816778924843040),(565,299615645461887276137289482254),(566,824256599686324359),(569,1116992773346967574),(573,65289927264466360981422215),(574,86871888756769),(575,8892389116998886039767),(576,139104865886413),(577,91277847448039477437923375),(579,13872514559909296537625),(580,138548934877277),(581,36574286124867380379582496),(582,1117019163707097185),(592,1657386792259289136),(595,53332488683552),(600,563003285641101341),(603,37783396411920545747304477),(604,9187491980133442781341),(606,108203325476540737525571663),(607,1013423729169129617),(609,37480832969660159670714408),(610,7140032177226189398194071995605024),(611,544997684231733304),(612,129206576603334),(613,12322888959833724805134),(614,30790016974870),(615,508960090113040416),(617,126451018448938),(619,14020088509751536082989),(620,544983387359035417),(623,544988887400505424),(624,396364600662482975),(625,420),(626,424),(627,1504317188130594886),(628,76473708761182023060177102),(629,58827899101231),(630,76169927396920719559032864),(631,1053968768856514614),(633,3959832618),(649,1139531664017686696),(650,2147737622),(652,7505377983709173423876106913333298),(664,1013428677374115997),(665,9298240006267967496327),(666,432),(667,1139539912771100814),(668,3383355),(669,9335169526509195460789),(670,58830784872486),(672,7785431122),(673,13577312602188029493265),(676,10537222278),(677,53332488618016),(679,4027015218),(682,584378731421040985658298343599),(690,1837537373954220104),(692,102256729120782),(695,481918149437308975),(698,59380809392170),(699,58830784905258),(700,4027015210),(701,871584748658467005220858331168),(702,1892438),(704,508963937799495697),(705,58827831918639),(706,1080992560946405475),(710,8634112167667311427626),(711,13208413754460539248678),(713,68727597629496),(714,1053968768856653883),(715,13208922725544895512623),(716,1711498158918238268),(718,563016480384835613),(722,9150598470542459920441),(723,563012083009781840),(724,68727597662268),(727,544988887400448032),(731,1080977166776893528),(737,112443752373287389384572978),(740,12483739708),(744,76170591488721168286089246),(773,65288746528717261354746001),(785,139104597319868),(787,9298240005718076661856),(797,216055242899462),(799,213308745809960),(800,222652312666118),(801,224851335921670),(802,224853617901608),(806,3514655),(807,3547451),(809,96768432947246),(810,1053963273178300620),(821,220455571390504),(825,3186983),(827,3350823),(828,788217906391597191),(834,13356005721448725102666),(835,13429788193594314203180),(841,3547447),(845,96218677321870),(849,1288077325875019807),(856,224306009833544),(857,13208413748962376736809),(862,1139539913509298381),(864,3481935),(865,3514703),(872,3514711),(875,111227595520068409375907920),(882,623996742093032377856596467912),(893,134704537428114),(896,13577312604388730871887),(901,200666509836360),(903,36573880323514957748928556),(905,932356185352691847),(906,3481963),(909,12987052816778052313120),(922,3449191),(924,596756620066319953411897024646),(925,1085491220019650705),(929,13208332681418425950255),(930,1085481323139809415),(932,3383667),(935,123708816728209),(952,11142315338119512449038),(956,9298275989428407902297),(958,1117015867252736089),(959,87421443301514),(968,129758144512207),(969,9150593952648576835612),(1005,72846488503903778604712080),(1025,114852565094405883485233181),(1030,12281716825),(1048,100949475365906288218857546),(1053,9150621011627119288416),(1054,3449209),(1056,13872496542763753201720),(1062,1697889498870243350),(1068,129205167022126),(1069,3481959),(1078,3547423),(1079,61147003124512628533347499552801423432),(1084,1013430876934234265),(1086,1040445326933483655),(1091,1013406134097330321),(1092,14020088512500382261301),(1095,14832074848),(1096,1139543212648366288),(1097,1139543212648317130),(1101,1139543212648317098),(1103,3514721),(1105,3449143),(1110,123709890896079),(1114,3481903),(1119,130307229155533),(1120,10671505542),(1121,1302662),(1123,13208413754460270772294),(1125,1288059732078338073),(1127,3547439),(1129,16980353224),(1131,129207717511373),(1133,4427475311459307946008),(1136,213310893555784),(1144,136351656902713),(1149,10671440006),(1153,2744607),(1161,13208413754460270542886),(1162,11437373169657520209951),(1163,1053929181136314398),(1173,96217938935951),(1174,1040445877024596103),(1176,9298240006267967496396),(1178,846779546498138282),(1179,3449203),(1181,9298244509318241452204),(1183,623996742093032377854448730280),(1189,846779546699481258),(1191,2040035),(1198,824246703410520199),(1200,129207381917903),(1203,1918659564040838266886),(1204,87971601694743),(1206,1135043456143368222),(1208,3416435),(1209,16912425077),(1212,1761334),(1214,9262120990),(1216,213856219643910),(1222,1396148323836420118),(1227,1013397337601654926),(1233,1139547610761756872),(1235,1053944579131490446),(1237,1139547061006074068),(1238,113810124955694),(1240,2039894),(1244,896344759624742151614636867626),(1248,936862535503962271),(1249,139103322112160),(1250,132506990485703),(1257,132506923581645),(1259,1630361895557636173),(1260,76473708756678421285077164),(1266,9298244509318174744777),(1268,10551929453568162258958),(1278,13577348635934797389872),(1279,15906521293),(1289,1414199006430904349),(1291,12987016787981905813536),(1295,9150634522432981614804),(1296,824254950418817166),(1298,76473708756678421285118124),(1305,139103321948277),(1309,1121528814205796553),(1311,824246703410585742),(1312,1085463728873414798),(1314,8486322025257252274310),(1315,1139543212648112304),(1321,1013430876330262673),(1327,96218677100583),(1328,9298240005716868702286),(1330,1666395640378646583),(1331,113811198722191),(1335,12550488198),(1339,1396148323836420134),(1343,1139543212648104124),(1344,129207784546474),(1347,12617969311018801094687),(1348,123155906691105),(1351,113260301246479),(1352,788217906391621767),(1353,842269349062525062),(1354,76473708756678421285077169),(1355,1139547061005811892),(1358,74962293182675219765354664),(1359,108202698242195238399959087),(1360,100616522227758),(1361,8633913987295756763182),(1363,1892406),(1367,100949475365906288218857486),(1369,102816149790890),(1375,9335151511563211866284),(1381,788223404620783751),(1393,1139544862318485692),(1398,13355929156955920621615),(1399,139104060145757),(1400,129206576603278),(1403,1499222),(1427,1396207697665654839),(1428,1842038771873669164),(1429,114363102445583),(1432,932345739992227975),(1437,1751930493697449994),(1443,1139547060267384985),(1451,1121520016233693344),(1454,1139543212648169648),(1466,96768164479022),(1467,3288653839),(1475,113259361722383),(1481,98967926169768),(1482,13208350699117684908079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac2018457150d 0x48624085d90caa 0x1c6c358845f070d 0x72c00941418296) (w 0x19dc594841b14ee 0x16d426b85830282 0x17c090401384e6 0x4c3fb839d0da2)) (q (w 0x138c45185db0f8a 0x75436c872f0e7a 0x1f5c3fa87f10fd2 0x2cea009c5070066) (w 0x2384024831300e6 0x1fb4009816e80bf 0xcc400c80f88027 0x3a454384e10812))) (q (q (w 0x143f5839d0da2 0x143f58457154e 0x1fc43f687e90026 0xcc28387d70fea) (w 0xf0c19f8b2a8027 0x1fac083845713d2 0x4c29a886d0bb2 0x3e63e287ed0fea)) (q (w 0x24b42a441218bb6 0x4840b98a8907d6 0x4860098007029a 0x16cc20784b50769) (w 0x148403f83210fee 0x4040b9819f0a3e 0x176c3e280f9067e 0x75422b86930e5e)))) (q (q (q (w 0x1fcc2ec87eb0a6a 0x1f5c3fa87ed0242 0xcc0a685050026 0x39406f86428027) (w 0xcdc4e1407f8a2a 0x36e25480db084a 0x3e608989e50755 0x13d4226812f0705)) (q (w 0xc4a089c4ab09ee 0x1fac1ce80e90c9a 0x176c3e287d70bb2 0x6ac00783e08243) (w 0xb04080863f0ce6 0xbec27184cd1146 0x2dc139801905ee 0x1f5c3fa87f10fee))) (q (q (w 0xcc28380db01f2 0x1fac07481630026 0x176c09087c5000a 0x624529816a801f) (w 0xecc3db401382c6 0x4862f2851881f3 0x1c4422f846310dd 0x1c6c22f886e825f)) (q (w 0x5a61e684cf142e 0x151a073c0e70fd5 0x1eda0b7c1eb0ac6 0x10b432a41978752) (w 0x10820d0c4810952 0xc320d5c3850abe 0x8ec53f80d50656 0xa4410040d58896))))) (q (q (q (q (w 0x188404984970ebe 0x15c42c4835714fe 0x6ce17985788127 0x2f444d81e50126) (w 0x24e00787d70a06 0x23c42ee82a90fd5 0x2f61ce864d0eee 0x83428a812b0591)) (q (w 0xe342a28575008e 0x4ae14384e30e6a 0x130c1c2838f0b5d 0x2f4084812b042e) (w 0xc1c07a87f5050e 0x1fbc2718735071a 0x39c3f440bd801e 0x39e3f783a90bba))) (q (q (w 0x119c07384eb0f6d 0x1f5c007877711e2 0x16520dac7f10fea 0x11a42f487eb0bba) (w 0x75436c87d7094e 0x172409b807a838b 0x2bb43db81c5092e 0xae418380f50fae)) (q (w 0x1f5a09bc7f1037a 0x9b402c41d3837e 0x275c0e984c30b72 0x2f40da8137038a) (w 0x24c0de87f1071a 0x1fdc3f787f50fae 0x193c27187350b12 0x3c18380f50a6a)))) (q (q (q (w 0x7940d98204817b 0x1f5c00785031136 0x65406b80d2826f 0x4ac023820d0a2a) (w 0x1cd41c685450aea 0x1882069c28709c6 0x34c2ad80d7911e 0xc1c07a87f705e6)) (q (w 0x2bc13682408257 0x4ac0d9c5150a9e 0x4dc0de87f1071a 0x1fbc3eb80bd0fda) (w 0x3c27187350fee 0x24c09b87ec817b 0x1f1440683148127 0x19040ca86b30a52))) (q (q (w 0x16c400685b90162 0xb7c28a815500b2 0x15142ba8047041a 0x75439787ef0fae) (w 0x24dc39a839d0c9a 0x6f418380f509c6 0x117c38540478fe2 0x129c1c283510d0e)) (q (w 0x85c577812b8a96 0x162417980470ab6 0x6f418380f50fee 0x203407340478fe2) (w 0x1f5c57687b70b92 0x1fc40de830701ea 0x3413b803c81cf 0x14542bc854f02aa)))))) (q (q (q (q (q (w 0x39c0e9812b13ae 0x16243fa87d7008e 0x14d4327839d0c9a 0x6f405e830701ea) (w 0x1fdc04987f1001e 0xb7c5198058807b 0xbcc3f887ef0aea 0x2f606b87f6808f)) (q (w 0x1f5c17980470ab6 0x1fb43fb8093001e 0x297c026403d807a 0x1edc0f280610a52) (w 0x13ac2bc81550366 0x193404987f1007a 0x1fbc3fa87d7073a 0x55201ec7f7001e))) (q (q (w 0x1324194891316ee 0x156c4fe84210786 0x1fb40b487e90f22 0x1fd43f985230a06) (w 0x75438886d90fde 0x138c39a839d0c9a 0x11e29f800f007a 0x13243f483a30ad1)) (q (w 0x8aa026c3c30652 0xe74326815500c2 0x134489819f0492 0x1fcc29189fd0842) (w 0x75438887ef0fea 0x3c01e84e30e6a 0x156c26880bc809b 0x15e40f285528127)))) (q (q (q (w 0x1342ad809305e6 0x3c3eb8503008e 0x117c02f87c4808f 0xd6c267871b0bba) (w 0xf02026c7d70fd2 0x17e03084d306d2 0x1c02f81ef1545 0x6ac36c87d7009a)) (q (w 0x754388830701ea 0x143c0cf81cd0652 0x1cd43f787f30a46 0x1fc40aa806109c6) (w 0x1361ce864d037a 0x2bb42ba824901f1 0xe3420d405f93fa 0x186c17985b30366))) (q (q (w 0x17c2ad84a9017a 0x554030804d0fda 0x6f43f8850f033e 0x193439a80f5008e) (w 0xc1c29187110e5e 0x1fcc0ea839d09c6 0x1fd43eb87f7007a 0x25e201ec00f0fde)) (q (w 0x1fac2b280479652 0x106c190845708c6 0x127424c82fb0e1e 0x1f5c16b84591112) (w 0x75439e872f0b6a 0x17e13b8642809b 0x1fa4279814100e6 0x156c2a9879103ca))))) (q (q (q (q (w 0x14540aa800d009a 0xf43f787d70a06 0x19340ea86d90fea 0x1662039c00f073a) (w 0x97c39d85a305ea 0xc443db875f07f2 0x180c0a687e9151e 0xf9c578409382aa)) (q (w 0x55403081870126 0xf42da80730fda 0x19340ea873d0fea 0x11c3584073873a) (w 0x117c23187eb0ace 0x1c44217804d07a6 0x75439788410a46 0x3c3f787f3046a))) (q (q (w 0x11e3fa803d0b6a 0xfbc0ce80c70011 0x13ec04c8035005a 0x3cc0c6811b023e) (w 0x2a3c18887b70ebe 0x554030814d0fd2 0x24c41ed8af0806b 0x1843bb8187006a)) (q (w 0x14540aa80d1021e 0x114415c80470fda 0x1cc3f982351082 0x16d430187ef0a06) (w 0x1cf439787f5007a 0x3c1ce864d03aa 0xc8424c870e806b 0x1342b0880d045e)))) (q (q (q (w 0x135c39786d90fde 0x9b40ea873d0b6a 0x2a7449f40478fae 0x1d7c510825f1482) (w 0x1fa454783110f6e 0xac40aa8061029a 0x55403087ed0c06 0x1cd43f88595008e)) (q (w 0x1640de87ef09c6 0x1fd401e85b5006a 0x3c1ce864d0fae 0x21042ae80d2808f) (w 0x1fc402387f3016e 0x1cbc07a8035037a 0x3c3f781d5060e 0x1fd401e85b50c06))) (q (q (w 0xf60dd87b6806b 0x2582023c1190f6d 0x11a420384970786 0x1ce59887b6809b) (w 0xf9c1ac86e50239 0x133c09785ae8127 0x139c24a409983aa 0x11442018531017b)) (q (w 0x31e255843d087e 0x14c424a845107e1 0x132c07b83c306d2 0x58c19780c7029e) (w 0x1b4436180050fd6 0x1232063c4ab073a 0x78a069c7ed0106 0x6c43058427143e))))))) (q (q (q (q (q (q (w 0x674018826305a2 0x5d4016821b0192 0x1f14265848d0786 0x138436180d1029e) (w 0x1fbc0b1839d0566 0x115c0a68a89014e 0x1fa43f587f50fda 0x3c0e1800506b6)) (q (w 0xa12016c035029a 0x67c0d387b70112 0x2a243f787d70202 0x1c00287eb029a) (w 0x3c01a80d30f8a 0x138c27088a30652 0x1fac3fa87ed08ae 0xb406987c5000a))) (q (q (w 0x732016c00f006a 0x31c3f74031837a 0xd40e1800f0fd2 0x4a063c02d029a) (w 0x70c01680c70956 0xd5a016c14d006a 0x4a444d80570432 0x15c40608b5c806b)) (q (w 0xed44ff861a80af 0x16b42d885b30806 0x31e25a82328183 0x102a064c1a70201) (w 0x1b1c2d885ad082e 0xd1c27f81f30002 0x1a8c271893704e6 0x39406f839d0c9a)))) (q (q (q (w 0x117c00a40018a2a 0x34e2318116802b 0x2261f5808907ad 0x3a407280df0669) (w 0x2e401f89a681af 0x73c3a1403f812e 0x2e4045800881cb 0x285c19782988173)) (q (w 0x39e22a8453079a 0x12da07bc457099d 0x4412740f988ae 0x17543f58aaf08aa) (w 0x245c01289d70b62 0x1eb413984cf142e 0x1b0c3cf87a30f52 0x138c49b839d113e))) (q (q (w 0x2bb2008c30701ea 0x39c26740e581ca 0xba404b853681cf 0x1002087c5030bbe) (w 0xdec04b89c106ba 0xba41ec88fa812f 0x5dc3c74117800e 0x4663b787570f26)) (q (w 0x1e2c3ec83cf0541 0x15ea08dc7e70eba 0x13b408c8779093e 0x29dc0b3841a8233) (w 0x2208fc2730b6a 0x4a609c81351522 0x1ea448b896d14c9 0x6b43db412b8f3e))))) (q (q (q (q (w 0x25604a87b6825f 0x1eda09bc1fd0f6d 0x8e43db4085810a 0x59e11b87b6829f) (w 0x1eda0bbc2270dad 0x1a6c3db40fd81fa 0x6b652287b6831b 0x1eda0d8ca910f6d)) (q (w 0x24ac3db41b39596 0x6ee53387b6836b 0x1eda0e2ca410f6d 0x1ce43db41cf8e26) (w 0x76e44387b683a7 0x1eda0f0cab30f6d 0x89c17441e38aaa 0x2fe05f87b683d3))) (q (q (w 0x1eda01ac2270069 0xf2c3db40f381e6 0x7c60f887b683e7 0x1eda0fbc2ab0f6d) (w 0x11243db41fd882a 0x4ce09987b683ff 0x1eda081c1030f6d 0x9c3db41af835e)) (q (w 0x37606e87b6804f 0x1eda101c3010f6d 0x8c3db42058422 0x8461cc87b68047) (w 0xe22109c3df0f6d 0x2a4c3db4219844e 0x7e00f87b68437 0x1eda045c08b0f6d)))) (q (q (q (w 0x13c3db4225934e 0x89e1fa87b6809f 0x1eda04ec09d0f6d 0x1dc3db405180a2) (w 0x8ae33c87b680ef 0x1eda001c0030f6d 0x9743db408f811e 0x22604487b6845b)) (q (w 0x1eda01fc03f0f6d 0x21f43db40b98172 0x2a605487b68463 0x1eda04bc0970f6d) (w 0x143f541298252 0xfe003803e846f 0xb820a1c1430a9d 0xaf40cc81e705f6))) (q (q (w 0x164c349864f126e 0x666139853509c6 0x79e10f82370131 0x43a10fc02d0f41) (w 0x2aba087c21f053e 0x854418833b008a 0x1b443808237057a 0x2340f387110d86)) (q (w 0x14e41ce85230132 0x1fb43f981750fd2 0x180c29f87d70fde 0x1f5a022c7f5021e) (w 0x140c44d81e5068e 0x2e2022c045011b 0x140c0f440998362 0x1674093878c8173)))))) (q (q (q (q (q (w 0x1f5c02287f70fda 0xfac5784045843e 0x79e091812c821f 0x13d2022c0450fe9) (w 0x7760b181dd0466 0x25c43978693023d 0x47e18381d50a6a 0x10842ad888f0c35)) (q (w 0x1d7c01387e907a2 0x210422885b3022a 0x1c4430184d1098e 0x45629181d50e5e) (w 0x1c34320836d0759 0x265c594819500c2 0x3b4210806904aa 0x241e88543015a))) (q (q (w 0x71c0d887e90ebe 0xb0415e85a50322 0x1fcc291811511e2 0x22c301853f0fde) (w 0x1b0c0ea8711053e 0x23410f8045073a 0x71c1d287e880d3 0x148c08288f10322)) (q (w 0xa7c3f787f3034e 0x2342818034811b 0x1a410f80450fae 0x2360c1812880d3) (w 0x1fdc056c11f0fad 0x41404688f0820b 0xa7c10f80450fde 0x113c3f5410580d2)))) (q (q (q (w 0x100c068843708a2 0x16d404d82a7046a 0x24dc29a869304e6 0x138c39a89130652) (w 0x1f5c3f787f7034e 0x1fba082c10500d2 0x23c2056c7f7015a 0x11414f80ad0416)) (q (w 0x1a408287f3043e 0x1a600285de808b 0x26c2022c0450fe9 0x26c2056c273122a) (w 0x14d443687a10d46 0xa1c46d4105808a 0x7242e48347041a 0x178414f898d0202))) (q (q (w 0x11429a86930fae 0x41411b816d01d2 0x175402241158f42 0x9c07387e8823f) (w 0x1b643f787ed0fe6 0x39e1ce86c303aa 0x39a0b6c17b0139 0x4542ea87eb0a7e)) (q (w 0x4cc09640e7808a 0x6c400480ed02da 0x49c14540ed82c6 0xa7c08a808b01da) (w 0x1a8c3d040e781ce 0x39c4a781e881db 0x14c4d84115808a 0x69c2678a17054e))))) (q (q (q (q (w 0x1fcc3f4817504e6 0x1b643eb87ef0fda 0x1b0c29a869303aa 0x1140738115073a) (w 0x1844b48a8e80a7 0x9cc0d38aaf054e 0x1fbc3f687f30fd2 0x1b0c29a86930fae)) (q (w 0x8dc0b180e7073a 0x3b2029c11500a6 0x1fac29a886d004e 0x21e2073c0450baa) (w 0x1e8408ac485111e 0xa7c4c68915019a 0x5ee13984d10c06 0x13c208ac4d10229))) (q (q (w 0x223c2288403017a 0x45406682b3016a 0x1fac1ad809f0f42 0xa7c3f787e90baa) (w 0x1b0c02984d10c06 0x2d60738045073a 0x42c0b5874f02c9 0xaca05ec1dd090a)) (q (w 0x45406687770222 0x180c3f787e902f6 0xa7c0b18393046e 0x14d434987d7017a) (w 0x2d60298045016a 0x1fac037818b0199 0x1fa40d382a70baa 0x1a4c14f87ef0fe6)))) (q (q (q (w 0x2e43eb82730a6a 0x2d602280b500a6 0xdec2998333005d 0x23c0f28346805f) (w 0x23406682a7033e 0x1fac34987d704e6 0x14c28185350baa 0x23e14f8045016a)) (q (w 0x5ac03681890fd1 0x58c11b81c306ea 0xd24361808f020a 0x14c05a87f30fee) (w 0x12e4009406d808a 0xfbc23e401382c6 0x13d425584a5011f 0x58c46b810b16ae))) (q (q (w 0x2d60228053000a 0x60c3af806709f1 0x334037848510f2 0x7a43f485d50fd6) (w 0x29dc15382b901a2 0x4143f787f3034e 0x140c14f87d704e6 0x1b429a869300a6)) (q (w 0x3243d04067808a 0x2d403340bd8fde 0x5e431d8666816b 0xa9c03a806f01d6) (w 0x69c3f4810d04e2 0x140c3f787f303d2 0x8dc29a869309a2 0x2d43eb8273029a)))))))) (q (q (q (q (q (q (q (w 0x14e029806d00ce 0x140c08281e9004d 0xddc0f185a280cf 0x73a036c57307ba) (w 0x2bc40e985510b36 0x1be4d6837b022e 0x58c544809906fd 0x26402e80888133)) (q (w 0xa7c02980670172 0x107c157841880cf 0xf9c0368b57019e 0x14c03380450a06) (w 0x171c57140678172 0xb840fd8b9305e6 0x226c4d181e5148e 0x202036c9d30ae2))) (q (q (w 0x24426d84550392 0x3a42708101122a 0x42411b87ed0f42 0x1a4c0ea873d014e) (w 0x15c3fb82730a6a 0x2a243f4832f00ba 0x41411b87ef0fae 0x19c02980450bc2)) (q (w 0xda40a88a3a80af 0x274c2b888931346 0x49c099811a8103 0xf8c3ba80810efe) (w 0xcbc1ce86c30da2 0x19c3ee87df0fb2 0x17543f5808b0a06 0xa7c029804500ae)))) (q (q (q (w 0x1224100875e8103 0x1dfc09381330113 0x1fb41ad83e30eee 0x60410140918fd6) (w 0x1b4403680908133 0x140c29a839d0c9e 0x9cc14f85d50116 0x19c02980450102)) (q (w 0x274096408180ae 0xd6c1f187770132 0x8dc00281630fda 0x22c040839d0da2) (w 0x19c029829f00ae 0x3ac321803680af 0xa9c4d8814b04e2 0x1fdc13981a700ea))) (q (q (w 0x1f5c3f787ed0fd2 0x14d434981d50db2 0x140c01a804500ce 0xcb201bc05700a6) (w 0x1be4297831b063a 0x9c40e880eb0c86 0x1d454f8a77054e 0x1fb43f48273034e)) (q (w 0x14d434987d70fde 0x138c39a839d0d86 0x178429f8037046e 0x19c02b80530b12) (w 0xbd41714037808a 0x94c04f87a102fe 0x1b408f87eb006e 0x1f5c13985350c9e))))) (q (q (q (q (w 0x15e02280530a06 0x1fac05e820b0199 0x1fbc0d382a70baa 0x1a4c0298037053e) (w 0x1f5c13980450a6a 0x58c129405780ae 0x114029803700ae 0x11601387a0806f)) (q (w 0x1c1bd823112f9 0x5b2029c0370066 0x19e3bb8057824a 0x1fa2036c5d9006d) (w 0x1fd43f687f301ee 0x1b43f5805300eb 0xdc01987a080a7 0x136404687768103))) (q (q (w 0x22e3fa82730fd6 0x1b402980810fae 0x50c02b878c80a7 0x5d426c84df0eee) (w 0x8dc3fa87ed004e 0x14c04087d704e6 0x24612181d6811b 0x20402980050115)) (q (w 0x21e2029c7d7011a 0x22e12181c70546 0x125c57185b30915 0x6743f5829b0612) (w 0x23601c822d0bb2 0x4e44c6816d0199 0x115c13287370d26 0x17643fb87eb0b6a)))) (q (q (q (w 0x23c2046c29f011a 0x1fd414f808d00ae 0x27617982e2811b 0x53c06e409f95c6) (w 0x224c44d8891138a 0xc8427e852111a6 0x2b8c1ab85b30b5a 0x193c3a4883d013a)) (q (w 0x8bc37186d90dba 0x1fac14d8457092e 0x15c411685d9033a 0x27613980370072) (w 0x17643fb80f90fd5 0x1fb4046878d013a 0x1f5c02980370fea 0x334239408d8102))) (q (q (w 0x27611b829f00ae 0x27409680990515 0x14c04687d704e6 0x223c14d408d8102) (w 0x8b401c8603033a 0x2134243409d89a2 0x82c4788777019a 0xa7c3fb85d90fd6)) (q (w 0x1f5c01b809d016b 0x1fd40298081011a 0x1fd4026807480a7 0x1b43f5404d8fda) (w 0x1f5c29c86d9009a 0xcc09387a0809b 0x9bc3fb4075806e 0x13643bb8183168e)))))) (q (q (q (q (q (w 0x1d43c6806d0fd6 0xcc3d087f50fe6 0x1343eb8273006e 0x16dc1e181b8809b) (w 0x1e34096814309be 0x1d611b87ed08ae 0x1fdc040c5b50331 0x9cc0938074811b)) (q (w 0x22e048808a80eb 0x1b9c0f681a50c81 0x10cc2808347054e 0x26c0cc85ad0812) (w 0x1d404587f70b6a 0x136434989370eee 0x1fd4139853509c6 0x1e84283853f0fae))) (q (q (w 0x8dc01b803300a6 0xa6c0ce404d809a 0x125c046803903be 0x41c22b84690786) (w 0x14e436c806d0fd6 0x13402985070a7e 0x1fb401b87f50fae 0x1364105877680eb)) (q (w 0x13403687eb0117 0xdc01987a10fea 0x1d4019c7d704e6 0x16b42d9809e80db) (w 0x14d4271864f126e 0x14c01a84fd04e6 0x202026c04d0fae 0x14fc3f687f708ae)))) (q (q (q (w 0x1f5c02687f5046e 0x1b402980370a0e 0xce01b85d30066 0x142009c013044d) (w 0x1f5c022827301d2 0x17543f580070066 0x443d54037843e 0x1a8c10f80330f4e)) (q (w 0x21b42ea87eb006e 0x1fc2008c21f0a6a 0x601987ef0002 0x40448a81c911b5) (w 0x9cc11b85350d26 0x16d40b785bd0f42 0x13fc2d6830701ea 0xde13984e3126e))) (q (q (w 0xdc3fb80c70181 0x29c27f82730212 0x443f887ef0fae 0x4601984e3126e) (w 0x6f42a584970181 0x138c49b87ed02ea 0x1ffc0b4881a806f 0x1b644098823104a)) (q (w 0xda026c1d50e22 0x1f5c013803304e6 0x49c00b40378022 0xdc3eb8011002f) (w 0x49c128828a806f 0x14609c8135056a 0x2072008c011006e 0x6f406040378b0a))))) (q (q (q (q (w 0xcc27189370952 0x14e3eb82730022 0x1e340c4803b0a29 0x193c3fb80451426) (w 0x1f5c13980110a6a 0x14942d3406d80a6 0xdac03f86b104b6 0x165434280250b76)) (q (w 0x1fa43d087f1037a 0xa7c3f787f70fe6 0x1f5c019830701ea 0x14c00b806d00a6) (w 0xb4095406d8fae 0xcc01f80330026 0x6a44b3401382c6 0x14f428684090396))) (q (q (w 0x5bc01285b10b7a 0x1fc40de859506b6 0xa7c3f787f70fd2 0x9cc18380f50e6a) (w 0x4c01fc4e3126e 0x1f5c27189370022 0x1b4002823700a6 0x162c57640118066)) (q (w 0x1fc40de85970906 0x1f5c14f87ef0fe6 0x138c39a8535119e 0x44019830701ea) (w 0x14e02281708023 0x13643bb8183168d 0x1e8402985d90fd6 0x9cc008800f0fea)))) (q (q (q (w 0x14e00885d30fae 0x3c3d080db00a1 0x14c2e981630066 0x79c0da400f8022) (w 0x1a8c2be4053810a 0x14d443680110f42 0x136403382f480db 0x3c01987f5016e)) (q (w 0x17643f5800f8ba6 0x1f5c139806d0022 0x1e842e9802c80cf 0x5c3eb406d8022) (w 0x1f5c139800e802f 0x19c03682370022 0x4600c87f0801f 0x3e00787d70066))) (q (q (w 0x58406880cb0449 0x19e0b1803300a6 0x26402788f1164d 0x1f5c019829f00ba) (w 0x1b601687a1001e 0x1d60f582f905c1 0x48203fc9ad0449 0x176402c87ef037a)) (q (w 0x101c16a87eb08a2 0x34403f87e9079e 0x9cc53b898d033e 0x1a4c3eb85390db2) (w 0x138c49b87350a6a 0x17642ca40818066 0x101c16a87eb0bd2 0x20402287e9079e))))))) (q (q (q (q (q (q (w 0xb43d087f5053e 0x1d7c3eb85390db2 0xcc29a869300da 0x1e84028800f0072) (w 0x1fa2028c7ed005a 0x2643af83cf008a 0x1fc0d040458f42 0x29dc26c819f0fd6)) (q (w 0x9cc3fa85350d26 0x82c3bb829f11e2 0x1f5c01687a100a2 0x1f5a028c033001e) (w 0xcc3f880510032 0x14604c812c8033 0xa7c4c680cd1361 0x7ac1a3406d80ae))) (q (q (w 0xafc2e187290cd6 0x15c3bb806d0576 0x14d434985e10c06 0xcc0de87a10fe2) (w 0x64271893704e6 0x260439285c280db 0x1fa40ce80250506 0x2c4027807f03f6)) (q (w 0x29dc4c6819f0352 0x1a4c2f080390c06 0x1fc418380f50a6a 0x24dc13985b10066) (w 0xe600c800f09c6 0x170c39480750cd5 0x1e3401c8289071a 0x6f400087a100da)))) (q (q (q (w 0xcc3f880590fde 0x14d432785e10c06 0x138c49b82730e6a 0x642e987d70032) (w 0x7bc0d380e48003 0x1cd43f887ef037a 0xe6271830701ea 0x43eb86030066)) (q (w 0x1fa000c0190ba6 0x13e0198a77033e 0xb82036c5d30031 0x19ac0f58575042e) (w 0xa242e1838d0e52 0x1fc402c87ef037a 0x24dc39a85350c9e 0xe4094407589c6))) (q (q (w 0x3340b186030066 0x24543d0829f099a 0x14d434987d704e6 0x9cc03a8001046e) (w 0x642f086030fae 0x162000c06d0066 0x9cc00cc7f512e6 0x1b601980010fae)) (q (w 0x14d4436806302a9 0x236c06c851480c7 0x16f40b780ad071a 0x1fbc0de87f70f42) (w 0x14d434987f100b2 0x178418380f50e6a 0x259a03ac4e304e6 0x6a40d180b1004a))))) (q (q (q (q (w 0x13c53b898d0fd2 0x43f887f702de 0xa7c2e4404f8066 0x11941c2846080ff) (w 0x191403f8609094e 0x16c4027838d11b6 0x6f43fb85bd02de 0x1fc43f680590fde)) (q (w 0x14d434981d50db2 0x178418380f50e6a 0x1d4271893704e6 0xcc000806d0fae) (w 0x15bc3038aec809f 0x1fc402c81bd0072 0xe6139830701ea 0xcc02780598fae))) (q (q (w 0x2a24054803e809f 0x3c14f801702e6 0x13c11b800502c6 0xe43eb80330002) (w 0x1faa00bc0330fae 0x1d201cc5d5007e 0x6401c8013004e 0x24dc00b87d704e6)) (q (w 0x4e019800109c6 0x4e009803300b1 0x5e1fc805d0631 0x1fb423481270911) (w 0x9e3fa81d50db2 0x1fac01380b50fe9 0x4c3eb87a10bb2 0x6000800f005a)))) (q (q (q (w 0x19c478805700a1 0xb43d0800f053e 0x9c139808a804f 0xb43eb87a10fea) (w 0x8dc00785350d26 0x57423e40018002 0xcc0088000801f 0x600985d30fae)) (q (w 0x2bc412580a300e5 0x40c0b0837b012e 0x140c35e85dd135a 0xbc10f80010f8a) (w 0x65c3d340118a06 0xb4000879d0f5e 0x9e00087c48027 0xca4551837d01f9))) (q (q (w 0x20ec2c7850d033e 0x204440b83731026 0x9c01e807d102a 0x138c39a8013135a) (w 0x455340118022 0x9c2eb80110027 0xb600388fa8023 0xce01385d7043d)) (q (w 0x9c00880030059 0xb401940118066 0x460088027007a 0xda42a2855b0451) (w 0xe61f3811d077e 0x42016c03d0059 0xb4019850300de 0x460098033004e)))))) (q (q (q (q (q (w 0xf0c0bb402d8172 0xda419484bf0776 0x6f40f78577039a 0x1fcc3f887ef0fea) (w 0x754388802d0fae 0x1fb400884e30e6a 0xf6013807d043e 0x21c14e80290445)) (q (w 0x87c016803d00c2 0xf60088535119e 0xf401fc083004d 0x3d40de8038807b) (w 0x12a01cc7f1060e 0x184043877101c6 0xb43f880290072 0x1fb429a83e7119e))) (q (q (w 0x443eb87ef091a 0xfc10f8027007a 0x175c01340118026 0x133a008c011005b) (w 0x1fcc3f487c5101a 0xe63f680110002 0x216c2508b770a21 0x148c1e881570e22)) (q (w 0x1d7c1ad853909ca 0x1f5c3f487ef0fea 0x177401ec7eb0022 0x3ec460403f804e) (w 0xe401f81db01fe 0xb43f9821f004e 0x12e07f822a807f 0x1f5c3d08a8f0091)))) (q (q (q (w 0xfc1ce864d0022 0x86428583ae8093 0x4d409c8394809f 0x160202bc18500a3) (w 0x15c3af8b87009e 0x443f987e90fde 0xe427288b50d82 0x176c0138049007e)) (q (w 0x25742154039804e 0x14c152846a807f 0x48c51f812500c2 0xdfc3fa87ef078e) (w 0x58c00887e9025a 0x401c87c5046e 0x43e28163007e 0x1f1201fc039043e))) (q (q (w 0xfc10f800100ae 0xfc002803c807f 0x43e285db0072 0x43e285d70fe6) (w 0x1dcc23380a08073 0x43e587d311e2 0x2a84461403d8072 0xe4042805d16ea)) (q (w 0x26402e803d0066 0x1fb201ec0390066 0x440ea86d9098a 0xe40228106807f) (w 0x5342ee87eb0fda 0x12c4614045804e 0x11401381270326 0x230a01ec033007a))))) (q (q (q (q (w 0x1224253404581e2 0xd403d817d101a 0x1263fa85030072 0x124093803f15ed) (w 0x140c01c80350fda 0xd6019803d004e 0x275c24d82770881 0x160c38d802b004a)) (q (w 0x1ddc0de878d0fe2 0xe7444f87d70fd2 0x5f400884e50e2a 0x1143fa807b0016) (w 0x9242ad87da8057 0xa43f887710aea 0xe43eb87ef170e 0xac29a88cf0022))) (q (q (w 0xe424080270fda 0x504012805e8053 0x1fdc0de80190fe2 0x1c5400887d70fd2) (w 0x1ec014800b09ca 0xe7444f87ed0fea 0xcc01e8027006a 0xca012c0270bb6)) (q (w 0x3542744029824e 0x1c3a015c0390022 0x116425182c5037e 0x16d416185930642) (w 0x101401587f705ea 0x1fac22e84390806 0x1fa400985dd0fde 0xe410587770022)))) (q (q (q (w 0x14d4327872f0066 0xa43c6839d0da2 0x1f5c29c873d030e 0x4601280270fea) (w 0x58c01980510259 0xa400880010f8a 0x9646180328027 0xe44ae820b0041)) (q (w 0xcc00087c502c6 0x440148013004a 0x12c44024001805a 0x2008c7fb0f1e) (w 0x27f43fa401385ba 0x21640f082490fe6 0x428181f30ab6 0x860ea87110fde))) (q (q (w 0x41bd850301dd 0x1a8c4818830804b 0x1fcc3d087ed0fde 0x17543f587e90f8a) (w 0x1564098836902e6 0x9401088590a06 0x8601085d70002 0xf0c083801505a9)) (q (w 0xda419481ab0772 0x134c0e680d30a46 0x1fcc3f687ef037a 0x75438887f10fea) (w 0xe7c272871510b6 0x9e0988000802b 0xf0422284911355 0x172c1a0809503fe))))))))) (q (q (q (q (q (q (q (w 0x4f455f89d90012 0x409b80ab05da 0x560f280148053 0xe9c18b402b8042) (w 0x134c3f481cd005b 0x1fd43e287a1037a 0x139442d853510da 0xac301804d03ca)) (q (w 0x9c0b9402b8042 0xc5a015c02b0067 0x1fbc2c7815b00c2 0x1fc43e287f30f42) (w 0x139442d853510da 0xd609887f502e6 0xae00080210056 0xe640f83251059))) (q (q (w 0x1ec201ec0690029 0x57c46387d5005a 0x21b427f83251372 0x139438a885b0a6a) (w 0x20841a187fc805b 0xe8418b402d805a 0x20ac01b82a102be 0xb43e888010f5a)) (q (w 0x20a2016c53510da 0xb413c40378072 0xb600087f1006e 0xfe40886270ae9) (w 0x1fa43f784bd0fe5 0xdc01f802d046e 0x216c0f2803d0fe2 0xac010803509ca)))) (q (q (q (w 0xc943d8402b8002 0xd613d8000805b 0x201bc3030001 0x4fc000403d90b2) (w 0x11609e8000807f 0x2024c13b0001 0xbac000404b85de 0x13e1788000809b)) (q (w 0x2028c0ab0001 0x9f40004053826e 0x166182800080af 0x7d202fc2ed0001) (w 0x78400040138026 0x1b64a5800080cf 0x2037c9350001 0x7c4000407383e6))) (q (q (w 0x1ee062800080eb 0x203fc4450001 0x874000408183fa 0x21e5378000810b) (w 0x2045c2050001 0x84400040238046 0x24610d8000811b 0x200fc01f0001)) (q (w 0x6340ce40018826 0x2c427785b0812f 0x1f1204cc0df015e 0x21b42ea87eb0d46) (w 0xae3d0802b0a6a 0x209c3ca83430ffd 0xae019802a8137 0xada008c4cf0021))))) (q (q (q (q (w 0x14543d0409d944a 0x12c02f809d01a2 0x12e03e8aa100a2 0x26c05d88030071) (w 0x9c2ee878d0022 0x1fcc0ea873d0096 0x1774403401183ca 0x216c4098811097a)) (q (w 0x4440b87fb09ca 0xac3f98021002a 0x1c04180868023 0x1df41e382d4802b) (w 0x1f42ee846d0366 0x2dc02c80008073 0xe602782f30072 0x1e82025ca9500b5))) (q (q (w 0x21b402cc06102aa 0x12c00c405b8a6a 0x9a401a804d00b6 0x1fb403e8aa10072) (w 0x840158011002a 0x46019802b0bae 0x22200ac1fb035d 0x38428a402180ba)) (q (w 0xf0c16a85d108a2 0xd0419383bf081a 0x1d142ef809503fe 0x1fb4015c011012a) (w 0x543a2819d0a76 0x56008801f012a 0xc442ad80470ebd 0x1fc43d087e90a8e)))) (q (q (q (w 0xc8c01e81e5037a 0x14d443680398a76 0x2400a84e50e2a 0x17c0138053008a) (w 0x15d43d540478022 0x156c03081550f52 0x11c0ce8a9703ee 0x21b40f28011003e)) (q (w 0x14c02280090a6a 0x152a023c03d00be 0x12240af81550742 0x6f43f887a10fd2) (w 0x794023853510da 0x14c0228009002a 0x1fb401e805f004e 0x12e0db881e808f))) (q (q (w 0x204029c0210fd9 0x1d4012804f004e 0x6c08c405b8a06 0x13b40ea84510db2) (w 0x1fec18887628037 0x14d400d886d0f4e 0x7ec011828f0bbe 0x2413f806d00ba)) (q (w 0x11402680670926 0x3cc2ac805b004e 0x11c008850300ea 0x3b43e2401b804a) (w 0xac004402390da 0xfc0138209006e 0x440238067008a 0xdc0ce402b8fda)))))) (q (q (q (q (q (w 0x1fb40158021009b 0x19c0fd8027003e 0x11ea010c011008e 0x1b64253857b08a2) (w 0x14ec2ef849703aa 0x64147801f0a26 0x9a400480150fda 0x84036804f00de)) (q (w 0x114033805d03f6 0x11c0088027007e 0x14d200ac0690036 0x175400cc7eb0046) (w 0x5601980150037 0x244550805916e9 0x21b401381730ca6 0x8600a80450a6a))) (q (q (w 0x5cc02f80391725 0x1c5429a886d004e 0xfc022815309ca 0x442eb802103f6) (w 0x7ec0528001002a 0x14c00880150042 0x54c01381730042 0x54008803f008a)) (q (w 0x1f3419287d48003 0x56530858c8023 0x1eaa000c0490001 0x2dd2010c7a9005a) (w 0x8e49d893f03b2 0x1884014839b00fd 0xa602f803d0952 0x463e780110fa1)))) (q (q (q (w 0x11d41a08065089d 0x344351803b0fd6 0xae1ce864d0a2a 0xac010c0210f59) (w 0x24404a80290022 0xf40f28001008a 0x2541a083be8053 0xb40228090805b)) (q (w 0x401483e70bbe 0x1ddc0fc804a8053 0x11443e284750b56 0xe6c4ff88bf0806) (w 0x2afc31085b300fe 0xb627189370952 0x1da43b383250ec9 0xc4401d83fb07da))) (q (q (w 0xe7432681550a2a 0xb400880150042 0x1fa4188875e8023 0x184011805d002b) (w 0x861ce864d02aa 0x2cc135836f12cd 0x16b40af86b30ac6 0x1e8c48b85750a82)) (q (w 0x1ebc3d587b112da 0x68401087a90f3a 0x24400580110bbe 0x1440f28001008a) (w 0x24dc272885b00be 0x2e01e802909c6 0x1ec1c0801d089d 0x28c1ff826706aa))))) (q (q (q (q (w 0x177c17284f109ea 0x1564012800100ea 0x140c03982211502 0x177c23f84f0803b) (w 0x7404582130b36 0x1cc03384910926 0x11428180010ab2 0x8e0dd8096803b)) (q (w 0x1e343f481490ebd 0x1e8428a803b038e 0x9c00080230f8a 0x108c0278037008a) (w 0x114000808d0952 0x163c3e840238016 0xac0cf87cd0f9e 0x55403081ad0382))) (q (q (w 0x139442d839d0c9a 0x1eb4291838a804b 0x75438880250f52 0x24c04a8008804b) (w 0x1fd40338249004a 0x74022803f0002 0x2da012c0230016 0x63c3e8402985e6)) (q (w 0xae3e987cf0faa 0x51c0a288cb0185 0x195c106820f0056 0x4402189810026) (w 0xa4037819b0506 0x55428a8099001a 0x19340ea865b0002 0x942718937073a)))) (q (q (q (w 0x8c3c6800b003a 0x1e82008c7a1004e 0x94008801f0042 0x1a4005801d0046) (w 0x44c04784f88017 0x5aa002c00502c6 0x3e0b18017001e 0x2a008c35b0061)) (q (w 0x22c00240138036 0x13d445680c7094a 0x160b1825309f2 0x9c002848502c9) (w 0x400580130a06 0xfc00440058092 0x140008003008a 0x262eb80048007))) (q (q (w 0x1440978167127d 0x55400685148017 0x1fd2006c39d0c9a 0x20c008c5dd0022) (w 0x139442d80450122 0x1952009c003000a 0x188c04886fb0106 0x1400080450952)) (q (w 0x1774103805f0006 0x5e00280010026 0x1e841ce864d0029 0x114048808300ee) (w 0x400b800b001e 0x2e00280030026 0x14272885b0021 0x11401f81530006))))))) (q (q (q (q (w 0x1340274011800a 0x18c3af4013810a 0x16ac4eb81c5049e 0x16a41a687eb00c2) (w 0x177400681550b6a 0x1fc43fa87f7037a 0x193417987a10fde 0x216c0ea872f073a)) (q (w 0x138c49b84e50e2a 0x3c05f8013009e 0x14001800b0022 0x82432940018002) (w 0x44000803500ae 0x12400480050016 0x42ec80188003 0x9c02a81728007))) (q (q (w 0x42ed8003000b 0xbc54740018092 0xe74326850302aa 0x261a780d68007) (w 0x1ac030810f0ebd 0x10454780010082 0x400187a10002 0x14dc3f540038f42)) (q (w 0x554030851501d2 0x2a3c001839d0c9a 0x41ce864d02aa 0x14f2001c7c50f42) (w 0x216c3f88b950012 0x1c43f781a709ca 0x21b428a807902aa 0xc3d080010a6a)))) (q (w 0x1f143d081590f8a 0x403c87e88007 0x1c04340018f42 0xc00080830002) (w 0x49000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h77 h95 h96 h97 h109 h111 h119 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4110,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1065,Z2063,(R Z3123 u128 128)⟩,⟨Z332,(R (R Z1286 u81 81) u121 121),Z2266,Z3540⟩,⟨Z556,Z1520,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3806⟩,⟨Z808,(R u109 Z1898 109),(R Z2800 u114 114),Z3936⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z388,Z1342,Z2348,Z3596⟩,⟨Z617,(R u98 Z1735 98),Z2647,Z3839⟩,⟨Z922,Z1962,(R (R Z2907 u119 119) u128 128),(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨Z194,(R Z1178 u119 119),Z2198,Z3325⟩,⟨Z460,Z1403,Z2374,Z3684⟩,⟨(R u77 Z665 77),Z1790,Z2707,Z3875⟩,⟨(R Z966 u81 81),(R (R Z2010 u111 111) u119 119),Z2978,Z4029⟩⟩,⟨⟨Z300,Z1224,Z2236,Z3464⟩,⟨Z525,(R Z1469 u61 61),Z2458,Z3763⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1838 98),Z2761,Z3906⟩,⟨(R u82 Z1011 82),Z2042,Z3071,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4118,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1074 u81 81),(R u57 Z2080 57),Z3196⟩,⟨Z336,(R u18 Z1303 18),Z2270,Z3572⟩,⟨Z565,Z1545,Z2598,Z3813⟩,⟨Z816,(R u34 Z1911 34),Z2859,Z3944⟩⟩,⟨⟨⟨Z139,Z4163,Z139,Z139⟩,Z1132,(R u98 Z2160 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z403,(R Z1367 u59 59),(R u109 Z2358 109),Z3633⟩,⟨(R u77 Z650 77),Z1746,Z2656,Z3847⟩,⟨Z937,(R Z1979 u55 55),(R u57 Z2920 57),Z3975⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z1182,(R u123 Z2210 123),Z3333⟩,⟨Z497,(R Z1415 u32 32),(R u63 Z2392 63),Z3716⟩,⟨(R u77 Z700 77),(R Z1798 u97 97),(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨(R u18 Z972 18),Z2016,Z3007,Z4039⟩⟩,⟨⟨Z307,Z1235,Z2249,Z3488⟩,⟨Z531,(R (R Z1473 u13 13) u61 61),Z2472,Z3774⟩,⟨Z781,Z1852,Z2773,Z3914⟩,⟨Z1027,Z2046,Z3087,(R (R Z4067 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4135,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R u109 Z2103 109),(R Z3201 u61 61)⟩,⟨Z343,(R u82 Z1323 82),(R u109 (R u77 Z2311 77) 109),Z3578⟩,⟨Z584,(R u63 Z1568 63),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R Z827 u96 96),(R u98 Z1932 98),(R Z2881 u55 55),Z3950⟩⟩,⟨⟨Z175,(R Z1153 u55 55),Z2170,(R u63 Z3269 63)⟩,⟨(R u1 Z421 1),(R u123 Z1377 123),(R u109 Z2363 109),Z3641⟩,⟨(R u109 (R u77 Z654 77) 109),Z1764,Z2678,Z3859⟩,⟨Z951,(R Z1984 u55 55),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3980⟩⟩,⟨⟨(R u65 Z233 65),Z1189,Z2223,Z3341⟩,⟨Z512,Z1428,Z2435,Z3722⟩,⟨(R Z746 u13 13),(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨(R u18 Z985 18),Z2021,(R (R Z3016 u114 114) u121 121),Z4046⟩⟩,⟨⟨Z314,Z1247,Z2254,Z3496⟩,⟨Z543,(R (R Z1495 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3789⟩,⟨Z788,(R (R Z1874 u33 33) u45 45),Z2781,Z3919⟩,⟨Z1039,Z2053,(R Z3093 u59 59),(R (R Z4074 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),(R u34 Z2135 34),Z3223⟩,⟨Z348,(R u82 Z1331 82),Z2341,Z3589⟩,⟨Z613,(R u63 Z1573 63),Z2630,Z3832⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z2898,Z3959⟩⟩,⟨⟨(R Z188 u66 66),Z1158,(R Z2191 u59 59),Z3318⟩,⟨(R u77 (R u65 Z443 65) 77),Z1394,Z2368,Z3670⟩,⟨(R u109 (R u77 Z659 77) 109),Z1778,Z2691,Z3866⟩,⟨Z962,(R (R Z2005 u111 111) u119 119),(R u57 Z2969 57),Z4022⟩⟩,⟨⟨Z261,Z1212,Z2230,Z3439⟩,⟨Z518,(R Z1442 u96 96),Z2446,Z3758⟩,⟨(R Z750 u13 13),(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3897⟩,⟨(R u82 Z1000 82),Z2031,(R u127 (R u123 Z3061 123) 127),Z4053⟩⟩,⟨⟨Z320,(R Z1256 u17 17),Z2258,Z3524⟩,⟨Z547,Z1508,(R (R Z2486 u111 111) u128 128),Z3800⟩,⟨(R Z802 u32 32),(R u109 Z1886 109),Z2788,Z3928⟩,⟨Z1053,Z2057,(R u123 Z3100 123),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4112,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1070 u81 81),Z2064,Z3177⟩,⟨Z333,Z1288,Z2267,Z3542⟩,⟨Z557,Z1533,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3808⟩,⟨Z810,(R Z1901 u97 97),(R Z2802 u114 114),Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),(R u98 Z2154 98),(R u63 Z3235 63)⟩,⟨Z399,(R Z1363 u59 59),Z2349,Z3613⟩,⟨(R u77 Z645 77),(R u98 Z1736 98),Z2652,Z3841⟩,⟨Z926,Z1965,(R (R Z2909 u119 119) u128 128),Z3969⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1179 u95 95) u119 119),(R u123 Z2199 123),Z3327⟩,⟨(R Z483 u2 2),Z1404,Z2375,Z3686⟩,⟨Z687,Z1791,Z2710,Z3876⟩,⟨(R Z967 u81 81),Z2011,(R Z2991 u50 50),Z4034⟩⟩,⟨⟨Z302,Z1227,Z2240,Z3465⟩,⟨Z528,(R (R Z1470 u13 13) u61 61),Z2459,Z3764⟩,⟨Z777,(R u98 Z1839 98),Z2762,Z3909⟩,⟨Z1021,Z2043,Z3083,Z4061⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u18 Z1077 18),(R (R Z2086 u33 33) u45 45),(R Z3198 u61 61)⟩,⟨Z340,(R u82 Z1316 82),Z2273,Z3574⟩,⟨Z567,Z1546,Z2604,Z3816⟩,⟨Z818,(R u34 Z1916 34),Z2872,Z3945⟩⟩,⟨⟨⟨Z159,Z4164,Z159,Z159⟩,Z1135,(R u98 Z2161 98),(R u63 Z3265 63)⟩,⟨Z405,Z1369,(R u109 Z2359 109),Z3635⟩,⟨(R u109 (R u77 Z651 77) 109),Z1751,Z2664,Z3849⟩,⟨(R Z940 u17 17),(R Z1981 u55 55),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3976⟩⟩,⟨⟨(R u65 Z227 65),Z1185,(R u123 Z2212 123),Z3335⟩,⟨Z498,(R Z1420 u32 32),(R u63 Z2399 63),Z3718⟩,⟨(R u77 Z704 77),Z1799,(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨(R u18 Z974 18),Z2017,Z3010,Z4041⟩⟩,⟨⟨Z308,(R u57 Z1239 57),Z2250,Z3489⟩,⟨Z532,(R u77 Z1479 77),Z2474,Z3784⟩,⟨Z782,Z1855,(R Z2776 u50 50),Z3916⟩,⟨Z1032,Z2047,Z3088,(R (R Z4068 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),(R (R Z2114 u97 97) u121 121),(R Z3202 u61 61)⟩,⟨Z344,(R u82 Z1325 82),(R u109 (R u77 Z2320 77) 109),Z3579⟩,⟨Z588,(R u63 Z1569 63),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨(R Z829 u96 96),(R u98 Z1936 98),(R Z2883 u55 55),Z3952⟩⟩,⟨⟨Z176,(R Z1154 u55 55),Z2174,(R u63 Z3270 63)⟩,⟨(R u1 Z426 1),(R u123 Z1382 123),(R u109 Z2364 109),Z3644⟩,⟨(R u77 Z656 77),Z1765,Z2679,Z3860⟩,⟨Z952,Z1985,Z2965,Z4017⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z1192,Z2224,Z3385⟩,⟨Z513,Z1430,Z2436,Z3724⟩,⟨(R Z747 u13 13),(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨(R u82 Z997 82),Z2025,(R u127 (R u123 Z3049 123) 127),Z4048⟩⟩,⟨⟨Z315,(R u57 Z1248 57),Z2255,Z3498⟩,⟨Z544,Z1500,(R Z2483 u111 111),Z3791⟩,⟨Z790,(R (R Z1877 u33 33) u45 45),Z2782,Z3923⟩,⟨Z1043,Z2054,(R Z3094 u59 59),(R (R Z4075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z356,(R u82 Z1332 82),Z2342,Z3591⟩,⟨Z614,(R u34 Z1719 34),(R u123 Z2634 123),Z3833⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2901,Z3963⟩⟩,⟨⟨(R Z190 u66 66),Z1161,(R Z2193 u59 59),Z3319⟩,⟨(R u65 Z447 65),Z1397,Z2369,Z3680⟩,⟨(R u109 (R u77 Z660 77) 109),Z1779,(R Z2697 u114 114),Z3868⟩,⟨Z963,(R Z2006 u111 111),(R u57 Z2971 57),Z4023⟩⟩,⟨⟨Z287,Z1214,Z2231,Z3451⟩,⟨Z519,(R Z1446 u96 96),Z2448,Z3759⟩,⟨(R u77 Z751 77),(R u98 Z1829 98),Z2753,Z3901⟩,⟨(R u82 Z1007 82),Z2039,(R u127 (R u123 Z3062 123) 127),Z4054⟩⟩,⟨⟨Z323,Z1262,Z2261,Z3536⟩,⟨Z550,Z1509,(R Z2487 u128 128),Z3801⟩,⟨Z804,(R u109 Z1892 109),Z2793,Z3929⟩,⟨Z1058,Z2058,(R u123 Z3101 123),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4113,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1071 u81 81),(R u57 Z2067 57),Z3194⟩,⟨Z334,(R u18 Z1297 18),Z2268,Z3543⟩,⟨Z558,Z1535,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3809⟩,⟨Z812,(R u34 Z1906 34),(R Z2804 u114 114),Z3939⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),(R u98 Z2157 98),(R u63 Z3236 63)⟩,⟨Z401,(R Z1364 u59 59),(R u109 Z2356 109),Z3620⟩,⟨(R u77 Z646 77),(R u98 Z1739 98),Z2653,Z3842⟩,⟨Z934,Z1969,(R (R Z2910 u119 119) u128 128),Z3970⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1180 u95 95) u119 119),(R u123 Z2204 123),Z3328⟩,⟨Z486,Z1410,(R u63 Z2388 63),Z3688⟩,⟨(R Z692 u13 13),(R Z1793 u97 97),(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨(R Z969 u81 81),Z2013,Z3003,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z303,(R Z1229 u96 96),Z2241,Z3467⟩,⟨Z529,(R (R Z1471 u13 13) u61 61),Z2460,Z3765⟩,⟨Z778,(R u98 Z1840 98),Z2767,Z3912⟩,⟨Z1023,Z2044,Z3085,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),(R u109 Z2091 109),(R Z3199 u61 61)⟩,⟨Z341,(R u82 Z1319 82),(R u109 Z2307 109),Z3575⟩,⟨Z571,(R Z1547 u96 96),(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨Z821,(R u34 Z1917 34),Z2877,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,Z4167,Z172,Z172⟩,Z1141,(R u98 Z2163 98),(R u63 Z3266 63)⟩,⟨Z406,(R u123 Z1371 123),(R u109 Z2361 109),Z3637⟩,⟨(R u77 Z652 77),Z1752,Z2665,Z3854⟩,⟨Z948,(R Z1982 u55 55),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3977⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z1186,(R u123 Z2216 123),Z3337⟩,⟨(R Z506 u66 66),Z1423,(R u63 Z2401 63),Z3719⟩,⟨Z724,(R u34 Z1801 34),Z2736,Z3883⟩,⟨(R u18 Z981 18),Z2019,(R (R Z3013 u114 114) u121 121),Z4044⟩⟩,⟨⟨Z309,(R u57 Z1242 57),Z2252,Z3493⟩,⟨Z539,(R u77 Z1481 77),Z2476,Z3786⟩,⟨Z784,Z1856,(R Z2778 u50 50),Z3917⟩,⟨Z1037,Z2051,Z3090,(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4137,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),Z2117,Z3220⟩,⟨Z345,(R u82 Z1328 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3582⟩,⟨Z590,(R u63 Z1571 63),(R u123 Z2622 123),Z3830⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1937 98),(R Z2884 u55 55),Z3956⟩⟩,⟨⟨Z184,(R Z1155 u55 55),Z2179,(R u63 Z3272 63)⟩,⟨(R u65 Z434 65),(R u123 Z1387 123),(R u109 Z2365 109),Z3651⟩,⟨(R u109 (R u77 Z657 77) 109),(R Z1768 u33 33),Z2680,Z3861⟩,⟨Z960,Z1988,(R u57 Z2966 57),Z4018⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1198,Z2228,Z3392⟩,⟨Z515,Z1436,Z2437,Z3726⟩,⟨(R Z748 u13 13),(R u98 Z1826 98),(R Z2749 u119 119),Z3895⟩,⟨(R u82 Z998 82),Z2028,(R u127 (R u123 Z3050 123) 127),Z4049⟩⟩,⟨⟨Z316,(R u57 Z1251 57),Z2256,Z3500⟩,⟨Z545,Z1506,(R (R Z2484 u111 111) u128 128),Z3794⟩,⟨Z792,(R u109 Z1880 109),Z2783,Z3924⟩,⟨(R Z1044 u17 17),Z2055,(R Z3096 u59 59),(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z379,(R u82 Z1334 82),Z2343,Z3593⟩,⟨Z615,(R u34 Z1720 34),(R u123 Z2640 123),Z3835⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1950 98),Z2904,Z3964⟩⟩,⟨⟨(R Z191 u66 66),(R Z1176 u95 95),(R Z2195 u59 59),Z3321⟩,⟨(R u77 (R u65 Z449 65) 77),Z1398,Z2370,Z3682⟩,⟨(R u109 (R u77 Z663 77) 109),Z1781,(R Z2699 u114 114),Z3873⟩,⟨(R Z964 u81 81),(R (R Z2008 u111 111) u119 119),(R u57 Z2972 57),Z4025⟩⟩,⟨⟨Z288,Z1215,Z2233,Z3462⟩,⟨Z522,Z1447,Z2450,Z3760⟩,⟨(R u77 Z752 77),(R u98 Z1836 98),Z2755,Z3902⟩,⟨(R u82 Z1008 82),Z2040,(R u127 (R u123 Z3063 123) 127),Z4056⟩⟩,⟨⟨Z330,Z1273,Z2262,Z3538⟩,⟨Z551,Z1510,Z2488,Z3803⟩,⟨Z805,(R u109 Z1893 109),Z2794,Z3931⟩,⟨Z1063,Z2059,(R u123 Z3105 123),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4115,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1072 u81 81),(R u57 Z2074 57),Z3195⟩,⟨Z335,(R u18 Z1299 18),Z2269,Z3553⟩,⟨Z564,Z1536,Z2594,Z3810⟩,⟨Z814,(R u34 Z1910 34),(R Z2805 u114 114),Z3940⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u98 Z2158 98),(R u63 Z3246 63)⟩,⟨Z402,(R Z1366 u59 59),(R u109 Z2357 109),Z3632⟩,⟨(R u109 (R u77 Z648 77) 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655,Z3843⟩,⟨Z935,Z1971,(R Z2911 u128 128),Z3972⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1181 u95 95) u119 119),(R u123 Z2206 123),Z3331⟩,⟨Z495,Z1414,(R u63 Z2390 63),Z3703⟩,⟨(R Z695 u13 13),(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨Z970,Z2014,Z3004,Z4038⟩⟩,⟨⟨Z304,(R Z1234 u96 96),Z2242,Z3470⟩,⟨Z530,(R (R Z1472 u13 13) u61 61),Z2461,Z3773⟩,⟨Z779,Z1850,Z2768,Z3913⟩,⟨Z1025,Z2045,Z3086,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4123,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1082 18),(R u109 Z2097 109),(R Z3200 u61 61)⟩,⟨Z342,(R u82 Z1322 82),(R u109 (R u77 Z2309 77) 109),Z3577⟩,⟨Z575,(R u63 Z1566 63),(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R Z824 u96 96),(R u34 Z1922 34),(R Z2880 u55 55),Z3949⟩⟩,⟨⟨Z173,(R Z1151 u55 55),Z2166,(R u63 Z3267 63)⟩,⟨(R u1 Z420 1),(R u123 Z1376 123),(R u109 Z2362 109),Z3639⟩,⟨(R u109 (R u77 Z653 77) 109),Z1763,(R Z2673 u50 50),Z3858⟩,⟨Z949,(R Z1983 u55 55),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3979⟩⟩,⟨⟨(R u65 Z232 65),Z1188,(R Z2218 u111 111),Z3339⟩,⟨(R Z510 u66 66),Z1424,(R u63 Z2402 63),Z3721⟩,⟨Z729,(R u34 Z1802 34),Z2745,Z3884⟩,⟨(R u18 Z983 18),Z2020,(R (R Z3015 u114 114) u121 121),Z4045⟩⟩,⟨⟨Z310,(R u57 Z1245 57),Z2253,Z3495⟩,⟨Z542,(R u77 Z1490 77),Z2479,Z3787⟩,⟨Z786,Z1868,(R Z2779 u50 50),Z3918⟩,⟨Z1038,Z2052,(R Z3092 u59 59),(R (R Z4073 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1094 18),(R u34 Z2125 34),Z3221⟩,⟨Z346,(R u82 Z1329 82),Z2329,Z3585⟩,⟨Z612,(R u63 Z1572 63),(R u123 Z2629 123),Z3831⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z2897,Z3957⟩⟩,⟨⟨Z185,Z1156,Z2185,Z3317⟩,⟨(R u77 (R u65 Z437 65) 77),(R Z1388 u95 95),Z2367,Z3661⟩,⟨(R u77 Z658 77),Z1777,Z2690,Z3864⟩,⟨Z961,Z1997,(R u57 Z2968 57),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1211,Z2229,Z3412⟩,⟨Z517,Z1440,Z2439,Z3756⟩,⟨Z749,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨(R u82 Z999 82),Z2029,(R u127 (R u123 Z3051 123) 127),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z317,(R u57 Z1254 57),Z2257,Z3506⟩,⟨Z546,Z1507,(R (R Z2485 u111 111) u128 128),Z3799⟩,⟨Z795,Z1881,Z2787,(R (R Z3925 u32 32) u96 96)⟩,⟨Z1051,Z2056,(R u123 Z3099 123),(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z387,Z1341,Z2345,Z3594⟩,⟨Z616,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2643 u119 119),Z3837⟩,⟨Z917,Z1958,(R (R Z2906 u119 119) u128 128),Z3965⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1177 u95 95) u119 119),(R Z2196 u59 59),Z3323⟩,⟨(R u77 (R u65 Z450 65) 77),Z1402,Z2371,Z3683⟩,⟨(R u109 (R u77 Z664 77) 109),Z1789,Z2700,Z3874⟩,⟨(R Z965 u81 81),(R (R Z2009 u111 111) u119 119),Z2977,Z4028⟩⟩,⟨⟨(R Z298 u66 66),Z1218,Z2235,Z3463⟩,⟨Z524,Z1452,Z2456,Z3762⟩,⟨(R u77 Z761 77),(R u98 Z1837 98),Z2756,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u82 Z1009 82),Z2041,(R u123 (R Z3068 u121 121) 123),Z4059⟩⟩,⟨⟨Z331,(R (R Z1285 u81 81) u121 121),Z2265,Z3539⟩,⟨Z555,Z1519,(R u57 Z2499 57),Z3805⟩,⟨Z807,Z1894,Z2795,Z3935⟩,⟨Z1064,Z2060,Z3111,Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

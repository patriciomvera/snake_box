import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131954281152576) (lf 141838208024582) (lf 141838208024582)) (lf 7084346957107568115856) (lf 63228026200147) (lf 136905573990584)) (node (lf 13892968591) (lf 136901614297257) (lf 51133398278171) (lf 3506479)) (node (lf 53330676293661) (lf 12953551032) (lf 57731273482279) (lf 3424615)) (node (lf 4094009387) (lf 6241787981) (lf 131957302050988) (lf 1490998))) (node (node (node (lf 1630343) (lf 133055269191766) (lf 1630343) (lf 1630343)) (lf 102816619585683) (lf 1744981) (lf 1711438234930348092)) (node (lf 5570453523) (lf 103916399583387) (lf 6241869909) (lf 3473723)) (node (lf 10847144912192706764806) (lf 118211393167559) (lf 66528037642343) (lf 3482023)) (node (lf 1433647) (lf 12322848423588720623630) (lf 132506990739632) (lf 113260167282716))) (node (node (node (lf 11476885643) (lf 136354877866086) (lf 11476885643) (lf 11476885643)) (lf 12685090997) (lf 1761367) (lf 3162371)) (node (lf 117659959181446) (lf 4094009373) (lf 995415378645057692) (lf 3162443)) (node (lf 12416524455) (lf 14027399367) (lf 136905372803241) (lf 3187075)) (node (lf 96218677297294) (lf 62128917192783) (lf 134706483716275) (lf 126455514972206))) (node (node (lf 9961593089371192508422) (lf 12282388647) (lf 66526426882121) (lf 3178789)) (node (lf 14698111115) (lf 4228341807) (lf 123709890961617) (lf 3359067)) (node (lf 58827831861259) (lf 12175328513094859710474) (lf 15906726059) (lf 85771570872336)) (node (lf 106114751783085) (lf 123709085573265) (lf 134706416484532) (lf 105565599039546)))) (node (node (node (node (lf 9799024774) (lf 119860592590926) (lf 9799024774) (lf 9799024774)) (lf 32439284441139) (lf 63227757748243) (lf 1990875)) (node (lf 26940249612303) (lf 1116998273120780468) (lf 12765570287955624935450) (lf 3309875)) (node (lf 160532187676712) (lf 178126521466952) (lf 1612345848116068390) (lf 3342697)) (node (lf 3288702989) (lf 14027432139) (lf 62129722695761) (lf 1753174))) (node (node (node (lf 2885787659) (lf 128657491050586) (lf 2885787659) (lf 2885787659)) (lf 1089973376620331187) (lf 5973385237) (lf 778303)) (node (lf 1466515) (lf 1548349) (lf 6510321741) (lf 3375425)) (node (lf 100617059360903) (lf 127008023109831) (lf 66527500754985) (lf 3391859)) (node (lf 11142112670088899674150) (lf 114912858267791) (lf 1990771) (lf 126454307012636))) (node (node (node (lf 42333143965709) (lf 133057014022256) (lf 42333143965709) (lf 42333143965709)) (lf 16443220149) (lf 1540282755513507922) (lf 3326211)) (node (lf 50031738707987) (lf 103916399665309) (lf 6376087639) (lf 3440975)) (node (lf 11879653513) (lf 14564335817) (lf 1117024664621220008) (lf 3416479)) (node (lf 35737416622121) (lf 62127843418129) (lf 2007157) (lf 136351119769646))) (node (node (lf 9731956871) (lf 66524279136309) (lf 123709622509781) (lf 3326245)) (node (lf 51129505521691) (lf 35738222010417) (lf 15101264080) (lf 3375457)) (node (lf 96218878664843) (lf 113813212455051) (lf 15772246187) (lf 105562780467216)) (node (lf 97318524493969) (lf 132505178579089) (lf 66528306077753) (lf 123157785346106)))) (node (node (node (node (lf 4765048839) (lf 131955220676686) (lf 4765048839) (lf 4765048839)) (lf 63225878470707) (lf 133605092925651) (lf 1794235)) (node (lf 936828446616682632) (lf 33539064487979) (lf 14832853195) (lf 3424567)) (node (lf 12081004712) (lf 14228750536) (lf 128108608413863) (lf 3457387)) (node (lf 11879686315) (lf 15906513101) (lf 13577380161132188991568) (lf 1917034))) (node (node (node (lf 2885902347) (lf 126458870415456) (lf 2885902347) (lf 2885902347)) (lf 3825639475) (lf 16443416787) (lf 1056865)) (node (lf 116560313360530) (lf 4362575931) (lf 123709890978005) (lf 3506497)) (node (lf 819750800968704134) (lf 1035941177416278150) (lf 13282196222757367775272) (lf 3309941)) (node (lf 97318524510375) (lf 114363102478478) (lf 1666395641519816786) (lf 136349911810076))) (node (node (lf 112710479126669) (lf 31339772796967) (lf 14564384967) (lf 3482023)) (node (lf 10537361547) (lf 864795044787683500) (lf 53332555800609) (lf 3162451)) (node (lf 15637749897) (lf 14564270217) (lf 58830516477995) (lf 3359103)) (node (lf 62126769446959) (lf 62128917192721) (lf 8121131093) (lf 117659958689846))) (node (node (lf 13892722831) (lf 66524816023605) (lf 136903762043081) (lf 3162411)) (node (lf 990878240020267148) (lf 96716463925156082222497824) (lf 194621209362531) (lf 3490145)) (node (lf 129205167055019) (lf 129206509461643) (lf 62129722712141) (lf 123154966773776)) (node (lf 132503030849681) (lf 132506252353681) (lf 13872528070710125199416) (lf 133053390143546)))) (node (node (node (node (lf 1171591) (lf 123159664394326) (lf 1171591) (lf 1171591)) (lf 102816619602099) (lf 981902380739747986) (lf 7852499005)) (node (lf 936845489248239752) (lf 11584834534455804051482) (lf 1810525) (lf 3326265)) (node (lf 30239724199943) (lf 47834057990151) (lf 1044962122311188646) (lf 3375473)) (node (lf 11879686285) (lf 1695823) (lf 132507057856689) (lf 95667980976156))) (node (node (node (lf 11476770955) (lf 136354475212896) (lf 11476770955) (lf 11476770955)) (lf 7852204085) (lf 14564368533) (lf 8658034753)) (node (lf 1499271) (lf 4362575925) (lf 123709890863261) (lf 3195205)) (node (lf 3825606697) (lf 7047028807) (lf 132506789404841) (lf 3408249)) (node (lf 792729753094504590) (lf 53331750412365) (lf 16443662563) (lf 113261375242286))) (node (node (lf 43431850270727) (lf 1396149973103861798) (lf 53332287348821) (lf 3244303)) (node (lf 102814874558603) (lf 4362592315) (lf 106390194929471084095537184) (lf 3424599)) (node (lf 58827831877675) (lf 58829174317131) (lf 1630361895557480490) (lf 3473791)) (node (lf 35737416572945) (lf 123709085573321) (lf 136905641320629) (lf 128655075131446))) (node (node (lf 113811198697611) (lf 106115288719541) (lf 1117012018962530504) (lf 3359023)) (node (lf 990895282651824268) (lf 96718788228421268019740704) (lf 16242229475) (lf 3260771)) (node (lf 1053937981860438154) (lf 1679437) (lf 13429734148749316948012) (lf 133050571571216)) (node (lf 106114751733905) (lf 8855446076609772716176) (lf 136905641107641) (lf 119859653066816))))) (node (node (node (node (node (lf 1138823) (lf 133053792796736) (lf 1138823) (lf 1138823)) (lf 8855234388183685070992) (lf 63227623530515) (lf 1121530463204868280)) (node (lf 7600842263877932630150) (lf 136902151184565) (lf 51133398212635) (lf 3522863)) (node (lf 53330676293649) (lf 12953551024) (lf 57731273252903) (lf 3457383)) (node (lf 3020251149) (lf 7315529805) (lf 130307833036972) (lf 1523770))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 133603213631667) (lf 6241820755) (lf 1711438234393477180)) (node (lf 1220755) (lf 12685107371) (lf 6241869901) (lf 3506491)) (node (lf 100617059377319) (lf 127007486189767) (lf 62129454243913) (lf 3506545)) (node (lf 26941189349415) (lf 12322848423588720590862) (lf 132506990543024) (lf 117658213859356))) (node (node (node (lf 13624369291) (lf 131957099724906) (lf 13624369291) (lf 13624369291)) (lf 12416622741) (lf 52232775721043) (lf 3187075)) (node (lf 1269787) (lf 106115557187765) (lf 6510338139) (lf 3342667)) (node (lf 11342766217) (lf 14564270279) (lf 1117024664621465768) (lf 3219847)) (node (lf 1450033) (lf 53331750412305) (lf 16309313747) (lf 128654538260526))) (node (node (lf 9731956875) (lf 101167352135846) (lf 66526963769429) (lf 3195173)) (node (lf 14698373275) (lf 4228309039) (lf 123709823844560) (lf 3391835)) (node (lf 10994736874783114616842) (lf 12175328519691929477130) (lf 130307900137643) (lf 95667175669776)) (node (lf 97318524526737) (lf 132505178595473) (lf 136355885252788) (lf 113262180548666)))) (node (node (node (node (lf 1105927) (lf 123159127523406) (lf 1105927) (lf 1105927)) (lf 63225610018867) (lf 63228026183699) (lf 1990843)) (node (lf 44532435656719) (lf 1116994424628740264) (lf 12765570287405265141786) (lf 3326259)) (node (lf 1417385) (lf 1679561) (lf 1612345298024710182) (lf 3359083)) (node (lf 7315267629) (lf 14832738507) (lf 62129722695729) (lf 1785946))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 1089971177462849682) (lf 7852499029) (lf 210015311609918)) (node (lf 1728659) (lf 35738222026805) (lf 6510321693) (lf 3408193)) (node (lf 127005875364007) (lf 118211393151111) (lf 66528037642313) (lf 3424627)) (node (lf 11142112670088899674126) (lf 113813078204559) (lf 64329148555347) (lf 128653330300956))) (node (node (node (lf 95117487743115) (lf 136355548954736) (lf 95117487743115) (lf 95117487743115)) (lf 9002857885867424759956) (lf 1540282755513507910) (lf 3350935)) (node (lf 50031738707979) (lf 103916399599773) (lf 6376087631) (lf 3457359)) (node (lf 15637815465) (lf 15638077641) (lf 1925227) (lf 3441021)) (node (lf 26941189333009) (lf 62128917192777) (lf 8121131123) (lf 102266795671606))) (node (node (lf 96216999387271) (lf 35737953558569) (lf 136903762043093) (lf 3162407)) (node (lf 85837127663781805736280084) (lf 35738222010401) (lf 1859683) (lf 3408225)) (node (lf 129204361732267) (lf 120410282221707) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 132503030849705) (lf 132506252353737) (lf 66528305946681) (lf 126456320278586)))) (node (node (node (node (lf 9597689991) (lf 133054732320846) (lf 9597689991) (lf 9597689991)) (lf 63225878437907) (lf 133605361377491) (lf 133056612221114)) (node (lf 7674638247921714299016) (lf 33539064422427) (lf 14832853147) (lf 3522871)) (node (lf 1368103) (lf 1630279) (lf 127008828350631) (lf 3244397)) (node (lf 12684992683) (lf 14027432077) (lf 13577380161132188991536) (lf 1966192))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 7852171315) (lf 14295916693) (lf 1056833)) (node (lf 1499283) (lf 4094124085) (lf 123709890977997) (lf 3522881)) (node (lf 1035923583082487942) (lf 1035945575462789254) (lf 13282196226605859799080) (lf 3342709)) (node (lf 97318524510351) (lf 114363102445710) (lf 1666395641519816754) (lf 100067235512366))) (node (node (lf 918828891648401546) (lf 11437260579666835947558) (lf 14430134471) (lf 3514795)) (node (lf 12550643867) (lf 864795044787683484) (lf 53332555735073) (lf 3342675)) (node (lf 1400875) (lf 15638012041) (lf 1630362445917470794) (lf 3383707)) (node (lf 62125695688721) (lf 123709085573325) (lf 8121131061) (lf 119858981978166))) (node (node (lf 113811198713999) (lf 66524816023593) (lf 136904298930389) (lf 3244331)) (node (lf 990895282651873428) (lf 96718788228421268288241712) (lf 194621209395299) (lf 3514795)) (node (lf 129204361715851) (lf 981897982156300426) (lf 7315742765) (lf 126453501706256)) (node (lf 106114751766673) (lf 8855446076609906966728) (lf 13872528070710125068344) (lf 136351925076026)))) (node (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 100617462112403) (lf 1089988771796639890) (lf 7315628093)) (node (lf 1204243) (lf 11584834534455803985946) (lf 53332555817037) (lf 3359035)) (node (lf 56628540203047) (lf 56630151012359) (lf 127558852591782) (lf 3408241)) (node (lf 15906250925) (lf 44535523139599) (lf 132507057660081) (lf 100066027552796))) (node (node (node (lf 10403045515) (lf 128658296356966) (lf 10403045515) (lf 10403045515)) (lf 12416622771) (lf 16443482325) (lf 8657969249)) (node (lf 1761415) (lf 4362575917) (lf 1008927827197329612) (lf 3293509)) (node (lf 7046832169) (lf 5973352521) (lf 136904835915977) (lf 3424633)) (node (lf 96768768688294) (lf 62127843434573) (lf 16443662547) (lf 117659421818926))) (node (node (lf 43433863553039) (lf 1396149973036711974) (lf 66526426882133) (lf 3162395)) (node (lf 12550627475) (lf 4362592311) (lf 106390194929471084095471648) (lf 3473751)) (node (lf 32438747488267) (lf 58829979639883) (lf 15906726115) (lf 3506559)) (node (lf 62126769446953) (lf 132505178595529) (lf 134706483601589) (lf 131953610063926))) (node (node (lf 11745222791) (lf 136901614297269) (lf 1117015867454554312) (lf 3408175)) (node (lf 1261710) (lf 106115557171377) (lf 16242262243) (lf 3309923)) (node (lf 1053944578930204810) (lf 5436448843) (lf 132507057873101) (lf 136349106503696)) (node (lf 132504104607913) (lf 1728595) (lf 136904835801273) (lf 123158187999296))))) (node (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 8855301943827363070096) (lf 63228026216531) (lf 136904768684216)) (node (lf 1187857) (lf 136902151184553) (lf 12765570287955625001034) (lf 3211569)) (node (lf 434217) (lf 12953518256) (lf 1612345848116297798) (lf 3211625)) (node (lf 7315234859) (lf 5436448781) (lf 131957301805228) (lf 1572928))) (node (node (node (lf 109962438189190) (lf 123159932829786) (lf 109962438189190) (lf 109962438189190)) (lf 133602945163411) (lf 7852433491) (lf 1056863)) (node (lf 10403094675) (lf 12550824107) (lf 6241869853) (lf 3522875)) (node (lf 127005338443943) (lf 113812943986823) (lf 62129454243881) (lf 3539313)) (node (lf 26941189316623) (lf 12322848423038629232654) (lf 132506722107568) (lf 119857237147676))) (node (node (node (lf 13624500363) (lf 133056611369066) (lf 13624500363) (lf 13624500363)) (lf 16443187381) (lf 48934106587207) (lf 3227907)) (node (lf 32437539397651) (lf 106115557187757) (lf 6510338135) (lf 3359055)) (node (lf 15637749927) (lf 15638012103) (lf 1080992019110232232) (lf 3375485)) (node (lf 35737416622125) (lf 62127843434513) (lf 16309313715) (lf 131953073193006))) (node (node (lf 96216999387275) (lf 1515577) (lf 66526963769417) (lf 3227941)) (node (lf 8043618171440365453450) (lf 1581121) (lf 15101296856) (lf 3490139)) (node (lf 10994736881380184383498) (lf 120410416455883) (lf 15772442827) (lf 100065222246416)) (node (lf 132503030849709) (lf 132506252353741) (lf 2039929) (lf 117660227125306)))) (node (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 63225878454323) (lf 12470404365078758055954) (lf 1925339)) (node (lf 44533509529617) (lf 1116998273120780456) (lf 121510733439179) (lf 3359031)) (node (lf 1482921) (lf 1745097) (lf 128108608643271) (lf 3391851)) (node (lf 7315365933) (lf 15906480331) (lf 62129722499121) (lf 1835104))) (node (node (node (lf 2885804043) (lf 133055537627226) (lf 2885804043) (lf 2885804043)) (lf 1089973376486105234) (lf 14564368595) (lf 1056889)) (node (lf 99516339626131) (lf 35738222026797) (lf 6241820701) (lf 3440961)) (node (lf 127005338427527) (lf 127007486173319) (lf 66528037642281) (lf 3506547)) (node (lf 11142112670088899641358) (lf 114363102478534) (lf 64329148555315) (lf 131951865233436))) (node (node (node (lf 112709673787531) (lf 136355683172466) (lf 112709673787531) (lf 112709673787531)) (lf 1499191) (lf 1540282755446358086) (lf 3416479)) (node (lf 10404368996933625331722) (lf 106115557138589) (lf 6376054863) (lf 3490127)) (node (lf 12416524425) (lf 14027399305) (lf 59930565173323) (lf 3506557)) (node (lf 62125695688745) (lf 53331750363153) (lf 66528306159669) (lf 105565330604086))) (node (node (lf 113809185431687) (lf 66524816023607) (lf 123709622509769) (lf 3309863)) (node (lf 85837127663781805736280076) (lf 35738221944865) (lf 63229100089443) (lf 3440993)) (node (lf 102815948431499) (lf 129207314800843) (lf 1941613) (lf 117657408552976)) (node (lf 106114751783057) (lf 123709085524113) (lf 66527500640313) (lf 128655343566906)))) (node (node (node (node (lf 11208302727) (lf 136353267253326) (lf 11208302727) (lf 11208302727)) (lf 11289668611578937106450) (lf 133605092909203) (lf 7852630109)) (node (lf 936845489248256140) (lf 32439015923739) (lf 120410684874907) (lf 3211577)) (node (lf 30239724216359) (lf 47834058006599) (lf 127558852821190) (lf 3309933)) (node (lf 15906218155) (lf 15906611405) (lf 13577380161132188794928) (lf 1982578))) (node (node (node (lf 9597722763) (lf 131956428636256) (lf 9597722763) (lf 9597722763)) (lf 4094107701) (lf 14832836821) (lf 8658034801)) (node (lf 1761427) (lf 4094124077) (lf 123709890977949) (lf 3547567)) (node (lf 1035927981128999046) (lf 1646665) (lf 136905372803303) (lf 3252619)) (node (lf 97318524477583) (lf 113813011087502) (lf 1666395641519685682) (lf 102266258800686))) (node (node (lf 1171471) (lf 11437260579666835947558) (lf 118761685926086) (lf 3547567)) (node (lf 14698127515) (lf 864795044787617948) (lf 53332287299617) (lf 3359063)) (node (lf 32438747504683) (lf 1663051) (lf 1630362445917470762) (lf 3408255)) (node (lf 35737416605713) (lf 132505178595533) (lf 13724918087124272185396) (lf 123157516910646))) (node (node (lf 11745222795) (lf 11511056563710617616424) (lf 136904298930377) (lf 3326251)) (node (lf 990895282651873420) (lf 96718788228421268288241696) (lf 133606435250403) (lf 3539297)) (node (lf 837765199746654346) (lf 1053955576194228362) (lf 7584194637) (lf 128652524994576)) (node (lf 132504104607917) (lf 8265082710607389065360) (lf 13872528070709319761976) (lf 113262583201856)))) (node (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 133602945179827) (lf 1089990970819895442) (lf 1711438234930479196)) (node (lf 3422773267) (lf 11584834533905444192282) (lf 6510321755) (lf 3391803)) (node (lf 56628003266567) (lf 56630687883271) (lf 127008761233574) (lf 3441009)) (node (lf 12684992653) (lf 43435743043599) (lf 132506789224625) (lf 102265050841116))) (node (node (node (lf 11476787339) (lf 131956831289446) (lf 11476787339) (lf 11476787339)) (lf 12685058227) (lf 14832803989) (lf 8657969217)) (node (lf 1761463) (lf 4362575901) (lf 1008927827197329564) (lf 3342661)) (node (lf 7046897705) (lf 7047094345) (lf 136904835915945) (lf 3449251)) (node (lf 96768768688270) (lf 53331750412361) (lf 16443662515) (lf 119858445107246))) (node (node (lf 43433863536651) (lf 12416639155) (lf 53332287348809) (lf 3391773)) (node (lf 14698111123) (lf 4362592303) (lf 106390194929471083827036192) (lf 3490135)) (node (lf 58827831894059) (lf 50033081278475) (lf 130307900334283) (lf 3539327)) (node (lf 62126769446929) (lf 114912858284177) (lf 136905641074869) (lf 133053121708086))) (node (node (lf 13892706439) (lf 106115288719529) (lf 1794139) (lf 3440943)) (node (lf 35736342732817) (lf 106115490054320) (lf 1892455) (lf 3342691)) (node (lf 1417261) (lf 6241755211) (lf 132507057873069) (lf 1277980)) (node (lf 132503030800529) (lf 50033618231379) (lf 136905574121688) (lf 126456722931776))))) (node (node (node (node (node (lf 1204363) (lf 117661569302606) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 50033618214931) (lf 1990891)) (node (lf 44531361898509) (lf 864792845495992488) (lf 12765570287955625000986) (lf 3162419)) (node (lf 434221) (lf 630857) (lf 1612345848116297766) (lf 3309929)) (node (lf 4094042157) (lf 7315628109) (lf 1974385) (lf 1687630))) (node (node (node (lf 1138699) (lf 126458467762266) (lf 1138699) (lf 1138699)) (lf 837769598330101906) (lf 6241853525) (lf 1056831)) (node (lf 1269907) (lf 846779546229620890) (lf 6510321749) (lf 3350935)) (node (lf 127005875314855) (lf 127008023060679) (lf 66527500755017) (lf 3359091)) (node (lf 34637770743847) (lf 114912858300559) (lf 1085497268139327664) (lf 123155772080156))) (node (node (node (lf 7453250302387237781643) (lf 136355146301546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685058197) (lf 12617996333166656897094) (lf 3293443)) (node (lf 50031738724379) (lf 106115557187741) (lf 6510338127) (lf 3408207)) (node (lf 12416589993) (lf 13490512009) (lf 1117020816129196200) (lf 3391869)) (node (lf 62125695688749) (lf 62128917192781) (lf 1099011914909499570) (lf 133052584837166))) (node (node (lf 113809185431691) (lf 35737953558581) (lf 12691900403601495457864) (lf 3309861)) (node (lf 1286173) (lf 35738356260921) (lf 15101296848) (lf 3318163)) (node (lf 102816082665643) (lf 129206509478091) (lf 15772442795) (lf 102264245534736)) (node (lf 106114751783081) (lf 123709085556881) (lf 66528306077785) (lf 119859250413626)))) (node (node (node (node (lf 4764852231) (lf 128656685744206) (lf 4764852231) (lf 4764852231)) (lf 32439284424723) (lf 12470512451469814947858) (lf 1925307)) (node (lf 792713258540826760) (lf 1531963) (lf 14832853203) (lf 3408183)) (node (lf 1482925) (lf 1745101) (lf 128108608643239) (lf 3441003)) (node (lf 90673421238059478307651596) (lf 14832771277) (lf 62129454063665) (lf 1884262))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 1482805) (lf 14832804051) (lf 1056881)) (node (lf 116558702747794) (lf 35738222026781) (lf 6241755165) (lf 3473729)) (node (lf 127005875298439) (lf 963883583378350214) (lf 13282160193960348811304) (lf 3277173)) (node (lf 11142112669538808283150) (lf 936862535504150670) (lf 64329148424243) (lf 133051376877596))) (node (node (lf 95118293049483) (lf 34638441930803) (lf 14564384979) (lf 3449251)) (node (lf 10537361555) (lf 106115557073053) (lf 1843297) (lf 3539279)) (node (lf 15637881001) (lf 15638143177) (lf 59930564976683) (lf 3539325)) (node (lf 35737416622097) (lf 62127843385361) (lf 7852679221) (lf 113261912113206))) (node (node (lf 11745239183) (lf 66524279136297) (lf 136904298930391) (lf 3326247)) (node (lf 846763051944411276) (lf 35737953509409) (lf 194620672491619) (lf 3473761)) (node (lf 102816082649227) (lf 120410416439435) (lf 7584194667) (lf 119856431841296)) (node (lf 132504104607919) (lf 132505178546321) (lf 13872528070710125199448) (lf 131953878499386)))) (node (node (node (node (lf 13355786375) (lf 119861129461846) (lf 13355786375) (lf 13355786375)) (lf 11289920813158069854226) (lf 1089990970954121427) (lf 7852630077)) (node (lf 936845489248256136) (lf 11584834534455804051498) (lf 990912328639266970) (lf 3309881)) (node (lf 56628540153895) (lf 56630687948871) (lf 127558852821158) (lf 3285391)) (node (lf 12685025453) (lf 14832738445) (lf 13577380161131920359472) (lf 2031736))) (node (node (node (lf 10403029131) (lf 133055940280416) (lf 10403029131) (lf 10403029131)) (lf 3825639445) (lf 16443449557) (lf 8658034785)) (node (lf 14429905043) (lf 4094124061) (lf 123709890928797) (lf 3178821)) (node (lf 3825541159) (lf 5973286983) (lf 132506789404873) (lf 3375481)) (node (lf 96218744414351) (lf 1712209) (lf 1666395090623021106) (lf 105564793733166))) (node (node (lf 25839664226311) (lf 1396149973103861810) (lf 1777753) (lf 3383707)) (node (lf 102814874558611) (lf 851282596235411612) (lf 106390194929471084095537232) (lf 3408215)) (node (lf 58827026571307) (lf 50033081294923) (lf 1630362445917274154) (lf 3441023)) (node (lf 62126769446957) (lf 114912858316945) (lf 136905641320661) (lf 126456051843126))) (node (node (lf 13892706443) (lf 11511308765289750364200) (lf 1008925627905638600) (lf 3457325)) (node (lf 8117414155484147122316) (lf 96718788228421268288176160) (lf 15705358563) (lf 3162467)) (node (lf 1053944579064430763) (lf 1053962173263995018) (lf 7584194605) (lf 131951059927056)) (node (lf 132503030833297) (lf 8855378520966094717072) (lf 136905641238745) (lf 117660629778496)))) (node (node (node (node (lf 1368199) (lf 131955757547606) (lf 1368199) (lf 1368199)) (lf 102816485367955) (lf 1089990970954113170) (lf 1711438234930479164)) (node (lf 5570256915) (lf 12685107379) (lf 53332555816989) (lf 3440955)) (node (lf 56628540137479) (lf 12027664488512367419398) (lf 1908841) (lf 3457393)) (node (lf 15906349229) (lf 12322848423588720623686) (lf 132506990739664) (lf 105563585773596))) (node (node (node (lf 13624270987) (lf 133056342933606) (lf 13624270987) (lf 13624270987)) (lf 16443154611) (lf 9003002018649834406036) (lf 8657838145)) (node (lf 14429905031) (lf 4094074909) (lf 1008927827197264028) (lf 3211591)) (node (lf 11879653543) (lf 7047159881) (lf 136905372803273) (lf 3473785)) (node (lf 96768768655502) (lf 62127843434569) (lf 134706483716307) (lf 123156980039726))) (node (node (lf 43433863536647) (lf 12416639143) (lf 66526963769431) (lf 3490077)) (node (lf 12550627467) (lf 4228341815) (lf 106390194929469984315408416) (lf 3211609)) (node (lf 58827026554891) (lf 58829174300683) (lf 15906726091) (lf 1179664)) (node (lf 91882494582086001678942224) (lf 132506252353743) (lf 136355885498580) (lf 136351656640566))) (node (node (lf 113811198697607) (lf 136902151184567) (lf 51133398278219) (lf 3457327)) (node (lf 53328528777233) (lf 106115490054320) (lf 57731273482311) (lf 3359079)) (node (lf 3288703019) (lf 7315497035) (lf 132507057627309) (lf 1425454)) (node (lf 132504104607889) (lf 63227757764691) (lf 136905574121656) (lf 128655746220096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213e3b881d30f7d 0x21460e981dd0f6d 0x21443b181d10ed1 0xf04263839e90a3) (w 0x21561a4831090a7 0x215e1da83410761 0x1bfa42cc3130a09 0x1cf433e46ff8ea6)) (q (w 0x148441c485b8e02 0x14843c7485d9062 0x21863a986a890bf 0x218e03983d70761) (w 0x1cea359c6550d65 0x1ab635688658e7a 0x219e39d873d0e39 0x22434c4f50a29))) (q (q (w 0x1d4c33c486b882a 0x1cec39e86ec90db 0x21be29085ee8e77 0x195e32b87510c55) (w 0x1ba2438c7530e6d 0x1d4c3a848738ea6 0x21de31586e910eb 0x1d4c34d487989ba)) (q (w 0x20f41e887728d37 0x1c0e328870290f7 0x21d439b487d8a16 0x21fe437862b10eb) (w 0x1a3233cc8610cf1 0xd2c2a4487190e2 0x220e0a285489103 0x2152442c0190765)))) (q (q (q (w 0x22261d988878712 0x222e3a887530e31 0xf761eb83dd0621 0x199c088817d0211) (w 0x223e0b881c0911b 0x1c62448c11b0351 0x74417c489390da 0x225e3ad862a912b)) (q (w 0x4d244cc3130765 0x226e0de81c1027e 0x1f2a3dbc2e10f6d 0xed244ec2d905b6) (w 0x5740d548899112 0xb7416c87b4913f 0x22862f685968f6b 0x1ba438c82f909ba))) (q (q (w 0xca43b948a38d52 0x1d0434348a58eda 0x42410b86610d0f 0xd142888546914f) (w 0xf541b483ac9153 0x22b615882f29157 0x187a457c2450bc5 0x22c631685d30566)) (q (w 0x22ce0e6852d0b25 0x89a45ac0150049 0x1a6c35448b78476 0x22ee09585169173) (w 0x22f63a387490dd5 0x3ea45fc3df09d1 0xb6417b48c18102 0x231637986f09187))))) (q (q (q (q (w 0x231e26d86b18d62 0x1d64365c7210d95 0x232e0fd83049193 0x1b32466c3eb09d1) (w 0x233e34086cd8de6 0x1aaa327c64f0d21 0xbdc348c7470e92 0x1b863a986e08d57)) (q (w 0x194c35148d18dd2 0x234e3a4869c8d47 0x1d12351c6a30dc9 0x34400448d58dc2) (w 0x65c16b48d7819e 0x236e180830511b3 0xc2446ec64b0d79 0xf6418848df8cd2))) (q (q (w 0x238e19483ac91c3 0x18aa470c4b311c1 0x66c18147578eae 0x239e09581ba91cb) (w 0x19fa209c41308a9 0x1dc40548e98ca2 0x1dc00448eb8012 0x23be1e9831091db)) (q (w 0x374478c0e10011 0x1a363a9868c91e7 0x1b5236cc73d0db1 0x195439246d58ea6) (w 0x1c843ac48f58b2e 0x6b433fc62b0cfe 0x23e632a868291ef 0x1b6436448fb835a)))) (q (q (q (w 0x23f60f083028d93 0x1f543e8845f0fbd 0x23fe36a86e88fa3 0x198a480c7490e8d) (w 0x240e08486950e86 0x194e32986f109b5 0x3ea482c4b10621 0x242606f890780ee)) (q (w 0x6f2485c1e10221 0x1adc184490d8102 0x4243258668921f 0xc2411b86bd0c97) (w 0x19a603a80fa846f 0x422485c1e71215 0x36c00446638cc6 0x1fd2489c0df1223))) (q (q (w 0x7bc17f491591da 0x24663048794922f 0x1a3a48dc1ef0f25 0xdbc004491d91a6) (w 0x24861108008923f 0x1ba4362c7530d89 0x1b8e3a486e29247 0x18b440246d78dae)) (q (w 0x7bc3e449258c66 0x249e317862d1096 0x24a6318862d1071 0x112c28487030db5) (w 0xec41c584e69257 0xc0a496c08107a6 0x18bc3c9492f83ea 0x22a60a288a89263)))))) (q (q (q (q (q (w 0x139c1d6838b0621 0x24d611e82629267 0x242a49bc3d31265 0x146a49ac12b126a) (w 0x4ac0e049398256 0xec419980451277 0x209a49ec0790766 0x250641f893f880a)) (q (w 0x18ac17b88610ea1 0x1ea24a1c2bd10c3 0x200a4a2c7eb055e 0x1eaa4a3c7f9080a) (w 0x6540dd4949857a 0x252e1ef81e50b46 0x251e3068607128d 0x20ca481c90304ed))) (q (q (w 0x5bc0de494d89da 0x16841a58546929f 0x16f411649518b46 0x1bcc3ad4953847e) (w 0xd241a785a48eb7 0x255e328871e92ab 0x25663dd845f0f91 0x256e3d384a51049)) (q (w 0xfe24aec3910b09 0x1c2a4afc30d061e 0x219c2fa470b8ea6 0x258e19683b292c3) (w 0x259615b815d0535 0xa26146810d0511 0xa36085810f0515 0x1caa4b3c1cf05f1)))) (q (q (q (w 0xe241bb472b8e7a 0x25ae1d983b512d3 0x160a393c7530e4d 0x16942d087538722) (w 0x16924b7c14f12db 0xc2c1c889718a8e 0x8024b9c9510b06 0x1f40044975828e)) (q (w 0x1f4c08d882692ef 0x25ee03e88ec92f3 0x17d24bec24105ad 0x2d4004497f8e6e) (w 0x23c24c1c0bb1303 0x2ec48948f18176 0x644088498581f6 0x26260a38110930f))) (q (q (w 0x19844c5c7410c81 0x57c4c6c1090002 0x1c43b3415f82ae 0x13143c4498f8fc6) (w 0x264e3a487289323 0x95a4cac0810efd 0x18a4394864d0d1e 0x95c43885f28c9b)) (q (w 0x189432685b50886 0x5740d744438c52 0x1a3e4c8878c8c9b 0x19e60d5867905ed) (w 0x190632186410001 0x22321c3410665 0x21c605c87298166 0xeca4c8c9010e35))))) (q (q (q (q (w 0x172c2da49978042 0xed432183b09333 0x5ea4cdc36f0c87 0x1d2433d499d8322) (w 0x6fa34ec69d133f 0x1e5a4d0c1c1133a 0x22e414d49a384da 0x269616b82fe9173)) (q (w 0x42c08689a783f6 0x1fcc0ae87c89353 0x26b60ae87829357 0x26be3c684c30f15) (w 0x1a924d8c3db0621 0x172c31046558caa 0x26ce08d850a8d4b 0x110a4dac69b0e89))) (q (q (w 0x9b417c44438b96 0xf440e98596936f 0x1c7c32886ae9373 0x1abe4b085968ca3) (w 0x4ca38fc91d04a9 0x7e4088491d827e 0x26ee03d800892c3 0x26f6020803d01f5)) (q (w 0x1c84388417582ea 0x64c0cb81bc8e23 0x270609f81bc937f 0x155a4e1c2110531) (w 0x1d2438649c582ba 0x272611f822a938f 0x167a4e5c655052d 0x224c0d549cd8a6e)))) (q (q (q (w 0x1c364cf870c9127 0x1b02368c7410da1 0x12c447046c18e82 0x267e27284e911c3) (w 0x2624e7c3df09c5 0x73c3bb49d186a2 0x6840e887c58f8a 0x1f1642887c493a7)) (q (w 0x1c624eac56f0c45 0x15bc2ca49d78daa 0x1c0639e870093b3 0xc4239ec3290769) (w 0xadc3cf49db8966 0x277e21a831093bb 0xeb24f0c0810761 0x1f448a49e38642))) (q (q (w 0x43c10249158fea 0x168c0a5854693cb 0x11b418849e78b3e 0xf7c2d149e988d2) (w 0x27b623a831093d7 0xc424f7c15d0fc1 0x9142f049f1885e 0x276a4f9c5fd0c0a)) (q (w 0x13b43ff49f58962 0x147c30249f78ffa 0x53c2a249f984ca 0x18124fdc5fd0c02) (w 0x5cc0e049fd8296 0x2806388855693ff 0x23ba501c5010b25 0x1c41d748ef87b2))))))) (q (q (q (q (q (q (w 0x67c4724a0587c2 0x2041da48e592ba 0x28261ef83ac940f 0x1e2a341c8f50d05) (w 0x90418148f58996 0x43c1018a0b860a 0x23d43c34a0d821a 0x7e4012809091eb)) (q (w 0x1ada507c063012a 0x1ade18480011316 0x89c4c5c23d0601 0x83c4c64227916e) (w 0x9242f14a118412 0x284e21784e48bc7 0xc0450ac1470515 0xfac1884a178606))) (q (q (w 0x286e03180fa9433 0x2876274838f09c9 0x287e185830f08f2 0x3ea510c4c90f15) (w 0xfb41884a23814e 0x1e1c2668788944b 0x28a613e8300944f 0xc0246fc8df0211)) (q (w 0x1392515c305032e 0x1e8a516c4e70692 0x1e22517c817018e 0x46c3c74a319442) (w 0x28d605580c09467 0x12fa51bc343065d 0x137225ec4bd061e 0x1bcc39144bf87a2)))) (q (q (q (w 0x28ee0a081109473 0x28f601d801b0011 0x2251fc36d0759 0x13e205fc0b7017e) (w 0x9e44854a418a26 0x29161f384e69487 0x21d631588750be5 0x21dc26c4a478b96)) (q (w 0x2926371875490ef 0x1274525c62b090a 0x1ada526c4c30c62 0xbd2527c35706ba) (w 0x160a528c633057a 0x7ec2d04a53872a 0x295e2b7855294ab 0xd1e00b83470049))) (q (q (w 0x14d42d2414d829a 0x26262ec898894b3 0x296e20383fd0d6d 0x70c52ec51f0b49) (w 0x27b623989ec94bf 0x294a50cc3e51431 0x29862d2859f0336 0x92531c1690221)) (q (w 0x4e04c80950026 0x702532c49d0911 0xec1d849c19382 0x1a9c3614a678086) (w 0x29a600083610c92 0x119a378ca390de1 0xc2435c87430dbe 0x148c1e5859088cf))))) (q (q (q (q (w 0x28e606a80fa8dbf 0x248e26e8923073d 0x145a535c2850221 0x1372536c1270a72) (w 0x1d6c36e4a6f877a 0x1d54315475b8c56 0x29ce255887694e3 0x1d5253ac49d10ed)) (q (w 0x18ac3a3c7470e92 0xc2253bc61d0eab 0x9f408846bd8d7a 0x29ee3a2861e94f3) (w 0x135a348c6910c45 0x1b723a8c75110e6 0x1d1c31146dd8de6 0x19543ae47478c56))) (q (q (w 0xa76315829d10e7 0x1d74349c6b50d25 0x1d1a35ac62b04ae 0x8422a4747856e) (w 0xec400e83ac94fb 0x2a0615b829894ff 0x1152541c2650609 0xcca542ca7d0662)) (q (w 0x1652543c3ad14fe 0x11bc4fd4a898782 0x98c00f81329517 0x234646884da951b) (w 0x2a3e1ca839109c5 0x18aa548c43113f5 0xa04088488b9116 0x2a5629085049527)))) (q (q (q (w 0x181254bc27d04c5 0x2a6629e85170282 0x14f454dc1270a2d 0x145c011832e953b) (w 0x1472550c515153f 0x220c28e4aa3865a 0x14d42fe48838a2a 0x2a9e37484da954b)) (q (w 0x1512554c367150d 0x17243104aab828a 0xd8e0178362955b 0x19ba35dc6bb0611) (w 0x1752337c30911ba 0x11bc54247318e62 0x1d463a8862a91bb 0x293a557c5410221))) (q (q (w 0x1b92558c40707fa 0x21cc31546e58de6 0x2ace28f850490e7 0x442439c8730531) (w 0x29242434ab583ea 0x10d42744a498c56 0xc5c1cf4ab789ce 0x214e18b88529573)) (q (w 0x115255dc0a90011 0x14d42cf4abd8652 0x2326464862a957f 0x22d2560c27f0c01) (w 0x249c49248b58286 0x1f1617287c4924f 0x21ba2f1c43b0bc5 0x1d44ff486f8c6a)))))) (q (q (q (q (q (w 0x29962618a6493ff 0x22b2459c6351165 0x18ec25f48ad85b2 0x24d617d8934897f) (w 0x248a561c4b709c9 0x130c53a4923898e 0x24de1858936958b 0x228a4a1c6331285)) (q (w 0x191c00048a38c72 0x192632480008c8f 0x422000c6450001 0x199408446458cc2) (w 0x42633381088cc3 0xc220c7c677031d 0x1d7431543098d72 0x18ae3ac862a8ccb))) (q (q (w 0x63a32ec7490cb9 0x1bcc32f418f8e42 0x199e3a086f68cbf 0x19aa32dc7410cb5) (w 0x1d04338466b8e82 0x198e3a186628ce3 0x2184c7430611 0x1cd433040018e6a)) (q (w 0x19de38b86f88cc3 0x1aea323c6e70c8d 0x1a9c33a46b98dce 0x1a2e353868a8ceb) (w 0x192234cc6a70d31 0x18cc45646498d4e 0x1aee17089648d4f 0x2b12373c0031279)))) (q (q (q (w 0x116c35c46f38c62 0xc4c1d646f788c2 0x1c5e1ad8ab88df3 0x25c2363c6e30d8d) (w 0x1c862c1819b0216 0x31c540473593ce 0x1d0e12e88b68e83 0x164c30f82e90be1)) (q (w 0x195c4ab89010e6e 0x187a3a4c62b14e2 0x540994759936a 0x1d760cb8110802b) (w 0x237a456c2af05e9 0x30249ec5270a52 0x195c35449658032 0x2a06445859492e3))) (q (q (w 0x3ca55cc1fb0221 0x3ea562c2c701a6 0x2b2602a8ac78186 0xeb4565c03f06ed) (w 0x66c2c14acd8766 0x192a567c59f0b4a 0x23542444ad18576 0xadc25280c70c46)) (q (w 0x2b562eb8aa495a7 0x2b5e18c83150d6d 0x34407d803501e1 0x2b6e167830295b3) (w 0xbda56ec6e314e1 0x2ac20c46918d22 0x28c12380b095bf 0x1bf2123c0f101ea))))) (q (q (q (q (w 0x12e45224ae18c92 0x2b964c8861e95c7 0x442573c97105f1 0x140724ae98a7a) (w 0x2bb60ac88de95d7 0x2982577c0b90011 0x70c3484af18a6a 0x14d42cf85a50ada)) (q (w 0x2a062b78a808d23 0x2b52579c13f04c5 0xaa41814af588e6 0xc6c1d14af78386) (w 0x2354243405980b2 0x2be6132830091ab 0x29aa391c6e50e45 0x15b42d14a6b8506))) (q (q (w 0x2a0a57dc1c30c46 0x23543104a838386 0xeca57ec2b7018e 0x2bfe01f80030666) (w 0x16bc2434b0186ee 0x442581c6210e82 0x1aac3104b0583e6 0x1aae2e584a5057a)) (q (w 0x2c1e03480630011 0x2c2618c8315149d 0x1c1a585c5c90b61 0x1ae438a4b0d8d72) (w 0x14ba38ac18d0af2 0x29a2382c6630e0a 0x129457e437f86fe 0x2c3e166811095fb)))) (q (q (q (w 0x2c462bb857511bd 0x17a418281c30b2d 0x65c1014b1384ca 0x17d258ac3050602) (w 0x17bc38c87371626 0xb141814b138e6e 0x222c2c84b1783ea 0x2c6e2b785909633)) (q (w 0x2c0a58ec5351541 0x165a581c4a5018e 0x292a58fc2f70ca2 0x231426b4a4b86b6) (w 0x2c8e1e087509643 0x1152592c56f0c39 0x1214593c31307f6 0x1154055841c9653))) (q (q (w 0x15e638985789657 0x1c4e19385370a29 0x1452596c1ff0605 0xd042cf4b2f864e) (w 0xc642254b31868a 0xe041be839e9667 0xdd61c68374966b 0x2259bc21d0221)) (q (w 0x2842064b398156 0x13ba050c5b30b62 0xd8c1cf4b3b8df6 0xdf42a943638746) (w 0x192c3844b3d870e 0x2d0645e84d8967f 0x145a592c5cb1649 0xbe25a1c51d068a)))))))) (q (q (q (q (q (q (q (w 0x28642734b458d52 0x76c13986a6968f 0xac44b888c29693 0x2d362b685a69697) (w 0x18825a7c317088d 0x76c17945eb8bd6 0x174c2e88b1104e6 0x16425a8c6230c42)) (q (w 0x2d561dd8b538aea 0x2d5e5a3846909c9 0xc9e18683271655 0x2d661858537159d) (w 0x98a5adc4ef0b61 0x2ec0044b5d8446 0x2d860ff830496bf 0x188413285c90bfd))) (q (q (w 0x1bac359890105ea 0x1a441db84db0dea 0x198433981628d23 0x1a425b1c17f0ce7) (w 0x1b0448746918a6a 0x194c44b436386c6 0x2c3658685308ca7 0x188a5b2c27f05fd)) (q (w 0x12ac15b84db117a 0x2d9e2198246917b 0x145c28a80230261 0x99422b860096d3) (w 0x2db629f831096d7 0x2dbe238846b0621 0x135a597c53b165d 0x2a825b8c4a708b2)))) (q (q (q (w 0x27ca5b9c5150686 0x14d45528b758876 0x10d41c7885496ef 0xc3429f89f290ab) (w 0x2dee2bd859e96f3 0x230a5bec2b105e9 0xd2c4f94b7f8562 0x1cac2d84b81861a)) (q (w 0x147c2844b838eae 0x2e1e13d8600970b 0x119a5c4c2490bc1 0xa043024b8b8842) (w 0x2e3e10c8110971b 0x2d3a5c8c021146d 0x28645bd4b4f880a 0x1d6e3ad8b4e96f7))) (q (q (w 0x1a425c3c5d9170d 0xd245ac46918562 0x2e562eb84771727 0xbfa58dc3c11635) (w 0x13d45974b97858a 0x2e663338644965f 0x2c0a37cc3550df1 0x1c407d4b03856e)) (q (w 0x111c37c84849737 0xc4237cc6d50dc2 0xca428a4b9d8af6 0xeb41a18a86973f) (w 0x77c33186849743 0xcae195888483bf 0x1a1648786c106c1 0x1b062a085350265))))) (q (q (q (q (w 0x22161e880ff09b5 0x180a342c0330d09 0x1652301c5c904ca 0x10142244ba38de2) (w 0xc341908b2a974b 0x2ea601e83b0974f 0x1afa39dc73b09b1 0x76c32543098612)) (q (w 0x45c28346bf83ae 0x101437c4bab8a52 0x2eb611888a68df3 0xc025d7c3550761) (w 0x1ae43984bb184fe 0x2ece1c589de8e63 0x2ed644b86e50911 0x167a5dbc3710761))) (q (q (w 0x14d44718bb9871a 0xd9c1d64bbb87aa 0x26c61ea89b0977b 0xc441ed853f159d) (w 0x278e1ed89e2977f 0x1692554c30b1551 0x2b2c1d94bc1828e 0x3ea565c32911c6)) (q (w 0x2f161da8bc38086 0x1d72390c38d0e41 0x67c1814bc7847a 0x2ee65dc8ace9793) (w 0x2b3a390c72113cd 0x18243038acd068a 0x2e925e5c3db0616 0x2f3626c86e90daa)))) (q (q (q (w 0x15625e7c45f09b9 0x10b420e4bd182c2 0x2f560558abc97a7 0x2f5e28a834f1105) (w 0x26325ecc6dd0e59 0xa042ff416182c2 0x163c17c4bdb8a7a 0x219435484dd0bea)) (q (w 0x225c3ab8657118a 0x12fc378859697bb 0xc941d94bdf87a2 0x2f862028446864b) (w 0x2f8e190841508a9 0x1b5e24286d70899 0x2b325f2c6a30535 0x81c1314be78686))) (q (q (w 0x2fae21d831097d3 0xa6a5f6c1f51571 0xe542cf4bef8caa 0x14d428a4bf18622) (w 0x2fd61e989ec97e7 0x2e225fbc2850c09 0x18041808bf98876 0x2ff62b5861297f7)) (q (w 0x17825ffc2c30221 0x300e2ff8c01886e 0x2e8e1e88ba3097d 0x852602c1f91609) (w 0x16c42d98403049e 0x191437e868709de 0x2c4210acb110c96 0x852127c5d30ba2)))))) (q (q (q (q (q (w 0xafc15b852d0a56 0x17cc2f7886f0582 0x172c3108b250c3a 0x240437487270c4e) (w 0x85637688650dd6 0x2ce215fc0c7090d 0x19c40b242c1803e 0x10a411b44038c8a)) (q (w 0x3ac09c8189070a 0x231c5bf40eb81da 0x7c0044189893a 0x6fa1c2c041046f) (w 0xf5c1bb442983da 0xadc3114671876a 0x14ac2968b108d0f 0x194632889d8918f))) (q (q (w 0x442603c09d114d 0x1af2604c2cb0592 0xae417a4c0b8a46 0x7243224c0d84e2) (w 0x22e45bf4c0f838a 0x12dc18848b98562 0x7240844c118972 0xd9c4314c13838a)) (q (w 0x5340a8860490c7 0xb3c088414d868e 0x6f260bc2cd182b 0x1e41da4c1983ca) (w 0x307621684189837 0x6ea4edc43513b5 0x2dec4f64c1f82f6 0x49428b4c2188e6)))) (q (q (q (w 0x309643285ee9847 0xeca613c0d301f5 0x10b456f4c298102 0x248e1e1892295bf) (w 0x139a615c43708f1 0x7cc56d4c2d87c2 0x30be166830095b7 0x24404a8149068d)) (q (w 0x3d405280f8868f 0x5441a98012814b 0x51409a4c318132 0x179e2f3861c9867) (w 0x2ffa61ac1250375 0x6740294bff858a 0x1aea61bc0f101e6 0x44c0e04c39818e))) (q (q (w 0x1aec4da89d49877 0x1c042834c3d856e 0x2dd65ba85fc987f 0x2542620c56d0b29) (w 0x6aa621c10b03ca 0x1a0c0d64c4591f2 0x27640ae88928d07 0x281c4b483b29127)) (q (w 0x311e0ca811092d3 0x187a624c0411341 0x23c407d4c4b8ae6 0x313e0c0898c989b) (w 0x19460ee865116fd 0xec419480451135 0x1dc5e24c518766 0x14740a28130978b))))) (q (q (q (q (w 0x2b842794c538a2a 0x1a7634e829a95c3 0x20d262ac6071065 0xf8c3b84c5790ba) (w 0x31660e881cf106a 0xa6262dc4eb0ab1 0x1c342ab471f8e3e 0x31764c087888e1b)) (q (w 0x17fa62fc3290a39 0x38407d4c618a8a 0x31961948c5298c7 0x1e1c34780b512f5) (w 0x2d4626878d098e 0x137a347c9af0d1e 0x1d9a26fc9d90de2 0x8442da46f183a6))) (q (q (w 0x184000865892f7 0x186184831e8003 0xfe2184c60d0f21 0x264c2da431f871e) (w 0x26be47c81a88cb3 0x2e5a626c21104a9 0x16c0d64c6783ea 0x6c00e851c98d3)) (q (w 0x73c15882f6803b 0xc00380c098d7 0x2ebe1db8bae98db 0x2632221c2110885) (w 0x2fa24c6c15502b6 0x19540d482970226 0x2e455d4be991f2 0x13ec28e4c6f84c6)))) (q (q (q (w 0x31ce08d883098e3 0xf6c56783450765 0x31de29a851698eb 0x434085813f1349) (w 0x269613180b90266 0xb7c10482b3052d 0x13a425b88ee98f3 0x31f603e896298f7)) (q (w 0x2e7263fcbb309cd 0x2fd42734b9d92aa 0x320e34784e51903 0xcca642c3450665) (w 0x24ec1994c878686 0xc5e2804118da 0x13b42d94c8981f6 0x323629f859e9917))) (q (q (w 0x165a647c3170745 0x19fc0d74c91878a 0x23de08d88f68cff 0x1e02639cc730fa9) (w 0xaf43d34c9385c6 0x325e24e878a992b 0x1d7a630c10d18c1 0x18bc2c84c9987a2)) (q (w 0x272e4e586649937 0x23442444c9d8562 0x23463148627093e 0x327e0dd819302f5) (w 0x6ea650c6c70741 0x44251ec1bd147a 0x182c1154ca3858a 0x79451e422b854e))))))) (q (q (q (q (q (q (w 0xd6c1e188d0994b 0x26ee03a89ba91a3 0x1f8239dc73b0be5 0x2d0c19747b78f6e) (w 0x32a627a851c994f 0x32ae3fe83170fed 0x6ea656c40515f9 0x1472657c1470282)) (q (w 0x31240e04cb18626 0x32ce21784189893 0x32d60a381410371 0x32de1e183d11021) (w 0x1d9c3ce88d10fcd 0x384468c7ed0fc6 0x234265cc0c301be 0x2406180db01ba))) (q (q (w 0x244c3f448d19972 0x32ee13c81109973 0x1eda65ec2e10efd 0x28642d247b58f6a) (w 0x32fe60a83028f6f 0x22743f082df0f99 0x1fa424f879c9983 0xb7e16f87809987)) (q (w 0x331e3c18cc5817a 0x6ec03d81410269 0x1bf42784cc9837a 0xd6c1cf4ccb8c96) (w 0x139c1c980f8999b 0x1040bd4ccf8972 0x331a65ac0fb196a 0x331e05a89bb130a)))) (q (q (q (w 0x261605a89bb1309 0x1e12668c1290381 0x33563bf8cd385ba 0x335e3de82e30fa5) (w 0x1dfa66cc27d1975 0x12ac3d24c939926 0xf0c3bd4cdb893a 0x172c4094cdd902a)) (q (w 0x33862e5879499bf 0x1cea671c5cb0ef1 0x130239dc6290c4e 0x324a672c4e5143a) (w 0x261a663ccc7017a 0x2a41154ce7828e 0x13b43eb4ce9854e 0xc0c15081b899d7))) (q (q (w 0x33be305879499db 0x1652678c2c30601 0x15bc1e284890e46 0x25a43c8878706b6) (w 0x246c3af81c102e2 0x129467681c303da 0x1e143be8021003e 0x3ec06180e30f16)) (q (w 0x1ec00186290c4e 0x1c8e3c082db1926 0xa9a676c0df01f5 0x79c08882c3043e) (w 0x32ba679c1b303c2 0xb140888cf58546 0x33cc18283030482 0x324c03a800901b6))))) (q (q (q (q (w 0x1c8c3c082db0f0a 0x33e606d80fa99ef 0x33dc3918ced0011 0xc0a391ccf719f2) (w 0x1ec03a800919e6 0x1e1406982c701f6 0x1c8c649878105b6 0x3cc1cb80528e47)) (q (w 0xb6c3fc40f381de 0xc342604c938fa6 0x6cc1814cf38616 0x256e66d895a99ef) (w 0xc1267cccf31459 0x115c2724cfb850a 0x4b40df4cfd8932 0x1ac0dc4cff803a))) (q (q (w 0x182c27d851680d7 0xf9c5124d018c1e 0x6400f81be87cf 0x34160f281109a07) (w 0x181c27c4d0783d6 0xd3c5554d098ad6 0x1812685c5ff0c02 0x178421b830d1556)) (q (w 0xedc2744aab9a16 0x343e18783f49a1b 0x5ea688c3c109b5 0x42c65781bf007a) (w 0x164a657c1470282 0x1b241cf4d138a42 0x28645ac4d15888e 0x14d42d04b59861a)))) (q (q (q (w 0x346650c84e29a2f 0xc4268dc35b0911 0x10ec6724d1d87de 0x141984d1f89ca) (w 0x2c62198c41d1656 0x152258cc62f0ade 0x41410b4d21869e 0x191c33686890242)) (q (w 0xa5c14d800d013a 0x21b434d81a90356 0x4160ae82f30d52 0x1a6c0d5802b0535) (w 0xbcc08286a910da 0x5742aa410582ba 0xd3c1a188688cdb 0x348e46781ac8d13))) (q (q (w 0xec21b6c36d0761 0xb52692c3e100e6 0x2e5a169c2d3021e 0xe2c56642d584fe) (w 0x1fea5cbca870666 0x18aa693c6310c66 0x1b5a43ec4ed10fa 0x31c5da4d29880a)) (q (w 0x25643df4bb585c2 0xc1412f81b88f7f 0x7bc0f683f692b3 0x21c4644804112b2) (w 0x115c50e84e901f6 0x34ae0cf89509913 0x322403d80750e51 0x2562644c2df017a)))))) (q (q (q (q (q (w 0x6d407d495982d2 0xb341318cf30926 0x124e13c8301047a 0x442696c27f0c09) (w 0xc0418281970926 0x4440f089589a5f 0x2cc004895980ea 0x322469782790172)) (q (w 0x322616f845709ca 0xc0418282490eb9 0x1e323aec27f0c02 0x34c63cb8d2f88be) (w 0x34c4699c0bd0f11 0xb7c22b8c890eba 0x34d613e83049913 0xb7c6448d3783ce))) (q (q (w 0x13941a58bea9913 0x1e1269cc4e9143a 0x6f2644c2d91912 0x34ee1a585450b3a) (w 0x34f6186830f07ed 0xd544f04d3f89c6 0x350e16c87849a83 0x98a6a2cd310f11)) (q (w 0x2dc0044d47847e 0x12cc1b58496816f 0x11541a28a8486d7 0x352e01e81ba9a93) (w 0x353613180a90459 0x25426a7c3b709c5 0x64c0cf81bb0256 0x32243bf4d518216)))) (q (q (q (w 0x1e46284c8985c2 0x352e6a581be98a3 0x25b42ff84371739 0xa7c1314b9d8c0a) (w 0x2f642db4d539a9a 0x6fa6aac405174a 0xeca6abc14b028a 0x31d269dcc851a76)) (q (w 0xddc42b4c758616 0x15044b64d598616 0x11541a286049ab7 0x253e03a894e868b) (w 0x357622b86051a89 0xc42361c6750d85 0x11a44774d5f8bba 0x27a42744d6189ce))) (q (q (w 0x28641f382029ac7 0x2b7e2278ade9acb 0x1e226b3c2db0f01 0x18cc5bf4d2f9a5e) (w 0x276631789d896ff 0x1a921edc3db1919 0x18bc4ea46a58c5a 0x2e962648ba49ad3)) (q (w 0x2dc238bc4cb0e2d 0x132c5a74b71898a 0x30363168c0c969f 0xd12688c63b1a21) (w 0xc3c49b434588e2 0x2c6e31d8b1a926f 0x22e23adc4cb0eb5 0xc62848b985b2))))) (q (q (q (q (w 0x30f63178c3c98a3 0x1942635c2dd18d5 0x42c6ad46518c7a 0x21fe31a887e9ab7) (w 0x291a507c003141d 0x13345994a478c5a 0x1aae31686aa9667 0x622591c63b1645)) (q (w 0x18ec5d141898986 0x1b5e26486d69747 0x2d2a33cc2dd0cf1 0xb6464e4b4b85b2) (w 0x137e31784de993b 0x2c4a68ac4cd1a29 0x18b43a44b138c6a 0x2fa61708be88e93))) (q (q (w 0x2f32348c2d90d21 0x18ec36f4bcd8986 0x2dc63188b708dbf 0x2f825aac62f16a9) (w 0x11c45d34be18992 0x34462638d10974f 0x22e2592c6351649 0x18cc63548b98c66)) (q (w 0x2c8e2638b2298d7 0x22f2525c4cb1495 0x18fc0c448bd8c62 0x25a604089688313) (w 0x32725a5c6331695 0x13246944c9d8c66 0x224e31788929a53 0x1a4269dc9c11a75)))) (q (q (q (w 0xabc43046918c7e 0xf0c02d83a29ad7 0x3ca262c4c5062e 0x1c16680ad019e) (w 0x21a427a8a9e815b 0x2a7e276850681e7 0xbfa575c00315d5 0xf0c3d04d6d851a)) (q (w 0x6540bd4d6f8ec2 0x35ce1fd84969ae3 0x35c60dd8d4b1ae1 0x2b4a6bac9ed1581) (w 0x10407d4d7786b6 0x35ee4f684e89af3 0x33626bec3170a11 0x35fe1828303059e))) (q (q (w 0x360611680050265 0xc126c1c23d1aa6 0x48c4a84d8584fe 0x6455d4d878256) (w 0x6fc6a58d8984c6 0x2a4e13d8a929b17 0xcca6c6c12b1a15 0x36464b48d8f9ab2)) (q (w 0x28f26c9c0450c85 0x18a44954d958082 0x365e2b384fa9257 0x2d0e28b8b430a91) (w 0x350c6ccc1930605 0x350c16f8cd90376 0x352c0df82df1b12 0x198c34a82749b13))))))))) (q (q (q (q (q (q (q (q (w 0x1a5606880fa8cc7 0xb7c12f83051a85 0x277c2744d899b12 0xcca4efca1f09ce) (w 0x1141da8857017a 0x3676304882e9b37 0xb861708d890efd 0x354a59fcb3f0a61)) (q (w 0xdc5074d89827e 0x3ec0218aee9b3f 0x31bc09480089b43 0xb7c0598da09b47) (w 0x369e65e806f1b4b 0xb7c39480b905bd 0x1fd46d389e09b53 0x369e65e82d90ed2))) (q (q (w 0x7b43b580811b49 0x1dac4f08cbd05c2 0xf441e08da703da 0x36961db8cbd05c2) (w 0x244012835109d1 0x1fd41e2876903d2 0x3ec021803713c2 0x1fec03a8003076e)) (q (w 0x32f46d282e105b2 0x369e12485fe86a3 0x124c180854508f2 0x256421a81e704f2) (w 0x2f407d80411276 0x161c16f84e909ce 0xd440f38075076e 0x124e1708cbd1b52)))) (q (q (q (w 0xd0c4958d2d10b9 0x1b9c69d88310226 0x2f449d81c11032 0x30a44f08313008a) (w 0x124c3b883c51016 0xc03a835103da 0xb8416f8c891b52 0xd466d283b7197a)) (q (w 0x124e3b883c51015 0x1a92495c21d09f5 0x8741314959856e 0x3096612871c9b4b) (w 0x36a641f85211099 0x32243138c250b2d 0x30961a882e10386 0x70c64486270d5d))) (q (q (w 0x1ff2357c35105c2 0x329c28e4dab9486 0xb645218784994f 0x36b665e82e105be) (w 0x36be00183710c85 0x190a6d8c19b12b9 0xc00380bd1b42 0xb7c3fa808110e2)) (q (w 0x27626d0c2d9197a 0x70c38b86c50e32 0x31ba6d9c35105c2 0x31026dac1b102e6) (w 0xd5436d856b12ae 0x251c27c8d15088e 0x36cc3ff8db50c0e 0x368466287f7062e))))) (q (q (q (q (w 0x3224314862709fa 0x32f417081c305be 0x251e16c87f906a2 0x31bc03a8d791275) (w 0xb644a387fd0256 0x21c24a3ccbd05be 0x31063fa808118c6 0xa3c0d98d791339)) (q (w 0x142a0d9c2e1197a 0x1c0c2ca839f0a9a 0x112c36d89570d96 0x189c03a81c10226) (w 0xb840e18c890c52 0x153618b8351197a 0x267639480051b45 0x6cc49d854d0ff9))) (q (q (w 0x1d405e87f71882 0x32f416f8947133a 0x251c30682d90ffe 0x15bc5d141b39b5a) (w 0x251e03a8c628a9b 0x26762ff82490601 0x2e8e4128ba51031 0x24d41804c41906e)) (q (w 0x784088899d0a8a 0x6cc6d682e103ce 0x331616f8cbd0b0e 0x1d74180834f1b4d) (w 0x36b416f8111198a 0x32f40d981e703c2 0x181c27b41b385c2 0x6ce0d987968ebb)))) (q (q (q (w 0x79c0f0898b0221 0x33162e387949317 0x44c28384eb0b56 0xfec37f82df04c2) (w 0x18a438c86d50892 0x6cc61285c91912 0xb7c65e812b0f1e 0x32f409581b310be)) (q (w 0x217c2cb4d1585be 0xd440e186271a2a 0x32f4170812b0366 0xb7c05e878905be) (w 0x34562e5882090bf 0xc5c0e08d9b1025 0x172c004883f00ea 0x32243148d150896))) (q (q (w 0x2f405c80b3197a 0x6cc612885f05be 0x70c2cb87190daa 0x874313835105c2) (w 0x6cc357826504c6 0x784088885f05be 0xb8465e8d4303ce 0x27fc495811086a3)) (q (w 0x161c1a88b431b46 0x79c0f080b30bca 0x98c1708cbd1a86 0xb7c0d986af04ca) (w 0x262c6a1435190be 0xb641708dab04c6 0x148416f8cbd10be 0x13ea16cc1b306a2)))))) (q (q (q (q (q (w 0x4444ff82791b4a 0x217c16c8b430012 0x2e46a181e103ce 0x161c0d985e50166) (w 0x6ce65e82e105be 0x171a16cc35b0ab1 0x246c6a142df8bb6 0x6ce0d982e1197a)) (q (w 0x245a170c16b0375 0xd4c01243518552 0x176e0d9878286a7 0x115216ac1f505a9) (w 0xb1466c448d891a 0x217e18283030d5f 0x182c3ca85cb0f2d 0x24ae21885e09237))) (q (q (w 0x262e3bc83c51025 0x20ba612c5cb1091 0x92a644c7b1094a 0x10c41254cbd815e) (w 0x172c3ef4d438866 0x17c26cdc7dd1af3 0x189c4424da18a42 0xb0c4b048858c52)) (q (w 0x25861808305058a 0x2762556caad0c01 0x6f24c8cd691322 0x8641534da583e2) (w 0x35c15342c98592 0x183c27d40d7858e 0x36ce1e289d89b5b 0x36d61a583490c09)))) (q (q (q (w 0x17825eccbd90b69 0xb226dbc2230432 0x235435240d981b2 0xb262028629094a) (w 0x1a9246ac12b04c5 0x34b26dcc62d0eaa 0x36ee2a08c039806 0x181261ac1e71869)) (q (w 0x36fe2ff8dbd9802 0x30d26e0c2850a7a 0x84412b4dc382e2 0x6cc39187829b8b) (w 0xec403b89808e47 0x28c42368bb314fe 0x23ea53fc4e111ea 0x164c3c087250236))) (q (q (w 0x14842b780b303a6 0x1dfc3c980090ebe 0xdbc02a807d00e2 0x2e841d98c2914c2) (w 0x1e44314862d0f1e 0x1e242668787147e 0x10bc55e8a308e4b 0x1a3c47788e110aa)) (q (w 0x28fe5ea800891f7 0xecc1c5807713d2 0x31f4347832911c6 0x12441d64bd591f6) (w 0x12cc6e3c3110646 0x23ec5ea8a310962 0x13a434748fb8d1e 0xd3c392879697ab))))) (q (q (q (q (w 0x23ec5ea89ed0686 0x1a3c25984b10622 0x27a424683ac8e4b 0x12c418887250642) (w 0x1e0a246c68f0966 0x11bc27447258c16 0x1a3c53f84e89b93 0x77458f448d891a)) (q (w 0x18a431280fd057a 0x29fe30387948c53 0x2c7e4c886a50f22 0x9942f885cb19dd) (w 0xaa415b83010f06 0x1c744808865163e 0x1c7631285970e36 0x6fc07d8a230709))) (q (q (w 0x74c3bf8081037a 0x18a43c2871d0386 0x2a2c3be87970a42 0x10ec25b875f1462) (w 0x23bc1f088e10f26 0x12341db83d907be 0x1a3c24c88fb0f1e 0x1e244f48454870b)) (q (w 0x12c41888341091e 0x133447a868f0966 0x27a45ea83850f0e 0x1e2434788f50966) (w 0xe161c28787099a 0x1f3a246c5cb1231 0x98a314c80d0236 0xec4407421b8436)))) (q (q (q (w 0x574386889e8e3b 0x14d45b4470d8366 0x2c7e47c889e91f7 0x20925eac4ed104d) (w 0x1f2a6e5c80b06b6 0x6ea6e6c1b305c6 0x29f26e7c11302a6 0x5743ec49f193e2)) (q (w 0x9140884a7d8f96 0x374631b8652848b 0x21e26e9c0ff0ebd 0x6cc6264dd58c6e) (w 0x375e0bd81bc989b 0x233e0d588cf0741 0x2a326ecc3550aad 0x26bc3324d839b06))) (q (q (w 0x1f7c08d8840935f 0x2c7e58f86649bb7 0x104a6eec3e30b49 0x18aa209c3410692) (w 0x313a6efc1b30c5e 0x313e0d681a9005a 0x21ca6f0c26505f9 0x74417b48738366)) (q (w 0x3796107825a9bc7 0x25ea6f3c27f04c5 0x1a2c399497b880a 0x85e11982170baa) (w 0xe8418b835b1075 0x2144400468b8746 0x46c41d49d393a6 0x6b444f87d91bd3))))))) (q (q (q (q (q (q (w 0x37b635387fe9bd7 0x37be31e86391095 0x2b9a6f8c56f0cd9 0x7b41814ae784da) (w 0x37d60378da49be7 0xc926fbc1f30605 0x2a02192c8ef00fa 0x12226fcc62f078a)) (q (w 0x44c5a14be597ca 0x37f625386b89bf7 0x2d4a568c2b915a1 0x1afc3994b53878e) (w 0x380601681649bff 0x380e0f181e90221 0x129e25484a70d79 0x37fe11c8dff0ba9))) (q (q (w 0x6b2702cad10c3d 0x29ba700c1a91c02 0x12a46fe4a6f88ca 0x381e2d48d4c9bfb) (w 0x2cfa551c12d1545 0x340904e09827a 0x2d0a090c1a90356 0x135a705c5171aae)) (q (w 0x9a432545e78bce 0x351443a4e0d84de 0x38460698b9a9c1f 0x17a62c985e90c3d) (w 0x185e2f886170b25 0x19ae322866b0241 0x3ea036c06d12c5 0x1c442aa496380de)))) (q (q (q (w 0x385624e84da9c27 0x329a70bc0790379 0x17ac43b401d803a 0x192c25386570e8a) (w 0x1ba460682f514de 0x34450d45eb8cae 0x195c35485ea9c33 0x386e1b782c08bd7)) (q (w 0x17fa70ecd4510ed 0x19842bc4e1f8a6a 0x345c0ca896c8af3 0x15bc7098dde8cc3) (w 0x2fbe5f786649c43 0x3242711c3e109d1 0xf0c3294e2583ba 0x96a713c7a30956))) (q (q (w 0x153c2444e298226 0x29c0604e2b8c46 0x2bd657a8a189c5b 0x1802717cdfd0211) (w 0x3852718c5d90506 0x194a70ac62f07a2 0x1a3c40c83d10956 0xf9c2744e338c5e)) (q (w 0x38de0d986569c6b 0x1eda71cc49f057d 0x11cc27247b78a7e 0x1a3c7074e3b968e) (w 0x3e621c80f89c1f 0x3924e1c1b31385 0xec271ec0a718da 0x368218fc857063e))))) (q (q (q (q (w 0xce429948578c6a 0xc42299c5070a16 0x36862d18955072a 0x139a618cc310b4d) (w 0x7fc71fcab71b42 0x390e25989ec9c83 0x56c08c81151421 0xa0c1804e4582aa)) (q (w 0x12743104e478222 0x6cc0ae89ca9c93 0x392e0e6824e9397 0x25f238fc1b30e3d) (w 0x27b44664e4d851a 0x12e44778d7a9c9f 0x12e44f64e51896e 0x22fa729c4e709d2))) (q (q (w 0x16ca71fc3df1c7e 0x1bec08484ef0b9a 0x39561f884e68b9b 0x138a72bc4351b41) (w 0xf7c2d24e5988ae 0x39766fe8c129cb7 0x168c2d2857f16d9 0x15fc1f48d1c8aff)) (q (w 0x15fe0ae829687d3 0x2db607d806310e1 0xa6c14b809d1759 0x298c0de4bad8366) (w 0x34760958d8a94c7 0x16da72fc4ed1c41 0x352c60f4e6189da 0x2a6e0a78a9a983f)))) (q (q (q (w 0xfbe29b83ef0b49 0x156229bc355075d 0x398e2768a71138e 0x14ce32587090a65) (w 0x399611e824104c5 0x13a2733c1d11695 0x36862738ab71b42 0x2712207c6d3081d)) (q (w 0x48c6a649c586b6 0x57434e889e9cd3 0x2e765ce85a08d3b 0x9fc29a81ef1519) (w 0x39b620289989cd7 0x26da737c49d105d 0xc4c28d49b7839e 0x117c1e188149ce3))) (q (q (w 0x1dfa739c4d909b6 0x44c0d28e75837e 0xeba0d2c1c300aa 0x76417c4e778626) (w 0x1e44e04e7984d6 0x39f615e87a09cf7 0x345a73fc3171365 0x702740c19f032e)) (q (w 0x117c3bd4e8380fe 0x2f3a739ce7309b2 0x39cc25587b11ade 0x1dac1e08776979f) (w 0xf443294cb7996e 0x12ac10a88849ce7 0x3a1621d8db6910b 0x1692743c62f1069)))))) (q (q (q (q (q (w 0x7f61f1854103fa 0x59c744c1e30379 0x3a364d187809d17 0x39c2747c9a30f09) (w 0x7444304e918226 0x3a5609f8b689d27 0x3a5e08d831710f9 0x3a663bd826d0ec9)) (q (w 0xdd6022856306e9 0x1da22b1c1d11511 0x1f02544c7f500b6 0x1ef43dc87c7169e) (w 0x3a6e24e876e969f 0x190274ec2bd0f59 0xe6c2448485013e 0x323a74fc05f00ba))) (q (q (w 0x1e82691c11b1a46 0x3532750c809018e 0x14d43024ea3824e 0x18841c187149d4b) (w 0xdec24443838c3a 0x126c53886530dc6 0x2e3e5c78a8c8e2b 0x225617a88951d39)) (q (w 0x1802753cad1094d 0x26ac4234d5f9abe 0x1a161bd86849357 0x2b9a754c33d0e61) (w 0x165a755c63903a2 0x18f47494ead918e 0x3abe6db86009d27 0x35f2758c21110e5)))) (q (q (q (w 0x117c2fa4d7d8236 0x1812759c63f04da 0x15bc4084ab39566 0x11145254eb5901e) (w 0x10142db4eb7999a 0x4046b54eb98422 0x4543824ebb8c7e 0x560a180149d7b)) (q (w 0x50e2d0819f12d9 0x191a75fc49d1051 0xc4c6294ec18196 0x3260648ec09d87) (w 0x17fa38fc2070e3d 0xffc35b4ec18bb2 0x3b1e24f879e9d8b 0x2a7a2d0c19f0b41))) (q (q (w 0x389c3b64ec98236 0x3b2e26287669c4f 0x3b363f9815d108d 0x211c3d88c39105d) (w 0x5744214ecf8fe6 0x389c4034ed18fde 0x124c02d88929c4f 0x80a769c80b0ee2)) (q (w 0x1fba76ac10d021e 0x74c3b546f18de2 0xb146fb4ed79022 0x3b661e1875e9bef) (w 0x1d7a76dc4db0f0e 0x374c3be4edd80b6 0x3b7e255877c9ba7 0x1e82770c4ab0f61))))) (q (q (q (q (w 0x12ac3d64ee38956 0x3b9e24e8eda9dcb 0x33ea774c95b10ed 0x2d746014eeb83f2) (w 0x9f4086813f0296 0x1e1c1e0879296bb 0x3872777c4db1ddb 0x30bc60a4ef192b6)) (q (w 0x2ad41814ef38602 0x2c5c0884ef5982e 0x232e13e88ca9def 0x137e42584df108d) (w 0x1dba774c4cf1dd1 0x1d4277cc80900b6 0x133c6a28cb7192e 0x1d461db87509df7))) (q (q (w 0x3bf63c38b230f25 0x188a77fce651a99 0x10f40584f019d6a 0xbf2077c0ef01ea) (w 0x16242f742fd83e6 0x3c0e3ab886514ee 0x3afc41581d30a99 0x21e22a6c49d1d36)) (q (w 0x3b9c3c54f058782 0xbf616782fc9dcf 0x3c1e2dd844f1581 0x3c262ff850f0b8d) (w 0x3c2e22a85f70a29 0x3c2c22885111a59 0x3c1c6f38f090b72 0x984228851c9e0f)))) (q (q (q (w 0x3c1c2e285bd1582 0x7d42d082fe9e0f 0x15362a684d89e17 0xbf4786cb0f0601) (w 0x3c3e02780f685fb 0x21fa025c04b0125 0x351440f881b1a2a 0x291c42440939046)) (q (w 0xc9c70d88e29a2b 0x2f5c4418881157a 0xc9e5a18329173e 0x211c4d58e5f1095) (w 0x386e3f9884d1082 0x2e3a72fc10d1d45 0x212a16ac27f05aa 0x338c4374b8f9a2a))) (q (q (w 0x34563bd887b0eee 0xbfc08681271aa5 0x36ea6a9c27d03f6 0x25fa6ddc27d021a) (w 0x3a8e290897f8cae 0x3c1a788ccc30fcd 0x14e44b64f0784fe 0x3c5608581fb1e27)) (q (w 0x225c4628f0309ad 0x3c5e6dd82d49e07 0x28de0108451146d 0x1e1a2dec5bd0bfd) (w 0x272c3c84f198782 0x26bc2758dfa9e37 0x3c0a6fdc15d1c42 0x1e543c585cb093a)))))))) (q (q (q (q (q (q (q (w 0x173278ec7970f26 0x41c458820d0ade 0x14b46fe869704ea 0x1d144c985ef0a56) (w 0x195c5388f030e6e 0x1e543cb85cb148e 0x1652083c7830f26 0x14d469642759d5a)) (q (w 0x3b541248b648d2f 0x3b84739877a9d5b 0x222c6484e739096 0x2aac6a6488b83a6) (w 0x26e629089b89e07 0x353278fc60d0f15 0x1dd26c0ca8d1b02 0x20ea790c7671396))) (q (q (w 0x211a791c7eb1396 0x322a792c7f31396 0x30964248843184a 0x442793c3d113b1) (w 0x52c28b4f2995b6 0x2f3c7134f2b824e 0x3b925e7c6570dd2 0x21dc43c8d1507a2)) (q (w 0x1e8a713c6570e6e 0x117c3b6881f1c66 0x389e2f284cf1c4e 0x38ce3038f151de5) (w 0x1a5c70f8f071729 0x133c7784b958c0e 0x18247198dd31dcb 0x176c2678b95017a)))) (q (q (q (w 0xc141678ab8972b 0x194a719cc2f0602 0x18242d1895b076e 0x4440fa8b65033e) (w 0x269410e8dd3099e 0x3c1e5ca81a11c66 0x3c1c30480bd1dc9 0x269a783ce331ba6)) (q (w 0x176c78349a78216 0x38cc4d2821d134e 0x2fca4d3c1a1172a 0x36d41a189cd0ab6) (w 0x387c21b80bd08ee 0x183477849cd8d2e 0x374c05e84cf139a 0x176c4d38d531de6))) (q (q (w 0x2e565f48664939b 0x2e4c21b845108ed 0x13ec34b8e1f17e6 0x247c47683b08d2f) (w 0x21e41db80b3123f 0x374c05c8d45179e 0x1a5c6a986131de6 0x2f426789a7139a)) (q (w 0x1be43f146978bb6 0x1fc43f387e5098a 0x3ba40d987670fd6 0x136437486c5017a) (w 0x2b042ff84570b3a 0x254c6e9895b05fe 0x2a340598c2f047a 0x133c0d08dbb1b02))))) (q (q (q (q (w 0x1be63068697134e 0x30bc18281fb1b01 0x1f943938e6c92a7 0x1ba43f887e70fe6) (w 0x351477284d90366 0x26944ad8207017a 0x183437c89531ba6 0x1a5c4d384cf0342)) (q (w 0x247e05c891e8df3 0x1ba46e98edf1db5 0x3b7c32949cd8cae 0x2734309891f076e) (w 0x254c05985db1ba6 0x1a5c37c89a70342 0x1be62e28f2a8d2f 0x2c540938305152e))) (q (q (w 0x1eb248fc1a10d2e 0x20aa4a9c76107a2 0x34448349a79ad2 0x1fbc7688be8939b) (w 0x195c33287191372 0x3c8c7908f250bb6 0x2a5c10386070b7a 0xaa40e1814b027e)) (q (w 0x247c1808305162a 0x254a2dec1a10d2e 0x353248fc87914e6 0xc1458a8bcf827e) (w 0x16f434b81a1185e 0x36ee72f8b149aa7 0x38ce0d086970b7a 0x269476a823d05fd)))) (q (q (q (w 0x26e43af4e6d9e06 0x39cc3c7879312ae 0x6847198e6d0c56 0x354c6e985bd0d2e) (w 0x351408345bd8bb6 0x1a5e70c8870820f 0x3c24216853b08ed 0x354e10e8b870bfe)) (q (w 0x38ce267895b1645 0x3ec072875114cd 0x1e4c719878700e2 0x176c267895b1a8a) (w 0x269405e8d530c12 0xb5c10e8e650492 0xc0418281f303fe 0x1a5c05984cf0342))) (q (q (w 0x18c63147518b7a 0x240978c6e98c7 0x2f0e0318bc29aa7 0x22719c5cb10fd) (w 0x39ce0598e6d9c32 0x2ff276dc6970b79 0x242c28c631786 0x14ec2878477061e)) (q (w 0x269430085ff017a 0x5d411e8e650492 0xc140f981ff05ae 0x2ff605980b91762) (w 0x1f9a083c4cf020d 0x1fcc3f2879d0592 0x30c08381b30fe2 0x240318c6301f6)))))) (q (q (q (q (q (w 0x8f44d280bd09fa 0xaa40f981ff05ae 0x2e41268301060a 0x1d4476d8bfd0166) (w 0x68426782e50b7a 0x1e0c0d9891e820f 0x168418142c99ba6 0x16f608885a183ea)) (q (w 0x2e43a8cc630e51 0x2541a68024934b 0xdc582834d811e 0x2cc004806301f6) (w 0x29742fa4b058172 0x21e439b8ee1076e 0x24ba52ec65710ee 0x9e477a492f859e))) (q (q (w 0x7d452e4bfd84fa 0x9e42678d450222 0x9fc6e985db04fa 0x41c5fe810704ca) (w 0x30540774a5d817a 0x2406880fb006a 0x29741648bfd8166 0x133c05c80bd1a8a)) (q (w 0x41c13e827f04f2 0xd3403187288593 0x2c141644a5d833a 0x41e083827904fa) (w 0xb263bd805b1029 0x274a0a8c15106a5 0x6cc14c43538342 0xa6e0d9829a8533)))) (q (q (q (w 0x1d0214bc1b3052d 0x6cc44f47418366 0x274e2668c8e913f 0x3892582c4cb1999) (w 0x130c71c4c158c7a 0x2b608780ac991f 0x2d4a666c10d1b81 0x131c5374b538c5e)) (q (w 0x29be2a08e6a898f 0x3852689c6351a25 0x6cc34e44c38986 0x259e16e89668d3b) (w 0x26e26e0c2db1cf1 0x6cc44949b98c6a 0x2f960d98be49127 0x26da3dbc30d0f6d))) (q (q (w 0xb8c47b49b785ba 0x38561718eaa91ef 0x37aa14ec1b30539 0x18ec5ef4deb8366) (w 0x1a2e264868a97bf 0x2fba573c2db15cd 0x133474b4bef8366 0x300e13f8c029c4b)) (q (w 0x2342581c1b31605 0x42c65a48d18366 0x35ae0d98d6a996b 0x21da192c30d0649) (w 0x6cc7694e398c62 0x179e31b85e69cd7 0x3ada73cc4cb1d3d 0x18b413a44cd899a))))) (q (q (q (q (w 0x41616e810484eb 0x37125a8c63d16a1 0x18dc2634dc58366 0x39263188e48898f) (w 0x15fa265c4cb1a35 0xd245c0457f8366 0x158e31e85628693 0x35524dbc639136d)) (q (w 0x18e457344c98992 0x2a063178a808c73 0x38921f4c1f707d1 0xb8c6914ae785c6) (w 0x346e1e189d29703 0x2ae2687c30d1a1d 0x2c5c18083050586 0x41c66ccb1719b2))) (q (q (w 0x203466f886e9a47 0x309441e4d559022 0xf4426f4c259096 0xf4468a44df8ef6) (w 0x165c290883a9a2b 0x137e26f8d1513b2 0x1df43bc82150ef5 0x1bbc4ab84df03a6)) (q (w 0x362210ac6ed10ca 0xc041828b150586 0x41c376c1a109bf 0x244c5b64d159a46) (w 0x2d740884b6d8172 0x2db468a4b5d8586 0x3456083860b020e 0x8546c4c25f1685)))) (q (q (q (w 0x247c4ad854d0f26 0x13ec2678d451ba6 0xc0c0cc8202842b 0x34c16380b301de) (w 0x8542a6c27904fa 0x9fc13e8d230342 0x2db408386111a2a 0x182c083860f020e)) (q (w 0x1d82083c0bd020e 0x2f3a10ac76f093e 0x14845ef491f9daa 0x20f4262881096db) (w 0x2f3e0c88178898b 0x4425efc1f91a69 0x26e44154d159196 0x26e6413876f105e))) (q (q (w 0x21cc691c0c70f55 0x15bc4194d359396 0x30e430488249c4b 0x3a5e0d986650caa) (w 0x70c1db851f0b4d 0x3aae083878c9d3f 0x141a656ccad0f15 0x69e2768555034e)) (q (w 0x1dd26a7c4991a9d 0x3ade0ae8ed103a6 0x1bfc38581a70cad 0x69e2b78d130e32) (w 0x132237fc0b31aa5 0x14840d344c989da 0x1e3c3c987911aa7 0x30c10382a69da7))))))) (q (q (q (q (q (q (w 0x1b8439384870b6e 0x2adc1db85950e32 0xc44202856f09da 0x20bc6448841108e) (w 0x80c0c88ed31096 0x33e450f83030386 0x9f475586110a9a 0x328c30781a10dda)) (q (w 0x1e54376827904fa 0x69c307881c8ddb 0x206c40f81d30a42 0x1bb441188210eda) (w 0x1bb655b8478834f 0x33e42a4825f0a2d 0x13ec26f827d0a9a 0x68430881a70c1e))) (q (q (w 0xfdc4ef41a79d56 0x36e22a6ca1f09bf 0x2b6400448218bb6 0x139451684790872) (w 0xc1448f8b149947 0x1fb248fc1a1034e 0x3b4c70d4edb93b2 0x33f45234ed38342)) (q (w 0xc0c0d982a91b72 0x3b4c76fc1c30de2 0x386c755891f04ca 0x3ea769c1a70342) (w 0xe9c0598ee581ca 0x644774c56b06e2 0x64c7744ef18406 0x2394778830312fa)))) (q (q (q (w 0x287c67c89df07ee 0x3445774ee984fa 0x80c0cc80ef1de3 0x3ba40598c170606) (w 0x13e40d38eab1da6 0x247c13c827d0342 0x1fac6a987ec9da7 0x1e4468689d89aa7)) (q (w 0x377c43a895708ae 0x3b7c2e58d530366 0x18340d087931c36 0x9940d38eab1da6) (w 0x362248fc795123e 0x13ec0d08dbb04fa 0x33e403b84de9aa7 0x287c07d80ef10e2))) (q (q (w 0x666181819904f2 0x172c3c18cad0ef9 0x10140d98a4889bf 0x137c4178c890fe6) (w 0x30c30680d1195b 0x2c0a6c4c0b90012 0x1e8c37286550e8a 0x34444b86650cae)) (q (w 0x1f9440b80090366 0x183405c81991b12 0x9f418182031aa6 0x3aac0d3891f1b76) (w 0x12946dc41998342 0x66605981989b13 0x4442a682cf19f1 0x9f407d872900ee))))) (q (q (q (q (w 0x6cc56e4e1b84f2 0x2ff40618cac9da7 0x1e8c0d98d8897fb 0x1f9440b8c17195b) (w 0x3b7e1548d899046 0x2e40cc8e1b17fa 0x6846dd827904fa 0x69c48f8d530c1a)) (q (w 0x25820ccc7951d56 0x6646fb8bdf1976 0x399460b82d6834f 0x2f7c05c81a10266) (w 0xc041828197034e 0x386437f491f8332 0x12943ce496185ae 0x255c13a4bfd8fce))) (q (q (w 0x9d44154d539bbe 0x18ac5c18957080a 0x172c4108bfd0366 0x101476982be84eb) (w 0x1ec44178c890fe6 0x145427582751043 0x212213ac2a91dbe 0x9d442687f11aa6)) (q (w 0xf8419783110842 0x33e42a489df076e 0x247c4b0822f185e 0x69c50f8bdf0172) (w 0xc140cb81c30332 0x2e43a88eab0602 0x301418141a78332 0x2e452e811084eb)))) (q (q (q (w 0x69c13c827505f6 0xd320ccc19917be 0x9e455a41a7833a 0x232c13ac3010606) (w 0x65c68a45498332 0x137c410491f860a 0x1f94656881689bf 0x247c61784df1046)) (q (w 0x66466c85490552 0x24bc26f491f8f2a 0x255437644df8222 0xaa426f8d888ddb) (w 0x336446582790f2a 0x137e48f85490332 0x277c1a7860d14c1 0x125a2a4c4e909ce))) (q (q (w 0x139401f891f885a 0x286407084b101f6 0xfc24b49618012 0x10b400480e101f6) (w 0x286252ec4e508f2 0x25842a44c058962 0x66426f80b30172 0x291c3ca41999d56)) (q (w 0x12dc07c84e489bf 0x1526252877c81f3 0xfc40ff86ed09d1 0x25860cb8b5c8ddb) (w 0x1e9c581860d1049 0x2ba47814b5d8fd2 0x20cc5ae82cd1806 0x234c3718be902ba)))))) (q (q (q (q (q (w 0x195c53886650e8a 0x20dc4b087e90366 0x65c0e182a9020e 0x6645d8827f060a) (w 0x4340a58c0295d3 0x32b617e82d696bb 0x241f38d9f1435 0x4bc29d84730166)) (q (w 0x399454685ff0c02 0x2c54656823d0492 0x25840cb81a115d2 0x9fc1828b5d1762) (w 0x29bc2ff412f8332 0x14ee13f823d0492 0x14ec60185351b01 0xc144b08b5d025e))) (q (q (w 0x6840cc827f1762 0x2e9418b8826825f 0x37ec42e41998896 0x6cc303897f1066) (w 0x20e441a8d450fd2 0xdec3374a6f8386 0x5744ec85570242 0x277a090c1b30ade)) (q (w 0x4821bdc4e917ce 0x14b4290852b0ba2 0x195c38c897f10ea 0x18ac4748a71138e) (w 0x13a41db8a808243 0x37c2337c12108ae 0x19bc420856f1406 0x195c38c815d135e)))) (q (q (q (w 0x19be3c88a71138e 0x37c445988b11995 0x37ec3c848758ade 0x1e0c3c9824d0cde) (w 0x22ce1e289d28cdf 0x1dec42082c9102a 0x176c303866e9407 0x9943058a6f0386)) (q (w 0x4bc51483030602 0x287c1bd4a6f820e 0x224e1e2889286f7 0x9d6514827514dd) (w 0x28a641989cb0fd1 0x35a405c84991945 0x15bc689871b1202 0x3c8c78d82a90fda))) (q (q (w 0x65c08682d70386 0x81c5148f25044a 0x4bc305813f152e 0x1be408382750552) (w 0x1be6097813f152e 0x1be43f789cb1085 0xaa409f8a97040e 0x1be609782750c16)) (q (w 0x44474b82cd0f4d 0x277a38dc8330fd2 0x2ff467c8991076e 0x4443f682cd0c12) (w 0x182c0cb81c30552 0x1c72514c12f04ea 0x17446a983b70736 0x31c244862106aa))))) (q (q (q (q (w 0x6b44148055094a 0x39943d581130c12 0x574088822f059a 0x1b8c4748be91356) (w 0x29c431586650e8a 0xaa451481b30cae 0x182c37c871b0386 0x9d40cb81a105f6)) (q (w 0x2e521cdc107025e 0xe6c3f78ed10366 0xbec30581c30552 0x4bc303812f04ea) (w 0xc1435787828737 0x48237cc2750736 0x19bc41c88331a5e 0x3b3a090c1b3049a))) (q (q (w 0x41c090466f934a 0x1abc37c827d04ca 0x48613a839b060a 0x3b4414d8ac9113d) (w 0x234c15481211086 0x6cc31588e914e2 0xe6c18286af0df2 0x22c4603412184ea)) (q (w 0x15bc4e5815d0536 0x234c32b87450f22 0x19ba38dc1b314e2 0x9f4088877b059e) (w 0x7340e3871b0d5e 0xaa42d4824d03a6 0x6cc53888d31416 0x1e4c0978275060a)))) (q (q (q (w 0x4861cd86f90242 0x71e697885d12fd 0x4e27489d10025 0x48609786070241) (w 0xdfa1cdc725025d 0xafc5da8687080e 0x6b4252805b00ae 0x1eac30481131052)) (q (w 0x4443ba82cd1cca 0x2fa40ae815b103a 0x19943a286e311d2 0x4bc32b8a710c56) (w 0x65c0e181b30552 0x9d418281ff060a 0x4bc09088cb0c0e 0x34ac65d437f8736))) (q (q (w 0xdfc17d81211196 0x30e43d342fb84ea 0x20cc0888825125e 0x28bc2668ea08cdf) (w 0x57444f8bef1df2 0x6cc31586cb11d2 0x229c0e5875e899b 0x13341198bef013a)) (q (w 0x12643c889cb02ba 0x25fc2f8845709ca 0x24bc2d08ecf0a3e 0xedc1ef811102fa) (w 0x19bc5ac86ed13be 0x1cdc46982fb0c12 0x41c126865714e2 0x232c30582a90b52)))))))))) (q (q (q (q (q (q (w 0x6cc09781210c0e 0xdfc13c82650736 0x34d4414412184ea 0x31c413412f9396) (w 0x79c3bf41cb8f52 0x344c433886e8467 0x20cc418856f0b96 0x1e2a13ac837106a)) (q (w 0x4ac5a142fb8de6 0x1d9c5b687e886ff 0xe6e0d987ef0fd6 0x20dc41a8e331061) (w 0x1f9422f87e8899b 0x1abe30785da8cdf 0x1bb64bf8a471b51 0x1e4c3c78ce110fd))) (q (q (w 0x1df44ac87948df3 0xedc27184990e37 0x195c38c87450b2e 0x1c7622b81b30a42) (w 0x1fa43b388850f39 0x1e760d987f10fde 0x2ffc3ce8e270f19 0x183441048679a8a)) (q (w 0x1dfa411c823109a 0xadc3be48859a3a 0x290c18048a78f06 0x1dfc42f81e717fe) (w 0x374c13a485f8242 0x9d63cb8d4510ce 0x1e742668dd31c4d 0xc0413a8823099b)))) (q (q (q (w 0x7b40f381c31486 0x9e418042759a8a 0x7840f38111126a 0x275213ac2750f3b) (w 0x1bb441c88471dc2 0x1bb632b8b8f0e8a 0x13366a2806f0999 0x183426688211099)) (q (w 0xaa404986ed137e 0x64c4738d450bb6 0xc0c18282d704ca 0x3c32049c2751416) (w 0x7840f380931486 0x1dfc42f80931afe 0xd0c61440938242 0xedc6aa89df09d2))) (q (q (w 0x1c642908b131922 0x126435242758e6e 0x115c38e84e51092 0x21fc13a8ce2899b) (w 0x2cc52e42758cae 0x2c0c24c882b145a 0x21243d687ef0d4a 0x1d1446986e304ea)) (q (w 0x176c0f6865714e2 0xc0405c81c30552 0x4843bf879d1486 0x1e743c7885f0126) (w 0x1e0a13ac1210efe 0x9d43c78755099a 0xaa40e180930bb6 0x1dfc3ce8a430602))))) (q (q (q (q (w 0x305c3cb812110be 0x1dfc0f38a430602 0x1e46d742758242 0x1d5438d8782899b) (w 0x137c22b84e50932 0x29e416787970bb6 0xc0c505885f0126 0x24e13a830504ca)) (q (w 0x7bc13aca0b0221 0x1dfa26fc8cb0efe 0x137c0fa83031aa2 0x1e32049c1210126) (w 0xe6c304895b10ee 0x182c6a2877f03da 0xe6e0e181210126 0x35a226fc5210f25))) (q (q (w 0x115c4538b191a9e 0x1bb675185210f22 0x1c6e049860b0bb5 0xc121e7c3cf0d71) (w 0x29cc3d4439b8736 0xe6c1328ea3038e 0x21da1cdcd450e36 0x1c6c1cd88391dc2)) (q (w 0x784587439b9a8a 0x1c76182830103ce 0x14ac43b8dfd1119 0x17d40e385d30a5a) (w 0x99413c827d1c1e 0x351432b87370e3a 0x20e43798d9c8a5b 0x4843bf839b0a5a)))) (q (q (q (w 0x1e4c6a2871b0126 0x282c0d381108737 0x2f7c181806f0172 0x71a0d3cdd303da) (w 0x70c182883904ca 0x20cc42e856f0b26 0x32fa0e3c6570e32 0x9e413e8ea31b56)) (q (w 0x3514172871d04ca 0x1dfc0e381a70f2e 0x1c6c04986070242 0x32220d3c7930736) (w 0x1ec42b786870c12 0x1e3a0e3c7f3108e 0x290c65f439b8dda 0x14b638e827904fa))) (q (q (w 0x4442fac2cf11f9 0x106460e8a128ddb 0x8742e386090156 0xc040f082d70492) (w 0x1dfc30384f7060a 0x69c04981210c16 0x181c1cd81c68e3b 0x182c38d86570e8a)) (q (w 0x1c7413281a70126 0x4843bf852d0f26 0xc0c6a58c9e834f 0x181c0d3879d0256) (w 0x24c090860b0efe 0x26a46958972834f 0x25420e3c1ef122e 0x9e413e81111792)))))) (q (q (q (q (q (w 0x307a0e3c1ef038e 0x25b44b9839b828a 0x14b449781c68a5b 0x484305877f03de) (w 0x24e04981a70c0e 0x7bc0958d4b10e1 0x69c09080930efe 0x213c41a4093817a)) (q (w 0x20f40e987728243 0x10ac2e788de834f 0xadc343861f167a 0x1c6e0e18304838f) (w 0x16421e4c3c9079d 0x14842f885971c96 0x16461038740879f 0x1dfa38ec10d1cd1))) (q (q (w 0x514193479d8dda 0x224a0a2cb9f18be 0x37dc088432783a6 0x208e47c889e9043) (w 0x21363f48e6b1065 0x217e13e81e71a39 0x2562433c279185d 0x3904274488d894a)) (q (w 0x12cc5ac83109127 0x25f2453c60d0962 0x22c618285a3033e 0x2a32473cd990221) (w 0x117c41a48fd95e6 0x1fca49ac84b103e 0x242c53149518cde 0x27464dd869492b3)))) (q (q (q (w 0x352a4eac8f301f5 0xf044e94a298246 0x35143088f1c945f 0x290e0498cd5099e) (w 0x24c52187b50df1 0x33b237cc4cf1a8a 0x290e059800900ea 0x1e3c3ca85cb10dd)) (q (w 0x351432b87370f26 0x290c37c486f899e 0x1e0c0d9886e8df3 0x1dc77d46f98df2) (w 0xedc73b486f80c6 0x10c77e84d70896 0x21bc34a80fb19b6 0x195c44b86e90dba))) (q (q (w 0x1e2430484cf1a8a 0x182c3c181b30e52 0x36c41d846f98df2 0xdc403c81bd1a12) (w 0x2f437c486f82e6 0x2b4460988608df3 0x290e43b84a71bfa 0x392252ec2351621)) (q (w 0x2eda531c49d1682 0x3443be4a6f80ce 0x2a5e76387f894f3 0x1e1406881010ef9) (w 0x1be637c879695d3 0x2f32363c6c71609 0x117c3fb8af3893a 0x2c4e40187f90fee))))) (q (q (w 0x1eec26c88ff169d 0x38725a0c4cf0f7e 0x133c4838b4105ba 0x2f8403b88989683) (w 0x1d6c36e83b70f42 0xb7422f88971baa 0x1e643d487a30f5e 0x182c5a0878b093e)) (q (w 0x2bcc3dd47998cd2 0x2f843c447a38f8e 0xedc1d983130f2a 0xb743ab8dd50db2) (w 0x133c03b8d450f46 0xf47 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2877773149089082458118),(9,8301971678660090011788),(10,126455515504777),(14,8523413693231168536719),(37,62870636653077122505597064),(44,100949106390483070995275783),(48,25995004526041467670028294),(53,6494042137350181625991),(54,1040445877024596103),(73,1116998822741934174),(80,916177787583101432530488442964),(82,990895282651816076),(86,869294244422115472),(91,118209782038662),(95,14429905034),(100,1824007880823758854),(107,7121285483450149871763),(108,6899906541816393212043),(117,386576056749472643801173466243810168381466),(119,6936786505969716838540),(121,73450914556265487358607560),(124,1013427026764472460),(130,174243515532930815350438074963846827999279),(131,7121267441558950232111),(132,222104838832168),(144,8855446057364291846193),(151,4746623636264449059828274559336495),(161,1085496168627544240),(162,74962330121229603585056975),(166,136903694803081),(168,15637487750),(175,32340684347767820887670790),(176,264937001981570260300321669126),(186,102266259734699),(196,29319808793399880902377504),(199,128452353101016640017219596),(204,846820508149126330986011484239),(210,3288653839),(211,8855473062466562695215),(217,516155),(227,4237634337858100592877346213997377552313024541),(229,8486484144393913065499),(239,33851841631294956146851856),(254,1121528812259319953),(266,8043483056850581823504),(267,36272091640008663909163026),(269,828762948898177171),(275,869296994879168658),(277,56826413423925238221193362),(281,106114751733806),(283,11208376458),(290,134702590951592),(291,990908476791406732),(295,4464639049123836264488),(314,106114684649640),(324,136352328261814),(326,136351858475181),(331,1414163272303001642),(332,1414163272303001626),(333,1414163272302936090),(334,4722789853673566847002),(351,104575551798932480008347677),(352,14161338506),(356,9150512881256066572303),(361,105565801365660),(362,616566985831122729758635704488),(364,13355924648408021327914),(367,8966135550450710519986),(368,1058442681200779430),(381,981838050986803232),(382,869295894427836561),(388,1794154),(399,72543814313632103021019278),(402,123708951306375),(403,34156102363161857339039758),(405,118211460325511),(408,4908912642396202648349303235002568),(418,1121514518809747640),(419,936858133631975564),(420,136905439715529),(422,6494010598407284031622),(424,1085473625417834557),(425,1080969473349263407),(433,55497418992198156086805039802011418694),(437,8302021236950171861131),(438,1058466322915647630),(442,130305953980587),(445,74962034905763282190729423),(447,74962256293718160435437736),(449,7707632597100673135379230344486984),(450,1810527),(461,70730757467960454830981289),(484,1824019977129828369),(487,62481180045574414073723712733635346479),(493,1121528814205788361),(494,116562259992721),(499,123709286916241),(500,1121528812594897041),(503,1085494517279621265),(513,32038674276311596202786826),(519,15053056621789152174098),(521,1094495120404390089),(532,869290946491195534),(545,36574249222369283047620663),(563,4427619445341766123592),(582,14697832565),(585,8265069165717538734161),(595,224306882388040),(606,123160135155868),(607,106389641527148872540094481),(609,12987016787981838319633),(610,6774919088359350094986369808326673),(611,12987052816778052313120),(612,34760565381073157921366066),(613,12765628834750780792858),(614,8671005660219421614219),(623,131949516365927),(662,614091105900292554434501009580),(665,7261399777570449922909246547361830),(667,936862535235256395),(669,75264524470952838343073969),(676,10469744731),(678,74962256266689967145156752),(689,111225344855148633803726895),(700,33853944816841031007174696),(703,11585037196439035723823),(712,1414228695392411677),(720,132506721984685),(734,1085495066498597032),(742,8195009592078595304595239553302568),(749,1523775),(753,136355885326525),(755,7708187195749282681807231766986832),(756,7708226811946639649682388093968432),(757,174244678404583228306106445076090115653664),(762,106114617548957),(769,1121523865060548665),(779,7627097173532032967984400132669488),(788,8486430115490425069607),(789,233105055793214),(796,4464535439940503601184),(800,213856219643910),(801,8486466158039661658246),(802,213308745809960),(803,222652312666118),(804,224851335921670),(805,224853617901608),(806,91277847263391892178780174),(807,3449143),(808,34156102367668756306722833),(809,38689205319407381120532512),(810,3547451),(811,227057741840446),(812,1878064824006098994),(813,3186971),(814,3416349),(815,3514653),(816,75264524655624065786445995),(817,2361439976303886696488),(818,237503102304318),(819,3187043),(820,11745312907),(821,50180425800181033961131493015947657256),(822,13355929156955920621615),(823,8265105217604838694970),(824,579421832554398342737652990090),(825,32038452888361113923944458),(826,3350827),(827,3285347),(828,316932297315451575566866841614),(831,38689094494803009225408526),(833,2596428235151315378489095767769102),(834,32039633637626512138633243),(835,14020102016151365050397),(836,1094503917571219657),(837,827014676888993628745944915982),(838,3383607),(839,1835103),(840,5050916748227246663339448310652960),(841,3547447),(842,10537255051),(843,12282208401),(844,3350841),(845,3383611),(846,32340979549718945017839630),(849,2842939),(850,1711434386572542012),(851,1441187618846343216),(853,299616249481976136593360289821),(854,3088705),(855,1925183),(856,2892097),(857,3547457),(858,4722789855323237048370),(859,3099395317538511470598),(860,222656742391880),(861,11585037195888474431514),(862,224306009833544),(863,1842034374364004401),(864,9187564044322335940742),(865,2711851),(866,3383631),(867,12802522322347705884742),(868,2810191),(869,3481935),(870,3514703),(872,3187027),(874,3383639),(875,3394610784962907553862),(876,3449175),(878,3514711),(879,13577312604388663763017),(880,3383643),(881,3416411),(882,3514715),(883,64685206127272410331078795),(886,869293695874433181),(888,8855274904080005603375),(889,436899197540089888),(891,1824024375511933004),(892,614090803521052000414520320094),(895,127005942538378),(896,3449191),(897,3481959),(898,33853797224871843798024232),(901,3383659),(902,32644945066125572801159182),(904,3481963),(905,1085494518957662409),(906,316941969976580760890507526170),(907,100949254004974105169363023),(909,12953518129),(910,8929061902373466005673),(911,54101644302786668746031130),(912,74962293200719307437859016),(913,1491007),(914,1990714),(915,3383667),(916,12282052742),(917,3449203),(920,36272091640008665385730100),(922,74962293200719307437867208),(925,299616551934913580619765579808),(926,1040449725315760270),(928,1414180314733232157),(929,102266997989522),(931,38689611147777001522683933),(932,299616552525281457370682630206),(936,120408805351558),(937,130307833077932),(938,209465555796030),(939,230906032537662),(940,1418704259151396924),(941,316947410474810426097557692478),(942,16309338339),(972,185596643418837900091071347738696174407702837532827680),(974,869293695404580910),(977,22655974060114120825754957208276193343749512241184),(986,105565599940671),(987,1121528813467541680),(991,9150593984535890436142),(994,1080959577744744497),(1000,9150593984536427307062),(1040,869297544500674705),(1041,15975362285431414972430),(1062,4746638506658633277096109250314287),(1063,8264925050529462878257),(1064,864786795631353905),(1065,100949475365906288218857546),(1066,14832836817),(1067,13872496542763753201720),(1068,1612398074985767010),(1069,2941231),(1070,9150621011627119288416),(1071,1040437629077020841),(1072,38689094508322055652769824),(1073,1058459725644292241),(1074,3449209),(1075,106115154485405),(1076,1094503917638443206),(1077,1094492921112117382),(1078,3383599),(1079,8855495627750747005067),(1080,1499274),(1081,4722789854223926706202),(1082,517290349550164463064450039035320150122540),(1083,38689205319407381657403424),(1084,38689205319405182097276960),(1085,8855473062466563088465),(1086,316947410622438425180156444710),(1087,36574286196931022201487422),(1088,1117024664621293736),(1089,9150666051479267770566),(1090,1040432681274703918),(1091,119311240405195),(1092,977397681265098894),(1093,316946806048807612779791245329),(1094,14020070494802197045277),(1095,1058448728514674830),(1096,91277699689437103546294314),(1097,1085491219214639249),(1098,6490965331540221142416543847931936),(1099,235304079048766),(1101,8486322025257252274310),(1102,102266795728959),(1103,11142315338119512449038),(1104,911162559004888571988586995760),(1105,68457696234288978104637167672406442016),(1106,7637848342013284106256),(1107,1085494518890602715),(1108,136355079839911),(1109,1085481323408703627),(1110,792320313167227029267520159773),(1111,136355885252793),(1112,72845455346614715364540572),(1113,100949475365900790123339790),(1114,13423141001),(1115,837771247731761298),(1116,2398342468351354470426),(1117,1044962122311065775),(1118,32644576221327636767703069),(1119,132506252411087),(1120,13892968602),(1121,96718788228420168709439520),(1122,3514721),(1123,4464621032526035189812),(1124,184176788357182),(1125,132504104657065),(1126,132506252411081),(1127,1906744597028558015456429025345550),(1128,4746593925704502560102323145138208),(1129,3416379),(1130,1040432681274720431),(1131,10537361542),(1132,851282596235452572),(1133,869296995013394588),(1134,75264118786712700272099528),(1135,3099395317540793450536),(1136,1013431426891784399),(1137,1040449725382910154),(1138,131957301846209),(1139,869293695941566632),(1140,3481903),(1141,8264798949191549976654),(1142,113809252540550),(1143,123709286916303),(1144,120410952917138),(1145,14698111110),(1146,14631419999),(1147,38689426680315922522431502),(1148,3547439),(1149,75264524642109965081100456),(1150,8486331036855090684078),(1151,2892119),(1152,3416445),(1153,4427475312559356477480),(1154,1013431426891743432),(1155,13892796555),(1156,13893066891),(1157,106114953126063),(1158,113811266068650),(1159,213310893555784),(1160,102814740201606),(1161,12550627462),(1162,864771402401169472),(1163,1085473625686343855),(1164,1794162),(1165,16644530293),(1166,1035925232752582790),(1167,8117553800061904306330),(1168,842273747645841542),(1169,316941969755165787161733890065),(1170,16644571265),(1171,136351321169966),(1172,16644833409),(1173,134706416476340),(1174,123708951339183),(1175,132504104575133),(1176,1966209),(1177,8301989710653403234502),(1178,9150666047630171045977),(1179,123708951339206),(1180,1044962120432017583),(1181,1040432130981970062),(1182,36573880323514957748928556),(1183,8486484121853924925523),(1184,8929260079443331440723),(1185,3468280653921256734749),(1186,8486340029205837258813),(1187,14698274955),(1188,1053928081825734717),(1189,8892344067255361183910),(1190,8634085096041432768608),(1191,102816149790859),(1192,9150593984536695742522),(1193,8855139796093801996316),(1194,132505715417264),(1195,3481969),(1196,7121253956603356496011),(1197,123159933321309),(1198,131957301846188),(1199,1080987070167130256),(1200,9187347847351838892209),(1201,11745312913),(1202,117659959181455),(1203,96718788228417968880746513),(1204,8634058125027579388042),(1205,8634058125027579117706),(1206,1085496168627437740),(1207,8892384587557446713513),(1208,176480206962750),(1209,74962293200719305290121384),(1210,7084382987553988771984),(1211,113809252540554),(1212,8486484158686758821927),(1213,111829918476942290041921591),(1214,851282596570955932),(1215,38690090808160015501213752),(1216,14429536390),(1217,1761418),(1218,14429937839),(1219,98967926169768),(1220,9187582064219141841068),(1221,8929151952371149840465),(1222,17833574512392270791196678),(1223,837748151007264784),(1224,4169446096401391386672),(1225,3416435),(1226,13892706350),(1227,114363101986951),(1228,1666398390298755122),(1229,69521315265629591570571398),(1230,1121523863517593781),(1231,123709756735695),(1232,8633913992245169733770),(1233,136343804387383),(1234,14698340497),(1235,114856808282388700995469372),(1236,8892199940523017183388),(1237,9150639005139001606187),(1238,102261762416683),(1239,38689094494803559316799526),(1240,132505379938511),(1241,13208332681418425950255),(1242,3121467),(1243,96718529974000387191210001),(1244,7464540824947335925644485429248047),(1245,11745247375),(1246,1400971),(1247,103915594293390),(1248,96218677321870),(1249,11585073225236054728730),(1250,109411771653779054783848495),(1251,3416427),(1252,1103514961828012178),(1253,38689574254271261716135983),(1254,13892821131),(1255,1085491220020134095),(1256,96217804718219),(1257,12322888959833724805134),(1258,14698004614),(1259,3023191),(1260,1657386792460615728),(1261,1013431426891849928),(1262,864776894657568827),(1263,1117016417009008840),(1264,114363102478511),(1265,1085485721589465289),(1266,8855301946026721869968),(1267,9150670557827942711496),(1268,123709622509772),(1269,1085497267669557424),(1270,136904298930380),(1271,7084387452663326171179),(1272,8154433776310325674119),(1273,1121529363693240532),(1274,123709890977992),(1275,8634112159971199967296),(1276,136903694032953),(1277,9187577558973267247304),(1278,1121515066820534441),(1279,129204361674891),(1280,1914089222441615402),(1281,6774938895399978805198602399047727),(1282,1013423729169449105),(1283,113813011087535),(1284,1085491219147604166),(1285,12953493680),(1286,1080970025589129360),(1287,7674746360701251584139),(1288,17833685210871661313736710),(1289,123709555384531),(1290,1116994424628740273),(1291,1116998823077920948),(1292,132506252378321),(1293,10335953035),(1294,15101264077),(1295,136354543091917),(1296,14630510679),(1297,1204366),(1298,1013426478418329745),(1299,14362984543),(1300,824255500577480843),(1301,12953518253),(1302,15101296841),(1303,100949475365906288218857486),(1304,14631485535),(1305,126447528566823),(1306,117661905633414),(1307,14564311239),(1308,14698127502),(1309,101716906573991),(1310,792729753094414482),(1311,8523368657784717525126),(1312,133056142303399),(1313,174240690659733787351441113489769830350880),(1314,123709823754385),(1315,4464630031477811691576),(1316,38689094629935189986885658),(1317,38689574245281106435366974),(1318,436899197137535038),(1319,27506161805062804009533446),(1320,11806208975238510936093),(1321,130307833176236),(1322,1085497268139204777),(1323,1630365194696540234),(1324,1121528813870252208),(1325,27506272503542194532073478),(1326,34156176172663298079531048),(1327,132505110650929),(1328,1085496168627806416),(1329,316947712484917913318553255968),(1330,1558298803491651610),(1331,114363102093451),(1332,32039412254177976394006534),(1333,136902151184556),(1334,1085494518957400233),(1335,1058460275534078091),(1336,228707009282110),(1337,38689205319405180889071645),(1338,38689205319406831901589536),(1339,4722888959806357078078),(1340,10403012636),(1341,1855553423006335036),(1342,8633913996085943459883),(1343,1925234),(1344,4169446097500903030832),(1345,12952477745),(1346,8486475169637500305608),(1347,8486466158589753508040),(1348,7600923328665922953231),(1349,75264635363109005894017224),(1350,8486331036855090659496),(1351,130307229155533),(1352,75264487744112722557165768),(1353,136901614297260),(1354,13208413754460270772294),(1355,8043645193034236928064),(1356,1121523315976634537),(1357,1040455771153162409),(1358,1121523315976364201),(1359,13208386729564038815782),(1360,8560329705974331457736),(1361,1040455772629491847),(1362,1121530463808970968),(1363,124524082223690521716064288),(1364,8671005660219488985293),(1365,75264561576132708304060583),(1366,114857140314817162126262332),(1367,1121528814004240556),(1368,27506272503543844001349638),(1369,108208048306936699987705926),(1370,1085473625149415592),(1371,15101239504),(1372,1085473625149415596),(1373,12013617286),(1374,1040450275608510671),(1375,1121528814205984976),(1376,1121530462130938039),(1377,123709555384477),(1378,990898033444233364),(1379,1163291),(1380,221199),(1381,70730683825120790760251596),(1382,8634058125577939419334),(1383,1085496168627699916),(1384,224854490456104),(1385,38689611147776452572176413),(1386,9187573055923462799573),(1387,26297235985448724523532298),(1388,120956816359563),(1389,106114483200145),(1390,190773858123838),(1391,14631510227),(1392,4206335084793312657414),(1393,123708816728209),(1394,1661898639029403708),(1395,316947410622438421332469669935),(1396,864776349935214625),(1397,981886983818403975),(1398,264944558653512676857186967592),(1399,12282118282),(1400,9187564044875917402320),(1402,9187573055923462873297),(1403,12952510513),(1404,12953550905),(1405,114856845130852397012713521),(1406,38689906295681632461873181),(1407,69521130771167260804972683),(1408,4746653365566915466453483746058440),(1409,7708172398800219968447085843800093),(1410,12322906976431257542726),(1411,9799082127),(1412,27506272508047443628711954),(1413,1666466560019808338),(1414,36271648864107700828045352),(1415,869298643475431581),(1416,4169455099202062680104),(1417,4908882930625448144029335410966560),(1418,8855306451275415355536),(1419,132504104689837),(1420,4169446102999400841278),(1421,13577312603838975057999),(1422,75264524642109967228846280),(1423,316944992290999183177706496014),(1424,129662016957052695708631120),(1425,4169401060405654708286),(1426,14020070494803673833564),(1427,118761684885575),(1428,856719797112265680849350508615),(1429,8929206035155875692742),(1430,132504104698001),(1431,9187573052624927908041),(1432,132506990485703),(1433,1540279456911450119),(1434,12322848430735546228806),(1435,1094475326778867880),(1436,14161100934),(1437,222108463186019),(1438,1630361895557636173),(1439,36271648864101102147436584),(1441,9150666051479267508390),(1442,124524082079557739037982752),(1443,132506252443860),(1444,11806461204855794393129),(1445,423374103060545568),(1446,1085495067505197165),(1448,7708107967586952826349834320986172),(1449,1657386792259428429),(1450,1657386792259280973),(1451,132506252443863),(1452,1085496168560730313),(1453,111838699131638170830815314),(1454,9187568525932334817449),(1455,14429601930),(1456,132504104665233),(1457,32038452901873012317683722),(1458,1121502422705299632),(1459,8117517738275576651916),(1460,8560329705972183711912),(1461,136905572950073),(1463,136903762043084),(1464,1585320400987529296),(1465,8560329705974532849870),(1466,1121529363693281496),(1467,9187568552323835470040),(1468,1121529364297220297),(1469,8892389116998885998797),(1470,96718788228421268221132832),(1471,1441187618846277664),(1472,2089320948200596116642836349575182),(1473,38689906390261073732845630),(1474,1612416766616059942),(1475,1121529912375042229),(1476,134706416484541),(1477,7858853456289592868936),(1478,1121523865061089449),(1480,119311374598343),(1481,1085496168560664777),(1483,4746653366473757432139193024839814),(1484,195166803951656),(1485,13892796561),(1486,9187564043773251289260),(1488,8486479672687237652682),(1489,103371422700298190545748056),(1490,1540294300586934359),(1491,9187568539678377894089),(1492,936862535503929483),(1493,13208413748962376736809),(1494,6368958884011645846577117779017768),(1495,113808983597131),(1496,136902151209143),(1497,121510599155912),(1499,1058460275534053515),(1500,1085496168627699915),(1501,9187564043225576104141),(1502,1058460275534569670),(1503,9187564044874642219212),(1504,1085495067505270953),(1505,13624287371),(1506,13893157003),(1507,103915862761640),(1509,133606837706953),(1510,316947410253454002462005059616),(1511,1053939631262097546),(1512,13355924648406880313355),(1513,1089990971155439762),(1514,8486484121854260568154),(1515,9150666051479267909830),(1516,1544798451580682290),(1517,1121530463137489065),(1518,21270102383924464616588045829473239072),(1519,106115154387089),(1521,8966090515553747280019),(1522,232760536037143348928926007322),(1524,1072111691360620170398830813226),(1525,134705007132872),(1526,132504104632497),(1527,4722789854223926640666),(1528,8892375600151817486536),(1529,1121528813870399686),(1530,1121520016837714127),(1531,1121523865061171369),(1532,134706416558269),(1533,9187568541327712329912),(1534,981886983817895994),(1535,106115557187752),(1536,134706416525492),(1538,1085491220087267537),(1540,103916399558813),(1541,15053052128636160344140),(1542,11806461178467313950752),(1543,1747432393037717551),(1544,123709890822301),(1545,1819489987075645487),(1546,13577312602188029632529),(1547,106115557032093),(1548,1085463729074946190),(1549,932356186829086859),(1550,981904030141407378),(1551,8633913992795529773222),(1552,9187564045425740357849),(1553,1044962122311000233),(1554,916150591401302634678472015922),(1555,12550643854),(1556,114363102445743),(1557,1117027412326662344),(1558,123709823770769),(1559,106115221594269),(1560,8892393607401084952716),(1561,1049465169229701254),(1562,1040437628540108969),(1563,66498447057536491931697290),(1564,11585037213481465929757),(1565,96218677100583),(1566,34156102421708652494954522),(1567,1896072624640639014),(1568,103372086810108647520862296),(1569,9150670557827942441133),(1570,15975159617400802197518),(1571,130304208887976),(1572,8633913992245169840270),(1573,14020102020550418202669),(1574,11437499272096421175334),(1575,50179614501320403205255507223513284614),(1576,7933036814229268979851),(1577,8523413684433464967302),(1578,133605696028768),(1579,9150666050929376960608),(1580,67707557569739948162424879),(1581,1630427866859126826),(1582,9262121046),(1583,1040455773166624934),(1584,75264635363109004216041653),(1585,14698029195),(1586,69823804979453883109982342),(1587,1085473625619234989),(1588,91276814245717717129936913),(1589,11806208973588639514641),(1590,14362787979),(1591,101167352037514),(1592,1089999768187879590),(1593,8486511180284925698087),(1594,1085496166949920910),(1595,1121528813870399654),(1596,1414162722278776874),(1597,1013431426690441373),(1598,127007553347719),(1599,1013429227130282184),(1600,1121520017039106255),(1601,136903963304031),(1602,1049465171377447046),(1603,1035947225669755014),(1604,1117012564825276509),(1605,13651113095330943262770),(1606,1121528814205796553),(1607,12765583798204147130397),(1608,111225898279992691517685777),(1609,981890284097585215),(1610,1008892084880941117),(1611,14630527069),(1612,79172421296209),(1613,1657386792527921232),(1614,423374103060561962),(1616,12802463769505168965646),(1618,8892118868581959295122),(1619,8523413693231168536710),(1620,1094503917571063974),(1621,8486466149785069477952),(1623,1053944579802652841),(1624,127008760971335),(1625,995415378779332754),(1626,8633913997743332073614),(1627,1080977169931051089),(1628,1008891537675518010),(1630,604178819176509683061008597138),(1632,105565600006207),(1633,8264979100320718872634),(1634,1099002567986659442),(1635,1761343),(1636,8486335539904828006570),(1637,4206317070397085155368),(1638,1121529363625943209),(1639,1013422628717961364),(1640,824254950485901447),(1641,12885418031),(1642,12886327359),(1643,981884786002575423),(1645,119857237205085),(1646,9150512881256066981969),(1647,1089984367642452046),(1650,1013429777423040668),(1651,101716906614955),(1652,6936818044912748806298),(1653,8486321992267675230262),(1655,1532018),(1656,106115422945461),(1657,121510666248348),(1658,851283146326794409),(1659,869298093920968847),(1660,123709689503900),(1661,136902151110825),(1662,15100256345),(1663,1040455770549117063),(1664,127558852501670),(1665,11812593799),(1666,1085466478122492072),(1667,132503232192687),(1668,1062978720112394410),(1669,9187577558973266985127),(1670,15101263953),(1671,1008923428546789520),(1672,12987016787981905813536),(1673,13577348635934797389872),(1675,1121528814205984944),(1676,1085491220020134100),(1677,100949106403997718168084494),(1678,1040432681274704047),(1679,1103505618395398300),(1680,1117024664621359272),(1681,8633778846318163615771),(1682,1013423729169260689),(1683,15033958529),(1684,4243165518152533098566),(1686,1121523865061171383),(1688,136354474958935),(1689,1499222),(1691,106115154436265),(1692,134705812611288),(1693,576949579437753854169768378502),(1694,1080981022584717456),(1695,72543851202621599353782416),(1696,114363102257227),(1697,7859263338288086687922),(1698,136354475982937),(1699,1103483076057931942),(1700,8597218685024632193230),(1701,96768768655499),(1702,8929061902373466046630),(1707,128104850071694),(1708,8634058125027780444298),(1709,1121528814071316649),(1710,1044958273215070297),(1711,9187451438390478045365),(1712,1013430877001801935),(1713,123709488234700),(1714,68009899714159784504950952),(1715,12214345791),(1716,1711429987989159996),(1717,38689094508320405579890717),(1718,9150454358654328373421),(1719,7600761199081552486428),(1720,8744810635517526139046),(1721,990912328102002771),(1722,9187577550725185020087),(1723,316945295002213565533790887965),(1724,1116992770998689846),(1725,136904298856652),(1726,108202698242195238399959087),(1728,599232499111769452597506064552),(1729,599232499222458924788975255720),(1730,136902151168176),(1731,74962293209700666021634215),(1733,828762948562706598),(1734,75264635363083714307678375),(1735,4746653365566915461945481910894726),(1736,4746653365566915461932287771361414),(1737,69521130766643865874161798),(1738,792729752087707787),(1739,16242204843),(1741,1117025760709615670),(1744,132506252345520),(1745,828762948495360138),(1746,1085463728873414798),(1747,1121523863249158325),(1750,16242204859),(1751,8671005660219421343883),(1753,13577312603837296934929),(1754,136903225057464),(1755,1103498469489172659),(1756,4464630031478080127036),(1758,9187582063672540201140),(1759,1121529363692978356),(1760,96718788228417418722279441),(1761,8671010152272834715817),(1762,1396179110363332663),(1763,69823620530030295048118476),(1764,136904298914000),(1765,8265123242997524987979),(1766,102266795712559),(1767,96768767647783),(1768,36573585135081780064796704),(1769,85771571437601),(1770,36573585135079581041541152),(1771,70729023428980979902038154),(1772,1630414672786972714),(1773,9150620988537844391975),(1774,1085495067438088337),(1775,233104049160251),(1776,106115489988665),(1777,792320314938127972792055226400),(1778,11437260581316103290899),(1779,1121502422369714342),(1780,8634112112688173015079),(1781,747786514375139103323181146126),(1782,96722699510146236577939504),(1783,136355549028417),(1784,13355951674954057474095),(1785,106115489980561),(1786,132502896590993),(1787,106115422855313),(1788,34156102430726847872761873),(1791,297140974715081595626671513649),(1792,6126025544605040431963892701560870),(1793,98967926202513),(1794,123626685157616383599058984),(1795,6863017558368784269427),(1796,36271648864101102483046444),(1797,74962256293718159898493070),(1798,1842038771873669164),(1800,113812004118673),(1801,1914089222441812010),(1802,36574175430877293685628960),(1803,932341891634380939),(1804,10537279627),(1807,1121530463808970936),(1808,4169446099700865785898),(1809,123709555335313),(1810,1053965465691201632),(1812,1396207697866973234),(1813,63145347830451359732031829871780257818),(1814,117659959255174),(1815,3579087224650907090984),(1816,1121529912375124149),(1818,123709555376273),(1819,227057741840443),(1820,3579091739248066805792),(1821,136905372737756),(1822,8043744288724418265243),(1823,132506252337328),(1825,1121520017106231513),(1826,2176963526717933445159),(1827,1121502422705209512),(1828,1711431636585504828),(1830,9150436343156508639388),(1831,1121528813467566281),(1832,1121520017106133149),(1833,136904298856605),(1834,132506252443793),(1835,1085489020795486384),(1836,123709823778905),(1837,1085495068646301872),(1838,29319882544347378251866159),(1839,8929264565456276480169),(1840,13651108587333000773682),(1841,316947410622438425180424880170),(1842,103916131229862),(1843,4169387534761419202592),(1846,86321461862534),(1847,1117012562409168989),(1848,127558852329543),(1849,100615851221126),(1850,96768164479022),(1852,963221926042033300959301853199),(1853,932341341543014539),(1854,927827290380312637),(1855,108202661326189092844003375),(1856,1121528813870096557),(1857,932341341542989959),(1858,1103503417291497651),(1859,131956428775520),(1860,788225053955334286),(1861,842269349196734606),(1862,136351656190009),(1863,136352327213111),(1864,127558851551271),(1865,34155622684767196247613472),(1866,70126220951324129169359015),(1868,9150404794861318774800),(1869,981863890114289680),(1870,1080949679992610877),(1871,1085497259615461425),(1872,8043708243427744768027),(1873,316949224232528776009641082936),(1874,1121528813870317752),(1875,3579087224651779645480),(1876,297140974715045566830726447156),(1878,616568195125877223662843969680),(1879,75263602219316446341030067),(1880,38689869402176441069002778),(1881,113643491624268673533354039),(1882,1080992567254687822),(1883,594281947880267333963476230187),(1884,111829881506892948957519927),(1885,29319919406308679481688093),(1886,2271889873847501996386049052737575),(1887,1053962166686457949),(1888,1121529913448792245),(1889,8523413675636834746439),(1890,284752506234715910802440798214),(1892,108203104088588605979025455),(1893,6774785364839402055363476773617711),(1894,9150639005135377129515),(1895,777501306706093033125370069039),(1896,8855491099955487432747),(1898,1080963428250927248),(1899,8855364976073895190575),(1900,79171347423311),(1901,111229809318504038610190384),(1902,79170139185167),(1904,1116978477548707933),(1905,927827291655610446),(1906,8043618171439761440906),(1907,871575681714783857908936065056),(1909,136902151053457),(1910,131955220553809),(1911,871582330806719663732727447584),(1912,100615851303058),(1914,1085473625149341853),(1915,1085473625619202216),(1916,8043708236831480209423),(1919,8929075414271926919334),(1920,940906974040069925068044091452),(1921,616567288431679147526644490420),(1922,316946805790553200696800821280),(1925,1085495066498629805),(1927,66497856833785376934101131),(1928,8265123232005697019962),(1929,8892384612846214152361),(1930,1085496168560468137),(1931,616567288468572639522555617454),(1932,113257281757265),(1935,1925210),(1939,13577312603838504894481),(1940,869293695404581009),(1941,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c18b835b1245 0x1efc3e187bb0f72 0x1d8e26782dd0f82 0x39ec0f280d90221) (w 0x190c3d1894f008a 0x182c589879900ee 0x29d23d1c6f90126 0x270468247638ec6)) (q (w 0x5bc03a894f01b2 0x351470c87a30ec6 0x24c3058b130f32 0x204a3b1c4cf0df2) (w 0x183c3b14799862e 0xb744b889668ec7 0x2f43b1878a8f47 0x1ebe0228ba88ec7))) (q (q (w 0x39823dcc0651b49 0x1d8c39447bf880a 0x9cc2938a428ec7 0x172c5238c0d0bde) (w 0x195c354875710ca 0x112c3cc883e9133 0x6cc3794799974a 0x1d8c3c18d3308be)) (q (w 0x248e0f58a288ec7 0x127453182e70e75 0x6cc3f087f10b96 0xc2c1c689e685cf) (w 0x6ea39dcacd075a 0x310a4b3c1eb0246 0x1d8c3c54a298afa 0x36e42328e5c8ec7)))) (q (q (q (w 0xac444c8b4b181a 0x22660d986570d52 0x2d322f5c5eb19bd 0x290e2f7861f0a3e) (w 0x1e52531c6110ec5 0x1e143c1878f1132 0x22660498a630efe 0x3812579c2b10f05)) (q (w 0xcf42cf84a70ada 0x291c2f782730a3e 0x1cdc1db87450b96 0xeb42f54b138cae) (w 0x290c0be8d711152 0x9cc29685a30b4a 0xac45a582f50386 0x1d143548b130fe2))) (q (q (w 0x1cdc43c83b710ee 0x564325417d8cae 0x1fc442284a70aae 0x9cc30a85cb066a) (w 0x147c4bf85ef0e42 0x30340be83551772 0x1aa439b89c7076e 0x195c538887710f2)) (q (w 0x22642ed860d0f0a 0x24c37c876314c6 0x14b622f8d3282fb 0x32ac3fa417d82fa) (w 0x1d8c304817c8bd7 0x5f406f891102fb 0x6cc17387e68e43 0x23cc390861285cf))))) (q (q (q (q (w 0x1fc6307876382fa 0x1fc41738a750f15 0x1d8c306852d0126 0x14b61ad880c85cf) (w 0x1d8e021803b0c85 0x1e2422f87b505f5 0x1ee43b188d085f7 0x29d400480d10082)) (q (w 0x1e2422f82fb014e 0x5f437c80930f16 0xb9c30480bd0e42 0xbee1d3837282fb) (w 0x5f6173860702f9 0x286c173c1030ebd 0x24c05980090f0a 0x2ba443843a782fa))) (q (q (w 0x5f61d3817d0126 0xb621d3c3e314dd 0x5f43cb472189da 0x1fc62048ec48f73) (w 0x1df21b2c36513d9 0x1fc4d04899855e 0xfc1d9407f8252 0xb7e10e82de8253)) (q (w 0x28c2468c5d71515 0x6f43bf4911817a 0x2403b899a9487 0x289c05e80b90166) (w 0xd241fb499b817a 0x2f44cd8a3094c7 0x12e0fb804a9337 0x1a1a537ca530b45)))) (q (q (q (w 0x20243d087e3094a 0x2ba60d6877e94eb 0x266a589c4e70d1d 0x1a3c25884b31b8e) (w 0x2eda258ca311626 0x12c45134b1380ee 0x2d060e885928963 0x29d2258c0bd0961)) (q (w 0x27643c84a759d6a 0x2db605e8a26969f 0x11cc44183a913a9 0x266c1ef80b90622) (w 0x13ec5b683d307b2 0x266e34784b10c1a 0x13924eaca9b1cbd 0xf64482868f1336))) (q (q (w 0x1a3c2588b6d07a6 0x244430480bd1462 0x24161328dc48963 0x27a2488c36713d1) (w 0x244447189e70af6 0x1a3a4cdc9cf08da 0xe2c5654a3191c2 0x16c1934a9b91c6)) (q (w 0x1f243f9884b1597 0x1f2640a88470ef6 0x1f2c02d82af0d39 0x1e6c3ec87650f66) (w 0x3f43af47b38f9e 0x2e3e4fa84e296db 0x1df25cac38509cd 0xc1bb4b6d96da)))))) (q (q (q (q (q (w 0x2ea60ee8990973f 0xc025dacc290efd 0xc122f1c5e3115e 0x22dc2e348af8282) (w 0x22de2eb84110c02 0x1f643cd86bb0f95 0x2f2629a8b72976f 0x145c5f0c13f1ab5)) (q (w 0x1a3a5f3c8fb0a6a 0xa2c1824b95972a 0x104446e4c039416 0x171a46ec46f15aa) (w 0x1a3a603c42f0876 0xf4c4f48c4389ca 0xe1447a8b950d1e 0x1e4a47aca210f12))) (q (q (w 0x23b407d4a2187be 0x10ec55e8a8a993f 0x226a545c46f085e 0xddc1da4ca382de) (w 0xfac4fa8b569957 0x32ee1a08454995b 0x1a3c27089f5091e 0x7743b34cbf972a)) (q (w 0x255c30f89d90562 0x17cc39c873f1202 0x2e541db86250b96 0x12c474687970ade) (w 0x338657b89d899b3 0x1cfc48089570c3e 0x2e541db86250e72 0x2b944ec47398ade)))) (q (q (q (w 0xc1418081c30552 0x15bc39c85f304ca 0x18965ca83b70c4a 0x113c05a88f1092d) (w 0x32fc6218469110e 0x1ce647a8b950d1e 0x1cfe1828e4d0605 0x1a3a443ca311729)) (q (w 0x289a478cb951442 0x23c64788a218e72 0x1e5466c84430fd9 0x2e543478a2107c2) (w 0x9b439c878911e2 0x115c47a86110c12 0x110e1c2868f09ca 0x1e443ca85cb0c49))) (q (q (w 0x1824221878511e2 0x1a3c272845711ea 0x18943c24443870a 0x1f643ee8d9b19b2) (w 0x28841f084b10886 0x184430488f1172a 0x1a3c272845711ea 0x320a1c2c797070a)) (q (w 0xe1447a8a21110e 0x282c67d8110870b 0xe1430688f48887 0x1fcc4d588b8870b) (w 0x24ec3bf44b18c72 0x1a3e05a80e48c4b 0x1ce634780cf16bd 0x1e6a3eec92705f1))))) (q (q (q (q (w 0x94c3e987cb0e82 0x1f74354868d0d36 0x444089824b040e 0x329451e89c10382) (w 0xec02080070342 0x227417280d105a6 0x94c25887b284a7 0xe141f880d10186)) (q (w 0x5741588be484a7 0x1dd43b7876706b6 0x6f43bf81cf0ed6 0x94a258c3850386) (w 0x12641f884b116da 0xec02080d10186 0x94e74682e50512 0x2fba258c6390fb1))) (q (q (w 0x7443f78e9d1da2 0x37bc0e181bd0efe 0x25c4179468d870a 0x37bc34687830562) (w 0x2f444e8e8d04a6 0xec6728d1f087a 0x181c39c80d10082 0xe1427480c30c16)) (q (w 0x92c15b871e84a7 0x1e7c14487cd05a6 0x7bc08881130fc2 0x329451e89c10382) (w 0x10406880070186 0x18b45f7468d8076 0x201438fc2b702ba 0x1ece1c2879f0ffe)))) (q (q (q (w 0x1f7642382c90d39 0x4bc3278e4504b1 0x4be1c2875717de 0x1f643b2805b0d39) (w 0x18b409748878f9e 0x121a443c7dd110e 0x46477c8649081e 0xa4410782590356)) (q (w 0x1ad432786e311d2 0xe143ab8a710c56 0xa444698bb68523 0xe141f8849914e2) (w 0x18b415b87b08523 0xa461f888870522 0x1f8c3f686c70995 0x3c54601440f8fce))) (q (q (w 0x1dfc14887b30386 0x34401380c30d1a 0x3a3c3e6468d8366 0x1ece0ae87908d8f) (w 0x1dfc3ee862d17de 0xc040e181ef0552 0x1a3413286c7060a 0x1a361c280c307e2)) (q (w 0x1ffc40082b71321 0x28f40e181ed0f3e 0x1e4c61e877c8fbb 0xfdc3ee877f0f22) (w 0x1154189840f0d1a 0x10bc21e80bd150a 0x33cc6728d1f0842 0x1ce400380d10082))))))) (q (q (q (q (q (q (w 0x16a424c844104a6 0xedc061860b0c0e 0x1152129c4e9071e 0xd2c1a085fd0b76) (w 0x143405e88b6881f 0x23442fe800708aa 0x347c347842f11ba 0x94c2078c110622)) (q (w 0x94e30584e9071e 0x18b40638add0995 0x1fe43cf87ff0fea 0xe1466088050fc2) (w 0x227c2588ece887b 0xbc4354886d0d36 0x1fca178c3850562 0xe1417887cb0c72))) (q (q (w 0x12c61c28b4a85e3 0x20a2346c63305e9 0x31c097468f934e 0x1d943b78761124a) (w 0x3f43be412f9b9a 0x3a346e681cf05e2 0x1d9c158812e85e3 0x4be1728e8d05e2)) (q (w 0x23e444f8d231051 0xe1475083a30d9e 0xaa434e879085e3 0xbc414882650602) (w 0x4bc21e8dcd076e 0x18b446442918932 0xa443f187f30746 0x14342d0896d0386)))) (q (q (q (w 0x4bc21e8227180e 0x2a1422a8dcd0626 0x1084217877f11ba 0xedc1fb80bd00aa) (w 0x287407d8ce50cd2 0x12642208cf309d2 0x1c30586070b52 0x94c4c18a1b004e)) (q (w 0x292c421412f870a 0x99415483cf0d1e 0x3b5c0d383050606 0xa4631681c306a6) (w 0x6ac6f58edb1da1 0x24044ab88e90522 0x1d5c538862b10ca 0x1dfc6e687c90c5a))) (q (q (w 0x170c28a840f070a 0xd2c1a0845507f6 0x2f450c83f7066a 0x13a43348055076e) (w 0x4bc25b86950972 0x126412989831436 0x35da097c60b0c0e 0x1ffc3fa856f0c5e)) (q (w 0xe14400879f0ff2 0x18b4317884a84a7 0xbc631788108523 0xe14148875514ea) (w 0x103e0d98a4a879f 0x1ffc3ba83c30311 0x2bec35341899066 0x195c15886a90e8a))))) (q (q (q (q (w 0x1a6e3c28e8d0b87 0x349c0d98499017a 0x2682367c385025e 0x8044dd89d10582) (w 0x2f414342c1821e 0x18041ca85a30582 0x105421785bb0976 0x1b3c57885411a92)) (q (w 0x298409784bd0c16 0x178c2e342c18c0e 0x143405a8227180e 0x2f430584551a92) (w 0x103c77c8b1e882b 0xe140d987870f22 0x1264494841507f6 0x1802207c12f0c0e))) (q (q (w 0x2bc46a485bb14d6 0x70c0f7877f081e 0xb044978a530b46 0x181c530812f097a) (w 0x24a40d9869a8583 0x7fc537440f870a 0x2f42074415925e 0x2bc44358d48881f)) (q (w 0xb0470c8415081e 0x12f4303849914c2 0x2602160c0bb025e 0x12ec687840f9c32) (w 0x12f405d82c1071e 0x2ca458242c1825e 0xe141ad86c50dc2 0x1dc42498650882b)))) (q (q (q (w 0x2a9a286c7fb106a 0xe142868cb7082a 0x1dd40ee81888a1b 0x62628687ff1086) (w 0x20ac3fc8cb70ca1 0x62441288290ede 0x62470c8b5e8313 0x1daa0c4cd270f0e)) (q (w 0x143640587f50206 0x1dc415884931751 0x16ee3fd88351066 0xac40818d690eed) (w 0x34433488508bc7 0x178c400800913b2 0x1fe22f1c7190e8a 0x178a328c76f0206))) (q (q (w 0x1dd22f1c0bb082a 0x19442f187ff0206 0x39b428685bb196e 0x126405a81890176) (w 0x4bc16084bd0c0e 0x14360d98b7c8313 0xc9e3bf8055064d 0x386433486950ee2)) (q (w 0x20d4419800901a2 0x1a6e7368cb68bc7 0x1654367caf71ad1 0x1ce62b787190e8a) (w 0x1a5433483270edd 0x105400480d11c32 0x1e4c3c880bb0e72 0x2ec2f186310d36)))))) (q (q (q (q (q (w 0x12643c38607016a 0x4bc1608189097a 0x132a097c60b0f06 0x1b1437083a11592) (w 0x1e420c4c38506b6 0x19a44c142c18c0e 0x24942e143278186 0x10f474683850366)) (q (w 0x11bc2368c11017a 0x182c303849909c2 0x2b7220ac78d025e 0x744386443d870a) (w 0x1eb43bf80550ade 0x30c063832701f6 0x1c366b487928b87 0x170c26586e10e8a))) (q (q (w 0x30443c582b106b6 0x94a2e1c46d0932 0x170c3c847559822 0x1dfa2e1c46d0eaa) (w 0x1f26061875592c6 0x1b8438584cb138a 0xac42b78d690e8a 0x20cc3fd88350b76)) (q (w 0x126420a85c3104a 0x105609787870c0e 0x20543d08ea10e3d 0x2f922ddc385101e) (w 0x170e1c280c7056e 0x1df43c5870b86b6 0x1dfc2dd879102ba 0x11b472b8c1103de)))) (q (q (q (w 0x181c24c84e108de 0x17ec23d45bb825e 0x7ec38fc111185e 0xc2c1c78a611cae) (w 0x16ec25e84bb125e 0x105409784350c0e 0xa440d9843c882b 0xc9e19384ca8b77)) (q (w 0x20ac3d2856f0e8d 0x1d1e1c282910366 0x5742b78a011bbd 0xc9c063877f0f5a) (w 0x16ec3a3835b0996 0x6cc1e78791070a 0x1264237846d1822 0x132c1498d68864f))) (q (q (w 0x1c4437287450aae 0x6cc6ef88970cae 0xa4e1c2856f0c5e 0x202c05a80bb0bc5) (w 0x181c20a8327097a 0x1dfa193c12f0c16 0x2d402a89bb1bd6 0x132c3c843cf81f6)) (q (w 0x23e41e780c30f16 0x2f444b86650dca 0x6cc24c847b15e2 0x12ec1c786310616) (w 0x1e1c1c28435099e 0xe3c3038e570386 0x4bc21a84cf0976 0x1cbc2ea43cf864e))))) (q (q (q (q (w 0x1fe4158868e882b 0x135c0c486e88b77 0x178e1c287930782 0x16ec1e08b210e99) (w 0x1e422ddc3851056 0x1e1c22b85bb0bc6 0x4bc3038499079e 0x1c7a1e7c3270c62)) (q (w 0x298472b892f0296 0x12ec1c7830b0c0e 0x16ee26784bd086a 0x1a6a2f1c283185d) (w 0x32dc07d8069016a 0x1b8426581890186 0x178c77581108313 0x133c65b8adb08f6))) (q (q (w 0x20ac670868e88f7 0x255c37487910312 0x135c37589010dde 0x1e1c1c2845708f6) (w 0x181c24c85bb0c62 0x133c25d830b097a 0xf3c0978435064e 0x62636789d8825f)) (q (w 0x1dfa097c12f0e49 0x574385432783ca 0xc2c18684ba879f 0x12ee2ec8aa488f7) (w 0x33ea173c2e70f19 0x1a3e08885bb83f6 0x19fa34dcb7f0fe9 0x2ab233fc3850236)))) (q (q (q (w 0xe544f346cf84ca 0x15045c646e1871e 0xa4e1ad82928dd7 0x1d0a1f6c3ed09d1) (w 0x64c0ba46ef8152 0x1cbe1c28e368e3f 0x1d0e14289fd19f5 0x33ea3a3ce251069)) (q (w 0x15bc4e2474d83ce 0x20241e0882a8fbb 0x21b67758f2890d7 0x22de3b988878bc6) (w 0x3bba45cc35b14ad 0x7c41f748c9870a 0x23460b9877e87df 0x1e1246ec0fd0edd))) (q (q (w 0x74417948f185ce 0x249674682f891eb 0x22e2493c2bd0f61 0xb746f1497189d6) (w 0x269e31687969323 0x3ad4408862f0c39 0x1dcc08d87649357 0x27460b787829383)) (q (w 0x15524fec10b1e25 0x2852510c80f1d6a 0x28361818301141a 0x285621784351509) (w 0x289e41e811b0fb5 0x1d5a518c6311d0d 0xe1432b4757870a 0x29261c28a488caf)))))))) (q (q (q (q (q (q (q (w 0xe141ad8ca10909 0x2a1450a833094df 0x337c40a4a15825e 0x22344da874094eb) (w 0x111e1c28446936b 0x136226ec38509b9 0xe1424444d9870a 0x121e1c284868913)) (q (w 0x136a242c3850909 0xe1426b44db870a 0x112e1c2844a89af 0x1122226c3850899) (w 0xe142454449870a 0x228e1c288a28917 0xe8a1d0c3850741 0xe141cf43a3870a))) (q (q (w 0xe961c283a4873f 0x21da4a1c3851285 0xe1425f4877870a 0x291e1c28a46897f) (w 0x2bf235ac3850d69 0xe143a44aa7870a 0x19961c286648e93 0x225a538c38514e1)) (q (w 0xe143154897870a 0xa761c2829c8c57 0x2b4a556c3851605 0xe1402c4ad3870a) (w 0x2b761c28b3480b3 0x22f2348c3850d21 0xe141b148bd870a 0x21e61c2887886c7)))) (q (q (q (w 0xafa572c3851939 0xe1458c42bf870a 0x21f61c2887c95ef 0x35aa57dc3851705) (w 0xe143294afd870a 0x21fe1c2887e8ca7 0x29da467c385119d 0xe146dc4a77870a)) (q (w 0x21ce1c288729607 0x37e231cc3850c71 0xe146ea4b19870a 0x2c861c28dd0963f) (w 0x3882594c3851bbd 0xe147154b35870a 0x272e1c289ca9697 0x399a540c3851501))) (q (q (w 0xe144304b7d870a 0x179e1c285e690c3 0x38e25c1c3851cc5 0xe144d74b8d870a) (w 0x23de1c288f6935f 0x1c525c0c3851701 0xe145f74715870a 0x2ea61c28eba972b)) (q (w 0x3a4a5dbc3851c29 0xe147584be5870a 0x41e1c2810697df 0x222a61ec3851d45) (w 0xe140cc488b870a 0x310e1c28ee68333 0x29ca4bfc38512fd 0xe140494a73870a))))) (q (q (q (q (w 0x5f61c2817c8127 0x1e623d1c3850f45 0xe1437c4799870a 0x320e1c28f048df3) (w 0x1ee25eec38517b9 0x14d46de4385870a 0x6466847b99c3e 0x2a1c1c68b00993b)) (q (w 0x2852580c3df0b46 0x15045fb4ca193ea 0x3296319878497ef 0x1e3a65fc6dd0895) (w 0xd945d04cc1862e 0x168a1b2c46f07be 0x2b7c2e34cd1833e 0x337e0f7877e99b3))) (q (q (w 0x4422e1c4a50b85 0x262430244bb8976 0x323429f819b0bfa 0xadc2bf47b78f6e) (w 0x26263ff879f0fc2 0x1ede3ca83eb0f6d 0x10bc27b86ef0b8d 0x347c6728aa50c02)) (q (w 0x1e5430586071c76 0x2fdc0888ca5125e 0x27d43ca8ca51c62 0x33622e3c7b71c76) (w 0x304418088db047a 0x298427b85f70bf6 0x3294303860b15e2 0x171c27084750f2a)))) (q (q (q (w 0x171c23a89db1c76 0xb546c145c79c76 0x1bbe00d813485ab 0xafa3dbc8a709cd) (w 0x10143c549db8d46 0x2072646c44d17ef 0x205a345c35b0d16 0xe84345882713a6)) (q (w 0xd6c0ae88ce8d17 0x183c5f08d00919f 0x2a2c4774be18a6a 0x70c4424a8b87b2) (w 0x264417a888584ca 0x351c3004ce185ee 0x36b46534ce384f6 0x34746a68191193a))) (q (q (w 0x2dbc6af41918256 0x136c1c38594993b 0x33961e386e90e32 0x33b61dc849b09b5) (w 0x387a0a3c1470e39 0x1ada68ac27b1a8e 0x6a235bc423013e 0x66c52c4d23826e)) (q (w 0x15f468b4d27957e 0x19ae691866a9a57 0x42413382ab05e5 0x4640aa815b0c8e) (w 0x23e40d681ab022a 0x135a691c2db0d66 0x18dc22f8897118a 0x34d6189844a9a5f)))))) (q (q (q (q (q (w 0x30626a3cd2d0125 0x1d145a84c1980ea 0xac433286570d66 0x29c26a7c6330366) (w 0x1c6ca4d519202 0x13941f68c109aa7 0x2f9616e8be49aab 0x26426afc15d0539)) (q (w 0xe2417d4d6b857a 0x35c65d287f885f7 0x349a6bbc12b0a39 0x10145244d7f87be) (w 0x122e202848a9b07 0x2660cb819d0131 0x362629a8c211549 0x1f42fd86c118dd))) (q (q (w 0x28241d98bb906d2 0x1dfa614c3e51852 0x1e46c94c5198a2 0x364e0bb817b0006) (w 0x26c41888abf1551 0x6ec3bf43db87b6 0x366610887ee9b2b 0x1dfa51eca3d0efd)) (q (w 0x2e7c5d04d9b8382 0x2e7e5668b6f190e 0x36760c681850535 0x139a363ce8d0d8d) (w 0x22ec3bf4d9f87ce 0x35266a485fc9b4b 0x1dfa6d4c9bb1341 0xcc420b4dab9a0e)))) (q (q (q (w 0x105e50c859e8663 0x121a5a2c6571689 0x10142264487880a 0xbd432b86a89b5b) (w 0x8c0018caa85eb 0xd0428a4cab8d82 0x255c3154db19542 0x36ee0ee85949b73)) (q (w 0x18ac5a289571141 0xd8436181629143 0xd860b58e8882c7 0x2d12361c6dd0899) (w 0x19645384dbd83a2 0x2e465c886048cb3 0x1362500ca010c55 0x14e42d24dc7893a))) (q (q (w 0x369e1208da69b9b 0x18aa6e8c2831d81 0x195c53d4dd58e22 0x6ea53dc56f0c5e) (w 0x3442377c1bd0dde 0xf4426d4ddf893a 0x13ec0a08b689bc7 0x13726f5c60f1a02)) (q (w 0x4b47414def8782 0x37ee0ee8f269bf3 0x225a09dc13b0e09 0x73c43047058d9a) (w 0x381603883b29bfb 0x16ec707cbff1c8d 0x28061ad8a009c2b 0xeb270dcd510c45))))) (q (q (q (q (w 0x23a43154e1d8716 0x6bc75b86f09c43 0x117435e4e25835a 0x1c1438b4e2788b2) (w 0xefc1dd86bc9c57 0xc0c67383008777 0x18c425586529c67 0xabc65288609c6f)) (q (w 0x2a9a71cc2e501fa 0x32fc44b4aa78b96 0x12c2720c317197f 0xac470d4e4783ba) (w 0x392e2e58a769c37 0x2eca726ca5b088d 0xd0e1d883b30686 0x476279811d0a15))) (q (q (w 0x37aa515ca2b1949 0x11d42744deb8c16 0x70403282049cc3 0x115c55940659a96) (w 0x13b43ab8e410e02 0x12943d54ab3862e 0x37566ea85589cc7 0x399e3f9826d0fc1)) (q (w 0x15e2710ce210359 0x67c5294387870e 0x39ae14582fe9cd3 0x1dfa736c15315c9) (w 0x84414e4e778dde 0x3a0e0e881a8853b 0x9fc5d889610609 0x34ec0b78d929d0f)))) (q (q (q (w 0x21c400180bd099a 0x151269dc10f0102 0x15ec1ed4e89869e 0x187c21585d487b7) (w 0x195c3a282b11c36 0x3a4e5528d448bab 0x389a1f9cac307e5 0xfc17d4e978c96)) (q (w 0x3a7642a8e5685f7 0x1d5a751c60919b1 0xa7c17f4c3f987e 0xc341a78eae853f) (w 0x8641118dbf0a8a 0x259c68281ba8a8b 0x34fc6db49678432 0x64423786011d0a))) (q (q (w 0x86411181110a8a 0x9840b7825d12ce 0x34161e08a808323 0x203c40687bf100d) (w 0x20c269fc8091026 0x10b4300494d929a 0x2762495c92b0836 0x2e44904db783a2)) (q (w 0x36b618b8dac9243 0x165a6b8cd710fed 0x5bc4b34db99b72 0x20b4645882892cf) (w 0xb2c02780ee9d0b 0x44449080df0442 0x9741118dbf0a82 0x374c43b404f8432))))))) (q (q (q (q (q (q (w 0x33543ab86d91882 0x259c308895b1436 0x329405e80df04c2 0x259c78b84730446) (w 0x8643dc892104c2 0x13c22b822304ba 0x1f0426487bc809f 0x1ef63e387bb0f86)) (q (w 0x1e2472089410891 0x1d5c36c872b1a7e 0x30a43dec7bd19a6 0x3294188847706d6) (w 0x37c103804f08ae 0x3c5c29f82211256 0xc642826112ce 0x36fc490860f017a))) (q (q (w 0x88c12e82190f72 0x2acc4a085b4809f 0x34fc3c487910f2a 0x335465287570e56) (w 0x9844b38f17040e 0x13c30086110b92 0x1ee46428bc50c1e 0x9741118dbf0006)) (q (w 0x13e49080bd0432 0x70210ccca50f79 0x225a110c07702de 0x2d021b5cca519a6) (w 0x32943fd88350e8e 0x1ef648489208a7f 0x98412e8ca70a89 0x248405e804f0006)))) (q (q (q (w 0x9745ae829e8a8b 0xa7e11184fb0a8a 0x1e4c3c88b1b0a7d 0x1c6469f8d5d0a3e) (w 0x1dfc3ab86570e56 0x13ec653821919aa 0xa7c05e8003194a 0x984490804f0f7a)) (q (w 0x866103822304ba 0x8640b780750381 0x305210cc92104c2 0x1dcc5d2854593ae) (w 0x1ff441f8827101a 0x141427687748f83 0x1e144ab8703182a 0x1b6e0cc83170db6))) (q (q (w 0x1b6c40484c9101d 0x1de42a287988993 0x1324409882d1006 0x101474244c98f82) (w 0x66440445458b6a 0x1cb436e87990b6b 0x1b2438b45458a8a 0x204c416898b0f32)) (q (w 0x2e922a2c545108a 0x20fc413894117b2 0x146c3c987890a8a 0x17fc5c884570b92) (w 0x151606f8a1b0c0a 0x5bc0dc814b0321 0x248406f8a1b04c2 0x15142fb8d388323))))) (q (q (q (q (w 0x13c05e87bd0432 0x81c12e82611242 0x115c26445f78446 0x151428f85f70c02) (w 0x286c14f8261017a 0x13c3de892101be 0x1e4c103822304ba 0x13ec0018ca7009e)) (q (w 0x98449080bd0f7a 0x6443dd44c98446 0x1b141d0805500b6 0xd6c60a83c50e32) (w 0x1fdc40388170eda 0x147c264881d103e 0x86450d829f0a8a 0x97411182070f7a))) (q (q (w 0x37c05e804f04c2 0x13e308860f1242 0x10720c8c49f0ca5 0x8665e986010862) (w 0x20d2111cc950ff5 0x206214fccb70926 0x107641b88251b06 0x20cc40583cf0f4d)) (q (w 0xf3e4ad87e9104a 0x394a264c6310f19 0x28922a2c4b707ce 0x151427284e708e6) (w 0xa1c70f454595c6 0x43c1f485d70bef 0x2bd469343e98216 0x1b6e1e283a28d8b)))) (q (q (q (w 0x387a38bc33d1c11 0x2e1a3b6c27b0bb2 0x1de610e85d919b2 0x1c8a3ccc1ed0609) (w 0x29c46047bb849a 0x3b542888a048f7b 0x399429d8da70266 0x34402188db021a)) (q (w 0xc144b087e30012 0x2cc05c8cb91762 0x189c049827f0366 0x3a1c64f87e28f83) (w 0x24c0d980b90166 0x189c08387c10c4e 0x1eec3bf878119a6 0x1f0e6948c5c8f83))) (q (q (w 0x21c426681731275 0x2302266c081017a 0x1f04391887101be 0x321c21b88888f83) (w 0x1f043c144378bfe 0xc3b147c18366 0x34ec21b8d469007 0x9fc43880030102)) (q (w 0x354c46044378126 0x24ec3b1482d83da 0x1f043c347638082 0x20fe095877e8f83) (w 0x307a422c451190d 0x243243bc1110246 0x13dc3bc88770326 0xbfc68e86070c12)))))) (q (q (q (q (q (w 0x3c0a490c09304fe 0x248477f8d8d0492 0x24c13f8d1d05fe 0x3c0c05e84369243) (w 0x10de049827f0256 0x9fc21b8eff1761 0x176448544378126 0x10dc59b8de71b1a)) (q (w 0x1e1c49081e703c2 0xeca0f3c09304fe 0x2ec21c4c3b50712 0x24c09f8111032e) (w 0x10de049827f060a 0x434049827f1629 0xecc1db8db89243 0x369c0e1851f0a22))) (q (q (w 0x24ae0498bb11416 0xf8461683431c45 0x4cc490892b106a 0x1dfc0838437021a) (w 0x24741824437803e 0x2c52490c01f04fe 0x1c4490827f024e 0x3bfa21bc093086e)) (q (w 0x7e40f98bb1166e 0x24866f3827f060a 0xaa477f857f18a9 0x2484049492b8fd2) (w 0x24ac3a387589283 0xaa46f38207020e 0x24c13f8eff0c0e 0x188424c8c808eb3)))) (q (q (q (w 0x17fc2e487591aa2 0x2c543a182a90296 0x10dc4a08bb1060a 0x10de3bf809304fe) (w 0x1d66182813f1629 0x2ec41828bdf178d 0x181c6a6492b84fe 0x258606180f09283)) (q (w 0x3044729839310e6 0x11d44f680b105ae 0x65c3a1822508e6 0x2c543ac82a91dfe) (w 0x202c3f1827f1762 0x79c3bf8107086e 0x3b5410380930f82 0x8960f380931b0a))) (q (q (w 0x9fc11287591bcd 0x360a112c1e70126 0x126425988091d42 0x11bc5228813100e) (w 0x2b046ba850f1d46 0x44443382491b4e 0x2f7c495819711fa 0x8945d883051242)) (q (w 0x41c21b87e31016 0x24c13f81e70efe 0x2ec20f3c9310f82 0x28ac08842259cca) (w 0xc02112c27f044a 0x44421bc2791cca 0x22fc2738e5703ea 0x79c112892907be))))) (q (q (q (q (w 0x10dc55a8304844b 0x79c112809304fe 0x18241ea8caa844b 0xb542d180190c0e) (w 0x3c2c740819f0d82 0x2ad413f8b650222 0x2ec429d830485ab 0x167a16ac27f05aa)) (q (w 0x130449983950a22 0x444453886719f2 0x139c1a1801b123a 0x7d41ef88bf156e) (w 0x1d6616a80931252 0x157c09987b71599 0xecc1d6801b071a 0x1d6472d85a31152))) (q (q (w 0xb54049892907be 0x79c46581e7044a 0x18b440a401b8f0e 0x12444aa89ce844b) (w 0x15f450485470e76 0x252c2d188a90256 0x44413f83df1cb6 0x24a40f7827904fa)) (q (w 0x1e1c182827f0126 0x6e0f3801b03de 0x6a0f3c04f1bcd 0x269c049401b9d0e) (w 0x1dfa00dc01b0127 0x255468c42799aa6 0x117c26c427d8622 0x124622f84dc85ab)))) (q (q (q (w 0x16922afc04f04c5 0x74476847598a82 0x204e1878b7a8f6f 0x21c2433c3d91cc1) (w 0x18cc28648cb94f2 0x24ae31e89908a1b 0x3062499ca6b1949 0xb8c448494b82d2)) (q (w 0x255631d8de29123 0x37ba4b3c6311b8d 0x18dc0be498b8c76 0x18de252870a82fb) (w 0x3392385c63d1ad5 0x6cc45649918c76 0x275e16e8e82915b 0x2482502c62d154d))) (q (q (w 0x2bfc54349219d0e 0x28ae0d98ba8944b 0x1b824cdc3df1335 0x6cc46746e18616) (w 0x29e60d98e38919f 0x1d8a553c1b31c35 0x2046c847638076 0xbc61788f009567)) (q (w 0x3382539c63114e5 0xc341f9463d8c7a 0x2ad610e8ea287e7 0x2f7216ec2dd1129) (w 0x18bc39c48958c7e 0x185e31a86168e73 0x2bfe1f080710761 0xbde1728ca505ed))))))))) (q (q (q (q (q (q (q (q (w 0xa42422c0211089 0x17940be49339266 0x2d065ff8ca482fb 0x19fa5bdc6351879) (w 0x43c3dc467f85c6 0x2e1e3168e4a8f73 0x1d8a319c633154d 0x18ec64147638006)) (q (w 0xfce18783f2954f 0x2e7255ac5d91569 0xfa43a94b918a6a 0x11521f4cd1714b2) (w 0xad462545bf8b7e 0x2ea666084468ea7 0x1dea5e3c62d105d 0x26fc1814bd38c5a))) (q (q (w 0x33441814bd983c2 0x18b43f94bdd83ea 0x31c31687b09833 0xd40774c1f978e) (w 0x20ac459882681df 0x1dfa614c8170ede 0x365c28e41238246 0x1dde02d8776987b)) (q (w 0x1b2645986c90895 0x35944f68397141d 0x369c1a78d9f0dfe 0x4441248ac108e6) (w 0x2ec413f8305032e 0x342c6c68b150126 0x65c08884370492 0x24c5d8827f060a)))) (q (q (q (w 0x283e0d98e40872f 0x31063f7881f107a 0x6c22b8e410f1d 0x17fc2e08a9d0f12) (w 0x4fc5ae8de70296 0x1d0c237827f060a 0x312e4988093072e 0x1f9402d83170d91)) (q (w 0x312a364c7670fd6 0x2a7462086c90366 0x11bc6f385ff0b82 0x2d740a5877f08ae) (w 0x2f7c69b8743027e 0x6c7438305072e 0xe5e498809304fe 0x17063b8884f18d1))) (q (q (w 0x22f2364ce890bfd 0x357450747e58ade 0x52c3f488311032 0x19a43bf8b15020e) (w 0x9fc00d80d1060a 0x21c41cb89310126 0xa4c62a48bd817a 0x256c41a87e9104a)) (q (w 0x283e71b877c8527 0x1e225aec7051165 0x3a1c0494bdf93a6 0x4fc12489589883) (w 0xc685891d036a 0x10dc45e82d69897 0xc140cb8c4b1242 0x24c13f8e871762))))) (q (q (q (q (w 0x2484049443790e2 0x3b544a0884c917b 0x9fc00d83990386 0x22f441a809303ce) (w 0xe5c498877f020e 0x2d943038efe9243 0x22f4490884f109a 0xe643bf8107106a)) (q (w 0xe5c498827f0036 0x13ea0f3c09303ce 0x338c51b851d13fe 0x217c0f0890b166e) (w 0xe646f381e71a3a 0x21c4049827f0036 0x21a460041e7886e 0x17fc69683131d5a))) (q (q (w 0x1a0c366851f0746 0x21342e0805b0d02 0xe6442787710926 0x6c089809304fe) (w 0x41c3f481b3106a 0x10dc0f3812b0efe 0x36fa00dc3971262 0x124e049827f0c0e)) (q (w 0x17fc24982491761 0x1072249c09304fe 0x318c4ad8825018e 0x1e9c0d98ab5017a) (w 0x9fc438812705fa 0x24c408387e90036 0x79c21b812b0efe 0x9245608093072e)))) (q (q (q (w 0x124c2878bb111b6 0x9fc093801b05fa 0x107621b81e70126 0x31425685ad042d) (w 0x15fc6f88d690c3e 0x234c4e389010d76 0x1c6c0d44493856e 0x20cc0ae84930cf6)) (q (w 0xbf43d3841d0e8e 0x9343f481b30036 0x44c049827f0bca 0x1dfc0838835024e) (w 0x24c421b81e70256 0x2e4200dcc41072e 0x361404941079d02 0x44429d8bb0824f))) (q (q (w 0x49c00d81f503f6 0x73c3af401b8126 0x49e0e787708127 0x20c441b894d187d) (w 0x342430682fa83cf 0xbee00d878484ff 0x27f217ecc9709b5 0x1dfa1cbc131027e)) (q (w 0x5ac377441d9d16 0x10de73387ca82d7 0x1f6c400826d1095 0x143e136850c8927) (w 0x218229dc15d05b1 0x1274404468383ba 0x164c1e08eb48d77 0x31fc711471b8b2e)))))) (q (q (q (q (q (w 0x20de67c83e115fe 0x118c2328a5d1c91 0x279c23684e2909b 0x219c5f584e2909f) (w 0xf7c4098d891842 0x148c3f8485f8a6a 0x10d442a8bf090d3 0x20041e087f4917b)) (q (w 0x24861e087ee91b7 0xd8a3acc1eb0eb1 0x5cc032436386fa 0xdf63e2886080cb) (w 0x136426e83bd094d 0xa5c0188b629283 0xcec07549fd8532 0x26c409489e281d7))) (q (q (w 0xfc41f949e38642 0x358c4f483e107ce 0xd945c743f395c6 0x23bc09488e294bb) (w 0x4a61948abd085e 0x2ad629a88bd16ed 0x1a8e15f86a31385 0x32824dac2111369)) (q (w 0x1e02560c46f117e 0xc4b54ae38036 0x10f621e84ca966f 0x2a525b1c35b0741) (w 0x1fd254ac31709da 0x203a5b2c7a1055e 0x5745ca4b8f82ba 0x2ec645987929723)))) (q (q (q (w 0x154a5f5c1fb1b99 0xf146dd4bf18e22 0x210c3df883c987f 0x212640f88491056) (w 0x2206690888109d1 0x238c1d9803f147d 0xd4c6d94c418656 0x2e52625c8010ed2)) (q (w 0x2de262ac0c7055e 0xa0c6784c5d8b52 0x56c02e867e98d3 0x4f409b850698ff) (w 0x345c1c88a58826f 0xf6e18783da8a0f 0x26bc35482510d4d 0xac40ae86571396))) (q (q (w 0x1e3408087849907 0x13b43f54c878efa 0x33ac3ec4c958fda 0x32ae22f8878993f) (w 0x70444d8023166d 0x57444840238102 0x32de60884e6966f 0x1d5c2a887011cfd)) (q (w 0xc5c38283a50cfe 0xf841ef83529973 0x21cc7228b9499a3 0x338643d865299b3) (w 0x25ea60dc3711835 0x1274697497b8b96 0x33ae6c381be99cb 0x2162685c0191471))))) (q (q (q (q (w 0xd4c4ec48598a3e 0x253452b4d219002 0x1ea2694c8351066 0xd3c45f4d2d857a) (w 0x13922a1c5430a8e 0x151e7298e5117ea 0x1dd25fac43911dd 0x20c269bc7730f7e)) (q (w 0x124640d88410922 0x20d240dc7c51689 0x29e269cc7e916fa 0x644cb4d3b83ba) (w 0x1d7c1588dfc932f 0x1f043324d478f06 0x353600d8ca50732 0x328a03fc00300fd))) (q (q (w 0x11a03cc00300f2 0x299c1b4804d0f5e 0x1634319404780ce 0x2792026c4b10ca6) (w 0x228458f4067821a 0x16360e882e519a6 0x228628b814f1685 0x2796179858b0c3d)) (q (w 0x1ba426b8589170d 0x8c42e645898cae 0x1736358850c8463 0x1ffa358c56f15a5) (w 0x1c4a58fc77503ba 0x2b3c18883410b7e 0x2b545528311165e 0x16fe29a850716de)))) (q (q (q (w 0x1c4e62f801f18c9 0x310454d86891765 0x1a260978329075a 0x2b3e2a08bc10c09) (w 0x1dd2597ccbb1509 0x6225e0c80f00b6 0x7743af4c5f893a 0x32ee0108ca69947)) (q (w 0x1e1261ecd97187a 0x32ec6bb4d519ace 0x274449d4d538256 0x6cc05c800900ea) (w 0x1ed24e8cd510166 0x334c4e887c70c16 0x35dc05e8cba8f6b 0x1dfc3e083990256))) (q (q (w 0x27fc43847c799a6 0x1f1c27d8cd50256 0xb6c3c087b50b52 0x260465342db8f0a) (w 0x14740e0802102de 0x21c403a8c268f6b 0x1e3a3e3cd510bb6 0xd6c36b42db85b6)) (q (w 0x1f043ca8791080a 0x1f1c3e083170a92 0x34cc16d860f0c16 0x260c3c442db9aa2) (w 0x335416d85da8daf 0x6fc457813485b7 0x1400d81ed00de 0x1f1e00d80c08bb7))))))) (q (q (q (q (q (q (w 0x6c39148af9446 0x127432942db85b6 0x1ccc2ea49d18c62 0x2b9435f85ad0bab) (w 0x1c442b78c790aaa 0x29ec33286551652 0x1752399c1b30562 0x164a2eac1b30d7e)) (q (w 0x2b9439985ad1d52 0x1c444ab8c790aaa 0x10ac33286551652 0xe040d982b114f6) (w 0x2bb265dc56f0c66 0x9ac1c08cbb067a 0x255c3538a810b26 0x10ac33286b31652))) (q (q (w 0x18cc0d982b114f6 0x5143c443818ade 0x16ac1cf8447102a 0x16a436e86cd0aa2) (w 0x27c225840c8aa3 0x15442db8a5708fe 0xce419f85231082 0x1c4444b86dd0d7a)) (q (w 0xa4453889931652 0xac453d842b0b0e 0x1fcc2b786330366 0x13b459f440d8da6) (w 0x163c2068307167a 0x1afc3198b290e22 0x161c148856f0baa 0xc1e0ed81d70fe6)))) (q (q (q (w 0x2bdc1dd890d1029 0x8444e184fb060e 0x17543bf81530b52 0x70c0e887330d7e) (w 0xa4433286550702 0xac453d842b0b0e 0x211c2b786330366 0x82412b43078fe6)) (q (w 0x1994349830704ce 0x1fcc0d985870522 0xeee05d840e860f 0x10362728a4513d9) (w 0x1ad4207c2a915f1 0x6b47228cd90aa3 0x163e33288f90356 0xaa41328cd904b1))) (q (q (w 0x163c0e18303060a 0x30c22c7c6650d26 0x16ae088819f033a 0x38ec2598e4f13e9) (w 0x8fc2af822c8da7 0x2a3430081330152 0x197c075422d9d4a 0x225c5398e3705ea)) (q (w 0x34433447338956 0x2ca60d8896c95db 0x223e00f8019111d 0x60c014804902c5) (w 0x1b8c076829b0912 0x13a2014c65d11a6 0x42c1cd40498686 0x58e2ee843e81db))))) (q (q (q (q (w 0x36c20c1c47f073d 0x6421cdcd270a6a 0x1144b541918202 0x1146ac443f876a) (w 0xbd223fc3330c86 0x1afc5688a7b0472 0x197629a86608bbb 0x1986568826d05e9)) (q (w 0x15ac0cd859b12b9 0x66e50389e11482 0x296429a83a90a29 0x27a41e98bbc8b37) (w 0x4a44f88a3e9483 0x27a46b184e507ee 0x1cfc67a828a8253 0x6c1818a0b060a))) (q (q (w 0x28fe4668c1093e3 0x8746834b3f9d3a 0xb4210ec8d51a3a 0x3bc07d42d19d02) (w 0x2ef6063879e81df 0x21fa618c353113d 0x29fc3cb8cbb8b96 0x115c1b388e30f1e)) (q (w 0x1e1c3e0846f13d2 0xf24522875e99eb 0x174409c817f0212 0x2bdc2c985570472) (w 0x14842b7887f16f6 0x1c4432b871908ae 0x1f043c8862d0c56 0xe2c1aa846f0f2e)))) (q (q (q (w 0x279c3c9417f93d2 0x11b4237838d02fe 0x11a43c388ef13d2 0x21141d6417f8f1e) (w 0x11a43c388ef02fe 0x238c1c58b5682ff 0x1e1c23488ef02fe 0x13ac52b423993d2)) (q (w 0x1c4411c879317ae 0x1e443e0846f0c56 0x5fc47183550652 0x269c3c3846911de) (w 0x1b844cd417f88de 0x8e467a87928473 0x23bc0bf836711c6 0x11a44f4846f0f0e))) (q (q (w 0x172c357887e82ff 0x115c30387970f2a 0x213a11cc46f0f1e 0x1e4c50c86e10af6) (w 0x11a44f4846f0472 0x183c39787828473 0x172c31685ef0e6e 0x1e5c22b86070f2a)) (q (w 0x27a4409851f08de 0x10043338b5a86cf 0x172c0c688c70c8a 0x2b441808784875b) (w 0xeb45c384a10d7a 0x1cac13282a9046a 0x14ac09e86350eae 0x231c35c8230875b)))))) (q (q (q (q (q (w 0x188430f84a10aee 0x195c3a285cb075a 0x4f431a87570e56 0x1cdc2f78f1f0a56) (w 0x1e542e58a470cae 0x152c4f4837908ae 0x1e5c31a823909fa 0x181c1b3879308de)) (q (w 0x8e630787828463 0x1e2a118c6af0461 0x6cc3c1861105b6 0x147c51b851486cf) (w 0x18b432b87370bde 0x182c3ca84fb0b96 0xe64237879708ae 0xeb61b3817f0462))) (q (q (w 0x147c3c9856d082d 0x12342f78a7b0c3e 0x11bc3cb846908ae 0xd9c32b87450e6e) (w 0x2c21e4c2310f22 0x2c6405281c31416 0x2d1c27387930726 0x1e141f98ccf0ebe)) (q (w 0xaa415b82b10efa 0x5fc23489e90792 0x1e0c1b382310f22 0x18b423689f5075a) (w 0x2c12052c46f0f2e 0x220c31583130d96 0xf262c38635078a 0x1e5420bc2b71605)))) (q (q (q (w 0x126460886890efa 0x11a42368a1916ae 0x1e0c1b3846f0f2e 0x25c2246c0a5075a) (w 0x18b431583c90e22 0x2b4c3be83f30ebe 0x18b424687930ade 0x1e0c052878b06b6)) (q (w 0x11bc3cb846d075a 0xd9c0bf82310f22 0xeb64d0877e814b 0x29121e4c5cb14f5) (w 0xf143af8609025e 0x1e441cc89e915ee 0x1e5c290823102fe 0x1e4c052878f08de))) (q (q (w 0xd9c65d448d86ce 0x11bc3cb879308ae 0x2943c7848d0f2a 0xac42118620891b) (w 0x8441068663127a 0x17bc3a981370b66 0x1cdc3a287010e56 0x172c32b875715f6)) (q (w 0x1e54276862d148e 0x6cc3cb878f06f2 0x14560978b56826f 0x1e0c09b83990c12) (w 0x1e440bf80a5091a 0x115c23789e90462 0x13b41ad8bf0826f 0x1e543c5862b0ada))))) (q (q (q (q (w 0x182c308836713ce 0x1e5c31687910f1e 0x1dfc02d88f68cc7 0x6c3c081c303de) (w 0x5fc23686628d13 0x11a42468a19014a 0x2962378231026e 0x2d843af86890609)) (q (w 0x4dc45f8786826f 0x1e5c3c7862d014a 0x35b44b6413784ca 0x50e00d81ef0286) (w 0x50c3bf811b04b1 0x1cdc09b85f10a3e 0x1eec33286570d26 0x1e5c316801b0f02))) (q (q (w 0x2caa09bc91b0f1e 0x12d425b8b310c16 0x15b415e877d1822 0x29424c861d0c42) (w 0x195c3a284e50c5a 0x246c09b8785014a 0x183c1b387970c5a 0xadc51f877c826f)) (q (w 0x139405284990c42 0x18b405286570e8a 0x4dc3c181b30f2e 0x34642088b2e826f) (w 0x1cd20bfc9cf09c6 0xf7c4f38a8f0c0e 0x1e540bf8609025e 0x2943cb81370b96)))) (q (q (q (w 0x2f8c4f180088463 0xf7c1958231061a 0x1e540bf8609025e 0x1e5c05281370b96) (w 0x5fe05284e4826f 0x32845bc8609025d 0x4de09b80a502fe 0x4da118c75d180d)) (q (w 0x310209bc0a5117e 0x13a2195c3df0652 0x183c3c84469814a 0x198e3828b04891b) (w 0x1e4458182b70471 0x1df422a83130cc6 0x2d5c24c84b7085e 0xcac3c387970c5a))) (q (q (w 0x28641db80a5026e 0x8e616d879508d2 0x4dc11c8b7709c9 0x32b43c54239814a) (w 0x1e2a11cc4690472 0x1e1c3c886090cc6 0xc4c1b386070c5a 0x2b54208879708aa)) (q (w 0x11a41db8a190472 0x4de05281370656 0x260a11ccd0d1501 0x1e4411c81c3129e) (w 0x4dc3c980a50c1e 0x23dc3c74239998e 0x147c68044118f02 0x104471081131b72)))))))) (q (q (q (q (q (q (q (w 0x1dc05e8787078a 0x329466380fb00aa 0x1e1411c877f03a2 0x286c3af81370f26) (w 0x1e4a11cc98301be 0x104c4fa441196fa 0x1e441ad86b08827 0x1e4c39e86070f0e)) (q (w 0x1df43c58783026e 0x2e4416046639136 0x1dfc3c282af194a 0xabc5f787950cc6) (w 0x10c02080d10efa 0x1e0407d80c301c2 0x8e43c18785194a 0x1b6a021c0bd0006))) (q (q (w 0x1b2c28f81ad1d22 0x1e3c3158db911d2 0xf1405e878111ee 0x1d7c3c3877f0f8a) (w 0x154031807700ea 0x331c09b87930086 0x10e4c18785194a 0x8e615886cf0a19)) (q (w 0x33ba331c4ed1171 0x5fc24c856f170e 0x4dc3c9860f0f22 0x4ba344c797198e) (w 0xa0c41044138826 0x2a2c2098bfb14c6 0x2942748a1d0e86 0x13943448043026e)))) (q (q (q (w 0x104c2724689814a 0x298a358c0a50d5f 0x31c5f7438f871e 0x1df43c5862f056e) (w 0xe3c1f683f313ea 0x294358879502fe 0x1e0c021801b0f02 0x13a409b87930d12)) (q (w 0x2a2c272417f814a 0x4dc052817f08d2 0xf4c1f0812882ff 0x1e2a094c13707b2) (w 0x1df427289f5136a 0x1e04052830d1586 0x1a243c180430036 0x146a1e9c17f0f2e))) (q (q (w 0xd061a0834b1c52 0xf9c1a08a1d07ed 0x844332869307a6 0x1e0c66380a50f2a) (w 0x5fc3cb86350d12 0x4a4021801b0f02 0x4a435781370f26 0x16443be4129814a)) (q (w 0x23bc3c58c110462 0x139420988e107b2 0x331c05286650caa 0x1e5c31a86890f06) (w 0x4dc3c9812902fe 0x1e2c4da877c8463 0x1e041ec88e11822 0x1e5c34487830036))))) (q (q (q (q (w 0x1394118879502fe 0x26621a0c043014a 0x1e541088b2f07f6 0x8c43ab872b0f06) (w 0x18d400d87810d12 0x4a4663817f0f2e 0x10c05281370f26 0x4a605284e90682)) (q (w 0x2c0c5f784810cb1 0xa5a09bc5cb0422 0x19540bfcc4d1b9e 0x3772118c2110d26) (w 0x2ac41cf434183e2 0x3904226845d09aa 0x225c36e86cd062e 0x17c18c83a28697))) (q (q (w 0x11642688485149e 0xd2a1e9c45d09aa 0x1b3426a89d300be 0x60c26b4413912e) (w 0xd6c08e8ab08307 0x243c3338e79074a 0x60c1de83b909a6 0x18ac37288c50e06)) (q (w 0xff42028cd306d6 0x2c1a5411d862e 0x33c3c180090366 0x18fc576896301a6) (w 0xb9c3c682e5190e 0xdac366811c8017 0xb9431f800b0efe 0xeec3c4411d8f1a)))) (q (q (q (w 0xb94643811d0307 0x2c36b411d85ce 0x2e1728c8715da 0x1dfc66a84130305) (w 0x321c31f811d0016 0x2e173878d05ca 0xb9c17283bb190d 0x348c1768b94823b)) (q (w 0x32e02e815b0196 0x60e24d83b909ad 0x32e31f80cb0e49 0x2400f8ca91341) (w 0x258c03780d3019e 0x60c52d80cb0efe 0xc4c18a8319088a 0x10143ca84070c7e))) (q (q (w 0x134c01584888197 0xae1ae839f074a 0xee426a8b331c99 0xb020c1c39f077a) (w 0x32c015818306b6 0x1b3436e86e518da 0x199432b88970dd2 0x321c31f87810e46)) (q (w 0x1e3c173878d05ca 0x1e2420287950016 0xf4c224400b823a 0x26c36686dd0dca) (w 0x1e240348009112e 0x1a5c39183bb01f6 0x386431f89630efe 0xeec22487888057)))))) (q (q (q (q (q (w 0x225c52486dd09a2 0x30c34b87230c7e 0x321c34b800b0056 0x2e173878d05ca) (w 0xf5c1c48051068d 0xddc2458a7e8057 0x11f401583b506aa 0x33c3c480090042)) (q (w 0x38645cd83bb0186 0x1e1c03888970dca 0x1a5c391863f0016 0xb9c3c682e5190e) (w 0x1e2c06a8b9a8017 0xb9c1728c870016 0x31340d182968057 0x2a0418440518422))) (q (q (w 0x1dfc3918f1903a2 0xb9c34b802b12c6 0xb94643878d01aa 0x2c72065c00b0f16) (w 0x18243c78b7909f6 0x115c30687911972 0x3b0a08ec7870f12 0x182465f878f09f6)) (q (w 0x1e043bf87911972 0x47430681838f0e 0x1e243bf87230f02 0x291c53f8182823b) (w 0x4743cb8d311d1e 0x1e0431f80cb0f26 0xac3c489630e46 0x1a5c6858a3900aa)))) (q (q (q (w 0x321c3c680d505ce 0x2e005878b05ca 0x2a015c21115c9 0xb941738c870776) (w 0x118c46385e68017 0x291c2f884d509a2 0x1d1439b86e90b96 0x442065c6310cae)) (q (w 0x4761828a0b195e 0xc4c3c7860d18e1 0x96c1d181130236 0x225c10886930d9a) (w 0x184431887830cca 0x1dfc30483c30f2a 0x15403b86690f0e 0x2d451c80d50012))) (q (q (w 0x1e341dd875f1a16 0x1e1400d87230f02 0x318c4c141838016 0x60e3c681831ba6) (w 0x1dfa0d9c89b0efd 0x10f43c3882d1722 0xb063038791056e 0x1e54108855117dd)) (q (w 0x6c39187810582 0x3ec06180df0f06 0x127c318800900c6 0x2d405d878d0f16) (w 0x60c00587850efa 0x1e4c31d86528583 0x6c50642ed9dda 0x12fc10a84d88613))))) (q (q (q (q (w 0x12dc50c8e52842b 0x57431887e8862b 0x6404143198f22 0xd1e00d80fb18da) (w 0x29821a5c40514dd 0x10d423c834f869e 0x32921aec29109c2 0xc141e9c93117da)) (q (w 0x169c49943d7994a 0xf4c18182c51cd2 0x138465283d70bf6 0xd7463480a506ba) (w 0x21021aec0a5194a 0x1f7c40a82c91702 0xfc42ce8deb0c5a 0xa0c49983b707be))) (q (q (w 0x282c18081c309ce 0x329400d810f0586 0x7ec4b742c98342 0x32941488b170222) (w 0x24c477b8ca48523 0xd741648291050a 0xf4e65280a50f12 0xd741648bed1261)) (q (w 0xf4c18280a50f12 0x25bc18240a5994a 0x1e521aecca503f6 0x182c02d8bc70696) (w 0x12645e983b7180a 0x8941648b2d09d2 0x329458b81111682 0x1e441ae8e0f117e)))) (q (q (q (w 0xb260528ca5162e 0xc042ce8deb165d 0x6c0888b411416 0x32821a5cca5162e) (w 0x2864217834b1e2a 0x1e2427484e5119a 0x68465288bf0592 0x1e444d68931014a)) (q (w 0x329458b8e14814b 0x29418c8a311252 0x224442d8ec8814b 0x329411d8bec8593) (w 0xc6631687de8477 0x24c4652823b0601 0xd2e00d8a168477 0x32920e9c1d30f25))) (q (q (w 0x8ee11d835d8606 0x2ffa009c3e70025 0x171c2d482290b76 0x8ec11e8ca50036) (w 0x6c18c42299262 0x8a44d3423b994a 0x2a0c62642298992 0x1a7c474864f1122)) (q (w 0x329410882970d42 0x374427d423d8236 0xc6600d853517ce 0x6c145828d12dd) (w 0x27ac3e743d3994a 0x67c3cd87d30c6e 0x8f40888c170da6 0xf4c2e382850f22))))))) (q (q (q (q (w 0xaa426480a50036 0x1e0c11ec241194a 0x38ea1e9cca5060a 0x25bc5a043d79d3a) (w 0x32941e982c5060a 0x101e316884087a7 0x1a3c6528b411e2a 0x104e65282c50586)) (q (w 0x22fa21eca0b1949 0x2abc2d343d787ae 0x1ea42b683b7059e 0x16c31b89c516c6) (w 0x1c4421e83d7101a 0x209c14b86a10d96 0x1f5c41d86d30422 0x13ec5f387730fd6))) (q (q (w 0x329400d85c70b52 0xf4c20982a9014a 0xf4e4d381a10992 0xa46085829105ad) (w 0xf4c21e83f10b55 0x16ec14843d38992 0xf4c21e8ca5060a 0x210411e87f28523)) (q (w 0x3c5431683050b76 0x329414882c707a6 0xf7c1d8423d86ba 0x15440683550523) (w 0x1ea434e86370b86 0xc0415482cd0396 0x444141883b0fd6 0x70c36981f503f6)))) (q (w 0x13ec5f380a5047a 0x6c26485c70b52 0x33c41aec1a1194a 0x44414186d312f2) (w 0x13ec5f381f503f6 0x6c26485c70b52 0xf4e652823d0342 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2877773149089082458118),(5,15032918049),(9,8301989693058599493772),(10,126455515504777),(13,1581239),(14,8523413693231168536719),(17,70730646931628243549544618),(20,4649849668905177246855952763819621033412083729),(21,517949695235383338),(33,15101255872),(35,936862535705043083),(36,1013431426153570446),(37,72845455256518530608226440),(38,316946805790544180852021485600),(39,136901748514995),(40,6369444173129812637842476311650351),(44,12322888955985366491143),(48,25995004526041467670028294),(50,594282250333222840224126910603),(51,1080969475833340048),(53,6494042137350181625991),(54,1040445877024596103),(60,8486434621845811880075),(63,8634008573885799587975),(73,79169199677487),(76,936852637952909448),(80,916177787583101432530488442964),(82,128651517878315),(86,869294244422115472),(91,118209782038662),(95,14429905034),(100,1824007880823758854),(101,299616250293776991025193451553),(107,7121285483450149871763),(108,6899906541816393212043),(117,47189460052425859396275059923991371802),(118,8634125667475641458857),(119,6936786505969716838539),(121,73450914556265487358607560),(124,1013427026764472460),(130,174243515532930815350438074963846827999279),(131,9187564043223831085232),(132,222104838832168),(142,8633945523490546639020),(144,8855446057364291846193),(145,100616656707630),(147,8264789916149141086255),(148,1843415),(151,1094496220117393614),(155,316949224306261691514885726263),(157,33853797224871843798065196),(161,9150670556728565178543),(162,74962330121229603585056975),(163,8929061901823307538601),(166,136903694803081),(168,15637487750),(175,32340684347767820887670790),(176,264937001981570260300321669126),(177,75263749811297729922900116),(181,71032878224385271357874344),(186,102266259734699),(190,1035928528602734689),(191,52178486817342868605389232924977979442),(193,123160000913441),(196,114861530536284879497953360),(199,128452353101016640017219596),(200,38689205305889984162021405),(204,103371644061172647422779471),(205,599234011043888283474197823655),(210,3288653839),(211,8855473062466562695215),(217,8486322022506594091054),(227,4237634337858100592877346213997377552313024541),(229,8486484144393913065499),(233,131944684052497),(239,33851841631294956146851856),(243,4908922549543589146268020377108518),(254,1121528812259319953),(266,7139947969495936618815935855919136),(267,36272091640008663909163026),(268,9187568539678109270162),(269,828762948898177171),(270,8966203114338980913327),(272,932347938948300939),(273,1008911880117026877),(274,136353267327054),(275,869296994879168658),(276,1466497),(277,56826413423925238221193362),(278,5050919227134030513600115477119110),(280,1072109273214080734491128037431),(281,106114751733806),(283,11208376458),(284,7708108006276379245437733780807712),(285,16644055094),(286,1085496164868956207),(290,134702590951592),(291,990908476791406732),(295,4464639049123836264488),(297,594281949061138250982488539195),(314,106114684649640),(316,96767426256942),(318,8892344074404670046384),(319,8707921675161204768911),(324,136352328261814),(326,136351858475181),(328,1085491219147604110),(329,601711402906994923357153787983),(331,1414163272303001642),(332,1414163272303001626),(333,1414163272302936090),(334,4722884429266077171738),(335,1080987069696835665),(351,12765561280206010277917),(352,1008924524501147681),(356,284758551638698822890219233322),(360,75264524642091273853288628),(361,105565801365660),(362,106390195037559124419862560),(364,13355924648408021327914),(365,745535),(366,792354166447780901173491785760),(367,8966135550450710536373),(368,1058442681200779430),(371,123154966519841),(374,8855364950236311568416),(376,114856808354500720858873916),(378,4722659250934311747616),(379,11806208975238779502624),(381,1499200),(382,12987489682985545498656),(387,74962034730069013874352183),(388,9150666030585996492944),(394,1121528813467705501),(396,75264524655623513480536238),(399,72543814313632103021019278),(402,123708951306375),(403,132503030833198),(405,8892371098751481864399),(408,599232500292505204447992463560),(416,1085495067438080145),(417,995414828620832910),(418,1121514518809747640),(419,7896134311185476698256),(420,136905439715529),(421,136352395395252),(422,6494010598407284031622),(423,8892384607351407771849),(424,1085473625417834557),(425,1080969473349263407),(430,616566985978665125259646820399),(432,1058442131310518414),(433,55497418989722276008234279252146061382),(434,75264524637605818181296335),(435,63),(437,28724166703),(438,1058466322915647630),(442,130305953980587),(445,74962034905763282190729423),(446,594263812443374558039622778912),(447,74962256293718160435437736),(448,2596445569032944605642687047434288),(449,7707632597100673135379230344486984),(450,9150620989088540393569),(451,33853944816850376856010792),(452,113813212414094),(455,75264561576127762179670160),(459,72846414748439485005226118),(461,75264524642109967228846253),(463,1504246261309063238),(464,1504246261309063182),(465,1504246261309030414),(466,1504245711217672206),(467,1085496716705276043),(470,8633913987295756763182),(477,14429692049),(484,4464630041924447223868),(487,579423646275164647812227661871),(489,75264524655567432279515175),(493,9187564045424532250829),(494,116562259992721),(499,123709286916241),(500,5050921703014773378821449644900497),(502,123709555286161),(503,1085494517279613073),(505,123709487816849),(513,32038674276311596202786826),(515,136354877939814),(518,136904298954897),(519,12952510521),(520,1080899648656629792),(521,8892384589757207814246),(522,14757935755252007075892),(523,4464630030376555208733),(526,842268247806033966),(532,869290946491195534),(539,9150449853955188408377),(543,8634058125027579355278),(545,136902151110828),(547,1540279456911474758),(548,188022394642514),(549,188022394642502),(550,188022327492678),(563,4427619445341766123592),(573,123160135155913),(575,4746653365566915461945483857084550),(579,12765664863547799822362),(580,1558296054712582170),(582,1532010),(584,7140022268266373270872677690245152),(585,9150666030035837517881),(595,224306882388040),(600,35738087718944),(605,75264598474125007253766312),(606,123160135155868),(607,12987016787981636993041),(609,12987016787981838319633),(610,6774919088359350094986369808326673),(611,12987052816778052313120),(612,1835137),(613,12765628834750780792858),(614,129206509297839),(619,12987084341976316444752),(620,12987084341976316444704),(621,12987084341976316379168),(622,12987084341976047943712),(623,131949516365927),(643,1121528813870227632),(646,1441187618846343200),(647,11806461178467112640544),(650,8966203111042727993550),(662,8486430074260350001227),(665,7261399777570449922909246547361830),(667,936862535235256395),(669,109411734719758510718410799),(671,911196413097301898448935321647),(673,9150634525732053311656),(674,136904298438801),(675,136904298848413),(676,10469744731),(678,74962256266689967145156752),(687,1121499123901980838),(689,111225344855148633803726895),(700,33853944816841031007174696),(703,11585037196439035723823),(708,2596448045517707627304314246725694),(710,316949224232501746713751838752),(711,477883543078046462002375901198),(717,75264524642109966758838415),(720,132506721984685),(730,846820508149536170097108516951),(733,136905372475561),(734,1085495066498597032),(735,9187573055923462791344),(736,50182900531478451346508692682512392230),(737,409868251980709917),(739,1121528813466951794),(742,1589806406549569568),(746,2596445569335397615133311635980337),(749,1035934028912550033),(750,8295822474699692560857911909482528),(753,136902151151773),(756,7708226811946639649682388093968432),(757,8486466157489234174016),(762,106114617548957),(763,616567892931486949886678958248),(769,1121523865060548665),(779,931042135182631542382517485616),(786,1040432130646196270),(788,8486430115490425069607),(789,28455206974),(793,59379802447931),(795,3948013102774603825181),(796,544971292731113504),(798,792351447360743394244156686368),(800,213856219643910),(801,8486466158039661658246),(802,213308745809960),(803,222652312666118),(804,224851335921670),(805,224853617901608),(806,91277847263391892178780174),(807,3449143),(808,8043645186437167136801),(809,4722803382616404246560),(810,3547451),(811,27717009470),(812,4722888963653842223154),(813,3186971),(814,9187564044875917033643),(815,3514653),(816,1012673642226073566903116562464),(817,109412029935226482185691215),(818,28992077886),(819,3187043),(820,11745312907),(821,50180425800181940729301195231133532202),(822,13355929156955920621615),(823,8265105217604838694970),(824,579421832554398342737652990090),(825,32038452888361113923944458),(826,3350827),(827,3285347),(828,316932297315451575566866841614),(831,4722830383870988599310),(833,38689795484596856615600145),(834,32039633637626512138633243),(835,14020102016151365050397),(837,827014676889565655717609332750),(838,11806208975238779568160),(840,616566985867583820107105132576),(841,3547447),(842,10537255051),(843,12282208401),(844,3350841),(845,96721666492462715680194592),(846,32340979549718945017839630),(849,2332704912893258541233834354253850),(850,1711434386572542012),(851,1441187618846343216),(853,299616249481976136593360289821),(854,3088705),(857,3547457),(858,576494840922431538),(859,28110587807869520008265734),(860,222656742391880),(861,981897974974750798),(862,224306009833544),(863,1842034374364004401),(864,9187564044322335940742),(865,235851083300934),(866,9187573055923462873261),(867,136352328237113),(868,75264635363109005356892328),(869,3481935),(870,3514703),(872,3187027),(873,136905372737755),(874,3383639),(876,3449175),(877,12322933991431280402446),(878,3514711),(879,13577312604388663763017),(881,3416411),(882,3514715),(883,64685206127272410331078795),(885,1121528812863414441),(886,869293695874433181),(887,8486322025807343861928),(888,8855274904080005603375),(889,436899197540089888),(891,1824024375511933004),(892,74962256289190918019350625),(895,127005942538378),(896,3449191),(897,3481959),(901,11806425149669288181789),(902,1711499806977523772),(904,3481963),(905,8523413693780991590574),(906,38689205305888334693007386),(907,36271648864106050285371436),(909,7464521016092432781081596798967856),(910,8929061902373466005673),(911,103916332499115),(912,109412029908202684592807978),(915,3383667),(916,12282052742),(917,3449203),(919,27717009467),(920,36272091640008665385730100),(921,2596388609282367413284360492916762),(922,74962293200719307437867208),(924,15200986373594341408848),(925,614091105900292572028834799814),(926,1040449725315760270),(927,9150454357554816745628),(928,1414180314733232157),(929,136903694753961),(931,1080992568462647392),(932,36574286196933771651457086),(934,136902151102633),(936,120408805351558),(938,10335952942),(939,28186771518),(940,1121528812326477993),(941,316947410474810426097557692478),(945,7896138809287613046923),(950,9187573055923462529205),(955,8855085735304879267855),(956,9187573047676252905653),(972,106115221545105),(974,869293695404580910),(977,4722659247634904252433),(983,114363102224523),(985,128646820257835),(986,69823804938910490877542542),(987,72544183090809514660061227),(988,9187568552323835166893),(990,13892968595),(991,111829881547431942942285874),(992,639039),(993,41712885022081001477193798),(994,1080959577744744497),(995,117660697378950),(996,9731162139),(1000,9150593984536427307062),(1006,109411956121219791879364655),(1010,34156102444238196309229597),(1016,34759827421229969580310534),(1025,1035945575932190859),(1037,594263812443374558039622746144),(1041,15975362285431414972430),(1051,1013429776818602129),(1055,127005875298350),(1058,15436816583),(1060,7505090788874315469965556129333298),(1062,63140784258581791105491577297793654824),(1064,864786795631353905),(1065,100949475365906288218857546),(1066,14832836817),(1067,13872496542763753201720),(1068,1612416773058781282),(1070,9150621011627119288416),(1071,9187564045425673248975),(1072,4722659250934311682080),(1073,1058459725644292241),(1074,3449209),(1075,136904298848457),(1076,2332756910606923780718063517777926),(1077,8855419053355559501905),(1078,1121502422168215697),(1079,8855495627750747005067),(1080,1499274),(1081,576493741612089370),(1082,517290349550164463064450039035320150122540),(1083,70729023460508926341406892),(1084,4722803380417380991008),(1085,8855473062466563088465),(1086,38689869460746876463071270),(1088,1117024664621424808),(1090,1040432123062132782),(1091,136902150955153),(1092,977397681265098894),(1093,38689795660246588066226193),(1094,14020070494802197045277),(1095,129205167054983),(1096,11142297321521979711530),(1097,1085491219214639249),(1098,299615645240530842604924239904),(1099,28723642430),(1100,85766269542459),(1101,8486322025257252274310),(1102,102266795728959),(1103,11142315338119512449038),(1104,9150666051479267647654),(1105,8356652372349728709480075435048992),(1106,7637848342013284106256),(1107,1085494518890602715),(1108,136355079839911),(1109,1085481323408703627),(1110,96718788228419618752167965),(1111,117660697346182),(1112,72845455346614715364540572),(1113,100949475365900790123339790),(1114,13423141001),(1115,9187514482735060926480),(1116,13355951674954057736271),(1117,1044962122311065775),(1118,1085495068377948360),(1119,132506252411087),(1120,13892968602),(1121,96718788228420168709439520),(1122,3514721),(1124,106394327491054646451732512),(1125,12282191900),(1127,264946674421302480245042307086),(1128,129204093018158),(1129,3416379),(1130,1040432681274720431),(1131,10537361542),(1132,851282596235452572),(1133,8855365002463449587776),(1134,8043428983966091452445),(1135,3099395317540793450536),(1137,1040449725382910154),(1138,131957301846209),(1139,869293695941566632),(1140,3481903),(1141,8264798949191549976654),(1142,113809252540550),(1143,123709286916303),(1144,123158188392481),(1145,14698111110),(1146,792320314938127972792055300143),(1147,4722830383871055749134),(1148,3547439),(1149,75264524642109965081100456),(1150,8486331036855090684078),(1151,2892119),(1152,3416445),(1153,4427475312559356477480),(1154,1396217597028425783),(1155,13892796555),(1156,13893066891),(1157,106114953126063),(1158,113811266068650),(1159,213310893555784),(1160,8670983143871089336523),(1161,12550627462),(1162,864771402401169472),(1163,1085473625686343855),(1164,1794162),(1166,1035925232752582790),(1167,8117553800061904306330),(1168,8855274878243026100282),(1169,1085468127255666827),(1170,792356585258650822265140543520),(1171,1116978477548445757),(1173,11806425149670160719904),(1174,123708951339183),(1175,132504104575133),(1176,1966209),(1178,9150666047630171045977),(1179,123708951339206),(1180,1044962120432017583),(1181,1040432130981970062),(1182,36573880323514957748928556),(1183,8486484121853924925523),(1184,123323420685034151867965472),(1185,292768063861030941),(1186,8486340029205837258813),(1187,14698274955),(1188,1053928081825734717),(1189,132502896615563),(1190,8634112177563386011744),(1192,9150593984536695742522),(1193,8855139796093801996316),(1194,12987016787981905428497),(1195,3481969),(1196,7121253956603356496011),(1197,123159933321309),(1198,131957301846188),(1199,1080987070167130256),(1200,990878239617548315),(1202,117659959181455),(1203,1585320401255989280),(1204,8634058125027579388042),(1205,8634058125027579117706),(1206,1085496168627437740),(1207,8892384587557446713513),(1209,74962293200719305290121384),(1210,7084382987553988771984),(1211,113809252540554),(1212,8486484158686758821927),(1213,111830102944383027137437751),(1214,851282596570955932),(1215,4722911475605067776056),(1216,14429536390),(1217,1761418),(1218,14429937839),(1219,98967926169768),(1220,777497073916053748044731400239),(1221,12987016787981637378080),(1222,17833574512392270791196678),(1223,837748151007264784),(1224,15200626076826045120544),(1225,3416435),(1226,13892706350),(1227,13960339591),(1228,1666398390298755122),(1230,1121523863517593781),(1231,123709756735695),(1232,8633913992245169733770),(1233,136343804387383),(1234,14698340497),(1235,2031745),(1236,8892199940523017183388),(1237,114856808354500722469601358),(1239,4722645732437975711782),(1240,132505379938511),(1241,13208332681418425950255),(1243,96718529974000387191210001),(1244,7464540824947335925644485429248047),(1245,11745247375),(1246,1400971),(1247,103915594293390),(1248,8486322008206566809616),(1249,11585073225236054728730),(1250,109411771653779054783848495),(1251,3416427),(1252,1103514961828012178),(1253,4722848401019082522671),(1254,13892821131),(1255,1085491220020134095),(1256,436899197003218976),(1257,12322888959833724805134),(1258,8929264587446643253417),(1259,11142342363015744405542),(1260,1657386792460615728),(1261,11621863147636018077725),(1262,864776894657568827),(1263,1117016417009008840),(1264,114363102478511),(1266,63144820487804385572729747461491884088),(1270,136904298930380),(1271,7084387452663326171179),(1272,1116998822272557212),(1273,1121529363693240532),(1274,123709890977992),(1275,8634112159971199967296),(1276,136903694032953),(1277,9187577558973267247304),(1278,6368939076971017257972522568499240),(1279,129204361674891),(1280,38689611206323248063561770),(1281,6774938895399978805198602399047727),(1282,4464630029828141572125),(1283,113813011087535),(1284,1085491219147604166),(1285,12953493680),(1287,702614873552961568),(1288,17833685210871661313736710),(1289,123709555384531),(1290,69521389070625237620080840),(1292,132506252378321),(1293,10335953035),(1295,136354543091917),(1296,109416642166234889975349290),(1297,1204366),(1298,8486466158589753491595),(1299,8855473083357954695207),(1300,9150670557278186627245),(1301,436884901942657053),(1302,15101296841),(1303,100949475365906288218857486),(1305,126447528566823),(1306,117661905633414),(1307,14564311239),(1308,14698127502),(1309,101716906573991),(1310,792727003308638254),(1312,8670983143871089336518),(1313,96768432914478),(1315,544998782736515128),(1317,38689574245281106435366974),(1318,436899197137535038),(1320,11806208975238510936093),(1321,130307833176236),(1322,1085497268139204777),(1323,1630365194696540234),(1324,1121528813870252208),(1326,616566985831266862540575596744),(1327,132505110650929),(1328,1085496168627806416),(1330,1558298803491651610),(1331,114363102093451),(1332,32039412254177976394006534),(1333,136902151184556),(1334,1085494518957400233),(1336,27918336062),(1337,436897546527571997),(1338,1117025762320228430),(1339,576524531226345534),(1340,292766414593564689),(1341,522479686363103292),(1342,8633913996085943459883),(1343,1925234),(1344,508965587134169136),(1346,8486475169637500305608),(1347,8486466158589753508040),(1348,7600923328665922953231),(1350,8486331036855090659496),(1351,130307229155533),(1352,75264487744112722557165768),(1353,136901614297260),(1354,886401642377635721902182555727),(1355,8043645193034236928064),(1356,1121523315976634537),(1357,70730683838633239379574991),(1358,1121523315976364201),(1359,13208386729564038815782),(1360,8560329705974331457736),(1361,1040455772629491847),(1362,1121530463808970968),(1363,4169401058206027333664),(1364,8671005660219488985293),(1365,75264561576132708304060583),(1366,940939013525417476616874319901),(1369,579425459663930110099156189318),(1370,9187568552323835470024),(1371,15101239504),(1372,1085473625149415596),(1373,12013617286),(1374,1040450275608510671),(1375,1121528814205984976),(1376,75264524637605818315497672),(1378,990898033444233364),(1379,1163291),(1380,221199),(1381,4169446089253156413457),(1382,8634058125577939419334),(1383,1121528812863619241),(1384,224854490456104),(1386,9187573055923462799573),(1387,26297235985448724523532298),(1388,120956816359563),(1389,106114483200145),(1390,1504253408134668358),(1391,14631510227),(1392,4206335084793312657414),(1393,1581110),(1394,35738087735338),(1395,316947410622438421332469669935),(1396,11142617080943813640206),(1397,981886983818403975),(1398,11745337483),(1399,12282118282),(1400,9187564044875917402320),(1401,12482781245),(1402,9187573055923462873297),(1403,508965588744929342),(1404,12953550905),(1405,4722888963654916128830),(1406,4722659249284238802973),(1407,123708951314577),(1408,4888640139939974774716667598012592),(1409,544998783004950588),(1410,12322906976431257542726),(1411,9799082127),(1412,27506272508047443628711954),(1413,1666466560019808338),(1414,36271648864107700828045352),(1415,869298643475431581),(1416,4169455099202062680104),(1417,129206576603275),(1418,8855306451275415355536),(1420,4169446089253357748241),(1421,13577312603838975057999),(1422,75264524642109967228846280),(1423,8633940996796946661425),(1424,4464548965584470523936),(1425,4169401060405654708286),(1426,14020070494803673833564),(1427,118761684885575),(1428,72846414752939236207714471),(1430,132504104698001),(1434,508965588342104106),(1435,91277847448039477437923375),(1436,14161100934),(1437,222108463186019),(1438,1630361895557636173),(1439,1085491220086915229),(1440,103916399558785),(1441,9150666051479267508390),(1442,4722659250934043246624),(1443,132506252443860),(1444,11806461204855794393129),(1445,7708172342584394489531290641326106),(1446,1085495067505197165),(1447,1657453313316749360),(1448,7708107967586952826349834320986172),(1449,1657386792259428429),(1450,1657386792259280973),(1451,132506252443863),(1452,1085496168560730313),(1454,316946806011882599434980302862),(1455,14429601930),(1456,132504104665233),(1457,12322906976431257542670),(1458,7600923335263932358715),(1459,8117517738275576651916),(1460,8560329705972183711912),(1461,136905572950073),(1462,85771571175457),(1463,136903762043084),(1464,1585320400987529296),(1465,8560329705974532849870),(1466,1121529363693281496),(1467,9187568552323835470040),(1469,4464621029226359275576),(1470,508942495980576800),(1471,1441187618846277664),(1473,38689869460746876731506730),(1474,1612416766616059942),(1475,544998784078938174),(1476,134706416484541),(1477,7858853456289592868936),(1478,436899747295903776),(1479,8634004010904221769771),(1480,4722848401019082498074),(1481,1085496168560664777),(1482,576493741612023834),(1483,4746653366473757432139193024839814),(1484,195166803951656),(1485,13892796561),(1486,9187564043773251289260),(1487,616564870211051010642616639692),(1488,8486479672687237652682),(1489,103371422700298190545748056),(1490,1540294300586934359),(1491,9187568539678377894089),(1492,12618608822715979284559),(1493,13208413748962376736809),(1494,6368958884011645846577117779017768),(1495,113808983597131),(1496,100954160838895512349450254),(1497,121510599155912),(1498,114363102445614),(1499,4464621008333423632416),(1500,1085496168627699915),(1501,9187564043225576104141),(1502,7084252335878412132379),(1503,9187564044874642219212),(1504,8634004047191259602959),(1505,13624287371),(1506,13893157003),(1507,136354072633434),(1508,75264524642109967430238414),(1509,133606837706953),(1510,316947410253454002462005059616),(1511,1053939631262097546),(1512,13355924648406880313355),(1513,136349106577424),(1514,8486484121854260568154),(1515,9150666051479267909830),(1516,106114617548942),(1517,1121530463137489065),(1518,132505111371949),(1519,12323388868188455952398),(1520,1121528813870080169),(1522,508942496047685664),(1523,75264524655623515695136942),(1524,1072111691360620170398830813226),(1525,1085494517749522601),(1526,132504104632497),(1527,4722884429816101527578),(1529,1121528813870399686),(1530,1013429227197423765),(1531,119854485659731),(1532,134706416558269),(1533,9187568541327712329912),(1534,981886983817895994),(1535,106115557187752),(1536,134706416525492),(1537,1116998822675218600),(1538,1085491220087267537),(1540,103916399558813),(1541,15053052128636160344140),(1542,11806461178467313950752),(1543,1747432393037717551),(1544,123709890822301),(1545,1819489987075645487),(1546,13577312602188029632529),(1547,106115557032093),(1548,136351925149754),(1549,1058459725174530187),(1550,981904030141407378),(1551,9150566931049268863003),(1552,9187564045425740357849),(1553,1044962122311000233),(1554,916150591401302634678472015922),(1555,12550643854),(1556,6774919088359793276237139554197518),(1557,1117027412326662344),(1558,123709823770769),(1559,106115221594269),(1560,747788326361744865268194467854),(1561,1049465169229701254),(1562,1040437628540108969),(1563,66498447057536491931697290),(1564,11585037213481465929757),(1565,96218677100583),(1566,8929264580850915565734),(1567,111225898279994890541080593),(1569,106393515834324201404899360),(1570,15975159617400802197518),(1571,130304208887976),(1572,8633913992245169840270),(1573,911196411547415061556221181999),(1574,11437499272096421175334),(1575,50179614501320403205255507223513284614),(1576,7933036814229268684846),(1577,8523413684433464967302),(1578,4722776346173823598621),(1579,9150666050929376960608),(1580,67707557569739948162424879),(1581,1630427866859126826),(1582,1121528812863561843),(1583,940945658153245732847569559632),(1584,75264635363109004216041653),(1586,69823804979453883109982342),(1587,1085473625619234989),(1588,136902151200949),(1589,11806208973588639514641),(1590,14362787979),(1591,101167352037514),(1593,8486511180284925698087),(1594,1085496166949920910),(1595,1121528813870399654),(1596,1414162722278776874),(1597,1013431426690441373),(1598,127007553347719),(1599,38689426612764127604891659),(1600,1121520017039106255),(1601,316944991221088026903022272559),(1602,1049465171377447046),(1604,1117012564825276509),(1605,13651113095330943262770),(1606,1540350927046369350),(1607,12765583798204147130397),(1608,111225898279992691517685777),(1609,981890284097585215),(1610,8634112156672665083962),(1611,14630527069),(1612,79172421296209),(1613,1657386792527921232),(1614,9187446934790850674869),(1615,8634112154473641828406),(1616,69521536658088626178605256),(1617,79172421034033),(1618,1572993),(1619,8523413693231168536710),(1621,38690090776630969282052128),(1623,1053944579802652841),(1624,127008760971335),(1625,995415378779332754),(1626,8633913997743332073614),(1627,123709018407069),(1628,2596413379568870830008062401961998),(1630,604178819176509683061008597138),(1632,126449676312647),(1633,8264979100320718872634),(1634,1099002567986659442),(1635,1761343),(1636,8486335539904828006570),(1637,4206317070397085155368),(1638,1121529363625943209),(1640,8301976199303757439023),(1643,981884786002575423),(1644,38687840102699596475850778),(1645,119857237205085),(1646,9150512881256066981969),(1647,132504104607790),(1648,4868347800820524508703808320684064),(1649,1121515066753458342),(1650,4464548965035184619582),(1651,101716906614955),(1652,6936818044912748806298),(1653,74962293209700666021634190),(1654,106390194929469433955590176),(1655,1532018),(1657,121510666248348),(1659,869298093920968847),(1660,123709689503900),(1661,136902151110825),(1662,15100256345),(1663,1040455770549117063),(1665,11812593799),(1666,4169446099150103363632),(1668,1062978720112394410),(1669,14698127495),(1671,1008923428546789520),(1672,12987016787981905813536),(1673,13577348635934797389872),(1674,9187564043223428407462),(1675,1121528814205984944),(1677,100949106403997718168084494),(1679,1103505618395398300),(1680,911196411547415061556288290863),(1682,1013423729169260689),(1683,1121528813870252205),(1684,896341132625904374340834295882),(1685,9187564045425672847533),(1686,1035913683047817277),(1687,4464548965584940433470),(1688,136354474958935),(1689,1499222),(1690,188029843734615),(1691,7505070978808051422927532427984912),(1692,72543814155945083973001248),(1693,508942495980429329),(1694,1080981022584717456),(1695,7505090787060779112545627602010162),(1696,114363102257227),(1697,7859263338288086687922),(1698,136354475982937),(1699,56220363850869975567163424),(1700,75264635318065312367788238),(1701,96768768655499),(1702,28992725175),(1703,4464621023177971605563),(1704,12886392895),(1705,8523413693231168676015),(1706,123709554925713),(1707,128104850071694),(1708,8634058125027780444298),(1709,1121528814071316649),(1711,4722848400468722704410),(1712,1013430877001801935),(1713,123709488234700),(1716,1711429987989159996),(1719,7600761199081552486428),(1720,103371201321342812893675584),(1721,990912328102002771),(1723,1040455772025577647),(1724,1116992770998689846),(1725,136904298856652),(1726,108202698242195238399959087),(1727,9187564043226247192749),(1728,599232499111769452597506064552),(1729,38689869393186286123597850),(1733,828762948562706598),(1735,4746653365566915461945481910894726),(1737,70730646913613845308473515),(1738,96768433111086),(1739,16242204843),(1740,8855274888140710928435),(1741,93469629595694),(1742,1414190210337841178),(1744,132506252345520),(1745,828762948495360138),(1746,1044962122311065646),(1748,8633913992245169766538),(1749,132503232192558),(1750,12618090917005437362255),(1751,8671005660219421343883),(1752,8560329705974331482318),(1754,136903225057464),(1755,13577312603837364183087),(1756,4722875446807511941168),(1758,38689795484596856347287584),(1759,1121529363692978356),(1760,96718788228417418722279441),(1761,8671010152272834715817),(1762,1396179110363332663),(1764,136904298914000),(1765,8265123242997524987979),(1768,1121529913448865973),(1769,85771571437601),(1770,4722848421910810181674),(1771,70729023428980979902038154),(1772,1630414672786972714),(1773,9150620988537844391975),(1774,1085495067438088337),(1775,12987016787981838704672),(1776,106115489988665),(1778,11437260581316103290899),(1780,8634112112688173015079),(1781,8560329684531908362414),(1782,96722699510146236577939504),(1785,106115489980561),(1786,132502896590993),(1787,106115422855313),(1788,1040445325121503367),(1789,13577312603838505033745),(1791,297140974715081595626671513649),(1792,6126025544605040431963892701560870),(1793,98967926202513),(1794,114363102445713),(1795,6863017558368784269427),(1796,36271648864101102483046444),(1797,74962256293718159898493070),(1798,1842038771873669164),(1800,113812004118673),(1801,1914089222441812010),(1803,932341891634380939),(1804,10537279627),(1806,995409880751382726),(1807,1121530463808970936),(1809,123709555335313),(1810,6125881982250684735367682497757198),(1811,1837521980254511180),(1813,316944992623171196288982704190),(1814,117659959255174),(1815,3579087224650907090984),(1816,1121529912375124149),(1817,106115490021547),(1818,123709555376273),(1821,136905372737756),(1822,8043744288724418265243),(1823,132506252337328),(1824,4722830402015615115326),(1825,1121520017106231513),(1827,508942495980453905),(1833,136904298856605),(1834,132506252443793),(1836,123709823778905),(1837,1085495068646301872),(1838,29319882544347378251866159),(1839,8929264565456276480169),(1841,1053928081825964123),(1845,74960522106096258303525032),(1846,94012606734386),(1847,1117012562409168989),(1848,127558852329543),(1849,100615851221126),(1850,96768164479022),(1851,8486322025807008301102),(1853,932341341543014539),(1854,927827290380312637),(1855,108202661326189092844003375),(1856,1121528813870096557),(1862,136351656190009),(1865,73753367367590581383118937),(1866,70126220951324129169359015),(1867,29319735037954830299922472),(1868,9150404794861318774800),(1869,981863890114289680),(1871,1085497259615461425),(1872,8043708243427744768027),(1874,1121528813870317752),(1875,3579087224651779645480),(1881,113643491624268673533354039),(1882,1080992567254687822),(1884,111829881506892948957519927),(1886,2271889873847501996386049052737575),(1887,1053962166686457949),(1892,108203104088588605979025455),(1893,6774785364839402055363476773617711),(1894,9150639005135377129515),(1895,777501306706093033125370069039),(1896,8855491099955487432747),(1898,1080963428250927248),(1900,79171347423311),(1902,79170139185167),(1904,1116978477548707933),(1905,927827291655610446),(1906,8043618171439761440906),(1909,136902151053457),(1912,100615851303058),(1914,1085473625149341853),(1927,66497856833785376934101131),(1928,8265123232005697019962),(1930,1085496168560468137),(1941,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c1aa80550521 0x31c31b85c30d3a 0xb0c16687cb0f36 0xa0c4bc83010552) (w 0x46c3ec8bed0da6 0x29411e81c307a6 0x171c2d484fb17ce 0x684652801b0992)) (q (w 0xc4c50487ce8523 0x142c3e9835506b6 0x1f5c64f86d30ab2 0x171c652801b0fb2) (w 0xf5e141899c87a7 0xb2428f8111194a 0x104c18042c98b8e 0xa0c369882706ba))) (q (q (w 0xf4c3c882c90222 0x19ec33e89c70e02 0x13ec5f382910352 0x6c31385c70b52) (w 0x70c0fa81fb0342 0x294652823d0992 0x2f3c0018c528353 0x30c1d282a70626)) (q (w 0x329400d84cb06b6 0xa0e316884683eb 0x1a0437186cd03e9 0x89402d81ab0cf6) (w 0x139c4ef84990e26 0x189c5ac8deb0b3a 0xc041418bd30036 0x132405281ff0386)))) (q (q (q (w 0x18445e3860b09f6 0x329411e81fb1682 0x7d60d482290342 0x89418983df0e75) (w 0x271c38082d90a16 0x2244276867b0cfa 0x2f1c0fa84070236 0x29430586110f2a)) (q (w 0x8ec11e81c30992 0x139a0fac1a90506 0x8a61ef854314c2 0xc5c3ca85150f11) (w 0xd6c16c83a509da 0xedc5ef429188fa 0x13a2164c4e716ae 0xb2460289f5069e))) (q (q (w 0x89402d8291178e 0x1a044e386cd0452 0x7ec20388910cf6 0x8ec05284c90386) (w 0x329411e81ff17a6 0x132a114c1a90506 0x27d46088bc7183e 0xedc273423b8932)) (q (w 0x13ec5b44291919e 0x2f1c273859d0c12 0x19ec371823b0522 0x6c313805b0356) (w 0x2940e181fb0342 0x329411e81ff17a6 0x6a40fa8c190506 0x296264822916b2))))) (q (q (q (q (w 0xc444fa8a9b143d 0x8941ef8ab709ce 0x6a41148b59014a 0x284414b40a58992) (w 0x7d674a85168353 0x3b92052c0a51261 0xadc35142259446 0xc543c1877d018e)) (q (w 0x1e0471d860f0932 0x1e24369878b080a 0x171c652801b0252 0x13244d38931014a) (w 0x11bc5d28788814b 0x3a04377422988ae 0xc1418185bb14d6 0x2943bf801b03de))) (q (q (w 0x8ee49889a7194a 0xc14181819314d5 0x32940f7823b134e 0x29649880a50efe) (w 0x154c525861515f5 0xd6c16d862b0e22 0xf24400423b814a 0x349c25d423d8ffe)) (q (w 0x165c177897e8507 0x195c38c852b077e 0x2c442f44291814a 0x294179827104e6) (w 0x1dfa164c6bd0d7e 0x2c3c2435d8eb2 0x1fba1e9c4cf077f 0x101e3f687e31a0a)))) (q (q (q (w 0x23d2129c2530fc1 0x29444b4413814a 0x11160528db8887b 0x29420285cb15f5) (w 0x128c2ba8a7688d3 0x2c241d0447d814a 0x84413389fc890b 0x794170448b8272)) (q (w 0x270402d862885c3 0x12ee3bb88108937 0x13263c381f31db9 0x1e52268cb850c09) (w 0x13d43ca44d58bb2 0x13d62d485de89c3 0x13ea28ac5a90bc1 0x17143ca44fb8b52))) (q (q (w 0x15462dc87948a57 0xbca17cc0a505f1 0x29426e42f3814a 0x136605284d889bb) (w 0x17ba2a9c0a50be5 0x2942f84591814a 0x106e2d4841a8b4f 0x165220fc5a9083d)) (q (w 0x29430e4595814a 0x16e605286228b57 0x187a2c9c0a50b25 0x29426d45c3814a) (w 0x135e05284d689b7 0x184a2e2c0a50c41 0x175c3ca45c78b52 0x165e05285968baf)))))) (q (q (q (q (q (w 0x13e22ecc0a51185 0x16a44f944f98b52 0x178605286b48bbf 0x195a2f3cad50f29) (w 0x29433245ef814a 0x17ce05287568be3 0x18aa303c0a514e1 0x2945564609814a)) (q (w 0x184e2d48b768c17 0x1d6a1a4c5a90691 0x294397461d814a 0x18862d48ba68c3f) (w 0x2f32311cbcb0f29 0x16a45fd4627814a 0x18b605286788c57 0x2e22317c0a510f1))) (q (q (w 0x16a45ba46318b52 0x18de2d48bf88c6b 0x2aaa31dc0a510f9 0x29457d463f8b52) (w 0x19960528c908caf 0x2bf2082c0a50209 0x3cc3ca4679814a 0x194e052865281e7)) (q (w 0x333233dc5a91b2d 0x294439467d8b52 0x1a262d48c008d03 0x272a347c0a51695) (w 0x294430469d814a 0x1a860528b828d3f 0x23da351c0a5135d 0x2941c146af814a)))) (q (q (q (w 0x1ac605287148707 0x370235ac0a51729 0x29457346bf814a 0x1b5e05288c88d9f) (w 0x71a370c0a517dd 0x16a40a241c7814a 0x1bbe2d48d80828b 0x310a382c0a51115)) (q (w 0x16a46124713814a 0x1c8e052897e8e2b 0x397a343c0a50d0d 0x16a438e47258b52) (w 0x1cbe05287a28e3b 0xe1237cc0a50df1 0x16a44ea4385814a 0xb7e16f87948e77))) (q (q (w 0x19fa097c12f0f29 0x294492467f814a 0x1d5e2d48a748ea7 0x33b23acc5a90f71) (w 0x2946c1475b814a 0x51e2d481468ebb 0xcc23bbc0a51689 0x38c43ca43318b52)) (q (w 0x1ee62d489c88f47 0x22b214ec0a50539 0x29472047bb814a 0x20866e887949027) (w 0x2802416c0a51ba9 0x294715484f814a 0xb5605282d490b7 0x1e5217ec0a505f9))))) (q (q (q (q (w 0xfa43ca476d8eda 0x21862d48dbe87d3 0x34fa10cc5a90431 0x1b143ca48738b52) (w 0x2942d481e68d8b 0xa4e149879483cf 0x2d7232cc0a50cb1 0x29416e4879814a)) (q (w 0x1de63bc879485bb 0xdf2424c5a91091 0x29462a437d814a 0x1a0e052868290fb) (w 0x30fa17ac0a505e9 0x2946af487f814a 0x222e05289409107 0x31fa38dc0a50e35))) (q (q (w 0x2946a34897814a 0x230e2d48ab4915b 0x3362463c0a51721 0x29467048c9814a) (w 0x12460528490919b 0x206a467c0a51b79 0x2942c4481b814a 0x136052804c8b13)) (q (w 0xe02470c0a51971 0x2942c64381814a 0x23d605289e48b1b 0x8b247bcaf50f29) (w 0x2942c7422d8b52 0x16fe2df87948b1f 0x175248dc0a51905 0x29439945d5814a)))) (q (q (q (w 0x24962d48c3c8e67 0x17720c8c0a50321 0x29433045dd814a 0x66e2d4819a8cc3) (w 0x32aa10ec21d0f29 0x2942f44929814a 0x8e605282388bd3 0x4da1c7c5a9071d)) (q (w 0x29410a4137814a 0x8561418794814b 0x1fea141c85115d1 0x41c48b45a99a72) (w 0x182c149410783de 0x1b8c46987e901ce 0x209416d86071202 0xa4e16d8c9281cf))) (q (q (w 0x1f4a3cac10b12dd 0x372c694485185b6 0x24c62f78744922f 0x1cda499c5cb0b4d) (w 0x1a3c14d49418bde 0x1a3e06384a5056e 0x226a4a7c9db0e81 0x226e001807502e6)) (q (w 0x24924b1ce8d0eed 0x13b470949258256 0x2034407896f8c12 0x2f542aa49718f82) (w 0x25fe3048711109e 0x335a4cdc5610b8d 0x26764c280bd05b6 0x269e412845f105d))))))) (q (q (q (q (q (q (w 0x115c28f8a8f0bbe 0x1b6438081990a0a 0xc5c27685550e1e 0x25fc16d8817104e) (w 0x160c4ce830f0ada 0x54c2b6897f1336 0x25b20ccc1950ac2 0x6c0f78d4b1866)) (q (w 0x16b42e142db8006 0xb6c3fe8ae50562 0x1c442aa84ed192a 0x331c2f786090e8a) (w 0x10424b830f0836 0x294c2c18581000e 0x664308817b02ee 0x6542b081530ada))) (q (q (w 0x54c2b0897106ea 0xcc454241998ada 0x15840cc879085b7 0x125c187841a8333) (w 0x6542b08a530b06 0xdfa2d6c041000e 0x1144623859919c6 0x22ec6bb873b037e)) (q (w 0x5dc01e84fb0256 0x2492228c561032a 0x9941a840bf817e 0x22ee2b087908e1f) (w 0x6c663b81b10cb9 0xae3f9802b0fbd 0x170a32ec9410b4d 0x10dc15885ef0e8a)))) (q (q (q (w 0x145a172c89d05ca 0xb9432e44379652 0xae44e802b0b96 0xa5c13283511009) (w 0xb961088c4d1332 0xd462d3870f0b85 0xb946bc87df0f9a 0x1954432872b0e8a)) (q (w 0x17c42f985ef0d26 0x21943a2835085cb 0x1f842f985ef0b96 0xac1b382e50fe6) (w 0x147c2cc8d4b0226 0x11441fd81b1086e 0x294c2c085ad092e 0xdd40a9856d0b8e))) (q (q (w 0x5dc020819909f6 0x16e2015c561032a 0x1d143c28b87124e 0x32f20bbc95b0bde) (w 0xc0c07a84f50512 0x145c29c8599188e 0x66427d8be7072e 0xe402080070006)) (q (w 0x294c0b782a50546 0xac2c08583061e 0x2f4172c1950ac2 0xd4458e847886a3) (w 0xc2c2c0819909f6 0x160c1c884e3061e 0xd462b0819514a6 0xdd627d825f194d))))) (q (q (q (q (w 0x92c1ba899d02ed 0x6c308856d09ea 0x9ec51b822c82ef 0x5da116ca6d17e6) (w 0xa941518351015e 0x311c1168007061e 0x16042c182e514da 0xc015816f032a)) (q (w 0x3d42b084fb0332 0xe401582a314a6 0xae2b081950082 0xa9414480a30495) (w 0x6c418784f50546 0x166467f8009017e 0x5e421b8539188e 0x160c2c0819909f6))) (q (q (w 0x6542b0802b02f6 0x2054427882e815f 0x9942f988651266 0x54c2b680af05fe) (w 0x147c0d886111176 0x13ec0bc84370b32 0x5ec15185810332 0xd9c0ca85610056)) (q (w 0x6544de817a8057 0xae2b0802b19de 0x2be3b684f70ef1 0x1ebc1d8808102f1) (w 0x15842c183d5071a 0x1faa05fc02b032a 0x160207ac7ed0c76 0x2fe2b08195017e)))) (q (q (q (w 0xd4a0b7c89f0f21 0x2a7a0bbc1c30606 0x1c5c2c941958a42 0x52c07641998b2a) (w 0x1fac76487ca81db 0x3b243e6422d8fda 0x1fa47888b8c8547 0xb9624f877c854b)) (q (w 0xa8e3fe82a30ffd 0x1fbc3f48aa70fc5 0xd4610885e085ff 0x105a1bac2111105) (w 0xe4c12343918956 0x1b642f943978622 0x1642228cba5086f 0x1bc0df44ab8b12))) (q (q (w 0x13920f4c12503d2 0xf646b145399ac2 0xf6629c8c110972 0x1aa225ccc7b09c9) (w 0x16c35745398bde 0x160602a86ae8ac3 0x42c68b81e511f5 0x162620286588b07)) (q (w 0xa963f9866f0549 0x14ca2ccc1691c2d 0x70c68b45ad8392 0x1c3e5de87f88cbb) (w 0x1c5e3d880c7105d 0x29a23b6c8c509b5 0x102c0af405780ae 0x102e045889e82bf)))))) (q (q (q (q (q (w 0x195a427cdd30f19 0x9521ffc3ff0856 0xa7417581531876 0x234c2f9864f1386) (w 0x1e9a44ec2110c0e 0x2142073c80b01ce 0x11443c542e385c6 0x5fe108817e90a3)) (q (w 0xbf20b8c17109f5 0x1db439648bb876e 0x1db628f86648e5b 0x249603d812d0381) (w 0x2a92493c1cf14f1 0x7ac0f28ea5048a 0x916495879283cb 0x22499ce6f1071))) (q (q (w 0x2046534941924a 0x9b434649719c16 0xc4c21b8c8c92ff 0x31b4004443792d2) (w 0x4ac11088709337 0x1f0430884368443 0x1e24003860f0732 0x37e40b88aa2886f)) (q (w 0x5c611084371336 0x13ec489812d0f69 0x223c489422181f6 0x8860b880fb0442) (w 0x3c5221bc1ef0605 0x10de21b8bff1b86 0x370c09284fb12e1 0x10dc088807b0cfa)))) (q (q (q (w 0x13ea161c2210586 0x6d418144378c1e 0xb0c03d8437194e 0x329a0dac1710442) (w 0xb0e03d8171086e 0x26ea3dac53905e5 0x1ec48982a7043e 0x115c428488f836e)) (q (w 0x184414987890c02 0x2c0a124c2410492 0x25c63fc879f094a 0xa4c3c585491605) (w 0x302430882490f2e 0x4ac088888f0552 0x9260da82c3024a 0x36c06f82a11281))) (q (q (w 0x8f4402429381f6 0x169c12c87de8543 0x147c2f988650c9e 0x172427a830d1542) (w 0x87c05182890496 0x13ec6a886c70012 0x31b409681130c1e 0x18446588c8c825b)) (q (w 0x35443c485f30db2 0x4b6096860f09f6 0x4b40888d571845 0x5c4149860f09f6) (w 0x1472096c1b50492 0x6d665381718042 0x87e58e8bc918b9 0x8863bf82490441))))) (q (q (q (q (w 0x121a124caf313b9 0x186432c424b894a 0x84420286e10eba 0xa4e4988d688513) (w 0x5fa0b2c18502c9 0x107a0bfc2650552 0x1f82161ccef0c22 0x10f2243c7ef119e)) (q (w 0x1f1417b44f58d86 0x92457987e08d87 0x1dc474d84da8493 0x223e2298bc48f8b) (w 0x24c6477842d1425 0x113e498844f09d1 0x24c422789971469 0x138c2478cb2889f))) (q (q (w 0x123e22780bd0156 0x10b420dc41b1231 0x2f4055848f183a 0x183420f444f889e) (w 0x4ac6c9448f94fe 0x113a4a0c1bf0b32 0x2504486444f9262 0x106c20c490d8102)) (q (w 0x243b180fa8837 0x2f405c80ab0102 0x20043f287e08ec7 0x9143cf87fb0ffe) (w 0x1f043bf82490a72 0x2f416183b70732 0x113c70c83bf0156 0x29fa122c7630036)))) (q (q (q (w 0x123c1224539883e 0x106a122c0ab017a 0x113c055824512be 0x111a122c871017a) (w 0x2a42223c4dd11fe 0x2ac56f8419061a 0xecc18984f48833 0xe643e08d3307f6)) (q (w 0x916438824500ee 0x2141cc87c11159 0x1d7a247c2c30206 0x299c07d476387c6) (w 0x21c403b82450ec6 0xe1420f87788ec7 0xed449c836f09ee 0xccc7498446870b))) (q (q (w 0xedc2ce83850626 0xc3421684310dce 0x252c48681110836 0x123c3bf84cd1246) (w 0x2e422783fb0206 0xb0c03b82451a66 0x1d8c05580bd10e2 0x113c3c6801b0f0a)) (q (w 0x1e6c24f8954848b 0x1f543ed87650fa6 0xc3610889988587 0xddc05580bb0a71) (w 0x2ac24a80fa8157 0x1f401083b50712 0x223c63640ab9672 0x3312055c0ab048a)))))))) (q (q (q (q (q (q (q (w 0x33a2122ca7f09ee 0x15ec52a43858036 0x106e0a781fb0f2a 0x311220fc7130f19) (w 0x10c635185f10936 0x22171c2e310a1 0x30445a34447815a 0x231a227c30f0616)) (q (w 0x472247c2a90186 0xaa42f44495925e 0x99418283010386 0x14e63ca89728937) (w 0xbd434f842b1bfd 0xe8a2bdca7b0526 0x17d408e4485890a 0x1d8e0558abc8dcf))) (q (q (w 0x1e6e5dd877996de 0x29aa3e0c2b112fd 0x41e0f781071a56 0x6fa201c1810805) (w 0x115c11c41eb83d6 0x214648888e28fcb 0x178422885c916d5 0x10dc67746598cb2)) (q (w 0x49609281ea886f 0x12aa035c1e300d5 0x1e04065826f109a 0x2c0c5c3801b0566) (w 0x1e2c3c983bf0b96 0x17bc39b87450f06 0x5aa065c797099e 0x32643c9416b8216)))) (q (q (q (w 0x78e2f786e905fa 0x1f6c42587c10fdd 0x17432041eb9002 0xedc29b405d80be) (w 0x141419b85908957 0x26143bf43378a4e 0xd9c76c8a0e8a4f 0x10f61b3843c8a6f)) (q (w 0x2cea2f8c3670be1 0x381a3e0ceb90192 0xca45eb421b8436 0x1a3409c8bac909b) (w 0xd9c35986550bb2 0x14be384852e911f 0x6b2384c405129d 0xd9c0d541ad86ce))) (q (q (w 0x6be1b381ae8357 0xbda17cc36705f1 0xd9c17942f786ce 0x95e1b3825685e7) (w 0x1a3212cc36704b1 0xd9c451468d86ce 0x9561b382549147 0x250a12dc36704b5)) (q (w 0xd9c5c648ad86ce 0x24361b38a4c91ff 0x291a488c36714a1 0xd9c379493186ce) (w 0x17861b385e08de7 0x1d222f7c3670bdd 0xd9c355474986ce 0x24e61b38b228d57))))) (q (q (q (q (w 0x181a2f9c3670be5 0xd9c304460786ce 0x25061b38b508c13 0x303230ec3670c39) (w 0xd9c317494386ce 0x253e1b38af68c5f 0x195a31dc3670c75 0xd9c329465786ce)) (q (w 0x26761b38e008ca7 0x2c0a4d6c367189d 0xd9c58c49af86ce 0x26ee1b38b20936b) (w 0x1a7a4dec3671501 0xd9c350469f86ce 0x1a8e1b386a28d43 0x2dea358c3670d61))) (q (q (w 0xd9c38249c386ce 0x1c8e1b387228e0b 0x2a9a4e4c36714e5 0xd9c44a49cb86ce) (w 0x1d4e1b38752912b 0x19aa3aec3670eb9 0xd9c31e466b86ce 0x27561b38d2e8c7b)) (q (w 0x38923bbc3670eed 0xd9c5c349db86ce 0x204e1b3881293bb 0x20b24f1c36714f5) (w 0xd9c42d482d86ce 0x17061b385c090b7 0x79a4f2c367141d 0xd9c43c41e786ce)))) (q (q (q (w 0xbb61b382ec90f3 0x1a0a1bec36706f9 0xd9c17a468386ce 0x279e1b38de485eb) (w 0x233a466c3671199 0xd9c40d48cf86ce 0x1361b3804c9037 0x3392470c36711c1)) (q (w 0xd9c22249e986ce 0x23d61b388f4888b 0x246a2c7c3670b1d 0xd9c399491b86ce) (w 0x6461b381908e67 0x4da4f5c3671a09 0xd9c23e413786ce 0x101e1b3840688fb))) (q (q (w 0xb222eec3670bb9 0xd9c23442c986ce 0xa0e1b3828288d3 0x8f2494c3671251) (w 0xd9c1e4423d86ce 0x104e1b384128793 0x1982148c3670521 0xd9c4b8466186ce)) (q (w 0x258e1b3896292e3 0xe42218c3670861 0xd9c4bf439186ce 0x105e1b3841692ff) (w 0xd4227ac36709e9 0xd9c228435186ce 0x22761b3889c88a3 0x274217fc36705fd)))))) (q (q (q (q (q (w 0xd9c14949d186ce 0x25be1b3896e8527 0x3d2326c3670c99 0xd9c15040f586ce) (w 0x1b0e1b386c28543 0xa923dac3670f69 0xd9c14442a586ce 0xffe1b383fe8513)) (q (w 0x15ea243c367090d 0xd9c32c457b86ce 0x32e1b380ca8cb3 0x7aa0f1c36703c5) (w 0xd9c2c441eb86ce 0x89e00d822686cf 0x4b218ac3151c75 0x6c39f412d930a))) (q (q (w 0x3be00380ee8b13 0x12c239fc24917c9 0x23cc4834985839e 0x51c10249078006) (w 0x42c09a41478036 0x1a340ee8e98826b 0x27ce2f886b30d3e 0x194a48fc855123d)) (q (w 0x1a1c3f449fd876e 0x26a2500c7470f4e 0x18ec3b947958f2a 0x24624d4c7751382) (w 0x16c0d54a0986ea 0x4ac68a4a0d839e 0x4f42b88b0c941f 0x95a2b8c5970b2a)))) (q (q (q (w 0x16be13685530b5e 0x284606f80d10491 0x1cdc15886170fe5 0x284e2f787b50e32) (w 0x10f250bc72f0ebd 0xd7c5e84a1d8dba 0xa5c01882989447 0x27be4f787fe9463)) (q (w 0x282c2d2814f0515 0x53c5a645a5860a 0x282c154828b0b72 0x1d7c0ff83050606) (w 0x1d1426b83b70786 0x1e4c21e85ef118a 0x127426783bf1272 0x7bc2d24a358f16))) (q (q (w 0x371417582968b4b 0x17cc2f8864f0caa 0x4d44d04a3f8422 0x1ccc34f413582f6) (w 0xaa467b4733857a 0x844061829701f6 0x1f6a522c153053a 0xcfc7044a479b32)) (q (w 0xbe44c58235067f 0xbde35486e905ee 0x2e72524c5010b65 0xbda3acc5350eb2) (w 0x292e2cb8595031a 0x2772526c3610efd 0x7fc2c449dd893a 0x29463cc877e949f))))) (q (q (q (q (w 0x844370840f0bc1 0x294e2f18110881f 0x374a52dc6951305 0x32a160c4cf0582) (w 0x1d142c38b25091a 0x3af2065c7970bde 0x1dfc23281ad0d5e 0x7bc11789310b4e)) (q (w 0xc0c1a582650386 0x63406587930602 0x172c4d789dd0552 0x1cdc3c58797192e) (w 0x1e042f888f90bde 0x115c26b40cb8036 0xf0c60b8c970e86 0x273401d878701de))) (q (q (w 0x32c2f180190012 0x133c0c185ef0dd2 0x296c02a875f016a 0x3ba065c2c10776) (w 0x44400482cf0076 0x296c05a87430032 0x25da0c6c2c10bc6 0x2b644c1422f939a)) (q (w 0x178c0c6846b0162 0x133c0c180cb025e 0xb0405a8a5b045e 0x2b645b38454831b) (w 0x2418980350076 0x115c36680190746 0xf0c0c68a35087a 0x32c1178787025e)))) (q (q (q (w 0xeec3af8a5b00aa 0x133c0c182c1016a 0x4a43c6403b8036 0x2d44e68b5e8197) (w 0x7ec47185428307 0x11b423788bd1766 0xf7c45f8b571b42 0x162476a88d8831b)) (q (w 0x15244d742c18612 0x115428881ba8697 0x328421d842f0bfa 0x4c2068e2307da) (w 0x42c0c9819d08de 0x9040f682d70b12 0x4e1f987991be6 0x96a01dc03b0195))) (q (q (w 0x208c2f840cb8226 0x17020cec8330fd2 0x1c7c71942d798e6 0xec09483be87e7) (w 0x6fc67381c08077 0x10ee12486e0885f 0x92235c4570ec5 0x25604880950292)) (q (w 0xd420a4cdf50efd 0x17c2236c6e105d6 0x6e43bf448d8d66 0x170c15887fa8373) (w 0x1dfa288c5cb13ba 0x7c43bf45439c06 0x170647a85a68a93 0x42426981870b71))))))) (q (q (q (q (q (q (w 0x93c35c8c9b0b26 0x326a0c3c5d116a6 0x61c1e589d50c2a 0x1cdc13782690b22) (w 0x17bc39189010e32 0x19c20c3c45f0c0e 0x1b6001806d065a 0x6f2127c7bd0efd)) (q (w 0x6f60f781b10b36 0x1154132831309a1 0x2432137c0ab04b2 0x34407744d18d0a) (w 0x3c31d44d3982e 0xcc416400f801a 0x59c3bf40318062 0x59e02e8c0e8067))) (q (q (w 0x20ba2cdc26505e9 0xab433545b9974a 0x185615685d88ba3 0x1e3a2e6c5cd12cd) (w 0x16943bf46719026 0x1b642d784488b4b 0x18f22d7c8650c9e 0x44c12c46858562)) (q (w 0xedc0e18a588e3f 0x16d622885b49047 0x5ae00d81e102d5 0x1ac2245c2e90915) (w 0x13bc37d86b90192 0x1ac630389931d72 0x35c436c85af0b71 0x1cec1bf45af8db2)))) (q (q (q (w 0xd0629a834086ff 0xf0422c845d06c5 0xd8e42983171a22 0x16e63f389510de5) (w 0x20f239dc45f0de5 0x212246cc80d1396 0x21263038993148e 0x1aa4258848b0a19)) (q (w 0x23d630388d30bde 0x254417f497796fa 0x27762028a049327 0x1dba3f8c7f109e9) (w 0x291e41589a7097e 0x61a2bdc2b10af5 0xf0442d41878a42 0x20bc4258841108e))) (q (q (w 0x27ac34d4a5b902a 0x101e2f886b3080e 0x1a6e68882d51029 0x17c4531c1c5111d) (w 0x29a615884b102ba 0x6be0d787b70359 0x9943dbc24905e9 0x87617d821d14df)) (q (w 0xcae1ef88510655 0x2b32235c46b0f11 0x25444b348519c3a 0x1543264a718fd2) (w 0x29ce28e83b30226 0x147c5bf86ad0b21 0x172c2d1859f0386 0x2dfc52f85908b3f))))) (q (q (q (q (w 0x1d3c3a586b310ca 0xac42cf856d0b86 0xf4445145918b96 0x1d8c4a8459f83ba) (w 0x1d8c3c446ad88ae 0x29023a5c45708be 0x165a3a7c7630652 0x2c1217bc3c105ee)) (q (w 0xac417a4865964e 0x213642687629147 0x2252356c6ad0de5 0x136a3e8c7d50fa2) (w 0xbda1dcc3b90952 0xdfc3bf42f78e32 0x1aa430a82f686ff 0xb5434d884a85ef))) (q (q (w 0x24ec02289a08953 0x1af4231888a89b7 0x2230ac3b9098e 0x231a095c12b0436) (w 0xa5412d421b8552 0x1a6e675877e852b 0x1af625882b114c5 0x22562f887ef1da2)) (q (w 0x124e249826d060d 0x24ee3bf843f0381 0x1f5c108826d04ad 0x18212bc5f30c9e) (w 0x26ec2108465167a 0xedc1ee862f1252 0x118c1c140618732 0x12744e886f3098e)))) (q (q (q (w 0x1fcc3f387e30b96 0xf762f787450dd2 0x1bcc23184650705 0x17bc3a2849d13a2) (w 0x118e39d878a8707 0x11960ac85730aa9 0x5660ac818b0aa9 0xc5c28285ed1025)) (q (w 0x39642c8418b89da 0x17b6132868c8aab 0xa4203fc07f0efd 0xa4601d878908c2) (w 0x118613885d30b81 0x296475281e512e9 0x14d46d8839b1792 0x856567821483cb))) (q (q (w 0x1f9a1cdc1db05f1 0x24843f145c193a2 0x1236246863c8e77 0x180a1cdc26b0735) (w 0x253c4f1850d0a3e 0x2fc2d146038562 0x248639d85c08c7b 0x14340e182650eb1)) (q (w 0x26862f786a916fe 0x1c72238c47118b9 0x574572471d8502 0x1c64525869e9377) (w 0xfec5854a418bde 0xfa2525ca8513f6 0x14d40f883ef01e6 0x13941f689f481e7)))))) (q (q (q (q (q (w 0x203c34787a083e3 0x13744b3886a87db 0x1fa43a3866c87df 0x16cc2e5882e89bb) (w 0x298e1ef837a94bf 0x240437188d307d9 0x13ec0de8be687db 0x27d464041bd8036)) (q (w 0x390c2064a75933e 0x147c73841f183e2 0x199436d811314ef 0x28b41fb4a79835a) (w 0x29f459a4a7b89ce 0x29f664f87d90fb6 0x46c0e18de104b1 0xa5433f4a81966e))) (q (q (w 0x61c3c442958236 0xacc34e41878076 0xacc398420d841a 0x19fe1f888928567) (w 0x1fac3f38dad0fc5 0xd3c4ef4731943a 0x6344cf86d309ce 0x7bc2c4434f87be)) (q (w 0xfb61f688088b13 0x2e82449c2410515 0x139c42880490756 0xeae1ef818d117e) (w 0x375a50ec0c31735 0x2a0e03981ed17b2 0xd845288a0b1475 0x68403981ed037e)))) (q (q (q (w 0x17045d78a64837f 0x10f437287e90fce 0xd86038860d143a 0x28741b0840f14fd) (w 0x28ee17e878c86c3 0x1ab63f486ad0fcd 0x1dfc3c88a090f05 0xd8450e89071506)) (q (w 0x32bc12089589413 0x29440398a831be6 0x330c6b440738efe 0xaa43f78111185e) (w 0xc040ff81f903e6 0x330c4fe41f3860a 0x1b400488d714ce 0x99412c811b0fd6))) (q (q (w 0x1a4c3f487e703e6 0x1e442f787450be2 0x2e6c053807100e6 0x13c46ce8b9883e7) (w 0x454017882d0aae 0x227c351800d0002 0xaa41818a810386 0x220c4638209041e)) (q (w 0x1cc0f9837502ba 0x1a4c47c83991412 0x181c4e385f10caa 0xd843c88a1d010a) (w 0x23fc16a846a8003 0x3122006c43d118a 0x230404087bd046e 0xaa44828300805f))))) (q (q (q (q (w 0x1e0c039c2110afe 0x1e442f886550d26 0xbc0fcc77f03e7 0x8de48c89070c1a) (w 0x17041db8d4114c9 0x30c20787e90fce 0xd8621e86e51182 0x24321c1c5cb0705)) (q (w 0x1a4c137446b880a 0x15fe2f987010be2 0x2a1c20283551219 0x1fcc62e857f0f12) (w 0x46c3f784570706 0x1fac1db83d112ce 0x23143f387670b82 0x220e2a5877f087a))) (q (q (w 0x25664e084c3144d 0xe0a4e0c21104b5 0x1e2c6ed89590b0e 0x270421e88c50036) (w 0x294a504c5f10d26 0x182c2dd87a9125e 0x46c504897912b2 0x1b9400d88831382)) (q (w 0x1954349843d118a 0x1dfc2f787450be2 0x156c55f48838a96 0xf4433e87ef11f6) (w 0x1d9c2e086ad076e 0x11643584a098036 0x115c19d87630f12 0x1e2c24e88ff0ca6)))) (q (q (q (w 0x28244e0811909fa 0x1dfc2f886931106 0x411b854b06c2 0x1f063e082888d63) (w 0x4643d381830f12 0x20944e0860b0236 0x1b942a586b10fd2 0x17c432a8693087a)) (q (w 0x17cc39585ef0e8a 0x60e11b83610efe 0x8dc0c1836103f1 0x117c261877a8307) (w 0x1f9a0fcc6f3126a 0x60c53f436194e2 0x8c020802e8d63 0x86c18448839182))) (q (q (w 0x15407d87830186 0x6c4dc895913b6 0x17c447c843d118a 0x1dfc3c885ef0e32) (w 0xc1414685388437 0x1e3c00d8b370386 0x17c447c821b0f06 0x6c441877f0f22)) (q (w 0x16ec3d18ef48437 0x1a3c46684570f52 0x1fac413849d12ce 0x1d0c4228888851b) (w 0x9941228b150bae 0x2ac0538259044e 0x1dfc4ed805501f6 0xc141328258844f))))))))) (q (q (q (q (q (q (q (q (w 0x46c3c18b370386 0x1dfc3c6821b051a 0x2314372801b1106 0x195434988f9087a) (w 0x1e442f787450be2 0x299c66d89fc8437 0x14e6460802f139a 0xca405d8bc51301)) (q (w 0x23140fc8a468f47 0x111c08841f9887a 0x24bc444cc7d088f 0x24a466d83b7139a) (w 0x259a466c82f001a 0x233421e88c51a8a 0x7e63c481f91e2a 0x70c07d848f0605))) (q (q (w 0x23e432686a300aa 0x7e2247c15d0be2 0x60c358821b0f46 0x63a0fcc001046e) (w 0x227c15a8087810e 0x7e43c6418f90ea 0x1d9c26187ee83f3 0x14d42de44c38fce)) (q (w 0x14e40f183190b76 0x1ac410d81f90f1a 0x600082370306 0x60e3de889b0011) (w 0x7e642685650e79 0x304492867b1545 0x2043de801b03f2 0xdc40b9819a83f3)))) (q (q (q (w 0x282c2f180e513fe 0x2f640fc867d0222 0x5ce46080810f7a 0x7bc5ec812504e9) (w 0x457140818102 0x4961b1878e8003 0x272a0cdc11b1381 0x7bc22141f99a8a)) (q (w 0x43c0ba421b82d6 0x1bc214417587e6 0x1f9c4bc89c084eb 0xc662f886930036) (w 0x44c13a829f05f9 0x1a4c21e88c51382 0x430689210be2 0x18a46ef8a2686c7))) (q (q (w 0x10f446289c10632 0x6c49085f10d26 0xfcc1b1877e87e7 0x2d7a1b1c0010c1a) (w 0x1dfa1f9c01b1136 0xeec05a83f305ae 0x1b9400d860b0f4e 0x17c432a88f9087a)) (q (w 0x202c41285ef0e8a 0xb5c6d6878885af 0x209441a88311016 0x10f436e83630fd2) (w 0xf7216bc60d0002 0x86c182830302fe 0x1a4c2c3854b03de 0x72a0bfc5f10caa))))) (q (q (q (q (w 0x270420783bb0236 0x10f446283dd0e26 0xd8e3bf85f10d26 0x46c0e585e309a5) (w 0x16ec3c189c1081e 0x5fc3bf898306c6 0x161c2a585f10d26 0x2d41f9877e86c7)) (q (w 0x17c434989c118e6 0xd8e00d83630fd2 0x16e44e083831bb5 0xc642f886930036) (w 0x22dc1e189d08707 0x323c08d86290f52 0x10141c187311382 0x1b94349877f0632))) (q (q (w 0x6c21e85f102fe 0xd8c3c485870a96 0x101418b84f482ff 0x5fc41288311016) (w 0x183416b83630f12 0x127436b417f8002 0xd8e46282d78f16 0xe0e3068001087a)) (q (w 0x12a4499845f07dd 0x1bf47068dc487df 0x4dc2d982b509de 0x1a4c10884fd0b96) (w 0x4de2f9872b0be2 0x11142648a770db5 0xc0c14f87710242 0x17d41678adb0efe)))) (q (q (q (w 0x178c4e081110226 0x1e9c09b88390cfa 0x1b3434986550e82 0x202c108843d0be2) (w 0xe0c3f48825106a 0x18340bf854b0002 0x1c4c1328b60826f 0x84421e88c50bc2)) (q (w 0xe0e2a5858707ba 0xf761088eb914bd 0x4dc30680010705 0x16841eb81108707) (w 0x1e321ebc5bb0a6a 0x5fc09b83d70706 0x1dfc4a38b5e826f 0x20542e58c8a82ff))) (q (q (w 0xa541ba4383901a 0x3ec3bf80550f1e 0x1e0c5af80e1128e 0x1e442f88693016a) (w 0x3b8402a8a3881c3 0xf0422f849113a6 0x84438a83831396 0x3843c489930952)) (q (w 0x1cac21e88c50d9a 0x231416b87910be6 0x38609b8001087a 0x103c1e580310d6d) (w 0x2dbc31788ff06f2 0x17241fd8d4908ae 0x13b408f85b30b6e 0x203440882111382)))))) (q (q (q (q (q (w 0x1cac2f886930fc6 0x147c4a742d78be6 0x219405043838bfa 0x1b441c185c90cae) (w 0x2cf45258335121e 0x1cec6888457084e 0x1b343f78c9505fe 0x17cc395843d118a)) (q (w 0x2862208607138e 0x2ec05a89470011 0x336c57689808707 0x10f44628d110706) (w 0x1cc3bf87930176 0x195434982d70142 0x4dc3c880e10be2 0x173c0b040a18002))) (q (q (w 0x16dc2048a2108ca 0x13b408b811f0b66 0x1f8c40682111382 0x17cc39585f10d26) (w 0x5863c48607138e 0x2b741af800f0fe1 0x214c5178d1108ba 0x1fac3f782ff062e)) (q (w 0x3e21e88c50d9a 0x70c02a89d30ae1 0x994061830501f6 0x109c22e8dc5081e) (w 0x1b344e583c11a22 0x17c4349843d118a 0x3c3c985ef0e32 0x1794050878902c2)))) (q (q (q (w 0x4dc000879101c2 0x253c408400f8f1a 0x15462480fa8143 0xc4c14f80a10746) (w 0x145c28e82750a3e 0x1cc4e0877f0226 0x10f436684fb0f22 0x1e0c2f886550d26)) (q (w 0x3e00781370002 0x6c0f78cc90609 0x28450588e68143 0x7bc08e40e183de) (w 0xc0c0c981ba823b 0x1dfc08981ef023a 0x19543c180731382 0x4dc3c885f10d26))) (q (q (w 0x4de53f800f801e 0x6ee40a86bb05a9 0xa7a16bc00f1231 0xfb417fc9d10776) (w 0xe8e30387e31012 0x256c1e5c3bb0e25 0x1e4c21e88c51a22 0x23141f787890746)) (q (w 0xf1c15943ef887a 0x26ac3c4845d08b2 0xe8c37989d105e2 0x1f8c40888090d76) (w 0x1eb2159c5ef0e8a 0x1cec43582f18d1e 0x1b9466d86531a22 0x17c432a843d118a))))) (q (q (q (q (w 0xa7a1d1c5ef0e8a 0xe8c2f182fd10da 0x1e4421e88c50566 0x416b83ef0bca) (w 0xace3c68137001e 0x1dfc1e3c11b091d 0xfb61f687e287df 0x23141e58a4f0e25)) (q (w 0x12044bc43cb887a 0x2fac24788c71752 0x90424a828b0efe 0x2d841db88ff0552) (w 0xbf46a28b2d03fe 0x23141b081bb0e26 0x1e4400d843d0dba 0x1ec20ddc7890f1a))) (q (q (w 0x1d1422f89a70d1e 0xa9447f86e50caa 0x1e2421e85f10bde 0x1e441e581bb19b6) (w 0x221c3d441bb8f1a 0x46c4bc828d1872 0x1e0c32a8745091e 0x17bc37288c50efe)) (q (w 0xf5c21e80e10be2 0x1e3416b81bb0b76 0x6c09b87910566 0x6c3c0800f0002) (w 0x3e05287928003 0x29622b87630f1d 0x336c3be87090f15 0x6ee4f0877e826f)))) (q (q (q (w 0x1e2a120c4ef0b6d 0x1dba146c77d0c16 0x3512152c7610d1e 0x29242d342b3814a) (w 0xb5e10885cb189a 0xf2e08d89c10f05 0x23021f9c5f10d26 0x2702213c18315d6)) (q (w 0x195434980731bd2 0x132c41d44298be2 0x1fcc290822c8887 0x6c21487ef0fd6) (w 0x276a116c5f30e02 0x17c447c848f1782 0x209c0e584428903 0xc64061875c8887))) (q (q (w 0x1540e04491868e 0x1f8c2908d7c8953 0x134e3f787eb0fe6 0x1e4c29086650ebd) (w 0xaa457c86168a3b 0x1fcc378834b0a42 0x14e608d89c10fde 0x14e43f5888d1081)) (q (w 0x1a4c38c87370e8a 0x1dfc18c85f10bde 0xf640c188370efa 0x3e229cc01b0176) (w 0x242c0298311059a 0x24b421383251a06 0x6fc0c1816b1136 0x25ec42041bf8036))))))) (q (q (q (q (q (q (w 0x1e2418c83f30fd6 0x17cc395877f0a72 0x1c402441bf837e 0x29fa166c3e1185a) (w 0x183400081bf837e 0x1fcc305882e864b 0x210449f830c87c3 0xdcc684430d8fd6)) (q (w 0x1e0c50f8a450b0a 0x195400d816b1136 0x66c26943f38be2 0x1e2418683f30efe) (w 0x1c042f886930252 0x66e53f85f30e56 0xc96000860d064a 0xfce017822d0efd))) (q (q (w 0x134e08d848f0f21 0xfce48383f31231 0x227a160c8370581 0x57443a89bd010e) (w 0x69c3b982a90ade 0xc2441e88411076 0x287c1bb8aff09a6 0xb041ec89cd0f06)) (q (w 0xfcc441877f045a 0x1c642f888f90c12 0x181c4e385ef0e8a 0xf144a740878036) (w 0xf6608d8480834f 0x246405a822d02fd 0x14141ac886882ff 0x47c52b8a230b6e)))) (q (q (q (w 0x8444e084ed0e2a 0x271c39585f10d26 0x1e442f987010c0e 0x26d43bd422d862e) (w 0x1dfa1f9c51d1096 0x8b448c41ed83da 0x5fc3c487830f0e 0x1d9a0bfc78f010e)) (q (w 0x224a0d3c7e3034e 0x1e646f9806f196a 0x5ec66444818036 0x70c2fa8aed060a) (w 0x12042a683f319f2 0x1e1c3c8817f0e32 0x6c09485ef010e 0x1e3c3c1879107de))) (q (q (w 0x5fe0008325010f 0x1f8c3b386f10ac1 0x15140378224864b 0x37241c784e4844b) (w 0x239413f438f88de 0xe541c5856a84ff 0x70413f8d7b09ce 0x1e0c4e08a450226)) (q (w 0x13e42f886550d26 0x7041e5877e8383 0x13920e0c5f10d26 0x29fa13fc46f025e) (w 0x29d20e0c78f0382 0x204a1c5c99f08ea 0x12643c484e508ae 0xf143bf81890706))))) (q (q (q (q (w 0x1f8c3f68767064a 0x58440743258fde 0xedc25489d282c3 0xd246bd438389ce) (w 0x5841c189f50966 0x1dfc0898789148a 0x1b3421489c1071e 0x17c432a8693087a)) (q (w 0x1d140f8838b064a 0x1e3c0e085ef0e32 0x12ac0c443259232 0x2ff4189805514ae) (w 0x276c3f787ed192a 0x23e411389c101ea 0x1d1438c85f10d26 0x1dfc30389c70bde))) (q (q (w 0x1ea207ac01b1106 0x25e43f5883b0d1e 0x20dc3bf80f50236 0x1b9400d85471106) (w 0x1d142f88655087a 0x3d619281c10bde 0x6c112801318d9 0x4c269877e8027)) (q (w 0x4e19281c10f06 0x22e427f83c5073d 0x1fb40d3876706b6 0x69e3f787e70fc6) (w 0x8963a685e30dd9 0x89e3d587411051 0x1e942b78523038d 0x13b43df84650a0a)))) (q (q (q (w 0x45c18b8225044e 0x1e2442481610efe 0xe3c21482111382 0x17c432a86930036) (w 0x1cac38085ef0e8a 0x3d400981a70be6 0x1b3430389c7064a 0x22ba08bc1c1087a)) (q (w 0x2ec21adc0fb15d6 0x1e44152835b00aa 0xf643bf822507da 0x69c08b827f0f12) (w 0x10f437286cd0026 0x17bc3a285f10caa 0xc940e08607138e 0x8943bf401381ea))) (q (q (w 0x1a3c3ee87a9022f 0x20f4413880d1076 0xc9407a80130fd6 0x17c432a843d0dca) (w 0x181c4e385ef0e8a 0x40bf80138382 0x5fe269878281eb 0x7ec260807d088d)) (q (w 0x2adc2738aa90686 0x22fc71f8bdd1626 0x19fc30683df031a 0x53c05f8a54831b) (w 0x7bc05080e1060a 0x1e0c4e08a7e8143 0x1a4c3bf814f8236 0x69e3c780a10be2)))))) (q (q (q (q (q (w 0xd3c1d541ef81ea 0x89628f872283f7 0x1fb42658ac911c1 0x3b40a143258fce) (w 0x1e3c0bf877f01c2 0x50e07a81ef01db 0x5fe1ef83db1af5 0x33cc56087890922)) (q (w 0x19fc53f877f0932 0x28418a8e3b0da6 0x7be19287ea8143 0x19dc2e283fd0829) (w 0x13cc15b82bf0412 0x39fc3d58829044e 0x7bc22183c70852 0x19543a2870107da))) (q (q (w 0x181c372877f0f12 0x2b042f885ef0be6 0x1264679843d01c2 0x38ec0fd86d30b76) (w 0x2862f280a1062a 0x3d600080f50286 0x1e2c15480c90dc1 0x46427786fb0612)) (q (w 0x1cac3c189c107ba 0x1e242f885f30d26 0xb343a781730efe 0x29fc2a584fd0c1a) (w 0x1bec37b8ba48287 0x172c234847d09de 0x1b743f787f30fce 0x29140ba41ef887a)))) (q (q (q (w 0x13ac08981b482eb 0x1e240f783dd1382 0x17cc349872b0252 0x50c2a584fd0be2) (w 0x4c20daca7f0c1a 0x1ec3bf41318342 0x20e0d0808280f7 0x8020bcc1a102f1)) (q (w 0x1d43bf41ef8342 0x1be037877e80eb 0x1dfa0dbc1b70efd 0x68410141e183c2) (w 0x5a60b4877e8403 0x25d2099c1a10265 0x281c3bf42038342 0xc964df877e857f))) (q (q (w 0x2c521c1c9ff0efd 0x6845b443958342 0xf2e431877e8757 0x314a1ecc9690efd) (w 0x68463243ef8342 0xff665a877e87e7 0x1dfa20accaf0efd 0x368c3bf44299a4a)) (q (w 0x11a60d086c08887 0x1dfa23ecd030efd 0x362c3bf44819566 0x12a60d08a8c8923) (w 0x1dfa255c1a111f5 0x68437744b39cf6 0x134e2fa877e8983 0x1dfa279c1a111f9))))) (q (q (q (q (w 0x19a43bf44f990de 0x1476491877e89ff 0x247229cca290efd 0x68400a45618342) (w 0x15960d08be6802b 0x1dfa2b8cdf30efd 0x23043bf45a19296 0x16e60d08bce8b4f)) (q (w 0x1dfa2ddc8770efd 0x23543bf45bd97b2 0x1336266877e8beb 0x1dfa1bec1a106f9) (w 0x68440d406580ca 0x176e2ed877e8bfb 0x1dfa011c0230efd 0x36a43bf46179aa6))) (q (q (w 0x1e603c877e8c53 0xc2232bcaed0efd 0x6840fa43098342 0x19964f8877e83eb) (w 0xd1a118c2310efd 0xb843bf43478342 0xa0e0d0828285c3 0x1b0a334c89d0efd)) (q (w 0x2a8c3bf46778342 0x7a60f4877e8cf7 0x1dfa2ccc5990efd 0x6c43bf468f9836) (w 0x1ac644d877e8363 0x1dfa35bc9250efd 0x12543bf412d825a 0x1b06624877e892b)))) (q (q (q (w 0x1dfa361c6e70efd 0x1ac3bf4107820e 0x51e0a3877e80d7 0x1dfa368ca0f0efd) (w 0x68409043418682 0x10be217877e8243 0x1dfa36bcc350efd 0x5ac3bf4135826a)) (q (w 0x16262c4877e82d7 0x1dfa08ec11d0efd 0x8743bf40818102 0x1b9e38e877e843b) (w 0x1dfa26dc4db0efd 0x4ac3bf427584ea 0xbe017877e8257 0x1dfa0c1c1830efd))) (q (q (w 0x86c3bf40f381e6 0x1bb6441877e8437 0x1dfa0b9c1730efd 0x251c3bf40e181c2) (w 0x109e213877e8ddf 0x1dfa0d0c1a10581 0xec3c442c18e9a 0x23404581ac8de3)) (q (w 0x25c00b8c848117 0x366c2b483b4802f 0x26540c1801f0042 0x36ba2b4c01b012f) (w 0x46c18646f780ee 0x1cac53f830d9382 0x1bc42f885f30d26 0x1e0c000860d0ad2)))))))) (q (q (q (q (q (q (q (w 0x1bc469888128ad3 0x3940a08b0e8e13 0x176c13a857114a2 0x6c358816b0eaa) (w 0x20440c3881484eb 0x17c14a858e8bb7 0x1c0444b8e7f15c2 0x1a4c08d89e70be6)) (q (w 0x176c405405f8be2 0x1a4c186805e852b 0x17e2f9872b0be2 0x15a400087090529) (w 0x20341e089e8852b 0x20c4420883d104e 0x4378860d052a 0x1a4c0a742958ad2))) (q (q (w 0x53e30682750be2 0x343c46b847b048d 0x1694029807b07ea 0x25f40a0841b085e) (w 0x38418283031416 0x6c66f85390d62 0x202404589e88283 0x22e37888150ed6)) (q (w 0x46c045805f1d95 0x10f436685f111f2 0x17c405408b8de2 0x53c0a0808b0fd2) (w 0x152c00086f10c1a 0x17e3c78569052a 0x5ac1608a53084d 0x1962045c60d0036)))) (q (q (q (w 0x294c6e94141880a 0x2242808444829f 0x3ae441886f11166 0x1dc4412880b1382) (w 0x1b340a787e9106a 0x17cc21e86930e56 0x22c53f829f0be2 0x5ac10d82c104ea)) (q (w 0x183402f80010de2 0x1bec064828880bf 0x3ae408d811909de 0x1a4c39587831382) (w 0x1bc42f885f30632 0x17c306854b0002 0x241c017405f94fe 0xff4145408b8dda))) (q (q (w 0x7b40378a511416 0x8b43c7414f8036 0x22c01d878302c2 0x4378805f0036) (w 0x38424a879482d7 0x5ac48c421b99be 0x1aa0b5c05f0436 0x25f40048193003e)) (q (w 0x15c452880dd01aa 0x302a035c6ef0eaa 0x10243c983590c92 0x16dc282839f084a) (w 0xc5c08f8a230b66 0x17cc395870109da 0x10f43668607138e 0x1a4c0b089c10422))))) (q (q (q (q (w 0x246400d808b0be2 0x1e0c035829f0f1e 0xec0b582c101c2 0x404587910de2) (w 0x20aa035c05f0036 0xa7c4f48827030e 0x1ac3c68a5b029e 0x86c378801b0116)) (q (w 0x29aa06ec00100be 0x29c63680e515b6 0xec00d875514a2 0x3964ec879281c3) (w 0x374c08fc5e30f39 0x37416080e102c3 0x1ae000806b0f1a 0x1ac3c883c70f1d))) (q (q (w 0x44202fc78300be 0x7b40378a0b0b7a 0x18340b9406b83d2 0x1e1a06eca7f0102) (w 0x1834070cd45146a 0x17c06e803b0036 0x58206ec78d0002 0x39a0b0c2c100d6)) (q (w 0x41c0b98161023e 0x406e860d0582 0xeb206ec05f14fe 0x13ec4e08113003a) (w 0xec3778919005e 0x1ce2073c5f10d26 0x299c3c9895b076e 0x169c0178081139a)))) (q (q (q (w 0x1e443c180e70bde 0x41e02f800101ba 0x5ec11986b7088d 0x47e03584d30d86) (w 0x3743c6806b1ba6 0x3920b0c05f0002 0xa940e18cdf0786 0x195c27f827907da)) (q (w 0x1c643c8810702c2 0x17c432a85ef0e8a 0x1e0c07386070dc6 0x17c06e878d00d6) (w 0x23420540dd8002 0x3965d287e6811b 0x39e2f986d912a2 0x145c450814b0609))) (q (q (w 0x30bc55c41079686 0x24bc1a88265060a 0x1e92083ca7f020e 0x20bc41281070722) (w 0x13bc37d840f0192 0xf74089811909d6 0x1a4c39580e71382 0x1bc401d85f10be6)) (q (w 0x152c00080dd09fa 0x32602f8a7f0c1a 0x24141808c17026d 0x39e2f886930422) (w 0x46407387c11049 0x1a4c39587831382 0x13f437885f10be6 0x1834000854b01ba)))))) (q (q (q (q (q (w 0x17c0648a7f0cfa 0x39e06e81f30193 0x2462083c4c9113d 0x1b400440e781ce) (w 0x4de5cd8071014e 0x58601d896501f5 0x6c70c813701c1 0x324073805f0076)) (q (w 0xaa4386416b8002 0x17bc3a28309192e 0x39c06e80c90f22 0x89428b416b82d6) (w 0x20d424d84eb1a8a 0x5ac41c874709ba 0x1d1438c805f0076 0x44c30389c70bde))) (q (q (w 0x3243c88783091e 0x38b20b5c00101ba 0x6c1f18b9b18fa 0x135c1db888882f7) (w 0x35144e6817b192e 0x39c2f786e90076 0x32402f8f150f1a 0x384000816b125e)) (q (w 0x39c01d801b0f1a 0x299c09b40e18002 0x3fc4a941379736 0x31c3d640ff854a) (w 0xfb443589390996 0x27541db80ff026e 0x1d1402f8a0108be 0x1e0c30386e30bde)))) (q (q (q (w 0x1e442f886551d9e 0x37400086f10192 0x3fe07380e112b6 0xa9459681ff1161) (w 0x1e344ea83b7011a 0x384767895b01fe 0x195437180e70f06 0x17c4303874511f2)) (q (w 0x3243c886f10bde 0xfe2070c00101ba 0x356463e832d0712 0x27341eb822f0012) (w 0x5dc67d8c1681ff 0x3ec02a816f0386 0xf5c44380ff019e 0x17c07385f111f2))) (q (q (w 0x37407080c90f06 0x1fbc39d8c5e81ff 0x1e4a09bc7e90fce 0x21b43c3875f1596) (w 0x1e442f180ff026e 0x1d1438c805f07ae 0x37406480e10bde 0x1b471640ff81ce)) (q (w 0x28046e980711736 0xf5c01d801b12b6 0x3842f7874500be 0x3fc07380010192) (w 0x256c1e081888003 0x43c983ed079e 0x1c643a280e701fe 0x3841eb85ef0c0e))))) (q (q (q (q (w 0x17c06e80c90f22 0x13ac75c84e08003 0x6c000878080bf 0x6d42a3828c8003) (w 0x10f437285ef0e8a 0x3d453f85f10caa 0x1b63c182370002 0x32621e86dd01c9)) (q (w 0x1bec32384090891 0x3241ee815b09de 0x1540d681ab0232 0x115c0e183430193) (w 0x38fc04084e70f12 0xf7c19583d7117e 0x1b7447c872b00da 0x29fc21e85f10be6))) (q (q (w 0x3d427e80010a96 0x15c4ed406d846e 0x1224464857502b6 0x83c01486870d6a) (w 0x89c73182b7018e 0x17bc3a286070f56 0x195447c843d0dca 0x210c3ba88290be2)) (q (w 0x15e03687908053 0x2654017869506b5 0x14c21c896081bb 0x273425c84b7118e) (w 0xc240d082a9059e 0xdec50f88ef01ba 0x1e8c166805701c3 0x8dc07a806d0f06)))) (q (q (q (w 0x115c69a40578002 0xf7c45f84e710a2 0x1e2421e86dd00ae 0x3d403682370f46) (w 0x74c44f40578002 0xd6c152805501cb 0xf5c2a3802901ba 0x1b9447c865500ae)) (q (w 0x17bc21e85f10e8a 0x8dc1cc87830f46 0x407a82cd00da 0x18340c681be8053) (w 0x2840e040578002 0x15e000805700db 0x12422b81c30191 0x20445f8e3f09ce))) (q (q (w 0x1b742a5814307be 0x1cac2f888f9087a 0xa4378860d0be6 0x402b8a7f09fa) (w 0x9946e287828103 0x217c33e8173072a 0xb3402b8a7f0102 0x430685f10d26)) (q (w 0x206039879080af 0x40fd8013010d 0x2464040802e8193 0x17c432a8693120e) (w 0x3843c840e780ae 0xb3401d878301ce 0x386000802900ae 0xec070834f14c5))))))) (q (q (q (q (q (w 0x38601480570002 0x1543c880e50549 0xf5c1ad80dd0f06 0xb3407085470716) (w 0x17bc3a2803b0192 0x195447c843d0dca 0xa400080570be2 0xa4306819a8053)) (q (w 0x365202bc1a70002 0x4a400040c999be 0xd1c061840e81bb 0x270408980c901ba) (w 0x1a4c32a878302ea 0x6d453f867f0be2 0x15e000802900ae 0x18aa036c06d0001))) (q (q (w 0x37623784e5120a 0x1dbc404876d0a35 0x70c67c805f065e 0x365408b8ca70f26) (w 0xf5c306806b0d6e 0x263414b40e18f12 0x1e9404d85cf056e 0x13ac02f80090b66)) (q (w 0xd6c0348063003a 0x29fc108860d0a8a 0x3963c4800100da 0x45407289050729) (w 0x44c06e80e10232 0x1cac3c181751382 0x17cc38c86930caa 0xf5c33e85ef0be2)))) (q (q (q (w 0x402b806d14fe 0x3b404340578052 0x2d0a036c00100ae 0x15c27d806d0dae) (w 0x27040ba81130102 0x15c2f886550d26 0x15c3c840818f06 0x3760408918810f)) (q (w 0x1e4a070c657023d 0xfb433281c3136a 0x53c0708087054a 0x17bc3a286070052) (w 0x17c432a843d0dca 0x374036878300ae 0xb642b98cca81c3 0x1e1c63c878b138a))) (q (q (w 0x181c4e385f10caa 0x21c247811502ba 0x1e0c04080dd01c2 0x20603684fd0052) (w 0x32206ec12f16ad 0x5d44e080730226 0x3262f886550d26 0x15c04089190f22)) (q (w 0x24bc2c440e18f06 0x8419740e5823a 0xaa4181859d0a36 0xd1c08980c3118e) (w 0x3744ef80e5091e 0x38433f80870192 0xa40408b590f06 0x1b6036800100ae))))) (q (q (q (w 0x5d408986b7194d 0x1a4c32a89c100e6 0xa427d838f0be2 0x206000806d00ae) (w 0x2462064c1070401 0x4c0f880870102 0x3763c1800100da 0x17c4349865500e5)) (q (w 0xedc0c4879280e7 0xc0c182897d0132 0x1d1447c889f0386 0x17bc2f880250e32) (w 0x9fc1ad805500d2 0x3bac24c8cf300e6 0xa4206854500d6 0x1e0c000806d0026))) (q (q (w 0x2b5a012c08701ba 0xd7c39c809b095a 0xe843d2800906b2 0x1e4c1e286db16c6) (w 0xa9402a807b00ea 0x1e2408b835b07da 0x1b342f787450c0e 0x17c432a843d0dca)) (q (w 0x70c14280c880d7 0x1ad415483030602 0x1ac0ae83470186 0x20413f85f111f2) (w 0x1e0c06e8087004a 0x402b80290026 0x2084088401380da 0x12c5350d8a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033966778),(5,15032918049),(6,8523328073703642333216),(7,871582331249567648130047606816),(9,131954348867639),(10,126455045496879),(11,576949579437758370963937960078),(13,1581239),(14,8523413693231168536719),(17,70730646931628243549503534),(18,75264524642109416063434866),(21,15906488491),(23,1053956124741550126),(24,58830448975883),(25,102815948431406),(29,1761313),(33,15101255872),(35,936862535705043083),(36,1013431426153570446),(37,72845455256518530608226440),(38,4169401060404111040544),(39,136901748514995),(40,6369444173129812637842476311650351),(43,129205569798199),(44,12322888955985366491143),(46,1751943688910684175),(47,916146661986501892092209881143),(48,492763597581726603163388669537852896575494),(50,594282250333209327226087104558),(51,1080969475833340048),(54,136352395378743),(55,9731956782),(58,9597706286),(60,8486434621845811585070),(63,8634008573885799260206),(65,7600707155339020124207),(69,8634112168222302584878),(70,91277847348960285098778641),(73,79169199677487),(74,7674746334312771190918),(75,1058472370162286638),(80,75264524637605816436211767),(82,118211392356441),(85,1728719),(86,869294244422115472),(87,75264524655616365983866994),(91,118209782038662),(95,1941675),(101,170435509936178),(107,7121285483450149871763),(108,6899906541816393212043),(117,47189460052425859396275059923991371802),(119,846775696529506443),(121,41377110001512969878821585265108074542),(124,1013427026764472460),(130,18943669410322057190275958781503733807),(132,222104838832168),(144,8855446040868395819055),(145,100616656707630),(146,479173072558739392123001168169564696600608),(147,8264789916149141086255),(148,1843415),(149,571984519989683820992238870574),(150,74961924054142260064706606),(151,995415378846400626),(152,819747502366441519),(153,1035920284480225327),(154,4746653355894328151246808166744110),(157,33853797224871843798065196),(160,9186996512698122297394),(162,74962256293718162583183475),(163,594267440659900174887608541230),(164,132502560841774),(166,136903694803081),(168,15637487750),(172,13355924648405873598509),(175,2332742051094473960094833853136902),(176,100065894088737),(177,75263749811297729922900116),(178,10994750418568285085706),(179,23878683248332630254567439),(180,95119232557102),(184,127008760971399),(188,1053936882281431087),(190,1035928528602734689),(191,9187564045425270505679),(193,8671005656369452859438),(195,4464621029226963197985),(196,114861530536284879497953360),(197,886401642377608698104321269817),(199,174853943860758061789738149713363946135413319794338230536721743889),(200,436899197003243549),(202,108203325485551235583762470),(204,7464223873909382567510261274902572),(206,70730425426523139070091278),(210,3288653839),(212,6368825186185023938097789209231366),(213,1360113478899417102),(214,1360113478899384334),(215,747788327911460495553596801038),(216,75264524655623515695046702),(217,8486322022506594091054),(219,94019452526638),(220,792727004046802990),(221,114363102478382),(222,75264524655623514420158579),(227,517289347619380263718387602280466688049181),(229,8486484144393913065499),(239,33851841631294956146851856),(240,106114751766574),(241,1080983767000817696),(242,616566985868164851538708660368),(243,70730646958599258543751206),(245,792356587398761431720107311136),(247,7084346956007787855919),(248,136904298946705),(250,8560329705972183736367),(252,74961665921284479885369376),(253,8892384612299746959553),(254,1121528812259319953),(257,7084382987553854324783),(262,517972784979550255),(266,9187564043225643221106),(267,36272091640008663909163026),(268,9187460449436949430387),(270,4888632700813504772400412660973600),(271,75264524642109967228846195),(272,8523359635189950996526),(273,1008911880117026877),(276,12618694466434170249307),(277,56826413423925238221193362),(280,1072109271000223747116519317550),(284,940931153109909556066077073440),(285,4243233075995502854223),(286,72544183117861903179186236),(288,111838699127129623132520498),(290,1099004767009914994),(291,990908476791406732),(292,105565599793213),(293,12765664862997775097882),(295,13892739118),(297,594281949061138250984502558784),(298,1396146674501828646),(299,69519949787682791498457147),(300,170428060852262),(301,170427993702438),(311,7261870236195257180381788319965222),(318,8892344074404670046384),(321,91280983579209279060885518),(324,4243161012352003268634),(326,114860719424538918838493243),(328,4464621016031213133857),(329,62129588371516),(331,1414163272303001642),(332,1414163272303001626),(333,1414163272302936090),(334,517946396431958042),(335,1080987069696835665),(336,74962256307210263055564860),(337,7261682063566002567025611843829807),(338,7708172398803540567055427149717520),(345,1117015866782564441),(351,113813011087406),(353,7140002459412134470337658932871200),(356,517290348698303259407778375541522428297268),(360,75264524642091273853288628),(361,105565801365660),(362,12987052816778924843040),(363,7627102180298314910977776543006775),(365,569518312498405754068088193139),(366,96722920708922994317451296),(367,8338887703498350567538),(368,1085496714423746606),(369,8043600134497370824751),(370,85768417288283),(371,123154966519841),(374,1080977166776893472),(376,7708172398804352223777078184206395),(377,1441187618913452080),(378,35738154893344),(379,68457675951880885720917222854052151328),(380,1441187618644951072),(381,1499200),(382,1585386922112057376),(383,594278926635908730721881776160),(387,74962034730069013874352183),(388,9150666030585996247087),(394,136905372737693),(399,72543814313632103021019278),(402,103915459821614),(403,132503030833198),(408,569518312498392242719450267763),(411,113652235457531251960594505),(415,36271648864110448331882540),(416,9187564043225038725166),(418,1121514518809747640),(419,7896134311184134438959),(420,136903225057395),(421,702628070041542716),(422,6494010598407284031622),(424,63225878478903),(425,1080969473349263407),(430,1121528812326428718),(432,871584749322847067938688024608),(433,15828387399013956853792),(434,75264524637605818181296335),(435,522480784801194034),(437,28724166703),(438,1058466322915647630),(442,4243233054552609906714),(445,74962034905763282190729423),(446,8855085709465080946720),(447,614090803558139171936909811758),(448,297139765530791377438882824240),(449,129203757473838),(450,7121289991998250762394),(451,33853944816850376856010792),(456,544998783340470301),(458,8855306451275012505647),(459,8117522270465593417882),(461,11806425149669825126432),(464,1504246261309063182),(465,4868318109000071929116391029465120),(466,1504245711217672206),(467,1085496716705276043),(469,8560329705972183662639),(470,8633913987295756763182),(476,1585320400450592800),(477,14429692049),(479,15033958433),(484,544998784414605372),(485,1058459725644046382),(487,579423646275164647812227661871),(489,12885696545),(492,8634058125027579084846),(493,9187564045424532250829),(496,7708172398804647650946117236842525),(499,123709286916241),(500,5050916749138885196864423306862706),(502,126039150752949568481230926),(503,8523413684433464639535),(505,69823804979453883109654575),(511,517967839459205205),(513,32038784983802034270830602),(515,39881586467484062165609351932264448032),(520,1080899648656629792),(521,11806425149670160793647),(522,1053944579802603566),(523,544998783004925981),(524,9187559539076394303699),(526,842268247806033966),(527,12987516754068648362016),(532,1013423729169014830),(536,69520835506133846121111594),(539,1859771),(541,58035302232922388087365658),(542,428),(543,8634058125027579355278),(545,828762946549137454),(546,62129386946608),(549,188022394642502),(550,188022327492678),(551,132506252320925),(552,63228026224727),(560,940948080690393988921551192117),(561,981851245730521120),(562,1630361895557357613),(563,4427619445341766123592),(564,9187564044321865908271),(565,517967289569173578),(566,4243043903368260231194),(568,1121528812796452979),(574,11812266030),(575,4746653365566915461945483857084550),(576,579425459663930110096673128494),(578,826971452515142071626267508750),(579,72542633564303475236790304),(581,6368961373794592712843636861444142),(582,8523219982912391184416),(584,828762948562632750),(585,5030631863653716082620571698274359),(595,224306882388040),(596,8486331036855090610223),(597,75264524642109965081051183),(600,35738087718944),(601,932338592696590382),(604,123709555335325),(605,8855364976076176875535),(606,123160135155868),(607,12987016787981636993041),(608,569508639911113083534466506799),(609,871582331249702756118868475936),(610,6774919088359350094986369808326673),(611,12987052816778052313120),(614,129206509297710),(616,2150175605860860247288640896040987),(618,136905640812658),(619,1585320401323098192),(620,1585320401323098144),(621,579425761341856577560853463086),(623,131949516365927),(633,8486331036855090683951),(634,5839142982),(636,8855495627750746710062),(637,15705333875),(639,10335903790),(643,1121528813870227632),(646,1441187618846343200),(647,11806461178467112640544),(648,940902136786882151245664706619),(650,134704402956403),(654,1085468126852767790),(659,14429937710),(661,15235178610),(662,8486430074260350001227),(663,15053047625036465766440),(665,7261399777570449922909246547361830),(667,702640713217204256),(668,9150670557278186610734),(669,109411734719758510718410799),(671,911196413097301898448935321647),(673,98967925956654),(674,136904298438801),(675,136904298848413),(676,132503030603822),(678,74962256266689967145156752),(680,16443531378),(681,1693419988130136120),(682,4888617853996325462633041141129248),(687,1121499123901980838),(688,1035925232282550319),(689,111225344855148633803726895),(690,75264524655623515695136815),(700,33853944816841031007174696),(701,36271980955053267146465312),(703,75263602232838234902552614),(704,644071375254192175),(705,75264524664630714949877933),(710,36574175444396339576037408),(712,596749967542803281396195876896),(713,1657386792527921200),(714,1657386792527724592),(715,1657386792259289136),(716,932341891499909166),(717,101709188136992),(719,124523824041332731275378705),(720,132502762119214),(723,13892796462),(724,72543814183016161840848928),(725,208914994790492),(726,487304290122605574295806762269036482232358),(727,8539508527291192037313336746631223),(730,103371644061222677013790807),(732,1053939631060500527),(733,70729023460508926341382190),(735,9187564043225575850098),(736,8043618138999738548256),(737,208914994790460),(738,208914994659388),(739,128657491705971),(742,29319808829428677921407008),(744,411078048215947592297046454630857218318378),(746,297140067983800868063471370289),(747,136905641074802),(748,11806208974139200765984),(750,123616834501677389017579552),(751,1121523865061326963),(752,3758546994),(755,9187564043225643262066),(756,940945655496914586780666634288),(757,8486466157489234174016),(758,1441253589946695712),(759,413),(760,432),(761,420),(762,1040432681274720302),(763,616567892931486949886678958248),(766,8855085709464812511264),(769,6490987632594262360319798924501024),(771,416),(772,424),(773,114860719424482289627127837),(777,9187564043225978830963),(778,15054128497742792220704),(779,8523413693231168675886),(782,4243215057748501389391),(783,3383355),(784,9187460451637516640371),(785,132505044328562),(786,1040432130646196270),(787,34760196396652087829258272),(788,8633913987296025198638),(790,19647258394225192691040270),(791,53332220182560),(792,134704403030131),(793,59379802447931),(794,1121523865396904051),(795,134705007009907),(796,544971292731113504),(797,517972787932479526),(798,132505111232683),(799,75264487744095128156168307),(800,213856219643910),(801,8486466158039661658246),(802,213308745809960),(805,224853617901608),(806,11142315338119445266446),(807,3449143),(808,8043645186437167136801),(809,53332488618016),(810,3547451),(811,10537230382),(813,3186971),(814,1121528814205984817),(815,3514653),(816,15089981623587144269856),(817,109412029935226482185691215),(819,3187043),(820,351609730172704390860037693466),(821,6125540257300004097690147737665578),(822,13355929156955920621615),(823,8265105217604838694970),(824,126449743487055),(825,32038452888361113923944458),(826,3350827),(827,96722920654879799057440800),(828,292766414593589277),(829,1040455772629164078),(830,1121523313761656947),(832,32989308665882),(833,508942496047562769),(834,96722588789153246367670304),(836,134704738500723),(837,827014676889565655717609332750),(838,1441187618913452064),(839,1058459725174235182),(840,616566985867583820107105132576),(841,3547447),(842,10537255051),(843,12282208401),(844,3350841),(845,74962293209700666021363758),(846,481918149437308975),(847,35738154827808),(848,517972787932512298),(849,26391433527334),(850,1711434386572542012),(851,1441187618846343216),(853,36574249204342789171839005),(854,614088083216754604737386987552),(855,463901001410535438),(856,1058472368484212782),(857,3547457),(858,32989308600346),(859,127005002620974),(860,222656742391880),(861,981897974974750798),(862,1072090530805340806644345684000),(863,11806208971389213605905),(864,8633913987296629211182),(867,136352328237113),(868,75264635363109005356892328),(869,3481935),(870,3514703),(871,34760565381070958293868591),(872,9187564043223428407342),(873,136905372737755),(874,3383639),(875,1040437628204556334),(877,12322933991431280402446),(878,3514711),(879,13577312604388663763017),(880,517946946456313882),(882,3514715),(883,9187316318854703898670),(885,1121528812863414441),(888,704545),(889,53332421574688),(891,1058472370632253579),(892,9150666050926625734753),(895,127005942538378),(896,3449191),(897,3481959),(898,508963937799495697),(901,11806425149669288181789),(903,8043645193032022056987),(904,3481963),(905,12987489725869653237792),(906,916150591327488634579128811570),(907,9150566931048664883227),(909,911196413097220790224933363760),(911,170435509944375),(912,109412029908202684592807978),(913,66527433523256),(914,8523233532751855820915),(915,3383667),(916,12282052742),(917,3449203),(918,1670888794243072032),(919,292764765259038737),(920,69521278336101100448047162),(921,436884900130562074),(922,74962293200719307437867208),(925,8855364999164914704442),(927,58035302232921288978325536),(929,136903694753961),(931,1080992568462647392),(932,4464634545524142047297),(933,1040445321497026649),(936,120408805351558),(937,11807033199941621514272),(938,10335952942),(939,1117005965138223182),(940,9187564043223495475315),(941,12986944727088460570656),(942,517964540790104090),(955,35737886392352),(956,1121523315238363340),(973,1121528813870309583),(983,114363102224523),(985,128646820257835),(986,35738154893360),(987,7084387479601428234272),(988,1103481976277581939),(989,11806208973589243494429),(991,111829881547431942942285874),(992,7504776311600451459777818459037702),(993,41712885022081001477193798),(994,106393737249296278226206736),(995,117660697378950),(996,9731162139),(1000,41210611658976957437749214670743846944),(1010,940931153109351108063015690272),(1025,1035945575932190859),(1041,1121528813869211697),(1046,58830449360938),(1051,1013429776818602129),(1055,127005875298350),(1058,15436816583),(1060,4868357730336064831845895062315120),(1062,9150666051479267893455),(1063,123155772473377),(1066,14832836817),(1067,13872496542763753201720),(1068,1612416773058781282),(1069,3948067152569081397327),(1070,9150621011627119288416),(1071,9187564045425673248975),(1072,1121523862913581171),(1075,136904298848457),(1080,1499274),(1081,7505070978810781986970028349177906),(1084,4169428079254035374094),(1085,8855473062466563088465),(1086,409863304178384925),(1087,13577312604387052888081),(1088,1117024664621424808),(1090,1040432123062132782),(1093,15054128484548048707616),(1095,8782565628357388804040473824280608),(1096,11142297321521979711530),(1098,4868357717034043433883951518048288),(1100,85766269542459),(1105,35738087784480),(1106,7637848342013284106256),(1107,1085494518890602715),(1108,136355079839911),(1109,1085481323408703627),(1110,35737349390365),(1114,13423141001),(1117,1585386929628389408),(1118,1085495068377948360),(1119,132506252411087),(1121,9187564043225978699891),(1122,3514721),(1123,481918149437284378),(1125,12282191900),(1127,508942495779250208),(1128,129204093018158),(1129,3416379),(1131,10537361542),(1132,72544035606949261717733408),(1133,8855365002463449587776),(1134,8043428983966091452445),(1135,3099395317540793450536),(1137,1040449725382910154),(1140,3481903),(1141,8264798949191549976654),(1142,113809252540550),(1144,123158188392481),(1145,14698111110),(1146,34760528316430630261211168),(1147,9187564043226247209074),(1148,3547439),(1151,53332488683552),(1152,3416445),(1153,4427475312559356477480),(1155,14698537099),(1156,13893066891),(1158,53332421525578),(1160,1441187618644819997),(1161,12550627462),(1162,864771402401169472),(1163,60152435166997779535108069646391926880),(1164,1794162),(1165,3947895998188907528239),(1167,8080651302515938771098),(1168,72543592885137672176615456),(1171,292766414526455825),(1172,544988887064903712),(1173,11806425149670160719904),(1176,66528171720760),(1179,123708951339206),(1181,70730204160225929742893102),(1182,36573880323514957748928556),(1184,940931148387079202435282509884),(1185,1441218405574549536),(1186,8486340029205837258813),(1188,1053928081825734717),(1190,8634112177563386011744),(1192,9150593984536695742522),(1194,12987016787981905428497),(1195,3481969),(1196,58490900162348604317835842496829382688),(1197,123159933321309),(1198,131957301846188),(1199,1080987070167130256),(1201,1116992767508480032),(1203,1585320401255989280),(1205,8634058125027579117706),(1206,1085496168627437740),(1207,517973337956999210),(1208,65893541421349664530628668),(1209,74962293200719305290121384),(1211,34760786755498545720516640),(1212,8486484158686758821927),(1215,11806461178467179749408),(1216,14429536390),(1217,1761418),(1218,292766414526480401),(1219,98967926169768),(1220,777497073916053748044731400239),(1221,12987016787981637378080),(1223,837748151007264784),(1224,15200626076826045120544),(1226,13892706350),(1227,13960339591),(1228,1666398390298755122),(1229,117659959181446),(1230,747805852612901954708832616486),(1232,75264524642048934333079584),(1233,136343804387383),(1234,14698340497),(1236,579425458335449234233570484240),(1238,6125438744705404038538038238920710),(1239,66528171753532),(1240,132505379938511),(1241,13208332681418425950255),(1242,508965587066945553),(1243,96718529974000387191210001),(1245,481920898216378415),(1249,544997684231733304),(1251,3416427),(1252,53332219789341),(1253,508960090113040416),(1254,13892821131),(1255,1085491220020134095),(1256,53332421509152),(1257,12322888959833724805134),(1258,544988887400505424),(1259,11142342363015744405542),(1260,1657386792460615728),(1262,4464630029828477116445),(1263,1117016417009008840),(1265,63779258589244),(1266,85768417181728),(1269,508965588275159088),(1270,136904298930380),(1271,8633941019883402027051),(1273,74960116079530312219459616),(1275,8634112159971199967296),(1276,136903694032953),(1277,9187577558973267247304),(1278,114905475416096),(1281,6774938895399978805198602399047727),(1282,4464630029828141572125),(1286,11142189240628413808657),(1288,105563519279165),(1289,74960263513866365645029424),(1290,69521389070625237620080840),(1291,648554084227735584),(1292,132506252378321),(1293,10335953035),(1295,136354543091917),(1297,13355924648407215857675),(1298,8486466158589753491595),(1301,436884901942657053),(1302,15101296841),(1304,1414163272303001611),(1305,126447528566823),(1307,14564311239),(1308,14698127502),(1309,1585390228767113248),(1310,792727003308638254),(1311,4243043903368260304929),(1312,2434168957718266375670546225823776),(1313,96768432914478),(1317,61481845719324408449308839558192717922),(1318,1058441029919817774),(1323,1630365194696540234),(1324,1121528813870252208),(1326,616566985831266862540575596744),(1328,1085496168627806416),(1332,34458333755015120319537184),(1334,1085494518957400233),(1335,7084387495550453817376),(1337,6125859696912937899834266526113839),(1340,61151262878699353175269125449089949710),(1341,8855450586256848289936),(1342,4868357730334884096070948657479727),(1343,1925234),(1346,8486475169637500305608),(1347,8486466158589753508040),(1348,7600923328665922953231),(1353,136901614297260),(1354,886401642377635721902182555727),(1355,8043645193034236928064),(1356,1121523315976634537),(1358,1121523315976364201),(1362,1121530463808970968),(1371,15101239504),(1373,12013617286),(1375,1121528814205984976),(1378,990898033444233364),(1379,1163291),(1382,8634058125577939419334),(1384,224854490456104),(1387,26297235985448724523532298),(1393,1581110),(1394,35738087735338),(1399,12282118282),(1400,9187564044875917402320),(1407,123708951314577),(1408,4888640139939974774716667598012592),(1411,9799082127),(1417,129206576603275),(1421,13577312603838975057999),(1423,8633940996796946661425),(1426,14020070494803673833564),(1435,91277847448039477437923375),(1438,1630361895557636173),(1439,1085491220086915229),(1441,9150666051479267508390),(1443,132506252443860),(1444,11806461204855794393129),(1447,1657453313316749360),(1450,1657386792259280973),(1452,1085496168560730313),(1457,12322906976431257542670),(1458,7600923335263932358715),(1462,85771571175457),(1463,136903762043084),(1464,1585320400987529296),(1465,8560329705974532849870),(1470,508942495980576800),(1471,1441187618846277664),(1477,7858853456289592868936),(1479,8634004010904221769771),(1481,1085496168560664777),(1483,4746653366473757432139193024839814),(1485,13892796561),(1487,616564870211051010642616639692),(1489,103371422700298190545748056),(1493,13208413748962376736809),(1494,6368958884011645846577117779017768),(1498,114363102445614),(1499,4464621008333423632416),(1500,1085496168627699915),(1503,9187564044874642219212),(1505,13624287371),(1517,1121530463137489065),(1520,1121528813870080169),(1522,508942496047685664),(1524,1072111691360620170398830813226),(1530,1013429227197423765),(1531,119854485659731),(1537,1116998822675218600),(1540,103916399558813),(1543,1747432393037717551),(1544,123709890822301),(1545,1819489987075645487),(1546,13577312602188029632529),(1552,9187564045425740357849),(1555,12550643854),(1556,6774919088359793276237139554197518),(1557,1117027412326662344),(1560,747788326361744865268194467854),(1563,66498447057536491931697290),(1564,11585037213481465929757),(1573,911196411547415061556221181999),(1574,11437499272096421175334),(1576,7933036814229268684846),(1579,9150666050929376960608),(1580,67707557569739948162424879),(1581,1630427866859126826),(1582,1121528812863561843),(1584,75264635363109004216041653),(1587,1085473625619234989),(1588,136902151200949),(1589,11806208973588639514641),(1590,14362787979),(1591,101167352037514),(1593,8486511180284925698087),(1594,1085496166949920910),(1595,1121528813870399654),(1596,1414162722278776874),(1598,127007553347719),(1604,1117012564825276509),(1606,1540350927046369350),(1610,8634112156672665083962),(1614,9187446934790850674869),(1615,8634112154473641828406),(1617,79172421034033),(1619,8523413693231168536710),(1627,123709018407069),(1632,126449676312647),(1640,8301976199303757439023),(1645,119857237205085),(1646,9150512881256066981969),(1652,6936818044912748806298),(1655,1532018),(1657,121510666248348),(1660,123709689503900),(1661,136902151110825),(1662,15100256345),(1668,1062978720112394410),(1669,14698127495),(1671,1008923428546789520),(1672,12987016787981905813536),(1673,13577348635934797389872),(1675,1121528814205984944),(1677,100949106403997718168084494),(1679,1103505618395398300),(1680,911196411547415061556288290863),(1683,1121528813870252205),(1684,896341132625904374340834295882),(1685,9187564045425672847533),(1686,1035913683047817277),(1689,1499222),(1690,188029843734615),(1691,7505070978808051422927532427984912),(1693,508942495980429329),(1694,1080981022584717456),(1697,7859263338288086687922),(1698,136354475982937),(1700,75264635318065312367788238),(1702,28992725175),(1703,4464621023177971605563),(1706,123709554925713),(1709,1121528814071316649),(1716,1711429987989159996),(1719,7600761199081552486428),(1721,990912328102002771),(1727,9187564043226247192749),(1735,4746653365566915461945481910894726),(1738,96768433111086),(1741,93469629595694),(1744,132506252345520),(1746,1044962122311065646),(1749,132503232192558),(1750,12618090917005437362255),(1754,136903225057464),(1755,13577312603837364183087),(1762,1396179110363332663),(1765,8265123242997524987979),(1772,1630414672786972714),(1774,1085495067438088337),(1782,96722699510146236577939504),(1787,106115422855313),(1789,13577312603838505033745),(1794,114363102445713),(1800,113812004118673),(1804,10537279627),(1807,1121530463808970936),(1811,1837521980254511180),(1815,3579087224650907090984),(1817,106115490021547),(1818,123709555376273),(1821,136905372737756),(1822,8043744288724418265243),(1823,132506252337328),(1827,508942495980453905),(1833,136904298856605),(1834,132506252443793),(1837,1085495068646301872),(1838,29319882544347378251866159),(1845,74960522106096258303525032),(1846,94012606734386),(1847,1117012562409168989),(1849,100615851221126),(1850,96768164479022),(1851,8486322025807008301102),(1854,927827290380312637),(1856,1121528813870096557),(1862,136351656190009),(1867,29319735037954830299922472),(1869,981863890114289680),(1871,1085497259615461425),(1872,8043708243427744768027),(1874,1121528813870317752),(1875,3579087224651779645480),(1881,113643491624268673533354039),(1882,1080992567254687822),(1884,111829881506892948957519927),(1887,1053962166686457949),(1892,108203104088588605979025455),(1894,9150639005135377129515),(1900,79171347423311),(1904,1116978477548707933),(1905,927827291655610446),(1909,136902151053457),(1912,100615851303058),(1927,66497856833785376934101131),(1930,1085496168560468137),(1941,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6401288c31c75 0x15c00980a11e2a 0x6571806d0002 0x41df40138f0a) (w 0x9b44518782804b 0x61c40040298026 0x2c00087fd0ff6 0x174c16440298052)) (q (w 0xa6014879680af 0x117c30685cd0f15 0x1ac43c189830f12 0x1ae009826d049a) (w 0x9241b683bb06c1 0x17bc17a83e30dd2 0x43978767131e 0xa403588a30732))) (q (q (w 0x2542014c01304da 0x14a43b387230776 0x92430a866103b2 0x18e42f782f50dd2) (w 0x9b400087eb0fc6 0x1ac13688a280d7 0x943c680130052 0x1a4c08d82588053)) (q (w 0x1b6136806b8be2 0x1ce2f8869304b1 0x235a014c0290f2d 0x1ee3b3875508fa) (w 0x70c0ee82490a1a 0x4c136863905ea 0x1aa4126800103d6 0x61433940818bde)))) (q (q (q (w 0x21402980f8810f 0x113c03d8b3f04fa 0x70c15482490a1a 0x4c136863905ea) (w 0x435880810a72 0x17bc3548029049a 0x45db878480a7 0x2cfc72a407b80a6)) (q (w 0x70c124850d0ece 0x9b4397863905ea 0x14c03d81eb0026 0x93400085ef0d52) (w 0x12427340538052 0x1ee1ef89950093 0x116c1588b5500ad 0x9b426f89c310ae))) (q (q (w 0x1d1439b87190d52 0x1a9a02bc7930bde 0x1e0c2f781c30d52 0x9b4126818308fa) (w 0xa4402b40818026 0x1bc43c187870f26 0x15e040801300a6 0x42425084a30d71)) (q (w 0x118414881d71282 0x20341588b490d4e 0x15c3f5883d104e 0x17bc35487370e8a) (w 0x9b4029860d0102 0x2243af40578026 0x36841db83f113a6 0x1e0c3c386a70386))))) (q (q (q (q (w 0x17bc21e86a90d9a 0x1e3c136807b0de2 0xa402980570026 0xa6009826d00d6) (w 0x73c6d083f10ee5 0xa43c740538386 0x268c35340298f2e 0x2244016840280af)) (q (w 0x3712016c7eb0d5e 0x21c2ca40818d26 0x99c2458a31052e 0x152c04082eb04d6) (w 0x1e4c1088655076e 0xe6c133802c8103 0x1fbc24381d117ca 0x17bc35480010fc2))) (q (q (w 0x4a016c5f111f2 0x1e0c043c54b11ea 0x28620887848133 0x152c01680c98002) (w 0x30c334402d8132 0xb206ec9950b4e 0x1024120402d804a 0x192c32286410dfa)) (q (w 0x2060408e5281c3 0x1b84061875516d9 0x204072c0010492 0x1e0c2f785f10e32) (w 0xa4040c0130132 0x46c12d402d805a 0x1a4c00087fd01cf 0x3b63c182110be2)))) (q (q (q (w 0x1e0c1088a3304b5 0xb407ac5f10d26 0x236c4e887f8805b 0x41e2bc863281ff) (w 0x2db2016c02d14fd 0x265c3e14109906e 0x2ed40dd831306aa 0x1f9c2e0849d076e)) (q (w 0x134208bc6b10c1a 0x1e24202875d08b2 0x1bcc19d84570afe 0x46c3f385c1093a) (w 0x1fa43f581170c1a 0xa41cc854b049a 0x12743f286f2822f 0x4762f787450d52))) (q (q (w 0x12c457281a304b5 0x45c10888f5023f 0x17c4349854b0026 0x15741d8411794fe) (w 0x1fa423587e6826f 0x41df81168287 0x53e01d817e822f 0x1d1432a86e50519)) (q (w 0x1e0c2f785f1087a 0x45c306854702b7 0x26208bca7f0052 0x3b40b5ca7f004a) (w 0x2a145c5833082df 0xef43c4845708e2 0x17041dc87310de6 0x1ba42f287e30fce)))))) (q (q (q (q (q (w 0x84408f41738bde 0x1e342f8869302e6 0xa408b816f0c1a 0x3b208bc16b005a) (w 0x29fc08b816b0016 0x84408f80128017 0x2642f886930f06 0xa2208bca7f01db)) (q (w 0x1b4c18a87f90e1e 0x1bc43c180e5023f 0xa4016800b022e 0xa400583150002) (w 0x39c0e5416b805a 0x1b8410885f10d26 0x1e0c08f82b1062a 0x1b4c378800102d6))) (q (q (w 0xa4016800b022e 0x117c228400b94fe 0xb665187928053 0x1e5c108826d0bc1) (w 0x45e3c180010f0a 0xec5b68e3d0ea9 0x5ae46e87a4823f 0x1acc11881c305e5)) (q (w 0x195402886a682df 0x14615886b30d26 0x96a0b9c3e31c09 0x55407041758232) (w 0x1442f840e19462 0x5ee08b8a7e82ef 0x5fe29e8b731531 0x1fe20c1c05f0f15)))) (q (q (q (w 0x2c00087e100be 0x61e5be8810830b 0x19ec0c6c24f0011 0x64c06e81848327) (w 0x17cc395800b010e 0x15aa043c60d0f06 0xdc434780650a26 0x1e22032c8d10966)) (q (w 0x1940bd8779010e 0x196000800b0b0a 0x1fea043c9210fd1 0x447a80ff81fe) (w 0xdca0c9c0870a96 0x18340c9419b98da 0x6dc00e41a180ca 0x54c14e80c301f6))) (q (q (w 0x60c126819b0ad6 0x183400585f30e56 0x1e0c378803b0b0a 0x262032c0650342) (w 0x41e5818391e2 0x30c340406580ca 0x209415886510eaa 0x84437887850282)) (q (w 0x403281930f06 0x20aa032c60d02f6 0x2843c1414192ee 0xc4c27a40a18002) (w 0x263c0a18355076a 0x1fa43f38103080a 0x1bc41cc80010fc2 0x66e3e087f88207))))) (q (q (q (q (w 0x99c13580e1052d 0x5d40cd817705d6 0x17cc34986550e56 0x38610886f10be2) (w 0x152c00080a10206 0x41a081c00b09fa 0x12740aa81c904ce 0x1d6c57284b100a2)) (q (w 0x8440c3814116fa 0x42d4808701fe 0x17bc37485f10a96 0x45429840518206) (w 0x1ae433a8707133a 0xd5c2bb845d1c4e 0x158c5b884d7088a 0x1cec0a181d1093a))) (q (q (w 0x1fbc3f487e70fc6 0x14437880e10fc2 0x17c4374871911f2 0x403281030bde) (w 0x179400584fd0a96 0x60a032c60d02f6 0x19400580010682 0x1274348408782f6)) (q (w 0x5063c5878d020f 0x1e12083c1070f15 0x2c00087830282 0x5060bd80650c1a) (w 0x87c2b3814911e1 0x404381410076 0x21e0bd800b00ca 0x1c40fa8137157d)))) (q (q (q (w 0x14d44788ddd07c6 0x17c39585f2826f 0x87c3c183d3104a 0x50401d86f1026e) (w 0x43068065010e 0x17e0bd800b049a 0x19604c860d0205 0x1fe40c2849d0e59)) (q (w 0x2092043c0010ff6 0x1aa439381071d72 0x13ac3c1808716fe 0xedc2c181c30f12) (w 0x349c2be8d2b0f36 0x5ec12680650c1a 0x64a032c05f0016 0x146032860d00a2))) (q (q (w 0x7dc68785150bed 0x1940288d271a56 0x2c0bd824d0002 0xefc02f810b021e) (w 0x195c00440518002 0x308431a8e3a80bf 0x30c23640658a6a 0x5ec0408050810f)) (q (w 0x20430680e08103 0x13f42a580010f06 0x14403280ed0016 0x2e53f800b02f6) (w 0x2102028c6df1c5d 0x35421d406584ae 0xeb2040c0010186 0x2c4ca89070196))))))) (q (q (q (q (q (q (w 0xd5424c8d728133 0x295c68880e18b6e 0x20043fa87ff13ee 0x1cac2f786e90ff6) (w 0x3b630389c70be6 0x124c03282d7060d 0x1cdc12680010e2a 0x1cac2f886930bde)) (q (w 0x196108800b0be6 0x15bc02685cf00a1 0x1c6427685b308ca 0x1cac1088607138e) (w 0x17bc354839b0be6 0x2c6c0eb833e80a3 0x236440682f704ce 0x17bc38c805106a2))) (q (q (w 0x162028c5e511ea 0x77c320888b0676 0x192c212809f11be 0x1b84133826b0c8a) (w 0xee42db85b31446 0x13b4158850d02b2 0x14441e84b11022 0x17bc37486a900ca)) (q (w 0x181c4e3843d0d9a 0x3b447a85f30e56 0x2042f886930132 0x1e0c00580010422) (w 0x34a4070863280a3 0x3b40288747129a 0x1a4c00080810132 0x271c2f9872b0be2)))) (q (q (q (w 0x1e0c108800b0c0e 0x3dc03380b080a3 0xe473a895f063e 0x44c05a8c51008a) (w 0x8412d847f026a 0x30c15482490eaa 0x54c21f829d052e 0x93400089950046)) (q (w 0x2c2f886550d26 0xe602887830422 0x13474d87c90dc1 0x17bc38c8dfb0562) (w 0x14401c80ff11ea 0xe8a022c7830002 0x2124408882b05fe 0x3fc47a824d008a))) (q (q (w 0x2c00080510072 0x3fc47a89170f06 0x43c180510072 0xe60058607138e) (w 0xe2022c08701f5 0x1dca01cc001077e 0x124c1a840519c8e 0x166005824d0002)) (q (w 0x1d543c28ca30961 0x1e4c3c180010102 0x1e14736802280cb 0x194005824d0002) (w 0x3522011c7830422 0x25fc3cb406788de 0x1e2a043c5ef0d52 0x172403387890f7e))))) (q (q (q (q (w 0x13b42db85b307f6 0x19e10885f30e56 0x1fd43fc86630ffd 0xa2204cc7fd1002) (w 0x1e2441380510f92 0xe402c812900ce 0x194011809911ea 0x2c0008607138e)) (q (w 0x4a442440238f06 0x2c12680650046 0xf1469b40238072 0x154037868b1852) (w 0x9340454039808a 0x124c6e240598016 0x1e142f88693049a 0x196000800b0f06))) (q (q (w 0x203c41d88790ee9 0x371417782670702 0x1143aa80550f26 0x1a4c03285e50102) (w 0x1e0c02c87850be2 0x400580230de2 0x212401c887280cb 0x84402c878500ca)) (q (w 0x8c01d86f10f06 0x10f4366824d0002 0x8e00585f30e56 0xa8c59b858b0cd9) (w 0x1ff440087ff13ee 0xba46264039849a 0x84434e811b166e 0x401c87e080b3)))) (q (q (q (w 0x17cc38085f111f2 0x8c0058607138e 0x1541d787e28073 0xc4c1aa839d076e) (w 0x26cc52b8db7035e 0x32543f687ef0236 0x23e42f787190fd6 0x271c2f987010be2)) (q (w 0xe4011800b0c0e 0x19e5be884280cb 0x20ea045c2111375 0x194108808b01ce) (w 0x17c434980230072 0x1bc47840238016 0x1d5401684b08073 0x1e0c00985c70102))) (q (q (w 0x1143c2402d8016 0x19600087830072 0x37402280cb0039 0x1a4c00987830422) (w 0x8c00584fb0be2 0x662011c02d0076 0x1d4a016c56f0576 0x1162f786a903a2)) (q (w 0x20043b483d11a41 0x262c0e68e968103 0x2e6c3fa84070772 0x1fec04083bb0f12) (w 0x26242f787190dd2 0x30c10685f10caa 0x2004108869d056a 0x1e0c00087ff06ea)))))) (q (q (q (q (q (w 0x1fe2040c0230016 0x126424183fb092e 0xd540618b251332 0x151462587f48133) (w 0x20404c88050a8e 0x5741ba856f0aae 0x440087ff1312 0x19542f787450e32)) (q (w 0x271c2f9872b0be2 0x84400580230c0e 0x25dc42140818f06 0x2c3c180810116) (w 0x57451f40818046 0x1e0c00587910133 0x8e04080230026 0xe82040c71f0d81))) (q (q (w 0x21fc02d83c50a9e 0x124c286409f941a 0x9342f786a90f0a 0x2c6000800b0f06) (w 0x3ea065c001077e 0x2c00080390102 0x17942bd879081bb 0x2c01180e18f26)) (q (w 0x32e00987830196 0x962073c91b0f21 0x9406540ed8232 0x3de32b802e8197) (w 0x1e0c00980e10161 0x63a058c00b0046 0xd4c3b48d211a26 0x1daa070c56f02ba)))) (q (q (q (w 0x1ea2081c77310b6 0x40c07e87a110b6 0x1bc04040fd8de2 0x2c2f886930eaa) (w 0xcd424c8d4e8103 0x3dc50f854d14f6 0xec065808116da 0x1e0c000824d0926)) (q (w 0x2c0588013060e 0x2245b140f78f26 0x99c1c087908113 0x3dc2f2808105de) (w 0x2c43c1800b0026 0x40e58f8dec8103 0x17842b782090ba9 0x17bc35481030d4e))) (q (q (w 0x40c1778b4e8207 0x2045b68e53076e 0x179406587830002 0x1c64009802301ee) (w 0x1e4c00580b10bde 0x231c07482928047 0x20600082490f3e 0x2c3c181d101cd)) (q (w 0x8e3c980130046 0x37741f180171c09 0x174326401780e2 0x1a74607820f04a2) (w 0x99c2f888f90d3e 0x55c0e2889080bb 0x18bc41187768163 0x23e402c87908197))))) (q (q (q (q (w 0x21a02cc5f10d26 0x43c187850562 0x39e0458784810f 0x70c0a98d5b1ced) (w 0x84400984b115ca 0x2c011824d0f06 0xae42d640e9810e 0x17bc354868d0eee)) (q (w 0x14ca07bc5f30e02 0x2c407b826704d6 0x1f8464a87eb0236 0x8c2c380010fda) (w 0x17cc38085f111f2 0x16441d40b18016 0x3a405887850116 0x2c00080870bca))) (q (q (w 0x43c180e700ca 0x39202cc00b0f22 0x4c02c8023062a 0x3d408b878301d2) (w 0xd7431e8e7680b3 0x1e3408e878a8117 0x16400980871232 0x216c3c340b18f06)) (q (w 0x1e443c583b707be 0x246404587890f1e 0x12c40e187970086 0x405880130a1e) (w 0x1aa402c8023049a 0x22e3c1800b0bde 0x924072c70f118d 0x20cc08e882881cf)))) (q (q (q (w 0x3d6369802281d3 0xc5415288371d41 0x3d43c888c700ba 0x21c158850d18d6) (w 0x1e0c04580130162 0x17bc3a286a90046 0x10f437285f10caa 0x268c06e405d8016)) (q (w 0xa6c0a981b28117 0xbac06186c1003e 0x401c80dd01f6 0x17c432a8693049a) (w 0x1e0c009805d0016 0x37617780728163 0xc4416852d0199 0x1dcc2788101002e))) (q (q (w 0x1ac333865b1062 0xbbc0e7820f181e 0x2b9463c88c70386 0x2c40ae82b11236) (w 0x8c3c880130f06 0x2c2f8865500b2 0x368200bc05d0076 0x912058c3f10a92)) (q (w 0x1784615842d040e 0x28641f58b3f09ca 0x3f40b540cd9b42 0x3d436380cc81eb) (w 0x9346d083b71232 0x2c43c8807b0076 0x3340e18056819b 0x43c185ef0d52)))))))) (q (q (q (q (q (q (q (w 0x5c009800b00b2 0x47a02bc02300ba 0x174009824d062a 0x5c02c80571232) (w 0x1b442340578046 0x16406e8b3680b3 0x14c48d40598236 0x17c447c80591076)) (q (w 0x2c01180130f06 0x14e02b801700ba 0x1ffc18a86d301cd 0x2c01180010fc2) (w 0x72c177806a80b3 0x1e0c3c888c71236 0x418a86d30492 0x14c02c800b0046))) (q (q (w 0x5e02e801700ae 0xfb4152808902d5 0x33c31440538016 0x96421c8113186e) (w 0x14c6088c6d09ca 0xedc1f28a190f22 0x181c12680b11b42 0x1b9436686550e8a)) (q (w 0x1ec5ac803b087a 0x17bc35486a70386 0xac4136816f1232 0x4c349808b0f06) (w 0x2c01185f1010e 0x112a029c797002e 0x15e0e2813b0672 0x96202ccad10a5d)))) (q (q (q (w 0x275419e8059022a 0x1a4c02b87b50c32 0x3acc21e86dd0be2 0x1cdc13685530ba6) (w 0x161c3f4866f0bde 0xec011801709fa 0x4c04380530de2 0xc407681a880af)) (q (w 0x192c37e803189e2 0x31e40e281c9118e 0x5740bb891b0562 0x5c27e826d00ae) (w 0x14c2f886550d26 0x15e00587910026 0x72446386670061 0x26460782ef038a))) (q (q (w 0x3b3448d82b118f2 0x13f43c880570fe6 0x17c432a8693002e 0x4c02980870016) (w 0x2740b384848063 0x231c34e876f18f2 0x1dac210891902ba 0xedc1f88a190f22)) (q (w 0x70c0e78da11c7e 0x1e0c0bb82b10d4e 0x19542f786a904da 0x1bc421e86cd0be2) (w 0xc40098053010e 0x1dea02bc0230016 0x70c0e78da107e2 0x15c3f988471236))))) (q (q (q (q (w 0x2c02980130062 0xd0407940318046 0x31dc089807280a7 0x5c011800b09f6) (w 0xf3475340578062 0x18bc47f869f0ece 0x1d6422b81c30a92 0x15c132826b1d4a)) (q (w 0xc401180130fd2 0x8c00989a1002e 0x15e0328031002e 0x16ac22e86bf1d4d) (w 0x17243c487670ada 0x2a942df83e91a2e 0xbd43bb84570386 0x8c12680010196))) (q (q (w 0x1aa40098031002e 0x16600585ef0e8a 0x17bc354850d0025 0x36ac283405d8f06) (w 0x2e4c2eb84d50622 0x1741328ea51c3e 0x5c01180310016 0x14c173405d80ae)) (q (w 0x402b805d0076 0xc40118017049a 0x154470f40538026 0x13ec3f4805904ca) (w 0x5c01180530aca 0x15e0058031049a 0x141c02cc1c30961 0x387c5c985d70622)))) (q (q (q (w 0x15c45182651d4a 0x14c2b284fb0026 0xc412680170046 0x14e00083bf0016) (w 0x38ec57888c311ed 0x2c018805316b2 0x132005c023002e 0x1f6c3ea87d3093a)) (q (w 0x2c00087cd0f96 0x2ed200bc60d099a 0x1d94008831300c2 0x167c0ca85210a0a) (w 0x1f7c3eb87d9193e 0x43e687db0faa 0x17cc38085ef0016 0x4600b8607138e))) (q (q (w 0xeb415f836f1275 0x65428281130626 0x20e44a6883310ba 0x1fc37c88351062) (w 0x17cc38089950022 0x1e02008ca7f002e 0x1be43c640178016 0x4400b807f0047)) (q (w 0xc626680168023 0x1f6c3ef8e8d0fa1 0x13ec1bf81450f9a 0x44000800b0062) (w 0x15e36085a680a7 0x29fc4ca8017107e 0x46008805300bb 0x21c2029cb1f0961)))))) (q (q (q (q (q (w 0x16642dd4061920e 0x2e427c818c80cb 0x1b640184fe80d7 0x18403580bd0902) (w 0x4aa035c0170172 0x39d4468898704f6 0x15c41f86e70c4a 0x265400b80b9107e)) (q (w 0x15a008c01100d6 0x1ce41f8a7f132a 0x46035801100b9 0xc401d806d005d) (w 0xe402b402f8022 0x1e04017883f099a 0x4600580010022 0x17d2017cd8f12d5))) (q (q (w 0x3cac20a80398a56 0x5a42148147040a 0x366c1d68e7509b6 0x5c41f8031132a) (w 0x4603580110002 0x171a02bc4711939 0xc600b803100c2 0x1474088832700c9)) (q (w 0x2dc017405d8022 0x2ac16f831080cb 0x2f432183690c46 0x13dc030806500ba) (w 0x26540088a7f00fe 0x122008c0170062 0x1cc008404987be 0x46018800b0f02)))) (q (q (q (w 0xc605e86f70e51 0x5a02ec70b0ef9 0xc600b80b90062 0x30c2032c00113dd) (w 0x42035c05500e2 0xabc465406d8142 0x30c3c18073918e 0x44009879101f6)) (q (w 0x1ca203dc031002e 0x5c03d807f80ee 0x136203dc0170172 0x127c063819101d6) (w 0x197c1578a2b0f76 0x17bc354843d118a 0x9cc0e28386810f 0x2dfc4a18511135e))) (q (q (w 0x161c00082b10a1a 0x223a044c8390a96 0x155c35082b10ae6 0x57405e864306aa) (w 0x271c2f888331062 0x49c0ce408b8c0e 0x1dec0e781aa8133 0x2e400b409d9d9a)) (q (w 0x23e415585d08143 0x7442f88be5119e 0x29cc1aa8c5a816f 0x31e0ae832911c6) (w 0x183405e84630f11 0x189a065c78d002e 0x20bc41c8e6f0566 0x183405e87890196))))) (q (q (q (q (w 0x29fc03d801709fa 0x33603080168197 0x2f43c484510f15 0x1ec3a58017019a) (w 0xacc2288d32819f 0x13f406680cf105e 0x33e3c6801700f6 0x57405b40dd9232)) (q (w 0x57405b879281cf 0x3675f800c81d7 0x3b603b8d350765 0x31f406387890e52) (w 0x1b7447c89c7076e 0x17c430386ad0c5e 0x443a5800d087a 0x37400b807b0196))) (q (q (w 0x31e0ae86bc801b 0x1fa44198a690ff5 0x17c206ec00b0002 0x1fcc4028ecd0d7a) (w 0x2c00080dd001a 0x3606780cb0022 0x2cc065c9cd0011 0x1014502879f019f)) (q (w 0x37605c80010ff2 0x1e0c3c589dd0ef9 0xf7c589872881e7 0x5c00680b900da) (w 0x1e2403080dc81eb 0x18603d84fb109a 0x1e0c03080eb0f21 0x3d427e80110016)))) (q (q (q (w 0x1552030c01700f6 0x4c03d83df114e 0x171c00680610f06 0x376457f406181ea) (w 0x1ffc03280e10ade 0x37600880011002 0x37444a80e700cd 0x1d1447c89c70f06)) (q (w 0x17c430386090e32 0x13f4008800b0bde 0x3403d806101ea 0x37607287fe80cf) (w 0x1a7c070c1c31b41 0x32dc124878301ba 0x19c1ef891916b2 0x4400080f500c2))) (q (q (w 0x31ba030c00d00f6 0x99472d89071152 0x21f43dd81c3105e 0xc8c65b87b10cf2) (w 0x19e1ef85ef0d52 0xecc70280550139 0x23e442583df00ce 0x3d476685f1016e)) (q (w 0x1843f987df100a 0x13f4008800b0002 0x33a006c00d00f6 0x3cc37840618172) (w 0x1e0403080cd14fe 0x1d72033c00b001a 0x1fcc41787171912 0x29fc378806100ce))))))) (q (q (q (q (q (q (w 0x340058781019a 0x104c2b785e880cf 0x1fb43f087ef03a2 0x2b1c463407b8002) (w 0x92403d879100d6 0x1aa438c874511f2 0x4400085ef0be2 0x2c3c0806100ce)) (q (w 0x1fc02440618f2e 0x1e0405c83bf00c2 0x360058001001a 0xec2016c2350059) (w 0x31c074404980aa 0x2ee41d840618be2 0x2ee4024862c80cf 0x14d428383d50386))) (q (q (w 0xd9462e8a5c8093 0x235c5cd407b87be 0x430682490986 0x1fe00587cb0172) (w 0x37ec46b8b9b0ecd 0x1c6403f87ed0492 0x10f42f7869f118a 0x1fbc3f480b903a2)) (q (w 0x2c00087cb0fc2 0x2c53e407f8022 0x324008409d8022 0x2a5c3ae407f80fe) (w 0xc40838782816f 0x3403f860d0026 0x1aa436a844c818f 0xed43b8831318d6)))) (q (q (q (w 0x23ac0048371074e 0x209405984050732 0x1e2406387e90ff6 0x43068a7f017a) (w 0x5c05c807f0022 0x171c4838aee818f 0x5c0598017018e 0x2445d8a248193)) (q (w 0x32448c8623017a 0x231403f80170172 0x33600b80b3087a 0x30e43cf80d11e1d) (w 0x2f6c21a86550222 0x175c2f384390dea 0x24643fc89b11176 0x1ffc004891500ce))) (q (q (w 0x2e400883990fc2 0x2bc00082d10a6a 0x5c06380c91232 0x33e006807f019a) (w 0xac470f86b30bd9 0x26c445d85d70dea 0x1e0c004807700ce 0x246406380b9019e)) (q (w 0x33429a80170192 0x5c059800d00fe 0x15403880988193 0x5c05c800b0116) (w 0x32400087fb0fd2 0x2962045c0c70022 0x1a8a066c1c318b2 0x33e27d8c770226))))) (q (q (q (q (w 0x2efc13285d71c3d 0x33c1588049020a 0x57404584fd019a 0x3243f487fb1066) (w 0x2c000807f018e 0x182a024c00d0022 0x1d141b586550dca 0x151c30f8d4d0f3e)) (q (w 0x43f087cd0ff2 0x44306800d0016 0x22e2a3873e80ff 0x31e00680010fde) (w 0xc4005809d0f95 0x4c0638010813b 0x20dc33b40c78092 0x2448385470492))) (q (q (w 0x430f86a90166 0x2e402480130022 0x276063800d013a 0x1a7421580c5042d) (w 0x9244f18293118e 0x20043ff85470f3e 0x4400580010fc2 0x2252062c00d0bca)) (q (w 0x2c00080c50116 0xc400680490022 0x1fc2e34031813a 0x4cc2cd8c6e80ff) (w 0x9241ed89ed0dd6 0x440008b13017a 0x1fc05c831507be 0xc4006801700f6)))) (q (q (q (w 0x3403d85c70092 0x31ba03dc0490062 0x2ee44e785610bf6 0x2a1c5128b971602) (w 0x29fc48c8623017a 0xf7c03d80170172 0x3402480110062 0x7bc5308e548063)) (q (w 0x427d8781153a 0x35fc29a80110016 0x1241ef8a5910be 0x1ee036800d0062) (w 0x387c09f855118ed 0x22f472a820303de 0x35fc52c807b042a 0x219c03683df0a6a))) (q (q (w 0x4400080490062 0x151c0844031801a 0x1261df860d05f6 0x20043ff85470101) (w 0x1e041df87830092 0x400680310016 0x30c039406d8022 0x1b43c8806b01f6)) (q (w 0x1e0c02485f111f2 0x34018800b0f02 0x2e5a008c0110002 0x22fc71d847515e2) (w 0x440a783df0da6 0xec3c080b9077e 0x2c000800d0062 0x7e4008c787001b)))))) (q (q (q (q (q (w 0x5a018c017017a 0x27440924049817a 0x17bc374862f0f0e 0x3b8a035c43d0d9a) (w 0x13403786bb1472 0x341e0873b053e 0x1ac3428782809b 0x342f786a9009a)) (q (w 0x4c2a580490f12 0x76c2ee406d802e 0x117403589eb094e 0x441e089cb1a22) (w 0x1e2430b85ef0dd2 0x3403684fb0092 0x290a036c0170026 0x994221807511a2))) (q (q (w 0x1b43c940738386 0x27e4222406d8f1a 0x1f8a03dc1d1119e 0x240a03fc00d171e) (w 0x4f411a8951055a 0x2f944e5858d088a 0x2c00883c1119e 0x20600981d10092)) (q (w 0x1634520408b80da 0x9da04ec3c103a2 0x290471385250d32 0x26441e089cb088a) (w 0x17bc4678be5046a 0x179400880c583a2 0x1243c480130116 0x1e343c9806d0016)))) (q (q (q (w 0x115c301878280db 0x134354862f00d6 0x343c480130bde 0xe2026c0490062) (w 0x1d431281691526 0x29fc05c8ca70c52 0xc4026883f0166 0x1b40068049002e)) (q (w 0xe600580c48063 0xe2026c0810061 0x4c02680110bca 0x1e4c01880490f12) (w 0x69428440318f1a 0x21e438c87030b2e 0x187c3048521078a 0x1ff440287690bd6))) (q (q (w 0x3400087e10fea 0x328c34f40398f12 0x1d5c75a8748809b 0x18243818521152a) (w 0x1ac723877a80d7 0x1e0c306805100a6 0x1e2400680010072 0x23ca01cc017017a)) (q (w 0xe4028c7550172 0x4a40184039802e 0x1b66d687f880d7 0x2066468cc10f0d) (w 0x10f436e806b0f12 0xe63c9800d0072 0x11bc525834909c5 0x8e2035c5f30e56))))) (q (q (q (q (w 0x1ac35487450932 0x1f343e58c9f0c3e 0x423780bd0c1a 0xc401c800d0016) (w 0x34723876a80d7 0x139c18783968117 0x12d406a8a7b145a 0x148c2c581c6818b)) (q (w 0x75c0ee85050ec2 0x14c34f84ed03b6 0x22c18b80c50492 0x5c306801300a2) (w 0x1e2401880010f06 0x1d1430487110e06 0x1ae006806b0bde 0x3140ee89450d3d))) (q (q (w 0x1f5c3fe80510ee6 0x34005800100d6 0x1b43fa40518062 0xd32035c00d0002) (w 0x1ac004803700b2 0x2cc05e87890e62 0x1b743aa806f0172 0xe4373800d087a)) (q (w 0x115c4fc877680b3 0x1d9c30e81dd182a 0x43f087e30fce 0x1b62f78719001a) (w 0x1a0a02fc0b300bd 0x34000876b16ca 0x1e9469d876e8117 0x2e402f808b1b5a)))) (q (q (q (w 0x2f43c4806d00d6 0x10f436e801700b2 0x1e4c3c780510072 0x2bba028c9190073) (w 0xa9202cc0b30cae 0x92402985d903ba 0x17c432a86b30002 0x10f437285ef0e8a)) (q (w 0x23c45a81b880a7 0x1d5401b804119f2 0x14c3b3404180ea 0xbc4421405383ba) (w 0x10402987ef1056 0x70c13280b30886 0x94c124869f05ea 0xc453f800100b2))) (q (q (w 0x195400b80510072 0x1b942f787450be2 0x102018c00d087a 0x140c36d40398a86) (w 0x1da454487050506 0x1e0c44c8be48083 0x2cc0048e190f26 0xc400b80130172)) (q (w 0x14e5be878280a3 0x12c43f7405f8062 0x4c028835300be 0x1ff2018c0310002) (w 0x440087f50082 0x140c0d64041801a 0x1d9c60a805b0db6 0x14600687e30fd6))))))))) (q (q (q (q (q (q (q (q (w 0xbec00082490919 0x1e4c00b803100b2 0x1fb40ee89b48063 0x17e00687e30ece) (w 0x1ae3b48a8914f1 0x1e4c01880530025 0x1e7c30587f88063 0x43f08545134a)) (q (w 0x1d9c04f87ec80a7 0x8a036c00d0fc6 0x447840238172 0x8c3c0408b8062) (w 0xc2c04a40238016 0xdc684858512ba 0x29344388bc311a2 0x27e03787550172))) (q (q (w 0x2694062c05902b5 0xb7a063c00b0f02 0x1b04188825f1a86 0x81c50f803919f2) (w 0x234c12482d30532 0x269406386070f06 0x27c27b80590012 0x1d5403780b30186)) (q (w 0x2e4011803b0002 0x8e00580310f02 0x13cc1318015011d 0x104c3408265040e) (w 0x1e0c2f786a91422 0x18c50d80370186 0x2e400080b30012 0x8c009800b0f02)))) (q (q (q (w 0x8e02c8b6c802b 0x1e0402c8b6d0025 0xe600a80310016 0x1d7c3c385210e09) (w 0x18243658a030f1e 0x54018800d0de2 0x1ecc5f440158072 0x21c41c186c08073)) (q (w 0x23e3aa883f00de 0x24043be80f307c1 0x10f430386e511a6 0x2e473986f114fe) (w 0x2c0188781134a 0x1ed41328038813f 0x1e0c12480398be2 0x23c04f801303a2))) (q (q (w 0x5400080b91ce6 0x22c04fc00b0f02 0x8e01182fa8117 0x34000806b0fe9) (w 0x994392888080d7 0xc4c28d851f1426 0x10f436e860d191a 0x2c01887810de2)) (q (w 0x31c3d9806c818f 0x15414181ab0226 0x2db405980090d2a 0x255c47486cb00d6) (w 0x8c1a980b90c12 0x2c3c080150116 0x56000809f0062 0x29fc02f82b10071))))) (q (q (q (q (w 0x8c1a980150026 0xc43c08001013e 0x1d7200ac7930016 0x1e2c011c45119fa) (w 0x2450d80c300bf 0x940f886f10166 0x2c3c080150172 0xf9c048406d8062)) (q (w 0x17fc300815108e6 0xf9c67c80948117 0x286c01b808b0bae 0x7c4059800900c6) (w 0x38d201bc0b90a8a 0x912045c5d70bf2 0xdc045841904ba 0x1e040f8803b00da))) (q (q (w 0xc400a80250016 0x286c061802280db 0x104c3c582650dfe 0x234c48086a900a6) (w 0x10f430385ef0dca 0x1e0404781f10de2 0x942a282490016 0x4143c840238002)) (q (w 0x94c132878303a2 0x9240118a7f006e 0x1e4c03684fd011e 0x3400081f10a8a) (w 0x54012800b0f02 0x3bc412340238062 0x36d41fb8c110726 0x14e7298d3d0166)))) (q (q (q (w 0x1b600580590f01 0x10417982b100a1 0x14c132800106a6 0x8c012800b0f02) (w 0x182436588e912ae 0x5401885ef0d52 0x1063c9806d001a 0x23a436586a700d5)) (q (w 0x187c30486a90e32 0x43c9805906a6 0x8c02982650f06 0x2c3c08015004a) (w 0x56020800d0062 0x54020cb6d0f09 0x5601880010046 0x250c1588e5d0d49))) (q (q (w 0x221434f40238962 0xb84088403185ea 0x1b4441f86e709f6 0x14d400587811b4a) (w 0x1d743c54051802a 0x5405f869a80d7 0x23e2d089728117 0x52403785490115)) (q (w 0x107a045c017002a 0x2462f7800d0dd2 0x337204ac08b0c1a 0x18bc3c283b70b22) (w 0x540008d450f06 0x27e00b80bd001a 0x2cf41ff893d0a09 0x250c18b86a508ca)))))) (q (q (q (q (q (w 0x20c44a688330562 0x1fa43fd880b1072 0x405e8789013e 0x17bc3a286a9002e) (w 0x3430487110e06 0x8a045c08b012a 0x1aa43748745098e 0x1f543e787df0c3e)) (q (w 0x2c00087cd0f96 0x2e40be4023801a 0x108c35c40958f2e 0x17142d883371826) (w 0x8342e584b10562 0x20cc0ae855906b2 0x202c41c8831129a 0x1cdc00087e90ff6))) (q (q (w 0x1c4438185ef0e8a 0x342f9872b0c12 0x1dd449387aa813f 0x183404a809e817f) (w 0x8a04fc08b0046 0x14ec4194023812a 0x202c4128089129a 0x5400087e90ff6)) (q (w 0x1c442f787450d52 0x27c011800d0c12 0x2f430b40238116 0xe0c394408989f6) (w 0x5c044883f0172 0x1df2011c023001a 0x1e0c47f8ee10722 0x39cc05e8d450f1a)))) (q (q (q (w 0x1d92044c0170172 0x43e687cb130a 0x3b64494408b8016 0x343c380bd0f12) (w 0x26143bd408b8116 0x224009808b0fe6 0x26143b8408b8046 0x22404587e90ff6)) (q (w 0x1ad2011c0230002 0x403f8ea116ca 0x21c3be407f801a 0x1a92043c7830f16) (w 0x1d1424c80010492 0x1e0472a85ef0d2e 0x226011800b002a 0x1a5c04483e10f61))) (q (q (w 0x10f43a286550dca 0x1e044d285ef0be2 0xfc48f40898016 0x2d1c2728d0b0012) (w 0x3540598a3909ce 0x12bc0c58578807f 0x7542e584170b86 0x1e3c3c3875f0f12)) (q (w 0x9cc3c1877d017a 0xbd434f803104e2 0x18243a287030492 0x161c00680010bde) (w 0x5c02c80130112 0x12d401f4031802a 0x24c34f403f802a 0x4c04480010492))))) (q (q (q (q (w 0x8c00b8031007e 0x31400b40238f2e 0x31ac3af40238046 0x4c3c185ef0d52) (w 0x8e01180890063 0x28343b7887d0ec1 0x2db2044c5f111f2 0x4c012808b8162)) (q (w 0x27e011801500da 0x202062c0250045 0x2b5c3c340c78dba 0x171410984a30942) (w 0x172c158878b06ce 0x1b743a28c8d001a 0x9c000836b0bde 0x1bc405c80090f06))) (q (q (w 0x31401f80130166 0x27c00580230f02 0x1d4467c403f8f2e 0x1e0401d83f113be) (w 0x402080150016 0x284062803f0046 0x1d7c68d878e8047 0x1b742da403f8f0e)) (q (w 0x16c01f409f887a 0x2470c80110ebe 0x1e2400686090d96 0x16c3068098807f) (w 0x36b470c875f104a 0x1fec40588310012 0x421e86dd007e 0x2f43c4800d0166)))) (q (q (q (w 0x343c23b85de807f 0x13ec2ad8abf0692 0x14d40048e1903ca 0xc5400080bd007e) (w 0x5c0598023002a 0x5c05c806d001a 0x152401585a2807f 0x279429b83b70292)) (q (w 0x940088015001a 0x142a008c03f099e 0x290c08988d1129a 0x1c0c0e182650922) (w 0x182403a869f05ea 0x1e2400482af062e 0x1fa440587a71062 0x9405e87fb0166))) (q (q (w 0x5c05c800d0002 0x52008c011007e 0xae00880230da6 0x1e7c3fc870f0495) (w 0xbd2036c0010fc2 0x924036869f00e6 0x10f437287890002 0x5c059802b0092)) (q (w 0xae01585c7007e 0x4401580b10081 0x14401f80150002 0x8fc26040118046) (w 0x5437586010952 0x202c4e487a08057 0xac22b867100a3 0x1e2412482f504ca))))))) (q (q (q (q (q (q (w 0x4c00680010092 0x8c01f8011002e 0xac22b809e80e7 0x3a7a03aca6f001a) (w 0x14144e981ab0ada 0x1ffc54485eb12de 0x1fd43fe806513ee 0x17c447c80150002)) (q (w 0x3430487030d96 0x115c22540658f12 0x1dcc3b5802b062e 0x1a7c17a81cf04ca) (w 0x1243c480650492 0xfc00081f10c1a 0x10f436e8073002e 0xae00680110046))) (q (q (w 0x1f8a024c06d0f11 0x122032c00d00fe 0xac05e878900ea 0xfc000843d0dca) (w 0x4600b80230022 0x1b4c015c0c70879 0x3400886f1004a 0x87a008c0150046)) (q (w 0x3430684fb017a 0x1b600a80110046 0x87c34f855b0cb9 0x402482490b8e) (w 0x10f43728015001a 0x4400b806d017a 0x22f2024c023007e 0x38ec369861319e6)))) (q (q (q (w 0x4429a8049004a 0x4600a8023007e 0x25400b40239232 0x1a5c018403f8f1a) (w 0x23a018c01700b2 0x124405984430246 0x1a7c17a81c304ca 0x5453f80010492)) (q (w 0x4400b80310026 0x2fc0ae80888093 0x11e2032c0650f06 0x4bc2748ab719e6) (w 0x1240328e5507e2 0x3401180310026 0x54008803f14fe 0x8c34b8090807f))) (q (q (w 0x410e4049802e 0x5c00a803f0022 0x4453f406d8092 0x1cc04383ce80e7) (w 0x1b40118049001a 0xc410e40498026 0x5c00a803f0022 0xfc4070403f8002)) (q (w 0x92401f80650d3e 0x29fc00080130062 0x4400a80491232 0x2d8a01fc0250063) (w 0x17c436688f9011a 0x1ffc3b48a8906d6 0x3400087f50ff2 0x1e040498038801b))))) (q (q (q (q (w 0x343c182b10016 0x8c02c86970f06 0x2c018878114fe 0xfc44ef400d8022) (w 0xc40068cf90076 0x2db400a803f0046 0x36018800d0026 0x16ec05985a10885)) (q (w 0x12c428681c304ca 0x8c0578013004a 0x5400b801114fe 0x1e0c00685ef0d52) (w 0xc403087828063 0x940088a7f0016 0x8e0118013001a 0x962d0851d0221))) (q (q (w 0x1eda018c0b30885 0xc41328001062a 0x8c53f80af004a 0x4400b89190026) (w 0x4c0458015001a 0x3400a8023062a 0x19540ae8bac804b 0x17c405f8139038a)) (q (w 0xda018c2f50d3e 0xc617a803104ca 0xdc27485fb14c1 0xc471d8b6d07e2) (w 0x29fc009800b0f06 0x9240088025002e 0x540068023062a 0x2e14780018002)))) (q (q (q (w 0x25ba006c6110001 0x4641988310e8e 0x2009c60f0001 0x37c000401581c6) (w 0x8e0698000802f 0x2012c0db0001 0xa9c0004031858e 0xe66778000806f)) (q (w 0x2019c0330001 0x5b4000403f858a 0x16616580008093 0x2030c9130001) (w 0x309c0004065958a 0x1ce674800080db 0x203ac22b0001 0x10dc000407f81ae))) (q (q (w 0x22606c8000810f 0x2045c41d0001 0x319c000408d9812 0x2466fb8000811f) (w 0x204acbe10001 0x13c00040998abe 0x1e603c8000809f 0x204fcc690001)) (q (w 0x2c0b240a1870a 0x2be70880008017 0x2058c5270001 0x242400040bf825a) (w 0x61108000818b 0x200441a87330f59 0x1464e58050818f 0xde4202840108cd)))))) (q (q (q (q (q (w 0x3261aa8377121a 0x13b403388590765 0xf64010802e80cf 0xbe058899500f2) (w 0x1e64ad8d4511fd 0x2bba017c097005d 0xe204bc017004a 0x256c03540cd8102)) (q (w 0x332068c789019f 0x169c21e86dd001a 0x332069c0b10f12 0x54017843d0dba) (w 0xbe058878901a6 0x33601f81e10605 0x34a06ac9b50ed1 0x212a017c02f012e))) (q (q (w 0x25e3ed880112fe 0x1aaa069c03f0221 0x1f343e9876503ba 0x200406a87f481af) (w 0x8a43c540d58ffe 0x1cc0538a3c81b3 0x2540888e81064e 0x4c01c84fb0362)) (q (w 0x2fc01c4095805e 0x2fe0178033014f 0x40f0803f1cd5 0xbc05f86d70072) (w 0x43c053403f8162 0xfe017803f01b7 0x42c06ec08d00e5 0x2654192807281bf)))) (q (q (q (w 0xa844f9809681c3 0x35a04bc5ef0d52 0x1e4c363879704aa 0x25c1548037040e) (w 0x17cc3278b430226 0x1d5400984fb001a 0xfc06f877d0216 0xbc05f80b10002)) (q (w 0x4c5b6823c812f 0x1d5403987970552 0x2c400080df012e 0xe401780bf007e) (w 0x2201fc02f01b6 0x5c01780330d6e 0xfc0538017804a 0x3340004025805e))) (q (q (w 0x1d1a01fc02f0162 0x1f140ee859505fa 0x23143aa829f0f26 0x3fc2f78719087a) (w 0x1bc0454097801a 0x180431b84e280df 0x1802045cd3d08e6 0xa1c045863101b2)) (q (w 0x25c21e86dd001a 0x1bc01280e10026 0x42c0198017007e 0xbc0588001021e) (w 0x77412a87648117 0xb43bb409785d2 0x1e140268949012e 0x22c01b82070f26))))) (q (q (q (q (w 0x44c38c864f01ba 0x13ec65385ef0be6 0x942f284fd0026 0x5c07086b70216) (w 0x1bc01f810f0066 0x9601780b10002 0x9403980590081 0xcc00b803f00de)) (q (w 0x2c40178001021e 0xbd44b840258072 0x1e0201fc2a900b2 0xfc01b820704aa) (w 0x342f886930d8e 0xc9c6ca81130f2e 0xfe05880010066 0x1640068b6d12e1))) (q (q (w 0x33401f80730552 0x5c03780950f2e 0xbc000810f0066 0x5e01c80250162) (w 0x4c4ca84fb0039 0x2c400080330c4a 0xe40178017107e 0x25e44ac8c728003)) (q (w 0xf241a58828802f 0x9634485fe803b 0x952017c02d1075 0x164a019c20b04d2) (w 0x23a40d5403f8a3e 0xe6c4d6404d8c12 0x23a037c92b03a2 0x70c4b6825904ca)))) (q (q (q (w 0x46c2f9864f0d5e 0x18243818ec90a3e 0x17bc354806e80e7 0xb2037c5f111f2) (w 0x17bc4678be50e32 0x23fc33a8e268117 0x15d430d800b0e8e 0x20740cc866b0a8a)) (q (w 0xb415d89490eea 0x233c5f281d1046a 0x1c642f888f90bca 0x18fa005c0010bde) (w 0x99404c8133021a 0x12a016c001119e 0x434430404b87c6 0x23e04c84690266))) (q (q (w 0x25641c8967105d 0x25e07d80190105 0x20644e5845700f5 0x1ee403881f0fee) (w 0x181428f82ed0a7d 0xfbc16e8a3704ca 0x1c6400680ff12b6 0x42f885ef0d66)) (q (w 0x4c27d80bb0776 0x5fc09840a78f12 0x13ec00080b1994e 0x29e05384410026) (w 0x13ec053801f02e1 0x290475a401f8026 0x1c6425d8a890b2a 0xd4c2f7804d0f1a)))))))) (q (q (q (q (q (w 0x1ee401b404d853e 0x28dc026860102a6 0x1ddc15482650bca 0xfbc1a980ff06fa) (w 0x13f44c08007001a 0x4c27d801f0002 0x1c6c3c9404d8176 0x5fc1d5851f0a7e)) (q (w 0x13ec02685ef0e32 0x400f83530026 0x1e340288792803f 0x8641a28a8508ae) (w 0xeec16e8265016a 0x20ca026c5f10d66 0x202c3ea80518d9e 0x2f94467802f06c6))) (q (q (w 0x1343c4879303a2 0x10f42f2800d01fe 0x7c00985ef0e32 0x1b24300404d8002) (w 0x29e03a87b9021a 0x99401b8abb000e 0xdf42fe81530552 0x7c00680ff0862)) (q (w 0x2fe000804d06a6 0xaa413280a7006d 0x10c41be85fd02a6 0x2fc002800d01fe) (w 0x400f804d06a6 0x39f46888222800b 0x10f406388c517ca 0x54011895b01fe)))) (q (q (q (w 0x1600080050186 0x934042800b0f25 0x3ad40cc400b804e 0x8d40c084bb00b6) (w 0xdf417c86a3035a 0x2c1a9829f0f8a 0x21c07f8ca70226 0x17940048013001a)) (q (w 0x1acc21e88c509fa 0x17c447c85ef0e32 0x2e40008005017a 0x12a2005c0050166) (w 0x13c04c863f021a 0x7e70c82dd04ca 0x1ec01684c51069 0x2400f829f0f8a))) (q (q (w 0x1b3405e800d01fe 0x1acc059843d118a 0x4002800b0be2 0x2522002c0050172) (w 0x13f405780130116 0x2e3c981d10d3e 0x340f1808b1065 0x1e140e8800b0026)) (q (w 0x13f42f280010f26 0x1743c9400b800a 0x9e00b86a2803f 0x3182016c0af003d) (w 0x13601b80750f72 0x9940268153004d 0xd4c1be85fd0552 0x1e140068621005a))))) (q (q (w 0x10f42f888c50d66 0x266c00580050002 0x18ec18e806e804f 0x78c63987d51066) (w 0x4c006802f005a 0x2f940e888cf046a 0x17bc35987190f0a 0x405a87890be2)) (q (w 0x26c00580050bca 0x25aa005c0270f26 0x84013c013001a 0xb6001802180fa) (w 0x2c0050016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(2,616566683378302390866474328096),(6,219),(7,871582331249567648130047606816),(8,72544183289055313868357674),(9,235),(10,1794203),(11,58490900162361300769442754117562064928),(13,1581239),(14,70730203930500014126538812),(15,11806997156850951381024),(16,13892665479),(17,1286299),(18,9187523503130267779187),(19,113812742193290),(20,544998783340732503),(21,1035947774888009815),(22,1695879),(24,12953559197),(25,11437526324480443850790),(27,103366039781530),(28,114),(29,1761313),(31,1657452763561164848),(32,105563586428961),(33,15101255872),(34,9150404777818888462368),(35,936862535705043083),(36,11611234443),(37,72845418363030383189123208),(39,16711606451),(40,4746638479152508505159982834442287),(41,616566683415258930510134747280),(43,75264524570040276549542003),(44,12684992669),(47,1013429770644021274),(48,1269894),(50,120959232352404),(51,7261699395936068790379283141714023),(53,981847946860093466),(54,1286286),(57,4888640128753352159624539895357454),(58,6936795525814429106322),(60,74961665939354407691624480),(63,869292596027170963),(64,12618608894192221315159),(65,7600707155339020124207),(68,824258249020907659),(70,12684951709),(71,616566985831082195159677296687),(72,12953428113),(73,79169199677487),(74,106394622720074098663948320),(75,927826195298467887),(76,136901547188390),(78,34155917976796909860675616),(79,16711688373),(80,869298094256504986),(82,118211392356441),(85,1728719),(86,869294244422115472),(87,13892821137),(88,616563963369094326633490333743),(91,4422040709723499891452750527463450),(98,1695883),(99,72543814182999670240051226),(100,38884340944647753664966418309413806152),(101,113809990762630),(103,8265123215510271090714),(104,8265123247398859989018),(105,106115557130408),(106,72544183180951332571316272),(118,12618509808948608696407),(119,846775696529506443),(124,1013427026764472460),(144,8855446040868395819055),(148,1843415),(166,136903694803081),(175,2332742051094473960094833853136902),(176,100065894088737),(177,75263749811297729922900116),(185,132505044304017),(188,1053936882281431087),(196,114861530536284879497953360),(202,108203325485551235583762470),(222,75264524655623514420158579),(241,1080983767000817696),(243,70730646958599258543751206),(247,7084346956007787855919),(253,8892384612299746959553),(254,1121528812259319953),(268,9187460449436949430387),(271,75264524642109967228846195),(273,1008911880117026877),(285,4243233075995502854223),(311,7261870236195257180381788319965222),(321,91280983579209279060885518),(335,1080987069696835665),(353,7140002459412134470337658932871200),(362,12987052816778924843040),(365,569518312498405754068088193139),(369,8043600134497370824751),(370,85768417288283),(378,35738154893344),(381,1499200),(382,1585386922112057376),(388,9150666030585996247087),(394,136905372737693),(419,7896134311184134438959),(425,1080969473349263407),(433,15828387399013956853792),(437,28724166703),(445,74962034905763282190729423),(446,8855085709465080946720),(458,8855306451275012505647),(466,1504245711217672206),(469,8560329705972183662639),(477,14429692049),(479,15033958433),(503,8523413684433464639535),(505,69823804979453883109654575),(521,11806425149670160793647),(542,428),(568,1121528812796452979),(597,75264524642109965081051183),(604,123709555335325),(606,123160135155868),(607,12987016787981636993041),(634,5839142982),(637,15705333875),(674,136904298438801),(675,136904298848413),(690,75264524655623515695136815),(704,644071375254192175),(727,8539508527291192037313336746631223),(732,1053939631060500527),(759,413),(760,432),(761,420),(771,416),(791,53332220182560),(797,517972787932479526),(809,53332488618016),(821,6125540257300004097690147737665578),(830,1121523313761656947),(841,3547447),(847,35738154827808),(857,3547457),(861,981897974974750798),(867,136352328237113),(870,3514703),(878,3514711),(888,704545),(892,9150666050926625734753),(896,3449191),(905,12987489725869653237792),(912,109412029908202684592807978),(916,12282052742),(919,292764765259038737),(921,436884900130562074),(922,74962293200719307437867208),(929,136903694753961),(942,517964540790104090),(955,35737886392352),(983,114363102224523),(988,1103481976277581939),(995,117660697378950),(1058,15436816583),(1063,123155772473377),(1066,14832836817),(1080,1499274),(1085,8855473062466563088465),(1106,7637848342013284106256),(1109,1085481323408703627),(1110,35737349390365),(1122,3514721),(1127,508942495779250208),(1142,113809252540550),(1148,3547439),(1151,53332488683552),(1155,14698537099),(1160,1441187618644819997),(1176,66528171720760),(1179,123708951339206),(1190,8634112177563386011744),(1194,12987016787981905428497),(1197,123159933321309),(1201,1116992767508480032),(1215,11806461178467179749408),(1216,14429536390),(1217,1761418),(1229,117659959181446),(1236,579425458335449234233570484240),(1243,96718529974000387191210001),(1251,3416427),(1259,11142342363015744405542),(1260,1657386792460615728),(1270,136904298930380),(1277,9187577558973267247304),(1278,114905475416096),(1290,69521389070625237620080840),(1291,648554084227735584),(1293,10335953035),(1295,136354543091917),(1309,1585390228767113248),(1334,1085494518957400233),(1346,8486475169637500305608),(1347,8486466158589753508040),(1356,1121523315976634537),(1373,12013617286),(1382,8634058125577939419334),(1411,9799082127),(1452,1085496168560730313),(1457,12322906976431257542670),(1462,85771571175457),(1463,136903762043084),(1485,13892796561),(1487,616564870211051010642616639692),(1489,103371422700298190545748056),(1493,13208413748962376736809),(1500,1085496168627699915),(1522,508942496047685664),(1530,1013429227197423765),(1531,119854485659731),(1537,1116998822675218600),(1563,66498447057536491931697290),(1579,9150666050929376960608),(1582,1121528812863561843),(1590,14362787979),(1593,8486511180284925698087),(1594,1085496166949920910),(1606,1540350927046369350),(1619,8523413693231168536710),(1640,8301976199303757439023),(1645,119857237205085),(1660,123709689503900),(1661,136902151110825),(1679,1103505618395398300),(1686,1035913683047817277),(1698,136354475982937),(1706,123709554925713),(1716,1711429987989159996),(1719,7600761199081552486428),(1744,132506252345520),(1765,8265123242997524987979),(1804,10537279627),(1817,106115490021547),(1869,981863890114289680),(1887,1053962166686457949),(1909,136902151053457),(1930,1085496168560468137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2e3fd80b70ff1 0x1d745f282bd0f49 0x1e244ad80c70016 0x5401180c30176) (w 0x16000800500c2 0x9844eb8153006d 0xaa413280990226 0x23e40008be5119e)) (q (w 0x143c287930be2 0xefc00280b900c2 0x1e140228792800b 0xbec017c0050002) (w 0x20240148806808b 0x1be427e809d102a 0x1400080bd0f1a 0x1e4c0068045005e))) (q (q (w 0x205c05782e4808b 0x13f41d980ed114a 0x23fc25f86f9076e 0x1dc6a28ba30c5e) (w 0x1b7446280bd0e52 0x1140068005087a 0xa440f4045805e 0x2f441a884b1056)) (q (w 0xbc002800d008a 0x161df802f0172 0x1e2a014c5650001 0x3a6c1e1805b16c6) (w 0x1aec66d8ebf1c32 0x35ba017c43d0d9a 0x10cc07882651222 0xb6c03180350432)))) (q (q (q (w 0x115c07d8a15150a 0x11c401788ff0ca6 0x17c435980130f0a 0x4c27d80290f1a) (w 0x3400280010012 0x144418402f9336 0xaa022c80b0faa 0x4c27d802b8052)) (q (w 0xbc05a8789001a 0x24443c2402f800a 0x1b1c38983bb0efa 0x17c4359843d118a) (w 0x88a026c02f001a 0x26dc4bf87710776 0x13441c87fb0faa 0xbc2f886b30002))) (q (q (w 0x34171404d9336 0xbc05a8d450f12 0xb8a017c001009a 0x12026c7891a8a) (w 0x1e2400684fb0056 0x13401780130176 0xbc000800d0176 0x14670c8078805f)) (q (w 0x1fea02ec0bd005d 0xbd44ad85a313fa 0xaa402c8197033e 0x21c40888049006e) (w 0x99413d8281009e 0x13ec000821f011e 0x140178013001a 0x144389405980ba))))) (q (q (q (q (w 0x2cc6a280091746 0x16421e88c50dba 0x2e4017800d00ba 0x90c0b1402f805e) (w 0x534025811100ae 0x12f4188873503fa 0x2d40048907008e 0x5cc190884508a6)) (q (w 0xfcc057807107c6 0x15a023c00109f6 0x1243d7811107aa 0x18143dc8541006e) (w 0x1a7c13282a90c02 0x244d481cf0e5e 0x13ec1f98313108a 0x260a024c0b50002))) (q (q (w 0x12422a8b6f1156 0x4c00280470f0a 0x1e12024c02f0156 0x11c02486c7142e) (w 0xbc00980050002 0x13d40068bf6808f 0x1263c481730626 0x9e63a8333004d)) (q (w 0x16e40f78197006d 0x2ee41c685410b46 0x12e1998acd150e 0x12c1858b9f18b9) (w 0x1c0548a3b076e 0x13ec00080290182 0x11c024843d118a 0xbc009800d000a)))) (q (q (q (w 0x1b1c4988094800b 0x231400680051a8a 0xbc0168047087a 0xbc0628870800b) (w 0x1ccc3d24005800a 0xb64ad875d104a 0xbe05d80610009 0x30c3c4802d0015)) (q (w 0xbc00280150046 0x4844ec4005877e 0x2c1c07d400b906a 0x27c06980a0805b) (w 0x1c64389800a805f 0xa7c21e85ef118a 0x1e44000800d005a 0x7fc601400b8026))) (q (q (w 0x16c1d240478036 0x1c4c40587711b96 0x10f436688c5008e 0xa41898f15001a) (w 0x13ec00d800b07de 0x1400987910002 0xa140a580248017 0xf40178cfb0e86)) (q (w 0x1400480fb013e 0x8ec18d815e804b 0x18ec01987211756 0x31cc418894d1072) (w 0x1c4c40587d5104a 0x271c0168025001a 0x181c46286930e02 0x2c21e85f10be6)))))) (q (q (q (q (q (w 0x4c3c880010036 0x112005c0b5000a 0x1343c484fb0162 0x400680050036) (w 0x940158362804b 0x1e2421e800d009a 0x400984fb0016 0x3ea005c0050036)) (q (w 0xc04b802580d2 0x184005c0010016 0x5401180d10176 0x21ea005c00b0186) (w 0x3c329845704de 0x17c4349843d118a 0x1d2014c5f30e02 0x35a40a9809f0552))) (q (q (w 0x1d140148011106a 0xb0c00b895b0bde 0x6c3c8843d118a 0x25540ca877a8023) (w 0x3e00780a50f26 0x440078c5703cd 0x10f4462895b002e 0x6c3c885f30e02)) (q (w 0x427d83f3001a 0x32c5cd80130036 0x3e002800b0176 0x2941db88ed00cd) (w 0x17cc38088ff0ca6 0x32c4ad800f0f1a 0x4c05d800d0f22 0x182007c0b50016)))) (q (q (q (w 0x31b2007c00f0176 0x3c3e340118036 0x1cc3c94017800a 0x1d7c3c7878112aa) (w 0x6c3c885ef0dd2 0x2a6425581e28053 0xae47f84571a8a 0x126466d80a300c9)) (q (w 0x2e6c3c6802b005b 0x4c00084fb0016 0x1400b801b001e 0x3243c5402b801a) (w 0xedc02a845d0762 0xbf401488ff05aa 0xb43c485ef0dd2 0x5c006802b0f1a))) (q (q (w 0x4400080131736 0x84002800b001e 0x3c00580050022 0x5401180ce8017) (w 0x3c3c4800b0186 0x3bac04881108017 0x31b40268097013e 0x4006803b0036)) (q (w 0x1fa007c00b000a 0x4601880ad1c66 0x2aec00d8161109e 0x6400780c51736) (w 0x16005800501f6 0x256c061806b0de1 0x2c00280150046 0x2e22b85ae800b))))) (q (q (q (q (w 0x3e06080430009 0x33e419783ef0101 0x5e3c4843d0dba 0x1e042a2800b1aa9) (w 0x17cc00684fb002e 0x400280b50f12 0x3c00380970017 0x222007c0010026)) (q (w 0x1df433580ef02a6 0xaa412688ad0576 0x13f40404023846a 0x1ddc3c4800d0046) (w 0x286c1a980d506fa 0x17c447c843d0dba 0x24c45640238086 0xf401b40298efa))) (q (q (w 0x984014806d011a 0xa65368ca71436 0x1e24014800d0101 0x10f436e80230f0a) (w 0x3c02184fb0012 0x2cc00080050026 0x314004400f801e 0x8e05a8009801e)) (q (w 0x1a7c01385811a59 0x15943af81cf0f02 0x42a38785003e 0x140078b9b09f6) (w 0x17c43598009000e 0x3682003c0230026 0x258c0e1835319a2 0x2e6c00080070f0a)))) (q (q (q (w 0x22003c005001e 0x25a003c0070166 0x9400180010042 0x260400b4003800e) (w 0x5e401b800d0062 0x2e6c50d80911576 0x3ec00c801b0002 0x1e00984fb000a)) (q (w 0x13a2004c1290009 0xeac1ca83a90bf6 0x3e00d867d07de 0x24dc4f68d1f13f5) (w 0x33e4000800f0666 0x6f40fd400f800a 0x3e27d8005001e 0x742528189108d))) (q (q (w 0x1e2c15487190e8a 0x1e4c184877d0bde 0x3c1bd83b707be 0xd1c0548011001a) (w 0x4c00380090182 0x3ec00c801b0002 0x2c0b04007800a 0xc07d80710032)) (q (w 0x286c4388013000e 0x104c13280528013 0x143c9878516da 0xdc15485f10d66) (w 0xf401d8c6d009e 0x2400080190106 0x2e003800301f6 0x1400583150081))))))) (q (q (q (w 0x2e00380030012 0x44c2b7803f0a31 0x1e4c1a982830f22 0x23407c400f80aa) (w 0x287c3c2831116da 0xc4c0078a6d16b2 0x31b40058081191a 0xec00684fb000a)) (q (w 0x2400c8083006a 0x23e41b586dd01f6 0x42f787190be2 0x1c00186f10026) (w 0x21545fa8c368003 0x151c25c8a1f06f6 0x2401d80050082 0xc00080c5001a))) (w 0x1e22000c013000e 0x5400280c300be 0xe400281290002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h12 h55 h59 h61 h75 h76 h79 h80 h95 h123 h125 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4075,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1229,Z2070,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u79 Z346 79),Z1429,Z2283,Z3542⟩,⟨Z793,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2598,Z3787⟩,⟨(R u18 Z1081 18),(R u34 Z1916 34),(R (R Z2801 u114 114) u126 126),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4121,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1273,Z2117,(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u1 Z426 1),Z1481,(R u62 Z2335 62),Z3594⟩,⟨(R Z941 u17 17),Z1777,Z2652,Z3830⟩,⟨Z1129,(R Z1982 u55 55),(R (R Z2907 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4156,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1325 82),Z2170,Z3317⟩,⟨(R (R u75 Z562 75) u76 76),(R u62 Z1520 62),(R Z2380 u126 126),Z3661⟩,⟨(R u82 Z998 82),(R u98 Z1826 98),Z2691,Z3866⟩,⟨(R (R Z1181 u95 95) u119 119),Z2019,Z2947,Z4028⟩⟩,⟨⟨(R Z322 u15 15),(R u75 Z1381 75),Z2231,Z3488⟩,⟨(R u79 Z659 79),(R u63 Z1568 63),Z2472,Z3733⟩,⟨Z1043,(R Z1875 u33 33),(R u125 Z2735 125),Z3896⟩,⟨Z1210,Z2046,(R (R Z3016 u114 114) u126 126),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4104,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1236,Z2080,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z361,(R Z1443 u76 76),(R Z2300 u61 61),Z3560⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨(R u18 Z1088 18),(R u98 Z1932 98),Z2871,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4128,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1283 u81 81),(R u34 Z2132 34),(R u63 Z3246 63)⟩,⟨(R u75 (R u65 Z446 65) 75),Z1500,(R u62 Z2343 62),Z3614⟩,⟨Z960,Z1789,Z2656,Z3835⟩,⟨(R Z1151 u55 55),Z1991,Z2912,Z3955⟩⟩,⟨⟨⟨Z262,Z4162,Z262,Z262⟩,(R u82 Z1332 82),(R (R Z2193 u11 11) u59 59),Z3327⟩,⟨Z637,Z1532,(R u63 Z2394 63),Z3683⟩,⟨(R u82 Z1008 82),(R u98 Z1836 98),(R Z2699 u114 114),Z3875⟩,⟨Z1187,Z2027,Z2965,Z4032⟩⟩,⟨⟨(R u79 Z331 79),Z1398,Z2250,Z3496⟩,⟨Z675,Z1617,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3758⟩,⟨Z1052,Z1882,(R u125 Z2746 125),Z3903⟩,⟨Z1214,Z2053,Z3086,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1248,Z2093,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z401 u80 80),Z1452,(R u125 Z2310 125),Z3575⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630,Z3806⟩,⟨(R u82 Z1103 82),(R u98 Z1943 98),(R Z2880 u55 55),(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4135,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1290 18),(R u98 Z2151 98),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R (R Z509 u66 66) u76 76),(R u62 Z1504 62),Z2356,Z3618⟩,⟨(R Z964 u81 81),(R Z1795 u97 97),(R Z2671 u50 50),Z3848⟩,⟨Z1156,(R (R Z2008 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3959⟩⟩,⟨⟨Z288,Z1343,(R u75 Z2205 75),Z3335⟩,⟨(R u79 Z646 79),(R Z1548 u126 126),Z2448,Z3697⟩,⟨(R u82 Z1012 82),(R u98 Z1840 98),Z2719,Z3880⟩,⟨Z1191,Z2031,(R u62 Z2977 62),Z4039⟩⟩,⟨⟨(R u79 Z335 79),Z1407,Z2257,Z3517⟩,⟨(R Z719 u80 80),Z1627,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3762⟩,⟨Z1064,Z1894,Z2756,Z3909⟩,⟨Z1218,Z2057,(R Z3093 u59 59),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4115,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1262,(R Z2112 u97 97),(R u62 Z3196 62)⟩,⟨(R Z405 u80 80),(R Z1470 u61 61),Z2329,Z3587⟩,⟨Z934,Z1764,(R Z2644 u123 123),Z3826⟩,⟨(R u82 Z1114 82),Z1958,Z2898,Z3943⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4139,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1303 18),(R u98 Z2158 98),(R u63 Z3271 63)⟩,⟨(R u79 (R u75 Z555 75) 79),(R u62 Z1513 62),Z2370,Z3633⟩,⟨(R u18 Z981 18),(R u34 Z1802 34),Z2680,Z3859⟩,⟨(R Z1176 u95 95),Z2013,(R u125 Z2943 125),Z4022⟩⟩,⟨⟨Z307,(R (R Z1366 u11 11) u59 59),Z2224,Z3385⟩,⟨Z652,(R u63 Z1557 63),Z2458,Z3719⟩,⟨Z1032,Z1855,(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨Z1199,Z2042,Z2995,Z4045⟩⟩,⟨⟨Z342,Z1421,(R Z2273 u76 76),Z3536⟩,⟨(R Z723 u80 80),Z1631,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3771⟩,⟨(R Z1072 u81 81),Z1905,(R Z2776 u50 50),Z3915⟩,⟨Z1225,Z2063,Z3113,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1231,Z2074,(R Z3121 u123 123)⟩,⟨Z349,Z1433,Z2285,Z3543⟩,⟨Z797,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2604,Z3789⟩,⟨(R u18 Z1082 18),(R u34 Z1917 34),(R (R Z2804 u114 114) u126 126),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1274,(R u34 Z2122 34),(R u62 (R Z3201 u61 61) 62)⟩,⟨(R u75 (R u65 Z434 65) 75),(R u125 Z1482 125),(R u62 Z2337 62),Z3595⟩,⟨Z948,Z1778,Z2653,Z3831⟩,⟨Z1130,(R Z1983 u55 55),(R (R Z2909 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4158,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1328 82),Z2171,Z3318⟩,⟨Z618,Z1527,(R u63 Z2385 63),Z3670⟩,⟨(R u82 Z999 82),(R u98 Z1827 98),(R Z2695 u114 114),Z3868⟩,⟨Z1182,Z2020,(R u125 Z2955 125),Z4029⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1389 u95 95) u123 123),Z2235,Z3489⟩,⟨(R u79 Z660 79),(R u63 Z1571 63),(R (R Z2482 u111 111) u128 128),Z3735⟩,⟨(R Z1046 u17 17),(R Z1877 u33 33),Z2736,Z3900⟩,⟨Z1211,Z2047,(R (R Z3017 u114 114) u126 126),Z4053⟩⟩⟩,⟨⟨⟨⟨Z88,Z4105,Z88,Z88⟩,Z1239,Z2083,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z362,(R Z1444 u76 76),(R Z2302 u61 61),Z3561⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨(R u18 Z1089 18),(R u98 Z1936 98),Z2872,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1285 u81 81),(R u34 Z2134 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u75 (R u65 Z447 65) 75),Z1501,(R u62 Z2345 62),Z3615⟩,⟨Z961,Z1790,Z2664,Z3837⟩,⟨(R Z1153 u55 55),Z1997,Z2920,Z3956⟩⟩,⟨⟨⟨Z276,Z4163,Z276,Z276⟩,Z1337,(R (R Z2195 u11 11) u59 59),Z3328⟩,⟨Z638,Z1534,(R u63 Z2396 63),Z3684⟩,⟨(R u82 Z1009 82),(R u98 Z1837 98),Z2700,Z3876⟩,⟨Z1188,Z2028,(R u62 Z2966 62),Z4034⟩⟩,⟨⟨Z332,Z1399,Z2252,Z3498⟩,⟨Z694,Z1618,Z2488,Z3759⟩,⟨Z1053,Z1887,(R Z2749 u119 119),Z3906⟩,⟨Z1215,Z2054,Z3087,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1254,Z2102,(R (R u125 Z3175 125) u126 126)⟩,⟨Z402,Z1455,(R u125 Z2312 125),Z3579⟩,⟨Z917,Z1746,Z2636,Z3813⟩,⟨(R u82 Z1107 82),(R u98 Z1944 98),(R Z2881 u55 55),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1297 18),(R u98 Z2152 98),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u79 (R u75 Z550 75) 79),(R u62 Z1507 62),Z2357,Z3619⟩,⟨(R Z966 u81 81),(R Z1796 u97 97),(R Z2673 u50 50),Z3849⟩,⟨Z1158,(R (R Z2009 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z4017⟩⟩,⟨⟨(R Z296 u66 66),(R Z1362 u11 11),(R u75 Z2211 75),Z3337⟩,⟨(R u79 Z647 79),(R Z1549 u126 126),Z2450,Z3706⟩,⟨Z1023,(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨Z1192,Z2039,(R u62 Z2978 62),Z4040⟩⟩,⟨⟨Z336,Z1412,Z2261,Z3521⟩,⟨(R Z720 u80 80),Z1628,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3763⟩,⟨Z1065,(R Z1900 u97 97),(R u62 Z2762 62),Z3912⟩,⟨Z1222,Z2058,(R Z3094 u59 59),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1264,(R Z2114 u97 97),(R u62 Z3197 62)⟩,⟨Z406,(R Z1471 u61 61),Z2331,Z3589⟩,⟨Z935,Z1765,(R (R Z2645 u119 119) u123 123),Z3827⟩,⟨(R u82 Z1115 82),Z1962,Z2901,Z3944⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4153,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1316 82),(R u98 Z2160 98),(R u63 Z3272 63)⟩,⟨(R u79 (R u75 Z556 75) 79),(R u62 Z1515 62),(R Z2376 u126 126),Z3639⟩,⟨(R u18 Z983 18),(R u34 Z1810 34),Z2681,Z3860⟩,⟨(R (R Z1177 u95 95) u119 119),Z2014,(R u125 Z2944 125),Z4023⟩⟩,⟨⟨Z310,(R (R Z1367 u11 11) u59 59),Z2226,Z3441⟩,⟨(R u79 Z656 79),(R u63 Z1560 63),Z2459,Z3721⟩,⟨Z1037,Z1866,(R u125 Z2731 125),Z3885⟩,⟨Z1200,Z2043,Z3001,Z4046⟩⟩,⟨⟨(R u79 Z343 79),Z1424,(R Z2275 u76 76),Z3538⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1643,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3773⟩,⟨(R Z1074 u81 81),(R u34 Z1906 34),Z2782,Z3916⟩,⟨Z1226,Z2064,Z3117,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1234,Z2076,(R (R Z3122 u123 123) u128 128)⟩,⟨Z353,Z1438,(R Z2297 u61 61),Z3546⟩,⟨(R u18 Z891 18),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3794⟩,⟨(R u18 Z1083 18),(R u34 Z1918 34),(R (R Z2805 u114 114) u126 126),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4124,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1277,(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨(R u65 Z437 65),(R u125 Z1491 125),(R u62 Z2339 62),Z3596⟩,⟨Z950,Z1779,Z2654,Z3832⟩,⟨Z1135,(R Z1984 u55 55),(R (R Z2910 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4159,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1329 82),Z2172,Z3321⟩,⟨Z624,Z1528,(R u63 Z2388 63),Z3680⟩,⟨(R u82 Z1000 82),(R u98 Z1828 98),(R Z2696 u114 114),Z3873⟩,⟨Z1184,Z2021,(R u125 Z2956 125),Z4030⟩⟩,⟨⟨Z329,Z1394,Z2240,Z3491⟩,⟨Z669,Z1606,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3739⟩,⟨(R Z1048 u17 17),Z1880,(R u125 Z2743 125),Z3901⟩,⟨Z1212,Z2051,Z3071,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1242,(R Z2086 u33 33),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z373,(R Z1445 u76 76),Z2307,Z3572⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z2623,Z3803⟩,⟨(R u18 Z1094 18),(R u98 Z1937 98),Z2875,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4130,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1286 u81 81),(R u98 Z2145 98),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z491,Z1502,(R u62 Z2348 62),Z3616⟩,⟨Z962,Z1791,Z2665,Z3840⟩,⟨(R Z1154 u55 55),(R (R Z2005 u111 111) u119 119),Z2921,Z3957⟩⟩,⟨⟨⟨Z277,Z4165,Z277,Z277⟩,Z1341,(R (R Z2196 u11 11) u59 59),Z3331⟩,⟨(R Z640 u15 15),Z1538,(R u63 Z2399 63),Z3686⟩,⟨(R u82 Z1010 82),(R u98 Z1838 98),Z2706,Z3878⟩,⟨Z1189,Z2029,Z2969,Z4035⟩⟩,⟨⟨Z333,Z1401,Z2254,Z3505⟩,⟨Z695,Z1620,Z2499,Z3760⟩,⟨Z1057,Z1892,Z2753,Z3907⟩,⟨Z1216,Z2055,Z3091,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1256 u17 17),Z2106,(R u62 Z3194 62)⟩,⟨(R Z403 u80 80),Z1464,Z2320,Z3582⟩,⟨Z922,Z1751,(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨(R u82 Z1109 82),(R u98 Z1948 98),(R Z2883 u55 55),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4137,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1299 18),(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨(R u79 (R u75 Z551 75) 79),(R u62 Z1509 62),Z2359,Z3620⟩,⟨(R Z967 u81 81),Z1799,Z2678,Z3854⟩,⟨Z1161,(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z4018⟩⟩,⟨⟨Z300,(R Z1363 u59 59),(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨(R u79 Z648 79),(R Z1550 u126 126),Z2453,Z3716⟩,⟨Z1025,Z1852,(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨Z1196,Z2040,(R Z2989 u50 50),Z4041⟩⟩,⟨⟨(R u79 Z340 79),(R Z1415 u12 12),Z2266,Z3525⟩,⟨(R Z721 u80 80),Z1629,Z2525,Z3764⟩,⟨(R Z1070 u81 81),(R Z1901 u97 97),(R u62 Z2767 62),Z3913⟩,⟨Z1223,Z2059,(R Z3096 u59 59),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1265,(R Z2115 u97 97),(R u62 (R Z3198 u61 61) 62)⟩,⟨(R u1 Z423 1),(R Z1473 u61 61),(R u62 Z2332 62),Z3591⟩,⟨Z936,Z1766,(R (R Z2646 u119 119) u123 123),Z3828⟩,⟨(R u82 Z1119 82),Z1971,Z2904,Z3945⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4154,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1319 82),(R u98 Z2161 98),(R u63 Z3273 63)⟩,⟨(R u79 (R u75 Z557 75) 79),(R u62 Z1516 62),(R Z2378 u126 126),Z3641⟩,⟨(R u18 Z985 18),(R u34 Z1811 34),Z2682,Z3861⟩,⟨(R (R Z1179 u95 95) u119 119),Z2016,(R u125 Z2945 125),Z4024⟩⟩,⟨⟨Z316,(R u75 Z1370 75),Z2228,Z3452⟩,⟨(R u79 Z657 79),(R u63 Z1562 63),Z2460,Z3722⟩,⟨Z1038,Z1867,Z2732,Z3886⟩,⟨Z1202,Z2044,Z3007,Z4047⟩⟩,⟨⟨(R u79 Z344 79),Z1425,Z2276,Z3539⟩,⟨Z791,(R (R Z1653 u80 80) u95 95),Z2594,Z3774⟩,⟨Z1076,(R u34 Z1910 34),Z2783,(R (R Z3918 u12 12) u76 76)⟩,⟨Z1227,Z2065,(R (R Z3118 u123 123) u128 128),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,Z2077,(R u127 (R u125 Z3161 125) 127)⟩,⟨Z357,(R Z1441 u76 76),(R Z2299 u61 61),Z3553⟩,⟨(R u18 Z894 18),(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3799⟩,⟨(R u18 Z1087 18),(R u34 Z1922 34),Z2859,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4127,Z194,Z194⟩,(R Z1282 u81 81),(R u34 Z2128 34),(R u63 Z3236 63)⟩,⟨(R u75 (R u65 Z443 65) 75),(R Z1494 u95 95),(R u62 Z2341 62),Z3613⟩,⟨Z952,Z1780,Z2655,Z3833⟩,⟨Z1140,Z1988,(R Z2911 u128 128),Z3952⟩⟩,⟨⟨⟨Z244,Z4160,Z244,Z244⟩,(R u82 Z1331 82),(R Z2191 u59 59),Z3325⟩,⟨Z628,Z1529,(R u63 Z2390 63),Z3682⟩,⟨(R u82 Z1007 82),(R u98 Z1829 98),(R Z2697 u114 114),Z3874⟩,⟨Z1186,Z2025,(R Z2962 u123 123),Z4031⟩⟩,⟨⟨Z330,Z1395,(R Z2247 u12 12),Z3495⟩,⟨Z671,Z1607,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3756⟩,⟨Z1051,Z1881,(R u125 Z2744 125),Z3902⟩,⟨Z1213,Z2052,Z3085,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4109,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1247,(R Z2088 u33 33),(R u127 (R u125 Z3165 125) 127)⟩,⟨(R Z400 u80 80),Z1447,(R u125 Z2308 125),Z3574⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),Z2624,Z3805⟩,⟨Z1100,(R u98 Z1942 98),Z2878,(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1288,(R u98 Z2148 98),(R u63 (R u62 Z3266 62) 63)⟩,⟨(R (R Z507 u66 66) u76 76),Z1503,(R u62 Z2349 62),Z3617⟩,⟨Z963,(R Z1794 u97 97),(R Z2670 u50 50),Z3847⟩,⟨(R Z1155 u55 55),(R Z2006 u111 111),Z2922,Z3958⟩⟩,⟨⟨Z281,Z1342,(R u75 Z2200 75),Z3333⟩,⟨(R u79 Z645 79),Z1540,Z2435,Z3688⟩,⟨(R u82 Z1011 82),(R u98 Z1839 98),Z2710,Z3879⟩,⟨Z1190,Z2030,(R u62 Z2972 62),Z4038⟩⟩,⟨⟨(R u79 Z334 79),Z1403,Z2255,Z3506⟩,⟨(R Z718 u80 80),Z1623,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3761⟩,⟨Z1063,Z1893,(R u62 Z2755 62),Z3908⟩,⟨Z1217,Z2056,(R Z3092 u59 59),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1259 u17 17),(R Z2111 u97 97),(R u62 Z3195 62)⟩,⟨(R Z404 u80 80),(R Z1469 u61 61),(R Z2324 u111 111),Z3586⟩,⟨Z926,Z1763,(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨(R u82 Z1113 82),(R u98 Z1949 98),(R Z2884 u55 55),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4138,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1302 18),(R u98 Z2157 98),(R u63 Z3270 63)⟩,⟨(R u75 Z554 75),(R u62 Z1510 62),Z2368,Z3632⟩,⟨(R u18 Z972 18),(R u34 Z1801 34),Z2679,Z3858⟩,⟨Z1167,Z2011,(R (R Z2938 u59 59) u61 61),Z4019⟩⟩,⟨⟨Z306,(R (R Z1364 u11 11) u59 59),Z2223,Z3341⟩,⟨Z650,(R Z1551 u126 126),Z2456,Z3718⟩,⟨Z1027,Z1854,(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨Z1197,Z2041,Z2994,Z4044⟩⟩,⟨⟨(R u79 Z341 79),(R Z1418 u12 12),(R Z2271 u76 76),Z3531⟩,⟨Z722,Z1630,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3765⟩,⟨(R Z1071 u81 81),(R Z1903 u97 97),(R u62 Z2768 62),Z3914⟩,⟨Z1224,Z2060,Z3111,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4120,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1267,(R Z2116 u97 97),(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u1 Z424 1),(R u125 Z1480 125),Z2333,Z3593⟩,⟨Z937,(R Z1768 u33 33),Z2647,Z3829⟩,⟨(R u82 Z1120 82),(R Z1979 u55 55),(R (R Z2906 u119 119) u128 128),Z3946⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1323 82),Z2166,(R u63 Z3274 63)⟩,⟨(R u75 Z558 75),(R u62 Z1519 62),(R Z2379 u126 126),Z3644⟩,⟨(R u82 Z997 82),(R u34 Z1813 34),Z2690,Z3862⟩,⟨(R (R Z1180 u95 95) u119 119),Z2017,Z2946,Z4025⟩⟩,⟨⟨Z319,(R u75 Z1375 75),Z2229,Z3456⟩,⟨(R u79 Z658 79),(R u63 Z1566 63),Z2461,Z3726⟩,⟨Z1039,Z1868,(R u125 Z2734 125),(R (R Z3895 u12 12) u76 76)⟩,⟨Z1205,Z2045,(R (R Z3012 u114 114) u126 126),Z4048⟩⟩,⟨⟨Z345,Z1427,Z2281,Z3540⟩,⟨Z792,(R (R Z1654 u95 95) u128 128),Z2597,Z3784⟩,⟨(R u18 Z1077 18),(R u34 Z1911 34),Z2795,(R (R Z3922 u12 12) u76 76)⟩,⟨Z1228,Z2067,(R (R Z3119 u123 123) u128 128),Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

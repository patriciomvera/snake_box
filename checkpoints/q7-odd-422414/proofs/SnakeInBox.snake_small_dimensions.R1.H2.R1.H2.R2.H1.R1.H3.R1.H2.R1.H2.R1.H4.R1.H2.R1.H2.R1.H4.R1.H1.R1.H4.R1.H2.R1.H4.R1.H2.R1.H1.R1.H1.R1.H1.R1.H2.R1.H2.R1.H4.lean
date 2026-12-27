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
private def s2546965 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 34638576115755) (lf 15101305041) (lf 3441009)) (node (lf 1286289) (lf 118211393167559) (lf 131957302050988) (lf 105563585773596)) (node (lf 3288703019) (lf 62127843434569) (lf 1990875) (lf 131955757547606)) (node (lf 8855301943827363070096) (lf 14564384979) (lf 3326265) (lf 8855301943827363070096))) (node (node (lf 5033287691) (lf 4094124077) (lf 128108608413863) (lf 3506553)) (node (lf 12081004712) (lf 14564270279) (lf 132506990739632) (lf 123156980039726)) (node (lf 8707709976289488486540) (lf 123709085573265) (lf 210015311609918) (lf 133056342933606)) (node (lf 1089971177462849682) (lf 136904298930389) (lf 3178821) (lf 1089971177462849682))) (node (node (lf 1187857) (lf 851282596235411612) (lf 132506789404841) (lf 1179664)) (node (lf 3825541159) (lf 120410416439435) (lf 16309313715) (lf 136351656640566)) (node (lf 35737416622125) (lf 63228026183699) (lf 3482023) (lf 35737416622125)) (node (lf 1499191) (lf 6241869909) (lf 3211609) (lf 1499191))) (node (node (lf 14429905043) (lf 11806492703664571351088) (lf 15906726059) (lf 1425454)) (node (lf 58827831894059) (lf 15906611405) (lf 136355885252788) (lf 128655746220096)) (node (lf 132503030849709) (lf 14832804051) (lf 3309867) (lf 132503030849709)) (node (lf 66524816023593) (lf 1008927827197264028) (lf 3342691) (lf 66524816023593)))) (node (node (node (lf 9799024774) (lf 11584834533905444192282) (lf 63229100089443) (lf 3539313)) (node (lf 1843345) (lf 118211393151111) (lf 62129722695761) (lf 123155772080156)) (node (lf 7315267629) (lf 62128917192781) (lf 1794235) (lf 126458467762266)) (node (lf 63225878454323) (lf 1777753) (lf 3506491) (lf 63225878454323))) (node (node (lf 13624500363) (lf 4362575901) (lf 127008761233574) (lf 3375485)) (node (lf 56628540203047) (lf 15638077641) (lf 1990771) (lf 133052584837166)) (node (lf 11142112670088899674150) (lf 132506252353737) (lf 1056833) (lf 136355146301546)) (node (lf 3825639475) (lf 1794139) (lf 3211591) (lf 3825639475))) (node (node (lf 936845489248239752) (lf 4362592303) (lf 136905372803241) (lf 102264245534736)) (node (lf 11879653543) (lf 1053962173263995018) (lf 66528306159701) (lf 119859250413626)) (node (lf 35737416622097) (lf 133605361361107) (lf 3244315) (lf 35737416622097)) (node (lf 1396149973103861798) (lf 6510321693) (lf 3490139) (lf 1396149973103861798))) (node (node (lf 14429905031) (lf 106115490054320) (lf 15772246187) (lf 1687630)) (node (lf 10994736881380184383498) (lf 12322848423588720623686) (lf 66527500640313) (lf 117661569302606)) (node (lf 106114751783057) (lf 16443449557) (lf 3408175) (lf 106114751783057)) (node (lf 136901614297269) (lf 6510338127) (lf 3457383) (lf 136901614297269)))) (node (node (node (lf 13355786375) (lf 12550824107) (lf 16242229475) (lf 3473779)) (node (lf 15101075613) (lf 1035945575462789254) (lf 13577380161132188991568) (lf 133051376877596)) (node (lf 12684992683) (lf 62128917192721) (lf 7315628093) (lf 136354072559706)) (node (lf 102816619602099) (lf 66526963769429) (lf 3350935) (lf 102816619602099))) (node (node (lf 95117487743115) (lf 106115557187757) (lf 62129454243881) (lf 3539325)) (node (lf 127005338443943) (lf 58829174317131) (lf 1666395641519816786) (lf 113261912113206)) (node (lf 11142112669538808283150) (lf 8855446076609772716176) (lf 8657969249) (lf 11142112669538808283150)) (node (lf 12416622771) (lf 12765570287405265141786) (lf 3457359) (lf 12416622771))) (node (node (lf 5570453523) (lf 11732417495893935570990) (lf 1925227) (lf 119856431841296)) (node (lf 15637815465) (lf 7315529805) (lf 8121131061) (lf 131953878499386)) (node (lf 62126769446957) (lf 1089990970819895442) (lf 3195173) (lf 62126769446957)) (node (lf 12282388647) (lf 123709890977997) (lf 3408225) (lf 12282388647))) (node (node (lf 50031738707987) (lf 1745101) (lf 62129722712141) (lf 1884262)) (node (lf 102815948431499) (lf 114912858300615) (lf 13872528070709319761976) (lf 128656685744206)) (node (lf 132503030833297) (lf 16443416725) (lf 3162419) (lf 132503030833297)) (node (lf 136902151184565) (lf 1843297) (lf 3391851) (lf 136902151184565)))) (node (node (node (lf 109962438189190) (lf 35738222026797) (lf 1612345848116297766) (lf 3252619)) (node (lf 160532187676712) (lf 5973352521) (lf 132507057856721) (lf 105564793733166)) (node (lf 15906250925) (lf 123709085573321) (lf 1711438234393477180) (lf 133055940280416)) (node (lf 102816619585683) (lf 136903762043093) (lf 3473729) (lf 102816619585683))) (node (node (lf 43431850270731) (lf 106115557073053) (lf 66528037642281) (lf 3441023)) (node (lf 127005338427527) (lf 129206509478091) (lf 16443662563) (lf 126456051843126)) (node (lf 11812593834) (lf 63228026200147) (lf 3227907) (lf 11812593834)) (node (lf 12416622741) (lf 120960977617098) (lf 3408215) (lf 12416622741))) (node (node (lf 116558702747794) (lf 96718788228421268288241712) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 1400875) (lf 14832738507) (lf 134706483601589) (lf 117660629778496)) (node (lf 62125695639569) (lf 6241853525) (lf 3162407) (lf 62125695639569)) (node (lf 66524279136309) (lf 123709890928797) (lf 3514795) (lf 66524279136309))) (node (node (lf 51131384569883) (lf 56630687948871) (lf 13429734148749316948012) (lf 2031736)) (node (lf 1053944579064430763) (lf 13893189830) (lf 136905573990584) (lf 119861129461846)) (node (lf 7084346957107568115856) (lf 1540282755513507922) (lf 3424567) (lf 7084346957107568115856)) (node (lf 1116994424628740264) (lf 12987084341976450695248) (lf 3244397) (lf 1116994424628740264))))) (node (node (node (node (lf 1138823) (lf 11584834534455804051498) (lf 15101272273) (lf 3457393)) (node (lf 1581213) (lf 127007486189767) (lf 130307833036972) (lf 113260167282716)) (node (lf 4094009387) (lf 62128917192783) (lf 1990843) (lf 133055269191766)) (node (lf 1466419) (lf 14564384967) (lf 3359035) (lf 1466419))) (node (node (lf 2885902347) (lf 4094124061) (lf 127558852821190) (lf 3539321)) (node (lf 1368103) (lf 15638012103) (lf 132506990543024) (lf 126455514972206)) (node (lf 1433647) (lf 132505178595473) (lf 1056889) (lf 136354877866086)) (node (lf 1089973376486105234) (lf 136904298930377) (lf 3195205) (lf 1089973376486105234))) (node (node (lf 44533509398543) (lf 864795044384964764) (lf 136904835915977) (lf 85771570872336)) (node (lf 3825606697) (lf 129206509461643) (lf 1099011914909499570) (lf 105565599039546)) (node (lf 26941189365777) (lf 12470404365078758055954) (lf 3514795) (lf 26941189365777)) (node (lf 34638441930803) (lf 6241869853) (lf 3359067) (lf 34638441930803))) (node (node (lf 1499271) (lf 12953559225) (lf 130307900137643) (lf 1490998)) (node (lf 58827026554891) (lf 14832738445) (lf 2039929) (lf 131954281152576)) (node (lf 106114751783081) (lf 16443416787) (lf 3326251) (lf 106114751783081)) (node (lf 11511056563710617616424) (lf 995415378645057692) (lf 3359079) (lf 11511056563710617616424)))) (node (node (node (lf 2617368583) (lf 103916399648939) (lf 194620672491619) (lf 3359091)) (node (lf 1843393) (lf 127007486173319) (lf 62129722695729) (lf 126454307012636)) (node (lf 7315365933) (lf 62127843418129) (lf 133056612221114) (lf 128657491050586)) (node (lf 63225878470707) (lf 53332287348821) (lf 3522875) (lf 63225878470707))) (node (node (lf 111062084059275) (lf 4094074909) (lf 1908841) (lf 3391869)) (node (lf 56628003266567) (lf 15638143177) (lf 64329148555347) (lf 136351119769646)) (node (lf 11142049619144025096206) (lf 132505178546321) (lf 8658034801) (lf 133057014022256)) (node (lf 4094107701) (lf 12765570287955625001034) (lf 3162443) (lf 4094107701))) (node (node (lf 1204243) (lf 4228341815) (lf 1080992019110232232) (lf 105562780467216)) (node (lf 12416524455) (lf 1679437) (lf 66528306159669) (lf 123157785346106)) (node (lf 62126769446959) (lf 133605361377491) (lf 3490077) (lf 62126769446959)) (node (lf 1396149973036711974) (lf 6241820701) (lf 3539291) (lf 1396149973036711974))) (node (node (lf 117659959181446) (lf 178126521466952) (lf 1062978719843958954) (lf 1753174)) (node (lf 102816082665643) (lf 12322848423588720623630) (lf 13872528070710125199448) (lf 119860592590926)) (node (lf 132504104607919) (lf 14564368533) (lf 3457327) (lf 132504104607919)) (node (lf 106115288719529) (lf 6376087639) (lf 3539303) (lf 106115288719529)))) (node (node (node (lf 1368199) (lf 103366643826858) (lf 16242262243) (lf 3506547)) (node (lf 15101075601) (lf 1646665) (lf 13577380161132188991536) (lf 136349911810076)) (node (lf 15906218155) (lf 123709085573325) (lf 1711438234930479196) (lf 126458870415456)) (node (lf 100617462112403) (lf 66526963769417) (lf 3375425) (lf 100617462112403))) (node (node (lf 112709673787531) (lf 103916399665309) (lf 66527500755017) (lf 3359103)) (node (lf 127005875314855) (lf 58829979639883) (lf 1666395641519816754) (lf 117659958689846)) (node (lf 97318524510375) (lf 1728595) (lf 8657969217) (lf 97318524510375)) (node (lf 12685058227) (lf 14832853203) (lf 3490127) (lf 12685058227))) (node (node (lf 1220755) (lf 1581121) (lf 59930565173323) (lf 123154966773776)) (node (lf 12416524425) (lf 5436448781) (lf 13724918087124272185396) (lf 133053390143546)) (node (lf 62125695672337) (lf 1089990970954113170) (lf 3227941) (lf 62125695672337)) (node (lf 101167352135846) (lf 123709890977949) (lf 3440993) (lf 101167352135846))) (node (node (lf 50031738707979) (lf 14228750536) (lf 7315742765) (lf 1917034)) (node (lf 102816082649227) (lf 114363102478534) (lf 136905641238745) (lf 131955220676686)) (node (lf 132504104607913) (lf 9003002018649834406036) (lf 3309875) (lf 132504104607913)) (node (lf 136902151184553) (lf 53332555800657) (lf 3441003) (lf 136902151184553)))) (node (node (node (lf 1138699) (lf 35738222026781) (lf 1612345848116068390) (lf 3375481)) (node (lf 1417385) (lf 7047094345) (lf 132507057856689) (lf 113261375242286)) (node (lf 12684992653) (lf 132505178595529) (lf 1056863) (lf 136354475212896)) (node (lf 133603213631667) (lf 123709622509769) (lf 3506497) (lf 133603213631667))) (node (node (lf 25839664226311) (lf 864795044787683500) (lf 13282196222757367775272) (lf 3473791)) (node (lf 819750800968704134) (lf 113813212455051) (lf 16443662547) (lf 128655075131446)) (node (lf 11812593830) (lf 63227623530515) (lf 3293443) (lf 11812593830)) (node (lf 16443187381) (lf 1810525) (lf 3424599) (lf 16443187381))) (node (node (lf 116560313360530) (lf 11806492703664705601592) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 32438747504683) (lf 15906480331) (lf 136905641074869) (lf 119859653066816)) (node (lf 62126769446929) (lf 5973385237) (lf 3309863) (lf 62126769446929)) (node (lf 35737953558569) (lf 123709890863261) (lf 3539297) (lf 35737953558569))) (node (node (lf 10478164998020038606868) (lf 56630151012359) (lf 132507057873101) (lf 95667980976156)) (node (lf 1053937981860438154) (lf 1712209) (lf 1121530463204868280) (lf 123159664394326)) (node (lf 8855234388183685070992) (lf 1540282755513507910) (lf 3473719) (lf 8855234388183685070992)) (node (lf 1116998273120780456) (lf 12987084341976450662480) (lf 3309933) (lf 1116998273120780456))))) (node (node (node (node (lf 1204359) (lf 11584834534455804051482) (lf 123709823844560) (lf 3482023)) (node (lf 1843357) (lf 127008023060679) (lf 131957301805228) (lf 117658213859356)) (node (lf 7315234859) (lf 53331750412305) (lf 1925339) (lf 136353804124246)) (node (lf 32439284441139) (lf 14430134471) (lf 3391803) (lf 32439284441139))) (node (node (lf 11476770955) (lf 4362575925) (lf 127558852821158) (lf 3187075)) (node (lf 56628003282983) (lf 13490512009) (lf 132506722107568) (lf 128654538260526)) (node (lf 26941189349415) (lf 132506252353741) (lf 1056881) (lf 131957099724906)) (node (lf 1089973376620322962) (lf 1008925627905638600) (lf 3293509) (lf 1089973376620322962))) (node (node (lf 114910844559501) (lf 4362592315) (lf 136904835915945) (lf 95667175669776)) (node (lf 7046832169) (lf 1053962173398221003) (lf 2007157) (lf 113262180548666)) (node (lf 35737416622121) (lf 120410953392339) (lf 3547567) (lf 35737416622121)) (node (lf 11437260579666835947558) (lf 6510321749) (lf 3391835) (lf 11437260579666835947558))) (node (node (lf 1761415) (lf 12953559217) (lf 15772442827) (lf 1523770)) (node (lf 10994520702001000833034) (lf 15906480269) (lf 66528306077785) (lf 133053792796736)) (node (lf 97318524493969) (lf 14295916693) (lf 3391789) (lf 97318524493969)) (node (lf 11511308765289750364200) (lf 6510338139) (lf 3408231) (lf 11511308765289750364200)))) (node (node (node (lf 4764852231) (lf 12685107379) (lf 133606435250403) (lf 3391859)) (node (lf 12953297041) (lf 963883583378350214) (lf 62129722499121) (lf 128653330300956)) (node (lf 90673421238059478307651596) (lf 53331750363153) (lf 8657936445) (lf 131956025983066)) (node (lf 11289668611578937106450) (lf 53332287348809) (lf 3162431) (lf 11289668611578937106450))) (node (node (lf 1155085) (lf 4094009373) (lf 66528037642343) (lf 3416479)) (node (lf 10847144912192706764806) (lf 15638012041) (lf 64329148555315) (lf 102266795671606)) (node (lf 11142112670088899674126) (lf 8265082710607389065360) (lf 8658034785) (lf 136355548954736)) (node (lf 3825639445) (lf 12765570287955625000986) (lf 3359055) (lf 3825639445))) (node (node (lf 3422773267) (lf 4228341807) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 15637749927) (lf 6241755211) (lf 7852679221) (lf 126456320278586)) (node (lf 62125695688721) (lf 981902380739747986) (lf 3522845) (lf 62125695688721)) (node (lf 12416639155) (lf 6241755165) (lf 3318163) (lf 12416639155))) (node (node (lf 50029725442067) (lf 1679561) (lf 1941613) (lf 1785946)) (node (lf 96218878664843) (lf 12322848423588720590862) (lf 13872528070710125199416) (lf 123159127523406)) (node (lf 132503030849681) (lf 16443482325) (lf 3506479) (lf 132503030849681)) (node (lf 136902151184567) (lf 6376087631) (lf 3342697) (lf 136902151184567)))) (node (node (node (lf 1630343) (lf 1548349) (lf 1892455) (lf 3309941)) (node (lf 123158188490896) (lf 5436416071) (lf 13577380161132188794928) (lf 100067235512366)) (node (lf 12685025453) (lf 132505178595533) (lf 1711438234930479164) (lf 128657893703776)) (node (lf 133602945179827) (lf 12691900403601495457864) (lf 3408193) (lf 133602945179827))) (node (node (lf 95118293049483) (lf 103916399599773) (lf 66527500754985) (lf 3383707)) (node (lf 100617059360903) (lf 12175328519691929477130) (lf 1666395641519685682) (lf 119858981978166)) (node (lf 96768768688294) (lf 50033618231379) (lf 8657838145) (lf 96768768688294)) (node (lf 16443154611) (lf 14832853195) (lf 3162451) (lf 16443154611))) (node (node (lf 1466515) (lf 35738356260921) (lf 59930564976683) (lf 126453501706256)) (node (lf 15637881001) (lf 7315628109) (lf 136905641320661) (lf 136351925076026)) (node (lf 35737416572945) (lf 1744981) (lf 3309861) (lf 35737416572945)) (node (lf 1515577) (lf 121510733455517) (lf 3473761) (lf 1515577))) (node (node (lf 10404224881745549475850) (lf 1630279) (lf 7584194637) (lf 1966192)) (node (lf 129205167055019) (lf 13960339658) (lf 136905574121688) (lf 133054732320846)) (node (lf 132503030800529) (lf 1761367) (lf 3359031) (lf 132503030800529)) (node (lf 864792845495992488) (lf 106390194929471084095537232) (lf 3457387) (lf 864792845495992488)))) (node (node (node (lf 1812062219) (lf 4362575931) (lf 1612345298024710182) (lf 3424633)) (node (lf 1482921) (lf 7047159881) (lf 132506789224625) (lf 117659421818926)) (node (lf 15906349229) (lf 114912858284177) (lf 1056831) (lf 128658296356966)) (node (lf 133602945163411) (lf 136904298930391) (lf 3522881) (lf 133602945163411))) (node (node (lf 43431850270727) (lf 864795044787683484) (lf 136905372803303) (lf 3506559)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 16443662515) (lf 131953610063926)) (node (lf 11745444006) (lf 63228026216531) (lf 3350935) (lf 11745444006)) (node (lf 16443220149) (lf 6510321755) (lf 3473751) (lf 16443220149))) (node (node (lf 1499283) (lf 11806492703664705601584) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 58827026571307) (lf 14832771277) (lf 136355885498580) (lf 123158187999296)) (node (lf 106114751783085) (lf 7852499029) (lf 3162411) (lf 106114751783085)) (node (lf 66524816023607) (lf 1008927827197329612) (lf 3162467) (lf 66524816023607))) (node (node (lf 10478164998020038606860) (lf 56630687883271) (lf 132507057627309) (lf 100066027552796)) (node (lf 1053944578930204810) (lf 53331750412365) (lf 136904768684216) (lf 126458199326806)) (node (lf 8855301943827497320592) (lf 1540282755446358086) (lf 3522871) (lf 8855301943827497320592)) (node (lf 1531963) (lf 12987084341976316444752) (lf 3375473) (lf 1531963))))) (node (node (node (node (lf 1204363) (lf 11584834534455803985946) (lf 1859683) (lf 3506545)) (node (lf 1581201) (lf 127008023109831) (lf 1974385) (lf 119857237147676)) (node (lf 3288702989) (lf 62127843434513) (lf 1925307) (lf 123159932829786)) (node (lf 63225610018867) (lf 118761685926086) (lf 3473723) (lf 63225610018867))) (node (node (lf 13624254603) (lf 4362575917) (lf 127558852591782) (lf 3219847)) (node (lf 56628540153895) (lf 14564335817) (lf 1085497268139327664) (lf 131953073193006)) (node (lf 26941189316623) (lf 132505178579089) (lf 1056865) (lf 133056611369066)) (node (lf 1482805) (lf 1117012018962530504) (lf 3342661) (lf 1482805))) (node (node (lf 14027202705) (lf 4362592311) (lf 136905372803273) (lf 100065222246416)) (node (lf 7046897705) (lf 1053955576194228362) (lf 8121131123) (lf 117660227125306)) (node (lf 26941189333009) (lf 133605092925651) (lf 3383707) (lf 26941189333009)) (node (lf 1396149973103861810) (lf 6510321741) (lf 3473755) (lf 1396149973103861810))) (node (node (lf 1761463) (lf 12953526449) (lf 15772442795) (lf 1572928)) (node (lf 10994736874783114616842) (lf 1695823) (lf 66528305946681) (lf 136352327729216)) (node (lf 132503030849705) (lf 14832836821) (lf 3359023) (lf 132503030849705)) (node (lf 106115288719541) (lf 6510338135) (lf 3424615) (lf 106115288719541)))) (node (node (node (lf 4765048839) (lf 12685107371) (lf 15705358563) (lf 3424627)) (node (lf 15100780689) (lf 1035941177416278150) (lf 62129454063665) (lf 131951865233436)) (node (lf 11879686315) (lf 62127843385361) (lf 7852630109) (lf 133055537627226)) (node (lf 11289920813158069854226) (lf 66526963769431) (lf 3309887) (lf 11289920813158069854226))) (node (node (lf 24740957921293) (lf 106115557187765) (lf 62129454243913) (lf 3441021)) (node (lf 100617059377319) (lf 1663051) (lf 64329148424243) (lf 105565330604086)) (node (lf 11142112670088899641358) (lf 8855378520966094717072) (lf 8658034753) (lf 136355683172466)) (node (lf 7852204085) (lf 12765570287955624935450) (lf 3440975) (lf 7852204085))) (node (node (lf 5570256915) (lf 4228309039) (lf 1117024664621220008) (lf 117657408552976)) (node (lf 12416589993) (lf 6241787981) (lf 8121131093) (lf 128655343566906)) (node (lf 35737416605713) (lf 1089988771796639890) (lf 3178789) (lf 35737416605713)) (node (lf 12416639143) (lf 123709890978005) (lf 3375457) (lf 12416639143))) (node (node (lf 50031738724379) (lf 1745097) (lf 7584194667) (lf 1835104)) (node (lf 129204361732267) (lf 12322848423038629232654) (lf 13872528070710125068344) (lf 126457662455886)) (node (lf 132504104607917) (lf 14832803989) (lf 3522863) (lf 132504104607917)) (node (lf 136901614297257) (lf 6376054863) (lf 3359083) (lf 136901614297257)))) (node (node (node (lf 13356032135) (lf 35738222026805) (lf 1612345848116297798) (lf 3342709)) (node (lf 434217) (lf 5973286983) (lf 13577380161131920359472) (lf 102266258800686)) (node (lf 11879686285) (lf 114912858316945) (lf 1711438234930348092) (lf 131956428636256)) (node (lf 102816485367955) (lf 123709622509781) (lf 3440961) (lf 102816485367955))) (node (node (lf 918828892453732493) (lf 106115557138589) (lf 66528037642313) (lf 3408255)) (node (lf 127005875364007) (lf 120410416455883) (lf 1666395090623021106) (lf 123157516910646)) (node (lf 96768768688294) (lf 63227757764691) (lf 3162371) (lf 96768768688294)) (node (lf 12685090997) (lf 14698569931) (lf 3359063) (lf 12685090997))) (node (node (lf 1728659) (lf 35738222010417) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 15637749897) (lf 14027432139) (lf 136905641320629) (lf 113262583201856)) (node (lf 62126769446953) (lf 6241820755) (lf 3326245) (lf 62126769446953)) (node (lf 35737953558581) (lf 121510733389981) (lf 3490145) (lf 35737953558581))) (node (node (lf 1286173) (lf 56630687899719) (lf 7584194605) (lf 1982578)) (node (lf 129204361715851) (lf 13960339654) (lf 136905574121656) (lf 136353267253326)) (node (lf 132504104607889) (lf 12617996333166656897094) (lf 3408183) (lf 132504104607889)) (node (lf 1116998273120780468) (lf 12987084341976450695256) (lf 3506539) (lf 1116998273120780468)))) (node (node (node (lf 2885804043) (lf 4094124085) (lf 128108608643239) (lf 3449251)) (node (lf 1482925) (lf 14027399367) (lf 132506990739664) (lf 119858445107246)) (node (lf 15906218125) (lf 132506252353743) (lf 778303) (lf 131956831289446)) (node (lf 837769598330101906) (lf 136903762043081) (lf 3547567) (lf 837769598330101906))) (node (node (lf 43433863553039) (lf 864795044787617948) (lf 132506789404873) (lf 3539327)) (node (lf 1035927981128999046) (lf 129207314800843) (lf 134706483716307) (lf 133053121708086)) (node (lf 1450033) (lf 50033618214931) (lf 3449251) (lf 1450033)) (node (lf 9002857885867424759956) (lf 53332555816989) (lf 3490135) (lf 9002857885867424759956))) (node (node (lf 1761427) (lf 11806492703664705568816) (lf 15906726115) (lf 1277980)) (node (lf 58827831877675) (lf 15906513101) (lf 134706416484532) (lf 126456722931776)) (node (lf 97318524526737) (lf 14564368595) (lf 3244331) (lf 97318524526737)) (node (lf 66524816023605) (lf 1008927827197329564) (lf 3309923) (lf 66524816023605))) (node (node (lf 990895282651824268) (lf 12027664488512367419398) (lf 131957302051020) (lf 102265050841116)) (node (lf 1417261) (lf 53331750412361) (lf 1990891) (lf 128657222615126)) (node (lf 8855301943827497287824) (lf 119311441748167) (lf 3211577) (lf 8855301943827497287824)) (node (lf 33539064422427) (lf 15101305049) (lf 3408241) (lf 33539064422427))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc6329814d0d41 0x1cce0a6815b0d31 0x1ccc322814b0c95 0xc0c1f482e88e67) (w 0x1cde15382728e6b 0x1ce617c829f05e9 0x178a39dc275082d 0x10b438d473d8c6a)) (q (w 0x10b4338473f8e26 0x1d0e31a85928e83 0x18722cec5450b39 0x1d1e2cb87458c3e) (w 0x1d2630e861f0c01 0x108a3a5c15b04bd 0x18d42b3474d881a 0x187430f85d28e9f))) (q (q (w 0x1d4621684ea8c3b 0x1d4e2a386330a41 0x173c3aac6350c65 0x1d661fd87578a42) (w 0x19522c1c6350b05 0x17a23adc71f0622 0x1d7e20e875d8a82 0x14843aac7550c35)) (q (w 0x1d0c2b347618ea2 0x1d8e154844e8acf 0x1cda3b2c0cd089d 0x17f23b3c2f705ae) (w 0x1dae31987698c6a 0xc5e18b831d04e5 0x4a218ec0f50279 0x1d3c2fe476d8152)))) (q (q (q (w 0x97a3b8c1290edf 0x18f429047738296 0x1dde13a82f68eeb 0x4e409e80c9017d) (w 0x1dee12686988ef3 0x1df612282470d59 0x4b23b3c76705f1 0x91434b477f81c2)) (q (w 0x13a424b46978492 0x17f412f83fb0f03 0x19523c1c5930b9e 0x15c23c2c64f050e) (w 0x63c2a785718c4a 0x108422647878132 0xaec17947898546 0x87412c478b862a))) (q (q (w 0x13860dd84e08f1b 0x106c24887690bc5 0x178e291846f085a 0x10b427887490925) (w 0x67a3c7c52308de 0x160c2c9419f8362 0x1e4e05b84248f23 0x1a6435786df087a)) (q (w 0x174234cc6e70dc6 0x18a23cac62b0c5a 0x91412e45478a8e 0x1e662ec85d68f2f) (w 0x16c23cdc3f90b36 0x17642d945b18c0a 0x14fe29f85788b67 0x15e6315862d0b29))))) (q (q (q (q (w 0x18d42e1479d84ba 0x16223cfc5cf0b87 0x18b42c245898a86 0x16262c485c88f43) (w 0x169a3d1c5c30c51 0x1e962ab826b0a7a 0xbca3d3c31904e5 0xf443d347a9850e)) (q (w 0x18e631c85208f4f 0x15aa3d5c34b070d 0xc4c13947ad8a82 0x15d631a85748f5f) (w 0x164a3d8c74709dd 0x1ed60e487b38aea 0x16da2ddc61f0b75 0x151430445b78c6a))) (q (q (w 0x181431d47b7892e 0x4bc2b5c5210ad6 0x1eee2a2856e8f73 0x1b022d7c5bb0b5d) (w 0x1ace35b86b3071e 0x18aa3dec5b70b9d 0x33405047bf8c5a 0x1b740ee871a8f83)) (q (w 0x189c2a847c38d6e 0xfe23e2c0990afe 0x2822a1c5430bae 0x9ca3e3c22f02c6) (w 0x57405047c9879e 0x1f362d0826a8f97 0x14f604c853d0aad 0x6b613581ad0b4e)))) (q (q (q (w 0x1f022abc1630f95 0x1f0627c84fd09ae 0xbe22a8c5510131 0x5ac13447cb870a) (w 0x1f4628086768f9f 0xff23e9c16b0ce9 0xb0400447d58f2a 0x1f660cb80088faf)) (q (w 0x223edc3e90cd1 0x18d42d647dd8332 0x17123f0c5cf0fbf 0x1f8e2dc85c58c5a) (w 0x1f9629485230dcd 0x1bf6380843d0df9 0x1f9e29385230e35 0xdec20d875d0b79))) (q (q (w 0x1fae1bd866a8fd3 0x1e223f6c5250ce9 0x2dc2134789819a 0x1fc605b813c8fdf) (w 0xbdc17a82910052 0x1c8419e87088fe7 0x9743a186328feb 0x1d0e11486338a42)) (q (w 0x1fde366821b0d15 0x1fe636d833d0dc9 0x1a323fdc5090a06 0x44c09b47fd8452) (w 0x1ffe18f81610946 0x1fe628284ff0ff1 0x792400c42d0835 0x102438a47c58f8a)))))) (q (q (q (q (q (w 0x201607981389007 0x128c25082a90899 0x6d425e81a2900f 0x2bc0b1813a9013) (w 0x18f62ec863c9017 0x203615382ab0949 0xbe415382d70661 0x1504301480f85ee)) (q (w 0x1a741c786aa9023 0x1a241e187069027 0x205e16f8484902b 0x206613782710661) (w 0x186c40dc6350bdd 0x207e3a484f0903b 0x208611180e1040d 0x7de0fd809d03ed))) (q (q (w 0x7ee04d809f03f1 0x183a411c14904bd 0xb5c164460f8c3e 0x17ba412c2f705f2) (w 0x18d430545ef8ed2 0x209e23684a08c6b 0x1284414c2df0905 0x1134252482b894a)) (q (w 0x120c13682df105b 0x33c0bc482f900e 0x20ce2bc825a9063 0x2a438448358a2e) (w 0x151c30548378d6a 0x62c11184b30a2e 0x186c27845478a36 0x12542f7845a8c17)))) (q (q (q (w 0x20e602f80088bdf 0x43c050483b80ca 0x96c3c88204907b 0x14de3128536907f) (w 0x210604c80010a9e 0x19aa06ec0dd01c6 0x18b430640e387ce 0x38e071866e8c1b)) (q (w 0x159e096856704b9 0x147c28d8149043a 0x211614f82909087 0x18c423c05d0011) (w 0x212e3d085e49093 0x1464426c7bf0bfd 0x214600a82f6909f 0xbd2429c4c70969))) (q (q (w 0xb04422c2f9108a 0x215e08780fc90ab 0x16162c2862d0ad1 0x216609e88570275) (w 0x81a42dc1dd0cf1 0x146c10e825b0f22 0x90413447918a3e 0x27442fc17310bb)) (q (w 0x38435548618136 0x38433248638daa 0x1f6e3ed866e90cb 0x219e33783e50cd9) (w 0x162a434c31b04e5 0x11b428c45458a8a 0x21ae26385168b17 0x21b61e482230a2d))))) (q (q (q (q (w 0x15ea437c0a90839 0xafc17c48718a82 0x21d60ee825e90e7 0x13c243bc61d09e1) (w 0x1da42d64879885a 0x15062a085988b5b 0x147c28d821b107d 0x15062a086028ed3)) (q (w 0x1da2301c81f092d 0x1ecc0e347698316 0x18142fa41c784b6 0x44408a81388beb) (w 0x1ece06481388c0b 0x17c22f4c8710bd1 0xd8c1a745f18c5a 0x20fe0f58268903f))) (q (q (w 0x80a438c1b50341 0x10fc24f487b8a8a 0x1dbe3b7812c90fb 0x16aa2dac6250b69) (w 0xf3c3d345ab8c4a 0x21fe18f84048f4f 0x1d2e28f851b0e95 0x1a9e35381490cb1)) (q (w 0x1a9a440c1230296 0x146c43c46a78e66 0x220e237851890f3 0x17f2442c08b0ccd) (w 0x11bc24a48878b6e 0x179e30f85e69113 0x9ca30fc28705f1 0x88c340488b87a2)))) (q (q (q (w 0x223e2098422911b 0x1132448c09f0301 0x224e24f84a301a2 0x22561cb839b04e5) (w 0x1b0a1d1c3a304e5 0x6ec26f489781c2 0x222a44cc4f509fa 0x26c0be489b879e)) (q (w 0x44409a417d82fe 0x1f2e3e583b882ff 0x227636f84090dc1 0x17a620d85e90391) (w 0x227e0ea842b09f9 0x13d427c80d50895 0x33c06884fc9143 0x4ec09e80ed0302))) (q (q (w 0x229607b813c9147 0x1eba453c5f508b5 0x1edc2b747af8632 0x19a41f6866c8adf) (w 0x429b85a08f6f 0xca4139453784d6 0x22a61f5866c8b43 0x22ae33483ef0cd5)) (q (w 0x1a123d2c7a50131 0x19aa456c6f900de 0x2a433848af9152 0xf0c28c48b18cc2) (w 0x1aa459c51b08de 0xa8414648b580ae 0xf7c13883e0916f 0xf8618883fa87bf))))))) (q (q (q (q (q (q (w 0xbca45cc5d90c0d 0x35427c48bb857e 0x1a400448bd89ea 0x79c2ab406980c2) (w 0x14843aa84ee917f 0xfda460c4c70eab 0x171431b47578eae 0xef4461c5210756)) (q (w 0x109a462c3e50a4e 0x96a463c2a9053e 0x96a464c5290452 0x120a3d8c52f0f62) (w 0x11bc22b48cb85c2 0x441528018919b 0x1292069c0d30023 0x1ef41fd42a5887a))) (q (q (w 0xcd429b48cf86f6 0x10ac2524335867e 0xe8a29bc13f067f 0xc942d043a38742) (w 0x127c08c88ca8b43 0x3b405048d1894a 0x9ca46ac00911a7 0x235e40684a108fa)) (q (w 0x175a3d9c7b30279 0x17041ca45d79172 0xe5613585a30c4e 0x17061fd87e105d1) (w 0x124245cc1f30141 0x110421248d98606 0xbfc1fd48db8166 0x148431e85be91bb)))) (q (q (q (w 0x237e31b85208c7b 0x1d5a470c3c90ead 0x18b431b48e3877a 0x144c315c5210c56) (w 0x169e2d3826a8c6f 0x1462472c6290a29 0x126427a48e78af2 0x16fe2ec85be8933)) (q (w 0x148410485450c7d 0x23a616180088413 0xe1a2bec59f0af9 0x88c10248eb802a) (w 0x23be18f82f491db 0x23c6475828f070d 0x2f2479c39d0809 0xfe247ac1d30026))) (q (q (w 0xb7c20248f78f3e 0x1dac29048f985c2 0x23ee0f780a08ed7 0xde247ec42d082d) (w 0x13f247fc5d30b76 0x240622284250196 0x1114481c0b30849 0x109400b828c920b)) (q (w 0xa2c21449078846 0x108c3b284288517 0x242621e84f48ecb 0xbd2485c5cf07f1) (w 0x334225490d8572 0x24462628516921f 0x9aa010c0210569 0x185426942b58b4a))))) (q (q (q (q (w 0x18561ce88f08b4b 0x1f8617587e107f1 0x105a2e4c5d90b91 0x5bc05049138856) (w 0x5d40b880a0922b 0x246613c82e8922f 0x2239ac2790e69 0xa1c1c3491b80aa)) (q (w 0x247e21e849e923b 0x1a9a490c1ed09f1 0x14ac3a846a784a6 0x1e36122878c8ea3) (w 0x233a1f0c53107c1 0xfa42e048cf87ce 0x248e1f288e28b83 0x1e0a3a1c5290e85))) (q (q (w 0x14ec00047838a5e 0x629c80008a77 0x26229cc54f0131 0x155404c454f8aa6) (w 0x4362b2810c8133 0x9422a9c58f04a1 0x168c13542518b1a 0x155631f852084d7)) (q (w 0x432290c63b0a41 0x17642a5410d8c5a 0x15362cf854c8a97 0x15622b2c6250bb9) (w 0x18942ae45598c4a 0x94631282508abb 0x9aa2a8c6270aa1 0x1864000426b8c4e)))) (q (q (q (w 0x153e30c854e8003 0xad229dc5cd0a75 0x16442b142b58b9a 0x16062c885808ac7) (w 0x20822c6c5290f19 0xc3f9458f849a 0x167e29389228b23 0x24622d1c27505e5)) (q (w 0x26c41645cd8566 0x224c2ecc4830232 0x186603788ec8bbb 0x13b20cfc1cd033d) (w 0x186c249851504ae 0x237c3a988110f7e 0x86c12d46258a42 0x10cc21a87a48c4f))) (q (q (w 0x18ee3a985928c5b 0xec231fc76b0929 0x46424143b18fc6 0x14f23c6c49f094a) (w 0x1e8c1d747f3844e 0x88c1e1806f0a32 0x20b626a89089043 0x23b610e85410f2d)) (q (w 0x125248cc5c511bd 0x239c12e49239022 0x249602b834c91cf 0x97a493c84d0a29) (w 0x1d1c27849298c76 0x127c09f842b04be 0x37c3d2492b8946 0x24be21e88d0925b)))))) (q (q (q (q (q (w 0x1294236813f11cd 0x18fa473c43d093e 0x3240e9463f88de 0x24ce1d0882c9263) (w 0x24d601e827b05d9 0xde23d1c7a30759 0x145a49bc3ad0fc6 0x7c445c49398c52)) (q (w 0x24ee31d825a9173 0x88c03787a30a2d 0x18c42ce82608f47 0x24f614882f684c3) (w 0x12bc1d6493f8006 0xba2257c5170c32 0x145a4a0c4910b5a 0x131c1e182290f3a))) (q (q (w 0x251626284b09287 0x42c23c82b50bf5 0x1d4440e88cc8bf7 0x1e8a40ec4c70812) (w 0x11d43d247a38786 0x1dac248494788ee 0x252623784908ed7 0x12ba4a5c43d120d)) (q (w 0x125a257c3c300de 0x253e12f894d8a82 0x147c114879d1165 0x25364a6825c8f3b) (w 0x144a461c2b31185 0xccc1c3495188de 0xd424a9c3ab04ea 0x11e24aac38700ae)))) (q (q (q (w 0x10fc21144798bf2 0xa1421145f9850a 0x128c15484a092af 0x256e16d82c692b3) (w 0x224aec1950141 0x1441a1495f80ae 0xba2028c4b30962 0x115a010c2ed0042)) (q (w 0x17b21a1c2d5059a 0x1e541fb45ed8a7a 0x131c4a849618a2e 0x10a4151842492a3) (w 0x23fe47f83f692c7 0x108a4b2c59304bd 0x18ec3cb496784ea 0x11b42534969843a))) (q (q (w 0x25b613c837692d7 0x2552273c4e70a2d 0x25524b7c26f053e 0x1e324b8c26f050a) (w 0x12c221fc26d087e 0x66c0e949738816 0xf5c1ea827292eb 0x75426284f687ab)) (q (w 0x16743df825b0a2e 0xbec1fc85db0ba2 0x157c07343d791ce 0xf5a073c1010a9e) (w 0x16ac3e643d7887a 0x150c3ba40218042 0x157e0f682688a87 0xfe42d5c7950a31))))) (q (q (q (q (w 0x2ea3cac3c90446 0x239e2128423002e 0x9ca4bbc1d509ed 0xe641394979888e) (w 0x110c2114399873e 0x255e221895692f7 0x25f621182a1120d 0x24244bfc36d1131)) (q (w 0xb7439b4981887a 0x111c44c473786ce 0x11ec24f498384de 0x261e26f84f8930b) (w 0x1e5a4c4c21d04b5 0xaa444c498b843a 0x1574072498d84de 0x183c258455d8a72))) (q (q (w 0x10ac20d498f8c72 0x264e0f484f89323 0x23ca4cac1ef09f9 0x125a4cbc2d705b2) (w 0x64405048ed91da 0xfdc3cf83ae9333 0x267600a88b69337 0x26124b6c33d12d9)) (q (w 0x18f44b649858b42 0x264e26b89928c7b 0x10fa1ebc21d07ad 0x13541d2899f854e) (w 0x268e13883a49343 0x25224d2c05b00fd 0x8c413449498606 0x10362068956934f)))) (q (q (q (w 0x12ba4d4c2af0b45 0x26a41d544af8446 0x26a62db85c306ee 0x108a4d5c47b04e5) (w 0x136c27c49ad850e 0xa2614482f6935f 0x2f24d8c36304e5 0x13ea4d9c449087a)) (q (w 0x125227dc4c503aa 0xcf41bc49b58bae 0x9bc1408954936f 0x187630e83f69373) (w 0x9ac00785a904fd 0x9ac2d449bb8832 0x5440ab853c84d7 0x10d405384188b53))) (q (q (w 0x10d619e89a8814f 0x16923c3c1a90f0d 0xb0c17a45a5856a 0x26f616d849e9353) (w 0x1e32434c31510d1 0x26fe139831b088e 0xbda4e0c0cf0949 0xb6c2ec49c3850e)) (q (w 0x26f64de878c8bb3 0x1e322ecc5d91125 0x13fc4e2c2f70546 0xdea4e3c31b04da) (w 0x16dc4db49c984ea 0xfea4e5c3f70b9e 0x62c0e349cd871e 0x273e1af8350838f)))))))) (q (q (q (q (q (q (q (w 0x274621182ab0ec9 0x12d24e9c5bf0c25 0xa0c4bd49d5898a 0x11140f784f692f7) (w 0x13c4247825e93af 0x1e643a2859307f6 0x123e3ba86390ea6 0xc441f085d7092d)) (q (w 0x276e19e837693b3 0x1ec24eec42d092d 0x1f8c1be49df898e 0x162410347e38756) (w 0x27861b682728b13 0x127a4f1c545040d 0x108a4f2c27305c2 0xc4c1d149e7887a))) (q (q (w 0x27ae0f984fc93d3 0xf242d5c5ab07ed 0x27be11780a093db 0x13dc4f8c36909bd) (w 0xc444da83e093e7 0x25861e48960936b 0x12cc19d81c30319 0x17842b8840b0962)) (q (w 0x6364a3853d0a72 0x70e26884cf128d 0x88c21c84370319 0x13ac3a8822d0456) (w 0x145c4a8851309de 0x173c31a851d098e 0x174c3a285d10f7e 0xcee03783ac831b)))) (q (q (q (w 0x6b22b8c01312bd 0x30c08382d306b6 0x262a03dc07d00f6 0x1462083c3bd0f36) (w 0x10e44a341ad8446 0x150444442d3886e 0x77c112825a86b7 0xf6c1ec82728873)) (q (w 0x5040a2809887b3 0x34c06b84fc828b 0x8e405040d38022 0x58409c43db846e) (w 0x17861af834c8a83 0xe8a3cdc3671115 0x1092445c3a1130a 0x118425149478162))) (q (q (w 0x27d63a284ea92a3 0x1702492c35f1249 0xec44b645c1860a 0x33405f43b1867a) (w 0x27e611889ee93ef 0x10624fdc06f0b1d 0x1f5444149fd8bce 0x25fc27a47d58622)) (q (w 0x27fe236849492ff 0x4ba500c7bb0259 0x3843b7456f8ade 0x1ed412f476f9112) (w 0x281608980a09407 0x96a503c4730a29 0x40c42047b58f6a 0x56c1ad898a9413))))) (q (q (q (q (w 0x282e16383b886b7 0xcc41a782dd0771 0x11c212849d1032 0x1414280813b0826) (w 0xbd414f8291016e 0x18c00482c105f2 0x28363ed806700ba 0x252507c00700d6)) (q (w 0xb74198816b07aa 0x11c50783850772 0xbe417a829f0276 0x1ed2507c7db0582) (w 0x1ed628f851b10b6 0x1b3c36a85e30da1 0x198c3da821d0fee 0x128412082690cce))) (q (q (w 0x32c46583d512fe 0x3dc0768133013a 0x27dc05f85090772 0xa1c1c283830ef2) (w 0xa7c17d82750a02 0x28c16082f905ea 0x1f6c0038a0f00d6 0x20ec07145e3941a)) (q (w 0x19433540e38bc6 0x19b433783e701c6 0x1de2071c66f07ca 0xbdc17a82870052) (w 0x10a406680ba8bc7 0x13fc38a4a0d8846 0x284639f8716941f 0x52438b83230ca5)))) (q (q (q (w 0x16141014a138296 0x285641c866a8b0b 0x13da50bc2870851 0xa1c5064a198896) (w 0x212e425841c9437 0xff644485d707f9 0x10ac26289270925 0x9fa493c4fd09f2)) (q (w 0x1414339426b84d6 0x9742ca87bf1106 0x1424332427f8296 0x146c13f821d143b) (w 0xb74198427f8a3e 0xbe417a8281143f 0x121c04387d70f96 0x2886433806500be))) (q (q (w 0x1f2c1dd827f0cc1 0x288433380090582 0x38c02f806510ce 0x28863dd812884ff) (w 0x187a511c18b0389 0x5bc4d34a258fae 0x28a6157845c944f 0x10240c5884b0405)) (q (w 0x1ca439788630446 0x62c101484b8e46 0x1c74390822301c2 0x1d743d0841b0d46) (w 0x10ac0e4857b0aee 0x212c27c84f503aa 0x15dc26385468aef 0x19dc339865f0812)))))) (q (q (q (q (q (w 0x289428f86710cca 0x38c282805f00ca 0x9d41dd85010a12 0x9cc1b683d50706) (w 0xbe414082f505ba 0x21022a3c8670f96 0x51c01d804d0312 0x4c42c782030286)) (q (w 0x17ac3dd85450252 0x10241118647083a 0x1afc33e832301c2 0x1af435c86bb0d5a) (w 0x289428f85470d2a 0x1404033805f00ca 0xbd41ea801b04ea 0x38c13f85050a12))) (q (q (w 0xbe414088670f96 0x198c07188b08077 0x17c0328a250076 0x194004886700ce) (w 0x17c03287d700be 0x2201dc7db10ce 0xfc09740e3857a 0x6dc13181f48287)) (q (w 0x4c20a3c4f9117a 0x131c276427f8b0a 0x15de07088428a8f 0x15ee0a4821d04b9) (w 0xee1f3803b0cd5 0x1616001800700d5 0x22241e48223109d 0x163e28286ff08de)))) (q (q (q (w 0x246a01dc03b0cdd 0x1c4a2f5c1d300c6 0xc6c4e246958152 0x1f6e21e84248f97) (w 0x27404d80c910b9 0x21060e98063017a 0x80a421c31b0521 0x6161258185043e)) (q (w 0xa42425c80d1355 0x11bc28a484f8546 0xbd415d83a290bb 0x219e150829090c7) (w 0x127a458c4090965 0x9e417648bd888e 0x271618384969357 0x1ee2098c56b0261))) (q (q (w 0x1a5435b456b8152 0x1ee612786628d2b 0x1a22512c8e10d1d 0xef43364a2b8452) (w 0x28be1e483f6945b 0x190250cc09d1431 0x14942484a318622 0x236629888d89467)) (q (w 0x87443dc87b0aa9 0xefc47b83ae946b 0x158247bc51f0a3a 0x682072c0e50a76) (w 0xbaa0d0c2130a06 0xc1c15988890b5a 0xf0c13088828ac3 0x14742b042618452))))) (q (q (q (q (w 0x187427745618a3e 0xc1415987e08c3b 0x1b0a3f0c51f0a3a 0x258c146477b8ef6) (w 0x1b7c13c86d8851b 0x33c0658136946f 0x28ee13a84289473 0x28f6204873d0831)) (q (w 0x1f8251fc3610699 0xc4437947e1877e 0x206417a4a41860a 0x29160f380a09487) (w 0x1dea523c24d0cc1 0x168425246978d2e 0x1b0c12586ae8ef7 0x92c3314a498efa))) (q (q (w 0x1994525c0670497 0x293e15982e8949b 0x7d40d881b70425 0x3cc51c813904ce) (w 0x293403280670012 0x294604386409473 0x4f251cc05f1471 0x9243334a53816a)) (q (w 0x28e452bc66114ab 0x684078800894b3 0x22e4131805f00ca 0x293452c81ed03e2) (w 0x293403381fa949b 0x1a7c12786b4949b 0x29160f58a4494b7 0x291451c87b90cc1)))) (q (q (q (w 0x1a1a522ca59149a 0x1972526c3bd0792 0x1bd252cc6f7060a 0x131c33b4a5d898e) (w 0x2986263872694bf 0x1872531c4c70cb5 0x24da30ec51f0a3a 0x33c41e49378a3e)) (q (w 0x84c02a81a094cb 0x29a620486b894cf 0x23fe28f851d11fd 0x19da2c5c7bf0b15) (w 0x65c1094a6b8a06 0xacc18385ee94db 0x91c36d45ef8a3a 0x9bc1f14a6f8d6a))) (q (q (w 0x293440a4a7184da 0x29ce05c813a902b 0x28253ac0130275 0x29e60b38a7782c2) (w 0x29ee23584ff0821 0x13dc27c82ab121d 0x9bc48784fc94fb 0x29fe53e84df06d2)) (q (w 0x74a540c2710659 0xc0c1fc4a838266 0x33c065813a950b 0x2a262168492950f) (w 0x2a2e1bb85af05d1 0x10fe13785a1087d 0x1012546c43d0941 0xacc1d74a8f8b42))))))) (q (q (q (q (q (q (w 0xcae19582729523 0xd444aa8005051d 0x1494237876a851f 0x2b404b818e8ed7) (w 0x13429d855b0ae6 0x4b410182070016 0x164c3a785830252 0x81a04bc0e104b2)) (q (w 0x1d3c2c1812d003a 0x38412c80970b26 0x63e0708458812f 0xbd22adc4450849) (w 0x27c11f45738642 0x7b44d3423d847a 0x149c29486dc847f 0x10243af85209527))) (q (q (w 0x2a5619e87e28ebf 0x201a350c8130d41 0x7b427e4813823a 0x2a661c7866e952f) (w 0x74409e4a9b8cf2 0x17400480ed153b 0xaa44874a9f80c6 0x1b5a550c405151e)) (q (w 0x1cf420d827905ee 0xeec20085170c52 0x147426a82231542 0x10ac26280850d02) (w 0x2a8e12286df0146 0x2a9627c836d09bd 0xaa4225849d0271 0x2a9c5528404954f)))) (q (q (q (w 0x74c05b884f1546 0x2405080ed153e 0x13e427e806300ba 0x1b5a54fc2450db2) (w 0x102413c86e11352 0x18a439e84190836 0x2a841dd84010a2e 0x88c05180b70dbe)) (q (w 0x6d426d86e503a6 0x18c0048a9f1326 0x1a0436c851d00ba 0x13e42628245010a) (w 0x17aa54fc4fd0856 0x2a7c05784491146 0xcba54fc08909fa 0x2a86202826f04e2))) (q (q (w 0x19aa551c2450ccd 0x2aa60f68aa59536 0x2aa2555c1b503a5 0x1840044a399472) (w 0xf4415e83b89553 0x28a651483b8857b 0x28a2436c86d0cbd 0x12cc25882010666)) (q (w 0x88c28b83bb0812 0x1efc43686890e32 0x80628e85f10c1a 0x21b43388a3d0c51) (w 0x179420c486d8a3a 0x21b438982010812 0x140428286730cee 0x2a5c2158921098a))))) (q (q (q (q (w 0x2dc1c4824b154a 0x92c03380830146 0x2022100caa30116 0x248410081d300ba) (w 0x22c0fe8067154a 0x7b41c4824b1546 0x92c0458067154a 0x5fc12042019546)) (q (w 0x155c134417f84ca 0x5fe0e881b502fe 0x1f040ae860504d1 0x1f3c30280a08bcb) (w 0x9e454a47c194fe 0x147c334866d0ce2 0x23da436c8150cee 0x1a1432788ad1482))) (q (q (w 0xabc43686f90df6 0x2401b82f70056 0x243c099826d131a 0x27c0de87cf04d2) (w 0x2a5c42780af0f82 0x74c05b85e500c6 0x1740fe808302fe 0x19c5528921010e)) (q (w 0x804125808b1472 0x68a100c3891546 0x19822f2c1d300aa 0x212a100c24d0402) (w 0x13f441584f706d2 0x179410681d28f83 0x26dc4e984b69097 0x33409d486d867a)))) (q (q (q (w 0x20e2514c0d1121f 0x2a9c17b4a3981e6 0x9b43e54a3d909e 0x28e651c87788f97) (w 0x1ce2553c50b00ce 0x20aa556c26d0592 0xa8c27e4aaf8892 0x13f45524ab1870e)) (q (w 0x136c1394ab38712 0x24961c08924956b 0x19aa55bc2470cc5 0x14a44c54a999532) (w 0x222629288889317 0x21aa18dc31b1179 0x1494441486b8a46 0x22f61f589b69107))) (q (q (w 0x25ba2e6c3ed0b99 0xfb44b6496f854e 0x10e6291843892db 0x2ac24dbc5311509) (w 0x14c44a44a85873e 0x18f61f6863c9293 0x15ea2f1c0030bc5 0x14cc1ad457b8492)) (q (w 0x2abe04d8aae86b7 0x23023b0c52b0ec1 0x148c4a148c18a46 0x1e76292879c9287) (w 0x23b241ac5291069 0xfb41d848ed8a4a 0x41e1f281068763 0x1f8a4dac5311369)))))) (q (q (q (q (q (w 0x9242b347e387d6 0x2ac612289688acf 0x1f5251ac2451469 0x14941fe47d58a62) (w 0x986299826087fb 0x1892545c3ef1515 0x14bc49546258a46 0x249e29289269257)) (q (w 0x272a1ebc24507ad 0xfac4ed4ab987ca 0x26e61cf89b893b7 0x15ea4dbc3e9136d) (w 0xfb4461457b8a52 0x1e5629387949187 0x2ac2083c535020d 0x14a451a4ab18a52))) (q (q (w 0x9860ad8260946b 0x1dba54ac3eb1529 0x14c42c7476f8a4a 0x28f63d98a3c8b1f) (w 0x18ca1ebc53507ad 0xfc1764abb8436 0xf9e1f38279060a 0x1de255ec2291069)) (q (w 0x14744674abf850e 0x2b0e20484189583 0x9a2238c4710f49 0x10844fb41fb83f6) (w 0x14744f64ac5802e 0xc1434149ed8a3e 0xe944904ac78c86 0x9b4138844d00ce)))) (q (q (q (w 0x9a2564c1130906 0xe8c4904acb83ce 0x2b3e5388a8e959b 0xacc41048bb9176) (w 0x2d407b800895a3 0x92a569c13b0272 0x10ac4154ad580ba 0xdec2de875d0836)) (q (w 0x2b4c100851f04f2 0x3b405b86df0146 0x2d400480670db2 0x2b5412581390276) (w 0x2b4e12281fd0d2e 0x210e17a884305f1 0x19c4218ad30dad 0x2dc05a80090052))) (q (q (w 0x1a5c56a813b0272 0x2b4e125824503fa 0x256427c89a30659 0x20ac56488070946) (w 0x21c04580a1037a 0x2b4c40581cf04d2 0x3dc125813b016e 0x92c033813901da)) (q (w 0x2566523824b1092 0x268e0d180050179 0x210a564c1b31096 0x17403380090052) (w 0x4ec05a80b70272 0x210e1258959148e 0x201a4acc4c10825 0x2582569c0b7015e))))) (q (q (q (q (w 0x9024b0c51f0a3a 0x2b5e04186610c0a 0x2b5c34b86050475 0x2b5e12681fd037a) (w 0x220a47dc1e911f5 0x29f256cc5d10f7e 0x198409d8adb816e 0x93456b8aa303da)) (q (w 0x199a56bc24b1086 0x9141258ad70abe 0x6540ce88d495af 0x235613c8ac0833b) (w 0x91436c82011581 0x209455682909583 0x2b760148844955b 0x104a3f4c51f0fd1))) (q (q (w 0x258c2274adf88ce 0x15fc0f1444f884a 0x235438041e38aa2 0xc14125820100ce) (w 0x15fe13c86688aa3 0xbd409c8029108d 0x194c18386ed12c7 0x22c125813b016a)) (q (w 0x2b8617d8aa3010e 0xc0c18889630c99 0x92c09d80b515c2 0x2b8617d8aa3010e) (w 0x1c5c32c89631481 0x2d442182fb15c2 0x21c045824b0276 0x154437949639546)))) (q (q (q (w 0x1c5c12580b70e3e 0x19c14845518cb2 0xa4570c2f90e72 0x242a8813915c7) (w 0x2dc05a884315aa 0x21c045824b0276 0x30c0e145519546 0x125c24884f104ee)) (q (w 0x147421688010ea2 0x1cf440887450ce2 0xfec2e785d50ba6 0x80428f851d0cde) (w 0x22c2a889630146 0x92c09d80b71546 0x19aa0e1cad70cf2 0x93433081c31496))) (q (q (w 0x9362f6843a8387 0x9de2f580b50011 0x10ee03783bf1335 0x1a0413b82c10db6) (w 0x147c28e805d0102 0x291c36b824b0402 0x4f22a8c2af048a 0x17b617a8029039e)) (q (w 0x92c42380630495 0x291c12585ed1087 0x192c36b82f50aa2 0x10ec3284551848a) (w 0x9dc04182c10c86 0x80428f851d00ba 0x70c0b4864d0496 0xbd413382af148e))))))))) (q (q (q (q (q (q (q (q (w 0xc0c2a881690c9a 0xbec52381c30622 0x154602e82768877 0x1fa421684fd0dcd) (w 0x1b7c51e80a30542 0x1fc409e86d90b22 0x17b413a802900ce 0xc1c36b82f705ea)) (q (w 0x80436e80890c96 0x10ec17d824b048a 0x13da2f6ca470006 0x22c2f64963837a) (w 0x2a5c39f499b9086 0x1c4c05182a10fd2 0x4f437d8591147a 0x9d401480670fe2))) (q (q (w 0xc1c37682f705ea 0x17b40b4899b0ca6 0x92c10088430006 0x10ec17d8a470386) (w 0x194c18386ec8877 0x266e0ca84128bdb 0x74a56ac19503a5 0x2b5e0ca84d715b6)) (q (w 0x1c42300c9f50c01 0x10b439749f58a0a 0x180424b4ae58e42 0x70c09f82010a3a) (w 0x147430146018876 0x10ec0e1813f0402 0xa3614684288c07 0x92c12288bf0ccd)))) (q (q (q (w 0x211245fca470386 0x205a573c0030586 0x205e53d82f50232 0x11c243880f09f9) (w 0x100c27e4ae98386 0x13f2574c2f115d2 0x2ba417b893f0542 0x2b8c0338845147a)) (q (w 0x92c36b88490006 0x2222574c245148e 0x4fc2e687df0bfa 0x17aa575c43b0386) (w 0x27fa576c13301ee 0xabc2de846b1022 0x1fe42088a8b06ee 0x2bac3708aed09fe))) (q (q (w 0x2ba452586d904f2 0x80428f851d082a 0x291c0e1813f0496 0x1fe612286db0876) (w 0x3442dd89c90fdd 0x104c22e819d0be6 0xb9c159828d080e 0x2dc0e182010a3e)) (q (w 0x1b8436c8a470496 0x2a7a0cec0d9048a 0x9d456086dd0806 0x67436b82f505f2) (w 0x19c45287f10052 0x2dc0e985eb00c6 0x91436d87f90dbe 0x67621d8a470496))))) (q (q (q (q (w 0x104c07689050301 0x140428287f1008e 0xb04033884505ea 0x1fe636b88490006) (w 0x14040c0809d0bc9 0x1b7c46a86dd0112 0x19c36c8959051a 0x43c42b81d30006)) (q (w 0x10ec10081fd0266 0x121c0ce87f905ce 0x91412581c3148e 0xba4229841c90af) (w 0x20442d8875d092a 0x4f4051837b0b7a 0x4fc100851f0a3a 0x9e421d8a470386))) (q (q (w 0x215c3f886df08a7 0x19c36c84870ff2 0x291c12581c3033a 0x67428282450dc2) (w 0x67645f82450dce 0xac1dc82e3006d 0x114c46a8714848b 0x26d2229c43b0402)) (q (w 0x1c4c38e87f988de 0x4fc100851f0caa 0x1fe432648578386 0x80428f86ed0de2) (w 0x1bea4acc1c3027e 0x9122c7c6850b1e 0x114c40f89590582 0x1fc409e885715b6)))) (q (q (q (w 0x28456b800702d2 0x121c45f816302ba 0x22c041858f0a0a 0x291c1258067033a) (w 0x9160e1813f0876 0x112c1d28a430519 0x5fc49084f70556 0x914099802903a6)) (q (w 0x5a40fe85050826 0x20c04580670006 0x58c0ae80a115ae 0x121c0e1819d117e) (w 0x1bda0bfc24b148e 0x1fbc39188d510aa 0x175440884970856 0x1c6c46783fb04ea))) (q (q (w 0x19c045817f0e0a 0x80428f851d0006 0x291c0e1813f0496 0x92c2a8819d0876) (w 0xe920bfca47117e 0x2a5c27b83690116 0x22f437d424580ce 0x154638c84538e0e)) (q (w 0x16dc3cc808b07f6 0x10ac24b85fd0c0e 0x80428f851d048a 0x19c0bf843b027e) (w 0x58c0ae80a115ae 0x121c0ce88bf0386 0x1baa122c24b148e 0x9e413e8475066a)))))) (q (q (q (q (q (w 0x147c1bc837b0fea 0x22b447b86f8866b 0x203c15783350d0a 0x1fbc0e981330056) (w 0x2a5c27b82a1036a 0x204424b84950856 0xfec2e785d50b6e 0x4fc100851f0a3a)) (q (w 0x19c00d817f0876 0xa4c125848715ae 0x5a4122826d006e 0x58c42180a10106) (w 0x70c523815d117e 0x24da122c19d0116 0x1bec037833d102a 0x91438c87070d12))) (q (q (w 0x19c0bf82010116 0x20c125848715ae 0x291c0b1815d0142 0x5fe0ce88bf0386) (w 0x19e20cec4ff081d 0x130c33b417f82fe 0x106420384ab048b 0x1cf412581d10146)) (q (w 0x17f42db83790666 0x180426282010a3e 0x291c05b867102fe 0x2dc0bf87410496) (w 0x125a19ac24b148e 0x4fc28e83350e82 0x70c05b817f0876 0x19c335824b148e)))) (q (q (q (w 0x131c38143358496 0x4f457186f48b1f 0x131c004872104f2 0x80428f858f06f6) (w 0x19c031805d148e 0x5fc30083350496 0x4fc24b85fd0b6e 0x65428e843b0386)) (q (w 0x5fc30181d503a6 0x57405083350496 0x70c5238aa302c6 0x22944cd80a08403) (w 0x121c100844f04ee 0x58c0ae805d09c6 0x74c0e18a471546 0x92c0bf860303aa))) (q (q (w 0x22c42b4201866a 0x70c55188a502d2 0x1740318009066a 0x804216824b148e) (w 0x2b54209420182fe 0x2405088a503ce 0x58c19a8201089e 0x1740318aa302ba)) (q (w 0x92c243817f09c6 0xe920bfca470386 0x127417a42019032 0xcd6212828d0497) (w 0x130a21dc2b308b9 0x1f4c55144d989b2 0x5fe0bf81c3148e 0x1f3a077c0ef026d))))) (q (q (q (q (w 0xab400c41c3842a 0x18060bf8664855b 0x20fa301c16f047d 0x5744d3474182e6) (w 0x20fe1b184de8fa7 0x210e32d83070de9 0x1c4242bc4c70e55 0x1572456c6930786)) (q (w 0x1640df455d8206 0xd941b181be917f 0x233e26386c086cb 0x12ac46646bf8d7e) (w 0x235648884f88957 0x2136441884d1111 0x84a47bc16d0271 0xfda49bc2330322))) (q (q (w 0x141c2094959831a 0x272653a80089337 0xaa615482a709f9 0x137a4e9c9d30969) (w 0x28226fc19b0322 0x2dc0e949ff8166 0x148c315886a9487 0x291e4f98a968c57)) (q (w 0x1d4c49c4a4b8892 0x29d64f884fc9273 0x7cc2228a8b89ee 0x21640148334953f) (w 0x18c05b87f10276 0x16cc17743358826 0x24744574aa38eea 0x1ebc3d3873706c2)))) (q (q (q (w 0x2b564e18ac18076 0x9cc14183b505e5 0x22bc1e783d115af 0x2b0601d8ac115aa) (w 0x1e721dac3b505e9 0x1ddc20b479d82b6 0x52412e85930e7a 0x25fc2158aa70cc2)) (q (w 0x147c28d84a90812 0x11441148ac10ce2 0x190404586670512 0xe74042865f0112) (w 0x1cf601d83b5115e 0x27ec553c5030cc9 0x52412e85930b06 0x199c114851f0a36))) (q (q (w 0xb2403385e295ab 0x2b5433082f505b2 0x197c228873d0cee 0x22c0448641010a) (w 0xed4336803b115e 0xbd41618a148e7b 0x1cf43398a158512 0x1cf61da88af1152)) (q (w 0xed445788a91429 0x19043ce8666942b 0x1764044808b0cea 0x2b0432f8a7105ea) (w 0x1cf401d8a150ce6 0xec04283b50cda 0x147c28d8a02876b 0x8a40ad894c8e7b))))))) (q (q (q (q (q (q (w 0x19da3cec51f0a36 0x10041da494d89fe 0x216c41a43b58076 0x280e04586670452) (w 0xec28f8679098e 0xc1c3ce8666942b 0x260c21586750116 0x2243208a151132)) (q (w 0xd2c33b80670cc6 0xf3c13983d30cbe 0xec3db83d1112a 0xed433483ef0cd6) (w 0x2af4333434b8776 0x13f426281d50116 0x131c3e84a1589ea 0xec28f8a03157b))) (q (q (w 0x19c3318a150cf2 0x22541a583870546 0xf44335865f04e6 0x1edc1f783d3079e) (w 0x147c01d83b50cd2 0x2a4358434b8776 0x64c0e943b58dde 0xf4e21e88e68327)) (q (w 0x1c1a501c4090e11 0x1bd250ac6ed0566 0x2a42f44ac1807e 0x2b560dd80a08bd3) (w 0x1d62571c52d0a85 0x5fc5114ae98a5a 0x2b2656488f49447 0x1c8a510ca210aa9)))) (q (q (q (w 0x1eaa391c6c10152 0x1482575c29f054e 0x2822576c17f0a4a 0x28260978129003e) (w 0x1212577c14b04b9 0x7b40e942e585ca 0x220439986e2890b 0x14cc297872c8e67)) (q (w 0x24a60ee89289103 0xad22c4c589075d 0x8943f94af1878a 0x1fce2d48616844b) (w 0x57e0af81650141 0x5961e383c50b4d 0xf160d787f309a5 0x23723f9c2250a29))) (q (q (w 0xf1c57848dd8726 0x2bce25485e495e3 0x932145c0b90515 0x2c056424d818e) (w 0x113a005c129025a 0x2a056c4251452 0x1162005c5390ab2 0xef41fc45598bea)) (q (w 0x2bde008804895eb 0x1d4c31484e70ead 0x96c46e853d02ca 0x164c3a985cf0872) (w 0xb042b844e78ea6 0x2be655287568ae3 0x13da57dc2c105e9 0x2c42ad4afd887a))))) (q (q (q (q (w 0x11e62a784788ab7 0x153e54681131055 0x209a4f1c9e30aa9 0xd7c1d348278856) (w 0x27160ad89c495ff 0x1a141e483050a85 0x146422a83ae9603 0x24ce49985a088ab)) (q (w 0x2bd6292831115e9 0x1e5a488c3bb1221 0x6c43e74b03827e 0x5fc3a94b058366) (w 0x2c26223877a960f 0x287e39c8a1f05e9 0x21ee0bf80e110f5 0x26420584cb0965))) (q (q (w 0xe2420245df8bbe 0x2c3618f84a49617 0x512587c03f0dd1 0x11f44bc4b1195e2) (w 0xcaa4bcc4a3094a 0x80a193c979064e 0x1343c3432b81c2 0x1360bf82070406)) (q (w 0x4ea3c3c8d30271 0x102425b48d3816e 0x25e61dd8756896f 0x117206ac0d51205) (w 0x240e20488df0be2 0x2c4e0d981b703a5 0x179258ac14b1561 0x1f042504b17815e)))) (q (q (q (w 0x10f40b588f48f83 0x131c3484b1983da 0x2c7619e88529637 0x21d258fc3bd0e21) (w 0xc1437b48758292 0x2c861fb83f9071e 0x49c591c13b0cc1 0x97a093c13f0146)) (q (w 0x2c960ed815582aa 0x2a32593c02500fd 0x1972594c11d022a 0x2c8659083f7071e) (w 0xf243498ac71399 0xc0c32c49cd9642 0x137a520ca410c9a 0x149438b4b2186da))) (q (q (w 0x2cb618286ea9657 0x13dc1b382ab0749 0xef44e54b2f89f2 0x11240ba84a49663) (w 0x216c33141758646 0x216e42d86669667 0x18ca59ac0af0275 0x3340e94b378296)) (q (w 0x2a413c875e9673 0x52401f85669677 0xa4231895a8acf 0x1b5c01f864a88c7) (w 0x1aa44b686a292b7 0x23624b6c69f0d36 0x19422ebc9b70bae 0x8a434748d9877a)))))) (q (q (q (q (q (w 0x1bac0378682967b 0x2d0605985e4967f 0x17ea5a1c43d09f9 0xb46289851705a2) (w 0x2cf22fdc99911e9 0x5923b9c25b0ee6 0x2ad427c4b45844a 0x2d1e10d8642956b)) (q (w 0x2cda2d2c29b0b49 0x137c27c4b378a66 0x42a480749693 0x1a3203ac04f0003) (w 0x13f22a4c6830566 0x11bc37949139226 0x77437b4b4b8de2 0x14d455d4b4d8d62))) (q (q (w 0x128408e882a9577 0x2d461de870a969f 0x14ea5a9c6310a2d 0x13da038c07100e6) (w 0x474250407389ae 0x2d5e0548ac296ab 0x1ca2580cb010c9d 0x1ba25acc6d501c2)) (q (w 0xfc3b74b019602 0x1dbe37686530bda 0x2d6e04e809f02f5 0x128a13fc0e104fd) (w 0xc14320458b8b16 0x2d7e1fc866916bb 0x197a5b0c03f0c81 0xf243494b638792)))) (q (q (q (w 0x2d9e1e4868296cb 0x2d7a5b4c3c90d1d 0x20543ab4b6b877a 0x3444ba8a4696db) (w 0x25d60f5809d0192 0x2dbe33483030ce9 0x205457c4b7187f2 0x1cb43ea872896e7)) (q (w 0xff439447d58cba 0xfc45b643fd8e5a 0x1bac01f865096db 0x2dde58985e496eb) (w 0x1a1c386818d0e1d 0x136c1d24b798e22 0x18dc24484ea96f7 0x1fe2244c6390e8a))) (q (q (w 0x23645a8870d029a 0x2cc439547f9877a 0xc0c3ac4b318e1a 0x2dae5b5866c96fb) (w 0x12ee25d83811241 0x2dfe27b841f0985 0x2e061c384f30845 0x2e041c18421152d)) (q (w 0x12ec2428b7f0972 0x7441c184288843 0x108426084bd1242 0x5bc5aa82688843) (w 0x12f63fc83f68977 0x1fa3fcc2dd07b9 0xc40244b55806a 0x2e06460872a96ff))))) (q (q (q (q (w 0x1d563aa83c91635 0x2e0e58d87510d15 0x1d561fb875516c9 0x24744b885710f51) (w 0x26b44e887650ec6 0x2d022b8c44f050e 0x180c2fd4763813a 0xaac4c345fb83da)) (q (w 0x644523844b04de 0x1d424b8c1ed11ea 0x19743ad865914c6 0x274059884a930f) (w 0x2d060f5817304d2 0x292e0f5809d1495 0x1a441e48ad907ed 0x1d4c3054ad98e4e))) (q (q (w 0x9a25c2c42d0c17 0x2e1e0e988f50192 0x10825c4c2870ecd 0x1104415442183da) (w 0x2e3604d81731717 0x1dd43cc848907e9 0x2e3e52585fa87eb 0x22de00a8383116d)) (q (w 0x19b426383bd07e9 0xfd633c86750cee 0x157a5c8c43d152d 0x17925c9cb5b037a) (w 0x14143364b9594fe 0x23d44d185e4972f 0x29862378a609347 0x1c8438e84c710b9)))) (q (q (q (w 0xc44444485d8e3e 0x2e6e0a689d89733 0x10925cec46f0c6d 0x2c025cfc0b301a2) (w 0x27363a985cf139a 0x1d644c3831116d1 0x2c063a9861b0eae 0x2e4457e84211341)) (q (w 0xfc45b9442189fe 0x19c28080831343 0x108630083f10842 0x128c40a82fb0a85) (w 0x5bc2af811d0a02 0x21040ca83f10142 0x2da621081230106 0x2da428080671341))) (q (q (w 0x26c42f4b698106 0x217c3008b6890bf 0x10840418841032a 0x117c4f344218246) (w 0xe9415482a110fa 0x2e4457e836900ce 0xdec13a82f890fb 0x2dce2828b7296d3)) (q (w 0x20c03383f110fa 0xe0c1d2487d8c02 0x279c4cf8ba186d2 0x2e8e2098b9115fa) (w 0x1743ebc7d705e9 0x2a944e6875905f6 0x2e8c285808300c6 0x19c1f8842110fa)))))))) (q (q (q (q (q (q (q (w 0x10d4362487d8c02 0x1b4c36486c707ce 0x2db40bf86490d9a 0xfdc2e787df00ce) (w 0x248427b8389093a 0x6cc404881504d2 0x268c47a805d0106 0x10841f881231496)) (q (w 0x2c7221ac50510fa 0x1b2436a86c70c6a 0xfdc0bf85cf0da6 0x60c0338aa51342) (w 0x10d40418841102a 0x10841f881230a0a 0x18c3eb443590fa 0x173c5b18b5e8faf))) (q (q (w 0x2d8c2a148418ea6 0x142c3eb82fb10fb 0x20c02e86011082 0x1a3a210c4350842) (w 0x238421ac6430622 0x88c49c47d78eb2 0x131443e83f3086a 0x1f5c1c4866509f2)) (q (w 0x1f5a21ac0830842 0x210603383f1154a 0x2e4c27b4435886a 0x180421a487d948e) (w 0x108604384210106 0x13c221ac4c70ec1 0x186c5b282fb067e 0x2a943a987570eb2)))) (q (q (q (w 0x20c300826707e2 0x19c21081d503da 0x7b404186011082 0x2e8a19fc0870842) (w 0x10860f68b8f0a0e 0x163c215896706f5 0x173c2db861d09e2 0x18761fb85d30e8a)) (q (w 0x1cbc38289cb0e21 0x2b0432d461d8c3a 0x272c587864e9083 0x19aa49ccb751082) (w 0xa4095893916d2 0x84c051813f01b2 0x64411781d304d2 0x173c2db85db0f76))) (q (q (w 0x2a94031884707ee 0x142404188150842 0x48c1f8833f0a06 0x289c2818b410142) (w 0x75430e412b867e 0xfdc2e787530256 0x141c2098421154a 0x142440a81230a06)) (q (w 0x19c04183f1067e 0xdec2bf87f48257 0x1f84374457f91fe 0x193c34286ff0df2) (w 0x173c2db89390afe 0x35c156457f87ee 0x47e08f82e481af 0x812156c1230e65))))) (q (q (q (q (w 0x5fc103420582fe 0x80e0bf8202840f 0x942172c17f0aa5 0x5fc30c425182fe) (w 0x18660bf877e8aa7 0x293a30ec3ef1355 0x14cc4e2473387da 0x1f8604e8a9e8eff)) (q (w 0x2c621f4c3e911b9 0x14ac54448dd8892 0xf961f28af491ff 0x2c92411c2491045) (w 0x5fc2c44939848e 0x259e1378b088b13 0x15aa43ac24910e9 0x5fc104456b849e))) (q (q (w 0x17a612785e88413 0x24a24d0c53113b1 0x5fc4f14929848e 0xfbe1f78b3a9357) (w 0x12ba4e2c1ed148d 0xfb455144af82fe 0x273629387569397 0x25a3b7c17f0edd)) (q (w 0x14b41f440978492 0xfb61f68a9087d3 0x2632195c17f0655 0x14bc43a498d854e) (w 0xfae1f5886c90eb 0x18fa436c52f1251 0x5c4193463f8a4a 0xfbe12783ee864f)))) (q (q (q (w 0x2662095c0870255 0x289c134821302e6 0x20ac59c88069253 0x120c4948265041a) (w 0x15fc42280290576 0x142440a88470eae 0x20c0958a270a0e 0x140c2108aa5010e)) (q (w 0x18c1f88123067e 0x84c50288068aff 0x79c1338263039a 0x1084095857f03d6) (w 0xfc4091833f0a06 0x99e182861c8257 0x4aa210c26f1501 0x2cc4380412b80ce))) (q (q (w 0x146453088568aff 0xff2494c7d50a2e 0x261a1fec65d0622 0x10b438e49878622) (w 0xff44c38889092e 0x9a409f86751333 0x1efc3a28929042a 0x17542e885d31022)) (q (w 0xfc440a8aa507ee 0x334425855e9253 0x21f44b8809d12ea 0x140c04380831252) (w 0x142428381230256 0x27fc4254929867e 0x84a4b8c231045e 0x113c087897583a2)))))) (q (q (q (q (q (w 0x25c41348b9f02f6 0x141c2818413010e 0x2766237865692e3 0x20442bf8b9b0926) (w 0x27624f1c3f70baa 0x125c24989d98622 0xfe44ec851293ff 0x181c2ff87990f7e)) (q (w 0x19d449084c513fe 0x140c04389e30712 0x142440a812b0a0e 0x17fe1f88083067e) (w 0x269c303c9ef0abd 0x104c48285ff027e 0x25c443e842b0a0e 0x4ac19f85031252))) (q (q (w 0x19722ffc123010e 0x53432f865b031a 0x1d142ea88111332 0x2a943eb86750ba6) (w 0x73c227414d87e2 0x104c40a84bd029a 0x7b455285070a12 0x21c28185ff03d6)) (q (w 0x4ac19f83f10106 0xefc321412b80ce 0x26d4324414d8ca2 0x10b44d0418d8da2) (w 0x1c7c1f386f2867f 0x12f6237871487cf 0x4fc17d842b094d 0x22c095866e8bff)))) (q (q (q (w 0x24a620483ea90fb 0x19fa4b8c17f1231 0xcea4ccc6c90786 0x22b436a833d12e2) (w 0xee24b8c6930e22 0xf0c32f49a186be 0x27406889c4934f 0x22f413c870893b3)) (q (w 0xc1c30e49e386f6 0x2a6439f860a93df 0x289e0b1866093ff 0x17940e9820b0269) (w 0x9a404e8661015e 0x82e0f5887d144e 0x1d2647f87490ea1 0x4f2513c0f31091))) (q (q (w 0x25d63008a2712ea 0x1c5431f84c70911 0x25d458086770e2e 0x20c40a8087027e) (w 0x3ac09c4489954a 0x2c044ff8b8092eb 0x75405089750c02 0x82c2448acb04d2)) (q (w 0x20c043887d0cc2 0x94429c4489954a 0x1f54116822b02b2 0x1a4c32e83fd0fae) (w 0x2a94244871b0e5a 0x7040418087102a 0x1d220acc87d04a6 0x1c54389846f098e))))) (q (q (q (q (w 0x1b42116c7190e2e 0x14240c686cf08de 0x261c33a418d82fe 0x6343a987590c36) (w 0x5a409f8aa5045a 0x21f4330826902b2 0x11bc54d89b4831b 0x1c1439687290cba)) (q (w 0x4fc0b4818d0e36 0x63643e866104d2 0x261a116c17f1439 0x1d4c3ac8b810c36) (w 0x94655281d5045a 0x8b43a985cf0ea9 0x2a940ea8251011a 0x5fc28486ca84a3))) (q (q (w 0x75412887191182 0x2344c34251954a 0x1d5c3ac861b16ca 0x142436a817f160e) (w 0x2a94128871b0e5a 0x113a0acc159031a 0x104c0ac818d816e 0x56643e86610416)) (q (w 0x1b34324833f0d95 0x1c32128c17f0da2 0x1d6430d83bd130e 0xcfe55287530eae) (w 0x1c6438b84350e25 0x9465528251067e 0xff6363838f0d95 0x1414134813f04a1)))) (q (q (q (w 0xc4454d875884a3 0x1c14396865d02fe 0x141c12886d50e36 0x1802128c26902d2) (w 0x141419f44358a0e 0x12264608718867f 0x122419f808d16e5 0x94455281d5086a)) (q (w 0x94643e866102b2 0x1c6c0bf859f13e9 0x2a9428382510daa 0x119c3f8425182b2) (w 0x56412880b7089e 0x566105887d0cc2 0x19d43388a5f0ec1 0x566045815884a3))) (q (q (w 0x19fc1c7846f13d9 0x1b3c36386d10d96 0x2b6438c433f82fe 0x1c5a233c761098e) (w 0x21745528467144a 0xf6c19f87530c52 0x27b219fc21513f2 0x146431487531536)) (q (w 0xf6c38d8b650d26 0x1c14396872908de 0x258219fc215067e 0x1b2c33f838f098e) (w 0x5fc4fc86c70da6 0x23843374467842a 0x1d4c30d8b830913 0xf6c2338aa50cea))))))) (q (q (q (q (q (q (w 0x1cbc282897088cf 0x141c23383db0e0a 0x2c4c425433f867e 0x198419f83db816e) (w 0x564131820b10fa 0x82e469866082b3 0x4e20acc08b02b1 0xcfe40380a10226)) (q (w 0x1d043e7816b03ce 0x119e0ac887d0cc2 0x198405b816b0275 0x56443e84670d8f) (w 0x198440589f888cf 0x16aa382c46710fa 0x14522d5c71b16ca 0x1d4c47086291636))) (q (q (w 0x16ac23686010cde 0x99410a880708da 0x98c3828861154a 0x212a0acc15908ce) (w 0x8dc11c80a1015e 0x21f433083db02b2 0x566045846704c6 0x8e60ac85030c01)) (q (w 0xad2131c4890cbd 0xf84320430f861e 0x23433787530b9e 0x22c33a8aa504c6) (w 0x204c41742398472 0x5ac3e7886104c7 0x79c0f5833e87b7 0x20ba19fc16b07b6)))) (q (q (q (w 0xcfa1edc82b121e 0x21f428186610106 0x1b1c0ac823909fe 0x566033823910fa) (w 0xd0c1ae84cd0f49 0x8e611181ad0a2a 0x236219fc08b0d95 0xc2c18744678622)) (q (w 0xc3e04e8b168617 0x26b450b80cd0ae1 0x13363dd86188913 0x15c6365876f0e29) (w 0x9ca2d5c16311a5 0x14141e783d1087e 0x2740f5885e887f 0x1c1649888f48d8f))) (q (q (w 0x1b52397c0d90405 0x155c3c343fd87fa 0x1d261e489588e83 0xfd23aac0290271) (w 0xfd61f88aa50a12 0x1b8c37287490d01 0x56452b83f48e93 0xfd434b825087eb)) (q (w 0x9461f88aa502b2 0x6040e882350425 0x3cc40287b3027a 0xfc40ac8009012a) (w 0x21ac33b425184a2 0x22f4572425584aa 0x95427784f10b1e 0x2de42db87bf0e8a))))) (q (q (q (q (w 0xfdc2e785d10ba6 0x2a940408749102a 0xfc4552857f07e2 0x1740ac82510a12) (w 0x19dc263875084a3 0x1d4c30d86750ce2 0x94412ac3f1154a 0x19940bf825484a3)) (q (w 0x956281825184a2 0xfc43ab80811029 0x2ba43ab850108ce 0x2a9412882550c02) (w 0x946033867507e2 0x3dc16188170271 0x8940a2863284ab 0xfd63ab816515e2))) (q (q (w 0x2ae2128c2510cf1 0xe3c36c8467877a 0x15fe37286db0db2 0xbdc2db82750fd5) (w 0x2541fb83230b9e 0x163e1f88159154a 0x1a741fb87bd12d9 0x2be22e9c3f10d42)) (q (w 0xfc42c785d30492 0x3cc47b80948b1f 0x1a0c3bb89da8ba7 0x2ba431e85bf05f6) (w 0x1a44124838f0eea 0xefc33d868b0d0a 0x174c281858f0cda 0x1a722c7c15907e2)))) (q (q (q (w 0x19aa233c6a908ce 0xbdc13a867713b6 0x18e457485bb05f6 0xfc455284670492) (w 0x9e415985c088cf 0x1a9434e869b0c8a 0xfc412486a30d42 0xdc61b8807e8b83)) (q (w 0x5842e9c9370141 0x2014014867b8f66 0x15fc2c7884508ce 0x119e12881590a06) (w 0x20122e0c5c111c5 0x119c2e080f30cf6 0x15fc2c78aa50102 0xfc412881590a06))) (q (q (w 0x119e13c86f487e3 0x208a1f8c50707e1 0x19b22bfc2490c76 0xda1f8c06707e2) (w 0xa417a458f862a 0x12de19e84b68b83 0xfd21f8c3f1108d 0x10e427581e10866)) (q (w 0x18e43a284c71182 0x1c821fac7530b26 0x119e45e837b08ce 0x167a0aac1e102a9) (w 0x19aa33dc38f02fe 0x199433d86a180ce 0x59c59a43f187e2 0x59c05781368cf7)))))) (q (q (q (q (q (w 0xfc61f8866c8e93 0x10e431583931621 0x164c10e83f51562 0x29721fac17f0ea6) (w 0x10ac4b544e789ce 0xfc23a8c4eb0a2a 0xfd433b476f8a12 0x198433386650ce2)) (q (w 0x19921fac1590ede 0x11b43f94787843a 0x10ac14d849f02ca 0x131c46084eb03c2) (w 0x1d4c30d82fb0c52 0x1e2417984e68fab 0x12943a880ff0276 0x96c09f81e107b6))) (q (q (w 0x1f54369821d1562 0xbec3ab86290b26 0x3fe3a9861b0eb2 0x59422d80df0a79) (w 0x131c14986d30e4e 0x13ac2ec81e10a1e 0xabc4de842b0c16 0x17c417d843901fe)) (q (w 0x1d5c3ac85930c36 0x1414333875311be 0xfc43b783f50c02 0x1a8207fc15904a2) (w 0x1b5a07fc0ff071e 0x140407f4293946e 0xf2434040ff87e2 0xfd6596865087e3)))) (q (q (q (w 0x19e2273c4090875 0xc8c57d453d81fe 0x1dbe15b83a28ea3 0x277a05ac0b510b1) (w 0x15dc32d47d58452 0x15de36987271082 0x13623ebc34b0809 0x19c45744d9832a)) (q (w 0x1d2c5a386488fd7 0x1f5c01d47f384b6 0x204e1a288f0900f 0x2240bc1390cc1) (w 0x19c031805d10aa 0x208e45780671156 0x208a425c08b0075 0x146c3f9482380ce))) (q (q (w 0xb842ee47f38a3e 0x215617b82811126 0x26f20b8c17116fd 0xbd415f85d90556) (w 0x211c16083b890bb 0x274442fc28315fe 0x1dbe3b782f490fb 0x18c01d840510fa)) (q (w 0x208c28285010826 0x18c42f82f690fb 0xec43e882310fe 0x129408c817890bf) (w 0x236c42f891f087a 0x141419a84130116 0x21f404485090a02 0x208a19ac8230076))))) (q (q (q (q (w 0xec1e783d115ae 0xcd645588af066a 0xcd21e8c14b0925 0x1dc4444433580ce) (w 0x24723b8c8650a3e 0x100c01d485f868e 0x19c4554865866a 0x35606a876290fb)) (q (w 0x19cc22780a30ee1 0x198441182fb0cea 0xec190831f0d4e 0x253c33a444f866a) (w 0x13d427c842b03aa 0x147c28d86a7089e 0xcd4190831f05f6 0x21f420980d50076))) (q (q (w 0x228c0c6444f9046 0xee440f844f016e 0xcd4190831f0582 0xec432808b0cce) (w 0x141420980d500ce 0x24411887d0a12 0xc643e4805d00c6 0xec19a887d0626)) (q (w 0x1fac2808067115e 0x113e0038a0a866b 0x71e28f851b038d 0x147c28d88330a29) (w 0x1d8e15b889489eb 0x1cf23b8c3350cc5 0x1e923e4c1dd0152 0xae444a47a5852e)))) (q (q (q (w 0x207e23d88948fd7 0xe6c3f587a91126 0x1e9c01d482390fe 0x20ce4e188548f4f) (w 0x1f5639087d50d15 0x1ec242ac30706b5 0x21428f8857167a 0x215e01d808b0cce)) (q (w 0x1941c080e30771 0x38e01d889500be 0x215c43c87470fe5 0x22c3338089010a) (w 0x1da436643818076 0x199c04287210d16 0x1eda3b4c03b0116 0x56c49140e381c6))) (q (q (w 0x29745318599060e 0x147c28d87b104b6 0x147c40f892a90cb 0x1f5240fc3890076) (w 0xe2428f881f0702 0xec0458667010a 0x38e1a580e2903f 0x8a43d88a6110c9)) (q (w 0x21f601d80890a3e 0x11bc20580510e4d 0x1f3427a85650b6a 0x1242028c4e5085a) (w 0x13b453084c71086 0x101401d440b8a36 0xec44d80e30923 0x16d644d840481c7)))))))))) (q (q (q (q (w 0x124601d889b0921 0x139452e877f14c5 0xec044886509ea 0x22ac07187b689cb) (w 0x147c59988c881c7 0xb6c17a44f5866a 0xe2428f892b0f9b 0xcd404586671666)) (q (w 0x38c1a58405112a 0x37c08648658076 0x18b4239814f005e 0x1c9432c86d10e3e) (w 0x22cc38e402f8452 0x13c401788790e12 0x133c26887bf0e8a 0x13d43d885950b2e))) (q (q (w 0x22428f851b0452 0xbe01d808b0cce 0x1a34345815b0f1d 0x2e24017868f0c86) (w 0x2141cb83890a06 0x22c3338b330112 0xec44a82cb066a 0xd2c20280e310ca)) (q (w 0x270c449402f8076 0x1cb43df851908da 0x8a427a82610b2a 0x1ca4349865d0786) (w 0x38c28d802f0e22 0x199c5998089010a 0xbe19a803b0116 0x43607185d905e9)))) (q (q (w 0xabc32b881d0cb5 0x188c2ce82f50e96 0x1f54086885710f2 0x10141c483971712) (w 0x22c3338b330696 0xec28f80850112 0xbe01780e3066a 0x11b41cb8b891125)) (q (w 0x1efc4198519080a 0x13d413085950e5a 0x1974333885b0452 0x2240458693115a) (w 0x38c01d851b010a 0x1ca419a86c10e22 0x2f805e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,50180425800181033961131493015947657256),(8,13356040329),(16,55497418992198156086805039802011418694),(23,74962034874236435128975455),(29,1835103),(38,6368958884011645846577117779017768),(40,18581704767538775272976997447578050736521906089696792131633208),(52,14429905034),(56,1824007880823758854),(57,1121529913448792245),(58,3062420740409147867142),(61,47189460052425859839010432891090083866),(75,174243515532930815350438074963846827999279),(76,222104838832168),(83,13208413748962376736809),(86,9150666051479267565734),(90,8633913996643820191879),(105,136903694803081),(106,8929264587446643253417),(107,15637487750),(110,32340684347767820887670790),(113,114363035353183),(114,17531121683048928624328710),(115,32038452901873012317683722),(119,1058442681200779430),(127,614087779472288341232139903070),(131,3579078221850571399216),(143,16108069005),(147,3288653839),(149,7121267441558950232111),(152,38689094494803009225408526),(161,91276814245717717129936913),(162,1819489987075645487),(163,1121530462130905270),(166,8043483056850581823504),(170,96718788480624496822525969),(172,1116998822741934174),(175,98967926202513),(178,224306882388040),(184,8892267487367984668808),(186,1121528812259319953),(190,1080969475564880016),(191,516155),(194,1414162722278776874),(198,74962256293718160435437736),(199,13355929156955920621615),(201,828762948898177171),(206,16309338339),(207,102266997989522),(208,6936818044912748806290),(214,14020102016151365050397),(225,1085473625417834557),(227,34760122488061558675406903),(241,2361439976303886696488),(251,136352328261814),(253,9150454358654328373421),(256,72543814295621553272455312),(257,1414163272303001642),(258,1414163272303001626),(259,1414163272302936090),(260,4722789853673566847002),(261,127005875372078),(274,224854490456104),(278,1794111),(284,4237634337858100592877346213997377552313024541),(286,105565801365660),(287,9187347846252058771629),(290,1099002567986659442),(293,1085495617194115249),(294,36271648864101102483046444),(296,614090803521052000414520320094),(298,8855495627750747005067),(304,34156102417208352006447121),(305,74962293200719306162569384),(307,100949106403997718168084494),(309,25995004526041467670028294),(315,828762948495360138),(319,264937908971150434294726705166),(324,118211460325511),(325,1040455772629491847),(326,8523413693231168536710),(327,4908912642396202648349303235002568),(329,8486466157489234174016),(338,1121528813870252208),(340,136903225057464),(342,1080969473349263407),(346,222656742391880),(350,1013430326776144011),(360,7707632597100673135379230344486984),(361,4464621032526035189812),(370,1819489438058070062),(389,1824019977129828369),(391,8929061902373466005673),(395,116562259992721),(397,1121528814205788361),(398,129205167055014),(403,1121528812594897041),(405,11585037196439035723823),(410,1499231),(413,104575551798932480008347677),(415,106115355115578),(417,1630361895557636173),(421,1810527),(429,4169446089803314978833),(434,7859263338288086687922),(440,9039895505146307911820),(448,599235521426034718407748419640),(458,4427619445341766123592),(460,136903762043084),(465,136904298930380),(472,284757342233196325944452268058),(474,8486430115490425069607),(482,297140974715081595626671513649),(488,111225898279994892218802223),(489,75264524642109965081100456),(490,121510733349021),(491,616566985867583821208428748859),(492,123709890822301),(493,74962293200719305290145964),(495,123160135155868),(496,12987016787982040104977),(498,1585329197751689233),(499,6774919088359350094986369808326673),(500,1585333595798102089),(501,4243192539750364536882),(502,12765628834750780792858),(503,316947410622438421332469669935),(504,864776896872423488),(506,8043708236831950323793),(510,9150593984536695742522),(517,511845829245820097466151702710355034366008),(518,9187573052624927908041),(528,1008923428546789520),(538,1925183),(540,1441218405574623285),(541,13355924648408021327914),(543,1085494518890602715),(551,70730278001252019864174739),(553,103371422700298190545748056),(554,63145347830451359732031829871780257818),(561,130305953980587),(563,846824135369716860208856891479),(568,279807396055062014500664606760),(572,33853944816841031007174696),(578,1121502422369714342),(580,74962330121229603585056975),(583,2596448044912654372142095438168120),(584,986407079610220639),(588,9187577559523492823249),(597,109412103731213275081891914),(599,7708172398800219968447085843800093),(603,111829881547431942942285874),(605,1085495066498629805),(606,1053965465691201632),(614,15975362285431414972430),(620,8966135550450710536373),(623,1103498469489172659),(624,136355885252793),(626,61149396659298084218888337447960674360),(627,109412029908202684592807978),(634,1441288226576277533),(637,1121523865060548665),(656,233105055793214),(667,132505110650929),(668,213308745809960),(669,222652312666118),(670,74961887142613322904117342),(671,3449143),(672,132502896615594),(673,4722803383716721328190),(674,3547451),(675,13872528070710058090552),(676,8634004053787322966044),(677,3514653),(678,3547421),(679,75264524655624065786445995),(680,103372086810108647520862296),(681,1414180314733232157),(682,237503102304318),(683,106114953126063),(684,1914089222441812010),(685,1121523315976298665),(686,18438258805648117498970122),(687,1121502422705299632),(688,279806791001833873881163767822),(689,3350827),(690,3187043),(691,38688541105998743982129169),(693,38689426680315922522431502),(695,2596428235151315378489095767769102),(696,4746638506658633277096109250314287),(697,123708951314577),(698,3383607),(699,4908922542288632348093734931931183),(700,3121473),(701,1441187618846269457),(702,3547447),(703,4722789856972504424465),(704,3350841),(705,3383611),(706,14362787979),(708,232760536037143348928926007322),(709,126039408962314107573993532),(710,1441187618846343216),(711,72845492303143909704466573),(712,64685206127272410331078795),(718,3547457),(719,53332421574718),(720,132506252378321),(721,114363102478407),(722,297140974715045566830726447156),(723,224306009833544),(724,1842034374364004401),(725,1040437629077020841),(726,3023183),(727,2810191),(728,3481935),(729,3514703),(730,1013430327178821832),(731,3383639),(733,3449175),(735,3514711),(736,114363102224523),(737,3383643),(738,3416411),(740,3514715),(742,100949254004974105169363023),(745,6899906536868590977181),(747,4169450606599229636687),(748,74962293200719307437859016),(750,74962293200719307437867208),(751,8195009592078595304595239553302568),(752,981904030141407378),(753,7933036814229268979851),(754,8929061902373466046630),(755,3449191),(756,3837386676579871416367),(757,101167352037514),(758,8265069165717538734161),(759,2292179712603247737977171568050193),(760,3416427),(762,3481963),(764,1085494518957662409),(765,616566985831122729758635704488),(767,1085497259615461425),(768,1523775),(769,9187564022332975931565),(770,12685009069),(771,75262753556496865457176744),(773,38690090808160015501213752),(774,3416435),(775,3449203),(778,75264118786712700272099528),(780,11142315338119512449038),(782,12322888959833724805134),(783,127008023109834),(786,299616552525281457370682630206),(787,96718788228421268221132829),(789,4464630031478080127036),(790,36573880323514957748928556),(793,4722789856972907184176),(794,3383667),(795,4722888959806357078078),(796,230906032537662),(797,176480206962750),(798,316947410474810426097557692478),(799,4169446097500903030832),(829,132503433502889),(842,8486511180284925698087),(843,105565599940671),(844,559606930624056423382736355374),(848,1499222),(851,1080959577744744497),(857,9150593984536427307062),(863,1117025760709615670),(867,8892199940522950074524),(894,9187528005075795230806),(898,8486331036855090684078),(913,9150620988537844391975),(919,1414224295265525810),(920,8264925050529462878257),(921,12322906976431257542726),(922,100949475365906288218857546),(923,14832836817),(924,13893189833),(925,1612398074985767010),(926,3505174138770610847782),(927,9150621011627119288416),(928,869293695874433163),(929,423374103261872157),(930,3449209),(931,3088705),(932,1085468127255675049),(934,1094503917638443206),(935,3383599),(936,1085487920612253835),(937,227057741840446),(938,111612242813067),(939,4722803383716721393726),(940,4722803383716452892734),(941,8855473062466563088465),(942,3481959),(943,316947410622438425180156444710),(944,36574286196931022201487422),(945,8302021240799134081227),(946,9150666051479267770566),(947,119311240388806),(948,599232499111400109041227587610),(949,4169446102999400841278),(950,91277699689437103546294314),(951,9187491979034602635471),(952,778294),(953,792354166447780901173894512687),(954,235304079048766),(955,13960339527),(956,1035927981598785670),(957,1085495068646342832),(958,102266795728959),(959,13577312602188029632529),(960,911162559004888571988586995760),(961,8356652372349728772538716756885552),(962,7637848342013284106256),(963,12482781245),(964,136355079839911),(965,1085481323408703627),(966,1085496168627699916),(968,3505174140419945349146),(969,1044962122311065775),(970,3984933620767533785117),(971,11806492703664571375664),(972,3514721),(973,1013431426891849928),(974,34155991754766555199807505),(975,2892123),(976,3416379),(977,38689906295681632461873181),(978,26901698881742490174849064),(979,995415928199569503),(980,1040449725382910154),(981,1094495120471548102),(982,3481903),(983,123709286916303),(985,11745444009),(986,9150012938262692683814),(987,14631419999),(988,12214329391),(989,3547439),(990,2892119),(991,3416445),(992,9187564043773251289260),(993,9150593972441799458873),(994,4427475312559356477480),(995,7121294495597676847276),(996,36573806500499419121975343),(997,132506856317129),(998,130306088231117),(999,1085473625686343855),(1000,1794162),(1001,869297544769167533),(1002,4908912623654347053973608799387704),(1003,123709555343455),(1004,842272648134213766),(1005,1121528813870399654),(1006,842273747645841542),(1007,3383631),(1008,1121529363625943209),(1009,3394610784962907553862),(1010,16644571265),(1011,16644833409),(1012,31435871735624143372541990),(1013,8670983143871089336523),(1014,1966209),(1015,1044962120432017583),(1016,127005875364010),(1017,792337845949288187664567640120),(1018,8929260079443331440723),(1019,8486340029205837258813),(1020,1008927827197329617),(1021,864793938631483456),(1022,1053928081825734717),(1023,8892344067255361183910),(1024,13208413754460270542886),(1025,8634085096041432768608),(1026,102816149790859),(1027,14497218655),(1028,134702658117778),(1029,106115154436265),(1030,132505715417264),(1031,8855446081008020537488),(1032,3481969),(1033,69521315274641193637101768),(1034,123159933321309),(1035,11812552750),(1036,1080987070167130256),(1037,3383659),(1039,40213913808268573527915613944160182328),(1040,38689611147776452572176413),(1041,614091105937163543278098448591),(1042,1053962173465280650),(1043,132502963200105),(1044,130307833077932),(1045,1085496168627437740),(1046,9187573055923462799573),(1047,74962293200719305290121384),(1048,7084382987553988771984),(1050,4280058992004623204408),(1051,8486484158686758821927),(1052,14429536390),(1053,1761418),(1054,98967926169768),(1055,134706416476340),(1056,8929151952371149299727),(1057,8929151952371149840465),(1058,1035945575932575878),(1059,12282052742),(1060,1499274),(1061,1581151),(1062,4169446096401391386672),(1063,1049465171377447046),(1064,13960339591),(1065,1666398390298755122),(1066,4169446089253559164945),(1067,73148867068837579593547832),(1068,1053944579131490442),(1069,136352327213111),(1070,74962293182698862218445007),(1071,8966158070098450620623),(1072,8892199940523017183388),(1073,9187491977934487019659),(1075,1035947225669755014),(1076,132505379938511),(1077,1711434386572542012),(1078,544987236320862256),(1079,13208332681418425950255),(1080,1103514961828012178),(1081,129207314800838),(1082,11806461178466844139537),(1083,13023977843318680387640),(1085,38689574254271261716135983),(1086,40213893466408830007231434027088412701),(1087,1085491220020134095),(1088,136355549028417),(1089,1711429987989159996),(1090,1843264),(1091,3023191),(1092,1657386792460615728),(1093,9187564045425740357849),(1094,864776894657568827),(1095,1089999768255258822),(1096,8855301946026721869968),(1097,9150670557827942711496),(1098,123709622509772),(1099,7084387452663326171179),(1100,1121529363693240532),(1101,123709890977992),(1102,8634112159971199967296),(1103,136903694032953),(1104,9187577558973267247304),(1106,129204361674891),(1107,1914089222441615402),(1108,14630510679),(1109,14362984543),(1111,14631485535),(1112,13651113095330943262770),(1114,117661905633414),(1115,14564311239),(1116,136902151184556),(1117,40047760296415756308813478763324555420),(1118,1540294300586934359),(1119,604178819176509683061008597138),(1120,4464630031477811691576),(1121,38689574245281106435366974),(1122,436899197137535038),(1123,127007620407462),(1124,1441187619047669789),(1125,130307833176236),(1126,1630365194696540234),(1127,1116992770998689846),(1128,1085496168627806416),(1129,127005875372207),(1130,114857140314817162126262332),(1131,8892375597952793968813),(1132,981863890114289680),(1133,1085494518957400233),(1134,75264524651099022461124785),(1135,228707009282110),(1136,4722803383716452745245),(1138,1855553423006335036),(1139,8560329705972183711912),(1140,1058459725509836934),(1141,118761685926023),(1142,4169432579004432867376),(1143,132506252337354),(1144,8486475169637500305608),(1145,1121520017039089872),(1146,8486331036855090659496),(1147,132502896590993),(1148,130307229155533),(1149,136901614297260),(1150,13208413754460270772294),(1151,13577348635934797389872),(1152,1121523315976634537),(1153,316947410622438425180424880170),(1154,1121523315976364201),(1155,8560329705974331457736),(1156,1121530463808970968),(1157,15200693630821596889168),(1158,129206576603341),(1159,128104917229737),(1160,1711502563407298620),(1161,108208048306936699987705926),(1162,1085473625149415592),(1163,132503232192657),(1164,190773858123838),(1165,12013617286),(1166,1040450275608510671),(1167,1121528814205984976),(1168,1121530462130938039),(1170,14631510227),(1171,75263602093174969743147056),(1172,34760565381073157921366066),(1174,264944558653512676857186967592),(1175,9187564044875917402320),(1177,9187573055923462873297),(1178,100949106390483070995275783),(1179,842273747780321437),(1180,11806492703664235683857),(1181,4722789856972907184184),(1182,8486466158589753491590),(1183,8486466158589753491595),(1184,2596428236361126785952045410631750),(1185,36574249204342790111494173),(1186,1666466560019808338),(1187,1044962122311000233),(1188,13577312603838975057999),(1189,75264524642109967228846280),(1190,1925234),(1192,1085496716772638891),(1193,856719797112265680849350508615),(1194,8929206035155875692742),(1195,1121523315976626377),(1197,7600923328665922953231),(1198,1094475326778867880),(1199,14161100934),(1201,1121523863249158325),(1202,15200693613227263066160),(1203,1121528813467541680),(1204,4722789856972907175984),(1207,1089990971021205705),(1209,111838699131638170830815314),(1210,102816149790893),(1211,136905574121529),(1212,8154037394664548139070),(1213,1121523315976560841),(1214,8560329705974532849870),(1215,1121529363693281496),(1216,9187568552323835470040),(1217,1121529364297220297),(1218,8892389116998885998797),(1220,11806492703664705593400),(1221,175926223003696),(1222,136905439715529),(1223,38689906390261073732845630),(1224,1612416766616059942),(1225,1121529912375042229),(1226,1121523865061089449),(1227,1121520016703463627),(1228,981886983817895994),(1229,16242204859),(1230,119311374598343),(1231,1085496168560664777),(1232,990912329109119178),(1233,599232499111769452597506064552),(1234,66498742345067553988165772),(1235,10469744731),(1236,129206576603275),(1237,4722789854223926640666),(1238,1044962122311327951),(1239,1121515068766748853),(1240,134704336044232),(1241,9187564044322335940742),(1243,1585329197751697487),(1244,9187568539678377894089),(1245,59485062437019035034756677438475403335),(1246,1085496168627699915),(1247,9187564044874642219212),(1248,1085495067505270953),(1249,127008023118031),(1250,9187568547373482696884),(1251,133606837706953),(1252,96768768491658),(1253,38688983890914605919617038),(1254,436900847076180030),(1255,1089990971155439762),(1256,9150666051479267909830),(1257,1544798451580682290),(1258,1666466560019677234),(1259,1121530463137489065),(1260,9187568525932334817449),(1261,12618090910408166268998),(1262,111225898316026437949849648),(1264,134705007132872),(1265,846820508149126330986011484239),(1266,8892375600151817486536),(1267,1121528813870399686),(1268,1121520016837714127),(1269,1121523865061171369),(1271,100949475365900790123339790),(1272,134706416525492),(1273,9187568547375093317812),(1275,1049465169229701254),(1276,106115557187752),(1277,11585037213481465929757),(1278,1896072624640639014),(1280,15975159617400802197518),(1281,8486484121854260568154),(1282,130304208887976),(1283,14020102020550418202669),(1284,50179614501320403205255507223513284614),(1286,8523413684433464967302),(1287,133605696028768),(1288,9150666050929376960608),(1289,67707557569739948162424879),(1290,8265123242997524987979),(1292,75264635363109004216041653),(1293,69823804979453883109982342),(1295,8855446083207043825808),(1296,38689094494803559316799526),(1297,11437499272096421175334),(1300,15637799081),(1301,1008892084880941117),(1302,14630527069),(1303,12987084341976450662429),(1304,79172421296209),(1305,1657386792527921232),(1306,423374103060561962),(1308,8486470650642830844038),(1309,127008760971335),(1310,70428415458710187276583046),(1311,995415378779332754),(1312,1080977169931051089),(1313,1040432681274720431),(1314,14429921343),(1316,105565600006207),(1317,9187568552321285021865),(1318,119857237205085),(1320,1581072),(1321,100617059385479),(1322,12885418031),(1323,12886327359),(1324,9150512881256066981969),(1325,981884786002575423),(1326,1089984367642452046),(1330,101716906614955),(1331,846779546498138282),(1332,8486321992267675230262),(1333,1532018),(1334,846779546430947475),(1335,981890284097585215),(1336,121510666248348),(1337,127005405601927),(1338,9187582063672540201140),(1339,1085466478122492072),(1340,132503232192687),(1341,1062978720112394410),(1342,9187577558973266985127),(1343,75264561576132708304060583),(1345,6789226075725338370219),(1346,1121514518809747640),(1347,12416573609),(1349,1121529363692978356),(1350,1121528814205984944),(1351,1085491220020134100),(1353,15033958529),(1354,4243165518152533098566),(1355,1121523865061171383),(1356,123159664599129),(1357,136354474958935),(1358,100617327861930),(1360,72543851202621599353782416),(1362,136354475982937),(1363,1990714),(1364,118209782038662),(1365,1103483076057931942),(1366,70730646931632093517660294),(1367,1121528814071316649),(1368,51681409065008),(1369,1044958273215070297),(1370,9187451438390478045365),(1371,12214345791),(1372,38689869415704834284912727),(1373,29319919406308679481688093),(1374,14697832565),(1375,64987400652649227045126278),(1377,13208386729564038815782),(1378,128106460790951),(1379,7600761199081552486428),(1380,599232499222458924788975255720),(1381,869298094457921712),(1382,9187577550725185020087),(1383,72846082648518057325568156),(1384,316945295002213565533790887965),(1385,74962293209700666021634215),(1386,134702590951592),(1389,75264635363083714307678375),(1390,8486466158037581258886),(1391,16242204843),(1392,1035941727306178694),(1393,4464548966684787605566),(1395,1058472370632253579),(1396,4464548966684519170110),(1397,1094495120404390089),(1398,233104049160251),(1399,96718788444595699803717679),(1400,222657614946376),(1401,6863017558368784269427),(1403,7674741847757318922380),(1405,120410483581067),(1406,1121530463808970936),(1409,11806713414681264357435),(1410,1085473625216540847),(1411,227057741840443),(1413,123709823778905),(1414,1085495068646301872),(1416,29319882544347378251866159),(1417,103916131229862),(1418,508958439301931055),(1423,1117012562409168989),(1424,1103503417291497651),(1425,11812519982),(1427,8117414163180929843339),(1428,1121528813870096557),(1429,131956428775520),(1431,9187577550176570228920),(1433,136351656190009),(1434,100617126535337),(1435,4169387534761620635695),(1438,1080949679992610877),(1439,8043708243427744768027),(1441,1121528813870317752),(1442,3579087224651779645480),(1444,75263602219316446341030067),(1445,1080992567254687822),(1446,9150512902143969075257),(1447,1085496168627544240),(1448,1053962166686457949),(1449,1945625415553613884),(1450,8117414164280441471115),(1451,108203104088588605979025455),(1452,9150639005135377129515),(1453,1080963428250927248),(1454,79171347423311),(1456,79170139185167),(1458,1116978477548707933),(1459,927827291655610446),(1461,106393515834324201404899422),(1463,131955220553809),(1464,106394327491054646451748956),(1467,8929075414271926919334),(1469,75264672184532411711291573),(1470,38689795628729638756933694),(1474,316949224232528776009641082936),(1475,69520355917831526730317998),(1476,1040450825364340943),(1477,8892384612846214152361),(1478,1085496168560468137),(1479,616567288468572639522555617454),(1480,9187564043225643098295),(1481,616568195125877223662843969680),(1482,616567288431679147526644490420),(1483,1925210),(1484,13577312603838504894481),(1486,38689906381258822280511550),(1487,1040455771018895529),(1488,1103505068572344519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea427f8507103d 0xec59980e30fd6 0xec4428679066a 0x1244017c02f100e) (w 0xbcc1bf83b8821b 0x38c01d87630f36 0x22bc017c10d005e 0xdfe00182c8821b)) (q (w 0x13d2248c5010219 0x10ac27886230b3a 0x14141c4851b137a 0x199c5998807021a) (w 0x134619a803b0116 0x109405181c90d7d 0x1d1427784f10856 0x1fcc2c985970aea))) (q (q (w 0x142432f84d110ae 0x224042851f0a36 0xcd404586671666 0xd7c1dc85050826) (w 0x226c248802f074e 0x201c1c4803b021a 0x1f542848380805f 0xe2428f802f10ba)) (q (w 0x199c5998807010a 0x38c24883350116 0xbe33c803b021a 0x1f5a071cb3f040d) (w 0x436017803b0736 0x1b0435587230e79 0x56c4264381866a 0x43608688aa8923)))) (q (q (q (w 0xd2c20282a10ecd 0xec086802f04de 0xd2c47988aa805f 0x22ba086c03b005e) (w 0xbc01d834b11e6 0x13be21e897c89a3 0x10f421280c9155d 0x1dbc08643d387a6)) (q (w 0xec017834b080a 0xd1c30a402f89a2 0x13f2086c39d105a 0x240421e84db03ea) (w 0xdb4261434b9212 0x1bc3b444d186c2 0x214384868b0d9a 0xc7c33a45758076))) (q (q (w 0x188e017803b0f6e 0x167412e82290cbd 0x147c28d88890c12 0x18260ad802f05f6) (w 0x21442586670ce6 0xc84320803b0c46 0x188e01d802f0f6e 0xea355c0f30ef1)) (q (w 0xb2417c46bf810a 0x71c2a386d48e47 0x4f421586610aee 0x165c0518745084a) (w 0x146c11484f50f6a 0x104c19a8b330112 0x151e311803b0a02 0x19fc348821d038d))))) (q (q (q (q (w 0xcd459980850a8e 0x198c311803b0a02 0x14241dc82c70052 0x100419285a1068a) (w 0xcd401d8623005e 0x204c2d041c78cea 0xbc01d84030652 0x71e31181c70cea)) (q (w 0xe1a163c5010c45 0x212c3334547853e 0x1b4a0e3c1c70aef 0x1a4632d872706b6) (w 0x10dc23a83cb00a1 0x102c43e84e510d6 0x197c11486230752 0x14601d8089010a))) (q (q (w 0x14439486090cb9 0x18d401782fb0d22 0x1d142ca87bf0b26 0x13d42cc88110b2e) (w 0x21419a8b330cbe 0x188c284803b0112 0x15dc16381c706ea 0x71e3d3802e80a3)) (q (w 0xd141c382f10771 0xc641898273112a 0x71e0e3802f0076 0x2632028c62300a2) (w 0xec017889b15d6 0xcbc1a58272858f 0xcd430a83b9132e 0x22442581c7005e)))) (q (q (q (w 0x71e01d839d058e 0x71c1a285a10ce9 0x1404209802f131a 0xb1e01d80510c46) (w 0xbec320879d0cbd 0x224042884b0cce 0x71c1a288990856 0xe74209802f131a)) (q (w 0x14431185010076 0x8a42484051858e 0x14602888aa838f 0x21433986090c81) (w 0xc8418f86750076 0x2214017803b00a2 0x1edc28280518076 0xcbe27f8050858f))) (q (q (w 0x14424484650c3d 0xf2e017803b063e 0xe043b887c90ae9 0x14412a86610d4e) (w 0xbc1638321063e 0x22c3338b33065e 0x17c00483350076 0xcbc16380650796)) (q (w 0x15d21c0c8a90cd6 0x1bc3c843cb8152 0xf2c35a86ad0cfa 0x164c3a783350252) (w 0xcd628f851b04be 0x47e015811f14f5 0x10ac33288ed0ce9 0x36419a81d509fa)))))) (q (q (q (q (q (w 0x95433086a7023e 0x199c00482c30c3e 0x19402f86bf1096 0x22a43358381073a) (w 0xc8418f805105f6 0xcbc017803b058e 0x142017c0510a0a 0x1982017c02f0a0e)) (q (w 0x216c357403b8fe2 0xac0c1872e80a3 0xb8c16c811f837e 0x95600383e300b2) (w 0xdbc1628037023d 0x584050825504e2 0xb6416240379452 0x45c087802a823f))) (q (q (w 0x128c068803702f2 0x160c3df851908da 0x96c26285930b2a 0xeec10e87e5106a) (w 0x232201bc8d1023e 0xdc33f87e50c76 0x8f420084ff1666 0xbc0fb85031492)) (q (w 0x1bc48c83ec806f 0x1a0437086d70a46 0x292437386c30db6 0x87449d4255805e) (w 0x1b42163c02f1102 0x1b3c324867f04c2 0x2ccc01b82c70d92 0xeec0338a4904aa)))) (q (q (q (w 0x22c044850309fe 0x9560178ab0806f 0x4fc12a87430cfd 0x4341f188f90946) (w 0x20ec01b840114e2 0xbc04585031492 0x436294825a806f 0x1992016c02d00f9)) (q (w 0x19a433a864110aa 0x13fc28180370ce6 0xb401540378112 0x16242e580d90a9a) (w 0x1bc11182b307da 0x1b6c34086e10dae 0x140c1dd80370d86 0x22c41d84ff023e))) (q (q (w 0xb60428067005e 0x1b5c237852515a1 0x1b8c34086db0dc2 0x14943964037805e) (w 0x21b438d407d8a46 0x166c3cc8b6b0d6e 0x165208fc02f1316 0x47c12d813f0b16)) (q (w 0x5fc333821d1666 0x230a08fc0671526 0xc14083426182fe 0x41e38a86e10cae) (w 0x25a436d426184c2 0xb84251813f04c2 0x23c4199836107ba 0x234408f892f088e))))) (q (q (q (q (w 0x2040bf84ff0776 0xf7c04186691526 0x1fe208fc02f005a 0xf7c040811f0842) (w 0x254c399411f805a 0xbc15987df0b86 0x194c2f6835a84c3 0x242a163c6dd0e2e)) (q (w 0xbc1638a4104c2 0x195c0ad810684c3 0x41e13086e10e4a 0x1c3436d8a4106b5) (w 0x41c383870b0ca2 0xeec54986690102 0xb408f83df09fe 0x47e0bf8988820f))) (q (q (w 0xb4083808307bd 0xffc016c5030cca 0x88c2c441078cde 0x986159802f00de) (w 0x116c1f681ff1105 0x1d4c2fa85c90c52 0x14940bf8aed0eea 0x25e20ffc02f08de)) (q (w 0xbc293817f0712 0xb65538107005a 0x982083c1610cc1 0x2a409842c781c2) (w 0x75446a4131805e 0xb74170889285b3 0xb8e224899485c3 0x67a0ffc2b303fd)))) (q (q (q (w 0xbc583419f80aa 0xcd625e8716865f 0xd6e37583030e19 0x1dfa1c0c2b31199) (w 0xbc5b843cb885a 0xffe07b866087c7 0x1a4a200cb3304bd 0x101c1c0440b8452)) (q (w 0x11961248aee8703 0x124654b84490bf5 0x191a25ec57908c9 0x1992272c6550152) (w 0x26c5c544f581e6 0x7401e80748a37 0x170c17583ab07da 0xc141fc85cf0fbe))) (q (q (w 0x220a00ec02f0566 0xd9c4784075897a 0x2a435e44bd86c2 0x149c595451f8e3e) (w 0x15d601786388a9b 0xa3a2bbc02f0ea5 0xa3e01688f1097a 0xdda25eca5d0ded)) (q (w 0xbc1fd4377805e 0xfde01783f687f7 0xeb21d7c02f075d 0xbc1d543ad805e) (w 0xfe601783f88757 0xdf21bdc02f06f5 0xbc1bc437d805e 0x15e6017878286f3))))))) (q (q (q (q (q (q (w 0xbb2175c02f05d5 0xbc17442ed805e 0xbbe01782ee85d3 0x1d5a2c4c02f0e85) (w 0xbc1f0458b805e 0x165601788c087c3 0x1e8a2cbc02f1281 0xbc3124599805e)) (q (w 0x155601785548c13 0x1dd230ac02f11bd 0xbc2904623805e 0x82601782088a43) (w 0x2082257c02f095d 0xbc49a4625805e 0xf5e01783d68c73 0x8231dc02f0f29))) (q (q (w 0xbc3ac4021805e 0x1afe0178a348d23 0x1daa19dc02f0675 0xbc3af472f805e) (w 0x1d0e017898e8e7b 0x1d822a1c02f0a85 0xbc31b474b805e 0x18ae017862a8c6f)) (q (w 0x2b8a3a7c02f15d1 0xbc5764753805e 0x115601784548eaf 0x18fa3acc02f10f5) (w 0xbc58a463f805e 0x18ce01786328ebf 0x27323b0c02f1205 0xbc5104763805e)))) (q (q (q (w 0x15ae017856a8ed3 0x2aea3b5c02f1355 0xbc59b4771805e 0x4ae017812a8eeb) (w 0x2e723c1c02f1709 0xbc4f1478f805e 0x1e560178a2e8f23 0x182a3cdc02f16d5)) (q (w 0xbc470460b805e 0x56601781588f3b 0x15fa07fc02f01fd 0xbc233457f805e) (w 0x946017825088cf 0x123a3d1c02f16f9 0xbc29e448f805e 0x2bf421e8a74805f))) (q (q (w 0x1e9e3ff86608a7b 0x27aa147c89b051d 0x7c44d747b18892 0x7cc4f987b08f6b) (w 0x199a0f9c09d0892 0x16fc1bd47b18a52 0x1f2613c86708f6f 0x1a023b7c31f0edd)) (q (w 0x47425147d5810a 0x1f5e0b7855f0806 0x2574261c9250985 0x7b427b84490fae) (w 0xccc1be47d78a02 0x1b0c111832a8fcb 0x1b323f5c6e10d02 0x1ec23f9c68b0446))))) (q (q (q (q (w 0x17ec56447f98116 0x80c286818e8bf7 0x18642b487a10be2 0x268a0c7c40901c2) (w 0x2e4449088f5036a 0x226c43f450d83da 0x19b2403c9670ede 0x20fa409c37d067a)) (q (w 0x20764848b430376 0x143617184910a19 0x1194105c13f0415 0x2aac27c481f84ba) (w 0x266c146482183d2 0x234c2f2810f14a6 0xe6455a4833816e 0xfe416a8494906b))) (q (q (w 0xc2618485cf0bfa 0x13f427c84471361 0x11602281809097 0x2bf2067c0cf061d) (w 0x4a242ac1e91556 0x46415248578182 0x215c0054119923e 0x215e13a837a8017)) (q (w 0x185242dca9702b1 0x9243ba485d8f7e 0x82607082088eeb 0x1b6a432c22908c9) (w 0x3fc373486d917a 0xbd42c7802a90f3 0x1b741e187d48b1f 0x1ecc050487b877a)))) (q (q (q (w 0x16e42e283aa90fb 0x22062d682ea8b73 0x462451c0b70851 0x11c19848a9863e) (w 0x10f444589089157 0x22be19282f6915b 0x22ce07e800315b9 0xc6c434890d04e5)) (q (w 0x230609b86608637 0x234609f81390d4d 0xbd246ac13d0cc1 0xbdc1cc886706fe) (w 0x146599805086ff 0x198246fc7930cc1 0x168424f48e194f2 0x23b615782ee91c7))) (q (q (w 0xeb2481c57712c9 0xcf41be490b867a 0x1b2c3138688921b 0x164a48cc7b10dba) (w 0x1c8a12dc25b0aee 0x5e4d980170006 0x248e483829f0845 0x1b5a495c8110a41)) (q (w 0x20443c0492f969a 0xdf23c0c5211206 0x52c48149318b7e 0x24ee4ce84fc926b) (w 0xfda453c8a70a41 0x6dc4b14941877a 0x1ce0f88072929f 0x14824a9c1f104d1)))))) (q (q (q (q (q (w 0x15dc47249598bea 0xfe2472c46f0a4a 0xc0c1fd49618622 0x259605c813c92c7) (w 0x4ea4b4c15b1731 0x16cc311496b8162 0x25c60a4863292db 0x1e52453c2b3114d)) (q (w 0x217428c479590ee 0x21de3d6852090bb 0x25e61c5838d0b4d 0x150a4c3c96d0b99) (w 0x18ca4c4c5270792 0x263e129821b0f62 0x188a2ccc4c70b31 0x9524cac2790f6e))) (q (q (w 0x87442e499b82b6 0x18de263863690bb 0x244a141c28305ed 0xcf42dc49138712) (w 0xf0c34645b993b6 0x25664ac845c933b 0x26ae36a81dd0d85 0x1d5216ac2d508f1)) (q (w 0x178c4d6861f093a 0x52c094475580ce 0x28f407988b28253 0x2124001806715ce) (w 0xaac22549ad813e 0x2e5427b809d135f 0xc6e23d831a9363 0x217428a835d09a5)))) (q (q (q (w 0x134e2bb8629043a 0x12524dac9091549 0x27f42ba48819102 0x276e1068268939b) (w 0x112c13782ab1691 0x112e0c8819b1516 0x6443a48a77026d 0x2c8455084de826f)) (q (w 0x112c419839d09f2 0x4dc0c8819b0142 0x20ce0e880f3039a 0x1ba24efc3030c7d) (w 0x1bd437886ef096e 0x200c38944b78dd6 0x278e5908b2e9007 0x1c6437d83eb0e0d))) (q (q (w 0xd3c1af84f887d7 0x18c3ee483f907e 0x243613c890c93d7 0x1b94436c86d0db1) (w 0x24ae495849693db 0x1c2a09bc0f3026d 0x137a4f9c70f1162 0x1fa1b8cb2106e2)) (q (w 0x2141d289e306d6 0x27ac0338235006a 0x2a2c22480a1088e 0x278e0c881cd0336) (w 0x245c02483230589 0x64428480950056 0x2e3c06b82710742 0x141c00181d1026e))))) (q (q (q (q (w 0x112405089eb01e2 0x7340c8853d1516 0x1a7a4fac9e30336 0x1a7435286a31252) (w 0x1fd41bc46a38d52 0x183c25b866b132a 0x1a8c52a85750b76 0xe9415e88af06f3)) (q (w 0xaf61c487b104e6 0xe844fa80310129 0x20fc0c189e3057a 0x4dc5c784470332) (w 0x19c001884f03a2 0x112405089eb0a0e 0x7340c8853d1516 0x1fd425a41998336))) (q (q (w 0x4dc5c78094857b 0x64429e89eb03a2 0xdc21d0c1cd0336 0xb121b8c235006a) (w 0x12401583230a12 0xc06b89170062 0xb160c880a101e2 0x18741be833d1081)) (q (w 0x1c82352c27913e6 0x1bfa15ec6a5057a 0xaf437e87031162 0x16ec30785b3096e) (w 0x295428485750c46 0x101443f866105f6 0x9c41b882c50742 0x13e42628b2109be)))) (q (q (q (w 0x2843d885070332 0x2a2c29e8449171e 0x121c0c8819b0306 0x19c0e881cd026e) (w 0x1ec41bc413793d6 0x1544526858a8333 0x15d42dd80810112 0x203a15ec7b114aa)) (q (w 0xaf4162c2f70806 0x200c1f543718712 0x149c09543798e32 0xfae04583790743) (w 0x66c09b818306e2 0x27ac00188670712 0x3cc09e437180ce 0x137e2a6812a8807))) (q (q (w 0xfae0cd818307d5 0x1a9613a837b0cd5 0x13f421584971679 0x1a443198551010a) (w 0xbdc15e82fb055a 0x16ec2fe89ed0d4a 0x1ec452a85750aee 0xdc409b81cd07d6)) (q (w 0x27ac20180670d46 0xaf60c1819b03a2 0xdc63d88a550c45 0xcd410a8731124d) (w 0x276409582690e2e 0x22c043844b0a9a 0x27ac20181cd0336 0xf421f5c13703a2)))))))) (q (q (q (q (q (q (q (w 0x1ec436e8717066a 0x1cbc3c783f307a3 0x1ec452a85770bfa 0x12d420487f487e7) (w 0x183c33586770966 0x19cc3d88a550aea 0x154426284f88aa3 0x7340c183eb0712)) (q (w 0xaf41c4819b00ce 0x7444f584030cc2 0x1fec59e8632857b 0x16fc2fe837d092e) (w 0x29543d883710aee 0x1be41e181c687d7 0x1bfc36c86850c9e 0xab417d83eb0dfa))) (q (q (w 0x13e45908661080a 0xfae2158137039a 0x2241f589e910c5 0x100c03380850116) (w 0x10942148275082a 0x74415e819b0826 0x8a403a43eb93d6 0x1bf437f86d90d0a)) (q (w 0x1d43db837080eb 0x1a742dc869e80eb 0xfca03ac0750d52 0x19d427c8661098a) (w 0x205403a83890ce6 0x1534215817d0102 0x1c6454a86fa80eb 0x198426f88150e0e)))) (q (q (q (w 0x11fc09080750106 0x3c415780270576 0xc411f80948243 0x122018c117006a) (w 0xc06b809500ea 0x48201ac02b055e 0x3c4018802b046a 0xd4118812080eb)) (q (w 0xc401582f100ea 0x9d405080f107d6 0x10542148425120a 0x7340c88403057a) (w 0x27ac033813703a2 0x112a018c19b0826 0xc0e881cd051a 0xd64f58067026e))) (q (q (w 0xd40e689d913b5 0xf4201ac19b0826 0x10ac33a86731292 0x183c2fe84b71566) (w 0x295c33085750aee 0x1ec4209828d0332 0xc401a80670006 0x7340e889eb026e)) (q (w 0x74420181830336 0x221c3bf407593d6 0x1bbc32a88bd01af 0x48636f87210e12) (w 0x1dfc20b84090cad 0x16f433388110eba 0x1bc20bec79104f2 0x5f60be86eb1252))))) (q (q (q (q (w 0x1b9432d80d708cd 0x4840be86f50e1e 0x12d419e89f281af 0x6663c886ea82fb) (w 0x5f430985bf08ce 0x119c2d785cc857b 0x1c9c37a870f1086 0x274c45e42bd857a)) (q (w 0xaf439087090fea 0x131421386750cd6 0x13f427b893b0712 0x18d44ea42bd8112) (w 0x1dfc1c485fd09f2 0x1bbc32a87f50242 0x48636f871f0e42 0x3cc09a80d11065))) (q (q (w 0x3464f5808903a2 0x344322877f0d35 0x204430a8a550cce 0x13140be86110c1a) (w 0xaf421587b10112 0x19c0188075006a 0x60c0e681d1026e 0xe2406b41358336)) (q (w 0x10ac090813509f2 0xd40e88067057a 0x4dc01880750112 0x19d40c1819b039a) (w 0x16b42e640d7826e 0x1b9432d88430efe 0x1c9c37a870f0e56 0x10ac044812101ae)))) (q (q (q (w 0xc403a8035057a 0x7340e8813700ce 0xc14681830336 0x27ac03380310826) (w 0x1a7206bc19b03a2 0x1f7c175803f01a2 0xacc3bf83070bfa 0x1b6437486f90c9e)) (q (w 0x10ac06b86ff0e02 0x1d40448035057a 0x7340cd81830062 0x141c033813703a2) (w 0x3cc54e40318a12 0xefc2a1403593d6 0x3461b1835080eb 0x35e3718b3d04b9))) (q (q (w 0x4864e780d109f1 0x1c5a09aca2b0db9 0xa4209bca410bda 0x1d142ba417d8706) (w 0x1b2c3ac87148337 0xfc13f41cd8256 0x9fe36586530e2a 0x1c5437682c70d11)) (q (w 0xaf640a86cb0e0e 0x2bf2163c5270cdd 0x27c19384d503ea 0x24cc08c42f18136) (w 0xd4614d824c864f 0xfae0f484d715f9 0x65426b84c31325 0x109e27984c287e7)))))) (q (q (q (q (q (w 0xda440685a10749 0x112e57e8b43054a 0x540798abf0b09 0xcf42db837c88cf) (w 0x140c1fc86770b9e 0x17c335865f077e 0x147400a84670012 0x199c0e0808304ea)) (q (w 0xbd417d82f9048e 0x9a2116c22d0cda 0x4e44fc80eb1172 0x22c116866e88cf) (w 0x8b612386670c02 0x140c0b5896f0661 0x201416082bb0bc6 0x2092198c00900d6))) (q (q (w 0xc00a85070a12 0xcc604580870662 0x19da23fc8051391 0x205413a866d152a) (w 0x20c2818509104a 0x141c12386670116 0x12d602f866b000e 0xcc225bc20f0271)) (q (w 0x199c0e082af096a 0x19a41168601048e 0x2a2a116c24f0cc2 0x8bc05080cd0a06) (w 0x14740ac81ed0462 0x21a41b48afc8663 0x2cc2e0817b1722 0x84c5c3826901e2)))) (q (q (q (w 0x21c37680090662 0xcfc01881d30116 0x7b40bf806300ba 0x1474095851d02b2) (w 0x8b4330866314aa 0x84c30281808663 0x8b61168662867f 0x2bec53882a10809)) (q (w 0x1dc03388490b22 0x26a442442a185ee 0x2b9c07b87f0896b 0x1b4207bc0671092) (w 0x71e32486cf038e 0x100c3d981d1067d 0x71c19fc47f01e6 0xc7c07b8849000e))) (q (q (w 0x8b40bf82a105f6 0xcfa0e3c6670662 0x9d43f242a1800e 0xbe41dc85b70cd6) (w 0x222416085fd00ce 0x1b3c368899902b6 0xbec18f82a10c92 0x199c116833102fe)) (q (w 0x21fc150433f8776 0x19c3f886c910ce 0xcfc17b85c115f6 0xcc4116817f0006) (w 0x3dc11688490776 0xcc411681c70786 0x1f2c49f407780ee 0x3cc15087f1063e))))) (q (q (q (q (w 0x212407b80850cfe 0x22c03b817f00ce 0x25203bc331045a 0xa840b087b30ba6) (w 0x212403b880501e6 0x1d9a0e3c331045a 0xa8627b886706d2 0x71e0bf81c70cc9)) (q (w 0xc4d682a110b5 0xa860ac81ed1092 0x208442a87390401 0x1fc405b80290b82) (w 0x21243a080670542 0x1dc0e3880b02b2 0x1de198822d0a3a 0x2dc2e080470275))) (q (q (w 0x1cfc3f441c78fe2 0xbc37d87130e2e 0x9d443384fd154a 0x11c05181cf05ee) (w 0x4e409e8a3d11ee 0x2240e388450052 0x147403180671092 0x19a4116833100ee)) (q (w 0x71e05b866080ef 0x282116c38310cd 0x44409c4331966a 0x103c1f98331067f) (w 0x9a446984ff0a02 0x2e5223fc15903da 0x11fc5bb8adb037a 0x5640f688d304d2)))) (q (q (q (w 0x2e5403382a088ff 0xa860ac81ed016e 0x242e0808b0401 0x4f41628015050e) (w 0x6d427b89b10556 0x12142f280551042 0x5a40ac81ed0542 0x2b6c26b855682d3)) (q (w 0x5740b4895d090a 0x7b4334847f02c6 0xb5c17b416982b2 0x22c337420185f2) (w 0x1792150c6610256 0x5a415042ab89fe 0x5f417b41698fda 0x22c163417d80c6))) (q (q (w 0xb1604587e68543 0x73216bc0670df5 0x13042af87d7042a 0x2840d1816f09fe) (w 0x15440489210306 0x12740be41cd82b2 0x111c0e68b130abe 0x202457e892109ee)) (q (w 0x5640f6848500aa 0xe920bec1690542 0x2403389a90f96 0x136c02e88690116) (w 0x1c140098b9115fa 0x23d20e6c1ed03a2 0x157c0d981bd15fa 0x2820d9c1ed039a))))))) (q (q (q (q (q (q (w 0x5a0e6c8f51652 0x128c27f8501062a 0x12ec594811d0bf6 0x24540f6855f0142) (w 0xb140ac40178366 0x19840be80170367 0x1f9c0ac401782d2 0x7cc27f8aae82fb)) (q (w 0x1b1c0b9809102fa 0x5e3348169002e 0x2c343ff878905ed 0x7ac05081ed063e) (w 0x5643f3816b03ce 0x26b44a7415983da 0x5ac0ac88d30f9e 0xcfc05041e782fa))) (q (q (w 0x5ac0ac87cf03ce 0x22ea0f3c16b166a 0x1134137880d0546 0x128c586847b159a) (w 0x109c28541eb863e 0x103c41788071242 0x28458281bd03d6 0x244251811d0d8e)) (q (w 0x234c0f3831f161a 0x5ac33481590f9e 0x271200bc169002e 0x8bc05081d3019a) (w 0x5f40f68231041a 0x21c0bd40cd8a06 0x564087821282b3 0x334018855f13b2)))) (q (q (q (w 0x33600b817d0a06 0x8bc56581330425 0xc40e980af0142 0x5f40f680cd0fa6) (w 0x1212066c08b002e 0x140c00b410f8062 0x267c0458ba082b3 0x104c5c88afd13ce)) (q (w 0x2b2c28387cf0e0a 0x56452580a1045e 0x5c0f686030062 0xfda00bc1b3019a) (w 0xc40e940cd871e 0x5a622484a482b3 0xa0a0bdc2711309 0x14a408f417d8632))) (q (q (w 0x79e2998464823f 0x1db20f5c0ed0a81 0x14c44b0420d849e 0xa8629389408507) (w 0x3fa151c53112c5 0xf0c13040ff8a5a 0xb16299886484c3 0x189a184c5310611)) (q (w 0x924094433f82fe 0x55629781548253 0x1da213c5230b31 0x158403b444d8bde) (w 0x11fe0bf877088cb 0x113a25dc31f1045 0x2e44248444f80ae 0xb8613682e08923))))) (q (q (q (q (w 0x1432261c7b110f1 0x5fc4c744df9722 0x14360bf885c89e7 0x1e72292c5250f1d) (w 0x14cc40f452f8a4e 0x14b629687948a67 0x35a2a8c16712d5 0x9243b940d78f62)) (q (w 0x123e29a848e8493 0x97229aca4b0bf5 0x4e212ec2530f62 0x54116456181ea) (w 0x3fe27180fe845b 0x4c22ccc52b0f05 0x27c29e4131849e 0x16b629186368a7b))) (q (q (w 0x1e8a286c5290a19 0x7b429a45298a62 0x16be21e87c08a6b 0x2a3415282f11051) (w 0x12fe25f838685e3 0x128a110c221140d 0x198223ec89508fa 0x2b7c21445b9815e)) (q (w 0x173601f86588b7b 0x8fe0d9823f0c0d 0x50a2e9c50314fd 0x13da0a1c6530e62) (w 0x11bc31d45e3935e 0xd0403683ac8bdf 0x1f7c2e186390a76 0x19fc32486d30d92)))) (q (q (q (w 0xfe40bf82e50b9e 0x7040958a410a86 0x1fb400b82e704a6 0x22c40a88490036) (w 0x1e842e284ae80db 0x5fc19786150c52 0x1b2c38c87070d12 0x1b604587ed00da)) (q (w 0x1b343ad817f1311 0x22c036868b0e26 0x7fc507406d8106 0x205438b86cb0e0e) (w 0x2904300854283ff 0x1b4041881503fe 0x5c173808b0fda 0x7fe4c4865e80db))) (q (q (w 0xb9c520866502fe 0x24441dc42e5802e 0xdf41c483331242 0x16ec17482af132a) (w 0x15dc2ba85b10c52 0x88c0bf82790a42 0x1c4c2f686890df6 0x6cc17287170d96)) (q (w 0x5c173808b0fda 0x1b6041806d00ce 0x8fa172c96d13dd 0xd4057821304ca) (w 0x6cc0f6815901e6 0x2e4c2e940359092 0x1b40ac8a7d006a 0x1b604381b303da)))))) (q (q (q (q (q (w 0x4fc5ad82ab0ae1 0x43c0f6801705ce 0x4ac04387170366 0x2be04587ed0cc2) (w 0x15c42af84ff16ed 0x1c5c04380af0e62 0x5c17386610256 0x43c04587ed03da)) (q (w 0x229420940af8366 0x257441088b70852 0x234c2d5815d0aae 0x5c1738485015e) (w 0x2be03688490366 0x9d45c9874d13e1 0x10ac17684f7152e 0xfc2b6856f0b66))) (q (q (w 0x194c2f685710286 0x6cc0f682e70e62 0x5fc38b80170146 0x2dc330812b0d96) (w 0x22c3f6806d015e 0xfc440410f810e 0x142432985ed142a 0x1c5c00b82e7010e)) (q (w 0x4ac2838715066a 0x22c3f680b70cc2 0x2bc059823f027e 0x129a036c10f00da) (w 0xaa44cf84830e0a 0x6cc03681ed04da 0x2bc03383a4815f 0x12444d984f706d2)))) (q (q (q (w 0x56428380130246 0x7b403686030062 0xd601a86610366 0x13fc29a8b290b5d) (w 0x6cc2af806d03da 0x253c55781cc815f 0x157c03680131366 0x9fa059c1b303da)) (q (w 0x5c0598183010e 0x6cc2af82150246 0x28c1d086cb02fe 0x2ce09180af006a) (w 0x205419d833d05ad 0x1c6438380830d12 0xd436584ff0a0a 0xfac45b888e821f))) (q (q (w 0xb9c38288dd1722 0x2840d981ed002e 0x744036816f02e6 0x4bc2b485c5021e) (w 0x1b2c329817f007e 0x28c00b8123006a 0x2cc0368177027e 0x5cc4ae40b38742)) (q (w 0x23b2095c06d02de 0x46c389802b04f2 0x90437d844b0222 0x16c42f5808300ce) (w 0x157c10a832b0b0e 0x12140c181950256 0xfc01a86cb03da 0x6cc03680870ca6))))) (q (q (q (q (w 0x46e00b83a10166 0x1c4c30c818f10ed 0x1c641348855027e 0x7b408d8b770bca) (w 0x1b2c0bf84850306 0x21c329803f006a 0xe8405981b300da 0x171c087411b802e)) (q (w 0x43e1d0811b0e2a 0x1c415783b105ad 0x36406d809908d6 0x4bc09680ab014a) (w 0x104424d810f0f5a 0x13dc1c481a70e26 0x1c6409f870715fa 0x141440484df0bca))) (q (q (w 0x46c38a84ff015e 0x21c0bf8653007e 0x121402a83a10d96 0x7b400b81230166) (w 0x1c601a806d0366 0x10844a884830945 0x248403383a504e2 0x2844a781bd088e)) (q (w 0x5c17381390c0a 0x20c43080870f9e 0xd4038866102d6 0x22c03681b303da) (w 0xd60a48640802f 0x2732036c1490ca5 0x1c638987191006 0xfe2052c0170ccd)))) (q (q (q (w 0x32428d40ab945a 0xcd445340af8176 0x153438386ed0e2a 0x36e4d586ac8167) (w 0x1af437181dd0e59 0x46e17d8118821f 0x18ca095c0e10875 0xef4375415d82b6)) (q (w 0x124c1818b4a82df 0xc7c2e04173892e 0x224c1cd840482ef 0x5f44f08404831f) (w 0xc7c0bd88ad1116 0x1cdc4f2417d887a 0xc0c36b41b386ce 0xc0c36841cd8dc6))) (q (q (w 0x5a60b3816883db 0x18ca010c2cd0041 0xbfc0b2423f8d4e 0x39a132c3f707f6) (w 0x8e10282030046 0xbda03dc29900f5 0x16d2073c28110d2 0x6cc4c042058ede)) (q (w 0x75427c41b3887a 0x9fe2aa859d1192 0x1b8c36f89dd0dcd 0x11c439442998f62) (w 0x12542168431085e 0xacc17542a9892e 0x9e420488fc8557 0xb5e2378a32859b))))))))) (q (q (q (q (q (q (q (q (w 0xba6341821b0dad 0x1daa175c0e10de1 0x17d422b42ed81c2 0xcae4dd841685ff) (w 0xda6037821b0ed5 0x1a4456383bf07e9 0x12a44c143a18b16 0x31c0608418875b)) (q (w 0x2a3416f82a48183 0xc6e138831a8763 0xfd636784090d99 0x1a4221dca690d75) (w 0x3841064447871e 0xc8418f82ac841b 0xb0e16182f88897 0x1cea235cad30275))) (q (q (w 0xab444444718856 0x1a9c48144858dc6 0x1b2c3af87168923 0x137e0ad84f2894f) (w 0x1994320821d12e1 0xb9c03b855489ef 0x1b8a28dc0170f62 0x14d636e864b07c2)) (q (w 0x1aaa05ac0030169 0x27dc09d453b8006 0x44407e87c10006 0x4463e7816b0272) (w 0xaec01985c10055 0x150c246850c8067 0x274448448d84aa 0x29543c0874e8a9b)))) (q (q (q (w 0x177a2abc14b04a6 0x56c37041a98352 0x12fc2fc455f8cae 0x10343c68273053e) (w 0xe64416890904e6 0x9ca14fc43d0762 0x270c016440d8402 0x21a439b885e897f)) (q (w 0x13f22b4c02d097e 0x23c22b6c4491382 0xa1c20645478a8e 0x15be3cf83aa881b) (w 0xa322b8c15b0c81 0x2b7c2de8587802a 0x16ae55b86668b17 0x16be05b85871145))) (q (q (w 0x18c00484f50fe1 0x13d62d5805d02fe 0x13d435485030d2d 0x19c2c344f594aa) (w 0x1dc17380b71146 0x21222c3ca550cc2 0x104c52b80b7114a 0x198c27a84a90b0e)) (q (w 0xa3227ac667048e 0x4f400a80f31072 0xbc1bc45878852 0x60c0188507154a) (w 0x84c11a887c86f3 0x21449b850306f2 0x19c28e800301e6 0xea427a86011092))))) (q (q (q (q (w 0x13d433843798b56 0xcf415987e289eb 0x269c03b86770ce6 0x140c1bc807704f2) (w 0x16ac35084f50a0e 0x1ee21bcca570c02 0x13d63308379002e 0x3941d5804f075d)) (q (w 0x17f401e80390b86 0x2224232844d0206 0xcd432982b3109a 0x13d4091817f0e2a) (w 0xea40418815086a 0xb9c0438487026e 0xe61bc808b00ee 0x4062822b0ab9))) (q (q (w 0x1464006801f009e 0xfb41d5845b092a 0x20443df87330556 0x17443ef85c31036) (w 0x14740bf85cf0baa 0x20c40a84f50246 0x21c24381370752 0xacc1bc808b05ce)) (q (w 0x392000c46f00ee 0x116c006801f009e 0x54c15583ed0756 0xe43ef85c31036) (w 0x165c2eb85fd0ca6 0x5fc159846f05ae 0x205427a81230a3a 0x121c09b83a90106)))) (q (q (q (w 0x22c03b82e7010e 0x19cc1fc800106f2 0x205421a851d0cde 0x121c09b83a90106) (w 0x22c03b82e7010e 0x29441bc400186f2 0x291454c852c801b 0x119c3e7867903aa)) (q (w 0x3ac4158a2913f2 0x19d432f816b0272 0x22c21a84f50cde 0x41bc86010106) (w 0x13141538498803f 0x1f4c289832d03f2 0x11b416f809f0136 0x5c25084a51056))) (q (q (w 0xf600086748073 0x1efc01e816b0071 0x3418283f90ba2 0x13d403b82e70a3a) (w 0x20c40a8087086a 0xea41bc86010116 0x7e2006c01f0856 0x26c3e988d71132)) (q (w 0x20ac2818421013e 0x3438b816b094a 0x21c000801f0856 0x13d421a86010116) (w 0x1dc1738379002e 0x20ac0758540801b 0x131c0cd84ec803f 0x140c33c800d0cee)))))) (q (q (q (q (q (w 0x75421588b90fce 0x27e201cc975003e 0x7c01c87cf1452 0x149c1de8542803f) (w 0x12b430b84d28073 0x61422c86bf0b52 0x15143ab85f508de 0x5fc10e88e50aaa)) (q (w 0x12b42d28492807b 0x61422c86bf007a 0x15143ab85f51022 0x874472835d0aaa) (w 0x11bc28682cf02fe 0x13c14d892c809f 0x18fc24981db059e 0x16743ab88110b1a))) (q (q (w 0x874472835d0aaa 0x13e237850d02fe 0x26e33080d90271 0x13c09f814b007a) (w 0x1b54394848700fa 0xf40eb811e807b 0x121c03e85550b3a 0x68a01ec6d502fe)) (q (w 0x2f402a81b502b2 0x13e5a188f509f2 0x20aa00fc16b003d 0x136c1b940558266) (w 0x46421e892280fb 0xbe40148824818b 0x23940d7825a81cb 0x153a08cc5a9044a)))) (q (q (q (w 0x2b1417b4153887a 0x248a0c2c4a50276 0x66e21e82a5161a 0x290c469819514f1) (w 0x7e6594823a8347 0x1d2a115c06f0d01 0x19c44a68679098e 0x22541c482b90f52)) (q (w 0xa6e3348077073a 0x18433080b50011 0x200402881250a06 0xad432082950126) (w 0x30c08080990616 0x124c22d81af099e 0x11bc3a585990e5e 0x17f41658389085a))) (q (q (w 0x14842fa875d0aee 0x19e403b86730a46 0x19a415d82af073a 0x224c33a4061912a) (w 0xe6c1ce82db00c2 0xe5c33487af112a 0x1ebc17a40618ce2 0x1841cb86690133)) (q (w 0x1d742d188fc80c3 0x1ebc03b852b0a42 0xe7433c83970cd2 0x6ac081862c8203) (w 0x17d4275851508b2 0x14841ab861b0c52 0x16542d687430aee 0x224c23684c70a46))))) (q (q (q (q (w 0x19c420486790596 0x4fc09288c0854f 0x41405182950552 0x106447e845701b2) (w 0x1d742fa832b12b2 0x132c26482af0bfa 0x1d2c08085770a42 0xa9c33a852b085a)) (q (w 0x19c403086770812 0x19e41cd838906ea 0x1dc44a82cb073a 0x19cc1cb86690f5e) (w 0x18633483971712 0x19d2080c2e10975 0xae43d481010536 0xe7433487af00c2))) (q (q (w 0x2e5a030c397112a 0x19dc263874b0002 0x19c41c484ff0cf2 0x11ec0c74001873a) (w 0x433a85a105c2 0x61cb8895073a 0x186c283832f0cc9 0x19dc263852309d6)) (q (w 0xe7433c838909fe 0x40644a817b0856 0x14e419c856512e5 0x5ee263810b05a6) (w 0x894048c0910ccd 0xf0c1e0865f0b4e 0x183c0d5817b0b5a 0x10dc063852b0aea)))) (q (q (q (w 0xb4c15a81a882f7 0x145c28a83c108ee 0x15dc31484c702f6 0x31c29585750c1e) (w 0x186c2758b97086e 0x19dc26385950aee 0x114444a82cb0712 0x19e42958001082a)) (q (w 0x13fc0808675073a 0x40628386648003 0x19b2000c4350001 0x63e284817b801a) (w 0x19020d4c17f0cca 0xa6e01f82958112 0x19843c9808b00a1 0x108c13a89cb0536))) (q (q (w 0x15dc30d84eb0856 0x131c2ca85230566 0x142433b84130cda 0xe7433c83890a06) (w 0x6a403080010ce6 0x19d423688e28537 0x13ac47285150856 0x19e41cb8389157a)) (q (w 0x15dc314861b073a 0xa9e00086730352 0x874048c0910cbd 0xa6c33282a70446) (w 0xa9e1ce86790a46 0x148413a85b10e65 0x121c29583070eca 0x197c04786408553))))))) (q (q (q (q (q (q (w 0x18407082610ace 0x19e429180010ce6 0x2c0a15cc21d073a 0x11b42e584a30b3a) (w 0xf0c312806f075e 0x21432f42cf843a 0x22c33382cf05a7 0x19b4159829b0cca)) (q (w 0x43398061054e 0x16841ce86790a46 0x88c31542cf872e 0xaa42fa838085af) (w 0x23c32085230a42 0x19d423786250cbe 0x19b41598523059e 0xe6c14d8665054e))) (q (q (w 0x4339839d0cf2 0x198214dc1a900c2 0x131c47242a790b2 0x16a404986668553) (w 0x133c32085a711fe 0xc1c18085fd035e 0x1cbc2bb860b0e96 0x2254165838908de)) (q (w 0x14ac00080610ce6 0x19c41ce8679085a 0x2212049c6750536 0x6a404941af848e) (w 0x8741ab85168127 0x62c0c481e30c5a 0x13ac11080c10966 0x186c31485e70c1e)))) (q (q (q (w 0x131c2bb85750e86 0x19dc20485230b2a 0x5fc33c86710596 0x20bc48784a48183) (w 0xae409f866108fa 0x19b404586671316 0x148c2aa859d0a02 0x1994060817f0cf2)) (q (w 0xa6c04983970b42 0xe7444a80010ce6 0xacc17f40c18712 0x19b4290846d0812) (w 0x14240d488930cee 0x148c33986710a06 0xa6c030839b0cf2 0x3041cb80930b42))) (q (q (w 0x20aa000c39d0002 0x5c0b58b4f03f6 0x2324033805080c3 0x15542ce80850cbe) (w 0x19e4291808b0cce 0x14408f40938352 0x151a060c08b0cce 0x21fc2028a8f068e)) (q (w 0x39e13780e682ff 0x2420f1c3c305a5 0x141c332811f095e 0x17140f188c30ce6) (w 0x18542ce85450c52 0x75400685550aee 0x19dc199884b0cda 0xc942a387f9068a))))) (q (q (q (q (w 0x44798a8f02fe 0x2212048c6690126 0xb20bfc59d1192 0x24414789830a02) (w 0xbd2016c0930002 0x39c048c273132e 0x78e049802d063e 0x67a0cec19d09a1)) (q (w 0xdb427c819d0a06 0x4016887f03c6 0x17a43d3419d8126 0x1ed433180bf0142) (w 0x75413f8667002e 0xdb41c384f904ea 0x1dc144867106c2 0x15b43fc887f05ce))) (q (q (w 0x10ac0488001063e 0xf6432f819d12fe 0xb443f831f01ce 0x270a016c0010126) (w 0x1eac2b44091863e 0x24c21f89548127 0x24e202838706c2 0x2212073c46d0b59)) (q (w 0x676006813f1286 0x19e40ce80e70945 0x12fc00686771302 0xf6444d865f0cda) (w 0x10141dd8093050a 0x2212049c001005a 0x341e1862b0452 0x39e16986770cf2)))) (q (q (q (w 0x4020cec96d0e65 0xf0c0bf8b530446 0x19ca080c2d3001a 0x1fe413a8101033a) (w 0x20740ea84c5070e 0x340738b431212 0x401680910cd2 0x282073c09305f6)) (q (w 0x6ec0e788e703d6 0x2d0c48487db1202 0x19c0604101887a 0x142433285550b3a) (w 0x113c47580090202 0xca444d8091064a 0x39c33683450826 0x401680930b42))) (q (q (w 0x2408086790a46 0xc940488413089e 0xd1447583291136 0x24c2d080e70cda) (w 0x14140d4802d0002 0x19b2060c0e70cda 0x19a43398501033a 0x9d40d484ff0a46)) (q (w 0x20b41a38679070e 0x24c17d85a10182 0xb6000802d0122 0x6bc049c0670cc5) (w 0x10144bf84008183 0x18fc24982fb0856 0x56c14a40e788de 0x15dc2ce85fd01ce)))))) (q (q (q (q (q (w 0x141c28186730aaa 0x30401686750002 0x24c0e086670f62 0x24e3af86748003) (w 0x21432084df0cbd 0x199c01686750112 0x47a016c0010cca 0xb2060c21d05b2)) (q (w 0x62c35f40e78116 0x19d429885428203 0x5341fb417f96de 0x1fe4163414d87c2) (w 0x230c2878742833b 0x3429085f508ae 0x1b8a0cfc19d0566 0x1b0a0d7c6e10552))) (q (q (w 0x6743114037806e 0x78e0ce892a8377 0x30c0c581d70045 0x3be0b080ee8047) (w 0x75e16083d50771 0xed20fdcb610cd1 0x1bca110c4e5007e 0x264427e42478b9a)) (q (w 0x7ee04381fa84ff 0x19da0cac1950ced 0x12a426e428589ae 0xa3e25484128513) (w 0x19da14dc4c10ced 0x67412f42a98972 0x9660ce825884bf 0xfda15cc19d07f5)))) (q (q (q (w 0x67427842c7833a 0xb4e0ce84ea859f 0x19da16cc19d09d9 0xd2433b42db868e) (w 0xbfe254834e85c3 0x1252180c4a906a5 0x674289430b833a 0xca60ce8518864b)) (q (w 0x1452195c19d0925 0x6741fc432d833a 0xd260ce8516868f 0x6921a7c4a90a15) (w 0x135433b41a58952 0xd860ce849686a7 0x10421b9c19d0f2d 0x12a444c43798952))) (q (q (w 0xe5e41686768703 0x15521cdc19d0aed 0x6742ba43a9833a 0xed60ce8614875f) (w 0x230a1e0c19d0a41 0x67425743d9833a 0xfde0ce862487db 0x18f21fcc4a91319)) (q (w 0x67419743fb833a 0x104625489b8865f 0x2ae2209c9c70ced 0x6743484419833a) (w 0x10d6254897e8847 0x29fa21bc19d0e79 0x6743a1444d8952 0x25e0ce8096889f))))) (q (q (q (q (w 0x1f8222bc19d0a85 0x67422a44658952 0x119e0ce875888ab 0x1d8223bc19d0c65) (w 0x6743b4447b833a 0x124e0ce856a88fb 0x1daa168c19d05a1 0x67449c4495833a)) (q (w 0xfbe0ce83ee892f 0x8e21f1c19d07c5 0x12a42444239833a 0x126625489a28913) (w 0x6b2250c19d0f35 0x12a418741ad833a 0x12960ce857e861f 0xba128c19d04a1))) (q (q (w 0x12a406a402f833a 0x12be26c867681ab 0x1002098c19d0261 0x67400e4401833a) (w 0x12ce25484bc803b 0x20720f9c4a903e5 0x12a429e44b98952 0x33e25480ce8977)) (q (w 0x21c225ec19d1205 0x67419f44bf8952 0x13060ce8994867f 0x229a039c0730ced) (w 0x6744c344c9833a 0x3360ce80cc8997 0x19da055c19d0155 0xbc433b43eb87d6)))) (q (q (q (w 0x133e2548a8a85e3 0x19da090c4a90241 0x12a40384327864e 0x6741724071833a) (w 0x9260ce824885cb 0x19da068c4a901a1 0x6741d043f387e6 0x8fe0ce823e8743)) (q (w 0x5721b4c19d06d1 0x67412d415d833a 0x8260ce820884b7 0x5ca132c19d04c9) (w 0x67427b4173833a 0x6ce25481b289a3 0x24d2176c19d05d9 0x67424844d3833a))) (q (q (w 0x12360ce848c8923 0x13a26ac19d0aad 0xa7c33b404f8952 0x12a6254858a853f) (w 0x46203ac19d00e9 0x68c33b4119833a 0x111e0ce84468347 0x532060c19d0181)) (q (w 0x129c36e414d833a 0x17d42558a6a833b 0x14941ec83c10d96 0x1c5419a8a1507ee) (w 0x1c1c00687170dda 0x72c29f83ae87ef 0x12ae0068a6e894f 0x19b226bc00d0e0d)))))))) (q (q (q (q (q (q (q (w 0x141c0458509003e 0x136600686b4803f 0x5c26ec0651471 0x115c1fb868889d7) (w 0x142440a818f07ef 0xa3c2758489026e 0x141c041808714d6 0xfda0c7c08b003e)) (q (w 0x1424283817b102a 0x22c04381370106 0xe6c31443f7803e 0x203c3da874089d7) (w 0x11941438009081a 0x17c147808712ae 0xfdc53584dd0116 0x5c032801f031e))) (q (q (w 0x131c16c401f8a0e 0xfde1cd861a831f 0x14d2206c4770ccd 0x11961cd84770b9e) (w 0x19c00f84ab0819 0x20ec402813f0a12 0x600f8000881b 0x191c3aa801d0d61)) (q (w 0xef433e80810a9a 0x1aec35a86b70452 0x142400f81fd0d5e 0xa3c0328779100a) (w 0x8540d08a6b0a0e 0x3cc0038067081a 0x60c25380011076 0x28c20682150426)))) (q (q (q (w 0x19c284813d0956 0x600f883b01e6 0xf0c1118455040d 0x2ccc25e401d80de) (w 0x81e05b84a8803f 0x88e1e084090ab1 0x8a603b86ef0de2 0x17d42648a0308b1)) (q (w 0x11841a7440d8782 0x19c0068a5a88ab 0xe3c38844a78002 0x10ac47c83810e0e) (w 0x179c3c884170712 0x102422c85f30b76 0x3437c870904f2 0x129c138846d081a))) (q (q (w 0x11b420684550906 0x36089846101b2 0x444430816b105d 0x29140338a490106) (w 0x4ec4fb882a8223 0x1036001801702d6 0x1afc10e84ad0659 0x10241fa840d0dbe)) (q (w 0xf0431485f508b2 0x9c417f81110736 0x120c24080070772 0x142407e80f91196) (w 0x118406c846d001a 0x118411484630226 0x1184339846d01b2 0xee413882fe801b))))) (q (q (q (q (w 0x44c23088cb0906 0x20840c64111800e 0x4ec1c18a050936 0x2dc3c988a301aa) (w 0x118408980f9051e 0x1a603482068453 0x19ca103c1d50385 0x4cc0a9438388c2)) (q (w 0x40436044558fb6 0xfdc16c41018daa 0xe6c314832c87ef 0x1df412980db043a) (w 0x15602a842481b7 0x40426380db07ed 0x70c37340db8efa 0x288c429820303aa))) (q (q (w 0x81c19641018316 0x1b0435781c385b2 0x183c3148101119e 0xe6c2be85450e8a) (w 0x70a080c3a9075e 0xe6c26387450c52 0x40436a86c3075e 0x4ec05180db0352)) (q (w 0x115402a842b0936 0x4441dc82290666 0x11b41a788cb0902 0x34147846301b2) (w 0x36e230811301f2 0x40609d849b0849 0x44636284c90d91 0x28520e1c4c90d61)))) (q (q (q (w 0x2bdc103c4a1010a 0x16b420583288453 0x20541cd86290cce 0xa240fb88be84a7) (w 0x6ec3cc85090452 0x8a61e085f508b6 0x124250808b1429 0x17d422d82290022)) (q (w 0x28140dd83c10f32 0xa34220849b094e 0xf4c0578a0d084a 0x3414780d908da) (w 0x9400380030706 0x3cc108820f0a12 0x120424182df04e2 0x46089846101b6))) (q (q (w 0x252c1d340af80ce 0x1204006828f015e 0xb7c202827104da 0x118408988cb0906) (w 0x8a61d0866e815f 0xe8614781cf0519 0x6fc1d084a704a5 0x5c284846d0512)) (q (w 0x7a445b804e84a7 0x94a027c8db13ce 0x84410780af00b2 0x2814027800704e2) (w 0x1204241801111b6 0xc06d80f30226 0x13e230828f001a 0x16fc3cc84a108a5)))))) (q (q (q (q (q (w 0xacc34f4059954a 0x6ec1b8845b00ee 0x81c22d40af8bee 0xf0409f85f50092) (w 0x28c057879908fa 0x74c284866114aa 0x13c03f81b90032 0x4400b88db140a)) (q (w 0x120c240826d05be 0x83c10880f31196 0x11b4001802501b6 0x1184147811301b2) (w 0x6fa008c383001a 0x83c10881f700a6 0x1a422a82710512 0x281424d8a730012))) (q (q (w 0xa3c07d80550882 0x3f42418481001a 0x6608984610022 0x1bdc024c4c90e21) (w 0x7541d78745031e 0x364236801904d2 0x10ac22a85090706 0xa3c07d80550936)) (q (w 0x3f41078481001a 0x6a408984610022 0x4608886ce801b 0x1b8436b82610d01) (w 0x13e26486828033 0x432034c3c3133a 0x1a419486310b3a 0x2c9c00880190f0e)))) (q (q (q (w 0x28140db88cb0372 0x3f407c8601150e 0x3453587d10226 0x6623680d908c2) (w 0x2be19d85490755 0x18a40d6804f0d19 0x91419980af0b86 0x184034813b083e)) (q (w 0x4400c840d02d6 0x180424080d908da 0x120c13884e10fa2 0x232c0dc8b270362) (w 0x2a1c50281b701fa 0x29ac230811301f2 0x343e8866d001a 0x20bc0ca8a828023))) (q (q (w 0x3e433d81a3140a 0x44c230848114d6 0x163409f83da8033 0x13e364840d0db6) (w 0x13c08080a30391 0x15f42fa8459080e 0xe6c1d483c10b26 0x364236870b0d6a)) (q (w 0x44c24080f901fa 0x29ac3e8860108c2 0x4600680110032 0x19a2027c1c30d75) (w 0x180406c846d0992 0x1184339800d14d6 0x1b82008c01100c3 0x38a034c92f0992))))) (q (q (q (q (w 0x2ba06dc1110992 0xccc06d86cf133a 0x2c140de8237048a 0x243c4fb8a05083e) (w 0x364236813b1056 0x3f4001848101f2 0x151410a811308c2 0x18040dd85c90752)) (q (w 0x5ac0068a6b0fa2 0x13c0ee80690f9e 0x120407c80d908da 0x29ac30084610226) (w 0x3400881d50032 0x4600687d10cda 0x4437b80490e51 0x180423080d908da))) (q (q (w 0x460068a6b0fa2 0x661f5840f07e5 0x4fc24d897704b1 0x2fc36d813b043a) (w 0x11642038455081a 0xea41e0859d0bea 0x64030870b0d92 0x440b48a05050a)) (q (w 0x120400182df0c02 0x1f4407e80f90906 0x364236800d14d6 0x1f32006c11308c2) (w 0x44c2308483062a 0x11840898481001a 0x1262168ac28023 0x13e18583510655)))) (q (q (q (w 0x1b3c3668b570d59 0x1a61df865e80c3 0xb5a057c18b0411 0x16ec1d740db8792) (w 0x8ea07cc8bd01c7 0xe6c2c940fb822a 0x406076813881fb 0x2462088c13f1519)) (q (w 0x8ac36d41138f86 0x166c3cc834682d3 0x63e373871b04be 0x113a06ec34101b9) (w 0x2ca0cac33706ba 0x93c26c40b389ae 0x6de07c866c835b 0x2aa07ac0f5051d))) (q (q (w 0xc7414741bd85f6 0x74e0a484f28387 0x5845a18ad51211 0x79c33a416182ce) (w 0x82658f871a840f 0x204a107c1dd0219 0x38e412827501c6 0x2122108c5850011)) (q (w 0x38a115c0b70806 0x141c17380770a12 0xa2a071c66b000e 0x38c108896501ea) (w 0x2e42c340e38456 0x1aa07ac507051e 0xa34050813314da 0x3d41478163002e))))))) (q (w 0x3d607187c70a0e 0x2cc041817b03fd 0x36404581370a12 0x38c04385610272) (w 0x167 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429937839),(5,50180425800181940729301195231133532202),(6,15906488491),(8,1941675),(11,1581239),(12,75264524655616365983866994),(14,114860719424477891580616733),(15,1116992767508594736),(16,55497418989722276008234279252146061382),(17,52174531574125303540517569615538561070),(22,15101255872),(23,1117019163707097185),(24,136901748514995),(25,936862535705043083),(26,79169199677487),(27,594281949061138250984502558784),(28,53332421509182),(29,127005875322926),(30,74962034730069013874352183),(34,72543260780689007853240461),(36,108203325485551235583762470),(38,6368958884011645846577117779017768),(39,7464223873909382567510261274902572),(40,136352328237113),(42,596757829656330454279812120747),(44,1062227515372795630274496036979),(48,7261682063565781206096727329161263),(52,85768417288283),(54,8264789916149141086255),(56,579425459884845125990410076198),(57,1121523863517569138),(58,436899197003218973),(59,639039),(61,5760432135305891039584357900853274),(62,75263749811297729922900116),(72,1085494518890553551),(73,131945757892655),(75,18943669410322057190275958781503733807),(76,123709286899914),(77,11811536939),(82,1499200),(83,13208413748962376736809),(85,193528677015632),(86,9150666051479267565734),(87,4243233054552609906714),(89,594281042219141037878339297395),(90,1053944579668435079),(96,114859759901112006355722299),(98,75264524642109967228846253),(102,1585333595798208599),(103,6863013051470286495859),(104,1103501769634365555),(105,136903694803081),(106,8523413677836462268531),(107,96722920871102612440072240),(109,4464630033125334278173),(110,2332742051094473960094833853136902),(113,8523359646186074398835),(114,1053962173465280683),(115,1843415),(119,1085496714558021798),(122,571992982802480552564971896947),(123,129206509297839),(124,517963990832963646),(125,864795044787683505),(126,2629694),(127,1035928528602734689),(128,96768768712843),(131,132503030833198),(134,1441187619047702584),(135,9150666030035837517881),(136,1121528814205984817),(137,6490985159134950370192605347315774),(140,123616834501677389890068520),(141,1121528813869965393),(143,175926223003704),(144,9187460449436949430387),(147,3288653839),(148,11142342363015744405542),(149,109411734719758510718410799),(152,463901001343385614),(154,1008911880117026877),(155,1080987069696835665),(161,50182900531478451346508692682512392230),(162,1819489987075645487),(163,1121530462130905270),(166,106393515609144219029741656),(169,9187564044875917033643),(170,11806461178467313852433),(172,1121499123901980838),(174,508942496182009873),(175,98967926202513),(176,9187564043225642967215),(178,224306882388040),(180,8043645193032022056987),(183,981897974974750798),(184,8892267487367984668808),(185,911196413097220790224933363760),(186,1121528812259319953),(187,1085491219147350155),(190,9187564045425673248975),(191,1080977166776893502),(194,8892267506062165672111),(198,74962256293718160435437736),(199,5030592236876081089957114149273648),(201,828762948898177171),(202,4243192540849809039422),(204,846820508149536170097108516951),(205,75264524642109967967109296),(206,8855446067262715068463),(207,4243233075995502854223),(208,6936818044912748806290),(209,8892371076209278574706),(210,837769598262722675),(212,63),(214,119858981756975),(215,594281948101524710843893661756),(217,9187564043225978699891),(219,981847946591658046),(221,3506238),(222,193528677933153),(225,1022419931495710835),(227,127005875298350),(230,8855365002463449587776),(233,292766414526455825),(235,8080619774019407945867),(241,508963937866727472),(243,1441214007528095791),(245,132502896615563),(246,8855274878243026100282),(249,1121528811319795827),(251,136352328261814),(252,75264524642091273853288628),(253,113262650056719),(255,85768417181758),(256,13893214406),(257,1414163272303001642),(258,75264524615084520771281096),(259,1441283826516459567),(260,1117015867520909405),(261,127005874331694),(262,91277847448039477437923375),(263,11806461178467314008119),(264,117659959181446),(272,69520835506133846053937167),(273,4243237584543737692202),(274,224854490456104),(276,67707889606662665957736510),(278,15436816583),(284,517289347619380263718387602280466688049181),(286,105565801365660),(287,8855220860884947025980),(290,1099002567986659442),(291,8855364976076176875535),(292,11806997156850951454767),(293,1085495617194115249),(294,36271648864101102483046444),(296,9150666050926625734753),(298,4362559536),(300,11806208975238779568176),(301,35738289143864),(302,1441187619047702576),(303,1441187619047669808),(305,74962293200719306162569384),(306,1837662168523931727),(307,100949106403997718168084494),(309,25995004526041467670028294),(315,828762948495360138),(319,108208048306936699987476518),(321,1585329197751697425),(322,136905640812658),(324,136355885252723),(326,8523413693231168536710),(327,15705333875),(329,8486466157489234174016),(330,1843216),(332,911198831170329078187952701488),(333,15235178610),(335,9187564043225575850098),(336,193520556793944),(337,1585329197751664719),(338,1121528813870252208),(339,1053944578527281198),(340,16443531378),(341,12322906976431257542670),(342,1080969473349263407),(346,222656742391880),(348,193520556769360),(350,579423646275164647812227661871),(353,129206509420683),(354,1441214007527989277),(355,193520556802136),(358,886401642377635721902182555727),(359,1693419987324829752),(360,940869492838205937824014409800),(361,1693419988130267224),(362,33853944816850376856010792),(363,4464630030376555208733),(364,1693419988130267192),(365,118211795902578),(368,120410819158130),(369,1121528812863414441),(370,34155954825249060804501518),(372,7600923335263932358715),(373,8634004010904221769771),(374,481918149437284378),(375,1504245711217672206),(376,5050916749138885196864423306862706),(383,963886882650996851),(384,981902380672106611),(388,1855545175393804336),(389,1657386792527724592),(391,6863017558368448749683),(395,116562259992721),(397,1121528814138679501),(402,208914994790492),(403,9187564043226246914162),(406,208914994790460),(407,3383355),(408,824257699667894444),(410,1080992568462647392),(415,1441187618846343197),(417,1630361895557636173),(419,193520556802128),(420,208914994659388),(421,616566985868164852638690050230),(423,128657491705971),(425,136905641074802),(429,8855419053355559501905),(432,1657386792259289136),(434,7859263338288086687922),(436,409863304178384925),(440,28724166703),(441,1441187618913476656),(443,1540279456911474758),(444,15436898419),(445,188022394642502),(446,188022327492678),(447,616564870211051010642616639692),(448,1121523865061326963),(458,4427619445341766123592),(459,9187564043225643262066),(460,136903762043084),(461,3383358),(465,136904298930380),(468,3539006),(470,1121528812863561843),(471,3440702),(472,1121528813870227632),(474,3407934),(480,3473470),(482,297140974715081595626671513649),(485,111225640025575109828288529),(488,911196413097301898448935321647),(489,75264524655623515695136942),(490,121510733349021),(491,75264524642039040540418107),(492,3948017612972844769342),(495,123160135155868),(496,1585329197751664657),(497,1585399024054968412),(498,1585329197751689233),(499,6774919088359350094986369808326673),(500,1585333595798102089),(502,114860719424482289627127837),(503,34760565381070958293868591),(504,864776896872423488),(505,9187496482082192269426),(506,8634112156672665083962),(508,136903225057395),(509,34760417753075723381891134),(510,9150593984536695742522),(511,129204093018158),(512,11807033199941621628976),(518,72846414743941932758958219),(520,9187460451637516640371),(521,132505044328562),(524,4243188036700694315095),(528,1008923428546789520),(529,53332220182590),(531,4464630029828141572125),(538,1121523865396904051),(539,4243233078742872473638),(540,1441218405574623285),(541,8634112154473641828406),(543,1085494518890602715),(547,544988887064903742),(549,8301976199303757439023),(550,75264487744095128156168307),(553,103371422700298190545748056),(554,75264524655623515695079595),(555,53332488618046),(562,594278925787079242218845208624),(563,481918149437308975),(565,9150670557824788332719),(568,1612416773058781282),(571,35738289143856),(572,33853944816841031007174696),(573,4243233078743140909098),(574,279249568330498086),(575,436884901942657053),(578,911196411547415061556288290863),(580,74962256293718162583183475),(582,4169401060404111065147),(583,36574175444400737622671416),(584,8855220860884947025976),(585,463901001410535438),(586,32989308600346),(587,1441187618577784849),(588,569508639911113083534869594227),(592,1585386929427447905),(594,35737886384145),(599,8338887703498350567538),(601,1117005965138223182),(602,129206576603319),(603,103916399624367),(604,9187564043225643245683),(605,9187564043223495450739),(606,35738289111088),(607,1103481976277581939),(608,463919145969901630),(609,74961887183172657987985472),(612,3984978655114472964138),(613,32342566113845914806902846),(614,15975362285431414972430),(615,1121523862913581171),(616,837748699890696239),(617,508942496181977135),(618,4464621025927287545903),(619,123159932829759),(623,508942495980429329),(626,8486322008206566809616),(627,109412029908202684592807978),(629,3121214),(631,75264524642109967430238414),(633,35738087718941),(637,1121523865060548665),(653,28992725175),(655,8855473083357954695207),(660,508960090113040446),(663,53332220035101),(665,96722588789153246367694908),(667,132505110650929),(669,1035930730847658123),(671,3449143),(674,3547451),(677,3514653),(678,1080969475833340048),(680,132506654728361),(681,1414180314733232157),(685,1121523315976298665),(687,8633940996796946661425),(688,129205167063215),(689,3350827),(694,1121528812863619241),(695,1589821252104241226),(696,79172421034033),(697,123708951314577),(700,1020099166546597742856454520880),(701,1441187618846269457),(702,3547447),(704,3350841),(705,3383611),(706,14362787979),(708,35738289045533),(711,596749668299977667944694022283),(712,64685206127272410331078795),(714,544998782736515128),(718,3547457),(719,53332421574718),(720,132506252378321),(723,224306009833544),(725,12886392895),(726,544998784078938174),(727,8523413693231168676015),(728,3481935),(729,3514703),(731,3383639),(732,100616656707630),(733,3449175),(735,3514711),(736,114363102224523),(740,3514715),(748,74962293200719307437859016),(750,74962293200719307437867208),(752,981904030141407378),(753,75264635363109005356892328),(755,3449191),(757,101167352037514),(759,4169446099150170447901),(760,3416427),(762,3481963),(767,1085497259615461425),(770,12685009069),(772,36574286196933771651457086),(775,3449203),(782,12322888959833724805134),(783,127008023109834),(789,544998783004950588),(790,36573880323514957748928556),(799,508965587134169136),(829,132503433502889),(842,8486511180284925698087),(844,559606930624056423382736355374),(848,1499222),(857,9150593984536427307062),(863,35738087735338),(913,8634058125027982229642),(919,508965588744929342),(922,100949475365906288218857546),(923,14832836817),(924,13893189833),(927,9150621011627119288416),(930,3449209),(931,3088705),(932,1085468127255675049),(936,1085487920612253835),(937,544988887400448062),(941,8855473062466563088465),(942,3481959),(943,62126769528879),(945,53332488683582),(951,9187564039927309738191),(954,62126769537071),(955,13960339527),(956,1035927981598785670),(957,1085495068646342832),(959,13577312602188029632529),(962,7637848342013284106256),(963,12482781245),(964,136355079839911),(965,1085481323408703627),(969,1044962122311065775),(972,3514721),(976,3416379),(978,26901698881742490174849064),(982,3481903),(983,123709286916303),(985,11745444009),(989,3547439),(990,2892119),(991,3416445),(992,9187564043773251289260),(994,4427475312559356477480),(996,126449676312647),(997,132506856317129),(999,1085473625686343855),(1000,1794162),(1002,123707943551004),(1004,842272648134213766),(1005,1121528813870399654),(1006,842273747645841542),(1013,777497073916053748044731400239),(1015,1044962120432017583),(1016,127005875364010),(1017,1035930179346415677),(1019,8486340029205837258813),(1021,864793938631483456),(1022,1053928081825734717),(1025,8634112177563386011744),(1026,102816149790859),(1032,3481969),(1033,1540350927046369350),(1034,123159933321309),(1035,11812552750),(1036,1080987070167130256),(1042,1053962173465280650),(1043,132502963200105),(1045,1085496168627437740),(1047,74962293200719305290121384),(1048,7084382987553988771984),(1050,9187446934790850674869),(1051,8486484158686758821927),(1052,14429536390),(1053,1761418),(1054,98967926169768),(1058,1035945575932575878),(1059,12282052742),(1060,1499274),(1064,13960339591),(1066,9187564043223428407462),(1067,188029843734615),(1068,1053944579131490442),(1075,1035947225669755014),(1076,132505379938511),(1077,1711434386572542012),(1078,103371201321342812893675584),(1079,13208332681418425950255),(1081,129207314800838),(1082,11806461178466844139537),(1085,105559358136384),(1089,1711429987989159996),(1094,864776894657568827),(1099,7084387452663326171179),(1101,123709890977992),(1102,8634112159971199967296),(1103,136903694032953),(1104,9187577558973267247304),(1106,129204361674891),(1108,9187564043226247192749),(1109,8855446076609772716209),(1113,70730646913613845308473515),(1114,117661905633414),(1115,14564311239),(1122,436899197137535038),(1123,127007620407462),(1124,1441187619047669789),(1126,1630365194696540234),(1128,1080957378721488945),(1130,11409866798),(1132,981863890114289680),(1135,1044962122311065646),(1136,132503232192558),(1138,522479686363103292),(1139,8560329705972183711912),(1140,1058459725509836934),(1143,132506252337354),(1144,8486475169637500305608),(1146,8486331036855090659496),(1147,132502896590993),(1149,136901614297260),(1152,1121523315976634537),(1154,1121523315976364201),(1155,8560329705974331457736),(1156,1121530463808970968),(1157,12765664863547799822362),(1158,12618090917005437362255),(1161,108208048162776981355307078),(1165,12013617286),(1166,1040450275608510671),(1167,1121528814205984976),(1169,8560329705974331482318),(1170,14631510227),(1176,235851083300934),(1182,8486466158589753491590),(1183,8486466158589753491595),(1186,1666466560019808338),(1187,1044962122311000233),(1189,75264524642109967228846280),(1190,1925234),(1193,1121502422705283248),(1197,7600923328665922953231),(1199,14161100934),(1203,1121528813467541680),(1204,13577312603838505033745),(1212,1837521980254511180),(1213,1121523315976560841),(1214,8560329705974532849870),(1220,53331683164189),(1221,175926223003696),(1229,62126769528849),(1231,1085496168560664777),(1232,990912329109119178),(1234,66498742345067553988165772),(1236,129206576603275),(1241,9187564044322335940742),(1242,73753367367590581383118937),(1243,1585329197751697487),(1246,1085496168627699915),(1247,9187564044874642219212),(1249,127008023118031),(1256,9150666051479267909830),(1259,1121530463137489065),(1263,4169446099150103363632),(1276,106115557187752),(1277,11585037213481465929757),(1280,15975159617400802197518),(1284,50179614501320403205255507223513284614),(1286,8523413684433464967302),(1288,9150666050929376960608),(1289,67707557569739948162424879),(1290,8265123242997524987979),(1292,75264635363109004216041653),(1293,69823804979453883109982342),(1295,8855446083207043825808),(1297,11437499272096421175334),(1300,15637799081),(1304,79172421296209),(1309,127008760971335),(1311,995415378779332754),(1313,1040432681274720431),(1318,119857237205085),(1324,9150512881256066981969),(1330,101716906614955),(1331,846779546498138282),(1333,1532018),(1346,1121514518809747640),(1347,12416573609),(1350,1121528814205984944),(1357,136354474958935),(1362,136354475982937),(1364,118209782038662),(1366,70730646931632093517660294),(1378,128106460790951),(1383,72846082648518057325568156),(1392,1035941727306178694),(1395,1058472370632253579),(1400,222657614946376),(1401,6863017558368784269427),(1405,120410483581067),(1406,1121530463808970936),(1413,123709823778905),(1414,1085495068646301872),(1416,29319882544347378251866159),(1423,1117012562409168989),(1425,11812519982),(1433,136351656190009),(1439,8043708243427744768027),(1441,1121528813870317752),(1442,3579087224651779645480),(1445,1080992567254687822),(1448,1053962166686457949),(1450,8117414164280441471115),(1451,108203104088588605979025455),(1452,9150639005135377129515),(1453,1080963428250927248),(1454,79171347423311),(1458,1116978477548707933),(1459,927827291655610446),(1469,75264672184532411711291573),(1478,1085496168560468137),(1487,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c16784190e21 0x205411481d50c42 0x10ac28487cf00b2 0x21c552882b13f2) (w 0x2cc0a9808b0106 0x4ec2b081390162 0x16633580e301ea 0x962059c507051d)) (q (w 0x1f6410940f581fa 0x1a041e1862a82a7 0x14407a41638db6 0xf0c28486da81eb) (w 0x3d437386810c56 0x85411984b7027e 0x4fc23240f58b56 0x2a94058813b0aa2))) (q (q (w 0x90c04280810142 0x2c62d5821501ea 0x1b0207ac1af0dcd 0x1d1429f82d90392) (w 0x9bc483842b075e 0x7dc0df84c50512 0x144004819700a6 0x28c283828f0b56)) (q (w 0x204a029c5850172 0xebc2dd85091476 0x141c14785ab0cd6 0x28a44a3405380a6) (w 0x141c14780530142 0x14e02c80e30162 0xa34058c0150851 0xf620bdc28f01c6)))) (q (q (q (w 0x1b843fd86db10f6 0x14441ec41978dae 0xcf433486730992 0x16ac284866b0cda) (w 0x6bc06c8152835f 0x13bc1d640b98172 0xd643d241539296 0xcb41a4837d0212)) (q (w 0xb2c336833d01f2 0x1efc1d785bb04e6 0x13e426284db076a 0x11dc12d81d50186) (w 0x6da084c1a7032e 0x85405c41978712 0x9bc22183808173 0x14240cb80b90212))) (q (q (w 0x156c050817b0b0a 0x38c2d5866b051e 0x14e02c80530a0e 0x14c05b81c30b5d) (w 0x2232029c66101c6 0xf0c48540598f0e 0x38e27588828173 0x3a2084c46f0445)) (q (w 0x142418040e9820a 0x15bc1a3410594d6 0x65e17d830a82f7 0xa3c46382e104e5) (w 0x10a443988510402 0x6be49881ba834f 0x70e36e84470dcd 0x16602c87870d85))))) (q (q (q (q (w 0x7de32988d9068d 0xbe417d82af02f5 0x19b41de801510a2 0x24161834e82f7) (w 0x1940008385068a 0x2162100c7af00ae 0x161428280130a12 0x15c100830100d6)) (q (w 0x8a62fe82988403 0x4f417c84691049 0x1ac2c28013002a 0x15c10082db05c2) (w 0x253439142018f5e 0xb8416d83130b0a 0x15c03580150f5e 0x8a2115c7af05b6))) (q (q (w 0x286c450801f0736 0x15c173807700d6 0x23a417c4229851e 0x14141808065070a) (w 0xa62119c22b00ae 0x4c0d388a1003e 0x17f402b8301002a 0xb9c03b80650736)) (q (w 0xc6417d82330452 0x22c2258363063e 0x80433087af06be 0xe1417b401f8456) (w 0x214445a41a7803e 0x28fa00fc01f034e 0x19c02b84050766 0xbfc3e841a7803e)))) (q (q (q (w 0x69c2f0835f0403 0x69e00f806700ae 0x1dc11f810500b1 0x8a6042801705ce) (w 0x8ae4a685050601 0x8a4370863f0dc5 0xb9c03b86610896 0xc7c19082fb002e)) (q (w 0x40405b88b28453 0x4fc46882338276 0x1dc02c8476846f 0x414042801705ce) (w 0x2408280a5046e 0xc8418f822b0452 0x7c0318067034e 0x8cc09c401f80ae))) (q (q (w 0x806100834c834f 0x9bc13888ab0b21 0x3dc08281a70402 0x18c00f80570012) (w 0x17bc361422980ce 0x1a0436e86e10dc6 0x16407e82070467 0xbec17380770cc2)) (q (w 0x20402b8067020a 0x8ac1148017003e 0x80207ec05700ce 0x7c02b80fd1032) (w 0x1ef41bb40fd80ce 0x9d40d742078572 0x1dc350833305ee 0x134207ec0fd05ce)))))) (q (q (q (q (q (w 0x41402082e700ee 0x8a61918640835f 0xb1c40a808111b1 0x2a6c1bb85b70b9e) (w 0x9bc1b1893f1212 0xbdc492834d04ea 0x15c199822915f6 0x3f43508067003e)) (q (w 0xc041f942299092 0x1fbc160840f005e 0x26d4103422b85f2 0x127411582750522) (w 0xd7c1b1859105f6 0x69c050820104de 0x198407b867b03d6 0x18c00f8333035e))) (q (q (w 0x212408280fd0d42 0x199c114805700ce 0x3f600f866f002e 0xb2200fc01f0cdd) (w 0x1944af4105876e 0xccc462866c834f 0x69c16082e700ee 0x4120d3c01f055e)) (q (w 0x41607e81a70b0a 0x6be13882b70699 0x6bc08282bf02f5 0xccc00f81a700d6) (w 0xa0a00fc0fd00ae 0x191c35a867d077e 0x19aa02bc6b70d7a 0xccc13a838506fa)))) (q (q (q (w 0x1dc0dd85bf05f2 0x91200fc01f05ce 0x19ba035c94d081e 0x88450040778942) (w 0x6da07ec47d0752 0xd741e24105835a 0x2394071825b08ee 0x5ee00f891c81c7)) (q (w 0x29aa0d3c3890181 0x28c433a40b38166 0x6b61cd85cf0156 0xb4a0d7c2550cc9) (w 0x6de2198417052e 0x7fa000c0010cc1 0x6ea103c1a916ba 0x6a41d441bb8352))) (q (q (w 0x64e0c98af28443 0x132114c28713a1 0x15141b9810d0186 0x4ba115c1a90b3a) (w 0x6a4096412f8352 0x8de0d4825e825b 0x72211dc1a904b9 0x6a408641c98352)) (q (w 0x90e0d48578821b 0x72a0e2c1a90389 0x6a42c441cb8352 0x93e0d48762848b) (w 0x2322129c1a91189 0x6a42ca42598352 0x97e0d4859e84bb 0x1822130c1a90735))))) (q (q (q (q (w 0x6a41d742718352 0xa2e0d483b48513 0xf6214bc1a90781 0x6a41fd42998352) (w 0xafe0d48438856f 0x1cba161c1a90845 0x6a421b42cf8352 0xb6e0d4845685b3)) (q (w 0x18aa16fc1a91411 0x6a43a942e18352 0xc060d4863e85ff 0x11ea189c1a908ed) (w 0x6a423e43198352 0xca60d4852e863b 0x123a195c1a90a51 0x6a420043378352))) (q (q (w 0x2e0d4800a8677 0x12f21a0c1a90a65 0x6a42d6434d8352 0x5560d4815486a3) (w 0x23921acc1a90981 0x6a44c4435d8352 0xd8e0d484ca86bf 0x7fa0a1c1a90285)) (q (w 0x6a403841ff8352 0xb960d482e480e3 0x5fa06bc1a901ad 0x6a411f417f8352) (w 0x5760d4815c847f 0x134a12dc1a904b5 0x6a424843778352 0xe0e0d4848c86fb)))) (q (q (q (w 0x1d20f1c1a903c5 0x6a44ef40758352 0x4660d481188737 0x58a1d0c1a9088d) (w 0x6a40e141638352 0x3f60d480fc8387 0x83a06dc1a901b5 0x6a4084420f8352)) (q (w 0xb5e0d482d68213 0x63a07cc1a901f1 0x6a401c418f8352 0x88e0d482228073) (w 0x65207ac1a901e9 0x6a407141958352 0x44e0d4811281c7 0x9520d4c1a90359))) (q (q (w 0x7c0eb41ad8292 0x19fc1d4c739074f 0xb043308149048a 0x4ea1d5c0170d86) (w 0x92e05b87930496 0x92c3a883ab0c91 0xeae16087d1051e 0x6cc1c484b90771)) (q (w 0x15ec36e81c30572 0x8842ce81bb0f32 0xbd430f82fb0cd6 0x5c16088ef0e72) (w 0xb0412586610fa2 0x6ce1d587d1051e 0xb0c0a2838d15e1 0x194c17d837305b6))))))) (q (q (q (q (q (q (w 0xbe447782f50f0a 0x98423385930312 0x6cc3258657043a 0x198420a8751002e) (w 0xb043e8828f0496 0x21120d9c5090756 0x1a84160800306ea 0x6ce28281b30387)) (q (w 0xc02125c3130ccd 0x1dd437082f505f6 0xc0600b8059055a 0x241407681810275) (w 0x5c3f880b7015a 0x5c06781808757 0xc1d58ae0819f 0x1f44282828f0582))) (q (q (w 0xc0411f86e28757 0x6cc16083ab0cc2 0xc06282801700b2 0x6743ba83f105b5) (w 0xbd433a82fb0642 0xc0400b80590582 0xc4a0d9c1b30cc2 0x29405b813b027e)) (q (w 0x5c02c81b30386 0x6cc16083a88367 0xb840c741b38a12 0xdbc21a81bf03aa) (w 0x8f41dd873706da 0x2840eb83b900b2 0x59c24e840d068a 0xbd417d873910d2)))) (q (q (q (w 0x1f442828007034a 0x6cc3bc80ed0a76 0x4fc00182c10c3e 0xbd40238a1e82cf) (w 0x7c1dc418f8582 0xb040b3818f034b 0x1ebc1a283b882cf 0xb0417a87391136)) (q (w 0x9a416d8112831f 0x75c1dc82410776 0xbd417d8739068a 0x2fc04e80cb089a) (w 0x2b1441582210b3a 0x1de407682f90276 0x14140c781670006 0xb0430f853b0fa2))) (q (q (w 0xb740d240bf8366 0xbd439c80bf04e6 0x8041dc40bf8582 0xbd40038819143e) (w 0x7fa065c0bf0582 0xbec33780cb011a 0x23604582c105ea 0x404089cac51055)) (q (w 0x6cc046816b0276 0x236160850505f2 0x163a089c1130275 0x44c24e8055074e) (w 0x1f4414781b305f2 0x2fc42282f50a0a 0xb043a880030e72 0x45c015405583d6))))) (q (q (q (q (w 0x1ecc022411381da 0x2682015c1130056 0x11c0c040458e6e 0x4cc21280ad088a) (w 0x211417a81130056 0x1f4414780bf0006 0x15404685050582 0x75427e8b328057)) (q (w 0x20402c823304b6 0xbec2b98317008a 0x234284850505ea 0xbe40d98ac500aa) (w 0xae160802b0276 0xac065889b0349 0xae160873900aa 0x26416083cf0349))) (q (q (w 0x1ce41ea80950582 0x11616081a50582 0xee41dd82db0cdd 0xbd417d808b003e) (w 0xb6a022c2c1008a 0xbd40ce805585f6 0x21c28483b90776 0x19841608573003e)) (q (w 0xae01580450ea2 0x195c27282d90ca9 0x52401f812c808b 0x26605b8854811b) (w 0x1b82056c4a50c81 0xa7412640bf912e 0x8ec11b82a30356 0x1f02065c5930b9e)))) (q (q (q (w 0x32a089c43d0976 0x32e1b0830b0216 0x72a085c3bd06a1 0x45e34a82210afa) (w 0x1c5436584cd0441 0x4ec532813c8267 0x59e47b86608277 0x1b720c7c59d0441)) (q (w 0x131c085832d043a 0x57e0af86608217 0x4e20b6c16d0cc1 0x9fa09cc16b08aa) (w 0x7241c381d504ea 0x3ac330419d803e 0x6960ea825a81d7 0x19c20d9c2190015))) (q (q (w 0x8741a041bf86b2 0x2bf45bd8b428387 0xbec09f82a483af 0x66607c81988403) (w 0x632011c2570045 0xe3401040d581aa 0x9e44db83030716 0xe3c12f40218e6a)) (q (w 0x954011811e831b 0xa2c3d082610b26 0x109a119c75f0047 0x8740714241867a) (w 0x26dc06686f681c7 0x9a60a0822a849b 0x87412a80e10442 0x75402c825a84ff)))))) (q (q (q (q (q (w 0xa8e05281a3053b 0xb4a16ec0e50fe1 0x4fc215898b0e8e 0xc0626384a3093e) (w 0x1d144c5853705a5 0xcb4318862f0b3a 0x131c10e830108da 0xa1e14382dc85a7)) (q (w 0x90e0ad83110485 0xe241c7817b0cd5 0xc0610e825a85bb 0xcda114c22902f5) (w 0xd1a190c6b70d66 0x198217ec2fd078e 0x93439640d581aa 0xa442c424d819a))) (q (q (w 0xe4413243378fe2 0x99617e83e90b4e 0x2de05b81930011 0x9a20c9c46b0cc1) (w 0xf2134c255043a 0x107201ec10f03ba 0x39409e410f824e 0xd0c13540e58cc2)) (q (w 0xe8417f83550726 0xb9c17d83170586 0xe441c982d0827b 0x18a41de803904be) (w 0x634336426b84c2 0x37c2398458831b 0x105c274835881bf 0xb4a168c40904f2)))) (q (q (q (w 0x75408642e79616 0x2d605a8660821b 0xc7c3e585d911dd 0x6be09f81ae85fb) (w 0xa945a181611061 0x10f449180c509de 0x5860ab8236818b 0xd020f6c1ed0d89)) (q (w 0x76c0b0418f831e 0x47c21584fa82c3 0xb3e10e82cf06ba 0x44a17fc0110945) (w 0x262c08f813f03aa 0xeb218bc2610b26 0x7bc1874341873e 0xd1607086be861f))) (q (q (w 0x9842fe80cb0625 0x228419989448197 0xa841ad433391e2 0x4e41e943478572) (w 0x119a09cc017051e 0x19ba0c4c189043e 0x10c098421f8156 0x9aa021c0e1041a)) (q (w 0xf9428f4131898e 0x26f4179426b89ca 0x1b34437842b04ea 0x1b42030c3f500c2) (w 0xbce364864907ca 0xcaa010c0210ce1 0xef41f14351954a 0xd1a1aac7990cda))))) (q (q (q (q (w 0x8261268209071e 0x93637b816f0199 0x19d21a3c01d0d1d 0x154c336414d829a) (w 0xe240bd867086b7 0x197c518835e82f7 0x19bc04380830cea 0x197c282835a86db)) (q (w 0x199411085450316 0x19a21adc083129a 0x5ac0c2436f840e 0x184330816b802e) (w 0x5c33f835f05f6 0x7fa030c2890bce 0x616041816b05f6 0x2d5c111813f104d))) (q (q (w 0x119c3f980e1041a 0x1840c581850cc2 0x1eec041836d0ce6 0xd6c14485e70442) (w 0x190c00e865080c3 0x1a2c00e870886bf 0xb6c332835f0086 0x1f440c28a4d0cc2)) (q (w 0x1eec2a2862900c2 0x6ec11082610b92 0x20c043836d0ce6 0x20c1b7401d86b6) (w 0x2a9200ec01d010e 0x1e432f404382f6 0x62c33080af08ce 0x205417d87d102d6)))) (q (q (q (w 0x10c332824f0586 0xd6c00e84150ce6 0xb6a030c08306da 0x1cc52680a10236) (w 0x18409c843d0fa2 0xd6c00e836d171a 0x20c043836f0106 0x48c05d401d8cde)) (q (w 0x1ce091817880c3 0x198203cc0f30cc1 0x48c05e40af81da 0x2f609188308177) (w 0x1982076c6050cc1 0x48c47340f3914a 0x4e60918a0c8237 0x19820b5c1231435))) (q (q (w 0x9dc3304179950e 0x9de09189b2830b 0x23d21adc8050cc1 0x48c5ad436d8246) (w 0xe4609184988717 0x19821c9c7490cc1 0x48c1e9439f8cf6 0x7ae0f58660874f)) (q (w 0x1982198c3310cc1 0x48c0a143a99486 0x3de07b86608287 0xdf211fc123047d) (w 0x16bc33041238246 0xeae29d866086fb 0x19820d1c1a30cc1 0x40433040ef81de)))))))) (q (q (q (q (q (q (q (w 0x33e06786608203 0x198204cc0990cc1 0xa8c330413b8276 0xc3e18786608547) (w 0x198219bc3370cc1 0xa1c33040b7816e 0x5c00e8662850f 0xebe333801d8116)) (q (w 0xebc0ee83010cc9 0x20432441dd8cf2 0x114401183ae8767 0x24c33340238cca) (w 0x1b6a1dac01d0127 0x97a0e6c1cd0072 0x18a42c983bd034e 0x4940e541a784c2))) (q (q (w 0x62c1d782550d7e 0x8c110857d0cca 0xe3c07c4023929a 0x72e19182f6824b) (w 0x97e222897d1201 0x19920e6c1cd0db9 0xf5a049c01d0126 0x19521c7c66d077a)) (q (w 0x95c51143b79336 0x62c23380a9041a 0x95e0c58344841b 0x95435f813f0135) (w 0x199400e86670316 0x11bc113804e8137 0x164c0a5833a868b 0xc44242433b84c2)))) (q (q (q (w 0x1b7404086e30c96 0x15143f582610bfa 0x74370818b0442 0x21404d80230cca) (w 0x8842a2801d0fd6 0x19940c580230136 0x95c11987248317 0x26c01186650316)) (q (w 0x199c01e811e8317 0x19940e082610b26 0x19ca01ec01d0046 0xf433a84e301c6) (w 0x8c0c58665075e 0xb0c100834c807b 0x1eec106867281c7 0x95c38e82210afa))) (q (q (w 0x8c00e86650cce 0xbfc40b409b8136 0x19bc0d3866c8317 0x26c1d781dd0fa2) (w 0xd8c33442018cca 0x19cc33682fb063e 0x1f440c5866b0ce2 0xebc12a813f005a)) (q (w 0x26c01e801d0402 0xbb2016c6650046 0x69c385409b82d2 0x15ec14a418b8e2a) (w 0x199401683af0402 0x722016c2610b26 0x1f6c05182210afa 0xb401e8023051e))))) (q (q (q (q (w 0xc345a241a783ba 0xb0c12783130c92 0x44c1c4813f02da 0x69c0ea81db1686) (w 0x77401e83af0d96 0xf41d78317005a 0x2d12089c1dd005a 0x11b4192838d092e)) (q (w 0x2a34262866b0c92 0x4fc484829f05e2 0x38c12d834d0712 0xb401e81c1003a) (w 0x18a42c983af03ba 0xeba071c02304c2 0x19941308593023e 0x9cc47083b0834f))) (q (q (w 0x2bf44cf8353050a 0x8c0d381d51686 0x44c016803d03ba 0x7541548afc8227) (w 0xe9c14786cb01c6 0x704016803d0226 0x952071c02303ba 0x9cc1d881a7827e)) (q (w 0x2d0c57e899f06a6 0xebc071830103aa 0xf408983a7051e 0x8c0ee81c1005a) (w 0x1dec1ce834a81c7 0xa3c0d7843d0336 0xebc0ee81c1003a 0xf4011802d01c6)))) (q (q (q (w 0xc9c0d7882a8227 0x77421e80230226 0x38c1d7803d005a 0x1ad41de83828047) (w 0x1abc35686bd0d6e 0x141407b8023003a 0x9d409e82f6805b 0x10b420b8647001e)) (q (w 0x1aec21d82430092 0x1af435b86c10d72 0x984011801d0d5e 0xa2c2f882890bce) (w 0xb04072400f805a 0x9d401ec2a705f2 0x1cfc02484170146 0x1c4c38d88030e2a))) (q (q (w 0x3c05a82510e2e 0x253401682890bce 0xb60118662801f 0xb405a82510cdd) (w 0x3dc016400f801e 0x1b04599832081c7 0x35424486af0d7a 0x7401180e3051e)) (q (w 0xae436540d5801e 0x166c2c187990406 0x60c10a823b0b26 0x4ec02d83a900fe) (w 0x25450f854d1032 0x4fc55282fb008e 0x19c06c80250b82 0xec15383371646)))))) (q (q (q (q (q (w 0xb40e380a500ba 0x7400780d5129a 0xbd409f8196801f 0x233406c82af102e) (w 0x1b341fa846f0212 0x9842fe86cf0da2 0x233206ac28b0be2 0x952072c6e1113a)) (q (w 0x39437141098abe 0x44e015884881cb 0x2ab401481a7102d 0x19c42282af01ca) (w 0x7414580d50be2 0xb4031811301c6 0x396080833081ab 0x2541a983dd1349))) (q (q (w 0x235400f81d100d6 0x9c15d80fb02be 0x2ab400380e50052 0x103c1f98067108a) (w 0xb4031811301ee 0x9e007801d01aa 0xffc41e81e9016d 0x71c187803b1646)) (q (w 0x170402380ce816f 0x2dc59182a7015e 0xb403181c70076 0x1fa007c00f004e) (w 0x287c04a805b01f6 0x9402388190a9a 0x2c8c15383370b82 0x71c4a6805d11aa)))) (q (q (q (w 0x74013800f005a 0x35c1ae86e0801f 0x1314110859d0626 0x7c0e8813f00d6) (w 0x2ab4014881711aa 0x44c02c8067108a 0xb405a80d5010a 0x96071800f003a)) (q (w 0x5e4013c29b0751 0x15cc0678181173e 0xa9c5918337015e 0xb40e380e311aa) (w 0x3e012800f003a 0xd3a012c3411069 0x16e01680e30226 0xe7c050810701c9))) (q (q (w 0x2ab203fc00f00d7 0x12bc13940b79552 0x211415d8413003e 0x44c05b807f00ce) (w 0x3c4a680b5081e 0xdea03fc02d00b6 0x2a9411b85930b6e 0xa9c0bb813f04ea)) (q (w 0x19ac46a8b23007a 0x2944a687d1050e 0x16c0d181d5038e 0xf6016800f00fe) (w 0x68c01e80990275 0xb403f81c700b6 0xb1432f400f801e 0x16e00e80be807b))))) (q (q (q (q (w 0xb1a03fc093001d 0xefc037807500f6 0x152c10d847f067e 0x9842c981bb0f32) (w 0x1b6c1f687d480df 0x1b0c4a6850500eb 0x6ec2e484c30dba 0x8842a282610c52)) (q (w 0x1b7417e802d003a 0xb403f801d0986 0x7840a082d480f7 0x262c15f810b05c2) (w 0x121c00e821d023e 0x2534049c71b08a2 0x18a42c9800f0e0e 0x1fc282802f04c2))) (q (q (w 0x2d6016807b0cca 0xa44433826f159d 0xc7c17b808500ce 0xb403f8505016a) (w 0x874239822a816b 0x2114157845b0632 0x1c5438980e100ce 0x2de14585f10442)) (q (w 0xbc03f802305fa 0xb403d80b50cca 0x1b4099402f801e 0xbc031802c80db) (w 0x1eec10b81b2805f 0x52c110877506ee 0x19c0c6866a80f7 0x2d6337802d0a0a)))) (q (q (q (w 0x1c6c58f80430831 0x19c33580b50e22 0xbc01684150a0a 0x44c01640b5929a) (w 0x19ac07c866c817f 0xb7401680bf00ce 0x3e435040cf805e 0x2fc06787110086)) (q (w 0x19bc016802f082a 0x38403d86748087 0x33e42b82f6817f 0x16fc17d89c30cd6) (w 0xbc16e81bb0586 0x35e070826881ab 0x1b2c38a827f0db9 0x882071c023003a))) (q (q (w 0x1b543738b5904d2 0x8c00e80e301aa 0x10e02180b5001e 0x1b6c19e84270fa9) (w 0x90432f40b5803a 0x19ac04286650cda 0x10c03f85050122 0x2d2048c94d005e)) (q (w 0xa3c114866b0226 0x2fc33940b5805e 0x3c0118665016a 0xbc0488043082a) (w 0x10fc17340b5805a 0x19941d7802f063e 0x2441a78043016a 0x26e04d86e0816b))))))) (q (q (q (q (q (q (w 0x26c18981490529 0x1f4404280590cca 0x3c00e8091016a 0xc7c25a40918086) (w 0x10c007875f0e5a 0x1b0400e86e70daa 0x17aa04dc0230122 0x754586802b0f12)) (q (w 0xda419f813f0e22 0x164c042869309e6 0x1cb418f82f704c2 0x1b9c04d8b5900f6) (w 0x7404886d50d82 0xbc20a800f0046 0x6ac1a2402f8086 0x88406b818a8087))) (q (q (w 0x2464de82f480f7 0x81204dc43d062a 0x2d618f876f075a 0x141402c808105e5) (w 0x25a41d940bf803a 0x17f405f86cf00b2 0x6ec13083130f32 0x1b0c36886cb0296)) (q (w 0x3a05fc00f003a 0x212205fc0bf076a 0x356016806715ce 0xebc06a838f0cc9) (w 0x35601780bf0a0a 0xfb432980810d11 0x18a42a285c90292 0xcbc28d81bb04aa)))) (q (q (q (w 0x35436586dd0e0e 0x3c00e8505129a 0x18c00440d5805a 0xb406a834f0056) (w 0x24fa06bc02d00ba 0x104c0338009037a 0xb403180d70fa2 0x1740dd8799017e)) (q (w 0x2d5434040e3805a 0xd9c2a280a113f6 0xe5c1b585db13ae 0x1b6c43481bd06a6) (w 0x1b8400480910fa2 0x10f4031800f0d86 0x1f4400c801d03f2 0x38c01680d501ae))) (q (q (w 0x432072c02f017e 0x176c10e8afd0b3a 0x24443481bd06a6 0x1f4406a80e50cca) (w 0x2fc071843d01ae 0x35e016805d005e 0xb40318023016d 0x35c00e86dd0d96)) (q (w 0xa9205bc0d5001e 0xc72071c13f1426 0x39614787db0146 0x26fc0ea835315f9) (w 0x39410e809b012e 0x38405b841501c6 0x35c36586dd0e2a 0x8c00e80bf01aa))))) (q (q (q (q (w 0xfb204bc02f001e 0x18a41b885450b92 0x214197851b0d02 0x7436186af0db6) (w 0xd3c00785050046 0x2ec0d285ea8137 0x16418d83a305c6 0xc7c007801d1352)) (q (w 0x2d404d8063010a 0x25c03f802f005a 0x1fc01780b5069e 0x19c49e409b812e) (w 0x26c01680630826 0x26e04b807f063e 0x198c482808900e5 0x3c011801d051e))) (q (q (w 0xc7c152817d1152 0x1fc017809b012e 0x32415487da816b 0x22405e807315fa) (w 0xc7c45482a5016a 0x7404b809b00fe 0x19a4007c02f001e 0xb40338351005f)) (q (w 0x1fe033802c80e7 0xb0c33480390041 0x6ec2d982610b9e 0xe0c0408b668043) (w 0x3c18181ed026e 0x840e186648073 0x3c13085930072 0xebc228807f0cd6)))) (q (q (q (w 0x55c08c4097805a 0xe34010839b02ca 0xbc181832b136e 0x19ac1be82610b9e) (w 0x3c04b828f00fe 0x205a04bc02d075e 0x4fc0ea818507fe 0x19bc04b86748137)) (q (w 0xddc44f81e2812f 0xbac36240b58296 0x8643e240b7801e 0x78c06381ab07fa) (w 0xddc3ba832b09aa 0x1fc011802f0606 0x25c05ec3af0296 0x52c26a80ca817f))) (q (q (w 0x16040f240c78606 0x78c06589790862 0x6ac18483030656 0x52c13083770eea) (w 0x2fc271802f0193 0x8c03f866b075e 0x25e3378675012e 0x841c482cf0cc9)) (q (w 0x98401c85930586 0x1cc007866b075e 0x23ec013402180fe 0xa34153803b015e) (w 0x840e3894d00c6 0x3c03f802d00e6 0x8c0644021812e 0xe605e8020804f)))))) (q (q (q (q (q (w 0xe401784e3004d 0x8403f866b075e 0x106a010c66f0cea 0x17f43ae8361024e) (w 0xa5c216830705ca 0x1b9c3258293065e 0x7436186d70dbe 0x9c2013c66b001e)) (q (w 0x10b416684b31696 0x197201cc2970eba 0xedc08480391336 0x7401386650a0a) (w 0xb4033866b001e 0x8201cc0210112 0x224013407381ce 0x1b341e58648804f))) (q (q (w 0x25e00786d50d8a 0x56c326890d0ca1 0x3c0dd85bf04aa 0x22404b86710112) (w 0x19a204bc2971022 0x9a057c8130f92 0xe4039866b012e 0x1012013c6750042)) (q (w 0x183c1ce833307f2 0xeec06040398512 0xcbc01c85930c52 0x141435786ad0876) (w 0x8c00e839d00ce 0xe60108027001e 0x1ce007899b0c99 0x190c217848b0471)))) (q (q (q (w 0x55c0a8815b082e 0x16408483130812 0x2240398279010a 0x743328505075e) (w 0x17d43ae866b0042 0xe41308629052e 0x56c3fb83128073 0x1b7c0448655010a)) (q (w 0xe6010801d0072 0xd32039c0890041 0x56c3bf8389113e 0x1b143648649056e) (w 0x17f4007801d0d86 0x7403a409784c2 0x1934174815c80eb 0x194205ec00f003a))) (q (q (w 0x2f4486868709be 0x19ac04b8075010a 0x1724016807300ce 0x6ec31485450b7e) (w 0x8401382610442 0x9e33a86710072 0x56c1af40398fa2 0x7402c810906e6)) (q (w 0x18a411085450b3a 0x1ce0dd85c904c2 0x192203ac0850041 0x1c92039c15b00e6) (w 0x1cc368870d068e 0xdc02c83130112 0x844a6801d00ea 0x8842a28039004e))))) (q (q (q (q (w 0x6ec2e482610c52 0x1640c74027801e 0x9c04280a5003a 0x8633a8021005a) (w 0xafc10e8b1110d5 0x82c189402784aa 0xa3c07780a0806f 0x237c04c81c7061e)) (q (w 0x8421e80230cc6 0x8400881928073 0x1ce0f5882e8023 0x840b3816d0021) (w 0x173c03b4011805a 0x141403ac261001e 0xb4c52c40778022 0x1994161866705f6))) (q (q (w 0x3c010801d154a 0x105a04bc02d00ce 0x37c1a181950c5a 0x87415f827910d6) (w 0x1c6c38988030e2a 0x25c36586dd0dda 0xb400e80670cd6 0x1d7413086290b26)) (q (w 0x1dc00782970bea 0xfa401340118022 0xcbc2c985cf0c52 0x1ab435b86b10d82) (w 0x3c011801d0d5e 0x19e403180fe804f 0x5141ab82b480ef 0x8741a484b1036e)))) (q (q (q (w 0xac40c484c704aa 0x200c38a80e108ba 0x1b74376871b0e26 0x18a430d801d0d96) (w 0xa5c2fa875d04c2 0x25e00782890c1e 0x26632b81d30d19 0x9c2828077012d)) (q (w 0x1dc01340978022 0x200c0958714804f 0x1b7437687070126 0x164c010801d0d96) (w 0xa5c2fa82610c52 0x4404b8027001e 0xa3c033837c8023 0x18c0798846804f))) (q (q (w 0x3c0168027038e 0x36c32f40118022 0x19bc332824f16ca 0xb40408067154a) (w 0x1ab40d68646804f 0x24e011801d0d5e 0x19c3358b5d0741 0x24e049800f0cd2)) (q (w 0x24c36a81ad0cb9 0x24e0088027075e 0x1b2c36e81ad0ca5 0x4400e80270126) (w 0x2cfc17484948023 0x9e007801d016e 0x1994336806f0cbd 0x24e19e829880df))))))))) (q (q (q (q (q (q (q (w 0x11e204bc0890021 0xb5c19683cd05a2 0x1904335814f098e 0x197c03386710cd2) (w 0xdc0ef81e10cca 0x1d7402c825b0626 0x7413082970c52 0xebc04b8487001e)) (q (w 0x44010802d010a 0x16401a8312806f 0x2141d78097003a 0x4633c8011006e) (w 0x23432883690c85 0x19c201bc2210f76 0x236334864104ce 0x95413c8409021d))) (q (q (w 0x19a43388673011a 0x19ac007866f0cca 0xa5c2d8875d075e 0xb401c850500ce) (w 0x25e0408011010a 0x2de0dd85bf0331 0x2be0dd85bf015d 0x3c04b807f0cd6)) (q (w 0x23204bc0110072 0x2040178641007e 0x19ac00782970b62 0xfc282806c811b) (w 0x243404086410e0e 0x23436e86ed0e26 0x3c00e81bb0b7e 0xe02036c0670cd6)))) (q (q (q (w 0x247c1fc8421074a 0x204062828f08be 0x74033806d087a 0xb40088021010a) (w 0x128a036c097001e 0xbec0b3816d001a 0x8400781ff040e 0x1072046c06d005e)) (q (w 0x205c05183ff1006 0xc4c3ae813f1646 0x2410d8279052e 0x1bb434487130cd6) (w 0x19c36e805d0d96 0xb4031800f003a 0xd62046c08d00da 0x1a64149889d1226))) (q (q (w 0x121c0078023003a 0x19ac1bc802109c6 0x168204bc2970eba 0xa425183b906ca) (w 0x205c0e8889b001a 0xc4c09f8b2312ce 0x7ac05081e9012e 0x141411e80591092)) (q (w 0xc3c010800f003a 0x1fc008806d005a 0x2e2006c02f011a 0x1b0c34086db02d2) (w 0x26c12d402f803a 0x7402c802f0626 0x1fc0dd85c90cd6 0x1b4016805d001a))))) (q (q (q (q (w 0x4401c800d069e 0xdb40da8390801b 0xe601082e309f2 0x23637683290d05) (w 0x75401c8389037e 0x1fc335805904b6 0xb41d7800f003a 0x25e008806d001a)) (q (w 0x3c01c8389016d 0x11b42ff409b853a 0x88c20b861d025a 0x2274370895b0526) (w 0x7436b86df00b6 0x16c411087bb0042 0x19ac00782970eba 0x9e41c4837a80b7))) (q (q (w 0x75432a864d0072 0x164189825b0292 0x141403f866b00b6 0xb4036801d0112) (w 0x440dd85bf012e 0x19aa01cc00f001a 0x9c362402f805e 0x26c0174027801e)) (q (w 0x172401c80670cd6 0x34036801d0376 0x54a006c02d0022 0x3c282828f00ce) (w 0xe6010800d0022 0x54c189845f0221 0x740178059069e 0x6ec2e48021001e)))) (q (q (q (w 0x34016803900ce 0x1f44006c01100da 0x19bc03b802c8023 0x1ca01cc085005f) (w 0x2c8c02e81850b72 0xc4c12d813f03aa 0x844a6801d00b2 0x340168039075e)) (q (w 0x264070803680b7 0x9e04480270cca 0x4401c83af00b6 0xbe006802f129a) (w 0xde008808100e9 0xbc006801d0545 0xe601b802d0042 0xaf202dc00d1299))) (q (q (w 0xdc007805b00de 0x3e1d780390022 0x341518037810a 0x740168021005e) (w 0x25341d78037004e 0x3e006800f0fa2 0xcc402e81eb0309 0x95408f813f03aa)) (q (w 0x25340088019075e 0x164c010802d001a 0x66332800f04c2 0x8c00c807b0cc9) (w 0xebc007800d129a 0x384026400f8022 0x26406181410a8a 0x22412d83130442)))))) (q (q (q (q (q (w 0x25341d780230cca 0x21402c800d0032 0x7f4006c01d001e 0x46284800c801f) (w 0x1c5438983350445 0x760c8800c8033 0x32010c22f0019 0x84c00640238a0e)) (q (w 0xb6535800c804f 0x32017c0eb0019 0x8c4006403780f2 0x136078800c8073) (w 0x3202cc2350019 0x684006405b94ce 0x1be1ad800c80db 0x32039c0b30019))) (q (q (w 0xc4006407582b2 0x1e61d5800c8063 0x32007c00f01d1 0x14c00640018002) (w 0x363ee800c80a7 0xe5203dc32b0119 0x94c165833d0672 0x89203fc2af0592)) (q (w 0x83c2048265014e 0x1bac38887090e16 0x173c110859d0d6a 0x23614b875d04c2) (w 0x1024048847105ed 0x209400a8aac8123 0x4403cc02300f2 0x21c25040978002)))) (q (q (q (w 0x23604686da8133 0x94a04dc1310e51 0x23419e809b0566 0x93410484870132) (w 0x8c13085cf0cd6 0x2434376408d8002 0x16ec04687130e0e 0x4433580970512)) (q (w 0x93a046c02d0002 0x3e204bc815154a 0x1dc38386fb154a 0x2340088001005a) (w 0x2bc000807880ef 0xb4000866b0022 0xde01b884880f3 0x199a046c05d0309))) (q (q (w 0x23604681d504b6 0x5c0068027042a 0x8541254099806e 0x1bc018813f004e) (w 0x18c04c406f802e 0x1dc03c803700de 0xe601c806c80ef 0x98a04cc5710475)) (q (w 0x26e10a8313027e 0x3d2059c03700f1 0x5c01382150132 0x167403b80890cea) (w 0x1e401680230442 0x74446a40998166 0x26603c80b30132 0x854042809b02c5))))) (q (q (q (q (w 0x8c0168017004e 0xe4c03b80110cf2 0x1de03c80990166 0x1dc00e806b0019) (w 0x3604c807900c6 0x76006803100f1 0x9c10a80170119 0x1bc03c8037003a)) (q (w 0x3603c800d006e 0x27c01780ed00b5 0xb4006800100a6 0x14c017803a803b) (w 0xb4006801d0002 0x20dc13586948003 0x76021871c801b 0xbe0c381d90389))) (q (q (w 0x124c16c877703f5 0x844a9813f0152 0x844a9838b008e 0xa5c3d6812c806f) (w 0x11e01089528077 0x79c0a5816105bd 0x8843dd82610b26 0x1dd42fe804280a7)) (q (w 0x25e202dc26106ee 0x3c19a824f0ac6 0x2c04784750a22 0x1ff432b86ff009e) (w 0x52c0d58043044e 0x1eec27183770eea 0x413085fd0442 0x2ec04e844c8017)))) (q (q (q (w 0x41bb81d500ea 0x10e1918170801f 0x9dc05d809d099d 0xa84388406b80ea) (w 0xe2405a406f8e36 0x1c0436c86fb0656 0x5fc1e840778dd2 0x22dc0ea84fd0856)) (q (w 0x73440a81390492 0x9842ce85fd0022 0x19404080010442 0x1e63358023051e) (w 0x186146825f00c1 0xdd4011828f0002 0x4c058407980f2 0x4e011828f00f2))) (q (q (w 0x256c18580cb1695 0xec33785fd048e 0xee09b82ad04c2 0x13e406c84bf004d) (w 0x75427188b70076 0x73411f834d042a 0x1c0088139055a 0x4c00084151072)) (q (w 0xee0328023051e 0x10ac1e881730ce9 0x9842fe825f0236 0xab4011828f0076) (w 0x19d2009c0010026 0x23c41c4866f00f6 0x75402f8121150a 0x8842ce80810492))))))) (q (q (q (q (q (q (w 0x1e61f787148077 0x741aa86ed0d6e 0x19d40a5877506ee 0x440e6803b0cd6) (w 0x9842fe81bb09c6 0xee00080130046 0x12fc04e85e309f1 0x246c003807b80da)) (q (w 0x36410a81d5004e 0x73407e823f0246 0xec15680130022 0x1ec01340078002) (w 0x48c06c821503aa 0x440e680fd047e 0xec1568007000a 0x19d2002c0010026))) (q (q (w 0x6c0e080410016 0xfc5a5804e800f 0x4bc0d58103048e 0x7dc11f8237063a) (w 0x28c00382ad026e 0x4403981cd051a 0x105427180090046 0x17f42ce81bb0f32)) (q (w 0x19c11087bb04c2 0x1740318001000a 0x2741b64007800a 0x7540188075089a) (w 0x1c5a005c0810492 0x7dc03b800f07ce 0x440e6800b026e 0x6ec3cc85b300ce)))) (q (q (q (w 0x1400382210b3a 0x1600280630002 0x204011805b0ff9 0x19d40a58313082a) (w 0x6a402d8714800f 0x52c00380230022 0x138c00086750cce 0xf433a4007882a)) (q (w 0x3e006831c8017 0x2862005c0810015 0x4e013806d097e 0x75400980d9001d) (w 0xab411f8123042a 0x199c00884110016 0x6ec11087990b3a 0x84400380050002))) (q (q (w 0xb6413e8052801f 0x6a434a86b70e2a 0x8c008801d0016 0x1dd40a583770356) (w 0x9842ce85fd0cce 0x402f866b0442 0x19d4025800709c6 0x444124007801e)) (q (w 0xe00180150046 0x9a002c005000e 0x28c0e8812901b2 0xddc10a81d500ea) (w 0x8843dd80010eea 0x1600286670cea 0x4333833b0ce9 0x2e0528007800a))))) (q (q (q (q (w 0x1bdc37581250dd1 0x19bc1288415018e 0x1c002800100ce 0x2e33a80110016) (w 0x1e1437c808100d1 0xbec20a82f7019e 0xb0c12783e104a2 0x1e640338aa508a6)) (q (w 0x4400281bb0b7e 0x1c02005c0070016 0x1c5c396870d024a 0x14008800b00ce) (w 0x160038063000e 0x19ca003c3a70001 0x19a4338866d09ce 0x9a005c28b0be2))) (q (q (w 0x4840a381f50362 0xbec478856d01a2 0xd0412782db0712 0xfc155866c801f) (w 0x2d4404088d9060a 0x6ec2d9816f149a 0x8c00580d9001e 0x8c14780070cde)) (q (w 0x84400880050002 0x1adc03c87128017 0x1c057400f8dda 0x44011828f0027) (w 0x14005805f0cd6 0x197c12c86668017 0x1e6402884a10102 0x44110859d0376)))) (q (q (q (w 0x20409a40158016 0x1adc43a820f0ca6 0x400a871b0dba 0x2e00582210b3a) (w 0x563358aa50209 0x4414780130009 0x2c01180650cd6 0x40088065002a)) (q (w 0x20404b400b8016 0x76033800a8037 0x205425180550db9 0x16408a811d04b6) (w 0x2840268027042a 0x7a40f780311092 0x40a9806b03aa 0x2c0118011051e))) (q (q (w 0x128201dc01d000a 0x16fc55284530036 0x7401d81bb0f32 0x2e00580630022) (w 0x28401281b900f9 0x17740ba80d30086 0xac01983df04e6 0x8b41c2805f0012)) (q (w 0x20419181cb0502 0x76000828f02d6 0x170405083150049 0x12fc2248027009a) (w 0x75410a84f909fa 0x1140a484a50626 0x5ac13a822d0012 0x9602f8001051e)))))) (q (q (q (q (q (w 0xe1c1cc878b1075 0x1400e8667004a 0x7e005801f0046 0x7c02880ad0ccd) (w 0x8c0028001003a 0xdfc1d6401d8016 0x87c17d893d04da 0x6ec3cc828f000e)) (q (w 0x8c0088005003a 0x97403740078016 0x440038aa500a2 0xc00e81bb0f32) (w 0x75c26740038016 0x1f6c4bd843d039e 0x5545a28312800f 0xb0c46c830d0292))) (q (q (w 0x114c037801b049e 0x16fc3cc859d10da 0x6e55281bb0442 0x9c05080590129) (w 0xa40f481ef0646 0x1f2c422806b127e 0x212400d8031000e 0xa3c002800100ce)) (q (w 0xc00580230022 0xe2001c00300c6 0xbba002c017013e 0x1bb43298a15007e) (w 0x16cc3cc80870942 0x4e413a80110376 0x19cc000828f002e 0xa003c0030046)))) (q (q (q (w 0x50c376400b810e 0x205416d800d0e2e 0x8843dd81bb0f32 0x2c0088083026e) (w 0xc00b80070002 0x3f409f80468017 0x5c06c804d0142 0x198c12781168037)) (q (w 0x9c47881830712 0x2840f880210242 0x20c40a801b000a 0xd040f980110012) (w 0x1c00b800b010e 0x372002c0010006 0x139c053819f04f6 0x200c38d82d9005e))) (q (q (w 0x1adc38386950e26 0x1400884a10dda 0x15f42f385f1010e 0x884144828b0f32) (w 0x400b80070376 0x17c00180230ce6 0xa3c030800e800b 0xc00b80150cd6)) (q (w 0xd52003c0010022 0x4400a80070026 0xa3c002866b0376 0xc00b80010046) (w 0x24c383400580ca 0xdbc00886ed102a 0x21c01180830ce6 0x1600180050cd6))))) (q (q (q (q (w 0xb6c1c4819d0eb5 0x15f40dd8799029a 0x1e14485e70442 0x36401b821500d9) (w 0x6438987171106 0x20541308629000e 0x6ec3cc8057001a 0x1972003c0170ce6)) (q (w 0x5ec33a82830092 0x28440384009829a 0x205400680070012 0xa242f381bb0f32) (w 0x5ac00880170ce6 0x8c00b8001051e 0x140328083010e 0xbec04840078006))) (q (q (w 0x179c12782db02f6 0x2054003866f0512 0x8c00886730106 0x1e02f8003000a) (w 0x2932004c0170b09 0x1fc336400b8106 0x33417d838d05ea 0x9842e780ab049e)) (q (w 0x44337800b0cd6 0x1400380090046 0xd412240038006 0x22433380850cbe) (w 0xa000c0010006 0x1680010116 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u77 := (R u80 (R u79 (R u75 Z751 75) 79) 80)
  have u71 := (R u80 (R u79 (R u75 Z755 75) 79) 80)
  have u111 := (R u80 (R u79 (R u75 Z757 75) 79) 80)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1458,(R u80 Z2476 80),Z3828⟩,⟨(R u80 (R u79 Z805 79) 80),Z1777,(R (R Z2801 u114 114) u126 126),Z3946⟩,⟨(R u18 Z1077 18),Z2017,(R u127 (R u125 Z3162 125) 127),Z4120⟩,⟨Z1234,(R u75 Z2200 75),Z3587,Z1234⟩⟩,⟨⟨(R u1 Z207 1),(R u62 Z1509 62),Z2630,Z3863⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z4025⟩,⟨Z1126,Z2046,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4155⟩,⟨(R Z1285 u81 81),Z2261,Z3632,(R Z1285 u81 81)⟩⟩,⟨⟨Z353,(R Z1551 u126 126),Z2680,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u18 Z972 18),Z1893,(R u125 Z2956 125),Z4048⟩,⟨Z1184,Z2083,Z3335,Z1184⟩,⟨Z1341,(R u62 Z2335 62),Z3726,Z1341⟩⟩,⟨⟨(R u75 Z554 75),(R Z1632 u16 16),(R u125 Z2735 125),(R (R Z3922 u12 12) u76 76)⟩,⟨Z1038,(R u98 Z1948 98),(R (R Z3017 u114 114) u126 126),Z4074⟩,⟨Z1212,(R u98 Z2148 98),Z3524,Z1212⟩,⟨Z1412,(R Z2379 u126 126),Z3774,Z1412⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1473 u61 61),Z2499,Z3832⟩,⟨(R u80 (R u79 Z812 79) 80),Z1790,Z2871,Z3952⟩,⟨(R u18 Z1089 18),Z2025,(R u127 (R u125 Z3166 125) 127),Z4127⟩,⟨Z1242,Z2223,Z3595,Z1242⟩⟩,⟨⟨(R u65 Z239 65),(R u62 Z1516 62),(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨Z935,(R u98 Z1837 98),Z2912,Z4031⟩,⟨(R Z1151 u55 55),Z2054,(R u63 (R u62 Z3268 62) 63),Z4160⟩,⟨(R u18 Z1290 18),Z2276,Z3644,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z402 u71 71),(R u63 Z1562 63),Z2691,Z3902⟩,⟨(R u82 Z997 82),(R Z1903 u97 97),Z2968,Z4055⟩,⟨Z1190,Z2096,Z3445,Z1190⟩,⟨(R (R Z1366 u11 11) u59 59),(R u62 Z2345 62),Z3739,(R (R Z1366 u11 11) u59 59)⟩⟩,⟨⟨(R u75 Z558 75),(R (R Z1654 u95 95) u128 128),(R u125 Z2746 125),(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z1048 u17 17),(R Z1979 u55 55),Z3091,Z4103⟩,⟨Z1216,(R u98 Z2157 98),Z3538,Z1216⟩,⟨Z1424,(R u63 Z2390 63),Z3789,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u125 Z1491 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3839⟩,⟨(R u80 Z819 80),(R Z1796 u97 97),(R Z2880 u55 55),Z3958⟩,⟨(R u82 Z1107 82),Z2031,(R u62 Z3197 62),Z4131⟩,⟨Z1262,Z2235,Z3613,Z1262⟩⟩,⟨⟨Z276,Z1528,Z2654,Z3879⟩,⟨Z950,Z1855,(R (R Z2933 u59 59) u61 61),Z4038⟩,⟨(R Z1155 u55 55),Z2063,(R u63 Z3272 63),(R Z1155 u55 55)⟩,⟨(R u82 Z1316 82),(R Z2302 u61 61),Z3684,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1574 u15 15),Z2700,Z3908⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),(R u62 Z2978 62),Z4061⟩,⟨Z1197,(R Z2115 u97 97),Z3489,Z1197⟩,⟨(R u75 Z1381 75),Z2357,Z3759,(R u75 Z1381 75)⟩⟩,⟨⟨Z637,(R u98 Z1739 98),Z2756,(R (R Z3934 u12 12) u76 76)⟩,⟨Z1057,Z1985,(R Z3096 u59 59),Z4109⟩,⟨Z1224,(R u98 Z2163 98),Z3553,Z1224⟩,⟨Z1433,Z2435,Z3803,Z1433⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z1502,(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1810 34),Z2897,Z4019⟩,⟨(R u82 Z1115 82),Z2042,(R u62 (R Z3201 u61 61) 62),Z4138⟩,⟨Z1273,Z2252,Z3617,Z1273⟩⟩,⟨⟨Z304,Z1540,Z2665,Z3883⟩,⟨Z962,Z1881,(R u125 Z2943 125),Z4044⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2070,Z3321,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u82 Z1328 82),(R (R Z2324 u77 77) u111 111),Z3718,(R u82 Z1328 82)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z1628,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z1023,(R u98 Z1936 98),Z3001,Z4068⟩,⟨Z1201,(R u34 Z2128 34),Z3498,Z1201⟩,⟨Z1398,Z2368,Z3763,Z1398⟩⟩,⟨⟨Z681,Z1763,(R Z2776 u50 50),(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z1071 u81 81),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3120 u123 123) u128 128),Z4114⟩,⟨Z1229,(R (R Z2193 u11 11) u59 59),Z3575,Z1229⟩,⟨(R Z1444 u76 76),(R Z2459 u16 16),Z3813,(R Z1444 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1469 u61 61),(R u80 Z2479 80),Z3829⟩,⟨(R u80 (R u79 Z806 79) 80),Z1778,(R (R Z2804 u114 114) u126 126),Z3949⟩,⟨(R u18 Z1081 18),Z2019,(R u127 (R u125 Z3163 125) 127),Z4121⟩,⟨Z1235,(R u75 Z2205 75),Z3589,Z1235⟩⟩,⟨⟨(R u1 Z211 1),(R u62 Z1510 62),(R (R Z2641 u119 119) u123 123),Z3864⟩,⟨Z917,(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),Z4028⟩,⟨Z1129,Z2047,(R u63 (R u62 Z3265 62) 63),Z4156⟩,⟨(R Z1286 u81 81),Z2266,Z3633,(R Z1286 u81 81)⟩⟩,⟨⟨Z363,(R Z1552 u126 126),Z2681,Z3896⟩,⟨(R u18 Z981 18),Z1894,(R Z2962 u123 123),Z4050⟩,⟨Z1185,(R Z2086 u33 33),Z3337,Z1185⟩,⟨Z1342,(R u62 Z2339 62),Z3733,Z1342⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),(R u80 Z1644 80),Z2736,(R (R Z3923 u12 12) u76 76)⟩,⟨Z1039,(R u98 Z1949 98),Z3071,Z4075⟩,⟨Z1213,(R u98 Z2151 98),Z3525,Z1213⟩,⟨(R Z1415 u12 12),(R Z2380 u126 126),Z3784,(R Z1415 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1478,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3833⟩,⟨(R u80 (R u79 Z813 79) 80),Z1791,Z2872,Z3955⟩,⟨(R u18 Z1094 18),Z2027,(R (R u125 Z3175 125) u126 126),Z4128⟩,⟨Z1248,Z2224,Z3596,Z1248⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),(R u62 Z1519 62),Z2647,Z3874⟩,⟨Z936,(R u98 Z1839 98),Z2920,Z4032⟩,⟨(R Z1152 u55 55),Z2056,(R u63 Z3269 63),Z4162⟩,⟨(R u18 Z1299 18),(R Z2297 u61 61),Z3661,(R u18 Z1299 18)⟩⟩,⟨⟨Z406,(R u63 Z1566 63),(R Z2696 u114 114),Z3903⟩,⟨(R u82 Z998 82),Z1905,Z2969,Z4056⟩,⟨Z1191,Z2102,Z3456,Z1191⟩,⟨(R (R Z1367 u11 11) u59 59),(R u62 Z2348 62),Z3741,(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨(R (R u75 Z562 75) u76 76),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2749 u119 119),(R (R Z3929 u12 12) u76 76)⟩,⟨Z1051,(R Z1982 u55 55),(R Z3092 u59 59),Z4104⟩,⟨Z1217,(R u98 Z2158 98),Z3540,Z1217⟩,⟨Z1425,(R u63 Z2394 63),Z3792,Z1425⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z1494 u77 77) u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3840⟩,⟨(R u80 Z823 80),Z1799,(R Z2881 u55 55),Z3959⟩,⟨(R u82 Z1109 82),Z2039,(R u62 (R Z3198 u61 61) 62),Z4135⟩,⟨Z1264,Z2240,Z3614,Z1264⟩⟩,⟨⟨Z277,Z1532,Z2655,Z3880⟩,⟨Z952,Z1866,(R (R Z2934 u59 59) u61 61),Z4039⟩,⟨Z1156,Z2064,(R u63 Z3273 63),Z1156⟩,⟨(R u82 Z1319 82),(R u125 Z2308 125),Z3686,(R u82 Z1319 82)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1606,Z2706,Z3909⟩,⟨(R u82 Z1010 82),(R u34 Z1918 34),(R Z2989 u50 50),Z4062⟩,⟨Z1198,(R Z2116 u97 97),Z3491,Z1198⟩,⟨(R (R Z1389 u95 95) u123 123),Z2359,Z3760,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z638,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2762 62),(R (R Z3935 u12 12) u76 76)⟩,⟨Z1063,(R (R Z2005 u111 111) u119 119),Z3111,Z4110⟩,⟨Z1226,Z2166,Z3560,Z1226⟩,⟨Z1438,Z2446,Z3805,Z1438⟩⟩⟩,⟨⟨⟨Z194,Z1503,(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2898,Z4022⟩,⟨(R u82 Z1119 82),Z2043,(R u63 Z3235 63),Z4139⟩,⟨Z1274,Z2254,Z3618,Z1274⟩⟩,⟨⟨Z306,(R Z1548 u126 126),(R Z2671 u50 50),Z3884⟩,⟨(R Z964 u81 81),Z1882,(R u125 Z2944 125),Z4045⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2074,Z3325,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u82 Z1329 82),Z2329,Z3719,(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z1629 u16 16),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨Z1025,(R u98 Z1937 98),Z3007,Z4069⟩,⟨Z1202,(R u34 Z2132 34),Z3505,Z1202⟩,⟨Z1399,Z2370,Z3764,Z1399⟩⟩,⟨⟨(R Z694 u16 16),Z1765,Z2782,Z3943⟩,⟨(R Z1072 u81 81),Z2011,(R Z3121 u123 123),Z4115⟩,⟨Z1231,(R (R Z2195 u11 11) u59 59),Z3577,Z1231⟩,⟨(R Z1445 u76 76),(R Z2460 u16 16),Z3816,(R Z1445 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1470 u61 61),(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨(R u80 (R u79 Z807 79) 80),Z1780,(R (R Z2805 u114 114) u126 126),Z3950⟩,⟨(R u18 Z1083 18),Z2020,(R u127 (R u125 Z3164 125) 127),Z4122⟩,⟨Z1236,(R u75 Z2211 75),Z3591,Z1236⟩⟩,⟨⟨(R u65 Z226 65),(R u62 Z1513 62),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨Z924,(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),Z4029⟩,⟨Z1130,Z2051,(R u63 (R u62 Z3266 62) 63),Z4158⟩,⟨(R Z1287 u81 81),(R Z2271 u76 76),Z3639,(R Z1287 u81 81)⟩⟩,⟨⟨Z395,(R u63 Z1557 63),Z2682,Z3900⟩,⟨(R u18 Z983 18),(R Z1899 u97 97),Z2965,Z4053⟩,⟨Z1187,Z2091,Z3339,Z1187⟩,⟨(R Z1363 u59 59),(R u62 Z2341 62),Z3735,(R Z1363 u59 59)⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R u80 Z1646 80),(R u125 Z2743 125),(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z1044 u17 17),(R u98 Z1950 98),Z3085,Z4076⟩,⟨Z1214,(R u98 Z2152 98),Z3528,Z1214⟩,⟨(R Z1418 u12 12),(R u63 Z2385 63),Z3786,(R Z1418 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u125 Z1480 125),Z2525,Z3835⟩,⟨(R u80 Z817 80),(R Z1794 u97 97),Z2875,Z3956⟩,⟨Z1100,Z2029,(R u62 Z3192 62),Z4129⟩,⟨(R Z1256 u17 17),Z2228,Z3606,(R Z1256 u17 17)⟩⟩,⟨⟨Z247,(R u62 Z1520 62),Z2652,Z3875⟩,⟨(R Z941 u17 17),(R u98 Z1841 98),Z2921,Z4034⟩,⟨(R Z1153 u55 55),Z2059,(R u63 Z3270 63),Z4163⟩,⟨(R u18 Z1302 18),(R Z2299 u61 61),Z3680,(R u18 Z1302 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u63 Z1568 63),(R Z2697 u114 114),Z3906⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R u62 Z2972 62),Z4059⟩,⟨Z1192,(R Z2112 u97 97),Z3458,Z1192⟩,⟨(R u75 Z1370 75),(R u62 Z2349 62),Z3756,(R u75 Z1370 75)⟩⟩,⟨⟨Z625,(R u98 Z1735 98),Z2753,(R (R Z3930 u12 12) u76 76)⟩,⟨Z1052,(R Z1983 u55 55),(R Z3093 u59 59),Z4105⟩,⟨Z1218,(R u98 Z2160 98),Z3542,Z1218⟩,⟨Z1427,(R u63 Z2396 63),Z3800,Z1427⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1500,Z2594,Z3848⟩,⟨(R u80 (R Z829 u76 76) 80),(R u34 Z1800 34),(R Z2883 u55 55),Z4017⟩,⟨(R u82 Z1113 82),Z2040,(R u62 (R Z3199 u61 61) 62),Z4136⟩,⟨Z1265,(R Z2247 u12 12),Z3615,Z1265⟩⟩,⟨⟨Z281,Z1534,Z2656,Z3881⟩,⟨Z960,(R Z1877 u33 33),(R (R Z2935 u59 59) u61 61),Z4040⟩,⟨(R (R Z1176 u71 71) u95 95),Z2065,(R u63 Z3274 63),(R (R Z1176 u71 71) u95 95)⟩,⟨(R u82 Z1323 82),(R u125 Z2310 125),Z3697,(R u82 Z1323 82)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1607,Z2710,Z3912⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),Z2994,Z4063⟩,⟨Z1199,Z2117,Z3495,Z1199⟩,⟨Z1394,Z2362,Z3761,Z1394⟩⟩,⟨⟨(R Z639 u15 15),Z1746,(R u62 Z2767 62),(R (R Z3936 u12 12) u76 76)⟩,⟨Z1064,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4111⟩,⟨Z1227,Z2170,Z3572,Z1227⟩,⟨(R Z1441 u76 76),Z2456,Z3806,(R Z1441 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u62 Z1504 62),(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2904,Z4023⟩,⟨(R u82 Z1120 82),Z2044,(R u63 Z3236 63),Z4153⟩,⟨Z1277,Z2255,Z3619,Z1277⟩⟩,⟨⟨Z307,(R Z1549 u126 126),Z2678,Z3885⟩,⟨(R Z966 u81 81),Z1887,(R u125 Z2945 125),Z4046⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2076,Z3328,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u82 Z1332 82),(R u62 Z2332 62),Z3721,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R Z1630 u16 16),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨Z1027,(R u98 Z1942 98),(R (R Z3012 u114 114) u126 126),Z4070⟩,⟨Z1210,(R u34 Z2134 34),Z3517,Z1210⟩,⟨Z1401,(R Z2376 u126 126),Z3765,Z1401⟩⟩,⟨⟨(R Z695 u16 16),Z1766,Z2795,Z3944⟩,⟨(R Z1074 u81 81),Z2013,(R (R Z3122 u123 123) u128 128),Z4118⟩,⟨Z1232,(R (R Z2196 u11 11) u59 59),Z3579,Z1232⟩,⟨Z1447,(R Z2461 u16 16),Z3826,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1471 u61 61),Z2488,Z3831⟩,⟨(R u80 (R u79 Z811 79) 80),Z1789,Z2859,Z3951⟩,⟨(R u18 Z1088 18),Z2021,(R u127 (R u125 Z3165 125) 127),Z4124⟩,⟨Z1239,(R (R Z2217 u111 111) u123 123),Z3594,Z1239⟩⟩,⟨⟨(R u65 Z227 65),(R u62 Z1515 62),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z926,(R u98 Z1836 98),(R Z2911 u128 128),Z4030⟩,⟨Z1135,Z2053,(R u63 (R u62 Z3267 62) 63),Z4159⟩,⟨Z1288,(R Z2273 u76 76),Z3641,Z1288⟩⟩,⟨⟨(R u80 Z399 80),(R u63 Z1560 63),Z2690,Z3901⟩,⟨(R u18 Z985 18),(R Z1901 u97 97),(R u62 Z2966 62),Z4054⟩,⟨Z1188,Z2093,Z3341,Z1188⟩,⟨(R (R Z1364 u11 11) u59 59),(R u62 Z2343 62),Z3738,(R (R Z1364 u11 11) u59 59)⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R u80 Z1649 80),(R u125 Z2744 125),(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z1046 u17 17),Z1958,Z3087,Z4077⟩,⟨Z1215,(R u98 Z2154 98),Z3536,Z1215⟩,⟨Z1421,(R u63 Z2388 63),Z3787,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u125 Z1482 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨(R u80 Z818 80),(R Z1795 u97 97),Z2878,Z3957⟩,⟨(R u82 Z1103 82),Z2030,(R u62 Z3194 62),Z4130⟩,⟨(R Z1259 u17 17),Z2229,Z3611,(R Z1259 u17 17)⟩⟩,⟨⟨Z261,Z1527,Z2653,Z3876⟩,⟨Z948,Z1852,Z2922,Z4035⟩,⟨(R Z1154 u55 55),Z2060,(R u63 Z3271 63),Z4165⟩,⟨(R u18 Z1303 18),(R Z2300 u61 61),Z3683,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1571 63),(R Z2699 u114 114),Z3907⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),(R u62 Z2977 62),Z4060⟩,⟨Z1196,(R Z2114 u97 97),Z3488,Z1196⟩,⟨(R u75 Z1375 75),Z2356,Z3758,(R u75 Z1375 75)⟩⟩,⟨⟨Z628,(R u98 Z1736 98),(R u62 Z2755 62),(R (R Z3931 u12 12) u76 76)⟩,⟨Z1053,(R Z1984 u55 55),(R Z3094 u59 59),Z4108⟩,⟨Z1223,(R u98 Z2161 98),Z3543,Z1223⟩,⟨Z1429,(R u63 Z2399 63),Z3801,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1501,(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨(R u18 Z891 18),(R u34 Z1801 34),(R Z2884 u55 55),Z4018⟩,⟨(R u82 Z1114 82),Z2041,(R u62 (R Z3200 u61 61) 62),Z4137⟩,⟨Z1267,Z2250,Z3616,Z1267⟩⟩,⟨⟨(R Z299 u66 66),Z1538,Z2664,Z3882⟩,⟨Z961,Z1880,(R (R Z2938 u59 59) u61 61),Z4041⟩,⟨(R (R Z1177 u95 95) u119 119),Z2067,Z3317,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u82 Z1325 82),(R u125 Z2319 125),Z3716,(R u82 Z1325 82)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1617,(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),Z2995,Z4067⟩,⟨Z1200,(R u34 Z2122 34),Z3496,Z1200⟩,⟨Z1395,Z2364,Z3762,Z1395⟩⟩,⟨⟨Z671,Z1754,(R u62 Z2768 62),(R (R Z3937 u12 12) u76 76)⟩,⟨Z1065,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4112⟩,⟨Z1228,(R Z2191 u59 59),Z3574,Z1228⟩,⟨(R Z1443 u76 76),(R Z2458 u16 16),Z3808,(R Z1443 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u62 Z1507 62),Z2624,Z3861⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z4024⟩,⟨(R u82 Z1121 82),Z2045,(R u63 Z3246 63),Z4154⟩,⟨(R Z1282 u81 81),Z2257,Z3620,(R Z1282 u81 81)⟩⟩,⟨⟨Z310,(R Z1550 u126 126),Z2679,Z3886⟩,⟨(R Z967 u81 81),Z1892,Z2946,Z4047⟩,⟨Z1182,Z2077,Z3333,Z1182⟩,⟨Z1337,Z2333,Z3722,Z1337⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z1631 u16 16),(R u125 Z2731 125),(R (R Z3918 u12 12) u76 76)⟩,⟨Z1032,(R u98 Z1943 98),(R (R Z3016 u114 114) u126 126),Z4073⟩,⟨Z1211,(R u98 Z2145 98),Z3521,Z1211⟩,⟨Z1407,(R Z2378 u126 126),Z3773,Z1407⟩⟩,⟨⟨(R Z722 u77 77),(R Z1768 u33 33),(R (R Z2800 u114 114) u126 126),Z3945⟩,⟨Z1076,Z2016,(R u127 (R u125 Z3161 125) 127),Z4119⟩,⟨Z1233,Z2198,Z3582,Z1233⟩,⟨Z1455,(R u80 Z2474 80),Z3827,Z1455⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603749406) (lf 155655) (lf 155655)) (lf 1368103) (lf 981897982156300426) (lf 134156727763122)) (node (node (lf 5301739535) (lf 16107044931) (lf 5301739535) (lf 5301739535)) (lf 1450033) (lf 16443416787) (lf 3244301)) (node (lf 47830836371463) (lf 991287) (lf 16980353229) (lf 3277139)) (node (lf 86322065875085) (lf 581699) (lf 132506789159081) (lf 3359103))) (node (node (node (lf 9597689991) (lf 13825064995) (lf 9597689991) (lf 9597689991)) (lf 401449) (lf 15906480269) (lf 134706483601589)) (node (node (lf 927820697673220230) (lf 15369683030) (lf 927820697673220230) (lf 927820697673220230)) (lf 32439284441139) (lf 1761493) (lf 3227941)) (node (lf 1677910037) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 10551960966121102950414) (lf 56630151028807) (lf 129758144315562) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 16241680498) (lf 1138699) (lf 1138699)) (lf 58827831861259) (lf 7583948817) (lf 14020102025498824900668)) (node (node (lf 3422740499) (lf 15436914790) (lf 3422740499) (lf 3422740499)) (lf 133602945163411) (lf 1117010369560772760) (lf 3162419)) (node (lf 50029859659787) (lf 8389107771) (lf 1892455) (lf 3539307)) (node (lf 10625473221738958618640) (lf 1035945575865450695) (lf 139104127639757) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 136351656640566) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 120410819158163) (lf 8658034801)) (node (node (lf 10182981059645284720658) (lf 131957099724906) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1098981675319574676) (lf 68725718605901) (lf 3473729)) (node (lf 120409073901723) (lf 139100905906333) (lf 66528037642343) (lf 3539315)) (node (lf 1368227) (lf 50033081278475) (lf 16175169712) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 10604027934) (lf 1335431) (lf 1335431)) (lf 6912663591) (lf 630859) (lf 66528306159701)) (node (node (lf 2080497671) (lf 117661569302606) (lf 2080497671) (lf 2080497671)) (lf 925745) (lf 16443482325) (lf 3244315)) (node (lf 87421443301523) (lf 991285) (lf 139103053652125) (lf 3408215)) (node (lf 8117414157133615939732) (lf 827469) (lf 1925227) (lf 3473791))) (node (node (node (lf 13355835527) (lf 14630469667) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 5302181903) (lf 9298276040563618513076)) (node (node (lf 26939175854093) (lf 133055269191766) (lf 26939175854093) (lf 26939175854093)) (lf 32439284424723) (lf 2040023) (lf 3162407)) (node (lf 1269787) (lf 12685107355) (lf 1053968771944571042) (lf 3359079)) (node (lf 10671546511) (lf 56630687883271) (lf 68727060930667) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 16912769148) (lf 5033287691) (lf 5033287691)) (lf 129205167022219) (lf 63227757764691) (lf 139104664527037)) (node (node (lf 5570453523) (lf 16108003440) (lf 5570453523) (lf 5570453523)) (lf 8929043885775664726162) (lf 12765570287955625000986) (lf 3522871)) (node (lf 85232590957988797898440714) (lf 68723570860077) (lf 1612345848116297798) (lf 3342701)) (node (lf 10805829785) (lf 598087) (lf 139104396091565) (lf 15369175064))) (node (node (node (lf 86321394720907) (lf 119859250413626) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 133605092909203) (lf 3187075)) (node (node (lf 954862087519273109) (lf 133057014022256) (lf 954862087519273109) (lf 954862087519273109)) (lf 3691307031) (lf 12839492372788570325020) (lf 3195205)) (node (lf 8043618172539944263826) (lf 1135011022429847708) (lf 66527500754985) (lf 3252619)) (node (lf 368681) (lf 99740291179273090748661770) (lf 64329148555315) (lf 10469810204)))) (node (node (node (node (lf 89070240874630) (lf 131951999451166) (lf 89070240874630) (lf 89070240874630)) (lf 127004935774343) (lf 893005) (lf 68727597867061)) (node (node (lf 81605370651179753903570950) (lf 126457662455886) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3288670225) (lf 1540282755446358086) (lf 3408159)) (node (lf 118209782161559) (lf 11511308763640348606488) (lf 6376087583) (lf 3539287)) (node (lf 1302559) (lf 1745097) (lf 1630362445917274154) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 1876131) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749897) (lf 13893189830) (lf 2039929)) (node (node (lf 97317584773261) (lf 15369715802) (lf 97317584773261) (lf 97317584773261)) (lf 92484965266054652776169490) (lf 16711868569) (lf 3244331)) (node (lf 50029859676187) (lf 12550824091) (lf 827491) (lf 3506535)) (node (lf 18144022470673) (lf 113812943986823) (lf 68727060930637) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 117659958689846) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 50033618214931) (lf 139104597278908)) (node (node (lf 10403111059) (lf 16644874360) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 120410684874907) (lf 3473723)) (node (lf 120407060603027) (lf 8389107741) (lf 128108608643271) (lf 3457393)) (node (lf 10805813393) (lf 15638012103) (lf 9298226494919463764140) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 128655343566906) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288686631) (lf 1089988771796639890) (lf 3293443)) (node (node (lf 17044108140551) (lf 138554706460786) (lf 17044108140551) (lf 17044108140551)) (lf 12282388631) (lf 14832853149) (lf 3211591)) (node (lf 1286173) (lf 1499295) (lf 108807751488355205353373736) (lf 3473785)) (node (lf 1482915) (lf 113813212455051) (lf 1666395641519816754) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 15906480331) (lf 136905641320661)) (node (node (lf 113810124972175) (lf 136353267253326) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 14430134471) (lf 3522847)) (node (lf 118209782145159) (lf 33539064422427) (lf 1810593) (lf 3473755)) (node (lf 17044242358287) (lf 1876181) (lf 129207851638955) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 15704809578) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 13893157006) (lf 16712106216)) (node (node (lf 792721505079378056) (lf 133055537627226) (lf 792721505079378056) (lf 792721505079378056)) (lf 133602945179827) (lf 2040009) (lf 3440943)) (node (lf 50031738724379) (lf 1548349) (lf 1876195) (lf 3359083)) (node (lf 2214846481) (lf 127008023109831) (lf 110016824881924623227781164) (lf 10939990040))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 120410953392339) (lf 25636634718)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 120960977551514) (lf 3350935)) (node (lf 102815008776339) (lf 103916399599773) (lf 127558852821158) (lf 3391859)) (node (lf 319523) (lf 15638012041) (lf 8657969261) (lf 10469269532))) (node (node (node (lf 17043571204103) (lf 138550948364346) (lf 17043571204103) (lf 17043571204103)) (lf 166029477363750) (lf 7852433491) (lf 3482023)) (node (lf 30238650327059) (lf 450613) (lf 121510733389981) (lf 3457359)) (node (lf 85837127663781805736280084) (lf 8657543217) (lf 136904835915977) (lf 3391869)) (node (lf 1482925) (lf 129207314800843) (lf 134706483716275) (lf 10603487262))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113260301500446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3691323431) (lf 1053955576194228362) (lf 133605831098546)) (node (node (lf 2080497675) (lf 16241279043) (lf 2080497675) (lf 2080497675)) (lf 401453) (lf 14295916693) (lf 3211535)) (node (lf 47832447049751) (lf 8120623145) (lf 14832738461) (lf 3293523)) (node (lf 103914654638221) (lf 614467) (lf 8855486620552901755048) (lf 3383707))) (node (node (node (lf 13355786375) (lf 13825761358) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 1062970472097464460) (lf 139104933028053)) (node (node (lf 927828394321764490) (lf 126458199326806) (lf 927828394321764490) (lf 927828394321764490)) (lf 63225610018867) (lf 16711868629) (lf 3260709)) (node (lf 10268876937) (lf 1414162721943142426) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 10551960965571011592206) (lf 56630687899719) (lf 1062978719843958954) (lf 9664503824))) (node (node (node (lf 1006739467) (lf 16643981347) (lf 1006739467) (lf 1006739467)) (lf 90068884532266470469812234) (lf 1513252360850833424) (lf 14020102025498824769596)) (node (node (lf 5570224147) (lf 15704342629) (lf 5570224147) (lf 5570224147)) (lf 133603213598867) (lf 1794139) (lf 3277107)) (node (lf 50031738740763) (lf 33539064504349) (lf 57731273482279) (lf 3178861)) (node (lf 88521357631641) (lf 963883583378350214) (lf 139104127639725) (lf 117657945423896))) (node (node (node (lf 15944059559947) (lf 138550679928886) (lf 15944059559947) (lf 15944059559947)) (lf 15906218155) (lf 133604958691475) (lf 1056889)) (node (node (lf 86321931657363) (lf 133056611369066) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 68725718605853) (lf 3522881)) (node (lf 120409073868947) (lf 851282596235411612) (lf 62129454243913) (lf 3277173)) (node (lf 1400995) (lf 58829174300683) (lf 16175136944) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 15369224222) (lf 1204363) (lf 1204363)) (lf 6912532487) (lf 6241755211) (lf 66528306159669)) (node (node (lf 43432789794823) (lf 119860592590926) (lf 43432789794823) (lf 43432789794823)) (lf 7583703057) (lf 16443416725) (lf 3375389)) (node (lf 100615582834835) (lf 335897) (lf 9298154428528259072156) (lf 3424599)) (node (lf 8117414157133615939724) (lf 827477) (lf 59930564976683) (lf 3506559))) (node (node (node (lf 11208417415) (lf 14631067738) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 43435743043599) (lf 9150688575524852891828)) (node (node (lf 3288473615) (lf 136353804124246) (lf 3288473615) (lf 3288473615)) (lf 63225878470707) (lf 1761433) (lf 3211559)) (node (lf 17044376608787) (lf 103916399648939) (lf 1089997568963535010) (lf 3408231)) (node (lf 720663361889681550) (lf 98530627489893313900199942) (lf 62129722712141) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 837764100167843978) (lf 63228026200147) (lf 139104664395965)) (node (node (lf 10403094675) (lf 16241279077) (lf 10403094675) (lf 10403094675)) (lf 8929061900174174208146) (lf 12765570287955624935450) (lf 3211577)) (node (lf 87421711769747) (lf 68723570860061) (lf 1612345848116297766) (lf 3285391)) (node (lf 10805829777) (lf 7047028807) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 12483076154) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 133605361344659) (lf 3195139)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 14832853205) (lf 3227973)) (node (lf 8043618172539944263818) (lf 1135011022027194524) (lf 66528037642313) (lf 3375481)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 64329148424243) (lf 15369207836)))) (node (node (node (node (lf 1105927) (lf 133051511095326) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 7315628109) (lf 112434528969722038816768052)) (node (node (lf 113809185431691) (lf 128656685744206) (lf 113809185431691) (lf 113809185431691)) (lf 7583703081) (lf 1540282755446358038) (lf 3440927)) (node (lf 118208171532435) (lf 1531963) (lf 6376054863) (lf 3359067)) (node (lf 18144022454295) (lf 1876169) (lf 1630361895557480490) (lf 86871082516496))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 113813011087502) (lf 8121131113)) (node (node (lf 720655664502898824) (lf 126458467762266) (lf 720655664502898824) (lf 720655664502898824)) (lf 92487031301390908245950482) (lf 2040021) (lf 3309867)) (node (lf 32437539397651) (lf 12550758555) (lf 860261) (lf 3178857)) (node (lf 2214846493) (lf 127008023060679) (lf 68727060930605) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 63227757748243) (lf 139104060407996)) (node (node (lf 12013723795) (lf 16912449637) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 120960977617098) (lf 3506491)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 128108608643239) (lf 3482023)) (node (lf 10805780625) (lf 13490512009) (lf 9298240007367613317292) (lf 136349643374616))) (node (node (node (lf 918828892453707914) (lf 131953878499386) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288686607) (lf 1089990970819895442) (lf 3326211)) (node (node (lf 30238650343447) (lf 138555109113976) (lf 30238650343447) (lf 30238650343447)) (lf 100617327796375) (lf 139103053766869) (lf 3244363)) (node (lf 33537319477275) (lf 12483739806) (lf 136905372803303) (lf 3187075)) (node (lf 1417385) (lf 129207314784459) (lf 1666395641519685682) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 13758980237) (lf 136905641320629)) (node (node (lf 113810124955787) (lf 138552290541646) (lf 113810124955787) (lf 113810124955787)) (lf 97318323159184) (lf 14430134423) (lf 3293473)) (node (lf 7895918115861830975622) (lf 32439015923739) (lf 1802400) (lf 3490139)) (node (lf 52228882915343) (lf 125358554317000) (lf 129758144512202) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 16107044899) (lf 900812294115631238) (lf 900812294115631238)) (lf 3959775243) (lf 113813011087502) (lf 2072701)) (node (node (lf 792721505079361672) (lf 136354072559706) (lf 792721505079361672) (lf 792721505079361672)) (lf 133603213615283) (lf 1646745) (lf 3457327)) (node (lf 32437673615379) (lf 4094124085) (lf 1908965) (lf 3391851)) (node (lf 2214830105) (lf 118211393151111) (lf 139104396091627) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 128655075131446) (lf 13624270987) (lf 13624270987)) (lf 7315234829) (lf 133605092925651) (lf 8658067577)) (node (node (lf 14161436819) (lf 133056342933606) (lf 14161436819) (lf 14161436819)) (lf 12685058227) (lf 120410617757850) (lf 3375425)) (node (lf 120407194820755) (lf 139100906021037) (lf 127558852591782) (lf 3424627)) (node (lf 352291) (lf 1663051) (lf 13577380161132188991536) (lf 10940022812))) (node (node (node (lf 1140973575) (lf 14362001475) (lf 1140973575) (lf 1140973575)) (lf 166029477363726) (lf 7852499029) (lf 3514795)) (node (lf 47830836371475) (lf 8120623157) (lf 139103053766813) (lf 3490127)) (node (lf 85837127663781805736280076) (lf 401441) (lf 136904835915945) (lf 3416479)) (node (lf 1876141) (lf 120410416439435) (lf 134706483585203) (lf 10940039198))))) (node (node (node (node (node (lf 1138823) (lf 117658348077086) (lf 1138823) (lf 1138823)) (lf 6912548903) (lf 1053962173263995018) (lf 2007157)) (node (node (lf 43432789794827) (lf 16643981379) (lf 43432789794827) (lf 43432789794827)) (lf 401449) (lf 1810645) (lf 3227925)) (node (lf 47832446984199) (lf 8120623129) (lf 16980353181) (lf 3342675)) (node (lf 6936696433977169445004) (lf 680003) (lf 9150634525732254580904) (lf 3408255))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 860201) (lf 1695823) (lf 139104933028021)) (node (node (lf 927828394321764486) (lf 128657222615126) (lf 927828394321764486) (lf 927828394321764486)) (lf 63225878454323) (lf 14430150809) (lf 3309861)) (node (lf 10805780617) (lf 12685107379) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 10805829787) (lf 56630687948871) (lf 129207784521898) (lf 15369109520))) (node (node (node (lf 1812062219) (lf 16644333688) (lf 1812062219) (lf 1812062219)) (lf 129205167038635) (lf 1728595) (lf 14020102025498287898684)) (node (node (lf 3422773267) (lf 15705350250) (lf 3422773267) (lf 3422773267)) (lf 6863008549520194945170) (lf 50033349713947) (lf 3309875)) (node (lf 50031738707987) (lf 68723570860085) (lf 57731273252903) (lf 3244397)) (node (lf 10805829789) (lf 1035941177416278150) (lf 130307900154029) (lf 119856968712216))) (node (node (node (lf 24740957921293) (lf 113262180548666) (lf 24740957921293) (lf 24740957921293)) (lf 12685025453) (lf 133605361377491) (lf 1056881)) (node (node (lf 99516339658901) (lf 136355146301546) (lf 99516339658901) (lf 99516339658901)) (lf 3691405351) (lf 68725718556701) (lf 3547567)) (node (lf 120409073868939) (lf 1135011022429913260) (lf 62129454243881) (lf 3309941)) (node (lf 1466531) (lf 58829979607051) (lf 132506990739632) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 126454441230366) (lf 1335435) (lf 1335435)) (lf 88859811120682653817520134) (lf 7315497035) (lf 68727329415221)) (node (node (lf 5301723143) (lf 13825253454) (lf 5301723143) (lf 5301723143)) (lf 3288702993) (lf 1761367) (lf 3391773)) (node (lf 118207768879251) (lf 991273) (lf 6376087639) (lf 3473751)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3539327))) (node (node (node (lf 13355901063) (lf 1876003) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 12322848423038629232654) (lf 9298262528114529304756)) (node (node (lf 97316511015049) (lf 138552827412566) (lf 97316511015049) (lf 97316511015049)) (lf 63225610002451) (lf 16711868617) (lf 3309863)) (node (lf 17044376608779) (lf 103916399648923) (lf 1089999767986790562) (lf 3424615)) (node (lf 1318945) (lf 118211393167559) (lf 62129722712109) (lf 133050571571216))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 1417261) (lf 63227623530515) (lf 139104597410012)) (node (node (lf 12013707411) (lf 16242221170) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 12765570287405265141786) (lf 3359035)) (node (lf 120407194837147) (lf 8389107765) (lf 1612345848116068390) (lf 3375473)) (node (lf 88521223381137) (lf 860233) (lf 139104127393965) (lf 128653061865496))) (node (node (node (lf 112710479126669) (lf 15369453626) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 1089990970954121427) (lf 3227907)) (node (node (lf 30238247673875) (lf 138554572243056) (lf 30238247673875) (lf 30238247673875)) (lf 1396146124410372118) (lf 14832853197) (lf 3293509)) (node (lf 8043618171440365453450) (lf 1532087) (lf 66528037642281) (lf 3424633)) (node (lf 1384611) (lf 120410416455883) (lf 63228563054643) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 136350046027806) (lf 1543626759) (lf 1543626759)) (lf 819747502366670982) (lf 7315496973) (lf 112434676557187076642734132)) (node (node (lf 87420906365063) (lf 131955220676686) (lf 87420906365063) (lf 87420906365063)) (lf 7583703057) (lf 1540282755446259734) (lf 3473695)) (node (lf 118209782145171) (lf 33539064487979) (lf 6376054815) (lf 3391835)) (node (lf 18144022454287) (lf 1745101) (lf 130307900334283) (lf 9663963152))) (node (node (node (lf 92918464454791) (lf 15436374118) (lf 92918464454791) (lf 92918464454791)) (lf 3959791659) (lf 113813011087502) (lf 1693423836756607080)) (node (node (lf 792713258540826760) (lf 128657491050586) (lf 792713258540826760) (lf 792713258540826760)) (lf 92487031319405306755432466) (lf 1745049) (lf 3359023)) (node (lf 32437539397643) (lf 102816351084699) (lf 893029) (lf 3309929)) (node (lf 18144022437905) (lf 118210990497927) (lf 110016382146554406048989228) (lf 86871619387416))) (node (node (node (lf 13624254603) (lf 12214640694) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 102157552558725185994768402) (lf 1139544861982818492)) (node (node (lf 14161207443) (lf 16913309820) (lf 14161207443) (lf 14161207443)) (lf 499765) (lf 990912328639266970) (lf 3522875)) (node (lf 120407060603019) (lf 103916399665309) (lf 127008828350631) (lf 3539313)) (node (lf 725166411895472272) (lf 1908937) (lf 1974385) (lf 138548666662936))) (node (node (node (lf 1171471) (lf 133053390143546) (lf 1171471) (lf 1171471)) (lf 3288653839) (lf 1744981) (lf 3350935)) (node (lf 47830836387863) (lf 12282290327) (lf 121510733455517) (lf 3342667)) (node (lf 51129505521691) (lf 499761) (lf 132506789404873) (lf 3219847)) (node (lf 1482921) (lf 120410282221707) (lf 1666395090623021106) (lf 136349911810076)))) (node (node (node (node (lf 4764917767) (lf 12482723875) (lf 4764917767) (lf 4764917767)) (lf 335911) (lf 15906611405) (lf 139104664576213)) (node (node (lf 113810124955783) (lf 119861129461846) (lf 113810124955783) (lf 113810124955783)) (lf 131953275011240) (lf 118211661586583) (lf 3178789)) (node (lf 7896026205551422750854) (lf 1414163272303001642) (lf 1859683) (lf 3178845)) (node (lf 10551960966121102983190) (lf 1630279) (lf 129758144512170) (lf 113259361976336))) (node (node (node (lf 900812294652502150) (lf 16107462768) (lf 900812294652502150) (lf 900812294652502150)) (lf 7181131819) (lf 7583948877) (lf 68727329366077)) (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 2039961) (lf 3506479)) (node (lf 50029859659795) (lf 4094124077) (lf 1941733) (lf 3441003)) (node (lf 2214830097) (lf 127007486173319) (lf 132507057873101) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 118211795902611) (lf 8658067569)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 1810525) (lf 3408193)) (node (lf 102815008776331) (lf 139100906021021) (lf 127008761233574) (lf 3473779)) (node (lf 417827) (lf 50033081294923) (lf 16175169768) (lf 100066027552796))) (node (node (node (lf 2080514063) (lf 14630469699) (lf 2080514063) (lf 2080514063)) (lf 166029477330958) (lf 1745107) (lf 3547567)) (node (lf 47832446984211) (lf 450601) (lf 16980353237) (lf 3539279)) (node (lf 88521223397517) (lf 1056817) (lf 136905372803273) (lf 3441021)) (node (lf 1876149) (lf 129206509461643) (lf 134156727894226) (lf 100066161770526))))) (node (node (node (node (node (lf 1204359) (lf 119857371365406) (lf 1204359) (lf 1204359)) (lf 3691307015) (lf 1679437) (lf 68727597867123)) (node (node (lf 5301723147) (lf 16912449603) (lf 5301723147) (lf 5301723147)) (lf 401425) (lf 2007253) (lf 3211543)) (node (lf 84023517546404981246148614) (lf 434201) (lf 139103053717661) (lf 3359063)) (node (lf 8117288054694580748428) (lf 811075) (lf 9150666052578913616040) (lf 3441023))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 5302214727) (lf 139104664330421)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 63225475784723) (lf 1761481) (lf 3326245)) (node (lf 720660063086346376) (lf 12685107371) (lf 133606435250403) (lf 3342691)) (node (lf 10805829775) (lf 47834057990151) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 2885804043) (lf 16912449571) (lf 2885804043) (lf 2885804043)) (lf 129204227498123) (lf 50033618231379) (lf 139104664527069)) (node (node (lf 5570256915) (lf 16107044965) (lf 5570256915) (lf 5570256915)) (lf 8929061901273753084066) (lf 12765570287955625001034) (lf 3424567)) (node (lf 50031738707979) (lf 33539064438813) (lf 56631493189671) (lf 3309933)) (node (lf 88521357598865) (lf 1035945575462789254) (lf 139104396091597) (lf 10201374744))) (node (node (node (lf 9887797121270329483274) (lf 117660227125306) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879686285) (lf 120410953375891) (lf 3162371)) (node (node (lf 954862087250813074) (lf 138554169589866) (lf 954862087250813074) (lf 954862087250813074)) (lf 3691405335) (lf 68725718491165) (lf 3178821)) (node (lf 6862900449933387776138) (lf 1135011022429913244) (lf 66527500755017) (lf 3342709)) (node (lf 1859747) (lf 99739700883462732043010058) (lf 1990771) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 128653464518686) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 761933) (lf 68727597867093)) (node (node (lf 5301854223) (lf 15369617486) (lf 5301854223) (lf 5301854223)) (lf 7583703085) (lf 47834326425623) (lf 3359007)) (node (lf 100615582834823) (lf 991257) (lf 6376087631) (lf 3490135)) (node (lf 8117414157133615890572) (lf 1679561) (lf 1630362445917470762) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 1335397) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 113813078204559) (lf 9298276040562678857908)) (node (node (lf 97317584773263) (lf 14630559834) (lf 97317584773263) (lf 97317584773263)) (lf 63225878437907) (lf 14430052505) (lf 3162411)) (node (lf 32437673631771) (lf 12550824107) (lf 1876069) (lf 3457383)) (node (lf 18144022470681) (lf 127007486189767) (lf 68726792478765) (lf 136349106503696))) (node (node (node (lf 5033517067) (lf 113261912113206) (lf 5033517067) (lf 5033517067)) (lf 3288703019) (lf 63228026216531) (lf 139104597409980)) (node (node (lf 14161191059) (lf 16643981413) (lf 14161191059) (lf 14161191059)) (lf 434227) (lf 121510733439179) (lf 3391803)) (node (lf 102814874558611) (lf 8389107757) (lf 1612345298024710182) (lf 3441009)) (node (lf 10805813401) (lf 1646791) (lf 8855504637150434525356) (lf 131951596797976))) (node (node (node (lf 774704907479523466) (lf 126456320278586) (lf 774704907479523466) (lf 774704907479523466)) (lf 15906218125) (lf 981902380739747986) (lf 3260675)) (node (node (lf 47830433718291) (lf 136355683172466) (lf 47830433718291) (lf 47830433718291)) (lf 12282388647) (lf 16980353243) (lf 3342661)) (node (lf 8043618172539877081226) (lf 1532063) (lf 108807751456828358694338600) (lf 3449251)) (node (lf 1417379) (lf 129206509478091) (lf 1666395641519816786) (lf 128653330300956)))) (node (node (node (node (lf 2617368583) (lf 138549069316126) (lf 2617368583) (lf 2617368583)) (lf 1035927981128999074) (lf 14832738507) (lf 139104933028083)) (node (node (lf 113809185431687) (lf 133054732320846) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 12617996332616565440534) (lf 3490079)) (node (lf 118208171532423) (lf 33539064487963) (lf 6375989279) (lf 3440987)) (node (lf 18144022421519) (lf 1876173) (lf 130307900137643) (lf 10939924496))) (node (node (node (lf 92919001391241) (lf 15704342563) (lf 92919001391241) (lf 92919001391241)) (lf 7181017131) (lf 13893189774) (lf 16712114409)) (node (node (lf 792721505079378060) (lf 131956025983066) (lf 792721505079378060) (lf 792721505079378060)) (lf 100617462112403) (lf 16711852185) (lf 3408175)) (node (lf 50029725442059) (lf 846779546229620890) (lf 958565) (lf 3342697)) (node (lf 2214846489) (lf 127007083520135) (lf 110016824868412175078228012) (lf 10200834072))) (node (node (node (lf 10403045515) (lf 15369420854) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 102158438002440724053245970) (lf 1056863)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 958517) (lf 120960977617050) (lf 3277117)) (node (lf 120409073885339) (lf 139100906021045) (lf 127558852821190) (lf 3359091)) (node (lf 1335331) (lf 1646729) (lf 62129722695729) (lf 86871887822876))) (node (node (node (lf 17043571204107) (lf 136351925076026) (lf 17043571204107) (lf 17043571204107)) (lf 2886000655) (lf 6241820755) (lf 3449251)) (node (lf 47832447000599) (lf 100617260679318) (lf 139103053766861) (lf 3440975)) (node (lf 85835946946058649289785356) (lf 499745) (lf 132506789404841) (lf 3375485)) (node (lf 1876137) (lf 129206375243915) (lf 134706483716307) (lf 138548935098396)))) (node (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 14832738445) (lf 139104664576181)) (node (node (lf 711647915559436422) (lf 14362124374) (lf 711647915559436422) (lf 711647915559436422)) (lf 1466419) (lf 118211594469526) (lf 3195173)) (node (lf 1253401) (lf 1414163272303001626) (lf 63229100089443) (lf 3318163)) (node (lf 10551960966121102983182) (lf 47834058006599) (lf 1062978719843958954) (lf 117657408552976))) (node (node (node (lf 900812294652559497) (lf 16241279011) (lf 900812294652559497) (lf 900812294652559497)) (lf 7181000715) (lf 7583948873) (lf 14020102025498824900700)) (node (node (lf 1812127763) (lf 15435874405) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 16711753881) (lf 3522863)) (node (lf 32437673615371) (lf 4094124061) (lf 2007269) (lf 3457387)) (node (lf 2214797329) (lf 127008023044231) (lf 132507057873069) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 133053121708086) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 133605361361107) (lf 1056893)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 16443220149) (lf 68725718605909) (lf 3440961)) (node (lf 120407194820747) (lf 139100905971869) (lf 1908841) (lf 3506547)) (node (lf 811043) (lf 58829979639883) (lf 132506990739632) (lf 102265050841116))) (node (node (node (lf 43432789811215) (lf 1876035) (lf 43432789811215) (lf 43432789811215)) (lf 166029074677774) (lf 14832804051) (lf 3383707)) (node (lf 30238650327047) (lf 450585) (lf 14832803997) (lf 3342673)) (node (lf 103914654638235) (lf 1441222253529661472) (lf 136905372803241) (lf 3539325)) (node (lf 1026919682631073954) (lf 129207314768011) (lf 134156727894194) (lf 102265185058846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x152a47ac5350b6d 0x9ea47bc1d903be 0x1e0c39448f980fa 0x23ee3c1868e8e53) (w 0x16421b48fd8db6 0x24063c186da91ff 0x1b8a481c1430339 0x1dbc34946e38cfa)) (q (w 0x1dbc3b649058e5a 0x1d3a36fc6df120f 0x155a3a7c76d0ede 0x12bc1cd476d8a4e) (w 0x24263c186b4895f 0x1962485c5610c69 0x10da486c67f0f02 0x1e0c3c0490f80ea))) (q (q (w 0x1524394876a9223 0x1b32394c5611216 0x1c7c35246cd8f06 0x244e1c681eb0dda) (w 0x153c397c6790e5d 0x1964488876a922b 0x240435a49119216 0x245e1fc84d28d6b)) (q (w 0x10c248cc39d0861 0x8ac2c3491b8772 0x247e3c1874c923b 0xfec26c8057086d) (w 0x248e1f784369243 0x10e2492c67d0d31 0x1da43a24927812e 0x9e22dbc5b70d42)))) (q (q (q (w 0x24243a649298412 0x24b63c586589257 0x1a6432c867d0f19 0x1aec3a986948d33) (w 0x24c619f87f0925f 0x1d4499c39d0871 0x24de0a1819e926b 0x1ffc49cc23d04f5)) (q (w 0x79416180109277 0x1b063b986c0927b 0x24fe0f582b30d3a 0x250612f82630c9d) (w 0x17724a1c6cd0db5 0x1da434249458b76 0x185c30046818d02 0xdfc47e81a08d0b))) (q (q (w 0x25264138010928f 0x1be233fc67f0eed 0x1c8437d46f98ea6 0x1b1a4a5c6bd0df7) (w 0x19fc34746778cee 0x1a3e28688068cff 0x1b4a363c7830e25 0x1dec36747138cf6)) (q (w 0x1c6a4a7c691129b 0x20ac00847138e26 0x254636387769057 0x424a9c8490021) (w 0x1e1c32c481f903e 0xe6c280851a8f0f 0xe6a4aac4bb096a 0x13624abc50109fa))))) (q (q (q (q (w 0x12ba4acc4f707da 0x13bc28d44af894a 0x257633c86ba92b7 0x193a4afc6e104fa) (w 0x7f429e853f06c6 0x24243bb496183f6 0x5ac005816892c7 0x205c28a88ac82d3)) (q (w 0x200c28a888882d7 0x145c289880492cb 0x20c4008496592ca 0xa7c18f48318736) (w 0x14f429f864c92cf 0x1c2e3b7870a92d3 0x25b624a896b8d26 0x42383c7830e0d))) (q (q (w 0x1d4c3c4481b9036 0x9f435dc6590d76 0x1afe33e86be92df 0x22aa4b8c71104fa) (w 0xe6a4b9c8510602 0x1dec3bc497589ee 0x19ee33d869692ef 0x7ac36587750d3d)) (q (w 0x215c4aa88628d2f 0x228441381fe8d97 0x14f429f864e904f 0x235442481fe92f3) (w 0x7ac33a86a69093 0x1a9e1fd84d88ceb 0x25ee29c853f0bfd 0x7aa4bec36f1095)))) (q (q (q (w 0x185c2ff45b78b6e 0x2606293859c92ff 0x1c524afc95f06fd 0x260e38487158ef6) (w 0x20524c2c65b102d 0x15cc47649878cc6 0xee421c498991be 0x263633188aa9317)) (q (w 0x263e45385731145 0x156a4c8c5c70bc1 0x1cbc38649938aee 0x10c402d809e932b) (w 0x145445049978872 0x105c1cd49999016 0x6824cdc51b0862 0x1dbc37b499d92da))) (q (q (w 0x1a3e34788048def 0x1a3c28a85111139 0x267e1fd84d28d1f 0x1fda4d0c44f1165) (w 0x1e024d1c341067e 0x1e0632c837f1202 0xcfc3f6490186a2 0xcfc43a49a590de)) (q (w 0xd4447349a78fe6 0x144445d49a98fde 0x15842a649ab902a 0x205428b8898935b) (w 0x205428a88aa935f 0x233c34b83109363 0x1a5e41180108623 0x17f2411c51f101d)))))) (q (q (q (q (q (w 0x6824d9c5390a7e 0x17724dac27d125e 0x8ac2f149b78b96 0x4bc3f649b9844e) (w 0x1e2a4ddc86f101a 0x1a640d0478b8e42 0x14ec29f8638937b 0x27061ea85e2937f)) (q (w 0x14b24e1c6790ea1 0x16824e2c05f0b42 0x1ce24e3c25f04da 0x272e3b589c98f06) (w 0x178a4e6c3bd0871 0x8f419049cf8abe 0x24ac2ed49d18696 0x1d6e3b7875a9257))) (q (q (w 0x1ce62ed891f0e71 0x17823abc7830ead 0xeec21c47838b4e 0x214c10488b2923f) (w 0x275629e85d093a7 0x199a016c02d0871 0xc34e89d78ee6 0x8dc11f89d983d6)) (q (w 0x2776303881493b7 0x1daa3acc77b0eb1 0xa042f047578eae 0x278611e827e93bf) (w 0xea4f1c5a70bb9 0x1b6c1bf49e587ae 0x27a618088e493cf 0xdfa4eec9dd102d)))) (q (q (q (w 0xd0435ac27b0d6a 0xa4f5c657050e 0x10da333c6690cce 0x181c2f9466987f6) (w 0x1ade3bd86b693db 0xc043e946cf8d9e 0x250c19049ef85fe 0x85e0f082169287)) (q (w 0x135a4f8c23d10ed 0x19f436a49f382c2 0x1b562d386448cfb 0x14aa4fac2090a9d) (w 0x1dda295c1e70a72 0x17c2d249f78d9a 0xfe421d49f980ba 0x27f61fc843693f7))) (q (q (w 0x16602c805b0b49 0x1b824ffc5bb0b39 0x181432646798cf2 0x19e633c87508dc3) (w 0x25d23a8c5bb0c99 0x2806269897589e6 0x18aa501c3ad0861 0x58c26b4a05890e)) (q (w 0x1cfe3a9873e940f 0xb7c32647538da2 0xaac18f4a098ca6 0x283611e85909417) (w 0x1d4e2c887530641 0x10e2507c77b0e75 0x19f418e4a11875e 0x28562ba85dc9427))))) (q (q (q (q (w 0x178a35bc6b70e75 0x1224329473b8502 0x2866303889a942f 0x194250dc3f909b5) (w 0xa1c3d54a1d8c46 0x16a43224a1f8512 0xeb4250839a9443 0x11f41cd4a23893e)) (q (w 0x136a512c4a71446 0x1dbc3964a2788ca 0x24ae495827c8edf 0xe6a514c4ed09b1) (w 0x13b42694a2b89da 0xac017849e945b 0x28c6242839a945f 0x16121e2c3cf0789))) (q (q (w 0x28ce2ee85e1045e 0x28d625084a70735 0x127a51bc26506c5 0x71428d4a398776) (w 0xe6c24284d69477 0x28fe25c839a947b 0x135a520c3cf0735 0x11fc1cd4a43882e)) (q (w 0x28ae2758a2a948b 0x1642523c3ed0865 0x258c3224a498e7e 0x195c11e85a904f6) (w 0x292e4ae827a92c7 0x1b9a3dcc7b90021 0x1b9e1c6800313ae 0x275e15082a913b1)))) (q (q (q (w 0x13020f6c1ed0021 0x194a526c38f072a 0x121c3264a4f8672 0x294e23e84d294a3) (w 0x295644e81390fc9 0xf0a294c5390a51 0xfcc26c4a57879e 0x12242fe4a5989ee)) (q (w 0x297622f84d714b7 0x194252fc3f90861 0xf3c24f4a6189de 0x299603e879894c7) (w 0x59a521ca4309b5 0x672196c0d7065a 0x180a533c51501ea 0x1c543c24a69857e))) (q (q (w 0x29b632c84c714d7 0x135c269805f0805 0x174620e85d094df 0xc6e2c9831b0be9) (w 0xf2538c5a90b19 0x178a539c02307a6 0x111c3734a758ae6 0x12d41cd4a7788a2)) (q (w 0xa044e74a798976 0x28fe2598a3e94f7 0x29f61ef81310995 0x178c2ee82690ba1) (w 0x29fe097819c8ba3 0x2ec05b80210079 0x2a061dc849e8043 0x2a0e21c8027132d))))))) (q (q (q (q (q (q (w 0xfa433986d90de9 0x17042cd4a858006 0x17fa544c3ef150f 0x1d421a4a8b857e) (w 0x124c4b581a0886b 0x25b64b6819c951b 0x15dc2ac4a8f8206 0x1c3a549c20f1523)) (q (w 0x12543c5c6590f16 0x2a5e34c8902952b 0x1e1254cc7850cb1 0x1de632c87790ef6) (w 0x1bbc1c647858c7e 0x2a6e3bb86408ddf 0x7fc2e982111521 0x2a4604984368423))) (q (q (w 0x2a52387c7210e1d 0x92449e4a958206 0x1e263c486588493 0xc8c54ec67d0f19) (w 0x1b943644a9f8cb2 0x1b960e9809e8d93 0x2a8621b80290861 0x146a551c34b063d)) (q (w 0x1b241764aa5835a 0x10c455083c6954f 0x2aae081819c9553 0x1522556c78b0921) (w 0x83c2ac4aaf8ac2 0xae42ff4ab18af6 0x1bac1c64ab38c36 0x156401783c28dd7)))) (q (q (q (w 0x157255bc557156b 0x24742ae4ab9877a 0x185c326491d8aae 0x2af647f85a09577) (w 0x2aa255fc1430645 0x2b0e1cd8ac187de 0x160a516c3f31459 0xae43004ac58456)) (q (w 0x1bb41c64ac78c36 0x180c16e862e8ddb 0x87c2b84ac98bfa 0x178210fc5490a9e) (w 0x1c8438d4acb84ba 0x5960b284da8e37 0x1682390ca9d0cb1 0x1c8418f4a9d9596))) (q (q (w 0x166c03084008e43 0xff455e4acb8b3a 0x1bde37b872c957b 0x1874396c4fd0c99) (w 0x196453584c8959b 0x2b3e242851a94d7 0x92a568c9570c99 0x1772569c32b04be)) (q (w 0x1fc0cf4ad58ae6 0x14a60f3852895af 0x852165c1e50595 0x14fc315421583c2) (w 0x18b629f862c8c57 0xb22296c1e70a59 0x78c12542c983ca 0x18a629f86288497))))) (q (q (q (q (w 0xb12163c1e5058d 0x14fc31742c583ca 0x173e29e85ce8c5f 0x161a2c1c53b0b05) (w 0x14f42e945878a76 0x161629d85848ba7 0x2b4a502c53f1409 0x19844854ad383ca)) (q (w 0xfae1c183ea9217 0xf9a1f4c38307d1 0x76c12143e78706 0x15be299856e8487) (w 0x18522b8c5330ae1 0x14dc30946158a6e 0xad60ee82b48c27 0xac2159c1dd0565))) (q (q (w 0x14d42dc42b183ba 0x16d629a85b48b73 0x115a22ac38508a9 0x7641064457870a) (w 0xeae1c083aa841b 0x1482291c1df0a45 0x77c292452183be 0x240e28889028a4b)) (q (w 0x24fa394c6610e51 0x210c188493f83ba 0xe0e1c18a848623 0x276a4e2c1e71389) (w 0xe1453b49db83b6 0x2a161c7899a94ef 0x842480c65f1201 0x19c400142118012)))) (q (q (q (w 0x19ce33980028ce3 0xa335c66b0005 0x19bc001466d8cda 0x19be34e81ea8007) (w 0x7aa34ec69f03d5 0x1a8c0f5469f8d42 0x7ae35281ea8d43 0x19621c6c6e90719)) (q (w 0x1dec34646598f1a 0x1a8e3b987228d1b 0x1aba352c7730d51 0x1dd433546a98ee6) (w 0x1a763ba869c8cd7 0x19b21c6c7750719 0x1da434f466d8ed2 0x1abe3b486ea8d3f))) (q (q (w 0x1a82001c74b0005 0x1c7c34d46a18e96 0x1ba638f87028d37 0x1bb2338c71f0ce1) (w 0x1b6433946eb8e3e 0x7860f080108ce7 0x420f8c1f10021 0x75c00841e783ce)) (q (w 0x78e0f1801083af 0x420f2c1e50021 0x20bc00841ef83de 0x1bb63fd80108db3) (w 0x42381c8350021 0x20f4008471f9082 0x1d2e3ed80108e47 0x423b4c8450021)))))) (q (q (q (q (q (w 0x1e5c00847739072 0x2600481fe8023 0x7fa006c00d03fd 0xe1c291400f801e) (w 0x14861c3852083ff 0x7fa291c3870a49 0x14c429041ff8a62 0x148e29885228a43)) (q (w 0x2aaa292c5390a59 0x1744e2452d8a2a 0x1dee28a8a948eeb 0x8423c6c3971509) (w 0x26542a442118a7a 0x125c0cc842c8f2f 0x1c5438586f9099a 0x1be654c87870f12))) (q (q (w 0x11ba3edc2130589 0x1fee06d81e5077e 0x9a40f985850bc5 0x20be519858593aa) (w 0x17f241ac1391545 0xdd432048398a52 0x2a644e189770bb6 0x240f2483d8f12)) (q (w 0x140c28d4841801a 0x265626e851a908b 0x271623780db0bfd 0x2b42542c41d0bc1) (w 0x171c5194a958b8e 0x159c2b489129547 0x2aae48686da8ad3 0xc7a56cc6710d89)))) (q (q (q (w 0xfd426c4adb8682 0x2b7e097831e95bb 0xfb45544ae1867e 0x296e23f8a5a95c7) (w 0x2b962ff84810c05 0x1012573c9830999 0x10e42188ae980b6 0x178c13489d495d7)) (q (w 0x9b42e74aed8bba 0x2bc63968aef8ca2 0x10da579c34f0ce9 0x25442654af587b6) (w 0xd2c27181390c8a 0xe9c1cf86e692a3 0x29f62718a7c95ef 0x146a57cc3510c89))) (q (q (w 0x2bf62818afb83a2 0x180257fc6990339 0xe7c53b4b01888a 0x2c1611c89129607) (w 0xea583c13114cd 0x15cc2e8403b8452 0x2c2e20c86529613 0x194c2bb82650535)) (q (w 0x2c362e385dd0bc2 0x127a587c469093d 0xf1c21c4b11877e 0x1014589c05b000a) (w 0x132258bcaa9162b 0x20d632188350bd6 0x169458cc2630ba5 0x1c3258ec59b1637))))) (q (q (q (q (w 0x147c248858d0e7e 0x2c7e22783df074a 0x147c48589cb14e1 0x6d453349cb8c0e) (w 0x16cc2d889129643 0x2bbe577864c9647 0x4a426b4b258c46 0xf6c09484d8964f)) (q (w 0x2cae1fc8b1c9653 0x20d627181391069 0x2cb609884e30991 0x18aa597c2df0ca5) (w 0x1d6c38b4b3185be 0x62c06580e69667 0xa424f40cb831e 0x19345988652831f))) (q (q (w 0x2cd620b859a9663 0x2cde2c682530b71 0xe6a536c3df14d9 0x194c284c5070a12) (w 0x178413286529673 0x2cf633a87489677 0x2cc4528c48514a1 0x2d062d4863e967f)) (q (w 0x155a5a1c7450b69 0x17725a2c3b30aea 0x149c5644b4787a2 0x125400a842c9693) (w 0x149c2cd4b4b874e 0x2d3e22d85fc969b 0x2d3a5a8c20f0ab5 0x187c2ff4b4f8c3a)))) (q (q (q (w 0x16ec2e38a6e96a7 0x2d5e18681ea96ab 0x100a5acc39d0aad 0xffc26c4b5b8832) (w 0x2d7e17382b096bb 0x17c42f780c908a9 0x2d8e392852096c3 0x2d962de83f30b35)) (q (w 0x1cda588c1191621 0x191c2ee4b678cea 0x298c17a855a96d3 0x2d025b5c3b30aea) (w 0x1742d24b418c0e 0x2dbe1ff8b6d89b2 0x2dc62ae83d10ab1 0x18ba194c3290ca5))) (q (q (w 0x105c5654b7385be 0x25125bac527169a 0x3642384b7787aa 0xfcc5168b7989b2) (w 0x2bb25bdc39509da 0x4a44b34b7d87aa 0xdfa4b3c4d70c02 0xd043c04b7f835a)) (q (w 0x1004005846e9703 0x2e161d284909707 0x1844307830d1645 0x2bb25c3c6450c86) (w 0x17ba5c4c38f0aea 0x171c5984b8b8a42 0x36420184d8971b 0x2e3e53784710016)))))))) (q (q (q (q (q (q (q (w 0xe6a5c8c2330639 0x2c625c9c4f909ea 0x2c662cd85a5083a 0x19325cac02f0429) (w 0x2e542ab4b978b8e 0x16f42ee4b958ab2 0x114c07d84969733 0x2e762de859a9737)) (q (w 0xe6a5cfc57d0735 0x92a251c4ad0946 0x166c2d285c500ba 0x2e8e2bc85569743) (w 0x2e962ab83cf156d 0x12fe25f84b70735 0x194a5bccb7909a5 0xe6a4e3c5c3138e))) (q (q (w 0x54426b4ba78b82 0x2eae1a0837e9753 0x2a1a5d6c6250c71 0xd6c3294a8787e6) (w 0xd5c3284baf8b86 0x17041944bb18c4a 0x1d6c2f74a5994b2 0x11145214bb38f0e)) (q (w 0x2ede2af854c976b 0xa6a5dcc3610ca5 0x14742ce4bbb84ba 0x2efe2e68652977b) (w 0x1e2c5c2c44f1709 0x2f0623586028f17 0x19425e1c9751575 0x3cc0ce4bc584da)))) (q (q (q (w 0x107420c84d2978f 0x2f2e27b8aba9793 0x2f362328bc90945 0x2f2a5e7c72f0a91) (w 0x193a5e5c4a3179a 0x171c55d4bcd8b92 0x117c4ba8bd18736 0x27164e285fc97a7)) (q (w 0x148c5eac6a30cdd 0x2f661f7843097af 0x20d25edc3db1231 0x2f6c26348358696) (w 0x2f7638386c70922 0x155a5efc5bd0735 0xf3c5544be18772 0x11f448b4be38862))) (q (q (w 0x2f9e1fc8be297cb 0x2de25f4c3270495 0x98c1254beb87da 0xe7428f854897db) (w 0x2fc614b85e097df 0x2fce2448481122d 0xe6a5fac2930ce9 0xe545f54b25964a)) (q (w 0x2fe65c984d897ef 0x2fee30682a30be1 0x2ff61cd85c11661 0xff447fc8ff0b49) (w 0x2f962428be497ff 0x246a600c3af0861 0xfbc5ce4c0387f2 0x30163038642973b))))) (q (q (q (q (w 0x2fd21c6c38d0de1 0x40c0d04bf5851e 0x2f762278bdc980f 0xe6a604c2cf127d) (w 0xe742a44c0b88c6 0x303e0138214981b 0x304637587650c25 0x28c2609c0750871)) (q (w 0x35c26b4c15882e 0x24b438d84ca982f 0x306e1fe84369833 0x116c60ec6190bf9) (w 0x11ac0b184da983f 0x308e20c85dc9843 0x2bb2612c5731236 0x2b02613c39b0afa))) (q (q (w 0x14a44e24ac1871e 0x30ae528839a9853 0x10e2616c5bb16ee 0x2ba61dc891b15d2) (w 0x1612617c1031205 0x308c57645858832 0x16162c28a329847 0x1782618c3db0875)) (q (w 0x105c5224c338b76 0x30de36182b0986b 0x2ae2120c2410b25 0x11ac5d44ab98426) (w 0x84c1de855a9753 0x30ee23e84729873 0x30f62ab83d51239 0x2e8a5c6c3951719)))) (q (q (q (w 0xbdc1b94ba3875e 0x31064dc8558987f 0x18e2621c2270429 0x10642184c458af6) (w 0xe542e74c478932 0xef410989929893 0xec61d884389327 0x1242625c44f0925)) (q (w 0x113c5464c4d889e 0x1c4c1904a8d81ea 0x2fae2768bea8e27 0x28fc25484ed16f1) (w 0x2ff64ab8bfc989f 0x2baa628c3cf15d5 0x314e1c783cf16ee 0x315628d84b912ad))) (q (q (w 0x177262bc67d0641 0x193262cc39b083a 0x31762ee8c5b8c6e 0xabc3334c5f8b8e) (w 0x18b6243862c98c3 0x2c8a631c51d0a95 0x1c2632c6110c1e 0x149c48e4c678836)) (q (w 0x19bc354824298d3 0x213c220879898d7 0x31be187886098db 0x1692638c29510b9) (w 0xd444314c738a4e 0x31de1a5864498eb 0x15b62b5856d1645 0x31e61a682d70c85)))))) (q (q (q (q (q (w 0x31ee14182850cdd 0x31f61a089431755 0x31fe09e81410ce1 0x320628184ff0735) (w 0x2872641c4110b71 0xa140f54a1d8a0e 0x3440d4c858506 0x1f72643c857001e)) (q (w 0x31d6281850118ea 0x321a621c0271885 0x11f42fe4c878012 0x322e2938c89890e) (w 0xe0a646c47d08dd 0x32449f4c8f8092 0x136406c84d29923 0x32561af86509927))) (q (q (w 0x28fa4cec0f51339 0x2b9c5c24c979732 0x260c2484ae7889e 0x215c6434c99899a) (w 0x326e57e8a78990f 0x2cc05b822d14e5 0x8c41ec802094e7 0x9a432940218176)) (q (w 0x149c58d4c9d84ca 0xf541cd4b1b969a 0x149c6458ba5193f 0xaec30d85fe9943) (w 0x329613285e09947 0x67a653c13913a1 0xe6a654c1310a22 0x32b64ac8cab875e)))) (q (q (q (w 0x2882657c34b0fad 0x27461a589d113ee 0x135a493c3bb124d 0x1dbc2a549f792ea) (w 0x32ce133806e9963 0x32d61ea8a830ab5 0x176c2a582710b1d 0x195c4e1872f0e7e)) (q (w 0x250e4a1837e996f 0xb1265cc0d303c9 0x32ee30185fd05ba 0x127a65ec5af0c81) (w 0x119430143c5878a 0x17f416e8602997f 0x9444ec4cc188ca 0x330416286029987))) (q (q (w 0x290c51e4cc588ca 0x15741158214947b 0x1b3c1904cc78aae 0xcfc0de837e8d9f) (w 0x332e23e8a389993 0x28f2666c09d1399 0x2fb42cd4ccf94c6 0x1adc2c84bed8b4a)) (q (w 0x33461ea855a8d6f 0x331a669c3b90ab9 0xfe42d24cd58772 0x82c10289d899af) (w 0x336e28f85ee99b3 0xf6c66ec5a70b41 0x3386354866e99bf 0xe361c0838d0755))))) (q (q (q (q (w 0x9e22f9c7590be5 0x2f844604ce38d7e 0x10e2672c5390a76 0x14c44ec4ce78932) (w 0xd0440f4387870e 0x14f42ee88c899d3 0xd2c3f84ceb8a76 0x9c014855c99db)) (q (w 0x127c1d98a3c8053 0x33c61438baa99df 0x33ce57683d10871 0xc7267ac5730ab1) (w 0x29e2150c2a1068a 0xc0445d4345908a 0xbfc3e284bd19ef 0x33ee60a851a99f3))) (q (q (w 0x334267cc50d19f1 0xdc44294cd1875e 0x33e6286868f19f2 0x271267ec3af12ad) (w 0x22d2396c6170e5a 0xf441e34cff8a3e 0xf1e1e783c69a03 0x18e031806513b1)) (q (w 0x1772032c51f0be1 0x128c4e24d038afa 0x1694328853d099e 0x17fc19783250b3a) (w 0x18e2682c6170bfa 0xb140fe8c9f993e 0x17f406d8d051a0f 0xb12682c6170bfe)))) (q (q (q (w 0x105c16d85a30656 0x34262e0864d0c9e 0x36c6848c891a09 0x341630b85ff0bfa) (w 0xcbc2ce853d193d 0x17fc2fe80db1a0e 0x10642d24c9f9912 0x12641e14d078b3a)) (q (w 0x34260028bff198e 0xcbc16281f90495 0x16f42c18d0901b6 0xcbc16281f5071e) (w 0x92a2c1c0db1a0e 0x18e42c1859b07ee 0x341c19782c503f2 0x17fc2fe80db193e))) (q (q (w 0x2040478792865f 0x200c03e879c8b07 0x23c4de4c9f8b06 0x343608184929a17) (w 0x1f8a514c3f31451 0x343e4328803025e 0x21cc408812f0fe1 0x344e2df859c9a23)) (q (w 0x345632f866511d9 0x13642e983951389 0x18402e8b190b36 0x284e50986589a2f) (w 0x2438f4d198682 0x207a68dc8cd001a 0x3c436800d0012 0x347e22088029a3b))))))) (q (q (q (q (q (q (w 0x202c004800d0dd9 0x1e4a690c80b001e 0xef40184d238882 0x349e5b883c29a4b) (w 0x1562694c5270ab9 0x11fc2374d2b8a4e 0x285e50b862a9a5b 0x16725e2cbc50c99)) (q (w 0x285c3144d2f8b86 0x285e2dd85de8c53 0x7fe33a872703fd 0x100a698c4690789) (w 0xe6a699c4db1486 0x106451a445d88ba 0x286650c88969a6b 0x216269bc6170c9d))) (q (q (w 0xf7453b4d398a3e 0x10742e743dd87c2 0x2c063028b0094ef 0x146c1c783910a15) (w 0x34f62d4880e9a77 0x29de3278a770ca1 0x2b1269fc2631a41 0x1bb2562c63907aa)) (q (w 0x176a6a0c093012e 0x35161448d438ac2 0x2d7a620c5811881 0x1d425afc2cf0182) (w 0x177a597c5bb165e 0x17c0b34d478ae6 0x18941ab864e9a93 0x35361b687fc9a97)))) (q (q (q (w 0x28fa6a7cc5f147d 0x15f431b880b152a 0x35462e38a3e952b 0x2a5654a85dd1016) (w 0x8f454c8a0f0b1d 0x35561ef84ca9aa7 0x15226abc15709ad 0x128c64646f78dee)) (q (w 0x165420c85ff01b6 0x356e11e858e9ab3 0x35761ea83cf0ed9 0x83c162800b17d9) (w 0x186c1248d211abf 0x358629385fd0c06 0x36c2fd8d170dd9 0x342668486ec8bf7))) (q (q (w 0x34242358cf91559 0x17fc30d8d21041e 0x341c6b084450bf6 0x19742e288050a4e) (w 0xfbc5a685c1102e 0x20444058c8b0736 0x17f42fd85fe955b 0x18dc55685588bf7)) (q (w 0xfbc5a685c10bf6 0x202c645839b173a 0xef41dc839d0a4e 0xfbc60545fb875e) (w 0x98c1238b4d0dda 0xebc1de880b0bf6 0xe6c23186ec8bf7 0x17ec2d28d0707fa))))) (q (q (q (q (w 0xebc1de85271016 0x34842bd855888c7 0xfbc5a685c51ac2 0x186430d839b1a0e) (w 0x149c40584630bfa 0x1242231c3af077a 0x138c31f87770e0e 0x201c347818d0fae)) (q (w 0x1114402846b01b2 0x17ee5ff86ec8b8b 0x181431782df0b89 0x17ec23580cf138a) (w 0x10842e088171592 0x2d3433085a7083a 0xe545ce83ef1022 0x171640a85271016))) (q (q (w 0x17ee3eb83390319 0x34842bb8d5f0ab1 0x169458d82630492 0x1f5a383c527169a) (w 0x2544137826d031a 0x254640b85a70ba6 0x118c2e28c8b0735 0x202c1dc83bd075e)) (q (w 0x1841254463873a 0x194c1ca8ac88b8b 0xf0c6778b750802 0x7cc12f8b9507a2) (w 0xb0406b80d30b8a 0x149c405800701b6 0x2ab6030859708c6 0x194c2f082651a41)))) (q (q (q (w 0x7cc1254c0b8aee 0x187c60585871a13 0xe543fd8ac9138a 0x165c4058b750802) (w 0x1bb41db83bf156e 0x149c2318061155a 0xc740c68cae9817 0x2a6454f894d0252)) (q (w 0x3424690826104be 0x122c30e88170cb6 0x296c22f85fd0c42 0x259460583f30736) (w 0x2ab437683bf076e 0x118c293880b0ffe 0xa7c0308233102a 0xfcc52e839a84c3))) (q (q (w 0x2b22556c5271016 0x10041ca87fb0ca6 0xcd41db8aad16ea 0x202c130832b127a) (w 0x1842cb84630a4e 0xf0c003846e84c3 0xefc23486ec8657 0xe6c1f9832a866b)) (q (w 0x2b2c23586ec8ff7 0xcd43fd838f076e 0x184130860315ca 0x118c293880b0b2e) (w 0x11ac1ff86ec84c3 0x252c13e4aad9706 0x2d42c18289085a 0x252e1ed805900aa)))))) (q (q (q (q (q (w 0x252c2008c170dd9 0x191c4088d21044e 0x2b2416e85bb0b86 0x80455685fd0c06) (w 0xedc1e98b7112ca 0xe7440583910766 0x341c2ce84631006 0xf0a1e9c52704c2)) (q (w 0x1c06b80d319de 0x7cc68985868c8f 0x1bb41df8211156e 0x17f4310861d0c8e) (w 0x167423183ff08be 0x341c1e9839b15ca 0x191e293880b04c2 0x18fc32084e30bf5))) (q (q (w 0x122c32d890d0eee 0x2d3c2fe88170c0a 0x15402f83c308b6 0x201c200850f000a) (w 0xf4c1cd8a5b0c8e 0x9842ce8d070b4e 0x118c40185271016 0x18843834261902a)) (q (w 0x2b9422d8b4f0bfa 0x2b221e9c527072a 0xf4c1cd85c10932 0x118c40580050786) (w 0x10062938261169a 0xcd41e98ba71591 0x2d34293880b077e 0x170456443d384c2)))) (q (q (q (w 0x322c293839b0656 0x118c405840107a6 0x842200c261169a 0x117c2fe86210c3a) (w 0x2d46914211872a 0x10844088587045e 0x8c108839b16ca 0x202c55b83c30052)) (q (w 0x2d3413184631006 0x100429382610b4a 0x289c02e83d28047 0x9842d284010046) (w 0x178c40840238a4e 0x84605a87930882 0x8a130c36d17d9 0x15ec69f4023879e))) (q (q (w 0x1fec55b8d07169a 0x202c19a83cf0736 0x186c30c84630a4e 0x92412543c38046) (w 0x34842bd8559005e 0x1bb21e9c0230a4e 0x15645ca802f0582 0x341c1e981f30c6e)) (q (w 0x186c30c880b0736 0xf3c29386030046 0xae419743c38786 0x322c3fd43d38bfe) (w 0x100629385fd17da 0xedc20082bf065d 0x17fc19a80db0dda 0x149c40583c30bfa))))) (q (q (q (q (w 0x260219ac02308c6 0x2ac469085c31282 0x185c68285ff0572 0x35642fe43b78a4e) (w 0x16742d283ff1016 0x149c0118335048e 0xf0c30c8a408787 0x2ac469082471a0e)) (q (w 0x8c19a880b0572 0x341c52043c38a4e 0x186430d82c50492 0x2c00285271016) (w 0xcbc1e18023066a 0x92601185270786 0x348411382290421 0x14e401826300a6))) (q (q (w 0x341c1cd83b31559 0x14231880b0b4a 0x9245728603066a 0x118c02942118a4e) (w 0x15640308b4d00b2 0x8441238d210af6 0x9242ff861b066a 0xe6a011c5270046)) (q (w 0x2c6a029c5bd0aea 0x187c0298587071e 0x17fc572861b0423 0x2d346638d210572) (w 0x202c0028061048e 0x1db4293855d0456 0x328c12542298046 0x17fc15d824a848f)))) (q (q (q (w 0x92431082108493 0x98c2cb8d21048e 0x149c2ae822b1016 0x84611480230eda) (w 0x2052124c36d0495 0xf0e3fe83358602 0x8a40fc82470492 0x1f6c37642478a4e)) (q (w 0x18ba231c0db0803 0x118c2ff8ae50c6e 0x348431d82450452 0x149c2ae822b048e) (w 0x331a231c0230eda 0x157420080070582 0x131c26e86528803 0x2044330892d0e36))) (q (q (w 0x97c1088b4d07b6 0x11a43478815088a 0x17fc23188170c2e 0x1004301846b100e) (w 0x91c69082450452 0x1db4293855d0456 0xc043fe448b8046 0x122c37682130bf7)) (q (w 0x205c30b88150bc2 0x10042ff860308c6 0x91c690825d048a 0x157411582290422) (w 0x846011876d0a4e 0x202c1db85bb1879 0x149c108859d0046 0x327c145892a8453))))))))) (q (q (q (q (q (q (q (q (w 0x1641fe80b50f26 0x8043b6855f0802 0x169c2d280230aba 0x16629382110b3a) (w 0x90c17d830319c1 0x1afc13c827d008e 0x1e4c14585db0eaa 0x1ff46638029016a)) (q (w 0x17fc02c8313057e 0x161c1c883d90c5e 0x162440487f9102a 0x157411582010abe) (w 0x19742d380230eda 0x9340fc88171022 0x341c2e9826f04d2 0x149c108859d0452))) (q (q (w 0xe6c30c832e80b3 0x341c011876d0af2 0x91e40585270422 0x1ffc200805f12a1) (w 0x33e44038247057e 0x17f4402845f0906 0x186452d8ae5183e 0x7e402c85790736)) (q (w 0x202c40885d30cba 0x341c2ce80230eda 0x149c10885a507b6 0x14a02cc229102e) (w 0x1db440580591916 0x149c108859d0046 0x16602f816e8047 0x8461b381f906d1)))) (q (q (q (w 0x8a628f89150f11 0x2042123c1391831 0x8c40942fb9a3e 0xd9e1c78cf28607) (w 0x2f1a1b4c57f0bc5 0xdc43ff43b7835e 0x1704329440186da 0x122e02a807288c7)) (q (w 0x213a310c4f10a35 0x1814170463f811e 0xc7c32180df053e 0x1a344a6897702f2) (w 0xebc52f40df8696 0x189e313839a85c3 0x146a323c4a71455 0x123467c47078396))) (q (q (w 0x1fee02a8c668fb7 0x2eaa48ac0991a81 0x3c420492b8cbe 0x250632d8c049083) (w 0x34324a5c65d1441 0x143462549518a2a 0x1dd629c87749443 0x2b5a556c5111659)) (q (w 0x143c53e4ad78a2e 0x24de288893694fb 0x2e6a596c50f1709 0x6bc5834b838a2a) (w 0x2e1628a8c06960f 0x14a1c3c1df070d 0x19846a240538a7a 0x1e361ca878c9737))))) (q (q (q (q (w 0x3042564c9b31591 0x143c3c54ba78a6e 0x274632e89d08f17 0x2442562c9bf1589) (w 0x144c5a549118cc2 0x2b8e1c78ae29697 0x2b9a591c5351645 0x143464c4ae78a1e)) (q (w 0x15b6299856c9757 0x31925e3c65f18f1 0x14445464c058a6a 0x301e0ec8cd8951b) (w 0x26722b4c5330ad1 0x12cc627499d8a2a 0x1be628b86f89817 0x29241ec65b1079))) (q (q (w 0x3132051c0a3000a 0x19845a040a58a1a 0x304632f8c7c9683 0x29b260bc65f19e1) (w 0x197c5c04a6d8a1e 0x306632f8d189703 0x296258fc513163d 0x14345ee4a5989ee)) (q (w 0x307e19f878097bb 0x17fa625c86d1a39 0x63a626cae50c5e 0x1c0b3418f804a) (w 0x149c55a4c4f800a 0x147c2a54ab58eda 0x319e1d2854c98cb 0x2b2a63cc7270a45)))) (q (q (q (w 0x14f42ef4c7d8a7a 0xe9446f4c998a76 0x2dc42c34ca39136 0xbec3c94caf8ab2) (w 0x237c2b088f285f7 0x16742e2859a99b3 0x33be5b3856e8b8b 0x174a678c09d0761)) (q (w 0x1942679c59d1a0e 0x3c3b44cf986c6 0x34264688009001a 0x22b2686cd270ab9) (w 0x164a68bc8a90c0e 0xfe45504d1987be 0x347e2e485e09a3b 0x1ca1ecc3d90079))) (q (q (w 0x113c2f74d278842 0x17243148bcc9a7f 0x35062818a34979b 0x2344466860711a9) (w 0x1eb422088969a8b 0x3400781e69ab3 0x7826afc5390012 0x1a8436b4d61801e)) (q (w 0x358e1f68a3e8daf 0x17f26b2c60710c1 0x55c26c4d6788ca 0x5961ff81649ad3) (w 0x1bba314c6290c9d 0x31243154d6b887a 0x46a315ca770c52 0x1782624c4a9097a)))))) (q (q (q (q (q (w 0x1e4a6b6ca3f0b96 0xf6c26d4d6f8516 0x196c3bc89409ae3 0x132458086428ef3) (w 0x24b4486871b0eee 0x35ce3c186409603 0x200a6bac5770bc5 0x8c4074d77874a)) (q (w 0x18d26bdc8131af3 0x10b26bec65b0ada 0x289a6bfc92d0df6 0x255a02ec05d00c2) (w 0x3c3dc4d81894e 0x1f2400487c9001a 0x3400487729b07 0x78a6c2c8c5001e))) (q (q (w 0x213a6c3c00f0012 0x1f9a6c4c8910412 0x67c49b8d8b825e 0x8f435b89389b1b) (w 0x363e2b98b948d6f 0x364629d853d0bb9 0x1d4a6c9c6170c71 0x50c6c54753847a)) (q (w 0x40c07987c29b17 0x212c11e885a9b2b 0x4e40a187d69b2f 0x143c28888029b33) (w 0x367609887de9b37 0x1ef43ff80f510cd 0x1eec07a88509b3f 0x24bc49b4da19b2a)))) (q (q (q (w 0x243814da384f6 0x3696460800d001e 0x164268dc00f1a35 0x1f46d14da787b6) (w 0x338e67186589b47 0x36a6430820911b9 0x30526d5c465199d 0x119426b8a2707aa)) (q (w 0x36be32e87889b5b 0x9f413c80471985 0xede09783b69b63 0x9e2697c2451a5d) (w 0xa241bf4db38466 0x36de15482ec9b6b 0x26d2210c4210ba5 0x82446b4db9811e))) (q (q (w 0x36ee13e893910b6 0x36f6332866311d5 0xa726dfc5a91ab5 0x370605b80b3045a) (w 0x370e3e581b71019 0x130215fc2bf0c01 0x1c4c2654dc5890e 0x9bc13480b68e27)) (q (w 0x50c03e819e9b8f 0x372e32f86449b93 0x37364508a410861 0x16d26e7c23d1b45) (w 0x18445eb45b58e8e 0xd3457947478c0e 0x37465fa876695e7 0x184a6e9c0470485))))) (q (q (q (q (w 0x9f26e8c2d71ba2 0x7fa6e9c2791ba6 0x7fe32086070c22 0x9e413d80170419) (w 0x176c31986408c23 0x375e03a89fc9bab 0x184633786a50c21 0x281a548c3fb1521)) (q (w 0x25c4e64dd988d6 0x377603a8af49bb7 0x324a6efc73f0b1d 0x89c5ca4de187f2) (w 0xc8459485929bc7 0x199a594c6cd1392 0x15cc31c4de5827e 0x1a7e34f8b429bcf))) (q (q (w 0x2d0e2f08597086d 0x178a6f4c12f0fc9 0x15044c7c8a7131e 0x16a46ef8dae9bd7) (w 0x315e62b86589bdb 0x10e26f7c1cf0a35 0xe446e64df1968e 0x6b44ca4dcd9552)) (q (w 0x37d61f785a09be7 0xa046b94df78b7a 0xfcc2d04d738eee 0x2dfc28d4df98b7a) (w 0x25941fc868e96ff 0x1e7c64d87e49bf7 0x1f0c45081b90366 0x2b942374dfd836e)))) (q (q (q (w 0x162c2654dff8c06 0x27f4444458b8c8a 0x2fae1ca8bea9c03 0x199a701c5750bc5) (w 0xd844134e0581fe 0x15dc50b4e0786be 0x38262828dee942f 0x2552705c1cf12a9)) (q (w 0x11e430a4e0d83a6 0xb6c16e86509c1f 0x384e277868e9c23 0x194270ac57d0bc5) (w 0xd1c3374e178c2e 0x386634c8ad6868f 0x2fb270dc51d1ab5 0x38761fc88ff91fe))) (q (q (w 0x15c270fc39d176d 0x38862a5854f0796 0x388e1408289131d 0x38962938b651941) (w 0x17844e0841d0735 0x38a6567851b1c4f 0x38ae17f84bd0f85 0x1792716c573192d)) (q (w 0x12f420e841f0042 0x1e7c0e5851b147e 0xa041448287114e 0x38ac4b940219142) (w 0x149c47f485190a2 0x9fc0cc82ec91ff 0x379609d8de492e7 0x3e47024e2b8cde))))))) (q (q (q (q (q (q (w 0x284e11e8a129c0b 0x28fa717c4ed147d 0x38ce28d8e318a06 0xa041448c33114d) (w 0x17c470785f49c6b 0x1a8c3b385211c1f 0x341271bc66f0cea 0x16b46ad4d058a4e)) (q (w 0x148430585f09c73 0x3802305c72503d6 0x19c2700c075011e 0x9e271dc0890106) (w 0x36c1624e3d846a 0x390630e86509c7f 0x9642ed83cd0add 0x2bec3cf456f84aa))) (q (q (w 0x35741cd4e43850e 0x391e6d088049c8b 0x7aa713c4851c4d 0x14143f24e499c76) (w 0x392e19c833f1c2e 0x3152726c5050a35 0x7147194e4f835a 0x228419f87e51ca3)) (q (w 0x3956497827a9ca7 0x201272bc37110a1 0x395c4024e5986e2 0x97413485a09caf) (w 0x178c2e58b9e9cb7 0x8f418e4b9f8bc2 0xc740628c089cbb 0x26421b4e5f8642)))) (q (q (q (w 0x27045e9846e9cc3 0x17fc2fe8c890582 0x1422731c8a10c2e 0x39966c98e1707aa) (w 0x2d4a733c22f1289 0x39a62938b538572 0x16e259ecb3d0b71 0x356c2c98e6b881a)) (q (w 0xc343668e5e9cdb 0x39be11e837f0db6 0xc741908133127d 0x1b4439f8e6c9ce3) (w 0x14743f287491ce2 0xb345a9835f0cea 0x21441718825113e 0x179c433823d0c76))) (q (q (w 0x19442e38a449cdb 0x187c73686010c9e 0x22846ba88270572 0x291670185d510a2) (w 0x19442e3861d0735 0xcfc3f285090ca6 0x2912736c8a10672 0x380c4338e6d1a3e)) (q (w 0x39b61448780948b 0x3992738c2811865 0x81459e4e739142 0x356c2c98279081a) (w 0x2a643c48a0f12ba 0x1f9473988a90a3e 0xce419e833f0676 0x18ec412889f0f02))))) (q (q (q (q (w 0x39ce433823d0baa 0x16e2731ce6310a1 0x164c33a840d0e92 0x283c1528e759ab6) (w 0x22a428f8a991426 0x18ec412889f1cc6 0xa04433823d0baa 0x398e7398283050a)) (q (w 0x351c2e48d75104d 0x15cc5d687810502 0x39ce2e48ad49a8f 0x19d415787671c1d) (w 0x9e410e8049180e 0x1d644ae85931272 0x147c54c8789141e 0x209444f887b1152))) (q (q (w 0x189453b4e77847a 0x2ce650a8b389cf3 0x147c54c8a0f0b25 0x39f639b8e209cf7) (w 0x1d1c2a54e7f8cea 0x181c72f823d04e2 0x178c2d3855f0c82 0xa0c3b788a70bc2)) (q (w 0x19f41408289050a 0x19645c087870eee 0x209444f88a3121a 0xd0432f885105c6) (w 0xaca3a3c8ab10ce 0x30471d86c50612 0x50c4818937063e 0x1b3447d85e70682)))) (q (q (q (w 0x4a452e8e449d03 0x22745b28e01033e 0x228443d88fb1d02 0x149c1718867104a) (w 0x38064288371100a 0x32245efcbdf0bc1 0x1b6c49582811c06 0x149c43388a11c02)) (q (w 0x3a061448b809c03 0x219c7008e83914e 0x39ba700c7471156 0x227c2d385af13be) (w 0xd0432f885105c6 0x7fc6ad49df90ce 0xa14141873f0eee 0xc8460886d10d9a))) (q (q (w 0x7fe11e83410cbe 0x135c0e7845f0981 0x22743f28b930a36 0xdc44028143025e) (w 0x2e244ef81ff0252 0x38044528e6d114e 0x2094450889f0bce 0x219c1a0865f10a2)) (q (w 0x22b43a385411156 0x24346b98b808e8f 0x1d1c68b8e81114e 0x219c45683410cbe) (w 0x2b8c6e647479156 0x37ec4b2868f11fe 0x23fe3a3885106e2 0x1a3c5718b7d105d)))))) (q (q (q (q (q (w 0x2144450837112ca 0x24ac33c8b9a96fb 0x2df445382890b52 0x22ac45688671146) (w 0x19e647f88a50e8e 0x1e7c5bec4f115f5 0x66c09789eb0fca 0x7fc1b888050d1e)) (q (w 0x2144412889f13be 0x7fe433823d0bce 0x1ad4608819b1cb1 0x15040ff88a70512) (w 0x23fc452823d0cf2 0x22b41a0865f10a2 0x7fe3a388ab10ce 0x38a233cc3710d1d))) (q (q (w 0x29e43e148ff83a6 0x1a3c5f589df861e 0x2144450837112ca 0x7fe455874703fe) (w 0x38ca3a3c08f126d 0x37243cf89eb83a2 0x2e044334d179142 0x16f451f4d73915a)) (q (w 0x22846b982810bc2 0x219c4568e8303fe 0x37265718a3e9ae7 0x98c4134dcd9142) (w 0x31cc5a68ab11566 0x1a3c6e68c0b0a4e 0x35cc1b88dfb12ca 0x31ce42881ff1142)))) (q (q (q (w 0x1f942f084e30da9 0x19ec3bb88a71a2e 0x1b4c36682810512 0x197c0a183211822) (w 0x227411e8e590682 0x7fc456885110ce 0x24e236acc73114a 0x7443cf8e4300fa)) (q (w 0x4bc3f284f10a36 0x8f448486cd0642 0x32245cf88269ae7 0x15041b485291566) (w 0xa04144898f114e 0x22846b986db1256 0x219c456834110a2 0x380663988a503fe))) (q (q (w 0x354a714c65f1555 0x263c2f0851f0b4e 0x24ac1408289114e 0x22b432f88a91c52) (w 0x31cc45281ff10ce 0x354c7008e589aa7 0x304236ac8510daa 0x1a3c0108e5114aa)) (q (w 0x388c49c40219142 0xc846e6819b0a82 0xd0436d89090d9a 0x22b4452823d0042) (w 0x275252ac965100a 0x17846b6854115c6 0xa0414488a7131e 0x22844b28a551256))))) (q (q (q (q (w 0x22b4452823d0042 0x7fc63986d506e2 0x1f0a010c85110ce 0x307c18787e51c16) (w 0x1b5633181ff9142 0x198c0108e3503fd 0x24320ffc8671156 0x38ec642498f8cc6)) (q (w 0xabc49b86d513ab 0x24b454f867b054a 0x198c412889f10f6 0x255236ac143047a) (w 0xc3c3f287c303a2 0x368c1bf879f067e 0xe6a52ac6631142 0x322441385818b02))) (q (q (w 0x29142e4852916a6 0x229c2f085e31322 0xa0414482850506 0x228436a88a914aa) (w 0x1b6c433823d10a2 0x22ac0ff88a5131e 0x7fe4288e590042 0x2aaa36ac2c11781)) (q (w 0x1f0a4c7c8ab0cc6 0xcfc18787e51bde 0x277a522c66306fe 0xa0414488a71322) (w 0x2274277898f148a 0x219c45088ab03fe 0x248c51f41ff8042 0x24dc03a808f1112)))) (q (q (q (w 0x219c4508371100a 0x1f924c7c8fb10a2 0x345c1908a55867e 0x8f41b888050286) (w 0x219c36688fb10a2 0x7fc44e898f114a 0x2aae2e08a3e931f 0x2f0627788a11576)) (q (w 0x22845e08b7b147d 0x31ce7258d729783 0x188c2d38da716f1 0x354e2778a610ca6) (w 0x1f944518ab11c0d 0xc84594812f0a3e 0x22a42928d530672 0x2f04452823d18e6))) (q (q (w 0x263c2778371100a 0x8443386cd1392 0x28fa4c7c85103fe 0xcfc3f2850508c6) (w 0x2ca6450837f0672 0x28fc64b850118b5 0x2ca433288a70b76 0x8443388a11c6a)) (q (w 0x398c6a388a29653 0x22941bf8289114e 0x201434c8d169783 0x2f0419f8e530fca) (w 0x219c010889d0a4a 0x7fc4c786db1652 0x14a46f388a68d33 0x392c1bf8bc10512)))))))) (q (q (q (q (q (q (q (w 0x8443386990c2e 0x7fc4c786db1652 0x228c2af8bee8d33 0x222456a85dd0872) (w 0x19ec49b8075011e 0xc8436886d30e5e 0x3542368c23d0286 0x28542944bef9142)) (q (w 0x228430b872d15a2 0x219c3688e588e5b 0x1cb4454889d114a 0x1994453885117de) (w 0x3152368c0211652 0x20146d1879f03a2 0xcfc1bc8e530fca 0x227411e86990da2))) (q (q (w 0x229401088671142 0x7fc4c786db1652 0xa246f5852886f3 0x2ca41bf8bc10502) (w 0x7fc010898f0db6 0x8741e68cee8d33 0x229c73b82790bb6 0x169c5f78e430d7e)) (q (w 0x354c32987e50e82 0xcf419f833b1c96 0x209444f86990672 0x13bc3a686310c76) (w 0x219c0108379047a 0x263c36d8b29114a 0x2fbc62e469983fe 0x1a6433288a70da3)))) (q (q (q (w 0x840ff837909de 0x198c1ba8d4283ff 0x1a662828a3a86f3 0x1cb60ff867910a1) (w 0x177464e822f104d 0x194c32682df0bc2 0x17dc59842df89de 0x37ec5f989170b36)) (q (w 0xc823cfc9650c9a 0x229411e89390336 0x194c19c88050f3e 0x1b6c48486cd06e2) (w 0xb7c453828906fe 0x1cb427786530672 0x195c010885110ce 0x37742c8419b83fe))) (q (q (w 0x24244e4893905bf 0x1e7e11e8a450db6 0x171c45588a113bd 0x2952412c19b0042) (w 0x1f0c1bf8955039e 0x2e6c3aa830f0dc6 0x32aa3aac2891142 0x22942e08a5f17ca)) (q (w 0x22843aa88a30f3e 0x22ac0ff865710ce 0x1cb4277819b0b4e 0x209445382890042) (w 0x1d561b889648337 0x66e0ff88510336 0x2aec3cfcbeb147d 0x2aaa412c4ef1142))))) (q (q (q (q (w 0x279a412c8251142 0x2c92451ce4b18e6 0x228c5f585251746 0xa246e68825114a) (w 0x20144b286d1114e 0x66c39684ef06e2 0x228401081ff0cae 0x146a010c85110ce)) (q (w 0x37f472b419b83a6 0x24e2010c02103ff 0x9ea367c23d0d9e 0xc043ee46d18102) (w 0xad656c82b48e5b 0x52633686890291 0x1a260d0892f04fd 0x20961c08385092d))) (q (q (w 0xad60ee80c50569 0xd4a451c39d0865 0x1f44a343538dae 0x24261d289f48daf) (w 0x19ba497c29906d1 0xa1c36b494785f2 0x263e03a8b848daf 0x31fa4e4c07d0f21)) (q (w 0x18fc3fe49df8112 0x279e63787ba8c7f 0x20a40a44a4593de 0x368407b87b494ab) (w 0x9146894aab891a 0x2ca604781a095b3 0x346c34bc181ea 0x316e30b89c497df)))) (q (q (q (w 0x288262ec5c11be9 0x102c1c14c6f92d6 0x25be104896e8707 0x31ce14b82991081) (w 0x327610483a50451 0x1ad2689c8cd1a35 0x1e6268bc2870102 0xa1c68dc7af0602)) (q (w 0x165c5ad4d4786fe 0xd444764b5b80c2 0x4c445b4d518fe2 0x199c3a14d538fe2) (w 0x35ce14f87209adb 0x361e44581390fc5 0x315c33d8273126d 0x50c1a0892d1702))) (q (q (w 0x14dc29986349b47 0x373618c827a9b4f 0x227644e810310a5 0x34926eec13d0dcd) (w 0xcc08780970426 0x1ae035818a9a4b 0x5ba16ec2dd1081 0x212a0b7c005000e)) (q (w 0x1b40c34deb8286 0x1ae1b0806a9bdf 0x23926e7c2871b9d 0x1a1c08349f193e2) (w 0x1a1e1e68ba6820f 0x8325d3c2991ae9 0x368a352cc7b0d4a 0x19947364da38cbe)))))) (q (q (q (q (q (w 0x37f615587209beb 0x153a633c20918cd 0x11c3384e01874a 0x224c2d488949c0f) (w 0x1cb639687f49c17 0x388e42783011131 0x321c714c3011a11 0x390e27d86529c6b)) (q (w 0x34004800f0e45 0xaac22785f49c97 0x231c44089129ca3 0x1d405b49139076) (w 0xd9413581869ca7 0x395e1328d1e84d7 0x19c2631c55f18c5 0x171c56a4e59828e))) (q (q (w 0x5160a28e589cc7 0x132255fc23d157d 0x39662278a210326 0x39b60a083e50999) (w 0x8bc737c25d17dd 0x3a0e1048c649cef 0x3a16420800f1bfd 0x37fa6b7cd6f1021)) (q (w 0x8f44704e879082 0x24dc40b4e8990e6 0x23c3ff4e8b90f2 0x37a44334e8d90ca) (w 0x3a3e3a387b49bd3 0x3a1e0078d5f1d0d 0x392a748c0f50fa5 0x343c57f4e4b9192)))) (q (q (q (w 0x3a561d288d89d27 0x299a74bc07d0f35 0x226a687c7c11a1e 0xfe45f64e999c16) (w 0x3a76420897e9d37 0x1712749cd0b1d25 0x25ac4814e9f8b76 0x32245644ea19442)) (q (w 0x3a2e74588bc9d47 0x22f22aac555093d 0x2a0a752c8790286 0x10642f04ea78772) (w 0x10e2754cae91236 0x50c3cd4eab8126 0x6840ce807d0f42 0x1a603480b69d5b))) (q (q (w 0x3abe08a811903cd 0x3ac61dc8ce51879 0x3ace43c823d11cd 0x334a758c5411d61) (w 0x14ec2ab4ea79d4e 0x340048d609d6b 0x2b1630b8ac4801b 0x35863ef813110d1)) (q (w 0x1f9a75bce3b0d89 0x1e1275cca7f1206 0x8bc2ac4ebb8b52 0x78c2d24ebd841e) (w 0xfcc58c8b789d7f 0x20444c4ec1872a 0x8c41ec4ec38f5e 0xf661378d268463))))) (q (q (q (q (w 0x36b2210c26f0841 0xb8c5554d278a76 0x36b62888e6c9557 0x350a6dcc5171b71) (w 0x13f45784d438cc2 0x33be2998cee95e3 0x1a7a5e6c1f91799 0x144c5e0469f8a6a)) (q (w 0x2a3e28a8a8e9783 0x1b5a43ec87d14a9 0x14d459e46d78372 0x7a60f4856e94ab) (w 0x2e7a2b7c1dd13ad 0x145c68549d783f6 0x2e7e2898c9c967b 0x386264ec50f1afd))) (q (q (w 0x143472c4d0b8a2e 0x2e1e3328b868a1b 0x2bc2287c50f1aa9 0x32647134af18c3a) (w 0x275e14b89d69aab 0x63a6bfcb651d81 0x98c5f74e199876 0x35de6bb880c9c4f)) (q (w 0x1cea72cc0f514fd 0x2b3c260473b8ae6 0x3b0609c87f69cdb 0x3b1643484e30fbd) (w 0x6be40881af0fe1 0x66c763c4ed14f1 0x3b2e08781269d93 0x29365268c511cd9)))) (q (q (q (w 0x22ca628c26d19e5 0x242a766c7ed0272 0x30da3a7cd430e9e 0x181c3ea4c378006) (w 0x204472c87f09d9f 0x1fc4ce4e598f9e 0x1ec43ea889b1946 0x21ca768c8ad102e)) (q (w 0x1f3a72cc8a71cb2 0x7c1c641af835e 0x3b144a0438d8a96 0x3b4e5168a349d8b) (w 0x11942694ed588ca 0x2b7e1a58ade9daf 0x1f7c3cd807d1951 0x41064ed990d2))) (q (q (w 0x77434e893f0d56 0x14c429a8d5a8003 0x954168821b0002 0x24e455f832104fe) (w 0x2534507895d047a 0x60a186910d2a 0x362a10dc93b101d 0x200a34ec12913ee)) (q (w 0x13bc48b46ab9a1e 0x36646c588069a1f 0x3b760f18cf29db7 0x9e23dcc30f0f71) (w 0xdc44084edf8512 0x306e0498c1a9dc3 0x1ac0c4835f001d 0x38c01b80390a12))))))) (q (q (q (q (q (q (w 0xde22d8600801f 0x135a035c1cd0309 0x2794093445b89f6 0x7ac00a8e0693cb) (w 0x3b8e27d87f49c0f 0x17d2772c33b0565 0xe6a773c1dd03be 0x97c5e64ee99546)) (q (w 0x28ca775ce9f13fe 0x10c41c783970832 0x2d1c2184eed95d6 0x7ec14d8c989ddf) (w 0x93c49f4c9983ee 0x35c06c86029de3 0x13561f684d481b3 0x1e7a779c1151b55))) (q (q (w 0x3474407479f9332 0x385c0b58c11047a 0x1e4c0d682870f3e 0x1e7e278851b03a2) (w 0x13c43cf817f0a35 0x1e7e09487ff189e 0x82608cbc519f1 0x1d541b8879f0a2a)) (q (w 0x5ba3cfc4a906da 0x1e7e3cf836d06e2 0x229640785151149 0x1f9267ccd6309b1) (w 0x37a443388a713a2 0x26646e448678a2a 0x1ce24e8c37112ca 0x1ce632b8dbf0b52)))) (q (q (q (w 0x205c70989591649 0xa2452f88a50e72 0x147428a88110802 0x842af85790ae6) (w 0x84c1de855b0aba 0x25944cc879f13a2 0x19e4254836d06e2 0x201c28b888a8e73)) (q (w 0x12a439c479f9b36 0x274618787b48e73 0x27426cdc47d08e1 0x2a841f68dbf94f2) (w 0x1ce44d889651332 0x3726010851506e2 0x37226dfc5151b7d 0xdc46274dc986da))) (q (q (w 0x2f24329895b02fe 0x28d4515862f1a66 0x29a44d984a1094e 0x11946608d671472) (w 0x372408c8739000a 0x33061f68aa094d3 0x4642538ccb0736 0x34ce27789691b92)) (q (w 0x145c448874f1129 0x18144d78a1f05f6 0x313c0e8817f14c2 0x169c20c851b09b2) (w 0x34cc51a83951662 0x372439c84ef12d2 0x1dc217dc52914d2 0x242c28f85a9196e))))) (q (q (q (q (w 0x232446a8d450ac2 0x234446088c5119a 0x1ce46608771946a 0x2cc66e4852914d2) (w 0x313e4058517111d 0x226c2d482890e9d 0x145c44988951432 0x145c448474f93a2)) (q (w 0x12ac3a74cb7901a 0x1d3e65b8739135e 0x1d3a699c1b70f81 0x29a46e482fb1662) (w 0x145c44a42fb8a52 0xdb417d474f9022 0x326451a42fb86e2 0x372455083ed124e))) (q (q (w 0x1ed428b87c094d3 0x32660ab818c9663 0x2cc439c830f135d 0xbec5348dc90956) (w 0x14942ae42fb86e2 0x84c58883bf08ca 0x28d217dcdc905f6 0x29a62328a2d1366)) (q (w 0x313c12583f90b45 0x2e822d1c1fb0a7a 0x168c51a8a2907e6 0xbec534852b000a) (w 0x2e861b8836d1b92 0x7d417b836d0595 0x396c1254de98b0e 0xdb4709c5e10b42)))) (q (q (q (w 0x28d41f98de900a6 0x156c22c84a70a76 0x2e841098b11077e 0x372408c82fb14d2) (w 0xbee39c8007000a 0xc3c3e24a698cf2 0x37264e885111743 0x12ac39c8de99356)) (q (w 0x22c217dca6905f6 0x28e239cc80b0a22 0x11ce0038ccb08e6 0xbea534c0071c31) (w 0x170456842fb86e2 0xdc44054ccb871e 0x258e4d189629c33 0x10ca77ac9a31cb9))) (q (q (w 0xfec26c8057078e 0x1d44b1816a9def 0x10dc26e84ef09e2 0x1bb414483fb1dee) (w 0x8428a84011022 0x1b5417d88a506da 0x2f9c3aa83710a52 0xbc430149638eaa)) (q (w 0x13b44cf4ef788ca 0xbec77b8a2303ca 0x119430186d51366 0x1bb428b86969def) (w 0x3bdc17883c48d2f 0x3bde23282fb0c06 0x3be640b85171135 0x26cc77b8ed30a51)))))) (q (q (q (q (q (w 0x20aa4b1c96308ca 0xda415c6ed0a22 0x14443da40378c3a 0x12ac6f44ed38f8a) (w 0x19e477bc4a91bd3 0x1bb233cc37112c6 0x2042376c9490a2a 0x26c24a4c8a70a2a)) (q (w 0x25945f589991b7e 0xdb40108a3f0d1e 0x19e44b28beb1332 0x13ac23849638d1e) (w 0x1ee26dfc4db09b2 0xbdc17d87690222 0xbec0f281e112c6 0x288a3dcc9630952))) (q (q (w 0x119c64983c507da 0x13bc4b487b9022a 0x288a3dcc96305f6 0x258a22ec4a708ba) (w 0x1ee42548a239bd2 0x241c31a47b992c6 0x37a62b086570efa 0x37a4320836d19d1)) (q (w 0x254c2d486570c0e 0x195e17d87730e46 0x1c0c32b84a90ed1 0x258c33c82fb0e3e) (w 0x272c46846578f72 0x232446688c511aa 0xf6c1f6845d1182 0x324c276877099d3)))) (q (q (q (w 0x119c1e284a919d2 0x19e417d8657022a 0x372232bc7b912c6 0x1dc632b89630956) (w 0x195c3b884a91355 0xfe475f465792c6 0x343c59546978d2e 0x4542338a2d078a)) (q (w 0x19e429582fb0d2e 0x98234bc65712c6 0x20ac08a845d07de 0x195c34b879f0e72) (w 0x258c33c852b05f6 0x195e277892084c3 0x26bc255830f1661 0x258c13086570d2f))) (q (q (w 0x98232bc9630952 0x280c1cd47399242 0x37a45a0477192c6 0x231446a8d4511a2) (w 0x1e7e46088c9119a 0x12a426e86790ee2 0x13b413083fb0cae 0x1ce64b1873909d6)) (q (w 0x28d43b8c3f509a5 0x145c44b47b98936 0x203c28b88929057 0x20ae41588128a2f) (w 0x313c13087b912c5 0x1d5c48547b98e72 0x12a44d7860719b6 0xbec3dc83c5088a))))) (q (q (q (q (w 0x195c77c874f12c6 0x32dc28b86791056 0x313c32343c58e72 0x1ce44b183c50a2f) (w 0xffc2958b6c878b 0x2c6413083c50cf2 0x14ac1e283ff0cae 0x12a451182610cf2)) (q (w 0x2f6c394426192c6 0x23146a2851f1396 0x281453043c5919a 0x13bc59f81f904da) (w 0xe5420c8b788caf 0x9861b882608cf3 0x1ca6010851513a1 0x28fc53c89b106da))) (q (q (w 0x1ce63478ae31332 0x12a425084a71dd1 0x1d5e27789690e9f 0x1ee6218849909a5) (w 0x16162c2853b1845 0x12a425385190f72 0x14643dc482b8eae 0x20ae130882b07f2)) (q (w 0x20be576853b105d 0x28ac29c8bff0b45 0x12a425384ed105e 0xdb43ab882b0a36) (w 0x1ce477b82610e72 0x57c56e426186e2 0x1ce613087548b47 0x1ce43aac4a90d2d)))) (q (q (q (w 0x1ca2130c37104c2 0x1bb464983ed14f2 0x266417d89b11242 0x1ca6347896506da) (w 0xfb44908c930dd9 0x1a3c17d8729147e 0x1002394c9651332 0xdb414488670d6e)) (q (w 0xf6c03a89490b52 0x297c2188439114a 0x13c40b5839b075e 0x137427784ed09d6) (w 0x25944cc868f0e52 0x37ec218416b84c2 0x13ac1cd8b89075e 0x5ac39484ef09da))) (q (q (w 0x9844b2868f1332 0x1ca675a8c3c82d7 0x2c3a0b5c37102d5 0x1ce629281e71d5e) (w 0x3aa405783711d4d 0x2f6439c891d0a36 0x129c51a8c1507da 0xee421c805b0952)) (q (w 0x150417d8ce51236 0x5aa130c16b04c2 0x29ba130c2610d2e 0xdc413042fb8ee2) (w 0x25920b5c16b0952 0xfb451a42618eaa 0x5ac28a85fa8e73 0x1ee46c887388a2b)))))))))) (q (q (q (q (q (q (w 0x23541e288d08eab 0x3ac439c88c11192 0x1d5425487b90a4a 0x1ce43dc43c584c2) (w 0xf1613083c512d2 0xf1452f8499122d 0x145442843c584c2 0x1d564d8851582d6)) (q (w 0x26641308beb147e 0x2bc4cb4261878a 0x144442943c58872 0x3b4a288c16b0ffa) (w 0x144434784ab060a 0x28d2288c2611356 0x16f451a475787de 0x129c3ab891b1466))) (q (q (w 0x1a3c25485108ee3 0x1ce434b426184c2 0x98423284d31366 0x2a8437642618eaa) (w 0x14464b289211926 0x144234bcaab1c8d 0x12a44cc89651ac6 0x3bdc347426184c2)) (q (w 0x145c130c2610a23 0x1a3e32382608a2f 0xe6a376cd910c8d 0x1d5625484a711a2) (w 0x3ac448d83f90a49 0x13743cf8a348f73 0x12a413084ed09de 0x1bb43dc852b1656)))) (q (q (q (w 0x145c27684ef0952 0x26cc347451784c2 0x145428bc51708ca 0x266451f85171362) (w 0x98613084ed0a2e 0x145648d841715d1 0x296c5648c351631 0x98613085108a2f)) (q (w 0x12ac4f7816b13cd 0x1a3e636885c8a23 0x7f40fb81fb1c69 0x146028806e8ddb) (w 0x1e3a037c36f10f1 0x3b545fe479f837a 0x29123dcc4a112d2 0x117c537482b8956))) (q (q (w 0x724522482f872a 0x9840b5851b10cf 0x29e452248a59456 0x6ec0df8790922f) (w 0x258e1b788769293 0x3b723cfc79f0f65 0x1f6c428496583de 0x1446452816b0a22)) (q (w 0x1bb2452c30111a1 0x79a288c51102d6 0x2592376c529199a 0x57c5ae496583ce) (w 0x213c17f87c09333 0x144e42885131357 0x14440b584bb1489 0x26be1a8894a8a23))))) (q (q (q (q (w 0x14440b584a90a25 0x2142289c2610392 0x5ac3ed89b18952 0x69467c416b8a22) (w 0x26fc289816b0a32 0x2e92130c51104c2 0x8bc5dd45138ae6 0x8be2f0859d0bba)) (q (w 0xda23edcd91184d 0x363c2b98559044e 0x146c4df8a2a9397 0x144413089d18972) (w 0x574391416b82d6 0x23241cd415982b2 0x986515882e82bb 0x2b2a288c3bd13f5))) (q (q (w 0x25243cf48c98b76 0x1ef40dd87de8f3f 0x27ee76088bc9293 0x280e3e784410f1d) (w 0x281632d865d11d5 0x288e0dc81b30f21 0x132252dcd231021 0x1f9a530c16b0286)) (q (w 0x1fba56ec8070366 0x6dc3d94b0f8366 0x4e41a587129657 0x2c02598c3df02d6) (w 0x4e4580c16b1ae6 0xd046cc8b009683 0x2d7629c8c7c9603 0x29b25b6c16b1701)))) (q (q (q (w 0x1aec13f4b81888a 0x3482613c16b0412 0x178c2f0857f0b7e 0x105c72d8a84986b) (w 0x2d061a58b40987b 0x2912627cd3d1021 0x2c0425484ab06e2 0x22ea580c65f09ba)) (q (w 0x12ac2548b011742 0x23ac18787ce9603 0x2cae0d98b2a98db 0x11145368b5d1189) (w 0x140c458888f1366 0x137432f8b011a82 0x31f618787d49603 0x2c0425484ab11e6))) (q (q (w 0x200c0dc879c9603 0x33363318898996f 0x243266dc6631175 0xc24337490d82d6) (w 0x33a62dd8a3299cb 0x2c0418989611b01 0x26cc5c088c492c3 0x14144b04b81911e)) (q (w 0x5ac3c049619602 0x197c33188f29603 0x343e18787bc99f3 0xdb45224d3d90ee) (w 0x1ed40dd87d69a8b 0xc044254d739656 0x1e6c729819e9b1f 0x1e0468589250502)))))) (q (q (q (q (w 0xdc43ff81310cb2 0x1f7c1a888651b1e 0x12ac4a4478182d6 0x21e4285841f0f02) (w 0x258443b851912c2 0x35123c0c4a119f2 0x1fda3c0c7810956 0x12ac6b94d0b8366)) (q (w 0x37a618088529b93 0x37ee43488bb06da 0x1f123c0c78112c2 0x197c45e4e478956) (w 0x1f8c55688029ca7 0x1fbc556880e9d4f 0x5ac2638ea707be 0x3ad60478c269d4f))) (q (q (w 0x3b063d382090f31 0xe6a3c0c4a90f01 0x13fc2818b891b22 0x1aee0b586ba89ff) (w 0x3502769cd911611 0x137467c87811702 0x12a46fd4edd8952 0xcda4b0c9611dba)) (q (w 0x3cc5944dfb8466 0x5ac42e88110f9e 0x25845ae8d409dbb 0xafa3c0c7810a06) (w 0x36ca15fc47f0912 0x107454285a10502 0x82442e447f882e 0x3ad4408496191b2)))) (q (q (q (w 0x32c2542c8d910ba 0x177435c851d0abe 0x105c20e847f0b36 0x23443318b8088ff) (w 0x5ac3c34b819162 0x13745c08d808f0f 0x6f43c94b818f02 0x2d746c04cb18fae)) (q (w 0x1e065c087810a02 0x33a2535c16b14d5 0x357c74e4b5d92f2 0x1e0625487809703) (w 0x2262511ca231961 0x5ac0ce4a199432 0x6860b581a0833b 0x67a248c16b0921))) (w 0x5ac0d1419f82d6 0x132e0b584ca8347 0x131a264c16b0991 0x4c782d6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073959),(7,5132014178744612506526785484234889),(8,657604719695413264),(16,14362820694),(17,1094503917570736158),(20,127008760782983),(22,113809588076679),(27,1139544310817661106),(29,900811744359817350),(40,774704908217745549),(41,8892398125847945208020),(44,8043694749126906568850),(46,1094495120404078731),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(52,6493974576207536177291),(53,56825306493165181198278796),(55,138549136425018),(81,113260302041231),(82,1540294300586926150),(101,544757697290793403921059741836),(108,133605830647955),(111,69289822821467210848786354778275029018),(131,118477903405421912725274630),(162,122407096840672632358789126),(164,1825580289944514897476308764278790),(172,8855279415932480438384),(174,1080980472493310064),(178,1058466323049701515),(180,981886983952629915),(181,95),(183,981886983952621703),(199,118211594018951),(205,14765203601),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,1288046537603203086),(215,8855148809893817745441),(235,80273610948643),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,911232676960712175905661231149),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,14362001441),(262,10847144912192706764806),(264,138551150198940),(266,100066833784966),(267,126456052383911),(269,91282533294887394091450382),(271,7302553858654636807934968194465862),(276,38689869460746878073749542),(279,1085497268340801680),(280,128103306305670),(288,13355924648406880313355),(289,10994736881380184383498),(291,38689094629935189449990173),(292,100616858067082),(293,102266125508746),(304,73450877644756344293146824),(309,5111711970866114490478215791067284),(336,11585118260682304167978),(344,11289668611578937106450),(345,11289920813158069854226),(346,282270278373146871828672757766),(351,1094496219781619895),(354,837769598330101906),(355,1089973376620331187),(356,1089971177462849682),(357,1089973376486105234),(366,1103507265045233832),(367,13356375013869389955087),(368,1058472920723611849),(381,8634067138824709456011),(385,1058472916629209118),(392,74957828277907669257617432),(397,7505387856700126030729720984199195),(404,1139540462862295195),(405,65894353330339971014918343),(406,6973675491067398676618),(407,9187577560622870315190),(410,136350045495326),(418,125355064271001),(419,960671695881713977011655163933),(425,2515266397298923014271456770277404),(435,9298244509316563935374),(436,136905372336297),(444,13577348635934797389885),(449,262471398731836522570574807046),(451,29922832695026112912244742),(454,487301631484064890391735115939970007236679),(469,12027664488512367419398),(472,113812943519879),(475,86441664356074460052430873),(481,136351656951838),(482,7637843856559558606982),(483,126458200121478),(489,9187577560622870315189),(492,130302598029450),(494,2028466291749516073564784185065478),(499,12175256455500821782538),(500,12175328513094859710474),(501,12175328519691929477130),(512,12281397278),(528,138554573168781),(538,113813011087375),(554,12470404365078758055954),(555,12470512451469814947858),(557,1139531116342124698),(558,8412683685344585105555),(561,1139539913106628796),(569,8929206034605582499975),(575,8892389110950228975654),(581,918845935957803149),(584,188022327492678),(593,136904500240588),(599,125358755643545),(607,136904500150425),(611,1558296054712647754),(612,1558296054712647706),(613,1558296054712582170),(618,8117553796213210980506),(639,9298244509318174711965),(644,1139536064882999453),(646,856757874586225719177164103711),(647,12765628834750780792858),(648,8671010166567827783815),(649,9187564043226314358990),(650,8634116679520659103951),(651,5111781311830805532666432163913928),(656,194620672491619),(657,194621209395299),(658,16242262243),(660,15705358563),(661,16242229475),(662,10551929453568162258970),(682,8523418197380820164758),(692,2454431560583041301546289728946210),(694,2535600816102142132265419658395682),(695,2028404386284037923462673126735878),(696,13282196226605859799080),(704,8892380107599735521449),(705,86871082917903),(706,76171477306278366437531848),(707,1117024664621220008),(709,517286689427102108695301729244003095109658),(721,990912328303370379),(730,14905473674646081077292),(731,2515288693821595256373964144181282),(732,13429788193594314162220),(738,1062978719843827884),(743,1080994218401956012),(744,9298244509318241878237),(745,1135039063399170220),(761,1878064824006098994),(765,100066162319390),(773,549957784193497929607120731413282958934050),(776,50180425894264476946820392258879422498),(777,13724918087124272185396),(778,13724936103172250435636),(784,14698152093),(787,9335156008563756302517),(788,9335169527061367193780),(789,626472622208523650349258932396),(790,138554908754100),(791,1135043461982617780),(799,927841589400092687),(803,125359158419671),(811,1139547061408719021),(812,28992077918),(819,14351864145614343323654),(820,120410415939723),(821,14499438098204019736582),(822,14647012050793696149510),(823,14315123789751604543522),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,8929291605748087439565),(829,3514655),(830,3547451),(831,3121439),(832,2269453),(834,1139547611231568050),(835,297140974715045566830390820916),(836,28411306458600357314609166),(838,3416349),(839,1080977172481572918),(843,7896026205551489114135),(844,16979845277),(845,3318049),(846,626466576398653769611267530779),(847,277331515939561726010775109666),(848,14794739135668052885538),(849,3187043),(850,2069053383902744706177133699153926),(851,990912328437547147),(852,3186987),(853,5801279234161443803774831741747232),(855,14647165200672710262850),(858,4722636725238385344526),(859,3984978645767281836046),(861,2482304),(863,3547439),(864,3186995),(867,3383643),(868,3547447),(869,819743103380324406),(870,3383611),(871,3947873480190300733454),(872,1360130521396756497),(874,1094498968963309715),(875,4722789854222047428625),(876,80273610948709),(879,3088705),(880,139104060407925),(881,3547457),(882,5940563244597837381766),(883,2028448957264014187361744988487686),(884,3318099),(885,14942313105852063088706),(886,8634098657421608239242),(887,15052993570294320398402),(891,1508763056686776390),(892,316940156329556390618482655263),(893,3514703),(897,1035908187906162790),(899,14765252753),(901,3449175),(903,3514711),(905,232760536037143348928926007322),(906,3416411),(909,3514715),(911,1089951383434608754),(912,4722789854223926706202),(913,1080944184179867760),(916,1117024664487215302),(918,136351656935452),(919,3481959),(924,1026941125993816267),(925,136905372786737),(927,3481963),(931,10551947481162623221791),(933,702641815480746012),(935,1139543212312789207),(936,1139544862318485724),(937,3984978645767349035034),(938,118211728736376),(939,1058471271187734731),(940,3416435),(941,3449203),(948,1116972981198831736),(950,1094503917638443206),(951,3449191),(952,9150670557278052737231),(953,1053922586415644778),(954,1090000867430719627),(956,4612231017210527318076),(957,576508585757302815),(960,1094496220117393614),(961,16174678125),(962,4722929496601989464156),(963,3440768),(964,28455207006),(965,4722884453457749270607),(966,113813212414112),(971,1544791853705740358),(975,85772108693537),(988,76473708734152728647491784),(1005,9298280541963685626060),(1021,111611974123661),(1037,819735405792378934),(1039,837749804301860922),(1041,8633787858466026315806),(1042,1540282755446235158),(1043,963869287847886934),(1045,16644759734),(1047,8966171583096624423118),(1048,7822338331537795268742),(1050,63145348290971402350547985950191345693),(1052,1099011915446534354),(1054,37783396497502685851615326),(1056,1026919683100868776),(1058,13758627997),(1060,1135006073687965820),(1064,14362787926),(1075,136351656976543),(1086,539769060099315557196938428422),(1102,8043744286519219970071),(1105,113813010628679),(1106,16644874295),(1124,76473450479738995181469900),(1146,13429788191944845393964),(1147,196819561537571),(1148,1360113478563782673),(1149,3383583),(1150,2629919),(1151,1085492866334269585),(1152,563001633689305117),(1153,10551947470165694996502),(1154,2941215),(1155,3449209),(1156,13208332681419566997559),(1157,1693419988130340967),(1158,3383424),(1159,13893189647),(1160,544999334170386526),(1161,594245071879327059109264850984),(1162,932325396946477086),(1163,136354744336566),(1164,13893189703),(1165,127008023109834),(1166,74962256293719262832951494),(1167,118211392684167),(1168,120960977592459),(1169,129206509478030),(1170,3547423),(1171,118211392708743),(1172,1360143716006101034),(1173,1441220604195110944),(1174,28723642462),(1175,136905372278929),(1176,1080949679992578107),(1177,13892698183),(1178,13892116495),(1179,10551947470165694996494),(1180,1360145915297792014),(1181,91280762281327490861613070),(1182,1094477525801844870),(1183,282280554095039643588122443794),(1184,14020088512500852293692),(1185,38687840102695747849551898),(1186,139104396075240),(1187,14315123791400871985186),(1188,837755302798901281),(1189,14020088508102268911676),(1190,3416379),(1191,2580767),(1192,1540278906819895327),(1193,1134987379708313724),(1194,139103523045529),(1195,139103523545288),(1196,1139531116141191322),(1197,16980336800),(1198,3481903),(1199,4722636725238116909070),(1200,1080990366620844071),(1201,136350113136698),(1202,9298240006262598221958),(1203,777500098112323837167787278395),(1204,16980418780),(1205,2810143),(1206,28412966809682179250143254),(1207,4722830405312002261006),(1208,188569465700366),(1209,767614100285683726121861111835),(1210,1139536064883155144),(1211,3416445),(1212,16980418748),(1213,16309330098),(1214,100066228912182),(1215,1139547611231699122),(1216,1094504467595583658),(1217,2842967),(1218,1134993976173994014),(1219,136350046101534),(1220,9298280537558256320614),(1221,127008023109774),(1222,136353804197974),(1223,10552181672741024563231),(1224,139104395829424),(1225,8892371088853662244999),(1226,1310813),(1227,932353985121222790),(1228,1058466873409265803),(1229,8412670174545434951840),(1230,3210048738393644539918),(1231,990912328639307915),(1232,8486484121853924925523),(1233,138548934582331),(1234,1035930179346415677),(1235,1089973374874959933),(1236,1135035759427665981),(1237,113261912719438),(1238,13208413754460270542886),(1239,14020088508102268911645),(1240,16711598166),(1241,16309330130),(1242,28411527819529241829228558),(1243,132506722082989),(1244,16174620839),(1245,8486340030308973068315),(1246,4722789838828884639758),(1247,2040037),(1248,16174882992),(1249,3481969),(1250,9003105606939157643476),(1251,1139539913106604205),(1252,702640708787601423),(1253,1121528813870399670),(1254,127007485706375),(1255,16174678121),(1256,16711901344),(1257,1035947773277192231),(1258,247607957051781775102520213519),(1259,1121528812594897041),(1260,2028404384168011861222355525255174),(1261,264949393987766173110248816646),(1262,9298275992726473170974),(1263,122407096840658888262115343),(1264,1360145915297710094),(1265,16175136877),(1266,50780788071051228687237254),(1267,136351656902710),(1268,136355146186807),(1269,136904499765393),(1270,13651153631026661179442),(1271,16644243511),(1272,1117021362931564587),(1273,990912328639144095),(1274,1612345298024710199),(1275,9335079442422691332250),(1276,129207784136843),(1277,9298140883638609731611),(1278,129207314800782),(1279,1139543212648317098),(1280,9335079442422691348680),(1281,1080947483116953624),(1282,136355549028477),(1283,990912328639144083),(1284,139104060407989),(1285,11585073225236054728730),(1286,1630362445917274171),(1287,3416427),(1288,127007486189710),(1289,4722848419710847377458),(1290,132506990731465),(1291,9335137998015349260457),(1292,9298276038911934242894),(1293,1058466323049865370),(1294,1139547609218121885),(1295,16107307057),(1296,1540294300586926102),(1297,86871888756769),(1298,1026938926433665174),(1299,1094495120404332698),(1300,129207314784410),(1301,125359158419656),(1302,129207314825421),(1303,118211594215559),(1304,125359158296776),(1305,9150670557827942875336),(1306,15302582476),(1307,851282596235452572),(1308,968389382498336903),(1309,14765252765),(1310,1026941125658214554),(1311,16711975116),(1312,125358554316999),(1313,120410617782426),(1314,16644489368),(1315,986402131606552718),(1316,1914089222441615402),(1317,233649442471950),(1318,74962034874235885305725080),(1319,139104060407869),(1320,16980476117),(1321,120960977641674),(1322,307042983687456028022492430370),(1323,117661570228358),(1324,1139539913039519931),(1325,1080950781651836958),(1326,1094498968963555482),(1327,129207314800838),(1328,12765561280206010277919),(1329,118211594494102),(1330,819734300642762767),(1331,10551929440923711389721),(1332,1089990971020664967),(1333,576511335945879578),(1334,4722848418613416312911),(1335,8634067138824709456076),(1336,13356005721448725102666),(1337,7342524800849396482188),(1338,136905372786864),(1339,9335151511563211866284),(1340,15302492313),(1341,16174096433),(1342,104576695564619044209549341),(1343,86441664356061815668711446),(1344,1040449725517127830),(1345,932353985725317264),(1346,594280738806936855076787576874),(1347,1139539913509396685),(1348,1139539913509298381),(1349,1099011914909311159),(1350,34759975013172765759053838),(1351,3210048751038095417370),(1352,120410415964299),(1353,1085494518957400233),(1354,1139547611096924190),(1355,38689094625413994817773590),(1356,27918336094),(1357,15200693646216236204092),(1358,1085497268340605101),(1359,4722789853673566847002),(1360,13893189767),(1361,76473708761179824573751496),(1362,1802273),(1363,1950088878576943126),(1364,1035945575932575944),(1365,711652309847171095),(1366,12765709898993713274909),(1367,13208413754460270772294),(1368,1121523315976364201),(1369,1121529913046130869),(1370,73450914556265487358607560),(1371,8560329705974331457736),(1372,1040455772629557383),(1373,1139547611231781084),(1374,129758144356491),(1375,11585037213481465954335),(1376,1058472370632253645),(1377,71032878431571747421151432),(1378,9335174031211019157671),(1379,1121529911972389045),(1380,9298276039463033012434),(1381,8707921672962785788108),(1382,139104530301141),(1383,1745056),(1384,1139544861982884040),(1385,103915862712458),(1386,136905372827879),(1387,10551893412126692425745),(1388,1085496717980688557),(1389,1414199006430904346),(1390,981871590655082529),(1391,11585118260681968443421),(1392,1414162721943052317),(1393,1035948325181448397),(1394,133605831123122),(1395,34760417753075173089165338),(1396,8634116677871190270156),(1397,1053962173465329862),(1398,1135039612953886924),(1399,9335151511563212128460),(1400,9335147007963584700620),(1401,15089999657227509891106),(1402,13892698187),(1403,16617114724944771795730637837180223498),(1404,14020102025498287898653),(1405,14765236369),(1406,13758603409),(1407,4722789838828884672534),(1408,70372771102752),(1409,16617195862012035674647215093927985158),(1410,145657470096019569166547312004427082432546),(1411,10551947485558790660121),(1412,76171514199766513923948765),(1413,1139531665762771132),(1414,9335137995815588044944),(1415,1053928081825472543),(1416,1040449725516931207),(1417,8486466158039729242251),(1418,579425459663930110101102878920),(1419,70730646931632093518201032),(1420,9298240006267967611082),(1421,76171292834334579537576138),(1422,9298240006267967471818),(1423,34760602292582301121044559),(1424,10551929440373620023313),(1425,2535581007851665260734022372622370),(1426,626472924366164552817562976456),(1427,120960977616923),(1428,10551960991959693385750),(1429,85772107784223),(1430,12618090917005437362255),(1431,1139543212648267957),(1432,309517351981630540618521722909),(1433,3039579),(1434,1062978719844114637),(1435,7383693401798483610300883088785451),(1436,76473450484245344258850973),(1437,1139543212715376813),(1438,576504185160458262),(1439,1139547061408858332),(1440,73446966471072129072193565),(1441,8892389103251701981326),(1442,1085494518957662409),(1443,132506990485703),(1444,623996742166823858302160109778),(1445,12619077196526933065735),(1446,1094504467595583690),(1447,1139544311555875029),(1448,1044962120432017577),(1449,1139544311555612853),(1450,76473450488742895968469198),(1451,14905514202091300945954),(1452,127558852821063),(1453,130305953980587),(1454,76473708761182573486997692),(1455,168229171781655),(1456,916177787583101432530488442964),(1457,222108463186019),(1458,1085496717980950733),(1459,13318999609771288756258),(1460,1139545412074275037),(1461,8892371093253520957623),(1462,68723436552224),(1463,1058470172011749515),(1464,127008761258150),(1465,1135043461982617789),(1466,73450951463264434129682638),(1467,139104396075209),(1468,8929215044004330766538),(1469,1090000317138518221),(1470,14698127505),(1471,1441272835628040240),(1472,76473745663674068514472104),(1473,12618090908207934595091),(1474,10551929453568162258958),(1475,63140865400599605772963154063977316386),(1476,1135039612953878729),(1477,111838699131638170830815314),(1478,9335169527061703000269),(1479,599233709292125307270466224332),(1480,1414224295265525810),(1481,1026942225773822109),(1482,1044962122311057576),(1483,1139544862318362829),(1484,132506923630797),(1485,1657391190910009447),(1486,1085496717980852429),(1487,38689869460746877604061239),(1488,119856968966234),(1489,1121523315976560841),(1490,1044962122311319758),(1491,132506654679185),(1492,1094495670428213395),(1493,3357699279667662995482),(1494,139104932921525),(1495,1139539913106481325),(1496,1139547609687875765),(1497,4722888963654916227154),(1498,120410281820243),(1499,1612416766616059942),(1500,1139540462862180509),(1501,97318256050320),(1502,129758144053347),(1503,1139531665762648237),(1504,10551929466762301792281),(1505,76473745663678469782593736),(1506,139104597278893),(1507,208915598639157),(1508,130306826453197),(1509,9335174031210213761239),(1510,9335169527061702738093),(1511,1914087023150121030),(1512,626472924476876542457211945160),(1513,626472924476876542457144828104),(1514,13097638680886774136866),(1515,282282369181081190045405478946),(1516,129206509478086),(1517,13892149319),(1518,15237942913235048685655),(1519,8892389114798990229680),(1520,1044962122311327951),(1521,126458200187082),(1522,129207314849999),(1523,1058472370967855311),(1524,103915392950410),(1525,1089991520709894349),(1526,1058470170803519626),(1527,1026919682631098536),(1528,132506990256273),(1529,1103511116020621519),(1530,15089945614031377539106),(1531,8929215044004330725581),(1532,8412701696994047139994),(1533,13651153627726985224245),(1534,76473708765686172980248776),(1535,129207784562827),(1536,127007486197961),(1537,1058472920723677391),(1538,2535600817311215543840439949131810),(1539,255045873673483131460744527882),(1540,34458075451054093767082002),(1541,1121529363424829642),(1542,1612398074985767010),(1543,100066833784975),(1544,9335151500564874297500),(1545,13893156879),(1546,125359158288584),(1547,1441220604194979857),(1548,563001634427650090),(1549,129206508986507),(1550,1121529913046376658),(1551,4722789853673432547357),(1552,1094495119531794579),(1553,1135039612953886923),(1554,9187564043225576104141),(1555,576517380843585550),(1556,73753441168080973772538068),(1557,1139540463399305416),(1558,1139543212648333516),(1559,86441553801713007995387935),(1560,113812742193227),(1561,139104396075184),(1562,75264524660099074420359198),(1563,1338782651207984607975840436797446),(1564,1044962121035997319),(1565,133055538421906),(1566,1085496717645291693),(1567,837767398367150230),(1568,1085494518957547689),(1569,100067437764751),(1570,136905574113449),(1571,1067471323348459725),(1572,1121483178768482438),(1573,837768498281513018),(1574,9298276039463032750258),(1575,8855491084563197567006),(1576,76171182140359338062487722),(1577,1139543211507310793),(1578,139104932888736),(1579,4722789854223926640666),(1580,8892375604000712196296),(1581,76473745663672971553325268),(1582,1139539912234213546),(1583,1139547611097432269),(1584,963152109616575732607795412998),(1585,1612416774937829414),(1586,13208386729564038815782),(1587,13208337187767973437495),(1588,614091710584585833374241325254),(1589,2150183023526277184971203076702218),(1590,136355549216880),(1591,1292596321081548822),(1592,1080963969751326737),(1593,8892357563211104788625),(1594,995408229805039670),(1595,114852675792881974466011165),(1596,224308023345251),(1597,1747451634491203618),(1598,138548666663033),(1599,122407096840658888262115334),(1600,125359158263965),(1601,1639378441600868396),(1602,1819509228529131554),(1603,819754099772031030),(1604,16309305557),(1605,133606435250389),(1606,119861130453138),(1607,262466865186225991416331493382),(1608,282280555164959807612756787240),(1609,120960977551507),(1610,1139544860908757149),(1611,1121528814138884324),(1612,66499000599488434212601996),(1613,125354862911633),(1614,4722776353871411855374),(1615,113260302041103),(1616,73450914551760238463795404),(1617,9298194954321929101383),(1618,132506990387373),(1619,11585118287072999202845),(1620,10551947455322220896270),(1621,8523422699330979070151),(1622,626467483757186866425871523994),(1623,9150666051479267508390),(1625,797222905616375946),(1626,8523328117690885980304),(1627,927828394321231905),(1628,98416425255046),(1629,8966135548799832473746),(1630,114852675792886373519163437),(1631,1094498968963571890),(1632,120410416455815),(1633,16616688737389691836617105506075492358),(1634,73450582456316567458594962),(1635,1040455772025569414),(1636,11806492700365230940177),(1637,1139544861915775181),(1638,136353267327054),(1639,8412701704141543784598),(1640,127007486189734),(1641,1040455773166624934),(1642,8523413693780991590534),(1643,1058470171944542378),(1644,9298276032309361516649),(1645,136354072633434),(1646,129206173646957),(1647,129204025663563),(1648,11031603344631304355874),(1649,576512432571498534),(1650,14315218391732058390562),(1651,118211661652110),(1653,1876080),(1654,8855139785649448001595),(1655,297137347494716228791800496162),(1656,113812943659143),(1657,9298240006267967209642),(1658,1121528813870399654),(1659,136354072313911),(1660,16913465473),(1661,125357950304416),(1662,9335092958170114023623),(1663,8634058074443668545626),(1664,1049465171377447046),(1665,136905372827849),(1666,9335174031210683621558),(1667,129207784546474),(1668,1116991675178483832),(1669,1134992876326101023),(1670,8523413693231168536710),(1671,102264782921786),(1672,8855274911783164182555),(1673,1089970077414260850),(1674,16913399937),(1675,4722722300228375150609),(1676,13355924648408021327914),(1677,136351656837136),(1678,129207314800775),(1679,139104395591853),(1680,810742502202261534),(1681,711647913545687070),(1682,8523328107792261324935),(1683,1094502817254269082),(1684,1094503917571063974),(1685,1094503917638443174),(1686,995415378779332754),(1687,1139539913509134509),(1688,73450730012249808406995078),(1689,927825091356794911),(1690,130307430473931),(1691,1139547611231781052),(1692,8486321992267675230262),(1693,1135026966354985116),(1694,136351925338170),(1695,13651113095330339184727),(1696,125359158386845),(1697,13577348635934797389872),(1698,16644530328),(1699,96723215973965199523151904),(1700,7490215850328657715346),(1701,1139547610761617589),(1702,102814940839966),(1703,1139547611097497820),(1704,1135039057962598461),(1705,8855419025868774957083),(1706,16175046832),(1707,990912328639144093),(1708,1089984369185931377),(1709,1630362445917470779),(1710,133606435250377),(1711,124806650757288),(1712,8043618171433854951451),(1713,1121521666239357131),(1714,9150404784419448447030),(1715,1099011914909573335),(1716,990912328102273181),(1717,123314603015258981706301506),(1718,13466420430076284846086),(1719,1080950781651591198),(1720,120410617364555),(1721,86871888822305),(1722,132506654736553),(1723,8486430102296889712670),(1724,1094501713648107550),(1725,1040418382992457758),(1726,62476251402708055010567875212901515298),(1727,76171255918323485374070989),(1728,139103523545303),(1729,810742502202212376),(1730,1053941280395296874),(1731,8043708243427744768027),(1732,1035941176207327271),(1733,981870484633411611),(1734,708167594684214036332414230542),(1735,102266796187706),(1736,1974501),(1737,139104933011688),(1738,963853886832238615),(1739,1053944579600334891),(1740,711654509138894875),(1741,133055269986450),(1742,6862891406993494630427),(1743,7896044219949998620695),(1744,963870386016215063),(1745,4612109406824099479583),(1746,1035926881885814886),(1747,206716776947813),(1748,1117019163639873575),(1749,8966144560948835467414),(1750,12765628834200420605963),(1751,233104854622302),(1752,411077715929231053555777610326019267510278),(1754,1441222257086529568),(1755,11437247068317056942099),(1756,2914801757321091604502),(1757,91282533493058972573630478),(1758,16644964481),(1759,8929210537655118545042),(1760,8855211862487154671756),(1761,1035914785915191329),(1762,1117027412125221016),(1763,1067448230181216398),(1764,118208104464417),(1765,1711436585126035516),(1766,11142108172536653242382),(1767,3948013091777675517969),(1768,297140974715081604424039538722),(1769,91284894117785883143143462),(1770,7708226811946787259666526789664816),(1771,129207314800655),(1772,1094495670428459155),(1773,127007485730951),(1774,136128068440738034159215693611858126782470),(1775,1914089222441812010),(1776,1058466873409659027),(1777,8560329705972183736487),(1778,117570471193471488694116358),(1779,136905574195431),(1780,119858982232154),(1781,6863008500583537827867),(1782,4612194984015730294826),(1783,66498483964537087903039633),(1784,1085497266461548686),(1785,761889),(1786,62128715694112),(1787,1085496716705767594),(1788,1085496717511073962),(1789,846779546229489707),(1790,38689869402176441069002778),(1791,8966135553199758000274),(1792,13208332681419566997542),(1793,132506654941360),(1794,117570471175457090184601610),(1795,16616688715104353277841031299877453839),(1796,16979828889),(1797,8855491110951476633678),(1798,139103522988177),(1799,921139219441970303187357696050),(1800,139102986346675),(1801,8892393622246237094026),(1802,136905372541104),(1803,1139547611231649980),(1804,15369429022),(1805,1630427866926506043),(1806,1058470171944542394),(1807,1612416773058781222),(1808,891425031574052344718489354278),(1809,136353267761230),(1810,601711705544336766525186425038),(1811,1067478468093370536),(1812,1116991675178483767),(1813,16616688732437931716369072554770653190),(1814,1121528814138876132),(1815,136904500289755),(1816,136904500289693),(1817,136904499789981),(1818,1116992775227015336),(1819,4125806661722910743014263376384913609589063714),(1820,13355951674954057474093),(1821,14942159955973921456143),(1822,1360119526280503334),(1823,950361788171845811),(1824,1139544311153205436),(1825,1139540462795194525),(1826,8966176092744169717964),(1827,119861196570648),(1828,2028404384168011861222356397735951),(1829,1080962878159519856),(1830,16979853469),(1831,139104932888609),(1832,111829881506892948957519927),(1833,138553095888986),(1834,157783140155406),(1835,139104395698349),(1836,47524769157510176551841460063268749344),(1837,129206173704365),(1838,1414189110893436978),(1839,6368958896100940945218756199923752),(1840,113813010768017),(1841,1139547611097522381),(1842,9335174031210213507229),(1843,1139543212647915689),(1844,9335147005214604058805),(1845,13429788193594314154028),(1846,1117010368755138712),(1847,1026919682966642856),(1848,139104396075057),(1849,1139547611097522349),(1850,4036603679599397980529884507149926254457978914),(1851,1049464069583937707),(1852,76473745650166568704188588),(1853,38689869460746878073782314),(1854,1010267275345448851108805279782),(1855,487304290122605574901487157182466651111458),(1856,563012082136997920),(1857,13208386729564038815799),(1858,601707776203323071159241900200),(1859,73450656238788712510881960),(1860,1080992565912535083),(1861,708177872841491411418101317646),(1862,927843788423381007),(1863,708149460649332364503163338776),(1864,9150269673679834308631),(1865,4178636939805184104236677517795350),(1866,8855473044873370263623),(1867,837748699420680207),(1868,9298240005716868702286),(1869,8670987648569691291786),(1871,9335137998015013798060),(1872,34759975013187609233186838),(1873,1135043461848514770),(1874,9298140900131283918875),(1875,7018293141067373108565363972071506),(1876,72846414748459278966317232),(1877,113812742217867),(1878,708167595791243879977809338390),(1879,1022435325195247754),(1880,9150666051479267893455),(1881,1135035761441079339),(1883,11326598117526849339407),(1884,708167594684214036332414230550),(1885,38690238436166247341867100),(1886,1040455771018895529),(1887,8670987639219748421766),(1888,1035927979517337616),(1889,1117005966950203407),(1890,7707855447465569746147547103592506),(1891,125359158419609),(1892,125359023661201),(1893,6752228991040647921799),(1894,8486484144393913065499),(1895,9297843626821280489496),(1896,5111736737223424341354503776206880),(1897,9298280541963685781725),(1898,1094503917369909463),(1899,1094495670428688586),(1900,708167595791297950662873317407),(1901,981871590654828571),(1902,708174244735740890134583304224),(1903,166033839439910),(1904,131953677172766),(1905,9335169515515353694236),(1906,92487031332919954129707026),(1907,203417369329699),(1908,76473708761179824573808840),(1909,76473708765689471985008826),(1910,74962293200719308108980422),(1911,1085497266461556937),(1912,2312442299146564760276648040136722),(1913,73450656243292862095245459),(1914,11585690271164783878194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a24ac16b0929 0x5ac249449782d6 0x13360b584cc8927 0x26f2216c16b0859) (w 0x5ac4da49bd82d6 0x24060b58900936b 0x20f253fc16b14fd 0x5ac32c483d82d6)) (q (w 0x2a660b58a988cb3 0x1e22496c16b1259 0x5ac54f478982d6 0x2bfe0b58afe953f) (w 0x306241ac16b1069 0x5ac1234c1982d6 0x8a60b58228848f 0x307a5d9c16b1765))) (q (q (w 0x5ac4884c1f82d6 0x1e160b587849223 0x1de2658c16b1b19 0x5ac390477982d6) (w 0x1c4e0b587128e43 0x36ba1dbc16b076d 0x5ac6f64ce982d6 0x162e0b5858a9b1b)) (q (w 0x3a02509c16b1425 0x5ac73d4daf82d6 0x338e0b58ce29b67 0x315a4b7c16b12dd) (w 0x5ac4124c5782d6 0x1b5e0b586d6904b 0x37d26d1c16b1b45 0x5ac6fe4ded82d6)))) (q (q (q (w 0x37f60b58eba9beb 0x3ae2344c16b0d11 0x5ac72c4e7b82d6 0x3a060b58eac9cb3) (w 0x25b2749c16b1d25 0x5ac54b496d82d6 0x5ae0b58b28952f 0x178455484191629)) (q (w 0x107456a8aa89653 0x3ab607a896c9d3b 0x3ad625c89571a9d 0x197c4784eb9919a) (w 0x25a45e84eb99d72 0x16f46f3852897a3 0x1f5417f88629d77 0x197c7684ef78cbe))) (q (q (w 0xdc402c818d1ae6 0x3bdc1b682c101ce 0x31cc13282671cb6 0x2f4425e84a91abe) (w 0x125202cc5290972 0xae477b4e5b8e1e 0x12e45e884bd00b2 0x14a42bf8a2d1586)) (q (w 0x3aec2f08ad50bba 0x26cc30085fd147e 0x1ff202cc4b90952 0x22b234bcda10d2e) (w 0x1e5c24848ad8cbe 0x197c3cbcca311be 0x325c561855f115a 0x147425c84a90a52))))) (q (q (q (q (w 0x12e45e88de70a72 0x7824d9c059088a 0x15642ab8921077a 0x144e25485730a26) (w 0x12a45f18d911ac5 0x85e17782169d77 0xa6c15d81cb06e5 0xdbc0ea42bb9082)) (q (w 0xb14073818d1def 0xaec0fc8265052e 0x28c01f80308577 0xae41b882f118e6) (w 0x15fc0f282170576 0x308c26883f50bc2 0x2f4425e84190836 0x12a475d83c101b6))) (q (q (w 0x364451f851b0972 0x99c0be80508063 0xfe2f084230162 0x674028c65f102d) (w 0x1a5c2498711124a 0x15fc42082b910a2 0x69401f85cb0c72 0x2d9401884d90252)) (q (w 0x364428d8a3f035a 0x111425c8bd1097a 0x1642ff80db0a26 0xc625489b3138a) (w 0x1f5201fc65f10c5 0x197c46f40598cbe 0x5f632f88d48147 0x3ac07b82f710c5)))) (q (q (q (w 0x163c39e870b092a 0x8f428e85f9073a 0x212411385590ab6 0x22b447387d510f2) (w 0x186c25e84a90cbe 0x169c25c8bd10bc6 0x85e01886370bba 0x1f541b682ff007d)) (q (w 0x2f4425e82170cbe 0x14fc51f89b70972 0x125210bc0310c6e 0xaee07b820912e2) (w 0xaec768837110c5 0xa643d88081037e 0x1f54424889b1946 0xa0432f88ad0146))) (q (q (w 0x308c2ee85cb17c6 0x12f42548a3f0bc6 0x27ec5da849085e3 0x1ae4367870b0252) (w 0x3acc43c827b1346 0x23c4ce43c191ce 0xfd644d8ca3102e 0x12e45e8821705e1)) (q (w 0xc431b861b0a7e 0xc429f8637192e 0x271430d8e848063 0xe9437b842c842f) (w 0x144e32f889a85e3 0xc22dfc5bf1539 0xfa018ceb90966 0x28c15d83c106da)))))) (q (q (q (q (q (w 0x2042d0865f0502 0x28c1d287b11776 0x82423f42bb8cbe 0x85c1b88529007e) (w 0x6ec1fa82bb13ae 0x15fc289865f0fee 0x28c6aa85dd17c6 0x320402c841d15aa)) (q (w 0x12e425e8c15147e 0xc475c88ad0966 0x125a01fc4a902fa 0xe9424b40a392d6) (w 0x5f4717803e8577 0x14e451f403f8062 0x13f428084ef138a 0x21ba1e0c4a90c2e))) (q (q (w 0xfa1fac7ed0696 0xc675c80310782 0x11fe0ce89031b39 0x6822e5c07f0341) (w 0x3d43e846f780fa 0x212647e819e8e7b 0x146a47ec12f1992 0x4bc0cf49719aaa)) (q (w 0x26de72a81a09367 0x2a76002800b0235 0x1b9e23b80c70dcd 0x330a5dac21d04f1) (w 0x2fc025801b043a 0x6840cf827d04f6 0x2eee16a89250d7e 0x29d2661c4671501)))) (q (q (q (w 0x23d2134cad504d2 0x33ba47ac23d1256 0x2ed43084cef844a 0x1b8c5dd837e9b3b) (w 0x19c417c81ea9c5f 0x80c10382350476 0x395635f827d04f6 0x68c742c67b1259)) (q (w 0x1a6e34d81ea9df3 0xd044868777170d 0x12ec6404efb8cbe 0x23340de87f31dfb) (w 0x12f44774eff8f5a 0x204c1b8885f0602 0x233464d87f30366 0xc0442f4eff9dfe))) (q (q (w 0x25dc54c4f0186e2 0x3bfe77f8aa49e07 0x2334719830f11dd 0x1f440dd87f3035a) (w 0x8f454f4eff9dfe 0x23bc18787d09e0b 0x36d2783c4b3096a 0x15442184f0986a2)) (q (w 0x297a312c6250c72 0x233451f4f0b879e 0xc9c0c183629e1b 0x118c28d8423138e) (w 0x31742cd862512ae 0x3c341c783ef0b82 0xa2c47c4183919a 0x5860b084d88c4b))))) (q (q (q (q (w 0x29aa47cc7150999 0x15dc7744f0d889e 0x3c3e1c783951732 0x13322c0c5811289) (w 0x2a5440a4f11889e 0x3c5628f88e49e27 0x6dc07a8c6f14cd 0x2e9278bc4bd0faa)) (q (w 0x3c662b98c970a4a 0x3b4625e84a91da2 0x10dc1ce80751339 0x1cbc6064f1b8862) (w 0x147c03a870d0872 0x157c4c48a8d1442 0x358c4738c231ca6 0x3d47688f1b07de))) (q (q (w 0x2bf40d681c5102e 0xfc2f385d51c66 0x12f402c84a9115a 0x34540be8cf9147e) (w 0x394c0988f169da3 0x22b401f8f1b1ac6 0x6ec68a817d0952 0x12f402c8ed10fee)) (q (w 0x27ec0374f1799f2 0x358c78b80511da2 0x276a037ccf902fa 0x17d410280ef05a6) (w 0x152c2c98a210bde 0x1cbc39f870b0eb6 0x2eac38c87170752 0x113c28f806f099a)))) (q (q (q (w 0x308c729855f1312 0xf6c1f78d6311ce 0x12a445685d5007e 0x33e451f84bd00b2) (w 0x3454469888702fa 0x18e40fa862c80b3 0x15cc1348a750536 0x146438380591552)) (q (w 0x12e4254803f0bce 0x3c5c0288d1519f2 0x146c20b8e9c80b3 0x28fc25c84a900b2) (w 0x16668a817d19f2 0x1e5c28f859b11cd 0x113c46f852b0abe 0x10747298ad50bba))) (q (q (w 0x12e401f85e71456 0x33e451f84a9115a 0x1be02c8d1502fa 0x15fc13380b10535) (w 0x146c2ee85e10846 0x34540be8cf9147e 0x2c7c6058e528163 0x2c42d385bd11ce)) (q (w 0x22b401f85e711be 0x1bc02c85130952 0x34540be8cf9147e 0xfc2f3817d1e32) (w 0x16467c84a91a2a 0x2c66b685b880df 0x16342c98253008e 0x1bec3878a0f1696))))))) (q (q (q (q (q (q (w 0xbc422987310e56 0x17742af87970a92 0x175401f88e70a3e 0x144c4438847080e) (w 0x2b5465188df07b6 0x5f451f806f0832 0x33e425488ad1a2a 0x1c1c117426780b2)) (q (w 0x394c573813100a2 0x237c295826716f6 0xf6c20c8c1515aa 0x1fdc02c851300de) (w 0x12e401f85e71da2 0x33e451f84a9115a 0xfe32f8d1502fa 0x10dc05a805507b1))) (q (q (w 0x255c586839a80a3 0x12842538d911dd2 0x16601f84a91b7a 0x23ba037c66310ed) (w 0x1994474417d8cc6 0x99e67e8aea845f 0x340c1cd8ad51581 0x171c2be8b1685e3)) (q (w 0x30cc2f08a750bc6 0x144e25c8dbc87b3 0xf3c21c81a703a9 0x12ec01f84ef0a36) (w 0x18b633188e48a33 0x1adc037835d1931 0x27c0fa800701ce 0x1d4140803f0536)))) (q (q (q (w 0x1cae3318d088e33 0x146451d87190c59 0x270425c84ef0976 0x297c2d383910872) (w 0x1fec1fd83db079e 0xfc1ea85dd0b92 0x144c2188c530a26 0x75228cc03f079e)) (q (w 0x146c53c817f034a 0x27dc01f84870ca2 0x36444ba839b08fa 0x6961f6803f0a32) (w 0x36f42778969147d 0x69601f83ed034a 0x1bb41b18e110bfd 0x17340ea81610b46))) (q (q (w 0x185c70b8ccb02fe 0x2de41cd851b1786 0x12cc26c89691926 0x1646de84bd09de) (w 0x5fe0d2803f0a32 0x324c23e8bd308e1 0x146402c89751402 0x5fc6c881a5007e)) (q (w 0x7b40f8872a82ff 0x248464985a383de 0x6940bf84ef1542 0x198c3e9417f807e) (w 0xd74010899d034b 0x29e424381d50ca2 0x26c58689870736 0x146c0d6807500b2))))) (q (q (q (q (w 0x364428c803f12ae 0x26740d388148b9b 0x6b403a84b50fa6 0x32cc2f046ed8cc6) (w 0x13042e38423039e 0x22aa211c9570736 0x173421186630dda 0x10c41ce80591552)) (q (w 0xfc4ab851b086e 0x379a211cd910a32 0x2b542e3839b090e 0x14646c884231552) (w 0x572211c03f00b2 0x69c408415d8cca 0x10dc1ce8075133a 0x229c3e781ad0862))) (q (q (w 0x5741cb8c550cca 0x108c6de84b3097a 0x108e28c8059007e 0x2c22e6c6e10bdd) (w 0x8dc11f80ef003a 0x288405284c70826 0x1c3c38d858d0b26 0x113c3ae875f0e7e)) (q (w 0x1b865518b148163 0x30b40ae84b31b79 0x108c28c803f07de 0x36f446886e10ddb) (w 0x5fc28c8059007e 0x317a370c6630846 0xfc28c8719982a 0x1cc621186e1147e)))) (q (q (q (w 0x20ec31d80b10b99 0x147c22788e11102 0x23643e788e1045e 0x2aec39888a7116e) (w 0x30543768a3f0832 0x5fc28c8059007e 0x12f4332842307b6 0x2c63328ceb0dc2)) (q (w 0x261c0e286630fe9 0x3bda2e6c1390286 0xfc32886e186ba 0x113c2e68baa8e63) (w 0x1d76398802100de 0x1d7e03785cd0ea5 0xce456685a70c5a 0xe743ae817d0ca2))) (q (q (w 0x1014567805b0872 0x1bb40bf8cdb072a 0x108c1ed84b50732 0x121401f84b300b2) (w 0x18043288325090e 0x2b3c1ce875d02fa 0x101466d805b0872 0x11f425984b50dda)) (q (w 0xe641ca8487090a 0xf6c0bf8059007e 0x2c3401f405b8846 0x364453c8c151b7a) (w 0x146402c8dbd0982 0x1d7602d80b10846 0x1fc23cbc66510e5 0x4e45d547fb8cca)))))) (q (q (q (q (q (w 0x199445b4887889e 0x22b633288109157 0x2eac3fd81431476 0x572443c44f110e) (w 0xfc60a85011b22 0x8444387969243 0x18dc2ab839d0dc2 0x19343298525045e)) (q (w 0x398c20c88ab1576 0x146c4b486ed147e 0x16c3ae84bd1242 0x5fc21183db0162) (w 0x16601f80590a32 0x22aa02dc6650f9d 0xfc094813112b2 0x5fe33288a68163))) (q (q (w 0x22ac55d8a8d045d 0x10e41f6841900ea 0x5fc756839d0862 0x1fec456805b0162) (w 0xfc2548a3f1cc6 0x74c0e881cb035a 0x262a211c0590a36 0x171c2f084c1015e)) (q (w 0x30aa28cc38f072a 0x2bc21c46e1942a 0xe6c70183cf0ddb 0x134c1ed87528ebb) (w 0x3ab40d248878b4e 0x1a744438aeb073a 0xce41ab802100de 0xe44243847d0ca2)))) (q (q (q (w 0x1b842e4872b0eba 0x146451a8c2d0c5a 0x108c6de8987174e 0x72c0d6803f12d2) (w 0x16428d81d303a2 0x2944443806e834b 0x121c32883390c5a 0x2c4c20289f70252)) (q (w 0x30b40d2874f17c6 0x11f41c88969072a 0x142211cdbd007e 0x1cac04b80350532) (w 0x108c50383570b46 0x30b432885c9080a 0x121c23e8a511626 0x1640e88391072a))) (q (q (w 0xfc4b4874f17c6 0xd60d2851b1b7a 0x13041e786ed1381 0x25a46de874f006a) (w 0x16428d81d3007e 0x113c1174035834a 0x2b8c20c88ab1576 0x1c2c249803f17c6)) (q (w 0x2c40d68a670d26 0x12cc0ae81d10ff6 0x74c02d80f50972 0x5fc02c81cb115a) (w 0x69401a8d4f0952 0xd601f89690a36 0x3644028cc5312ad 0x16601f803509de))))) (q (q (q (q (w 0x140402c851302b9 0xd601f803509fa 0x333202cca3f0c59 0x5f2058c035147e) (w 0x28fc46e417d9d72 0x173418f41a58cc6 0x1d04192867d00de 0x2b3c644851d0b1a)) (q (w 0xd45378cdb07be 0x2b342d380590162 0xa7c24286510672 0xe5461684870c02) (w 0x11f4259803f0732 0x1f4c07b88608847 0xa6439844fd8cc6 0x1cac0d285770bc6))) (q (q (w 0x169c2e48357163e 0x17340378b3f0ca2 0x121c3848715099a 0x2c41ef8acf096a) (w 0x108c0be844f00b2 0x29bc66d84a1131a 0xe5423e8399185a 0x12cc01f8035090a)) (q (w 0xce41b6875e8a33 0x121c59f86510b4e 0x13f402c83df159e 0x2c428c84b51442) (w 0x108c0be84a1131a 0x11f46168a6f19b6 0x12cc01f8035090a 0x2e92058c3950732)))) (q (q (q (w 0x108e1cd8a3507aa 0x131a243c4ef171d 0x169c38a8b3f09ba 0x2cb458f844f0e12) (w 0x26342438cdb07be 0x333401f8a35034a 0x1caa0d2c62d006a 0x13f60fe81f703f6)) (q (w 0x108a28cc5011719 0x146461681a50a4a 0x2c401a803f09fa 0x168e51f81a582fa) (w 0x230426389831659 0x2b5426e83df089e 0x25a445088c51162 0x121c2d1853d111e))) (q (q (w 0x5f40588035007e 0x317a0bec1a50952 0x69401f817d0a02 0x18dc4ab875082fb) (w 0xfc0be89450a76 0x3ba20bec1a50972 0x13f4058803f0a82 0xf540be85e70062)) (q (w 0x121e33188dc834b 0x121c2bb8e570e55 0x28242f38031034a 0x177401f817d0ca6) (w 0xc427e8916834b 0x261a243c17d0bce 0x3334761808f0e0e 0xa044e045a3806a)))))))) (q (q (q (q (q (q (q (w 0xc427e80b10736 0x27c22e6c17d0bce 0x263407a89b706da 0x13f453c87d3146a) (w 0x18b60be85e70062 0x17343168371130d 0x146c0d685a3090e 0xc401f81a50b8e)) (q (w 0x696331817d0bce 0x15dc329826517dd 0x25146198981165e 0x6945bb8ee90b76) (w 0xc427e803f0162 0x1ba0d2c17d0bce 0x23c11e898706de 0x1d0435f827d04f2))) (q (q (w 0x147414082010b1a 0x108c4e0855b0b4e 0xf3c1ea80b10dc2 0x1642778cdb07be) (w 0x6944ab8b770a02 0xc4666803f09fa 0x16601a817d0bce 0x1642948b691389)) (q (w 0x13bc6c08b7707aa 0xc427e81a512ae 0xfc058817d0bce 0x1be33288d880b3) (w 0x1994058c37110b9 0x16c07a80f7115a 0x36f4254817f097a 0x6dc76e417d80b2)))) (q (q (q (w 0x16c1b7836d115a 0x124c3888925097a 0x1646de84a902fe 0x5f411e87970cca) (w 0x36f4254817f089e 0x6dc5e041a580b2 0x287c36887aa84cb 0x176413288ad0e0e)) (q (w 0x249439f81a50b22 0x124c388870d0d7e 0x12a40bf844f02fa 0x57428084bd00b6) (w 0x1642898dbd0966 0x1e5a0bec3df007e 0xbfc49c885d06da 0x12f402d87ab0102))) (q (q (w 0x199402c8a1f1b7a 0x24945e088ad0e0e 0x16340d687410d7e 0x316c2d3851d18aa) (w 0x5fc0be822f1576 0xe5c25e805b0952 0x36f4259815d0a02 0x130c01f80590a26)) (q (w 0xce4367417d87be 0x136470b87970252 0x287c2548b7902c2 0x57401f85010e0e) (w 0x1646de84b30a26 0x1d0c5a5866682c3 0x1af4641870b0df6 0x93409981350d72))))) (q (q (q (q (w 0xd8c36786b71272 0x5fc01f863b0f2e 0x220441d8dbd0952 0xdbc19c80590ff6) (w 0x106451d8a090ca6 0x287c040816107b6 0x1c1c3d5817d1156 0x144c0ae803f0a02)) (q (w 0x199402c8dbd0966 0x124c4b5819c82c3 0x2f2426c84450252 0x155c03741a58832) (w 0x1d642f7851f00df 0x124c003870914ae 0x8bc01a844508e2 0x18142c48abb0a4a))) (q (q (w 0x6dc0d2864d0c6e 0x22b425e805b01ea 0x22ac254817f02c2 0x12cc0ae850102fa) (w 0x1646de803f0a26 0xe741d2806e8847 0x108c52181291d5a 0x2aec32685250c6e)) (q (w 0x22b407a81b7034a 0x16c254817f02c2 0x12cc0ae8501097a 0x22ac2c485131b7a) (w 0x1be01f805902fa 0xd601a86651129 0x5860db808f1519 0x22b433282ff0161)))) (q (q (q (w 0x8bc5bd88ab02c2 0x199447085c11576 0x12f402d84a902fe 0x36f4259815d0a02) (w 0xd4037803f0a26 0xaac176403580b2 0x16659984c8807f 0x340a02dc1310fe9)) (q (w 0x17245dc406f8b92 0x58603e819e82bb 0x36ec437896f1095 0x5fe20b8aa082fb) (w 0x125a0d2c44f0991 0x11fc434422f889e 0x97c32944239cf6 0x11fe2e489ff187a))) (q (q (w 0x1522243cb550c99 0x3d424944fd8746 0x16362718b408a27 0x125a2d1c1b714cd) (w 0x6cc3f145cd8e1e 0x68c247842c8bb3 0x17cc54c462d8df6 0x13346d68ddc8be7)) (q (w 0xe7c38a84e109be 0x1be454c8a6d074e 0x14c45d9466387be 0x77c2c9469d8a6e) (w 0xe0433146b783b6 0x1adc22786f90d3a 0x198e1ef8a99141e 0x13340d1842b092d)))))) (q (q (q (q (q (w 0x1ade1ed84ca8d3b 0x37ba35cca490f11 0xd449646bd8a06 0x674368c67b0d9f) (w 0x1be648686da8dc3 0x1e22384ce2f0cb1 0x243454d470d8e7e 0x14a2388c5a90cba)) (q (w 0x7244aa472b93fa 0x10e41f68caa8e63 0x7e473c4741886e 0x1d762d383788ea3) (w 0x38821a2c1cf0689 0xdbc34b475f85ca 0x1ae61ef86b88f2f 0x13323fdc9851029))) (q (q (w 0x1c2c4a8488787be 0x191238bc44f0e2e 0x6b4580488f9e06 0x22ae20b84309143) (w 0x11c00a823913b1 0x19ec57f819f0642 0x22b654c894d125a 0x35aa460cd81167d)) (q (w 0xd45804917887e 0x6f44acc33f1243 0xe9472d892c930b 0x223e1a0888e930f) (w 0x33924c4c6070f09 0xa461bf828d0522 0x10dc21c83cf1829 0x267628f88d8931b)))) (q (q (q (w 0x135a3dcc4a70f71 0x1c8a269c4d31a92 0x2a624dbc1150232 0x6cc48049d9806a) (w 0x1c36386859293f7 0x29424a889d100d 0x295e18088769493 0x1b2c3ee83511601)) (q (w 0x1dec19a46cb806a 0x1b2e25e86cb006a 0xa760f781ed0539 0x3bfa3bdc4bb19f5) (w 0x24b4365870f1492 0x167a365c4ab006a 0xa5c5cc824b0aa2 0x80406682f68b3f))) (q (q (w 0x1afc085827d024e 0x167c14e86590d96 0x2d3401a82810042 0x214214ec39d0956) (w 0xe7414e836d0d96 0xa045608b4d17b2 0x12ac64d8ec90ef6 0x1d40cd8a79083a)) (q (w 0x2640568093012e 0x1fa45dd87d6815b 0x1afc13e81d90fc2 0x22f46548816853b) (w 0x2494580829d06a2 0x353214ec0350cb2 0x196435f893b0602 0x167e01a8815101e))))) (q (q (q (q (w 0x6cc3ef836d0e59 0xd432c86bf1272 0x24ee0d987f48d97 0x167c14e86cb161d) (w 0xa044aa80ad097a 0x26403a8c9b1d92 0x21ca056c77b086e 0x223a14ec8b70286)) (q (w 0x2a9c32c459f89ba 0x1dee1558a9e8d97 0x24b24a7c94f15bd 0xd46714a498cba) (w 0xe6a546c28114db 0x23341f88a9b9e0e 0xfc621c83ad086e 0x20c16a833d070d))) (q (q (w 0x9ec580820b040a 0x17842af82810a9a 0x1c342c885a70bba 0x25743c3876f047a) (w 0x2e7454d4aa78f12 0x27645078aa711c6 0x23341b88813006a 0xe7421b83db1dfe)) (q (w 0x236c43a852b075a 0xeec38f80bd0772 0x2eb44784a9b8872 0xc045b68d1311de) (w 0x178c1408299052e 0x1e1c3b7854d0abe 0x2a6c42f8209006a 0x236c43a839d1dfe)))) (q (q (q (w 0xfc61f884390772 0xde41cd8a1d11dd 0x142432985a70832 0x270c19c89a711e2) (w 0xd43c48ded1b5e 0x23a41bcc875119a 0x3bfc21b83ad07e2 0xfc621c83b911b6)) (q (w 0xee41d6837911b5 0x153621c84371dfe 0x10dc77f83cf06f1 0xbc21bcc8db0872) (w 0xbfc3e842f18b7a 0x233462a81c9079f 0x3c04477837110be 0x169c2cf8706943b))) (q (q (w 0xa0414385e10f5a 0x3bfc50e88f116da 0x167e01a836f10ea 0x223c320847b0c25) (w 0x184e48687770682 0x27fc74f825d1865 0x23c44668e0c943b 0x3bfc2cf88e91b5e)) (q (w 0x217c1e7836f10ea 0x167c4748d5906e2 0x97c2ce43cf884a 0x60c44b4a9b8ca6) (w 0x23c478088ef079e 0x3bfc2cf88e91b5e 0x194a0c1c36f10ea 0x4a40c58d1304de))))))) (q (q (q (q (q (q (w 0xc8c0e1857b0a12 0x1d443e8855916e2 0x19f417f820105ca 0x196467187f30672) (w 0x238c11e8c1f1bda 0x217c46681830a4a 0x3c04477803506e2 0x23a46d788f10512)) (q (w 0xdbc43a8eff0b3e 0x238c11e8ce28307 0x12fc3e843cf90ea 0x37b419c82ff08c6) (w 0x23c478088ef119a 0xf3c43a8eff1b5e 0x217c0c188db0412 0x167c474828906e2))) (q (q (w 0x22e2553c36f006a 0xc6427d85a50d6e 0x338c4d3871b0466 0x2a9c26e8ded125a) (w 0x14ac46d8209079e 0x36bc14488f10306 0x21d401a859f11d2 0x3bfc1b8836f10be)) (q (w 0xd0428288f08307 0x3bfc5808875134e 0x2fcc4714319806a 0x19446ce823d0e82) (w 0x1afc19c833d0676 0xb8c47886591602 0x20fc46583731b5e 0x21d40c18eff119a)))) (q (q (q (w 0xf3e2a08319006a 0x167e03a80350e11 0x20fc4658883079e 0xf3e0c188131dfe) (w 0x2c044d38afb1ab1 0x1ade18c80351dfe 0x1d425f873d1379 0x169c6a188ef06f2)) (q (w 0x23c43a683390ca6 0x236c5b6890d1602 0x23342468bf7079e 0x21d40c188131dfe) (w 0xde635b8319006a 0x232c441859f0a99 0x60c4098eff107e 0xde445483cf8d6e))) (q (q (w 0x176c1128e4886f3 0x24dc32980fb0b4e 0xce419e833b1152 0xf3c478874d124a) (w 0x2a5c48686591602 0xc641bc88b916da 0x3bfc41f88cb1106 0xd443a81831026)) (q (w 0xde619d81ea8633 0x204c0a189fd1171 0xa2418c43cf8306 0xacc75b89368633) (w 0x2a7c49280fb0676 0x8f432c8a9718ae 0x30b22a6c143006a 0x22a42a688e31246))))) (q (q (q (q (w 0x233441f888307e2 0x368c478837305c6 0x204c43a831911d2 0x24da1f8ceff0306) (w 0xfc403a854d9d0a 0x21d40c188131dfe 0x4bc06f43f1806a 0x24ac3f982110dba)) (q (w 0xa0447884dd1726 0x178c4a28d131926 0x15442df8ba70e3e 0xfe42958097075e) (w 0x233474d89fd14be 0x21d40c188131dfe 0x397a06fca91006a 0x6c6f28c7b0676))) (q (q (w 0x9fc0cf8283050a 0x1afc11e8939137a 0xd432c867d124a 0x23c45c98a088423) (w 0x307c5b68d130fe6 0x2d1c1408299052e 0xf6c2c885a70bc2 0x84403a84370872)) (q (w 0x238c11e8a99141e 0xb8c1f888b901be 0x20fc465888306e6 0x60c4098eff119a) (w 0xc64474803510ea 0x846171821081bf 0x67a14cc37300fa 0xbe417e833d1c56)))) (q (q (q (w 0x26f4580892501fe 0x19ba1f8c0350cb2 0x664702831f0676 0x2bfc6f289468b3f) (w 0x196433e856f0b3e 0xa64471459f806a 0x3bfc41f88cb1106 0x1eb443a81831026)) (q (w 0xd04322429981be 0x10c45a388f10b4e 0x13645fc84dd09f6 0x4a409783f90fe6) (w 0x233449b819f1172 0xd40c188131dfe 0x1b744bb86db11f6 0x1ade0c1881300fa))) (q (q (w 0x1c260c1807d1025 0x1c2439ece85033d 0x60c4098eff079e 0x37c3d68299006a) (w 0x14ac77543cf90ea 0x194c2848d03142a 0x23c43f983390b76 0xa1c60b88fd06fe)) (q (w 0x60c4098eff119a 0xf3c03a803510ea 0x37c3d682990d6e 0x37e18c88e910ea) (w 0x2f7c5c9847d09ad 0x4a409787f31382 0x1d1c0cf82811172 0x23c32c89251c5e)))))) (q (q (q (q (q (w 0x233441f88cb1106 0xd40c188131dfe 0xdca14cc89711d2 0x167a108c08f0422) (w 0xcf417e80850116 0x243436d837f07e2 0x844471408b806a 0xc6406f88970532)) (q (w 0x3bfc41f88cb1106 0x37e43a81831026 0x2a5a0c1c84906fd 0x399c619421181e6) (w 0x49c1eb8a308533 0xf3e1408a168633 0xf5e25a84bb17f9 0xfc631c86231481))) (q (q (w 0x1bda311c08f0859 0x313c2ed46398372 0x35ca35bc811102e 0x8ba37bc1ad1c66) (w 0x106c245422f874a 0x14041ad8bbe8917 0x1e9c1a886d68e13 0x212601a88df0fda)) (q (w 0x1b3a032c0650fdd 0x35441bf48759cb6 0x22e614488ec9153 0x203246dc2891129) (w 0x26cc40b48e3811e 0x67a47ec8790fee 0x33ba000c1430002 0x186c6f34947879a)))) (q (q (q (w 0x7ac71d89bc934f 0xa2453a88c7142f 0xb3c11081dd0502 0x3d441280f506fa) (w 0x28c44678a169463 0x2094167822103ba 0xa0c1be830f01ea 0x20961d88ac286fb)) (q (w 0x1e1a50bc0d703c5 0x253c53f4a318e16 0x256c028851a929f 0x34cc40140519b22) (w 0x2a4627b8bf69483 0x2e324e0c9c10735 0x14f47134a9f89ee 0x11942aa8528954f))) (q (q (w 0x117c3004555997e 0x3aac4cb4acf8c3a 0x9f41448e8895bf 0x25ac24a4ae784fe) (w 0x25ae25e8d72892b 0x1d52587cec70a35 0x185c2fe47558942 0x2bc61ca8af09627)) (q (w 0x1af258ac6651b69 0xe5c66546bd83a2 0x19e620e8678962f 0x2cc217dc99f05f5) (w 0x1994784499f89c6 0x2b60e980ac8ccb 0x28ca2e8cd910ba1 0x6bc72c4b1f9b22))))) (q (q (q (q (w 0x2cc65438d7e965b 0x3c3a2c0c1f70b01 0x12f41eb4b33872e 0x2b7e0028ade87af) (w 0x194a5a0c65d1bf9 0xe143734b478b8e 0x22a601a88a88dcf 0xdfa47ac25311e9)) (q (w 0x196c4c44b69806a 0x197e32f888e9313 0x60a3dcc4a90f71 0x125a0c1c07d050e) (w 0x146a447c439073a 0x107469b4b8d8392 0xca426b4bab8ca2 0x152a194c64b0c92))) (q (q (w 0xa44c546498a66 0x1d44c5402999aa 0xd261a48cbc9773 0x13bc4608d3509b1) (w 0x2eee07581a09183 0x2cb25dfc0810f55 0x3c0c3214b2d8cf6 0x32925e9c8171787)) (q (w 0x39dc2ee4bdf84da 0x2fce68385bd0bc2 0x2192135c26b0311 0x302e401888b0286) (w 0x67a443c143110d 0x180a60fccb11ac2 0xad2615c4690586 0x212a61ec2ed059e)))) (q (q (q (w 0xc044754c5f94ae 0x232264cc85d1907 0x9b455d4ca397e6 0x1fc2a64ca59c2e) (w 0x204404788949957 0x43608680dc9963 0x268c3ef835110f1 0x325630f8c949347)) (q (w 0xb0e23582c30c01 0x1692659c3a50921 0x398265ec59b154e 0x2c7a665cd3b19f6) (w 0x3a5444a4ccd894e 0x2164081880c99b7 0x12162428c5899cb 0x124c42c80f70f95))) (q (q (w 0x11142494c599966 0xf4e30d83d299df 0x350c4304cf9997a 0x2c0267dc85d10b2) (w 0x95c3374cfd943e 0xdfc1108645178e 0x1ed4187881486ff 0x14245a3839a9a27)) (q (w 0x345657e8a34968f 0x1fea699c5290c05 0x25dc4ec40318062 0x137440889af0ff7) (w 0x32043eb8957102e 0x15cc2424d359016 0x35cc37c8b149a93 0x1f5c1a88035097a))))))))) (q (q (q (q (q (q (q (q (w 0x352440888171902 0x1de237cc80b12ae 0x205c3eb8d4d86a2 0x329c2004d4f902a) (w 0x1f5c40389d9129a 0x353c4098d79102e 0x28ac4ab8c810df2 0xf0a37cc4dd1016)) (q (w 0x34d44ab80231612 0x8e40586f91af2 0x26ba584c58d0ffd 0x1374407890d0eee) (w 0x204432e8c810fae 0x26be4058957102e 0x34d626e8d4d1029 0x8c4ab88171026))) (q (q (w 0x353e4058c810fae 0x1f5c4ab8351102d 0x3b7a6acc80b1902 0x147411985f505ca) (w 0x131c1ed8b190b42 0x1c543ac86bf0ffa 0x196451588071532 0x356432285a71026)) (q (w 0x8c4d7890d0eee 0x205c408865d0df2 0x356626e880b12ae 0x353c6ac844f1361) (w 0x8c4098a2b100e 0x204a37cc80b0df2 0x352440a84dd0ef2 0x255c40b86f90046)))) (q (q (q (w 0x255c40b83511016 0x8e4058c810fae 0x1f5c4ab8d35102d 0x1be6409880b1902) (w 0xd426e86051785 0x205c64087d706a2 0x200a69ac80b12ae 0x3054402878b17c6)) (q (w 0x202c51588070952 0x1be44098023101a 0x2f3c3c446f9806a 0x157c6bb8bcf8a3a) (w 0x30a45cc8ac30b36 0x28ac1ca841d082e 0x179c4ab8031101a 0x202c25488050df2))) (q (q (w 0x30a64058a3f0046 0x30a430283511785 0x32043eb881709ba 0x179c40589570062) (w 0x137457c4bc38df2 0xc464087d7102e 0x2c7c2d386f90bce 0x202c4ab80231786)) (q (w 0x255c2f380311e06 0x152a018c6f91016 0x158428e87fd0412 0x205428b87ff06da) (w 0x28ac40384a90b1a 0x8c4068c810fae 0x204432e87890e5e 0xc44058957102e))))) (q (q (q (q (w 0x147419745178df2 0x2be64d6854f102a 0x2be41d4848f1879 0x1ffc15f87fd0412) (w 0x131c2658d99026e 0x20045618aa907b6 0x1f5c515880709ba 0x292438d85e71902)) (q (w 0x19643648023101a 0x204432e87890e5e 0xc44058957102e 0x145c4028d350df2) (w 0xb8c1048af8826f 0x2c241898400857f 0x28ac40382bf0ffa 0x8c4068c810fae))) (q (q (w 0x204432e87890e5e 0xc44058957102e 0x4dc6bb86f91a6a 0x26bc0118517100a) (w 0xe8c05240238062 0x1d9c37785a70c26 0x8846b786750bc2 0xc1c4958281051a)) (q (w 0x7440e787930f6a 0x138426f84e30fae 0x6b440487f91002 0x24b4387890d0db6) (w 0xa364f4885a826f 0xafe1d2851f155d 0xe8e0988d990fbd 0x100628287eb12ad)))) (q (q (q (w 0xe8e6c583a310d1 0x1f8a263c5c91429 0x19ec3164517867e 0x197611e8c568c5b) (w 0x16062dd8acd0b01 0x214a37cc1b90f41 0x6e471748019bd6 0x220401a8a1f0f56)) (q (w 0x1fb24d7c83b118e 0x29263f887f51222 0x2054408890b1019 0x1e1c4838a490366) (w 0x20440d987f09493 0x1cb40d983c29553 0x1b3c31688f895f3 0x18b604783df13b2))) (q (q (w 0x152247ccb991469 0xcfc62b438d871a 0x1c69845498272 0x2f0e18787b29613) (w 0xbf463d8e3d0cdd 0x21c6134c2985f2 0x3f46db4c3d8476 0x13345ed84909a63)) (q (w 0x2a643c387150e16 0x89410e854a97b7 0x170e2e18a9a9a6b 0xe6a178c39505e1) (w 0x149c06c4a9b9c2a 0x141e2838e409a93 0x13dc20b891b0f01 0x1e026a7c5c70ca6)))))) (q (q (q (q (q (w 0x2dac10a4ae995d2 0x19445748465145e 0x156c4dc8d5f0c3e 0xecc2ba8b45098e) (w 0x25e46a7839b185a 0x284c1728ce2898f 0x21ba4bcc341047a 0x216a4dcc8710a3e)) (q (w 0x8f44944a2f9a72 0x2dae1e48aae95d3 0xe6a69cca9f1859 0x19625f2cbe51e16) (w 0x320451d4d4f806a 0x356639b85709477 0xa6a6b0c6fb0859 0x90a6b5cc330532))) (q (q (w 0x11940c74d6d8d66 0x35fe368819e9af3 0x2322518c0351461 0x2042464c5bb166a) (w 0xd1259ac7ab0372 0x362e3c787a58f4a 0x364651181b70372 0x1c5e227871714c1)) (q (w 0x3032645cc8b1c89 0x50c2664c0d8abe 0x1f47174d99889e 0x220c40987ad1b5b) (w 0x36b61438dac9b6b 0x366e2788d9b09ad 0x36de46f83510fd9 0x22bc4658d3f113d)))) (q (q (q (w 0x201a44fc5370a62 0x1f440846f98df2 0x940164d3f8f56 0x1f4c0db8814805b) (w 0x7ec1cb80729b77 0x2eae30b8baa80e7 0x19626dec3ef17d9 0x2bfc3ff4ddd9b5a)) (q (w 0x30644764de79b3e 0xa742d187ce9bd7 0x38ac5334def9022 0x20441428283060e) (w 0x1f3c44088c71076 0x30e2440cded1602 0x330451f4dfd8ae6 0x380e61c853b1983))) (q (q (w 0x39c0c6833919f9 0x5bc01a82f70572 0x5fc2598e0306da 0xdc43c681d5035a) (w 0x376c25e80071bfa 0x84c51f8aa10836 0x9461c853b077a 0x2f6451f478d939a)) (q (w 0x2ae429d878d0a4a 0x33f229dc3bd1872 0x63419c836517be 0x379a0c6c03513d6) (w 0x4dc5e9478d8e42 0x26ec3ff8807102e 0x6344d1878d0746 0x305420d851b035a))))) (q (q (q (q (w 0xd414f84b9147e 0x840b7853b0c62 0x1c25e80e70c0a 0x34ca073c53f1542) (w 0xbda09bc53b104a 0x39c09b8025004e 0x11bc30d86170a7e 0x20e2013c0070c32)) (q (w 0x9c29d84b91586 0x26fc259800708de 0x6dc07a8ea0804f 0x1f2440588b1119a) (w 0x27ac74040e790da 0x1b3c57f867b0746 0x3a945334137806a 0x2b0a0b7c7d5102e))) (q (q (w 0xa0470a8b290966 0x4c1a0892b1102 0x196437186cf0cf6 0x1c6451f418d806a) (w 0x840738aa10972 0x2c2a237c027097a 0x2a8425c8a3f182a 0x5bc23788810672)) (q (w 0x4c367867b031a 0x84073853b006a 0x1ffa0c6c027097a 0x39c0c68d9f026e) (w 0x1bdc01384bd0042 0x12f4010802701ce 0x3302013c4a906e2 0x9e1b68027137e)))) (q (q (q (w 0x39e4068da31165 0x1faa09bc1191471 0x35ca0c6c80b0366 0xe8c02c446f8976) (w 0x16614f82bd13da 0x48c06e844517b5 0x2b741d181690176 0x11bc53c8a2b083e)) (q (w 0x6b401a836d0582 0x2b40858dc903fe 0xaf60c68d731446 0x16406e836d02d1) (w 0x2b7405d844f0246 0x28ac20f846d1276 0x11bc53c84b5097a 0x42c6e481ff035a))) (q (q (w 0x6347068d0b015a 0x3bfc26e8a231ae6 0x288c6b9819b057a 0x48e0d9874a80b3) (w 0x25c01980ad0171 0x2dc02a8436857b 0xaf40918093015a 0x288c6b981ad00b2)) (q (w 0x107c53c4059831a 0x814602441f8336 0xe944d68b9b087e 0x28cc3f68a490fe2) (w 0x270c3f087d9169a 0x2c0a102c7890e5e 0xf7c0a086231696 0x8143f78ea70a1e))))))) (q (q (q (q (q (q (w 0x1c3c38d850d1dfe 0x63401a86cf0df6 0x12ec3f187d90fd2 0x8166b984bd1276) (w 0x16459584bd15f1 0x182a236c7e30fae 0x28b4257446f859e 0x112c22487e70fca)) (q (w 0x1c9c2908bb3088a 0xb542d9856d0cea 0x1fa43f587791312 0x1fbc33087e10fb2) (w 0x8945e186071682 0x181c48886610c6a 0x14ee486876a896b 0x12d63fa8661096a))) (q (q (w 0xc043ef836d0fb9 0x74c3c8829516da 0x1fd425a8995035a 0x167225ac7f51786) (w 0x260c264460b98a2 0x18666c0851a8993 0x186e663849d1975 0x1bde0068d5f19e9)) (q (w 0x247a38ccde30ab1 0x1d2e6698cd5181e 0x30523c6c98b10a1 0xee421885151aba) (w 0x16fc12547e58f02 0x20966fb83ef1017 0x79c23481131501 0x20e64c5809d0136)))) (q (q (q (w 0x76c0ef8d19106d 0x17a43b386129103 0xa842c78c1917ea 0x19f4674873f0b52) (w 0x184e1a087110cb2 0x184c2f486870bb5 0x270c150858f1832 0x196433e8ce90e7e)) (q (w 0x103c1a0871108f6 0x2c12309c5a90cbe 0xbf42078613079a 0x11ec67489c30bb6) (w 0x16a432f83410e22 0x233c44288430512 0x21dc47285d5140a 0x103c4f882a0881f))) (q (q (w 0x175450286590cfa 0x1e46f242a190ee 0xb7a03cc1a1033a 0xb7e3c489bd0e7e) (w 0x37a207c4fb1ad1 0x37e17f885f06da 0x1b6c309c0351219 0x37e06f87d08cbf)) (q (w 0xa1c47488ff0f59 0x37c46682810512 0x38343988db48d0f 0xd446688cb107e) (w 0x1c7a3d6c68701be 0x2f415e80ad00d2 0x1d40478e3b112e 0xdc44098db51c5e))))) (q (q (q (q (w 0xd440f587f3039e 0x2c043d688f1069e 0xc24180885f0d0e 0x220c41f88ef061a) (w 0x196406f88cd1196 0x37c25e8eff006a 0x66c0568d5480d3 0x2bfc06184cc81bf)) (q (w 0x1a1e496871b027a 0x1c7e6b58e571799 0x194a2dbc4110b6d 0x3ec34e47ad96b6) (w 0x171c58f469d88a2 0x6d42e547d1871e 0x68e0a181a2836b 0x1abc153844d0be9))) (q (q (w 0x29543a187450cce 0x95c11185d70b72 0x338c1e580490032 0x196435f8c6504fe) (w 0x2a643ac87890e5e 0xa9e28f870d081a 0x5ce0ba81731281 0x5d65fe8ecf1221)) (q (w 0x11363e987c90bce 0x16e631d8bcf1591 0x271c2d08abd17d1 0x1f544ab85c10ca6) (w 0x158422680690b72 0x246c1ce84990f96 0x28d425383ef17b2 0x1f4c33084a10f92)))) (q (q (q (w 0x2b42226c7c10952 0x244430285fd188e 0x1f3c2538529146a 0x1f4c3e487c10e9e) (w 0x26b22dcc7cb0952 0x7ac37583c904e2 0xb5c3078221049e 0x16a448885db0b22)) (q (w 0x1f1c3df87b70ac2 0x1cbc486874d080e 0x1f3432d87890e7e 0x28d41ed84a90fa6) (w 0x2c7c3e746af8f92 0x129c25484190d5e 0x1f543e587c9146a 0x126456446af8b72))) (q (q (w 0x14a425087c10862 0x16e635784a90b72 0x18243978b6b0719 0x19842b089110f12) (w 0x28d4203848d0f8e 0x1a425487d30f92 0xb541288568871b 0x1cfc31a86410b1e)) (q (w 0x1e2423b876b0eee 0x196c4c48bb3121a 0x2c7c3ea85a70c0e 0x1f243df87b71546) (w 0x1f2c28f87d3080e 0x1abc1c687ce8d5f 0x1f2c2dc80690a3e 0x1f2451a84a9094e)))))) (q (q (q (q (q (w 0xdc44cb438d8f9a 0x3aa428d8c43015e 0x14945348eb119a6 0x105c1dc84a90bce) (w 0xe3448d83ed1316 0x16e63e48a350f82 0x6b40d38e2f0f69 0x1edc754851b0502)) (q (w 0x1d420b87c70f7e 0x246c1f686591316 0x1f2451a87c1071a 0x6b45dd8a80882f) (w 0x1f54568899b0bee 0x147441c8a710f6a 0x1cfc20b87cf0e52 0x12a432c8789124a))) (q (q (w 0xf6c1dc87cd094e 0x246c4c580750832 0x28d43e084a1071a 0xd42dc80690f92) (w 0x1dc422687ce871b 0x1f2425487c1071a 0x24343a68b9a871b 0x105e3e986610b4e)) (q (w 0x2bcc488860f122d 0x1edc19c86530faa 0x1b8c5bf87c70f7e 0x105c144830d0cb2) (w 0x1e0425487d30cc2 0x1f2476a838d084a 0x5d403444178f96 0x129c20b87d30f92)))) (q (q (q (w 0x5d625487cb0942 0x1f3c20bc5bd1999 0x1f2451a84a902ea 0xdb418087ba82eb) (w 0x149c4c0825d0b8a 0x14ec31a425d8b7a 0x2ff43ea86070cb6 0x1f4c253825d00d2)) (q (w 0x17845cc855f0952 0x1f242508a350b7a 0x3534034425d82ea 0x10743ea87b316ea) (w 0x13744ab8c811456 0x1a8c5c5444d8f92 0x9642b6866f0896 0x2bcc377444b8c0e))) (q (q (w 0xb54225898909be 0x1d6c3e387bf0f6e 0x15ac11286610f0e 0x15b4375846e8897) (w 0x190c32084df0b66 0x1f1c3df87b70896 0x1d6c48687770c0e 0x15ac11286610f0e)) (q (w 0x17bc28e87288897 0x1f1451684450932 0x1dac3ad86350896 0x1a4303890d0f0e) (w 0x16243e48a35080e 0x1f4c33081750a82 0x112e12e87cf0952 0x112c63484991691))))) (q (q (q (q (w 0x129c25487c90c76 0x97612e81750942 0x26042e183f717d1 0x170432985270b36) (w 0x128412e87d517fa 0xe342128175089a 0x1f2451a84a90fa6 0x12a46a24175894e)) (q (w 0xfde232896684bb 0x19042af89e30f9d 0x1a2225c6350e22 0x112c302860707ee) (w 0x28ac3de84a90fa6 0x196433e84a70f92 0x97448687770ed6 0x1ef41a081750f9a))) (q (q (w 0x11944fb43f784ba 0x112e25384a91182 0x1ecc2e38d151405 0x197419c833f0ca6) (w 0x1ef41c687cd146a 0x129c515817504ba 0xfdc3ea844b0252 0x3a3a1fbc0350f92)) (q (w 0x19644928a4506e2 0x1ef42548aa5006a 0xe341fb87c504ba 0x129c3e489570897) (w 0x1ecc68a878e889b 0x1f2411e899f1a2e 0x196c0ba87cd071a 0x11be1a084a90fa6)))) (q (q (q (w 0x1ecc034834b0ef1 0x112c26e8c810fca 0x12a43e984a70f92 0x1f541fb825d0f7a) (w 0x2fd46a1425d889a 0x1d3416b860f0dde 0x16a44868911087e 0x101c3e387bf0f6e)) (q (w 0xe343e687c9146a 0x12a43e9866102ea 0x24421fbc25d0f96 0x2bf4608444b8c0a) (w 0x11045458b530f1e 0x255c4888a450c0a 0x28d425383f70faa 0x5d4294838d0f92))) (q (q (w 0x1f2c25487d30f9e 0x2fd445043f784ba 0x29dc37783390a36 0x1f541d089570e12) (w 0x18143038609155e 0x1e1c488876f05ae 0x129c3e387bf0f6e 0xe343e48a35080e)) (q (w 0x12a43e987cf0cc2 0x1f2c1fb80690a3e 0x11360ba87cd04ba 0xe843778e390ce9) (w 0x34d4304873f155e 0x24443c4876f05ae 0x147c22687bd0f0e 0x1f3c33083f700d2)))))))) (q (q (q (q (q (q (w 0x101c3e387bf0f6e 0x5d43e687c9146a 0x1f4c12e87cb071a 0x11dc32143a18952) (w 0x17c415285690682 0x1ddc3ad86350692 0x24343c38bb30ed6 0x1f443ea865b0c0e)) (q (w 0x1efc3db80690a3e 0xd263e987cb080e 0xd0432085a71999 0x169c58f43f78cb6) (w 0x1ddc1fb83a0889b 0x9743de865b121a 0x11ba1fbc4a90fa6 0x1f143c0851b035a))) (q (q (w 0x1f541fb86051ace 0x1ef41a48529084a 0x1f341c6825d0742 0x12a43e48a3502ea) (w 0x12a412e8a350fa2 0x12a46a287c90742 0x976143878e82eb 0xd2647d86db1629)) (q (w 0x16ec5bb8a510981 0xd4655878e871b 0x6b434c81d10f6a 0x169c19c87528743) (w 0x1f341ef8a510ca2 0x1ecc09c8175071a 0x121c3e283a10f8a 0x13046e2895708fa)))) (q (q (q (w 0x1f040ba87c91cda 0xc341848c9087ef 0x93c2668f1113de 0x2c0433e871b063e) (w 0x1964496833f0a92 0xe843d98139006a 0x1f0c3e987c7035a 0xe863e283df02ea)) (q (w 0x11be287871513b1 0x137428287b30272 0x1f343e283a10a36 0x2e942d38e1a8743) (w 0x1cfc65987cb142a 0xd449687890e1e 0xe842778a6f088a 0x1f341fb838f07aa))) (q (q (w 0x1f040ba87c3071a 0x1f3c3e48eb50f9e 0xe866948068871b 0x29ca1eacbab00d1) (w 0x1a21fbc43900da 0x1fc44c4487997e 0x13bc133407f8f5e 0x26f40978e9684cf)) (q (w 0x14ee4de89c915fe 0x2574101822104f9 0x3cc0ba45698d2a 0xb7629f82dc8ad7) (w 0x10da2b6c39d1861 0xd9e1b385858b0a 0x213a2cdc4ef09ad 0x180c03445b98862))))) (q (q (q (q (w 0x98613080688c07 0x111428e85ed0c05 0x183e3ad8e368c13 0x1a232ccb7500d1) (w 0x23c0d1465b8d0a 0x15ae2b58d948347 0x99a330cb0900d1 0x2aa458042678a02)) (q (w 0x1a1601a88731262 0x288c34ac0230335 0x1c266b986af8976 0xc241868b231ba9) (w 0x137c1bd8745806a 0x1ddc21f8377170e 0x1fa4236890d0e9a 0x6cc55487d90fc2))) (q (q (w 0x342c7648add006a 0x634384893b1c1a 0x1d3e4b58d731446 0x10742f080ad0409) (w 0x137460a8a79080e 0x2b740ff84bb0336 0x383458784ab0fee 0x6340d687090366)) (q (w 0x816511874f1ae6 0x2a4070868100cd 0x2f1c22382570086 0x2c040bd81790c8a) (w 0x1a2c1a884e3155a 0x2a6438a890d0eee 0x24b433d8b071952 0xd40988aff01f6)))) (q (q (q (w 0xd4047873c8087 0x222c6d1886480cf 0x38603380a99136 0x1a7a0bcc1b90f4d) (w 0x6dc3c7444784ae 0x6e43da46458f26 0x2eca322c645037e 0x1a0601a844f0c0e)) (q (w 0x1e1239ec14315b5 0x138601a84e10b62 0x5060a083e10999 0x1b2a2d8c13d0d39) (w 0xd43bd82ab04ee 0x1b2e5df88948d3b 0xf4a3a7c98100d1 0x119403443d38a4e))) (q (q (w 0xb2e2f382ca88cb 0x1a215cc2b900d1 0x17fc034461f8c3e 0x17f62fe80688bff) (w 0x1a2300c60100d1 0x24f403445278a4e 0x14962f385248ea7 0x1a22fcc5f900d1)) (q (w 0x179c16445f78bee 0x185e30b80688593 0x18d230ec61d00d1 0x117c0344635806a) (w 0x11c62f3847088bf 0x1a2235c46b00d1 0xd42ed446988d2 0x190601a86408bb7)))))) (q (q (q (q (q (w 0xb1a321c0350c85 0xb0403442c78bce 0x1e1601a89bc8583 0x1a23bac5e70ee9) (w 0x179c29547c3944e 0x1f8652e80688a57 0x1a23f9cac900d1 0x2b1c03448139576)) (q (w 0x20fe56680689073 0x1a242fcaf100d1 0x2d3c03448839692 0x1db63b68068912f) (w 0x1e223c3c0350f0d 0x2b940344789806a 0x20d601a88349143 0x2e3a460cb4d00d1))) (q (q (w 0x2f2c03448cb8bce 0x23a64b38068919b 0x1a2477c5e716f1 0x308403448f1938a) (w 0x24362f38b7a91ff 0x2cfa3c5c0350f15 0x31a4034492d8bce 0x24f664480689277)) (q (w 0x1ad24b3cba900d1 0x331403446b5806a 0xcbe19780689303 0x33224c1cb1b00d1) (w 0x32840344989806a 0x91e01a8246932f 0x2eca114c0350451 0x25fc034499b806a)))) (q (q (q (w 0x267e626806892ff 0x1a24d6cab500d1 0x179c5e649bb9ace 0x271669b8068937b) (w 0x18aa314c5e70c51 0x364c034462b8bce 0x273665d80689393 0x1c8202ec05d00d1)) (q (w 0x349c0344721806a 0x27b66d5806893c7 0x162a501c0351939 0xd4509458b806a) (w 0x284e70b8068940b 0x1a2513ce6500d1 0x2d4c0344a339cd2 0x292655980689473))) (q (q (w 0x1a2528cdff00d1 0x179c5f54a5d9a0a 0x7a601a81e894e7 0x36ca53bcdd900d1) (w 0xd46d34a8b806a 0x25be01a896e9533 0x315a551c0351679 0xd468b4ab3806a)) (q (w 0x1b5e01a86d6956b 0x257a55dc035173d 0xd46fa495f806a 0x2b165628068958f) (w 0x3a4a564c03518ed 0x179c5984acd806a 0x1b5636a806895a3 0x3baa01bc03700d1))))) (q (q (q (w 0xd454b4adb8bce 0x19e62f38678952f 0x29a254fc5e7153d 0x179c2394a698bce) (w 0x2b96779806888e7 0x1a232bc5e70cad 0x1e0403440d981b2 0x2bc601a8c268f03)) (q (w 0x1a2417c82f00d1 0xd45354af39dae 0x1a401a858c94d7 0x2a1601a8a848b1b) (w 0x146250cc5e71431 0xd471745198bce 0x2bfe01a8f0c95f3 0x5f2580ce8700d1))) (q (w 0x316c034417d806a 0x85e10b80689607 0x1a2582cb1300d1 0x2f4403443c18782) (w 0x1aee01a86ba960f 0x22b23bdc0350ef5 0xd410848ad806a 0x2c2601a8d468423)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045341129138190),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073959),(7,5132014178744612506526785484234889),(8,657604719695413264),(16,14362820694),(17,121509457936414),(19,136903090692231),(20,1040455773166624950),(22,13892771975),(24,1085489019654225950),(26,129),(27,1139528917520367730),(29,900811744359817350),(31,11437499272096353927190),(33,37782289562233528018788381),(40,139104395845792),(41,8892398125847945208020),(44,7637776292119451017247),(45,9150287688078612226075),(46,986406527370879090),(49,16616688715103144019930474951534026758),(50,916146356987535491015058538524),(51,43432857034778),(52,1982578),(53,56825306493165181198278796),(55,1139547611097276589),(57,125904551518346),(60,7890565457472423925014783756255249),(63,9150512881256066441231),(69,2028436574840827119644608366379039),(81,1292580927314640918),(82,1540294300586926150),(84,76170370343981558425452575),(86,1026934526373470353),(88,131952066560054),(101,544757697290793403921059741836),(108,124255217016946),(111,1085492868414644369),(112,76170370343981555338436634),(115,69521278119894782356971552),(131,118477903405421912725274630),(134,64987511238522682488291475),(145,5756041752418271371295),(155,968389382498607239),(160,12765556771658379026443),(162,122407096840672632358789126),(164,1825580289944514897476308764278790),(172,8855279415932480438384),(174,1139543211641249949),(176,1288047087694594065),(178,1058466323049701515),(180,981886983952629915),(181,1288072926284996630),(183,5801393134317497642352485331558432),(185,114852565094406978030247963),(186,14429650968),(188,1035907085977788447),(190,91282533493061179851276302),(191,121509928083591),(193,4722636716441554075665),(198,125904685858849),(199,118211594018951),(205,14765203601),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,10551947481162623213590),(210,12765664863547799822362),(215,8855148809893817745441),(218,10551893411576533925905),(235,80273610948643),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,111234457600773039487164461),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,14362001441),(258,10604478497),(262,10847144912192706764806),(264,3357573164031870754841),(266,100066833784966),(267,5050884560279532621497785340199026),(269,91282533294887394091450382),(271,7302553858654636807934968194465862),(276,517972787932479526),(279,103367400792108542871592982),(280,128103306305670),(288,13355924648406880313355),(289,10994736881380184383498),(291,414381198463688733),(292,100616858067082),(293,102266125508746),(302,83572547788824),(304,70730573149158848484409458),(306,1288077327485624345),(307,9335106470618733453519),(308,136905372786861),(309,623988277582909994478114914452),(326,136355146809450),(328,7870367246532081557994390608412689),(332,139104396075177),(334,8855419042361449373723),(336,74962034730071763123576887),(339,1427416491869816153541429444918280167153254434),(344,11289668611578937106450),(345,11289920813158069854226),(346,282270278373146871828672757766),(348,100617462112370),(349,12618036865013211848726),(350,8412647630705620295815),(351,886401642377635721902182555727),(352,100617327632498),(353,1099011914439549075),(354,837769598330101906),(355,837769598330101875),(356,819754100241612915),(357,837768498751094899),(366,134702188298408),(367,512545865875353730115111739414),(368,1058472920723611849),(376,75264524660125465249964237),(381,1053963273782313099),(385,1058472916629209118),(392,74957828277907669257617432),(396,68916926097736737762754708),(397,7505387856700126030729720984199195),(404,9335156003616356540603),(405,65894353330339971014918343),(406,6973675491067398676618),(407,9187577556224219463794),(410,136350045495326),(418,15302107289),(419,960671695881713977011655163933),(420,157787502379040),(425,2515266397298923014271456770277404),(435,76171477306278366437564558),(436,136905372336297),(444,122105197404644304371384354),(446,6937156039043039495884642267111442),(447,64475265903538122851603215419802140704),(449,262471398731836522570574807046),(451,29922832695026112912244742),(454,9334980326390671826968),(464,1058472919313989746),(465,8043618172539943247899),(469,12027664488512367419398),(472,113812943519879),(475,10551803352778528759833),(480,139104932831346),(481,136351656951838),(482,7637843856559558606982),(483,126458200121478),(487,9335137998015349202993),(489,1121529913650503861),(490,1139547608681250930),(491,1139543762404147353),(492,76473745654661373983580336),(494,2028466291749516073564784185065478),(499,12175256455500821782538),(500,12175328513094859710474),(501,12175328519691929477130),(504,9335174025162899685575),(506,8486340029207381065789),(507,62569475050789542951002254),(512,139103053611036),(519,1139531115805499549),(523,9150670557278186954957),(527,125354594410637),(528,138554573168781),(529,86446239720617418101612566),(534,1504245711217672206),(538,113813011087375),(547,277331515939561726011110653986),(549,134698295500903),(550,1117025214175707245),(554,12470404365078758055954),(555,12470512451469814947858),(557,1139531116342124698),(558,8412683685344585105555),(559,120410819158130),(561,1139539913106628796),(562,120410953375858),(564,118211661160562),(565,120410684416114),(566,711654508266266652),(567,481935743771074586),(568,963886882650996851),(569,8043748803866770071667),(575,9335137998015013953709),(578,1085495068847743176),(579,1017933926738837618),(581,111611974221965),(584,188022327492678),(585,188022327492630),(586,157785757630486),(587,1540278906820018198),(593,136904500240588),(599,125358755643545),(602,9150287690829002579996),(607,136904500150425),(611,76473524293739636361691324),(612,1544785255830536218),(613,1558296054712582170),(614,1558295504352788506),(617,66499000698567076326113426),(618,8117553796213210980506),(624,563013732679770189),(638,13208337187768711700553),(639,9298244509318174711965),(643,1139544310683238557),(644,1139536064882999453),(646,856757874586225719177164103711),(647,12765628834750780792858),(648,8671010166567827783815),(649,1540278906819698713),(650,8634116679520659103951),(651,927827290380279867),(652,1139547061341495411),(656,194620672491619),(657,194621209395299),(658,15705333875),(659,129208120270962),(660,15705358563),(661,15436898419),(662,10551929453568162258970),(669,56220806644819971237208086),(676,576510784042254365),(678,4722776342873476685838),(682,73450877604221746274427030),(692,157783609909262),(693,83566574952471),(694,113808983547975),(695,2028404386284037923462673126735878),(696,13282196226605859799080),(704,9335147008513407549609),(705,86871082917903),(706,623996742093032377856529334414),(707,1117024664621220008),(709,7708172341677700124820318760296474),(710,563012631691485213),(717,139102919475354),(719,1115127104275570395223909618900013957127421958),(721,1288077324264357913),(728,856757880895007686586643243027),(730,14905473674646081077292),(731,307042076882518938999410982946),(732,909835988594442294),(735,132506923385005),(737,1139539913509404845),(738,1062978719843827884),(741,10551893412126692392977),(742,1932092074401251350),(743,1080994218401956012),(744,1135039612953886941),(745,1135039063399170220),(748,927827290380050463),(749,1657386792527921200),(761,576524531696025650),(763,134705409843314),(764,134705409581170),(765,100066162319390),(766,134155586912370),(767,134155586650226),(768,134154512908402),(769,124258908258418),(772,97863179329587),(773,9298240006267967348906),(775,4694475664285441633123424192337446827991564322),(776,50180425894264476946820392258879422498),(777,413),(778,13724936103172250435636),(779,139104933027954),(780,139103523496096),(781,4929197530297747504654025319661702),(782,139104664330354),(783,139104664068210),(784,14698152093),(785,1504245711217672223),(786,1360149212691685393),(787,9335156008563756302517),(788,9335169523759611019379),(789,626472622134709627167352127603),(790,3948013107173992423450),(791,1135043461982617780),(794,206716307144808),(796,157232243326993),(799,927841589400092687),(800,1711436585663037500),(801,1711436585662906428),(802,86871620321313),(803,125359158419671),(804,1612345298226266150),(811,1139547059864838259),(812,71335294367430789385797746),(813,1139547609016713330),(814,576519580202524698),(815,321),(816,8486470661086043594866),(817,316950433232153379682829066271),(818,1441220607818858525),(819,14351864145614343323654),(820,120410415939723),(821,14499438098204019736582),(822,14647012050793696149510),(823,14315123789751604543522),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,1067473522573025395),(829,3514655),(830,3547451),(831,3121439),(832,4612231017210795745367),(834,8855274911783164182576),(835,4722776351119813894163),(836,1549697656571709014030),(838,3416349),(839,1080977172481572918),(842,900806797161537566),(843,963870386419859479),(844,16979845277),(845,10662668463157113323554),(846,4243016879569526505487),(847,277331515939561726010775109666),(848,14794739135668052885538),(849,3187043),(850,2069053383902744706177133699153926),(851,990912328437547147),(852,3186987),(853,5801279234161443803774831741747232),(855,711654513299431454),(858,270242368740130830),(859,7464550728467797512414501032820766),(860,4722852930459380867114),(861,303),(862,923324245609709713),(863,3547439),(864,3186995),(867,3383643),(868,3547447),(869,1080977169931173903),(870,3383611),(871,428),(872,287),(874,1017933924591100018),(875,32987429388305),(876,80273610948709),(879,3088705),(880,17594266632214),(881,3547457),(882,5940563244597837381766),(883,2028471242300489109506482273075206),(884,3318099),(885,14942313105852063088706),(886,932353986396430481),(887,15052993570294320398402),(891,75264524642111064458494120),(892,981871589849776161),(893,3514703),(897,1035908187906162790),(899,14765252753),(900,86871887847454),(901,3449175),(902,576519582752784426),(903,3514711),(904,563013732679901244),(905,27808651491857247890653210),(906,3416411),(907,34760011924705550136696863),(908,1044962122311057585),(909,3514715),(911,9335169527061703123088),(912,32989308665882),(913,1080944184179867760),(916,1117024664487215302),(917,1035952723563503758),(918,136351656935452),(919,3481959),(920,139103523037337),(924,1026941125993816267),(925,136905372786737),(926,11585118278274758623263),(927,3481963),(928,8523422703179605336206),(930,517290344743233386695702624854111047516194),(931,10551947481162623221791),(933,8523413693780991590568),(935,1062978720179241074),(936,9335174029561348718773),(937,842271545871089778),(938,14430077048),(939,1058471271187734731),(940,3416435),(941,3449203),(942,13577871057889954422845),(943,7302553858654636807933865796984872),(948,1116972981198831736),(950,1058473471284658290),(951,3449191),(952,9150670557278052737231),(953,1053922586415644778),(954,1062974317032202355),(956,563016481593065532),(957,517946396431958042),(960,995415378846400626),(961,16174678125),(962,17594266599438),(963,420),(964,424),(965,517970588104056911),(966,1040445325591035990),(971,963873136809541655),(975,85772108693537),(978,86321931616272),(982,9335043406478376927403),(988,1139539913106743511),(993,986406529451376754),(1000,1139547061341700301),(1005,9298280541963685626060),(1008,1017933926604423282),(1010,8966158076695923081431),(1017,9298276030116244635762),(1021,381),(1024,8043618185727237677083),(1029,8892389100503594000522),(1033,1139547610761887858),(1037,819735405792378934),(1039,837749804301860922),(1041,8633787858466026315806),(1042,8892389103253648261258),(1043,963869287847886934),(1045,16644759734),(1047,8634067138824910782578),(1048,7822338331537795268742),(1050,940939013525403965817992208413),(1052,1121511768218574962),(1054,4612231017761558331496),(1055,139104060350578),(1056,1026919683100868776),(1058,13758627997),(1060,76170812840636257952587798),(1064,14362787926),(1071,1139542662825287794),(1075,136351656976543),(1082,5839044630),(1086,539769060099315557196938428422),(1088,1630431714076123171),(1089,623996741871657937073956601970),(1091,104576031409769848825667615),(1095,12618505269611363713046),(1099,1139534964968824946),(1102,8043744286519219970071),(1103,1666464917665529957),(1104,124259109585010),(1105,113813010628679),(1106,16644874295),(1108,96723363809133163582980128),(1109,121509928083654),(1110,1193225992035504769351963476334033625973735442),(1116,138554572242993),(1120,1062978720179503218),(1124,76473450479738995382894798),(1125,579422437386274564424498511987),(1126,9335174022963272540274),(1133,131955220398129),(1137,1035914782559559695),(1140,777500097263769101223275757627),(1143,8117553798412569755763),(1144,9003029041347177382002),(1146,901317066687058524539715936288),(1147,196819561537571),(1148,1085496718383677655),(1149,3383583),(1150,708177871660773688811612012558),(1151,986399381619105906),(1152,68722698223645),(1153,10551947470165694996502),(1154,2941215),(1155,3449209),(1156,13208332681419566997559),(1157,1693419988130340967),(1158,1058466323318284403),(1159,13893189647),(1160,66528239034471),(1161,594245071879327059109264850984),(1162,932325396946477086),(1163,15053052125886106165314),(1164,13893189703),(1165,127008023109834),(1166,74962256293719262832951494),(1167,118211392684167),(1168,4026925088),(1169,129206509478030),(1170,3547423),(1171,118211392708743),(1172,1360143716006101034),(1173,1441220604195110944),(1174,1139547061006073971),(1175,136905372278929),(1176,1080949679992578107),(1177,13892698183),(1178,13892116495),(1179,10551947470165694996494),(1180,1360145915297792014),(1181,614090803705735665615608791154),(1182,15168348274),(1183,282280554095039643588122443794),(1184,14020088512500852293692),(1185,38687840102695747849551898),(1186,139104396075240),(1187,4427691511729749327906),(1188,837755302798901281),(1189,14020088508102268911676),(1190,3416379),(1191,37781108803955435071840278),(1192,1540278906819895327),(1193,1134987379708313724),(1194,139103523045529),(1195,139103523545288),(1196,32438814507037),(1197,16980336800),(1198,3481903),(1199,270242368471695374),(1200,1080990366620844071),(1201,136350113136698),(1202,9298240006262598221958),(1203,990912325082046578),(1204,16980418780),(1205,136899802136609),(1206,3210048738393644548118),(1207,56628540211214),(1208,16174678176),(1209,767614100285683726121861111835),(1210,1139536064883155144),(1211,3416445),(1212,4722929491650898485296),(1213,16309330098),(1214,100066228912182),(1215,1139547610090455154),(1216,68312389450507019835555954),(1217,76171182131349938308202610),(1218,32438814482449),(1219,576517382991372310),(1220,1441184319573041169),(1221,127008023109774),(1222,125359158321294),(1223,10552181672741024563231),(1224,139104395829424),(1225,8892371088853662244999),(1226,1310813),(1227,71032915325059894437576818),(1228,1058466873409265803),(1229,63779392733266),(1230,8855473046524315656291),(1231,9298276030114096889970),(1232,8486484121853924925523),(1233,138550948626493),(1234,1035930179346415677),(1235,1121529914053157045),(1236,1135035759427665981),(1237,113261912719438),(1238,71032952232058840738758770),(1239,15975961310915394265102),(1240,16711598166),(1241,10551803340134145040398),(1242,1771058585456223633422),(1243,8855405529915917942896),(1244,8634112156672665083962),(1245,1099002568590942322),(1246,9335169526508390031475),(1247,2040037),(1248,1085492868750606512),(1249,3481969),(1250,1139547610761625714),(1251,1139539913106604205),(1252,139104932921458),(1253,1121528813870399670),(1254,8338874179505261527154),(1255,16174678121),(1256,16711901344),(1257,1035947773277192231),(1258,247607957051781775102520213519),(1259,1121528812594897041),(1260,416),(1261,264949393987766173110248816646),(1262,9298275992726473170974),(1263,122407096840658888262115343),(1264,1360145915297710094),(1265,1049459124130234482),(1266,50780788071051228687237254),(1267,136351656902710),(1268,136355146186807),(1269,136904499765393),(1270,8412701704137785655410),(1271,16644243511),(1272,1117021362931564587),(1273,990912328639144095),(1274,1612345298024710199),(1275,9335079442422691332250),(1276,129207784136843),(1277,68722698215453),(1278,129207314800782),(1279,1139543212648317098),(1280,9335079442422691348680),(1281,409871001766641678),(1282,58827899101234),(1283,990912328639144083),(1284,139104060407989),(1285,11585073225236054728730),(1286,1630362445917274171),(1287,3416427),(1288,127007486189710),(1289,1139547609687883890),(1290,132506990731465),(1291,806238351946498182),(1292,9298276019114752237646),(1293,1058466323049865370),(1294,1139543212648317114),(1295,16107307057),(1296,1540294300586926102),(1297,86871888756769),(1298,1026938926433665174),(1299,9335174022961191690354),(1300,129207314784410),(1301,125359158419656),(1302,129207314825421),(1303,8634112154473641828406),(1304,343),(1305,9335110974215340597362),(1306,15302582476),(1307,851282596235452572),(1308,1139534962821079154),(1309,125357748641949),(1310,1026941125658214554),(1311,16711975116),(1312,927828394858102817),(1313,120410617782426),(1314,16644489368),(1315,986402131606552718),(1316,1121520564311597170),(1317,233649442471950),(1318,74962034874235885305725080),(1319,139104060407869),(1320,8338910223695174844530),(1321,120960977641674),(1322,307042983687456028022492430370),(1323,136351924568119),(1324,1139539913039519931),(1325,1080950781651836958),(1326,9335174026812368273522),(1327,129207314800838),(1328,12765561280206010277919),(1329,118211594494102),(1330,819734300642762767),(1331,10551929440923711389721),(1332,981902925864427635),(1333,50583642456090),(1334,3221569574),(1335,8634067138824709456076),(1336,13356005721448725102666),(1337,986405980031524979),(1338,136905372786864),(1339,990912327095312498),(1340,15302492313),(1341,16174096433),(1342,104576695564619044209549341),(1343,10551803340134145040406),(1344,1040449725517127830),(1345,932353985725317264),(1346,72544035498893657992978474),(1347,1139539913509396685),(1348,1139539913509298381),(1349,517972787932512298),(1350,11878613030),(1351,3210048751038095417370),(1352,9335142492817743012045),(1353,1085494518957400233),(1354,1139547611096924190),(1355,409860003831472150),(1356,25233924197),(1357,9187564041576107311280),(1358,963857191877664907),(1359,9335169526510470668403),(1360,13893189767),(1361,43432857034774),(1362,1802273),(1363,130304208887976),(1364,1080950782457413665),(1365,711652309847171095),(1366,12765709898993713274909),(1367,13208413754460270772294),(1368,1121523315976364201),(1369,32989308600346),(1370,355817358729936913),(1371,8560329705974331457736),(1372,1040455772629557383),(1373,4243233078744013463607),(1374,129758144356491),(1375,11585037213481465954335),(1376,1058472370632253645),(1377,71032878431571747421151432),(1378,9335174029561080111218),(1379,517946946456313882),(1380,14020088505352482938909),(1381,8707921672962785788108),(1382,62266542610603327629811734),(1383,1139544311086096562),(1384,8670987648570161209459),(1385,103915862712458),(1386,136905372827879),(1387,10551893412126692425745),(1388,1085496717980688557),(1389,76473708761182573218447475),(1390,981871590655082529),(1391,113812742324363),(1392,1414162721943052317),(1393,1035948325181448397),(1394,68916852360312683276427378),(1395,11142914413086481104910),(1396,11142315362309506523184),(1397,1053962173465329862),(1398,1135039612953886924),(1399,9335151511563212128460),(1400,56628540162062),(1401,990912328974811250),(1402,13892698187),(1403,16617114724944771795730637837180223498),(1404,1072086299601816092997629239310),(1405,14765236369),(1406,13758603409),(1407,517964540790104090),(1408,68916815462319288170643570),(1409,76473745587107379573063794),(1410,1139547610090717298),(1411,76473745654662473360932978),(1412,11807033199946923212832),(1413,1139531665762771132),(1414,9335137995815588044944),(1415,125359023718553),(1416,1040449725516931207),(1418,175929444237344),(1419,139104597401805),(1420,9298240006267967611082),(1422,9298240006267967471818),(1423,1117025214578606280),(1424,10551929440373620023313),(1426,626472924366164552817562976456),(1427,120960977616923),(1430,1062225097152077373564198781040),(1431,1139543212648267957),(1433,9335169526511544410281),(1434,1080950781652107297),(1435,7383693401798483610300883088785451),(1436,76473450484245344258850973),(1437,1139543212715376813),(1441,8892389103251701981326),(1442,1085494518957662409),(1443,76473450448206100000374941),(1448,1044962120432017577),(1450,76473450488742895968469198),(1451,14905514202091300945954),(1452,127558852821063),(1454,76473708761182573486997692),(1455,168229171781655),(1456,916177787583101432530488442964),(1457,222108463186019),(1458,1085496717980950733),(1459,13318999609771288756258),(1460,175925887369248),(1462,68723436552224),(1463,1058470172011749515),(1464,127008761258150),(1465,1135043461982617789),(1467,139104396075209),(1470,14698127505),(1472,76473745663674068514472104),(1473,12618090908207934595091),(1474,10551929453568162258958),(1476,1135039612953878729),(1478,14765252761),(1480,1414224295265525810),(1481,1026942225773822109),(1482,1044962122311057576),(1483,1139544862318362829),(1484,132506923630797),(1485,1657391190910009447),(1486,1085496717980852429),(1488,119856968966234),(1489,1121523315976560841),(1490,1044962122311319758),(1491,132506654679185),(1494,139104932921525),(1495,1139539913106481325),(1496,1139547609687875765),(1498,166029477363753),(1499,1612416766616059942),(1500,127008023109647),(1502,129758144053347),(1504,10551929466762301792281),(1505,85772108505116),(1506,139104597278893),(1507,208915598639157),(1508,130306826453197),(1514,13097638680886774136866),(1515,282282369181081190045405478946),(1516,129206509478086),(1518,15237942913235048685655),(1520,1044962122311327951),(1521,126458200187082),(1522,1058471271456170188),(1523,1058472370967855311),(1526,1058470170803519626),(1527,1026919682631098536),(1528,132506990256273),(1529,8892389114799929794740),(1530,15089945614031377539106),(1531,8929215044004330725581),(1532,8412701696994047139994),(1533,13651153627726985224245),(1535,129207784562827),(1536,127007486197961),(1537,1058472920723677391),(1539,255045873673483131460744527882),(1540,34458075451054093767082002),(1541,8043708259925788049435),(1542,1612416773058781282),(1544,9335151500564874297500),(1545,13893156879),(1546,125359158288584),(1547,1441220604194979857),(1548,68723436568618),(1549,129206508986507),(1550,1121529913046376658),(1551,86446239720617418101612558),(1553,1135039612953886923),(1554,9187564043225576104141),(1556,117276946786431952537042978),(1557,1094498968694907027),(1558,1139543212648333516),(1559,86441553801713007995387935),(1560,113812742193227),(1561,139104396075184),(1562,75264524660099074420359198),(1563,1338782651207984607975840436797446),(1565,133055538421906),(1566,4722830397065933545483),(1567,837767398367150230),(1568,1085494518957547689),(1569,100067437764751),(1570,136905574113449),(1572,1121483178768482438),(1573,837768498281513018),(1575,8855491084563197567006),(1577,1139543211507310793),(1578,139104932888736),(1580,103371643899063401735405647),(1582,1139539912234213546),(1583,136351925583930),(1584,963152109616575732607795412998),(1585,1612416774937829414),(1586,13208386729564038815782),(1587,13208337187767973437495),(1589,2150183023526277184971203076702218),(1590,136355549216880),(1591,1292596321081548822),(1592,1080963969751326737),(1593,8892357563211104788625),(1594,995408229805039670),(1596,224308023345251),(1597,1747451634491203618),(1598,138548666663033),(1599,122407096840658888262115334),(1600,125359158263965),(1601,136355548889143),(1602,1819509228529131554),(1603,819754099772031030),(1605,1094503917571309772),(1606,119861130453138),(1607,262466865186225991416331493382),(1609,120960977551507),(1610,1139544311152943261),(1611,1121528814138884324),(1612,136355549462640),(1613,125354862911633),(1615,113260302041103),(1617,626470506330030860124707995828),(1618,1139547611231649965),(1619,11585118287072999202845),(1622,626467483757186866425871523994),(1623,9150666051479267508390),(1624,1080977170870697999),(1625,1540287703248683087),(1626,8523328117690885980304),(1627,927828394321231905),(1628,98416425255046),(1630,1058470170803470504),(1633,8523382168583599734931),(1635,1040455772025569414),(1637,623990696615262441643948867729),(1639,8412701704141543784598),(1640,127007486189734),(1641,1040455773166624934),(1642,8523413693780991590534),(1643,1058470171944542378),(1644,9298276032309361516649),(1645,8855473096552094556231),(1646,129206173646957),(1647,129204025663563),(1648,11031603344631304355874),(1650,8486322015906839584791),(1651,118211661652110),(1653,1876080),(1654,8855139785649448001595),(1655,188030649032726),(1656,113812943659143),(1657,9298240006267967209642),(1658,1121528813870399654),(1659,136354072313911),(1660,9187573052624592257192),(1661,911198831170329072692273528880),(1662,1080943083996545056),(1663,8634058074443668545626),(1664,1049465171377447046),(1665,136905372827849),(1667,129207784546474),(1668,1116991675178483832),(1669,1134992876326101023),(1670,8523413693231168536710),(1671,102264782921786),(1672,8855274911783164182555),(1673,136350046289950),(1674,125358755258513),(1676,13355924648408021327914),(1677,136351656837136),(1678,129207314800775),(1679,139104395591853),(1680,810742502202261534),(1681,711647913545687070),(1682,8523328107792261324935),(1685,1094503917638443174),(1686,995415378779332754),(1687,1139539913509134509),(1688,11437373171306787553299),(1690,196819494387753),(1692,76473708765689471985025243),(1693,1135026966354985116),(1694,136351925338170),(1695,1080950781652107279),(1696,125359158386845),(1697,13577348635934797389872),(1700,1094503917570711699),(1701,1139547610761617589),(1703,432),(1704,1135039057962598461),(1705,8855419025868774957083),(1706,16175046832),(1707,990912328639144093),(1708,15053083657681976754216),(1709,1630362445917470779),(1710,133606435250377),(1711,124806650757288),(1712,1932087675817869326),(1713,1121521666239357131),(1714,9150404784419448447030),(1718,14905446625006609326090),(1719,1080950781651591198),(1720,120410617364555),(1721,86871888822305),(1722,132506654736553),(1723,8486430102296889712670),(1724,1094495120403849351),(1725,1040418382992457758),(1726,62476251402708055010567875212901515298),(1727,17594266632206),(1729,810742502202212376),(1730,1053941280395296874),(1731,8043708243427744768027),(1732,1035941176207327271),(1733,86321326653456),(1734,563012083009732650),(1735,102266796187706),(1736,86871082541087),(1739,1053944579600334891),(1740,104576326557677776622018591),(1741,8929210537652098646162),(1742,6125540270295956658547411164413986),(1743,7896044219949998620695),(1744,963870386016215063),(1745,562999985160060959),(1746,1035926881885814886),(1748,1117019163639873575),(1750,1072094763337013057207394361361),(1751,68727060520992),(1752,411077715929231053555777610326019267510278),(1755,1135033560404377661),(1756,2914801757321091604502),(1757,1116979579208007713),(1758,8670987641972487307402),(1759,8929210537655118545042),(1760,8855211862487154671756),(1761,1035914785915191329),(1762,1117027412125221016),(1763,1067448230181216398),(1765,1711436585126035516),(1766,11142108172536653242382),(1767,3948013091777675517969),(1768,297140974715081604424039538722),(1769,91284894117785883143143462),(1770,7708226811946787259666526789664816),(1771,129207314800655),(1773,127007485730951),(1774,38689315873739144752783377),(1775,1914089222441812010),(1776,1058466873409659027),(1778,117570471193471488694116358),(1780,119858982232154),(1781,9298239938636793921578),(1782,7583793184),(1783,708174246064032567532456902743),(1784,1085497266461548686),(1785,761889),(1788,1085496717511073962),(1789,846779546229489707),(1792,13208332681419566997542),(1794,117570471175457090184601610),(1795,16616688715104353277841031299877453839),(1796,16979828889),(1797,8855491110951476633678),(1798,139103522988177),(1799,921139219441970303187357696050),(1800,139102986346675),(1801,8892393622246237094026),(1804,15369429022),(1806,1058470171944542394),(1807,1612416773058781222),(1808,891425031574052344718489354278),(1809,136353267761230),(1810,601711705544336766525186425038),(1812,1116991675178483767),(1814,1121528814138876132),(1816,136904500289693),(1817,136904499789981),(1818,1116992775227015336),(1819,4125806661722910743014263376384913609589063714),(1821,14942159955973921456143),(1823,950361788171845811),(1825,1139540462795194525),(1827,119861196570648),(1829,1080962878159519856),(1830,16979853469),(1831,139104932888609),(1832,111829881506892948957519927),(1834,8782530966338483356790588807725070),(1835,139104395698349),(1838,1414189110893436978),(1839,6368958896100940945218756199923752),(1840,113813010768017),(1841,1139547611097522381),(1845,13429788193594314154028),(1846,1117010368755138712),(1847,1026919682966642856),(1848,139104396075057),(1849,1139547611097522349),(1850,4036603679599397980529884507149926254457978914),(1854,1010267275345448851108805279782),(1855,487304290122605574901487157182466651111458),(1857,13208386729564038815799),(1860,1080992565912535083),(1861,708177872841491411418101317646),(1862,927843788423381007),(1864,9150269673679834308631),(1868,9298240005716868702286),(1869,8670987648569691291786),(1873,1135043461848514770),(1874,9298140900131283918875),(1876,72846414748459278966317232),(1879,1022435325195247754),(1881,1135035761441079339),(1885,1121528813803233487),(1886,1040455771018895529),(1887,8670987639219748421766),(1888,1035927979517337616),(1890,7707855447465569746147547103592506),(1892,125359023661201),(1893,6752228991040647921799),(1894,8486484144393913065499),(1897,9298280541963685781725),(1900,708167595791297950662873317407),(1901,981871590654828571),(1903,166033839439910),(1904,131953677172766),(1905,9335169515515353694236),(1906,92487031332919954129707026),(1907,203417369329699),(1908,76473708761179824573808840),(1910,74962293200719308108980422),(1911,1085497266461556937),(1912,2312442299146564760276648040136722),(1914,11585690271164783878194),(1916,576477796478664718),(1917,2535600816101810032318700660940834),(1918,125359157911705),(1922,576519580135342106),(1928,12765664862997775466522),(1929,1139543207480066078),(1930,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa42589cd2b00d1 0xd44c34291806a 0x198e01a8662930f 0x1ae2386c0350e19) (w 0x179c5fb46b9806a 0x2c8e01a8ef89637 0x1ada4d3c9a700d1 0x179c54846b7806a)) (q (w 0x2ca62f38c3a9523 0xf5a2aac55500d1 0xd42f943d78bce 0x2b3e56780688be7) (w 0x1a20c1c0350305 0x3074034497b92f6 0x2cc62f38dbe9657 0x1a259ecca500d1))) (q (q (w 0x16040344b3f9702 0x2d0664a80688b03 0x15225a4c03519f9 0xd47824549806a) (w 0x153601a854c9697 0x1a25a6cc2b00d1 0xd41bf42c38586 0x2d3e67c806886ff)) (q (w 0x1a25a9c0351879 0x131c03447e58fca 0x141e2838068898f 0x1a25adc0351bb9) (w 0xd432e4b6b9aba 0x2dd66a480688cbb 0x1c7a5bccc8b00d1 0x179c44f471f8bce)))) (q (q (q (w 0x186e30d8068913f 0x36b25bdc5e71b35 0x3a8c0344b7f806a 0x25e601a89789703) (w 0xb7a2f3c5e71a71 0x35e403442df806a 0x1a1e01a8686970f 0xa9a4a1c0351285)) (q (w 0xd46ea42a7806a 0x2e3e71280689717 0x1a201ac0350a75 0x24c4439406987a6) (w 0x11be271846e87a7 0x138c1a5858b0641 0x171c313453b8272 0x162e0fe86530ca2))) (q (q (w 0x189e3c4851f1bbd 0x1ae643286b910d1 0x24c64d385291491 0x2e7e438822910dd) (w 0x203440788231ab5 0x397416c85f29753 0xb666a7867d054a 0x176a5d5c56118c9)) (q (w 0x3a0c4254947928e 0x383a5d9c87110de 0xbfc42e4bbb8ec6 0xaac5a54bbf8f9e) (w 0x2f3609c8afe9797 0x23ba415c4a91055 0x13dc4774a5394a6 0x1e62477c39507e6))))) (q (q (q (q (w 0x6f43dd8bcf9c1a 0x16e25e8c8570376 0x24b442e84190882 0x38344ab87990a32) (w 0x215c25e84bb14f2 0x1b3c38780a5073a 0x16e6415885310a2 0x1b3c3878a210f2e)) (q (w 0x1e5e415885110a6 0xc2c090806302ed 0x212c19f8139060e 0x213440c88550f2e) (w 0x745e886130d16 0x1eec07787dd014a 0x1b3c3878a210b72 0x18e415885110a6))) (q (q (w 0x25f45e684dd0e0d 0x16e434b80630f32 0x2144367870f1442 0x18e3ee882b10a6) (w 0xc3c33c8a790f75 0x20ac42b8861125a 0x2da2077c06309de 0xce43cc8ad518e2)) (q (w 0x213c32981cb18b2 0x12f46b186790d2e 0x146c0d680ef147e 0x18c2778a5310ae) (w 0x1b3c38786130db6 0x2144247882b10a2 0x2ac5b441219056 0x72c21683390f32)))) (q (q (q (w 0x1a5c4278653035a 0x12f46b1867912b6 0x1bec09080ef147e 0x215c30986cf0db6) (w 0x18c2778a5307b6 0x2d6442c40ab9056 0x14944c3863710ea 0x19e4477884f0c9a)) (q (w 0x2ac0778a3f1ac6 0x215c03184ef14a6 0x2fd2031c82b10a2 0x212c42e8959060e) (w 0x216437789f315aa 0x1b844c3839f0ffa 0x19e458d8129109e 0x213440c885509ae))) (q (q (w 0x124c224844510ea 0x12f43dd81bb080e 0x214c42b8a3f09da 0x2144367870f1442) (w 0x2402055c7dd1056 0x1c1c0dd8799050e 0x25f2077c7dd09da 0x1a5c0778853106a)) (q (w 0x2ac51f84bd0f76 0x184c3bb87dd10ae 0x353c33e86cf0e36 0x2ae415806310c6) (w 0x7241a889951281 0x184c3bb87dd148a 0x18c43180ab10c2 0x169c2f2885c81df)))))) (q (q (q (q (q (w 0x27ec32082810bae 0x3bc3fe855f06a2 0x1dac31a87770fba 0x2ac4308d650c26) (w 0xd12031c06310c6 0x2914055c06310ae 0x135442740ef8c62 0x1e6459081b50252)) (q (w 0x124c429844513d6 0x1b3c33d870f1442 0x21446d085030f76 0x21842548a3f097a) (w 0x1ff4031885701de 0x215c25d8a3a81df 0x5de0e286208243 0x29120daca311441))) (q (q (w 0x71442b80ab1c66 0x1f72031c06301de 0x2ae3dd85050376 0x2ac42b81bd179d) (w 0x3be14089388157 0x2a9405585050fb9 0x212c031858c8157 0x3b24429886306de)) (q (w 0x6cc3fe81bb0f76 0x1f740de87990156 0x1af453c40ab90ae 0x13560368a78873f) (w 0x2a9405588571df9 0x2a9464084b9148a 0x17f2055c0ab10ae 0x38cc4f344ed888a)))) (q (q (q (w 0x140e0e888571936 0x35fa2dcc3f315e5 0x48452245d78252 0x48642b81c51c66) (w 0x213440c885516b5 0x4843cc87fd0156 0xd1452241218a06 0x13bc59d450390ae)) (q (w 0x395c4de45e58b92 0x1a2e1b089bc8c9b 0x1af60fc835b0c51 0x27ba200c4010ca9) (w 0x393c0d681fb12aa 0x37ec38646ef83f6 0x7ec03785088f2f 0x1a2e345806f82ba))) (q (q (w 0xd4a3ddc07d12dd 0xa1c17e82f915d2 0x1afc5f88b090f5e 0x239446e8d4f0dc6) (w 0x18ec18088cf1086 0x5c4377824d05c6 0x2d1a0b8c5c900de 0x141c0fd8171142a)) (q (w 0x5c62e483610d16 0x152c1a9c72f0f11 0x23746d485dd0abe 0x27fc3a7851d0602) (w 0xb8c0b88c331cde 0x1bc0fd81f303f2 0x383a037c5c90d16 0x19d43b187370ebe))))) (q (q (q (q (w 0x5c617c82fd0d42 0x18ec2ea886b103a 0x1e1c3ad876f049a 0x5c417286488d17) (w 0x193c30285f103ba 0x18ec2ea868b06b6 0x1d6c3b785c9049a 0x11fc61646498f0e)) (q (w 0x340c242447f83f6 0x17240fd868b8c6e 0x26e41ad86530c9e 0x11fc31885c90c92) (w 0x1af462f46498a56 0x12c442846bd8b92 0x194c345864e8e9f 0x1af4324886f06b6))) (q (q (w 0x19262e481fb05c6 0x3b343f6833f158d 0x27fc67f81708d17 0x4e40ed8233115e) (w 0xcfc505831d0602 0x14ac126863b0baa 0x1dbc6a7867d0556 0x192434587870eb6)) (q (w 0x1fba35ec5e500de 0x11fc032475f8a3e 0x1962e4864f0c0a 0x27fc180875f02e1) (w 0x1f643f4806504be 0x1dbc3ad868b0d7a 0x14ac32482ab0f0e 0x1bc126863b0baa)))) (q (q (q (w 0x4e445d40658bca 0x194739864c80df 0x1be03787f480cb 0x248212fc2811241) (w 0x11fe68f82810dde 0x27ba2f2cc631289 0x27140fd89570976 0x11fc19c865300ca)) (q (w 0x4c403340658b92 0x1a74591447f8366 0x19361b880aa8c93 0x1a2e3e481bb0fd5) (w 0x132622784c91441 0x1fd234ec20705d9 0x27b235ec7af037a 0x260424380d901a6))) (q (q (w 0x3660038cc681a7 0x29d42b985250e31 0x112423d899a8ddf 0xf361e684fc8893) (w 0xb1a0a3c1470ef5 0xcf471b42db85b6 0x1c6622785f289fb 0x252a0d2c4e30349)) (q (w 0x13bc4b4475f8ff6 0x1dee2d486268ec7 0x23523f5c2891251 0xce41a0833f0802) (w 0x100629e853f0726 0x1672426c2530485 0x231229ec53d0a72 0x2acc119853d047a))))))) (q (q (q (q (q (q (w 0x22c443681430802 0x7dc0fd83711a42 0x38d229ec36d03fa 0x7ec0fb81fd137e) (w 0x229229ec53d10eb 0x13c46ab48a5937e 0x22941b688569163 0x10046f68cea90af)) (q (w 0x1c8242bc85710da 0x124c4bd8193053e 0x33c255882708e2 0xdb4436826b0802) (w 0x6b41cc81b70f92 0x7f40fb876310ae 0x11143c3870b10ea 0x14f426c848b09ae))) (q (q (w 0x64e43a8e1903f6 0x6341b683650315 0x1d8c42b81ad06e2 0x64c0fe81fb0a7a) (w 0xcc765418b90ea 0x348441881b70f92 0x604038814d02a2 0x7dc1c981fd00e6)) (q (w 0x6b41cc839703f6 0x19bc63085fe8067 0xc3414f823b046a 0x1c845598013059e) (w 0x54443688310802 0x14fc1c9853902ae 0x20b42978399072e 0x632009c12910fe)))) (q (q (q (w 0x2344009807186e2 0x4e43a88570a7a 0x1a2c065815706c9 0xe640198013097a) (w 0x14f43b18857035a 0x4e43a81fb03fa 0x4c0af81550319 0x4e42b853d0316)) (q (w 0x4a019c07110ad 0x14f443a803309e2 0xce14587ba8027 0x1f5a038c0131c19) (w 0x1e4c1438985068a 0x35401289150236 0x1c2c44740258026 0x3ac22288050f0e))) (q (q (w 0x961b687ff004a 0x92039ca310925 0x304c3c240258936 0x3232065c02501d6) (w 0x3546b9864516fa 0x48c64d80108237 0x32c0dc811b021e 0x4c24d802501aa)) (q (w 0x1734367401195be 0x32e1b68020804b 0x1114087c39d0049 0x287c5b440cb8196) (w 0x127407580ca8237 0xb408e40118022 0x1892008c01101aa 0x42016c8ed1d66))))) (q (q (q (q (w 0x32e1b880118936 0x214206ac4cf1a59 0x3ac1ce849d092e 0x10e4367870f088a) (w 0x4600880cb0352 0x2fca065c0131a29 0x4c1cd411d8026 0x55600989548247)) (q (w 0x12ba0abc01312ad 0x4c51241818026 0x63600989748317 0x2b0a0c9c0131469) (w 0x4c48e41a98026 0x7ee0098a3e83ef 0x220a0fec01314f1 0x4c004428b8026))) (q (q (w 0xd9600984a28013 0x30b21c9c0131649 0x4c46643978026 0xe6e0098b928733) (w 0x12fa200c01318a9 0x4c64b448b8026 0x1276009893a8937 0x1422251c013199d)) (q (w 0x4c42044af8026 0x14260098a3c897f 0x27da297c0131401 0x4c4cb45398026) (w 0x14fe0098cac8a7b 0x27b22e6c0131829 0x4c513468b8026 0x1eee0098b388ec7)))) (q (q (q (w 0x38c23e4c0131935 0x4c71948278026 0x20c60098bee905b 0x3ba2420c01317f1) (w 0x4c22e48578026 0x21b60098d6288bb 0x1ce243ac01315c9 0x4c3b847398026)) (q (w 0x1d5e00987568ee3 0x28aa43fc01318e5 0x4c6a048838026 0x22960098c80911f) (w 0x85a462c0131601 0x4c1a242178026 0x2336009898c868b 0x1cc2056c0130159))) (q (q (w 0x4c73747318026 0xc66009831891a3 0x27aa3a0c0130e81 0x4c00648d58026) (w 0xfc600983f0801b 0x2cfa1ebc01307ad 0x4c54d48ef8026 0x12160098484922b)) (q (w 0x38b248ec0131995 0x4c47c493b8026 0xbc600982f091f3 0x1f924a5c0131945) (w 0x4c5bc47e58026 0x1bde00986f692ab 0x37a4abc0131475 0x4c15e40df8026)))))) (q (q (q (q (q (w 0x25a60098b0e857b 0x179a4bac01317c9 0x4c20f45e78026 0x18660098618883f) (w 0x9824bdc0131d91 0x4c4e042618026 0x99e009826692fb 0x3a4c0c013171d)) (q (w 0x4c1cf400f8026 0x135600984d4873f 0x191a069c01301a5 0x308c21b40138026) (w 0x199c1a183468c8f 0xaac09a8133140a 0x4ce10182071796 0x374209ac4f703f5))) (q (q (w 0x1c443af892108f6 0xd1e6b78b688687 0xd9227bc499078d 0x5440c4475f984a) (w 0x2e744aa49858736 0xebc441498d8a4e 0x2f640c949958862 0x309449649978772)) (q (w 0x25aa4dec5bb072e 0x27224b5c1ad105a 0xd6c1ab88ef0af6 0x23be1288c6a86b7) (w 0xe043c3870b0921 0x149c70e4381870a 0x11945168192870b 0x27062798392937f)))) (q (q (q (w 0x30ca4c0c98d1301 0x2a4c51989ff11a2 0x7e412448d18a4e 0x185c5cb83648493) (w 0x221418787be93cf 0xe0443d84a90956 0x1efe293893c8703 0x14c2f082331519)) (q (w 0x2dac091849d1a0e 0x149c3b682010f7e 0x18dc197449d8742 0xcbe3b68527093a) (w 0x149c24ecd0712a9 0x161c1c7898290f7 0x292451c88a100a6 0x1844608cbd0572))) (q (q (w 0x1db4115852710f6 0x1ca2115c32f0742 0x18dc2ff42b98a4e 0x267a442c52705de) (w 0xae417788d10492 0x1db41d08527110a 0x149c24e822b065e 0x7841fe89ac8457)) (q (w 0x7cc6578587005e 0x2552124c5270ba6 0x126419542b98b82 0x20fc565838f0657) (w 0xcbe293822b0572 0x12761d783ef0245 0xcbc3298ad30c05 0x2304030849d0cb2))))) (q (q (q (q (w 0x8ac29382b9107e 0x18dc4d6406190f6 0xcac2fe828b0952 0xae6030822b0a4e) (w 0x149c24e8acb071e 0x149c49e88c10456 0xae63df82b88657 0x29441b6800b0495)) (q (w 0x23c411382dd172a 0xf441d989830bc6 0x8ac293838f16e2 0xcac131859700c2) (w 0x1a22113c7bf10f6 0x69c0d683030d2e 0x7d431784bd0a36 0x8046de836d042a))) (q (q (w 0xef420e80610466 0xee4478812317fe 0xae421b80750a4e 0xcac2cb822b044e) (w 0x18ba0d3c7bf10f6 0x32ba10ac1f50af6 0x23c42ac8215042e 0xae45ce83b9034e)) (q (w 0x98c3df82270246 0x8ac43d80610656 0x168c44440618a4e 0x324c0b341a78f82) (w 0x238c6c4416789b2 0x85e08a8cc2842b 0x2952113c00719aa 0x8ae12b8289050a)))) (q (q (q (w 0x182125c527133d 0xae61df849f08ca 0x1743458a17090d 0xae44aa8d0700c2) (w 0x2c5464c405d8a4e 0x2be216ec6130db6 0x9f40ec82e910aa 0x25746a78aa3011e)) (q (w 0x48a195c3810f12 0x11d425d819b18ea 0x215433a89170d1e 0x8746d482510602) (w 0x257413e827b03b2 0xa2416e82d50f12 0xcbe1c08a451c46 0x66c2818c750a15))) (q (q (w 0x1bac23a807112f6 0xc340f5843d087e 0x215467d886104b2 0xa243c489c31032) (w 0xece1c08a4505aa 0x1c44798daf12c5 0x346c1d98301148a 0xcac1e1832f0102)) (q (w 0x20671182dd0512 0xe0404680870ccd 0x2361b78810810f 0xf4a040c0811931) (w 0x2f640c0432f86de 0xef61b6885c8767 0x2363e781b70119 0xe040d089df0339)))))))) (q (q (q (q (q (q (q (w 0x10f63b188ec883b 0x2cba23ac5670c69 0x3804419449d9192 0x252a281c1d903be) (w 0xe0457b449d893a 0xac1df83a08a17 0x19fc6e5402b8572 0x20445548d51033e)) (q (w 0x105434f42b991da 0x20ec15c817b178e 0x1a444bb868d1aa2 0x22a43f888ed0442) (w 0x20440cf88fb0db6 0x1b6c45482b904ae 0xae6408819f11f6 0x12412d86710b69))) (q (q (w 0x372c0618015081a 0x67455684cb02f6 0x23ec363868d12ee 0xe0427186db0dba) (w 0x96e03887aa82f7 0x19ec20ac2731365 0x204436786851566 0x2aa41e987f110e6)) (q (w 0x56c0b181290acf 0x381c4d9415182a2 0x19ec152824f0442 0x1b843908ab30d0a) (w 0x2044463883b0d9e 0x2aa41e987f110e6 0x1cac330415b8702 0x34606b80d1090e)))) (q (q (q (w 0x6bc0d8897b0f55 0x128a0b1c7f11022 0x88472f4587936e 0x165e371867d16d2) (w 0x11ac0a88a4303f5 0x18143fd86428b6b 0x11ac16086010682 0x16d464145d391da)) (q (w 0x174c43945b590ba 0x54426b84dd09de 0x1f3a2dac46b0b6a 0xca45b982ff0916) (w 0xb0c2cc8489066e 0xdb442e84d71486 0x16d400387530c06 0x2c0a8846b09b6))) (q (q (w 0xca628e87968587 0xca432584b916e5 0x238430084890246 0x16d43a986030586) (w 0x290c26d84d707b6 0x11ac0a8800b000e 0x1ae036806a8587 0x73413584f90631)) (q (w 0x26bc57087f108b6 0x32c44ec8d4f129a 0x33414f81511022 0x36c003800b1972) (w 0x9ae1b882b710e6 0x6b40e6894f0fe1 0x1fc40b1894e856f 0xadc0938039130a))))) (q (q (q (q (w 0x2c65c80cd053e 0x49a15bc811000e 0x6b40b188ed001e 0x2044081816b056e) (w 0x2c65c80cd02a2 0xe4284400f800e 0x54400781c7024e 0x1c0058cb9019a)) (q (w 0x1fc2007c89501b6 0x20440e18a1f1312 0x1b2c4f281ad170a 0x1b6c33d800f0f56) (w 0xb1c0fa86130d9e 0x334135885d05b6 0x21cc003800b1972 0x128a007c8a70586))) (q (q (w 0x36c003800b1972 0x3a24545416b82a2 0x9ae50d88e111b2 0x1e1215bc8b102c5) (w 0x204465882c78206 0x58c4c7843885b7 0x19ec18cc8111162 0x12264418a068653)) (q (w 0x19ec24483af0631 0x254218cc8a710ba 0x20443878319088a 0xc661b788a710ba) (w 0x16841a5867d1721 0x1fc433c88ed0ec2 0x2104091818d0bea 0x2c74d82e10a3a)))) (q (q (q (w 0x118422282c310e6 0x23b2170c151099e 0x13427d85910c7a 0x81c09983870fe2) (w 0x27842fa82550406 0x257439f87591272 0x1e244ec85f305b2 0x23847448bcb140a)) (q (w 0x133c21b807505c2 0x231c41d80bd088a 0xe0416188730556 0x286c29280d88267) (w 0x54426d842f0586 0x27841b6887281b3 0x10bc06c855d0402 0x149447084db00ea))) (q (q (w 0x54450d878912ba 0x17a432140d98586 0x13d447689a31dea 0x1d0443984dd09e6) (w 0x27643868777129a 0x135c06c8e890c26 0xb0c47084db07b6 0x9560a88a1b06da)) (q (w 0x9aa0adcd1102b5 0xdb412a82c302a2 0x9560a884db07b6 0x14e41cd8ced11d9) (w 0x54426b80d91422 0x195447640d990e6 0xf6c2c885a70c7a 0x4cc2f984d90c0a)))))) (q (q (q (q (q (w 0xce439f80d9088a 0x3a2450282270f12 0xaac0a888e10a4a 0xb8206cc2c310e6) (w 0x37841fc8a1b1236 0x21cc155815101b2 0x26bc6a740d98586 0x4ce1b788111a7e)) (q (w 0x40c3c289350049 0xe7c0464227888a 0xdbc408822702c6 0x119c45380cf02a2) (w 0x236099836d10ba 0x258474d8e8914d9 0x217450f80d90a56 0xb0c046800b06e2))) (q (q (w 0x24e2113cd3f0267 0x27a135c8e10d76 0x287c13589fd0266 0x234439800b000e) (w 0x27545364133844e 0xe043c4895d13c2 0xdc45be815a844f 0xb0c0468133017a)) (q (w 0x3644ce85f484d7 0x1d64135885d0556 0x21cc22288e113b2 0xae206cc2c3011a) (w 0xebc42081631a22 0x26429584dd0a7e 0x3a6c6f08a5f00ea 0x3642c483f913fa)))) (q (q (q (w 0x2c230808d0266 0x954046c2c302a2 0x23422d8dea81b3 0xaac50283d302a2) (w 0xb0c74480d910ba 0x5440468a1b11c2 0xe6c26b40d990e6 0xe741b783288267)) (q (w 0xc6446c89610452 0xdb442e88e1114e 0x23450d86cf01b2 0x2efa12ac2c302a2) (w 0x364521836d0302 0x23612a808d02a2 0x217404682b705b5 0x366453836f06da))) (q (q (w 0x6b40b184f10311 0x36406782db06de 0xdbc1b6885d114e 0x2a8a06cc08d02a2) (w 0x119c25182b701d6 0x5441b7881101b2 0x128a06cc08d112a 0x40c1de425582a2)) (q (w 0x2a8c0758255114e 0xdbc04688951022 0x9541b782b684ab 0x58c16d83bc84ab) (w 0xade453835d04d7 0x58e42e81631709 0x7d40a8839f06d5 0x26bc06782b703e6))))) (q (q (q (q (w 0x32c413287cf1a9e 0x119c453881101b2 0x2254367867b04aa 0xd540b140cf811a) (w 0x119c45380d906da 0x2044367867b04aa 0x9aa0b1c08d1962 0x33c0b18e4b06b2)) (q (w 0x119c45380d9011a 0x2a8a067c36f04aa 0x3663e780f5036e 0x22540b588a7001e) (w 0x3e40880cf011a 0x22520b1c51f11c1 0x204404688a701b2 0x26bc26a818681b3))) (q (q (w 0x353c07181cf09e2 0x2f406c8cb102b6 0xb0c067808d02a2 0x2c2c3408d9022) (w 0x366046846702a2 0xc1447584ad0265 0x20443e783b70fe2 0x4ce42e86cf0cf6)) (q (w 0x4cc08680e302b5 0x21cc0a880bd01b2 0x119c00782c3019e 0xdec72a400f811a) (w 0xe040d681ab00ea 0x19c408282ec811b 0xdd418e823b04e2 0x6ac03a8e55190a)))) (q (q (q (w 0x19dc4ec894d1a9e 0x7241c082f90f0e 0x229a06cc8c71076 0xaac64c80d90962) (w 0x33c43980bd05c6 0x54400781090586 0x3a058c00f0162 0x3e0588bbf06e2)) (q (w 0x7240aa858d11d9 0x21cc00788b70fe2 0x12ec45240b186de 0x2640d540cf8a36) (w 0x33c3f840d9838e 0x21cc30986db1312 0x36450f87ab06de 0x46a06cc1c90212))) (q (q (w 0x6b40e381c3065e 0x2c409c8a0a821b 0x3c45b87f107a6 0x25343e4887310ba) (w 0xdbc0d580a113b2 0x36430986db021a 0xdc4084800b000e 0x36626e8b8c8163)) (q (w 0x1ddc1ed8cdd1591 0x184c12382331d12 0x3c09488b71566 0x55447688730696) (w 0x1fc400381590392 0x2c606c80b10296 0x1f3a06cc11300b9 0x2174058810985fe))))))) (q (q (q (q (q (q (w 0x12ac45340b186e2 0x2b426a80b6821b 0x46e466851a8227 0x209c099c30f11d5) (w 0x33e06787cf0a36 0xbdc3e484bb0075 0x38c1608007024e 0xd0421e403b8216)) (q (w 0xa7463681830672 0x2c4408800f10e6 0x7443d581cf035a 0x73c5df836d019e) (w 0x368c43940cf819e 0x2c4093c811116e 0x2d6a0a5c36d001e 0x231c41d81518702))) (q (q (w 0x5663d580b11022 0x3d4349870b0925 0x204445b844f1bde 0x32c0ac415b8f9e) (w 0x2c4007815b114e 0x23b4704836d019e 0x1f2459a414b8296 0x52c0acc1b70f9e)) (q (w 0x6d20a5c0b11022 0x22dc25588a70206 0x21740588811001e 0x146a067c0cf0296) (w 0x33c084415b911e 0x1b82067c14b10ba 0x2c440880cf1aa6 0x13244534109801e)))) (q (q (q (w 0x1c447684e30956 0x4240d781b10f56 0x33c6a987f1116e 0x42600780b11022) (w 0x424081810d0ad5 0x49a084c0b11022 0x3c05888ed1552 0x33c084885d06da)) (q (w 0x52e1e98182824f 0x3c0678d531552 0x3d43e780710f56 0xdb409380b11022) (w 0x672084c10910ba 0x354c45b810918de 0x33c554800f1022 0x12a409941098162))) (q (q (w 0x12ac3e78109114e 0x52a084c109114e 0x20440678d5306da 0x6c464c800f0162) (w 0x1fc425e819b0f56 0x49e0588811019e 0x101c280804311d9 0x8143f888b703fa)) (q (w 0x20440678127021a 0x1b82021c00f0162 0x3462086c85d0ad6 0x159a093c3df166e) (w 0x3c4088d5306da 0x6bc08680b1019e 0x3c4088d530086 0x2482021c0b1019e))))) (q (q (q (q (w 0x154c4e440b184e6 0x33e17b8ac512fe 0x19b2086c38113b5 0xe0400141338702) (w 0x52e1c086708007 0x199a0b5c3810ce5 0xe0433541878702 0x6c61c08c7e835f)) (q (w 0x35f20e1c381180d 0xe046d841c78702 0x91e1c08e3a839f 0x15ba12ac3811c09) (w 0xe046f2426b8702 0x5261c08148856f 0x51215ac3810569 0xe0457c41458702))) (q (q (w 0xb0e1c08efa8573 0x22b216dc3811ca9 0xe042cf42e18702 0x22e1c0808a8633) (w 0x30da194c38116fd 0xe0403c432f8702 0xa9e1c082a680f3 0x67a1a5c3810e89)) (q (w 0x26fc294435591f6 0xdae25887ce86b3 0x1621c0c1910745 0x4c3dc40598322) (w 0xe8e0c88acc873f 0x26ca02bc0570cd1 0x1f640a843b78da2 0x5421dec7910fd2)))) (q (q (q (w 0x101e3cd886b103a 0x25621dbc3bd076e 0x1e4c3ff87d7050e 0x2db21dbc205076e) (w 0x1e4c3ff8817050e 0x10f66e68b68885f 0x19ec37186bf033e 0x2cb2233c6cf1a9e)) (q (w 0xebc56f44899bda 0x203c0c187a88947 0x13260978ab2895b 0x28e08180a30a59) (w 0x133e40b86650fad 0x206442a81510f31 0x13ce0d6862089c7 0x10c2251c4a31105))) (q (q (w 0x1a9c25183fb09ee 0x136c334809b000a 0xbb202bc05707f6 0x378475f43fb855a) (w 0x324c02b81e700ae 0x234c17088e68947 0x119426b44db908e 0xd4e1a98c6489f3)) (q (w 0x14262de8abd1049 0x29b43a685430bb5 0x7244b4453f8c26 0x22f42a688168a87) (w 0x6e403e854c8adf 0x218c1b688bd10f2 0x153443c4587902e 0x1f540db836d117a)))))) (q (q (q (q (q (w 0x30222ccc81701be 0x16d6110859f849e 0x248434385490e42 0xf6c0e887f71346) (w 0x166403a84370236 0x22f443c82e311a6 0x1f540db836d1d4a 0x1f522ccc81701be)) (q (w 0x15bc0db8d0b068a 0xdb440b8879011e 0x161c3d885991136 0x19ba2b7c37105c6) (w 0xc24490834f061a 0x1ffc13287bc8b0f 0x1224367459990ca 0xaf60e982bc8913))) (q (q (w 0x247c10284891692 0x27404b83b68913 0x165449e409780ea 0xec403081a9163e) (w 0xdc424489fd086e 0x25e0138097123e 0x13b21dbcd110acd 0x12264858cb30c0a)) (q (w 0xc7a120c3e30481 0x2aa21f1c31d0096 0x1b820acc81102b2 0x82173c72105ce) (w 0x61c33744ed9316 0x174e1fc84a28acf 0x149c4e645e99a3a 0x18de6ed87228c5f)))) (q (q (q (w 0xc72321cd5f1979 0xaac6a7867d06ee 0xa9e15386268c97 0x19661d28d610d9d) (w 0x1ed2330c4c50049 0x12bc2c546678962 0xc1c30a44af86be 0x41e0d781068b17)) (q (w 0x19ba2dec5bd0245 0x1e0428d46158a6e 0x8d411d826a8cd3 0x353c33e831f1566) (w 0x19ae12381ea84d7 0x1bc2336c5271729 0x12d43f84671835e 0xe6c2dc44b58fee))) (q (q (w 0x2845c387808b73 0x19ce594849e8143 0xddc17e88cf04d5 0x4c28d426b8602) (w 0x19cc33fc1ad0cf3 0x1a160038117077e 0x1c0b681ad02b5 0x127c232800506de)) (q (w 0x56e08b8685077e 0x25404e80a10a35 0x6b4342815b0356 0x29a204ac117000a) (w 0x19e40b6409d8cfe 0x28600380050196 0x5344ab83b50ce5 0x12ac3cf8117000e))))) (q (q (q (q (w 0x6b408b809d0356 0x2740d5836f0142 0x1e0204ec117035a 0x2740c9851b02fe) (w 0x14a43f940a1835a 0x26fc25484a1022f 0x27430c80a108ca 0x191204ac1ad012a)) (q (w 0x2762558d730196 0x25ec5114095812a 0x8b401e40a19ae6 0x48a01ec0b3016e) (w 0x21143cf40b394c6 0x56e0c981ad0956 0x19a20b6c1bf0f35 0x1de43fb417f835a))) (q (q (w 0x223c4d181bb0fea 0x6b430c8aa509ba 0x12ac0ba817f0952 0x64c20d803c82ff) (w 0x398404a81ad094e 0x19fc255817f0132 0x3b6c563409582b6 0x1f7c0d987fe82b7)) (q (w 0x6ae15088f282ff 0x1ea20dfc377158d 0x272116cd7b0372 0x181c31a4095812a) (w 0xb2616483368543 0x25604a836f0139 0xa0414485e311c1 0xa2415c8d4e813b)))) (q (q (q (w 0xefe673849e876b 0x30a411a82e50639 0xddc16d80870cde 0x1afc1bd82fd05f2) (w 0x4cc37983ea85b7 0x106e09e86e087d7 0x127e00b80190451 0x19ce025804d0e19)) (q (w 0x182233cc2211769 0x82448482ed053e 0x19fe51088ba8c13 0x1272342c33d1b39) (w 0x31e41e6468d8a4e 0x2caa1e6c3dd02d6 0x113c43443dd88be 0x1a4e2f885ef0556))) (q (q (w 0x19fe38583010cfd 0x1c8a01fc103007d 0x30bc43c46a7801e 0x29235dc8bd10c6) (w 0x9fa363c6cf0e1e 0x692365c1db03b2 0x4843ee417382e6 0xd0e1a08342834b)) (q (w 0x353c36ec2830b2d 0x1bae1a08b6d047a 0x1bc6291816b0e4d 0x233a385c30918f5) (w 0x16ec3dd472b9532 0x2da41e78d088e8b 0x1d1419c835f06c2 0x43400e8a0286bf))))))))) (q (q (q (q (q (q (q (q (w 0x312c35c83df059a 0x35d42d385c910e2 0x21ac21285e11866 0xf3e0cd879a86c3) (w 0xa1409e828106c1 0x23c0338aa30572 0xd866a7881d10d6 0x34f41a289a31d89)) (q (w 0x27644bb836110f2 0x1c42b5436190ee 0x17260a180668ad7 0xd04505436186c2) (w 0x143235cc86111e6 0x146c38a870f09ba 0x2540ff89d90d9e 0x28da1b0c361035a))) (q (q (w 0x171c06589911412 0x12842638193161a 0xd140658d9e898f 0x2a8c0a88c1f0f36) (w 0x1b3c33d886b011e 0x6444ec8a0f1102 0x19ec3a3836100c2 0x141427f450d8d9e)) (q (w 0x14340d682050a36 0xd860c8836100c2 0x1e8414081d112e1 0x6dc1a287c489ff) (w 0x307a286c19115ba 0x23c0a882b909fe 0x19ec6a788af1052 0xd861b0850d0d9e)))) (q (q (q (w 0x3ec7888ee70705 0x262c010844f15fe 0x1d6403a80830112 0x276454b854d0e36) (w 0xe5a1c1c1430d9e 0x91c5ab44ff8a32 0xabc152833d0a33 0x153433e8abf0cba)) (q (w 0x302c44c88931a9e 0x644446882110ca 0x2bd4788474586c2 0x1d44c580210ec3) (w 0x50c4ec854d0e2a 0x1e5e038879a8edb 0x21dc18781510f7a 0x2a0a3dcc86b103a))) (q (q (w 0x334c1dc8ea9015e 0x1d43b047bb9316 0x27642a687150ec3 0x1ee40a187bb0042) (w 0x13fc292874500a2 0x173448d47458322 0x2a22e6c9bd16ee 0x37c3de40a986c2)) (q (w 0x544289879b0f7f 0xe0c3fdc6cf0e1e 0x27643ac889f1dce 0x16244cb8021089e) (w 0x20963a280a906c2 0x14563dd85150a35 0x1fec0a187610a99 0x1c543ac889f1dce))))) (q (q (q (q (w 0x1454010844f13b2 0x64405488250a4a 0x2ee42a640a98e8a 0x1c7c2a886ec8a2b) (w 0x1bb656d89451866 0xa44186833d06f1 0x23ca148c1870296 0x368c47343799b46)) (q (w 0x30bc03a84ec8e3f 0x1ae4369867b126e 0x1f5235cc14310c2 0x2d046af43b38766) (w 0x1e0426346d382ba 0x91c36247458152 0x1eee16882b30ec3 0x15345a5865d01f6))) (q (q (w 0xb8c3a28021152e 0x64460588651042 0xd84054868d1126 0x2d42346c3611c46) (w 0x1f9426347458aee 0x1e6c18787be898f 0x21dc40e886b02a2 0x2baa3f2c68d0f7f)) (q (w 0xa5c46247fb9156 0x171c58685e11412 0xe1a2e3c74515d6 0x1c34168833d061a) (w 0x1fd411e8b4b0cba 0x2c42a447458fde 0x10dc1ed8745067e 0x50c2a680750106)))) (q (q (q (w 0x50c4b680fb0202 0x99c2e3839d0042 0x1a343f284c711a2 0x8f425640b18152) (w 0x48c28383391286 0x2e9c6ba8b0d0502 0x2c4257815d118a 0x50c13385c7075e)) (q (w 0x23440c887e5098e 0xdca058c0a90d1a 0x2c605884ad8322 0xd844328da31135) (w 0x141e3df84c78162 0x2d2c34387bb0cb9 0xf6c6d18143108e 0xb8c0008075086e))) (q (q (w 0x2634283871f0a82 0x12b405480b1098e 0x2a637680508003 0x10e4100807513c1) (w 0x37c3e240b18aba 0x20a40a887a1061e 0x444588bb115e 0x1b7c31a400186c2)) (q (w 0x1774140855f1256 0x18d2263c6070bc2 0x155c3be855f120e 0x181c2d385950c82) (w 0x24ac53d86348a0f 0x1dfc3be86e3120e 0xd0426385a70c82 0x1b745b644c78c0e)))))) (q (q (q (q (q (w 0xd142ec45579a9e 0x1422aec1911482 0x41b0855d035a 0x171e1a287bc8b2b) (w 0xebc50a85070861 0x1f545268e6d0682 0x16542e383451b76 0x64404a81ad036e)) (q (w 0x41b0855d00b2 0x26341a28a4c8a0f 0x141c02c8095035a 0x141e1b080010aba) (w 0x146c3de84dd0e2d 0x7fc0d681b701be 0x6446c8850d012a 0x141c05583610aba))) (q (q (w 0x37c52645078002 0xd842ae850700c2 0x6440d680951b22 0xfa434340018002) (w 0xfa612a866e86c3 0xed2283c1d11c99 0x16560338aa30332 0x21ac40e886510e6)) (q (w 0x1d1a2eec0010bb3 0x1a3658a86db11f6 0x327c03880cb034d 0x19ec3718b150a2e) (w 0x6443678d4f0a9a 0x22546d1889b0286 0x172600085dd0b92 0x14142208afb0f41)))) (q (q (q (w 0x19c1a08381117a 0x1b8c45b8869162a 0x42e4888b1a9e 0x17760a8879a8b93) (w 0x1c40e981131345 0x101c1da80751a7a 0x21ac6a786e3162a 0x443986df903a)) (q (w 0x7746ce46ed8b92 0xcf444f8b4b047a 0x262c14483830612 0x1afc3ac8075162a) (w 0x353c4ec854d0dc6 0x50c17184250a82 0xedc2838d3e8707 0x368c47681910a9a))) (q (q (w 0x1ebc28387f48e2f 0x1b8c58a807d067e 0xe0c6a7854d06f2 0x42e486ed0e2e) (w 0xe0e1a28ba086f3 0x1b8c58a833f0fce 0x1c7e45b88bb1a9e 0xde600086ed06f2)) (q (w 0x1d161bc80011931 0x25643fa83451489 0x29123a3c877052a 0x1d1c3d7877d80e2) (w 0x1d146c788770d72 0x17243b685c906f2 0x1d166f488ba8d73 0x5621bcc3790d72))))) (q (q (q (q (w 0xde400081598322 0x52c1d380a48d73 0x16c40a085210e4a 0x1c3c38d86630d02) (w 0x353c3678879124a 0x21dc3cd87bd00e2 0x296227881d10ca 0x1484340844909d1)) (q (w 0x61c0b5871d0e4e 0x5040d18101074f 0x32dc3d785b1110e 0x1c3c6a789250a82) (w 0x6444ec87591dce 0x1b3c38d84cd0816 0x2540ff8aff089e 0x142c36341a38286))) (q (q (w 0x50403888f309be 0x249444c8dbb0b62 0x1b3c38d870f1a9e 0x6444ec87591dce) (w 0x50604a81ff089e 0x9ec49c804f074d 0x6d40cb810101f6 0x102c0d181410512)) (q (w 0x1d64266889f1dce 0x276457f86bf0e36 0x113c0d98d4f0d9e 0x6dc35c80a50286) (w 0xde404a81ff0372 0x1f243e2404f8a82 0x50656e80a58df2 0xde40db8191009e)))) (q (q (q (w 0x34940498722809f 0x2cd402187cf0226 0xe40fb4043835a 0x147426a839d0176) (w 0x2b443c86810d8e 0x21dc3cd87bd00e2 0x16404a81ff035a 0xf6c48c86c6815b)) (q (w 0x113c367871b099a 0x2b40a1809503fe 0xde40dc81b7009e 0x1f243de40ad8002) (w 0x50c32440bb8f36 0x2ac081846d0176 0x6e40ff8191015a 0xde404a81b70366))) (q (q (w 0x6dc0a0804f084a 0x13b2027c19106f2 0x153454b80750206 0x506038879c815b) (w 0x1fd42838dcf0f5d 0x68e1a0833f11e6 0x1b6c36689f10641 0x50c47281a3162a)) (q (w 0x7de38b88728347 0xde600085c90dbe 0x24fc5a588370cd5 0x14cc29a85da874f) (w 0x8407d83a70893 0xcf403a874d1316 0x184c54b8309061a 0x68c6f6828908ce))))))) (q (q (q (q (q (q (w 0x1840fb83790286 0x1724171804f0002 0x7de11e8d9c8347 0x40d1871f10d1) (w 0xde602780608347 0xb82056c0ad10c1 0x1f7454b833f01f6 0x215440c812110b6)) (q (w 0x50c1808309061a 0x1bb405685150042 0x1d140d185c906f2 0x2ec10240ad8346) (w 0x2b40db81b90322 0x8b43e487cc8177 0x68e0db8191040a 0x32dc1a080711135))) (q (q (w 0x68c316865d1482 0x7fc05d814300c2 0x2b40278191012a 0x6dc0c88205014a) (w 0x1e9432240bb815a 0x68e0dc8191040a 0x44c049803b0ee5 0x154202403b8f9a)) (q (w 0xfdc21b83af007a 0x24e403a84390226 0xa246a786bf0076 0x10c2e381a31bb6) (w 0x8140d6800106f2 0x2b40db804f0322 0xc040d5403b8176 0x8140d68e4d007b)))) (q (q (q (w 0xde40ac80ab0322 0x600080ad0076 0x24940c88c9f1365 0x9cc559403b9a9e) (w 0x2db2027c19f0087 0x208444d82b70e16 0x1560478089111a 0x10e1a0804316d9)) (q (w 0x24e5b6830110c5 0x1eba056c14b0d65 0x233c42180bb82a2 0x68e033889882b3) (w 0x119c08082b70e15 0x6ae0478aa300ce 0x32e458989f913c5 0x174015848705e6))) (q (q (w 0x16ec70941b98a4e 0x17a2116c05707f2 0x6342f442f38736 0x37e43ba880a86f3) (w 0x64c26c805316ca 0x14e00988f90942 0xd521cdc3f30ea9 0xd0458a86db011e)) (q (w 0xe7c26c88f30252 0xe6c02988eb0026 0x14e000889910ee 0x13bc4d1877910f1) (w 0x5d21aac4dd09e2 0xe6e2558175861e 0x25ec748405380a6 0x8444c81591546))))) (q (q (q (q (w 0x268c12f85e2873f 0x220c27884ef0aea 0x5441e78d9e84bf 0x207443581911546) (w 0xe7c4328355079f 0x25f21aac00100a6 0x4a414084d708fa 0xfde047806708ce)) (q (w 0xfdc2f384c71135 0x24341cf835504be 0x2dea12fc00100a6 0x4bc14487f1001e) (w 0x23c03384670252 0xd54000825f00a6 0x145c283889a80a7 0x5446f68daf0f3a))) (q (q (w 0x14c4468821112a 0x2602029c25f06aa 0x97e00080530372 0xd562938a8712a9) (w 0x13ac58c80d50515 0x7cc2e240d58a4e 0xe845b88caf0492 0x2fb44b283f30426)) (q (w 0x2dbc29386d50372 0x1b5412f835501aa 0x14c29380010372 0x117c5ba862e80a7) (w 0xdca0dcc5270fc2 0x17a2029c19100a6 0x14c124c3f9132a 0x13cc05040538002)))) (q (q (q (w 0x14c0c880010143 0x61c30a899a80a7 0xa141418041070e 0x2484773821303c2) (w 0x3ac07d810105ee 0xb3470883390eb6 0x304432887870746 0x116423084810042)) (q (w 0x48a020c4450002 0x29bc02088cb168a 0x14c2928001153e 0x2422c8d0c8083) (w 0x84e2578123001a 0x84c1c88b451195 0x149454f815d14de 0x169c527865c82bb))) (q (q (w 0xf6c29c85910252 0x6340918c9308c2 0x2a444f880b1075e 0x353c35f88e510ee) (w 0x149455c8769042e 0xdf418840b180ae 0x8845028283054a 0x2c4479834116da)) (q (w 0x1b3c4ec870f141e 0x1da405e82170042 0x15c29282e31572 0x14c47288770002) (w 0x2f842bb874a8163 0xcf411c831c8427 0x4fc00b82fd0632 0x8401f852d170a)))))) (q (q (q (q (q (w 0x19ec33b867d0426 0x1b3c3c38d4f0556 0x21dc47280b110c2 0x14c29288cf1086) (w 0x73c356820c802f 0x78201fc089048e 0x2ae402b8cd3042e 0x119c01f89208163)) (q (w 0xfc3528226807f 0x83611e830d0612 0x210c43b89f10d09 0x2a02109c2d5119e) (w 0x15c23280b11d5e 0x1b5455c8768842f 0xcfc173425f80ae 0x79c3f94311825e))) (q (q (w 0xdf6417896705f6 0xbec0f281e7090d 0xe7e23284fb12ce 0xfc17b85530139) (w 0x2f436a82c10216 0x5443d48ddb0ee6 0x15c2a088370f9a 0xfe6a786bf05c6)) (q (w 0x77436581991695 0xc34184803f041a 0x1afc1718541061e 0xfe08080fb1a9e) (w 0x276141823d0b2d 0x42e0ec8edf1075 0x2a8a1d0c45f11d1 0x2db4642814b01e2)))) (q (q (q (w 0x5743e988f3060e 0x4ec3fa84f1068a 0x2264033812f027e 0x2a4c467884310ee) (w 0x57402040f18a4a 0x1494549800109de 0x4bc3fb404180a6 0x21e43ea8067068a)) (q (w 0x18d418786071432 0x2adc2af86130ed6 0x3c40208b890736 0x10600080530a4a) (w 0x210c44c859511d5 0x66c3e040f1919e 0x6440d08aa3193e 0x1b2c15b8c7a82bb))) (q (q (w 0x69a1d1c19f087a 0x327c0cc808f0336 0xc240ae81010746 0xe6c010830f0e56) (w 0x1dac36d819109de 0x1afc367867b0c26 0x1042ec80f11a9e 0x154370419b8002)) (q (w 0x156367867b0342 0x32c40478daf1135 0x6c4f0439b8322 0xa2446388e1041a) (w 0x67c21e86cb0276 0x17640cd80550736 0x19ec35f804101e2 0x184c3678d4f0db6))))) (q (q (q (q (w 0x6e02982e30a82 0x454020c55505ed 0xe7c32984d3065a 0x29bc58882fb1792) (w 0x156277846509f2 0x134c75782c10081 0x20bc17d837d0fe6 0x1062328b110026)) (q (w 0x9940cdc0710fa5 0x21920acc89902b2 0x25ec64f420d879e 0x404106838d0746) (w 0x564187815d0612 0x1dac33d86bf0e56 0x184c3678d4f0db6 0x175401084ef0322))) (q (q (w 0x6c029819100aa 0x1c43e741598002 0x69a132c289143e 0x66404782fb80e2) (w 0x5741328467193e 0x3c42ec867b061e 0x427781910d9e 0x6c029805502b2)) (q (w 0xef202ac1910002 0x13041a2897b0076 0x2e241308883041a 0x165a01dc1910082) (w 0xa0c4638e890682 0xe6c23382891172 0x1546a7803b0bb2 0x400d82e300a6)))) (q (q (q (w 0x6e0c880010142 0x283c1878a0d0f99 0x7f44ec80170f72 0x2c452983db1522) (w 0x24b42d380530a4a 0xee00084ef0036 0xce432986570b9d 0xec35384ef1bda)) (q (w 0x402b80b11522 0x6c02985251572 0x157c1508c7c8077 0x1063b58aed03fa) (w 0xfb426086e5086d 0x5a02ac057072a 0x146c02a86130082 0xec5c480b11106))) (q (q (w 0x6c02985251572 0x1ec200bc1910002 0x1afc2038daf005a 0x37b44d18b7d1a9e) (w 0x15c55c86a70076 0x14c00d85250002 0x188402c4017802e 0x400b803b835a)) (q (w 0x2bc3a040178036 0x79c1608acf12fa 0xfb40fe81d51bb6 0x256c277805702ce) (w 0x1b4c4c981e68083 0x13bc02b804112ce 0xd140e980348083 0x1cac1878d83007e)))))))) (q (q (q (q (q (q (w 0x85c01086130ed6 0x28e4549825f12b6 0x1b5455c881f03de 0x5c0c880530082) (w 0xd6000801b00ae 0x48c6e283a11a79 0x268c0b383ed03fa 0x353c33e888300ae)) (q (w 0x168c0b0878e807f 0x130422f84d70252 0x19ec01f834516fa 0x220c10b80210d9e) (w 0x5c02980351712 0xd600d81910002 0x2df426083af1969 0x175c06e403f868a))) (q (q (w 0xbbc03a81e10bee 0x28446ed872905ea 0x75407483af19a2 0x2bbc0fe81230c3e) (w 0x217c01f816707da 0x15c02984ef12b6 0x5c00d8191042e 0xeda01fc0350002)) (q (w 0x64430986db162a 0x10601f89a3006a 0x3a245b683410db9 0x353c43988c711da) (w 0x211c7598d9c80ab 0x171c6d7833d11a6 0xa2416a8213061e 0x1b6c35f8055162a)))) (q (q (q (w 0xb8c2a086131a9e 0xd400b80530082 0x400d803b007e 0xb82000c19106e6) (w 0x215440c82cf0182 0x4bc1888ae114fe 0x268c490872d0442 0x353c33e86cf0cf6)) (q (w 0x7541f681fc802f 0x2bca00dc05702ce 0xf464c40358e72 0x64431082048077) (w 0xcfc264403d835a 0x42958ada807f 0x4bc77184d88083 0x102c64740598252))) (q (q (w 0x5457f8d9901f6 0x56615781c28163 0x235c45f883303ed 0x756180885882bb) (w 0x7be6d18daf116d 0xa940fbc1c3044d 0x1974502813f0276 0x239442188cf13e2)) (q (w 0x163c735870c841b 0x1d243b38e0f062a 0x1d6c19d833d0cea 0x166c45d42138f0e) (w 0xa9417081290286 0x266c2f88445055e 0x1e1c3ad8843119e 0x8e412b858e842f))))) (q (q (q (q (w 0x84c490820d841a 0x175442188cf1a6a 0x1dbc46e88e50a3e 0x21dc47984ff0f0e) (w 0x84e00089d9141e 0x1ebc01080f500f1 0x19bc0e881930fa6 0x176c2b2851b1c12)) (q (w 0x141432985a70b82 0xcec19e83750fea 0x210c4678339067e 0x184c3a68ded10ee) (w 0x52a03cc6cf0cf6 0x67c38680150092 0xabc18b83150dc2 0x19d40f587671c1e))) (q (q (w 0x1b3c33d833b067a 0x22ea113c7870eb6 0xc6c53083db00b2 0xabc2f5847b05c2) (w 0x1d9c3e98e0f0b16 0xb5c3d78bf500e2 0x89c4908217052a 0x23cc42188cf1a6a)) (q (w 0x1d6c3b786cf0e36 0x1e4472851f0f0e 0x84c47589d9141e 0x446e887711e6) (w 0x1fb41a287ca80b3 0x268c1a28c7c80f3 0x23f4139803e8427 0xc3c3ea83450fee)))) (q (q (q (w 0x1b3c33d82131242 0x62a10bc8790322 0x85a0c5c43707de 0x7f2020c0590082) (w 0x9c431342178fa2 0x17842af85a706a6 0x34f211cc2810bc6 0x1c42ee4217842e)) (q (w 0x85e000821684bf 0x1f043c781d100a1 0x1c43c842618f66 0x1f41308e0904cb) (w 0xc3c1ba8467011e 0x8f473a4261867e 0x1fb43ec87e90a3e 0x98402c42a18fde))) (q (q (w 0x105401f4261842e 0x175414182a105af 0xc2449086cf0cf6 0xa1c6c542a1861a) (w 0xc3c150850515f6 0x283c10b82611242 0x10402c800113b2 0x2b8415784da842f)) (q (w 0x1f541a287f7025e 0x84c184830f061a 0x85c43c8d4f0cfa 0x16da020c0590082) (w 0xc341ba8d4304b2 0xa543cb42138612 0x84a10bc9211a7a 0x9861e987d90fd2)))))) (q (q (q (q (q (w 0x992150c2890f9d 0xb5a132c7f1052a 0x195214ac6cf0cf6 0x350c28285a70896) (w 0xb5e3e787cb1786 0x1fa403881510f21 0xdd416b82e18fb2 0x184c3a68339061e)) (q (w 0xc3c1ba82d71c12 0xcfc19c86130e9a 0x248414a826485af 0x248418782a11c12) (w 0x10402c87b905ae 0x1d3410942658002 0x237c16bc6130543 0x1624476884711a6))) (q (q (w 0x23b400080591bda 0x110a177c04104ca 0x16ac1e48067005a 0x19bc6a186ff056e) (w 0x1d3418683750cea 0x234c6a786bf0c26 0x7c47388ed108e 0x2eac43c833d0676)) (q (w 0x237c473851f155e 0x37b447687870ede 0x413288ed05de 0x2ea00fc04100b2) (w 0x368c45d84f115f6 0x21dc5b682950fea 0x111a016c8cf1086 0x1de4320830d09ce)))) (q (q (q (w 0xd144d187df1242 0x175431d881d1a7a 0xb418486070eee 0x10600f86130b12) (w 0x177c34f855f11ed 0x169c12b841300f2 0xa041108295061e 0xd045b687790c82)) (q (w 0xb430383090082 0x184c3c387770ede 0x16242ea801f0002 0x10627885d2805b) (w 0x147c4ec8a0f0419 0x21dc472834116da 0xb400f800111ba 0x19042d786a080b3))) (q (q (w 0xd1415889a30d86 0x18ec69e8301061a 0x17c4064881d10d6 0x266c3bb875b0612) (w 0x21c44dc86130f0e 0xb402c84c70c0e 0x21da016c01f0002 0x21ca02cc8eb1b5e)) (q (w 0x2ee303886f1222 0x8846d7883b0d3d 0x95c3bc84130612 0xd0430987770c82) (w 0x8365b680590c0e 0x266c23a84771225 0x8342d488d90a3e 0xc24320841304ae))))) (q (q (q (w 0x1de43b587770442 0xd04303861316da 0x401680590176 0x2ccc2c0401f803e) (w 0x1661a28d3c805b 0x2ee19c875d0ca5 0x1e82106c0590701 0x22bc4148afb02a2)) (q (w 0xe0410681430a0a 0x6c43242579d4a 0xc3c3de8cb300e2 0x256c22284650042) (w 0x64402c859b09de 0x1c3c4378877003e 0x85a00dc0010d9e 0x16643984ef0176))) (q (q (w 0x226200dc01b10f1 0xb843d942658872 0x1f1c3db8150852b 0xa5457d83450f1e) (w 0x1194010851309de 0x4a400f859b088a 0xa56367870f025e 0x13e422285130041)) (w 0xd1427887d509ae 0x1c3c09782950fee 0x95c094801b0d9e 0x257803e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(4,98967590600839),(6,98967590600871),(7,131956093378672),(8,14161666199),(9,14832853207),(11,5111781294601472424994513891885087),(13,614084455037054935233462534175),(15,1116994969887047711),(16,14362820694),(17,121509457936414),(18,47834259308566),(19,136903090692231),(20,1040455773166624950),(21,1058472920454586482),(22,9335169526511544115314),(24,1085489019654225950),(25,508963386432938001),(26,990912328974852210),(27,1139528917520367730),(29,76171477301774763857199159),(30,14697111583),(31,32438411845661),(32,1058466322848129158),(33,562982391162028047),(39,86440409977474149335162906),(40,139104395845792),(41,1117021915707818015),(42,623994323982922495006081466400),(43,14698537099),(44,61149619869826657141429517870759886880),(45,9150287688078612226075),(46,1058472920454709362),(48,129208120197234),(49,12214755382),(50,139104395567159),(51,43432857034778),(52,1121525515335147634),(53,61964384938171274156474513),(55,9150566931048664883227),(56,16979796113),(57,5839142934),(60,126450682527768),(63,9150512881256066441231),(64,9150666050928169631776),(67,1751943688038268943),(69,247611886318976968973818789919),(70,71947690556316422744263195372386787346),(73,9297978734806208741408),(74,1761313),(75,581894387238306826185109028924),(78,8782565641052585654026326000410656),(80,14698135585),(81,26297162157928485549760538),(82,8043492071196191891480),(84,626472622171607642555710652531),(85,12214255649),(86,1346594981489491974),(88,3858185466848698294028083097479201133080797199),(89,968390482211733654),(93,111230510447905627165220925),(101,14429692049),(103,76473745650138530486337650),(104,69521315270104604231188594),(105,8338914727845095194738),(106,41875712499088807383011130715090862194),(108,8671010164365583343730),(111,132505043935377),(112,76170370343981555338436634),(115,69521278119894782356971552),(119,1360184401426079758),(120,9150666037728257507359),(131,212942008510136900825406062598),(132,131951261278320),(133,166042362265635),(134,32342455257716895141478406),(135,109407246106646),(137,7637672708778065272974),(139,76171477274750968814780530),(141,13892845710),(142,1085496717980836020),(144,12215099446),(145,14228750536),(147,7383693401798483610300884095459404),(153,1787947744971800582),(154,139104932831451),(155,968389382498607239),(160,1139523965690691600),(162,14942272559708702466054),(163,4243160996958571937803),(164,222846737750257574251306500102),(165,1823976541990764550),(168,450378656582459409),(170,16979853465),(171,16980353224),(172,2332732150293357327472211335110666),(173,65892287042749350055206967),(174,6125867125758188055375005291511852),(176,1288047087694594065),(177,8855491060922825105507),(178,1058466323049701515),(179,66499000662538279307149450),(180,981886983952629915),(181,1841990940500246534),(182,837748699420696601),(183,5801393134317497642352485331558432),(184,4126125166683064173642484422404038145540980770),(185,7708172341678216737237175869120541),(186,14429651065),(187,14698143901),(188,1035907085977788447),(189,3579439764158967585178246059538173872339894287),(190,91282533493061179851276302),(191,837756402578964513),(192,14430077081),(193,270233571908861969),(195,1751918947952836614),(197,1058464123824816270),(198,139103053766856),(199,118211594018951),(201,1761484),(205,1139547054898348056),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,9150512868056021327898),(210,12214255644),(211,86446092236734625036361754),(212,8671005660219757420744),(213,299611715862641677888854949919),(215,1769933346462318598),(216,14942272545964605792262),(218,63228026216470),(220,71032915284526946693070962),(223,517946396431884314),(225,31133529438102815655477258),(227,7626495532557135621407211329585186),(231,50180385232885341968700090921890496518),(234,126456051998822),(235,80273610948643),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,111234457600773039487164461),(245,14905419600110310195234),(246,92918531571846),(247,8855419008822787964959),(248,99515601338502),(251,145657968880994446161649843402404968677386),(253,2040012),(254,1671321),(255,14362001441),(258,10604478497),(262,9150566947537178320923),(264,3357573164031870754841),(265,7464233779847732975262146411077666),(266,69520835506141546326319119),(267,76473708513417512362655776),(269,91282533294887394091450382),(271,7302553858654636807934968194465862),(275,1382809556954843590091062144868479267229663263),(276,517972787932479526),(277,4575283464424284102690),(278,9335137998014544208058),(279,103367400792108542871592982),(280,128103306305670),(284,1085430739296378929),(288,13355924648407215857675),(289,10994736881380184383498),(291,1823976542863245327),(292,129208120205519),(293,76171477279255116050219122),(298,14351814606019314769930),(299,9150422798262497173531),(301,1139542657388642320),(302,83572547788824),(303,626453880574168577761559707679),(304,61149356044971853850940829029401862172),(306,1117001568769474638),(307,1139539364089143503),(308,136905372786861),(309,9149850803176737030150),(325,76171477279255118197964914),(326,136355146809450),(328,53171574250564517535711672885842100230),(332,139104396075177),(334,8855419042361449373723),(336,8356659802408406473915825467662370),(339,2515303549404408924402198767779874),(344,11289668611578937106450),(345,11289920813158069854226),(346,34456525915544701768908806),(348,130869909538289826031460366),(349,12618036865013211848726),(350,113809722318983),(351,886401642377635721902182555727),(352,100617327632498),(353,309521583996802982460778831906),(354,837769598330101906),(355,391843406298734606),(356,465521978768795551508016021619),(357,837768498751094899),(363,307045703918259249557937823778),(364,517972786523103285),(365,8783060814951904854053788800262162),(366,1117024661197520928),(367,62565896143685233074757654),(371,2213875031461878554650),(376,9187564045424532250829),(377,1058466322848481437),(381,708178174925462427328353394714),(385,1058472916629209118),(392,265742616732360733),(396,136122750940485778154724214206602305159174),(404,15975330746489054158865),(405,819698566112215071),(407,143617366974359995321851920390),(410,136350045495326),(417,2535598340524442599377111708090400),(418,1286297),(419,96722920717973624549802014),(420,157787502379040),(421,63145794036039231774377761822608850978),(425,517972787999858726),(426,1139539913844940914),(428,1035952723563569266),(429,9335174024610526486642),(431,6490997545790706143305672766193696),(432,6693457639999320171120349900070922),(434,16711868620),(435,76171477306278366437564558),(436,136905372336297),(437,1121528263039909912),(444,1139539913039536328),(447,7870515857365382719099762496520224),(448,981886983817388059),(449,119857304510554),(450,8671010166567828144242),(451,29922832695026112912244742),(457,76473745650166570851860680),(459,139104396075212),(460,1139547609620996210),(461,76171182000650979570343951),(465,53175245827228865514298202925385760774),(467,2609342373603945598690324098543147707921481743),(469,12027664488512367419398),(472,113812943519879),(473,76170997573824014122450968),(474,4169414539314941124622),(475,1080966175754780784),(478,702640708854734876),(479,968387732626915470),(480,139104932831346),(481,136351656951838),(482,7637843856559558606982),(483,126458200121478),(486,267897818497450872452845131512372569318685060498538502),(490,1139547608681250930),(491,139103992750195),(492,76473745654661373983580336),(494,1121520566727778418),(497,1414163272303001611),(499,12175256455500821782538),(500,2028377149487147582856308617043978),(501,262470491963684835303855570950),(504,1139547610493321415),(506,8486340029207381065789),(509,11437499269896189689875),(512,16980582560),(515,837748699420688415),(519,1139531115805499549),(523,9150670557278186954957),(525,409845160357314579),(526,122414291183437625738649622),(527,10268844173),(528,138554573168781),(529,86446239720617418101612566),(534,1504245711217672206),(535,9297996769551387459614),(538,113813011087375),(548,202317723639856),(550,1117025214175707245),(554,12470404365078758055954),(555,12470512451469814947858),(557,1139531116342124698),(558,968387733029568659),(561,1139539913106628796),(562,120410953375858),(563,265738768441663502),(564,118211661160562),(565,120410684416114),(567,4612167953620597448730),(568,963886882650996851),(569,8043748803866770071667),(570,1693419988130259017),(575,50033080918045),(578,132506722214088),(579,1017933926738837618),(580,7627032830268672713277070407032911),(581,16711778457),(584,188022327492678),(585,188022327492630),(586,157785757630486),(587,1540278906820018198),(589,136905372819688),(590,9335137998015014060238),(591,517972787932028935),(593,8670960626971927199878),(598,12483739679),(602,9298276037809067155484),(607,98968060395688),(611,8891893660009596674080),(613,1558296054712582170),(614,1558295504352788506),(615,96723363439837994205577246),(617,66499000698567076326113426),(624,563013732679770189),(625,819734300642770975),(635,126457998794886),(636,990912328974418034),(638,33798608172834084806772845579677294219875745857570),(639,1139547061341741171),(641,1612415116274950179),(643,16979828881),(644,1085496716705767610),(646,119852807495711),(647,12765628834750780792858),(648,8671010166567827783815),(649,1540278906819698713),(651,927827290380279867),(652,299611714571211952998131580943),(656,194620672491619),(657,194621209395299),(658,15705333875),(659,129208120270962),(660,15705358563),(661,15436898419),(662,10551929453568162258970),(663,1139531116342493384),(669,940939013525403961419945697309),(670,8671010163818982113394),(671,4169450606049607680042),(673,14698143897),(676,50031738830877),(678,409860003831472142),(683,309519467896823148815029977120),(686,113254932422687),(691,247603725516224686323537100806),(692,157783609909262),(693,1139490424008990743),(694,113808983547975),(695,9298244500518859669618),(696,13282196226605859799080),(705,86871082917903),(706,623996742093032377856529334414),(707,117270416733627991049125920),(710,563012631691485213),(714,4169414564054086975519),(716,86445796998760756637524026),(719,282280554095035138888916336658),(730,34458075451054094102650898),(732,71032472544650382047158386),(734,1085497818096500936),(735,132506923385005),(737,1139539913509404845),(738,1062978719843827884),(739,102265117949976),(741,10551893412126692392977),(742,76473450479741743759220851),(744,1135039612953886941),(747,85214298890254),(748,8855364999162297057311),(749,1657386792527921200),(750,56220363724765335830921247),(754,108208195993507326216429606),(761,63779392602162),(764,134705409581170),(765,100066162319390),(766,134155586912370),(767,134155586650226),(768,134154512908402),(769,124258908258418),(772,886458763679773548575596142614),(773,9298240006267967348906),(775,4694475664285441633123424192337446827991564322),(776,50180425894264476946820392258879422498),(777,413),(779,139104933027954),(780,16980304032),(781,4685796232327918672635962653196402),(782,139104664330354),(783,139104664068210),(785,1504245711217672223),(786,1360149212691685393),(787,517973337956999210),(788,9335169523759611019379),(789,626472622134709627167352127603),(795,72544072504965201241653360),(796,157232243326993),(799,927841589400092687),(800,1711436585663037500),(801,1058456975187476648),(802,86871620321313),(803,9298244509318241706126),(805,517946396431958049),(806,10670751777),(812,463918595677175822),(813,1139547609016713330),(814,58827899101210),(815,321),(816,3357699275819103510550),(818,1441220607818858525),(819,1121514515318685720),(820,981902930092490866),(822,8671014676762847412338),(823,14315123789751604543522),(824,1472695771055865862),(825,58830448975883),(826,15089887040847405711394),(827,3449143),(828,20267221033),(829,3514655),(830,3547451),(831,127248593081348227099713558),(834,50180425894266592825286160888082284578),(835,409868250168680467),(836,1549697656571709014030),(837,986406526230118514),(838,34155512067352049194631199),(839,1080977172481572918),(841,916141522391061676920597569591),(842,900806797161537566),(843,963870386419859479),(844,16979845277),(845,10662668463157113323554),(846,1396146124410241031),(848,14794739135668052885538),(849,3187043),(851,1080984316354281584),(852,3186987),(853,5801279234161443803774831741747232),(855,711654513299431454),(858,270242368740130830),(859,911200040096166688525549699102),(861,5801393134317497750423480742182943),(862,1116978479159509025),(863,3547439),(864,3186995),(868,3547447),(869,20267163662),(871,428),(872,287),(874,1017933924591100018),(875,32987429388305),(876,80273610948709),(878,8782565638935489725668479438503968),(880,17594266632214),(881,3547457),(883,2028471242300489109506482273075206),(884,3318099),(885,37783138202546107157233696),(887,9187564044875917082739),(888,34458297014635613919461382),(891,9187564043223227007144),(893,3514703),(897,1035908187906162790),(899,14765252753),(900,86871887847454),(902,58830449360938),(903,3514711),(904,563013732679901244),(905,27808651491857247890653210),(906,3416411),(908,522480784801194034),(909,3514715),(912,32989308665882),(913,1080944184179867760),(917,25234964581),(918,136351656935452),(919,3481959),(920,16979845273),(924,120410953343179),(925,136905372786737),(926,11585118278274758623263),(927,3481963),(935,136901412724822),(936,9335174029561348718773),(937,842271545871089778),(938,14430077048),(939,129207046365387),(940,3416435),(941,3449203),(943,1121528813870309583),(944,1382623779380936719),(945,1139547607540146290),(948,1116972981198831736),(951,3449191),(952,1117025214511374543),(953,1053922586415644778),(956,563016481593065532),(957,4612203994514123972650),(958,139104865403025),(960,995415378846400626),(961,16174678125),(962,17594266599438),(963,420),(964,424),(965,517970588104056911),(966,1040445325591035990),(975,85772108693537),(982,9335043406478376927403),(993,986406529451376754),(996,10537345169),(1000,1139547061341700301),(1005,9298280541963685626060),(1008,1017933926604423282),(1013,1360149216785522730),(1017,9298276030116244635762),(1021,1053963823470993606),(1024,8043618185727237677083),(1033,1139547610761887858),(1037,819735405792378934),(1039,837749804301860922),(1041,8633787858466026315806),(1043,16711917725),(1045,1761462),(1046,16711418013),(1048,98967590625448),(1050,940939013525403965817992208413),(1052,1121511768218574962),(1054,4612231017761558331496),(1060,76170812840636257952587798),(1062,10994750418568285085706),(1064,14362787926),(1067,9335169526511208923336),(1071,1139542662825287794),(1075,136351656976543),(1078,136903896195275),(1082,8080642278820318175346),(1086,539769060099315557196938428422),(1087,1085466478256726161),(1089,14832853192),(1095,14832820381),(1099,1139534964968824946),(1102,8043744286519219970071),(1103,1666451723256750181),(1104,124259109585010),(1105,113813010628679),(1126,14832754830),(1130,16711393425),(1133,131955220398129),(1143,2150183024433192946639856491315210),(1144,9003029041347177382002),(1146,901317066687058524539715936288),(1149,3383583),(1151,986399381619105906),(1152,68722698223645),(1153,10551947470165694996502),(1154,2941215),(1156,13208332681419566997559),(1158,1058466323318284403),(1159,13893189647),(1162,1121528812595151024),(1165,127008023109834),(1166,76170370348470869838495889),(1167,118211392684167),(1168,4026925088),(1169,129206509478030),(1170,3547423),(1171,118211392708743),(1172,1360143716006101034),(1173,1441220604195110944),(1175,136905372278929),(1176,9187564044872695849074),(1177,13892698183),(1180,1360145915297792014),(1181,136905372819687),(1182,15168348274),(1183,282280554095039643588122443794),(1184,14020088512500852293692),(1185,2213875027614258954266),(1186,139104396075240),(1187,7464223873909382567507512227364898),(1188,837755302798901281),(1190,3416379),(1192,1540278906819895327),(1193,1134987379708313724),(1194,129208120082546),(1196,32438814507037),(1197,16980336800),(1198,3481903),(1199,270242368471695374),(1200,1080990366620844071),(1202,9298240006262598221958),(1203,990912325082046578),(1205,16711401505),(1207,56628540211214),(1208,16174678176),(1209,767614100285683726121861111835),(1210,129207314800844),(1212,563008781253271600),(1213,14698094737),(1215,1139547610090455154),(1219,56630687948822),(1221,127008023109774),(1222,1085496718316396658),(1226,1040453024655990986),(1227,129208120172751),(1228,1058466873409265803),(1229,63779392733266),(1232,8486484121853924925523),(1233,138550948626493),(1234,1035930179346415677),(1235,1121528813870030962),(1236,1135035759427665981),(1237,113261912719438),(1239,15975961310915394265102),(1240,16711598166),(1241,10551803340134145040398),(1242,1771058585456223633422),(1244,8634112156672665083962),(1245,1099002568590942322),(1247,129207314866290),(1248,626472924366164547869290889416),(1249,3481969),(1250,1139547610761625714),(1251,1139539913106604205),(1252,139104932921458),(1253,1121528813870399670),(1255,16174678121),(1256,16711901344),(1257,1035947773277192231),(1259,1121528812594897041),(1260,416),(1262,9298275992726473170974),(1264,1360145915297710094),(1267,9335174030110165229682),(1268,136355146186807),(1271,16644243511),(1272,1117021362931564587),(1274,1612345298024710199),(1276,129207784136843),(1278,129207314800782),(1279,1139543212648317098),(1282,58827899101234),(1284,139104060407989),(1287,3416427),(1289,1139547609687883890),(1292,9298276019114752237646),(1293,1058466323049865370),(1294,1139543212648317114),(1295,16107307057),(1300,129207314784410),(1303,8634112154473641828406),(1308,1139534962821079154),(1313,120410617782426),(1314,16644489368),(1315,986402131606552718),(1317,233649442471950),(1319,139104060407869),(1320,8338910223695174844530),(1323,136351924568119),(1324,1139539913039519931),(1325,1080950781651836958),(1326,9335174026812368273522),(1329,118211594494102),(1330,819734300642762767),(1331,10551929440923711389721),(1333,50583642456090),(1334,3221569574),(1335,8634067138824709456076),(1336,13356005721448725102666),(1337,986405980031524979),(1338,136905372786864),(1339,990912327095312498),(1341,16174096433),(1342,104576695564619044209549341),(1344,1040449725517127830),(1346,72544035498893657992978474),(1347,1139539913509396685),(1348,1139539913509298381),(1349,517972787932512298),(1351,3210048751038095417370),(1352,9335038907277064642675),(1353,1085494518957400233),(1354,1139547611096924190),(1358,963857191877664907),(1360,13893189767),(1361,43432857034774),(1362,1802273),(1363,130304208887976),(1365,711652309847171095),(1367,13208413754460270772294),(1368,1121523315976364201),(1369,32989308600346),(1370,355817358729936913),(1373,4243233078744013463607),(1376,1058472370632253645),(1379,517946946456313882),(1384,8670987648570161209459),(1386,136905372827879),(1387,10551893412126692425745),(1388,1085496717980688557),(1391,113812742324363),(1393,1035948325181448397),(1395,11142914413086481104910),(1396,11142315362309506523184),(1400,56628540162062),(1401,990912328974811250),(1405,14765236369),(1406,13758603409),(1407,517964540790104090),(1409,76473745587107379573063794),(1410,1139547610090717298),(1411,76473745654662473360932978),(1412,11807033199946923212832),(1413,1139531665762771132),(1414,9335137995815588044944),(1418,175929444237344),(1419,139104597401805),(1420,9298240006267967611082),(1422,9298240006267967471818),(1423,1117025214578606280),(1427,120960977616923),(1432,8080637785666051260531),(1438,1139547609687761010),(1441,8892389103251701981326),(1444,131951059501088),(1445,58827831918618),(1446,1017931725836279922),(1447,9187537018878160076914),(1449,463914196288331787),(1450,76473450488742895968469198),(1454,76473708761182573486997692),(1455,168229171781655),(1456,916177787583101432530488442964),(1457,222108463186019),(1458,1085496717980950733),(1459,13318999609771288756258),(1460,175925887369248),(1462,68723436552224),(1467,139104396075209),(1472,1135043460707532914),(1473,12618090908207934595091),(1474,10551929453568162258958),(1475,986406525491798130),(1476,1135039612953878729),(1477,940945655644524570919362330672),(1482,1044962122311057576),(1483,1139544862318362829),(1484,132506923630797),(1485,1657391190910009447),(1486,1085496717980852429),(1487,70730646787462470421659686),(1489,1121523315976560841),(1490,1044962122311319758),(1492,896339319089276680710371368990),(1493,108203325485551235583762470),(1494,139104932921525),(1495,1139539913106481325),(1496,1139547609687875765),(1497,886435798775119776134854410298),(1499,1612416766616059942),(1500,127008023109647),(1501,990463861641951598581708652594),(1502,129758144053347),(1504,10551929466762301792281),(1506,139104597278893),(1508,130306826453197),(1509,517972784979566618),(1514,13097638680886774136866),(1515,282282369181081190045405478946),(1516,129206509478086),(1518,15237942913235048685655),(1521,126458200187082),(1523,1058472370967855311),(1526,1058470170803519626),(1533,13651153627726985224245),(1536,127007486197961),(1537,1058472920723677391),(1541,8043708259925788049435),(1542,1612416773058781282),(1545,13893156879),(1547,1441220604194979857),(1548,68723436568618),(1549,129206508986507),(1553,1135039612953886923),(1556,117276946786431952537042978),(1560,113812742193227),(1561,139104396075184),(1562,75264524660099074420359198),(1567,837767398367150230),(1568,1085494518957547689),(1569,100067437764751),(1570,136905574113449),(1572,1121483178768482438),(1573,837768498281513018),(1575,8855491084563197567006),(1577,1139543211507310793),(1582,1139539912234213546),(1583,136351925583930),(1587,13208337187767973437495),(1597,1747451634491203618),(1601,136355548889143),(1602,1819509228529131554),(1603,819754099772031030),(1606,119861130453138),(1612,136355549462640),(1615,113260302041103),(1619,11585118287072999202845),(1623,9150666051479267508390),(1624,1080977170870697999),(1625,1540287703248683087),(1628,98416425255046),(1635,1040455772025569414),(1641,1040455773166624934),(1642,8523413693780991590534),(1643,1058470171944542378),(1644,9298276032309361516649),(1645,8855473096552094556231),(1647,129204025663563),(1648,11031603344631304355874),(1650,8486322015906839584791),(1655,188030649032726),(1656,113812943659143),(1657,9298240006267967209642),(1658,1121528813870399654),(1659,136354072313911),(1664,1049465171377447046),(1667,129207784546474),(1668,1116991675178483832),(1671,102264782921786),(1673,136350046289950),(1677,136351656837136),(1678,129207314800775),(1680,810742502202261534),(1681,711647913545687070),(1687,1139539913509134509),(1688,11437373171306787553299),(1690,196819494387753),(1693,1135026966354985116),(1694,136351925338170),(1695,1080950781652107279),(1697,13577348635934797389872),(1701,1139547610761617589),(1703,432),(1705,8855419025868774957083),(1706,16175046832),(1708,15053083657681976754216),(1711,124806650757288),(1714,9150404784419448447030),(1718,14905446625006609326090),(1719,1080950781651591198),(1720,120410617364555),(1723,8486430102296889712670),(1725,1040418382992457758),(1730,1053941280395296874),(1731,8043708243427744768027),(1732,1035941176207327271),(1734,563012083009732650),(1736,86871082541087),(1739,1053944579600334891),(1740,104576326557677776622018591),(1743,7896044219949998620695),(1745,562999985160060959),(1746,1035926881885814886),(1748,1117019163639873575),(1751,68727060520992),(1755,1135033560404377661),(1756,2914801757321091604502),(1757,1116979579208007713),(1760,8855211862487154671756),(1761,1035914785915191329),(1763,1067448230181216398),(1765,1711436585126035516),(1767,3948013091777675517969),(1769,91284894117785883143143462),(1771,129207314800655),(1773,127007485730951),(1782,7583793184),(1783,708174246064032567532456902743),(1784,1085497266461548686),(1785,761889),(1788,1085496717511073962),(1796,16979828889),(1797,8855491110951476633678),(1799,921139219441970303187357696050),(1800,139102986346675),(1806,1058470171944542394),(1807,1612416773058781222),(1808,891425031574052344718489354278),(1809,136353267761230),(1812,1116991675178483767),(1819,4125806661722910743014263376384913609589063714),(1823,950361788171845811),(1825,1139540462795194525),(1827,119861196570648),(1829,1080962878159519856),(1830,16979853469),(1832,111829881506892948957519927),(1841,1139547611097522381),(1848,139104396075057),(1854,1010267275345448851108805279782),(1855,487304290122605574901487157182466651111458),(1857,13208386729564038815799),(1861,708177872841491411418101317646),(1862,927843788423381007),(1868,9298240005716868702286),(1874,9298140900131283918875),(1876,72846414748459278966317232),(1881,1135035761441079339),(1885,1121528813803233487),(1886,1040455771018895529),(1888,1035927979517337616),(1894,8486484144393913065499),(1897,9298280541963685781725),(1900,708167595791297950662873317407),(1901,981871590654828571),(1903,166033839439910),(1904,131953677172766),(1906,92487031332919954129707026),(1910,74962293200719308108980422),(1911,1085497266461556937),(1912,2312442299146564760276648040136722),(1928,12765664862997775466522),(1929,1139543207480066078),(1930,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5632c8199130d 0x115c24680df1b3d 0x133400184770e02 0x10dc1ed86870996) (w 0x58474680830f36 0x1d438d881d0322 0x1b3c33d819f002a 0x55c05d42b78dc2)) (q (w 0x21e44378217094e 0xadc43986130e9a 0x367a10bc87710d2 0x21ac0c8821704be) (w 0x7c3708879103a 0x2c7a10bc00104ae 0x215a12fc5bb16ee 0x225c77682b7875a))) (q (q (w 0x68c12f82e18a52 0x3d40cd87ae85df 0xbd601086e102a2 0xbbe42188cf05de) (w 0x374300861f01d1 0xb042348115006e 0x249c60d81690ed2 0x5443d780710196)) (q (w 0x3c442188cf0322 0x7443fa403785de 0x250c30c87af067e 0xdc47289f11b9e) (w 0xbbc47588bb0512 0xde42188cf05ea 0x1d40d182b70871 0x8443e984a50a9a)))) (q (q (q (w 0x1b8408180211176 0x32e479803710c2 0x214149828f0631 0x248c091408b8116) (w 0x3ac1df83ad01bb 0x3a44f887ea81d3 0x32c475808b1132 0x1d43e98021094a)) (q (w 0x84435f810301fe 0x21846a786e10a9a 0x237447988bb006e 0x7c00088cf1086) (w 0x7da01bc21704ae 0x20c19d833d0182 0x67c11e865d1696 0x2244449888d1042))) (q (q (w 0x1b3c37080670cf6 0xe5a065c25f0117 0x45617080e98a12 0x5a63e580710f4d) (w 0x251421c83d1163d 0x7de03a81a38b76 0xd1411e803f0779 0x178a01fc7a90f1e)) (q (w 0x2c6808a5110fe 0x1f4421b8405000a 0x14a451c803f1dda 0x67c0b0807503ee) (w 0x1b3c370867b01ea 0x12b406581150042 0xa42002c001003e 0x2084109403f80ee))))) (q (q (q (q (w 0x19c58a8891111a 0x1d3436d81911962 0x1624368819f0c26 0x14000808b00ef) (w 0x22e12b8217006e 0x32e42e856b0f55 0x45603a8757086d 0x48c1db8afd1a7d)) (q (w 0x2ec0ae41f7894e 0x37b4144833b067a 0x225c0fb84a702ae 0x1d3417181150a52) (w 0x4566a786bf0c26 0x231c6f7803f04b5 0x9820fbc1911076 0x5a419f80bb0a0a))) (q (q (w 0x16240fb81611bda 0x54309874d0db6 0x45401080fb01ea 0x644367867b033e) (w 0x14d45cd42118dc2 0xcf4186815d074e 0x5766f682890676 0x8407d821103ee)) (q (w 0x1afc0cf8015022a 0x1b8436d874d0cf6 0xb8c30986cf1a9e 0x1400f80010322) (w 0x22c12b8217006e 0xc043be8a64800b 0x14367867b033e 0x1c12002c03704ae)))) (q (q (q (w 0x1f52045c45702d6 0x268c18781d10226 0x3840a88ded0f62 0x153403a884711a6) (w 0xdc2b788ed117a 0x1400f8257042e 0x1b401c812281c3 0x12940e680b70172)) (q (w 0x1fdc01f87d50f62 0x3e407982810042 0x218c04986bb0622 0x5436d867b01c2) (w 0x184c36786e100ea 0x234c42388bd0a9a 0x85c12b8037000a 0x18741d88856800b))) (q (q (w 0x1b542fe881f006f 0x8b421b852909a2 0x1d40c88e8d00ae 0x4dc40f4039833e) (w 0x1b602b846501a2 0x1d3433d803900b1 0x21bc00d86130d9e 0x95c000887710f2)) (q (w 0x2c7a00dc01f000a 0x1194531818d16aa 0x3ac0cf8c9f05f6 0x1b3c37080670cf6) (w 0x79424340398322 0x1b5402b8465026e 0x19743628ee480b3 0x2394049c2471696)))))) (q (q (q (q (q (w 0xdc0f240b79086 0x124201bc6030bfa 0x10e41ce8037088a 0x19ec387819f00ea) (w 0x1b5402c80210d9e 0xe402b822d0a52 0xa7c52787208073 0x14a420184871792)) (q (w 0x14bc02f818d137e 0x3ac345846514c6 0x79c02c40b98dc2 0x14bc02f80b9026e) (w 0x11943458a6301a2 0x67c03a86e101d6 0x3c202cc6cf0cf6 0x66c03f405f80ee))) (q (q (w 0x2b5c659816880ef 0x69c01f814080ff 0x1eaa05cc88d1042 0x29bc269848915fa) (w 0x2b5c03f8169088a 0x13bc29480f50322 0x14a436a80770172 0x184c3b586db00be)) (q (w 0x19ec0cf80150e1e 0x8407d80f50d9e 0x17e370803900b2 0x238203bc2e3016d) (w 0x1dc0ae883b0126 0x8407d805f1bae 0x19ec35f819f00b2 0x1b3c6a786e10e9a)))) (q (q (q (w 0xe617180390c26 0x254c14f802f05ed 0x14a447386d51696 0x226c02b89fd0872) (w 0x3ac0cf8075011e 0xe436786e10cf6 0x95c00f80010036 0xfcc294401b800a)) (q (w 0x11940698af30166 0x843e984fb094a 0xc4408180f30fea 0x1e62017c0eb10c2) (w 0x215440c803f00e2 0x8434b852d01f6 0x64462f802f1056 0x184c36d801f000a))) (q (q (w 0x1b3c33d819f002a 0x95c000801b0dc2 0x14a42dc8180805f 0x1f5423280d314c6) (w 0x40c07987f70042 0xbc43c88630622 0x400d86e101d6 0x160028257003e)) (q (w 0x240a00dc4170ea9 0x23aa017c3410692 0xd04000801b0d1a 0x6e43b88bb000a) (w 0x16d201cc2e710c1 0x1cf4190892b0182 0x1a4447d894d0db6 0x259201fc1430682))))) (q (q (q (q (w 0x10dc1fe83ef08ba 0xfc0cf8075123e 0x1dc4475802f01d6 0x233c00f801b1132) (w 0x22ec0a1803905c6 0x1431d88770682 0x88407d859e8037 0x2db43708ab30e42)) (q (w 0xe4171801b0042 0x21dc45d83410286 0x6e002801f119e 0x20744358afb0bb9) (w 0x10943c08381005f 0x50c1878e46807f 0x44469e403f807e 0xed403a818b00b3))) (q (q (w 0x21ac40e8771053a 0x17e0c8803f1816 0x17c3b88daf0539 0xfe0c8803f1816) (w 0x7c002801b00ce 0x67c03a818a80bf 0x1b3c370867b01d6 0x24fa03bc03f10ca)) (q (w 0xa0c06082cf115e 0x1b843908da3050a 0xd0401f82e316da 0x6c002805f00ee) (w 0xd14687403f803e 0x1de180880080bf 0x1fe01f801b00ce 0x3cc3de84a501b9)))) (q (q (q (w 0x3ac1df83ad1096 0x30402381068127 0x1c84559830f1032 0x388c04983410602) (w 0x67c03a801500fe 0x1b3c33d80770dc2 0x6c002848d007e 0x20744358518807f)) (q (w 0x1fe1a7892080ef 0x17c1c04093851e 0x17c0a1838280bf 0x3b6202fc01b0702) (w 0x1da059c34501be 0x219405988730126 0xc240c88d9f00ce 0x3ec367867b033e))) (q (q (w 0x67c02180210dc2 0x1b3c33d801b00be 0xba00dc005007e 0x22a017c381111e) (w 0x143c34384cd09be 0x5438d808507be 0x1b84367867b033e 0x21cc2d48b9a807f)) (q (w 0x219425385850087 0xbc0cf8075007e 0x184c367874d0cf6 0x21dc437886910e2) (w 0x1431d8001103a 0xbe246801f0036 0xc3c3e283450701 0x67a01fc1431176))))))) (q (q (q (q (q (q (w 0xb3c02fc2b30ec2 0x1c8433d81dd0182 0xd0401f86cf0dc2 0x7c1718005005e) (w 0x11bc1a287de80ef 0x10a042ca670f7a 0x1d4042886506ce 0x21a4438820d033e)) (q (w 0x1d34010887710de 0x18ec367867b0c26 0x2db401f804e8087 0x1b3c33d80430682) (w 0x6c002800100ee 0x20040a18cf6807f 0xbc1a0865d0087 0xfc00d8005051a))) (q (q (w 0x10c2968120805f 0xbc0108c5f002e 0xfc367867b051a 0x5e002863b0036) (w 0xdfa00dc0590d15 0x61c0a484dd06a2 0x13405f810109b2 0x130c14a898707b6)) (q (w 0x4a430987770db6 0x207c4d18096805f 0x286c26c846b09e2 0x1e6a01fc05707f2) (w 0x144c0a887bd057a 0x1f8440f87f3088a 0x15c01f85290daa 0x6c010802f10ca)))) (q (q (q (w 0x5c002863b0252 0x21bc40e886b003e 0x6e00086cf0e1e 0x1d4345806d1d19) (w 0x61c6428586805f 0xfe1848083048e 0x54017802101f6 0x6c370819f01d6)) (q (w 0x7c00286cf0cf6 0x20744358191002e 0x2da200dc00110ee 0x1341f5402f990a) (w 0x45a021c42d0812 0x1fd43b484f507fe 0x13e4088811902ea 0x119443a868b0f86))) (q (q (w 0x404021404f8252 0xfe44f886dc8087 0x13641ed82951132 0x233c46e87f509e2) (w 0x2db4010812905c6 0xd04097804f1a9e 0x14d432040598c76 0x140c0d5406d8a6e)) (q (w 0x1ddc03687870ede 0x1f0203bc3410c26 0x1fca042c7e3068a 0x27f429487e119de) (w 0x1c3c31d878500ea 0x4041d1408b8d9e 0x1dc042808b0332 0x164184830f00da))))) (q (q (q (q (w 0x1b6c3bb867b0d7e 0x8430986cf1a9e 0x4094812f009e 0xd0400b801f0c76) (w 0x121a027c0050036 0x253418f829f06b2 0x23c01a889880b3 0x164348819f0026)) (q (w 0x1b449f40138682 0xc240608035849e 0x1c8455982210eee 0x4c5b686130dc2) (w 0xd2009c34105c6 0x8843bb80fb059e 0x184c37087211566 0x13c009802116da))) (q (q (w 0x4171801b0682 0x4e00b8005003e 0xd9c01d401b98be 0x261c03a889913fa) (w 0x23744308103170a 0x84367867b0c76 0x400280131056 0xc040904017802e)) (q (w 0x6c097872d002e 0x30477840178026 0x1c8455986e10612 0x1b400b803905ce) (w 0x2db430982210eee 0x14009801b0682 0x3bbc1bc4005803e 0x370a009c3f90b76)))) (q (q (q (w 0x6dc2e340178f92 0x50c286401b8702 0x2bfa00dc0050036 0x143404a81ff1be6) (w 0x364200dc0050036 0x372a00fc19101be 0x261a01ac4cb19be 0x2540ff8659032e)) (q (w 0x5c0bc403987be 0x140c882050002 0x6dc0a185c6802f 0x13e0028191040a) (w 0x261c1f081010799 0x1e1c3b785030072 0xe604a81ff08a2 0xf6c01c8be30ab9))) (q (q (w 0x137453584cb0e56 0x6441028d9115f6 0x1b3c38d86130ed6 0x1c443c4039812a) (w 0xe202cc79b0f7a 0x1400d8017009e 0x8140db80a50002 0x12000c0050322)) (q (w 0x30fa000c001007a 0x1b2c15c40058bf2 0x4ec0e140178d7e 0x16ec409401b827e) (w 0x36134800c8073 0x237a01ec73b16d9 0x3634423404f9832 0x1de0ed81df106e)))))) (q (q (q (q (q (w 0x19b2042cddb0f31 0x180a045c5751882 0x216a049c0111972 0x2f641b2409780c2) (w 0x18142f940a58772 0x22e293808a8167 0x149c0dc8b650245 0x17c423c8454816f)) (q (w 0x362417640b98bea 0x77c37840d19546 0x304168805e81bb 0x2d2c32e86e10cf6) (w 0x15f42de405f8d9e 0x38625b85e30bc2 0x3fc07c86710755 0x1dec15340f18206))) (q (q (w 0xab4151810c8203 0x19dc3c282ed0112 0xb3c15a41078f0e 0x4041d4810c8223) (w 0x2e7c2b282ad0546 0x21ac1048bb305da 0x21c4425886f103a 0x4063c3876f0cee)) (q (w 0x824044811105d9 0x52c6b64111808a 0x2bc44b7804b049e 0x45607c80ff0332) (w 0x1b240ce81110341 0x8bc4324111924a 0x21da08bc86f10d2 0x1a0a08cc7bd060a)))) (q (q (q (w 0x2d8a048c091035e 0x10c2097ce51028a 0x27d42af839d1846 0x4de4dc8bb310de) (w 0x3b3419082330069 0xd6459886f07ea 0xa9416c84c50645 0x2cc209dcd4f0cfa)) (q (w 0x2e005815f07fe 0x37408286090049 0xe944848b531a62 0x353c36485890412) (w 0x63206ec7870ede 0x17d209fc4a31802 0x38fc58241418a42 0x35c4386414392fe))) (q (q (w 0x1e1c3ad85f5088a 0x1e4429d87a08293 0x26fc5f3415d8f62 0x1ef407b811682bf) (w 0x45e48681fa81ef 0x59e02b886d02cd 0x8a0bac28112e1 0x20b428d89d11a76)) (q (w 0x5e617881fa8047 0x62e6b78c9f0435 0x1fb20cbc09503fd 0x2640d1419b8b1a) (w 0x69e082814a8347 0x27ba0d5c52313e9 0xc0400088150e62 0x27d41558522835f))))) (q (q (q (q (w 0x61c082801905da 0x65c6148d310d46 0x3b7c6d7827d0476 0x6bc4798da90512) (w 0x1e1c35f86c90ede 0x21dc2c482e31a9e 0x23ac46e88cf1086 0x179450e41d18602)) (q (w 0x219c4b841f791ba 0x8365b681ff8502 0x150c44c891d0d79 0x34c44f782db068a) (w 0x23cc10681ad032e 0x1b2433e876f03ee 0xb8c6d48d4f0f0e 0x210c000881510ee))) (q (q (w 0x7460e88301119e 0x73a0fbc089039d 0xbb469881db020a 0xc54108c2091252) (w 0x85e17183728427 0x25bc494804711dd 0x38da10dc81d10de 0xaac19e82111066)) (q (w 0x37b417e82d50436 0x353c36486bf0512 0x17c2108c7870eb6 0x61a116c5370a62) (w 0x1002117cd31020a 0xbe410d4257835a 0x21cc1448ded05fa 0x86e6a786bf10d6)))) (q (q (q (w 0x18c417182111361 0x96e3c3875b045a 0xbfc3e781c90801 0x85c10d82ab04b6) (w 0x96e0e8863b0b12 0x34c41768015030d 0x38dc337820912de 0xf8c18e81db046a)) (q (w 0xa241bb82fd05f2 0x97e155822d032e 0x95e0e8825704b5 0x96e30b8b1703f5) (w 0x128a12bc1d104ae 0x9861fc8d1d1632 0xa3e4088daf102d 0xbfc108874f0fa9))) (q (q (w 0x8b431882e31b5e 0xa4615587870eb6 0x19f4364825f11d9 0xa4e3c3875b1a9e) (w 0x65c07580fd0119 0x1c9c2298140811b 0x50633a866f030e 0x5fe0d6882d02fd)) (q (w 0xa5640b8ea5037d 0x45a14ec8271549 0x20b40ad4117812a 0x5fc08b82950682) (w 0x45e0d681d104ae 0x61a0bfc1c51059 0xbb4698810507c6 0x21441a081c59852)))))))) (q (q (q (q (q (q (q (w 0x12a4476883b12c2 0x1b2435f82e30522 0xaac1168d4f0cfa 0x16243c3875b0436) (w 0x45c14ac1d104ae 0xbfc25e87bc822f 0xace25e87ca854b 0x23417682ff0412)) (q (w 0x306456381db0252 0xaac11682930682 0x1d6c14a8117054a 0x16246a787870d92) (w 0x45e12b81d10c62 0x2d2417f897b0f9d 0x95c0bb89a31bda 0x72c48e4293842e))) (q (q (w 0x5fc4d18b49052b 0x226c06e89b0854b 0x1fc215ac2e311be 0x1eac3e7858d0f92) (w 0x36bc60b82ff116e 0x1b6c14982a5056a 0x162410b821b0c26 0x86e08b81d104ae)) (q (w 0xa4e46f80dd1135 0x24435180190355 0x25bc0ed823b1852 0x824698837b1252) (w 0x353c36486bf032e 0x3740c887870ede 0x252200cc1970b12 0x2b8c0fd4091897a)))) (q (q (q (w 0x34ec25981a88323 0x95c4b5817f0322 0x74410d8095035a 0x6b441680908323) (w 0x6a60e8821b0123 0x37400c81bd0fc5 0x6ec1594019832e 0x5de0bb80190fda)) (q (w 0x6ae0e8829d0435 0x6ac00c819b1165 0xa4c1a0806d02ee 0x1ddc0c8896b0352) (w 0x65c08b82570c26 0x51a08bc1d10436 0x34c408281870476 0xbfc3ea84b110a2))) (q (q (w 0x22f410482ed1852 0x1afc171884711be 0xaac1168d4f0d92 0x84a0a3c7870eb6) (w 0x248449482d505fa 0x5de6a786c90d7e 0x74408b850903f5 0x30a411782ec8323)) (q (w 0x6a60438c288337 0x237c10486591a62 0xbb20d5c89b108e 0x9c46428d31034e) (w 0x2db417c81db0476 0xaac11681ab1832 0x1d6c6a786c90d7e 0x3843e041a78f0e))))) (q (q (q (q (w 0x21bc484886481c3 0x84e17f87bc8357 0x40c2e5879b12f6 0x84a10dcd4f124a) (w 0x274410d87ff0392 0x72417f87d48427 0x84c3c588688437 0x21bc43284a910a2)) (q (w 0x84e0e8819105c6 0xf6c10b800b17d9 0xb8c2548851034e 0x84c2958117143a) (w 0x66a005c1d10322 0x30641f181db04e2 0x2c0a3834116da 0xaac11684a910a2))) (q (q (w 0x1b2433e875b0426 0x28746a787870d7e 0x45c0e882e30a56 0xe61e080388017) (w 0x2144633855f0935 0x21943c3876f0952 0x74408b819110de 0x7243e5419b85c6)) (q (w 0xa0407080dd02ea 0x214414982ff16da 0xe40cd83730952 0x45c0e882e30016) (w 0x12f407b400b8322 0xbb206ec6cf0e1e 0x56c766808d0412 0x1d6c44f8d4f0d92)))) (q (q (q (w 0x4a415580950f0e 0x30640ed882d158e 0x37415581470682 0x65c0c8852b093a) (w 0x45c00581ad13a2 0x1b400c40dd83a2 0x1c6c0cd8293006a 0x353c36787770cfa)) (q (w 0x268c10284dd0c26 0x37401c882d0a36 0x2c0d6819713a2 0x2e0e881170322) (w 0x183a00cc9950945 0x1e1c17e82f9067a 0x233c4758daf1bda 0x295c15583011086))) (q (q (w 0xd600585410b12 0x14840a584530be9 0x19bc17686a3040e 0x4a411a808d03d6) (w 0x1d6c390831d07c6 0xbf417c86c90cfa 0xaac6a7878706ee 0xc0443b8843119e)) (q (w 0x162419a8035032e 0xd600580530a82 0x3764cb890d12e9 0x205410684ff11e5) (w 0x14c1718a570602 0x1a7201ac0350016 0x8d40a040e1820a 0x1f7c0b9887881ef)))))) (q (q (q (q (q (w 0xf5c3bb871b10d2 0x184c3678543068a 0x1ffc43b81970232 0x45e01a800b00a6) (w 0x9ac2a1834500dd 0x3844f783c30602 0x14c1718d4f0d92 0xaac01a81970016)) (q (w 0x36430d4035822e 0x176293802b00ba 0x2c037c35500c1 0xb1412540d9806a) (w 0x15d42358b9503ea 0x149c0dc80b70516 0x45e1f9853c816f 0x11ac06a899917da))) (q (q (w 0xe140dc80b70516 0xc0c06c805d00c2 0xb8c005852700a6 0x15ec5d24035806a) (w 0x17614485da80a7 0x2de3c3875b0d25 0x171206ac57902ad 0x2e5206cc1fb0b82)) (q (w 0x3640f985c301aa 0x28242e081fa81ab 0x85c0a6836281b3 0x3640fd8a2908c6) (w 0x7ea0a0c03509de 0x13bc0a089c707e6 0x14040fd4141806a 0x5366af814781b2)))) (q (q (q (w 0x85a0adc1fb0069 0x7d4231836302fe 0x3540a6815b0a02 0x536171800b006a) (w 0x181425480b710a1 0x5340ad8501178a 0xb8c06a851d0282 0x13f205bc0350016)) (q (w 0x3566f682fd05f2 0xc741f181db01ed 0x8b41bb82f905fa 0x1b2433e875b01c2) (w 0xaac0cb8d4f0f0e 0xbfc25e87ce81ef 0x2dc0bf89a31bda 0x2a05bc217006a))) (q (q (w 0x2de05b80351276 0x15042c480f70121 0x2de05b80350016 0x9840298117169d) (w 0x149c52e80610952 0x2dc171800b006a 0x1a408e895480a7 0xd405b852700a6)) (q (w 0xe444e0400b8016 0x14e0b188d8806b 0x2772034c2ff0f99 0xd041a340b78002) (w 0x55408c40f7902e 0x2eea08bc1ad0122 0x46608686a1055a 0x2b9c76f8251093e))))) (q (q (q (q (w 0x15842b28b1505f2 0x2ecc43888730412 0x2074435886f1372 0x1afc30986db05c6) (w 0x1e1c3ad876f1a9e 0x8443a741418016 0x8b417188e10f9a 0x1e1c0a0875b0556)) (q (w 0xbfc47286310016 0x2ba20a6c00b0602 0x5561558a0506ea 0x169c0a28e4313a5) (w 0x3b7c4a381eb040e 0x7544d2828905fa 0xcec19e815511b2 0x2f2c502810b0672))) (q (q (w 0xaac116814d047a 0x184c3a682e30282 0x1e1c3ad8d4f0d7e 0xb4c4cd41418c76) (w 0x3b7c247810d0bea 0x27d42b2810501fa 0x21c443981010412 0x21ac43789b91766)) (q (w 0x1dbc6a786bf05c6 0x40600587870eb6 0x1b24470830104bd 0x1e1c3ad8d4f0cfa) (w 0x65c080863b0016 0x8f432541458282 0x65c0808145029b 0x10cc43241018282)))) (q (q (q (w 0xe741ed842b00ea 0x8244fa8a7115ce 0x26e4438887310f2 0x1dbc6a786bf10de) (w 0x2c4ec8a0f0f0e 0xa4414641418202 0x40400582e311c2 0x55402741458282)) (q (w 0x65a027c2ab047a 0x5141a08209038a 0x13c41b88e711ae 0x4040a082ab045a) (w 0x1afc364867d0eb6 0x4060058d4f0f0e 0x506548818d0725 0x317a085c1db0215))) (q (q (w 0xd3c4a34145897a 0x5143de415b8b52 0x23820a2c2e305fe 0x1d6c155822d01aa) (w 0x353c35f810b0f0e 0x31c059864e81ab 0x81c02285a7030e 0x3b7c49c866f128e)) (q (w 0x184c3a6828905fa 0x42c3c3875b045a 0x2f2c11e8d4f0d7e 0x281419e833b0672) (w 0x320c022c3010556 0x1fc2059c2e3051a 0x2814022833f0d32 0x18ec059863101aa))))))) (q (q (q (q (q (q (w 0x85c00581010a82 0x239a022c1450556 0x1f52059c8e11b5e 0x306417f803b097a) (w 0xaac02280b3047a 0x11600582e3028a 0x62424180e308e1 0x11206ac4fb08b6)) (q (w 0x4bc0df40e3822e 0x65c3c3875b116a 0x3840d6895b029a 0x2c6a786c90556) (w 0x150408580e3032e 0x1146a786bf0202 0xb8c0488c5e81c7 0x12f43e64101808a))) (q (q (w 0xec097c2ff022f 0x534071800b05c6 0x251a022c101008a 0x184c17c834f0e9a) (w 0x38e18082891bda 0x7ec6f6833907a9 0x196c22280728203 0x1f3c3db834280e7)) (q (w 0xd0417f806d0f9a 0x29120a6c6130eee 0x6bc01d41638e62 0x2d2201dc00b05c6) (w 0x55c50987070672 0xec02282170972 0x268c10d882c82e7 0x85c0a28ded1b5e)))) (q (q (q (w 0x5320c4c1730076 0x5140c488ed097a 0x2c01d80450c62 0x3934102404582e6) (w 0x1e7a0b9c1ad029b 0x141c10241898d32 0x646171877c831b 0x66e10283450c89)) (q (w 0x6440cd87310311 0x1140d68401008a 0x1f544bc80688313 0x51414482ff097a) (w 0x1a601d800b0312 0x329c3e7897b116d 0x287c41687f10376 0x1a447688e112f2))) (q (q (w 0x6246a7867d0076 0x2c0a28045035a 0xb9404389e08077 0x24845028c7b0552) (w 0x11617c8d4f0d7e 0xd14383816d0f79 0x6f402c40698a0a 0x18ec03487df0376)) (q (w 0x5b65b3857080d3 0x62611b82831251 0xec2ea89b902e1 0x21ac40e86310c76) (w 0x6243c3875b0ede 0x21bc0d78d4f0d7e 0xf8a0c8c00b10e2 0x34c40bb818706ea))))) (q (q (q (q (w 0x30a42588851020a 0x55417688370f9a 0x1b2435f82e30412 0xaac1168d4f0cfa) (w 0x41617f87870eb6 0x6bc00582e30ddd 0xcfc50241558076 0xbfc08288d700f2)) (q (w 0x6bc00581910556 0x25fc708814282ef 0xb8c29481770782 0x7ea0bbc1af0016) (w 0x6bc01d81771cc6 0xbb413b817c82ef 0xc7409481db011a 0xaac1bd8377158e))) (q (q (w 0x19f43ad889f00d2 0x353c3c386bf0d92 0x25ac04a800b05c6 0x5dc0d6895b035e) (w 0x384409a8b0280d3 0x2c144bf814308fa 0x2c171852900d2 0x1a60bb8095035e)) (q (w 0x12145cb408d82aa 0x23430b81fb071e 0xec0d780690ae6 0x23617e8e7e80d3) (w 0x13c146810511ad 0x353c35f82e3028a 0x6aa082c00b00d2 0xec17189b9026e)))) (q (q (q (w 0x2c03487870ede 0x61a09ac105032e 0x82461483e31a62 0x20dc47388d70682) (w 0xaac11680e1009e 0x1d6c0828197026a 0x1e1c35f86c90cfa 0x13e00580691a9e)) (q (w 0x10dc1ce8bb71845 0x14ec45d40e18872 0x1f4c1a285430fea 0x41600582e3051a) (w 0x38469881a91135 0x14a417180d310a2 0x1e1c3b786c9009e 0x82446988470076))) (q (q (w 0x1d46a786bf028a 0x1a475988df15e2 0x2b8c3ed404f8016 0x4d618088f281a7) (w 0x4d418082ff0209 0x353c33e86130eee 0x51403486cf0e36 0x15243fb4105842e)) (q (w 0x3acc027817f117a 0x85c0a2800b00d2 0x72c3c7404f820a 0x361a09bc54313a2) (w 0x1140bf815d052a 0x45c32e8a0503ba 0x1b417f8c17026e 0x85c082804f0682)))))) (q (q (q (q (q (w 0x184c3bb86db028a 0x1b3c38d8d4f0cfa 0x2ba2022c00b00d2 0x1b646f804f86f6) (w 0x25e2027c04f13d1 0x13c46b88df02ea 0x295c0d68d4f0d7e 0x11400580690076)) (q (w 0x1b41bd8978809f 0x353c35f8091025e 0x114027800b00d2 0x1ef45b687d4808b) (w 0x178c14084bd05fe 0x114082857300d2 0x3b4c28d404f8076 0x2c082804f035a))) (q (q (w 0x2e01d804500d2 0x29d46118c43086d 0xe5401a403b8ae6 0x1161a287d6806b) (w 0x146a027c9b30f65 0xb72018cb890062 0x36bc034c6130542 0x2ac42e886110b2)) (q (w 0x2c425881910aa 0xb5c6f6406d8b12 0x1fe4404880d1b5e 0x440888150ffe) (w 0x246036858906e2 0x814082c3451a25 0x1b41b880910002 0x36bc0b1886280db)))) (q (q (q (w 0x212c055885d0ffa 0x1f5a048c0010016 0xa3c4ac8d131c12 0x440887ff0512) (w 0x4be0488371022f 0xa242b0814d0d6d 0x6b44088815101a 0x4bc1b886130e9a)) (q (w 0x1b6000806d0122 0x1e4a048c0010209 0x2da43da828701be 0x2443eb833f061e) (w 0x184c36d87ff102a 0x11342c841058002 0x1b209bcaa107b6 0x219c08d4143820a))) (q (q (w 0x8ec0e141458286 0xcf405e827b04fa 0x2c2440d82870676 0x1d404c809b0f32) (w 0x353c36d86bf028a 0x215442581430c26 0x218a04cc00b10b2 0x2c2460b833916ba)) (q (w 0x834431409b8f32 0x184c36d809b0346 0x4dc42d409b99e2 0x283c678809b1b2e) (w 0x2c42589d90132 0x50c1b8814300da 0x2b040fe8d128133 0x26e04c80950002))))) (q (q (q (q (w 0x26c09bc00b0c99 0x1d4077409b8132 0x1ffc407811b12e2 0x1afc0d6806d0002) (w 0xdc404c809b1a9e 0x1b600580990156 0x18cc02e841111e9 0x1c9c3a485210be2)) (q (w 0x1d6c3088675062a 0xc3436d874d0d7e 0x353c3c3833b067a 0x2661448ded0c26) (w 0x403680a90605 0x26c26388168137 0x162418180991022 0x20543ff87f91012))) (q (q (w 0x4005806d0a82 0x1afc19d86848133 0x2a61448d4f1bda 0x20243fc85411022) (w 0x264082880f047a 0x43ff800b00da 0x1de426f81c68133 0x2dc1a083090c82)) (q (w 0x9244038173102e 0x2054309876b0eee 0xc0c04c87f90ffe 0x250205bc00100da) (w 0x13741a08bdd0eee 0x37428d8817100e 0xc0c05b88110136 0x43ff881500da)))) (q (q (q (w 0x26e04c8197035a 0x1adc1a086330e21 0x20441448173102e 0x184c3a687ff102a) (w 0x404c809b101e 0x2dc0288030816f 0x404c81ad0136 0x7fc4ac403180da)) (q (w 0x1f7419f8ded10ba 0xc4005884b0242 0xc4326803106e2 0xd9401040318016) (w 0x1d437080b11246 0x3a2c4238ea5117a 0x1b3c0f787150cf6 0x1624018842513b2))) (q (q (w 0x5ba036c52b1c3a 0x248c1b280210916 0x7bc33d8e8b00ea 0x266018828f0d9e) (w 0x1f1204dc3f9027d 0xc2c1ed87b51b32 0x317471b85a10916 0x251c11983150b4e)) (q (w 0x1afc44f810b0152 0xcf438a87590e9a 0x27643098d4f0676 0x18c40058ded0512) (w 0x26c31d85410b12 0xdcc01380a50042 0xcfc6f640b78062 0xc454481fa81bb))))))))) (q (q (q (q (q (q (q (q (w 0x23544d140ef8a56 0x353c19489210f36 0x21cc3ff81058512 0x4fe018881d10d6) (w 0x4fc14780ef00da 0x96c018406d81de 0x268c6f6406d80da 0x9c02b80410d4e)) (q (w 0x106036803106e6 0x21ac40e81050061 0x1b409f40ef90e6 0x10603680410132) (w 0x19ec46a80f50845 0x544367840700b2 0x8440e886b0ffe 0xbda02cc0310952))) (q (q (w 0x271c725820f1892 0x42439182cb07fa 0x55c06c8059016e 0xdcc013863b0136) (w 0x16601880410972 0xdcc01383f90031 0x1c5405840198062 0x22f41da86e113b2)) (q (w 0x23b442388d31d4a 0x16409f828f03de 0x12a40108589084a 0x18402080190062) (w 0xc44b580410032 0xcbc3b28e0e8033 0x1060448083048e 0x37b41da875905aa)))) (q (q (q (w 0x26e440f80bd13b2 0x18c4005881d10d6 0xc401386a70032 0xfc202cc05706e6) (w 0x10e41f6812307a2 0xa242338075086e 0xdcc02b80270d4e 0x1640188019006a)) (q (w 0x390c3eb40358c76 0x1ffc5d4833f0b4e 0x37b401a8a0f0672 0x9c353801913b2) (w 0xd602b83730062 0x29b419d833d0035 0xa246f6823d00be 0x207c38181d70db2))) (q (q (w 0x15c36a86a70ee6 0x14a401880270016 0x3a9402f80b28037 0x17e16a815a80b3) (w 0xa2402f810110f1 0x18c44388873162a 0x184c3a686db0a82 0xc46a786bf0216)) (q (w 0xb04235865a80db 0x79c0f285fe8133 0x185c01380570132 0x2cf42a887fa8133) (w 0x196c41c84bf1392 0x185c6228099160a 0x147c33c82268163 0x2de6a786bf047a))))) (q (q (q (q (w 0x55c0918b0b086d 0x42c25983b500ea 0x1d3435f83390892 0x12e43098d4f1bda) (w 0xeda06cc0310512 0x22dc6e787ab11aa 0x424470872300ae 0xc41b9802710e6)) (q (w 0x234c05b40f58032 0x37b403b80b311be 0x6401886311b5e 0x1de07a80d9027e) (w 0x24ac2248eb30151 0x1afc144813f0216 0x184c6a786db0e9a 0x3d406c80770a82))) (q (q (w 0x23c203bc0190016 0x185c42f85290952 0x323406d80ce8167 0x2cc25480b10022) (w 0x6c1b940118132 0x16200dc01900ee 0x1afc08580ef1b5e 0x1dc008800b1a9e)) (q (w 0x6c01883730032 0x1dc008800b00aa 0x6e01883730032 0x166018896702cd) (w 0x7940f0809305ed 0x15c441805903ce 0xc425c8373004e 0x6c00c806c80b3)))) (q (q (q (w 0x23543d8401b80ee 0x239c4a18dcf1346 0xc475288bd1d66 0x1640f7801a80db) (w 0x64008806d00ee 0x1dc02c803106e6 0x4402a82890036 0xdcc018800b00ee)) (q (w 0x150401a401b8032 0x1fe4005828f0152 0x203c11e88111012 0xd600d87ff0032) (w 0x1d640e182af0be9 0x16b41f2813b089e 0x2a2c01089d914da 0x203425488230c4e))) (q (q (w 0x204414488090062 0x1ffc00c880f047a 0xd600d8035100e 0x20243fc85410151) (w 0x8f4408800b006a 0x6c3ff8019101e 0xd4008828e806b 0xdcc018801b0ffe)) (q (w 0x46018896b0032 0x662958b9d06c9 0x3a9446f80b70cb9 0xc4318884711a6) (w 0xd617883968037 0x149467a8ab10019 0x1d7c2b98bad006a 0x10dc03a8016801b)))))) (q (q (q (q (q (w 0x353c2f18c230502 0x3a4008405590d6 0x13dc3fd8b0680b3 0x1642948b05127a) (w 0xdcc013809918a6 0x1ad202cc0110062 0x29d41408c23121e 0x205a036c3410ae6)) (q (w 0x2bc14d403d807a 0x149475e843700ef 0x24ec53a800d1846 0x274475d857304d2) (w 0xf641e383c48127 0x5e2028c0510952 0x6601880110032 0xc400884a902f1))) (q (q (w 0x8e448087de8133 0x21e40a8879b11aa 0x2074435887110de 0x9c008809300a2) (w 0x2c600c803106e6 0x22d200dc01b11cd 0x39c6d18b6d0472 0x4404980510036)) (q (w 0x640188373004e 0x1dc28d40198162 0x17442928ebd086e 0x24ec53a800d1846) (w 0xdcc00c857304d2 0x275a006c0110062 0x15fc3cd8c4b0966 0xdcc498805502a2)))) (q (q (q (w 0xc404c886b103a 0x66008800d00b2 0x2db445a88af0139 0x2c6a78da30682) (w 0x26475d856f0032 0x44018837300b2 0x2a740024019801a 0x2a4c1078c45013e)) (q (w 0x10dc37b851b015e 0x12f424281fb0832 0x12e456a8a75134e 0x642b9875f04d2) (w 0xc41b98027001a 0x23543eb40058022 0x305c38a88350f26 0x1ddc4ec867d102e))) (q (q (w 0x353c40380510db6 0x3601380930c26 0x203a00cc3410aad 0x16404c88170dd6) (w 0x20243ff800b001a 0xc41b98011000a 0x205c11e806c801b 0x3449d8a95101e)) (q (w 0x4401880050ffe 0x1f72002c03112d6 0x212c42e812101ba 0x140058371001b) (w 0x25c40e587988023 0xcfc4908281050e 0x5fc005884b0fba 0xdc400880050062))))) (q (q (q (q (w 0x2c002864d000a 0x226c705883c800b 0x1cbc2b082bf1432 0x12ec34a40118f12) (w 0x36005800c8037 0x13bc6f689c30175 0x1ffc408828f0f12 0x9e0008815101a)) (q (w 0x1ffa018ca8703f5 0x62a028c0050bb2 0x14423380f70062 0x14ac46a8a1f193e) (w 0x184c36d878912ba 0x1f5a018c005004e 0x112428b833f0b2a 0x14402ac2891bda))) (q (q (w 0x257401883b70216 0xc600287891386 0x119c19c8763051d 0x235450f8c9f1692) (w 0xeda02cc051000a 0x42c028805900aa 0x9c3c489c312ba 0x1e4a013c031000a)) (q (w 0x327c23340318036 0x1560288005143e 0xedc03385171bd9 0x14402a88d51db6) (w 0x9e0138117000a 0xcfc3eb88d514b5 0x9c40188111bda 0xdc4002811700a2)))) (q (q (q (w 0x10044d14027801a 0x1eca02ac8d51bda 0x327c46a805503a6 0x14185821d04fa) (w 0x156144878912ba 0x35ec4e2839b0769 0x251c2d380551c6e 0xcfc19e823d062a)) (q (w 0x112405483390676 0x1440858ded16da 0x9c2a0800b0512 0x1e244ae89c30c62) (w 0x1409787870eb6 0x26ba013c00d06e2 0x204465883b711aa 0x9c1b880051a9e))) (q (q (w 0x13a006c00d025e 0x1c1a013cbc1011e 0x2ad2027c4b91106 0x1e643ee8d97067e) (w 0x2c4258121109e 0x16cc34d4051800a 0xc3c5c584e50382 0xb0c18683090696)) (q (w 0xa240c688170682 0x184c21f874d0eee 0x1fe43ff800d102a 0x1400088031012) (w 0x144018d23014e 0x3405583710002 0x2ac0008ee10016 0x344b5800b001a))))))) (q (q (q (q (q (q (w 0x612006c00d026e 0xc202ac0d7019a 0x1ffc19f8921050e 0x2443eb8d130002) (w 0xd1435740318002 0x468980310002 0x2018c4bd0003 0x235412e40598952)) (q (w 0x23c0138bc108ce 0x1e72013c6cf0cf6 0x2234355815111aa 0x19ec2cc80271042) (w 0x8400080050d9e 0x32013c03100b2 0x9040ac4031952a 0x7ea036ca050452))) (q (q (w 0x208c036407795a2 0xc1c4038077101e 0x6c3eb87b5106a 0x305c141879311aa) (w 0xc440b834116da 0x200c40487ff0a56 0x1b6c0108d77101a 0x353c33e86130eee)) (q (w 0x1644ec8a0f0e2a 0x1b60138001000a 0x9c41838bd70a9d 0x1ed41418285047a) (w 0x205c00d8b6d0032 0x1cbc0368a95085e 0x1640108d770f12 0x1ffc3fc8809101a)))) (q (q (q (w 0x34002800b004e 0x2c03140198002 0x34018803c80b3 0x9c3ff80010032) (w 0x8aa000c00112d6 0xdc402c40198612 0x150c52240278002 0xaec01040318002)) (q (w 0x24fc33480c10192 0x93c110830910ce 0x1b3c49087210e1e 0xc442985490272) (w 0x216409087dd067e 0x212c42a884f10c2 0x9c00080050016 0x1972010c00106e2))) (q (q (w 0x25c09087dd0272 0x1f7419f803110a6 0x9c005884b0242 0x193400083710042) (w 0x2482010c0010016 0x2ac0278799050e 0x40bf87dd067e 0xc6005884b0042)) (q (w 0x9c01c858d10c5 0x40bf87dd1096 0xc4429800d0042 0x1374389400d8016) (w 0xf7c0288d970e0e 0x214c09c800d10b6 0x5fc3ee833f0062 0x2c42580ab109e))))) (q (q (q (q (w 0xdc40108001000a 0x1618980018002 0x23ac46e877b11e5 0x361ab80008017) (w 0x2010c2450001 0x54c00040278ea6 0xe60a780008063 0x201ec3370001)) (q (w 0x14121404f86ba 0x16600282b080a3 0x2036c36d0001 0xcc4000407786de) (w 0x24e19980008123 0x204bc3250001 0x29640004099864e 0x27e47f8000813b))) (q (q (w 0x2053cbaf0001 0x145af40a99762 0x2de6a580008163 0x374a05dc1650001) (w 0x29dc00040cd800a 0x35e002887c819f 0x206ccd2f0001 0x2d3400040db95b2)) (q (w 0x39e002832e81bb 0x2074c0051099 0x103c00040ef86b6 0x6164800081eb) (w 0x44207bc0050229 0x140204101800a 0x3d427d87ac800b 0x28bc2fa4041809e)))) (q (q (q (w 0x30607c80c10186 0x17ba07ac4651701 0x41651788631aca 0x218a084cf1511b9) (w 0x2272088c8590ef6 0x1b3c370871b1e22 0x1ccc10f411590a2 0x7c208bc25501e2)) (q (w 0x10e2018c0310072 0xe628f8647181a 0x1f74431835116d1 0x1c43c9412f8242) (w 0x4c609881a4826f 0x1e140cf8b85113a 0x4e6367867b10a2 0x1f744318a7d109d))) (q (q (w 0x4ee429812110b6 0x44642d811110b9 0x1a5a09fc65f025d 0x5437041438952) (w 0x516367867b033e 0x205446e80330f5d 0x239c66c8e828067 0x21620a7c86311be)) (q (w 0x11246d4830100d2 0x1d341448edf0216 0x1a63c4895d0c26 0x32642c4863b0466) (w 0x370c20f8dc082a7 0xa2413d892900ea 0x1e244ae80210466 0x32640a980ab035a)))))) (q (q (q (q (q (w 0x18a4131862a82a7 0xf0a04cc1530132 0x25744b08ec10c4a 0x26450f878914da) (w 0x24a410a40998466 0x54e1448edf04f6 0x2ac0a98a851129 0x9843c4808112ba)) (q (w 0x13841b041558a56 0x20c30386f5048e 0x36a44e9867503d6 0xd3c1a6844904f6) (w 0x42c03482891dbe 0x2574309874d05ba 0x2042128c990f12 0x33940da41578786))) (q (q (w 0xa2476f892913a6 0x2ac0cb878912ba 0x8640aa81571932 0x8cc2c480211062) (w 0x2c18081108043 0x8cc010800b851a 0x3dc0cf40218132 0x1a60348c988133)) (q (w 0x1e1207bc5890c76 0x9dc0fb40998132 0x8b414483b505aa 0x12fc05e82191932) (w 0xf400080d9053e 0x3dc0ed82dd0672 0x1e241e1875912ba 0x3de010852b13b2)))) (q (q (q (w 0x7ac0aac22500b9 0x18a40abc24d0b4e 0x20c05e814b0c56 0x11241da80010112) (w 0xa24085833905aa 0x2574309874d05ba 0x3dc1e18c990f12 0x33ca07bc1730042)) (q (w 0xa24224859d02ae 0x16a40aa810c82af 0x55c146800b029e 0x404480bd048e) (w 0xce416a84490572 0x1cbc16e82890216 0x353c1e1874d12ba 0x8429586130f12))) (q (q (w 0xf20aacc9901ee 0x182c210800100aa 0x14ac0d984b50b3a 0x44c0194055835a) (w 0x25bc6a180751b76 0xc0446e4033835a 0x16a414480330227 0x2262019c6130e9a)) (q (w 0xcc0898abb0022 0x15425a828d029e 0x2ac64c83c30366 0x1e243978155032e) (w 0x5a2008c02101ee 0xce14480219252 0x15600080bd039d 0xcc07bc23304ee))))) (q (q (q (q (w 0xb5419c82ff05fa 0xae404481511bda 0x1e244ae810b1a9e 0x184c3a682890892) (w 0x15145c180048067 0x184c3a6805d0a7e 0x1e244ae8edf0512 0x70c07d841c829f)) (q (w 0x3b7c0a7825903d6 0x37b416a878912ba 0x11246a782b90106 0x3dc309874d0512) (w 0x214c64388510432 0x2a244fe80d906ca 0x2240198859109e 0x14ac19582b900ea))) (q (q (w 0x353c31d80110c62 0x1d64367870f0cf6 0x1e244ae810b13b2 0x11246f682d50672) (w 0xce309874d0512 0x9440a7cce10199 0x82449482fd02ab 0x1624019880d0ffa)) (q (w 0xb543c4895d0216 0x1d3414484491bda 0x8cc01040338c26 0x1e244ae810b02a2) (w 0xbfc3a682890892 0x8240f440218c26 0x52c0e7873503d6 0xbf40108001017a)))) (q (q (q (w 0xb5419c80110c62 0xae404180891bda 0x1e244ae810b1a9e 0x184c3a682890892) (w 0x8cc06281488043 0x106c00086e110a6 0x216c00280bd0182 0x18c415c8021145e)) (q (w 0x1d646a7863b0022 0x1e244ae810b13b2 0x11246f682d50672 0xcc309874d0512) (w 0x8cc24f8054800b 0x824494896f05fa 0x1440687fd101e 0xce416a84490066))) (q (q (w 0x25746f682890216 0x1630987890e9a 0x861298ce101d1 0x3214019c1cf1241) (w 0x40c20e841b05f2 0xd9472588510432 0x2a244fe80d9116e 0x26403a8cb10112)) (q (w 0x1b3c3c4867b12ba 0x231c41d80110a56 0x258446c885d1022 0x5c202ac589000a) (w 0x1d644ae872f0312 0x14c47089d90f12 0x231c42e88d900aa 0x18c431d80051076)))))))) (q (q (q (q (w 0x6c40f540058022 0x1b841a780559166 0x54c17488df04c2 0xbf46f68a6d1252) (w 0x11241da808905f2 0x42c309874d0512 0x3dc06cc78912ba 0xce417c83b50112)) (q (w 0x37b408582fd0892 0x184c3a6852b0512 0x4ba074c78912ba 0x1b6c07480f78512) (w 0x1aa402840e98c26 0xd343378047025f 0xbf476f827d069e 0x205c10482891bda))) (q (q (w 0x1fe4404880d0ffa 0x16243c4895d01d2 0x235c02f88de81d3 0x8cc05e80008293) (w 0x8244948153839e 0xce417c80890292 0x42c17e84490572 0x1d346a782891bda)) (q (w 0x55e3c4895d0c26 0x8a403a856d0c7d 0x216c1da8a7104ee 0x21644318a2f0222) (w 0x283c0ab881910aa 0x10d4401415793b2 0x109c13e83db02b3 0x8a41448a71073a)))) (q (q (q (w 0x203c40b82091046 0x25740ab880d0ffa 0x3a44ec8789141e 0xd3c06640e98c62) (w 0x91c3588c851242 0x2c741ed86870266 0x20c1308923116e 0x26403a8cb10112)) (q (w 0x204441d88ed0b12 0x55e3c4895d118e 0x14c47081890119 0x1cbc17c8157011b) (w 0x1b3c3c4867b12ba 0x231c42e88d912c2 0x14ac00280e91076 0x444b580110c62))) (q (q (w 0x27fc14c8830800b 0x14295801181b6 0x56e1808da881d3 0xf6c153843b1041) (w 0xd4c386839d0a66 0x23c4f4851f0452 0x4320aecaf100ea 0x3fc14283530a66)) (q (w 0x1e144b780990182 0xbe43ad86cf0cf6 0x5c20b1c1db0f0e 0xc0412888cf0212) (w 0x76c0b182731242 0x1e2439785d502ba 0x44c0aec7870eb6 0xadc63b02b6)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,1805962143481282566),(2,72544035498905755708506227),(4,98967590600839),(5,623996742056138889707431813162),(6,16980091061),(7,131956093378672),(8,1139543212648317108),(9,1139543212648259791),(11,15975330754185635553294),(12,4575337525763365019682),(13,86871687438366),(15,1085481319917690911),(16,269902968788015713165857013770),(17,1135044006033735710),(18,47834259308566),(19,98415552807026),(20,1040455773166624950),(21,1058472920454586482),(22,9335169526511544115314),(23,122113314147677672334180384),(24,99516339675270),(25,50180385210601212040586716766766514182),(26,9335174030111171854543),(27,344406966280489292627176340900462405435506),(28,7261726632733512483762764874866791),(29,623997044324487282063578677415),(30,103366039781530),(31,2535600812170365878114905330147334),(32,1139531116073803933),(33,3724368742833768260376478351312103170503753742),(34,86871686496284),(39,16980091037),(40,1342130966025822218),(41,8855491124144945102947),(42,313096001099201908641827875508563434758150),(43,14698537099),(44,1378131176279400466),(45,9150287688078612226075),(46,202317723697256),(47,7464236255425580095622086169853986),(48,129208120197234),(49,12214755382),(50,139104395567159),(51,43432857034778),(52,614090803521047491315857965088),(53,61964384938171274156474513),(54,183),(55,139103993389170),(56,16979796113),(57,9335173995468434366486),(59,159),(60,126450682527768),(63,68722698330144),(64,9150666050928169631776),(66,8523328107241296805904),(67,1751943688038268943),(69,8892389116447519326322),(70,267914992636017768424495537763701549064878216756641826),(72,1466523),(73,1400987),(74,1761313),(75,1548467),(76,708133742805734300772947189774),(77,9335110974217756729478),(78,139103993290957),(79,120410080436338),(80,14698135585),(81,26297162157928485549760538),(82,1121525515335426255),(83,139103993299117),(84,139104932823221),(85,12214255649),(86,1346594981489491974),(88,20535730199),(89,76473745650166571523063922),(91,139104932954293),(92,916177787546131378791088799762),(93,129207314825355),(96,916146359717950851494646571027),(101,76473413347497382798090256),(102,11143175551486863441958),(103,120960977100914),(104,6288116491816483679071803713773590),(105,5111783787106199810167836115632335),(106,5131991912145547659635698408038515),(107,65889777709046191922167814),(108,2810220605137840506753078704188082482120491039),(109,132506923581613),(110,124259243548786),(111,132505043935377),(112,886441239347352598115571785766),(113,37783101313562658608529440),(115,16322417255883433553510406),(116,626468692756626806568196980851),(119,1139547610426089586),(120,193140409412957761349448032266),(122,9298276030116714438770),(123,11807051214343352270880),(128,130870426294833414276374550),(130,7505115550092952816780514607906870),(131,19109822904840388575423500195379535894),(132,9150639029324633497699),(133,20268843043),(134,32342455257716895141478406),(135,109407246106646),(136,623994323983120690773282439210),(137,136354877718583),(138,539806541374907979988367302682),(139,32702437332454480851705722888155690388986840408074),(140,276878198151856822903196080689049770859957377495744518),(141,13892845710),(142,1085496717980836020),(144,12215099446),(145,14228750536),(147,7383693401798483610300884095459404),(151,1751958532116537354),(152,819705163584626715),(153,1787947744971800582),(154,138555109113911),(155,1139497577411231760),(156,8043744286515327655950),(157,856730678146176996344949293087),(159,1135007165279764512),(160,5132066196407619976145780923236467),(161,1121496373377826839),(162,17594266632199),(163,139104932946101),(164,61149599552751706422435309837927972898),(165,1823976541990764550),(166,139098959626273),(167,6125550173816197136596717717995554),(168,450378656582459409),(169,1851395308294185065628113977463991046020379852918137044998),(170,50180507023905007173686413099050254370),(171,3189349607897342214611767583658081949598400544),(172,7453376405371531542543),(173,42041866001037499677170777771968036895),(174,2765620475704093335794492169065336953926582303),(175,1058472370967797874),(176,1288047087694594065),(177,318542514434560523338573462231230783414286),(180,1139537156407230480),(181,1841990940500246534),(182,2434166482744992814041768730624034),(184,4126125166683064173642484422404038145540980770),(189,3579439764158967585178246059538173872339894287),(192,14430077081),(193,270233571908861969),(195,1751918947952836614),(196,1360145918250639405),(199,118211594018951),(201,1761484),(203,704545),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(216,14942272545964605792262),(218,63228026216470),(225,31133529438102815655477258),(231,50180385232885341968700090921890496518),(241,94018043199622),(243,124804368777350),(244,111234457600773039487164461),(245,14905419600110310195234),(246,92918531571846),(248,99515601338502),(253,2040012),(254,1671321),(258,10604478497),(276,517972787932479526),(280,128103306305670),(291,1823976542863245327),(298,14351814606019314769930),(301,139104932946034),(304,9298240006267967594703),(306,1117001568769474638),(307,1139539364089143503),(326,136355146809450),(339,2515303549404408924402198767779874),(348,130869909538289826031460366),(355,391843406298734606),(366,1117024661197520928),(367,62565896143685233074757654),(368,5132063720829772909830683879923826),(377,1058466322848481437),(385,1058472916629209118),(404,15975330746489054158865),(405,819698566112215071),(410,136350045495326),(418,1286297),(425,517972787999858726),(431,6490997545790706143305672766193696),(434,16711868620),(435,76171477306278366437564558),(436,136905372336297),(437,1121528263039909912),(451,29922832695026112912244742),(460,1139547609620996210),(473,76170997573824014122450968),(474,4169414539314941124622),(481,136351656951838),(483,126458200121478),(490,1139547608681250930),(494,1121520566727778418),(499,12175256455500821782538),(500,2028377149487147582856308617043978),(509,11437499269896189689875),(525,409845160357314579),(526,122414291183437625738649622),(548,202317723639856),(562,120410953375858),(569,8043748803866770071667),(570,1693419988130259017),(575,50033080918045),(579,1017933926738837618),(581,16711778457),(585,188022327492630),(586,157785757630486),(587,1540278906820018198),(591,517972787932028935),(615,96723363439837994205577246),(625,819734300642770975),(643,16979828881),(646,119852807495711),(648,8671010166567827783815),(656,194620672491619),(657,194621209395299),(658,15705333875),(659,129208120270962),(660,15705358563),(661,15436898419),(662,10551929453568162258970),(686,113254932422687),(691,247603725516224686323537100806),(692,157783609909262),(705,86871082917903),(714,4169414564054086975519),(735,132506923385005),(742,76473450479741743759220851),(747,85214298890254),(761,63779392602162),(765,100066162319390),(772,886458763679773548575596142614),(777,413),(779,139104933027954),(780,16980304032),(785,1504245711217672223),(787,517973337956999210),(788,9335169523759611019379),(795,72544072504965201241653360),(796,157232243326993),(799,927841589400092687),(800,1711436585663037500),(801,1058456975187476648),(803,9298244509318241706126),(812,463918595677175822),(816,3357699275819103510550),(818,1441220607818858525),(819,1121514515318685720),(823,14315123789751604543522),(825,58830448975883),(827,3449143),(829,3514655),(831,127248593081348227099713558),(835,409868250168680467),(836,1549697656571709014030),(839,1080977172481572918),(843,963870386419859479),(849,3187043),(852,3186987),(858,270242368740130830),(863,3547439),(864,3186995),(868,3547447),(869,20267163662),(871,428),(875,32987429388305),(880,17594266632214),(881,3547457),(883,2028471242300489109506482273075206),(884,3318099),(893,3514703),(897,1035908187906162790),(900,86871887847454),(902,58830449360938),(903,3514711),(906,3416411),(908,522480784801194034),(909,3514715),(918,136351656935452),(919,3481959),(924,120410953343179),(925,136905372786737),(927,3481963),(935,136901412724822),(936,9335174029561348718773),(941,3449203),(943,1121528813870309583),(951,3449191),(956,563016481593065532),(961,16174678125),(962,17594266599438),(963,420),(964,424),(966,1040445325591035990),(1008,1017933926604423282),(1021,1053963823470993606),(1037,819735405792378934),(1041,8633787858466026315806),(1046,16711418013),(1060,76170812840636257952587798),(1064,14362787926),(1089,14832853192),(1103,1666451723256750181),(1104,124259109585010),(1105,113813010628679),(1126,14832754830),(1130,16711393425),(1133,131955220398129),(1152,68722698223645),(1154,2941215),(1159,13893189647),(1162,1121528812595151024),(1165,127008023109834),(1168,4026925088),(1169,129206509478030),(1170,3547423),(1171,118211392708743),(1172,1360143716006101034),(1175,136905372278929),(1177,13892698183),(1181,136905372819687),(1192,1540278906819895327),(1198,3481903),(1199,270242368471695374),(1200,1080990366620844071),(1202,9298240006262598221958),(1205,16711401505),(1207,56628540211214),(1209,767614100285683726121861111835),(1213,14698094737),(1221,127008023109774),(1222,1085496718316396658),(1227,129208120172751),(1229,63779392733266),(1232,8486484121853924925523),(1236,1135035759427665981),(1237,113261912719438),(1242,1771058585456223633422),(1245,1099002568590942322),(1247,129207314866290),(1253,1121528813870399670),(1255,16174678121),(1260,416),(1267,9335174030110165229682),(1268,136355146186807),(1271,16644243511),(1274,1612345298024710199),(1276,129207784136843),(1278,129207314800782),(1279,1139543212648317098),(1287,3416427),(1293,1058466323049865370),(1303,8634112154473641828406),(1313,120410617782426),(1314,16644489368),(1315,986402131606552718),(1317,233649442471950),(1334,3221569574),(1336,13356005721448725102666),(1337,986405980031524979),(1341,16174096433),(1344,1040449725517127830),(1348,1139539913509298381),(1351,3210048751038095417370),(1354,1139547611096924190),(1361,43432857034774),(1363,130304208887976),(1365,711652309847171095),(1367,13208413754460270772294),(1373,4243233078744013463607),(1376,1058472370632253645),(1386,136905372827879),(1391,113812742324363),(1400,56628540162062),(1410,1139547610090717298),(1414,9335137995815588044944),(1418,175929444237344),(1427,120960977616923),(1441,8892389103251701981326),(1454,76473708761182573486997692),(1456,916177787583101432530488442964),(1458,1085496717980950733),(1460,175925887369248),(1473,12618090908207934595091),(1474,10551929453568162258958),(1475,986406525491798130),(1476,1135039612953878729),(1484,132506923630797),(1486,1085496717980852429),(1489,1121523315976560841),(1493,108203325485551235583762470),(1500,127008023109647),(1502,129758144053347),(1514,13097638680886774136866),(1516,129206509478086),(1533,13651153627726985224245),(1537,1058472920723677391),(1545,13893156879),(1560,113812742193227),(1561,139104396075184),(1562,75264524660099074420359198),(1575,8855491084563197567006),(1597,1747451634491203618),(1601,136355548889143),(1602,1819509228529131554),(1603,819754099772031030),(1612,136355549462640),(1615,113260302041103),(1623,9150666051479267508390),(1624,1080977170870697999),(1635,1040455772025569414),(1641,1040455773166624934),(1642,8523413693780991590534),(1643,1058470171944542378),(1645,8855473096552094556231),(1657,9298240006267967209642),(1667,129207784546474),(1668,1116991675178483832),(1673,136350046289950),(1677,136351656837136),(1678,129207314800775),(1680,810742502202261534),(1690,196819494387753),(1695,1080950781652107279),(1703,432),(1705,8855419025868774957083),(1706,16175046832),(1708,15053083657681976754216),(1714,9150404784419448447030),(1723,8486430102296889712670),(1730,1053941280395296874),(1732,1035941176207327271),(1736,86871082541087),(1746,1035926881885814886),(1748,1117019163639873575),(1755,1135033560404377661),(1756,2914801757321091604502),(1763,1067448230181216398),(1773,127007485730951),(1782,7583793184),(1784,1085497266461548686),(1788,1085496717511073962),(1807,1612416773058781222),(1808,891425031574052344718489354278),(1809,136353267761230),(1812,1116991675178483767),(1819,4125806661722910743014263376384913609589063714),(1848,139104396075057),(1854,1010267275345448851108805279782),(1855,487304290122605574901487157182466651111458),(1857,13208386729564038815799),(1868,9298240005716868702286),(1876,72846414748459278966317232),(1903,166033839439910),(1928,12765664862997775466522),(1929,1139543207480066078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x18a419c80191241 0x189c38685a7081a 0x9c400b40198c76 0x29ec2a5416584ee) (w 0x28bc6a7885502ca 0x59e42c87890e5e 0xcac15c8c13109d 0x5942a7839d02ce)) (q (w 0x28bc430885b0032 0x56c40c885510b2 0xf0c3c4872f1a9e 0xcaa00cc00501d2) (w 0x24bc6c240e99ce2 0x1e0c313415b8f52 0x24a403e828102b6 0x14cc0b8416795e2))) (q (q (w 0x56c28f8e830312 0x59c0ed816300fa 0x257431885d50412 0x1e1c3ad87890e5e) (w 0x59e3a787ca82b7 0xca40b7c92f0f4d 0x56c41988bf1b4a 0x18c6a7863b00ca)) (q (w 0x18c40088f1302b7 0x46002852b0032 0x1b3c33d86cb0131 0x388a00cc78912ba) (w 0x321403f4099811e 0x1a1c2a78247070e 0x10dc21c83db073a 0xbe410c89fd1176)))) (q (q (q (w 0x233c4218d091132 0x22404780830602 0x82409a801900ea 0x14ac06d85890022) (w 0x44c3c4872f000a 0x286c711407f8786 0x6c402688530c46 0x206410581c30a8e)) (q (w 0x12c028417190aa 0x11140b8817384fe 0x1b0402c85f30be2 0xa0c6428c7b0d52) (w 0x1e140cf8017017e 0x353c42a88190b12 0x257436786fb0cf6 0x5e3c3875b0f12))) (q (q (w 0x214c21b83db0d0d 0x18fc01f805993fa 0xc2400b80750112 0x1ff443188611aca) (w 0x1fc40c885510b2 0x1cbc070407f8022 0x5ac73e40e18f12 0x30407f8223047e)) (q (w 0x1d6c3c2896f15e2 0x1cbc104854b0f0e 0x23c13241718f12 0x27d40b8839d00ea) (w 0xc04421810911ca 0x4263c4872f0baa 0x1242b341758226 0x189c386849f0b5e))))) (q (q (q (q (w 0x5d419a404995e2 0x190420986e682eb 0x32407382d10ef2 0x82c00e82288193) (w 0x1e140cf86730192 0x17c43bb86cf0cf6 0x1dac23a87870eb6 0xd9c31f40c98c26)) (q (w 0x359442d80c900ea 0x4144318a2f10c2 0x206442a88590ffa 0x1fc3c3875b02ea) (w 0x214203fc011000a 0x5de08180e786ca 0x1e1c33b820905da 0x152c1128e2082f3))) (q (q (w 0x39a0bfc20902fb 0x31ec0194025804a 0x1cd40bf853105fa 0x18c42ea8247030e) (w 0x644ae80830112 0x5e415182ad0b12 0x77410487890e5e 0x3cc0b3403382f2)) (q (w 0x1b3c33d8785170a 0x5be03e816e82cf 0x36c0198da502ce 0x14ac002807f023a) (w 0x25bc1408c348067 0xce40a94185901a 0xbe41438b6914da 0x1e244ae86130db6)))) (q (q (q (w 0x20243fc892f0f26 0x1ec3c941538432 0x8240c2892f02a6 0x36c019880d1a42) (w 0xce002807f0a56 0x1b2c00c851f02e1 0x38203dc78912ba 0x1220a9c0750412)) (q (w 0x3141678d35021a 0xf2c08b86e105da 0x208428f8e830452 0x54c449889b111a) (w 0x1ec044808f0106 0x1cbc31885d50412 0x1263c386770f12 0x494118411782ce))) (q (q (w 0x371c00080b5000e 0x17841368aa704de 0x1e9c6d282970c8e 0x23c03e816f1122) (w 0x1e024811700ea 0x2bc4111823702d9 0x38440640b592de 0x10a440140e180ea)) (q (w 0xf2c5fd80b501c2 0x208c1048e8313ea 0x2024406880f102e 0x1cbc3ad80070ff2) (w 0x175401987890f0e 0x1403f86310022 0x5444978798800f 0x215440c80db190e)))))) (q (q (q (q (q (w 0x2c42f840338ffa 0x215412681c30c1a 0xc36187870eb6 0xae2058c8190416) (w 0x206464383690502 0x5ac6ac411790aa 0x9f400e83cb0446 0x45a092c22906a6)) (q (w 0x30433981250162 0x18c42ea8785033e 0x19ec6a788631032 0x1d6c3c4895d0d9e) (w 0x216c51788590f0e 0x1d401c863e8163 0xcc42d80b10073 0x21643fe87890e5e))) (q (q (w 0x14ac008807f000e 0xdec4b74007800a 0x23c00f855c8023 0x7e0558a450022) (w 0x941ce84390ab9 0x91c39a817f0bda 0x4740088075011e 0x774156801f0c62)) (q (w 0x1e1c397867705da 0x40c2ea82090f12 0x14ac00381970156 0x6dc03c401f800a) (w 0x1c00f80258366 0x147c180817c803f 0xf1a019c5d513d2 0x24bc03284390012)))) (q (q (q (w 0x36442ae803302a6 0x1d404782470e6a 0xbb40ee82ad0022 0x2ac08180950412) (w 0x19dc3c4872f032e 0x1400f80250f0e 0x2a540114009800e 0x1c00481ad0786)) (q (w 0x9cc0344005800a 0x602003c63b0b12 0x29b41198a451a0e 0x64104852b000e) (w 0x233c0e740078b12 0xb7414480098216 0xc0417e82ed018a 0x214464c81030a5a))) (q (q (w 0x641048089000e 0x1b3c33d8005059a 0x1e1c33b878912ba 0x140a381130b12) (w 0x460fc8cf2800f 0x55a00fc52b01b1 0x2364367867b0412 0x1c0088233003e)) (q (w 0x1e00282cd0a56 0x3b7a008c12f0cdd 0xa246f682fd02aa 0x20344088209003f) (w 0xb3400387f91012 0x16243c4895d000a 0xf2c078400780c6 0x3a0c114823f0067))))) (q (q (q (q (w 0xdd42128449020e 0x42c17e828d1dbe 0x1d4416e80811932 0x2574309874d001a) (w 0x1a610487890e5e 0x15942ca80f1020d 0xf2c299823f03b6 0x8a43c4872f1d06)) (q (w 0x2c64180798412 0x20c008400b851a 0x58c224825100f2 0x37b408582fd1dbe) (w 0x2574309874d0512 0x232008c2090f12 0x18c4008883b118e 0xb3410480690016))) (q (q (w 0x2e3c4872f12ba 0xce40a4875111b9 0x23641448ded0602 0x184c3a6800b1066) (w 0xbb406185f48017 0x25bc24f810d055a 0x3a0c2b282891dbe 0x204440788230412)) (q (w 0xb340058809101a 0x19dc3c4872f12ba 0x1c32005c7870eb6 0x2abc13b839d1862) (w 0x1d43c4872f1756 0xf6c451822880d3 0x218c0888a7102ca 0x18fc03488610ea2)))) (q (q (q (w 0x37b41da833900ea 0x1ff442e8a2f10b6 0x2c40c885510b2 0x1e246a7873f000e) (w 0x8245364007800a 0x1a652587888017 0x22440ce89fd00a9 0x80c1748075069e)) (q (w 0x2484195867b040e 0xb343678a6d00d2 0x203445f8833000a 0x6c405c405591be) (w 0x2e140cf80f905d6 0x1ba410382750f0a 0x1e1c3ad86cf0cf6 0x91c12a83fa80f3))) (q (q (w 0x19dc03c827f0106 0x14843c4878712ba 0x1546428c7b0d46 0x20cc2c48005059a) (w 0x1f2a02ac80d117e 0x8cc683848b05fe 0x2da02ac52b00aa 0x1c00280550b76)) (q (w 0x12c056805080ab 0x15602a81128097 0xa7c01e833916d1 0x2c1198d0702f2) (w 0xf630986db0a56 0x1e62f18e1f1825 0xe74156838713e9 0x14ac5ce8c1302f2))))))) (q (q (q (q (q (q (w 0x20c0448005059a 0x162400c8283050a 0x15401e87890e5e 0xab4068407f800e) (w 0x321463d824704aa 0xf403f8821111a 0x1e1c33b8005059a 0x15400c8083011e)) (q (w 0x233c0a7403d8b12 0x248418082fd069e 0x2574104800b03b6 0x1fe2c481350f12) (w 0x262040c0f907f5 0xe1c2a7839d1826 0x1fc14282830102 0x640448083007a))) (q (q (w 0x8242c48005059a 0x1e1c33b87890e5e 0x122c3da403d80aa 0x8cc03fc2ff1a0e) (w 0xbfc3da408d8016 0x1fe295807e812b 0x3f4076866710a1 0x200c04382ad05da)) (q (w 0x8cc57880751686 0x2341408c7b00fe 0x1c00282cd0a56 0x1543c386770412) (w 0xf0c01e88090ff2 0xa04005403d807a 0xf44ff8c330466 0xf6003852b00aa)))) (q (q (q (w 0xbca02ac6b30199 0x214203fc9150722 0x1fc42783650cb2 0x13442987dd16ca) (w 0x82c0e181b1025a 0x216442a88190a56 0x1e140cf80bf02e6 0x2574367867b0b12)) (q (w 0x9d403c407f8f12 0xa0c354807f0c7e 0x4fc1408c8518f6 0x20640038005059a) (w 0x1e2439787fd10aa 0x91a03cc03d10b2 0x321403a863f00b2 0x1e46b2813f002e))) (q (q (w 0x206400282cd10c6 0xf442c87fd10aa 0x1d46f8863e802f 0x2dc140827b16ba) (w 0x27fc2dd8c330466 0x1e244ae8017001a 0x1c002852b007a 0x8fc10183e8801b)) (q (w 0x1a413e8785046e 0x39a00bc78912ba 0x394123806b1706 0xce41a787cb03d6) (w 0x248417f82fd0fda 0x1e9c21c839d1202 0x1d4047807d1122 0x1b3c38782cd002e))))) (q (q (q (q (w 0xf646f88bf1066 0x16613a8081048d 0x5d401e8c8502ce 0x19dc0038005059a) (w 0x203445f88330f0e 0x2a201ec00d11ae 0x2244089806b919a 0xb3400b8075011e)) (q (w 0x44a00bc8bf1066 0x5c642805902ce 0x22fc40688d7007a 0x19dc00282cd1066) (w 0x2da200bc00d0f0e 0x5fc28f805104a2 0x4cc0b586b10e6e 0x8242ea80810112))) (q (q (w 0xf602381db0c62 0x2144023c2ff0ccd 0x203c11480e11aee 0x1b6c005896f007a) (w 0x19dc3c4872f0c26 0x5d400b82090f0e 0x152a02cc007001a 0xa141418387139e)) (q (w 0x20403d80890106 0x1e2439785d5059a 0xa0410487870cee 0xa141418e7e80f3) (w 0x1e43fc88091046 0xb340ba863100b2 0x1cbc00385d5000a 0x5c104800d0f12)))) (q (q (q (w 0xf601e8a9480b3 0xf403cc15d0785 0x184c36d800b12de 0x1e1c33b87890e5e) (w 0x2a201ec63b0412 0xf403c82811aaa 0x5c10480590c76 0x5e0068007000a)) (q (w 0x8fc11b80c10385 0x2574034827d0f0a 0xf63c3875b0f12 0x216c3c4872f0071) (w 0x49414181c28073 0x20642ea82cd0c62 0x3594064405990aa 0x19cc02c8861020a))) (q (q (w 0x1e140cf803d0182 0x19ec16688630072 0x1d6c3c4895d0d9e 0x216442a88190f0e) (w 0xe642d8a2f0ffa 0xe742c981650451 0x18fc21b843907b6 0x353c166803d00ea)) (q (w 0x216442a87890e7e 0xf642d8a2f0ffa 0x52c0e1801d0a9d 0x1e140cf80c10ce6) (w 0x1e2439786cf0cf6 0x153a00ec7870eb6 0x7413a8273054e 0x18ec01e8283190a)))))) (q (q (q (q (q (w 0x1ff4517885b0072 0x5c40c885510b2 0x1c00687890e5e 0x1432002c005059a) (w 0x15741ed89fd1e22 0x654047871b0b4a 0x25bc367823300ea 0x65c29580250016)) (q (w 0xf0c0d68022800f 0x1e00280ab000e 0x1d4047811b0ab9 0x360d6802512de) (w 0x8a403a89331005 0x203c104896f1576 0x1c0cb800d101a 0x12003c0050156))) (q (q (w 0x6b40a6800706f6 0x1e2eb8005800a 0xba006c9a10145 0x1fb46db824702f6) (w 0x249c3818031017a 0x22cc1ce800d10a2 0x1f43d389fd0872 0x1624166800700ea)) (q (w 0x20cc29589f90baa 0x19c44888df117e 0x44a003c0050252 0x1c6d285d702de) (w 0x1e002852b01b6 0x1e543d1803f0f5d 0x37c3e9400d80fa 0x27d40ef8531007e)))) (q (q (q (w 0x4d40068439073a 0x1d40a28b9d02ee 0x1e2439785890032 0x5e37080f901e6) (w 0x208401f84b11131 0x5c44d888d0f82 0x40c07980f910a2 0x1c00c86e1028a)) (q (w 0x1624002812900ce 0x64c42840078a56 0x335c1ed88071e22 0x2e7400281290b4a) (w 0x1d45a140178a56 0x8cc0058af10502 0xf0a005c80d002e 0xf6c32c885106ca))) (q (q (w 0x2bc41198d070b4a 0x1c6c00588030a56 0x5e003880d0d9e 0x2aaa00cc609092d) (w 0x20346bb80190036 0x341c1b240199006 0x21441e1852b0126 0x200c00b85830032)) (q (w 0x1c6c39786770016 0x1b3c3c487870e1e 0x452003c005000e 0x27f421b83db0326) (w 0x19ec5ce819f00ea 0x1ff403386cf109e 0x14094852b000e 0xbf41a68020800f))))) (q (q (q (q (w 0x23646f680e301b2 0x162441988bf11be 0x5e49183648017 0x91c1a7828900a9) (w 0x4d408582dd1932 0x1e244ae8589002e 0x67c03a86e101f2 0x1b3c33d852d10a2)) (q (w 0x73a00bc2090252 0xbe458a828905fa 0x5c658888d1042 0x3e4041800b0412) (w 0x19c3708145033e 0x19ec00281290a56 0x257430986db0d9e 0x53a005c0070f12))) (q (q (w 0x2c5414482fd069e 0x205c408820905f2 0x2c3fc8809101a 0x257430986db0b12) (w 0x2172005c0070f12 0x184c36d800b01ee 0x24c4ff4007800e 0xba40e7400b8a56)) (q (w 0xa2400bc2fd05f2 0x20cc45f88d9162a 0x14ac54483648033 0xa2417e8008803b) (w 0x326416e82f90602 0x51400c8209003a 0x1e244ae86130db6 0x1b84081885101f2)))) (q (q (q (w 0x1409480070016 0x2c5412880508013 0x208412386b31dbe 0x20c0048d891962) (w 0x1b6c4ae80f9033e 0x184c3c486e10cf6 0x4a4033800b0d9e 0x260038589000a)) (q (w 0x2044005c3011e25 0x1e244ae82f9003e 0x7640487f90b12 0x863da8441026d) (w 0x2440682090039 0x3c2003c063000e 0x2674182290ac6 0x14c4fa80330a95))) (q (q (w 0x8243c4872f1076 0x3a0c0198228803b 0x1f2a011c8931042 0x224400c87a701be) (w 0x1e244ae86130db6 0x19ec0b0814500ce 0x4a437080f30d9e 0x6402481088033)) (q (w 0x1d6c09486e10182 0x9600280070f0e 0x9400e82f90021 0x67c06080830032) (w 0x1409480670dc2 0x1e1c3ad86cf0cf6 0x17ec05a4011800e 0x1d6c5fd88090ff2)))))))) (q (q (q (q (q (q (q (w 0x82411483cb0f0e 0x663c4872f1d06 0x35dc42880470785 0x175400c80750872) (w 0x8a41ce88171046 0x664068209101e 0x25bc1ed842b02b1 0x64408828914e2)) (q (w 0x205c1048229073a 0x44406880f1046 0x4600387890e7e 0x56a00cc2a70451) (w 0x82431d815d00d6 0x8e1048022804b 0x7a004c2090011 0x42c00488c305f2))) (q (q (w 0x8240118025003a 0x3cc03a808302d2 0x1b840b08067033e 0x353c49286bf0252) (w 0x462004c7870ede 0x1d6c24f8301044a 0x8dc3c3876f1d06 0x6610482f90032)) (q (w 0x9f414483010169 0x353c35f82f90032 0x1e1c3b78e830796 0x203c41182090452) (w 0x2440687f91012 0x1c00280110c76 0x5c6f6400580c6 0x262c446889511b6)))) (q (q (q (w 0x1b8429680f910a2 0x2494047808900ea 0x1e6a786bf0216 0xbf41448449039d) (w 0x1afc309874d1bda 0xbb416780099a9e 0x42c36480890102 0x1982008cd4f0d7e)) (q (w 0x103421d83e7073a 0x283c386858f07b6 0xbe41c3401793b2 0x1d409986f3002e) (w 0x66404780890106 0x124a00bc20304ee 0xb7c2d68017018e 0x1b3c387801104ee))) (q (q (w 0x6646a786bf0216 0x662838d528023 0x34fc64c8ba30282 0x14944c588510022) (w 0x46002800700ea 0x7639a81e903d5 0x222c00080410fc5 0x91c20e80bd0256)) (q (w 0xbe419c8751003a 0x388c1808ded05fa 0x1d34047888d112a 0x1afc08589250c26) (w 0x60cc81291a9e 0x22d4011c1b10039 0xbf45d1814105f2 0x230c14683011bda))))) (q (q (q (q (w 0x44c5801111c2 0x142a0810b000e 0x1d3404480750a4a 0x66a786bf0c26) (w 0x233c0868c8504f1 0x4617c830105fa 0x214400b825905bd 0x9d413b8cd31242)) (q (w 0x22412380110402 0x14944e58d4f0d7e 0x35445d40118332 0x346c02781cd19a6) (w 0x1cb4100830113de 0x4409e812b0102 0x353c364807d0252 0x1e32008c5251396))) (q (q (w 0x5e6a789250a5a 0x76c0ee81d912e5 0x1afc03a80170022 0x2641468d4f0d92) (w 0x149400280011396 0xbe44638c848003 0x9f411f814b0512 0x1e1407f80f904fe)) (q (w 0xba46a786bf0d96 0x230c1da40118f0a 0x1afc365801111c2 0xba413e40119a9e) (w 0xe1c1668e28804b 0x169c2c78591009a 0x9c42ac85770bc2 0xa0c14080650402)))) (q (q (q (w 0x49c5b0402f850a 0xe2c44687430e02 0xc1c385370712 0xbe411f810d04aa) (w 0xa0c142802f04fe 0x272c2ea863b004a 0x1e1c3ad85250022 0x3fc07c89d9141e)) (q (w 0x24940cf86bf0d96 0xe3c281031a9e 0x1f340a880710f51 0xa400140119186) (w 0x40c36588510022 0x353c3c286bf01e6 0x600280010a4a 0x440882ff0041))) (q (q (w 0x940da88068007 0xf0c1448ba30282 0xc4018029100a 0x1afc29280051022) (w 0xf0a001c0011a9e 0x1400180119396 0x12001c0010a4a 0x4600085250022)) (q (w 0x327c17f80710f69 0xbe00080030043 0x5417480fd0011 0x113c21c839d092e) (w 0x2e8c0a082f9100e 0xbc01488050786 0xc03a80111022 0x43fc86cf0e1e)))))) (q (q (q (q (q (w 0x60318525000a 0x94400f82e51c6d 0xbf417c86bf0eb6 0x353c6f6878700d2) (w 0x18ec2a082890602 0x440487f90b12 0xe0058811000a 0x144404d40098042)) (q (w 0x201417481b48023 0xbe435f898b003e 0x2400888071a9e 0x2c408800300ea) (w 0x42c487f91012 0x3a47114003800a 0x16ec56a80010006 0x32a004c0050002))) (q (q (w 0x1afc0128289050e 0x240018d4f0f0a 0x5616388508017 0x8600180990015) (w 0x1074245809d1115 0xbfc17c801d0f82 0x1d34492819905fa 0x184c6a780071bda)) (q (w 0x208444686310a82 0x840058cb1011e 0xc00280010012 0x91c22989508013) (w 0x1d340858449003a 0xbf417c870f0d7e 0x37b43678d4f0c26 0x6400b400b8512)))) (q (q (q (w 0x1d4008800b1a7e 0x2944288035002a 0x1400085410c62 0x92008c0090006) (w 0xa243c28d4f0d7e 0x42e68bb91932 0x440048003000a 0x7600180150033)) (q (w 0x3264005c3010015 0xc0028541003a 0x7600c88510022 0xc0445d835f00b5) (w 0x4c6a786e10dc6 0x644288103003a 0x400180090022 0xdaa000c063000a))) (q (q (w 0x1afc07980250512 0x2fea001cd4f0f0a 0x6c43928c850a42 0xb1c00188508013) (w 0xcac1448c828007 0x4e00180119c46 0xb941198bbd0be1 0x169c31e806904fa)) (q (w 0x1afc07182891bda 0x663c3875b1a9e 0x4c3fc88171022 0x4e00280010a82) (w 0x1e1435f873b0049 0x93c025401d9a9e 0x17d2010c27d04fe 0x8cc222827f05d6))))) (q (q (q (q (w 0x2d946fc8a430a3a 0x1e1c3ad8d4f0d7e 0xbc0c089ee805f 0x233c00488ba805f) (w 0x4a401781350602 0x1d6c0cf80250d96 0x1e1c07f867b0d7e 0x15043c286cf1a9e)) (q (w 0x1400e80150b12 0x122a004c0130002 0xbfc3da85731732 0x240028013003b) (w 0x17ca004c009066a 0x7c12382e5018e 0xbf417c863d03d6 0x38c6f686bf0b66))) (q (q (w 0x15046588d4f000e 0x24ec0478821111a 0x24000808f1136 0x2404c80050b12) (w 0x327c46a84ce8027 0x353c3718cb10786 0x74002402f8002 0xcd40048013005e)) (q (w 0xbe463d40098026 0x226c74c80e28027 0xc0478cb11042 0x2400080050a82) (w 0x43413f40038022 0x239446782f905d2 0x9414280ff01f2 0xc046a786bf0f0a)))) (q (q (q (w 0x272c04c85251396 0x2429280050006 0x204462780e28007 0x463fc80050a82) (w 0xc00088170012 0x964e58334803b 0x242928005003a 0xbac01040038006)) (q (w 0x2a0428e84450bea 0x67c08588510052 0x3ac07c810301fe 0x1e1433d86bf0eb6) (w 0x16243678d4f0f0e 0x149401480148013 0x262c00140098012 0x326200ac075000a))) (q (q (w 0x2c69f8d5311aa 0x1c4fe801510a2 0xc00480750a82 0x3c31b401d800a) (w 0x113c087400f80ae 0x3c6ed88b7198e 0x21440cc800b1a7e 0x742928029000e)) (q (w 0x1400185410012 0x60430387d28013 0x335428e8bd91336 0x2a0423983b3088a) (w 0x214460183b90ebe 0x1e1407580f30206 0x1400080030012 0x61c00989008017))))))) (q (q (q (q (q (q (w 0x113c41488bd01ae 0x227c4288b83092e 0x304c4fe8015073a 0x5c387875b0332) (w 0x400186cf0f0e 0x2240418075000a 0x37c4f7400b8016 0x2c9c547400f8f62)) (q (w 0x220c091839d08fa 0x1d45c48a730872 0xa442881030f0a 0x106c00640138a4a) (w 0x3c4f781d30f42 0x22403e80130236 0x244e5878500ea 0xa442881030002))) (q (q (w 0x14001800b0a4a 0x150448780188013 0x1400088170ff2 0x204400183f90012) (w 0xb9438c400b8012 0x2c541a6863d003e 0x353c35f86e301c6 0x265c402800b100e)) (q (w 0x1fe400185411022 0x1400088171012 0xf0a001c5890012 0x2400280031276) (w 0x2440b80110007 0xc29280250002 0x1f72000c0050012 0x353c37181210cca)))) (q (q (q (w 0x18a001c86310ba 0x22401f40018002 0x2fc1d28042800b 0x14d402e88c68013) (w 0x3ec20d400b8a66 0x26a446a87a8801b 0x18c46f6828900be 0x2007c6130e9a)) (q (w 0x25ec3d7400180da 0x28400040118fa6 0x40c33f87868027 0x25ac00981970156) (w 0x1c24009c06d0002 0x25ac68983450002 0x603b80010026 0x4037401384b6))) (q (q (w 0x5e5518e22802b 0x1ff200cc0010606 0x353a00ec7b505fe 0x50c551401f8202) (w 0x8600e89ab148a 0x6b4102882d1489 0x860368021004b 0x82014c47f0fb9)) (q (w 0x4c522402180ee 0x3bc1ea401380da 0x2912017c00106ca 0xf52017c02f00da) (w 0x26ec0594031812e 0x4c01785290c2e 0xbe0368a450002 0x101458680af1d51))))) (q (q (q (q (w 0x10e413386190e72 0x4c1dc891b15be 0x1fea019c02f0042 0x279c58283990932) (w 0x63c01340358002 0x15c2328487006e 0x14a406e803505c2 0x84000802f0066)) (q (w 0xc403940138026 0x4c34b885103f6 0x1b4522800100da 0xbe29382608027) (w 0x1f343e785a901c5 0xc617f87b70faa 0x1f741a886d70109 0xc409088631036))) (q (q (w 0x33c00e854100da 0x15c01784b91106 0x1b425486970026 0x403080010042) (w 0x217400788628067 0x42c00e86390062 0xcc6a786bf124a 0x4c03684a90d2e)) (q (w 0x12540d0400f8a82 0x191c2ad8075073a 0x1d7c42885730076 0x74000898d00da) (w 0x1b4007875f0d2e 0x2592007c0130042 0x41fc809f1a3a 0xce010801300ae)))) (q (q (q (w 0xd941dd8b87148d 0x15c0008487004e 0x400f8030806b 0xd434b801d0006) (w 0x8403680330a52 0x190a001c00f0026 0x27c68e81f103da 0x402b83f90b7e)) (q (w 0xf7401a80d2803b 0x4001801d0a52 0xe00780130042 0xbfc000801f0f95) (w 0x4e0368697012a 0x1ff442981310dc1 0xc25486970026 0x1b4522806d001e))) (q (q (w 0xe03b806d004a 0x353c55181011121 0x400f400f8002 0xac05d80268027) (w 0x42938465090e 0x1f8404888a0803b 0x2d940458122803f 0x7e0008527003e)) (q (w 0x23645c2890513e9 0x864088cb119b6 0x148c12782f917a9 0x2e142b486891b72) (w 0x258446380210206 0x2044658883b112a 0x40c00740218002 0xca43cc400f90a2)))))) (q (q (q (q (q (w 0x660818018804b 0xc046d48db91131 0x12f400140278512 0xb414d85e08057) (w 0xc03880010b76 0x40c0138020805b 0x54000815e8043 0x9c010868e804f)) (q (w 0x21440538015005a 0x403889bf09de 0x5601585890006 0x33ca00cc02b0031) (w 0x8041198caf03e6 0xa241a8895f0d6a 0x48442e863f0fba 0x7c017801910c6))) (q (q (w 0x4293801d10a2 0xa00cc0150056 0xa1c008401d8956 0x21241048301136a) (w 0x40c1a2897b193e 0x22008c003023e 0xca436b81830dfa 0x1f741a8897b0f32)) (q (w 0x48442c863f109e 0x4440c885510c6 0x335a004c4c30006 0x27c68e81e303ce) (w 0x214400483f900ae 0x400a8019003a 0x3a004c02b0b12 0x40048061003a)))) (q (q (q (w 0x484014884e801f 0x3e004800f10a6 0x1840018ac103f9 0x74004800f0002) (w 0x3e1a880448013 0x24008c02b0785 0xd14001400980da 0x260048015840a)) (q (w 0xbe40448023000d 0xc041da82fd1176 0x1d3400582dd0a82 0x1e244ae810b0c26) (w 0x4c08940079932 0x1f468d400b8206 0x7442881030f0a 0x138c015800300e2))) (q (q (w 0x346a009c00300e2 0x1b3c33d81030c72 0x206442a80248033 0x666a788510032) (w 0xa008c0130021 0x74009c01912f6 0x37c00b401f8056 0x7c00180070206)) (q (w 0x1e015801d10a2 0x4ec14480df1931 0x276438a8007027e 0x7c00880090006) (w 0xac00e80190056 0x407a8012800f 0xac00485290022 0x340024001800e))))) (q (q (w 0x2154430885310c6 0x214409c800b1032 0x1c0158001003a 0x3c49040018022) (w 0x205c00d8793050e 0x5400180110002 0x7700da 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h28 h32 h40 h55 h59 h61 h95 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3967,(R u1 Z9 1),(R u1 Z9 1)⟩,Z917,(R Z1900 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u23 Z310 23),Z4095,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1182,(R u98 Z2151 98),Z3375⟩,⟨Z530,(R u32 (R u28 Z1401 28) 32),(R u112 Z2369 112),Z3703⟩,⟨Z702,(R u34 (R u1 Z1663 1) 34),Z2692,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3993,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 (R u18 Z981 18) 28),(R u98 Z1950 98),Z3001⟩,⟨⟨(R Z349 u87 87),Z4117,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1236,(R u112 (R u108 Z2250 108) 112),Z3491⟩,⟨(R u28 Z568 28),(R (R Z1471 u31 31) u61 61),Z2511,Z3763⟩,⟨(R Z749 u31 31),Z1752,(R (R Z2750 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨Z194,Z4012,Z194,Z194⟩,Z1043,(R u40 Z2021 40),(R Z3199 u61 61)⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1277,(R u108 Z2273 108),Z3553⟩,⟨Z633,(R u32 Z1504 32),Z2594,Z3809⟩,⟨(R Z799 u48 48),(R Z1793 u97 97),Z2787,Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),Z2097,(R u63 Z3269 63)⟩,⟨⟨(R Z483 u2 2),Z4158,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1337 u92 92),Z2337,Z3617⟩,⟨Z660,Z1546,Z2652,Z3841⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z935 23),(R u40 (R u34 Z1906 34) 40),Z2968⟩,⟨⟨(R u23 Z317 23),Z4103,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u32 (R u23 Z1191 23) 32),(R u98 Z2160 98),Z3445⟩,⟨Z539,(R u32 (R u28 Z1407 28) 32),Z2375,Z3718⟩,⟨Z720,(R u34 Z1724 34),Z2700,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),(R u40 Z1965 40),Z3013⟩,⟨⟨Z356,Z4121,Z356,Z356⟩,Z1247,(R u112 (R u108 Z2255 108) 112),Z3498⟩,⟨Z618,(R u95 Z1476 95),(R Z2537 u97 97),Z3784⟩,⟨(R u95 Z767 95),Z1766,Z2755,Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4016,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1069,Z2067,Z3221⟩,⟨⟨(R u1 Z426 1),Z4146,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1285,(R Z2299 u61 61),Z3579⟩,⟨Z643,Z1509,(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R u112 Z810 112),(R u40 (R u34 Z1800 34) 40),Z2794,Z3933⟩⟩,⟨⟨⟨Z275,Z4055,Z275,Z275⟩,(R u82 Z1115 82),Z2106,Z3318⟩,⟨⟨(R Z511 u66 66),Z4162,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u28 Z1349 28),(R Z2355 u48 48),Z3633⟩,⟨Z667,(R Z1550 u96 96),Z2656,Z3854⟩,⟨(R u18 Z890 18),Z1875,Z2921,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3977,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z953,(R u40 (R u34 Z1917 34) 40),Z2978⟩,⟨⟨Z322,Z4108,Z322,Z322⟩,(R u32 Z1199 32),(R (R Z2191 u44 44) u59 59),Z3462⟩,⟨Z548,(R u28 Z1418 28),(R u63 Z2398 63),Z3724⟩,⟨Z724,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨Z139,Z4004,Z139,Z139⟩,(R u82 Z1012 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3071⟩,⟨⟨Z393,Z4126,Z393,Z393⟩,Z1256,(R u108 Z2259 108),Z3521⟩,⟨Z622,(R u95 Z1485 95),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨Z779,Z1779,Z2767,Z3917⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4039,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),Z2077,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),Z2320,Z3594⟩,⟨Z651,(R u32 Z1516 32),Z2623,Z3829⟩,⟨(R u112 Z818 112),(R u98 Z1828 98),Z2804,Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4060,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u23 Z1130 23),(R Z2114 u97 97),Z3325⟩,⟨⟨Z517,Z4166,Z517,Z517⟩,(R u95 Z1379 95),(R u112 Z2359 112),Z3644⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),Z2673,Z3862⟩,⟨(R u82 Z903 82),Z1882,(R (R Z2934 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u98 Z1937 98),Z2994⟩,⟨⟨Z335,Z4112,Z335,Z335⟩,Z1227,(R u108 Z2198 108),Z3467⟩,⟨Z558,Z1455,(R u112 (R u108 Z2474 108) 112),Z3738⟩,⟨Z735,(R u98 Z1742 98),Z2745,Z3901⟩⟩,⟨⟨⟨Z185,Z4008,Z185,Z185⟩,Z1032,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4130,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1265,(R u112 (R u108 Z2266 108) 112),Z3539⟩,⟨Z628,Z1500,(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨(R u32 Z785 32),Z1789,Z2779,Z3921⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),Z2091,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z656,Z1534,(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R u40 Z2873 40),Z3941⟩⟩,⟨⟨⟨Z305,Z4064,Z305,Z305⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u34 Z2125 34),Z3335⟩,⟨Z524,(R u32 (R u28 Z1395 28) 32),Z2364,Z3684⟩,⟨Z694,(R u32 Z1621 32),Z2681,Z3874⟩,⟨(R u82 Z910 82),Z1892,Z2947,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3969,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z922 23),(R Z1901 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u23 Z314 23),Z4097,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u32 (R u23 Z1184 23) 32),(R u98 Z2152 98),Z3384⟩,⟨Z531,(R u28 Z1403 28),(R u112 Z2370 112),Z3704⟩,⟨Z711,(R u34 (R u1 Z1666 1) 34),Z2696,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R Z1955 u104 104),Z3003⟩,⟨⟨(R Z350 u87 87),Z4118,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1239,(R u108 Z2252 108),Z3493⟩,⟨(R u108 Z606 108),(R (R Z1473 u31 31) u61 61),Z2512,Z3765⟩,⟨(R Z750 u31 31),Z1754,(R Z2751 u125 125),Z3910⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4013,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1048,(R (R u40 Z2033 40) u48 48),(R Z3200 u61 61)⟩,⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1280,Z2276,Z3559⟩,⟨Z634,Z1506,Z2598,Z3810⟩,⟨Z804,(R Z1794 u97 97),Z2788,Z3929⟩⟩,⟨⟨⟨Z249,Z4049,Z249,Z249⟩,(R u82 Z1109 82),Z2100,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z486,Z4159,Z486,Z486⟩,Z1341,Z2339,Z3619⟩,⟨Z663,(R Z1547 u96 96),Z2653,Z3847⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3974,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z936 23),(R u34 Z1910 34),Z2969⟩,⟨⟨Z318,Z4104,Z318,Z318⟩,(R u23 Z1192 23),(R u98 Z2163 98),Z3451⟩,⟨Z541,(R u32 (R u28 Z1411 28) 32),Z2380,Z3719⟩,⟨Z721,(R u34 Z1726 34),Z2710,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z1971,Z3015⟩,⟨⟨(R u40 Z363 40),Z4122,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1248,(R u112 (R u108 Z2256 108) 112),Z3500⟩,⟨Z619,Z1478,(R Z2538 u97 97),Z3786⟩,⟨(R Z772 u111 111),Z1768,Z2756,Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1070 u87 87),Z2070,Z3222⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1286,(R Z2300 u61 61),Z3582⟩,⟨Z645,Z1510,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u112 Z812 112),(R u34 Z1802 34),Z2795,Z3934⟩⟩,⟨⟨⟨Z287,Z4057,Z287,Z287⟩,(R u82 Z1119 82),Z2109,Z3319⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,Z1355,(R u112 Z2356 112),Z3635⟩,⟨Z668,(R Z1552 u96 96),Z2664,Z3858⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,Z2922,Z3954⟩⟩⟩,⟨⟨⟨⟨Z88,Z3978,Z88,Z88⟩,Z963,(R u34 Z1922 34),Z2989⟩,⟨⟨Z330,Z4109,Z330,Z330⟩,(R u32 Z1200 32),(R (R Z2193 u44 44) u59 59),Z3463⟩,⟨Z551,Z1447,(R u63 Z2399 63),Z3733⟩,⟨Z725,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,Z1023,(R (R Z2006 u104 104) u111 111),(R u28 Z3086 28)⟩,⟨⟨(R Z401 u104 104),Z4127,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1259,(R u112 (R u108 Z2261 108) 112),Z3524⟩,⟨Z624,(R u95 Z1487 95),(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨(R u32 Z780 32),Z1780,Z2768,Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),Z2080,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z652,Z1525,Z2624,Z3830⟩,⟨(R u112 Z821 112),(R u98 Z1829 98),Z2805,Z3938⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4061,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u23 Z1132 23),(R Z2115 u97 97),Z3327⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,Z1381,Z2361,Z3665⟩,⟨Z674,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2678,Z3866⟩,⟨(R u82 Z906 82),Z1886,(R (R Z2935 u59 59) u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u98 Z1938 98),Z2995⟩,⟨⟨Z341,Z4113,Z341,Z341⟩,(R (R Z1229 u87 87) u96 96),(R u108 Z2200 108),Z3473⟩,⟨Z560,Z1464,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3739⟩,⟨Z739,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2747 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4009,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u23 Z1037 23),(R (R Z2010 u111 111) u119 119),Z3177⟩,⟨⟨(R Z405 u104 104),Z4131,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1268,(R u112 (R u108 Z2267 108) 112),Z3540⟩,⟨Z630,(R u32 Z1501 32),(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨(R u32 Z789 32),Z1790,Z2781,Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1095 18),Z2093,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z657,Z1535,(R (R Z2645 u119 119) u123 123),Z3837⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R Z2881 u55 55),Z3942⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4081,(R u23 Z306 23),(R u23 Z306 23)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2134 34),Z3337⟩,⟨Z525,(R u28 Z1398 28),Z2365,Z3686⟩,⟨Z695,(R u32 (R u28 Z1623 28) 32),Z2682,Z3875⟩,⟨(R u82 Z912 82),Z1893,Z2948,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3970,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z924 23),(R Z1903 u97 97),Z2965⟩,⟨⟨Z315,Z4099,Z315,Z315⟩,(R u32 (R u23 Z1187 23) 32),(R u108 (R u98 Z2154 98) 108),Z3415⟩,⟨Z532,(R u28 Z1404 28),(R u112 Z2371 112),Z3706⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),Z2697,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 (R u18 Z985 18) 28),Z1958,Z3004⟩,⟨⟨(R Z351 u87 87),Z4119,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1242,(R u108 Z2253 108),Z3495⟩,⟨(R u108 Z609 108),(R u95 Z1474 95),Z2513,Z3773⟩,⟨(R u95 Z753 95),Z1763,(R (R Z2752 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4014,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1058,Z2064,(R Z3201 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4144,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1282,Z2294,Z3560⟩,⟨Z637,Z1507,Z2604,Z3813⟩,⟨(R u112 Z807 112),(R Z1795 u97 97),Z2789,Z3930⟩⟩,⟨⟨⟨Z261,Z4053,Z261,Z261⟩,(R u82 Z1113 82),Z2102,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,(R u28 Z1343 28),Z2348,Z3620⟩,⟨Z664,(R Z1548 u96 96),Z2654,Z3848⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,(R (R Z2911 u104 104) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3975,(R u65 Z29 65),(R u65 Z29 65)⟩,Z941,(R u34 Z1911 34),Z2972⟩,⟨⟨(R u23 Z319 23),Z4106,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u32 Z1196 32),Z2170,Z3452⟩,⟨Z542,(R u32 (R u28 Z1412 28) 32),(R u63 Z2394 63),Z3721⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R Z1984 u55 55),Z3016⟩,⟨⟨Z385,Z4123,Z385,Z385⟩,Z1251,(R u108 Z2257 108),Z3505⟩,⟨Z620,Z1479,(R Z2539 u97 97),Z3787⟩,⟨Z777,Z1777,Z2757,Z3915⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1076,Z2074,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R Z2302 u61 61),Z3589⟩,⟨Z648,(R u32 Z1513 32),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨Z814,(R u40 (R u34 Z1811 34) 40),Z2799,Z3935⟩⟩,⟨⟨⟨Z288,Z4058,Z288,Z288⟩,(R u82 Z1120 82),(R Z2111 u97 97),Z3321⟩,⟨⟨Z515,Z4164,Z515,Z515⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2357 112),Z3639⟩,⟨Z669,(R u127 (R u95 Z1592 95) 127),Z2665,Z3860⟩,⟨(R u82 Z901 82),Z1880,Z2932,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3979,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z964 u87 87),(R u34 Z1924 34),Z2991⟩,⟨⟨Z331,Z4110,Z331,Z331⟩,(R u32 Z1202 32),(R (R Z2195 u44 44) u59 59),Z3464⟩,⟨Z554,Z1452,(R u63 Z2401 63),Z3735⟩,⟨Z726,(R u98 Z1739 98),Z2732,Z3898⟩⟩,⟨⟨⟨Z173,Z4006,Z173,Z173⟩,(R u23 Z1025 23),(R (R Z2007 u104 104) u119 119),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨(R Z402 u104 104),Z4128,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1260,(R u112 (R u108 Z2262 108) 112),Z3536⟩,⟨Z626,Z1490,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨Z782,Z1781,Z2776,Z3919⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),Z2086,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u28 (R u18 Z1299 18) 28),(R Z2324 u111 111),Z3596⟩,⟨Z653,Z1532,Z2636,Z3832⟩,⟨(R Z824 u96 96),(R u108 (R u98 Z1839 98) 108),Z2859,Z3939⟩⟩,⟨⟨⟨Z300,Z4062,Z300,Z300⟩,(R u23 Z1135 23),Z2117,Z3328⟩,⟨Z519,(R u95 Z1384 95),Z2362,Z3670⟩,⟨Z675,(R u32 (R u28 Z1617 28) 32),Z2679,Z3868⟩,⟨(R u82 Z907 82),Z1887,(R (R Z2938 u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 (R u18 Z972 18) 28),(R u98 Z1948 98),Z2997⟩,⟨⟨Z344,Z4114,Z344,Z344⟩,(R (R Z1230 u87 87) u96 96),Z2211,Z3488⟩,⟨Z564,(R (R Z1469 u31 31) u61 61),Z2488,Z3742⟩,⟨(R Z747 u31 31),Z1746,(R (R Z2748 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4010,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1038 23),(R u40 Z2014 40),Z3195⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,Z1273,(R u112 (R u108 Z2268 108) 112),Z3542⟩,⟨Z631,(R u32 Z1502 32),(R u98 (R u82 Z2586 82) 98),Z3805⟩,⟨(R u32 Z791 32),Z1791,Z2782,Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),Z2094,(R u63 Z3266 63)⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,(R u82 Z1323 82),Z2329,Z3615⟩,⟨Z658,Z1536,(R (R Z2646 u119 119) u123 123),Z3839⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4083,(R u23 Z308 23),(R u23 Z308 23)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u108 (R u98 Z2145 98) 108),Z3339⟩,⟨Z528,(R u32 (R u28 Z1399 28) 32),(R u112 Z2367 112),Z3688⟩,⟨Z699,(R u32 (R u28 Z1624 28) 32),Z2690,Z3876⟩,⟨(R u82 Z914 82),Z1894,(R (R Z2959 u123 123) u125 125),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z934 23),Z1905,Z2966⟩,⟨⟨(R u23 Z316 23),Z4101,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u32 (R u23 Z1190 23) 32),(R u108 (R u98 Z2157 98) 108),Z3424⟩,⟨Z536,(R u32 (R u28 Z1406 28) 32),Z2374,Z3716⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),Z2699,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R u40 Z1959 40),Z3010⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,Z1245,(R u112 (R u108 Z2254 108) 112),Z3496⟩,⟨(R Z612 u92 92),(R u95 Z1475 95),Z2525,Z3774⟩,⟨(R u95 Z758 95),Z1764,Z2753,Z3912⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4015,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1059,Z2065,Z3220⟩,⟨⟨(R u1 Z424 1),Z4145,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1283,(R Z2297 u61 61),Z3575⟩,⟨Z638,Z1508,Z2610,Z3816⟩,⟨Z808,(R Z1796 u97 97),Z2793,Z3932⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4054,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1114 82),Z2103,Z3317⟩,⟨⟨(R Z509 u66 66),Z4161,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u28 Z1344 28),Z2349,Z3632⟩,⟨Z665,(R Z1549 u96 96),Z2655,Z3849⟩,⟨(R u82 (R u65 Z866 65) 82),Z1874,Z2912,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u40 (R u34 Z1916 34) 40),Z2977⟩,⟨⟨(R u23 Z320 23),Z4107,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u32 Z1197 32),Z2185,Z3460⟩,⟨Z546,(R u32 (R u28 Z1413 28) 32),(R u63 Z2396 63),Z3722⟩,⟨Z723,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z1997,Z3017⟩,⟨⟨Z387,Z4125,Z387,Z387⟩,Z1254,(R u108 Z2258 108),Z3517⟩,⟨Z621,(R u95 Z1484 95),Z2541,Z3789⟩,⟨Z778,Z1778,Z2762,Z3916⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4038,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1077 18),Z2076,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 (R u18 Z1290 18) 28),Z2307,Z3591⟩,⟨Z650,(R u32 Z1515 32),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨(R u112 Z816 112),(R u108 (R u98 Z1827 98) 108),Z2802,Z3936⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4059,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1121 82),(R Z2112 u97 97),Z3323⟩,⟨⟨Z516,Z4165,Z516,Z516⟩,(R u95 Z1378 95),(R u112 Z2358 112),Z3641⟩,⟨Z670,(R u127 (R u95 Z1595 95) 127),Z2671,Z3861⟩,⟨(R u82 Z902 82),Z1881,(R (R Z2933 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3980,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z965 u87 87),(R u98 Z1936 98),Z2992⟩,⟨⟨Z333,Z4111,Z333,Z333⟩,Z1224,(R Z2196 u59 59),Z3465⟩,⟨Z556,Z1453,(R u63 Z2402 63),Z3737⟩,⟨Z729,(R u98 Z1740 98),Z2736,Z3899⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,(R u23 Z1027 23),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u108 Z3111 108)⟩,⟨⟨(R Z403 u104 104),Z4129,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1264,(R u108 Z2265 108),Z3538⟩,⟨Z627,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨(R u32 Z783 32),Z1782,Z2778,Z3920⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4043,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),Z2088,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 (R u18 Z1303 18) 28),(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨Z654,Z1533,(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨Z830,(R u108 (R u98 Z1840 98) 108),Z2872,Z3940⟩⟩,⟨⟨⟨Z302,Z4063,Z302,Z302⟩,(R u23 Z1141 23),(R u34 Z2122 34),Z3333⟩,⟨Z522,(R (R Z1391 u92 92) u123 123),Z2363,Z3683⟩,⟨Z692,(R u32 (R u28 Z1618 28) 32),Z2680,Z3873⟩,⟨(R u82 Z909 82),Z1888,Z2946,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),(R u98 Z1949 98),Z2998⟩,⟨⟨(R Z347 u87 87),Z4116,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1235,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),Z2499,Z3756⟩,⟨(R Z748 u31 31),Z1751,(R Z2749 u119 119),Z3907⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4011,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u23 Z1039 23),(R u40 Z2017 40),(R Z3198 u61 61)⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,(R u108 Z2269 108),Z3543⟩,⟨Z632,(R u32 Z1503 32),(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨(R u32 Z794 32),Z1792,Z2783,Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4047,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),Z2096,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z459,Z4157,Z459,Z459⟩,(R u82 Z1332 82),Z2335,Z3616⟩,⟨Z659,Z1545,Z2647,Z3840⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,(R (R Z2907 u119 119) u128 128),Z3945⟩⟩,⟨⟨⟨Z309,Z4088,Z309,Z309⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2148 98),Z3341⟩,⟨Z529,(R u32 (R u28 Z1400 28) 32),(R u112 Z2368 112),Z3696⟩,⟨Z700,(R u32 (R Z1630 u31 31) 32),Z2691,Z3879⟩,⟨(R u82 (R Z916 u66 66) 82),Z1898,(R (R Z2960 u123 123) u125 125),Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

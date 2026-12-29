import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2564974 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115288719513) (lf 16846135515) (lf 3506497)) (node (lf 1794187) (lf 696393) (lf 1071984270166769830) (lf 3473785)) (node (lf 58827026554891) (lf 6241787981) (lf 62129722695729) (lf 117659958689846)) (node (lf 132503030833297) (lf 6241820755) (lf 16846315707) (lf 136355146301546))) (node (node (lf 1138699) (lf 33539064487979) (lf 123709890928797) (lf 3424599)) (node (lf 35736342700049) (lf 118211393167559) (lf 136904835915945) (lf 105562780467216)) (node (lf 7315234859) (lf 131405666967751) (lf 1085497268139327664) (lf 133053390143546)) (node (lf 133603213631667) (lf 1540282755513507922) (lf 8657838145) (lf 133603213631667))) (node (node (lf 5301985287) (lf 35738222026781) (lf 106390194929471083827036192) (lf 3539297)) (node (lf 100617059377319) (lf 13490512009) (lf 138004616011979) (lf 117657945423896)) (node (lf 3154468903) (lf 132505178595533) (lf 1126034063570387122) (lf 126457662455886)) (node (lf 16443220149) (lf 66526426882073) (lf 3178789) (lf 16443220149))) (node (node (lf 1499289) (lf 4228309039) (lf 57731273482279) (lf 3342701)) (node (lf 11879653543) (lf 12175328519691929477130) (lf 132507057873101) (lf 128653330300956)) (node (lf 62125695688721) (lf 8855378520966094717072) (lf 13872528070710125199448) (lf 131956025983066)) (node (lf 66524279136309) (lf 136904298930377) (lf 3424567) (lf 66524279136309)))) (node (node (node (lf 319495) (lf 106115288703129) (lf 1810525) (lf 3227973)) (node (lf 51131384602653) (lf 1745101) (lf 62129454243881) (lf 3359103)) (node (lf 102816082665643) (lf 14027432139) (lf 13577312604388730732592) (lf 128655075131446)) (node (lf 132504104607889) (lf 7852499029) (lf 1130536563082215610) (lf 1966192))) (node (node (lf 1400971) (lf 1414164371814629418) (lf 1008927827197264028) (lf 3359067)) (node (lf 160532187676712) (lf 127008023109831) (lf 1117024664621465768) (lf 123154966773776)) (node (lf 7315365933) (lf 130855844044998) (lf 1666395641519816786) (lf 117660629778496)) (node (lf 1482805) (lf 14564384967) (lf 3326211) (lf 1482805))) (node (node (lf 3288604689) (lf 106115557187757) (lf 15101296848) (lf 3408231)) (node (lf 100617059360903) (lf 15638143177) (lf 138004481532075) (lf 128653061865496)) (node (lf 131403519221927) (lf 114912858284177) (lf 66528306159701) (lf 136353267253326)) (node (lf 31339772796967) (lf 53332287234073) (lf 3309861) (lf 31339772796967))) (node (node (lf 1761415) (lf 35737953509409) (lf 1612345848116297766) (lf 3457393)) (node (lf 12416589993) (lf 120410282221707) (lf 131957301805228) (lf 100067235512366)) (node (lf 91882494582086001678942224) (lf 63228026216531) (lf 136905641238745) (lf 126458870415456)) (node (lf 31339772715033) (lf 8265118743802991411352) (lf 3211577) (lf 31339772715033)))) (node (node (node (lf 13355786375) (lf 136902151184553) (lf 51133398294557) (lf 3162443)) (node (lf 121508719730837) (lf 56630151028807) (lf 66528037642281) (lf 3473791)) (node (lf 102816082649227) (lf 15906513101) (lf 132507192074417) (lf 105565599039546)) (node (lf 32439284441139) (lf 14832836821) (lf 210015311609918) (lf 32439284441139))) (node (node (lf 112709673787531) (lf 138001394393259) (lf 6510338127) (lf 3490139)) (node (lf 12081004712) (lf 1035945575462789254) (lf 1925227) (lf 133050571571216)) (node (lf 12685025453) (lf 53331750412361) (lf 138005152948451) (lf 128655746220096)) (node (lf 3825639445) (lf 53332287348821) (lf 3514795) (lf 3825639445))) (node (node (lf 114361021636748) (lf 864795044787683484) (lf 194620672491619) (lf 3539303)) (node (lf 819750800968704134) (lf 50033081294923) (lf 9224444023324234301610) (lf 100066027552796)) (node (lf 130853696299174) (lf 132506252353741) (lf 136905641320661) (lf 126458199326806)) (node (lf 1396149973103861798) (lf 123709622509769) (lf 3244331) (lf 1396149973103861798))) (node (node (lf 10330573028833030774804) (lf 96718788228421268288176160) (lf 128108608643239) (lf 3539315)) (node (lf 15637881001) (lf 129207314768011) (lf 16175194287) (lf 119858445107246)) (node (lf 106114751783081) (lf 133605361361107) (lf 136905574121688) (lf 136354475212896)) (node (lf 66524816023605) (lf 51133398278219) (lf 3440955) (lf 66524816023605)))) (node (node (node (lf 22541666230281) (lf 9150449853405433594008) (lf 12839352759550854397980) (lf 3457359)) (node (lf 53328528777241) (lf 47834057990151) (lf 136905372803303) (lf 85771570872336)) (node (lf 1053937981860438154) (lf 1695823) (lf 1085498367919587536) (lf 123157785346106)) (node (lf 63225610002451) (lf 14832803989) (lf 8658034785) (lf 63225610002451))) (node (node (lf 3154255879) (lf 1126003273486450858) (lf 1843297) (lf 3375457)) (node (lf 30239724199943) (lf 7047159881) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 15906349229) (lf 62128917192781) (lf 138005018599635) (lf 1572928)) (node (lf 16443154611) (lf 66526963769431) (lf 3490073) (lf 16443154611))) (node (node (lf 99516339658901) (lf 4362592311) (lf 15705358563) (lf 3391851)) (node (lf 3825541159) (lf 50033081278475) (lf 62129722712141) (lf 117658213859356)) (node (lf 62125695688749) (lf 123709085524113) (lf 136355885252788) (lf 1753174)) (node (lf 12282388647) (lf 136903762043033) (lf 3522863) (lf 12282388647))) (node (node (lf 1286283) (lf 12953551032) (lf 127008828350631) (lf 3252619)) (node (lf 58827026571307) (lf 1679437) (lf 16040911055) (lf 1425454)) (node (lf 132504104607919) (lf 133055538430163) (lf 136904768684216) (lf 133056342933606)) (node (lf 94300641405253634983526424) (lf 1558297154224275530) (lf 3350935) (lf 94300641405253634983526424))))) (node (node (node (node (lf 1138823) (lf 136902151184567) (lf 14698569931) (lf 3522881)) (node (lf 1794235) (lf 178126521466952) (lf 1071983720075411622) (lf 3187075)) (node (lf 58827831861259) (lf 7315529805) (lf 62129454063665) (lf 119858981978166)) (node (lf 106114751733905) (lf 7852433491) (lf 16846250203) (lf 1917034))) (node (node (lf 352267) (lf 11584834534455804051498) (lf 123709890863261) (lf 3473751)) (node (lf 53328528744465) (lf 127007486189767) (lf 136905372803273) (lf 113259361976336)) (node (lf 4094042157) (lf 1071971074416656582) (lf 1990771) (lf 136351925076026)) (node (lf 102266796671155) (lf 1540282755513507910) (lf 3162371) (lf 102266796671155))) (node (node (lf 1216014781417340934) (lf 33539064504349) (lf 123709890961617) (lf 3162467)) (node (lf 96218610196615) (lf 14564335817) (lf 138004616011947) (lf 119856968712216)) (node (lf 11142112670088899674150) (lf 114912858316945) (lf 1099011914909499570) (lf 128656685744206)) (node (lf 16443154581) (lf 66526963769429) (lf 3195173) (lf 16443154581))) (node (node (lf 1761433) (lf 1581121) (lf 57731273252903) (lf 3285391)) (node (lf 12416524455) (lf 120410416455883) (lf 132507057873069) (lf 131951865233436)) (node (lf 62126769446957) (lf 1728595) (lf 13872528070710125199416) (lf 133055537627226)) (node (lf 35737953558569) (lf 123709622395033) (lf 3473719) (lf 35737953558569)))) (node (node (node (lf 4765048839) (lf 136902151184565) (lf 53332555817045) (lf 3293509)) (node (lf 10478164998020239958036) (lf 14228750536) (lf 66527500755017) (lf 3383707)) (node (lf 96218878664843) (lf 14832738507) (lf 13577380161132188794928) (lf 131953610063926)) (node (lf 8855234388183685070992) (lf 14564368595) (lf 1056863) (lf 1982578))) (node (node (lf 1663115) (lf 12685107379) (lf 995415378645057692) (lf 3391835)) (node (lf 1417385) (lf 127007486173319) (lf 1080992019110232232) (lf 126453501706256)) (node (lf 11879686315) (lf 130855776895174) (lf 1666395641519816754) (lf 119859653066816)) (node (lf 3825639475) (lf 14430134471) (lf 3350935) (lf 3825639475))) (node (node (lf 5436088337) (lf 106115557138589) (lf 15101264080) (lf 3424615)) (node (lf 127005875364007) (lf 14564270217) (lf 9224444023324234498250) (lf 131951596797976)) (node (lf 96768768688294) (lf 132506252353743) (lf 66528306159669) (lf 1687630)) (node (lf 11437260579666835947558) (lf 66526963769369) (lf 3326245) (lf 11437260579666835947558))) (node (node (lf 1761463) (lf 96716463925156082222497824) (lf 1612345848116068390) (lf 3482023)) (node (lf 11879653513) (lf 129207314800843) (lf 16175194347) (lf 102266258800686)) (node (lf 106114751783085) (lf 50033618214931) (lf 136905641238713) (lf 128657893703776)) (node (lf 66524279136297) (lf 9150562459341049888920) (lf 3326265) (lf 66524279136297)))) (node (node (node (lf 1368199) (lf 136902151184537) (lf 51133398229021) (lf 3244363)) (node (lf 990895282651824268) (lf 56630687899719) (lf 13282160193960348811304) (lf 3506559)) (node (lf 129205167055019) (lf 14027432077) (lf 132507057856721) (lf 113262180548666)) (node (lf 63225610018867) (lf 16443449557) (lf 2056431) (lf 63225610018867))) (node (node (lf 918828891648401546) (lf 12550824107) (lf 6376087639) (lf 3539291)) (node (lf 1368103) (lf 7047028807) (lf 59930564976683) (lf 136349106503696)) (node (lf 11879686285) (lf 62128917192783) (lf 138005152948435) (lf 131954281152576)) (node (lf 7852204085) (lf 66526426882133) (lf 3547567) (lf 7852204085))) (node (node (lf 114361021636744) (lf 864795044787617948) (lf 194621209362531) (lf 3211625)) (node (lf 1035923583082487942) (lf 58829174317131) (lf 9224435015574619766954) (lf 102265050841116)) (node (lf 130853629149350) (lf 123709085556881) (lf 136905641320629) (lf 128657222615126)) (node (lf 1396149973036711974) (lf 136904298930391) (lf 3408175) (lf 1396149973036711974))) (node (node (lf 10330573028833030774792) (lf 96718788228421268019740704) (lf 131407277777063) (lf 3277173)) (node (lf 15637749897) (lf 981897982156300426) (lf 16040943847) (lf 123156980039726)) (node (lf 97318524493969) (lf 133605361377491) (lf 136905574121656) (lf 1835104)) (node (lf 35737953443865) (lf 12765570287955625001034) (lf 3473723) (lf 35737953443865)))) (node (node (node (lf 40133852274697) (lf 9150418326558640242840) (lf 123709890978005) (lf 3490127)) (node (lf 35736342732817) (lf 56630151012359) (lf 132506789404873) (lf 95667175669776)) (node (lf 1053944578930204810) (lf 12322848423588720623686) (lf 1085498367919587504) (lf 126456320278586)) (node (lf 102816619602099) (lf 9003002018649834406036) (lf 8658034753) (lf 102816619602099))) (node (node (lf 5301739527) (lf 1548349) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 56628540203047) (lf 14027399367) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 1433647) (lf 62128917192777) (lf 138005018599603) (lf 117661569302606)) (node (lf 12685090997) (lf 53332287348761) (lf 3522841) (lf 12685090997))) (node (node (lf 116560313385109) (lf 4362592303) (lf 16242229475) (lf 3457387)) (node (lf 3825606697) (lf 58829174300683) (lf 62129722712109) (lf 119857237147676)) (node (lf 35737416622121) (lf 132505178546321) (lf 2039929) (lf 123159932829786)) (node (lf 101167352135846) (lf 136904298930389) (lf 3211569) (lf 101167352135846))) (node (node (lf 1532061) (lf 12953551024) (lf 1071984270166999238) (lf 3375481)) (node (lf 58827831877675) (lf 5436448843) (lf 16040911023) (lf 102266795671606)) (node (lf 132503030849681) (lf 133055538446547) (lf 1121530463204868280) (lf 136354877866086)) (node (lf 106115288719541) (lf 121510733439179) (lf 3375425) (lf 106115288719541))))) (node (node (node (node (lf 1130630) (lf 136901614297257) (lf 16846119115) (lf 3547567)) (node (lf 119859250954378) (lf 1679561) (lf 1908841) (lf 3219847)) (node (lf 10994736874783114616842) (lf 5436448781) (lf 13577380161132188991568) (lf 123157516910646)) (node (lf 132504104607913) (lf 7852466261) (lf 16846250171) (lf 133057014022256))) (node (node (lf 614411) (lf 1414164371881812018) (lf 1008927827197329612) (lf 3490135)) (node (lf 53330676293657) (lf 113812943986823) (lf 136905372803241) (lf 117657408552976)) (node (lf 3288702989) (lf 114363102478534) (lf 64329148424243) (lf 1523770)) (node (lf 133053122248883) (lf 1540282755446358086) (lf 3187075) (lf 133053122248883))) (node (node (lf 1187857) (lf 33539064438813) (lf 123709823844560) (lf 3342691)) (node (lf 127005338443943) (lf 15638077641) (lf 138004481728715) (lf 123155503644696)) (node (lf 97318524510375) (lf 123709085573321) (lf 1126033512673722546) (lf 131955220676686)) (node (lf 9002857885867424759956) (lf 53332287332377) (lf 3227941) (lf 9002857885867424759956))) (node (node (lf 12282175623) (lf 35738222010417) (lf 56631493189671) (lf 3375473)) (node (lf 11342766217) (lf 129206509478091) (lf 132507057627309) (lf 136349911810076)) (node (lf 62126769446953) (lf 50033618231379) (lf 13872528070710125068344) (lf 136354072559706)) (node (lf 35737953558553) (lf 136904298930329) (lf 3506487) (lf 35737953558553)))) (node (node (node (lf 1122439) (lf 136901614280857) (lf 53332555817037) (lf 3342661)) (node (lf 10478164998020239958028) (lf 1630279) (lf 66527500754985) (lf 3408255)) (node (lf 129204361732267) (lf 15906480331) (lf 13577380161131920359472) (lf 136351656640566)) (node (lf 8855301943827363070096) (lf 14832804051) (lf 1056831) (lf 2031736))) (node (node (lf 13624500363) (lf 138001394393267) (lf 6510338139) (lf 3440987)) (node (lf 1482921) (lf 963883583378350214) (lf 1117020816129196200) (lf 128652524994576)) (node (lf 12684992683) (lf 1712209) (lf 1666395641519685682) (lf 123158187999296)) (node (lf 7852171315) (lf 118761685926086) (lf 3449251) (lf 7852171315))) (node (node (lf 96766755176584) (lf 106115557073053) (lf 1859683) (lf 3457383)) (node (lf 127005338427527) (lf 15638012041) (lf 9224444023324234498218) (lf 136349643374616)) (node (lf 1071953480082866342) (lf 123709085573265) (lf 1675403390463148084) (lf 119861129461846)) (node (lf 11437260579666835947558) (lf 123709622509781) (lf 3162407) (lf 11437260579666835947558))) (node (node (lf 117659959230598) (lf 96718788228421268288241712) (lf 1612345298024710182) (lf 3391859)) (node (lf 15637815465) (lf 120410416439435) (lf 16175194343) (lf 105564793733166)) (node (lf 97318524526737) (lf 63228026183699) (lf 136905641107641) (lf 131956428636256)) (node (lf 66524279136281) (lf 9150593986187708924056) (lf 3359035) (lf 66524279136281)))) (node (node (node (lf 1630343) (lf 136901614182553) (lf 53332555767837) (lf 3408207)) (node (lf 18143888220177) (lf 47833655336967) (lf 13282196222757367775272) (lf 3539327)) (node (lf 129204361715851) (lf 15906611405) (lf 132507057660081) (lf 117660227125306)) (node (lf 32439284424723) (lf 14564368533) (lf 2048238) (lf 32439284424723))) (node (node (lf 918828892453707914) (lf 16845856947) (lf 6376087631) (lf 3244381)) (node (lf 30239724216359) (lf 5973352521) (lf 1630362445917470794) (lf 1179664)) (node (lf 15906250925) (lf 53331750412305) (lf 138005152948403) (lf 133053792796736)) (node (lf 12416622771) (lf 48934106603545) (lf 3383707) (lf 12416622771))) (node (node (lf 936845489248239752) (lf 851282596235411612) (lf 194621209395299) (lf 3309929)) (node (lf 1035927981128999046) (lf 58829979623499) (lf 9224444022773874507946) (lf 105563585773596)) (node (lf 1450033) (lf 132505178579089) (lf 136905641074869) (lf 131955757547606)) (node (lf 12416639155) (lf 123709622509721) (lf 3440943) (lf 12416639155))) (node (node (lf 12416393353) (lf 106115557171377) (lf 128108608413863) (lf 3309941)) (node (lf 1400875) (lf 1053955576194228362) (lf 16040943823) (lf 131953073193006)) (node (lf 132503030849705) (lf 119861130461395) (lf 136905573990584) (lf 128658296356966)) (node (lf 66524816023593) (lf 1558297154291458130) (lf 3506491) (lf 66524816023593)))) (node (node (node (lf 900812294115631238) (lf 9150449853405433495704) (lf 123709890977997) (lf 3359063)) (node (lf 53328528777233) (lf 56630687883271) (lf 132506789404841) (lf 100065222246416)) (node (lf 1417261) (lf 114912858300615) (lf 1085498367919390896) (lf 128655343566906)) (node (lf 133602945179827) (lf 1761367) (lf 8657969249) (lf 133602945179827))) (node (node (lf 5301985297) (lf 35738222026805) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 10847144907794660253702) (lf 14564270279) (lf 138004616012003) (lf 105563317338136)) (node (lf 3288719403) (lf 62128917192721) (lf 1126034063570518226) (lf 119860592590926)) (node (lf 16443187381) (lf 66526426882121) (lf 3375389) (lf 16443187381))) (node (node (lf 116560313417877) (lf 4228341815) (lf 16242262243) (lf 3178861)) (node (lf 7046832169) (lf 58829979607051) (lf 1639370194860736556) (lf 123155772080156)) (node (lf 35737416622097) (lf 132506252353681) (lf 66528306077753) (lf 126458467762266)) (node (lf 1515577) (lf 123709622493337) (lf 3359031) (lf 1515577))) (node (node (lf 1794205) (lf 12953518256) (lf 1071984270166999206) (lf 3424633)) (node (lf 32438747488267) (lf 6241755211) (lf 16040714415) (lf 105565330604086)) (node (lf 106114751766673) (lf 1744981) (lf 16846315755) (lf 1884262)) (node (lf 136901614297269) (lf 14832853203) (lf 3440961) (lf 136901614297269))))) (node (node (node (node (lf 1105927) (lf 136901614297241) (lf 1126020867820241098) (lf 3178821)) (node (lf 1286173) (lf 1745097) (lf 66528037642343) (lf 3416479)) (node (lf 10994736881380184383498) (lf 7315628109) (lf 13577380161132188991536) (lf 126456051843126)) (node (lf 132503030800529) (lf 5973385237) (lf 16846119099) (lf 136355548954736))) (node (node (lf 1155211) (lf 1414164371881812010) (lf 1008927827197329564) (lf 3539287)) (node (lf 53330676293649) (lf 127008023060679) (lf 136904835670185) (lf 119856431841296)) (node (lf 7315267629) (lf 130855844045002) (lf 63228563054643) (lf 113262583201856)) (node (lf 133053390684339) (lf 14564384979) (lf 3195139) (lf 133053390684339))) (node (node (lf 5435957257) (lf 106115557187765) (lf 15101296856) (lf 3359079)) (node (lf 127005875314855) (lf 14027399305) (lf 138004481728683) (lf 126454038577176)) (node (lf 131403519221931) (lf 132505178595529) (lf 2007157) (lf 133054732320846)) (node (lf 1499191) (lf 66526963769417) (lf 3260709) (lf 1499191))) (node (node (lf 1499271) (lf 35738222010401) (lf 1612345848116297798) (lf 3441009)) (node (lf 15637749927) (lf 129207314784459) (lf 130307833036972) (lf 1277980)) (node (lf 62126769446929) (lf 63228026200147) (lf 13872528070709319761976) (lf 1785946)) (node (lf 66524816023607) (lf 136903761928345) (lf 3522871) (lf 66524816023607)))) (node (node (node (lf 11208302727) (lf 106115288604825) (lf 53332555816989) (lf 3342663)) (node (lf 12684861581) (lf 47834058006599) (lf 66528037642313) (lf 3441023)) (node (lf 129205167038635) (lf 14832771277) (lf 132507192074449) (lf 1490998)) (node (lf 1466419) (lf 16443416787) (lf 778303) (lf 1466419))) (node (node (lf 95117487743115) (lf 12685107371) (lf 6510338135) (lf 3473755)) (node (lf 1482925) (lf 1035941177416278150) (lf 1117024664621220008) (lf 131951059927056)) (node (lf 15906218155) (lf 53331750412365) (lf 1666395090623021106) (lf 126456722931776)) (node (lf 4094107701) (lf 1777753) (lf 3482023) (lf 4094107701))) (node (node (lf 114358941221000) (lf 864795044787683500) (lf 63229100089443) (lf 3506535)) (node (lf 127005875298439) (lf 1663051) (lf 8781713157805590528170) (lf 1245208)) (node (lf 130853696299178) (lf 132505178595473) (lf 1675405039931916340) (lf 123159664394326)) (node (lf 1396149973103861810) (lf 136903762043093) (lf 3162411) (lf 1396149973103861810))) (node (node (lf 1253401) (lf 96718788228421268288241696) (lf 128108608643271) (lf 3424627)) (node (lf 12416524425) (lf 129206509461643) (lf 16175194319) (lf 117659421818926)) (node (lf 132503030849709) (lf 133605092925651) (lf 136904835801273) (lf 133055940280416)) (node (lf 35737953542169) (lf 1794139) (lf 3391803) (lf 35737953542169)))) (node (node (node (lf 13356032135) (lf 7084382990303170461848) (lf 53332555702301) (lf 3440975)) (node (lf 35736342732825) (lf 56630687948871) (lf 13282196226605859799080) (lf 83572547584016)) (node (lf 837765199746654346) (lf 14832738445) (lf 132506789224625) (lf 119859250413626)) (node (lf 63225878470707) (lf 16443482325) (lf 8658034801) (lf 63225878470707))) (node (node (lf 3154255883) (lf 16845856939) (lf 6376054863) (lf 3318163)) (node (lf 56628540153895) (lf 7047094345) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 12684992653) (lf 62127843434513) (lf 134706483716307) (lf 136352327729216)) (node (lf 12685058227) (lf 53332287348809) (lf 3211535) (lf 12685058227))) (node (node (lf 29139004497941) (lf 4362592315) (lf 133606435250403) (lf 3342697)) (node (lf 1384489) (lf 58829979639883) (lf 1941613) (lf 113260167282716)) (node (lf 35737416622125) (lf 132506252353737) (lf 134706416484532) (lf 136353804124246)) (node (lf 12416639143) (lf 136903762043081) (lf 3457327) (lf 12416639143))) (node (node (lf 972878684850651272) (lf 106115490054320) (lf 131407143526567) (lf 3342709)) (node (lf 32438747504683) (lf 1053962173263995018) (lf 16040943791) (lf 136351119769646)) (node (lf 106114751783057) (lf 133055269994707) (lf 1121530463204868280) (lf 131956831289446)) (node (lf 66524816023577) (lf 1558297154291458122) (lf 3522875) (lf 66524816023577)))) (node (node (node (lf 900812294652502150) (lf 1531963) (lf 123709890977949) (lf 3408215)) (node (lf 53330676293661) (lf 12027736546106405347334) (lf 136904835915977) (lf 102264245534736)) (node (lf 4094009387) (lf 131405666967755) (lf 1085498367650955440) (lf 131953878499386)) (node (lf 133603213615283) (lf 12617996333166656897094) (lf 8657969217) (lf 133603213615283))) (node (node (lf 5301985291) (lf 35738222026797) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 10847144912192706764806) (lf 15638012103) (lf 130307900334283) (lf 113259898847256)) (node (lf 3288719399) (lf 123709085573325) (lf 1126034063570518194) (lf 123159127523406)) (node (lf 12685058197) (lf 48934106505241) (lf 3490077) (lf 12685058197))) (node (node (lf 1253511) (lf 4228341807) (lf 1892455) (lf 3244397)) (node (lf 7046897705) (lf 12175256455500821782538) (lf 1639371844329504812) (lf 126454307012636)) (node (lf 62126769446959) (lf 8265082710607389065360) (lf 66527500640313) (lf 128657491050586)) (node (lf 35737953558581) (lf 136903762026649) (lf 3408183) (lf 35737953558581))) (node (node (lf 1532043) (lf 630857) (lf 1044962122311188646) (lf 3449251)) (node (lf 58827831894059) (lf 7315497035) (lf 1974385) (lf 113261912113206)) (node (lf 132504104607917) (lf 5973385299) (lf 16846315739) (lf 131957099724906)) (node (lf 106115288719529) (lf 14832853195) (lf 3473729) (lf 106115288719529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bb23c7c3730759 0x1a823c8c16102ce 0x1a6e3c8869b02be 0x1e4619984310635) (w 0xc9a3c9c2c30515 0x191a3cac32b0576 0x19fc2ea46478d16 0x1dc23ccc64b0f2f)) (q (w 0x17ea3cdc769090e 0x16cc301479d8d16 0x1e7e33f867c8c07 0x19fc33347a18bfa) (w 0x1e8e28686678cfa 0x18ea3d2c45708f5 0x18ee220867d0cfe 0x164233ec4870ac1))) (q (q (w 0x19ea2dac5b50d12 0x1a2c31c47a78d16 0x1eae34586888f53 0x11043d6c5910c72) (w 0x1ec6323867a8f5f 0x17222f6c68b0bd9 0x1ece054860b0c6e 0x16bc32647b58506)) (q (w 0x19ea3dcc46d0f6f 0x1eee2c887ab8f56 0x1e9c2ee467d8cfa 0x1ef617584068f4f) (w 0x1e4a3dfc0e7095d 0x1f0e19487c18612 0xa2a3e2c3090651 0x197a3e3c3430692)))) (q (q (q (w 0xa0c26e86090cf2 0x44e08981528cbf 0x9ca3e4c0bb0285 0x103c37147cb82be) (w 0x1a4c2c847cd8ec2 0x16442d986948f9f 0x1f4e12086e28fa3 0x1bea3eac25f0dd9)) (q (w 0x1d323ebc25704b2 0x1d6a3ecc42d085e 0x1f663ec874f0866 0x1baa3e1c7c30655) (w 0x14323edc25b04ae 0xd34194455f8abe 0xafc23a84ac8fbb 0x1f860de85588fbf))) (q (q (w 0x53a007c00f003d 0x1f9608687e382de 0x17ea3f3c1b50345 0x32c23e47e98bda) (w 0x1fb61ec85788fd7 0x112a3f7c2090161 0xd2c22547f187c6 0x1fd612b82708fe7)) (q (w 0x180431ec63f0c79 0x186633586188c03 0x9f23fbc3e50af5 0xd5c22547f9830a) (w 0x186e31f861a8ff7 0x7442d6c5ad0bc1 0x18a634586288ffb 0x16c42fa47ff8c72))))) (q (q (q (q (w 0x200e34385ee9003 0x1d62400c8010c61 0x12402c7670866 0x4c412a480780f2) (w 0x202e13c827d1013 0xc8a406c3450515 0x1074406480f8552 0x1a3e34785909023)) (q (w 0x9ea3e8c7d10bcd 0x83c3f74813826a 0x10d421b874c8fdf 0x175e2d785d6902b) (w 0x205e21884370e9d 0x2066396842f0e51 0x1bb240dc4fd0b29 0xa2a376c72709fa))) (q (q (w 0x204002481d867e 0x177634585dc903f 0x208e0e888218bf6 0x18822d8c5b10bc9) (w 0x1a2c30e48258cfe 0xe8c345c67b0c3b 0x17662d985d8904f 0xe8c414c8250c2d)) (q (w 0x20b6085814e9057 0x1c32417c16b04f5 0x20c638287010772 0x170a419c61d0c71) (w 0x17a605485e90d0a 0x1be441ac16b0161 0x1bec12487ee906f 0x9840b586ea9073)))) (q (q (q (w 0x1241dc6fb0fde 0x5c437c483d80fe 0x181c1414837906e 0x2a42d585ca907f) (w 0xa0c0d887b28b57 0x172e41e87108363 0x1c523d9c1711069 0x9da41ac719085e)) (q (w 0x200c2ef484182f2 0x1332421c1d3044a 0x32c0a8484588ae 0x18aa424c179108f) (w 0x213630f884b8d0e 0xaa4194484f87ea 0x214e150832890a3 0x1d2c42ac34b0f11))) (q (q (w 0x21660bc878890af 0x167c39b485b8df2 0x16743b8485d8b2e 0x1e5c2f0485f8b2e) (w 0x70407680b08bc3 0x1e5e09885750af2 0xc9c430c30b0891 0x9ea431c4fd067e)) (q (w 0xf943cb486582fe 0x8043cbc27904fa 0xe64048805c90cf 0xc2c145405d837e) (w 0x76a048c4490646 0x1ecc0a48869836e 0x32c43487b290d7 0x21b6176840690d3)))))) (q (q (q (q (q (w 0x1b9a437c0cb02a5 0x1e7434448718482 0x1cd23cec59104e2 0x15f4439c72b06d2) (w 0x121c23548758b06 0x17a62f481f890ef 0x12b243cc44f0ed5 0x21ee28e851b058a)) (q (w 0x21f60dc8535034d 0x1e1a349c63f0d25 0x217e42f876d0b32 0x21fe123819b0471) (w 0x220616182c90a3d 0x1342441c5af0cd1 0x13a2442c12d0272 0x199c2b348878622))) (q (q (w 0x87405682188ccf 0x2ac057821a8433 0x22260ae8272843b 0x17c4337c67f0cdd) (w 0x223618884e69117 0x3c4447c51f0a36 0x1c0c05d875c9123 0x225634385de9127)) (q (w 0x1244bc1bb04a9 0x1fa4112489980d2 0x10d43ad489b84de 0x1a0c2d1489d8e7e) (w 0x2a400085c1113f 0x40607c81011143 0x1922451c6870cd9 0x2336c66d0d0e)))) (q (q (q (w 0xac22d1c5a50b46 0x5419445a58576 0x7443d38566914b 0xcac2d283268f4f) (w 0x229e095811a8b4b 0x17be2f786870ba5 0x22a60f281e70d99 0x9bc3f4c7e9044d)) (q (w 0x22b612a82769157 0x2ac05688af830a 0x1c8c07f86f69163 0x10b4218873c9167) (w 0xd1c145489d913a 0x16ce2d985f6916b 0x17de40c81e50d81 0x178a40cc0bb08d9))) (q (q (w 0xbbc19548b78b5e 0xa401584d49173 0x22f6175832a9177 0x22fe39f842f0e75) (w 0x230640b87d905d6 0x1432461c1e704e5 0x159a462c33d02c2 0x16bc2ff48c7890e)) (q (w 0x162c120889a8b5f 0x16bc33445ff8b1e 0x199e333850c8b5f 0x196a334c817117d) (w 0x4c40a7465b8cd6 0x3840a7466b825a 0x193645b864c902f 0x12e244dc1970449))))) (q (q (q (q (w 0x1a1c32c48b781fe 0x1a1e02f80048cb3 0x88a45fc17302a1 0x126c28c48c98b66) (w 0x1da4216875c9197 0x233e2a38564919b 0x2042308c6830c21 0x111c22588118836)) (q (w 0x234e1a5844491a3 0x235628f84850acd 0x1bd637a815d0d5d 0x1bd246bc13b02be) (w 0x162c46346f58d36 0x236e2c9832a91b3 0xca246ec1ed0e6d 0x19fc32548df8546))) (q (q (w 0x13e4154832a8c97 0x203e27c880e91c3 0x111a471c41d0515 0xa40a748e5879a) (w 0x23a61c8828a91cf 0x1ee2475c4fd064d 0xf439348ed889e 0x147407684ac91df)) (q (w 0xf4414548f18a32 0x13bc2ca48f3879a 0x7442f0814291eb 0x23de1f0828a8bc3) (w 0x1c42315c8950c55 0x236c203489581fe 0x23e61c6828a91b7 0x15c42bc81bd0aad)))) (q (q (q (w 0x23f620d88e291f7 0x226247fc12d0295 0x113c39849018102 0xc741d649038e5e) (w 0x241e0158326920b 0x1936235864d03a1 0x15c42ba80f10955 0x242e07685789213)) (q (w 0x54c085818d01d2 0xa40a9418d82a2 0x243e08a8152921b 0xc92488c2bd0651) (w 0x207a489c81f002a 0x244a46dc8db002a 0x244e46d841d101a 0x236a40ec3451039))) (q (q (w 0xc9246dc9130836 0x4e44094913869a 0x13f41954813910e 0x13bc1a58322922b) (w 0xd1419f88f8922f 0xe9c19284471233 0xc841d6491b8756 0x207419243218896)) (q (w 0x246c19083a9079a 0x10d43b3491b8056 0x9f40dd827a923b 0x2b4057818b123f) (w 0x247648e874a9243 0x13a48dc0051236 0x248e0288183003e 0xa0c000889f0c0d))))))) (q (q (q (q (q (q (w 0x227e0db82788c0f 0x1162492c7e70346 0x2282493c4fb09ee 0x1562450c191032a) (w 0x249c29f49298382 0x164c49081b71257 0x24be1c68446925b 0x24c61fe83a7088d)) (q (w 0x9ec13c80e90435 0x874098827c9267 0xa2a49ac93304aa 0x24c448d493786ae) (w 0xeb415d828a9263 0x23cc20e841b0896 0x24e648d8931083a 0xc2416183cd0515))) (q (q (w 0x24e42038449088e 0x1a42c9891b1262 0x112c18784469237 0xa1414483eb1263) (w 0x1cf4219873a9273 0x246c4024815902a 0xbdc18f88609277 0x7fc13c486189ea)) (q (w 0x9f40988278927b 0x11241618446927f 0xffc1fe88da9283 0x236c1c5881c9287) (w 0x250c2248447063e 0xf43a5431f9276 0x1d2c21b875891b7 0xc7e48d831f1277)))) (q (q (q (w 0xab248dc5a10e71 0xa242144943857a 0xcf42204427884e 0x25161cb853c8853) (w 0x251e27a82eb0645 0x25262b880f10ae9 0x20860e7882104e5 0x116a422c4f31089)) (q (w 0xd4c224494b88f2 0x16443d58564929b 0x253e3d6843c8f57 0xfcc4a8c84b0d19) (w 0x18ac0e749538b22 0x9741b4819707ea 0xb4416c86068c57 0xb1415d848085a3))) (q (q (w 0x101c01582f485b3 0x255618a84e685eb 0xe6e1d583a90735 0x7a4abc1850a35) (w 0x147a160c0110582 0x20cc22049598932 0xd9430348338746 0xf74145436b86d6)) (q (w 0x121428f460787c6 0x7dc139856702aa 0x23de1ed88f692b7 0x255249bc351126d) (w 0x257628f8519026a 0x121c1e5863b0acd 0x257e2c085948c77 0x13f440bc81702a5))))) (q (q (q (q (w 0xfd43ff843c92c3 0x1f463e881ce92c7 0x16c60e785b10c49 0x2596063849d08f9) (w 0x9f24b3c3310881 0x10244a749698306 0x25b607080d292d7 0x1a4e2c886930c49)) (q (w 0xa0a346c68d0b21 0x15f42ca460d8c1a 0x16524b8c4f512df 0xd2c193497389ea) (w 0x144e289857092eb 0x1a2634487a90875 0x1a52312c63f0c49 0x164411487a98b66))) (q (q (w 0x179e30285e692ef 0xeb24bcc1ed0fa1 0x2944a7497b802a 0x25fe00a832a92fb) (w 0x9f24c0c1dd04f9 0x13cc2ca498381e2 0x261e2f381d2930b 0xeb24c4c4f5064d)) (q (w 0x15e2157c97b055e 0xf4c484498b840a 0x76c00980d2931b 0x1ffe3ff843e931f) (w 0x16524c8c38f1211 0xe2c497499389d6 0x26562438466925f 0x25ba4cbc1ff03b5)))) (q (q (q (w 0x67429f499989e6 0x1824141499b8aa6 0x11f400b82ac8c13 0x120a4cfc47b133b) (w 0x1efc24149a18556 0x12642b847bf88f6 0x269617783269347 0xc9a4d3c38f0ae1)) (q (w 0xa2c27a881d05ca 0xb9c20e84069353 0x26b607384aa9357 0x18841d149af8af2) (w 0x182c14146218cfe 0x15140dc85588507 0x18c1f6460b8a7a 0x165c41385608cff))) (q (q (w 0x49c32f4827890e 0x197e3488590824f 0x13ac1728341064d 0x26c61e982ae8d23) (w 0xa2a4d9c4eb12dd 0x1a242c846918d22 0x26d61ef85748d13 0x1642318c63f0c61)) (q (w 0x13ac47847a98f52 0x26e612e86ea936f 0x1334265802d05e5 0x1ea63d482249377) (w 0xfd24dec7ad087d 0x112a4a8c59112a2 0x1a224dfc4490722 0xa5c18d49c1865a)))))) (q (q (q (q (q (w 0x271614b87909387 0x14624e3c2a90759 0xe9c22549c98932 0x2736498828a9397) (w 0x15d24e7c1e504e5 0x39400749d18406 0x39613186f4801f 0x24a237ac57d1089)) (q (w 0x80441c4845872e 0x1f9627887e49073 0x10a241dc2011075 0x9d443444298b3a) (w 0x210e12e884290d3 0x258a419c42f1065 0x166431d4929885a 0x16a62d480008c77))) (q (q (w 0x2a2000c5a70001 0x170c05445a78b82 0x170e2e280a88b83 0x2a22e2c5c70151) (w 0x1a542c840a98b92 0x16e631f85b88b23 0x16ea2dfc63f0b7d 0x1a0c32145bb8c0a)) (q (w 0x172634185cc8b8f 0x22e6c6830b9d 0x1a142e040018d0a 0x170e33c85c28b83) (w 0x17122e7c6790c11 0x18dc14145c58cc6 0x17ae2fc85ea8507 0x1f7a2d4c5f90b51)))) (q (q (q (w 0x13dc48745f981ce 0x182627789748c0b 0x21aa31bc5830f79 0x10cc315463f84ea) (w 0x190e0e0892c8c57 0xece1de83b30505 0xc8a1dec30b0889 0xb5c4e14663851a)) (q (w 0x185642586148cf3 0xa5c341c82b0cf1 0x2ac256851e8d0b 0x1f9a34ac4e7026a) (w 0x4c405847bd83aa 0x20ae120826e8fbf 0x1a32435c3ab0651 0xb5c4a9490f9096))) (q (q (w 0x122c24687b4925b 0x76c033896c8917 0x258e014811892a7 0xca24bac5b50bf5) (w 0xb8c19349c389de 0x25161c6894493a7 0x275629f838f0a89 0xfda4ebc84d07f1)) (q (w 0x276616b87cf0c62 0x16524edc4f90b29 0x4d427349dd89da 0x9f24efc5190a3e) (w 0x15444d149e183ae 0x2796033800493c7 0xfda4f3c24d04f5 0xdd429e49e985ae))))) (q (q (q (q (w 0x27b603086e893d7 0x9ca4f7c4231299 0x17ec3fa49f192ea 0x9cc3d0856693e7) (w 0x63c1b185408f43 0x27de24c895c93eb 0x278a4fcc3630741 0x19bc30b49fb87b6)) (q (w 0xdb416846178a52 0x27f630a83f286db 0x24224ffc1dd04f1 0x193a500c3970722) (w 0xa5c23383f30c62 0x5544c04a0385ae 0x135409784e89303 0x9da503c4cb140b))) (q (q (w 0xa3c1684a0983ba 0x1956141865485a3 0x194e2e086530925 0xe82505c02b13c9) (w 0x5542864a0d86d2 0x283e0ee855d04fa 0x9f413c81310315 0x19ec50785669423)) (q (w 0x283e33d85610cca 0x9ea509c23b04f1 0x281a50ac17f0492 0x12644cf4a0785d6) (w 0x2866271851a942f 0x143250dc5470ae9 0x111a2d7c2730b5e 0x80c2bc4a1d87b6)))) (q (q (q (w 0x16e02d8092943f 0x1a22510c40912a1 0xd8c1f946898666 0x28962d586609447) (w 0xa9c513c3790759 0x13b424d847a9453 0x16142ca4a2b854e 0x28be0c4827a945b)) (q (w 0x146a518c2a708f5 0x1e92519c51d058a 0x115c30547a589e6 0x18843474a358afa) (w 0x115c2654621852e 0x153251cc4f3146f 0x6ce2b085670366 0x10662e786350831))) (q (q (w 0x158627082e70995 0xb822e7c18904f9 0x49a170c31b004a 0x121c282850d060e) (w 0x14162d58656824f 0x165231ac28d0745 0xa9c1d64a3b8b06 0x120c15f847c947b)) (q (w 0x28dc18589ba947f 0x17ec1394a4188ae 0xa241bb89aa9487 0x291e49b8448948b) (w 0x288a524c377080d 0x16144c94a23859e 0x293614b839e9497 0x17613c805d00ed)))))))) (q (q (q (q (q (q (q (w 0x28a2472c8e5148d 0x126c4ef4a29850e 0x14b2527c28509da 0x6840ed4a5186c6) (w 0x29562758a3a94a7 0x207a52bc5831309 0x17440824a5980be 0x184441f41058b86)) (q (w 0x195424a42e185c2 0x184610182768ba3 0x34232ac13700a1 0x296e23e847b002e) (w 0x15d24fbc4ed13ed 0x158252ec1dd075e 0x128c14545618b06 0xf5c1e7828a94bf))) (q (q (w 0x298e014811694c3 0x267a518c49f1461 0xa2a532c47b057a 0x9f21f3c3e707be) (w 0xe5c47d4a678426 0x29ae24c89a314d3 0x1e4e1c8830f0f25 0x29b614384a311f5)) (q (w 0x342537c4e10a31 0x11fc00980e303ae 0x6960d2823881a3 0x23ea538c4f308b5) (w 0x29d61438a73858a 0x1122522c5831489 0x11aa53bca490f82 0x7f42ba4a79890a)))) (q (q (q (w 0x29f60e0855694f7 0x29fe25580ad0aad 0x29321b3c36706d9 0x24dc537436d86d2) (w 0x29be349836c949b 0x148253dc55314f5 0x293a540c4e50302 0xe2c1ba4a838586)) (q (w 0x2a1e1248276950b 0x28c2544c1a1131d 0x169a518c45709e6 0xb3c3314a8b8b8e) (w 0x262617289888cc7 0x18a41cf866307e5 0x138414546638c3a 0x13e4154847a951b))) (q (q (w 0x2a461c58636951f 0x15d2549c12f022d 0x17042ed4a958aaa 0x1264069416982d2) (w 0xeec1d045c1894a 0x2a5e27c8a3a8bb7 0x289a54cc4f51475 0x2692150c2870542)) (q (w 0xe4454849a589ea 0x2a6e15183229523 0xca2428c4f910a1 0x5942d54a9d89f2) (w 0xda43314a9f82c6 0x2a8610182788cc7 0x23a2551c21304f1 0x121424048e98616))))) (q (q (q (q (w 0x2a9e2a8853c954b 0xc3428c4aa986de 0x13bc24c880f1557 0xb941914aad8682) (w 0x22d61a088b4955f 0x1a52558c02b0655 0x6dc0d14695861a 0x2ad60e082789567)) (q (w 0x23c2555caab13bd 0x12744ab46958d2a 0xca415f89de956f 0x2aee18588f89573) (w 0x110255ec2830ce9 0xaac1954abf8772 0x40e08184ba9583 0x276a54ec2ab1539))) (q (q (w 0xb243df4ac38afe 0xac17b4ac588f6 0x128410a8578958f 0x2b2e188828a9593) (w 0x2b3625082050ae5 0x11042b3850304e5 0x16d431e879f0bf6 0xe7a281c7cf0d1e)) (q (w 0x1eec2b34acf86d2 0xfcc42683a48f77 0x2b4e400822695a3 0x76a56ac57f0b29) (w 0xe5c1454ad7831e 0xb5c4fe867895b3 0x2b6e2d9822693fb 0x146256ec5e703a1)))) (q (q (q (w 0x210a56fc28b062a 0x126423d4ae1832e 0x2b9619f88f695c7 0x29f2573c2110af1) (w 0x29f62ba8279072e 0x155a574c4cf0b11 0x2bb62b98aeb8726 0x76a577c1c10ae5)) (q (w 0x19c4034af1834e 0x2bd6009800495e7 0x41e2d385cd020d 0x49418283870361) (w 0x22e046808b01b6 0x1ae2046c1f70e19 0xf437440db80c6 0x6c60148004824b))) (q (q (w 0x1c3441883cb01b5 0x115c26a40db8872 0xe1e0bb8150860b 0xd0e195834305ed) (w 0x17360ab815b0b4d 0x2bde21184210515 0x137a57cc58113b9 0x7bc1374afb8606)) (q (w 0x9044f941ef847a 0x103c49449f38b6a 0xe4c1c5853c9253 0x2bfe0bd814e95fb) (w 0x54a580c45715f9 0x213a4b0c96101aa 0x238a427cacf06d2 0x229c0a948e38722)))))) (q (q (q (q (q (w 0x293447b4b0382a2 0x541584b0587b6 0xc2417b4b07857a 0xda44eb836c9613) (w 0xfe4426839e86db 0x275e0cf8238909b 0x11220d9cabd0365 0x83c13e4abd869a)) (q (w 0x2c3610482789617 0x5f44f34b0f8496 0x2c4e12582789623 0x13c02880eb0581) (w 0x2c5612580b08583 0x121c3d04b17849a 0x1ec423547a182be 0x39c06a47b18ace))) (q (q (w 0x28dc22b8a049633 0x67c2a9853e940b 0x8e403f8118946f 0x2c76062814c9637) (w 0x2c7e12482470161 0x89a590c0b302a5 0x29a42b84b238476 0x23ec53f890894d3)) (q (w 0x29fe1a3832291f7 0x184a294c66d0a51 0x135c28545c38b86 0x19b6097814e8c27) (w 0x2c96055816f10f5 0x20c0098a3b1605 0x2c9e44e8081000a 0x19a23f4c7e90fe9)))) (q (q (q (w 0x2082594c89d1202 0x208c139482183ca 0x1fc44c87d89657 0x2c0a596c7190106) (w 0x5400989151182 0x207c460c00300d2 0x2cb410f8b27165f 0x14f40dc81a29663)) (q (w 0x2c241944b338a8a 0x2c0a59ac9151613 0x1652581c1530052 0x208c13744c98992) (w 0x163c2c5824103ca 0x245415489609047 0x1ac002802b0052 0x2cc43ec88c1166f))) (q (q (w 0x23065938b2d043e 0x1512593c1550295 0x6e42a24b3186e6 0x151259cc3730a7a) (w 0x2ce61b98b390346 0x230646084fd1651 0x20862c7858b1041 0x2cba59dc4f1029d)) (q (w 0x2cbe59484fd0106 0x2cda59ec1e51655 0x13f4597874d00d2 0x2304217842d1652) (w 0x13e455888989183 0x1f6444e8b298552 0x1c5c41186da965f 0x226441e86c300f2))))) (q (q (q (q (w 0x2943614b3780c6 0x1a40318b37167f 0x1bc43ad87d90176 0x2cde59788cd1182) (w 0x9ea5a0c06b0fb1 0x163c0aa813d1646 0x145444b827a9647 0x2d0e267881309c6)) (q (w 0x2c8c0a180ff0ebe 0x50a5a2c7170b1e 0x13d4591875f01fe 0x11345a24b478b1e) (w 0x241c558828d08da 0x175c3db8803168e 0x7740e885e30bbe 0x1e437880bb0b1e))) (q (q (w 0x2d1638b802b0052 0x17be0a185ef044d 0x25c43af8b4781fe 0x8ec42181970ec6) (w 0x2d1413e827902aa 0x1a444c883d0e2e 0x1c0c05d8b370e72 0x1bc459788cd1682)) (q (w 0x1f6444e88c10b1e 0x25c45a3876a8de3 0x8ec42181970ede 0x163c13e827902aa) (w 0x2cb446086f3113a 0x2d0a3b1c6f1085a 0x13d44b8890708b6 0x50a3b7c02b0052)))) (q (q (q (w 0x1dbc3b580ff1646 0x178c2ef85d71006 0x1fc3b181dd03a2 0x1a40028b2d00f2) (w 0x117c44e87d90b1e 0x1bc421686f30176 0x23345a087051182 0x1d8e378842d165e)) (q (w 0x2ec36e80971045 0x14362870500f2 0x2cb4034806300d6 0x1bc421686f30fb2) (w 0x23343b187391182 0xd3c35446f1965e 0x1bce0af815d0eda 0x207a2f0c58f0bc1))) (q (q (w 0x19c40f47638556 0x135454984ca8edf 0x208e15484828fb3 0x20d407f82411155) (w 0x22762c7858b0106 0x177c2f088031645 0x20d439c81d101fe 0x1d44041889d0176)) (q (w 0x165427a84f90ea6 0x1bbc33486f10b1e 0x1dcc04c842f1182 0x3fc05d85ee8bc3) (w 0x13e441a87530ea2 0x20c11d815509ea 0x17dc13c827d0b2a 0x19a4378858f03ba))))))) (q (q (q (q (q (q (w 0x1dcc21788c10dde 0x178403e86d88bdf 0x1bc402f86c10bde 0x19c3808773085e) (w 0x10bc3788081000a 0x178637889010ee6 0x204202897f0009 0x1bc42f086690b26)) (q (w 0x2ce2202c6f11202 0x58434f45e18afe 0x17de0cb852c8bdf 0x28b2334c32d0649) (w 0x228c29646d989ea 0x1bbe2ec81428a5b 0x273a378c1970399 0x5fc543483582be))) (q (q (w 0x22ae01e86a8913b 0x2b5a460c00300d9 0x16cc0a182230166 0x2ec3b448cd8bb2) (w 0x13bc1a38ab892ff 0x2ac07088ac939f 0x76c03380d3015a 0x112c210881c915b)) (q (w 0x10cc3b34a93888e 0x2b5e47484489573 0x1122546c8811519 0x10142238b2395ca) (w 0x2cbe15f82b0965b 0xac259bc2bd0561 0x2ac401488c110de 0x146259cc4fd0006)))) (q (q (q (w 0x13525a0c4ef0946 0x1aba186c4cd061a 0x14325a1c745007a 0x25fc3824b45866e) (w 0x2d1e1d389ea92ff 0x68c041853d15fa 0xb24255853f015a 0x2d2604189ea8347)) (q (w 0x68c2b980830fcd 0x2bf429e8b470a7e 0x13320d1c9931332 0x1e225a3c4eb09c6) (w 0xac1794b4b8b3e 0x2d3e03f8898969b 0x68c29f85750fce 0x13cc48482871692))) (q (q (w 0x2c40878b470b2a 0x15d44a487e7036a 0x16420d1c53f0346 0x1ffc1fb48c99192) (w 0x1ffe2c7858d081e 0x1ba24dcc2611371 0x8044dc883904be 0x52c27d80d49073)) (q (w 0x4b402f89b9829e 0x92441c8201041e 0x1ba241cc7ef04f6 0x97412f87ef02d6) (w 0x17c41e4b498402 0x20e45a4883b16a3 0xff41c683789073 0x1f8e27887e29077))))) (q (q (q (q (w 0x1f8629f89d50fc1 0x5425a4c4f10299 0x17c2e54b5389e2 0x20e403086fd04ba) (w 0xb5c19a87fe8b97 0x20e60b78b528fff 0xab23eac7d50e21 0x115c2414b53947e)) (q (w 0x1cbc14b872896ab 0x2d660dd823896af 0x2d6e07480e30299 0xdd2467c79f119d) (w 0x8bc0a54b5d871a 0x2c962788b2496bf 0x3a45b0c0e302a1 0x2d660da8b5896c7))) (q (q (w 0x2d9607480e30295 0x96412b8b510df5 0xcf43a245cb8b96 0x103c3734b51866a) (w 0x1b4c3ff871696cf 0x20438e87130d3e 0x1c623ffc00500fe 0x1842e54b69907a)) (q (w 0x24ae2c9892a8b97 0x1ada5b5c4fd029d 0x1f525b6c6e50796 0xcf431d47d58fb6) (w 0x1f6e01e87128c77 0x1bf231dc0a30c75 0x2dbe3eb871104ba 0x1c3a5b8c2870855)))) (q (q (q (w 0x1c945b9c25d00d6 0x2dde16b831a96eb 0x108c22483130125 0x2dee014811a96f3) (w 0x2d944dc4b7d96ca 0x2dd65a78b7496ff 0x2e0639882590e11 0x2e0e10582110161)) (q (w 0x1d9a5c2c03d0d39 0xf439e4b8796ce 0x122c3be46a78d4e 0x13b422c448b8a96) (w 0x24c4215454b89d6 0x1c3a5c5c4471713 0x2c25c6c6f904c2 0x2e460748b8f8256))) (q (q (w 0xd25c9c44f0e0d 0x2e5602680530626 0x9e25afcb5f04f5 0x8dc0a94b97848e) (w 0x3340a94b998b2a 0x164c1188b5a9737 0x1cbc12c87068463 0x1b4412c86d496b7)) (q (w 0x44e27b8112973b 0x1a0a5cfc3af0895 0x111c22483af065a 0x163c204840f0e5a) (w 0x2e7c3964683852e 0xc6c3c883a3065a 0x18bc3168619104a 0xb5c14b868307ee)))))) (q (q (q (q (q (w 0x13ec376873316b6 0x1e4609d858f09e2 0x1e440098b991719 0x2d3c39480830e56) (w 0x1e465c6870f04b2 0x2e04089c0130225 0x2e345ce80050f22 0x9e23c8c07f00f6)) (q (w 0x164c3d9824716b2 0x2d7a5adc1530296 0x2d6c11b8595028e 0x1fc5c680050026) (w 0xda44fe41478f22 0x163c394872b0e6a 0x2d6e1428b708f23 0x25025afcb870ee5))) (q (q (w 0x84413e4b7196b6 0x2d761fe8b5c9703 0x30e0b980c30295 0x16142c0845d08f9) (w 0xd4c1ac828a971b 0x2e7600981509733 0x1344267857d08b5 0x15d416489ac9743)) (q (w 0xa1c4d749ad8ae6 0x26be4d685570726 0x10fa5d1c28906bd 0x121c2834ba58666) (w 0xe7c414831a974f 0xa1c49b8a4e9053 0x232e27688ca949f 0x12645d4c4ed0a35)))) (q (q (q (w 0x148427684ac9757 0xcb44de4bad8a3a 0x2ec649b8444975f 0x2e2a5d9c35b0515) (w 0x119a5dac447072e 0xb2425745298a52 0x2ee62b780f1176f 0x1e925ddc0ff096d)) (q (w 0x15325dec2c9057a 0x127c1454bbf8cee 0x6c00c87b49783 0x6e277851e8033) (w 0x94612880af04a5 0x1e32129c203150d 0x1dca3dac7730b32 0x80c0ed4a879236))) (q (q (w 0x13bc27c84aa9787 0x16840f289f0978b 0x1ee432f4bc7814a 0xda456847b9889e) (w 0x1c8c1e086ba95a3 0x1c341e086b89793 0x2f3612e870e9797 0x52a5e7c2c5095d)) (q (w 0xd825e8c27d03ae 0xa45e8817902ee 0x2f3403589e51672 0x2ce61d789310896) (w 0x2d6a5e8c10b17a1 0x18fc12585950802 0x2c4200c1fb04f2 0x2f4e13c827d0262))))) (q (q (q (q (w 0x2f46058816b17a1 0x2f4c0fd8067000a 0x2f341d784471672 0x9f40e087de9673) (w 0x2f4e101857504f2 0x2f561dc83c10d89 0x2f5436683bb0ee1 0x2f5e03587568d9b)) (q (w 0x1b063a783cb0d81 0x2f4c3668bd700d6 0x2ce65e683af1672 0x5c45ebc1ff04f9) (w 0x2ce65e68b3917b3 0x262c2a884a71399 0xeec39b872d0aea 0x1ac0d387290782))) (q (q (w 0x129e05683af03b6 0x81439483c10e6d 0x129e06084a716ea 0x2043c883750a89) (w 0x1cc422c859303aa 0x2dd40028605031a 0x5b41b082870e5e 0x52c27e86ed09f6)) (q (w 0x19c002810b02a6 0x10240eb832d1072 0x2c42258931088e 0xeec39b872d03fa) (w 0xebc5ba87290782 0x111c1628ad8831b 0x20e62bc844b1262 0x1cdc3968bdb8aea)))) (q (q (q (w 0x1ac39483c10776 0x2ce435e84a7031a 0x97c12b821f075e 0x145c59d418d979a) (w 0xd82253c2c50956 0x146a59cc2870512 0x15125eec16f0cda 0x163c3c889fd06c6)) (q (w 0x1d5a3c8c72b0e52 0x1e0a3abc6cd0d82 0x6e40ed49fd85ae 0x21be27d886e97bf) (w 0xafe1d682bf055d 0x63612f818d0df1 0x36a5b7c06116dd 0x1c1405881c10aea))) (q (q (w 0x5c413c83af00c2 0x2dbc2e5827d02d6 0x97412f821f13da 0xb1c00e4be1831a) (w 0x1740b8817717c7 0x2dbc225844704fa 0x2f844f685cb00be 0x97412f821f075e)) (q (w 0x4340a7418d831a 0x172e08a814e84bb 0x27b614286070ff5 0x223c2b983931519) (w 0x15f40d14a8d8af2 0x2bc411681da8347 0x2dbe0738150845b 0xa144e74be181da))))))))) (q (q (q (q (q (q (q (q (w 0xa1417b8794939f 0x2f9e252888e97cb 0x17425f4c4fb0b29 0x5fc05845d1851e) (w 0x2c25f6c18517d7 0x2fc60be8bef8306 0x2fce22483cd1039 0x62a5fac8f30895)) (q (w 0x238a5fbc9371732 0xc7c2024bf987a2 0x2fee1d38a84863f 0x158251cc57d1471) (w 0x15f4580456189d6 0x272627689c89603 0x2ada360cbd50d81 0x15fc5984ab789da))) (q (q (w 0x26ae2c189aa9663 0x2aba540c3551501 0x160451b4aaf89ea 0xd1e1a38b40946f) (w 0x2c72506c4331419 0x164c5c64b1d89f6 0x208e27c88229683 0x7ba33cc4350cf1)) (q (w 0x16745d241ef84ae 0x172e27b85ca971b 0x29ba503c583140d 0x13ac5824a6f886a) (w 0x258627e8960960b 0x20d2502c57d1409 0x2ac5f3483584b2 0x174614b85d0974b)))) (q (q (q (w 0x248a33ec5970cf9 0x167434449238006 0x29062be8a408d13 0xdb2526c4eb1499) (w 0x10cc426436d886a 0x2cf612c8b3c909b 0x2f1a414c4371051 0x15242454bc784b2)) (q (w 0x152612d87a08917 0x280a3d0c5a112f9 0x165c5074437886e 0x233612f88cc92fb) (w 0x176a4adc59b12b5 0x10cc56745db885e 0xa861eb82a09407 0x281a507c4311719))) (q (q (w 0x13cc5024a0789ea 0x20d62cf8834940b 0x24b2344c4310d11 0x13cc520492d886a) (w 0x213e219884e9483 0x1522567c43315a1 0x165c09345498b3e 0xac1ff82f6824f)) (q (w 0x27542ac853e95a3 0x2e362b7851a8ab3 0x2f560a580131371 0x82c5f3caef04f1) (w 0x1e9422b899c97fb 0x267622784688f4b 0x9da5ffc0030109 0x11d458c4c01843a))))) (q (q (q (q (w 0xcd435a4c03802e 0x7ec0584c058e96 0x2742604c1ff180f 0xa142734c0b91ee) (w 0x54406080b089cf 0x3244738004981b 0x13c4607cbcd02a2 0x304e14b846a9823)) (q (w 0x53c06481150009 0x27840a84c1582a2 0x305e12f86f893c3 0x9f413d824d1811) (w 0x30466088c169833 0x1df24f0c4ef13c1 0x21ea60dc74b052e 0x307627880cb0182))) (q (q (w 0x9f2273c4e70959 0x19ac1274c1f8406 0x87c0e08c1f0faa 0x7f44d64c21979a) (w 0x211c0a8866b049e 0x2f34608821f0faa 0x32c4d6424f9842 0x2f3460f824e9843)) (q (w 0x154c08580b0849f 0x3040648c21000a 0x30440eb8151029e 0x184410f87d502a2) (w 0x1cc2127cbcd049e 0xe8c60a862311da 0x1cd40c6858f052e 0x32c39780b3049e)))) (q (q (q (w 0x87c3ea8bcd02a2 0x1ac394424f84ae 0x2f3412b824f11db 0x2cd45f282b0849f) (w 0x1401685a497cb 0x95c127872700d6 0x54406480cb029e 0x32610f87d5179a)) (q (w 0x324127cc1f1799 0xb5c34183f68193 0x1e404086d50e56 0xe8c30f884b0b1e) (w 0x1ac3948005052e 0x13dc397873100ce 0x93c3ea86ed09f6 0x97c10f858f0192))) (q (q (w 0x3265e68257031a 0x2f3416b876f0e55 0x13dc398825f0dda 0x93e12b821f0faa) (w 0x209a30fc76f1799 0x1cd41b1853d0a8e 0x187c395836d109a 0x164c39b818d0b1e)) (q (w 0x13ec3978297124e 0x97c376821f0faa 0x2f34476824f04ae 0x26436a424f84ae) (w 0x87c60787d486db 0x304412b8733049e 0x131c22e40c98192 0x11f451f84ae849f)))))) (q (q (q (q (q (w 0x7fc47f80b08c3f 0x2f3413e827b123e 0x27945e648278192 0x23b6335827a909b) (w 0x23fe3be84870f19 0x209c0eb827d0191 0xd8422240c9979a 0x209e1438289071a)) (q (w 0x32612f80c90df1 0x28e4016812b022d 0x774509402d8dea 0x12562828494822f) (w 0x8b2282c4770a7d 0x13fc42d4a1381c2 0x303e01389229473 0x237a608c4990ae5))) (q (q (w 0xa4c1b548df89f2 0x305657982548527 0x1bb439389071099 0x2792611c25704be) (w 0x5dc35184fd120e 0x2f3419e83331846 0x308e1968c170192 0x13c00f82cb0895)) (q (w 0x1c9c19b86a102e6 0xac013806111d6 0x95c3968003065a 0x305c61180c9179a) (w 0x12ac57783ea984b 0x5c40fd840104f2 0xa44378bd10722 0x112c224806b00c2)))) (q (q (q (w 0x5c419684ff179a 0x32460b884d184a 0x1cfc27e89068803 0x5dc20086a9066e) (w 0x305c064884d184a 0x1cfa200cc23065a 0x24a5e8c6a9066e 0x181422e405980b2)) (q (w 0x30960ce81da9847 0xc36266830d09d1 0x309e3ba84870f01 0x5540c6858d0ccd) (w 0x1eca333c4010192 0x30ae3978c2983f6 0x1b5439586830f21 0x249c39880790102))) (q (q (w 0x54c30285930dda 0x30ac42681d703aa 0x100460b825f10de 0x2c40958b750e52) (w 0x95c0748bcd03fa 0x2d4c24141d58192 0x30a40ea87368d07 0x305c0648bcd04ae)) (q (w 0xc17785a483ab 0x1ac50585a48f23 0x1c9c426c9e50006 0x95c5e6825f0dda) (w 0x6342c7868484bf 0x4544f246858802 0x133c44186128ddb 0x20a41cf82cf0c46))))) (q (q (q (q (w 0x16542be887508b6 0x1a1439884f70dda 0x97c5b98729052e 0x6342c7858d08be) (w 0x305c0648155179a 0x97e12b872b0802 0x1cbc4f2802910dd 0x305c5e6825704be)) (q (w 0x9e212fcbcd0ede 0x21a413c46138c7e 0x5ac0588be70956 0x97c0ea80c902e2) (w 0x1a165e68c1709fe 0x2f4c13c82c915dd 0x7545e680b10d0a 0x305c12f817102d6))) (q (q (w 0x15f422c41d58192 0x7543c646858a82 0x1bb616b83f883ab 0x19c0028ab11835) (w 0x305c06481490196 0x18741d1828d179a 0x6360c6858f0cca 0x16340c688ff0a19)) (q (w 0x7542ad840102aa 0x2f3460b80c90196 0x6365e6806b0eb2 0x2f3460b890d13c9) (w 0x199c0ee8613031a 0x2f340ea8c170192 0x30ac309440184be 0x97c5e6825709f6)))) (q (q (q (w 0x100424380c9182e 0x227c058461383aa 0x76c12f817102d6 0x63412b80c91856) (w 0x10042438bcd182e 0x309422e440183aa 0x14058860503f6 0x63430984010c3e)) (q (w 0x19c12f816b02e2 0x2f3427f81d50ab6 0x12ea0c6cc170192 0x95c39c41d585ae) (w 0x63460b80c910b2 0x6360fd82788193 0x7a12bc10d1691 0x5fc129425f859a))) (q (q (w 0x2bc4b1887e84a7 0x10062c08238859b 0x23ca309c1a10fc1 0x121c5a246678846) (w 0x2a240708a529053 0x66e0cd80b090b3 0x9da43ac38f0aad 0x516123887f028a)) (q (w 0x1c0243fc4f70b29 0xe5c47d47019796 0x23ee00b8328913f 0x134a486c4f115fd) (w 0x10024b1c4d114e2 0x2a7c30644018342 0x29c61e08a0c9417 0x2bfe16282c30af1))))))) (q (q (q (q (q (q (w 0x223a21bc369086d 0xd2c28f44e789ce 0x2bb65768a1e96a7 0x5c458e4b73894a) (w 0x15cc575857896eb 0x1725e5c2110942 0x2f3613e844701d6 0x1e9e0f683c10f4d)) (q (w 0x73a571c59315c5 0x112c2024bd3832e 0x305e1e9844a97cf 0x2cae2c7858b1655) (w 0x1bfa612c1ff0161 0x1a7a615c7410176 0x6145c04c2d8fb6 0x12642768a5a985f))) (q (q (w 0x23e647c897a9863 0x1ac6358803d0e8d 0x1a5a326c0bb0c99 0x1eba619c09d0132) (w 0x3243784c358b32 0x1bbe37785908de3 0x30de38680bb0ef5 0x6a61cc4ed08f9)) (q (w 0xb0c3c7401b869e 0x3243d4478f8576 0x30ee455873e8f53 0x74a61ec15f04e1) (w 0xda42fb4c3f832a 0x2f6e1f28bda8bef 0x1a6e46b869b0e65 0x1e1a46bc0bb0ee9)))) (q (q (q (w 0x27c2620c59f0b36 0x5dc13d49f183ce 0x311618f85949887 0xca2623c17d04f5) (w 0x2074152832510c2 0x218656983f6854b 0x26824b3c3c712cd 0x2405f49a1819a)) (q (w 0x7842d540bf8286 0x172405f41e183d6 0xbb457a40bf8b4e 0x312606485b495a7) (w 0x1472625c3e50ae9 0x2b6c2c84c4d86ba 0x313e1a6844a95b7 0x314622384211731))) (q (q (w 0x314e4f786070896 0x258400180171669 0x27541ba4c5582a6 0x27ec49b4c578a8a) (w 0x316e278859498b3 0x274a62ec0c502a1 0x82c2ba4c5f867e 0x82c5894c618aa6)) (q (w 0x31963ab894e98c7 0x181a633cb990895 0x63c3d44c69867e 0x31b63ab87aa98d7) (w 0x153a637c40f07e9 0x151c52843838706 0x287650e8a468a9f 0x24a528c40518d9))))) (q (q (q (q (w 0x11242024093872a 0x226e064889a872b 0x111c22483dd1731 0x31c60cb87a898db) (w 0x2d8a639c8c10109 0x86a63ac27d09e2 0x82c13c4c7796c6 0x32420789bc98f3)) (q (w 0x31f605d81d098f7 0x11a423682b3092d 0x13841aa89c88567 0x220418a828a892f) (w 0x32411348818a3a 0x20e641c8c4a844f 0x9e2182c57d0609 0x2d44504c7f8fc2))) (q (q (w 0x320607b80fd0172 0x232606480ff1191 0x112a641c57d1889 0x108c47b4c8591ee) (w 0x14ba643c4490896 0x11441c1c52b0706 0x169c2d585c70cee 0x322e07b81429913)) (q (w 0x14724bbc0c912ed 0xd742244c8d89d6 0x22061c88880991f 0x1a0a648c2131895) (w 0xa426a4c9388ae 0x4ac09a84d0992b 0x147c2728a5e89a3 0xd545d944e58a3a)))) (q (q (q (w 0x150a5d9c4e514bf 0x6744c74c9797f6 0x2d2660e8b489933 0x153260ec44f0a5d) (w 0xe162b18567070a 0x137a2b1ca2509bd 0xd6c28f44df85fe 0x32456d435b8936)) (q (w 0x6dc0dd81da8937 0x22de16b88b6944b 0x89a060c0c115e1 0x314256dc0ff0b66) (w 0x326e4f78c8711ee 0x11241a988f7088d 0x108449b8c86993b 0x32861ac87f0993f))) (q (q (w 0x2c2546ca8d0a35 0x2c5a651cb17188e 0x329613c827d0306 0x80c24c8179131d) (w 0x426084888e994f 0x1e22461c15d1185 0x5b40a74ca9867a 0x32b614b88189957)) (q (w 0x32be09c81311755 0x2afe3c68c05157d 0x2d4435183330d5d 0x32c6250848096a3) (w 0x32ce2da85fb1111 0x32d634e81e50d2d 0x236454808d0d71 0x237645488dd0d79)))))) (q (q (q (q (q (w 0x1e72477c8ef0d41 0x38452d4cb782be 0x61e0c380b09973 0xa345014cbb8302) (w 0x32fe19987ae997b 0x1832660c30f06bd 0x2bc220ac417082a 0x12642bc4417818e)) (q (w 0x33164c386269987 0x26f442582fb07ed 0x263a17dc40d0d1a 0x1f2c3c4419b8336) (w 0x331e00e80768f97 0x27c2459c8b30f01 0x32da664c59b02be 0x29c34c4cb78b3e))) (q (q (w 0xd9c1fa4ccb813e 0x154c2ba436787ee 0x2ec6094ccd841a 0x79c1dc85669827) (w 0x25d41364ccf8b42 0x334601e86b492eb 0x7042ba4cd38e96 0x27ce04f89f299ab)) (q (w 0x2c266bc4e11391 0x14ba10ac20d042a 0x27ca66cc19706d2 0xcb446a49f38b42) (w 0x146c09c888e91ab 0x33762a98c1099b7 0xe8a66fc5530ae5 0x32f2149c3a10526)))) (q (q (q (w 0x22d466b4cbd875e 0x12642bc83df07ce 0x4e428d4cd7840e 0x267605d899c99c3) (w 0x14fa671c4871825 0x16743c44ce58382 0x1c7c07f877e99cf 0x2b4057818a99d3)) (q (w 0x17be2f7871e99d7 0x33b63a281610d45 0x1dda677c249188d 0xf2c3a44cf1852e) (w 0x3246164cf38d7e 0x1adc051869899eb 0xf2c3c64c339866 0x2d7c4a74cf78d9e))) (q (q (w 0x30142204cf98872 0x1b3c1dd875899f7 0x33fe0be80b099fb 0x2e0267dccf719f5) (w 0x294c5764d018306 0x7fc05680e101da 0x31965af8c649a07 0x1b1a3fcc1ff0ff1)) (q (w 0x26436b4d058776 0x28c3674d078d7e 0x2643714d098d6a 0x341c3448d0b8d96) (w 0x343e5128af09a1b 0xc043cf83890365 0x1a3c243867d0676 0x184a0d9cc35129e))))) (q (q (q (q (w 0x27744af8a890a96 0x13cc516467d8b02 0x14cc1d389d08f3f 0x15cc2388542874f) (w 0xeb42b4847a9513 0xea423a8a1e88f7 0x2f0c544853108f6 0x120a1d3c3a70b26)) (q (w 0x14d44e881d90752 0xe9e2c983a70a76 0x164c0bf8ce104ed 0x14d665486b488f7) (w 0x24fc654cb1504f1 0x131626288e09a23 0x1e0a689c3330e95 0x203a68ac72501fe))) (q (q (w 0x1efc5e78a2915a6 0x187c1548a8f158a 0x105e05684168f7f 0x66e10182530335) (w 0x2b4063822d13b9 0x8b60ff818504ee 0x94e0ff80ad16e5 0x1a7a514c4870f75)) (q (w 0x1c8c38d871f0c76 0xaa427c87c28c77 0x80c1d389dc95a7 0x61424e888e874f) (w 0xea44a1449d8156 0x126450f4943802a 0x26be4d78af096e7 0x952462c4871189)))) (q (q (q (w 0x9f449f81831932 0x69c4c74af184f2 0x1a7c46486ac9933 0x34660ce80b09a2f) (w 0x15624b5c3af12d5 0x294c4af82cd08ee 0xb363cf85810342 0x1d6223bc17d00a1)) (q (w 0x346e2da8639157e 0x1d6268ec5350f5d 0x348668e8d1f8772 0x2fba691c0270099) (w 0x9e413e82470492 0x13b424e8d1097df 0x15441f44d259366 0x2dcc60883a71506))) (q (q (w 0x10e463243a79366 0x15fc6928c331a4f 0x10e41d3806b13ba 0x34960648724874f) (w 0x61405843a7874e 0x9e413e824d1a53 0xf43a04d2b9626 0x345a697c6ab1a5b)) (q (w 0x8ec0c788f511b6 0x674058817f0c22 0x4ec4d98d2b115a 0x2d7c5d74d17874e) (w 0x345c2c9857f0a3a 0x2c40bf86110272 0x22b40ce8c330872 0x2ebe1d3813b1a56)))))))) (q (q (q (q (q (q (q (w 0x349a68bc06b1a35 0x345c2778ad500d6 0x2ebe6958c33175e 0x2eba457c0ab115d) (w 0x22b40ce88af1a4a 0xe9e09d83a71a56 0xaf446584bd15c5 0xe4c03583e915fe)) (q (w 0x3192457cb731822 0x10e44ee88af0b06 0x8b46888c3300d6 0xfa2457cd25074e) (w 0x2b8c54183930752 0x232e22e8b731822 0xc9c176c2ed13c9 0x346c3d7832d16e7))) (q (q (w 0x344461984ed0eae 0x22bc465822d0b12 0x1ac21c83a713ba 0x198c389422d9a4a) (w 0x1c8438b8715007a 0x1ac67c80c90d3e 0xebc28b843d0c72 0x2d7c13b89d10ae6)) (q (w 0x2c4c0db887d1866 0x4ec1298c99131e 0x13ac11683a70872 0x3262129c9930b06) (w 0x198e589827d030a 0x30cc0358d251a4d 0x264c2c182530cc6 0x94e11683a70276)))) (q (q (q (w 0x33d4390cc050f5d 0x145c2ca858916e6 0x27442b983af0a22 0x32640db82770372) (w 0x4ec33188ad1162 0x30cc67b87208a23 0xcb467b87ae915f 0x13bc47a858916e6)) (q (w 0x14446928c33115e 0xe9c09d86631866 0x1d52116c22d04a6 0x1b8a129c6cb0776) (w 0x1c521d3c699067a 0x3472288c6bb0776 0x8b40358c3319fa 0x1d5c68e422d95e6))) (q (q (w 0x8b2331cc330872 0x127c1f4422d9a4a 0x29ec2b98a890716 0x15fc28248af833a) (w 0x2d7c344450595aa 0x270448348cb8872 0x232c68384f9010a 0x2d7c3ab8d271a16)) (q (w 0x22bc2828d250872 0x28940e088ad00d6 0x5f40c48255033a 0x10e409d827904fa) (w 0x2ba2282c22d15e6 0x279427480810056 0x11cc1f485950512 0x15cc035849f08e2))))) (q (q (q (q (w 0x28940e088ad0aea 0x62412a8a63036e 0xfa6550827d02fa 0x1b3c4a780990dcd) (w 0x349421c8b5f0eae 0x19c03580050102 0x8b42828af307d2 0x253a116c13b0872)) (q (w 0x18411643e99a1a 0x11ce31d86ba845b 0x30cc39280c91a39 0x18ee01585a48a0b) (w 0x9ea456ccf51a35 0x2c4457c17f19c2 0x144163801e9197 0x3243dd404d809a))) (q (q (w 0x9c67f804c9383 0x2ba60338a89800a 0x1ebc33d88d50f19 0x23d445648d58b6a) (w 0x2dce1268864915b 0x7fc0fd8baf8162 0x2c40bf88d498cb 0x7fc0fd84390eae)) (q (w 0x8041018c331a4a 0x319446ac22d03ba 0x3386035822d09da 0x1d5c67088070a09) (w 0x80421c806700d6 0x8b2282c22d0406 0x164c46a4c6598ca 0x80c6328c33115a)))) (q (q (q (w 0x198a456c22d0402 0x22b423980c915e6 0x8040ee850500d6 0x132239c22d0406) (w 0x2ba42394505826e 0x8b410081fb03fe 0x1acc01e8748845b 0xc2e1858ad088e7)) (q (w 0x1a6a079c0f304bd 0x13b44b2425f8276 0xc1627983048cc7 0x8a2112c0c90449) (w 0x32411142298192 0x1a6e27d87ea8447 0xd6a3f5c43516ed 0x10b4637435b89da))) (q (q (w 0x22b627e8b34885b 0x1e423d2c4f30f49 0x2b45e5479189ea 0x25961078bcc91ab) (w 0x211a218c43112cd 0x1294653484789f6 0x2b462cb8ba692cf 0x2312444c25b1111)) (q (w 0x160430948c58b2e 0x209e1c588268c27 0x230a430c0c910c1 0x98466448c384b6) (w 0x1936130864c95d3 0x2bb212cc25913e1 0x3243ff49f18406 0x2bb60558b7c8fff)))))) (q (q (q (q (q (w 0x2afa152c2870549 0x10cc149442f885e 0x10ce27a88bc8527 0x2f4a45ec4fd0651) (w 0x16642184abf8192 0x27a621a89e88863 0x230a53ac2c314e9 0x7ec0a248c38b36)) (q (w 0x9662cd8258828b 0xa9259ac1811765 0x13f45f242a58006 0xd9e21a836696ef) (w 0x34a221ac2871745 0x285413c827d048e 0x27925beca151812 0x8b61168ba380fe))) (q (q (w 0x9f450882471425 0x340c0584a1384f2 0x4bc0584ba7848e 0x2f2e07f849a9767) (w 0x2f3634f80a30d75 0x2f4e356803d0e85 0x1b3a5ebc18317ad 0x201c36e4be58782)) (q (w 0x31be116877298cb 0x2844070822b03b5 0x76e09d827904fa 0x1e8e2b3832d0f45) (w 0xa2c0b083c1137e 0x1ad4367878911fe 0x77403d8b710f1a 0x31bc49c808303b6)))) (q (q (q (w 0x19c15641db8eb2 0x31c0768b7108fe 0x9f450889db00f6 0x1e7c22e80831426) (w 0x112c4df83ea855b 0x13e40eb847c9427 0x2dc42578a1306c2 0x117415681ff00f6)) (q (w 0x24e404181db0f3e 0x76e637813b00c2 0xab649c83611425 0x1d9c53880c90d25) (w 0x3052257c6cf0e4a 0x9e413e813119d6 0x2702349c13b03b6 0x1b3c39288ff0782))) (q (q (w 0x27063c4878d0eb2 0x1840ed869303ba 0x30565e487148d27 0x276c156880716e1) (w 0x19c030876f0b12 0x12be257878c994f 0x1d6427985950b06 0x76c3498ca700c2)) (q (w 0x2fba0edc78b18de 0x76c6778bd7180e 0x1a4e68a849a83b7 0x1e2c257c4af0eb1) (w 0x19c40f806103b6 0x9ec0fd8bea83b7 0x76c3fc8bef84f2 0x2df403084ae994f))))) (q (q (q (q (w 0xd2c35844af83b6 0x2c45898b711426 0x1fe413e8131095e 0x329c63781db00c2) (w 0x1df42428ba8895f 0xf040648a6f0f76 0x1b3c392876710ae 0x4e45b8878d1426)) (q (w 0x1d6427f80b116e6 0x7740fd82750f16 0x76c5be80610ff2 0x12ba358cca718de) (w 0x76c358827d0312 0x14841648a1283b7 0xf442b44af8896 0x13fc5d4c6b50d63))) (q (q (w 0x76e3b781da994f 0x111a664c8ff0f75 0x112a049c4210126 0xf745234ce18c0e) (w 0x244450943dd888e 0x291e0988ba69223 0x2e9e05680ed13e1 0x248a67acd1104a9)) (q (w 0x146058b990062 0x80c2ba83db10ce 0x289424f80cf18de 0x6dc4c781c10ae6) (w 0x4c45238a1119ea 0x80c13e8ba71542 0x15ca018c1db0276 0x80c0db81c112ce)))) (q (q (q (w 0x27c424c8c9898df 0x291c5d3803118de 0x76c1018aa104fa 0xa5c3ae40318276) (w 0x30220edc3a3141a 0x112a200c4010256 0x2f9466449119222 0x2e9e3ac878d13e3)) (q (w 0x1eec24286350901 0x1d6434788250782 0x1ad401e874b09f2 0x3fc37780b30d9e) (w 0x1e245d387830f1a 0x20a435f46358e4a 0x1cea5d3c6970d8e 0xf0435287511052))) (q (q (w 0x16d43328ba71992 0x25c45a186a588e6 0x5f469286351332 0x8042008155180e) (w 0x24f413d827903ba 0x27e42a146358062 0x24f45f786349053 0xb3616688588c6b)) (q (w 0x21663b588c90e31 0x18d413a82cd0e49 0x233249ec13b0062 0x324466c5911a2a) (w 0xb340aa823b127a 0xc431a813b04ea 0x265c11d8c6a927b 0x25c45eb8c2d01c2))))))) (q (q (q (q (q (q (w 0x18d413a82cd127a 0x2bc24cbc13b0062 0x26644cb8a1115e6 0x4ec13a82cd127a) (w 0x302249ec6350062 0x9f439289978492 0x1324fcc635127a 0x1a4c4fc4af180ce)) (q (w 0x8ec49e827d132e 0x2bf422546938c6a 0xd8c226832d0c16 0x220c1cf89950a1a) (w 0x19ec340861d0c8e 0x1c4c24382970ace 0x1c643918bc90e36 0xf043d1460b8e2a))) (q (q (w 0x1d6436788ff00a2 0x182c06486a50f1a 0x7741168c07026e 0x9f44cb820103fe) (w 0x15f44b88635127a 0x182e01886931332 0x121c14b813f0f61 0x1c8c5e4871b0e26)) (q (w 0x27c43ac413f8e2a 0x32413e820103ba 0x1acc09b8af08c8f 0x58409f86470162) (w 0x7fc0ee891f0c16 0x24f413e89970402 0x1a4c4cc89710c6a 0xf04310413f8062)))) (q (q (q (w 0x1b2c3bb87450192 0x4fc3c387550e3e 0x265c349899912e2 0xc449e827d0402) (w 0x4e4186413f8c6a 0x284c1a587da82c3 0x6744c78a4f00c2 0x4c40c480b10d3e)) (q (w 0x8b438c863504fa 0x4fc3fc867d1366 0x111a186c13b0062 0x11642c98afd128a) (w 0xd2c616460b90f6 0x2c409c84af06ba 0xc340fd820104ea 0x19f431a822d0e32))) (q (q (w 0x4ec018813f0ff2 0x32411d88cc861b 0x26cc31a827d02aa 0xc409f87f90cfa) (w 0x20a2310c30d0276 0x2164528818f0a8e 0x20943b8874f0d82 0x24da323c0c90d1e)) (q (w 0x301c09c84af0c16 0x4fc3fc80311366 0x18d431082750402 0x8ec11684590c8e) (w 0x4ec3fc867d0c6a 0xc34018813f1366 0x12be310820103ba 0x2f2c3a983c10d91))))) (q (q (q (q (w 0x22bc3c684850f76 0x8ec25784ed0162 0xc409f89b30ff2 0x7ec0ee830d0192) (w 0xc631a86210402 0x4fe06584fb0c3d 0xc3638a83b90e31 0x12be3a883c10d8d)) (q (w 0x1dca305cbe50eb1 0x188658f8d251a42 0x21ea31ac8490df1 0x30a413c44e789ce) (w 0x3092323c171163e 0x247c13d827d0492 0x191e01886f90c8e 0x188433ecc330ee5))) (q (q (w 0x5c461482790f1a 0x21a40c6462182ee 0x6360b581710162 0x1e32310c0610c41) (w 0x1d5c69287891992 0x32c27d814c8d03 0x774100812d0d02 0x247c13d827d04aa)) (q (w 0x30a465446218c42 0x30640b581710c42 0xc437c86470c42 0x112c15e88bc8c43) (w 0x2d14196874b1426 0x1ad4332848712fa 0x34940bb87890b6a 0x188401886f902aa)))) (q (q (q (w 0x1be40c6877d0c8e 0x18863c6860b0062 0x1de2258be300ed 0x1e22310c0610c41) (w 0x191c4e046819992 0x188413e820103ba 0x1654127814c8c8f 0x191c09f80cb09f6)) (q (w 0x1be4310827d03fe 0x247c058413f8062 0x1fe437c81790c43 0x4e40968b488c8f) (w 0x191c0bf827b0df2 0x9ea09fc031027e 0x9f2200c2790802 0xb362008997059a))) (q (q (w 0x184c2ac814514a5 0x6842c082cd124e 0x13dc4b7414592be 0xb363058a288343) (w 0x3492200cd1f0ee5 0x211a2acc13f028a 0x6cc3be418d831a 0x4fc291878d0ee6)) (q (w 0x182e3c487570ab2 0x1b9a309c9e70161 0x1dcc367809915e6 0x1694413460b8c16) (w 0x150c040802b06ea 0x7040ce80050c86 0x5dc0b5825500ce 0x68422c827d04f2)))))) (q (q (q (q (q (w 0x4fc01881450df2 0x77416641458c16 0x15643c6877d028a 0x5c40b58b14828b) (w 0x184a166c27d04f2 0xb340fd81ff1852 0x1e2401886f9028a 0xb36126882e828b)) (q (w 0xdd45428287198d 0x18fc032854315aa 0x9e40e0819d037e 0x80413e817702e2) (w 0x514100827d106e 0x1be40d0818d08b2 0x139a032c13f0062 0x516278888f16de))) (q (q (w 0x13c40a2866d1649 0x26cc01886f902f2 0x18d209fc13f00ca 0x194018813f09da) (w 0x13dc516403180d6 0x13dc0b5825c80cb 0x8944fa83f4827f 0x112a0a2c5ed0c52)) (q (w 0x6361e88b710f1e 0xdcc4d588f3055d 0x30605680c08403 0x1efa12ec4f71475) (w 0x13e4547882301ce 0xdcc2bf840681cf 0x156651e828a89cf 0x2c4a2d2c171108d)))) (q (q (q (w 0x4e444b460b83f6 0xc3618687228c27 0x1a0231ac17104f9 0x7dc2a4463f99ee) (w 0x1a4e05186a08cdb 0x1b3a352c83d1a49 0x1ce431f871583ee 0x1aea31fc0310d4a)) (q (w 0x2d7a352c711014a 0x10e44a7874f80f2 0x4d44434753800a 0xbbc0a78ba1064e) (w 0x18fa3d1c4f7022a 0x1e4371463f80c2 0x1efe09082268f63 0x1f62349c6930d79))) (q (q (w 0x1af23ecc2eb09ea 0x1e436a80610132 0x208e03587588fb7 0x29435b48278772) (w 0x1843ed8079013e 0x1cac37687268fb7 0x6ac50546ed8e62 0xbec3d4833b06fe)) (q (w 0x31ec216826f129e 0x17ec120840f13e6 0x3243e786310b6a 0x6ac03c86e48357) (w 0x1fc04087230eca 0x18fc3c380310e6e 0xbee30a87ea8357 0x1b920d5c1ab0009))))) (q (q (q (q (w 0x1cdc0d5809f100e 0x1d1a0d5c0310c7e 0x96c659437f852e 0x18fe1b48c1c8c2b) (w 0x122c139812304dd 0x1eac2fd840d0f16 0x1ce42da894f0f76 0x20a6277832a8917)) (q (w 0x28341d1837f0ef1 0x158c094849a86ff 0x7c40fa844f1776 0x122c3c187390efa) (w 0x19643928d150f16 0x7c64a7840d0d1a 0x280c14683291835 0x1ebc312832d0f16))) (q (q (w 0x1c9a245c3b90f9e 0x22d4191477996ae 0x209c0f88766905f 0xc441e87d50df2) (w 0x316a0f8c1ab09fe 0x6ac0f8883d0b12 0x22ec00241f1903e 0x13ac22d8585104f)) (q (w 0x1d9a424c1f10356 0x6ac27587590916 0x1ac4248d2503e2 0x116c2c188268917) (w 0x6ac0f884eb0916 0xee43ea875283e3 0x18ec3ff448b8eb2 0x1403c8029121a)))) (q (q (q (w 0x18ec390475389e2 0x1d4c0028029121a 0x1d641dc848b09e2 0x1ac41e81ab0062) (w 0x26cc0d5448b903e 0x1a5a0f8c1f10916 0x12245c0a7014a 0x7c601881f10fb6)) (q (w 0x1c86393844f03a9 0x332c36a809d0d41 0x1f5617188f68ea7 0x17fe39285ff0dcd) (w 0xdbc1d5881d0645 0x7dc2d74323880a 0x20b405845af890e 0x162c2d747db8f66))) (q (q (w 0x15444c6458f8b1e 0x1dbc03588048b5f 0xba617484068fff 0x12413ca7506c1) (w 0xba417a482d85de 0x2126223840485d3 0x2afa42cc88b1135 0x163c383486983ba)) (q (w 0x163e3ff870b0d72 0x1a72445c89f1211 0x1a5a092c6ff024a 0x2fe4202489f8136) (w 0xe565f38395123a 0x15fc144837105e9 0x233647e8448917b 0xe561ca8815080a)))))))))) (q (q (q (q (q (q (w 0x1afa49ec07d0dad 0x28434c497d8782 0xc7c1934997812e 0x1014225844911d2) (w 0x227c35b4395872a 0x1abc05086ca913f 0x270654e80048d5f 0x20544f3c3d10895)) (q (w 0x214c40ac405072a 0x10143f88911072a 0x2caa40ac815072a 0x1ffc38686f7186e) (w 0xe544f384048def 0x205618f881490a7 0x13c02981330069 0x214e429893a806b))) (q (q (w 0x214c40a83ff0649 0x101422582bd1282 0x15c00c4395872a 0x150a00cc07100e6) (w 0x15441b785750fce 0x1c624c8a6480af 0x126461c80e11749 0xf4c40243ff9862)) (q (w 0x1f9e1ca84050896 0xe5422583e11199 0x26c21cac7e7080a 0xdbe1e989e306de) (w 0x13e44e38abb0645 0xe542028443068a 0x16040c785fe8647 0xe341cb89450a86)))) (q (q (q (w 0x10141a2881d15ee 0x2841918459072a 0x17fe3ff806f011a 0xe54202834d0d69) (w 0xe5c2a145ff8bfe 0x249414587e7871a 0x17fc39c831f12be 0xcfc3ff832308b2)) (q (w 0x24741ca8405068a 0x311441e8588863f 0x1b3a18fc069063e 0xc7e18f832380c6) (w 0xe5419f88f31091 0xc7e48e831f080a 0x1d622ffc8f3088d 0x263218fcab9063e))) (q (q (w 0xf4c1c68397138e 0x205640e8447100b 0x24741ca834b068a 0xc7e202831f07a6) (w 0xcaa424c11112c1 0xc7c3ac485385ee 0x2336480831f9572 0x9f413d821d112d)) (q (w 0xe54408840492c3 0x2336466893a931b 0x101418f841b101a 0x2332406c395061e) (w 0x2156202839510aa 0x24ee13c823b1135 0x23643be87631589 0x7b455f85dd0cf6))))) (q (q (q (q (w 0x1e2c39286070d9e 0x111c1d7878d0e1e 0x164c2bf858708ba 0xcfc406831f0ffe) (w 0xe5420288cd0696 0x2cb23b1cc4510aa 0x1d8c18f88cd131a 0x1d8e03e880a863f)) (q (w 0x3112406cc83063d 0x215618f891d0b06 0x1c6a466c38d055d 0x2ec05c80b51142) (w 0x162c4cb8821167a 0x162c2c786f68b17 0x1ce408e808d132e 0x1be4409888704be))) (q (q (w 0xa401087a31742 0x271c1d6831d010a 0xcb440e8af7071a 0xd341a5831f09ea) (w 0x1ffc55c8759068a 0xe54202844310aa 0x215419f85ff0d9e 0x2ae43ac8395080a)) (q (w 0xc741e98814863b 0xd141a58ab90eb2 0xc761ca840510aa 0xc745038a9708b5) (w 0xd2c19f831f101a 0xc761ca840510aa 0xc7442a86d9063d 0xc7e3ac8063063b)))) (q (q (q (w 0xc7418f8a591571 0xc7e12c878c863b 0x9ac1cac8710e49 0x17740e5870e84d7) (w 0x7140c7826b0bf6 0x205c0a980b10166 0x1e412880290fc6 0x4920e2c7d704c6)) (q (w 0xc741ae81c5063e 0x1be40ae86b4824b 0x227a0e2c155029e 0x71409281cb932e) (w 0x864014807906ba 0x1c22092c08d04c6 0x1be445980ff04b2 0x63c3f3847902a6))) (q (q (w 0x1c944388225044e 0x164c13985fb0bda 0x31042c087d70afa 0x57c3c441c5863a) (w 0x8660aa814f0df2 0x94635d80970da5 0x714128887112e9 0x2340928c410432)) (q (w 0x1ac15783ad0fae 0x2ed4031838d0732 0x1e40148b5b1716 0x112c2c085931132) (w 0x5e439c4125863a 0x16d20e2c029029e 0xd746694219863a 0x1c7417d89e884d7)))))) (q (q (q (q (w 0x1be217dc7170e26 0x1bf20e2c1c504d6 0x334c37c440591ba 0x1e222c7c1790b17) (w 0x27a43b345b58b2e 0x212c2eec7830e96 0x7143c685b50d1a 0xeb414682fb0192)) (q (w 0x226403c8b8b071a 0x15f42c98409024a 0xc74225832d0b02 0x15c429983ac824b) (w 0x15a0e2c2c50576 0x15c41d6846f00d6 0x2ed41c6836f0b5e 0x4940e28af70516))) (q (q (w 0x15e2c0844b061e 0x24b2092c1ed0d91 0x1e444c41c586c6 0x15c17dc427058b) (w 0xdbe07880b080af 0x1c3a299c62913d1 0x5540358739063e 0x164c22183d31102)) (q (w 0x17ea18fc31d00ae 0xc7c3b945338a66 0x7dc299826e863f 0x1b3c57b885d10e2) (w 0x10243c487390f1a 0xf441ea83d30192 0x15f402b87830ece 0xc7e18f874b0ee6)))) (q (q (w 0x1b6a299c31d121d 0x1b9a2d7c6c3012e 0x1b3c57b85ed812e 0x1dcc39c83d107aa) (w 0x163a18fc057063e 0x164c22188810312 0x15bc1f6458f80ae 0x17fe0588b13161e)) (w 0xc3c4ae8881030a 0x109c2128b73050a 0xe442be85930b1e 0x18fc31f00ae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(7,109962371203209),(12,46524764912514075155380630838504005649),(13,1085495067438088337),(22,73450951463264431780536494),(24,1116998822741934174),(26,7674764354758795935880),(38,6494010602255776055430),(43,75869061293853182468481230),(44,8117414168678488023180),(45,66498742345067553988214924),(46,8154433764214355206280),(50,15772115119),(56,616566986126441793166587379918),(59,557138306461838821665126088838),(69,47189460052425859839010432891090108445),(70,1116992773347090489),(72,71939388256781089298251974),(73,1013427026764472460),(84,222104838832168),(95,50180425800181033961131493015947657256),(96,8929061902373466005673),(97,788223404620783751),(100,516155),(104,8560329705973257543854),(109,1116992769656299574),(114,1080959577744744497),(115,74962330121229603585056975),(121,128103306305670),(128,32340684347767820887670790),(129,13355924648406880313355),(130,32038452888361113923944458),(131,32038674276311596202786826),(132,596759038655941527363042795691),(137,129205167054983),(139,12952510521),(146,8633760840166997958711),(147,7464226349789387355817909219360840),(159,129205569708205),(162,8377254210081223112728815457501243),(163,12550848575),(176,619042563973584676605262274730),(180,33851841631294956146851856),(195,1085466478122467473),(198,1094498418939207836),(205,616566985831122729758635704488),(208,16309379247),(209,9187577560622870315190),(210,75566792796825545340256426),(213,614090803521052000414520320094),(216,1400966),(217,21270102386405180730519206564052058144),(226,63775559833090302382039102),(229,702645114417717281),(234,13355924648408021327914),(237,846820508149126330986011484239),(240,1842038771873669164),(247,96718788228419618550841369),(248,614087779472288341232139903070),(256,601709891971112877298493800648),(266,136901614207129),(268,27717009470),(270,1116994424628682904),(273,1414163272303001642),(274,172627352576050),(275,172627352576042),(276,172627285393450),(278,7121267441558950232111),(280,9261116808148521705641),(295,138004951490731),(296,6862891440529069260833),(297,8855401009271242760281),(299,8892389086209204658342),(300,4464535439940503601184),(302,15772377263),(303,1080969473349263407),(309,1085491219281854511),(321,222656742391880),(329,846782120068758970748452814854),(336,9187568539678377894089),(338,1013429776818970759),(342,614090803336724210853124178064),(343,8486475169637500305608),(345,891425031574052344718489354278),(351,8597218685024632193230),(352,936858134101762188),(354,1761437),(358,106114617548957),(360,225331384385924658206408327174),(364,1071983718934585510),(368,55497418992198156086805039802011418694),(372,75566497793053148128592011),(374,120410416439479),(378,75566497793053148128592076),(381,123160135155927),(386,1094503917571096746),(389,15705284811),(390,9150593984536695742522),(398,95),(399,5091486522221597045789278536990779),(400,8818557095911009960143),(401,1761304),(417,589330188904010248930930598026),(419,1121528814205788361),(429,1085494517279621265),(435,104576326562183575608295430),(437,27506272503542194532073478),(438,7084252339176946802713),(439,128105521250476),(447,846824135369716860208856891479),(449,112443752355270242096021554),(450,931043344366741608341088698420),(451,1071962825931669649),(458,102265050898493),(461,9003002018100078502036),(467,8855139796093801996316),(473,1824024375511933004),(478,1013428677374484683),(494,132506252443801),(499,136903761952921),(500,39881018436209064592208930336062242878),(511,616566986126455306714852278446),(512,123159664599129),(514,9150449851754151936057),(522,1837521980522823709),(523,8929264565456276480169),(524,3431499767861029175324),(531,123160135155868),(532,106389641527148872540094481),(534,1558298803491717149),(535,871584748658430967627746304032),(536,12987052816778052313120),(537,129207314800838),(538,1008923428546789520),(539,2332742055024220950795652145274959),(569,1117005966950203439),(571,936854836976165004),(573,9261351020068693541037),(581,684626314707607585),(586,36271648864101102147436584),(587,9187564045425673085073),(589,576512433376944170),(590,8892402628897682235561),(595,8597218681173656813736),(599,8486466127797655748697),(610,9261323997923455459535),(612,130857655951531),(616,9224444022772263690413),(623,1639371844329496620),(626,75264524673627467636146349),(627,1094495670428688586),(641,21270102383924464616588045829473239072),(642,57128239009920278980599942),(648,7896044216647773003834),(649,9187577559523492823249),(660,35063091988392191936053318),(662,1878064824006098994),(665,23287824446),(666,131951059804241),(676,299615645461891771489036132384),(677,16175194339),(679,1666466566462398514),(684,8523368657785053659340),(687,911162559004888571988586995760),(688,1085496717980950733),(689,4132561606655254822952),(709,13825851536),(712,237503102304318),(721,213856219643910),(722,1040437629077020841),(723,213308745809960),(724,224851335921670),(725,224853617901608),(726,3449143),(727,8043483061248158343201),(728,1544768760807088178),(729,3547451),(730,16107184249),(732,3514649),(733,3547417),(735,3514653),(736,9187564044322335940742),(737,181972664418344),(738,220455571390504),(739,3187043),(740,3186983),(741,129204428857483),(742,1747432393037717551),(743,132504104665233),(744,297137346941367964621597106216),(747,3481903),(748,3547439),(749,1540284404713799705),(750,1558374128562061404),(752,8966135553749580988598),(755,3547447),(756,36269877760486248263516184),(757,3350841),(758,85766269313049),(759,8855274904080005603375),(763,111829918476942290041921591),(764,136355079839911),(767,4726356100380487093549789825269917),(768,2892097),(769,3547457),(770,129204361674891),(771,123709622419609),(772,132506252337354),(773,106115154485405),(774,224306009833544),(776,1121502422705299632),(777,1067457028019396764),(778,38689094508318756245340177),(779,1508769654561849426),(780,3481935),(781,3514703),(782,3383639),(783,74962256325246109491724454),(784,106114684649640),(786,3514711),(788,3383643),(789,34760011924705550136705079),(792,3514715),(794,106115221545129),(795,1058466873409683663),(797,8781686124661678628998),(798,3514721),(799,111829881547431942942285874),(801,73451099055210529446862992),(803,1085473625350701102),(805,3449191),(806,3837386676579871416367),(809,33853797224871843798024232),(810,936852638154465425),(812,3416427),(813,3481963),(815,233105055793214),(817,1085494518957400233),(819,1013431426757615773),(820,113813011087441),(821,130854568714413),(822,299615645461891771488432029721),(823,3449203),(828,100949254004974105169363023),(830,1008892088639684641),(831,9150593986187910349000),(832,5030631862442428786982154953801784),(833,71939609680763667063554182),(834,9003105609138784846002),(835,1253514),(836,4169401060405654708286),(837,3088727),(838,228707009282110),(839,230906032537662),(840,1085496717041328328),(841,7084234350619175419937),(842,614091106047884545614090428616),(845,1044962122311065775),(850,7084387477404552478753),(851,981897978128842799),(855,8855121781696299016225),(856,1013424822640042001),(864,1008923974476701785),(870,1117015863091470423),(876,15772278971),(886,856725237389638869256942272576),(887,38689094494803559316799526),(888,11437499272096421175334),(889,67707557569739948162424879),(890,1094504467595583658),(896,9150548930945954291766),(906,83571004416057),(912,7342742365850772844723108072390698),(935,123159933182045),(937,864776900026572833),(939,1117015867252736089),(945,986394433749975220),(951,1794231),(956,8486466157489234174016),(967,1094495120404390089),(968,1058472370632253579),(969,14832836817),(970,130855776895177),(971,1121520015226896537),(972,2941231),(973,9150621011627119288416),(974,38689094508322055652769824),(975,15772475579),(976,29319919527920163474620441),(978,73450914556265487358607560),(979,316949223900415307494430392345),(980,576512433376944178),(981,38690090862203211029659704),(982,194072393007166),(983,38689205319405182097276960),(984,131950724382748),(985,106114953126063),(986,16644833409),(987,3481959),(988,316947410622438425180156444710),(989,38690090808160015501213752),(990,12483764403),(991,1414190210405064749),(992,119311240405195),(993,1071976022554566854),(994,1071970524526633158),(995,116562259992721),(996,91277699689437103546294314),(997,792354165414479504619965112352),(998,8855419025868775497821),(999,235304079048766),(1000,4722789855323237048370),(1001,8855139778499468304443),(1002,9187491979034602627275),(1004,619041052373507220360624717962),(1005,8781519472781621002379),(1006,1071980420265459857),(1007,103915929870504),(1008,9224489063168194584754),(1009,132502896615594),(1010,132506923163821),(1011,1094498969097773234),(1012,316932297389292601654705995808),(1013,12322906976431257542726),(1014,1121523864993988761),(1015,106115288629401),(1016,123709018415257),(1017,132506252411087),(1018,96718788228420168709439520),(1019,9187577554574884929689),(1020,132504104657065),(1021,132506252411081),(1022,1896049531741986854),(1024,2842939),(1025,3416379),(1026,616566683415326501548989210824),(1027,1286278),(1028,851282596235452572),(1029,869296995013394588),(1031,1040449725382910154),(1032,1013431426891784399),(1033,131957301846209),(1035,130853629149353),(1036,13208332681418425950255),(1037,16778911919),(1038,123709286916303),(1039,1794182),(1041,1499222),(1042,3449175),(1043,75264561576121164908560528),(1044,132505044336838),(1045,792320313167227029267520159773),(1046,129206509461638),(1047,8892402616801443791046),(1048,9150593984536427307062),(1049,38689205292383034577305632),(1050,96718234826095207838384153),(1051,106114953125934),(1052,1121520016770400409),(1053,16242155731),(1054,1532038),(1055,213310893555784),(1056,1085473625686343855),(1057,270248416926646310),(1058,136355885326525),(1059,127005875372207),(1060,69520872422160890921574534),(1061,3416411),(1062,130857320439991),(1063,4243165518152600313926),(1064,127008023118031),(1065,71939720325195463877247114),(1067,123709084794958),(1068,1670898687700066359),(1069,106114751266862),(1071,136355549806721),(1072,28413151371721600211050538),(1073,123708951339183),(1074,132504104698029),(1075,1121520015226888345),(1076,1396217597028425783),(1077,1071974922975838415),(1078,9224362949183415115915),(1079,127005875364010),(1080,85766269542459),(1081,8929206021953145167936),(1082,134706416476340),(1083,13208413754460270542886),(1084,8634085096041432768608),(1085,74962293218737005958398120),(1086,138005152481459),(1087,16779141295),(1088,8892402621749917253808),(1089,3481969),(1090,9224444022772263788717),(1091,131957301846188),(1092,96718788228417968880746513),(1093,75264561576132710787383496),(1094,130307833077932),(1095,8892402628897749205164),(1096,72846562335904522965450921),(1097,8486484158686758821927),(1098,7084387452663326171179),(1099,851282596570955932),(1100,1761418),(1101,1414193508939948087),(1102,1085473625619234989),(1104,17833685210871661313736710),(1105,3416435),(1106,130855844044935),(1107,1053944579265749130),(1108,1116976274834137143),(1109,1008885487811289135),(1110,8634058125027579388042),(1111,1085498367650832557),(1112,8892199940523017183388),(1113,9150639005139001606187),(1114,132505379938511),(1115,109411771653779054783848495),(1116,1071985917823598731),(1117,1126030764498763915),(1118,8966171583096624423118),(1119,1071952929924366481),(1120,117659959230603),(1121,96718529974000387191210001),(1122,111225640025575111036100625),(1123,113643749955255696299327544),(1124,38689574254271261716135983),(1125,8892402627795620364456),(1126,69521389061617488475308232),(1127,15533261962349013303352),(1128,123709756735695),(1129,1085491220020134095),(1130,1121529363625943209),(1131,8634112112688173015079),(1133,13824811025),(1135,127007553347785),(1136,127008023109834),(1137,1013431426891849928),(1138,132506252443863),(1139,130853696299147),(1140,121510599155912),(1141,114363102478511),(1142,1071962825998852269),(1143,927847086018789423),(1144,74962293218737005958660296),(1145,123709622509772),(1146,16779190479),(1147,136904298930380),(1148,8154433776310325674119),(1149,1071971074416369799),(1150,123709890977992),(1151,136354877808745),(1152,1794263),(1153,8634112159971199967296),(1154,7969961829225159319755),(1155,130855844044939),(1156,9187577558973267247304),(1157,1121515066820534441),(1158,132502896590993),(1160,74962182479713672441225368),(1161,1013423729169449105),(1162,113813011087535),(1163,1085491219147604166),(1164,1013431426354913487),(1165,12885958753),(1167,12953493680),(1168,1080970025589129360),(1169,62871522186868501603516555),(1170,106115355820211),(1171,16040878255),(1172,38689205305894383349137437),(1173,1099011915781652655),(1174,38689574245281106435366974),(1175,15101239507),(1176,15101264077),(1177,9150454358654328406168),(1178,74960522097089059048620184),(1179,132506252378321),(1180,1117016417008984216),(1181,11585424574180468678711),(1182,120410348306460),(1183,12953518253),(1184,15101296841),(1185,14564311239),(1186,1126033512673812693),(1187,1058466322915647686),(1188,136905573990569),(1189,133056142303399),(1190,123709823754385),(1191,38689205319407381657403424),(1192,4722789871818260496446),(1193,8486331036855090684078),(1194,130307833176236),(1195,8892402629997260972201),(1196,9187564047074940551344),(1197,511837853857572882491191103420990440603673),(1198,8892402628897749573840),(1199,16309403835),(1200,74960522097089058780184728),(1201,9224462037722743783594),(1202,1013428676367556761),(1203,75264524651099022461124785),(1204,106115221495953),(1205,66801157997150336774029344),(1206,1035925232752582790),(1207,16309403883),(1208,16309379279),(1209,16779141327),(1211,576512433309761578),(1212,38690090763106424826773529),(1213,118761685926023),(1214,7600743172038122463310),(1215,8486511180284925698087),(1216,12952477745),(1217,128106058088617),(1218,16779141351),(1219,1950092727203282982),(1220,129206576603341),(1221,1121523865061089449),(1223,8486331036855090659496),(1224,75264487744112722557165768),(1225,16779190507),(1226,13208413754460270772294),(1228,16309379303),(1229,9224493566767821938869),(1230,108203104088588605979025455),(1231,71939646596776410226475208),(1232,8781690634858376061063),(1233,1121530463808970968),(1234,129206576603275),(1235,1121523865061335251),(1236,1058469621718966472),(1237,1058469622188753101),(1238,9187577558973266985127),(1239,616567288431679147526644490420),(1241,16309428459),(1242,1121530461929537689),(1243,74962293209729256948105416),(1244,6715407572583371309190),(1245,619041959436878880848242917580),(1246,38689205319407381120532512),(1247,15101239504),(1248,127007553347722),(1249,132505111486662),(1250,100949475365906288218857546),(1251,1040450275608510671),(1252,1121528814205984976),(1253,123709488259280),(1254,123709555376328),(1255,132506856317129),(1256,1121530462130938039),(1257,1071977121797759181),(1258,1126033512673747122),(1259,9224466514930870689962),(1260,38689574254288856049901630),(1261,16779108559),(1262,16779190503),(1263,8892402628897749467340),(1264,8892262994766024016047),(1265,9187573055923462799573),(1266,1499274),(1268,1558304301117038671),(1269,75566866831521262576779476),(1270,132506252288153),(1271,123708816728209),(1273,29319919406308679481688093),(1275,9187564044875917402320),(1277,9187573055923462873301),(1278,128648968003659),(1279,12953550905),(1280,9187559539076595622088),(1282,8966198612941531087050),(1283,8855495625552529318092),(1284,106115489988665),(1286,1540294300586934359),(1287,12987016787981905813536),(1288,8855306451275415355536),(1289,9150598488137800417432),(1290,132504104689837),(1291,616566986126441793166385987784),(1292,8892402629447505019053),(1293,136903694680181),(1294,136905372737756),(1295,1121523865061171383),(1296,8154037393015079321662),(1297,12766097270135124099163),(1298,103916131229862),(1299,8929206035155875692742),(1300,316949224232528776009641082936),(1301,1085494518957662409),(1303,132504104698001),(1304,9187573052624927908041),(1305,1085498367919333552),(1306,9150679564477508780242),(1307,1121529913046163637),(1308,132504104607790),(1311,1071983720075436198),(1312,73450951463264434129682638),(1313,124524082079557739037982752),(1314,8929282601297611768013),(1315,9187347847351838892209),(1316,75566792940958327749902538),(1317,16175161531),(1318,8892389116998885998797),(1319,1085496168560730313),(1322,16175161563),(1323,15772475611),(1324,1794201),(1325,71939646596776408078729384),(1326,136905572950073),(1327,132505379938449),(1328,136903762043084),(1329,102266259734699),(1331,136902151110809),(1332,1121529363693281496),(1333,9187568552323835470040),(1334,1121529364297220297),(1335,316947410474810426097557692478),(1336,12618117945200271351833),(1337,9187568538578664956105),(1338,136905439715529),(1339,619043167956802568013039190228),(1340,1612416766616059942),(1341,1121529912375042229),(1342,9187568541327712329912),(1343,8892402614052329169094),(1344,1085495067303846033),(1345,1085496168560664777),(1346,119861331804371),(1347,15033958529),(1348,7121253952753992081542),(1349,195166803951656),(1350,75264524673638461141811372),(1352,1058466323519676623),(1353,123709555335325),(1354,1121515068766748853),(1356,15772377295),(1357,8781690624962771632329),(1358,127007553347719),(1359,1842034374364004401),(1360,136902151209143),(1361,136902151209113),(1362,1071983718196101225),(1363,9224493566767822184658),(1364,9224493566767822201045),(1365,8892402628897749467339),(1366,9187564043225576104141),(1367,1058460275534569670),(1368,130855776862347),(1369,103916332564659),(1370,134703127920821),(1371,1085497268072095913),(1374,123709823770769),(1375,1396179110363332663),(1376,1071983718800375943),(1377,133606166716623),(1378,74962256325246109492125894),(1379,128657491853515),(1380,1121523315305160857),(1381,130306356682952),(1382,1121530463137489065),(1383,4243165518152533098566),(1384,13577348635934797389872),(1385,1040450825364340943),(1386,16309403867),(1387,1013429227130282184),(1388,134705007132872),(1389,1950117466550525999),(1390,1950092727270432806),(1391,72846562326917117336223944),(1392,517946946456313894),(1393,9261387053816065310918),(1394,1121520016837714127),(1395,1121523865061171369),(1396,36574175430877293685628960),(1397,134706416525492),(1398,1053944579802652841),(1399,1121523863249158325),(1401,1499293),(1402,1368202),(1403,123709890822301),(1404,133606837903547),(1405,1639371844329545772),(1407,136903225057464),(1408,1094503917571219669),(1409,1071985366658310310),(1410,9187564045425740357849),(1411,126458401571015),(1412,71939720325195463810138250),(1413,106114684625049),(1414,106115490029721),(1415,106115020071065),(1416,106114483200145),(1417,106115221594269),(1418,869298643475431581),(1419,106115557032093),(1420,1049465169229701254),(1421,75566497648920365718945964),(1422,1040428282691272873),(1423,106115557187752),(1424,130853629149223),(1425,1121520017039106255),(1427,96218677297201),(1428,15503909071),(1431,1049465171377447046),(1432,1094498968963571890),(1433,9224466535823135162550),(1434,9187564047073665196177),(1435,1035947225669755014),(1436,1080981022584717456),(1437,132502963740842),(1439,8043465016613079097377),(1440,1130531065322496166),(1441,1080977169931173935),(1442,111225898279992691517685777),(1443,9224457533572756381866),(1445,16107184193),(1446,119860593524939),(1447,1761467),(1448,1080977169931051089),(1449,8892402627797768069296),(1450,8966189605742276296870),(1452,1126002723596443818),(1453,121510666248348),(1454,14832812243),(1455,123159933321309),(1456,1071958427952341161),(1457,130854300278953),(1458,101716571013289),(1459,85768417288283),(1460,123154295685178),(1461,113811266068650),(1462,9150287705671201398812),(1464,123709689503900),(1465,132504104575133),(1466,1040437628540108969),(1467,579425459663930110099156189318),(1468,1013422628717961364),(1469,128655344107691),(1470,132504104689847),(1471,6826115059173484216454),(1472,136902151110825),(1473,136902151184556),(1474,819734302320672815),(1475,119857237205085),(1476,8302030248548211785884),(1477,1013429777423040668),(1478,75264524673640662379733168),(1479,98967926169768),(1480,101716906614955),(1481,8486321992267675230262),(1482,6494028618853308776584),(1483,106115422945461),(1484,123709286916241),(1485,1071983716652630151),(1486,130853696299143),(1487,15101198425),(1488,8781713157805858963626),(1489,1532087),(1492,1013424824788058159),(1493,1121528814205984944),(1494,74962293209714411527602344),(1495,1085473625149341853),(1496,1085491220020134100),(1497,130304208887976),(1498,1103505618395398300),(1499,1117024664621359272),(1500,131957033476281),(1501,13355929156955920621615),(1502,1094503917571219657),(1503,1837532977048485940),(1504,1121524415823773900),(1505,1121502422369714342),(1506,1076488417939357864),(1507,3579091724402445123609),(1510,6862873421734660751393),(1511,1117024664621293736),(1512,8265069165717538734161),(1513,1053955572166901807),(1514,819751900950118568),(1515,106115154387089),(1516,106115154436265),(1517,136904298659993),(1518,1085498367650685101),(1519,1103483076057931942),(1520,130857521504425),(1524,16779108527),(1525,1085473625149415592),(1526,132504104632497),(1527,1085473625686335656),(1528,106114953126033),(1529,1013430877001801935),(1530,123709488234700),(1531,68009899714159784504950952),(1533,14631510227),(1534,136904768495797),(1535,119859250954375),(1536,74960522106096258035064984),(1537,128106460790951),(1538,113259362132049),(1541,9187577550725185020087),(1542,8781474436785414463660),(1543,7674746360701721387147),(1544,1121530463808970936),(1545,108202698242195238399959087),(1546,9150548933144977547322),(1547,136904298914000),(1549,126457662332999),(1551,136902151168176),(1552,75264635363083714307678375),(1553,1089995916138823819),(1555,9150639029324163661929),(1557,8486430115490425069607),(1558,927843787483856943),(1559,136905372475561),(1560,75264524642109965081100456),(1561,702645114417979425),(1562,36573585135079581041541152),(1563,9150620988537844391975),(1565,1008919575893114927),(1566,792320314938127972792055226400),(1567,11437260581316103290899),(1569,106115489980561),(1571,106115489964177),(1572,227057741840443),(1573,1121530462734844057),(1574,8892402629996791070865),(1575,123709555335313),(1576,1013428677441200273),(1577,123705595469969),(1578,589330189346772639095532675242),(1579,9224466535823672262834),(1580,9187573055923462873297),(1581,16779190447),(1582,1071983716719780009),(1583,1071980421070840013),(1584,1121529912375124149),(1585,136902151151773),(1586,123154295685148),(1587,123709555376273),(1588,1013429227197423769),(1590,123709823328401),(1591,75264524470952838343073969),(1592,4722884448507866341431),(1593,8043744288724418265240),(1594,1085473624880963753),(1595,74962182299552093281050776),(1596,136902151209141),(1597,316941969976580762539573641245),(1598,11437445230550160171055),(1599,75567014405473850575257778),(1600,2176963526717933445159),(1602,136904298856652),(1603,136904298856605),(1604,7504788693721075031186426613301288),(1605,91276187042908412123127846),(1606,1085497268340654256),(1607,132506252443793),(1608,1121530462734917785),(1609,601710798849972047855851192454),(1610,9224444022773874507915),(1611,9003105606939157668018),(1612,599232499111769452597506064552),(1613,136904298438801),(1614,136904298954897),(1615,1121528813467705501),(1616,123708548259985),(1617,869293695404581009),(1618,106115221397649),(1619,1085491219281346607),(1621,1071952930192834705),(1622,108202661326189092844003375),(1623,1121528813870096557),(1624,9187550532425552830630),(1626,6715299469142836846608),(1627,34155622684767196247613472),(1628,589329584920792334981152489639),(1629,132503232192657),(1630,12618550336945597931607),(1631,316946805790553200696800821280),(1632,8265136755452319170704),(1633,1121528813870317752),(1634,1544768760739938342),(1638,1121529912375025817),(1639,113643491624268673533354039),(1640,9664323631),(1641,13825605679),(1642,1121515067156136117),(1643,75264524660127114047447193),(1644,111829881506892948957519927),(1645,8892402628897749311664),(1646,9187573055923462537397),(1647,1121529913448792245),(1648,123709018439833),(1649,886401642303803698614343491631),(1650,9224466535821725835442),(1651,16107184225),(1652,8855491099955487432747),(1653,1080963428250927248),(1654,8855364976073895190575),(1655,106115422855313),(1656,8855473044873370263623),(1657,9150512885652569923662),(1659,136349643186265),(1661,7140022261010161706786314215211040),(1662,117657945514073),(1664,136902151053457),(1666,8486186877131357364311),(1667,7600761203479598972961),(1668,83572548182049),(1669,8855139800492855271457),(1671,8929075414271926919334),(1673,113257281757265),(1674,128655343083563),(1676,1094475326778867880),(1681,96766755168392),(1682,1523775),(1684,1085473625149415596),(1686,1035941170838364177),(1687,1035941173657387055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564974,get4 s2564974 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564974 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c3c685b513b1 0x1d2c3c1831d0192 0xc7c3b9840907a6 0x25aa18fc0570afa) (w 0x163e18e891b0192 0x1b2236dcb3f0e55 0x1b6c4f48731014a 0x163c03187cf0c62)) (q (w 0xc7448d80c90812 0xc7c02b857d0e96 0x2dcc07685fe8b1f 0x15f42c9895d1102) (w 0xe44212830f050a 0x2c22ffc439084e 0x2c4436dcc631a02 0x2fc458580b08def))) (q (q (w 0xfb23d1cb11161e 0x2d4458887a30db6 0x3243d643ed8872 0xc741d783ed0876) (w 0x109c20485ff19ce 0xc7c21c8425050a 0x1c942c780570722 0x1fec57b40578b02)) (q (w 0x2774466842a863f 0xfb65ad80571262 0x115c18a89450855 0xc7c1f6458f9482) (w 0xa14143842487db 0x1b1405086a8850b 0x624028448b8916 0x1d2c0e282ae8bff)))) (q (q (q (w 0x324204878313ba 0xfb45438767050a 0x71602b899300ae 0x247c02a80ef0161) (w 0xc5c66981890b9e 0x11644a28425061e 0x2dcc4ee89b30df2 0x109c02b81c518b6)) (q (w 0x27643b5405587da 0x26da077c31d0e7e 0x2c20e2c30f062a 0xc3c2ff43ed98c6) (w 0x12944c545cf862e 0x28d45118a048bff 0xd6422546db863a 0x108c5e0857086b3))) (q (q (w 0x4b453147a38842 0x2bfc29b80d08f5b 0x3122068c49f054e 0x34422542a7863a) (w 0x108c57b87a30ab2 0x11bc29e40d18842 0x242c5c0453d8ae2 0x2fa406847a38422)) (q (w 0x212c36d878281a3 0x1b6e18e868d125a 0x12ec22689451399 0x345416b862f0cb6) (w 0x2d6c2c787830bba 0x1be43b3874b0812 0x1b6a3ebc21f17d2 0x15643c683630b2e))))) (q (q (q (q (w 0x1f5c210842301a2 0x1d9c06480570812 0xbec3a580550f12 0xabc1c689cc81a3) (w 0x1e32210cb5b05f7 0xb1421045598b6a 0x324510442181a2 0xabc6738363063a)) (q (w 0x34421082850ee6 0x26f202ac0550ece 0xa1433f40d1863a 0x2202142c0550722) (w 0x5c45c0442189d6 0x1b6e6178bae8cff 0x10ec5a88bf100a1 0x1f5e18e87cf0c7a))) (q (q (w 0x1ffe39e83330ec1 0x18d2406cd011945 0x233c0a2420f841e 0x25c13785fb0bfa) (w 0x1024438859b03ee 0xc7437387670192 0x8ec0c78c7e828b 0x12ec1138229089a)) (q (w 0x87c62d86f91a2a 0x16d434645fd8f06 0x212c2d9865b0bfa 0x177416b86330c5e) (w 0x1d9c3a580c90f06 0x1c3a2fec31d0f1a 0x1e240188a2903da 0x163c0e2877d0b6a)))) (q (q (q (w 0x1b3c0a287390bfa 0xf4433388f30f1a 0x15c20483d307aa 0xc7402a83af0192) (w 0x1b3a0e2c285028b 0x1ce40e283d90f42 0x1dcc1d780c90812 0xa1618e8055028a)) (q (w 0x10ec31c86290bb9 0x318c36d87890666 0x163e18e874b0812 0x339c2e78c5b0b15) (w 0x15e1d780570b1e 0x1dcc63189b30fad 0x1e4c1d780c90812 0xf442d458b862e))) (q (q (w 0x16742e784210d6a 0x1dcc3c9858b19ce 0xa140e280570e96 0x5142138773084a) (w 0xfd202ac0550722 0x5ec1ad4057863a 0x7160af826c828b 0xa1624586930e59)) (q (w 0x1e721adc7d30e65 0x166c39c43f5863a 0x2d3c39244218f1a 0x96c61e405580aa) (w 0x2eb44c18520884b 0x163e0f68c7c8b17 0x166e35580bb0d39 0x32c22e7c31d12a1)))))) (q (q (q (q (q (w 0x1ce22fec4fb018a 0x444002462f9696 0xe341c882ae8223 0x1ddc05d870a8c67) (w 0x1a4e67387728c6b 0x962347c31d0d1d 0x24844994259863a 0x1b6e18e87d08d3b)) (q (w 0x154157863306f1 0xe7e18e839e86f3 0x10f2220c31d0881 0xc741fb443d863a) (w 0xfce18e83f287ef 0x10ea21fc31d087d 0xc741d1443b863a 0xe9618e83a48747))) (q (q (w 0xfe21d0c31d0741 0xc7418d43f9863a 0x1e7618e894e8637 0x25e2214c31d0851) (w 0xc743d547a1863a 0x164618e85908f57 0x1f3a346c31d0d19 0xc7432f47cf863a)) (q (w 0x1f4618e89768cbf 0x1eba170c31d05c1 0xc743dc47af863a 0x1f4e18e8bc68f73) (w 0x21823d4c31d0f51 0xc7461a47d7863a 0x208618e88c8902b 0x1bba42ac31d18f5)))) (q (q (q (w 0xc7424d46ef863a 0x217618e89f28937 0x32da430c31d15d1 0xc74638489f863a) (w 0x6ce18e81b29193 0x1a02116c31d0459 0xc745144681863a 0x76e18e81da919b)) (q (w 0x1eea467c31d19f5 0xc741f447bb863a 0xc618e803087d3 0x18520f8c31d03e1) (w 0xc743764615863a 0xdfe18e837e8ddb 0x32fa0d5c31d0355 0xc7428148d9863a))) (q (q (w 0x140e0a786f8863b 0x129457348dd807a 0x243e1058a949217 0xe8248dc6250745) (w 0x9f22d8c58d0b62 0x325a48ec20302fe 0x15cc252891d1a32 0x19e248ec57f0406)) (q (w 0x186435a8073008e 0x189c311817b0b76 0x79432683a30df2 0x1ce0ce8c96808f) (w 0x13922ddcaab064d 0x154c05844e582fe 0x32ec35a462393d6 0x19363a586f9007a))))) (q (q (q (q (w 0x14820c3ca81030d 0x27ac2a985690c9a 0x164c277854b09e2 0x1cc023870e8c9b) (w 0x316c2be84590f06 0xebc3b3816f0162 0x1df43a582970d9e 0x21c43eb40478eb2)) (q (w 0x1e0c3928d1505ae 0x1be42ca857d0b02 0x1ce43738097008e 0x121425285690e96) (w 0x19344408519064e 0x2bdc36783151392 0xf841f288e911ee 0x10243c5844b07b6))) (q (q (w 0x11e60b8767143a 0x25143f385810f79 0x27ec2ba89b308b2 0x11c22189370aa2) (w 0x1482023ca1d0f16 0x1ce05580e912aa 0x3a647e83e10ff5 0x150a023ca1d008e)) (q (w 0x268c1c68459124a 0x11c5da8b8b13a2 0x1e2c2c0857d143a 0x242c058804716e6) (w 0x16543c5804718c2 0x2e22326c78b15aa 0x23f402a862316e6 0x164c277854b128a)))) (q (q (q (w 0x11c48587fb0c9a 0x2c2311c78b143a 0x27ac2a9856d127e 0x11c2ca854b185e) (w 0x188c1e983db0f16 0x202c0db8c968c9b 0x15a42b78af704f2 0x16044fb895d08b2)) (q (w 0x11c32685930afa 0x188c22183e10f16 0xf84471464d943a 0x2874311864d10e3) (w 0x143c4d382f48c47 0x13bc5d884450512 0x6dc64c42f589d6 0x29da0cdc19b131e))) (q (q (w 0x6f443a464d87a6 0x183243ac9a31986 0x20721e2c3c50792 0x15d21e4c345100a) (w 0x112a496c1fd17be 0xc1c285494f9102 0xce431c8665087e 0xcbc206843e860f)) (q (w 0x103608a886e865f 0x10fe0fe8bdf1821 0x256206cc0d90285 0x272409a895189da) (w 0x25662718baa92ab 0x125226ec0ff09b9 0x36405f449581be 0x25ae02f880681b3))))))) (q (q (q (q (q (q (w 0xee43e7863d0875 0x25a4058443b8b32 0x25d614683a292d3 0xb34631867f0161) (w 0x25e650f803092ef 0x1da4c1c6550161 0x8642fd498d80be 0x227e12d889e932f)) (q (w 0x1f424d3cb9900a1 0xaf44a349b181fe 0x7c439b42c38586 0x3240a38710928f) (w 0x26de06487111746 0xc2a4dec0cb0905 0x2736194832509ea 0xfe22e7c3690b9d))) (q (q (w 0x21642fb49d986d2 0x126458289a28bef 0x18b44128a0c90b3 0x1f543b3836907f2) (w 0x1d641d78047059e 0x18bc543842107a6 0x108447b8351064e 0x18b631784ef150e)) (q (w 0x1d9c4e48c1b109d 0x11c20488e3062a 0xf4c3ac83e1075e 0x18bc21088f706a2) (w 0xd44224862d150e 0x2a1c317842111ee 0x18b453488d28c5b 0x108431780470a46)))) (q (q (q (w 0xa3456747d5950e 0x23f416787670812 0x18b402388d3064e 0x128c2778a870696) (w 0x18bc21087590faa 0x2a1c277834b0652 0x112c54347d58c5e 0x2ffc06a484f8c5a)) (q (w 0x1f940a880b103fa 0x15d428b8cd30df2 0xd742c28a691292 0x29ac49b839715ee) (w 0x23f43ea862d0a46 0x18bc023884f06ae 0x26ea469ca870842 0xe5c22d88d30a26))) (q (q (w 0x11c2918a6b11fa 0xd443ea862d0842 0x18bc427893706ae 0x2a1c3168447150e) (w 0xa5c571877c86a3 0x1d64210862f051a 0x18ba289c7d50e96 0x213c3ea8a8704d6)) (q (w 0x2d8c5ee80b084d7 0x15c42aa826b0df2 0x213c49b84210c5a 0x1faa469ca870c5e) (w 0x1c3a30bc3690c2e 0x1c9405986f103ae 0x1fac3b3858702a2 0x194432785e70c36))))) (q (q (q (q (w 0x234c242851708ce 0x1d2c0ee826b0df2 0x1df42278513065a 0xd5c291845d142e) (w 0xd443c187d5109e 0x2a1c210862f008e 0x42c4f2870e83af 0x1c9437c80b1032e)) (q (w 0x14ac2c38cd311ba 0x19241b488a30ece 0x151c2aa84670a52 0x15d424284a50a2e) (w 0x1df422781d70af2 0x1d643168513142e 0x24dc1ab87d50e96 0x1174427835d0d6a))) (q (q (w 0x108431780470a46 0x16541a88783150e 0x1d9c196861683af 0x15c417a84450a8e) (w 0x164c316852314d2 0x1d643ea874b052e 0x1e0c276877d089e 0x18bc02381d709d6)) (q (w 0x1d9a135ca870842 0x111420488fd086e 0x113c13584850a1e 0x13ac536877d0f06) (w 0x1f543a581d709da 0x18bc02385230eb2 0x75e3168a870842 0x24dc4728a6b0c65)))) (q (q (q (w 0x148c0eb8a6d0696 0x10843168a87008e 0x18b4543844b0c5e 0x75e3188056808f) (w 0x1c7a135c3470d21 0xc31d42f5832e 0xd460cb85b0868f 0x10121abc1290f7d)) (q (w 0x10241f94405811a 0x10de5cc84488843 0xe92287c2191485 0x265c137451386d2) (w 0x5c00188528a53 0x185200bc4ef0b82 0x77436d45b18142 0x143410c86648b83))) (q (q (w 0x143c441855e8c2f 0x434655455f8cbe 0x18be31283a48c5b 0x143a324c5e70b21) (w 0x14b4346464f82be 0x27b457b83dc8a5b 0x1a460dd8aee8ca3 0x2fa23dfc20b19bd)) (q (w 0x196c32f47d58b02 0x193e2cf864e909f 0x2d0422e80e314b5 0x1642469c5930b0a) (w 0x110246ec1dd15ba 0x250414548e38666 0x22f655e894d117a 0x3172329c0dd0ca5)))))) (q (q (q (q (q (w 0x5e459d494989e2 0xace0e482b2932f 0x1eaa4ddc61b0f9d 0x339458d49e783da) (w 0x2bc2c084eb0a96 0x42459d419f833e 0x21cc376410989e2 0xda416b83f890e7)) (q (w 0x27c638186ff0e12 0x27ce06481470df5 0x27d61d883b70c19 0x1c342cb88c70e0d) (w 0x19e64dd8678918f 0x256e2fd867b12b5 0x27e613d8b9104f1 0x3524fdc2410935))) (q (q (w 0xfd240bc153102e 0x11c1fa4a0382ce 0x2816131809b0482 0x282e14b891b0f9d) (w 0x11221cfc36b073d 0x112c5838a1f939a 0xea450f4a2189f2 0x23a250fc44b1442)) (q (w 0xaf61938329057a 0x11a510cc870ab1 0x16044694a23927e 0x28a62c9815291a7) (w 0x313a516c1c11841 0x213c25d4a35857a 0x28ee15e8448909f 0x1f424c3c9870b21)))) (q (q (q (w 0x57c0a14a3d832e 0x2a84523827c9483 0x5d458e4a438406 0x241c01484a694a3) (w 0xfe2253c0ad13ca 0x13841354a5386c6 0x28ee51d87f284d7 0x74252dc2eb1929)) (q (w 0x1e4c4404a6583ca 0x2a062bf8c9694ef 0x18fc39d4a879336 0x1cf43a387430e82) (w 0x21e643c8768951f 0xcaa54ac3bb0d2d 0xa5c2894a979612 0x2ae62c28b468a27))) (q (q (w 0x1f3c4dbc25b136d 0x94c3b64abb808e 0x246e48d8aba84a7 0x342567c1db0e79) (w 0x57c39c4add881e 0x2f443b64ae38f12 0xea41584ae796a2 0xc017804c95d3)) (q (w 0x2bbe0bb827c805f 0x278c60883df042d 0x2bc2768b350aa2 0x31644aa42178156) (w 0x7f60fe8cdc95e3 0x6742a98c9714f5 0x29ee1dd83a2833b 0x71c0a3c1471a49))))) (q (q (q (q (w 0x3245d186ea95fb 0x244a374cafd0dd2 0x1a440698ceb08ea 0x202c0568a2518de) (w 0x1c4c00280790056 0x2da4550827d148e 0xc410180c900ce 0x26dc2c6822d0b1a)) (q (w 0x1ba657e86e913e6 0x1ac4f2840d0f21 0x2cdc1c987c2881b 0x13f425389790ae6) (w 0xc410189e50006 0x13f40bb88e68727 0xa4437863a894f 0x1ac4f2863b89fa))) (q (q (w 0x51c37486eb80ce 0x1ba45d187128dd3 0x2cda374c0c9028e 0x19ac60643a98752) (w 0x6842bf8459033a 0x9dc27e88471036 0x26ba335c0310406 0x19ac6878c210382)) (q (w 0xc4101884704ee 0x26bc03583928cd7 0xe4e01882030196 0x80c1c98d0f1541) (w 0x154c3d943938062 0xe4c68c8bc31842 0x1d2c335817102d6 0xcaa1c9c0310406)))) (q (q (q (w 0x4c4550466b8f8a 0x9f401880e10162 0x28423e2c0310406 0x244e05680310406) (w 0x11d4194832d0c2d 0x247c3488155090a 0x2af24bcc0311542 0x1db44d7c34d146a)) (q (w 0x2b4069891312f2 0x4c37c822d0f8a 0x13e44b6827c81a7 0x1f1600980310406) (w 0x244e5eb87df04f9 0x343a069c7c501a5 0x60c0be8aa11a32 0x1f165e1820304fa))) (q (q (w 0x1e0a4bcc22d0ee5 0x343c4b887251042 0x2f0c0c78aa10476 0x1be4018820301a6) (w 0x9f40708a1081a7 0xd344df809093e7 0x2f5c0db87de8123 0x1f7e1018aa104fa)) (q (w 0x1c4c550823b0f51 0xc4374839301a6 0x27cc5e14a35831e 0xe4c0188203146a) (w 0x10742e7873c93e7 0x25343a3873b0812 0x302c2388a8707a6 0x2c40e0869113a2)))))))) (q (q (q (q (q (q (q (w 0x2f5c3ef813112a6 0x27cc550827d0f8a 0x1be411680d30e7e 0x1ba401882030726) (w 0x13e423a809081a7 0x244c4a983e10d22 0x2bbc550827d189e 0x1d2c3498bc30406)) (q (w 0x34c2ac87df01a6 0x1d2c40e8a208123 0x1a4c3d1880b07b6 0x15640ff80ad01a6) (w 0x156406941ff81a6 0x11c61018a228727 0x2a845088a2d1449 0x34c10184710162))) (q (q (w 0x2461c981ff0122 0xca2069c66b0515 0x184428b806715d2 0x304427781ff944a) (w 0x21f42b984a313a2 0x2441018bc311ea 0x11c651180b08727 0x9e21c9c2030726)) (q (w 0x2c40fdc1fb144a 0x1fcc224888102fe 0x13bc1c987b50696 0x14ec48e43938122) (w 0x23d443e89d1034e 0x15cc25181ff0062 0x2f0c43e8c1113a2 0x13bc1c980310406)))) (q (q (q (w 0x2aaa0d3c09111ea 0x27240ffc3270982 0x259c6088555116a 0x23d427781d912a6) (w 0x30444c743938406 0xe4c30881b70382 0x32bc05841b78406 0x15fc1a080168727)) (q (w 0x4e40cd851d12e2 0x1844058847b195e 0x2fac10188f509de 0x7fc28c4017836e) (w 0x23d427783290bf2 0x5c01887b50696 0xc200bc091034e 0x1fe400b419b8f6a))) (q (q (w 0x1d2a00bc74b0122 0x24400b817913c2 0x290c2ac8030802f 0x2df400b4091802e) (w 0x18fc39540178122 0x1cc439787290e6a 0x69e0ba89488123 0x20ba0dbc3b90879)) (q (w 0xa2452641ff89de 0x11ee1a288de8683 0x2ae20cfc4f1033d 0x13b424e410f821e) (w 0x13062778a7e893b 0x11a212c59f0849 0x13bc5a945179706 0x42e08587e28a33))))) (q (q (q (q (w 0x238a29dc2610f91 0x16640f8459f8b3a 0xba643682e883e3 0xc1a2ccc2871009) (w 0x32441543078b3a 0x184612d8a408bf3 0x1f12017c0ab005d 0x32442e47359486)) (q (w 0x18ce14386328e77 0x251a039c0f100e5 0x3245024747808e 0x1f1627a8a5a8193) (w 0xc723e4c25b0f95 0x48426e431d8b42 0x16862da868089bb 0x313a00cc0950031))) (q (q (w 0xc9c27c80150752 0x9c22dac34d064a 0x262a138c263008e 0x11f427c847f1286) (w 0xea2063c4a1018e 0x145c2ac43a9802a 0x7c62ad81f088ff 0x2332250cb1f008d)) (q (w 0x160c3ec45978b2e 0x18ee001863a8d03 0xffa2cec59d11b1 0x156c2d043ff89da) (w 0x254410b888c8b43 0x2dac37c42179756 0x1f660ab86528f97 0xc9a14fc463053d)))) (q (q (q (w 0xeb23cac7951596 0x2fbc2ac45378a6e 0x20161ae86b48fbf 0x104620984110505) (w 0x14448f81370161 0x2f5c1ae8189145e 0x191a0cdc19b0ab2 0x104e0cd801719a2)) (q (w 0xf409687e30df1 0x1fe420986b50fbe 0x66e2ac819b002e 0xc2209c16b11d9) (w 0x2dc42c540318336 0x5fc13d813916e6 0x13c18b84368337 0xf6c5088bf7001e))) (q (q (w 0x27446058c210592 0x2b40fd81c10d22 0x288c349880b10ce 0x21c5218aa104fa) (w 0x1b9a007c0310406 0x288c07080b10c16 0x3c018820304fa 0x2f6466886f8810f)) (q (w 0xc40438735002e 0x3c373860b08e2 0x303a007c0310406 0xb2443389e517ee) (w 0x7ec6108a1107b6 0x2c40e089d10d22 0x2a84101827d0262 0x2bcc40540878062)))))) (q (q (q (q (q (w 0x290c0438203015a 0x15fc5f440878062 0x182e60f803088e3 0x1f6a323ccfd0f5d) (w 0x25b40a480e10382 0x22aa070c003135a 0x7ec3d986f9045a 0x2a8413e80e10e6a)) (q (w 0x3c0188203002e 0xc2070c9e5010e 0x22ac00b41498e6a 0x3c37c822d0292) (w 0x308c2414149810e 0x1ecc68c892d1286 0x211c27d85a502d6 0x5c18c8bc30292))) (q (q (w 0x5e07089e50062 0x5c06589790df1 0x3e043800f01c2 0x6140588c6f1541) (w 0x3c018860b02fe 0x5e60287ae801f 0xc61ce8cfd0881 0x14f2043c6a50e31)) (q (w 0x7dc39140e18aa2 0x27f43b341498d76 0x1ccc0f3878683f7 0x16743c342038e16) (w 0x1d24679866c845b 0xe763a087450d7e 0x13562658bb309a9 0xd342da8ad7189d)))) (q (q (q (w 0x2b64222434d96e2 0xd0442c8b0508f6 0x1d1223dc4990696 0x1e4c56f453d99e2) (w 0x26c35445a58722 0x182e3a986dd0e5a 0x19b62a9899b0345 0xdcc4bd82f10009)) (q (w 0xbf417044e789ce 0xbf607283f485c3 0x3142045c2b50115 0xad64f78bf511e6) (w 0x29aa352c59312b9 0x1cd624c84ed0b4a 0x226a3a9cc030651 0x1fcc17d47df9002))) (q (q (w 0x1c0446347e387a6 0x1fe60ee862a8e03 0x200614b844f1329 0x20ae36b82410e4d) (w 0x21ca417c3e51985 0x126a299c0470a66 0x794395484781fe 0x18fc3bb48598d86)) (q (w 0x1d543c287610efe 0x1d34400875c8eab 0x112a3a6c7650ebe 0x1b523afcbb7179e) (w 0x7b40fb86d1001e 0x1d2411687708da3 0x1dc405386b2845b 0x1ade36886b68d67))))) (q (q (q (q (w 0x2e5a3c2c52314d9 0x322c2d3485d8416 0x17360ef81e30b9a 0x219e5d5831112a1) (w 0x1b72135c28904d5 0x2e4c384486d812e 0x21f61dc87ae90e7 0xa2a440c0ff0a75)) (q (w 0x7fa161ca910586 0x2bdc22441ff85ca 0x243402f81b0911b 0x22ae2798b548363) (w 0x742463cca111f9 0x11a422a864503c2 0x16442f3865f0f6e 0x233612389d683c3))) (q (q (w 0x23663d48c810935 0xa2a46fc2ef1229 0xb7a471cb01177a 0xb7e17f81290b86) (w 0x12a425682c90fe5 0x1fcc53a84aa85ff 0x39428744a98896 0x170e31283a081cb)) (q (w 0x542424c0031091 0x46c54680031632 0x21040bc814f025a 0x157c40a48ed89e2) (w 0x157e0af8263136e 0x111a0b0c1610999 0xd42266c44918d2 0x554440435186d2)))) (q (q (q (w 0xaec29b8a2a9227 0x28c427689df0516 0x29844f189a30516 0x1d2a15dc49910ce) (w 0xaa4069453783aa 0x2476682876881a7 0x1a0a496c4fb1379 0x32c4968943802a)) (q (w 0x250c241492d89f6 0x54c00a81109287 0x212088c4fb0906 0x22ee22b857d1176) (w 0x111c5c583970ae1 0x247c50a836e928f 0x1dc2084c10904fa 0xdbe38286c50f4e))) (q (q (w 0x91c58688511221 0x24461a58a3a8f4f 0x27e2005c00b0179 0xaf422540bd98f2) (w 0x25461f289649293 0x8ec0ee88d903a1 0x16442f3827b04fa 0x27b447e83dc91b3)) (q (w 0x3a60748a1c92a7 0x1a062c187c50d01 0x1ebc20583310c19 0x18f419783c50f3a) (w 0x7cc287432f8f9e 0x253c22441f382b6 0xa5c1dc83a28663 0x4260bc8108878b))))))) (q (q (q (q (q (q (w 0x692205c1ed03a1 0xf041d1460d8b0a 0x253e13d80468f8b 0x194a4b3c09f15b9) (w 0x1d4c0a842b7856e 0x1454443451f8a3e 0x23ac4a584cf026a 0xa8c2604653922a)) (q (w 0xcfe19f8aae8547 0x9f44b082310435 0x8c6007827b123e 0x147a260ca77063d) (w 0x2ff4058451f89e2 0x221e2798c928ea7 0x223a48dc3c11235 0x13c40bc8cdb1802))) (q (q (w 0x25bc3c5494b801e 0xe3434287e692db 0x26ec3f54685872e 0x1543c788fc92df) (w 0x25e618788268f1f 0x6a4c5c93106c1 0x22ac3c5499582f6 0x26b6598878a9157)) (q (w 0xdba34ec00f0d39 0x25fc3b4876d090e 0x20ca1b7c85f0ee2 0x1d92419c297066a) (w 0xe941b486c30782 0xc34146c38746 0x26de0078c7290bf 0x164c47887a711b5)))) (q (q (q (w 0x128435a827916b2 0x162c0c281890162 0x23cc49b88e5062a 0xf441e68559142a) (w 0xf3607a804707a6 0xfac5ac82c90d49 0x11c1238b0d04f2 0x9f21c8c4430722)) (q (w 0xe44058818500e6 0x110c0238559142a 0x1d2c50f83268723 0x60c1f5c8e919a2) (w 0x11c13e8a230162 0xf341c883e10886 0x33bc1f5458b81ea 0x8441f084430162))) (q (q (w 0xf341c880470b16 0x11c1c8885d01ea 0x329a1c8c3cd01ea 0x112423f83cd86ba) (w 0x11c057824704f2 0x11241ae8ba887d7 0x1d2a2c5c55909fe 0x23c666887a79646)) (q (w 0x162c10880b119de 0x24de023839107d6 0x11c058818311e1 0x9f4511839107d6) (w 0x1562478c047126e 0x9f451188f11a52 0x11c1c883eb126e 0xf361e6844a8723))))) (q (q (q (q (w 0xf321f5c85d0161 0x33bc23f43cd8722 0x1e3c413c82714fa 0x112c49884470792) (w 0x23c62ac80470eb2 0xc3c2ac8827008d 0x64c080430f8896 0x73c05a80b90332)) (q (w 0xfca080c58d03a2 0x220c31885090966 0xda408085e30bca 0x40619688570ece) (w 0x11c0c9c00f0e1d 0x9ec0aa810087e7 0x112c4ed82490b0e 0x121425481dd08fe))) (q (q (w 0x1e8c5348a7d0632 0x1e2c2238409061e 0xfcc4788559008e 0x16545e28b388203) (w 0x2e2c5b889470896 0x33bc2c0807b0106 0x156463087a30162 0xe441e68101008e)) (q (w 0xfaa080cd150f06 0x1ed40238a15185e 0x4060808d150d26 0x1e2a1c8c5810f15) (w 0x1e644ce43cd95f2 0x6d45f643eb8a76 0x12a60238279008e 0x12ce500823513b5)))) (q (q (q (w 0x1654259881d143d 0x1ec5b888db046a 0x5f435a87bd0106 0x1564023827908fe) (w 0x1e9a11ac4a90d26 0x142622384b3807a 0x11fc0be86b5046a 0x1564349804704f2)) (q (w 0x2aca11ac94f0952 0x8d41158047001e 0x11c24e8392846b 0x30bc3da43938f6a) (w 0x260437844a9808e 0x17c42eb85ad0a76 0x11c0cb82230be6 0x1ff42f845d78176))) (q (q (w 0x9f40ee82270b1a 0x12a425087250176 0x4041f980470476 0x3184540853e8be3) (w 0x17c409880b10382 0x8d408085d70f16 0x8ec02383f30f6a 0x1284392845f08b2)) (q (w 0x1a441c945f18952 0x1ed42f8877d0932 0xffc3df845c8727 0x1ed22f8c00f0932) (w 0x17ce1c9804718f2 0x11c25488650161 0x1f821c9c5f30726 0x21ec3c584a98b26)))))) (q (q (q (q (q (w 0x2c439281390bae 0x9f4533891f07e6 0x8d408080471616 0x17ce22f84590476) (w 0x3c43c584a9111d 0xfcc10d821d0bae 0x8d40808047001e 0x1c3a10ec45f08b2)) (q (w 0x3c10e86230bae 0x11c11d83930202 0x16242ca421d8376 0x87439244a98a46) (w 0x876023827d0be6 0x236a2ebca771439 0x128435a80f10a32 0xe4c023821d04fa))) (q (q (w 0x128424e877c81e3 0x175c3f9421d808e 0xffc3558d2d09de 0x3c311852308ba) (w 0x4ec1c980f1008e 0x254c358819a8a33 0x3c48f89610162 0x127458b84ff008e)) (q (w 0x87428c86b50efa 0x3c61c9804701e2 0x1ce1c980730b15 0x2c410d89530335) (w 0xe4c023800f00e6 0x1cc617898280e7 0xd74023891f04fa 0x1ce4a7839301e2)))) (q (q (q (w 0x148c22e83ff0ef9 0x11c00783930c46 0x2ec38740f18276 0x66e023800f01e2) (w 0xb5c14689170dfd 0x12ec2368703059e 0x1c24383887301d2 0x8763118047001e)) (q (w 0x12140588bfd008d 0x1e0c078862307d6 0x175432c864b043a 0xffc0cd81430ba6) (w 0x1634311852308ba 0x5fc0c2813b001e 0x11c039839302aa 0x257422440f18202))) (q (q (w 0x66e277834b05fe 0x236a10ec5450f15 0x1ad41c981850336 0x3c402380730312) (w 0x1cc0c48cd081e3 0x24443a54073808e 0x3c427680730337 0x11fc4b440738726)) (q (w 0x3c60238249048e 0xd8c22685270439 0xfae03985588727 0xf43a58ae5143d) (w 0x11c0c187a30d6a 0x11c108827d07d6 0x23f45ff451987d6 0x15d41e983e100da))))) (q (q (q (q (w 0x7041238c9d1896 0x2c413c8a1118c6 0x149e023800f08fe 0xfac039813b0a32) (w 0x151650084468a33 0x287c1a2881d15ca 0x106c4d3458b89f2 0x174e0178137010a)) (q (w 0x326c6778c4702fa 0x1d2c01e86b5193a 0x11c49f82130b16 0x1a4c28c83eb00e6) (w 0x32e423e43eb80e6 0x3c423f82788a33 0x11a2c5c04702fa 0x110c25945d58f46))) (q (q (w 0x4ec5088c870baa 0x1cc2ac80450d26 0x207446d44b3808e 0x9ec09980930bab) (w 0x12cc23f824d190e 0x1cc3498559008e 0x156428486928267 0x23f44db44b380e6)) (q (w 0x156402383d307c2 0x622ebc0730d26 0x1f5c16a85f50b72 0x663928767044e) (w 0x17d401c836b03ad 0x1f5c16a82dd077e 0x1c943b38019044e 0xd841be85990eb2)))) (q (q (q (w 0x1e0c0808b711716 0x102408e81dd0dce 0x112c498823b0d9e 0x11fc25982490bae) (w 0x4cc02385590426 0x660398693008a 0x64080c81111b5 0x1a4c12485d70896)) (q (w 0x11c2ac82130266 0x66259807308fe 0x1a4c22581010965 0x2ac4429410180e6) (w 0x15c434287e708de 0x1d9c3ac862b0f16 0xd842cc83970e4a 0x112c0808b711716))) (q (q (w 0xfac11a85d71262 0x774022869307e6 0x156410984b30812 0x40602380730266) (w 0x15641878ac11115 0xc9c66941d78d26 0x1fc00281d70886 0x8e42c08b710616)) (q (w 0x6405e81010106 0xfac11a80470966 0x11403986930ab2 0xc9c46d40198266) (w 0x1a4c1f5844311d2 0x28442ac87a300e6 0x11409d80730032 0x20c5ad4101808e))))))))) (q (q (q (q (q (q (q (q (w 0x4cc13c82550202 0x6450880ad1446 0x11c022813b00e6 0x1cc34985590a12) (w 0x156409d85268033 0x174a080c0730d26 0x311c0be8cef0426 0x11c64e81011446)) (q (w 0x156400c86b51936 0x1ad468080730d26 0x1cc2ac80470032 0x1ce12380bc8033) (w 0x161450e8c9f136d 0x40602380190b06 0x12645828a6b1439 0x23da099c0190afa))) (q (q (w 0x75e1a587f31312 0x1fcc3fd8379088d 0x160c099810107a6 0x141413d41018032) (w 0x11fc4bc88f902fa 0x1e8c53e83c914ea 0xf4c22389310896 0x8ec1124133808e)) (q (w 0x77431382790b66 0x65c0238351141a 0x1fe2185c3f3046b 0x11c2238a7d0812) (w 0xc3e3b383f30f16 0x1d9c18783af0615 0x40439281330eb2 0x16142c1857d0f16)))) (q (q (q (w 0x286c2fb41018032 0xebc02382790476 0x258a099c3f3046a 0xb3c07a827b026a) (w 0x226c4ec82290476 0x200c0cb8523008e 0x73c2f285df0c62 0x65c09981dd08fe)) (q (w 0x4ce1f980190b1a 0x189465683930749 0x178c2f2818f0f6e 0x2ec14b81d11086) (w 0x4b409c86f50efa 0x334c0be827b0476 0x11c2c681dd08fe 0x1e2c4b9874b07e6))) (q (q (w 0x40400c87670266 0xf8422b84aa8453 0x2b43df8c610cda 0x60c6684235808e) (w 0x288c13e82350162 0x1e2c4b9874b0452 0x40400c80470266 0x1e3c53941338ece)) (q (w 0x112c4b9863305f6 0x8a61e98985088e 0x334211ac58b19a1 0x8d413d40f181e2) (w 0x1c944b9874b01e2 0x11c11487590266 0x3342078c1010032 0x4ce22387a7193a))))) (q (q (q (q (w 0xd6464285d50d69 0x23f420e841b07c2 0x4044c980f10266 0x86c51140f18032) (w 0x406023800f0162 0x62435a803d0335 0x15642758047123e 0x170a099c01901e2)) (q (w 0x624626419b86c6 0xd741984229808e 0x1e2a185c189046b 0xd2c46d430f9332) (w 0x8a46538c8c86a3 0x2c4275817f09c6 0x6402381330ab2 0xd44198413381e2))) (q (q (w 0x11c0c282350d6a 0x642ac84eb0266 0x133446d40f181e2 0x3c427582290d6a) (w 0x2c2099c0190ab2 0x11c50a84a1161a 0xf544bd8076846b 0x15c1b183690eb2)) (q (w 0x1e2c44d85f50c62 0x247c11d81bf005a 0x8a41f9813b161a 0x2adc11a872509d6) (w 0x642ac89530ece 0x11c10481330812 0x11c55b80b101e2 0xd44646402d8ab2)))) (q (q (q (w 0x8a435a802d02fe 0x1564023801909d6 0x259428a8620805b 0x4ce303804719c2) (w 0x4ca11ac1851615 0x6401684e109c6 0x2632016c55901e2 0xe6402380b10412)) (q (w 0xf74303828b0452 0x11c4f682350266 0x27b42568341115e 0x8d4016801909d6) (w 0xb602380f10ab2 0xb4099c2130f2d 0xa2a016c04701e2 0x3c6630890f14da))) (q (q (w 0x826023820b1569 0x4b45d08905055d 0xa2c2b5838f04ee 0x28cc5d58c8d0a36) (w 0x3c4058817f09c6 0x642758a611216 0x17dc3b34229808e 0x9dc392823b14aa)) (q (w 0x15440bf889d0f16 0x1294078828b0162 0xfcc00c84a30ad6 0x11c11487590a8e) (w 0x11c0bf8a1881e3 0x145c2bc422989d6 0x3c600c80f10452 0x614104c2090161)))))) (q (q (q (q (q (w 0x15b42b48229151a 0x11c00c84eb01e2 0x15f4442827681e3 0x13942ab856b0612) (w 0x13ac057817f0452 0x255a157c289008e 0x13841578209094a 0x11c00c84eb01e2)) (q (w 0x3c428b857281e3 0x65c52587248413 0x283431385e703a6 0x1df405d80190b1a) (w 0xfcc07885171822 0x26cc00c42af875e 0xabc52a87668613 0xabe00c83090f16))) (q (q (w 0xa446318b5f06cd 0x18c43b380470536 0x16340cb81d30bca 0xa4601683f30176) (w 0xa3414881ff0e95 0x74c2f187b708d6 0x15845258725032e 0x2ec2c6852308b6)) (q (w 0x12141f98c110efa 0x145c10484a50162 0x1e2a0ffc01901e2 0xf3c0ff82099366) (w 0x64157875914c2 0x7fe07885170aea 0x3c0d18ae10f15 0xfcc3be80bb01e2)))) (q (q (q (w 0x9dc11d889d0e4a 0x5fc00c84e31756 0x116a148c04703fe 0x2eac148829b9366) (w 0x640ff84e302fe 0x176c3b94291808e 0x1d2c54c876706d2 0x18942f187b71826)) (q (w 0x68c3c586f10bca 0x43c39280f1001e 0x2ec10986cf0536 0x2eac11484850efa) (w 0x641f984e302fe 0x774016804703fe 0x22e400242af8522 0xc2600c84eb00d2))) (q (q (w 0x10d4034802f0009 0xc2401683ef144e 0xabc3ac8a550ece 0x178c3db846b051a) (w 0x68c392878b0de2 0x84c2b7829b021e 0x1df405d829103ba 0x8a45d58c8d090a)) (q (w 0x3c40ff817f09c6 0x64023800f07e6 0x6401686928033 0x1d6200cc02d0f6a) (w 0xb61d783d3141a 0x31d2017cb6104f9 0x6437c855902f2 0x247c08040f1808e))))) (q (q (q (q (w 0x6437c855902f2 0x12080c0f1008e 0x40402f80b10216 0x15640bc80f1123e) (w 0x3c602380190df2 0x2632080c04714ce 0x2c41f28aa3037e 0x5c40b581770d26)) (q (w 0x1be4109810102f2 0x40607880470032 0x9e40e0857501e1 0x190c326410b808e) (w 0x2ffc0a988fd0b26 0xf6c1f0806d0026 0x9e4123810b07a6 0x1a4c058847f1626))) (q (q (w 0x5e40b8816b02ee 0x11c00c86f9001e 0x2f52080c10101e2 0x6437c8b81001e) (w 0x40608080f1008e 0x9f40b88cd5171d 0x3c402380190df2 0x42e080812d08fe)) (q (w 0x3c408580bd0201 0x4b45c1410b808e 0x43e078827d04f6 0x1be402381790202) (w 0x2102085c10b0032 0x11c096812f171a 0x40407880190df2 0x43c023417f8216)))) (q (q (q (w 0x91c639410f8202 0xf94023800f0496 0x7fe078810b0d26 0x1efc2558471017a) (w 0x5ac34980b107c2 0x6437c817902e2 0x42c08080f1008e 0x145c4764229821e)) (q (w 0x13c40bf82bb0b02 0x1a4c62d89b302f2 0x1be4007822907a6 0x42c07880470032) (w 0x291404088a682ff 0x2c40bf827903fe 0x5ac23f810102e2 0x42c34983d311ee))) (q (q (w 0x1be4087817901e2 0x2c403980470032 0x404087817102d6 0x11c00c86f901e2) (w 0x11e05d877c8033 0x2e12039c4830ef9 0x3c600786ff17e2 0x1642080c7d50f15)) (q (w 0x43e2f3810b8032 0x7120bfc17714cd 0x6430b41c58032 0x8a6613877e83ff) (w 0x9e212bc16f04ad 0x1b6a148c0190b82 0x63c148429b8032 0xa4613085810472))))))) (q (q (q (q (q (q (w 0x4c00a80bb00e5 0x1fc2d6800503a2 0x11740d285930d1e 0x774130800f0522) (w 0x3c45c7801904f2 0x65c0a0898680e7 0xa4600c8261147a 0x1ce058824900e5)) (q (w 0xabe2cd803d1855 0xaee05780ab00e5 0x1bbc05a88a11361 0xaec34f830981fe) (w 0xf401f80410d5a 0x9840be811d02aa 0xaee00c80af01e2 0x1d0c13083090e25))) (q (q (w 0x6435180370072 0x2ac0aa82bb00e6 0x2bc078817d023a 0xabc46e8278806f) (w 0xdc13081310dea 0x5f409580af01e2 0x1ce00c800f026a 0x1e2c30682910d3d)) (q (w 0x4ac007803d00e6 0x5f405780f10262 0xa443894073806e 0x2bc007878b0c1a) (w 0xabc4ff81d0823b 0x984007811d0dea 0x3c41308648823b 0x4d408e8019015e)))) (q (q (q (w 0x2bc07881310256 0xde0be8073006e 0x15e2039cc631a0d 0xdcc3c540f194f2) (w 0x4ae2bf878a823b 0x1e2a09ac5530f15 0x15043c542618a7e 0xc262a1878a8577)) (q (w 0x1e2a1a0c57d0f15 0x148c2ab435188ae 0xdce291845c86cf 0x1e2a1bcc5390f15) (w 0x64139437d8a62 0x9b600c826c84e7 0x10f21ccc0190881 0x642b243a58032))) (q (q (w 0xf2600c8566877f 0xdda1b8c3710f15 0x148c1bd43778a46 0xfae00c850a86f7) (w 0x16221f9c0190a0d 0x15443c5441b8a46 0x9be00c826e887b 0x1fd2220c0190a19)) (q (w 0x148c22d44578032 0x1176321878a88b7 0x1e2a235c0190f39 0x643d0447f92be) (w 0x128e4f1878a8943 0x1eaa10cc0190431 0x6434744a58032 0x12ce00c868c895b))))) (q (q (q (q (w 0x197a270c0190f9d 0x643e844e58032 0x141e4a2878a8a0b 0x1e2a284c9d50f15) (w 0x148c535450b9552 0x14562918a488a1b 0x1e2a28bc52314e9 0x64537451b93d6)) (q (w 0xa9e00c82a68a4f 0x1e2a150c5230541 0x640f7453192e2 0x14e62918a7c83df) (w 0x1e2a29fc5e10f15 0x643d741a38346 0x150e51b878a8a83 0x1ee22a8c5231075))) (q (q (w 0x645a245538032 0x1566495878a8aaf 0x1e2a2b0c7a50f15 0x64068456595aa) (w 0x93e291824e81a3 0x1e2a2b3c52311a9 0x643d4456b9666 0x15fe2918aea8afb)) (q (w 0xfd22c0c0191041 0x266c3c543f58032 0x162e62b878a8b13 0x21521c2c0190709) (w 0xc143c5458d8032 0x164600c86ee860b 0x126a2ccc0191111 0x64217449b8032)))) (q (q (q (w 0x16e600c88c8885f 0x39a0d9c0190365 0x148c64c40e78a46 0x6860d0878a8b83) (w 0x1e2a100c2010f15 0x64494418d831a 0x175600c88ce8ba7 0xfa22ebc0190f75)) (q (w 0x148c20b43e98032 0x30629180c0882f 0xdfa2efc0190c29 0x640d5437f8a46) (w 0x15602a878a8357 0x21d22f0c5231115 0x642e745e38a46 0x69629181a48b9f))) (q (q (w 0x1e2a287c0190a1d 0x642d845e598c2 0x17ce45e878a8b63 0x17e22fac0191479) (w 0x6450545f78032 0x18363df878a8bf3 0x1e2a30ac019109d 0x6433c419f833e)) (q (w 0x6de00c81b68c2f 0x1e2a018c0190061 0x85c3c541fd83fa 0x2462918090842f) (w 0x2a3a238c4710f15 0x2bc43c546238a46 0x18ce00c86468c57 0x14b200bc019002d)))))) (q (q (q (q (q (w 0x643e4452d8032 0x6760ce878a8c87 0x1e2a070c0e10f15 0x148c3aa4647954e) (w 0x14ce29185328c93 0xbf2273c4e70f15 0x644fd42fd8032 0x197e00c8a028c9b)) (q (w 0x26c2294c0190a51 0x644f3466d8032 0x7ce00c81f28cf3 0x1e2a346c5230e69) (w 0x6446c468f919a 0x1ac600c88468d27 0x1e2a36dc8e30f15 0x6407746ef9176))) (q (q (w 0x39600c80e481df 0xcba2afc0190abd 0x31643c5432f8032 0x78600c81e08deb) (w 0x259a383c0190fd1 0x148c32947098032 0x1cd600c887c8ca7 0x1e2a3aac8870f15)) (q (w 0x1a143c547979586 0x1e6600c896e8d0b 0x25e23c7c78f0f15 0x6441945238a46) (w 0x1e2e666878a8033 0x1c7a3cec8c718d9 0x1c84395435b86b6 0x2ac44847218e5e)))) (q (q (q (w 0x1e960f285288f43 0x5ce0b9816d0161 0x13dc0018115102d 0x236046850e8f4f) (w 0xa6a3d4c33303fd 0x130c5bd47ab832e 0x672097c237025e 0x17ea0cec1fd08b2)) (q (w 0x10b437241fd8432 0x170c27044c38ee2 0x1bea3dac3690f5f 0x1bee38e871b133a) (w 0x1bf23dcc3af0f5d 0x1eee3978731133a 0xea23dfc1970cd9 0xaf615e89cd09f2))) (q (q (w 0x101e203838b0a29 0x31606284fb117d 0x1d6228ac6390731 0x17c00e47c980c6) (w 0x84c225805d058e 0x9b200ec95107ca 0xf943c5405d83fa 0xb1e0c782ba83fb)) (q (w 0x2fd23c5cbf3088d 0x1e2c57b8423068a 0x321c5728a92868b 0x1e2e3db84e48847) (w 0x1cda3e7c1dd0b31 0x27c38c46b38d66 0x30c23e8c7110da6 0x1f560558bab02de))))) (q (q (q (q (w 0x1d923c5c78b08d1 0x3d42fa44c38986 0x195c15983828fc3 0x78c2e285ab0ce6) (w 0x5545d542b383be 0x19ce1dc85968b8b 0xeb23f3cbcd0e31 0xb0602782c10596)) (q (w 0x1cb23f4c0a510d9 0xdb636787e906da 0x1fa636280950db9 0x1fd6369809d0d3d) (w 0xb1a3fcc02b1131 0x186427242c78a8e 0x1fee0bd88668c33 0x99c07a8b210399))) (q (q (w 0x12b42d6889b0bea 0x1ff60cb84b31006 0x1a4468584850f51 0x247c13c81550312) (w 0x2afc38c420b8416 0x83405847a98e0a 0x208611f8c889007 0x33122e9c5d30dc5)) (q (w 0xebc3878a0d032e 0x10b63ef842c904f 0x3223efca950d51 0x6f4058483382ba) (w 0x5d40b78cc31346 0x21061b485da9077 0x2682421c1e704dd 0x18bc270484789f6)))) (q (q (q (w 0x20f406681108c5f 0x1b3a066c06506e6 0x1e12088c70f14ca 0x1be2038ca1700e2) (w 0x2fa437c40cd819a 0x214e0668d24909f 0x215613c81c11015 0x209c03b8b5f0b9d)) (q (w 0x1c0a413c6f9041e 0x1814059882715c2 0x202c11d81bf010a 0x160c3f78aef04f2) (w 0x17c40386f900be 0x3343ac88530e4a 0xe561ca87388e07 0xc723f7c4f71741))) (q (q (w 0x15f218ec1e70772 0xf22413c1970476 0x214e1d0868b8d16 0x215e38f864f0e21) (w 0xa2a432c38b0f85 0x19ac1b982d906e2 0x13e42418433114a 0x10ce0ec858a85b3)) (q (w 0x21b618c86e90c5d 0x10043c64873851a 0x30dc1dc897e8803 0x179c1d0883103a6) (w 0x1384085818f0c4a 0x242437c84590a12 0x164c27e84f909ea 0xa1c3ac83190dd2)))))))) (q (q (q (q (q (q (q (w 0xc941de82f69063 0x133448c844a877b 0x21ee1d58ab090eb 0x2a1243ec92f1039) (w 0x1fc4225844911fa 0x21f44e547f180da 0x11141fd83bc9107 0xc00a87b9064a)) (q (w 0x1ba444187590fe2 0xef643e83630632 0x13d4452886b0fe1 0xc921dec87d077a) (w 0x4ac4ed83a905da 0x112c542838b06ee 0x1cda176c3bd00d6 0xbb21bbc6bd1236))) (q (q (w 0x174c3b042ed90fa 0x9c421286f304a6 0x14521c5c3190dd2 0x15c39543bd8c3a) (w 0x18e430186290716 0x1c1a02bc36d0c82 0x2da43b586f301fe 0x2d7c02b80310e5a)) (q (w 0xa41bd8305072a 0xdb404083470056 0x3c176836300f2 0x1be4411806700c2) (w 0xcb418c86e90dd6 0x1dca02bc06b1746 0xa1c1c789090356 0x13e40408bfb06ea)))) (q (q (q (w 0x1ac03382ed00ae 0xa1c4c8405793ca 0x6ac0408bfb06ea 0x241c035806709f2) (w 0x15c483430580ae 0xc9416786148717 0x18bc2c8828d08ca 0x3fc1c584f90ed2)) (q (w 0x1db43b5871902be 0x26945d183050e5a 0x208c00782ed06c6 0xc6437486eb0df2) (w 0x21b202bc9e500ae 0xa34411830586c6 0x15c27780051562 0xcb41de405780ce))) (q (q (w 0x1b43ab88a50742 0x15c17683630eb2 0xef620182f68717 0xb8e14482e306e9) (w 0x1dc43cd81ed10a5 0x1d5c38286c50eda 0xbb41b189090716 0x1b400a88650eb2)) (q (w 0xa1c1c7899300ae 0xdec1ba88ab0682 0x5400984f505d6 0xb8c1de805700da) (w 0xe2e3fc80571182 0xef61c5805f1059 0xe2c03182e3158d 0x1dca1c5c403077a))))) (q (q (q (q (w 0xcb418c86e90c66 0xc9440f806900be 0x1d621dec38b05da 0xfee14683ab0c5e) (w 0xd8c18c86e9077a 0x1d641468304877b 0x1d3c06843058756 0x10963b983190dd2)) (q (w 0xe2c1828325065a 0x20c2222c2ed077a 0x20a4232c375071e 0x111400280690656) (w 0xe2c02b82ed06c6 0x111618283bd17f6 0xdec17684251131 0xc1433483bd088a))) (q (q (w 0xd4417b43058716 0x2bd416c848306f6 0x54335832b00d2 0xde42ca42d9800a) (w 0x68c3ab437988b6 0x17c034805705da 0xc6437487af071e 0xdd41bd875906c6)) (q (w 0xde420182f700d2 0x54195866b05b2 0x21ec46041a3800a 0x2ac216cc1a300ae) (w 0x1d640d1836310e6 0xb8a0d1c2d900c6 0x13d401582f71132 0xa1c1ba42d98346)))) (q (q (q (w 0xc941d580150562 0xa1e0d184f905b2 0xc6437483fb0649 0xa1e143840306c6) (w 0xac61a489910f8d 0xac461987e90fbd 0x1d641d083af0eae 0x207c02f806906c6)) (q (w 0x1ba403e84e10c4a 0x13bc27c82ed0632 0xb660d18305050e 0x1da45b489130d25) (w 0xb8e08585d90ed6 0x130c1e586d10b41 0x1ba4270863106c6 0xac436780990632))) (q (q (w 0xc6437482e31866 0xbb4031806906da 0x13d427c80570e1e 0xa1c27e86f909de) (w 0xb645fd81a3060a 0xd8c1bd8464850f 0xb1414342b189de 0x68c16c8bfb0562)) (q (w 0xc2202bc2ed00ae 0x16420d1c34108b2 0x8ec3584287855e 0x9f45b180b0855f) (w 0xac62788b73123e 0xb660a784130235 0x271a0d1c1a30575 0xbb653082e380ae)))))) (q (q (q (q (q (w 0x47c08342f7955a 0x47e19f88f2820f 0xc161718793101d 0xa6c3da854714b9) (w 0x14cc39443098a5a 0x5b60b6814a864b 0xd2195c5550515 0x4b405840358596)) (q (w 0x18e429a83988597 0xcf43ef433f8432 0x18e419f803104a6 0x253447943498432) (w 0x139c4d588f286eb 0x25c2fb411d823a 0xdee050859886f3 0x168a1c5c8610f19))) (q (q (w 0x16aa1c7c041007e 0x7ce12d832f03e6 0x247c13e80e918ed 0x96e0bc84f1001e) (w 0x34921d5cbe11295 0x121c1e443bd9746 0x51e1de81468793 0x51c08743bd8c32)) (q (w 0xf2e48e8750821f 0x1f7a1fdc1470f15 0x51c3198017066a 0x100e0a384e0802f) (w 0x862085c1470215 0xeec1cc4219828e 0x11160a38540884b 0x2b12232c7c71349)))) (q (q (q (w 0xd6c29444c38552 0xa6a270c1470e66 0x51c3d2429b828e 0x14561f18af689cf) (w 0x173a235c14708d5 0x342c1d2452d828e 0x7941bd45338f9a 0x14d60f2837886f7)) (q (w 0x14ce3b682530a65 0x163a0f9c1ef03e5 0x14542664541828e 0x20741b045159526) (w 0x24c457f843d1732 0xf941098c910896 0x50e0a381428aab 0x9c2139c14704e5))) (q (q (w 0x51c1364271828e 0x73e0a381ce84db 0x9ba0e8c14703a1 0x51c0e6426f828e) (w 0x74e0a381d2839b 0x1292250c1470941 0x51c34444a5828e 0x12b60a384ac8b1f)) (q (w 0x1392259c1470965 0x51c29344e5828e 0x154e0a385528a4f 0x2052068c14701a1) (w 0x51c1fa45a3828e 0x16460a3859087eb 0x16820d9c1470365 0x51c2cb45a1828e))))) (q (q (q (q (w 0x2fe0a380be8b2f 0xfa22e7c1470bad 0x51c2ce43e9828e 0x3660a380d88b3b) (w 0x143a21dc1470875 0x51c4ad450f828e 0x175e0a385f88ba7 0x185a2fcc1470c29)) (q (w 0x51c3194615828e 0x8b60a3822c8c2f 0x197a17ec14705f9 0x51c2944619828e) (w 0x18760a386788a53 0x1732314c147187d 0x51c34945cd828e 0x3be0a380ee8c67))) (q (q (w 0x392327c1470c9d 0x51c19740e5828e 0x7fe0a381fe865f 0x1c220f0c14703c1) (w 0x51c1b7465f828e 0x19a60a3879886df 0x712335c1470e69 0x51c04641c5828e)) (q (w 0xa1e0a38286811b 0xc72105c1470415 0x51c421431d828e 0x19ce0a386728cf3) (w 0x1eaa317c1470c5d 0x51c3da4689828e 0x1b460a387fc8d27 0x44202ec14700b9)))) (q (q (q (w 0x51c42b4111828e 0x102e0a3840a8dd3 0xc92184c1470611 0x51c19f4325828e) (w 0x51e0a38348867f 0x7421a4c3cf15a5 0x18d4375c10b0bce 0xa6a31ac70b0df2)) (q (w 0x15422346f3831e 0x1294163829a8e0f 0x1a3e1c8868e858f 0x18b2384c00f1249) (w 0x3c499462d89ee 0x1bbe27986ee8e6b 0x28723a7c00f00d9 0x3c49a4751993e))) (q (q (w 0x1e4e00789608f17 0x9ca069c4f901a5 0x1adc372479983ba 0x1e6e19680d08d6f) (w 0x12ca3d0c7a11161 0x16743c447a59146 0x133c2c984d28f57 0x10fe065843e899f)) (q (w 0x663ac8cfd0031 0x143d3808103f5 0x117c01e86f900be 0xcd41de831b038e) (w 0xc6e00c8759052e 0xc6c38780610031 0x4c43d180b08033 0x3354109827d04f2))))))) (q (q (q (q (q (q (w 0x170a098c21304f2 0x187414d84030a4a 0x1894201431b83da 0x11221dec3a1066b) (w 0x1e41ca44d39292 0x98c02e852580fe 0x6f442a45c3800a 0x52c0a988370ab2)) (q (w 0x74455f818f0166 0x1fc03c87250536 0x4ec007870f0052 0x294a0a5c4ad0b5a) (w 0x16e4201856b0c62 0x162a30ec7250e1e 0x76605981d90aa6 0x306c0ec8b2707e9))) (q (q (w 0x1ac3678759012e 0x1df40fd861d00c2 0x249c27d874b0f06 0xa42c984fd09ee) (w 0x2043b382630a4a 0x98e03c86e700fe 0x1d6431d8c1b03b1 0x1e0c3be808100d6)) (q (w 0x54c014886f08b2 0x25c1fa41d98052 0x21fc13181d88aa7 0x1b3a0ecc00f0e72) (w 0x1e437380610aa6 0x55400785250e72 0x7660ec859311ce 0x1bc435a80df0aad)))) (q (q (q (w 0x16b40bb885b020a 0x199429282450486 0xa9c2be84ad0bea 0x12c437380210276) (w 0x1c940cb81550166 0x1bbc329874b0e1e 0x20403f81d90f4e 0x1814014802b00f2)) (q (w 0x1e32082c4f711ce 0x79c0e4811103fa 0x170c2be85ad0ee6 0x1ad40b984ad0e76) (w 0x1ce429285b90192 0x1b9c03f87250006 0x3260ec870f00f2 0x2a41b282950505))) (q (q (w 0xe8c1d082f91142 0x1e341d7860703d6 0x18c5ed80770eb2 0xec3a5407783ba) (w 0x1b40f488e11142 0x3ec40b80770d9e 0x16e42be849b08ba 0x77413c823b037e)) (q (w 0xa401080030296 0x1c3c3b387250056 0x5e4082878303b2 0x6a40bb86b502e2) (w 0x100c312813b106e 0xee064807f0102 0x1dcc04e833d0b19 0x1d9c03f87250076))))) (q (q (q (q (w 0x216c03c86e70102 0x3240bb86b50276 0x187413b85248077 0x2b405581fb04aa) (w 0x26e42c989270e96 0xc0a78b6b16fe 0x2043b380790052 0x1de08281d900fe)) (q (w 0xee03b81550075 0x29c1cc860104e5 0x1e3203bc045180a 0x40a055c6cf03ee) (w 0x225439840ad85b6 0x1d240f686be8193 0x4160d386208207 0x446365853d0f89))) (q (q (w 0x1be20a5c2f50e15 0xae424a41718fca 0x9c4139859f035e 0x4a40b9c5fb0c72) (w 0x1e4a094c44107d6 0xb1461981a78312 0x2d7c1f441d9969e 0x764162843916da)) (q (w 0x7420ecc9010132 0x90e2f381fd8176 0x1be4470810b0dbe 0x7b400284a70056) (w 0x26461986e500d2 0xb140ec800f0e1e 0x98e0cb81d283b3 0x68a13bcaef0df1)))) (q (q (q (w 0x2fc409a85e50692 0x16e408b829a852b 0x23c44b4117832e 0x9f413d804d026e) (w 0x1c246808117052a 0x87e10f806900ae 0x1b4a14ac2c51865 0x1a410f883d100e)) (q (w 0x264007870f052a 0x318c651421f83b2 0xae637b81d8854f 0x3404034820b1511) (w 0xae410f8d0703b2 0x2ec13141d9852a 0x6f40da82ba8417 0x1dcc0ec86ce836b))) (q (q (w 0x207c15a8084837b 0x7665a78069037a 0x15410fc1170e49 0x248c1a988f3088e) (w 0x16d403f802716e2 0x76401580790102 0x7660de800f0e1e 0xa5634f80950da5)) (q (w 0x18cc13a8ceb1015 0x111c47283d30d3a 0xaf422542758276 0x1541828685103a) (w 0xac14a811704ea 0x3c38780790102 0x6f438481d90d9e 0x61440782fe83b3)))))) (q (w 0xf441e985a511d2 0x1fcc27788e50662 0x7b42cb42758696 0x1e4c6758808852b) (w 0x2b98d3a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(5,10847144921538958262311),(7,1581239),(11,4543789651820076486645329808711712),(12,7895670387640923062289),(13,1085495067438088337),(14,9187491980132503199888),(22,12618694466434170249307),(23,1071962825998852265),(24,12987192428367037726752),(26,65591900478473131273625738),(27,927847637990088751),(29,1433739),(35,126447528566823),(38,6494010602255776055430),(42,995415378846400626),(43,1728719),(44,8117414168678488023180),(45,66498742345067553988214924),(46,35738154893360),(50,15772115119),(56,616566986126441793166385987699),(57,616556406365087977856096124961),(59,62263258774856207245377553),(67,8265006138415116664865),(69,5760432135305891039584357900877853),(70,9150404799259365212192),(72,7505070978810781986962331767668786),(73,1013427026764472460),(84,222104838832168),(85,136349642924089),(86,13355924648407215857675),(94,136902151209131),(95,6125540256393235927987932551790632),(96,6863017558368448749683),(97,788223404620783751),(98,127005338443921),(99,1121523315976364201),(100,8633941019883402027051),(102,127006143307822),(104,53332488618016),(105,1040449725651345608),(108,6125540257300004097690147737665578),(109,1116992769656299574),(112,619045283798329804801095295090),(114,8855220860884946976800),(115,74962256293718162583183475),(116,136905372737755),(119,8634085146068742013019),(120,108208048306936699987476518),(121,128103306305670),(128,127006143799410),(129,9150512885651294593079),(130,8892371081156611137708),(131,32038784983802034270830602),(132,1085496166010282159),(133,432),(135,311),(136,846823530906807084782120206423),(137,129205167054983),(139,106110590083127),(142,8670983145520625279090),(143,8670983143871089336518),(146,8633760840166997958711),(147,7464226349789387355817909219360840),(148,4594454426482128090202614201080816715860148256),(149,16846119026),(151,16846266539),(152,136903694753945),(153,136904298733721),(154,136905640812658),(159,129205569708205),(161,1360113478899417126),(162,1085494517279613073),(163,594278926598772041047759052832),(164,9150422813657874776121),(165,8855274924974552252467),(176,75566719235055623102505130),(180,33851841631294956146851856),(182,788225053955506321),(184,132506923147310),(185,560805281397815644977811022260677948833824),(191,1121502421832638609),(195,8892375591353576726673),(198,1013428127148507250),(201,1581110),(205,235859404849239),(206,75264524655616365983866994),(207,1085498914386649202),(208,15772016754),(209,1099004767009914994),(210,75564800543959236167942259),(211,74962293016047529969778833),(213,9150666050926625734753),(216,132502896451729),(217,36574212409954727564607520),(218,1126015367980163186),(219,12987052816778924843040),(222,1008924526984232993),(226,11806425149670160793647),(229,702645114417717281),(230,1396146674501828646),(231,170428060852274),(232,170428060852262),(233,170427993702438),(234,13355924648408021327914),(235,1121528814138826959),(236,64986884085251872930521121),(237,103371644061172647422779471),(240,299615947804099218073278840870),(247,11806208973589042167833),(248,1035928528602734689),(249,53171087450457154961402472054162456601),(253,128657490829387),(254,1396172513092231215),(255,62129386946608),(256,581901340000777810079152406642),(257,9150666030035837517881),(260,16175161458),(261,11437499296285878313007),(263,106114617516185),(266,136901614207129),(267,5050916749138885196864423306862706),(268,413),(270,1126024165750882418),(271,106115355271223),(273,1414163272303001642),(274,172627352576050),(275,172627352576042),(276,9150666053128802877545),(278,74962256262181963698995232),(280,75869245635170037501493400),(282,132504104542361),(289,1950115267258802223),(295,138003944398963),(296,6862891440529069260833),(297,8855446079355061403737),(299,1085496714558021798),(300,544971292731113504),(301,8892344073853638926488),(302,15772377263),(303,1080969473349263407),(304,1126034062429274226),(305,1396179110363324454),(309,1121528814138679501),(310,1441187618913452080),(311,1441187618913452064),(312,1441187618913386528),(313,1441187618644951072),(314,1085491219684516033),(315,106115221299246),(321,222656742391880),(322,1008911879848984609),(323,69520835506133846121111594),(328,63225878470703),(329,846782120068758970748452814854),(330,4464621029226359218201),(333,3758546994),(335,98531328466168114862940166),(336,9187460451637516640371),(337,1085494517682487497),(338,1013429776818970759),(339,1121502421362909329),(342,614090803336724210853124178064),(343,103911029956655),(344,1085473624880963741),(345,503677388429974213412066372579163946541100),(346,123709487816849),(347,33853797224876791600390188),(348,614090802156006471751007666320),(351,8597218685024632193230),(352,64987511373656509765525644),(353,1058466323519627468),(354,1761437),(355,75565611903423514411466807),(357,103915929821352),(358,106114617548957),(360,225331384385924658206408327174),(364,71939720212593926441656458),(367,269898132273184108093777444874),(368,55497418989722276008234279252146061382),(369,127008090284239),(372,9224426000128558121099),(374,1121523315238363340),(379,1121528813870309583),(381,69521536658088626178605256),(382,8855220860884947009568),(387,15200626076826045120544),(388,75259875432023019672231986),(389,1085498367181070481),(390,9150593984536695742522),(391,15772475506),(397,4464630028179209642009),(398,36574175444400187866800160),(399,1085491220087242909),(400,8818557095911009960143),(401,1761304),(402,70730204191755526925606976),(405,1121531011081502901),(407,15052980063343929983001),(408,1085498367181193392),(410,343),(415,1080943081916399648),(416,16846250098),(417,589330188904010248930930598026),(418,123709488226461),(419,1071983169514365067),(422,1013429776818602129),(424,129208120270962),(427,172630640910381),(428,123709555286161),(429,8855301948774091194429),(435,134704402956403),(437,27506272503542194532073478),(438,1008911880117485601),(439,5030631862445970836595770831593519),(440,120410819158130),(441,15705333875),(442,1013430877001801873),(443,74960485050426290113871919),(444,11806208973589243469849),(445,11806208971389616201745),(446,138005152817266),(447,103371644007129452095668311),(449,112443752355270242096021554),(450,113652751966364216383176756),(451,1071962825931669649),(453,9150094003055649742880),(455,213860313587730),(456,16845856882),(457,1125997770021953587),(458,105565599793213),(461,9003002018100078502036),(462,41210936217151951820151936521968410656),(463,6936809416135599331503817682403334),(464,188022394642514),(465,188022394642502),(466,1585320401323098144),(467,8855139796093801996316),(468,15436816583),(469,614091106047884525270910443672),(473,1824024375511933004),(478,5906292818),(479,1693419988130136120),(482,12618117938603604238415),(484,13872496541113814548536),(485,8486511197880870289497),(486,132506654826610),(494,132506252443801),(499,136903761952921),(500,72543149938081230081458264),(501,1657386792527724592),(502,1121502421631434909),(505,1657386792527921200),(506,35738154827808),(507,190221686366282),(508,190221619183690),(509,57181517660198),(511,75264524655623515695136942),(512,136354475982937),(513,428),(514,1116998272919207993),(515,75565981279714385390551155),(517,1396182408629633049),(518,129206509297839),(520,1824008982483238941),(521,130854837149869),(522,1837521980522823709),(523,8523233532751855820915),(524,3431499767861029175324),(525,1130532163961700467),(528,1558366973212639306),(529,136904298848413),(530,12986944724889504055321),(531,123160135155868),(532,12987016787981636993041),(534,284755528844439867558176677917),(535,106394622638968621897539616),(536,12987052816778052313120),(537,75566202636138018929696882),(538,1008923428546789520),(539,123709823811729),(541,544988887400505424),(542,136905641074802),(543,9187564043223428407471),(544,1657386792259289136),(546,53332220182560),(555,11806208974139200765984),(557,15436898419),(562,1058462474557333643),(565,53332488683552),(568,127008291283058),(569,1117005966950203439),(571,936854836976165004),(573,9187564045425673248975),(575,15973441650),(581,1008889889078911009),(587,9187564045425673085073),(589,4027015210),(590,1085496168560468137),(592,66524144877593),(593,9187564043225643262066),(594,66528238829624),(596,1071985368805884019),(598,420),(599,8486466127797655748697),(601,416),(608,8892402623949208682653),(609,614090803816416128959495463119),(610,9261323997923455459535),(612,130857655951531),(614,123709823770777),(615,1062978719843958954),(616,9224444022772263690413),(617,130856984903887),(618,75566645434563579969175720),(622,13429720619805338624043),(623,1639371844329496620),(624,72542633564357355064721440),(626,424),(627,292766964819165209),(641,130853696258094),(642,3959832618),(643,1126024166489366642),(644,1126024165952209010),(645,9224493557421235150962),(646,9187564043225978830963),(647,35737886392352),(648,7896044216647773003834),(649,12618090917005437362255),(650,123708950945945),(651,136903225057395),(652,71939646596776408078753966),(653,75566866754955670596518002),(655,8892267506062165672111),(657,75264487703576477149823091),(658,12886040637),(659,4243215057748501389391),(660,35738154893344),(662,63228093358167),(664,15772278898),(665,871582331471207838678326116464),(666,11806208973589176360985),(667,13356370509719403192362),(668,9187473962985214902387),(669,11142297321521979711530),(671,8338914727845095194738),(672,11437526317883374034969),(673,1121520564580032626),(674,75264487744117670560833736),(676,299615645461891771489036132384),(677,16175194339),(679,1666466566462398514),(680,14832787571),(682,9187559536325937012850),(683,13577312602188029493265),(684,1099009712664731762),(687,36574175444396339576037408),(688,71032952232058840738758770),(689,4132561606655254822952),(690,15973703794),(691,1121523313761656947),(693,9224389965831766196338),(703,134704738500723),(704,481918149437308975),(708,9224493557419087405170),(709,9224389970231691722866),(710,3579078221850168524829),(711,508960090381549647),(712,26391433527334),(715,544997684231733304),(716,11806208971939372072977),(717,8486322008206566809616),(718,508960090113040416),(719,12987016787981637378080),(720,1080990362527006776),(721,544988887132012576),(722,8892402627797499715784),(723,213308745809960),(724,224851335921670),(725,224853617901608),(726,3449143),(727,8043483061248158343201),(728,292764765258981393),(729,3547451),(730,123708951314577),(732,63225945612343),(733,8892402628897749467343),(735,3514653),(736,569508639911113083534869594227),(738,1121528814205984817),(739,3187043),(740,3186983),(741,129204428857483),(742,960732746783178471124440047654),(743,66527433523256),(744,297137346941367964621597106216),(745,8356949515742184425547805761994777),(746,106394622638973023098249248),(747,56630755123279),(748,3547439),(749,1540284404713799705),(750,1558374128562061404),(751,292764765259038737),(752,75264487744115471537471603),(753,9187564043225643245683),(755,3547447),(756,36269877760486248263516184),(757,3350841),(758,85766269313049),(759,8855274904080005603375),(760,75264524655623513480536238),(761,8634089657373205602418),(763,11806208973589243494429),(764,58830449360938),(766,1121523314097250473),(767,1121528812863414441),(769,3547457),(770,129204361674891),(772,132506252337354),(773,1008911880117420065),(774,1121523863517569138),(776,11142342363015744405542),(777,1067457028019396764),(778,3948067152569081397327),(779,963853889651212320),(780,508942496047562769),(781,3514703),(783,74962256325246109491724454),(785,7505070978810781986970028349177906),(786,3514711),(788,1396148323769171987),(789,9187564043226246914162),(790,129204361732241),(791,5839142982),(792,3514715),(793,869291489065623599),(794,8855473083362115977272),(795,1058466873409683663),(798,3514721),(799,111829881547431942942285874),(801,11806997106822568337440),(803,9224493557421100908658),(804,7505085835300621971024521898885170),(805,3449191),(806,35738087669789),(807,508942495779250208),(808,132506251927705),(809,4827795380056926136524839566237811),(810,936852638154465425),(812,3416427),(813,3481963),(815,436899197003243549),(817,1085494518957400233),(819,1013431426757615773),(820,481935193277063238),(821,544988887064903712),(822,58827831918639),(823,3449203),(825,4464621029226963460152),(828,11806461178467179749408),(830,1008892088639684641),(831,136902151102633),(832,8670987648569691291822),(833,71939609680763667063554182),(834,1035949424625729650),(835,1253514),(836,63225878478903),(837,1544801199621603384),(838,9187564043225978699891),(839,869297544567799922),(840,136904768463029),(841,63228026224727),(842,614091106047884545614090428616),(845,1044962122311065775),(846,74962256122560483270262928),(850,9261351021170822717648),(851,981897978128842799),(855,8855121781696299016225),(856,58827899101231),(857,9150593972439249518625),(859,1116978479695863836),(864,1008923974476701785),(865,103372308143979643743690822),(870,1117015863091470423),(872,71937543145445929473466401),(876,15772278971),(877,1058472920589369458),(884,72542633564303475236790304),(885,3758546982),(886,104580717454789901032243264),(887,8671010166016662798450),(888,11437499272096421175334),(889,12012945463),(890,9187564043226247209074),(891,136902150955153),(893,7261682063565781206096727329161263),(896,7626800098753644282063944331755574),(897,41709295306001576457364605936927137838),(899,8302016736649750888562),(900,12953534643),(906,83571004416057),(912,7342801794834034060705374474338346),(922,1116998823077904536),(925,436884901942657053),(931,74961887183172657987985472),(934,59487983428382150590640564383324520527),(935,117660697428102),(936,136905372737693),(937,1121523863517495464),(938,71032915262005098922950770),(939,1117015867252736089),(943,1117024664621424808),(945,986394433749975220),(951,1794231),(956,8486466157489234174016),(962,1121528812863561843),(965,9150454357554682364056),(967,8302030246898474532978),(968,1058472370632253579),(969,9150454357554413928600),(970,1071987017670844618),(971,127008291545202),(972,1441253589946597408),(973,114905475416096),(974,123709756219537),(975,15772475579),(976,596759038655765886427819483292),(977,136903694753961),(978,371),(979,1058472368484507787),(980,93700015999248376886198328),(981,1080917242789093408),(982,103916332499115),(984,131950724382748),(985,106114953126063),(987,3481959),(989,7261682063566002567025611843829807),(990,12483764403),(991,517972784979566639),(992,119311240405195),(993,1071976022554566854),(994,1540297598853234713),(996,1253462),(997,113811266027566),(999,11806749408842458857489),(1000,8265006138415385100321),(1001,436884901674221593),(1002,75264524664630714949877933),(1003,3394610777814605455402),(1004,277330306866150151540777033775),(1005,8781519472781621002379),(1006,1071980420265459857),(1008,94015962177591),(1009,75264524637605818315497672),(1011,8264979098125117898785),(1013,12322906976431257542726),(1014,1121523864993988761),(1015,8707921675160735047850),(1018,6862891436133170233377),(1019,9187577554574884929689),(1021,9187564043224904753297),(1023,8855419053355559501905),(1024,886401642377635721902182555727),(1025,1121498023584923801),(1026,132506252353552),(1027,1286278),(1029,869296995013394588),(1030,1121502422168215697),(1032,1013431426891784399),(1033,131957301846209),(1035,8781686107067345354886),(1036,13208332681418425950255),(1037,16778911919),(1038,123709286916303),(1039,1794182),(1040,503637843795665278202165327131776219758632),(1042,3449175),(1043,103911566827575),(1045,7600923335263932358715),(1047,9187564043226247004313),(1049,292766414526455825),(1050,96718234826095207838384153),(1051,106114953125934),(1052,1121520016770400409),(1053,9187564043225642967215),(1054,1532038),(1055,213310893555784),(1056,12618090913706902478873),(1058,136355885326525),(1059,1040455772629491847),(1060,8486434621845811880075),(1061,3416411),(1062,130857320439991),(1063,16779108398),(1064,127008023118031),(1066,1103488024061608092),(1068,8043645190834743615543),(1070,136902151200949),(1071,71939609680763667063554187),(1072,4464621008333423632416),(1073,123708951339183),(1075,1121528813870227632),(1076,1396217597028425783),(1080,1121520017106231513),(1082,1013428677575827609),(1083,13208413754460270542886),(1084,8634112177563386011744),(1087,16779141295),(1088,91277847448039477437923375),(1094,123709018407069),(1097,8486484158686758821927),(1099,851282596570955932),(1100,1761418),(1101,1414193508939948087),(1103,508942496047685664),(1104,17833685210871661313736710),(1105,3416435),(1106,130855844044935),(1108,1116976274834137143),(1109,1058472919313989746),(1110,8634058125027579388042),(1111,1085498367650832557),(1113,9150639005139001606187),(1114,132505379938511),(1115,109411771653779054783848495),(1120,117659959230603),(1121,96718529974000387191210001),(1122,111225640025575111036100625),(1125,8892402627795620364456),(1128,123709756735695),(1129,75868655510502512621174958),(1131,8634112112688173015079),(1135,1058459725174530187),(1138,132506252443863),(1141,114363102478511),(1143,927847086018789423),(1146,16779190479),(1147,136904298930380),(1149,1071971074416369799),(1150,123709890977992),(1151,136354877808745),(1152,1794263),(1153,8634112159971199967296),(1155,130855844044939),(1158,132502896590993),(1159,1121515068766822581),(1160,132507124900047),(1162,113813011087535),(1167,12953493680),(1168,1080970025589129360),(1171,16040878255),(1174,8523413693231168676015),(1176,15101264077),(1180,1117016417008984216),(1181,11585424574180468678711),(1182,120410348306460),(1184,15101296841),(1185,8781690634858846077094),(1193,132506252435609),(1194,1121528813870252205),(1196,9187564045425672847533),(1198,8892402628897749573840),(1205,1286297),(1206,15973834866),(1209,16779141327),(1210,188029843734615),(1211,136902151102621),(1213,118761685926023),(1214,7600743172038122463310),(1215,8486511180284925698087),(1218,16779141351),(1221,72543851184603352083792016),(1223,8486331036855090659496),(1225,16779190507),(1226,1085495067438080145),(1227,132504104591530),(1231,71939646596776410226475208),(1234,129206576603275),(1235,1013426476203253900),(1236,1058469621718966472),(1238,1017933926738837618),(1239,130856984895633),(1242,1121530461929537689),(1243,8043744292572977397912),(1247,15101239504),(1248,127007553347722),(1249,132505111486662),(1250,100949475365906288218857546),(1252,1121528814205984976),(1255,132506856317129),(1257,1071977121797759181),(1260,1558308699096408138),(1261,16779108559),(1262,16779190503),(1266,1499274),(1268,1558304301117038671),(1272,856725237389638863760793460790),(1274,1837521980254511180),(1275,9187564044875917402320),(1276,106115490021547),(1278,128648968003659),(1280,9187559539076595622088),(1283,8855495625552529318092),(1284,106115489988665),(1287,12987016787981905813536),(1288,8855306451275415355536),(1289,9150598488137800417432),(1290,132504104689837),(1294,136905372737756),(1300,138000454729894),(1303,132504104698001),(1308,132504104607790),(1311,1071983720075436198),(1317,16175161531),(1319,1085496168560730313),(1320,1085494515534741673),(1322,16175161563),(1323,15772475611),(1324,1794201),(1327,132505379938449),(1328,136903762043084),(1329,102266259734699),(1331,136902151110809),(1336,12618117945200271351833),(1340,1612416766616059942),(1341,1540284404713701401),(1345,1085496168560664777),(1348,7121253952753992081542),(1349,195166803951656),(1353,123709555335325),(1355,8781704141259211849866),(1356,15772377295),(1357,8781690624962771632329),(1358,127007553347719),(1359,1842034374364004401),(1362,1071983718196101225),(1365,8892402628897749467339),(1368,130855776862347),(1373,28724166703),(1375,1396179110363332663),(1376,1071983718800375943),(1380,1121523315305160857),(1382,1121530463137489065),(1383,846820508149536170097108516951),(1384,13577348635934797389872),(1389,1950117466550525999),(1393,131954280636463),(1394,1121520016837714127),(1395,1080987069696835665),(1398,1053944579802652841),(1399,106115221545105),(1401,1499293),(1402,1368202),(1403,123709890822301),(1405,1639371844329545772),(1407,136903225057464),(1409,1071985366658310310),(1413,106114684625049),(1415,106115020071065),(1416,106114483200145),(1417,106115221594269),(1418,869298643475431581),(1424,130853629149223),(1425,1121520017039106255),(1428,15503909071),(1431,1049465171377447046),(1436,1080981022584717456),(1437,132502963740842),(1441,1080977169931173935),(1446,119860593524939),(1447,1761467),(1448,1080977169931051089),(1453,121510666248348),(1454,14832812243),(1455,123159933321309),(1457,130854300278953),(1458,101716571013289),(1459,85768417288283),(1464,123709689503900),(1465,132504104575133),(1466,1040437628540108969),(1467,579425459663930110099156189318),(1468,1013422628717961364),(1471,6826115059173484216454),(1472,136902151110825),(1473,136902151184556),(1475,119857237205085),(1482,6494028618853308776584),(1484,123709286916241),(1485,1071983716652630151),(1486,130853696299143),(1487,15101198425),(1489,1532087),(1493,1121528814205984944),(1500,131957033476281),(1501,13355929156955920621615),(1503,1837532977048485940),(1513,1053955572166901807),(1517,136904298659993),(1528,106114953126033),(1535,119859250954375),(1544,1121530463808970936),(1545,108202698242195238399959087),(1546,9150548933144977547322),(1547,136904298914000),(1549,126457662332999),(1557,8486430115490425069607),(1558,927843787483856943),(1559,136905372475561),(1561,702645114417979425),(1563,9150620988537844391975),(1565,1008919575893114927),(1569,106115489980561),(1571,106115489964177),(1575,123709555335313),(1577,123705595469969),(1578,589330189346772639095532675242),(1581,16779190447),(1583,1071980421070840013),(1585,136902151151773),(1586,123154295685148),(1587,123709555376273),(1590,123709823328401),(1602,136904298856652),(1603,136904298856605),(1604,7504788693721075031186426613301288),(1606,1085497268340654256),(1607,132506252443793),(1613,136904298438801),(1614,136904298954897),(1617,869293695404581009),(1618,106115221397649),(1622,108202661326189092844003375),(1626,6715299469142836846608),(1629,132503232192657),(1630,12618550336945597931607),(1632,8265136755452319170704),(1633,1121528813870317752),(1639,113643491624268673533354039),(1640,9664323631),(1643,75264524660127114047447193),(1644,111829881506892948957519927),(1649,886401642303803698614343491631),(1652,8855491099955487432747),(1654,8855364976073895190575),(1655,106115422855313),(1659,136349643186265),(1662,117657945514073),(1664,136902151053457),(1667,7600761203479598972961),(1668,83572548182049),(1673,113257281757265),(1674,128655343083563),(1681,96766755168392),(1687,1035941173657387055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564974 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c07b80fd1141 0xaee08585b3044a 0x226215ec00701ae 0x25437341d983b2) (w 0x2d3c0ec42db8d6a 0x1b3c16282da83b3 0x225c0968b7e85b7 0x2bbc6218177056a)) (q (w 0x1be45a782db00d2 0x6f600781bd03b2 0x15c41d684750299 0xbec1cb838d09f6) (w 0x269c64e8c4f06b2 0x1e4c096813707a6 0x310c0dd817704aa 0xbea09bc2b515de))) (q (q (w 0x111a0a6c44706b2 0xe4438441d986ea 0x21d419086850b2a 0x111c3c7881d05c6) (w 0x27e215ac3d50896 0x18c0de42db8f5a 0x1ad40538772837b 0x25436a42f58e72)) (q (w 0x16e204ac1cb0d42 0xebc17142ff872a 0x144075801e860b 0x254367401f809e) (w 0x3ae48686f8812b 0x1e436785ed0e71 0x6f60318899037a 0xc8639286b10f05)))) (q (q (q (w 0xcf62dc82670d11 0x7ca1a4c17b0df1 0x7a0f9c2190bf6 0xaac1a142c18582) (w 0x2c2155c003153a 0x5fc37c4343961e 0x77414680f082ff 0x3c602b81d1075a)) (q (w 0xa6a1a9c5e7039d 0xa0c33a854d035a 0xa0e0a886f8835b 0x1be20b7c16f0df1) (w 0x17f437c4365807a 0x74c0c7839286eb 0x1da21c6c0bb195a 0x8fc06c43938a4e))) (q (q (w 0xe5e11f845681b3 0x66e201819b058d 0x191a163c59f0d95 0x2cc0e8439986e2) (w 0xf5652880b087a3 0x2b3a22bcb5f08d5 0x117625688250d26 0x265223ac2651135)) (q (w 0xedc17044958932 0xa5c50783330762 0xe4c3ad42e1938a 0x1d042ce87768727) (w 0x228c0a586488763 0xcec222414b8966 0x11542d486448677 0xde60fb8378894f))))) (q (q (q (q (w 0x149e0ee83950a51 0x9c2182c3050eb1 0x4f41fa42718c06 0xb8c3ac413d8c9a) (w 0x47a29ec3af0772 0x110208fc2e30552 0xb8a0b9c33302e6 0x1af2154c4f90986)) (q (w 0x96438744c38f8a 0x5ce33281728aa7 0x15f6065860513c9 0x5ce2fd839702e5) (w 0x2a6a1cbc1a10df1 0x18da2d4c8fd1022 0x1be22d4c5a900ae 0x3ec11144fb89f6))) (q (q (w 0x11c623886f881f7 0x1d6a2e1c1e70f19 0x9043eb40ef81de 0xf0c09345e5881e) (w 0xccc2ce8a0f0862 0x17b600c86b48863 0x88425b84df0bf1 0x16ac33086770706)) (q (w 0x12b4337823d047e 0x1b7c32886c68707 0x137e27886f8896f 0xe122fac8b50651) (w 0x13822fec5ab0cee 0x12300c6cb03ee 0x1dda174c12b05d2 0x181e1dc83c50b3e)))) (q (q (q (w 0x18222e5c5cb0df1 0xd2c4e784ef0d2a 0x1dec28987648c3b 0x9fc18081268c43) (w 0x9fe32886ce824f 0xc0609a820d0ae5 0x18ee0f1816504e5 0x382097c12f0a39)) (q (w 0x22ac51f828b06e2 0xbc436d8005019e 0x31c2c484d505ce 0x31e09584f306a2) (w 0x302067c3d70f09 0xafc2b840c1840a 0x199409483f481c3 0x158410b41298432))) (q (q (w 0x51624c817b028a 0x5ee223835911f9 0x34e17183cf01a5 0x26d2102c3e311f9) (w 0x20bc2aa42e3887a 0x2a942e742e78426 0x4943c042f18166 0xd664be8748824b)) (q (w 0x18da069c2a101a5 0x9ac34682c30bc6 0x2c8a150c2eb0546 0x1aea151c8d111fa) (w 0x21c464e431b8636 0x25041b0437182f6 0x28240e843cf8892 0xf5e44080bb02aa)))))) (q (q (q (q (q (w 0x49e19c812701a1 0x147a19cc3c70675 0x1994093433b869e 0xd641e441278432) (w 0x1d143a087490206 0x1c5c28987128207 0xcd619a83c78e36 0x13d44688c5f0585)) (q (w 0xf2620587228587 0x1e4a1f1c0bb0d76 0x13563ce837102ee 0xd620e803511f9) (w 0x112450982c912b9 0x254c13a88d101d2 0x1e4a13ac4ef0696 0xa5439142c982f2))) (q (q (w 0xa5638d871f0d76 0x134a289c1bb0435 0x16da269c34b09de 0xb62000c0430002) (w 0x2c2021c4fd02ee 0x18b413b891f01c6 0x13d409d817702a2 0x1e441cd846482a3)) (q (w 0x70404284271562 0x5f40588b13037e 0x77413e82790306 0x13d438d80bb03a2) (w 0x25b20dfc1510df2 0x70627a8725022e 0x310c5b181bb0fb5 0x1be413b84fd0086)))) (q (q (q (w 0x114c1ab8a8a8087 0x2d401285f90972 0x5542c880090002 0x65411d827b07ae) (w 0x3fc33686b10322 0xc6402187250f7e 0x42c2d985e70bb2 0x1e0c02284b30cb2)) (q (w 0x206c37c40438382 0x11ac0db8304808b 0x2c0a0cac4030c7a 0x1c7a0ddc4fd15ea) (w 0x1094214832d1386 0x1a435d87590a22 0x1a7c40f805f002a 0x1efc38c84030c7a))) (q (q (w 0x2a640dd86f90f06 0x15c10e42d98102 0x1e5c22c812b0e12 0xb6602182d91532) (w 0x1c94182c04704c5 0x1be41cdc10b0bce 0x1e0c3df872487af 0x14ec09081e0884f)) (q (w 0x25ac367412195a2 0x315401481ba8853 0xea43e1402989fa 0x68c508843d0f46) (w 0x15ac38481dd0b26 0x1164007805703a2 0x68e0ee81d080af 0x1c94440815504fa))))) (q (q (q (q (w 0xa437c877d0176 0x42c2f385d9001e 0x2e1c3cd43a98f06 0x11960dd8079120e) (w 0x2e1c19680791381 0x6563b281950cd6 0x14463ac83b90f19 0x2cc241828d0746)) (q (w 0x1d6427c84030c4a 0x554157827a8907 0xe8228fc0ff0b22 0x17e4288846b07e2) (w 0x65428f8483089a 0x1be407f8b290eb2 0x1e0c201862508ca 0x7041d4872509f2))) (q (q (w 0x28420cac77305b2 0x51c1d782131592 0x232a0a3c759067e 0x51c2f88c2f0932) (w 0x1dcc27c84651652 0xb640e083a9032a 0x1e9c00240438086 0x261426282a8828f)) (q (w 0x2e6c1278846832b 0x65443f870300da 0x656209813b001e 0x181417781150ca5) (w 0x2c448f8c63010a 0x65620981950ace 0x4160bc84130209 0x1be2021c0430325)))) (q (q (q (w 0x2e0c13e424f84ba 0x298a154c13f02f2 0x98a16cc2db015e 0x179c00787171126) (w 0x1e9c44c42db8216 0xc1419a433f801e 0x111434387568753 0x1e4a1f8c38715ce)) (q (w 0x1f4217818900be 0x1e341dc87aa885f 0x33643b344658e96 0x126445787528907) (w 0xb2c13d44c5985e 0x14460bc8997123e 0x10c44c8af507e1 0xfc627b800f0f4e))) (q (q (w 0x6cc1e18127107d 0x11a422a85c70672 0x121c1f886f90176 0x10c3a087450e92) (w 0x12b432584b1043e 0x18f43128606824f 0xb145af41b38806 0x240419cc789141e)) (q (w 0x100c31e81b30eb2 0x49e3b9878d024e 0x304c242860d0ec5 0x16720d9c77d0426) (w 0xa5c53d86cb05c2 0x100c31e86250c36 0xb841e583b085c3 0xfbc48087590366))))))) (q (q (q (q (q (q (w 0x1be4256864b0962 0x49c1a0874b10fe 0xce2093c043043e 0x18ba0d9c4030c7a) (w 0x179c1a08297071a 0xb86256864b0216 0x6cc3ac83398efa 0x1be4021874b024e)) (q (w 0x1dcc10f834110fe 0x87c104821f061e 0x5e40178510824f 0x185c1998788805f) (w 0x10c480874b14b2 0x1d640d9874a82f3 0x283c3c441b388ca 0xe36201863d170e))) (q (q (w 0x4c21d8cbf114cd 0xec45738445075e 0x2034573413198c6 0xb143ac81310062) (w 0x18f43a5838d18c6 0x10c0bc81b30806 0x2ec28f41318ee6 0x147a0d9c6f902f3)) (q (w 0xec600787131856 0x1d64021842f103d 0x62452f86548787 0x84c00b80b1145e) (w 0x4d41d8807d10aa 0x316c28482610df2 0x18f43ac83c3185e 0x1c2422c8403135a)))) (q (q (q (w 0x1dcc3c1812b13ba 0x10c10f81270262 0x18c0d385d4843f 0xec6201863d058a) (w 0xd0e5b982350685 0x8ec15886b10df1 0xd0c2ea8a2f0312 0x1e0c201863d0e4a)) (q (w 0x100423543438ee6 0x1dcc1d88343170e 0xec627684c48687 0x1be439280470a3d) (w 0xd0c61783b10a22 0x49c3c18131043e 0x23aa021c1930086 0x1a042658a070622))) (q (q (w 0x49e175858309ea 0x1d9a098c1ed157d 0x1be20c9c6cf1082 0x87e07a80ff132e) (w 0x1f1420584630b9d 0x90e121810a8623 0x129a1a1cbff028d 0x235c13143c38082)) (q (w 0xf2e08585e70f7e 0xfbe13187e11641 0x1bea1f8c9e90ee9 0x1c7c38d8723090e) (w 0x12b4325800f0796 0x111c204852c885f 0xda41d08463875e 0x131619b861488cb))))) (q (q (q (q (w 0xa52265c51f17a5 0x1f143644561982a 0xfc43ae45718f02 0x16261d785d687e3) (w 0x111a2dbc87f0df1 0xb6a00ec3e5003a 0xebc22e42db8a5a 0x80420f818c8b8f)) (q (w 0x338c389411d823a 0x63638f871b0e46 0x30dc25086870d8d 0x6340cb82630176) (w 0x1d64040825d0df2 0x42c2f3800f1202 0x80654c84ad0c96 0x1a5a20fca590ac1))) (q (q (w 0x44424385570f8a 0x5542eac78d052e 0x135452c87930206 0x100c312875900fa) (w 0x47410c867b0cca 0xa1a26aca990402 0xa7467684a701fa 0x121c43b8c1307f6)) (q (w 0x2ec31484ad0c96 0x2d0c239810b0bce 0x5ec2c4810287f7 0x135437c83fb0f3a) (w 0x19ec3ac84b1001e 0x80408e841f0432 0x10c08ec77d1532 0xfee13187248403)))) (q (q (q (w 0xcc145824b0125 0xd0c1528b9d0f66 0x51c09f87a710c6 0xf5c27a800f02a2) (w 0x17bc24381208067 0x42c2ec871f0e46 0x24e05d82190cca 0x4862a084870d95)) (q (w 0x4843c384890575 0x24c40c8469053a 0x192c08585e70176 0xcc4b64093895a) (w 0xce100804309ea 0x2e7a090c063026d 0x7b422085cf065a 0x54610c8665090e))) (q (q (w 0x9c1608813099d 0xc0ec802b0aa2 0x98c1e4424b80c6 0x2ec2dc871a854b) (w 0x92c34e823b054a 0x226416c80630d9e 0x42c2f3833f0df2 0x1f840a9424b88b6)) (q (w 0x17c06a8759066a 0x1fba06ac00f041e 0x24e43f084e905e6 0x4fc3d380d50ac2) (w 0x63206ac00f09ee 0x1df406a86f90416 0x42c2f3824b0eb2 0x1206ac4ad0c96)))))) (q (q (q (q (q (w 0x93403c80b1057a 0xebc3c5823b052a 0x248437c82b50d3a 0x15443f81d9088e) (w 0x4420ecc0d50682 0x3540d04111890e 0x68602182010066 0x12b43258c1b10ed)) (q (w 0x1be405d87890f1a 0x1df40ecc1d90eb2 0xcc02182010342 0x6ec21786f88067) (w 0x80610284cc8343 0x1e043bf81510d91 0x1df4102c0bb0a3e 0x8042b0879302aa))) (q (q (w 0x206c03e88d10df2 0x2040d0812b0a7e 0x162a0d0c00f08b2 0x2141a387090b26) (w 0x92e22c8515056a 0x782126c34d0571 0x1e043bf822902b2 0x1df405d851f040a)) (q (w 0x92c12683450ac2 0x68401486f9085e 0x2ec26541a1801e 0x9360bb86f88497) (w 0x1e4c0aa85d5040a 0x1d642b0810300fa 0x199420186251202 0x29640d082190cf6)))) (q (q (q (w 0x348c04242058efa 0x2bbc629817700ea 0x2004241872280eb 0x52c3c1874b089e) (w 0x19a20bbc759001e 0x1d2c60d8767066e 0xa963c482958d6a 0x18c3ac80750f06)) (q (w 0x8a4609874280eb 0x1be40c680bb0a3e 0x814256864b00ea 0x1df40d080630eb2) (w 0x24c41b0844a80eb 0x7b42d083af031b 0x4841628b710f1a 0x5dc3be41218d9e))) (q (q (w 0x192c21786f90242 0x8140d084ad0cde 0x5443c6412180ea 0xb143c981550f12) (w 0x5463be80750d9e 0x2bbc6218aed0a25 0x15640a74177801e 0x9f408d88450f7a)) (q (w 0x554166807904f6 0xab41e785d516e2 0x484102866502ee 0x19ec0d081031272) (w 0x5443ac80750432 0x15c40d984030c4a 0x15842018625052e 0x1d40a887590206))))) (q (q (q (q (w 0x1df410c867b0342 0xce021803300eb 0x241c0368ae501e1 0x108c05d808517fe) (w 0x179c4d7801d001e 0x1df4256864b0216 0x108c16183430df2 0x30b2078c00f09ea)) (q (w 0x68a090c0bb04c6 0x248437c880b0176 0x42c2f3807d04ba 0x9741b2414f86e2) (w 0xdc40a787410d56 0x326c042414f81e2 0x305c291844682a3 0xfbc1e3417787a6))) (q (q (w 0x1e9c0a881770eb2 0x100c312800f09ee 0x53c078810b0bce 0x84c42a857a8343) (w 0xf4c0a641a387ca 0x100c31283c70eb2 0x1be405d8263185a 0x3c408585e70342)) (q (w 0x11dc058414d829e 0x2e64215860d062e 0x34045b88a010956 0x1c1a0d0cc9b193a) (w 0x7a445041b387a6 0x74c07b80fd0072 0x1afc676828703a2 0x6cc3ac82e10d46)))) (q (q (q (w 0x1be405d81a1185a 0x5341a0855510fe 0x3c408585e7001e 0xa8a01cc77d029e) (w 0x101a078c8d107c2 0x11241ed87c11452 0x145c642414d888e 0x1f840a688fd083a)) (q (w 0x98c0bb86f90166 0x1c9408585e70796 0x53601c837101e2 0x21542b68b5d088d) (w 0x14fc384856b04c2 0x53422c800f0256 0x15a0a6c03900fa 0xa408585e707f6))) (q (q (w 0xd3437c8047001e 0xe400784230052 0x4dc4604057829a 0x18ca09bc00f02a2) (w 0xf2c30680b102fa 0x68c39281370df2 0x326c6808b710956 0x1e0a09bc14d0072)) (q (w 0x5dc3ac814b052a 0x53402b8137001e 0x25dc4db414b8072 0x6cc125814f8df2) (w 0x4dc00e87250296 0x1df402b814d0072 0xce021803300af 0x4de3c085410d91)))))))) (q (q (q (q (q (q (q (w 0xba0a5c4eb1221 0x98c104402f89d6 0xc2c08585e7185a 0x1be405d814b09d6) (w 0x1be4697814d805e 0x13ac185814b005e 0x1aea0a5c0330086 0x74409281ed043e)) (q (w 0x55414388b30282 0x1f437c8793034e 0x42c2f3895304b6 0x1c72092c00f09a6) (w 0x1e0a0a8c71713d2 0x1be405d81510a3e 0x8d420485110e96 0x134c201863107ba))) (q (q (w 0x199c18f4125824a 0x147c09b417d91ca 0x42c2f380bb07c6 0x13c41d58510826f) (w 0x1df409281370df2 0xcc021814b024b 0x1f8c16d8758826f 0x25b437c840916b6)) (q (w 0xbc3a88a1d01d2 0x5e43c1414b89d6 0x1be43a5815107e2 0x102420185110c62) (w 0x287426980e9185e 0xcc09b814b8296 0xc6c39140338086 0x5462968766826f)))) (q (q (q (w 0x1a720d1c4cd0812 0x1d6439281a3104e 0x2a644d7811f032a 0x4da08fc30f09e6) (w 0x1e3209bc759182a 0x18c36787250262 0x4c6187810b0bce 0x2cc34384f310bd)) (q (w 0x113408585e704c6 0x12b433787590906 0x2cc4a141a3861e 0x1c942418263089a) (w 0x179c33781310eb2 0x47c279810b095a 0x1be208fc30f14ae 0x45437c413189ee))) (q (q (w 0x43608686f8822b 0x4620bac1750df1 0x54c37c41198276 0x32e06586f882a7) (w 0x1be20d3c4fd0df1 0x4ec0c5416b82d6 0x7a648a86f88317 0x1be2102c13b1241)) (q (w 0x181437c421f924e 0x8d609d8a108453 0x1be2125c8ad0df1 0x2dfc37c425b95da) (w 0x30e06186f884bb 0x1be2130cb650df1 0x2ddc37c4295973a 0xad634d86f88547))))) (q (q (q (q (w 0x170215cc13b131d 0x19437c42bb8276 0xaf616686f880cb 0x1be2160c13b07fd) (w 0x310c37c42c398b6 0xb6e59d86f8859b 0x234a107c20f0df1 0x40437c42e18276)) (q (w 0xbce20986f88203 0xbf218bc40d0df1 0x4ec07242fd8276 0xc6e62a86f881cb) (w 0x1be218fc92d0df1 0x205c37c41b18362 0xd1642486f8867f 0x1a72089c1130df1))) (q (q (w 0x4ec28c43618276 0x8c611886f886cb 0x1be212bc2570df1 0x20ec37c43ab8da2) (w 0xf2e42386f88793 0x1be2062c0c50df1 0x237c37c43cf8ff6 0xf763d386f887af)) (q (w 0x1be21f0cb9b0df1 0x2c0c37c42b18562 0x42608486f887c7 0x1be20b6c16d0df1) (w 0x4ec31a403b8076 0xfc621f86f887df 0x1be21fdc4950df1 0x218c37c43ff96ea)))) (q (q (q (w 0x4fe09f86f8880f 0x1be21eac3d50df1 0x41437c42c98592 0xb6609d82d8820b) (w 0x1be219dc33b0df1 0xe1c37c40c18182 0x6ee0dd86f8870f 0x1be20a3c1470df1)) (q (w 0xaa437c4145828a 0xa601486f88553 0x1be2206c57d0df1 0x144437c4195832a) (w 0xd0e1a186f88827 0x1be209dc13b03b1 0xbc37c41d98cfe 0x10760de8758805f))) (q (q (w 0x460298011165d 0x540a984c903d1 0x13d400781470026 0x23140df869e80a7) (w 0x86408586650bce 0x1c7c38d87191532 0x32920a9c0530e46 0x1e440e8808503ba)) (q (w 0x113404941bf9532 0x1a1c1b0823b02c2 0x13d425880bb037e 0xd0416c81bd0f22) (w 0x54c08585e7060a 0x1df4021841d00a6 0x175c02f86cc80a7 0x24f2049c41d000a)))))) (q (q (q (q (q (w 0x2c520a9c6a3013a 0xb3413b808501c6 0x4c41ee813f070e 0xf0c65640e3801e) (w 0x18a4256864b007e 0x58608585e70176 0x6fe08585e7060a 0x1d2c0df83dd0125)) (q (w 0x1074258800f0e4a 0x1df402980938086 0x4e4047825480a7 0x28bc48f8051191a) (w 0x3422028c34f0312 0x1440de87910d0e 0x1463b9804300a6 0x107438c81610e7d))) (q (q (w 0x14404940538086 0xfb41a140518efa 0x2a64007813f03b2 0x1b7c04c86c6811f) (w 0x24e3b486f714b2 0x26608585e70241 0xa5c53d8a590d75 0x341a090c7190e26)) (q (w 0x58434380731946 0x179c090826300a6 0x107425688250216 0x2ec0218d010102) (w 0x93c0498a990962 0x54a029c04300a2 0x48461d809902c2 0x93c25688250962)))) (q (q (q (w 0x14c021841d1532 0x2a6412780531a5e 0x1ce1b4830880a7 0x42c2d982131275) (w 0x24c1f68c328127 0x11840ff40998e4a 0x98c66c87690092 0x1c643b686a90eb6)) (q (w 0x12b42f3866f0132 0x23c4b68ae70216 0x4fc15481d901c6 0x144021841d0262) (w 0xa9c042404980a6 0x6f43c880531a02 0x1f9a028c0510086 0x1440de87910d0e))) (q (q (w 0x42c2f383050086 0x14627a896d0092 0x23e08585e70751 0x23c04cc3390e95) (w 0x1074029804900a2 0x2040dd40498086 0x17c10d40298052 0x93413b825d04c2)) (q (w 0xac43d04051801e 0x14e51c84df0826 0x5b2047c6871865 0x225c002812d0026) (w 0x204166827700fa 0x38c03e808e81c7 0x38e02187730102 0x247c12d82cb00a1))))) (q (q (q (q (w 0x14612682cd04ee 0xa40718783054a 0x124029841d001e 0x2c445c141218086) (w 0x5fc13b88c1010a 0x48415281bd001e 0xa4071878300a6 0x10c20e8049001e)) (q (w 0x14c0bc872480a7 0x1263be80490f06 0x14e3f3896b0fe9 0x93448f82f30161) (w 0x1c62042c4fb018a 0x2a640ca405380a6 0x31618784fb020a 0x1b3c27d805f0d05))) (q (q (w 0x1ad424180a3089a 0x12b433781bd049e 0x179c13180b3018a 0x14c187841d0216) (w 0x28e0218049010a 0x1dc425086870d89 0x98c05982290146 0x14c0cb810b0bce)) (q (w 0x1241878043010a 0x318c15e80b08147 0xc3c0498c33018b 0x28c3b981d9010a) (w 0x124021808500a6 0x24e01d81ba80a7 0xaf408d83e10009 0x21404780a389f6)))) (q (q (q (w 0x12402180530ee6 0x76406240538076 0x8ec0a08222810b 0x65c2d9886904f2) (w 0x1c9408585e704c6 0x23e024830f00a6 0x296420e86930e2d 0x6f43df830d026e)) (q (w 0x10c029808f0f06 0x38e04486e6818b 0x17c3ab83e90d62 0x14c0de8081000a) (w 0x1594276807d0e4a 0x10c06280490f2e 0x46e3b9808f0f06 0x48627c82ab0009))) (q (q (w 0x120424285cf0f19 0x9e439a81b50b26 0x1ac4336823b0392 0xd8c146851f0166) (w 0x1d5c36785db14f6 0x12406281bd12d6 0x107439284ad104a 0x14c021808f0f06)) (q (w 0x11f40768b0a818b 0x1c242c585930c3e 0x3160628772825b 0x48627c89070241) (w 0x27635a809d074d 0x4843a589e90ffd 0x1dcc21d832d013a 0x1e34259884b0092))))))) (q (q (q (q (q (q (w 0x10c20e808f0f06 0x27608d80c516be 0x62413e86130a39 0xcb402586b5145e) (w 0x27427687730876 0x46c062878d16be 0x12e0218049083a 0x8ec13c8c471705)) (q (w 0x2964619409d8d62 0x1f43928773013a 0x14c047804b0f06 0xabc13c409d8086) (w 0x203468480c58426 0x1e0c63187250ee6 0x10c029808f0096 0x30cc155806c8237))) (q (q (w 0x13e439280c50ee6 0x1243c181bd001e 0x10c029808f0096 0x163a036c11b013a) (w 0x1d2c3b98b5f19fa 0x1b439280c50a66 0x86431c809d0236 0x23c3c1804b0762)) (q (w 0x12402181bd00a6 0x1263ab83e88087 0x12e2268cd906a1 0x10e00780430e1d) (w 0x13e402182eb0b51 0x4dc13a80e680a7 0x1efc46880f10402 0x1e5c0dd83730f06)))) (q (q (q (w 0xcc021808100a6 0x1b6434823480a7 0x42c2f3811f0ace 0xc3c27c8195135e) (w 0x1c9402980430066 0xcc27c80431222 0x27614682f0811f 0x2282062c08f0f05)) (q (w 0x2e405a80e7848a 0x24c28f86b10cda 0x1d9c37383f705ba 0x1c9408dc4030c62) (w 0x102428a808f00a6 0x4860628043099a 0x4e60dd8079136d 0x4e609c82af06c1))) (q (q (w 0x13e44d780c50242 0xcc04787251652 0x13e4488804300a6 0x26da047c0430066) (w 0x23c21180c5803a 0x13e44d780531652 0xe2019c0430066 0x15c03a40398296)) (q (w 0x1e0a029c04309a6 0x2043cb81bb0f7e 0x39a047c1c100a6 0xfdc336832105ba) (w 0x100c31887670dce 0x1334204811a81cf 0x1c9404787830a2a 0x1e0c09c80430382))))) (q (q (q (q (w 0x26bc0de8725011e 0xcc0e0805309f2 0x13e402189110086 0x312047c1c100a6) (w 0x26bc047842301e2 0x7040de805309f2 0x10a019c0330086 0x4ec3be4053823a)) (q (w 0x14c02180d5072e 0xc2c69740538066 0x14c275802f029a 0x295c017c0430066) (w 0x18c0d1872480a7 0x14e029802f0066 0x1a7c0be803d0591 0xc2c01981370e26))) (q (q (w 0x10c187811f09e6 0xc3c08b8053005e 0xe4021402f805e 0x319c4878a888073) (w 0x10c1e9817700d2 0x111c168842080a7 0xb414c83b50332 0xda431783a100e6)) (q (w 0x1c4c35d80530eb2 0x189402180330e2e 0x14e2016c4030c62 0x14e1e9844710d2) (w 0x13cc1f082290009 0x23e64d89b680e7 0x10c01c813314ae 0x2cc029807300da)))) (q (q (q (w 0x4cc01687e104c6 0xec42b3810b0bce 0xbc01c830f14ae 0x49403a402d8086) (w 0x187a017c043005a 0xdcc01784fb07fe 0x1f840598291005a 0x1c9408585e704c6)) (q (w 0x14e01687828073 0x17cc04084430069 0x29643c5820502f6 0xb4017807d08e2) (w 0x28a01ac0390086 0x13641b5406d80f2 0x12d41fc828f0532 0x2b43b381fb0fd6))) (q (q (w 0x1e244cf8337089a 0x18c10787590ebe 0x2dc427d86590c36 0x14420186310d6a) (w 0x1ce02184b30e96 0x27a40d484110151 0x20dc247849106ae 0xfac3c687670dce)) (q (w 0x11243c4832d0aae 0x8c4156815500aa 0x14c35a874b00e6 0x144427806d16e2) (w 0x18c410c86650066 0xb408585b30806 0xbc01c87250086 0x113429b4051806a)))))) (q (q (q (q (q (w 0x3fc629812d0d4e 0x39a036c04300c6 0x2d405c8c6d0812 0x14c28f80b300da) (w 0xbc392803900a2 0xcc02184b30cb2 0x1d2c668802d006a 0x2a2a036c0510066)) (q (w 0x128426d84530322 0x1d9c36788b703aa 0x1d2c07f878d0f12 0x147c05a84b30cb2) (w 0xd4028805300da 0x117c01987250072 0x1544724035805e 0xf427681048073))) (q (q (w 0xcc3a5830b0d6a 0xbc021803509da 0xf405983e2805f 0x1ad43a586cf0816) (w 0xf8434140358f1a 0x1efc3f080b309f6 0x5dc08585e704c6 0xbc016803306e6)) (q (w 0xdc0c540518086 0x126c11d827b006f 0x81407f880b0422 0x1f4029805108e2) (w 0xbc02b803306e2 0x213a029c7250086 0xbc02b841b0522 0x14c01687250086)))) (q (q (q (w 0x15c173808e80ab 0xcc01780550366 0x212036c04300a6 0x1b435689b7007a) (w 0x1d0c02a82e70366 0xbc02b802d0066 0x53a02ac0530086 0xda00ec043003a)) (q (w 0x8ec13d82790422 0x6cc00e80ff0936 0x14c02a806d00a2 0x10c01980570e4a) (w 0x1834058401d805e 0x2872019c4990c56 0x127452780330d1a 0x10c016801d0296))) (q (q (w 0x76007870f005e 0x17ec13981550529 0x65c0f3829a805b 0x2cc0aa8282805f) (w 0x42c2f386f10a1e 0xde05d81d28067 0x176407b81590285 0x2ec243810b03c2)) (q (w 0x86401680048087 0x17f2016c4f503ce 0x19ec0b28163047a 0x79c10c82590a52) (w 0x14e11081d280a3 0x1ce40a3805f0915 0x29434386ce80ab 0x1b600e873880af))))) (q (q (q (q (w 0xb60e383dd005a 0x1b401688610f11 0x1d2c218877c805b 0x18e433287890ee6) (w 0xb6258802d0432 0x79c20e83b90b41 0x1e343b9802d00da 0x1ce44c8728805b)) (q (w 0x179c03ac3d10505 0x21612c810b02aa 0x1b40f3802d09d6 0x191422a8818811f) (w 0xca42d586f1051a 0x56c2f3864b047a 0x12b4294834f02ae 0x2ec35a82590216))) (q (q (w 0x79c392877d0bbe 0xb427584b1011e 0x79c019408f80da 0x333c24681688147) (w 0x8f444c87590032 0x86429481230cf6 0x13fc3a5877d04b2 0x23c39281e7005a)) (q (w 0x660e383dd00da 0x1df2047c3410585 0x42c2f380ad83fa 0x1b40f38019018b) (w 0xf7402b40198ee6 0x39e0f380c481ab 0x352078c1e70485 0x71c00c806d01ce)))) (q (q (q (w 0x201c1a788fa81ab 0x175c1a4873f0506 0x1a1c245836d0d82 0x6f427581c707ba) (w 0x3c43b4872d083a 0x6406a872d0ed2 0x663c6802d003a 0x1a1c35e83c100e5)) (q (w 0x1012016c01d0b2e 0x74397802d0d0e 0x201a016c1c707ba 0x14a40aa8395052a) (w 0x130a039c1e704b2 0x1cc03640d58ef2 0x98a039c01d0262 0x2ec021810b0bce))) (q (q (w 0x7443087110e5e 0x323a021c0730962 0x5541ca86b50982 0x79c2ef82590a52) (w 0x10c3c484eb00da 0x10e00c801d00e6 0xa5c3e283c10d15 0x74016873280e7)) (q (w 0x44403986ce805b 0x1ce201862503ce 0x199435788ff0881 0x8643ee832d02aa) (w 0x17c00a88a5052a 0x10c00c81c7028e 0x40a073c02d0262 0x10c20e868700e6))))))))) (q (q (q (q (q (q (q (q (w 0x19ec01681c707ba 0xb63be80e70432 0x179c35f83590621 0x1ce20186250216) (w 0x1cc14b87c50d9d 0x107420186250d0e 0x1302039c1e71222 0x1aaa073cc8f0692)) (q (w 0x1bc0d884b70136 0x1aac07386de80df 0x1bc36380a1012e 0x4c40e383dd00e6) (w 0x64021802d00da 0x1df403681e70486 0x153c15f40198f1a 0x1d2016c5790aea))) (q (q (w 0x42c2f3850f02aa 0x14ec01181068087 0x82c39740238e36 0x42c2f3801d0e22) (w 0xb61ec802c80df 0x1bc411e80b51911 0x7f438d8197047e 0x99c1124073838a)) (q (w 0x18ec0ef802280eb 0x1c7c374815f113e 0x8642fd801d0e22 0x3222011c10b0bb2) (w 0x77c11180f7006e 0x65c039826703c6 0x42c2f381d280e7 0xfd44b5839481cf)))) (q (q (q (w 0xcc23a81e50d9e 0x4c400e873901e3 0x1c9407bc10b0b66 0x1df405d80e68207) (w 0x40c01180e7832e 0x25ac3e841058962 0x1af2083c01d010e 0xcfa088ca7b0d0e)) (q (w 0x15c3b9411781ea 0x71c1ee806d0237 0x47e037811d820a 0x1e22090c7910d0d) (w 0x179c10c85fb00e6 0x12b4337810b0b66 0x47408f872500e7 0x642ad84b1020a))) (q (q (w 0x7945ed86ba823b 0x47400c804303ba 0x1b3a021c06d0262 0x47e0ee81e517b6) (w 0x47400c80430066 0x2a4a019c06d0262 0x49c203834311ee 0x10c12783348087)) (q (w 0x6408e845b038e 0xcc19e8033083a 0x1cc037803380da 0x12c401981050e4a) (w 0xe5c019c0190ab6 0x1844029889e8087 0x17643be87890176 0x8c39c810b0bce))))) (q (q (q (q (w 0x8e258801d0086 0x6f400e8121010d 0x1c00240538046 0x14ec31480fd0002) (w 0x1df457180a70176 0x42c2f385d90ee6 0x1e4402987390632 0x10c01181bd003a)) (q (w 0x107401980430132 0x313c34f40018046 0x94436983e50136 0x32144088446800f) (w 0x1512021cc5f11ee 0x10c5b889a907b6 0x6400084f50846 0x404c85b68003))) (q (q (w 0x8c20e80330682 0x16cc00e80f08003 0x1b439280e70216 0x8e298800109d6) (w 0xd4a019c4bf064d 0x64c367862703ca 0xe5421686e68087 0x1d9c1b4804312d6)) (q (w 0x65c00e87390ee6 0xd2419d40538e4a 0x4011839b00aa 0x75c298801d038e) (w 0x2011c0190002 0x854016405594aa 0x8fc05b85aa805b 0x79427381ef0de2)))) (q (q (q (w 0x179c10c85fb065e 0xb42f640738216 0x1d9c03986cf0362 0x19bc39c87730efa) (w 0x1c940cb84ad0e96 0x8c00c801d00aa 0x442016c00102e2 0x10740de872d0ef2)) (q (w 0x1b3c0f287a880ab 0x189402a80570d0e 0x7408584030bce 0x71c1ee802d038e) (w 0xb6000808f0046 0xb202ac7d30d9d 0xe3c2e6405780de 0x1df405d86f10c52))) (q (q (w 0x42c2f385d90e96 0x15c01680230e4a 0x2872016c0010412 0x15e1e980cf05f6) (w 0xf1a037c39509cd 0x402b875901d2 0x100c312802d0046 0x1bc36740238032)) (q (w 0x8c3a882fe80af 0x40168019003a 0x8e2ef86b48033 0x4275801912d9) (w 0x660b3850e8003 0xb6373809b0d69 0x1c943c6802f0e71 0xbe000830f003a)))))) (q (q (q (q (q (w 0x23e1ba8cbd1591 0x1caa04cc15f07e5 0x400e87110096 0x33e52b8000816f) (w 0xd8c2bb846f0759 0x14ac29781dd0a8e 0x179c2268197157e 0x39e256866f0216)) (q (w 0xd7a078c49f0655 0x27245d585170692 0x4161e5800481fb 0x3dc08283ab016d) (w 0x12b4337800109e6 0x15e4078857481ef 0xf9c04780b1041a 0x1d641b485db0d76))) (q (q (w 0xbc38c871705da 0x133a047c0cf0002 0xbbc1eb822908f2 0x189404740f1822a) (w 0x1d64067840301ee 0x13a4078802f05da 0x10c3b9408f8002 0x39e53080e68087)) (q (w 0x39c3ac83690ecd 0x19bc000844d0a5e 0x39e0178197095a 0x39c5a687e1099d) (w 0x23c067872509d2 0xbc0698000811f 0x1e54078800481a7 0x23c1728ac10512)))) (q (q (q (w 0x182a047c00109e6 0x5cc3c440e792d6 0x1a242d984750ee6 0x1ce410c810b0e96) (w 0x117c00e80f18e4a 0x3de017855b0002 0x3dc39c803b0235 0x2082047c01d011e)) (q (w 0x193c44f863b03be 0x19bc39c81970f12 0x12c410c84ad0bf6 0x74392855b08be) (w 0x1a2207bc02f0002 0x42c2d9873900ea 0x4163928075832e 0x44600e80f781ee))) (q (q (w 0x23e00e80f7011d 0xf9c6618ac91005 0xfec17a810281ef 0xbc0478001003a) (w 0xf242e588988207 0x55403b86b48237 0x1b3c43383cf03ca 0x46c1d783d914c2)) (q (w 0x55413840778ee6 0x25ac5d58671072a 0x1c402184bd0096 0x13cc3b380770eb2) (w 0x1ce41618725032e 0xbc067808f0206 0x16203bc01d0002 0xc4c142860b0d22))))) (q (q (q (q (w 0x3ac1ea85171982 0x12f426389c901fa 0x1dc0de80710586 0x1264279801d0206) (w 0x1660178001011e 0x65c07b80430e71 0xbdc13587250eb2 0xbc04780cf003a)) (q (w 0x55c0f940778002 0x1c202ac6cf00aa 0x15403187590096 0x1d2c3b384ad0cde) (w 0x7439287390ee6 0x33c017800109e6 0x15603b8059011e 0xd3c1b280331391))) (q (q (w 0x9ac07b82850036 0x2da019c49909e6 0x125c34f40638f4a 0x1c6404380a701ee) (w 0x1c40318075003a 0x1540de841d0066 0x74067808f00b2 0xbc00084f3038e)) (q (w 0xbac26887ca8067 0x43400084f30b06 0x16606980558066 0x15402c80530eb1) (w 0x180c3cc40538222 0x12c1f386711986 0x1b40cb87670086 0x1f540aa87590e4a)))) (q (q (q (w 0x138c4ac82f704d6 0xbc0e380530542 0x3c2021c0330002 0xbc021845f0ab6) (w 0x1b2025c01d0002 0xd9c60881dd0a1e 0x25640aa8181086a 0xbc021804b12aa)) (q (w 0xce01980af0002 0xce019801d0209 0x743888423000d 0x1c9408f8688800f) (w 0xbe017803300da 0x6017830f0001 0xbe00081c70051 0xce00e807d05fd))) (q (q (w 0x1f8418d40438e4a 0x1c9400081c7034e 0x1cc214404b8086 0x1df43a58767071a) (w 0x74021804b0e72 0xdb2025c7730e4a 0x14e040807d0d0e 0x12b4337833d0121)) (q (w 0x41c0298197037a 0x12e000801d0096 0x15636485350dc1 0x38202cc5c30d11) (w 0x12143fb406387a6 0x1a2423381dd10b2 0x1d64311863f052e 0x14ac1b1854700c6))))))) (q (q (q (q (q (q (w 0x19bc325844f0a5e 0x1643be8197095a 0xbc39c87830096 0x1c94000801d0086) (w 0x22042808bba805f 0x1ccc39889030f76 0x1bc2021c1c70e5e 0x160405d888104ca)) (q (w 0x10c388404b832e 0x192c08585d9003a 0x42598659095a 0x79c0fe4043805e) (w 0x12e025877c80b3 0x65c02580370ee9 0x179c01780430e4a 0xbe000810b0bb2))) (q (q (w 0xce00080330951 0xedc54f84150dcd 0x167c507817312d6 0x18e43b9874b0d9e) (w 0xbc27d8032806f 0x1d4083402f8e4a 0x109c0174033803a 0xf94225402f8002)) (q (w 0xf8a021cc8704a2 0xf14393406387a2 0x1cbc39687370052 0x107400e8001038e) (w 0x1e1c042873280e7 0x1d600e81c70406 0x22dc25c82d30831 0x13640d6407781fe)))) (q (q (q (w 0x1294247838900ee 0x1de25986590b9e 0x941d9839f05bd 0x12ec247829f09b2) (w 0x19dc22983851776 0x16ac05486450c1e 0x196420186250cf6 0x184405c80b50966)) (q (w 0x8f408585d901fe 0x17ec0f381c5047e 0x1dc2c7407d8432 0x228414d40778772) (w 0x1e3447f8050810b 0x1463928789005e 0x1d62047c01d0e72 0xe543b982c5063a))) (q (q (w 0x1ce42e1878d0a52 0x7404784fb00ea 0x1e241c5873880eb 0x162a03ac01d00ea) (w 0x2cc1f1859300a6 0x170c0e781d1031e 0x6f4017845900e6 0x100c312810b0bce)) (q (w 0x14e000801d00ea 0x170c031c00100c5 0x179c02984fb00da 0x19cc3be40538216) (w 0x1dcc2e187890f1a 0x1ce03a841d00da 0x10743c6807700f9 0x117c39c809f0b86))))) (q (q (q (q (w 0x43c1805300e6 0x1d400e802f0e4a 0x24a029c7730f12 0xb141c640738002) (w 0x116401781c70a7e 0x1d6039874b0002 0x7ec02f836305d1 0x33f460d89c50c5e)) (q (w 0x283c20480750eb2 0x1e24039874b0b3a 0x86431c802f0efa 0x1d600084030c36) (w 0x7419182c500dd 0xdc0ef81d080ef 0x2cc03b87590776 0x16740b981550506))) (q (q (w 0x42c2f380730e96 0x156c39287890432 0x13ec22f806d00a6 0x141201bc77300ea) (w 0x176468a86110392 0x4392810b0c9e 0xde3c4803700da 0x27c367896b0dcd)) (q (w 0x14e0368773014a 0x2743e24037806e 0x1f142e4800a80e7 0x1b3c3ac85a70816) (w 0x25ac3c682c50c76 0x8f411f83950f12 0x14a42fd85e70c4a 0x117c10c810b0806)))) (q (q (q (w 0x1b400e85c300a2 0x77441c400b8e4a 0xf944b583950a52 0x6435a4051803a) (w 0x1e243678c9b03ca 0x7402886cf00de 0x2e005806d006e 0x2c3c4838b00d9)) (q (w 0x1be1ca86b08033 0x2bfc4c540758846 0x314c2118c8707ca 0x193c1ca86cf03ba) (w 0xdc00e889f106a 0x2c00c82190bf6 0xb8c633400b80da 0x1de1f281dd0033))) (q (q (w 0x1b82005c00b0f11 0x162a03ec6ad0136 0xf8c2c9821f0f3a 0xa6c0e8818f0166) (w 0x179c0de8037005e 0x23e000800b0216 0x23c016c96b0059 0x23e005806d0b86)) (q (w 0x8742c583fd086d 0xf8c2c9821f0a12 0xa6c0e8818f0166 0x179c0de8037005e) (w 0x246000800b0216 0x24e35a80a10d9d 0x1b42e1808f0122 0xf9400c408f8016)))))) (q (q (q (q (q (w 0x7740f280198d9e 0x23c01b802f0122 0xb4049408f80da 0x2c036808f005b) (w 0x1b2c04b86e2811f 0x17e401280848123 0x2d42d5864508a6 0x345444086110012)) (q (w 0x7143c1823d047e 0x17ec392802f02be 0x408585d90432 0x1e24004c06d011e) (w 0x24a012c06d0b86 0x7740f2801917b6 0x2c01b802f0012 0x263c4802500da))) (q (q (w 0x6c1a780110651 0x55c29d400b89de 0x3ec159401181f2 0x42c2d9844f0706) (w 0x65c25986590c96 0x660f184ad0cde 0x1c9439c80a30f19 0x6e00e800909be)) (q (w 0x6c392804b0e71 0x179c2ec801d0f06 0x1df200dc0010216 0x1e0c00cc6890032) (w 0x2427f872500da 0xcc00d855b0002 0x662ad80188037 0xe543c684a104fd)))) (q (q (q (w 0x65c004801d0b72 0x13fc39287830032 0x1b4004801b0002 0x6e3a8807c8033) (w 0x9626f812f0a05 0x2aaa017c32d0c29 0x17d4193828d14f2 0x33f201bc4ef116a)) (q (w 0x941968445058a 0x143c1ca815512d6 0x8642fd801d04de 0x243b982c300da) (w 0x1634045846a804b 0xe543738b6707ea 0x940f286cf12d6 0x16f400e87730ece))) (q (q (w 0x159403687250432 0x12e00484df0032 0xcc44b5835d0069 0x154c33c8155072a) (w 0x17ec0e3801d0f1a 0x244408585e70432 0x137c025806d0002 0x14402b407d8012)) (q (w 0x2400e807d0ea2 0xe62025c04b00da 0x1643c640518256 0x1b408585e70efa) (w 0x73202cc04b00af 0x1041c788a10b9a 0xdc314874b007e 0x179c00c845900a2))))) (q (q (q (q (w 0x2ec00484ad0c96 0x1e0c440815b0022 0x1b408585d90e4a 0xde02580010efa) (w 0x18541c7865d15f5 0x1d643a58629116e 0x193437382c50016 0x57435a80370ece)) (q (w 0x220405d801102aa 0x13fc3c18d150efa 0x196408585e70bb2 0x12c39280010966) (w 0x2e004805900da 0x6c43594011820e 0xde03181e71152 0xf8c0098117044d))) (q (q (w 0x71c26f806304ce 0x42c2d985e70012 0x44036800b0002 0x2ec13486ea807f) (w 0x4401f877d1102 0x42c2ec878300da 0xcc2008c00b0002 0xb401fc35d0692)) (q (w 0x137c01f402d89be 0x44016806c807f 0x1c5a020c0090016 0x1c6c3898043005e) (w 0x102017c41d0e3a 0x1d44037404380ae 0x2400e87110e62 0x1c017404b8002)))) (q (q (q (w 0x15403b8242805f 0x1ac43a887750036 0x1d440748395005e 0x17ec00c8009003a) (w 0x10c02580010432 0x2e00580110082 0x33dc2d182b70b9d 0x8fc1ca823d12d6)) (q (w 0x1e340f386790aa6 0x13fc0e3801d0ee6 0x8642fd800b08be 0x46392806d0012) (w 0x19e41ca86510069 0x13b43c68911007e 0x8642fd810b0bce 0x240088001003a))) (q (q (w 0x223200cc00b00da 0x230c1ca86b506ba 0x44527878d0cf2 0x2c00e801900da) (w 0x400482190bf6 0x13b400e80368023 0x179c01680090016 0x1b400480110216)) (q (w 0x173c06e85908033 0x102a00dc1eb016a 0x42c2f381ed00e6 0x2efa016c4030c4a) (w 0x55c3ec85ab0502 0xd62c0805d0322 0x19dc24982810a99 0x8fc11e85ab0cae)))))))) (q (q (q (q (q (q (w 0x333c1df801b006a 0x86433d87730802 0x1c9434480ff03ce 0x2c22f84ff03ce) (w 0x6420e81bd0012 0x44000878300da 0x2014198401b8f1a 0x24a01ac15502ba)) (q (w 0xe54328888d06ba 0x6c527803500ba 0x1b40f380110002 0x2c2768019003a) (w 0x512008c78d0012 0x274c20d401987f6 0x11144278071065a 0x1b3c1d787ed07ce))) (q (q (w 0x1dcc0ee81e51986 0x126427687250d12 0x24000837300da 0x6e01980110016) (w 0x219c0b781750161 0x2a0c21e81350516 0x940ee8cc31822 0x2c00480110002)) (q (w 0x39c24540258036 0x6c01281bd0032 0x2400581c7003a 0x1ad200cc06d0022) (w 0x143c2cc8155042e 0x8642fd82c106e6 0x8fc2b18bba8037 0x219c0aa83f50f06)))) (q (q (q (w 0x2a0c21e828b05f2 0x77c0f18cc31822 0x1964392801b03ba 0x1b427f801d0966) (w 0x641608373089a 0x440e3800b0012 0x32ec10b401b8002 0x21c05383010d3e)) (q (w 0x1b424c801d0e32 0x2400c82c106e6 0x400881c70016 0x3dc36740258036) (w 0xbd4052818106aa 0x135c4e48bab0ee6 0x12cc32c80251776 0xb04226801b0f06))) (q (q (w 0x240e3801d0032 0x1b4008800b0002 0x6e0f286ce8033 0x28744fb868d0de9) (w 0x40088019149e 0x1b22000c0090016 0x128a004c6ad0142 0xcb445a803107be)) (q (w 0x46000870e8017 0x32c1f14019862e 0xa600c8028804b 0xc603583470545) (w 0xa4019c76f0951 0xc200cc1a70032 0xa4033876f072e 0xf8a00cc1a70032))))) (q (q (q (q (w 0xa600880cb081a 0x1200cc019034e 0x2792018c06b0f22 0xe00880310006) (w 0x32201ac7150c9d 0xb5425c4037803a 0xf04395829309b2 0x1af414e80210102)) (q (w 0x1d640308377000a 0x1cbc398873300d6 0x189400180370e6e 0x7425986590806) (w 0x4403380110032 0x193c03081488043 0xd43c440418e3e 0x4400c802100c2))) (q (q (w 0xac2da40358f1a 0x18400480050057 0x201c12840098ed6 0x72c01589e48087) (w 0x1ac41208c65100e 0x6ac00480610086 0x4401a80190042 0x2600880670006)) (q (w 0x103c32f808b0749 0x16fc120873b0bee 0x8642fd84030c7a 0x1ae41d187c88043) (w 0xcb419485d3051a 0x1c3427780db0b46 0xae20186250432 0x13bc01589110e09)))) (q (q (q (w 0x400e86fd0012 0x1874018c0310057 0x2400e87470e5a 0x8437240358056) (w 0x10e0f88765100e 0x7c438c861d0011 0x12e01580310e46 0x1dca021c81f0085)) (q (w 0x12c02180090c3a 0xc601580350062 0xae01880670055 0x6f4387834713c9) (w 0x400484ef0056 0x7fc18184dc8013 0x1144295855d0132 0x16ac11086450cc2))) (q (q (w 0x19942ec866f017e 0x12b411e823f03ea 0x227c32782190216 0x8f406c402b82be) (w 0x42c44f864f0bb2 0x104388403182be 0x1843674035803a 0x10e4d289e48083)) (q (w 0xca2025c0ff0061 0xcb4428875912ea 0x14f420184450c4a 0x1dcc3c6800909f2) (w 0x1560aa833080a3 0x1c94036802b0f11 0x12c422f80190002 0xd2c02140578012)))))) (q (q (q (q (w 0xc3c008805100ae 0x12c3c140438012 0x401a806d0f12 0x24021845f0032) (w 0x1541fa40358022 0x15600e87110097 0x15402586b10e61 0xd2c527888d072a)) (q (w 0x6400e8043006a 0x1e34028800909f2 0xd6030836c8013 0x1dbc387404395e6) (w 0x25c020404b8002 0x1c3c57986e700da 0x26000800900a3 0x227c03385250009))) (q (q (w 0x4400c806d0f12 0x18435e4055803a 0x33f434940578776 0x29540018cd70ece) (w 0x444b6806b0eb2 0x1dcc004805509de 0xc27780328007 0x42019c0550022)) (q (w 0x16602a84ef109a 0x190460886030f9d 0x22d400586b5087a 0x13bc2dd400b869e) (w 0x64036800b00bb 0x1d6424c80330006 0x2402a805905ee 0x1d439840038ee6)))) (q (q (w 0x126423d805c8017 0xc02c80550696 0x81c5ed40038012 0x108c1a681cb0067) (w 0x10c54c873900ab 0x1c3c02180070016 0x7400480030002 0x207c02a40078032)) (w 0x1c3c021800700ce 0xc004801d0002 0x7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1695930),(7,1581239),(8,1523894),(11,4543789651820076486645329808711712),(13,83567246254135),(14,1581242),(15,7674746338161263214726),(16,3579078213603831316509),(17,648554084227735584),(18,8781704148404628021294),(20,130857387376686),(21,20106906193157761695913122972714786848),(22,71939609207816428970237977),(23,5050899416769188138092842914889761),(24,279805278885238586821382062112),(25,136904298651801),(26,1008911881929457697),(27,1053944571681431595),(28,8892344073305359761522),(29,1138734),(31,132506251829294),(32,1499160),(34,16778911790),(35,126447528566823),(36,5030631860632213280380946716827740),(37,1794234),(38,6494010602255776055430),(40,12482691105),(41,15033909281),(43,7084373936368563970112),(45,66498742345067553988214924),(50,15772114990),(54,1523776),(56,616566986126441793166385987699),(70,9150404799259365212192),(72,8855139800492855009313),(74,864776900563828769),(85,136349642924089),(86,1396242332080594991),(94,136902151209131),(96,9187316318854703898670),(97,765704855117422638),(98,126447595741231),(99,9187537021628080119922),(101,127005875298350),(102,127006143307822),(104,53332488618016),(106,6937153601552074832632142178738240),(113,85768148590625),(114,8855085709464812511264),(116,136905372737755),(117,132502560841774),(119,8634085152673193787484),(121,128103306305670),(128,127006143299630),(132,1085496166010282030),(133,432),(135,311),(137,129205166727214),(138,129204093018158),(140,1053936882281431087),(148,2434168957718266375670546225823776),(151,9261351023368234991787),(158,2398346977998631338013),(163,1058472368484171822),(164,9150422813657874776121),(168,119854485700695),(181,106114751766574),(182,779216205164716078),(187,75264487721594174194188403),(195,8892375591353576726673),(198,8855450584057825001616),(205,75562328351438903001415735),(206,75264524655616365983866994),(207,1085498914386649202),(208,616566683599811958332518965362),(210,75564800543959236167942259),(213,9150666050926625734753),(217,9187491978484712587378),(219,12987052816778924843040),(222,1761313),(226,11806425149670160793647),(229,702645114417717281),(232,170428060852262),(233,170427993702438),(236,136902151053358),(237,103371644061172647422779471),(255,62129386946608),(260,16175161458),(268,413),(276,129203757473838),(278,74962256262181963698995232),(282,8855306451275012505647),(293,8634058125027579084846),(294,106114751537198),(297,8855446079355061403737),(299,1085496714423746606),(303,1080969473349263407),(310,1441187618913452080),(321,130853696225326),(323,69520835506133846121111594),(333,3758546994),(337,579425459663930110096673128494),(342,614090803336724210853124178064),(346,1044962122311065646),(348,8486331036855090610223),(349,569508639911113083534466506799),(352,75264524655623515695136815),(353,16779190318),(355,871582328814331687234837938200),(365,132502963699758),(368,75868655510502512621174831),(382,8855085709465080946720),(387,15200626076826045120544),(390,9150593984536695742522),(391,15772475506),(399,8523413693231168675886),(402,70730204191755526925606976),(416,16846250098),(418,8486434621845811585070),(420,132503030603822),(422,1013429776818602129),(424,129208120270962),(428,9150512885652033036366),(429,8855301948774091194429),(432,74962256122560481793802287),(438,1008911880117485601),(439,5030631862445970836595770831593519),(440,136904298946705),(441,15705333875),(444,11806461178467112427545),(445,11806208971389616201745),(446,138005152817266),(447,103371644007129452095668311),(456,16845856882),(457,569520125960471728564357226575),(458,105565599793213),(459,15771516974),(462,41210936217151951820151936521968410656),(465,188022394642502),(478,5906292818),(486,132506654826610),(503,8855473083357954768943),(504,9187564043223428407342),(506,35738154827808),(513,428),(514,1116998272919207993),(523,8523233532751855820915),(525,1130532163961700467),(526,704545),(530,12986944724889504055321),(537,75566202636138018929696882),(542,136905641074802),(544,1657386792259289136),(555,8265123215509063139360),(558,8486484171882576412759),(561,1013373144184594519),(562,1540354775337099351),(565,53332488683552),(575,15973441650),(598,420),(599,8486466127797655748697),(601,416),(610,34156102471265843266838545),(617,16175079631),(623,16175194158),(624,72542633564357355064721440),(626,424),(637,16040910894),(641,130853696258094),(643,1126024166489366642),(645,9224493557421235150962),(646,9187564043225978830963),(653,75566866754955670596518002),(659,7084387495550453817376),(660,35738154893344),(662,63228093358167),(664,15772278898),(672,11437526317883374034969),(673,1121520564580032626),(676,299615645461891771489036132384),(677,16175194339),(687,36574175444396339576037408),(691,1121523313761656947),(703,134704738500723),(709,9224389970231691722866),(712,26391433527334),(717,8486322008206566809616),(718,508960090113040416),(719,12987016787981637378080),(722,8892402627797499715784),(726,3449143),(727,8043483061248158343201),(728,292764765258981393),(738,1121528814205984817),(739,8486484177935997493335),(744,297137346941367964621597106216),(747,56630755123279),(750,1558374128562061404),(752,75264487744115471537471603),(754,29319808766378283138105373),(755,3547447),(756,36269877760486248263516184),(757,3350841),(767,1121528812863414441),(768,4868253730072293168617826906808352),(769,3547457),(772,132506252337354),(779,963853889651212320),(780,508942496047562769),(784,846825948758500339643409162319),(786,3514711),(789,9187564043226246914162),(792,3514715),(798,3514721),(801,11806997106822568337440),(806,35738087669789),(807,508942495779250208),(813,3481963),(817,1085494518957400233),(830,1008892088639684641),(835,1253514),(839,869297544567799922),(841,63228026224727),(850,9261351021170822717648),(859,1116978479695863836),(865,103372308143979643743690822),(876,15772278971),(886,104580717454789901032243264),(887,8671010166016662798450),(889,12012945463),(896,7626800098753644282063944331755574),(912,7342801794834034060705374474338346),(922,1116998823077904536),(934,59487983428382150590640564383324520527),(935,117660697428102),(936,136905372737693),(938,71032915262005098922950770),(939,1117015867252736089),(951,1794231),(967,8302030246898474532978),(975,15772475579),(977,136903694753961),(984,131950724382748),(987,3481959),(1009,75264524637605818315497672),(1038,123709286916303),(1039,1794182),(1042,3449175),(1045,7600923335263932358715),(1049,292766414526455825),(1054,1532038),(1061,3416411),(1068,8043645190834743615543),(1070,136902151200949),(1084,8634112177563386011744),(1103,508942496047685664),(1143,927847086018789423),(1146,16779190479),(1147,136904298930380),(1209,16779141327),(1213,118761685926023),(1215,8486511180284925698087),(1218,16779141351),(1225,16779190507),(1247,15101239504),(1260,1558308699096408138),(1261,16779108559),(1262,16779190503),(1266,1499274),(1268,1558304301117038671),(1272,856725237389638863760793460790),(1274,1837521980254511180),(1278,128648968003659),(1287,12987016787981905813536),(1289,9150598488137800417432),(1290,132504104689837),(1294,136905372737756),(1308,132504104607790),(1317,16175161531),(1322,16175161563),(1336,12618117945200271351833),(1355,8781704141259211849866),(1373,28724166703),(1382,1121530463137489065),(1389,1950117466550525999),(1395,1080987069696835665),(1401,1499293),(1403,123709890822301),(1407,136903225057464),(1436,1080981022584717456),(1441,1080977169931173935),(1447,1761467),(1448,1080977169931051089),(1453,121510666248348),(1455,123159933321309),(1464,123709689503900),(1468,1013422628717961364),(1472,136902151110825),(1473,136902151184556),(1482,6494028618853308776584),(1484,123709286916241),(1489,1532087),(1500,131957033476281),(1517,136904298659993),(1546,9150548933144977547322),(1547,136904298914000),(1549,126457662332999),(1558,927843787483856943),(1559,136905372475561),(1561,702645114417979425),(1565,1008919575893114927),(1587,123709555376273),(1602,136904298856652),(1603,136904298856605),(1607,132506252443793),(1613,136904298438801),(1614,136904298954897),(1626,6715299469142836846608),(1652,8855491099955487432747),(1655,106115422855313),(1664,136902151053457),(1673,113257281757265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564974 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x102003c06b0021 0x2610c8639084a 0x1d6400480031a25 0x140a004c011000e) (w 0x2e0aa89e5022a 0x1ddc03082530bad 0x1ac3ac80030e8a 0xdca00cc0110012)) (q (w 0x19c18f80050452 0x4403580190196 0x1672021c7730006 0xc00e872700ae) (w 0x15600387590022 0xc021805f0739 0x15e00881ab00aa 0xc341dd823f0bd1))) (q (q (w 0x157c0ff80df035e 0xccc327889f0b3a 0x1c3ac800100ae 0x15e021805502be) (w 0x1d2401880ff0055 0xae00180010e26 0xccc0af855f0251 0x10c02b845f0056)) (q (w 0xc3a5402b80aa 0x12242f581f88063 0x7fc212812913ea 0x6bc18383330b3a) (w 0x57c10c864f113e 0x156c55d863d0062 0x1c3ac80550056 0xae0218001003a)))) (q (q (q (w 0x12c3b080210f61 0x1ccc38f8067000a 0x1dcc00e80110056 0x1382021c3970057) (w 0x13ec012405580f2 0x2438580430032 0x1ac38540258002 0x7dc02a40438002)) (q (w 0x19c03080050d96 0x1c2c00e87330f0e 0x2d0a02ac0010012 0x10cc3aa40578006) (w 0x1661a08351018e 0x24000876f0e15 0x1d8416b85e480bb 0x33a403c86e300ba))) (q (q (w 0x19c00280590efe 0x9402a80190086 0x1c2c399871f0e8a 0xc000801d0012) (w 0xdfa004c7730056 0x76a00cc73d06b2 0x6414b8621095e 0xec00240198d86)) (q (w 0x20ac30c402580ce 0xae001801d0d46 0x30b2012c0250021 0x30542a4403b8006) (w 0x10e391871b0292 0x227c32782410d6d 0x1e1a021c04300ab 0x1e403080430c02))))) (q (q (q (q (w 0x1b400e89e500d6 0xaa021c0250022 0x227a015c699007a 0x16664d801d072a) (w 0x1c7c1ad813d0dc5 0x7464d806d00b2 0x17602180250012 0x18e001801d11dd)) (q (w 0xc4c02d81c30ae5 0xa2c57b848516f2 0xcb459c8aff03fe 0xac02dcc8717b6) (w 0x97c004803b0482 0x8ec07281dd003a 0x10c02e806305fa 0x1745a18003004a))) (q (q (w 0xa2015c0250006 0x152014c02b09f6 0x193c030814915e6 0xee014806d0022) (w 0x1b8c03083790d95 0x17ec033800500f2 0x1c7c00e87330432 0xee008803b0f0e)) (q (w 0x77402c805b0729 0x57c44f864f0476 0xec00e800900da 0x132021c0030052) (w 0x18401386ef082e 0x19340ee815519d2 0x1b8c270800507ea 0x326c3b7806706b6)))) (q (q (q (w 0x10c399871f00ae 0x7401480110076 0x1c3a004c02b0012 0x72a014c00100c2) (w 0x7401a402b80c2 0x40288008806b 0x16bc23186928013 0x10e04887328077)) (q (w 0x3cc1ed8b99009d 0x7a026c5730aea 0x13421e8b9916e2 0x326c1b889e5004e) (w 0x319a00fc06700c2 0x1b2013c43d0ada 0x2bcc387403b8076 0x95c058404d8002))) (q (q (w 0xfc406580c106e6 0x2424c8011056a 0x1ab441986e0809f 0x14a40fb804080a3) (w 0x2bcc1ca806d0f1a 0x1c3a020c01d0022 0x1340208001006a 0x284c40f8b70806b)) (q (w 0x25400481bd06ba 0x134020801d0052 0x19c3874035806a 0x4ba000c0350002) (w 0x5c19680eb0692 0xb0c26f80030c2e 0xc43ac84390012 0x4421c805300d6)))))) (q (q (q (q (q (w 0x21e423640178052 0xa0c28180b3022a 0x13941fa87b702aa 0x1d640028241052e) (w 0x1c6439f86dd0ed2 0x74029806b0e5a 0x19c00484df0006 0x5e00b804d0022)) (q (w 0xc600080e90011 0x2c1fa4035802e 0x137c00e839500da 0x106c02680110012) (w 0x2e00482c3006a 0x5c005803f0129 0xa40268009003a 0x1cf2005c001009e))) (q (q (w 0x1c4c39f86d70042 0x6e415d40178006 0x242ff85750572 0xebc23583928043) (w 0x14a40ee80170042 0xe54035875900da 0x2400e8a5516be 0x1cc43b78720802f)) (q (w 0x139432d801d006e 0x175c3be40298006 0x77401083af0e96 0x1c3ac83950a52) (w 0x5c0148003003a 0x4026800b0022 0xc2e38020800f 0xc400340178a4e)))) (q (q (q (w 0x1d6400b806c800f 0x13400e800700d6 0x1e00880010016 0x14c01980e90075) (w 0x40088007083a 0x1712003c04d0012 0x106c03883f5097a 0xc00e806d072a)) (q (w 0x2774035800909da 0x1c008876f0012 0x1692005c001009a 0x2874074850d16b6) (w 0x1264276800b00a6 0x24000804d000e 0x100c31885dc800f 0x2d7c10480030017))) (q (q (w 0x1c004804b009a 0x42c56d80508007 0x57400f869e802f 0xbc29483f503ba) (w 0x94008820900da 0x1d440258395000e 0x7400480010006 0x5c0ee801e8043)) (q (w 0x1a9428d40178a52 0x112c4df80270ade 0x2874015835d003e 0x11640108017037a) (w 0x94008820900da 0x1d440258395000e 0x7400480010006 0x2b341be8662802f))))) (q (q (q (q (w 0x5c4ee862b0162 0x824001804b033a 0x2400380010022 0x2001c2470003) (w 0x20c00040078b0a 0x4603f80008013 0x200bc2330001 0x1ec000401d8456)) (q (w 0x8611b8000803f 0x2012c2390001 0xe4400040278b0e 0xae12480008053) (w 0x2017c22f0001 0x11fc0004031907a 0xd650a80008067 0x201bc3cd0001))) (q (q (w 0x150c000403b8db2 0x12e52580008083 0x2026c79f0001 0x33bc000404f80ca) (w 0x14e0d2800080a3 0x202ac19f0001 0x2e8c000405785c2 0x16e080800080b3)) (q (w 0x202ec68f0001 0x44c0004061868a 0x19642e800080c7 0x2035cb4f0001) (w 0x424000406d819a 0x11601480448003 0x1be39e874d0ec1 0xa8a038c0290585)))) (q (q (q (w 0x186030824b002a 0x1ce0358009009e 0xc2030c06b00c1 0x18c0a3405f80be) (w 0x2a03bc06100eb 0x1dc03a801f16be 0x1ba005c0590012 0x18943ac807708ca)) (q (w 0x13c27287b70806 0x1be004800b00d6 0x28e419286870119 0x4401082db02aa) (w 0x1ac161804f00c2 0x114010c00900de 0x1860108396808b 0x1d3a037c7010e15))) (q (q (w 0x1441268b95001a 0x1d60358b71055a 0x1e614d818f0b15 0x19ec202806f0052) (w 0x2c02f80750432 0x1164004802100d6 0x4400f804500c2 0x18606a8736808b)) (q (w 0x8601080710089 0x1e2022c0630009 0x7c0058075080a 0x1c3c00c802908b2) (w 0x4402284030c4a 0x1d6402f800900ee 0x72c030401980d6 0x189400c8001007e))))))) (q (q (q (q (q (q (w 0x1ac3ac800b0806 0x1dc0088045003e 0x602f80210012 0x1c9c39584c50d41) (w 0x2e39787310e66 0x1b1c34b84c50d91 0x21640f286bf0d96 0x9ea005c00b0536)) (q (w 0x764058802b02d6 0x276200cc00100ca 0x1d2c3b3802193fa 0xfe3ac84030c62) (w 0x1ac027800900e6 0x2c4061800a808b 0x1cc02f80190eb2 0x5c0c780710082))) (q (q (w 0x4035858b000a 0xa4004804f08b2 0x2a000c011008a 0x1d64000801302da) (w 0x1400b818f00be 0x1c400880290b16 0x116400c8073008a 0x1c3c035804f0012)) (q (w 0x167c3c4400180b2 0x1b4000400b8772 0x1bca000c00100b6 0x15fc2b9401383ba) (w 0x25fc64d86de802f 0x6600080bb0b36 0x2c2020c0bb0b21 0x1160328d0100a2)))) (q (q (q (w 0x1d9c3c68a710d9d 0x16e07a8286809f 0x18f43a58a0f0ee5 0x1865af84030f12) (w 0x2a5a031c01b0c85 0x9e00380270b26 0x7c3ac8b5f02a1 0x30ea036c06b0012)) (q (w 0x1be5738b5f01a2 0x1782038c0630e1d 0xebc225844706ba 0xc4034875908ba) (w 0x2400f898516e2 0x1e22039c06d000e 0x101439c864f1326 0x1c000803100ce))) (q (q (w 0x224136407580e6 0x42c296815f0c06 0x264c20e80430dce 0x19c20287390b5e) (w 0x403980750062 0x1e0038009003e 0x12c04a807111dd 0x7c000810b0c06)) (q (w 0x1e0188067000e 0x18c03489f10eb1 0x42c31886030062 0x19e00487391576) (w 0x10742d780210e95 0xb043f1803e8043 0x18c40108067191e 0x2dc41b987391576))))) (q (q (q (q (w 0x44f2801f0012 0xfe003801100da 0xd8c19283d312f5 0x1b3a039c0050dda) (w 0x8c65a870f06f6 0x42c318860300e6 0x24008806d1576 0xfc04a8001000e)) (q (w 0x177201fc059003e 0x840338c8f0812 0x7c39c8abb0c62 0x1b400089e50012) (w 0x8a003c0070022 0x7c04a87390156 0x17c000803f000e 0x6342e38758800f))) (q (q (w 0x2c2010cb7102ee 0x14a01fcc2f006a 0xac5dc80bd00ae 0x842b380b1046a) (w 0x7c5b88001031a 0x24007804500ca 0x19401f800700da 0x18940274007800e)) (q (w 0xc403487590806 0x17c00380090043 0x180c0388738800f 0x241a680950216) (w 0x1c0008059003e 0x27643b3403f80da 0xb3c3ac8abb0c62 0x4018860900d2)))) (q (q (q (w 0x1c036803f0012 0xbe01780bc807f 0x3b403280170f45 0xac5c180b104fa) (w 0xc400a802700a6 0x19400780070022 0x24010803f005e 0x79437f400780be)) (q (w 0x7c1b640158d7e 0x7c1b68060802f 0x79405640218012 0x1b3c08585e70002) (w 0x1ce400380370e1e 0x193c1f740218042 0x82402687390036 0x742013c0070002))) (q (q (w 0x42d880970032 0x10e4367810b0bce 0x13439c80270036 0x31200cc70f0042) (w 0x1c1878001080a 0x32d200cc70f0032 0x560118015007a 0x1ce410c85fb00c5)) (q (w 0x7c04a401b8002 0x1d2c4f48782804f 0x327401fc409007b 0x18c439c8c9b0b5e) (w 0x6c00480210806 0x1c3c00d80270032 0x15a40c385208037 0x3214225851b062a)))))) (q (q (q (q (q (w 0x323c1ae80390a0e 0xa42ca80550a96 0x25400a4027800e 0x400d8751004e) (w 0x5600480210e72 0x1ce4000864f0f11 0xf200dc015080a 0x71400f85af01c6)) (q (w 0x100c31882190bf6 0x7c02140278002 0x6439c801b004e 0x6e00a84050012) (w 0x1d9c011803f191d 0x6439c84030c62 0x6c20280090002 0x284a00cc0150042))) (q (q (w 0x6f40e58b7106ba 0x5400d8019003e 0x16439c80210012 0x6627c8032802b) (w 0x6200dc10f0a81 0x23d40314019800e 0x8642fd80070052 0x1c3c00080150e72)) (q (w 0xd340e5402180b2 0x8400b8739003e 0x68200ac009002a 0x240d9401786e2) (w 0x1ba011c03b0043 0xec1048009008a 0x54003801f0002 0x18e416386c4804f)))) (q (q (q (w 0x8b43a58219005a 0x1c27980370032 0x9c03587570eb2 0x1da400d87708033) (w 0x2422b401b8d8a 0x1d5c00c801b8036 0x7c000802700d6 0x3440228b508033)) (q (w 0x13e40048b5f01de 0x165400c801f006e 0x9e0038029002a 0x162c0c7804703a5) (w 0x1ac25685ad0012 0x1c014802708b2 0x66a00cc0010032 0x8b400586c503da))) (q (q (w 0x86431c80290e96 0x6dc01686c48017 0x13e40048b5f0f1a 0x1c00f80370016) (w 0x1d5c3ac82190c72 0x1d5c00d801900d6 0x7c000801900d6 0xebc60d83a28017)) (q (w 0x20940048b71031a 0x8c3ac8017095a 0x7c18789730412 0x5e0038029002a) (w 0x1c01489db0041 0x11042e8874a8033 0x9e400980248037 0x2e040aa801a8027))))) (q (q (q (q (w 0x4c01580b101ae 0x156c1d183bd0702 0x209410c866500ca 0x2d0c0038029095a) (w 0x42048449065a 0x1c01489db006e 0xebc47b82f90bba 0x2dc40178045031a)) (q (w 0x1d64259884b0012 0x7c01b89db0032 0x5c0038029002a 0x111c40e878e8033) (w 0xa41e98c170a16 0x74009401b800e 0x6c004802f0b16 0xa400b801908b2))) (q (q (w 0x2e52009c015000e 0x17400680b10306 0xab40288119002f 0x44004803116e2) (w 0x401b830f13b6 0x540038029003e 0x3d4020877c8033 0x5540c180b100ba)) (q (w 0xab4028800d172a 0x400a8007003e 0x36009806b0032 0x9ec02e815500b5) (w 0x3c00380010e6a 0x774062401b802a 0xc058818504fa 0x3401a835d0036)))) (q (q (q (w 0x640008011000a 0x7c0048b711426 0xe00a801300d6 0x742c540058076) (w 0x134c1a6800d86c2 0x1422c80090006 0x2c009806b0032 0x1c014801f0002)) (q (w 0x54007870f002a 0x1146198c3a8017 0x2c00f80010a62 0x12200dc007002a) (w 0xdbc01d81bd16be 0x2400f841d0002 0x13400a800f0016 0x1c3c002804b0036))) (q (q (w 0xc2002c015001e 0x40088119002e 0x1c00f867d000a 0x19f4028800b002a) (w 0x460058015003e 0xd3426984590019 0x4400980030032 0x1c3c00f80050012)) (q (w 0x54007800b037a 0x17c00380290002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h62 h79 h80 h95 h111 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2564974 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1426,(R u77 Z2312 77),Z3618⟩,⟨(R u79 (R u77 Z659 77) 79),(R u34 Z1720 34),(R Z2645 u123 123),Z3862⟩,⟨Z1039,(R u34 Z1916 34),Z2872,Z4039⟩,⟨Z1224,(R u34 Z2122 34),(R u127 Z3163 127),Z4160⟩⟩,⟨⟨Z194,Z1452,Z2368,Z3719⟩,⟨Z794,Z1777,Z2682,Z3903⟩,⟨(R u18 Z1083 18),Z1990,(R Z2911 u128 128),Z4062⟩,⟨Z1274,(R (R Z2193 u11 11) u59 59),(R u63 Z3274 63),Z1274⟩⟩,⟨⟨(R u7 Z319 7),Z1503,Z2460,Z3764⟩,⟨Z948,(R u98 Z1829 98),Z2734,Z3929⟩,⟨(R u7 Z1141 7),Z2040,(R Z2961 u123 123),Z4108⟩,⟨(R u82 Z1332 82),Z2233,Z3488,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u63 Z1571 63),Z2598,Z3817⟩,⟨(R u82 Z997 82),(R Z1877 u33 33),Z2782,Z3956⟩,⟨Z1192,Z2060,(R Z3092 u59 59),Z4129⟩,⟨Z1398,Z2266,Z3575,Z1398⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1432,Z2329,Z3635⟩,⟨Z687,(R u98 Z1739 98),Z2654,Z3880⟩,⟨Z1051,(R u98 Z1932 98),(R Z2882 u55 55),Z4045⟩,⟨Z1228,(R u34 Z2134 34),(R Z3175 u126 126),(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R (R Z1473 u13 13) u61 61),(R Z2379 u126 126),Z3733⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1789,(R Z2695 u114 114),Z3909⟩,⟨(R u18 Z1094 18),(R (R Z2009 u71 71) u111 111),(R (R Z2933 u59 59) u61 61),Z4068⟩,⟨Z1288,(R u75 Z2205 75),Z3327,Z1288⟩⟩,⟨⟨(R u7 Z361 7),Z1528,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3786⟩,⟨Z960,(R u98 Z1839 98),Z2746,Z3935⟩,⟨Z1162,Z2044,Z2968,Z4112⟩,⟨Z1343,Z2241,Z3495,Z1343⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z1623,(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨(R u82 Z1007 82),Z1887,(R (R Z2805 u114 114) u126 126),Z4017⟩,⟨Z1205,Z2076,Z3111,Z4135⟩,⟨Z1402,Z2271,Z3582,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1438,Z2336,Z3661⟩,⟨Z716,Z1752,Z2665,Z3884⟩,⟨Z1063,(R u98 Z1943 98),Z2892,Z4050⟩,⟨Z1236,(R u98 Z2154 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1236⟩⟩,⟨⟨Z277,Z1482,(R u63 Z2390 63),Z3739⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1796 u97 97),Z2700,Z3915⟩,⟨(R u82 Z1113 82),Z2016,Z2943,Z4074⟩,⟨(R u18 Z1302 18),Z2224,Z3337,(R u18 Z1302 18)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R Z1549 u126 126),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3792⟩,⟨(R Z964 u81 81),Z1854,Z2750,Z3944⟩,⟨(R (R Z1180 u71 71) u95 95),Z2051,Z2994,Z4118⟩,⟨(R (R Z1366 u11 11) u59 59),Z2254,Z3521,(R (R Z1366 u11 11) u59 59)⟩⟩,⟨⟨(R Z588 u11 11),Z1630,Z2624,Z3841⟩,⟨(R u82 Z1011 82),Z1898,(R u127 Z2841 127),Z4024⟩,⟨Z1213,Z2096,(R (R Z3118 u123 123) u128 128),Z4139⟩,⟨Z1407,Z2281,Z3593,Z1407⟩⟩⟩,⟨⟨⟨Z158,Z1443,(R Z2354 u62 62),Z3684⟩,⟨Z790,Z1764,Z2678,Z3896⟩,⟨(R Z1072 u81 81),Z1958,(R Z2906 u128 128),Z4056⟩,⟨Z1251,(R u98 Z2161 98),(R u63 Z3270 63),Z1251⟩⟩,⟨⟨(R u7 Z306 7),(R Z1495 u95 95),Z2435,Z3758⟩,⟨Z934,(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R u82 Z1120 82),Z2025,Z2955,(R (R Z4078 u62 62) u126 126)⟩,⟨(R u82 Z1323 82),Z2229,Z3437,(R u82 Z1323 82)⟩⟩,⟨⟨Z497,(R u63 Z1560 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3803⟩,⟨(R u18 Z972 18),Z1867,Z2756,Z3950⟩,⟨Z1186,Z2055,(R (R Z3017 u114 114) u126 126),(R (R Z4123 u62 62) u126 126)⟩,⟨(R u75 Z1381 75),Z2259,Z3543,(R u75 Z1381 75)⟩⟩,⟨⟨(R u79 (R u77 Z646 77) 79),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2636,Z3854⟩,⟨Z1027,Z1905,(R u127 Z2849 127),(R (R Z4033 u62 62) u126 126)⟩,⟨Z1217,(R (R Z2115 u73 73) u97 97),(R (R Z3122 u123 123) u128 128),Z4155⟩,⟨Z1418,(R (R Z2302 u13 13) u61 61),Z3613,Z1418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1427,(R u77 Z2320 77),Z3619⟩,⟨(R u79 (R u77 Z660 77) 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2646 u123 123),Z3866⟩,⟨Z1043,(R u34 Z1917 34),Z2878,Z4040⟩,⟨Z1225,(R u34 Z2125 34),(R u127 Z3164 127),(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1469 u61 61),Z2370,Z3721⟩,⟨Z795,Z1778,Z2690,Z3906⟩,⟨(R u18 Z1087 18),(R Z2005 u111 111),Z2912,Z4063⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2195 u11 11) u59 59),Z3317,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1506,Z2472,Z3765⟩,⟨Z949,(R u98 Z1836 98),Z2735,Z3930⟩,⟨(R Z1151 u55 55),Z2041,(R Z2962 u123 123),Z4109⟩,⟨(R u82 Z1334 82),Z2235,Z3489,(R u82 Z1334 82)⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z1606,Z2604,Z3823⟩,⟨(R u82 Z998 82),Z1880,Z2783,Z3957⟩,⟨Z1197,Z2064,(R Z3093 u59 59),Z4130⟩,⟨Z1399,Z2267,Z3577,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1433,Z2330,Z3639⟩,⟨(R Z694 u13 13),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655,Z3881⟩,⟨Z1052,(R u98 Z1936 98),(R Z2883 u55 55),Z4046⟩,⟨Z1231,(R u98 Z2145 98),(R u63 Z3235 63),(R (R Z4166 u62 62) u126 126)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u77 Z1479 77),(R Z2380 u126 126),Z3735⟩,⟨(R u82 Z906 82),Z1791,(R Z2696 u114 114),Z3912⟩,⟨(R u82 Z1103 82),(R (R Z2010 u71 71) u111 111),(R (R Z2934 u59 59) u61 61),Z4069⟩,⟨(R u18 Z1290 18),(R u75 Z2211 75),Z3328,(R u18 Z1290 18)⟩⟩,⟨⟨(R u7 Z362 7),Z1538,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3787⟩,⟨Z961,(R u98 Z1840 98),Z2747,Z3936⟩,⟨(R (R Z1176 u71 71) u95 95),Z2045,Z2969,(R (R Z4113 u62 62) u126 126)⟩,⟨(R Z1362 u11 11),Z2242,Z3496,(R Z1362 u11 11)⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z1627,(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨(R u82 Z1008 82),Z1892,(R u127 Z2834 127),Z4018⟩,⟨Z1210,Z2077,Z3112,Z4136⟩,⟨Z1403,Z2273,Z3587,Z1403⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1439,Z2338,Z3665⟩,⟨(R Z723 u80 80),Z1754,(R Z2670 u50 50),Z3885⟩,⟨Z1064,(R u98 Z1944 98),Z2897,Z4053⟩,⟨Z1239,(R u98 Z2157 98),(R u127 Z3254 127),Z1239⟩⟩,⟨⟨(R Z296 u66 66),(R u77 Z1490 77),(R u63 Z2394 63),Z3741⟩,⟨Z917,(R u34 Z1802 34),Z2710,Z3916⟩,⟨(R u82 Z1114 82),Z2019,Z2944,Z4075⟩,⟨(R u18 Z1303 18),Z2226,Z3339,(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R Z1550 u126 126),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3794⟩,⟨(R Z966 u81 81),Z1855,Z2751,Z3945⟩,⟨(R (R Z1181 u71 71) u95 95),Z2052,Z2995,Z4119⟩,⟨(R (R Z1367 u11 11) u59 59),Z2255,Z3538,(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨(R Z590 u11 11),Z1631,Z2627,Z3847⟩,⟨(R u82 Z1012 82),(R Z1900 u97 97),(R u127 Z2843 127),Z4025⟩,⟨Z1214,Z2102,(R (R Z3119 u123 123) u128 128),(R (R Z4140 u62 62) u126 126)⟩,⟨Z1411,(R Z2297 u61 61),Z3594,Z1411⟩⟩⟩,⟨⟨⟨Z159,Z1444,Z2356,Z3686⟩,⟨Z791,Z1765,Z2679,Z3900⟩,⟨(R Z1074 u81 81),(R Z1979 u55 55),(R Z2907 u128 128),Z4059⟩,⟨Z1262,Z2166,(R u63 Z3271 63),Z1262⟩⟩,⟨⟨(R u7 Z307 7),Z1500,Z2456,Z3760⟩,⟨Z935,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z1129,Z2028,Z2956,Z4103⟩,⟨(R u82 Z1325 82),Z2230,Z3439,(R u82 Z1325 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u63 Z1562 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩,⟨(R u18 Z981 18),Z1868,Z2757,Z3951⟩,⟨Z1187,Z2056,Z3071,Z4124⟩,⟨(R (R Z1389 u95 95) u123 123),Z2261,Z3546,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2641 u123 123),Z3858⟩,⟨Z1032,(R u34 Z1906 34),(R u127 Z2850 127),Z4034⟩,⟨Z1218,(R (R Z2116 u73 73) u97 97),(R Z3123 u128 128),Z4156⟩,⟨Z1421,Z2307,Z3614,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z1429,(R u77 Z2322 77),Z3620⟩,⟨(R u77 (R Z669 u73 73) 77),(R u98 Z1735 98),Z2647,Z3868⟩,⟨(R Z1046 u17 17),(R u34 Z1918 34),(R Z2880 u55 55),Z4041⟩,⟨Z1226,(R u34 Z2131 34),(R u127 Z3165 127),Z4162⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1470 u13 13) u61 61),(R Z2376 u126 126),Z3722⟩,⟨Z796,Z1779,Z2691,Z3907⟩,⟨(R u18 Z1088 18),(R (R Z2006 u71 71) u111 111),Z2922,(R (R Z4064 u62 62) u126 126)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2196 u11 11) u59 59),Z3318,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z353,Z1508,(R (R Z2482 u111 111) u128 128),Z3774⟩,⟨Z950,(R u98 Z1837 98),Z2743,Z3931⟩,⟨Z1156,Z2042,(R Z2964 u123 123),Z4110⟩,⟨Z1337,Z2236,Z3491,Z1337⟩⟩,⟨⟨(R u75 Z546 75),Z1617,Z2610,Z3826⟩,⟨(R u82 Z999 82),Z1881,Z2795,Z3959⟩,⟨Z1200,Z2065,(R Z3094 u59 59),Z4131⟩,⟨Z1400,Z2268,Z3578,Z1400⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1436,Z2331,Z3641⟩,⟨(R Z695 u13 13),Z1746,Z2656,Z3882⟩,⟨Z1053,(R u98 Z1937 98),(R Z2884 u55 55),Z4048⟩,⟨Z1234,(R u98 Z2148 98),(R u63 Z3236 63),(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z1480,(R u63 Z2385 63),Z3737⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),(R Z2697 u114 114),Z3913⟩,⟨(R u82 Z1107 82),Z2011,(R (R Z2935 u59 59) u61 61),Z4070⟩,⟨(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3333,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1540,Z2488,Z3789⟩,⟨Z962,(R u98 Z1841 98),Z2748,Z3938⟩,⟨(R Z1177 u95 95),Z2046,(R (R Z2990 u50 50) u62 62),Z4114⟩,⟨(R Z1363 u59 59),Z2250,Z3498,(R Z1363 u59 59)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z1628,(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u82 Z1009 82),Z1893,(R u127 Z2837 127),Z4019⟩,⟨Z1211,Z2083,Z3113,Z4137⟩,⟨Z1404,Z2275,Z3589,Z1404⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1440,Z2342,Z3682⟩,⟨Z788,Z1755,(R Z2671 u50 50),Z3886⟩,⟨Z1065,(R u98 Z1948 98),Z2901,Z4054⟩,⟨Z1247,(R u98 Z2158 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1247⟩⟩,⟨⟨(R Z298 u66 66),(R u77 Z1492 77),(R u63 Z2396 63),Z3745⟩,⟨Z922,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),(R (R Z3917 u62 62) u126 126)⟩,⟨(R u82 Z1115 82),Z2020,Z2945,Z4076⟩,⟨(R u82 Z1316 82),Z2227,Z3341,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z405 u80 80),(R Z1551 u126 126),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3799⟩,⟨(R Z967 u81 81),Z1860,Z2752,Z3946⟩,⟨Z1182,Z2053,Z3007,Z4120⟩,⟨(R u75 Z1370 75),Z2256,Z3539,(R u75 Z1370 75)⟩⟩,⟨⟨(R u75 Z599 75),Z1643,Z2630,Z3848⟩,⟨Z1023,(R Z1901 u97 97),(R u127 Z2846 127),Z4030⟩,⟨Z1215,(R (R Z2112 u73 73) u97 97),(R (R Z3120 u123 123) u128 128),Z4153⟩,⟨Z1412,(R (R Z2299 u13 13) u61 61),Z3595,Z1412⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z1445,Z2357,Z3716⟩,⟨Z792,Z1766,Z2680,Z3901⟩,⟨Z1076,Z1985,(R Z2909 u128 128),Z4060⟩,⟨Z1265,Z2170,(R u63 Z3272 63),Z1265⟩⟩,⟨⟨(R u7 Z310 7),Z1501,Z2458,Z3762⟩,⟨(R Z940 u17 17),(R u98 Z1827 98),Z2731,Z3925⟩,⟨(R u7 Z1132 7),Z2031,(R Z2959 u123 123),Z4104⟩,⟨(R u82 Z1329 82),Z2231,Z3451,(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 Z1566 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3810⟩,⟨(R u18 Z983 18),Z1872,(R (R Z2778 u50 50) u62 62),Z3952⟩,⟨Z1190,Z2057,Z3086,Z4127⟩,⟨Z1394,Z2262,Z3572,Z1394⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2642 u123 123),Z3860⟩,⟨Z1037,(R u34 Z1910 34),(R u127 Z2852 127),Z4035⟩,⟨Z1222,Z2117,(R u127 Z3161 127),(R (R Z4157 u62 62) u126 126)⟩,⟨Z1424,(R u77 Z2309 77),Z3616,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z1430,(R Z2323 u111 111),Z3632⟩,⟨Z671,(R u98 Z1736 98),Z2652,Z3875⟩,⟨(R Z1048 u17 17),(R u34 Z1922 34),(R Z2881 u55 55),Z4044⟩,⟨Z1227,(R u34 Z2132 34),(R u127 Z3166 127),Z4163⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R (R Z1471 u13 13) u61 61),(R Z2378 u126 126),Z3724⟩,⟨Z797,Z1780,Z2693,Z3908⟩,⟨(R u18 Z1089 18),(R (R Z2008 u71 71) u111 111),Z2932,Z4067⟩,⟨(R (R Z1286 u73 73) u81 81),(R u75 Z2200 75),Z3319,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u7 Z360 7),Z1527,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3784⟩,⟨Z952,(R u98 Z1838 98),Z2744,Z3934⟩,⟨Z1159,Z2043,Z2965,Z4111⟩,⟨Z1341,Z2240,Z3493,Z1341⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z1618,(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨(R u82 Z1000 82),Z1886,(R (R Z2804 u114 114) u126 126),(R (R Z3960 u62 62) u126 126)⟩,⟨Z1202,Z2070,(R Z3096 u59 59),(R (R Z4132 u62 62) u126 126)⟩,⟨Z1401,Z2269,Z3579,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1437,Z2333,Z3651⟩,⟨(R u77 Z705 77),Z1751,Z2664,Z3883⟩,⟨Z1058,(R u98 Z1942 98),Z2891,(R (R Z4049 u62 62) u126 126)⟩,⟨Z1235,(R u98 Z2151 98),(R u63 Z3246 63),Z1235⟩⟩,⟨⟨Z276,(R u77 Z1481 77),(R u63 Z2388 63),Z3738⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),(R Z2699 u114 114),Z3914⟩,⟨(R u82 Z1109 82),Z2013,(R (R Z2938 u59 59) u61 61),Z4073⟩,⟨(R u18 Z1299 18),Z2223,Z3335,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R Z1548 u126 126),Z2499,Z3791⟩,⟨Z963,Z1852,Z2749,(R (R Z3939 u62 62) u126 126)⟩,⟨(R (R Z1179 u71 71) u95 95),Z2047,(R (R Z2991 u50 50) u62 62),Z4115⟩,⟨(R (R Z1364 u11 11) u59 59),Z2252,Z3517,(R (R Z1364 u11 11) u59 59)⟩⟩,⟨⟨Z565,Z1629,Z2623,Z3837⟩,⟨(R u82 Z1010 82),Z1894,(R u127 Z2840 127),Z4023⟩,⟨Z1212,Z2093,Z3117,Z4138⟩,⟨Z1406,Z2276,Z3591,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1441,Z2344,Z3683⟩,⟨Z789,Z1763,(R Z2673 u50 50),Z3895⟩,⟨(R Z1070 u81 81),(R u98 Z1949 98),Z2904,Z4055⟩,⟨Z1248,(R u98 Z2160 98),(R u63 Z3269 63),Z1248⟩⟩,⟨⟨(R u7 Z303 7),(R u77 Z1493 77),(R u63 Z2399 63),Z3756⟩,⟨Z926,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨(R u82 Z1119 82),Z2021,Z2946,Z4077⟩,⟨(R u82 Z1319 82),Z2228,Z3384,(R u82 Z1319 82)⟩⟩,⟨⟨Z471,(R u63 Z1557 63),Z2525,Z3800⟩,⟨Z970,Z1866,Z2753,Z3949⟩,⟨Z1184,Z2054,(R (R Z3016 u114 114) u126 126),Z4122⟩,⟨(R u75 Z1375 75),Z2257,Z3540,(R u75 Z1375 75)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z1654 u95 95) u128 128),Z2633,Z3849⟩,⟨Z1025,(R Z1903 u97 97),(R u127 Z2847 127),Z4032⟩,⟨Z1216,(R (R Z2114 u73 73) u97 97),(R Z3121 u123 123),Z4154⟩,⟨Z1413,(R (R Z2300 u13 13) u61 61),Z3596,Z1413⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z1447,Z2359,Z3718⟩,⟨Z793,(R Z1769 u33 33),Z2681,Z3902⟩,⟨(R u18 Z1081 18),Z1987,(R Z2910 u128 128),Z4061⟩,⟨Z1268,(R Z2191 u59 59),(R u63 Z3273 63),Z1268⟩⟩,⟨⟨(R u7 Z316 7),Z1502,Z2459,Z3763⟩,⟨(R Z941 u17 17),(R u98 Z1828 98),Z2732,Z3928⟩,⟨(R u7 Z1135 7),Z2039,(R Z2960 u123 123),Z4105⟩,⟨(R u82 Z1331 82),Z2232,Z3456,(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R u63 Z1568 63),Z2594,Z3813⟩,⟨(R u18 Z985 18),(R Z1874 u33 33),(R (R Z2779 u50 50) u62 62),Z3955⟩,⟨Z1191,Z2059,Z3091,Z4128⟩,⟨Z1395,Z2265,Z3574,Z1395⟩⟩,⟨⟨(R u79 (R u77 Z658 77) 79),(R u34 Z1719 34),(R Z2644 u123 123),Z3861⟩,⟨Z1038,(R u34 Z1911 34),Z2859,Z4038⟩,⟨Z1223,(R u34 Z2119 34),(R u127 Z3162 127),Z4158⟩,⟨Z1425,(R u77 Z2311 77),Z3617,Z1425⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

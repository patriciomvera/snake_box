import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2568373 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126456320278586) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342700049) (lf 56630687899719) (lf 132507057856721)) (node (lf 113809185431691) (lf 11879653513) (lf 132505178595533) (lf 3482023)) (node (lf 17044108140563) (lf 132503030800529) (lf 136903762043081) (lf 3228003)) (node (lf 102814874558611) (lf 94298575369917379513745432) (lf 131407143526599) (lf 13825703964))) (node (node (node (lf 13355786375) (lf 1687648) (lf 13355786375) (lf 13355786375)) (lf 864779649745649808) (lf 4899528713) (lf 133605898215603)) (node (lf 7600842271574514024582) (lf 12550758539) (lf 14430150867) (lf 3473695)) (node (lf 100615582834823) (lf 100617462112403) (lf 14967005387) (lf 3342709)) (node (lf 51131384569883) (lf 136902151184537) (lf 136904835915945) (lf 15369224222))) (node (node (node (lf 110511187435657) (lf 16241279072) (lf 110511187435657) (lf 110511187435657)) (lf 1482921) (lf 13758980235) (lf 16443416757)) (node (lf 6493974569610265067656) (lf 1360113478899417102) (lf 16443416787) (lf 3424567)) (node (lf 1253401) (lf 7852204085) (lf 14832803997) (lf 100065222246416)) (node (lf 1288047087694594070) (lf 12550815898) (lf 15235375275) (lf 786467))) (node (node (lf 86321394720907) (lf 100617059360903) (lf 15906480269) (lf 942139)) (node (lf 10403111059) (lf 62126769446953) (lf 122609976533143) (lf 3342661)) (node (lf 7969714099905612644488) (lf 101717107957911) (lf 1089997568963535010) (lf 105563317338136)) (node (lf 18144022470681) (lf 106115221553312) (lf 15906480301) (lf 105565330604086)))) (node (node (node (node (lf 1204363) (lf 13825998912) (lf 1204363) (lf 1204363)) (lf 88521357631641) (lf 127008023060679) (lf 1085498367919390896)) (node (lf 96217938927759) (lf 8560118009301034123400) (lf 132505178595473) (lf 3211529)) (node (lf 30238650327059) (lf 8855301943827497320592) (lf 136903761928345) (lf 3424615)) (node (lf 12550643867) (lf 136901614297269) (lf 8781695141208057757862) (lf 131951865233436))) (node (node (node (lf 11208417415) (lf 16107815024) (lf 11208417415) (lf 11208417415)) (lf 352291) (lf 14564270279) (lf 133605831098546)) (node (lf 82208726765350394861289480) (lf 4094009357) (lf 16309215443) (lf 3195173)) (node (lf 118208171532435) (lf 133602810945683) (lf 122060556353690) (lf 3449251)) (node (lf 121506572230805) (lf 9150418326558640242840) (lf 8855486620552901755048) (lf 136350046027806))) (node (node (node (lf 2885804043) (lf 16107044965) (lf 2885804043) (lf 2885804043)) (lf 1876149) (lf 1663115) (lf 1693419988130267224)) (node (lf 7674638256168252833928) (lf 96218744414351) (lf 14564368533) (lf 3211577)) (node (lf 84122774184073) (lf 16443154611) (lf 1826975) (lf 9664462864)) (node (lf 88521357615255) (lf 35738222026805) (lf 129757540335786) (lf 15436374118))) (node (node (lf 95118293082253) (lf 6715398561535624495238) (lf 8191291231262545068174) (lf 1999084)) (node (lf 14161240211) (lf 132503030849709) (lf 999917878962077846) (lf 3359063)) (node (lf 7969822190145161560200) (lf 828762948696850582) (lf 1876195) (lf 10201333784)) (node (lf 18144022437905) (lf 106115221553312) (lf 16175194287) (lf 12214640694)))) (node (node (node (node (lf 1105927) (lf 15369502784) (lf 1105927) (lf 1105927)) (lf 106113677910169) (lf 127007486173319) (lf 7852679267)) (node (lf 113810124955787) (lf 96218878664843) (lf 941365585509941392) (lf 3178773)) (node (lf 47832447049751) (lf 32439284441139) (lf 1117012018962432152) (lf 3285391)) (node (lf 10671579275) (lf 101717107875993) (lf 1908841) (lf 95668115193886))) (node (node (node (lf 40133852274697) (lf 15369683030) (lf 40133852274697) (lf 40133852274697)) (lf 1400995) (lf 15638077641) (lf 16712114419)) (node (lf 114908697059469) (lf 15906218155) (lf 1089988771796639890) (lf 3359023)) (node (lf 118209782210711) (lf 133603213598867) (lf 1810525) (lf 3244411)) (node (lf 8117288054694580748428) (lf 4094124075) (lf 16040960203) (lf 12482723875))) (node (node (node (lf 11476770955) (lf 131956831289446) (lf 11476770955) (lf 11476770955)) (lf 56628540203047) (lf 14027432139) (lf 136905641238745)) (node (lf 1812127763) (lf 1071952929991475342) (lf 1540279456911474758) (lf 3440961)) (node (lf 119307817394327) (lf 1098979476296319124) (lf 1585320401323098192) (lf 133050571571216)) (node (lf 122606218076311) (lf 35738221912093) (lf 1974509) (lf 16644333688))) (node (node (lf 918828892453707914) (lf 3825541159) (lf 8781650092016033906830) (lf 1949918)) (node (lf 86321931657363) (lf 106114751783057) (lf 66526426882133) (lf 3244381)) (node (lf 32437673631771) (lf 35737953558581) (lf 1892455) (lf 131951596797976)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 16040911055) (lf 133053121708086)))) (node (node (node (node (lf 2617434119) (lf 136352327729216) (lf 2617434119) (lf 2617434119)) (lf 106113677893777) (lf 1035945575462789254) (lf 7718199347)) (node (lf 113811198697607) (lf 11611234443) (lf 63227757764691) (lf 3244315)) (node (lf 118207768879251) (lf 63225610002451) (lf 14967087259) (lf 3482023)) (node (lf 6862900449933387776138) (lf 136902151184565) (lf 136905372803303) (lf 13825720350))) (node (node (node (lf 110510650499207) (lf 827488) (lf 110510650499207) (lf 110510650499207)) (lf 1384611) (lf 8560262142083443769480) (lf 16443662517)) (node (lf 97317584773261) (lf 1433647) (lf 6241820693) (lf 3522863)) (node (lf 7896026205551489900690) (lf 1482805) (lf 1810645) (lf 85771570872336)) (node (lf 990879889489035404) (lf 3959775259) (lf 15906463915) (lf 1335363))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 127005338443943) (lf 14832771277) (lf 136905574121656)) (node (lf 10134659219) (lf 35737416622097) (lf 119311441748119) (lf 3547567)) (node (lf 101715094446217) (lf 1396146674501828630) (lf 1585320401054597152) (lf 10200834072)) (node (lf 999887088878043278) (lf 1441187618913452064) (lf 1941677) (lf 11677728814))) (node (node (lf 25840603750407) (lf 12416524455) (lf 62128917192777) (lf 3293443)) (node (lf 954848893111279762) (lf 132504104607917) (lf 66526426865689) (lf 3473761)) (node (lf 87421711769747) (lf 66524279136281) (lf 1612345298024710182) (lf 10940022812)) (node (lf 53328528777241) (lf 1745101) (lf 62129454063665) (lf 13825949754))))) (node (node (node (node (node (lf 1138823) (lf 131953878499386) (lf 1138823) (lf 1138823)) (lf 53328528744465) (lf 12027736542807803314182) (lf 132507057856689)) (node (lf 87420906365063) (lf 15637815465) (lf 114912858316945) (lf 3514795)) (node (lf 30238650343447) (lf 132504104607889) (lf 119311441666201) (lf 3260771)) (node (lf 10537361555) (lf 94300641405253634983526424) (lf 131407143526567) (lf 10469769244))) (node (node (node (lf 10134610055) (lf 1687653) (lf 10134610055) (lf 10134610055)) (lf 864779649611399312) (lf 5436416009) (lf 134156727894226)) (node (lf 1187857) (lf 6862972516324592599178) (lf 133605092925651) (lf 3490079)) (node (lf 118207768879239) (lf 133602945179827) (lf 14967005339) (lf 3252619)) (node (lf 51131384569877) (lf 136901614182553) (lf 136905372803273) (lf 126454441230366))) (node (node (node (lf 110512261243017) (lf 16643981408) (lf 110512261243017) (lf 110512261243017)) (lf 1876137) (lf 1695947) (lf 9150688575524852891828)) (node (lf 7674566190327676371080) (lf 1360113478899384334) (lf 14295916693) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 4094074901) (lf 14832738461) (lf 102264245534736)) (node (lf 1288047087694594062) (lf 12550750362) (lf 130857723248842) (lf 1335392))) (node (node (lf 112709673787531) (lf 127005875364007) (lf 131405532717199) (lf 25368084538)) (node (lf 12013723795) (lf 62126769446929) (lf 999917878962176198) (lf 3162439)) (node (lf 7969822190145161576596) (lf 100617327796375) (lf 827491) (lf 10201096216)) (node (lf 18144022470673) (lf 12953518256) (lf 1974511) (lf 13825916982)))) (node (node (node (node (lf 1335435) (lf 117660629778496) (lf 1335435) (lf 1335435)) (lf 88521357631633) (lf 118210990497927) (lf 1085498367650955440)) (node (lf 113810124972175) (lf 1400875) (lf 132505178579089) (lf 3211535)) (node (lf 47830836371475) (lf 8855301943827497287824) (lf 1117012018962530504) (lf 3457383)) (node (lf 102815008776339) (lf 106115288719529) (lf 1044962122311188646) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 16242032754) (lf 13355901063) (lf 13355901063)) (lf 417827) (lf 15638012103) (lf 2007157)) (node (lf 82209907429036952849072140) (lf 7315365933) (lf 14430134419) (lf 3227941)) (node (lf 118209782145171) (lf 102816619585683) (lf 122060556288154) (lf 3539321)) (node (lf 121506840682645) (lf 9150449853405299277976) (lf 9150634525732254580904) (lf 11678277678))) (node (node (node (lf 2885902347) (lf 16108003440) (lf 2885902347) (lf 2885902347)) (lf 1026919682631073954) (lf 6241787981) (lf 1693419988130267192)) (node (lf 1812111379) (lf 1071953480082866342) (lf 16443482325) (lf 3359035)) (node (lf 101715094462613) (lf 12416622741) (lf 14967038159) (lf 15369109520)) (node (lf 88521357615247) (lf 35738222026797) (lf 130857051963562) (lf 16107044899))) (node (node (lf 112710479126669) (lf 8486322024707362447522) (lf 8781587041621250719886) (lf 1999068)) (node (lf 14161436819) (lf 106114751783081) (lf 999917328870719638) (lf 3424599)) (node (lf 1269787) (lf 101167352037526) (lf 1908965) (lf 10201374744)) (node (lf 35736342749209) (lf 581699) (lf 1958119) (lf 15369420854)))) (node (node (node (node (lf 1006706695) (lf 126456722931776) (lf 1006706695) (lf 1006706695)) (lf 106113677910161) (lf 127008023044231) (lf 7852679251)) (node (lf 113811198697611) (lf 11745468587) (lf 1080978823360118928) (lf 3424537)) (node (lf 47832446984199) (lf 63225610018867) (lf 1117012018828214424) (lf 3375473)) (node (lf 12550660251) (lf 136901614297257) (lf 66528037642343) (lf 100066161770526))) (node (node (node (lf 9740205152083120300038) (lf 131955757547606) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1466531) (lf 15638143177) (lf 136905641320661)) (node (lf 88520417992841) (lf 11879686285) (lf 6241820755) (lf 3440943)) (node (lf 118209782145159) (lf 6863008549520194945170) (lf 53332555767837) (lf 3277179)) (node (lf 990879889489084564) (lf 4094124059) (lf 16040960171) (lf 12483584058))) (node (node (node (lf 13624254603) (lf 133056342933606) (lf 13624254603) (lf 13624254603)) (lf 56628003266567) (lf 14832738507) (lf 136905641238713)) (node (lf 5570224147) (lf 1450033) (lf 1540279456911474710) (lf 3473729)) (node (lf 101715094462601) (lf 1499191) (lf 12986944727638820388896) (lf 136349106503696)) (node (lf 720663361889681550) (lf 1581121) (lf 16175177933) (lf 100067235512366))) (node (node (lf 1171471) (lf 3288670217) (lf 1712209) (lf 3162371)) (node (lf 117108257235091) (lf 132504104607919) (lf 66526963769431) (lf 3318163)) (node (lf 32437673615379) (lf 35737953558569) (lf 1612345848116297798) (lf 133051108442136)) (node (lf 53330676293663) (lf 1679561) (lf 16040911023) (lf 136351656640566)))) (node (node (node (node (lf 9597689991) (lf 1687619) (lf 9597689991) (lf 9597689991)) (lf 106113677861009) (lf 1035945575865442438) (lf 134706483716307)) (node (lf 113811198828687) (lf 102816082649227) (lf 47834460741651) (lf 3326235)) (node (lf 87421443301511) (lf 92487031301390908245950482) (lf 14832787659) (lf 3506545)) (node (lf 1286173) (lf 136901614280857) (lf 132506789404873) (lf 117658348077086))) (node (node (node (lf 92919001325703) (lf 1876064) (lf 92919001325703) (lf 92919001325703)) (lf 1417379) (lf 13893214411) (lf 16712114389)) (node (lf 114910844559501) (lf 26941189316623) (lf 7852433429) (lf 3309875)) (node (lf 7896026202252887867526) (lf 3557187605) (lf 1810637) (lf 86871082516496)) (node (lf 1302559) (lf 11584825526706189451290) (lf 16040878283) (lf 1687587))) (node (node (node (lf 11476885643) (lf 136355683172466) (lf 11476885643) (lf 11476885643)) (lf 100616656707719) (lf 15906513101) (lf 136905573990584)) (node (lf 10403094675) (lf 62126769446959) (lf 122610110881943) (lf 3178821)) (node (lf 119309428007061) (lf 1396146674501730326) (lf 1859683) (lf 10939990040)) (node (lf 999887088878010510) (lf 1441187618913386528) (lf 16175177933) (lf 131953073193006))) (node (node (lf 9961376916589078724614) (lf 11342766217) (lf 53331750363153) (lf 3326211)) (node (lf 954862087250813074) (lf 132503030833297) (lf 66526963769369) (lf 3490145)) (node (lf 87421711769739) (lf 66524816023605) (lf 131407277777123) (lf 100066027552796)) (node (lf 35736342732817) (lf 1876181) (lf 1657386792527921200) (lf 117660227125306))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 53330676293657) (lf 118211393167559) (lf 1085498367919587536)) (node (lf 96216999387271) (lf 15637881001) (lf 132505178595529) (lf 3547567)) (node (lf 47830836387863) (lf 8855301943827497320616) (lf 136903762043033) (lf 3342691)) (node (lf 102814874558603) (lf 106115288719541) (lf 1071984270166999238) (lf 15369207836))) (node (node (node (lf 11208351879) (lf 1876174) (lf 11208351879) (lf 11208351879)) (lf 1335331) (lf 5973286921) (lf 134156727894194)) (node (lf 44531361898505) (lf 4094009387) (lf 118211795902611) (lf 3522847)) (node (lf 118209782161559) (lf 102816485367955) (lf 14966939803) (lf 3375481)) (node (lf 121506840682651) (lf 7084382990303170461848) (lf 136905372803241) (lf 131951999451166))) (node (node (node (lf 900812294115631238) (lf 15435874405) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482925) (lf 13893197963) (lf 2039929)) (node (lf 7674638247921714299016) (lf 1360112928808026126) (lf 14832836821) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 12416622771) (lf 1827031) (lf 105562780467216)) (node (lf 1288047087694561294) (lf 102816283967642) (lf 130857723248810) (lf 1335397))) (node (node (lf 95118293049483) (lf 127005338427527) (lf 131405532684431) (lf 16443613405)) (node (lf 14161207443) (lf 106114751783085) (lf 8191327264458147414166) (lf 3244369)) (node (lf 7969822186296669536392) (lf 101167352135846) (lf 860261) (lf 13825671192)) (node (lf 35736342749213) (lf 12953518240) (lf 16175194343) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 12885688384) (lf 1335443) (lf 1335443)) (lf 106113677910173) (lf 127008023109831) (lf 1085497268139327664)) (node (lf 113811198713999) (lf 32438747504683) (lf 132505178546321) (lf 3457297)) (node (lf 47832446984211) (lf 8855301943827363070096) (lf 977398781112287384) (lf 3539303)) (node (lf 10671579283) (lf 106115288719513) (lf 1071984270166769830) (lf 10603487262))) (node (node (node (lf 13356032135) (lf 16644685944) (lf 13356032135) (lf 13356032135)) (lf 811043) (lf 13490512009) (lf 66528306159701)) (node (lf 82209907429036952849072136) (lf 11879686315) (lf 133605092909203) (lf 3309861)) (node (lf 100615985488007) (lf 133603213631667) (lf 120960373571738) (lf 3187075)) (node (lf 121506572181645) (lf 1531963) (lf 9150666052578913616040) (lf 12214255651))) (node (node (node (lf 9597722763) (lf 16242221170) (lf 9597722763) (lf 9597722763)) (lf 1368103) (lf 7315529805) (lf 1693419988130136120)) (node (lf 3422724115) (lf 1071953480082866318) (lf 14832803989) (lf 3350935)) (node (lf 119307280507029) (lf 16443187381) (lf 14967038111) (lf 126453501706256)) (node (lf 122606352326811) (lf 35738222026781) (lf 1941613) (lf 16107462768))) (node (node (lf 112711552966797) (lf 8486285992611741450374) (lf 8781650092566125297806) (lf 1933532)) (node (lf 7748434236364146507923) (lf 97318524493969) (lf 1777753) (lf 3490135)) (node (lf 17044376608787) (lf 100617260679318) (lf 1941733) (lf 15369175064)) (node (lf 53328528793625) (lf 680003) (lf 1958095) (lf 126456051843126)))) (node (node (node (node (lf 4764803079) (lf 131954281152576) (lf 4764803079) (lf 4764803079)) (lf 88521223381137) (lf 963883583378350214) (lf 7852679219)) (node (lf 96217938911367) (lf 102815948431499) (lf 1080978823360086160) (lf 3490073)) (node (lf 87421443301523) (lf 32439284424723) (lf 14967087315) (lf 3441009)) (node (lf 12550627475) (lf 136901614297241) (lf 66527500755017) (lf 102265185058846))) (node (node (node (lf 9740205152083657170950) (lf 133055269191766) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1859747) (lf 14564270217) (lf 136905641320629)) (node (lf 97317584773263) (lf 15906250925) (lf 5704933397) (lf 3457327)) (node (lf 6715326495144419672198) (lf 8929043885775664726162) (lf 53332555702301) (lf 3383707)) (node (lf 990879889489084556) (lf 3959840811) (lf 15906660555) (lf 12885426211))) (node (node (node (lf 10403045515) (lf 136354877866086) (lf 10403045515) (lf 10403045515)) (lf 100617059377319) (lf 15906480331) (lf 136905641107641)) (node (lf 5570256915) (lf 62125695688749) (lf 1540279456911376406) (lf 3506497)) (node (lf 119307280507017) (lf 31339772698647) (lf 1585320401323098144) (lf 85772107743256)) (node (lf 8191075032088930599054) (lf 35738222010417) (lf 16175177901) (lf 105564793733166))) (node (node (lf 25840603766799) (lf 3825541129) (lf 62128917192781) (lf 3195139)) (node (lf 99516339658901) (lf 132503030849681) (lf 53332287348761) (lf 3375457)) (node (lf 32437673615371) (lf 35737953558553) (lf 1612345848116297766) (lf 136349643374616)) (node (lf 18143888220177) (lf 1745097) (lf 16040714415) (lf 105565599039546)))) (node (node (node (node (lf 10134560903) (lf 786499) (lf 10134560903) (lf 10134560903)) (lf 725166411895472272) (lf 1646665) (lf 134706483716275)) (node (lf 7600770206283894702214) (lf 12550791339) (lf 63227757748243) (lf 3359007)) (node (lf 100615985504407) (lf 92487031319405306755432466) (lf 14832787611) (lf 3539313)) (node (lf 33537051025429) (lf 106115288604825) (lf 132506789404841) (lf 10603986974))) (node (node (node (lf 110511187370119) (lf 15435874400) (lf 110511187370119) (lf 110511187370119)) (lf 1482915) (lf 13893214411) (lf 16712114357)) (node (lf 97317584773257) (lf 11142049619144025096206) (lf 14564368595) (lf 3326259)) (node (lf 7896026205551489900678) (lf 7852171315) (lf 14832738461) (lf 10939924496)) (node (lf 18144022454287) (lf 102816351084699) (lf 16040878251) (lf 1687715))) (node (node (lf 13624369291) (lf 127005875314855) (lf 14027432077) (lf 136904768684216)) (node (lf 12013707411) (lf 62125695688721) (lf 119311441649815) (lf 3227973)) (node (lf 119309428072601) (lf 1396146124410372118) (lf 13060808269526108487714) (lf 100065759117336)) (node (lf 999886538786652302) (lf 1441187618644951072) (lf 16175177901) (lf 136351119769646))) (node (node (lf 87420906365067) (lf 15637749927) (lf 62128917192721) (lf 3350935)) (node (lf 954862087519248530) (lf 106114751733905) (lf 136903762043093) (lf 3514795)) (node (lf 102815008792731) (lf 66524816023593) (lf 131407277777095) (lf 102265050841116)) (node (lf 53328528777233) (lf 125358554317000) (lf 1657386792527724592) (lf 12483035194))))) (node (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 53330676293649) (lf 127007486189767) (lf 1085498367919587504)) (node (lf 113809185431687) (lf 15637749897) (lf 114912858284177) (lf 3383707)) (node (lf 47832447000599) (lf 8855234388183685070992) (lf 136903762026649) (lf 3359079)) (node (lf 10537361547) (lf 101717107974297) (lf 1071984270166999206) (lf 126454307012636))) (node (node (node (lf 13355835527) (lf 15436726374) (lf 13355835527) (lf 13355835527)) (lf 319523) (lf 14027399367) (lf 134156727763122)) (node (lf 44533509398537) (lf 4094042157) (lf 16309199059) (lf 3178789)) (node (lf 100615985488019) (lf 133603213615283) (lf 122060556353738) (lf 3424633)) (node (lf 86322065875085) (lf 9150449853405433594024) (lf 136904835670185) (lf 133051511095326))) (node (node (node (lf 1812062219) (lf 15436914790) (lf 1812062219) (lf 1812062219)) (lf 1876141) (lf 13893197963) (lf 66527500640313)) (node (lf 7674638256168252850312) (lf 97318524510375) (lf 16443449557) (lf 3522871)) (node (lf 88520954929301) (lf 12148170901) (lf 1827023) (lf 13825605648)) (node (lf 1288046537603203086) (lf 102816283967642) (lf 130857723052202) (lf 1876131))) (node (node (lf 112710479093899) (lf 127005875298439) (lf 8781650092566125297862) (lf 16376496348)) (node (lf 12013756563) (lf 97318524526737) (lf 999917878962176150) (lf 3342675)) (node (lf 7969822190145161576584) (lf 101167352135830) (lf 958565) (lf 117657945423896)) (node (lf 53328528793629) (lf 12953452704) (lf 16175194319) (lf 12214599734)))) (node (node (node (node (lf 89070240874630) (lf 12885729344) (lf 89070240874630) (lf 89070240874630)) (lf 88521357598865) (lf 118211393151111) (lf 1990771)) (node (lf 96217938911371) (lf 102816082665643) (lf 1080978823360118984) (lf 3490065)) (node (lf 47830836371463) (lf 1466419) (lf 1117012018962530456) (lf 3244397)) (node (lf 102815008776331) (lf 136902151184567) (lf 1071983720075411622) (lf 10940039198))) (node (node (node (lf 7305658333200028598407) (lf 14362083414) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368227) (lf 14564335817) (lf 13724904574675183108148)) (node (lf 97316511015053) (lf 11611234445) (lf 16309182611) (lf 3326245)) (node (lf 118208171532423) (lf 133602945163411) (lf 122059885199514) (lf 3219847)) (node (lf 720662262378037388) (lf 4094124083) (lf 16040960227) (lf 12215148598))) (node (node (node (lf 10403029131) (lf 16644874360) (lf 10403029131) (lf 10403029131)) (lf 56628003282983) (lf 6241755149) (lf 1693419987324829752)) (node (lf 5570207763) (lf 1071953480082833550) (lf 1761367) (lf 3375425)) (node (lf 101715631349911) (lf 16443154581) (lf 14966972575) (lf 131951059927056)) (node (lf 122606352326807) (lf 35738221977629) (lf 1639370194458083372) (lf 16241680498))) (node (node (lf 918828891648401546) (lf 8486322021408760414342) (lf 8781650092566125265038) (lf 1958111)) (node (lf 10182981059645553156114) (lf 132503030849705) (lf 53332287348821) (lf 3539287)) (node (lf 17044376608779) (lf 1515577) (lf 2007269) (lf 126454038577176)) (node (lf 35736342749201) (lf 811075) (lf 1958063) (lf 131953610063926)))) (node (node (node (node (lf 2617368583) (lf 133053792796736) (lf 2617368583) (lf 2617368583)) (lf 106113677893785) (lf 1035941177416278150) (lf 64329148424243)) (node (lf 113810124955783) (lf 12550774955) (lf 1728595) (lf 3522841)) (node (lf 100615582834835) (lf 63225878470707) (lf 14967087307) (lf 3457393)) (node (lf 12550627467) (lf 106115288703129) (lf 66528037642281) (lf 105563719991326))) (node (node (node (lf 84122371432583) (lf 136353804124246) (lf 84122371432583) (lf 84122371432583)) (lf 10773348927599370633250) (lf 15638012041) (lf 16443662549)) (node (lf 97316510998665) (lf 15906218125) (lf 7852499029) (lf 3506479)) (node (lf 7895918115861830975622) (lf 8929061900174174208146) (lf 1567303803253391388) (lf 83572547584016)) (node (lf 990878240020267148) (lf 3959840795) (lf 15906660523) (lf 12886237248))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 96218610196615) (lf 13758980237) (lf 136905574121688)) (node (lf 5570453523) (lf 62125695688745) (lf 1540278906820018198) (lf 3522881)) (node (lf 119307817394325) (lf 1396146674501828646) (lf 1585320401323032608) (lf 86871619387416)) (node (lf 999887088878043286) (lf 1441187618913452080) (lf 1941709) (lf 13825851438))) (node (node (lf 25840603750411) (lf 11879653543) (lf 53331750395921) (lf 3227907)) (node (lf 117108525703317) (lf 106114751766673) (lf 66526426882073) (lf 3440993)) (node (lf 10404224881745549475850) (lf 66524816023607) (lf 1612345848116068390) (lf 86871887822876)) (node (lf 35736342732825) (lf 1876169) (lf 1974385) (lf 12482797626)))) (node (node (node (node (lf 11208302727) (lf 14362984534) (lf 11208302727) (lf 11208302727)) (lf 864779649745649816) (lf 5436416071) (lf 134706483585203)) (node (lf 7600842263877932630150) (lf 11745452171) (lf 12470512450370236071954) (lf 3440927)) (node (lf 118208171548823) (lf 102816619602099) (lf 14832722075) (lf 3309941)) (node (lf 33537051025421) (lf 136902151184553) (lf 136904835915977) (lf 10604027934))) (node (node (node (lf 92919001391241) (lf 16107044960) (lf 92919001391241) (lf 92919001391241)) (lf 1417385) (lf 1679563) (lf 136905641074869)) (node (lf 114910844690577) (lf 1360113478899417126) (lf 14832804051) (lf 3359031)) (node (lf 7896026205551422750854) (lf 4094107701) (lf 1810589) (lf 95667175669776)) (node (lf 17044242358287) (lf 12550815914) (lf 16040681643) (lf 14362632278))) (node (node (lf 13624500363) (lf 127004935774343) (lf 15906611405) (lf 1121530463204868280)) (node (lf 14161191059) (lf 62126769446957) (lf 118211661586583) (lf 3293509)) (node (lf 6789122479188201341064) (lf 101717107957927) (lf 16309346531) (lf 102264782405656)) (node (lf 1318945) (lf 106115288670369) (lf 132507057627309) (lf 102266795671606))) (node (node (lf 96216999387275) (lf 12416589993) (lf 12396644407632368042000) (lf 3449251)) (node (lf 1237015) (lf 132504104607913) (lf 119311441764505) (lf 3539297)) (node (lf 10671595675) (lf 66524816023577) (lf 131407277777063) (lf 105563585773596)) (node (lf 53330676293661) (lf 1630279) (lf 1657386792259289136) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6242ec4a909c5 0x1f5242fc74905ba 0x1d12430c2dd05c6 0x1cfe430873f05b6) (w 0x11b2430c42f07f9 0xb02431c471084e 0x1cd4383486580ea 0x219e39a869c8e0f)) (q (w 0x21ae0e088698d9e 0x1c24436c7290d65 0x20f42c9884290df 0x21ce39a86ce90e3) (w 0x216441f84fb0ee1 0x21de07083c090eb 0x1b5a43cc48308d9 0x1a0c36a46d78d0a))) (q (q (w 0xf0243dc6a307ba 0x1ca4393487d82d6 0x192c440c6d110ff 0x1ca438a488387ba) (w 0x157c2c247158e4e 0x221e28183fc910b 0x1bda444c7350d61 0x1564393c7270e52)) (q (w 0x1562446c64d1117 0x164c324488f83e6 0x224e43386f49123 0x1cd43924895838a) (w 0x226639a86f4912f 0x22442b987070e49 0x1cd4365489b8b26 0x214423e874c8d97)))) (q (q (q (w 0x1e9423e873a913b 0x1b7c37986ac913f 0x1ac2450c3f1046e 0x225c35f487390e6) (w 0x228e2218526912f 0x16b2452c36f06cd 0x12a429348a784fa 0x120c24383fc9153)) (q (w 0x22b619783669157 0x1a92457c7270c99 0x1c8c38746a58d0a 0x173e11b85cf0d56) (w 0xb42347c6fd0d1d 0x94415f46ab853a 0x22c614583c28e1f 0x1ac40e182c102d6))) (q (q (w 0x1c4a343c6870d3a 0x5ac1e1469d9112 0x22ce19683be8d63 0x1a8245ac2db07b9) (w 0x1e2245bc6b50e32 0xa743ca48b9879a 0x80c2ac48bb8f22 0x48c27448bd88fa)) (q (w 0x7cc0f78748917f 0x156432385fe9183 0x1b3c37a871307ba 0x8cc198800e8c8f) (w 0x231609881dc9187 0x17ea463c37706ad 0x13a22cbc2d70b2e 0x171a464c427085e))))) (q (q (q (q (w 0xba42ea82cd00b2 0x22dc0e148cb8526 0x7b408181c4919b 0x23461a28332919f) (w 0x1b3a469c2b10cd1 0x174430246cb8d96 0x235e39186dc91ab 0x189a46cc5050cb9)) (q (w 0x17442e148db8c62 0xf6c43481c491bb 0x23861cb824a91bf 0x3a471c11f03b5) (w 0x1bf437d48e58f7e 0x155c474c6d511cf 0x19fe33f86c091d7 0x3a476c8930aad))) (q (q (w 0x6243d98183030e 0x23ae47583da91df 0x3a3dbc7b7001d 0x1ecc00748f18f86) (w 0x19b415a83e68f67 0x23861ce88e091e7 0x10ee29d843b0a55 0xf6a443c4ff110d)) (q (w 0x1a0435a48f591d2 0x23de36982c30d6b 0x15b447cc56f0cd1 0x208404d87d891f7) (w 0x1f1e3e3800e91fb 0x1cd435f48ff87fa 0x240e440864c9203 0xd6c482c9010d9d)))) (q (q (q (w 0x242634186c4920f 0x199a485c6a306b6 0x1baa486c56d0ade 0x243e34f86eb8e52) (w 0x1cd4374491189aa 0x1a7a39ac7250dd3 0x24241ae49138cfe 0x38409f49158d46)) (q (w 0x1ebe3d7800e922f 0xf9a342c6850d71 0x98c1b646b985ca 0x246e29d83fc9233) (w 0x1f9c3f284f30fe5 0x247e37486f4923b 0x210a351c6830d45 0x24863f3880d06ee))) (q (q (w 0x8dc364872f0d51 0x1a0c37d85569247 0x63c04881d88d07 0x249e172824a924b) (w 0x1efe41887bf0495 0x20c61188233077d 0x20c641888fb11c1 0x19f611b867d0d5d)) (q (w 0x62c357c11503ad 0x24a6318865a91c3 0x249a495c1970785 0xab41df492785d6) (w 0x16c1df492d87c6 0x222437a492f8782 0x24ce0c981dc9263 0x1eda49ac4ab09cd)))))) (q (q (q (q (q (w 0x8cc1b649378122 0x24dc4044939845e 0x24ee14e85c6926f 0x189249ec2f307c5) (w 0x157c2e2493f8c62 0x250e47b83da9283 0x3a4a2c18d03ad 0x18c432b4947831a)) (q (w 0x1f6449383e69293 0x1b023e1c7c31076 0xbe41f346c190da 0x21b648881c48fb3) (w 0x249e13185f30b19 0x1e1a4a5c26305a1 0x15da4a6c801079a 0x21ec0e2494f8b26))) (q (q (w 0xe0e491838292a3 0x3a3d5c7ab001d 0x6a407e49239272 0x3a0d4c0db099a) (w 0xd1c07e47bd8f7a 0x15a42b786229273 0x255614d82cc92a7 0x255e16188b70389)) (q (w 0x16aa4acc22f04d9 0x256e30486070862 0x20043d181710f0d 0x15ac2b7865892bb) (w 0x45c195836692bf 0x258e340871692c3 0x259611f82450751 0x8724b3c2d907b9)))) (q (q (q (w 0x8240eb49698312 0x13924b6c11f12d7 0x9141d3496f8942 0xc3c1df4971847e) (w 0x103c23849738516 0x25de142843892eb 0xb124bcc3450781 0x1cb4339497b8d82)) (q (w 0x8dc00086a70ce7 0x25f62c8864a8d4f 0x1932316c62d0c99 0x132407e497f89f6) (w 0xb0443983da9303 0x260e213841890e7 0x193a4c2c18d11e1 0x11b24c3c35b112e))) (q (q (w 0x1dd24c1c4711306 0x9aa4c4c37506ee 0x17c297426b845e 0x263624283fc9317) (w 0x25fa4c7c3790c99 0x9442bc497f86f2 0x8d42b485608af3 0x264604b81da8ac3)) (q (w 0x172a4c9c6810d85 0x1da24cac05b00ba 0xd4c49083790422 0x110c23849979086) (w 0x182421884909333 0x1642e5499b8c0e 0xddc1ee499d80ae 0x11f416e85fe933f))))) (q (q (q (q (w 0x268e2c9864e9343 0x1b4a4d2c5d10b89 0x18ac33346818d02 0x1a063408716934f) (w 0x199a38bc62b0cd5 0xddc3cb49a98ba2 0x246e29c891a9357 0x12ac29749ad8a4e)) (q (w 0x131c32149af832a 0xf6448283589363 0x26d61a4866a9367 0xf0a4d3c5cd134d) (w 0x14c438b49b78a3a 0x26ee13b82cc9373 0x269a385c9930e15 0x130425849938a62))) (q (q (w 0x26f62e6866c934f 0xb024dfc59b0c09 0x64c1e349c18d3a 0x2716265866c9387) (w 0x1f6e3ed82d90e9d 0x1f6a4e3c2b905b6 0xde440c47db8e7e 0x272e254852e9393)) (q (w 0x11c2384c7290e11 0x13aa4e6c5f1081a 0xff24e7c029005a 0x25c49b49d1898a) (w 0xa0c2d549379012 0x13aa4e9c6050c12 0x1b0415f49d5881e 0x276627b864c93af)))) (q (q (q (w 0xc26185823f0611 0xd6a185c30f078d 0x16a24edc5770e16 0x277632b865b050a) (w 0x14ba4efc29f05a1 0x27042fe49e18892 0x278e35a82c09383 0x27961b3827912b1)) (q (w 0x1d6c00749e786da 0x27a633f83588eb7 0xfc400086730db5 0x1b6e313882a8ce7) (w 0x1a9a4f5c8d107c9 0x6ba188c311062a 0x8e4007431580ca 0xf9413f83a88473))) (q (q (w 0x1f40ec49ed87ce 0x27c62ad862493df 0xf1a4f9c32d06d9 0x9b41b249f5865a) (w 0x199a136c241070a 0x275c1ae49f7898e 0x27e62d3865693af 0x15524fdc4290829)) (q (w 0x11f42ac48f591ea 0x1c6e37e871a93fb 0x14aa4ffc4a909cd 0x22fa500c53b087e) (w 0x132c31148bf910e 0x119a501c4a70a52 0x1552502c5ed0886 0xa1432d4a0789ea))))))) (q (q (q (q (q (q (w 0x10a42734a098cae 0x1d43a04a0b89d6 0x12a442b47d38fa6 0x17ac4a04a0d8cc2) (w 0x70448784d29283 0x14bc2298528941f 0x284e08281c09423 0xd9a50ac32d0c51)) (q (w 0x109c2c64a178642 0x157c3114a198862 0xd6448981c49437 0xd2430f8642943b) (w 0x240e48183d8943f 0x182a510c1930781 0x85c1f24a238b32 0xfc446b86e4944b))) (q (q (w 0xd241df447f88fe 0x235e44985588dcb 0x5c40e04a278386 0x13ec445864e9453) (w 0x13d4488488b8b26 0x13aa515ca13020a 0xb42206c54b081a 0x15423649bb9376)) (q (w 0x175c2e14a2d80ba 0x1bee38d86fa945f 0x172a38dc17f03b1 0x24243764a318892) (w 0x244c1ac490986b2 0x134c48781c49467 0x235e46b81c0946b 0x444488c9110381)))) (q (q (q (w 0x28e615089f4946f 0x256251dc6370c45 0xe341f24a3d84ee 0x29061c783e4947f) (w 0x290e12d839106d5 0x57a370c6e107e1 0x17b43384a45806e 0x1afe44c86be948f)) (q (w 0x1bb244cc6010cad 0x1b6436346ed8dfa 0x138c01584e68d8f 0x11b401384669493) (w 0x29362d786709497 0xf8a527c28507d1 0x105c2714a5185fe 0x224c0e14a539492))) (q (q (w 0xd9c014895894ab 0x175c1fe4a5786ca 0x296e08881c094b3 0x134a2b9c5930ae5) (w 0xd9252ec6f70dd6 0x9e432e4a5f8716 0x161a530c5a10b0e 0x1892531c5a104ba)) (q (w 0xfc2532c6350646 0xb420a46dd8dba 0x163a533c5850b0e 0x195a453c585114e) (w 0x18c43334a698b32 0x29b613e85a894d7 0xfc2537c91b14d5 0x1c9c32443f18dbe))))) (q (q (q (q (w 0x29c631886688dbf 0x149a539c5e30ce1 0x65c2974a75898a 0x29e6088835894ef) (w 0x199a4e9c5e313a5 0x22041ec4a7b8a72 0x11642934a7d8c9e 0x2a062cc860494ff)) (q (w 0xf72541c37f1205 0xa41b24a8586ea 0xe3c32d4a8786ce 0x24e606e89389513) (w 0x9a219bc233066d 0x15bc3214269845e 0xcd611983348c87 0x9ba151c2310545))) (q (q (w 0x8cc199426f845e 0x16a62b585a88667 0x16aa2d6c56b0b59 0x151c21d45ab8ad6) (w 0x234611988d08877 0x1f6a4e5c5451395 0x15bc4d847db87a6 0x287e2b78a1e9363)) (q (w 0xc72317c5670c5d 0x8ac18d431d8456 0x127e1f6849e8637 0x15721f5c3eb0805) (w 0x152c4ea4403845a 0x27560908a428abb 0x232a451c5471145 0x1f444a348cb8bd2)))) (q (q (q (w 0x27ae11989ea928f 0x2136c23d04d9 0x19ec00046798cf2 0x19d633a80008cf7) (w 0x8da000c6770001 0x1ab411b46778d52 0x1aa63988662846f 0x1a4a331c7330cc5)) (q (w 0x1c6434646938e52 0x1a5637e86948d1b 0x1b8a34bc6d90d2d 0x1cbc33a46ad8e5a) (w 0x19de39786768ceb 0x236cc7230e01 0x1c8c36e40018e46 0x1b8e38887028dbb))) (q (q (w 0xfc233cc6f30cf1 0x1b3434d43f18de6 0x1af636686bc8d37 0x3a33dc6cd0cf5) (w 0x8f4007422f845e 0x8d611a800e847b 0x3a112c225001d 0x8cc00742318462)) (q (w 0x8ee11d800e8467 0x3a366c7b9001d 0x1e3c00746f38f8a 0x1c063e4800e8dfb) (w 0x3a381c7cf001d 0x1de400747118f9a 0x1c8e3e8800e8e33 0x92a007c73d001d)))))) (q (q (q (q (q (w 0x2c1254007800e 0x36006824a8017 0x92e2b183ef0805 0x28aa1f7c4c1143d) (w 0x99c199440383da 0x2c00382328ac7 0x1cb61e683d88e53 0x1cbe00280e513cd)) (q (w 0x1cc6326873509a5 0x19c2399c6c706b1 0x42c33d473d8bca 0x17f23bcc1c5021e) (w 0x2204327478f92c6 0xb4c2c887b987ba 0x27c23e2c6090c0a 0x49c1b347c9861e))) (q (q (w 0x41450747cd865e 0x1cc608387308f9f 0x8ba3e8c4c10cd5 0xde43984881804a) (w 0x4140f48a348e63 0x20c0ed49f189ee 0x28ae31d8666943f 0x1a061ee86810bfd)) (q (w 0x1cba521c38b060d 0xe34512472f81d6 0x2a3601384ea9517 0x139a547c1ff11e9) (w 0xff2548c54d023e 0x59a549c5410a86 0x13144fb4a95850e 0x166e2cd858493ef)))) (q (q (q (w 0x2a5e21584270c09 0x2a6630484310c0d 0x221254dc11f09d1 0x157c2e148858bd6) (w 0xd043174a9d8bd6 0x128c3114a9f8c9e 0x2a7c3244aa18c6e 0x2a8e31c8624953f)) (q (w 0x34c24f4aa58646 0x19b2069c4d109aa 0x2aa62988aa78ba2 0x14de36e86f10a6d) (w 0x1b762e9843f0b85 0x2352378c4570185 0x23a42aa48d58bc6 0x2ab60c389ca9557))) (q (q (w 0x2782557c12513fd 0x17ac33849e1832e 0x2ace224852a9563 0x170c55ac5170cd9) (w 0x2ae630984d2956f 0x2aee2c7842b0b0d 0x1552457c8af0aa1 0xf345474a5d94ba)) (q (w 0x2af631c8668951f 0x138a55fc40b09d1 0x23b40e04ac1952e 0x10bc21988d49587) (w 0x2b1e2a28a72958b 0x2b26363830f06b1 0x178c2e88ac51581 0x2b2e22489ca9583))))) (q (q (q (q (w 0x2b3631c83270c49 0xa84567c1850785 0x14ac07484b095a3 0x2b56073836695a7) (w 0xd9256bc2970785 0x36407e4ad9865a 0xf8a56dc16702d2 0xb41344add871e)) (q (w 0xcda56fc5870b0a 0x2b861b6836b068a 0xf0a571c12d04ce 0x174c2e14ae58542) (w 0x2b9e2d183fc8ba7 0x13f628084fd07f9 0x299a574c59f0b09 0xff2575c5850852))) (q (q (w 0xfa2576c5090a0e 0x11644304aef8742 0x2b4c2934861898a 0x2bc62ec866c95a7) (w 0x19b2579c5451561 0xe8432e4af594b2 0x2be60c1852895ef 0x2bee31e83890cb1)) (q (w 0x19aa517c43f145d 0x175c3364afd8c7a 0x2c062a2867095ff 0xefc1e180e70669) (w 0x1582582c5b31607 0xe4c32e4b078bd6 0x1972585c5a11613 0x16943038b0d84fe)))) (q (q (q (w 0x19b2587c5d10bc6 0x12bc3144b118bc2 0x2c562e686689627 0x149a58bc1030381) (w 0x29aa58cc45f08aa 0x151427e8b190a76 0x11641fe4b198952 0x2c7619683c09637)) (q (w 0x2c7e31a83270c4d 0x302590c1930785 0x15240ec4b2380d2 0x2c9e2ee8668964b) (w 0x16a2594c32d14ad 0x12f44514b2b8506 0x2cbe52387d6965b 0xa8a598c43d07f9))) (q (q (w 0x18ec4ee4b338562 0x2043d54b3587ea 0x18ec1fe4b37810e 0x2cee2ec86689673) (w 0x2cf626584c11145 0xff259fc5f10ce1 0x1de2515c91b1456 0x17f23bcc1c302de)) (q (w 0x2d0e2ab8b418df6 0x2cb25a2ca930a55 0x10f42e94b2d898a 0x3cc07645d38bda) (w 0x1c9e393855481e7 0xd625a3c5e70ce1 0x4440e246178c2e 0x2d2e23988d49693)))))))) (q (q (q (q (q (q (q (w 0x188a5a6c21907c9 0x114c4e84b4f8952 0xf9c17b883088a7 0x65c51c4b5187ca) (w 0x12b409584e696a7 0x21e621e887896ab 0xff24c6c4811319 0x27de2e88ac513ee)) (q (w 0x142e1f983f90a15 0x2cba562c3f10e3d 0x1562597c7d70a8e 0x13cc2ac4b578df6) (w 0x2be62578af896b3 0x10325adc54b0ce1 0x229a206c0e901c2 0x15625aec5850866))) (q (q (w 0x176c33646df8dbe 0x16841d1865c96bf 0x17c42038ae896c3 0x2d8e2a38b3e95d3) (w 0x17fa5b2c5470ce1 0x2d9e23e89fd0df6 0x17fa54dc8871535 0x230c1e04b698b26)) (q (w 0x2db609381d696d7 0x2dbe254840509c5 0x28725b8c63d0cb5 0x18e43354b738206) (w 0x2dde07584b096eb 0x27f623e8b4113f9 0x1ba5a0c11d03b5 0x157c453445788ae)))) (q (q (q (w 0xa4072822e914f 0x2dee09781dc96f3 0xb025bec1790f5d 0x12bc2974b7f8516) (w 0x7fc3f34b818886 0x2e161bf87f29707 0x8c25c3c29d078d 0x157c2e54b8980b6)) (q (w 0x2e3617882ce9717 0x1f9a5bec17b16f9 0x2e463bd8b8f83fa 0x1eba5c9c1930a5d) (w 0x2e563f5800d0016 0x2e525cbc1890785 0x12f43114b95800e 0x2141674b99898e))) (q (q (w 0x2e7614e83c29737 0x7725cfc55f1731 0x223a5d0c18d022a 0x27dc3f7491f923e) (w 0x14ac07485269747 0x21b6082886c974b 0x15525d3c2590b0d 0xc9c1df4ba98a62)) (q (w 0x143c1fa85109757 0x14465628a9e8a1f 0x1f9a54fc7eb1729 0xfa2562c79303da) (w 0x2eb617e8b95873a 0xf9a5d7c39707c9 0xcc41e04bb185ee 0xb6c2c987b89767))))) (q (q (q (q (w 0x6d406d81b88f73 0x2ede43f8890976b 0x2e7c575843307f9 0xb2a575c55f0bd6) (w 0x39c1df4bb984b2 0x1bd42aa4bbb8786 0x38451687ae977b 0xe5c1ce8a9e945b)) (q (w 0xcf438f862e977f 0x2f060fe87768e3f 0x11be207808708dd 0xb0a5e1c91b0a51) (w 0x12142334bc5849a 0x2f261a48334978f 0x13a25e5c5cd0bf9 0x261a5bcc4e316f2))) (q (q (w 0x16142c78591049a 0x38c0118232979b 0x2f462628528979f 0xa2c5e9c6850581) (w 0x2f5e228849097ab 0x2f0a5e8cbd107f9 0x2f6627584e70852 0x23c2483c90707b9)) (q (w 0x38c1194bdb825e 0x14ac25f8b1a97bb 0x2f862138bdf8a5e 0x18a431183490665) (w 0x2516094894497c7 0x139c5f2c429082d 0x12a43144be789d6 0x188c1a4862897d3)))) (q (q (q (w 0xa943534beb8952 0x2fac1998628854b 0x28445e84beb8952 0x2fb6131836a97a3) (w 0xb425f7c4df0a5d 0x88a5f8c231045e 0xdd44834bf382ba 0x163c13e8268920f)) (q (w 0x120c3a44bf58b0a 0x26160c889848907 0x170a5fbc53f0f05 0x75a599c5cb1666) (w 0x14fc3c04bf98252 0x1d9c094875a97f7 0x11c45f0846c97fb 0x2ffe0c881d897c3))) (q (q (w 0x172a600c40907f9 0xcdc1b34c038886 0x25641208279180b 0x93c3534c0795c2) (w 0xa2c185424f84a6 0x222448082bf06ba 0x30264af884e8617 0xf8a542c2db1509)) (q (w 0x10ac2744c0b85f2 0x24041ab4c0d8866 0x16ec53a4c0f8d9e 0x139c0138be494eb) (w 0x945704be589d6 0x9c2c74c11980e 0x10245e84c13804a 0x1bfa5e8c4eb09ce)))))) (q (q (q (q (q (w 0x14fc2954bd597aa 0x49c4724c1582fe 0x12fc2954c17825a 0x4ea53bca770962) (w 0x2f7209dc0030012 0x30661b58365025a 0x20f225fc4bf0961 0x129c5e14c1b84a2)) (q (w 0x1f445e14c1d87fa 0x161a3e8c3f50a72 0x1cc0ee4c1f8b32 0x308e2d186049843) (w 0x175c3344c258bce 0x26de4db866a984f 0x19c4614c5150cd5 0x234433489b70b66))) (q (q (w 0x309c1fe84330cb2 0x18c4312862301d6 0x15b433448d19732 0x1ca2468c63111a2) (w 0x195c1a2856b1676 0x3ac468865b1412 0x234631886250c46 0x26de3cc80750e8d)) (q (w 0x134a60dcc1b0fcd 0x7c43a24c278222 0x1e02615c80d0f2e 0x1fe4616c79902e2) (w 0x30c60818950985f 0x30ce2f185d50b89 0x202261ac1111439 0x17bc4ef4c3785b6)))) (q (q (q (w 0x2c003870293bf 0x14c43364c39909a 0x1c3d94c3b8b9a 0x76a61ec7ff0016) (w 0x1aba61fc11b012a 0x8bc1654c41831a 0x310e00580070462 0xb3416580551101)) (q (w 0x30f60068c3c9103 0xf0a4c8c54f1321 0x2eec4404c45831e 0x310e0068c429103) (w 0x1bf2623c8810785 0x343d080070016 0x132c3214c498f42 0x31363368c4b8cd2))) (q (q (w 0x1c005800d0f6d 0x4841b64c4f9022 0x2543db4c5184c2 0x31562f482ca98a7) (w 0x76a629c08f18a5 0x315e2a68a9102ba 0x1eda393c7270c99 0x14ba62cc18b031e)) (q (w 0x2aec20a4c5b81d6 0x317e2af858e98bb 0xb2a630c55f0b0d 0x2bc2631c27f04f2) (w 0x287a625c5d91896 0x1c1c2ba4c65841e 0x27164e2864298cf 0xdb2634c03d02c1))))) (q (q (q (q (w 0x17642e24c6b81ce 0x31be2f7829318db 0xefa638c5eb0b19 0x11f44144c73868a) (w 0x63c0c588f098eb 0x47462b4c778ffa 0x80c23e888a98af 0x31e62e886069117)) (q (w 0xb2c04a827904dd 0x5e45fc4c7b859a 0x31fe2568be698fb 0x2fe62a6818b17f1) (w 0x254044808f001d 0x320e130836c9903 0x4c403e80831245 0x321e01381dc990b))) (q (q (w 0x772644c3350781 0x321a645cbdd013e 0xf0a643c54d025e 0x25e46444c8d852a) (w 0x323e02b83c29913 0xf02648c18f03b2 0x1c25e7c1d9179e 0x324e06080c708ba)) (q (w 0x57a5e7cc91179d 0x46c01d81671302 0x324614e8c729303 0xb3a64ac28102bd) (w 0x17bc3554c9784f2 0x326614e85ca8d57 0x326e1fb856b14cd 0x189a64ec39f07d1)))) (q (q (q (w 0xf9264fcbb301d2 0x80c4fe4c919922 0x292409a4ca189f6 0x9941674ca389ce) (w 0x95c5cd4ca59826 0x10c4300848e84af 0xa4167460188b6 0x2f743378b9b8046)) (q (w 0x2c6a653c36b06ca 0x19b44698b1b8996 0xa4c6194ca98562 0x196c2198a6c9957) (w 0x61c2954a6d8cb2 0xfcc24a4cad8892 0x16c1e044938926 0x1bf224ac3490dca))) (q (q (w 0x17ea657c081010e 0x32ce16d8cb18b26 0x86c65ac04102c1 0x26fe2f289be996f) (w 0x2c6e3348b1b0cd9 0x32e62cc85e50c0d 0x1e6265dc5e31531 0x17743d08b1b090a)) (q (w 0x18342f285aa997b 0x18f433445ab8c12 0x33062d1891a997f 0x2352661c5d1197d) (w 0x16943d08b0f10c2 0x331e1cf83e2998b 0x2a9a5a5cb4b0ab1 0x330e6618c49198a))))))) (q (q (q (q (q (q (w 0x19aa662c6610f4d 0x17443344cc99236 0x333624683fc9997 0x2212667c1890a51) (w 0x2a72668c4330852 0x28ea21ec43d0bae 0x101c21e83fd094e 0x2f42203c55f0f42)) (q (w 0x101c3cc443d8a8a 0x12bc22486fc880f 0x1cc627b87309477 0x31242ec88d31281) (w 0x2344312832314c6 0x298e2af85eb0c62 0xa645fa8aa51891 0x163c13e8003053e))) (q (q (w 0x101c442855f0bd6 0x1bf413282a28533 0x188c31280eb064e 0xac46248a9d8c72) (w 0x157c2f5858f04fa 0x2f4614c8407110a 0x157c2c782451539 0x2a762f58299080e)) (q (w 0x2fd22b1c5630df9 0x163c2b18005065e 0xa641498b130ac7 0x9f454e8c49052e) (w 0x22142af85eb0b1e 0x32f43044b13880e 0x17fc23e879c997b 0xb7415f88890e26)))) (q (q (q (w 0x1bf460980c50e76 0x16b45898431086e 0x18943188cbd0f4a 0xa4c14b87910ac6) (w 0x2a7462482ad055e 0x1644145829917a2 0x17ac2c7827d049a 0xa6620388850abe)) (q (w 0x19f427c87210c5d 0x165c327864b05aa 0x24044b187250bf6 0x1d5c1bc83570d86) (w 0xae45fa802902ca 0x163c126879f0f1a 0x99451d42af8f26 0xd141a382af0f22))) (q (q (w 0x188c312830f0646 0x312421b83390c72 0x1ea43d285ad16ba 0x1e8453185d10bb2) (w 0x163c13e85910c1e 0x17342e58407110a 0x17ac2af82990b8a 0xabe221846c8533)) (q (w 0x101e234866f08d5 0x13b4279865d0f51 0x11ae2f3860a88d3 0x197227cc38f06c9) (w 0x13dc3b44563871e 0x13d4421459789e6 0x1d9a3c8c5970eea 0xfa23cfc82f09f6))))) (q (q (q (q (w 0x31ac5b64a3b8716 0x3ac19b4a63824e 0x20da54ec3490c3e 0x252a589c7910f3e) (w 0x10ac529494b8be6 0x2c1174a5389c6 0x2f4617283e296bb 0xcda635c0570595)) (q (w 0x334e1b5836501c6 0x206266ac5ef0ce1 0x31ac1674cd789e6 0x3366230806e98d7) (w 0x6cc0dc866d009e 0xbfc17c8c4899b7 0xe7c1cc8c4899bb 0xa6614c87a699bf))) (q (q (w 0x3386141827d059d 0x197258bc1e1162d 0xf02271c4e30856 0x143432b4ce3864a) (w 0xfdc2b783fb0ad6 0xf0c14d8bdc99cb 0x81c3ce4ce78782 0x1dea460c8c10e76)) (q (w 0x18fc1fe4ce982e2 0xbdc17e8a9e8c7f 0x33b607a816899d7 0x23aa677c53f0ef5) (w 0x33b2475c3cd03fe 0x1eba676caed0736 0x143208ac1150236 0x115a678c3f307f2)))) (q (q (q (w 0x23459b445780a6 0x21762a2885c811b 0x24ea36ec5e30db9 0x1794540493b8bde) (w 0x2cde0988c169503 0x2732462c54d1189 0xe345df49cd8a96 0x23064608c2a977f)) (q (w 0x2eba60ac5491829 0x86c5d64c17842e 0x165e2cb879e9857 0x4523cfc08b195d) (w 0x18dc53d4115823a 0x2e862a48ba094f7 0x251238dc5490e35 0x152c23749458a9a))) (q (q (w 0x1ca6006872888df 0x291a38fc6150e3d 0x12146124caf8a8e 0x2ee62f98bb8984b) (w 0x3102632c11b18c9 0x178c63c4c418a92 0x320e0998c8298f3 0x312a5b7c54b16dd)) (q (w 0x14042714cf3848a 0x2cd61fd8b3489c7 0x2a6a571c00515c5 0xfec3e84a9b8a9a) (w 0x29b64af8a6c8fa3 0x33b24c0c2411301 0x151c5f04ced8492 0x93e113824e97c3)))))) (q (q (q (q (q (w 0x4e609c80050279 0x327a09ec5471409 0x14ec57f4a058662 0x2606002898095ff) (w 0x4e2453c5eb114d 0x30f209cc2130436 0x8c5464c3d8ffe 0xc0028198951b)) (q (w 0x126e24d83f0993f 0x2f8267ac5310a51 0x25941f14cf78886 0x33e61c283e292cb) (w 0x19c267dc127142d 0x15b43034cfd8a92 0x8c1b54cff8ad6 0x340e31886589a03))) (q (q (w 0x2db2682c63114d9 0x98c5364d0782f2 0x313c148823a9a13 0xdaa148c323065e) (w 0x7e43bf4d099a12 0x161c55d85ac9a17 0x49c56a8b6c9a1b 0x34460bd81d89a1f)) (q (w 0xa8a689c11d03ad 0x34562e285c300be 0x216a68bc20d07c9 0x2fc268cc8530b26) (w 0x343914d1b801a 0x347642780070016 0x2b5262ecc5d0b1d 0x111c4c14ad5824e)))) (q (q (q (w 0x177465e4d1f8006 0x130626084e6997b 0x3152690c0e10269 0x11840384c558526) (w 0x348e2db860688c3 0x2c9a692c5dd0cd9 0xefa693c5dd138a 0x9dc56c4d298562)) (q (w 0x3411a4b299652 0x34ae2b480070016 0x8ba696c31f0e51 0x164432f4d2f801a) (w 0x34ce17583e29a63 0xf0269ac5930c95 0x311a62dc19518b6 0x14ba69bc29d0bde))) (q (q (w 0x12a45244d398a8e 0x5bc0b6867a9493 0x34f60c4852a9a77 0x172269fc08505a1) (w 0x34b2583c5c7160e 0xd9a6a0c2f705fa 0x350e1968ad90052 0xa412d8d2d06cd)) (q (w 0xfbc28e866a9a8b 0x13ac21489d09a8f 0x22cc6794d4989ce 0x11f44464d4b852e) (w 0x18ec262865a9a9b 0x34060128d009a9f 0x3546218842f0cb9 0x1cea6a9c5ef0b95))))) (q (q (q (q (w 0x98c1b24d5585ba 0x33d624b8cf49aaf 0xd9c1b5825d1a59 0x356e13b83e29ab3) (w 0x261a6aec13306d5 0x357e1bc84f7020e 0x34aa18bc31706b1 0x34aa6b0cc7318c6)) (q (w 0x272a6b1c3890726 0x2ff202fc05b00be 0x1d6a5fec4cf025e 0x1d6a6b2c127025a) (w 0x1c3b6800b001a 0x19bc6524d678eda 0x109427788a09ad3 0x155c22782a904ea))) (q (q (w 0x2b41ed83dd111e 0x1a3436786f50156 0xdaa056c6a110ce 0x2eea154c39104aa) (w 0x1c1184425851e 0x1c3de444f801a 0x1a36412800d0016 0x228641382510fc5)) (q (w 0xb0a6b5cb1b0c11 0xc841b2486f90de 0x19a430186589adb 0x8c44d24d6f87c6) (w 0x34ac006800b000e 0x29446b7856f0c7a 0x35be2f183e305f2 0x197a6b8c6611879)))) (q (q (q (w 0x122c1fe4d7395da 0x26962f189a49aeb 0xe641cf8d2b0462 0x23e40034d779ade) (w 0x35bc1cf83991aee 0x23e40054d778ba2 0xe641cf85d11aee 0x23e40064d779ade)) (q (w 0xe7c1cc85d11aee 0x194c63c48f99ade 0x23e417c8d6f0cd2 0x198442946538ba2) (w 0x444081876691f3 0x35be29f821c8ecf 0x23c24edc25113b5 0x35de005800d000e))) (q (q (w 0x35e60fe81f90e6d 0x1d9c3ae81050fc9 0x7a40f687488fcb 0x35ee005800e83d3) (w 0xb026bbc83b1aed 0x1c38049319262 0x35f6423800b001a 0x215261cc00d1871)) (q (w 0x11aa6bfc7f304a2 0x12a45ec446b8912 0x10cc42e44898a8a 0x10bc42e4bd98856) (w 0x4441ad4d81884e 0xafc02482a49b07 0x84c1f34d858586 0x192c30885749b0f))))))))) (q (q (q (q (q (q (q (q (w 0x15d431587c88c23 0x19fc384864b118e 0xa5c636464b90fe 0x31b614b88b28f93) (w 0x75a385c70b0ae9 0xb6c1ed4d898046 0xdd40f583d89b17 0x125443b822e9b1b)) (q (w 0xd341b283670052 0x151c41044958692 0x2dfe35a8b7e9b1f 0x254616c807512a1) (w 0x19aa35ec6bd0e41 0x15ac32b47218a7e 0x1cfc40a4d918ade 0x9fc1824d93938e))) (q (q (w 0x365e17883e69b2b 0xd7e1df835f0595 0x36661cd83a30d19 0xaba6cdc32d0c4d) (w 0x2e5a157c5ed0a8e 0x2f3c0eb4d9d853a 0x4841b54bcf82fa 0x33846864d9f84ce)) (q (w 0x5e43574da18b0e 0x15d612885748d5f 0x24aa6d1c91b1145 0xa7c1664da58542) (w 0x155c0b58a549b4f 0x255603f895494ab 0x27ba6d4cc1318b9 0x110c5254dab82f6)))) (q (q (q (w 0x36be2cc86589b5b 0x196a6d8c5e90ce1 0x24f26d9c6350732 0x167463c4db5868a) (w 0x19ac22f8aec9b6f 0x117e318865b14e2 0x6ba4bec62b12f9 0x2a6448d4db98566)) (q (w 0x36f628a86269b77 0x7026dfc8670385 0x27a26e0c867076e 0x27a60e0869f075e) (w 0x1fec41ac6611069 0x1694576865c9b87 0x19aa6e2c3a30bb6 0x14ec5764dc78c62))) (q (q (w 0x372e07881b29b93 0x2e526e6c34d0cd5 0x2a646b54b958422 0x373e2ec8a709ad7) (w 0x11aa1aac3550389 0x16c5f0446b8606 0x6fc1ae4be1933a 0xe641f24dd1858a)) (q (w 0x3756657881e9ba7 0x23426ebc63b1319 0x15240ee4dd98abe 0x179450c89be9bb7) (w 0x35d653d8d749bbb 0xb0a6efc6091532 0x167c6644de185a6 0x1e403b86789bc7))))) (q (q (q (q (w 0x379e31b866a9bcb 0x37a62e885e30c11 0xb026f5c7e50f35 0x157c62e4ded916e) (w 0x2f865f085ca9bdf 0x171a6f8c2930b8d 0x2b9a6f9c2ad056a 0x177e304860b0bbe)) (q (w 0x177c245c48b1999 0x22245e2836a8bbf 0xf6c46f86cf01fe 0x31ac5cd8bdc95cf) (w 0x2e6e1318bed06ca 0x36f25e2c34d0cd1 0x329a5f6c3230c72 0x1b745154ca798d6))) (q (q (w 0x239608b88e4999b 0x24a468184331655 0x371c2198a929657 0x196a6fac9291a06) (w 0x2bec31e85a90866 0x14c42e68a6a9bef 0x13b42c888f50bf6 0x19726fcc9291a06)) (q (w 0x37ee1ca859f0a12 0x71412680ff06d5 0x18ec2d88ad29bfb 0x38061bb83d89bff) (w 0x6da701c3770ef5 0xb644cf4cd999b2 0x22c645882c0933f 0x1b3c4338b490f31)))) (q (q (q (w 0x381e44a85589c0b 0xdac145824d0579 0x7140b580ff0786 0x382634286a50386) (w 0xdb2567c29b159d 0x34003800b045e 0x13cc4164e0b9a5a 0xf62707c5551c1b)) (q (w 0x1b3c52d85550342 0x1b1448086a311ce 0x434c81769c23 0x1a6645b82c48003) (w 0xac41e148b7838a 0x5dc34d86e69c27 0x2cba06ac0d5093e 0x93415d8177859e))) (q (q (w 0x26da24fc2d300e6 0xa74597469b8a8e 0x13b45de4e158d36 0x4445198a5a977b) (w 0x237e03a88de9467 0x34fa70bc03f02c9 0x18844684d3f853a 0xff42d3865c9c33)) (q (w 0x387612686aa9c37 0xb4270fc2ed04ad 0xb6446f4e218132 0x388e279875291bf) (w 0x1d1a022c4370089 0x38543584c7598ea 0x1ac60ef8b4914b6 0x38561f182ad0785)))))) (q (q (q (q (q (w 0xd6224fc49f1691 0x151c70746bf8d7e 0x1314219850c9c4b 0xb32713c65b0cb2) (w 0x1d72714c28f05ce 0x1d825c2c989170a 0x1d5a4e4c9891392 0x38ae26787e5020e)) (q (w 0xb3a619c2971865 0x113a716c2ed04aa 0xe6c32d444f8016 0x3c466c4e2f8c7a) (w 0x19b419a82b10012 0x38c0b24e319b8e 0x24a431d83351272 0x38bc01f83a31412))) (q (q (w 0x38ce6c88e2f0e52 0x59271ac5a707f9 0x170a71bc03f0746 0x155252cca591662) (w 0x239c4dcc64d1372 0x2cc636886d510fe 0xdf41bd83d1046d 0x38e616d88b507b6)) (q (w 0x1b5c704836f12cd 0x174442c4e0985b2 0x1a9424f83dc9c77 0x382a24fc66f0dae) (w 0x38f61b38391070e 0x19b431585310e4d 0x38c41e04e3f8cd2 0x2e5c29f818915fa)))) (q (q (q (w 0x246c6e34e318442 0x117e2b6845e9c83 0x17642eb8aed1c65 0x14b2721c2150ada) (w 0x257c576891b087e 0x2b5c719850902ba 0x29c419a819501d6 0x38c410a8e43197e)) (q (w 0x180414180c482bb 0x38dc32e89170046 0x3f457683a3007e 0x2bf4335844f0c76) (w 0x24bc28c819508c2 0x15b426783bf0782 0x854230c5d71a52 0x18060ae85471c62))) (q (q (w 0x245e33685190781 0x36f63188dbd14d5 0x19bc2d283010c0d 0x21364268c388c0f) (w 0x19bc695844f0b89 0x57430089169873 0xa2c498855682bb 0x180633683c30a62)) (q (w 0x181a0aec54902b9 0x372471746079b8a 0x16e42964dc595fa 0xf0433683ef1b93) (w 0xfbe29f81890cd6 0x18ac36d4e31972e 0x309c32684970c32 0x127c18786ef0e56))))) (q (q (q (q (w 0x13cc708835b06b2 0x20b43c0811106ee 0x1a8224fc7990fc6 0x152424f46db8f1e) (w 0x20844048e3103be 0x37220aec54702ba 0x19ac6e3866d134e 0x1e3e5cb853f0312)) (q (w 0x17641fe85a70d19 0x197432d863b0bae 0x14b2708c95f1c5e 0x1ca412d822f032e) (w 0x12c42f08455063e 0x2bb41b3836b1236 0x38440a885090a0e 0x25844af84cf08be))) (q (q (w 0x17444144455872a 0x38464d3852c8a0f 0x34b4090829517b9 0x197402085a702ca) (w 0xe544af8aed07fa 0x14ec26583c301fa 0x19b433489170a32 0x133c1ca89610f1e)) (q (w 0x8bc1b244cb997e 0x38de003800b1c67 0x1eda22ac4550995 0x115411044cb9b4a) (w 0x5741ca89610f1e 0x11562a48547099e 0x1ca41968e131899 0x312709c8fb0782)))) (q (q (q (w 0x123c11980371a02 0xad4459864307ea 0x349469482b70bc2 0x19ac4b082450562) (w 0x351411c42b78cda 0xd9c1b5831f0e52 0x178409087bc8bc3 0x258428c8197056e)) (q (w 0xa843de42b791f6 0xf0418f8e1313aa 0xade4b082b70786 0x115471882210a8e) (w 0x2bc22f0c15d0a92 0x384c7058e438a32 0xe44722c38711f6 0x57422a85e1029e))) (q (q (w 0x57611f8e12829f 0xb0a22ac61d0b95 0x1a14352896706aa 0x20ba1aac2d90dae) (w 0x1a1c36745e18a8a 0x391e2a2881e8d0f 0x177417d8dbb1a49 0x1a1c1ee4dbb8cde)) (q (w 0x35ae3378d6a8d0f 0x392629a85330dc1 0x53c723c5471c8d 0x392e2988556829f) (w 0x278a71ecd2d1c79 0x15d24f1c6a10762 0xb022bac55b0b22 0x1d1c16c88df0762))))))) (q (q (q (q (q (q (w 0x4445a486a10d6a 0x1fc2726c1bb136e 0x14fc72686611b8e 0x6ec11087f90fe3) (w 0x1e52727cdd503be 0x371c3d34e518a92 0x1524110853f0cc2 0x2cbc2a38e4f1ca2)) (q (w 0x21bc2bb4e4f829e 0x19642ba88268aef 0x18c46ec88d106de 0x1c24367882b07b2) (w 0x28a434f88670cc2 0x15d60888781079a 0xb6c3d28cbd1985 0x1e62437c66f05a6))) (q (q (w 0x15d63fc87e30aea 0x83c10a8b2f03be 0x53c6ea85471c9e 0x1fe472687e2997b) (w 0x267a726cdd503be 0x26dc3d4873b1c0a 0x1e4a4cfc1df0a92 0x151c726899f0a92)) (q (w 0x32f40a78dd5165e 0x375424f8820933f 0x267c10a820f0a8e 0x20224cfc1df197a) (w 0x267e4cf8cbd8a8e 0x38160a785470ff1 0xf3c1e882710705 0x1b541ed83dd0586)))) (q (q (q (w 0x257c6fa43838d6e 0x19846e3882a9beb 0x151c0dd82210a7e 0x176c5374e4d9c0a) (w 0x37e42848aed1052 0x258c330882b1252 0x1e041e683db0da6 0x29ba369c39512be)) (q (w 0x20ac49485d10a12 0xb6c4af88290cc2 0x393410a86d38da6 0xe5459781df0a8e) (w 0x2d9a6fcce05133e 0x24a468184ed0b22 0x39344d487a49c9b 0x21bc3d3853f0c62))) (q (q (w 0x15240ef82210e76 0x38146fc83950cc2 0x1e623d3cb2f133e 0x37e42a387a7041e) (w 0xee46df47a79b1e 0x21be1ed88730d9e 0x1b9c724841f01a5 0x22542aa40d38cf6)) (q (w 0x19f41b58e4901fe 0xf441b7837d049a 0xf6c1ee82c3079e 0x278c1d981c2883f) (w 0x21bc0dd89b70dcf 0x267e0dd89b703be 0x18ac2c884730dbd 0x14fc4d48c791bd2))))) (q (q (q (q (w 0xb643ed875309e6 0x77c110899f05a6 0x151c3fc81bb1baa 0x1f6e0a78b2f0f4e) (w 0x34a4cfc3cd0f01 0x223c299810b0cc2 0x1e042798a8f1452 0x20b440d87bb1046)) (q (w 0x239c437807900ee 0x1b3c36a88670dd2 0x377a069c99f07b6 0x20a4330882b0ba2) (w 0x21be169866f104a 0x19224cfcde91051 0x21ba2b2c5670aca 0x1f6c10a80d305b6))) (q (q (w 0x375459781df0ff2 0x20842a387a7029e 0x15243cc414f8a8e 0x53e0a785678a8e) (w 0x12362e8848d1ae9 0x2f5a0a7c14f1979 0x17442e38de91532 0x15140a747a78cde)) (q (w 0x1f6e2cc865c829f 0x1d416c81f315cd 0x1a8435a88b090df 0x26dc0f987e31692) (w 0x2b9e3a382d90376 0x38c41ca89610f1d 0x151c40f818915ce 0x13bc2aa4ae7965e)))) (q (q (q (w 0x11dc23d8e4907e2 0xdcc056867d046e 0x254437f83cf07a2 0xb64088835511be) (w 0x1d1c3c087e31692 0x206c3dd8823136e 0x151c0f981bb103e 0xd2056cae7165e)) (q (w 0x2a4344847b04ea 0x5bc08786750156 0x714343816d033e 0x21bc34786a30386) (w 0x1b3c20f40358706 0x1de435088670d6a 0x13cc447847b1c92 0xe5401a40a99c4a))) (q (q (w 0x207c1a981410c8a 0xb6441187bb1036 0x20b201ac1f3165e 0x382437f80350152) (w 0x26dc3a3878105b2 0x207c40d87bb1046 0x6ec57380ad0a8e 0x113a01ac1f3165e)) (q (w 0x360a054c3bf1a52 0x7cc45a80ab920a 0x43e1cd8d2a815b 0x1ad41ae8973057d) (w 0x67e34f86a10cfe 0xf441ed830b0d9d 0x5ac0b68de5046e 0xdc41b9819f14b6)))))) (q (q (q (q (q (w 0xb6c08881f3015a 0x7cc05583dc815b 0x14fc6e5878e8157 0xcd4230416d8312) (w 0x14640ca8dc70cda 0x67e4128dc50376 0x27ec2968005134d 0x19642c6891b087e)) (q (w 0x2d842d0850915da 0x93412888271bb2 0x1a343038829015a 0x1eec40d866f15ae) (w 0x371440f87e31046 0x5b43c0819f104a 0x151c40f814f006a 0x67c56b40ad965e))) (q (q (w 0x53c0b680ad1b32 0x2b601a8547103e 0x37146dd86070d19 0x67c4584275904a) (w 0x1ad413a882905b6 0x5b40568b490d42 0x151c3f1881f03e6 0x2b60a78b2f006a)) (q (w 0x207c0568e31093d 0x2b60f981bb0a8e 0x6d20b6cd2d14ad 0x132449c419f80d2) (w 0x484543816702be 0x34b41e0430b806e 0xf04195878e86ab 0x39121e7c1891c62)))) (q (q (q (w 0x4844ea830b072a 0x65c0ca87bc8617 0x55418280c0883f 0x196c71e8a571b5e) (w 0xf1c02880570482 0x15e122831f092a 0x556196845f1b79 0x123c32c84411c21)) (q (w 0x3046a882831236 0x3fc6ac43058186 0x1a8c4ce81c50ac2 0x7cc33780730706) (w 0x208c3dd882506a6 0x2c2c59a8ada8707 0xe0c182806315da 0x1a3416d803f02aa))) (q (q (w 0x15c13a8c8d1052 0x1e0441281410c8a 0xc2c4b087bd083e 0x2cbc01a80ad079e) (w 0x2b415b8547029e 0x1a3202bc547006a 0xe541c8838702ba 0xf3c185841f00ae)) (q (w 0x53c01a80ad0a8e 0x1c0068d7a806b 0x18e1a4872880af 0x196a056c5cd0c01) (w 0x33b457680410c7e 0x5542a1866a82ab 0x4fa0aac39b0c7a 0x1042d38167000e))))) (q (q (q (q (w 0x197432d863b07fa 0x19843d9415d95da 0x198441542758e06 0x60c291833311b6) (w 0x1ac0ae42b78ff2 0x36640d981b501e2 0x1fc40aa82b7033e 0x151c3fc88250a7e)) (q (w 0x7cc59781bb029e 0x295a0aec0351baa 0x257c6fd85a70e52 0x3d40af42b7872a) (w 0x295c1b18166860b 0x18ec1fe8dfb086e 0x257c576865d0cb6 0x150c588430b872a))) (q (q (w 0x37d41858cd28707 0xe54122823f0706 0x196c15b8b388617 0x257c5768e2f0cba) (w 0x9f466942b7872a 0x336a1e7c65d1252 0x1c117444181ea 0x24a41e78cd30016)) (q (w 0x1ca471b43cf92be 0xcdc13e8d0288bf 0x6c40a6836706d6 0x117c4ea823900ce) (w 0x150c1ca895f079e 0xdac13d815e879f 0xf3c0788117001a 0x118607a81b2879f)))) (q (q (q (w 0xdac003801f0609 0x38ca00fc12113aa 0x61c0c184778466 0x125613d836a88f7) (w 0xf3e1ca895f079d 0x11ec1e781550881 0x257c18582b7003e 0x53c0ae853f072a)) (q (w 0x6ec2ba401f806a 0x3754597854703e6 0x2d7a0a7c01f006a 0x1b4c3fc41558a76) (w 0x7c0a783950a8e 0x7e01a81f3165e 0x3020a7cb3107b9 0x126c6f2415d80c2))) (q (q (w 0x235c4f1847508f2 0xecc0f98a0f0382 0xf345fd866c856f 0xf3e0f986e68617) (w 0x379408582b70a0d 0xf3c41187bb1036 0xc2c0a7837d046e 0x13cc0f983cb0792)) (q (w 0x209a0a7c8230f76 0xffc2c882b7910a 0x12dc26886491122 0x13cc23c85370966) (w 0xc2e22588231036 0x223c1858aa71051 0x20ac374887f11ce 0x198436786d10daa)))))))) (q (q (q (q (q (q (q (w 0x14fc0a783db11ea 0x2cbc069819b09e6 0x12344cf40d383e6 0x20a43a386611056) (w 0xb6416d82d3104a 0x151c3fc882d01a6 0x2cbc01a8dd5003e 0x604478401f8a8a)) (q (w 0x7c6c74035830a 0x34e4bd835c803f 0x159a0a7c66f1b51 0x81c39c401f803e) (w 0x45c37e42d983fe 0xe6c31a865a8617 0xddc279864e8793 0x13142668160879f))) (q (q (w 0x46c04181d28883 0x2c6a246c71108f7 0x31e46f485d10862 0x127e701878a8937) (w 0x13be3f183771059 0x2c003800d0e31 0x14de29f866c8a0f 0x2c003800d0e21)) (q (w 0x18060ff87808aeb 0x1f2224ac49502cd 0x2cd470d46078cde 0x7e00f8cbc8c7f) (w 0x1962324c30f06b9 0x19241df467d8c6a 0x1a1e24b852c8c93 0x196224cc4990ce5)))) (q (q (q (w 0x19bc55b468f8c3a 0x1b9e0f3877e8da7 0x1eda381c6610fe9 0x8441f24779830a) (w 0x1fc6156844e8f1f 0xf0a437c1e70ef9 0x14c428c855517aa 0x223e0f38780910b)) (q (w 0x2012458c1710385 0x237e40088031a6a 0xe741cb87d91a55 0x7c439c490587ca) (w 0x2a448b496183ce 0x70c3cc40a991f6 0x1e924b9c6ff0d4a 0x3422f497b9aaa))) (q (q (w 0x18e45f6866a88bf 0x9041228306933f 0x27ee725866c93c7 0x2f0439d4ab791ce) (w 0x9dc1b54ae792c2 0x2c6e1c6878e9623 0x24162e889050da5 0x7a598ce0d0ab1)) (q (w 0x79c5144b3987ca 0xc1348a1896bf 0x171c2b082a3137e 0x34ac28b891b0c72) (w 0xbfc17c866d0cd2 0x1b4c2b4866f07c6 0x7a134c01f0ba2 0x17f44144a1987c6))))) (q (q (q (q (w 0x14c43368bc18b9a 0x219c4b186f50aae 0x86c63a81df0d42 0x33a43ef4bd585a6) (w 0x1e645ea8b490386 0x86c4db821703be 0x7c7238b2f0422 0x208459c82691432)) (q (w 0x37a454c8ca884d3 0xf7c2b48d2b0f4e 0x174448286d30436 0x9a41cb839d0cde) (w 0x86c1f34905803e 0x25ca59cc01f1433 0x1bdc43f88df185a 0x20844db8c750aae))) (q (q (w 0x14c431589c50abe 0x1764369866d0cd2 0xf9c0ef82170d1a 0x2cbc1cb839d06de) (w 0x7c13483a1120a 0x1a3246fcb390a92 0x145c47949c585ee 0xf7c4e283071be6)) (q (w 0xe741cb890511be 0x9a600f866f04d2 0x1ca42e585250781 0x1f6467f8d2b089e) (w 0x86c1818bad175e 0xa5c3d348df8cde 0x1e9e46f83e31062 0x23ec61c8349122d)))) (q (q (q (w 0xbfc17c85d10cd2 0x1e9e00f82690f4e 0xc1c56b85251be5 0x19bc1f283e30436) (w 0x237e3d38269003e 0x20c4482ce4315ad 0x237e134801f11be 0x7c46f839d0f1d)) (q (w 0xa2c2e689c08f1f 0xa2c49885589383 0x340c57b8b0309da 0xf8c16983e503be) (w 0x27f444289bc9263 0x1ea439d879b09e6 0x1ac2442c5450f4a 0x27163f7883317aa))) (q (q (w 0x146429284550cd5 0x19bc1e18b03077e 0x17f40b580ac88ab 0x24c444289c50386) (w 0x31d42a283e503be 0x222438986b70d46 0x26dc22a828b0582 0x9041f182d3165e)) (q (w 0x1e3c61583e30506 0x9a43d388df073a 0x2dfc35040ad803e 0x1e7441786b108aa) (w 0xb4c2a280ad0fce 0x30ac4db83e507c6 0x237c120839d0f1e 0x2b600f8b2f04d2)))))) (q (q (q (q (q (w 0x1ada134c1e30f05 0x93415e84730d06 0x15841b2828b137e 0x363c31c83490b8e) (w 0x34ac29885171236 0x1b4c33686690ad2 0x77c597866f0ba2 0xf8c17c82d307ca)) (q (w 0xe341f2821b136e 0x2cbc00f80ad0a92 0xad455a8df2857b 0x86c15e830708ab) (w 0xe3433783e507c6 0xf0215ec01f015a 0x34b2341ca87083e 0x112411c46b191f6))) (q (q (w 0x1ea42798b668da7 0x25ec3d2873b0f36 0xa2c5e085c68f1f 0x1a844b186b50582) (w 0x2b9c63a8799038a 0x1b4c41089b70cde 0x9dc1b580ff022e 0x28941f182d305fe)) (q (w 0x30ac4ea838d165e 0x7c05682bd1636 0x5441b5401f8a8e 0xaf6713866a815b) (w 0x7b43b0479b8c7a 0x8143ab47a783e6 0xbdc6b3482f83e6 0x22160f881ed0e6e)))) (q (q (q (w 0x9742d08d0319a5 0xbdc3cd845e91bf 0x2b741f2821d05fa 0x7b40f387548f37) (w 0x1d5c0fc87769263 0xc0c10e49319262 0x2ea24dfc3e507c6 0x23ec22f49c58dea)) (q (w 0x15d642585749637 0x347459cc5d11c7d 0x16442c982b696ff 0x20ac50385330a22) (w 0x19841ff887f0dea 0x1a7c433847908ea 0x30bc5af88d70806 0x208c40d8781105a))) (q (q (w 0x215a15bc1050ff2 0xadc40184038cc2 0x35043414b5f8eca 0x2d7c6e1468387c6) (w 0x2c6c124899f0d06 0xf8c10e82f705fa 0x7c58989bf07ca 0x25cc2ac46838572)) (q (w 0x1a0c672879a9637 0x20a2341c2b9003e 0x7c3b282b7856e 0x17746b5479b8572) (w 0x2dfc12382f916bf 0x2bc4696479b8f36 0x23ec70980a90a32 0x7c589836f0f36))))) (q (q (q (q (w 0xe141c7838b0572 0x20b2341c81f0d06 0x1a0a3cdc76509f6 0x33143ca46838a8a) (w 0x24c4341879896ff 0x1a32341c2b9003e 0x2ec25d4c53f15e2 0xbe44cd4bad8432)) (q (w 0x19bc1c18bad0bba 0x266e27d88048707 0x1a0c1c2838b1751 0x2f560d2866c9783) (w 0x1a143528dfd0585 0xad463a89fa97db 0x1e6c2aa43838706 0x194c5fdcaa913f7))) (q (q (w 0xe0c15c801f060e 0xf8c1f282190dfe 0x19b45e588748707 0x155c27685310cba) (w 0xbfc1418c750ab2 0x2fb437f871d0706 0xf8c10c82d3136e 0xae400f8bc107ca)) (q (w 0xe2c44243838d06 0x77c1f283e7070a 0xe0e15c801f0706 0x27f2341c59316cd) (w 0xe0c3cc4875937a 0x26f61c48b708707 0xe0e2a383831011 0xefa5e0c2f71b0d)))) (q (q (q (w 0x2fb66968bcb889e 0xf941f181cf1621 0x1d2c02b4b118716 0x1d541018738985b) (w 0x7e42834c799af2 0x15241c14ca99ace 0x33162c988128707 0x2c4a4cdc99b0ebd)) (q (w 0x30bc5094ce58a8a 0x80c3ab4ce98eca 0x7b439b4ced83e2 0x1e02676cced0e76) (w 0x1e12694c76503f2 0x32a66548d6703f2 0x1d1c414888b104d 0x3ea6aac765105a))) (q (q (w 0x35ae0d781b5099a 0x381a6bacc090e51 0x24fa6bcc9b718ea 0x389c6e34d7b8e52) (w 0x19843fc4daf8c62 0x36bc6dec82b1b77 0x32bc1c784cf0282 0xf4c1c18ab09b7f)) (q (w 0x35e45a682b69b8b 0x41427a81ed14e6 0x372e1e983831b7e 0xe145398ba9056d) (w 0x36fc27a81ed1b96 0x8725d4c3d30706 0xf8c17b82b50a6e 0x291c5d44dbf87ca))))))) (q (q (q (q (q (q (w 0x349a5d4c3d30706 0x174468a4d27848a 0x349c2b08dcb8bc6 0x16f450a4ddf8e7a) (w 0xf040b587cf092e 0x7b419686711166 0xe144df4de989ea 0xefc1e0844f0312)) (q (w 0x23ec3298d271a5a 0x1a7c3098bb6937f 0xf040b58a130f9e 0x23ec679882d1a5a) (w 0x2ede6a08a568c27 0x20a4309838f15ba 0x7b415c8ab1104e 0x37a441588fb09ea))) (q (q (w 0x7b46bc83d30706 0x37a44df810509ea 0x5045d483d30706 0x16d42934613995e) (w 0x125c71386670c46 0x30bc15b87cf0c62 0x13d426781ed0282 0x7b45398d79169a)) (q (w 0x184c1c5810509ea 0xe0c52383d30706 0x32bc6de42b787a6 0x2dda15bc2b70f9f) (w 0x14fc66783c10fa2 0xf9417e821d0312 0xe2c15b8de907c6 0xf4c1c184cf0c26)))) (q (q (q (w 0xb45f342b78282 0x27ea309c36b09d6 0x5ac29881c11126 0x160c31448938a4e) (w 0x15ec34744f989f2 0x158c2be885c8af7 0xd8c26e858a8afb 0x15ec5a7857d0ca2)) (q (w 0x14ba26ec4a909f2 0x30bc0e044f99126 0x14c44b985568af7 0x15f6297852702d6) (w 0x105c4338bbd10b9 0x5ac29884e30382 0x1b4c4e5852709f2 0x184c07f81330256))) (q (q (w 0x16a2271c4a91562 0xe3c54486590a02 0x16a61ef8db88b17 0x184c13e8a9d0cb1) (w 0x162a328c36706d6 0x248a2c5cab114e6 0x301a347cae104ce 0xb63978ae1005a)) (q (w 0x224e27684e709d2 0x2d724b9cd4107c5 0x25ce4b98365125a 0x1bfc3428de107c5) (w 0x27ee4db8c750ab2 0x2a26394800713cd 0x29ca570c4a90c25 0x34ba5aec3d30706))))) (q (q (q (q (w 0xcda5bbc00b000e 0xe2c5284ba9936a 0x13741b549bf937e 0x1376681857f1b5e) (w 0x13e4294805d17b9 0x160455085128aff 0x160627384eb0852 0x371c254857f14ad)) (q (w 0x14c409980ff09c6 0x15ec43386f50aaa 0xae440f8d79169a 0x291c07f83d30706) (w 0x13e2271c3d30706 0x207c2548be90b76 0x291c07f81ed0282 0x504271838f06c2))) (q (q (w 0x19c45ae82b703da 0x138e6e283d30706 0x36fc5708d5b0f7d 0xc8c1b583d30706) (w 0x2834401457f86ce 0xadc0a0857e8f7f 0x144a2bfc4e31b8a 0x144e27384eb0852)) (q (w 0xf4c1c18a470afd 0x283648d8af08aff 0x139c2758a890852 0xf4c1c184a912a6) (w 0xe2c1c284e30572 0xadc6e2857f103e 0x138e1e98383148e 0x15fe27689290f35)))) (q (q (q (w 0x291c2bf838f0f35 0x50427183d30706 0x162c1a4833689c7 0x13642b1457f94ae) (w 0x1b4c669852704fa 0x1554298857f0482 0x2d342bd88670dea 0x3fc099812b1af2)) (q (w 0x13661e983830572 0x1944309872f0afd 0xf4c1c182b909b2 0x15402780c489b3) (w 0x9dc11786d30a56 0x2ea41b28a5704f6 0x15542ac853108e6 0x2d342bd88670dea))) (q (q (w 0x3fc099812b1af2 0x15fe1e983830572 0x17ec3fc86611a31 0x173437c87bf12c6) (w 0x14c433482d30aaa 0x2a7419b8ba919f2 0x15fc1b386130e5e 0x136415c83d30706)) (q (w 0x15fe6b8884c89b3 0xe141c7838b1896 0xcda26ccdc309b2 0x9f44ac8a57000a) (w 0x158c32d863d19a6 0x1946330885a8b17 0xe3c2c5484d9336 0x136427684fb109a)))))) (q (q (q (q (q (w 0xadc0f681410572 0x13666e284e316ba 0x138e1e98383148d 0x13064d884c10c85) (w 0x8c226cc4e309b1 0x113c397838b1a86 0x31b42de8aa5142a 0xcb41e0805b11f6)) (q (w 0x19c415c8dc51166 0x16e26c83d30706 0xdac6a0824d13f5 0x9b44b9458b86ce) (w 0x4cc09582fd1a82 0x162c07f881f1af2 0x23ec15c838f15ba 0x35e417e8bb684db))) (q (q (w 0xae41f1858b01fe 0xe2c5f6458b91f6 0x23ec679858b070a 0x2b5a136cdc504da) (w 0x34b410e8af1034a 0x158c1418a571a82 0x23ec1c78add1482 0xdac13b8d2c909b)) (q (w 0x25ce47d83e306ce 0x1e6a4fdc38b1511 0x371413684ed109a 0xadc0f681410572) (w 0x138c02d84d916ba 0xe0c523879880b7 0xf9202dc05b07a6 0x3845c4426d83be)))) (q (q (q (w 0x350c1e083bf06ce 0x305c02b42b7865a 0x15e0f889610e96 0x285a26cc2b5060d) (w 0x164c4d044e3822e 0xb4c43287368e97 0x149a426c3e3169a 0x9dc52f85b1153a)) (q (w 0x14fc183866b0cda 0xe0c15c86711b7e 0x2d341f18b5d07a6 0x14fc57849619516) (w 0xe141c58d671343 0x258602d8a8b12c2 0xf4c1c18a470ec9 0x2b45774a1780b6))) (q (q (w 0xe344948b2b1a0a 0x29460928ae0815b 0x340c056859f1c81 0x291c41640ad871a) (w 0xe346048a73015a 0x295e1e98383142e 0x2c6a52fc21b07c9 0x30bc52f8c75136e)) (q (w 0x2d7450b838d12c2 0x2a26279881e92c3 0xe0c5238a5712c2 0xe34528496187a6) (w 0xf4c1c18a4712c2 0x2d9a4b0cdc5142e 0x9b44b04a5185ba 0x291c6de8a17071a))))) (q (q (q (q (w 0x20124b0c3d30706 0x8c42e54a178ca2 0x233646682c094af 0x113a283c7850a0d) (w 0x2ca42c18aa3125a 0x19c41968ad91166 0xf0a2c1c3e311f6 0x1364156866d034a)) (q (w 0xf8c2c189bf060e 0x162a4dfc3e5043a 0xe0c2b184ed148e 0x25841f281df07a6) (w 0x12c06880008b17 0x21340e181c504a6 0x1c7434286a50586 0x1dbc2c587750e96))) (q (q (w 0xa0c17f87711b8a 0x1cdc0cd8075137e 0xae43ac8763043a 0xeb402d83d30706) (w 0xf940ef83e305a6 0x14c452a425392c2 0x26dc156866d0786 0x2cfc18384d918ea)) (q (w 0xf4c1c182b90e7a 0x25841f281df07c6 0x23ec605816c8b17 0x213628f8b0682db) (w 0x1364156866d0786 0x162c0b68307137f 0xf4c1c182b90b06 0x15f22c1c96107c6)))) (q (q (q (w 0xf0c63a89b71a8e 0x31342d985b1148e 0x25cc1b281510ac6 0x9041f281df0ce2) (w 0x9dc56c8283047e 0xbfc1e9838304a6 0x94e4b083e30b06 0x94c10d8caf0ec9)) (q (w 0x359a129c05b07ca 0xe341c7838b1a96 0x258402d8253070a 0x15f61c68a5e84a7) (w 0xf8c39e82ff02d9 0x278c4df8c4882db 0x158c0a889728b07 0x25ca2c5c38d07ca))) (q (q (w 0x1ea42c9878f024a 0x160c11f82830b16 0x5b43d28dc50f46 0x15f41f18a2515ce) (w 0x94c3ab838d056e 0xe0c15c805b12c2 0x1f45ff405b87a6 0x94e0968a1e82db)) (q (w 0x12a40c889530911 0x144c53a8b98856f 0x248a2bec4a91492 0x103602a809f081a) (w 0x160e002895914c5 0x76a3c7c18d16d9 0x254e09885831822 0x2922048c09103b9)))))))))) (q (q (q (q (q (q (w 0xae46c949618a8a 0x292608f8bfc937f 0x2e2a52ac11d1ac9 0xd4c7154a5f8bd6) (w 0x29d60c28c8c94c7 0x21e24ccc5471331 0x17d471048798bda 0x1a6e0dd869a8beb)) (q (w 0x36aa545c6531a4d 0x15240b64a9d8416 0x2a86071887682db 0x3582551c5ed1a3d) (w 0x17cc5cd4aa58bde 0x2b663378ca695af 0x256a442c8850f4d 0x7bc4a8495b99fe))) (q (q (w 0x237e1c988de92a3 0x177a115c22b0621 0x147c1e14311848e 0x254e2a689528bbf) (w 0x238a288c5650a21 0x238e10885658a9a 0x266256ec20d0e35 0x17bc69f49998bda)) (q (w 0x237e12088de95c3 0x8c2188c2fb0621 0xf1a577c12d024e 0x16cc3384b1b8466) (w 0xf0c1e0831f189a 0x16c0c983d30706 0x269c4c58c189653 0xcac13b82830cb2)))) (q (q (q (w 0xf0c1e08e15089e 0x278c0c983e311f6 0xae41f18b290ca6 0x16c10983d30706) (w 0x2ca6158844e9317 0xe141c78c4d1642 0x23ec02d898b0716 0x2d763948bca9317)) (q (w 0x29041c583851a96 0x262e47d898b07ca 0x20143a182dd0d05 0x214a5c4c8031002) (w 0x1d4442b885b0e96 0x216e37c866112c6 0x216c2ac4b8b8aaa 0x14c4295844318ea))) (q (q (w 0x377c5588b891716 0x216e1e983830572 0x36f25c4c9e319f1 0x262c1e98383148e) (w 0x258c3a588269317 0x1d1c41485590df2 0x291c5398c75105a 0x84c0ef8b131562)) (q (w 0x16c1e983830422 0x1d2c1c78dae8e97 0x1d2e4c5805b0422 0x28ea51fca3f1625) (w 0xe141f24a3b85fa 0x21fc326882c9717 0x14c431585510dee 0xf9c1838af11676))))) (q (q (q (q (w 0x31d41f2836f0716 0x1d2c5398a3f148e 0x154615c83d30706 0x15445e08a3b0d19) (w 0xf4c1c1805b148e 0x2caa2a8c74b1716 0x257c1f480ad09ba 0x1d2c2a8838f0ca6)) (q (w 0xf4c1c1898b0ce2 0x352c4fd8972815b 0x2b54602455191f6 0x77c2bf885b0716) (w 0x4c41098b890aa2 0x2ac467982b900b6 0x224c05683d30706 0xf4c1c18ab10aa2))) (q (q (w 0x16c09882131712 0x2f9a2a8c2b9015a 0x19c42a884a90afa 0xf4c1c18a471562) (w 0x16c10880ad0262 0x15461e9838314e6 0x4c44b981931c29 0x13ac23286708afb)) (q (w 0x39c07588c51916 0x15f419b80050012 0x2e24098838f06ce 0x341219bc2130ca6) (w 0xdac19b867109ba 0x8442a8838f0ca6 0x4c41e983830572 0x290a19bc05b015a)))) (q (q (q (w 0xf941f382b5190a 0x13765c58c4d17f2 0x254c608838b1a1d 0x322a8c13103b6) (w 0x28ec1c6851307f6 0x103468780e91782 0x13742a88ae30d1e 0x75c0ed80551716)) (q (w 0x3404491440d8262 0x75c0ed80551a1e 0x12a454644dd8262 0x76c02a89230aa3) (w 0x160a2bec13103ae 0x19c42be84ad0b02 0xe341c58131081a 0x13741c78a7309ba))) (q (q (w 0xe0c02d80ad066e 0x1ff202dc3d30572 0x291c41040ad8cc2 0xffc09e433780b6) (w 0x1d443308742881b 0x15f6330875e89bb 0x41451445818ee6 0x1a3e54e88f08b07)) (q (w 0x31723a5c0ad1081 0x1c005800d045e 0x32c438a88908ea3 0x1dce19582328e2b) (w 0x1fee3fd84f30ff9 0x2b9c3a482690f39 0x21060f0878284d3 0x216e27d847d0e6d)))))) (q (q (w 0xcde66a8337165d 0x2002449cce90f31 0x1a0c39d48c58cc2 0x200a341c7a90f3a) (w 0x13cc41f49538cc2 0x20124c5c8591066 0x20d43fd49fb8cc2 0x1fee3a58a1709e6)) (w 0x144241ac2eb07d1 0xa3b90fe 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,14966702233),(22,599232500034174211926862971030),(26,842259452384034912),(34,1049431081818857606),(43,477896845173195353846318374943),(45,106115153797167),(47,133605092581515),(49,1103507265045233832),(70,932325396946477102),(72,8191286701271417012363),(84,1004405533321871528),(85,240186664156269352916145717279),(86,12483190880),(105,16624574905800796888285198),(106,34457485285851971472023562),(121,64383048328715367900954771),(135,9187500967539139477657),(138,716156463526002742),(156,7896075758342134489233),(157,963870386017198219),(158,13960339654),(167,69823805015486530030190735),(170,1974477),(174,53198639728292136364368008),(182,87971601719435),(187,1071953479478657070),(207,8117346603139205382289),(212,121508115734677),(244,79167052046361),(274,80273610948643),(277,2028404386284037923462673126735878),(279,91819019944070),(280,94018043199622),(281,98416089710726),(282,124804368777350),(283,14905419600110310195234),(284,92918531571846),(285,95117554827398),(286,99515601338502),(293,23757471843),(295,2089335797133173826439968242941962),(297,8191178615430451437703),(299,8781442908838773792903),(308,86871888756769),(309,1035927981531660455),(310,12953518113),(311,1035927981128999046),(314,1089973374204067974),(328,4929100957977402469016370397888576),(332,127004197142558),(337,837765199746654346),(338,16616688737389691836617105506075492358),(340,824254950418882710),(343,13960339598),(347,1094492917622554763),(350,1121530461996646552),(364,702640713217089569),(386,55617266144289887205113992),(388,1080969475564880016),(389,55314186107630342338822174),(392,9187564047073665196177),(394,6383294111765882896523),(395,11437499272096421175318),(397,11289920813158069854226),(398,11289920815357093109778),(409,837769598330101906),(410,1089971177462849682),(411,14899749047),(426,8412557571358731862170),(431,71937986182620551457398954),(449,1004403328727646255),(484,1121529912375025817),(487,113643491624268673533354039),(501,1468229558448218118),(503,136351992602781),(504,14942313105852063088706),(513,133057014005819),(515,936862535504150670),(518,13960339527),(527,113262248288390),(530,102816082665619),(541,13893214362),(542,8523422700980447428758),(544,8154420235271450837128),(551,1026919682631098536),(553,1026942225639629000),(554,130856850432173),(555,111611974123661),(559,8412544060560386654376),(560,8117382631936224346265),(564,70124486651089690659840030),(565,1085495067438227601),(567,8781618567368733237383),(571,828762946549137542),(573,5903674260600472608903),(575,247617025176164643819313709072),(577,941366135332012048),(580,1094500068206264470),(581,1085492868750647441),(582,4868174493749455839422537333293168),(585,131955422773392),(586,65288783485260751829147798),(588,156546505898354161178027518096747805097990),(589,16175104176),(591,9150404801458388541468),(607,1089992620221554834),(608,74962440810696296556298390),(613,864793942591324224),(620,8855504605810728960144),(622,133053390389264),(625,828762948898070675),(631,1117005969499889721),(636,41210571084261486363591210269086572566),(638,1121521666105204940),(643,810742502202245148),(645,136354006221005),(647,136354006220952),(648,7626485626920758319577906935300162),(649,74961592138866218084008086),(667,1933469),(680,1094496769671291015),(686,968389382498336903),(688,16242229475),(689,1121523865061171383),(690,968361891486441614),(691,1826846),(697,13208413754460270772294),(698,1080962878159519856),(699,31435871654537908059422734),(700,13208332681418425950255),(701,708163969013848120569928867862),(702,102264782872600),(703,1089973376486047912),(704,133053390454808),(705,86441406101644783734988825),(709,75264192429558412059443353),(715,117657945710681),(717,8892402627248079315142),(724,58337496888945382551404692),(725,74962293209714411527602344),(726,1117024664621220008),(743,32946918275615548856664098),(745,132506319446221),(751,121509659500714),(752,14966063190),(762,932341341542989959),(768,927827291655381025),(771,124259780747437),(776,931039112868091513011654033446),(777,569519521387309359251695526038),(779,93696068076206599713513494),(790,13872496542212319518776),(791,1675403390463148084),(799,616566683599825468032627966121),(801,1117027414004367540),(803,1020099166546597742856454406176),(804,11437823592292419944470),(805,8539496118570289373311757392994342),(808,136355683172411),(809,16712081601),(817,26844479546),(825,2028448957264014187361744988487686),(826,14499438098204019736582),(827,14499591230488700059682),(828,14942159955973048975366),(829,15089733908562725388294),(830,1121529913448792245),(831,3449143),(832,34155991687204313848217632),(833,5030428814283527379512238442545182),(834,3547439),(835,120959836307539),(838,113261778665640),(839,67101249760372774411485280),(841,3449113),(842,3514649),(843,3547417),(844,1292558934397468686),(845,1004381884895191055),(846,3023151),(849,3514655),(850,3547423),(851,2028404384168011861222355525255174),(852,26576044090),(853,102816082608270),(854,3187015),(855,8191075032089131950227),(856,842273747646120104),(858,3481903),(860,106114617548960),(862,3055923),(863,1589801458478759958),(864,2548015),(867,3547447),(869,2629947),(870,80273610948675),(873,111611772813446),(875,3547457),(876,3252579),(877,1292595222710714416),(878,16175087821),(879,36574286156395326617550880),(880,15052993570294320398402),(881,3285347),(882,134702725243050),(883,7084252339176946802719),(884,3383639),(885,3449175),(886,3514711),(888,62871706699349633019265160),(889,80273610948709),(893,3023201),(894,711649014735487006),(896,1035908187906162790),(897,105565599457344),(899,3383655),(900,3449191),(901,1400676665629884454),(903,11142297321521979711530),(904,1080944184179867760),(906,36574286196933771584536624),(907,1802357),(908,702641815480746012),(909,87971601817742),(911,222109201236019),(912,1999005),(913,1116972981198831736),(915,36574286124867380446691360),(916,1026919683100868776),(918,11806208973589243494429),(919,1035943925054292115),(920,4464634531228745654297),(921,1950089428668399638),(922,3088727),(926,16175128798),(927,864786795631353905),(933,16241868896),(936,4827785482884358016825210912997544),(941,684627416971264024),(947,963853886832238615),(953,842273747645841542),(956,58035339130936131205513280),(967,999899733328912531),(968,136349643120727),(973,1117005967486885977),(975,932325396946477086),(979,864774697848676383),(981,783706608773414958),(983,819735405792378934),(985,837749804301860922),(987,864771402066083904),(988,299615645461891771489036132384),(990,113259496685702),(991,1080982122230399088),(993,869293694867210286),(994,4888650045273050160963861810184224),(995,125903880405126),(996,130857051840685),(998,1094475876803010707),(999,1982650),(1000,14899912858),(1001,6715398548333900587023),(1004,132504104575136),(1005,1121528813870317752),(1010,963870386016215063),(1016,1026919682966642856),(1021,1117025762857664601),(1047,711652310518341665),(1048,869297544836251801),(1050,869295894897696928),(1056,702614320642777113),(1062,1090000867028189339),(1069,45944494352646820818788433),(1070,133605160050886),(1071,783705507583754289),(1072,125359158403281),(1073,8781650092016033931406),(1074,11142049619144025038865),(1075,3383583),(1076,2629919),(1077,1445673074652561430),(1078,26599578080260235488075790),(1079,6862891410292029530143),(1080,1117019159009239136),(1081,19647258394225192691040270),(1082,66495089479862808555552785),(1083,102816283811987),(1084,999912930488230030),(1085,1292568830941724704),(1086,12550815771),(1087,3449209),(1088,8781492448984833540251),(1089,36574286156377732283760672),(1090,54408192786748712834834463),(1091,1026940026482163865),(1092,3383599),(1093,36574175471427282584936465),(1094,36574286124865180886564896),(1095,927827291655118879),(1096,13872496542763753201752),(1097,708163969013848120577982390304),(1098,1589788262728384526),(1099,3088695),(1100,9187577559523492823249),(1101,36574286196931022469922886),(1102,8855473062466563088465),(1103,8855148803293056737310),(1104,1035941176207073319),(1105,14765670607),(1106,100617260548153),(1107,74962367014717751138255046),(1108,1094496770007425226),(1109,1026937277300465809),(1110,1094475876802936979),(1111,36574286124867380446887992),(1112,10551803340134145040398),(1113,133603213631658),(1114,11806425149669892284448),(1115,14206428078128464511811598),(1116,8855139778499468304443),(1117,770202401591640094),(1118,12987016787981636935697),(1119,68916963040788673358667911),(1120,105563720646689),(1121,1094477525801844870),(1122,126456320385126),(1123,11437526296992653131814),(1124,999917328803635350),(1125,132502896615563),(1126,14508844018487257410519054),(1127,10551974489564368805902),(1128,136905506963638),(1129,16375980203),(1130,16175136976),(1131,29319698112917294823981078),(1132,1121523864993988761),(1133,136905506832562),(1134,132507124908234),(1135,1121523313292009641),(1136,8191196629828960985235),(1137,968380033428299918),(1138,64684283546847403920375894),(1139,3514721),(1140,2892097),(1141,29319845686888028321480733),(1142,1292586425543950368),(1143,86322065752122),(1144,80273610948704),(1145,120959232483488),(1146,29319845722916825407553568),(1147,1445681871819423758),(1148,133056342835259),(1149,229),(1150,87420771762222),(1151,7822338331537795268742),(1152,3383607),(1153,36574286084320138514333728),(1154,14966808749),(1155,19647073926779507122053142),(1156,1544765462205054998),(1157,1292563883072208918),(1158,1876188),(1159,2810143),(1160,26599578080260235488083990),(1161,2547999),(1162,1292563332980850710),(1163,129757338886322),(1164,1040432131183337622),(1165,15302631624),(1166,1117010367546597430),(1167,12654903332112488210463),(1168,1116998272918749241),(1169,824241204979908742),(1170,8191286716664982528139),(1171,1044962120432017583),(1172,136905506881720),(1173,12550750347),(1174,869297544769192109),(1175,12550815883),(1176,711654513232846881),(1177,999901932284985486),(1178,999917878961684627),(1179,864778549428609088),(1180,116560246309013),(1181,129755929600175),(1182,132504104665263),(1183,136905506963634),(1184,133606502359210),(1185,19647258394225192422604814),(1186,118208238706835),(1187,9150301218122102784120),(1188,136905507012824),(1189,1040432130981970062),(1190,8486340029205837258813),(1191,13208413754460270542886),(1192,2398328957001978265617),(1193,131953878524016),(1194,8781492448984833335435),(1195,14508844000472858901004302),(1196,1035923583082487942),(1197,74962293218737005958398120),(1198,8486340030308973068315),(1199,16711983288),(1200,133605160050823),(1201,3481969),(1202,9150454355355390812312),(1203,11806208971939372072977),(1204,6899807449979200667792),(1205,8191070527389791625366),(1206,8191322730068637335705),(1207,8191327264458348740758),(1208,1116998273120780461),(1209,7121285486749557293206),(1210,71939277589826895831220359),(1211,65289669010057027776749704),(1212,102816753819802),(1213,8855148803289835233310),(1214,1693488165703065656),(1215,13872496542762679066649),(1216,55616823422433217888854151),(1217,589328980125787104889837568134),(1218,87421577379936),(1219,36573843362457421347078166),(1220,1116976274834137143),(1221,1117024663345430617),(1222,1085492868750647503),(1223,13872496542762075086873),(1224,932333094467453063),(1225,7852630109),(1226,130857051578507),(1227,9150310227517561577527),(1228,13893157006),(1229,9150422813660022513722),(1230,130857051480203),(1231,133605629550773),(1232,1417373),(1233,13872496541113814548536),(1234,16175087786),(1235,1103514963975757970),(1236,16376537308),(1237,7084261359569871495198),(1238,1026942774925672648),(1239,999917328333758611),(1240,1117027414004408500),(1241,19647258430258388293386262),(1242,14765433011),(1243,927828394320977935),(1244,113652014096591921078534176),(1245,1071952929991499918),(1246,136903694672053),(1247,1080969473349263407),(1248,71635164107590728847581198),(1249,102816283967647),(1250,1855604549021794336),(1251,1080943079768596527),(1252,1116998270905163831),(1253,133605092835482),(1254,1040449725315760270),(1255,999917328870465671),(1256,1026942225639637192),(1257,74962293209726508034818248),(1258,100616656593031),(1259,16624574910307145563291670),(1260,13872496542762007986201),(1261,31435871654542306642878486),(1262,75264635363109006095352008),(1263,96218408665227),(1264,122059885076619),(1265,1080963428250927248),(1266,69519986937908557633470598),(1267,8486326530506415587462),(1268,151046518514938761147261861910),(1269,7121280982050149761170),(1270,9150454355355659141272),(1271,8191075032088930558091),(1272,36573216146123571549315086),(1273,1094477526070509718),(1274,1094477526070542490),(1275,132506453745868),(1276,1121530462131003561),(1277,136351925076083),(1278,34156139337730741036646417),(1279,1094496769738989718),(1280,14899847322),(1281,1094498969164882074),(1282,134156727574675),(1283,12986944727638752886809),(1284,136905573990569),(1285,999917328870744214),(1286,15302459565),(1287,26599578134303431016529942),(1288,122059885224090),(1289,10551929440923711389721),(1290,1094498968359362743),(1291,136355683713144),(1292,106114684493969),(1293,134156727935186),(1294,16926990841650492131688462),(1295,8191075032088662122631),(1296,12550815903),(1297,9187564047074940551344),(1298,106115221397657),(1299,29319698112917294823981070),(1300,10551803340134145040406),(1301,1121526064889823432),(1302,4827763193918320661489088323436598),(1303,15973761229),(1304,130857051701387),(1305,26296202859679909463449626),(1306,26599578134303431016497166),(1307,26599578080272879938953242),(1308,1094477526070411403),(1309,8539194059085083488655533243170882),(1310,1035925232752582790),(1312,136902151168160),(1314,55616491349509745386070151),(1315,1818831),(1316,968361341193633816),(1317,8781650092566125297799),(1318,15906660574),(1319,1049444827861950624),(1320,34155991763778151293124625),(1321,70428415494743934782554318),(1322,824246153117777944),(1323,8781668103662005731462),(1324,8781677124059829756104),(1325,10551929453568162258970),(1326,29319845722928921511723030),(1327,133606166577322),(1328,9187550532427432263849),(1329,711652309847171095),(1330,1121529913046130869),(1331,71939646596776410226475208),(1332,1121530463808970968),(1333,136905507045596),(1334,9187577558973266985127),(1335,1121529913717588168),(1336,16712098028),(1337,1974494),(1338,102815948316811),(1339,599230082293228958457462407307),(1340,11437373169657520209951),(1341,16309387477),(1342,36573843362462369485094944),(1343,999914580024598730),(1344,1121528814205984976),(1345,36574286084320138514137113),(1346,96718234826095207838384153),(1347,101167352135815),(1348,963883578075914329),(1349,133057081778349),(1350,999917328870269063),(1351,29319845722916825340444701),(1352,972895731106177177),(1353,125359158263965),(1354,70427898814747242860322966),(1355,1085498367919333575),(1356,1085498367919333552),(1357,8412683683694915084441),(1358,999886538987937931),(1359,819754099772031030),(1360,12550594707),(1361,8486502190685306863755),(1362,8375664084311025746090),(1363,1974492),(1364,1974365),(1365,1445708812874612768),(1366,1094492920508293259),(1367,8966117537701804040345),(1368,1892574),(1369,122060555894923),(1370,15839518923),(1371,1932173989024235552),(1372,12618099930801560543254),(1373,1071983720075436198),(1374,16309387445),(1375,8191327264457543041159),(1376,1085489570417098953),(1377,29319845686869884500394006),(1378,819741997224173593),(1379,1974487),(1380,1950157048700657686),(1381,133605092442251),(1382,133605830910133),(1383,102816082534539),(1384,12550643851),(1385,8929224051753341321418),(1387,1040432681274704047),(1388,8228076619823022727334),(1389,534854176828936409132123234440),(1390,106113543676046),(1391,71939646596776408078729384),(1392,842269348726972551),(1394,12550619275),(1395,711654512695975969),(1396,1121523315976560841),(1397,73450766964290802591318220),(1398,1121521666105114777),(1399,824252750724522122),(1400,1802413),(1401,1892567),(1402,125359091253448),(1403,1121523865061171353),(1404,1094496770006950035),(1405,136904768413877),(1406,16711909557),(1407,205),(1408,1949911),(1409,1089973926376145066),(1410,8929300622291043270836),(1411,133056746307754),(1412,1121523865061089449),(1413,1121523315305275561),(1414,1121523865061040297),(1415,136905372663977),(1416,1004408832058007711),(1417,136353804386393),(1418,1998957),(1419,10551785325185745502233),(1420,1121529913180627159),(1421,6899847980176219652230),(1422,133603213631642),(1423,1121529911972421813),(1424,12550750367),(1425,53199119357155448965939336),(1426,87971601793166),(1427,16376537261),(1428,1067478468093370536),(1429,9187573055373639614641),(1430,14564368591),(1431,1425454),(1432,106394622638942782703140896),(1433,8781668103664690380938),(1434,1121528264047395029),(1435,824246153117778006),(1436,8891875632415135694880),(1438,16443416783),(1439,15503966415),(1440,8191178615430451503246),(1441,34156139337732942207516704),(1442,8412715207792929251482),(1443,16175055055),(1444,10551929453568162258958),(1445,12987593322951579729952),(1446,106115221397649),(1447,134156727894231),(1448,869297543158374545),(1449,133603213631627),(1450,8966117537701804040339),(1451,1661881594719895584),(1452,12987052816778589241376),(1453,15973671119),(1454,1026923531458674856),(1455,1085492869488574637),(1456,1121523315305160857),(1457,1892559),(1458,1949903),(1459,34155991763778151360233489),(1460,13577348635934461657136),(1461,1094477524124123270),(1462,8191178615430451511443),(1463,1094493471136932041),(1464,136903694680245),(1465,16926990841650492131713038),(1466,16309256373),(1467,1026919682631073959),(1468,8191327264457341853834),(1469,8191322730068435910791),(1470,6715331001493094449206),(1471,133053390503966),(1472,1094496769134510227),(1473,819690869933482013),(1474,1116992773347090489),(1475,102816284008602),(1477,106115154485408),(1478,8781519470032237764750),(1479,819684821210210321),(1480,819740897712545809),(1481,999914579554689183),(1482,869291496448450713),(1483,12550750365),(1486,12550791322),(1487,133606166700245),(1488,87421443268750),(1489,8412692690893095698486),(1490,122060556288147),(1491,8781695141208057569449),(1493,133603213615274),(1494,106114483200145),(1495,106115020095641),(1496,106114483224721),(1497,133603213394067),(1498,990879889489027212),(1500,1040428282691272873),(1501,12550750355),(1503,869296444452053046),(1504,106114483216529),(1505,1026942774925656218),(1506,15839207605),(1507,72846562281873423809978566),(1508,1103514961828012178),(1510,4827785482278861670450123736801302),(1511,999901932352168093),(1512,106115221545133),(1513,1950085030084952078),(1514,129753177890971),(1515,941365585442832528),(1516,133606300901577),(1517,7932816107058786025568),(1518,98416425255046),(1519,8412715211641354518682),(1520,8781677124059494170763),(1521,8966135548799832473746),(1522,69521425950599287017750671),(1523,69521425950599287017750662),(1524,133605831139506),(1525,8966135551548611543186),(1527,8191322753710955905175),(1528,8781438389294415822982),(1529,8006751720834031911056),(1530,71939609680754869359984774),(1531,14831845404),(1532,968376734960574611),(1533,106394622796628697407037472),(1536,8523422700980582056135),(1537,130857052004522),(1540,15369437304),(1541,132504104665261),(1542,1049460773398061206),(1543,1445686270402904102),(1545,1071983720074961031),(1546,13557293213),(1547,106115020071065),(1549,1035927976296177703),(1550,8966144562597365088410),(1551,9187564047074940698790),(1552,999886538786652175),(1553,9187564047075276095689),(1554,1121528814205788361),(1555,12617969311018801094687),(1556,16376389843),(1557,106114214731921),(1558,810742502202146832),(1559,927843788424183835),(1560,160949132097932079029763121166),(1561,132506319282349),(1562,26296202859679909463449614),(1563,927847083938291759),(1564,8707890146113576337576),(1565,893021),(1566,837768498281513018),(1567,8191142586633432539271),(1568,87971601784979),(1569,71939498793112749145948328),(1570,102815747006603),(1571,1071959527463968938),(1572,810742502202261534),(1574,136355684122804),(1575,864790096045736000),(1576,824256600088977543),(1577,7084337941660231131200),(1578,1085464278965002406),(1579,64987511270063823201181838),(1580,7084391984856363483200),(1581,122059348205715),(1582,71939609680763667063554182),(1583,1094505566838505638),(1584,1094505566905884838),(1585,1071958427885191337),(1586,999886538719502471),(1587,1860043827621675046),(1588,65289410570967669760229511),(1589,1071953480082833547),(1590,133603213631661),(1591,15168037037),(1592,127558852591782),(1593,102816753819818),(1594,1080977169931051089),(1595,716157561896435770),(1596,702645114417979425),(1597,589328978760583911203012952223),(1598,8191322730618527391891),(1599,601708380518645410685210747014),(1600,788217355763310608),(1601,968374537145409671),(1603,968383331963191431),(1604,8929066406522781909138),(1607,102814673133707),(1608,869297544567840928),(1609,435806883542358030672054009992),(1610,55617118610871343442477204),(1611,8781483441785578791054),(1612,1071980969685639343),(1613,8781690636508918890702),(1614,1121502421899878560),(1615,837756402579759239),(1616,36574175493945280184918033),(1617,549710667370013839713662861458),(1618,8781690634856295686279),(1620,54408008319310178454085665),(1621,132506319184045),(1622,122060555919499),(1623,207),(1624,13577348635934797389872),(1625,111225640025577860217970735),(1626,65289410570967669760229521),(1627,65289410719586457463455889),(1628,1121528814205984944),(1629,132506990485680),(1630,14966849600),(1631,16712040629),(1632,1121528814004633821),(1633,1121528809910419486),(1634,8486367031562886520896),(1635,136902151110825),(1636,16376430792),(1637,1999089),(1638,9187564045975227744456),(1640,133606166700233),(1642,1818799),(1643,9150449805020680085568),(1644,586850075887736166076705276042),(1645,8117342099539577962640),(1646,8892199937224012447774),(1647,9187347845151808798750),(1648,1071984816164249742),(1649,102816485163155),(1650,136354408366169),(1651,842269347921715334),(1653,7121262966551994310710),(1654,711652313672720417),(1655,121508249124892),(1656,119311374590104),(1657,16644980909),(1658,122056126210131),(1659,1071982069532541070),(1660,106115154485424),(1661,828762948898119827),(1662,1949855),(1664,101167351849095),(1665,136905507012792),(1667,8191178615430451536019),(1668,75264635363083714307678358),(1669,7084252339176946802713),(1670,74962256325246109491724454),(1672,8191075032089131860107),(1673,8191178615430451511449),(1674,8781713152855103619244),(1675,106115221414045),(1677,4827778040735130712100415426609286),(1678,1116991675178483832),(1680,6715326496793754263686),(1681,8892402627797902033067),(1682,16175038637),(1683,136355684163757),(1684,927827295346630689),(1685,124806650757288),(1686,8412557571359201657000),(1688,1121530462130864233),(1689,106115221545129),(1690,13872496542763753201720),(1691,12550799535),(1692,115462614106266),(1693,123615100178952994481725446),(1694,999920077112828061),(1696,68915893003520062491336849),(1697,1094477526137757831),(1698,68915671629080378624761991),(1700,68916963067816319242567830),(1702,299616552525231908976138125329),(1703,136904030462136),(1704,136903225057464),(1705,124258371362986),(1706,614090803521155593102628233272),(1707,1040432681274720431),(1708,69823878640316744065187990),(1710,968375087236694151),(1711,4464580488031405129753),(1713,1121521114201645228),(1715,810742502202212376),(1716,8523413698176957669511),(1717,54407565547911714012545164),(1718,828762948898177171),(1719,995384038939361424),(1720,837768498281513075),(1721,75264635327079107953885337),(1722,6789212565475876470904),(1723,98967590600800),(1725,75264598415575460902961320),(1726,1035926881885814886),(1727,9150620988537844391975),(1728,133605092892873),(1729,11437373169657520111647),(1730,3367548648892260790728930442054176270729756678),(1731,106114684543121),(1732,8191075032088930541703),(1733,11806425149670160719904),(1734,11806208974138932191257),(1735,1826912),(1736,16711983320),(1738,8855301948225745174700),(1739,106114617442449),(1740,1121509569329463449),(1741,1099011913835569335),(1742,12550791325),(1743,1040432681274515591),(1744,614090803816416128956676489358),(1745,125358420123848),(1746,1532043),(1747,1071953480082636939),(1748,71939609680763667063554191),(1750,1071978771065200775),(1752,16175055023),(1753,1121529912375124149),(1754,1085473625216540847),(1755,132506654736553),(1757,13825949811),(1758,16242032826),(1760,15237276345301798739990),(1763,16712098012),(1764,1067474072060125338),(1765,1085491767493902508),(1766,14765465781),(1767,16712097965),(1768,6288294709540321106910483858055195),(1769,136902151151776),(1770,1753174),(1771,9187582063122516156623),(1772,136905507004598),(1773,87421510402190),(1774,1085497268072161446),(1777,1121530463272100068),(1778,122406174417886809864421391),(1779,16309256405),(1781,7896026205551489368087),(1782,1292559484488859662),(1783,73451025232216983602512006),(1784,1071986467243679917),(1785,130855441146029),(1787,75264487744095128357609640),(1791,616568195199871395230107009238),(1792,11806461178467179749408),(1797,68915671624575129729958038),(1798,1117005963795832919),(1799,106394622638942783038742560),(1802,869297544769151130),(1803,65288783422201560281809041),(1804,1121529912039489715),(1806,102816082411559),(1807,1071952929924194439),(1809,9150233632238566301712),(1811,9187577548526832779416),(1812,8781492448434943303822),(1814,8781474434036165386382),(1815,136903694655641),(1816,16644530333),(1818,9187528012779088347305),(1820,67132504457827065467285634022837059613),(1821,136355347628144),(1827,1826902),(1828,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568373,get4 s2568373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34b41b282c7077d 0x12a422484f8947f 0x290e03f8da689f3 0x4ac31384c70a25) (w 0x131e2568b55065e 0x1ee2289c12b1269 0x1c443ad893586fe 0x1d6a56ac7010f6e)) (q (w 0x1e5a571c7b706fe 0x87a59dc7a7105e 0x2e2606380c500c2 0x1d125ccc27b12b1) (w 0x33143274b9b8406 0x1bdc36b887f116a 0x32025d4c5590dfe 0x27ca5dbcc53040e))) (q (q (w 0x2db24f2c32d13ca 0x4ac4f349f38416 0x83c4704bbd8656 0x2f2e0408aa291c3) (w 0xf1a5f6ca9d0e21 0x29da14dc29b032e 0x121c2034bfd8892 0x34e429584df1236)) (q (w 0xf02243c081088a 0x132e265832b032a 0xd5226fc3911c2d 0x8ca14ac3c3052a) (w 0xd561e0832b15a2 0x79c3bf81810ef1 0x132a3bccc590f2e 0xdfc39b44cb866e)))) (q (q (q (w 0x2b462c987b914a2 0x1dbc44e837f1751 0xdfc4a8489d95a2 0x2b443b7874d0f46) (w 0x2ffe43381c495a3 0xdfc3b684870ec9 0x121c4134c058f72 0x211e5688c05108e)) (q (w 0x2b9456a832b0781 0x2b52568cb2f066e 0xcdc5688197032a 0x1d45ff4ad1965e) (w 0xb6c42d87370c8e 0x1db4243485b89f6 0x216e3ab885b0f36 0x3fc27d8b130262))) (q (q (w 0x323c0ee4ad5832e 0x101421d83fc97ff 0x1db4250879b0877 0x2c4c27484e709f6) (w 0x1d6c56a819709da 0x2b4427d8b13177a 0x1d52568c4cb165e 0x7fc1028b3b179e)) (q (w 0x132c19b8ad103be 0x2b560048bfc95a3 0xcac1184bfd9472 0x2b94602c3c30782) (w 0xfc2608c197180f 0x224471c8555096e 0x11e443f86cf0dea 0x235c34f886708ea))))) (q (q (q (q (w 0x3fc49143f18382 0x1b3437e871907e2 0x62438086f3044a 0x5ac60881950326) (w 0x89659784cb180e 0x28e453b8445103d 0x88225bc009024a 0x12561c8849509be)) (q (w 0xa542b68449160d 0x139c2508939092a 0xa841e38b9715aa 0xcdc25b89e517fe) (w 0x89427984ed15a2 0x12de09288e4892b 0x248a24ac4951809 0x12540cb84b7032a))) (q (q (w 0x896568822509e6 0x2b4468983550eed 0x8940f981ff03be 0x6143bb43558996) (w 0x4741854495831e 0x62c0be87188617 0x1ddc0c086fc8317 0x7cc1aa84950316)) (q (w 0x896265822503fe 0xd560cb81950e21 0x2022112c225180e 0x29443a2807d1546) (w 0x4c459788130b26 0x2a3c2988ab2892b 0xdfc3af87550997 0x1e1a26fc2db0f72)))) (q (q (q (w 0x2a7426f88010996 0x2c4c24a82db113a 0x89459783370262 0x1d142438808892b) (w 0x1d842c984fb14a2 0x216a243c8111026 0x121c42380ff09f6 0x2cbc19b8495026e)) (q (w 0x1e62243c0ff0012 0x1ce224ac6831796 0x14ac298853f151e 0x132e3a18747088a) (w 0x14ac24b853114b9 0x13cc22484df8a5e 0x3fc24381251baa 0x1b365ab85fe890f))) (q (q (w 0x20422385ed08d9 0x12245e5880888db 0x29443a28661102e 0x198440b46f39022) (w 0x13cc6ea8489108f 0x204c3fa85930de6 0x2a3c3c046f39022 0x112429585310a7e)) (q (w 0x11cc265846d0ff2 0x164c16d8a510d9a 0x13a4254802c8997 0x13cc6ea802d89ce) (w 0x132e59784cb09da 0x14c429f894d11e9 0x14ac222882690b7 0x23e244ec2db10b6)))))) (q (q (q (q (q (w 0x13cc6ea84e70952 0x132c400889d09da 0x2cbc19b84870de6 0x27bc39b4487844a) (w 0x2e6c3b044cb9a26 0x77c68989ef0de7 0x239629f8ab2913b 0x22743cb81e70efe)) (q (w 0x132c4728776913b 0x7fc10381f3040a 0xcdc24381df113a 0x19845c08816890f) (w 0xcdc3db87f51012 0x248a265c487044a 0x13cc6ea8b3716aa 0x1f3426e489d89da))) (q (q (w 0x83c3b247cd801e 0x75c0ee87cd0116 0x29441b7837f14aa 0x2a423e6c5930f72) (w 0x2cdc49185810956 0x13cc27d889d1baa 0x57a3e6c7cd09da 0x160244ec0f1042a)) (q (w 0x239657187651702 0x12dc3de844309bd 0xda247cc0ff022e 0x2cca4a6c233045e) (w 0x158451cc4430bda 0x31a456c8ad14bb 0x9f451e843902ae 0x106c076804112b2)))) (q (q (q (w 0xcbc2578c1d06d2 0x19844158a010912 0x2843fc88250e8e 0x239447c894d115a) (w 0x1b341b7837f08e6 0x164c16d87b914a2 0x15fa076cb2f0f9a 0x8ec11e84b70912)) (q (w 0x144c3ad87c70472 0x13b427984fb1baa 0x3752076c33701da 0x216c27684f316aa) (w 0x198442984af0a52 0x89407688010e02 0x2cbc26582db090e 0x1bf418581d681db))) (q (q (w 0x14fc57c430b8eb6 0x2db43bb8b6d16fe 0x7fc0f982050616 0x121c26580ed03be) (w 0x11b440440ed844a 0x4041c0430b88e6 0x19dc0e18de50d92 0xb5c16a86a5046e)) (q (w 0x1b3446b86ff0682 0xc2c2ac86df1752 0x203c4038a510e8a 0xc2e40985930f6a) (w 0x13ec6ea8aaf0ec1 0x1e5c18584ed09e6 0xd4c33088170322 0xc2e3fa816b165e))))) (q (q (q (q (w 0x13b427984e71ba9 0xffc09e88088683 0x18ac36f889b08e6 0x205c31486270ab6) (w 0x38407483410cc2 0x1fd418587b701ce 0x1d82185c8130b26 0x76c3bf811d03f2)) (q (w 0xda602a81df02f6 0x1e5c0f381870efd 0x1e5a1b4c30b06d2 0x6340c183818dce) (w 0xc2e18583690f6e 0x1d8c3ab83f10ea9 0x1ee41bf876b0eb2 0x219c4e2852686d3))) (q (q (w 0x125450781c1092e 0x3fc1b481251baa 0xabc3a3436985b6 0x28f45cc80c487e3) (w 0x11cc1b483f106d6 0x1ee452886cd06de 0x17416d816b0b26 0x1540c38191009e)) (q (w 0xcdc59782250616 0x2a8c413404f81da 0x198429388530952 0xb6c027880110b6) (w 0x894185805500ba 0x13e0768337165e 0x13e42548b6f1359 0x4943b687570b02)))) (q (q (q (w 0x13ec6ea802d01fe 0x64402784ed09e6 0xb611280ed00ba 0x14fc50784971145) (w 0x1ef40cc86fd096e 0x3fc0708a550eb6 0x6344a6404f82d6 0x18ac206889a86d3)) (q (w 0x297431486270ab6 0x14cc51d86d087e3 0x19841e68a8f07b6 0xfc43fc881b0f02) (w 0x164c0cc80e701d2 0x6640c1894c8333 0x11d423c804f06d2 0x1b341b7837f08e6))) (q (q (w 0x13e16d85930f72 0x216c07488a3104d 0x2cbc16d804f0e02 0x38425b875a809f) (w 0x3a425482748333 0x13ec6ea81990682 0xc2c016804f09e6 0xb619b822501da)) (q (w 0x13e0bd811d0ea9 0x76a0ccc1870eed 0x13e0cc8055009e 0x6660bf818d0e31) (w 0x66437e81830eed 0x7fc0f98205009e 0x3b4185802d03be 0x20a2016c225066e))))))) (q (q (q (q (q (q (w 0x1e2454789c71796 0x14ac4c585310a7e 0x198442b84491396 0x200c19b8815165e) (w 0x26b2027c02d044a 0xabc5518d810f7e 0x200c33088571096 0x13c02e80551052)) (q (w 0x19c2027c225005a 0x12bc314852f0b76 0x200c3308857065e 0x16d433640ed8e22) (w 0xf3445289028333 0x60c31387890c56 0x3a41a0866110ae 0x1c4407680e701c2))) (q (q (w 0x200c19b8815009e 0x2fb2027c02d044a 0x1e243a787a51a0e 0x77c0ff820703e6) (w 0xcdc0168815009e 0x13e14f8a30805b 0x335401640ed8bde 0xa7419583c6805b)) (q (w 0x9d66578be6844b 0xe040ff81f30eed 0x20240f987988617 0xda629f85288683) (w 0xe0640981f30f45 0x6041f8c1f30df9 0x1eda206c30b0ef2 0x14fc3c543f187e2)))) (q (q (q (w 0x1cfc23e88ea8837 0x2a8c5e580930ea6 0x17bc521446d9032 0x1e2c236882c890f) (w 0x112429585310a7e 0x260a236cbfd100a 0x301224ac4430bda 0xb442c833708da)) (q (w 0x132e221882c896f 0x12dc50b84af0a5e 0xb442c846d0e46 0x2b2c50b446d866e) (w 0x8945de44b795ca 0x144c2448a168a27 0x11b425b87230256 0x1c8a236c02d109e))) (q (q (w 0x11b40168195032e 0x144e551882c896f 0xabc07f812509f1 0x149c1f98d811a92) (w 0x1ea428984a9135a 0x213c02e80550322 0x1cc24a882c80bb 0xf6c36788670386)) (q (w 0x33543ee412585b6 0x49619b8819024a 0x2f9c443853b1145 0xf340928b55098e) (w 0x3a40c187a90f16 0x174391894701c2 0x5ac25b8805142e 0x206442c884f08da))))) (q (q (q (q (w 0x1c8a02ec337005a 0x1d4c3d48d07153a 0x7fc10381f30f16 0xb440c805d03be) (w 0xa7458d402d866e 0x29cc016405d844a 0x39c0748628824b 0x81c1028736844b)) (q (w 0x11b60f98c4e879b 0x1de40c781ff0315 0xc2c0c2840c8317 0x12560ff8718881b) (w 0x1d1225bc8470fe9 0xb6616c877f03fa 0x122224cc49d0931 0x2f7c09e449d8256))) (q (q (w 0x10442b044c78886 0x110c2f689991666 0x6240db44118006 0x2460c8809089f3) (w 0x29da289c5a71611 0xeaa293c009032e 0x8cc23b836d023a 0xeae11e8239045e)) (q (w 0x15ae2b5856d0c09 0x23da20bc42b082d 0x149a2bfc8b505b6 0xdbc6984445888a) (w 0x19de5318dea8a4f 0x287a364c2f9089d 0x13dc3b246df825e 0x1cfe08d89908dcf)))) (q (q (q (w 0x1c23acc1911565 0x30c06382b38566 0x1dae600885c8ec7 0x5840b3834b01f9) (w 0x1de64e487e08edb 0x1efe013802309d1 0x7be0f781e50e71 0x33b43b481e90f39)) (q (w 0xd061a0882083d3 0x208440482070e8d 0x1d840f087968e73 0x7ac3aa41e18efe) (w 0x1f361cc8d168f8f 0x2f323eec12f17b9 0x40c435480186f2 0x8043a448179b1a))) (q (q (w 0x23c2100c3cd0ed2 0x169458443cd840a 0x212e6c889dc908f 0x20d23e3c1e50f8d) (w 0x102c45f4835873a 0x1e0c0f2879c909f 0x702429c30b101a 0x4640b048579216)) (q (w 0x174465d485b81e2 0x229666a8b2e9137 0xf5a456c133157d 0x1bcc40643d785b6) (w 0x365c0f446f38402 0x370439948bf83be 0x180630088088e67 0xf7245cc8b91029)))))) (q (q (q (q (q (w 0xbf464e48e5970a 0x1d5c0fb877691d7 0x18320f0c1e10f8e 0x1d022d5c5ab149e) (w 0x1ca2306c74d04a2 0x2daa3e3c327051e 0x1f1c1e048f7959e 0x15344b647c78786)) (q (w 0x8345e748f982fa 0x240e54e875a841b 0x230c0c08231077d 0x2a1247bcacf11ee) (w 0x1f8c3b282051556 0x242e41088091052 0x192a4a3c2d3188d 0x9443f7464b86ee))) (q (q (w 0x7ec39d494d90a2 0x251c1ee47778eee 0x18063008820928f 0x25663c481ff107d) (w 0x25b642181f30f51 0x260e3f381f30f25 0x1b224c5cd551041 0xbac39446c985fe)) (q (w 0xa741df8c47064e 0x9fc595499191f6 0x271e6958d7a938b 0x1dda4eec8691b15) (w 0x4ac11841ef83de 0xd9a3bbc36d1906 0x287e7058d2d18e6 0x287c12a8c6306d5)))) (q (q (q (w 0x8c1684a1f8cde 0x28c619583630466 0x19de3f286770f25 0x34a3f2c3231ae9) (w 0x243c26b4a3b84a2 0x1f8c61a879889af 0x94137490f903e 0x290e31d8a68947b)) (q (w 0xa52527c34d0749 0x2a4c0dc4a55832e 0x298e6f681c494bb 0x2409b4a7780ea) (w 0x32c3394a8f8006 0x9c415244b98972 0xb04068804b0032 0x1a140e281c30586))) (q (q (w 0x288a00cc33f0d4a 0x2a0415a804b8bca 0xa962ea8cb884e3 0x1b5c1ee801907b5) (w 0x50c06581c08033 0x3d40d740cb8202 0x58443080c88203 0x6cc105806e867f)) (q (w 0x1c5c446406f836e 0xd1c0ab80fa8ce7 0x1440db81b50992 0x61400483c30782) (w 0x55e320866680a3 0xc7631786bd0639 0x1552264c21103ad 0x19fc6c1462f89f6))))) (q (q (q (q (w 0x10a409e46418d3e 0x7c3384429885e 0x1c5e16e88648d7b 0x2b5222ac66f08a9) (w 0x1fc71448658a92 0x17d404982329447 0xe0e1c1880c9523 0x28ca551c38706cd)) (q (w 0x330c3d44aab82e2 0x2c0038d1a955f 0x2afe6398b029567 0x1de232cc4330cb1) (w 0x294c32b4779970a 0x2b2e64b8c4294a7 0x1b52568c5d11999 0xba43eb8967156e))) (q (q (w 0x11cc3a388210e72 0x177413883111972 0x179452188090d1a 0xdbc534863d161e) (w 0x2ba447f43118fb6 0x3400580070bb6 0x26341388a811a56 0x2c3c2b7863d0622)) (q (w 0x2692138ca691486 0x16942b58d2b089e 0x2692188c5e711aa 0xc441568a710ac2) (w 0xc462f385d10c12 0x33222d2c5190ce1 0x23542d183110c7a 0x28aa188c5e70ad6)))) (q (q (q (w 0x9c4188456b984a 0x23562b78dd68623 0x235424088990ad5 0x121448d4481921a) (w 0x2d1a240c48111f6 0x120418844858a9e 0x195c66086668623 0x1a342ee88250903)) (q (w 0x1fe22b5c847137a 0x158441586611866 0x26f4346856b0c62 0x2094568456b908e) (w 0x9c4188856a908f 0xafc55b86b68ad7 0x1ce414e87d71142 0x11cc24587f91042))) (q (q (w 0x226c611866105a6 0x211c415828b07ea 0x174441288d1134a 0x18c424048478bc6) (w 0x20942e888470ac2 0x9c613883110ad6 0x234c335851b0b91 0xe24142868d0bb2)) (q (w 0x2524318862311a2 0x81441043119252 0xafc44486cf07ba 0xa743eb88a105b6) (w 0x1d9433087f90516 0x32fc1b78d991606 0x197441586610ff2 0x202434685a71612)))))))) (q (q (q (q (q (q (q (w 0x28ac65f82711052 0x12061888aff104a 0xa5c57885df0b91 0x20ac33087f90902) (w 0x31cc34644818622 0x199448d89f90cb6 0xff22b5c5d9104a 0x18ec5e4868d0a26)) (q (w 0x2eec2b5866b15fa 0x176457f8825077e 0x40c0f589068a27 0x198428987f88ad7) (w 0x144e24083111056 0x159c00f856b0ec9 0x2c243f188a10ce2 0x18ec59483fd0b4e))) (q (q (w 0x1f5c412866b15fa 0xf7429385fa908f 0x2ca2293c6cf0e26 0xafc45089bd1412) (w 0x14fc30085271112 0x1f5c16d88470cca 0x144c14585b3053a 0x1fe457f84810b9a)) (q (w 0x2024188882b0cc2 0xafe1388829104a 0x358c38988a118cd 0x209c2e685d90bf6) (w 0x202416d8a710ab6 0xf72240c5910ac2 0x1b5c6e3853f0c02 0x29c42e685fb0e3a)))) (q (q (q (w 0x144e2c8836f1012 0x207c41084f509bd 0x147428a876703d6 0x371c313879917b2) (w 0xd143f18c7b0eca 0x16dc6958d631b32 0x158431885d90b6a 0x243a293c5ef050a)) (q (w 0x149c5384767861e 0x12043eb851305a6 0x24a44a486311096 0x20a440482bf0ac2) (w 0x157c18842bf84e2 0x12062f98c468623 0x18f4289cc730cb5 0x1a342d08b0c8a4f))) (q (q (w 0x335448284810a4e 0x20ac33087f9053a 0x378c32b44818622 0x145c55845278c7a) (w 0x176414b8af1160e 0xc4441586610ff2 0x13d44104517857e 0x211e3b285311216)) (q (w 0x211c33685b71605 0x20ac33087f9103e 0x102457f83fc908f 0x18ec13c858d108e) (w 0x29845b08a090cba 0x145c34685a11616 0x1f5c2f583110a4e 0x209413882bf0902))))) (q (q (q (q (w 0xc460f58816857f 0x1612240c25515b1 0x202228bca67084e 0x414269452789de) (w 0x33842c3458589ee 0x53e3378d0d029e 0x21f42c6c1eb1425 0xe2c69947d78d4a)) (q (w 0x205c51f83e2902f 0x34e2412c24917a2 0xdc06348478886 0xe74512484b810a) (w 0x19541a683a690fb 0x195643d81c2874f 0x182e2ce85e50c15 0x193c1ee85f90ab1))) (q (q (w 0x219c43f86cf0dea 0x3c40d8487b8d3e 0xa3c1728c469133 0x19f61cc867c91ab) (w 0x143220ac0270829 0x293c32e48ff803e 0x148c31446578cae 0xb2a483c3270782)) (q (w 0x15aa486c2cd147a 0x30ec2fe456b85b6 0x27e62a48ab092cf 0x155a515c0eb0669) (w 0x29c455f4a3d88fa 0x251a51fc2ad056a 0x24ea4a3c29d0bde 0x2c0a49dc5d7087e)))) (q (q (q (w 0x293e14e8a43848a 0x28f22fac2650be9 0x26424b3c47d12ce 0x19a246ac5ef11aa) (w 0x2f1462649918dca 0x1624213841494c3 0x167412c860b059e 0x164444144158bd2)) (q (w 0x109e304860505a6 0x189a2f4c5d11789 0x182e1e0866b0a3a 0x18a2441c3270c72) (w 0x1e4a533c3c10a3a 0x2ade3f3874103e2 0xf9c1f2827f0fe1 0x2b5627a855895a3))) (q (q (w 0x26ee16889bb04dd 0x75a571c6610fbd 0x2dc52e4ae996fa 0xd0c3534a5d8082) (w 0x50c1398013054e 0x7140a283dd0196 0xd0e0f2872c854f 0xc32153c2a707b1)) (q (w 0x1a9e63582d100fe 0x28c2396c86b07b1 0x21ae1b182d100aa 0x1fd2518c1f3107d) (w 0x2032585c80506ee 0x183c69347a78f4e 0x2c3e1778bb8961b 0x2092019c2730065)))))) (q (q (q (q (q (w 0xa3c1af4273870a 0xd7e3378bd105ca 0x354a138c9f704e1 0x21ca223c447053e) (w 0x1c2412c8cd0766 0x110c5f04b1b809a 0x70c1d889dc9657 0x1bc24eec2db104a)) (q (w 0x14fc69e445188a2 0x2cce29f8cac8de3 0x15842e585ed1055 0x33541514b379562) (w 0xa8e29f8b3715e2 0x19b259bc03d02c9 0xa8c29f86710b62 0x2d1e10a8cb48547))) (q (q (w 0x2bd63ff853f15e9 0x2bd43358b3d0ff1 0x2bd615186610a7e 0x12c407280df02c9) (w 0x10c57683a311b2 0x10e2d383f507e6 0x1fe2037c17f00dd 0x59206fc52b0886)) (q (w 0x236627687fb0246 0x110c2f6842f1495 0x235c07f87f9166e 0x110c2f68a4a967b) (w 0x236459e84730ff2 0x37c0b588ef007a 0xfcc0378b7f03e6 0x236460b87f491b3)))) (q (q (q (w 0x198429f8af10e96 0x190c1a7834d0546 0x1fe246ccaf507ea 0xf8405d80af055e) (w 0x110c2f68862815f 0x70c3fc80730177 0x1fd41bf8a4b90f6 0x336c0dc816b015e)) (q (w 0x285c29f8af10366 0x2be2c081ed1336 0x37c1bf816b1495 0x16040f6899b142e) (w 0x37e1f9806f16fe 0x1f7c26e83791a99 0x37c3fa83370432 0x200c4cd81ed015e))) (q (q (w 0x18ac15186610ba2 0x1bc5bf834d142e 0x2bc429b8643069e 0x14fc57a83f307ea) (w 0x1be3a588d90b02 0x218c47784fd0f7d 0x110c2f6852b15a6 0x1bc3fc83f507e6)) (q (w 0x198429f8af50ffe 0x213a037c7210546 0xdd461840af87e6 0xb3413b86aa81bf) (w 0x2c0a151c29d0bde 0x2b421a7c66b0dca 0x274226ec3e5068a 0x10d60af8163086a))))) (q (q (q (q (w 0x2ce0b280b302c5 0xefc0b5828b1199 0x6040d745818782 0x160616d85808c87) (w 0x3112390cab913b1 0x18ac39347ff8542 0x185430c8730909f 0x18f42eb8d728e63)) (q (w 0xd6a431c39b197e 0x17b452c48d986ea 0x1c34395861091df 0x1c3610d80c88c23) (w 0x135e08884d71691 0x1aaa4cdc5ef1931 0xd843b98d0106c6 0x14fc0c481b293a3))) (q (q (w 0x13e2159c0c30566 0xacc10f80b90a7e 0x9c418440b985fa 0x151c05c882100b6) (w 0x257c6808289165e 0x2e62198d5107e6 0xf9426c8bd50439 0xa263298e1507c6)) (q (w 0x158405c87c9000d 0xd8c196843318e2 0x19bc015801d025a 0x3ec1b089d112be) (w 0xcac3b9812107ea 0x15843e440b9863e 0x19742d3859f000e 0x257c337832d0172)))) (q (q (q (w 0x2e618f877306c2 0x1e8c41e81ed0edd 0xace0f587a681f7 0xc2659d87690f3a) (w 0xff427cc63b1991 0x257c05c866f145e 0x167e196856106c2 0x31c42d08a0d1a55)) (q (w 0x257c05c859f0b1e 0xd8c1b0831f0cde 0x199a05cc7730056 0x14a429589a70b62) (w 0xf0c2df852e86c7 0xd8e1b18d4f0962 0x163e71386651099 0x163c3368dff0cd5))) (q (q (w 0xcb43388363077a 0x4cc09083610656 0x1e5a05cc7730172 0x307a1b1c7a505b6) (w 0x2bb409b458f8bca 0x63c432459f89fa 0x63e05c832d0262 0x167a028c54300a1)) (q (w 0x4da3d3c00315fe 0x1ca2426c01f0a8a 0x19b457885d71c6a 0x1e9c32d863b0cba) (w 0x2e40c7895f063e 0x2e2432c3610656 0x169c48d492b9256 0x219449583bd052a))))))) (q (q (q (q (q (q (w 0x2e419587a70cba 0x169e0c7836112be 0x20823d3cc371051 0x257c52a486598ea) (w 0x167c028821c9257 0x8fc14185630b16 0xf8c4af80031256 0xcac1f18d4107ca)) (q (w 0xd844af818f0172 0x2e60e68e1480a3 0x63e196838f19e5 0xad46a082891899) (w 0xc7c196818f07c6 0xd7c00f8247047e 0xe3c05c8a40831f 0x2e6196818f19e6))) (q (q (w 0x35040288e310439 0x7c1f283e312e6 0x1ca440b8b110716 0x14605c831f11f6) (w 0x2e6139825508bd 0x2a84478805b0f55 0x1445438367125e 0x1441b2892d0172)) (q (w 0xe1405440b991f6 0x14605c80510716 0x355c16385610b89 0x2f1467c834906ca) (w 0x2a6334866f0c72 0x2c0205ccbd108bd 0xdbc427418f8cde 0x152445f41cd8172)))) (q (q (q (w 0xe340c78b13039a 0x19b429880a90172 0x2a647d88170cd2 0x2b6205cc5150c45) (w 0x73617582550716 0x15d46168ca11acd 0xb4c17982f1071a 0x9ce3378c4308be)) (q (w 0xbc4144c1211add 0x2e2c1b581cf19f2 0xb1e1c28365136a 0x24c18fcc751685) (w 0x1734163847713be 0x33e417882d303be 0x2a449e8b8b1ada 0xe141b289b50a62))) (q (q (w 0x31d447681c4858f 0xd7e4ef809300e6 0x1e941af828908ed 0x33e417881df058e) (w 0xdac0e780ff1ada 0x26d4298893d1716 0x3362144c38506ca 0x38406c83510cca)) (q (w 0x33ec2718367043a 0x13a163c4770642 0x19bc33586390ac2 0x6ac0a3821c809f) (w 0x73c027866506a2 0x111c18f404f86ce 0xc8c4da85610a62 0x98c16981df009e))))) (q (q (q (q (w 0xa24130893d058e 0x2e2c1c28cf905e2 0x15b42e6881704e6 0xc8c20141478152) (w 0xb1c0a38803009e 0xbc4144826104c6 0x2e2c1c28cf9127a 0x205c2e6856d04e6)) (q (w 0x2a42ec80510152 0x1ea42c1841a809f 0x1bfc3528cfd106e 0x144402866f0aaa) (w 0x14c43ba86b903be 0x19b40c78b13009e 0x2a65e8838d0bb2 0x3fc0e781c10f51))) (q (q (w 0x1f94328414783be 0x1bfc352814706ce 0xbc442c8753147a 0xe1467c81df127a) (w 0x201440b8d1d1716 0x51e0548051009e 0x305c29f8ce510e9 0x14c45ba8a168357)) (q (w 0x6ac3c58171028e 0x21643a985490f52 0x77c49e82d305e2 0x34745c5838519f2) (w 0x13c40280a9102e 0xc8c551404f80a2 0x51e1c78bd08153 0x63c2cb41ab809e)))) (q (q (q (w 0x63e34f887f0c9e 0x73e3fe85830bc1 0x1e740e789a10f05 0x210c438818f0a92) (w 0xb941f381df0ed2 0x98c14982ca831f 0x2f441b7838d031e 0x6ac172866f107e)) (q (w 0xb945af814700a2 0x267c6bb4147848e 0x1443a58147102e 0xd24684804e80a3) (w 0xe1402883671b6a 0x6ae0278050831f 0x18f426d81510579 0x63c1c281ab137a))) (q (q (w 0x73422f41519716 0x13c322838f1812 0x13e0a88051028e 0x13c597805b1b1d) (w 0x13d408384d4809f 0xefc2ef89b480a3 0x217c4ab879c80b7 0x13c19b4147907e)) (q (w 0x5462d3836a809f 0x16f42d98a670cd9 0x63e33888b3065a 0x22d20d5c4f31121) (w 0xfd427c41cd981e 0x9ce2798554839f 0x2ae20a8c15106c9 0x25c0ee42898dd2)))))) (q (q (q (q (q (w 0xfd42508bc2812f 0xff427e88ac858f 0x96c1c98150863f 0x14ac2a4884c84b7) (w 0xcde2b68b288643 0x6743d887f70001 0x50c1d980470026 0xf640e280cb028a)) (q (w 0x1bbc36b86a50d2e 0x4140f58a0f09a6 0x4e1b488528003 0x1d120cec8b5165d) (w 0x7bc3bf879703c6 0x7be2a4878e83c7 0x188a1afc5451151 0x17ac63043618c62))) (q (q (w 0x5060a082b2870b 0x2f1a159c0051779 0x151c048438b8bce 0x5e60bc89f28123) (w 0x2e4a104c2090d5d 0xfec0e7438d8a92 0x25e2a78096839f 0x11121c7c5f3174d)) (q (w 0x7ac06f44038a8e 0x7ae1fd82c681bf 0x2caa163c3bd10d5 0x194c13843fb8bda) (w 0x10e121804284e3 0x1052121c24910c5 0xfb424c441585de 0x496322812487db)))) (q (q (q (w 0x7aa057c3f7015d 0x151c26341eb8a8a 0x11161c48df68837 0x111e1ce8397000d) (w 0xc7206cc0d9027d 0xd6419e84bb019a 0x41c1bc898f0286 0x1bbc363869709ee)) (q (w 0x25aa066c6e90e4a 0x357a18ec54902fe 0x13cc393433d8b26 0x126621c891a88bf) (w 0x1e4a000c4f70001 0x22ac23744bb9356 0x305c10b8ad088df 0x136e47d8b5c898f))) (q (q (w 0x1da2271c04d1ad5 0x1ea227cc9311082 0x1ae22b1c79d0c5e 0xa0c5dc456d842e) (w 0xa4c486438f871e 0x12b419886288b07 0x162e4b688188663 0x1f7a25dc4bb0f51)) (q (w 0xb8c39d459f9616 0x19bc12b45c58f4a 0x46444e45e185da 0x1916443885a8c5f) (w 0x1d94416879b1269 0x26ca328c8271052 0x2a44168466586ee 0x14ac25f852e8d5f))))) (q (q (q (q (w 0x170c19b85ca897f 0x14fc656806e866f 0x1f3c4fb894880df 0x1d2e2d183f707e6) (w 0x2cba3bac8fb1235 0xd14695478f8bde 0xafa3d5c36111b6 0x10ac09e89c71b66)) (q (w 0x18c44a48a090862 0x137a3d8c3f70f9e 0x20843f18765020e 0x1eac28d851d0c02) (w 0x1f3c120867d15f6 0xe4c52688d089bf 0x375471384df138e 0x142428084330852))) (q (q (w 0x18c42ec87b109da 0x29c43ba83f70f9e 0x1d221fbc53f0f9e 0xb643c1880d03f6) (w 0xb662248aac83f7 0x1eaa219c30f1555 0x137e31889291412 0x16dc631890b165d)) (q (w 0x1eac1cf8d6314e2 0x137c2768aed1c4e 0x151433785311b9e 0x14ec31880b90ad2) (w 0x14543ba874b0a8e 0x5821cfc7cf07ee 0x371a1fbc037041e 0x1f8a1cfc7cf073e)))) (q (q (q (w 0x20b226fc799184e 0x1a9a300c8271962 0xbbc240467d853e 0x13cc4b08dd48903) (w 0x2b2c1f446a789da 0x22ac3cc43e99762 0xfa459d884b0e97 0x17bc3d081df010a)) (q (w 0xfa65bf86390c6e 0x1e840ef874b018d 0x2cec01f8b7f0c6e 0x1eae0c181b28e97) (w 0x1fc37e87b181e2 0x14fc5788c490e96 0x18e40ef8b3b0616 0x77c6cb83e916fe))) (q (q (w 0xb9c1768c488617 0x2dfc31c830b07d3 0x227407186270617 0x188a3a5cb7f095e) (w 0x14b4631830b0b82 0x1bf425781830e96 0x17bc5bf848704ae 0xc24429853f007e)) (q (w 0x77c6cb879d07d2 0x95c1f48d3684af 0x77c6cb830884af 0x95e12082568617) (w 0x214a3a5c9310f39 0x190a3e7c1df1b2e 0xa4570464381e2 0x2eec63986fd02be))))))))) (q (q (q (q (q (q (q (q (w 0x29741d682b91176 0x34dc07a8acf0f42 0x21401b8b228fbf 0xfa462484250dfa) (w 0x95c3e78acf0fbe 0x206212bc1df0616 0xc2e40a881316d2 0x10960b3834b02c1)) (q (w 0x28223e7cb1b018d 0x251c0ce47df8c62 0x1f9612c814e833b 0x271a3fbc04f13d9) (w 0x9740a848178fbe 0x20de1778db684bb 0x21063d281e50f11 0x1a42425c913038d))) (q (q (w 0xc407783eb0d5a 0x50c0a284b50676 0x27c434f80d70d26 0x512018c4f7038a) (w 0xc434f80150d26 0x13dc0818b73038a 0x151c416403186f2 0x142a28c7e81af)) (q (w 0xf0c1938ad081df 0x185c269433b8782 0x33da1f5c6e91202 0x157c11244b58bda) (w 0x128c27f84e689ef 0x2de455d44a38a8a 0x157c2a2840919a2 0x15046f344098bd6)))) (q (q (q (w 0x1da40ff876089ff 0x7dc3c145418eaa 0x1f9c519879c83ef 0x2cb421483fc8d23) (w 0x1cc70e87f48d5b 0x50427d8b4a8eab 0xd6c18b8754909b 0x40c35286c7119e)) (q (w 0x1d145d2808c862f 0x22f42a38443055e 0x164442688151012 0x155432784730a62) (w 0xc5c37f872b0ab2 0x1f8440c84fb0572 0x2363b081410ef2 0x1854157807316e5))) (q (q (w 0x504395897f1012 0x108c25c431788e6 0xd6c00b80770847 0x233c0e081450286) (w 0xc5c35286970d8e 0x203c2ac85550896 0x50427d87b5100e 0x379438f40178206)) (q (w 0x32c1ac897f0c5a 0x1a5c363887f119e 0x5c37f86f70d4a 0x504081808d165e) (w 0x1d8427d87b5100e 0x5e3bc87e11032 0x23608c81230f6d 0x24dc257818d108d))))) (q (q (q (q (w 0x17ac62f40cb9012 0x289c0b5841a8283 0x4f423984ed0852 0x1f844fa839e862f) (w 0x1c5c5a4830b0516 0x1be434286a512c6 0x155c40a89bf0dfe 0x14ac20d85310716)) (q (w 0x4f423987450886 0x203418b885d1016 0x1db2185c8110a8e 0x34f44518221094e) (w 0x1d842ab839f0a62 0x13cc27a86f51032 0x5ac0e18a2710ce 0xc5c42e880b0616))) (q (q (w 0x4f44068b2f08e6 0x110c2a38099010e 0x8c002881100e6 0x50406587970036) (w 0x1542013c025004e 0x9c40442218a8a 0x23040438808804f 0x1eda013c0cb004e)) (q (w 0x2e1a043c0550306 0x21c1b443179186 0x2ccc3db4087804e 0x21e0138087095e) (w 0x13441cf8cd71019 0x1fd4458869f0dd6 0xffc26b87e1031e 0x24c0f18b2f0616)))) (q (q (q (w 0x32c3cb80730102 0x125c043877f0ae2 0x20640480590a5e 0x1edc25788471011) (w 0x2062040c0270102 0xe7c298880d04e6 0x214c45888670dea 0x6543fa88091146)) (q (w 0x20402a87b7095e 0x9c03980870efe 0x20665e80cb0f2e 0x9644a085d9189d) (w 0x317405083490592 0x13dc4238a1b0c52 0x157c4ce87b7095e 0x133c04088130bd6))) (q (q (w 0x1222040c0cb004e 0x2fa43db80e309ee 0x20442f5855f133a 0x21e040880b004e) (w 0x27fc5f284291b45 0x204402a87b701c2 0x202c2548545004e 0x1c9a043c0870102)) (q (w 0x1de440684fb1676 0x189c1cf862b1032 0x2f7418b849d0ec2 0x14c405087b7011a) (w 0x272c294884700b2 0x151425480870912 0x204406580811016 0x27146634027804e)))))) (q (q (q (q (q (w 0x18c43058bab0e52 0x170c4e085ca8103 0x1161438044810f 0x2365cf8cd107f9) (w 0x12a42488bd714fd 0x362438d40939b02 0x228a050c17f0a92 0x12d42538c9f1526)) (q (w 0x28c43d240cb87ea 0xb262a58a4683c7 0x1b32185c5e716c9 0x151c6d6438b85b6) (w 0x165c54143f58bda 0x12462f68c028837 0x384423449d846a 0x8c424e44b981ca))) (q (q (w 0x13461ff8050893b 0x135a2a5c16d0e31 0x368226bc3ff00e6 0x34322a8cc1304ca) (w 0x16b22c3c587050a 0x752143c437050e 0x13220bdc17b00fa 0x80c0074437823e)) (q (w 0x165e094812f1492 0x163e5bb8d2b0b1d 0x31f20bdc20b02f5 0x357c421420b8a9a) (w 0x27a2e5c7e70ed2 0x240718ddb108e 0x131c1e145e7800a 0x18b66e98ad0898f)))) (q (q (q (w 0x20aa1a5c34b035d 0xfec51c46cd995e 0x266c02d8b028e37 0x173a38fc04f053a) (w 0x16e433645cf889a 0xa401186aa8e8b 0x1db614e86e48eab 0x3523bfc3ad073d)) (q (w 0x167469140d5808e 0xbbc3378415161e 0x9841318124882b 0x103c04c84708b3b) (w 0x156204cc5ef0886 0x2022053c145014e 0x98c19585f30d5e 0xa741df804f053a))) (q (q (w 0x36c42708a8e8657 0x313c3018387124e 0x13c2e38df3061a 0x318c13182cb1232) (w 0x16403f85f31aae 0x252c62987b71296 0x12e404e407f809e 0x12da04ec00905ce)) (q (w 0x274627834d0c4e 0x318c03f812701ca 0x17cc131894b0596 0x24646ab804f0656) (w 0xc2444a827280ff 0x20642968531101a 0x211c62e8d630b82 0xa4c07f8d570be6))))) (q (q (q (q (w 0x39413187771016 0x1e5c3db811701c2 0x246403f829f15de 0x12da04ec073009e) (w 0x9fc227834d1436 0x1edc072809d059e 0x204403f8293053e 0x13c19585f304c6)) (q (w 0x12da03fcd571232 0x246403f802b0282 0x1fe1958263009e 0xb2c65282850521) (w 0x17cc131804f15ae 0x313c15a8940813b 0xc8c04e82830fe2 0x13c40883850abe))) (q (q (w 0xcac25b807f04c6 0x37ba03fc04f0faa 0x138c0ec409d8bd6 0x157c36e8aea824f) (w 0x5060a086cc8523 0xb3e3b48549105d 0x2a7436f820b0eb5 0x5ee09d817a861b)) (q (w 0xcae1298d071205 0xda2207c8d10d99 0x5ec050875b01ca 0x77c0eb82010656) (w 0xb3c3b4882f02fe 0xb3c18683d30a82 0xf4c100882f0a82 0x6d2072c76903be)))) (q (q (q (w 0x2fa4366417b8a7e 0xd3417e88848403 0x14fc5a683e70cd6 0x77c186875703be) (w 0x151407287610ed2 0xc36026817a859f 0x251456e817f0eb6 0x1d8416781e90142)) (q (w 0x1d6a167c1df01ca 0x31e40b686df128a 0x77c2a282cf1262 0x1bd44b342cf8ed2) (w 0x64c10e432b8e26 0x2e743b6866b034a 0xbac26d8c9105e2 0x19aa1e9cd3705ca))) (q (q (w 0x8ca238c51d0c3e 0x158414e85f50806 0x12de0cb8b9c8807 0x296a270c4ed144d) (w 0x13843f3883f0db6 0x1e944fe879c89c3 0x59427684e10e76 0x72c00d821d10ca)) (q (w 0x1d5413286ab00e6 0x158420184b70466 0xefc5dd83470e3e 0x2e7414e816b034a) (w 0x3754334866b0b9a 0xbc416988d5009e 0x136c64883df03be 0x136c3b682f305d6))))))) (q (q (q (q (q (q (w 0x20c41e941cb85d6 0x235452781cb07c6 0xa5c52141cb809e 0x18c44b243d3809e) (w 0xf7e02788d3055a 0xf941f38a3f13d9 0x2592201c245009e 0x13c3368dc709b2)) (q (w 0x64c19d44b7847e 0x13861e988fb0422 0x117c3f98a330f51 0x7c442144e38d22) (w 0x29e22a0c7a90ea6 0x13cc3a0864d112e 0x1d442545f583e2 0x1f9c3a48a790222))) (q (q (w 0x13cc45745f58bea 0x15042fa879d113e 0x19a4187862b09c6 0xad40b58531077e) (w 0x23cc568836f0742 0xf9c3ec833b1762 0x91447d8dd507ca 0x72c0278b2f07a6)) (q (w 0x1f4c0e1433b89c2 0x1cac51986a50a83 0x22343268d25113e 0x1a4427184f30a62) (w 0xc3c14b83be89c7 0x13840e58dd509c6 0xdbc19d821b03be 0x30d2271c04f0742)))) (q (q (q (w 0x1f9c3a4879d00ea 0xc3c336853108be 0x5ac1e183c10562 0x72c5978dd509c6) (w 0xcec10d81df09c2 0x1502158c04f06de 0x27f43d244e39466 0x138c4bd873b0a83)) (q (w 0x9cc27986ff0d4a 0xc3c1e1816b0d22 0x182c46985cd0a62 0x18ac334866b164e) (w 0x2cbc1e98dd50562 0x77c27081cb009e 0xac61b7833b0436 0x35fc38b873d10b1))) (q (q (w 0x1ad41df8d830516 0x1a7c350830f0cfe 0x44403a81c5143a 0xac43f987a90ea6) (w 0x7c6ea836f0742 0x13840e5804f165e 0xac619d821b03be 0x19a42ef861d0b91)) (q (w 0xab415a833b8cda 0xf4c158892d07c6 0x694590821c8563 0xf8c60582f7096e) (w 0xf7c1e184030396 0xea215ac3d30562 0xad411f82451b9e 0xac602783d30562))))) (q (q (q (q (w 0x376446885b70101 0xac447d804f14e2 0xbf46b740818ca6 0x2b4415884db198e) (w 0x23ec040804f1606 0x389a1d4c63d056b 0xad61d482b5068a 0x3e626680db01f1)) (q (w 0x8721a8c39906a1 0xd4426d8cc705fa 0xefc31681a501f2 0x23ec1d482b50782) (w 0x16e41c640f98562 0x19a40278b031456 0xf9410984d8834b 0x694120834507c6))) (q (q (w 0x69632986691442 0x2f2451583bd0bcd 0x2c0c56882131442 0x13c07c81a50c7a) (w 0x3e604081cb11f6 0x2b441e08a2112d1 0x2040278b0311f6 0x2bf426d8cc705fa)) (q (w 0x37220d2c2b101f2 0x2c0c0d28a2b077a 0x20407c866d15fa 0x16cc37240f9809e) (w 0x13c335866d160a 0xa2c33f8648834b 0x9440e288b70d3e 0x19ac2d985a4856b)))) (q (q (q (w 0xd345e28c7312f2 0x3e402783e513da 0x1d94450833c86a3 0x20a43f18827105a) (w 0xea60278547067b 0x19c459785ed0679 0x13c6ea8b2f0752 0x172a19ec1cb01f2)) (q (w 0x306c41e883f0b26 0x3ac42343a99086 0x288404880970466 0x3fc3b280918326) (w 0x1f8a119c04f0cee 0x375411981070122 0x246027867701fe 0xa2c34480330e1d))) (q (q (w 0x11c03a83c30cea 0x1e7442b82b502d6 0x108400a8821090a 0x51426a84d3019e) (w 0x1ad434a86ed0286 0xde41ad86c30d8a 0x1f0440e87e70ed2 0x77c4218c1b107a)) (q (w 0x2c4c1a8833d165e 0x72c0278dd501f2 0xc2c19e40158122 0xa142f484da8067) (w 0x33e181846b07c6 0x34ec4738e490aa9 0x16541ad88570d8a 0x357c1bc80790f02)))))) (q (q (q (q (q (w 0x1eec41182b50432 0x1d1c413882d1036 0x77c01987991142 0x3e45898351165e) (w 0x2440e5804f1baa 0x29c1614219802a 0x1b1435a869511ce 0x2abc1bc835b0d86)) (q (w 0x1562053c251056a 0x1a544738145014a 0x2abc1bc835b0d8a 0x29612880a700ea) (w 0x215403a803110d9 0x8740cd80a50f46 0x77c15882190146 0x2c4c1a8833d165e))) (q (q (w 0x2440e58dd501f2 0xde459c4031802a 0x20b2053c855014b 0x20b20cdc379090a) (w 0x239c39284851372 0x66c1ad86c51202 0xcf459781df04a2 0x2440e580f91626)) (q (w 0x29c1a88031002a 0x2c4c1a8833d03be 0x1d9200ac01501f2 0xc619e8015090a) (w 0x1d43b280cf0e6d 0x1dbc0188757056a 0x2cbc0ef82b1002a 0x2440e58351067a)))) (q (q (q (w 0x5401987e2802b 0x1f8c5b18015809e 0x1cc43d44031809e 0xf040b58a5b0eae) (w 0x1a943638359061e 0x16241ff84d50dde 0x1b3455f8a610b6e 0x9e414285eb070a)) (q (w 0x13c17e83e306de 0x1d5c47385628067 0x2461ad88570d8a 0x14c4048824d0b0d) (w 0x2f140b5866b0b6e 0xdbc4bc834d18e6 0x17ac26d821303be 0x16e2dc805a8123))) (q (q (w 0x9343b28d5f1059 0x29e2f585b71576 0x29c1e18519069d 0x2d4558805b080e) (w 0x220c04883e3017e 0x16b4215859109b6 0x84c58986770066 0x3e400a803103be)) (q (w 0x16e0278dd50562 0x19a41a489171561 0x19dc01984db00b6 0xc40ef82131626) (w 0xac407c804f1baa 0xffc24c405b802a 0xd241e0816b1222 0x23ec6ea866d0cd2))))) (q (q (q (q (w 0xf0c2db8ade814f 0x33e2f581cb009e 0x93401782350b11 0x283c33f861906ba) (w 0x704488869f07fe 0x33c0b58197032a 0x2c4c0188dd5014e 0x220c2f586cd0a1e)) (q (w 0x5415880f909b6 0x2fc05a813900b6 0xcc04883e3017a 0xc40ef8b130cee) (w 0x13c6ea80f9002a 0x1e6202dc2130562 0x2d405f805b055e 0x19dc019809107c6))) (q (q (w 0xc40ef82131626 0x13c6ea80f9002a 0x17a41f1405b8562 0xcc26d805b0606) (w 0x37541098b130cee 0x5402780f90562 0x872018c1df0062 0x5407c8e3113f2)) (q (w 0x1af200ac3510062 0x1502018c0150396 0xff421c84ed144e 0x208431187470c6e) (w 0x175c4328493136e 0x173459785ed0b5e 0x1a0a019c16b11f6 0x1e8c3d2879d08d2)))) (q (q (q (w 0xb4c019833a80b7 0xa0c018821103be 0xefc23883070502 0x72c4f1804f1606) (w 0x20c41f2821b07c6 0x51a019c0150562 0x306c3a4811100ea 0x388c51b40918fce)) (q (w 0x1832053c7d300ea 0x1ad4161894d0656 0x29c0e186a110ce 0x2cbc027805b0122) (w 0xf940ef83e305a6 0x20a4195874680b7 0x1e640e188671042 0xffc02d85f1136e))) (q (q (w 0x375458180810066 0x77c169804f165e 0x278c018816b0422 0xf9410d83070506) (w 0x5441883e30396 0x11a42a940338562 0x2f4c29888cd0dfe 0x19b443289b71042)) (q (w 0xcc14585b30bda 0x2cbc6ea83070506 0x77c1f182d30396 0x20c41f282110436) (w 0xc40b580150562 0xcaa018c0310bc6 0x275a019c7171112 0x298c4db85f10c1a)))))))) (q (q (q (q (q (q (q (w 0x1f9a02dc7410222 0x29dc08887ef0066 0x1e8a019c04f00b6 0xb0438789b70be2) (w 0x1e943ce832b1112 0x13c01987930e76 0xa2c1698b2f0ce2 0xce1e0830f0786)) (q (w 0x1b2402dc3491995 0xc41e183c10066 0x77c10d8211003e 0x5441883e307ca) (w 0x375447d81cb0562 0x15345f281dc802b 0xce2b780628063 0x1b32031c6290d99))) (q (q (w 0x183c62640818c72 0x29e46d86cc8123 0x2f64af84fd0c7d 0x20b205fc4fd16e1) (w 0x3bc36640cf995e 0x16b4142816881df 0x32bc40440f9850e 0x51e07287608273)) (q (w 0xfa20cdc2030eb5 0x72e17382ed08da 0x19bc17682e71565 0x8ce1748c548433) (w 0x2fa140c3910901 0x92465f80150bae 0x19843fc82498732 0x926124839e850b)))) (q (q (q (w 0xf92142c2850d99 0x2943b242b18bd2 0x8443f188210f36 0x278c41682b103be) (w 0xa1402782b9136e 0x164c3638610814b 0x2ac4450882706b6 0xde46de80150a8a)) (q (w 0x1e6441687650206 0x1f8c02786cd1052 0xa14109821b009e 0x1b32052c0a50606) (w 0xc8c36642858952 0xad619386cc8563 0x1b32183c3290d99 0x1894366430b8c6a))) (q (q (w 0xc9e31186cc8647 0x1b32194c6270d99 0x230c366432b8abe 0xcf631086cc8677) (w 0xcd21a7c61b0d99 0x18c436643358c1e 0xe4631b86cc86a3 0x12c21ccc4a70d99)) (q (w 0x12bc36643bd8c1e 0xf7e25686cc87a7 0x1b32196c32d0d99 0xcbc36643e98c66) (w 0x100e4e586cc865f 0x26c2203c60f0ac1 0x285436644218c1e 0x11a650186cc8857))))) (q (q (q (q (w 0x1b32235ca6b0d99 0x2174366446d94f6 0x120658c86cc88e3 0x1b32242c60f15a5) (w 0x2be43664499914e 0x12a65f586cc894f 0x1b32256cc1d0d99 0x183c64444af9766)) (q (w 0x12de3078cf28963 0x1b32270c93f0d99 0x2d3c36644e392c2 0x15066a186cc8a1f) (w 0x1b322a9ca710d99 0x340c366455f9b36 0x158e58f86cc8ac3 0x1b322b7cbe30d99))) (q (q (w 0x29bc366405f80be 0x162663686cc8b0f 0x1b322cacd810d99 0x2b3436644898912) (w 0x16b63078b068b4b 0x1b322e4cbd90d99 0x24a436645cb9b8e 0x17a653286cc8bcf)) (q (w 0x1b322f8cdd90d99 0x183c58145f594be 0x130630784c08c07 0x2a2a305ca1b0d99) (w 0xadc36646118c1e 0x186e4f286cc856f 0x104230ec60f16fd 0x183c3fd44118c1e)))) (q (q (q (w 0x89611286cc8c3f 0x1b321afc35f0d99 0x1f1c366462196a6 0x18966e786cc8c47) (w 0x1b32313c76b0d99 0x386436646298c96 0x18c64fa86cc8c5b 0x2f221b0c3610d99)) (q (w 0x241c36646338c1e 0xe161c286cc8c6b 0x1b32021c60f0085 0x2e4366418f831e) (w 0x18de58e86cc8173 0x12fa31cc60f1485 0x23dc36644bf8c1e 0x192640b86cc8c7f))) (q (q (w 0x1b32325cb750d99 0x183c03746898fbe 0x1a4635386cc80df 0x1b3216cc2d90d99) (w 0x281436643318662 0x13fe27f86cc8d4f 0x1b32204c4090d99 0x13dc36646af9756)) (q (w 0x23604686cc89ef 0x1b32013c0270d99 0x27fc3664317862e 0x128e25186cc8d8b) (w 0x28aa049c0930d99 0x32c36646c98c1e 0x88611086cc8197 0x1b3204ec09d0d99)))))) (q (q (q (q (q (w 0x183c0d242918522 0x1b6e55e86cc834b 0x1b321e4c3c90d99 0x183c05240a98152) (w 0x183e45c8802814b 0x2e72366c7150fdd 0x12ac21e46e58326 0xa7c4dd443d831a)) (q (w 0xa7e2f78003011e 0x1112376c915038d 0x1b7c34744458482 0x1c5608a8ae88d1f) (w 0x1fac48d84290fc5 0x19ac3b684208853 0x24ec27e47178852 0x13f238bc7eb0e2e))) (q (q (w 0x1b3238fc7eb15fe 0x175c1f182d313ee 0x18ac21085cd069a 0x13b43f5866b0cda) (w 0x24d45d144218fe6 0x13b43f588870eba 0x1f8a366c7e10fe6 0x1b341f983f911de)) (q (w 0x1f9c21087e103fe 0x1c7c57987ed080e 0x1fac2148717165e 0x1f8a210cae30ef6) (w 0x14ec24244298d5a 0x108421483f9087e 0x5ac5ce44218fd6 0x1b362a387e2890b)))) (q (q (q (w 0x7e43f344218842 0x7e467747178ef6 0xf9238fc75d0fce 0x1d02398cbc1177e) (w 0x1c7c0ef8731171e 0x1cee0f387e68e3f 0x1f8439d871f0f25 0x45238fccef1706)) (q (w 0x7560ea80c300c2 0x1f841f28af1177d 0x1d4e38f81df1306 0x20c5be88990f5d) (w 0x2c60ec80b100fa 0x2c60588c6516f9 0x57c335827f074d 0x2df40d3811507ee))) (q (q (w 0x31c06181d500c2 0x1c52058c0b10e62 0x2c6058807d0106 0x2df40cf8461153d) (w 0x4520d3c037007e 0x11840e9821902ba 0x2c8c54f41158112 0xc120aec7eb0432)) (q (w 0x7442f0815d1b9a 0x7c044811516fa 0x77c3a981a70162 0x1e4a058c7eb0e3e) (w 0x2e0c39d87e10e62 0x2c60ef80b10ef6 0x45605887170eb9 0x345c6c38dcd19d5))))) (q (q (q (q (w 0x1f8410287e682bb 0x2c43ae871f02ba 0x2c43ae8ac5022a 0x2efa08acab70163) (w 0x1f9c101875d11e6 0x1d0438f81df1a2e 0x1f9a08ac1150162 0x1d0408a87e1040e)) (q (w 0x2c43a08b910162 0x17242ca86048163 0x576293845e822b 0x5744068921084d) (w 0x178c54b813d105a 0x117c35e89c882bb 0x2634416882103f6 0x18ac08a8dd502ba))) (q (q (w 0xbe417481fb0cd2 0xd4c2f18a9905f6 0x14fc29885dd08da 0x177433682471236) (w 0xe7a08ac5dd0aa6 0x57608a84071866 0x218417486bd0cad 0x5742f28a811972)) (q (w 0x246c2d1823f06a6 0x45430885dd048e 0x69e0b5868682bb 0x1ff20aec15d1a49) (w 0x57458641d183fe 0x7443be4115822a 0x2a5c2cd415d8fea 0x74e179849a83a3)))) (q (q (q (w 0x20ec3d081e70f09 0xff4020870c83ab 0x14e4101c3030916 0x91e00480710433) (w 0xfcc2ed84590b55 0x13e2179c3030ca6 0x9a417981d5048e 0x13c058811503be)) (q (w 0x24c2123c53f10a6 0x1c4123879d0432 0x2c408a81d505e6 0x14fc4298269009e) (w 0x5a210cc1df0012 0x2a123c447006e 0xf84182c397073a 0x133412386fd074f))) (q (q (w 0x1043e74247898a 0x91c24583fd0406 0x75410c879d1262 0x77c13482f30606) (w 0x214c02780b1022a 0x23c40f38718848f 0x11040118c9287ef 0x1c41fb80370406)) (q (w 0x45412384f9074e 0x13c18182f30162 0x77c429826903aa 0x7c400741d58432) (w 0x14fc0ea420391e2 0x86641a8c4883ab 0x14fc123c1bb09f1 0x2a7436f87b685e7))))))) (q (q (q (q (w 0x2f6a181c54d0416 0x8140fb43a78252 0x7dc685880c83ef 0xfde29f81f7828e) (w 0x54213c6610ef9 0x251438c444183f2 0x5b42a484410dbe 0xbcc29f874b03be)) (q (w 0x2b2220c1f907ee 0x11041fb84c5802a 0x5b44a288f0899b 0x13340b6c54d0dbe) (w 0x14fc3a581df0882 0x542be42f385e6 0xbce1fb82f3059e 0x1d243b481f50f05))) (q (q (w 0x14fc17983f798f2 0x238c5468c7685e7 0x19842a6811f0992 0x153408f84c90a3a) (w 0x141a220c2f3098a 0x7ea262cc2d03fa 0x12dc26244c984da 0x13241ce83a1072e)) (q (w 0xbcc0fd82690882 0x2d440f380ac8883 0x77c5a8842703be 0x77c4298b510c3a) (w 0x1e1a213c44105e6 0x7fe41e881303fe 0x22442ad862b0a1d 0x189c1ff87ed0ae6)))) (q (w 0x1fbc21487eb08e2 0x14e429d82851582 0x1bd438387eb1236 0x14c42aa86f710fe) (w 0x1222238c7f30162 0x12a4100822501c6 0xd7c22187e28953 0x13263f5891b098b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,460550267830307604527801688089),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,8191300230212509450273),(10,14362878139),(11,614076294640189571752417296415),(12,71946493676246668789299004826024402958),(15,14966702233),(19,105562713768000),(22,74962256289212361784475745),(24,69521167673662054769836182),(25,134702188298408),(26,842259452384034912),(33,9187428918740993122419),(34,128102769434758),(37,1121528813870252208),(39,1581239),(40,12618009843414642122777),(43,477896845173195353846318374943),(45,16174719155),(46,6899906538516784431238),(47,118208976740466),(49,124258908258418),(55,122058274218099),(63,127005874454574),(64,16443154546),(67,589327770461642793920592470030),(70,1040456872812445810),(72,136355281010803),(73,8191322757559716282482),(75,932332544376094855),(76,999917328669204615),(78,8523359645634908962930),(80,87971601817735),(82,510089633534891659451424956431),(83,136903291977842),(84,824258247879999602),(85,240186664156269352916145717279),(86,12483190880),(87,999917328266371207),(88,12214255649),(89,65288783350142316842197135),(92,1099002568859426930),(93,122059683864718),(94,75264487744112172197150889),(95,9187505487633588879541),(101,564565040851817687274948190322),(102,849263441162063704976221536281),(103,2031736),(105,16624574905800796888285198),(106,34457485285851971472023567),(107,16644825208),(108,7896026205551422775430),(111,2398324453952106733582),(114,83567246057496),(118,15168037003),(119,8486470661086043594866),(121,64383048328715367900954771),(124,614090803631881119930512515220),(125,1035914785915191329),(128,6678442016945235763340),(135,9187500967539139477657),(138,16174653495),(146,8486502173637977514081),(147,4503140638787713127365674190127243),(156,1572928),(157,963870386017198219),(158,13960339654),(160,127006881923186),(163,105563317084184),(167,5030631862748276263157399928823974),(168,1121499123901980838),(170,1974477),(171,129757137772725),(174,864793393505976353),(182,968361891486376032),(187,1071953479478657070),(188,8191178614880561422481),(189,87971467575436),(197,58035339139943329654644769),(199,122058341539954),(204,15235514571),(205,45944568216195854193926161),(206,11806758442431200821280),(207,8117346603139205382289),(210,1076481270174146675),(211,120959835725851),(212,121508115734677),(213,113643491678320666228826199),(229,475423383278404302773246763041),(230,279794095989347741577211330592),(231,2040021),(232,8892402629997194133705),(233,132506453549231),(234,132505983500321),(240,864778000343957537),(241,1080950779504238625),(244,86871620321313),(245,14430150810),(247,100616052662419),(251,105563586494497),(253,105563586428961),(255,1035933477881298977),(256,124259243802738),(257,5387097863744825597983),(260,999886538988003475),(261,968361891486474387),(262,999905232698990749),(268,477899263283174577329709195294),(272,118207097659506),(274,124255217016946),(277,2028404386284037923462673126735878),(279,91819019944070),(280,94018043199622),(281,132502896615590),(282,124804368777350),(283,14905419600110310195234),(284,92918531571846),(285,95117554827398),(286,99515601338502),(289,136904768397465),(291,85772107784223),(292,16711688373),(293,23757471843),(295,2089335797133173826439968242941962),(297,8191178615430451437703),(299,6899870500373311791134),(301,1121499123834757255),(302,9187518983037966016681),(308,86871888756769),(309,1035927981531660455),(310,12953518113),(311,1035927981128999046),(312,136905372762316),(313,12987052816778924843040),(314,8486502191235264069766),(320,8892335046861966876825),(322,14430134386),(323,136355549880457),(324,15237537589268316872726),(328,72846304054483488003965042),(330,8412557571358463312011),(332,127004197142558),(333,102816284008587),(335,1035927981598695563),(337,102816082632846),(338,1121528813869990061),(339,239478555724302879372056982676053456799775627191435274),(340,824254950418882710),(343,13960339598),(344,100617462112370),(345,8486470650642897944723),(346,102816485367922),(347,968361341126533234),(350,1121530461996646552),(351,136903694860480),(355,71937986173611153112129687),(356,1761487),(359,118207700803608),(364,118208037216370),(377,121506236358689),(385,64986847074673984699244608),(386,8412584594056007590027),(387,99517816004722),(388,105563720712225),(389,136905640812658),(390,720662262377996427),(392,2398346975798534291481),(394,6383294111765882896523),(395,6899870498173819601010),(397,11289920813158069854226),(398,87421711753366),(399,616563056527160169971571941511),(400,66498373347121390960132230),(401,134155586650226),(403,134155586912370),(404,134154512908402),(405,15504007282),(406,102816619585650),(407,100617327632498),(408,1017931725836279922),(409,837769598330101906),(410,819754100241612915),(411,1071980969685581992),(413,842271545871089778),(414,124808731189362),(415,37887480728195765903539943364824760456),(416,113262583857185),(417,11806208973589243486237),(421,6826110546776555733132),(423,134705409843314),(424,16712114290),(426,1080966725309087856),(431,120960709116018),(432,136904365981810),(433,8855301933373747224606),(436,122059884830874),(448,8486367051903113371681),(449,1004408282301333551),(450,127558852329586),(453,279805884528870633537433624608),(454,115462278439071),(455,1040455770481967273),(456,16443416690),(460,14295916658),(463,2039994),(467,968361341193633888),(468,614090803521047506708350033967),(469,74960485190077466081837190),(478,963886882650996851),(484,1121515066619011186),(486,5387070839943407607833),(487,113643491624268673533354039),(489,14161174642),(491,11806425149670160793647),(495,118211661160562),(500,136905641074802),(501,1022573837773095336522956595222),(502,2332724718724998253256490438705158),(503,136351992602781),(504,58034269170230913495998497),(506,13960339591),(507,85772108693537),(509,125359493865611),(513,118211057238130),(515,15436898419),(516,1040449724912582770),(518,58035339135439730027274273),(519,136904365752434),(520,7637789811713487462515),(522,72846304031963840062546089),(523,1049465170840576134),(525,529884280459922632698105167897),(527,113262248288390),(528,977381185167450166),(529,136128400686889749762659555718424179056646),(530,7969808679346279465096),(531,995382389537398817),(532,1026940025743786038),(533,1017928977057505394),(537,443208830377710789114013671453),(538,564567458592767445992035500180),(539,8191322748760469225625),(541,8412683688093565903002),(542,8523422700977024843923),(544,995381289220464673),(546,1121528264047124661),(547,8412584594056007590023),(551,1026919682631098536),(552,7564079388915934544008),(553,1026942225639629000),(554,14966726829),(555,111611974123661),(559,36574286124867380379582496),(560,8117382631936224346265),(564,1017935575871864946),(565,136905037152370),(566,15839436914),(567,71939498950758529460478087),(568,5030587293884141427358741394292790),(571,828762946549137542),(573,5903674260600472608903),(575,247617025176164643819313709072),(576,1121521666105204850),(577,941366135332012048),(578,12550791195),(579,96768768483467),(580,1026938922876452978),(581,1085492868750647441),(582,4868174493749455839422537333293168),(584,15168299178),(585,131955422773392),(586,47153494035810483368894497),(588,74962256293719261088104562),(589,16175104176),(590,113809252499590),(591,9150404801458388541468),(593,968391028141899890),(595,999920074092601458),(596,8412733229337324994674),(598,8412715208892440854642),(599,102814673166450),(600,6899915549564329934963),(602,125358218363022),(603,16644415603),(604,13892771987),(605,9150449851754554531870),(607,8191318250108308570227),(608,74962440720620453369135219),(610,990910127736242230),(611,8412584595154512593049),(612,968383883262181430),(613,16644661368),(616,12618469216075332902937),(619,60149335686491133622616095),(620,8855504605810728960144),(621,102816418201768),(622,1026926829926441120),(623,103370758455351162278961234),(624,136904365719666),(625,118761685311602),(631,1117005969499889721),(635,127003996086386),(638,1121521666105204940),(639,14295474290),(643,810742502202245148),(645,136354006221005),(647,134155586953330),(648,7626485626920758319577906935300162),(649,9187577545776241746090),(651,71939646596776410226499790),(659,1117005970171936825),(667,1933469),(672,842274297670066290),(677,48362899551842422576168988),(680,74962256325246109491781767),(681,16712040562),(686,968389382498336903),(687,1098993770350174322),(688,136904768422002),(689,1121511768487010418),(690,968361891486441614),(691,1826846),(693,34154552728566677006180377),(694,869290946961055897),(695,8338874179505261527154),(698,1080962878159519856),(699,31435871654537908059422734),(700,13208332681418425950255),(701,708163969013848120569928867862),(702,102264782872600),(703,34154552733070276633559054),(704,463043376060961994285355622414),(705,71939572589096243238903976),(706,12618117929806504124441),(707,1121526064889790578),(708,102816619536498),(709,1116998271308333089),(710,10551929459065653248025),(711,75264524642111064458494120),(715,64985629549024475609833505),(718,8191178623677325320289),(719,9150449853955188408377),(722,124257364779122),(723,1121499123834839191),(724,58337496888945382551404692),(726,129755929460851),(738,8855148803290908991518),(741,16711909490),(743,32946918298133546993516578),(745,132506319446221),(751,121509659500714),(752,1004398935513636999),(755,136903694680178),(756,1121520564311597170),(760,136904701296754),(762,127007150391410),(768,111230326025547615587631152),(769,842273197957398643),(771,124259780747437),(773,134155922456690),(774,8486322008206566809616),(775,8855301948774091194429),(777,569519521387309359251695526038),(779,93696068076206599713513494),(781,69520134534379144305754226),(782,102265185525790),(783,1117010367815245913),(784,102816619257970),(785,8412557566960416800882),(786,16711524466),(788,1042382087290659613793833115686),(790,1121512317907263602),(791,64986551913254707258335368),(792,842273747041992818),(793,1103481976277581939),(794,1017936123883069554),(795,102816619380850),(796,842273197487636595),(799,842269348122902642),(800,10588822942266880737311),(801,6899802945829683224716),(802,564565645203929936007949082760),(803,1020099166546597742856454406176),(804,9187505488181733982322),(805,14765432946),(808,5030631862445306618670889816154144),(810,19647110820264355939172366),(812,1121530462198112440),(817,26844479546),(818,36572404390318332344270870),(825,66495384627767990056058912),(826,14499438098204019736582),(827,963870386419859479),(828,14942159955973048975366),(829,15089733908562725388294),(830,594283157027587551196007940235),(831,3449143),(832,34155991687204313848217632),(833,5030428814283527379512238442545182),(834,3547439),(836,136903694557298),(838,113261778665640),(839,549710363109187390622621900896),(840,608052477799702617),(841,3449113),(842,3514649),(843,3547417),(844,1292558934397468686),(845,1004381884895191055),(846,3023151),(849,3514655),(850,3547423),(851,134152969150578),(852,26576044090),(853,102816082608270),(854,125358889885900),(855,102816485294194),(856,842273747646120104),(858,3481903),(860,106114617548960),(863,1589801458478759958),(864,2548015),(866,999917878961684594),(867,3547447),(868,950359589014364275),(869,2629947),(870,14966767670),(873,111611772813446),(875,3547457),(876,3252579),(877,15839174770),(878,16175087821),(879,8191322730618527293575),(880,15052993570294320398402),(881,3285347),(882,12550791327),(883,927825094242934871),(884,3383639),(885,3449175),(886,16624574865262352122691598),(888,122059348205725),(889,105563317993505),(893,3023201),(894,711649014735487006),(896,1035908187906162790),(897,105565599457344),(899,3383655),(900,3449191),(901,1400676665629884454),(903,11142297321521979711530),(904,1080944184179867760),(908,702641815480746012),(909,1026944973747470510),(912,7627032798534148470356282938957846),(913,1116972981198831736),(915,36574286124867380446691360),(916,1026919683100868776),(918,19647258430245742634549270),(919,1035943925054292115),(921,1072180897788982561040507330582),(922,3088727),(924,113262583742497),(926,16175128798),(927,932333094467477639),(930,14765613227),(933,711654513232322590),(936,4827785482884358016825210912997544),(938,102816082485383),(940,122060555935883),(945,515044717463179285298995609736),(947,529900603209273985088075595790),(950,134702725243055),(953,842273747645841542),(954,1810632),(956,1116998272919207993),(959,2039867),(967,1957934),(968,136349643120727),(975,932325396946477086),(979,1080977173151883311),(981,990879889489035411),(983,819735405792378934),(984,990879889489076371),(985,837749804301860922),(987,864771402066083904),(988,299615645461891771489036132384),(990,113259496685702),(991,999917878961627271),(993,869293694867210286),(994,4888650045273050160963861810184224),(996,130857051840685),(998,1121502422235340957),(1000,14899912858),(1003,130873119857255742324334617),(1004,132504104575136),(1005,1121528813870317752),(1006,968372336846889098),(1010,5030631862748276263157399928823977),(1019,1116998822540869784),(1023,12550660235),(1024,4827785482278861670450123669446678),(1042,160950038534037874867708354574),(1050,869290946692645017),(1051,132506654728361),(1056,8855148809891133005857),(1059,14094557338),(1065,105563720744993),(1067,16926990787607296603275286),(1072,125359158403281),(1074,131955220938833),(1075,3383583),(1076,2629919),(1079,6862891410292029530143),(1080,1117019159009239136),(1081,19647258394225192691040270),(1083,102816283811987),(1084,999912930488230030),(1085,710614156725252678529719926816),(1086,106114214764697),(1087,3449209),(1088,8781492448984833540251),(1091,1026940026482163865),(1092,3383599),(1093,36574175471427282584936465),(1094,36574286124865180886564896),(1095,927827291655118879),(1097,708163969013848120577982390304),(1101,16174882992),(1104,1035941176207073319),(1105,14765670607),(1106,1818670),(1109,1026937277300465809),(1112,10551803340134145040398),(1114,11806425149669892284448),(1115,14206428078128464511811598),(1120,105563720646689),(1122,126456320385126),(1123,11437526296992653131814),(1124,999917328803635350),(1125,132502896615563),(1126,14508844018487257410519054),(1127,10551974489564368805902),(1131,29319698112917294823981078),(1132,11437274089914821189654),(1134,132507124908234),(1135,1121523313292009641),(1136,8191196629278802469009),(1138,96723215973969593341706272),(1139,3514721),(1140,2892097),(1141,1121502421430042769),(1142,1292586425543950368),(1144,80273610948704),(1145,120959232483488),(1146,29319845722916825407553568),(1148,968376734893449369),(1149,229),(1150,87420771762222),(1151,8228225255655572308142),(1152,3383607),(1154,14966808749),(1156,1544765462205054998),(1157,594273485621062148359784693807),(1158,71939572589096243238879400),(1159,529900603209179353420405145614),(1166,1117010367546597430),(1167,12654903332112488210463),(1168,1116998272918749241),(1169,824241204979908742),(1170,8191286716664982528139),(1175,12550815883),(1176,711654513232846881),(1177,999901932284985486),(1179,864778549428609088),(1180,116560246309013),(1181,13758849199),(1185,19647258394225192422604814),(1186,118208238706835),(1187,11806758476516061282336),(1191,13208413754460270542886),(1192,2398328957001978265617),(1193,131953878524016),(1194,8781492448984833335435),(1195,14508844000472858901004302),(1196,1080949679992610849),(1197,74962293218737005958398120),(1198,8486340030308973068315),(1201,3481969),(1207,8191327264458348740758),(1208,1116998273120780461),(1210,71939277589826895831220359),(1211,65289669010057027776749704),(1212,102816753819802),(1213,8855148803289835233310),(1214,1693488165703065656),(1215,13872496542762679066649),(1216,55616823422433217888854151),(1218,87421577379936),(1219,36573843362457421347078166),(1220,1116976274834137143),(1221,74962256289203563611160632),(1223,13872496542762075086873),(1224,129754922918058),(1225,7852630109),(1226,130857051578507),(1227,9150310227517561577527),(1228,13893157006),(1229,124258371461295),(1233,13872496541113814548536),(1234,16175087786),(1236,16376537308),(1238,1026942774925672648),(1239,999917328333758611),(1241,19647258430258388293386262),(1243,927828394320977935),(1247,1080969473349263407),(1249,102816283967647),(1254,1040449725315760270),(1255,999917328870465671),(1257,74962293209726508034818248),(1258,100616656593031),(1260,13872496542762007986201),(1261,31435871654542306642878486),(1262,279794096099992167325771186190),(1264,122059885076619),(1265,1080963428250927248),(1267,8486326530506415587462),(1268,151046518514938761147261861910),(1269,7121280982050149761170),(1271,8191075032088930558091),(1275,132506453745868),(1277,136351925076083),(1280,14899847322),(1283,12986944727638752886809),(1285,999917328870744214),(1287,26599578134303431016529942),(1288,122059885224090),(1289,10551929440923711389721),(1292,106114684493969),(1295,564568062428483459448483168406),(1297,8781492448434943303819),(1298,106115221397657),(1300,10551803340134145040406),(1302,4827763193918320661489088323436598),(1303,15973761229),(1306,26599578134303431016497166),(1309,31131869222130632009891854),(1314,55616491349509745386070151),(1320,34155991763778151293124625),(1321,616567892525618061064776859854),(1323,8781668103662005731462),(1325,10551929453568162258970),(1329,14508844018487257410486286),(1332,1121530463808970968),(1334,9187577558973266985127),(1337,1974494),(1338,102815948316811),(1342,36573843362462369485094944),(1346,96718234826095207838384153),(1348,963883578075914329),(1353,125359158263965),(1354,70427898814747242860322966),(1356,1085498367919333552),(1357,8412683683694915084441),(1358,999886538987937931),(1360,12550594707),(1362,8375664084311025746090),(1363,1974492),(1364,1974365),(1368,1892574),(1369,71939498793112199188775054),(1370,15839518923),(1373,1071983720075436198),(1376,1085489570417098953),(1377,29319845686869884500394006),(1379,1974487),(1380,1950157048700657686),(1386,12986944724889504055321),(1389,534854176828936409132123234440),(1390,106113543676046),(1391,71939646596776408078729384),(1393,102266796138550),(1394,12550619275),(1395,711654512695975969),(1398,1121521666105114777),(1400,1802413),(1401,1892567),(1403,1121523865061171353),(1406,16711909557),(1407,205),(1408,1949911),(1412,1121523865061089449),(1417,136353804386393),(1418,1998957),(1419,10551785325185745502233),(1424,12550750367),(1425,53199119357155448965939336),(1426,87971601793166),(1431,1425454),(1432,106394622638942782703140896),(1434,1121528264047395029),(1435,65289410679054060817121415),(1439,15503966415),(1440,8191178615430451503246),(1442,8412715207792929251482),(1443,65289410557456870878118033),(1444,10551929453568162258958),(1446,106115221397649),(1448,869297543158374545),(1452,12987052816778589241376),(1453,15973671119),(1456,1121523315305160857),(1457,1892559),(1459,34155991763778151360233489),(1462,8191178615430451511443),(1467,1026919682631073959),(1469,8191322730068435910791),(1474,1116992773347090489),(1476,4219216619733198953004432920502408),(1478,8781519470032237764750),(1482,869291496448450713),(1483,12550750365),(1486,12550791322),(1488,87421443268750),(1494,106114483200145),(1495,106115020095641),(1496,106114483224721),(1498,990879889489027212),(1499,58034896418080613427060769),(1504,106114483216529),(1510,4827785482278861670450123736801302),(1511,999901932352168093),(1518,98416425255046),(1523,69521425950599287017750662),(1527,8191322753710955905175),(1528,8781438389294415822982),(1529,8006751720834031911056),(1530,71939609680754869359984774),(1531,14831845404),(1532,968376734960574611),(1533,106394622796628697407037472),(1538,842273745968119942),(1542,1049460773398061206),(1546,13557293213),(1547,106115020071065),(1549,1035927976296177703),(1552,999886538786652175),(1556,16376389843),(1557,106114214731921),(1558,810742502202146832),(1559,927843788424183835),(1564,8707890146113576337576),(1566,837768498281513018),(1567,8191142586633432539271),(1568,87971601784979),(1569,71939498793112749145948328),(1572,810742502202261534),(1575,864790096045736000),(1576,824256600088977543),(1579,64987511270063823201181838),(1581,122059348205715),(1582,71939609680763667063554182),(1585,1071958427885191337),(1586,999886538719502471),(1588,65289410570967669760229511),(1591,15168037037),(1595,716157561896435770),(1596,702645114417979425),(1603,968383331963191431),(1610,55617118610871343442477204),(1613,8781690636508918890702),(1615,837756402579759239),(1617,549710667370013839713662861458),(1620,54408008319310178454085665),(1621,132506319184045),(1622,122060555919499),(1623,207),(1624,13577348635934797389872),(1625,111225640025577860217970735),(1627,65289410719586457463455889),(1630,14966849600),(1631,16712040629),(1637,1999089),(1642,1818799),(1646,8892199937224012447774),(1647,9187347845151808798750),(1649,102816485163155),(1651,842269347921715334),(1656,119311374590104),(1658,122056126210131),(1670,74962256325246109491724454),(1672,8191075032089131860107),(1673,8191178615430451511449),(1674,8781713152855103619244),(1675,106115221414045),(1680,6715326496793754263686),(1682,16175038637),(1684,927827295346630689),(1685,124806650757288),(1690,13872496542763753201720),(1693,123615100178952994481725446),(1698,68915671629080378624761991),(1700,68916963067816319242567830),(1708,69823878640316744065187990),(1710,968375087236694151),(1711,4464580488031405129753),(1713,1121521114201645228),(1716,8523413698176957669511),(1720,837768498281513075),(1723,98967590600800),(1726,1035926881885814886),(1729,11437373169657520111647),(1730,3367548648892260790728930442054176270729756678),(1733,11806425149670160719904),(1735,1826912),(1738,8855301948225745174700),(1739,106114617442449),(1742,12550791325),(1743,1040432681274515591),(1746,1532043),(1748,71939609680763667063554191),(1752,16175055023),(1757,13825949811),(1765,1085491767493902508),(1766,14765465781),(1768,6288294709540321106910483858055195),(1769,136902151151776),(1770,1753174),(1773,87421510402190),(1774,1085497268072161446),(1778,122406174417886809864421391),(1784,1071986467243679917),(1785,130855441146029),(1792,11806461178467179749408),(1798,1117005963795832919),(1799,106394622638942783038742560),(1807,1071952929924194439),(1811,9187577548526832779416),(1812,8781492448434943303822),(1814,8781474434036165386382),(1815,136903694655641),(1816,16644530333),(1821,136355347628144),(1827,1826902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140427684710fcd 0x11c62a284c50992 0x6442398ac30f25 0x17b40b587af145a) (w 0x2c43f388470972 0x138c2628531050a 0x151423886c501fe 0x7441fe44718fc6)) (q (w 0xcac36e85d108da 0x10a63f5842883a3 0x2d146ce854511fd 0x1fac5718189087e) (w 0x10a41fc83f30842 0xd1c06e833487e7 0x23c206ec3c10366 0x23e0478095176e))) (q (q (w 0x1eda04ac4950f6d 0xfe600788f1040e 0x326a01dc03b02bd 0xe0c03f415f8ad2) (w 0x29a41a6858e8707 0x108617782e90fb6 0xe4c1c48d630ea1 0x6443d9415f82be)) (q (w 0x15244994191831a 0xfc61f888f08853 0x125626987350c9d 0x1bf225cc91f09a5) (w 0x5c3cb42038406 0x1e540f6875e802f 0x6bc0a58a24898b 0x13362a789248993)))) (q (q (q (w 0x1322263c8fb098d 0x85c0d744c9842e 0x61c47d888700ce 0xc09a813f029a) (w 0x54c5124067809e 0x5360278003026a 0x5340b483150609 0x13c0018135042e)) (q (w 0x5ea0a6c8fb00ce 0xda2032c21700ca 0x14c2644153850a 0xc0d6832080a7) (w 0x124c5f7843882f7 0x14c0bd81b51526 0x7c1418c2b0292 0xf8407a800b05d6))) (q (q (w 0x19447d82170296 0x5340338caf027e 0x61c0278003026a 0x28943ec830480a7) (w 0xc09a821700a6 0x8ea029c8fb009e 0x13f465140658246 0x23ec1fe406791f6)) (q (w 0x52647d8886827f 0x2a006c8fb0019 0x23ec003400b91f6 0x52e47d84fc800f) (w 0x12020a6c8fb13ed 0x23ec430417b91f6 0xbae47d8a92835b 0x126218ac8fb15d9))))) (q (q (q (q (w 0x23ec54d432191f6 0x120647d872887fb 0x26b2249c8fb0959 0x23ec229449991f6) (w 0x12b647d8c4288a7 0x3522264c8fb1a89 0x23ec6ac44f991f6 0x153e47d858689fb)) (q (w 0x30e2244c8fb0911 0x23ec227455b91f6 0xa5647d8294889f 0x188a21dc8fb0875) (w 0x23ec4e9456991f6 0x122e47d848a8ae7 0xcfa2c3c8fb143d 0x23ec559433f91f6))) (q (q (w 0x10d647d84348b1f 0xfea2cac8fb1155 0x23ec13843fb91f6 0x11be47d846e84e3) (w 0x111a2cdc8fb16ed 0x23ec18f444791f6 0x168e47d8648863f 0x23225ac8fb0969)) (q (w 0x23ec38d408d91f6 0x137647d84dc8b57 0x1ab2065c8fb0195 0x23ec24d45c991f6) (w 0xa4647d82908937 0x10f205fc8fb017d 0x23ec0e9443d91f6 0x176e47d864483a7)))) (q (q (q (w 0x12a2182c8fb0609 0x23ec0e844a991f6 0x108647d842083a3 0x28a22eec30f0781) (w 0x794088834310d2 0x50c21181448bcb 0xaec1ad41458896 0x51434a86d507ba)) (q (w 0x1eec03b807906ea 0x704404881b1046 0x24044338103119e 0x25fa0a2c5550ab2) (w 0x305c10c42bb8c56 0x54210cc2170ada 0xe2612283890992 0x126a211c2eb0f55))) (q (q (w 0xddc1ee844b85a6 0xcac2e9808c8993 0x1816657881a8ba7 0x2c02308cb010029) (w 0x166c68646238bde 0x17c42d287c9071e 0xe3e19585f3053a 0x37c2313c5490eb1)) (q (w 0x174c14846458baa 0x47608e831c8523 0x176076841f00b9 0x1743aa85870ce1) (w 0x36ec2f7829d0f92 0x182202ec571080e 0x96c00345718916 0x1d942c6881e84b7)))))) (q (q (q (q (q (w 0xdac16383c28b1b 0xb4c32a836f06ca 0xa7435582cb00e6 0x17bc13182b900fe) (w 0x1dd40ab855a80ff 0x37743118415027e 0x8cc2e881550e7a 0x1afa0aac263195e)) (q (w 0x7b439385550c2a 0x25d20abc3790206 0x64c5bd42c78bda 0x77604181dc86cb) (w 0x308220ac193025e 0x10446dd455b8a8a 0x1984499855b0322 0x36ea208c54500e6))) (q (q (w 0x151449985450132 0x24cc2ad81910822 0x26603985450cc2 0x101a0c8c51b09f1) (w 0x1fe422185ab139a 0x104631180730cc2 0x199c260814b057d 0x16fc2d881a51322)) (q (w 0x10442a286710322 0x136a0c8c443087e 0x31410f82fd014a 0x1c403989b70ec6) (w 0x266c1328406814b 0x3162f786ab17e2 0x99609f84a10931 0x10e40a584b70149)))) (q (q (q (w 0x3034057840b0072 0x2bfc13289b71192 0x3145978099058e 0x6443788073135e) (w 0x295a04cc5450822 0x26411a87bd0bda 0x15142088191135e 0x2b427d81568133)) (q (w 0x2b8c3ca857d0a62 0x4ac09481190a52 0x27ec3d984ab01c2 0x3162a28661073e) (w 0x2f744d785bf078d 0x2c042f687bd083e 0x31604c8545018a 0x1e8c12885dd06b9))) (q (q (w 0x22842ee8dd08257 0x1a14363812b1586 0x29423985570dfe 0x14ac29884271042) (w 0xa2c14b85bf0de2 0x48c00e80ff0786 0x4bc3aa8b2f0fc6 0x4cc039802b1332)) (q (w 0x2bfc2f58099018a 0x6b4651412b8a8a 0x19b40abc51d014a 0x4cc00282970b66) (w 0x2664091801d025e 0x1d5459780730056 0x151457f8099018a 0x55a0c8c12b0312))))) (q (q (q (q (w 0x197432841578312 0x304218842f1b2a 0x2084052821f091e 0x202403889b700e6) (w 0x18e40ab81a503c2 0x2bfc09581890322 0x142a285e30bd6 0x2cbc091801d0266)) (q (w 0xac4cc812f0eaa 0x2c040398099018a 0x31401589991b76 0x104200ec0730132) (w 0x3ba00ec01d1b4a 0xae1ef84eb080a 0x160a038c4a501e5 0xc3c0534099847e))) (q (q (w 0x24042698359092e 0x25f419140a58dd2 0xc3c126832b070a 0x19fc43f835906b6) (w 0x1b14517808c814f 0x3162f5832b0a8a 0x99c2078a730641 0xc20984090282)) (q (w 0x96a001c32b0a8a 0x20430540f38712 0x19bc22a80988257 0x4fc1f4832882af) (w 0x256c54c8407065e 0x14841318261045e 0x32ac11982e9087e 0x175411f88cb0c8a)))) (q (q (q (w 0x31bc01941918cde 0x8bc1e9832700c6 0xcac2a880ed1a1a 0x13c40440338cde) (w 0x44417187e3034b 0x13cc2c988d716ce 0x30bc3a3882d1052 0x9a42a28dd5104e)) (q (w 0x159c2a388650a92 0xcac3f2803283c3 0x7c2a2854703c2 0x151c6dd40339b1e) (w 0x1a32019c03303c3 0xaa46dd81910152 0x375407f81110fc6 0x151c2b3801f0a8a))) (q (q (w 0x1bd455482728153 0x9a405481c110ce 0x152461785670066 0x37546c78547105a) (w 0x2082019c39f0a8a 0x1524134854715aa 0x2082054c5451baa 0x151c054886517f6)) (q (w 0xcc1cf854904d2 0x1bfc35288928153 0x15241348dd50a8e 0x1d920c8c5450066) (w 0xcc2a381910152 0x6462428a5a8153 0x87e2988273107d 0x2d42117ccaf1051))))))) (q (q (q (q (q (q (w 0x78c40a423383be 0x1e940f3883e83c7 0x10fc24c425b8f12 0x9960ca895284c3) (w 0x14133c2b913cd 0x20a2139c0e701c2 0x1cc1668df30886 0xa4c36788671162)) (q (w 0xd3413c859b0686 0x17bc1b3836d06de 0x2cba174c04f102a 0x38419482e904e6) (w 0x200c3d280e901ce 0x20544208789032a 0x254c0c1818d009e 0x116415740e7832a))) (q (q (w 0x1b1407785c91146 0x9ce07480e10a8a 0x87e10f88a31051 0x219c1cf86f510b2) (w 0x1cc139883314b6 0x1e940ca80e902d6 0x99407387ef031a 0x9ce221849881cf)) (q (w 0x20cc2a280ef0056 0x1bd41cf8859043e 0x5ac07381c310ce 0x1e940ca80e901c2) (w 0x63412d8265031a 0x6544a984f70306 0xde40f687268057 0x13b42808859107e)))) (q (q (q (w 0x7b441f40e78a62 0x211c41440e98f4a 0xf020c6c02b07a6 0x151c414421f8676) (w 0xba62df867084cb 0xc3e25a84d70279 0x3ac01582e90a5d 0xf0401583c304ca)) (q (w 0xae0c689530056 0x19ea0c6c6050cf1 0x181437042e98c0a 0xc8e30286748643) (w 0x93a193c6050a21 0x181469d424f8c0a 0xd0e3028d84865f 0x8aa1acc6051bc9))) (q (q (w 0x181400c422b8c0a 0xa9e30282a68033 0x1c421b3c60508fd 0x17c1e143898056) (w 0xe261c4835500bf 0xe24142855d1051 0x19ac15d8858878f 0x20fc2aa853102f6)) (q (w 0x1a7c433887f0dea 0x3fc09181c10ee2 0x138c12d84ed078e 0x5ac1c4804f0fde) (w 0x1e9212dc1890376 0xca212dc25b0326 0x155431586ff1592 0x2164074837901ce))))) (q (q (q (q (w 0x19c3b887a5107e 0x48c097853108a6 0x14a450884ed01fe 0xa14271852f0912) (w 0x1fbc1c4800504b6 0x702073c545009e 0x1a5c15388cf008e 0x262437f86d70d4a)) (q (w 0x19c3f787710aaa 0x3fc09981230a62 0x212424485291422 0xac14285450f96) (w 0x7cc0dd84e309da 0x50c0d18554808f 0x1a7c43386930dea 0xdd40818311162e))) (q (q (w 0x4cc1b6406783e6 0x9840a440e9865a 0x19c3b880af0287 0x11c0b581890f12) (w 0x13b441f80e7102a 0x273c07487ef09c6 0x1e92023c545050a 0x1514110804706ca)) (q (w 0xd5402f8710808f 0x2ea023c02b008e 0x1514362405f8a8e 0x2ee027838280cf) (w 0x1d2a029c00900a5 0x13c4f540e7848e 0x68e2a686de81d3 0x2620c5c18b0819)))) (q (q (q (w 0x13c1d540998bde 0x96e2f98550848f 0x19f2049c5450125 0x2409342a78bde) (w 0x2d2423988ec824f 0xc641ae42bb861e 0xc461428528861f 0x193218cc03708a1)) (q (w 0x15521aac3770c2e 0x1ba447384d319ea 0x3a1b2c6cf0daa 0xde43b2419b8336) (w 0x26c3a3436d905a 0x20d4616409b8112 0x15ba1c1cc170d72 0x7cc3ca43898656))) (q (q (w 0x34ac19b43ab8fea 0xf1e094843c866f 0x97646f839304b9 0x23021f4c50305d5) (w 0x23c2204c2e705ca 0x15c10c440d99c6 0xf9c178840915ce 0x109202bc1df106a)) (q (w 0x4fa10cc123006e 0x21bc3ca440981ee 0x1bc0c480dc8823 0x24c40ef854505e6) (w 0x192c3fb4413809e 0x24c40ef84318a7e 0x16411a44138826 0x284106852f0952)))))) (q (q (q (q (q (w 0x13c2a2817f15ba 0x152a02cc945050a 0x83663c81a3128a 0x16420981f903be) (w 0x1fda02cc41303be 0xbcc21ccd171b9a 0x83402c841303be 0x1660fc81df0826)) (q (w 0xf940f48bad19bd 0x374c65441f99262 0x8360ef88eb1782 0x113c61e817d0785) (w 0x23ac10687cd175a 0x1ba0bec1df00b2 0x1dfc0be420d875a 0x34442cb417d80b2))) (q (q (w 0xbce0ef854503b6 0x5fc050830d0335 0x5f463c820b05e6 0x7b402c81f903be) (w 0xd14194405983be 0x164167417d869a 0x82c2a2868e80b3 0x1341a581268337)) (q (w 0x15140eb81d9074e 0x1640ef817f1a2e 0x31dc4f788f0809b 0x68c2a283ad17f2) (w 0x7d40b68748824f 0x1da40ef804d0f06 0x77c1f3404d80b2 0xd7c0cc84a882db)))) (q (q (q (w 0x15141d6820d0a7e 0xd1c49741d9809e 0xd42068061035e 0xd617b82fd1aee) (w 0x13c0c484b11699 0x1b041ad41f5800a 0xc41e8c1b0e1e 0xd40fa86af0516)) (q (w 0x13c6e9884306f2 0x35dc3ce810305a6 0xbdc17e8769165e 0xd40ec87fc806b) (w 0x13c05881df02da 0x39c311804d00b2 0xd602681e9009a 0x13609180530471))) (q (q (w 0x1efa02ccc2b0069 0x1a411d81b902b6 0x1984254415b8a8a 0x5b60278d2b187a) (w 0x77c1f0839700b2 0xbac0ad41d9806a 0x8ec01b80af1646 0x2324064415b8a8a)) (q (w 0x6d40d782eb02b2 0x1a40ad8053030e 0xf8401a854503b2 0x140c65b40c983be) (w 0x32408c80f10846 0xd45a881df006a 0x48c52240c983be 0x56e119803482b3))))) (q (q (q (q (w 0x2dc0a485431769 0x3d408c862f02c6 0x58c1f481b8816f 0x2dc11e805300c2) (w 0x5b41cb80f502b2 0x1640ef803502b6 0x35da02cc0c905ee 0x2ec42838c4903ce)) (q (w 0xd40ef80591856 0x1641cb826c80b3 0x305c01a4059806a 0x1a05bc05904d2) (w 0xee09184470076 0xd408c80530405 0x80a064c05904d2 0x3d613481870306))) (q (q (w 0xf4010896f027d 0xec036814902c2 0x6cc0dc80f50246 0x9a401a81df0a8a) (w 0x31a201ec0b700b2 0xc12036c5030246 0x12ac1f382030b52 0x10d40b0842d09ca)) (q (w 0x140c03680c901ea 0x77c2a282eb0a7a 0xf402c8269006a 0x30b40f88d76807b) (w 0x1b617f82f919ba 0x2e003800b0405 0x77c08a83e1073a 0x2dc036804f0162)))) (q (q (q (w 0x9a401a803d01e2 0x13454a406d80b2 0x1362828af70742 0x59c27480210089) (w 0x14c03240218a8a 0x2bdc026800b0042 0x2dc0ef85050742 0x9a401a803d01e2)) (q (w 0x48c064402180b2 0x6a44794045806a 0x13643e84db098e 0x15dc1ff828509d5) (w 0x1d416e82510cc2 0x1ff43a480450a8a 0x1e745798871107a 0x9a405b803d009a))) (q (q (w 0x13c05881df006a 0x84036883f00b2 0x8605b81df0f86 0xf9c1ce84d90a6d) (w 0x15c03681df07ca 0xd402c82690042 0x3c1ef84ea8043 0x15942a2873f08ca)) (q (w 0x88404f400f823e 0x7f42a18718807b 0x13ac1fe83df11e2 0x15439f8465001e) (w 0x47c58084370aca 0x77c01a85450042 0x3c2f7803c801f 0x10dc0ef856500aa)))))))) (q (q (q (q (q (q (q (w 0x8458080350a8a 0x111c68b80fc801f 0xd7a01dc0050076 0x335401d809f08c6) (w 0x2c0400788f30c96 0x159402a811f0946 0x1514010843703be 0xe7464a400f806a)) (q (w 0xee06d800d172a 0x159402a873f0939 0x260201ec545086e 0x27c22380071a2e) (w 0x15408f803b007a 0x23cc2a284370aca 0x11042a184f8807b 0x151421b803d0a3a))) (q (q (w 0xd40108baf023e 0x35c201ec00f03be 0xf437286b9106a 0xd40108baf001e) (w 0x1984100400f83be 0xec11a87b30666 0x3c0d18b511782 0x15408f804f175e)) (q (w 0x8421b81df0aca 0x7ea007c0350a8a 0x4bc041800f063a 0x1d34103883c8043) (w 0x117406040359026 0x840ed403b818e 0x8609781df0a8a 0x3c0ef81a30de5)))) (q (q (q (w 0xc640a440218042 0x77c1af83091182 0x8842718021001e 0xbac2818308807b) (w 0x3c42984e3007a 0x2bc175403d8042 0x3c2a2830910a6 0x62403740458042)) (q (w 0x3c429803d0a8a 0x52403581b50042 0x2304429804503be 0xf600780210612) (w 0x4fc003840b12ed 0x30a022c06b00d2 0x59c07b80450f7e 0xdc01e821902c2))) (q (q (w 0xc2442988c10246 0x8400781df0a8a 0x1160078308807b 0x1ff2026c3811079) (w 0x3c46040538756 0xdc18440578042 0xde010800f00ae 0x4fc02bc45b0cd9)) (q (w 0x48c0b080f7015e 0xf44298309006e 0x840ef800f0a8a 0x1514057813f0a7a) (w 0x77c091816101ee 0x844298309006e 0x6b402b4037801e 0xc2401b803d0292))))) (q (q (q (q (w 0x4a010c00f0042 0x214c2a284ab0306 0x2544c24013801e 0x282c09f403782fe) (w 0x7943ca403d8a8a 0x46407740578efa 0x5fc037815280b3 0x3c2a2804503ee)) (q (w 0x122415b8036808b 0x8400781df128a 0x57201bc045023e 0x151401b806f0cc2) (w 0x15c3814037801e 0xfc2022c06f0cc2 0x114429801305b2 0x840078545006e))) (q (q (w 0x190c53a83f08027 0x4c01081df00d2 0x3c46088530612 0x6141e18012806f) (w 0xa84009800f10a6 0x9fc19f40458026 0x6c4006803f0c5e 0x60408c80f10202)) (q (w 0x840ef804507e2 0x230442983090026 0x1c2022c037001e 0xfc09f800d064a) (w 0x60408c80f1168e 0x1ac1f881490bb6 0x230401b804500c2 0x3c0ef830910a6)))) (q (q (q (w 0x75a01bc0130042 0x7ec08f81270316 0x3c0ef854503ee 0x8600980370042) (w 0x1bcc0cd82050605 0xdc01088f9028e 0x3e0ef800f0026 0xea009c7dd1385)) (q (w 0x175c23540218506 0x12ac09484e6806f 0xfe00a839e8077 0x11623988e715a9) (w 0x196a02bc5470ec9 0x158c185852312f2 0x1960cb829480c3 0x151402b84f51ba9))) (q (q (w 0x1db428940699b1e 0xa2437a406b853a 0x1c82036ca0708be 0x1e02038c87f0dd6) (w 0x1634718806d0342 0x20e1ec88210ace 0x36ec03886d10d3e 0x1a405d80d706fe)) (q (w 0x194204ac5470a8a 0x251c2988b2f154e 0x1c441086d100da 0x1a42a3882d06fe) (w 0x151c04a8dbb1012 0x4142b3406d809e 0x2032036ce4700da 0x1b4434f8083002e)))))) (q (q (q (q (q (w 0x36ec00a877900e2 0x1b46ea8677105a 0x15242a3854500d2 0x5426280ac802f) (w 0x152400b83090cc2 0x11cc3e240178a8a 0x1f1402286d480db 0x11633785d10992)) (q (w 0x276431584970abd 0x1f5c377872b0b0a 0x352038c37f065a 0x284c0e283b30342) (w 0x1c9c39584b30d4a 0x182c315864d0836 0x4141bf8001092e 0x1a42a280bb0532))) (q (q (w 0x18ac29f89a88003 0x11cc245888d0152 0x19bc2e8846d0f8a 0x38b4325868c8107) (w 0x1cc29f8af1165e 0x714449898b0ca2 0x19bc082826510f6 0x20c2a385490002)) (q (w 0x5c06b8e4706fe 0x151c2a4879900d2 0x1e62000c04f197a 0x32f42a4854700e2) (w 0x35c02780170002 0xc22000cd8f1c8e 0x402780718a92 0x1441db89088003)))) (q (q (q (w 0x200434f83ff14b6 0x41c337832b014e 0x1ccc392405186f2 0xcac5e640838e56) (w 0x21a40c840958cde 0x436640a7928e 0x25406684d0816f 0x209a028c37900a2)) (q (w 0x18ac66588290b26 0x1fe4041898f0c9e 0x159c1bc854700a2 0x19dc6ea806901ae) (w 0x400b85450a92 0x1444164083816e 0x194459740518a8e 0x114414887b0322))) (q (q (w 0x1a45c28051105a 0x19dc2a38dd5002e 0x20c00085450a92 0x544044001816e) (w 0x20c2a285470002 0x363c2a485470f32 0xc2421880e68003 0x40ef80170a92)) (q (w 0xa74552814e8003 0x12dc2a2815504c6 0x1bac1aa84d2802f 0x1a7c022c87f0cfe) (w 0x6000805680a3 0x21dc23b4083873e 0x3cc0af86b109fa 0x19412e85450cde))))) (q (q (q (q (w 0x301204ac54704ba 0x1a6c09f842f1712 0x9ec4ab863b00e6 0xb6c1268a6d04ee) (w 0x1741c98b2f02a2 0x20a420f88270d1a 0x5340798095088a 0x202415f890519e2)) (q (w 0x4142a381bb0002 0x17604185451c8e 0x18f428c89791c4d 0x256000854515fa) (w 0x6ec48786191469 0x1b544738144816f 0xa8c5978a850d9e 0x20a434680b700e6))) (q (q (w 0xafc1ba8cf104e2 0x1a42a288090fc6 0x44828547020a 0x20c2a38821012a) (w 0x8d202ece4700ba 0x188418585e90d4e 0x41cf80f30d1a 0x9f42b040958a8e)) (q (w 0x2541c9839f02a2 0x20a04ac05d0002 0x20e02e80950b12 0x42a283510579) (w 0x14344bc8658812b 0x1842b184bd0a46 0x18600085450616 0x20a405286cf0339)))) (q (q (q (w 0x20243f1827106ea 0x1842a285a319e2 0x20c2a38069073e 0x1740008e47020a) (w 0x8fc1d2809480d3 0x20c1cf806900c2 0x1c42b3805d0002 0x17401f800080bb)) (q (w 0xb9404c40018a8a 0x402b403f809e 0x5ac6cf8ce68003 0xa7403f80170b0e) (w 0x5e25b8001003e 0x219c3678921128d 0x7c00b891d0322 0x20342a2861f0002))) (q (q (w 0x391c06784f30f3a 0x36ea02bc5490a8e 0x64200bc547002e 0x20243f18dbb00a2) (w 0x1f8a028c547105a 0x151c028805d8222 0x15c000801f002e 0x15242a387991c8e)) (q (w 0x108428b804a802f 0x12e2a2866f0b32 0x1f6c02582a5021d 0x12e0008b610842) (w 0x163c695859b1b51 0x24ec18a8b6100d6 0x5c1cf8547120a 0x400f85450cde))))))) (q (q (q (q (q (q (w 0x19846ce8052802f 0x400f801710a6 0x69c25c40178a92 0x14945ce405191ae) (w 0x7c20387f91336 0x5e00b86610002 0xac2ba8e1f0e21 0x151c00b40538cde)) (q (w 0x8a411382c4802f 0xcc1788a1880af 0x1c2cd8c5c80c3 0x2e006800a80d3) (w 0x362a2866f00d1 0x151400b801503c1 0x24842f28782802f 0xa0400040698fce))) (q (q (w 0x20405c866a80d7 0x2046654071802e 0x19bc17a857080ff 0x5c12085688107) (w 0x96c17a8d68812b 0x14841e985f50462 0x5c195812b01da 0x40198001003e)) (q (w 0x31bc0064099873e 0x151c00f80170656 0x11b404140a58002 0x9642f0809c8107) (w 0x400f80170a8a 0x401980a50a8e 0x14fc32540338132 0x29401980170133)))) (q (q (q (w 0xcac41b814e8067 0x9642a380170a8a 0xcc052c001003e 0xe8c2d08560816f) (w 0x400b8033016e 0x20461483288067 0x18a05bc0170562 0x34ac24083370a42)) (q (w 0x171a05cc0170cde 0x2e414985d9156a 0x400f866f016e 0x121c11882ca816f) (w 0x400f866f05da 0x30670680508177 0x1e942e284f30d05 0x219406087a90f46))) (q (q (w 0x2084060c8c11012 0x1b4c05d80a90a7e 0x1ac12a80ff022e 0x7c05b82a913aa) (w 0x37542a485470002 0x126a035c0330a8a 0x2e4000801f05de 0x2a429f864b15e2)) (q (w 0x3c40db40b7802e 0x30429286d308ae 0x15146ea800100ba 0x2a42a4806b0066) (w 0x13cc33940bb8a8e 0x15ba061c7a90976 0x30400285210332 0x3754061805d0176))))) (q (q (q (q (w 0x230403580330a8a 0x192c57880b90a92 0x219400b80a90a7e 0x151c4108547016e) (w 0x5c2e880828153 0xca2041c001003e 0xa9c11a83d3060e 0x5c122808100e2)) (q (w 0x7a05bc001003e 0x2da05dc00102ae 0x2de05d80b904de 0x1be430789630c01) (w 0x2cdc276855511ea 0x243416882d30052 0x1b6c1a385cd0b6e 0x14543ba817d0652))) (q (q (w 0x1c4040866f0a62 0x2dc04280bb0172 0x32f44298001003e 0x1ac05480830a92) (w 0xa62a38033002e 0x2ec05c80170c95 0x1f9c490843280e3 0xca43fe879d0f06)) (q (w 0x214c03885150052 0x2042a28dd50a92 0x1ac00b80bb0172 0x5c05c80990066) (w 0xa6019806b0176 0x15242a3805d0af5 0x1bfc35285451baa 0x1e8c2c983ce80e3)))) (q (q (q (w 0x21fc03887a90f26 0x15146ea85490dee 0x16dc112852c80e3 0x26600b83d30b72) (w 0x17e425983271059 0x13b402884df08ea 0x14b406d80e10166 0x5c1e985490002)) (q (w 0x21fc2a38e0f0a62 0x1cc0e2869f0dd6 0x18c293876680a3 0x258c30080510b6a) (w 0x151c02e81c50d42 0x1c41e985451baa 0x5c2a48853197a 0xb343cc80730b9a))) (q (q (w 0x4fc20e809918c6 0x19ac33683910bae 0x19bc0388e0f0a62 0x14c2a385451baa) (w 0xbb424382390106 0x400f80a90bc2 0x152400b8cbd10a6 0x1ac05d80290482)) (q (w 0x1a43ce40518066 0x152465e80510ffa 0x14603585451baa 0x14429f82150f61) (w 0xbb42f084870472 0x400f80a90052 0xc542eb854e8053 0x42f380518a12)))))) (q (q (q (q (q (w 0x41ca8053802e 0xe6c05c40638052 0x405d80530746 0xcc014806300a7) (w 0x10ac29186308053 0xce00b82350462 0xcc031c1950c6d 0x5c196829b18a2)) (q (w 0x32019c001003e 0xcac05286070c6a 0x360148547002e 0x15141c782910095) (w 0x151c000801f002e 0x220410f404b8066 0x288c71482e7010a 0x7c00b866f051e))) (q (q (w 0x12c00640698002 0x149c053400d8052 0x400f88090fc6 0xcc2a28dd50a8e) (w 0x14a025c5670052 0x12c014800d0066 0xce2f0863e801b 0x313c4aa85e1062d)) (q (w 0x95c33781f30396 0x62404a88c100d2 0x7c014801710a6 0x12e2a4800d0002) (w 0x1a402580331aed 0x214c0c480951182 0xa400b8549001a 0x2d22006c001003e)))) (q (q (q (w 0x18400f40178c82 0x2e2014c00d0002 0x305c2b68217106a 0xa40068001003e) (w 0x62a2800d002a 0x3612582e90e09 0x191a00fc00114e5 0x2ac2014c2e308fa)) (q (w 0x102407c40338002 0x23419583851576 0x14e2f581d08097 0xe22030c0010ce1) (w 0xcac234839909ee 0x12246ea40698002 0x1c60008cd480d7 0x1984041ccaf0ff1))) (q (q (w 0x17fc15585ce810b 0xdec1be83d51962 0x46d840958b26 0x42ce836a8133) (w 0x40998124814b 0x199c1a78d14814f 0x178c29f83691a4a 0x42fb878b1c76)) (q (w 0x2ce05384888153 0xf6c43981bf06c9 0x124a05bc00102d6 0xb4c0008a011136) (w 0x1a440598dd5016e 0xee41d9816b024a 0x2e60008099165e 0x2a405c8bf7154d))))) (q (q (q (q (w 0x2a60b8816b0132 0xdfc05281210ec9 0xb7c05b40a586de 0xdf40528237165e) (w 0x164c0c68a7d06f6 0x20a441388230f76 0x2cc34880111baa 0x5cc0ba816b024a)) (q (w 0xecc06788210002 0xcc0548caf0772 0x1aa052c083010a 0x26cc035c0ff0222) (w 0x1f8a054c49f0ef6 0x137c37786d71c02 0x1f9a059c44309e6 0x2cc221805d0cca))) (q (q (w 0xc4424b8dd50996 0x2a429f83690a56 0x5c41db83b3014a 0x2140dd816b0106) (w 0x2541ed40a58002 0xb8c34040a98d9e 0x1c459740b388fa 0x2e64f4872c816f)) (q (w 0x42e88ac10ae5 0x20941d883da8177 0x70c43386cf0896 0x1a32060c099165e) (w 0x126c18082fb00fe 0x26459780c1136e 0x29404181bb195e 0x98401e4099810a)))) (q (q (q (w 0xb405384a3015e 0x2cbc410882d0ca2 0x4657828500e2 0x20a44ee88a4807b) (w 0x2a2053c001195e 0x2a6350886712c6 0xa346c586cb0775 0x1aec11b831b0796)) (q (w 0x2a40e0810b06b2 0x1a443dc837b06fa 0x2cbc16d8821005a 0x209c41187bb00e2) (w 0x3754053882d1052 0x20c6578353007a 0x29401980990002 0x24c05d403d810a))) (q (q (w 0x50c3b24093850a 0x3fc08180671416 0xb241bb87f90172 0x19e000828508e2) (w 0x1fe4293805d0171 0x19c6ea8caf0fc6 0x21401e80a5019e 0x208201eccaf1012)) (q (w 0x2024657803d03e6 0x15c00c403d995e 0xb841ee40198d0a 0xe7c01e405786e6) (w 0x372c156849a80bb 0x5ec5294067934a 0x266000828506a2 0x3fc08880c51ba9))))))))) (q (q (q (q (q (q (q (q (w 0x97c2cd40a59b76 0x129c656864b0f7a 0x29e000853f15e2 0x86c020812b15b5) (w 0x219424b836f06da 0x30bc46b8a0f10ae 0x13cc55d824d014e 0x28bc6ea808d027e)) (q (w 0xcac03480530952 0x29441688210bd6 0x1060dd804f1b76 0x14e39b82170705) (w 0x13c3f1839f0081 0x20b2020c001167e 0x142c04640a58dce 0x1ff40378410811b))) (q (q (w 0x10433080010376 0x2a629f842680df 0x20d400582f10959 0x2e0ef86b9182e) (w 0x6f41db83b901a5 0x2be0078dd50222 0x1bb40e383b50d31 0x2084053888e8173)) (q (w 0x1a4517813f1576 0x17ac1958b630082 0x8aa020c04f00de 0x1a32034c2d705aa) (w 0x1a4387406f906a 0x36116800c80d3 0x209a053c16b00d5 0x164c38540c19476)))) (q (q (q (w 0x2284416800d06ba 0x30403c8829104e 0x29c1db839f195e 0x19840ba81730772) (w 0xd7c2da8536801b 0x327c13a40a785d6 0x12a41428a0b014e 0x1040dd804f00d6)) (q (w 0x40888dd501fe 0x208c034406b8cc2 0x1dc41483b5104e 0x228405c835d00f2) (w 0x1a8435a869f0cfe 0x1ac5978caf0382 0x1c4597804f001a 0x32bc3f1400d8082))) (q (q (w 0x36027800d00d3 0x365a029c05304d1 0x6ec029806b83be 0x14e00681ed03e2) (w 0x1184053cc2b1af9 0x3ec4ae853f033e 0x2cbc0578a3b0c1a 0x1040dd81f100a6)) (q (w 0x3c6ea811103be 0x6f40b5804f0162 0x14e1dc83b7001a 0x20f40388a3b165d) (w 0x6f41db83b900a6 0x3c6ea81110082 0x14e027800d0162 0x1ac0f4800b04d1))))) (q (q (q (q (w 0x4fa005c1bb0bde 0x175c03989b700be 0x183429b80b909fe 0x44402081bb04d2) (w 0x13c058800f1baa 0x19840058b2f00a6 0x29a035c00d03e2 0x1e1c29f864b15e2)) (q (w 0x1c602081bb01f6 0x2bc461580070f79 0x14fc2538cad0c96 0x29e00087650f02) (w 0x266409f80cb0831 0x29c43c80af80be 0x1c412880b900e6 0x6ec0f381ed00d6))) (q (q (w 0x3c6ea81110082 0x2cbc029804f0162 0x400686610016 0xabc24180ae80d7) (w 0x2e4039882100ea 0x2c597806b1836 0x2c4088866100a6 0x13c006800f1baa)) (q (w 0xaea005c0410376 0x2a006c4970a62 0x1b6c695404183a6 0x19c24d82ff05f2) (w 0x2c02086610ba2 0x2944d1400b8106 0x20a4413882d06da 0x1ec191868a8083)))) (q (q (q (w 0xd8407580e880a7 0x2c30e406789c2 0x1c60448b8c80d7 0x1d6657800b0f31) (w 0x13e4040811f0fed 0x3a41af83290a76 0xa144a28b010b76 0x1ee000804f0952)) (q (w 0x1c2037cbaf00dd 0xdb46af898b049a 0xfc2f7806f0eca 0x20a441688270b26) (w 0x30ac5d7868c807f 0x1d1c3b2806f9782 0x2cbc4508a511abe 0x1ec6ea84f3007e))) (q (q (w 0x209c414882d0b26 0x32bc0428075009e 0x154a01fccaf1042 0xfc33880670b5e) (w 0x45588001010a 0xfe0278069003e 0xde44458ab11189 0x1d7c3a1839f13f6)) (q (w 0x84433080011006 0x2b401f806b0426 0x41c1f5897e80cf 0x282a035c76506da) (w 0x16ec29784990392 0x425482851602 0x1bdc43f804080e3 0x1c46ea8b130ab2)))))) (q (q (q (q (q (w 0x84c4328211009e 0x19c657803f00ea 0x9ca020c033073e 0x23f424a805f092e) (w 0x375458983a9020e 0x210c3b485ed16b6 0x262c000883f10e2 0x265c1098211009e)) (q (w 0x4558800b0f3a 0x29cc01f8041073e 0x4274400b8002 0x10600084ea807f) (w 0x14aa02fc00108cd 0x429740678002 0x1ee00081d680e3 0x2db2041c0011401))) (q (q (w 0x425340898002 0x29e0008498814b 0x30fa056c0010fa1 0x45f340af8002) (w 0x3060008c648173 0x316a061c00113c1 0x430940c58002 0x3260008a9c818f)) (q (w 0x492065c00104a5 0x401640cd8002 0x34e0008d12805b 0x5e206ac00106d1) (w 0x447040d78002 0x38600087be81b7 0x63a073c0010411 0x418f40e98002)))) (q (q (q (w 0x3b600084be81d7 0x2f3a077c0011681 0x416340f58002 0x3e6000841481ef) (w 0x77207dc0010de1 0x401d40fd8002 0xee15c826a8003 0x1cba04fc2b9013d)) (q (w 0xae456f41018572 0x43e5f88b2e820b 0x2cba08bc2b917e9 0xae44f140af815e) (w 0x48615c861a8233 0x16aa091c2b90565 0xa7c59741258572 0x23e0478b2e824f))) (q (q (w 0x375204dc09b165d 0x32bc3cc412b801e 0x17440ea866c8267 0x51629f84388287) (w 0x34a20a7c1df07ee 0x1bc1d481df028a 0x2c09581df009e 0x2843c0406f80ea)) (q (w 0x77c3a387bd03fa 0x1e02050c1df1882 0x112460a874703fa 0x1bc410814f0142) (w 0x2dc65780750016 0x1a4019839f003e 0xf4099400b809e 0x49405b403d8016))))) (q (q (q (q (w 0xffc4a7406f880e 0x934169817680eb 0x1be0378dba8143 0x1fd445a86290da1) (w 0x164c00583530b3e 0x2022092c251100a 0x2841ee41458016 0xebc36b86c7118e)) (q (w 0x13cc1e78a7d0e56 0x26c1bb8b011baa 0x209c1bb85930166 0x32bc3c781450ff2) (w 0x20a46578821007a 0x23c087409b995e 0x81407280af1882 0x51441081df0016))) (q (q (w 0xd4c0938caf0136 0x23e067878f007a 0x49438783b50399 0x1b3c44482db04a2) (w 0x32bc0378827116a 0x5141bb8829011e 0xebc463409b995e 0x1b5c36387f907ae)) (q (w 0x164c12883cf0e56 0x11ec38040a186ee 0x14fc0bf8627014a 0x77c005803503fe) (w 0x5fc313848c806b 0xac4ac874f0a7e 0x81407280350142 0x5140ef803d040e)))) (q (q (q (w 0x32bc047809b0256 0x20b4657882100de 0x1b45ac4035995e 0x122c05d406d89e6) (w 0x17442368093050a 0x24e0058138811f 0x1061ff80ff0081 0x23e01a806f011d)) (q (w 0x23c6ea806d1041 0xddc36a88e7195e 0xd42e885e30992 0x1a32047c0cf0126) (w 0x45439c807f0602 0x1bc657800b0936 0x15e201ac08f006a 0x2404383835b0082))) (q (q (w 0xf242d1404184a2 0x150c01b406f8c4a 0xd201bc06f062a 0x1cc0064035873e) (w 0x110c25a884700ce 0xd60198034801b 0x1b626488e900d9 0x4ea022c1070089)) (q (w 0x9ec082407f841e 0xcac2f58287070a 0x25c413c859a811f 0x17ea04dc167084a) (w 0x3c41de40a185b6 0x14fc06a81b30986 0x2c02e8132814b 0x2be04f8ba080bb))))))) (q (q (q (q (q (q (w 0x1942059c03508e1 0xa1411080c718ae 0x2cc049802d0262 0x32bc05b805d010a) (w 0x21665780850132 0x2ce65780350fc5 0x164c06088650715 0x20b4328882709e6)) (q (w 0x32bc05b802d0126 0x17405980851baa 0x1761178033073e 0x17602e8caf1041) (w 0x21606b80c9048d 0x3bc02a81ef048d 0x21400581f701a6 0x2c401e81df0196))) (q (q (w 0x1bca02ac03500ba 0x2c400581fb023a 0x15401e803500ba 0x1644050400b873e) (w 0xf606688f0806b 0x51c06580c90799 0x3b202ac1df0de6 0x2a02ec0710202)) (q (w 0x2161d6800b803e 0x2a049c6110015 0xc9400540b387de 0x31e15a800a8177) (w 0x2a064c2970015 0xcec00540cb8542 0x33e0cb800a819b 0x2a06ac1950015)))) (q (q (q (w 0x64c00540d78312 0x3be1e1800a81cb 0x2a078c3c50015 0x21435441018782) (w 0x2160428662820b 0x2a083cb210015 0x2e5c005410f8962 0x4764bc800a822b)) (q (w 0x2a092c6b10015 0x2a8400540c38186 0x316062800a824f 0x2a098c5630015) (w 0xefc00541338b4a 0x4ee2ef800a8273 0x2a090c1210015 0x36c00541238246))) (q (q (w 0x516602800a81b7 0x2a0a7c6030015 0x1ffc005415195ca 0x5561c6800a82a7) (w 0x2a074c0e90015 0x169c00541578f92 0x56e31b800a82b3 0x2a0aec5810015)) (q (w 0xcc4005415f89b6 0x58e310800a82c3 0x2a00ac0150015 0x3d400541678b12) (w 0x5b64e1800a81eb 0x2a0b8c18b0015 0x37400541738a82 0x5d6257800a81bb))))) (q (q (q (q (w 0x2a0bbc4cd0015 0x3cc00541798ee6 0x3e607c800a81e7 0x2a0bdc4290015) (w 0x18c00540fb81f6 0x11e023800a80c7 0x2a032c0650015 0x14fc3a2400b8026)) (q (w 0xf4391401381f6 0x5c60b88984807b 0x45202ac05503ed 0xd141f140138026) (w 0x149c6c1417f866a 0xddc00b41818d8e 0x60e06b8852802f 0x1458085ed0171))) (q (q (w 0x5419a86c901c6 0x16e404840e38202 0x3bc0808335018a 0xddc450857e8123) (w 0x10c3b040c5816e 0x19c45b87750206 0x211c25a844300e6 0x3246278809016e)) (q (w 0x9443cb80910516 0x2dc07187e11026 0x14243b2418581de 0x2d2403984b5057e) (w 0x4fc1b780bd1baa 0x1a8c36780ad116a 0x1c3c2b586b71112 0x2dc16d808304a2)))) (q (q (q (w 0x1dd4021876e817b 0x110c039806701be 0x2f44138847096a 0x38c14580c9089e) (w 0x2dc0c282db0122 0x1e6205ec06901de 0x4fc3ab8043108e 0x222436780ad150a)) (q (w 0xa2c064870f1892 0x61416d80830122 0x2dc05e87930f46 0xd5a021c22f01de) (w 0xc22048c31306e2 0x3c0ef8853014a 0x7c0718043014b 0x1dbc2c882428087))) (q (q (w 0x16442fd40a18142 0x32fc31e85cd0cbe 0x1fa43d680950fe6 0x16c08040ad86de) (w 0x2f6084830e80b7 0x282071c11d07c5 0x173400c80df0e3a 0x2dc1248cbf1026)) (q (w 0xba050c851108a 0x102c01c80ff016a 0x4fc1188a630232 0x137414580cb07c6) (w 0x3bc08e81eb0176 0x20c05b80150202 0xa2c24880c4805f 0x22d436788890582)))))) (q (q (q (q (q (w 0x2154017881306ee 0x2dc120803b0142 0x12d4413403990a2 0x16c01c40a180e6) (w 0x204a01cc7a30142 0x126c42882db01c6 0xe605b803905a6 0x38bc01f80751031)) (q (w 0x1d640a87610292 0x1014043847300bd 0x216427785ed0886 0xf741b78377017e) (w 0x37540f5813f00ea 0x40c08887090d9e 0xbc359888901fe 0x94404182c312ae))) (q (q (w 0xc5415f405f816e 0x1d9441080ab0a4e 0x5441488090ad6 0x1cc00e84b51baa) (w 0xec203808300be 0x17e05b82510482 0x1ea41a48b151961 0x1d63d282490202)) (q (w 0x32fc12185cd0069 0x15fc54284bb0eae 0x1b3c38980750f2e 0x2dc12882c31112) (w 0x12d43cc40358f4a 0x16c02f803500e6 0xd620380430072 0x165409e843b1ba9)))) (q (q (q (w 0x14e4406800d801a 0x26fc404844300ce 0x17e05b82d301c6 0x73c41f800d1051) (w 0xfec2378230801b 0x7ac41485ed0922 0x3442c80171baa 0x94402f82db0056)) (q (w 0xb4c07189bf0072 0x12d43d3400d816e 0x126c071800d00e6 0xb4c05b84070086) (w 0x126c1b1400d806a 0xd4169800d01c6 0xba006c043016e 0x93a00bc015003a))) (q (q (w 0x1dec068816f07a2 0x3ec466887314c6 0x1fa424884430516 0x250c056857e805f) (w 0x6438e87e3005e 0xbe3f787e90672 0xd603984b50fc5 0x2dc00b802f0fc1)) (q (w 0x38c3f0401787e6 0xd400b82d305b6 0x1fb43c9805b0fde 0x90401d8407001a) (w 0x214a006c0b70086 0x77c00a80a901ba 0x8c2006c00d001e 0x354221849101ee))))) (q (q (q (q (w 0x2a9a00bc5ed132a 0xbe2f188dd0a3e 0xb4c145817f0271 0x1ad445082c3058a) (w 0x5400e81c30d42 0x32bc06a816b016e 0x24405e8342806b 0x1eec6c582db00ae)) (q (w 0x20a440488a11046 0x32bc413403980f2 0x9443d382c28077 0x32bc05b803b8076) (w 0x1ad4203802f006a 0x340b58a5b0d42 0x19fc35a86cf0072 0x296c34f86a110ce))) (q (q (w 0xd4657816b016e 0xe6203800d005e 0x70c35086b50075 0xbc01c8dd5003a) (w 0x101c05b8caf006a 0x21a01ac00d02d6 0xfd43cf847312f6 0x1bf42f68443002e)) (q (w 0x1e643d280cf01aa 0x101c00a801d005e 0x5e05b8035001a 0x1734387869d0bf9) (w 0xfd42e1828b08e6 0x1e642f684430922 0xbc37e87a505b6 0x5c3cb80d5019e)))) (q (q (q (w 0x101c05b80350f46 0x360198069001a 0x283a00bc0b30229 0xfb419782e90216) (w 0x14d429984790642 0xbe2798e0f16b2 0x19201ac1a50019 0x3ac20b89231612)) (q (w 0x52c0ac8b35007e 0x741178aff02ba 0xcc01a80b70246 0x33c0774035801a) (w 0x194441040398196 0x6940ae812513aa 0xe401e801d096e 0x3401a80b70246))) (q (q (w 0x324077401d8066 0x7600e822e806b 0x1764578813b0b59 0x49c3de403b8192) (w 0x5e4133800d01e6 0x2dc01c803b01e6 0x6aa01dc033001a 0x1cac2aa86011326)) (q (w 0xfe27986ff0e3a 0x1dc04a86fb005d 0xfc36b80191b16 0xb427980110f72) (w 0x2084416881f0f02 0xb6c41388230f76 0x13c4048017016e 0x74019800d1052)))))))) (q (q (q (q (q (q (w 0x32bc00f87990076 0x340c180a4801b 0x662e080f08023 0x3400780150021) (w 0x4611880ee801b 0x375407c814b0002 0x27a000c00d01ca 0x76592807b0046)) (q (w 0xff46ed8c87013d 0x88c6ea80b7023e 0x20c01c8001003a 0x3405b80e50026) (w 0x4e09780fc8003 0x5540a785bf00c1 0x40405d81010d92 0x7600681510022))) (q (q (w 0x16e465f83350201 0x7400280ef01da 0x340728001099e 0x5e42df80f0803b) (w 0xb605b803900ba 0x394016803501e5 0x133c019801d00c2 0x2c92000c00d0002)) (q (w 0x7603e8ddb00fe 0x27c00881291bb5 0xb60068151016e 0x42000ccaf0001) (w 0x7ec0fb801d01b6 0x2c94011800f01ea 0xbe00681df00f6 0xc2008c1510021)))) (q (q (q (w 0x3409483c70956 0x1f8c43f806a8063 0x239436786d1105a 0x2ba01ac2db0f22) (w 0x1da2004c00901b6 0x1b4442187e7008a 0xb6c3c888e5006a 0x2401580011012)) (q (w 0x3752004c0b7001a 0x2600880090062 0x52449c810f02c9 0x7ac080801b0446) (w 0x376c03d80170106 0x14006812f0026 0x20b401487468037 0x376c03982c11112))) (q (q (w 0xb6c01a80c10236 0x6c6ea88211012 0x3bc1458001016e 0x32bc414800d0012) (w 0x512004c00d01ca 0x2fca00dc0090072 0x940708d5d002e 0x1564544882c804b)) (q (w 0xa2c08340298dfe 0x2082015c6850582 0x25c012802b0052 0x376c03980fd00f6) (w 0x3f443289bf025a 0x2dc00d812d012e 0x3940048001001a 0x3940174001801a))))) (q (q (q (q (w 0x24da004c00d0002 0x2c9404480d300aa 0x34072800903be 0x23643b240018002) (w 0x7c00040099142 0x1bcc07383f88003 0x2c94011808b03f6 0x6e0ef817700f6)) (q (w 0x3401682131289 0x4600080150022 0x43c1f181190669 0x14009804f0202) (w 0x40068011016e 0x40431986688027 0x4009804f0ba2 0x400a8011000a))) (q (q (w 0x6657800d01ca 0x16dc038833d01e1 0x41a886690b6a 0x1a24276890a800b) (w 0xaf433583a50a62 0x409880b706a2 0x3600085f10132 0x34002851d0b95)) (q (w 0x482002c001081e 0x18c04c80f3026e 0x405b803302ce 0x16dc28e80f0801b) (w 0xe9433480c70262 0xd442f386890b96 0x33c40a64011881e 0x17c404c8011000a)))) (q (q (q (w 0x582002c001001a 0x30c09a8bdd0032 0x414284030912 0x11c407f8008801b) (w 0x240405b80010912 0xc40488b50d9e 0x143bc80b7001a 0x2600080470612)) (q (w 0x2bcc69082850171 0x209a004c0090002 0x41436c824b0082 0x405b828508e2) (w 0xc40488b50d9e 0x1de400080470012 0xe05b8309000a 0x135437781810fc5))) (q (q (w 0x27408b824d07fe 0x2dc2f5832b0532 0xea2004cdd50002 0xc24404800d8ca2) (w 0x1c94327882c8023 0x16441ff84d50dd2 0x1c12f83850282 0xcac004813302ae)) (q (w 0x19dc58980110bd6 0x405b80031baa 0x1f12001c0050ef2 0x1d1c416846d0916) (w 0x2c4c404879912a2 0x178c2e88ac70cee 0x405b83090006 0x3a2001c0050ef2)))))) (q (q (q (q (q (w 0xe00180058002 0x4004c0e502b5 0x8c400540118006 0x5d424480c3025e) (w 0x5b2005c0e5050a 0x16f407280710c5a 0x4e030840f0b76 0x4a00cc205028d)) (q (w 0x18a2001c0030002 0x306c41e884310e2 0x194400080b70fce 0x3c45a86d10066) (w 0x202405b8001008e 0x2da009c0030ef2 0xcc1d48019001a 0x37540018809016e))) (q (q (w 0x32bc008801f0026 0x1e7403687a88007 0xf92006c5d10f26 0x143a008c7f702fa) (w 0x5404986690b5e 0x1c9469a882c8027 0xbdc0af40198082 0x641b783e305fa)) (q (w 0x209c009862b0102 0x1b8c1258011043a 0x2dc00b8285010a 0x5404c801f008e) (w 0xc00080930bd6 0xc00a804f08e2 0x17b404940118002 0x2a008c0030022)))) (q (q (q (w 0x54008800b8002 0x403740038006 0xc00080510006 0x4e45080aa8023) (w 0xa1406184e30f79 0x10fc05340178002 0x16400b81490a06 0x5e0018001050a)) (q (w 0x149c00940198066 0x2dc410880905b6 0x6441487991baa 0x32bc3f180110066) (w 0x149c22580128033 0x2b1c6ea80b71012 0x208401980110032 0x1e5c25d800c8027))) (q (q (w 0x2b1c6ea85e30026 0x32bc3f180110032 0xe1c0b38006801b 0x18c01e817313aa) (w 0xcc008800d02c6 0xda003c0030002 0xd02006c0030002 0x214c01380d7096a)) (q (w 0x12a009c0070002 0xc1c28da90042 0x662f580010656 0x9e404d80d902d1) (w 0x4cc6bb801904be 0x2d8c046808f02ae 0xc05b832b0bd6 0x34460800f03be))))) (w 0x400388530286 0x33 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,152),(2,183),(3,12886196256),(4,12282224754),(5,1761439),(6,2039965),(7,1761313),(8,249),(9,12886196288),(10,1753281),(11,15436800206),(12,1040437079253958752),(13,932350686653530145),(14,7896026206101379883147),(15,241),(21,1950146053047443470),(25,231),(38,1035933478015516705),(41,10276976352442360950505478),(88,12214255649),(91,46),(96,87421443252359),(102,98415552807026),(109,87421443268753),(114,1302683),(128,1458330),(149,704545),(161,16174530593),(169,1302667),(184,864778550032515105),(189,10671538318),(241,1080969474289303585),(332,127004197142558),(435,30226687643574785622474768),(487,113643491624268673533354039),(605,9150449851754554531870),(709,1116998271308333089),(834,3547439),(903,11142297321521979711530),(924,113262583742497),(927,932333094467477639),(990,113259496685702),(1065,105563720744993),(1074,131955220938833),(1080,1117019159009239136),(1120,105563720646689),(1201,3481969),(1219,36573843362457421347078166),(1247,1080969473349263407),(1261,31435871654542306642878486),(1432,106394622638942782703140896),(1549,1035927976296177703),(1623,207),(1625,111225640025577860217970735),(1770,1753174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x32cc2ff844d06cd 0x100436184f112c6 0x21c44ed835b130e 0x20e400c804d1836) (w 0x4c0f9837705b6 0x2c446080a30222 0x78c006858b0256 0x2dc00388530286)) (q (w 0x1c3c02480528027 0x44c08686850586 0x164c1e789870e56 0x12ec16d84f304a2) (w 0x1e5c14c879d0f46 0x50c0f180130f1a 0x214c05b800d0b16 0x2c446080a30002))) (q (q (w 0x1600280070256 0x77c00d873f02e1 0x2e0058004800f 0x36c060801d0f79) (w 0x2c072800d8006 0x3340804013800a 0x2cc200cc0e50002 0x5ec039802b0dfe)) (q (w 0x2dc0a980190236 0x21944df80050006 0x440058dd51042 0x2e6578013016e) (w 0x3c06081710019 0x14001800b000e 0xc00580070e72 0x14004801f000a)))) (q (w 0x5c00a40018002 0x65780330002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568373 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4059,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z794,Z1754,Z2897⟩,⟨Z330,(R u82 Z1008 82),Z2040,Z3335⟩,⟨Z513,Z1227,Z2257,Z3769⟩,⟨Z650,Z1415,Z2632,(R Z3949 u39 39)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4105 u39 39) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z827 u112 112),(R u34 Z1803 34),Z2958⟩,⟨Z352,(R u117 Z1069 117),(R u109 Z2091 109),Z3464⟩,⟨Z546,Z1264,(R u109 Z2313 109),Z3849⟩,⟨Z681,Z1439,Z2682,Z3974⟩⟩,⟨⟨⟨Z185,(R Z4138 u112 112),Z185,Z185⟩,(R u82 Z907 82),(R u109 Z1887 109),(R u126 Z3010 126)⟩,⟨Z400,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3575⟩,⟨Z565,(R u18 Z1303 18),(R u126 Z2374 126),Z3901⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u117 Z2745 117),(R Z3999 u112 112)⟩⟩,⟨⟨Z275,Z960,(R u98 Z1950 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u65 Z443 65),Z1200,Z2214,Z3641⟩,⟨Z613,Z1370,(R Z2538 u97 97),Z3925⟩,⟨Z778,(R (R Z1653 u94 94) u95 95),(R u126 Z2799 126),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4067 u39 39),(R u65 Z28 65),(R u65 Z28 65)⟩,Z804,Z1780,(R Z2909 u128 128)⟩,⟨Z334,Z1021,Z2047,Z3352⟩,⟨Z524,Z1232,Z2269,Z3787⟩,⟨(R u109 Z654 109),Z1424,Z2643,Z3957⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4110 u39 39),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z374,(R u18 Z1093 18),(R u109 Z2102 109),Z3489⟩,⟨Z551,Z1271,(R (R u109 Z2325 109) u125 125),Z3861⟩,⟨Z704,Z1444,Z2696,Z3979⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4145,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z914 82),(R u117 (R u109 Z1898 109) 117),(R (R Z3092 u59 59) u64 64)⟩,⟨Z405,Z1167,(R u98 Z2158 98),Z3582⟩,⟨Z593,(R u82 Z1323 82),(R u127 (R u109 Z2424 109) 127),(R Z3909 u112 112)⟩,⟨Z751,Z1501,(R (R u117 Z2751 117) u125 125),Z4006⟩⟩,⟨⟨Z287,Z964,Z2006,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨(R u65 Z450 65),Z1212,(R Z2221 u123 123),Z3716⟩,⟨Z617,(R Z1391 u123 123),(R u98 (R u82 Z2577 82) 98),(R Z3931 u112 112)⟩,⟨Z782,(R (R Z1657 u95 95) u128 128),(R u127 Z2841 127),Z4042⟩⟩⟩,⟨⟨⟨⟨Z88,Z4072,Z88,Z88⟩,Z809,Z1791,(R u61 Z2917 61)⟩,⟨Z341,Z1052,(R Z2059 u112 112),Z3412⟩,⟨Z531,Z1236,(R Z2274 u112 112),Z3823⟩,⟨(R u109 Z659 109),Z1428,Z2647,Z3963⟩⟩,⟨⟨⟨Z159,Z4117,Z159,Z159⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R u126 Z2992 126)⟩,⟨Z383,(R u82 Z1109 82),(R Z2114 u97 97),Z3536⟩,⟨Z557,Z1280,Z2329,Z3869⟩,⟨Z719,(R u61 Z1456 61),(R u117 Z2729 117),Z3985⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4154,(R u65 Z226 65),(R u65 Z226 65)⟩,Z935,(R u98 Z1932 98),Z3111⟩,⟨(R u1 Z417 1),(R Z1181 u95 95),(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨Z598,(R Z1337 u94 94),(R (R Z2456 u47 47) u64 64),Z3915⟩,⟨Z763,Z1514,(R u126 (R u117 Z2781 117) 126),Z4014⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z972 18),Z2010,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z486,Z1216,Z2226,Z3745⟩,⟨Z621,Z1395,Z2594,Z3936⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),(R u127 Z2849 127),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4077,(R u1 Z102 1),(R u1 Z102 1)⟩,Z817,(R Z1796 u97 97),(R u61 Z2931 61)⟩,⟨Z345,(R u117 Z1059 117),Z2067,Z3445⟩,⟨Z542,Z1251,(R u109 Z2306 109),Z3830⟩,⟨Z665,Z1433,Z2678,(R Z3969 u39 39)⟩⟩,⟨⟨⟨Z174,(R Z4133 u112 112),Z174,Z174⟩,(R u82 Z901 82),Z1850,(R u126 Z2998 126)⟩,⟨Z393,Z1129,(R u34 Z2135 34),Z3543⟩,⟨Z561,Z1288,(R u126 (R u109 Z2361 109) 126),Z3896⟩,⟨(R Z723 u94 94),(R u61 Z1467 61),(R u117 Z2736 117),Z3991⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,Z950,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1190,Z2200,Z3620⟩,⟨Z605,(R (R Z1364 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3920⟩,⟨(R Z774 u95 95),(R (R Z1629 u31 31) u64 64),(R u126 (R u117 Z2788 117) 126),(R Z4025 u112 112)⟩⟩,⟨⟨Z317,(R u82 Z998 82),Z2028,Z3325⟩,⟨(R Z507 u66 66),Z1223,Z2239,Z3761⟩,⟨Z645,Z1404,(R (R Z2620 u55 55) u59 59),Z3942⟩,⟨Z790,(R u98 Z1739 98),Z2878,(R Z4053 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,Z795,(R Z1769 u39 39),Z2898⟩,⟨Z331,(R u82 Z1009 82),Z2041,Z3337⟩,⟨Z518,Z1228,Z2258,Z3771⟩,⟨(R u109 Z651 109),Z1418,Z2633,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4106 u39 39),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z829 u112 112),(R u34 Z1812 34),(R (R Z2959 u123 123) u125 125)⟩,⟨Z353,Z1070,Z2093,Z3465⟩,⟨Z547,Z1265,(R u109 Z2315 109),Z3854⟩,⟨Z690,Z1440,Z2690,Z3975⟩⟩,⟨⟨⟨Z187,(R Z4139 u112 112),Z187,Z187⟩,(R u82 Z909 82),(R u117 (R u109 Z1892 109) 117),Z3015⟩,⟨Z401,(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),Z3577⟩,⟨Z588,(R u18 Z1305 18),(R u126 Z2375 126),Z3902⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R u117 Z2747 117) u125 125),(R Z4000 u112 112)⟩⟩,⟨⟨Z277,Z961,Z2000,(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨(R u65 Z446 65),Z1202,(R Z2217 u123 123),Z3642⟩,⟨Z614,Z1381,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z779,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 (R u117 Z2834 117) 127),(R Z4038 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4068,(R u65 Z29 65),(R u65 Z29 65)⟩,Z805,Z1781,(R Z2910 u128 128)⟩,⟨Z335,Z1023,Z2053,Z3384⟩,⟨Z525,Z1233,(R Z2270 u112 112),Z3789⟩,⟨Z656,Z1425,(R Z2644 u123 123),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4111 u39 39),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2965⟩,⟨Z377,(R u18 Z1094 18),(R u109 Z2103 109),Z3491⟩,⟨Z554,Z1273,(R (R u109 Z2326 109) u125 125),Z3864⟩,⟨Z710,Z1446,Z2697,Z3982⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4146,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u1 Z411 1),(R Z1177 u95 95),(R u98 Z2160 98),Z3589⟩,⟨Z594,(R u82 Z1328 82),(R u127 Z2425 127),Z3911⟩,⟨Z752,Z1502,(R (R u117 Z2752 117) u125 125),Z4009⟩⟩,⟨⟨Z288,Z965,Z2007,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨(R u65 Z452 65),Z1213,(R Z2222 u123 123),Z3719⟩,⟨Z618,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),(R u127 (R u117 Z2843 117) 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4073,(R u1 Z89 1),(R u1 Z89 1)⟩,Z811,Z1792,(R u61 Z2918 61)⟩,⟨Z342,(R u117 Z1053 117),(R Z2061 u112 112),Z3434⟩,⟨Z532,Z1239,(R Z2275 u112 112),Z3826⟩,⟨(R u109 Z660 109),Z1429,Z2652,Z3964⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4120,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z2994⟩,⟨Z384,(R u82 Z1114 82),(R u34 Z2122 34),Z3539⟩,⟨Z558,Z1282,Z2342,Z3870⟩,⟨(R Z720 u94 94),(R u61 Z1457 61),(R u117 Z2730 117),Z3986⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,Z936,(R u98 Z1936 98),Z3112⟩,⟨(R u1 Z421 1),Z1182,(R (R Z2193 u47 47) u59 59),Z3617⟩,⟨Z599,Z1341,(R Z2457 u47 47),Z3916⟩,⟨(R Z771 u95 95),Z1606,(R u117 Z2782 117),Z4017⟩⟩,⟨⟨Z300,(R u18 Z982 18),Z2011,Z3317⟩,⟨Z489,Z1217,Z2229,Z3756⟩,⟨Z630,Z1399,(R (R Z2615 u55 55) u59 59),Z3937⟩,⟨Z787,(R u98 Z1735 98),(R u127 Z2850 127),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4079 u39 39),(R u65 Z115 65),(R u65 Z115 65)⟩,Z820,(R Z1798 u97 97),Z2946⟩,⟨Z346,Z1063,Z2068,Z3449⟩,⟨Z543,Z1259,(R u109 Z2307 109),Z3831⟩,⟨Z671,Z1436,Z2679,Z3970⟩⟩,⟨⟨⟨Z175,(R Z4134 u112 112),Z175,Z175⟩,(R u82 Z902 82),(R u109 Z1880 109),(R u126 Z3003 126)⟩,⟨Z395,Z1135,(R u34 Z2137 34),Z3560⟩,⟨Z562,(R u18 Z1296 18),(R u126 (R u109 Z2363 109) 126),Z3897⟩,⟨Z724,(R Z1468 u31 31),(R u117 Z2738 117),(R Z3993 u39 39)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4165,(R u65 Z237 65),(R u65 Z237 65)⟩,Z951,(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1191,Z2203,Z3632⟩,⟨Z607,(R (R Z1366 u31 31) u59 59),Z2488,Z3921⟩,⟨(R Z775 u95 95),(R (R Z1630 u31 31) u64 64),(R u126 Z2793 126),Z4030⟩⟩,⟨⟨(R Z322 u39 39),(R u82 Z999 82),Z2029,Z3327⟩,⟨(R Z509 u66 66),Z1224,Z2242,Z3762⟩,⟨Z646,Z1407,Z2621,Z3944⟩,⟨Z791,(R u98 Z1742 98),(R (R Z2881 u55 55) u64 64),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z796,Z1777,(R Z2906 u128 128)⟩,⟨Z332,(R u82 Z1011 82),Z2043,Z3339⟩,⟨Z519,Z1230,Z2259,Z3774⟩,⟨Z652,Z1421,(R Z2641 u123 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4107 u39 39),(R u65 Z126 65),(R u65 Z126 65)⟩,Z830,(R u34 Z1814 34),(R (R Z2960 u123 123) u125 125)⟩,⟨Z360,(R u18 Z1081 18),Z2094,Z3467⟩,⟨Z548,Z1267,(R u109 Z2317 109),Z3858⟩,⟨Z701,Z1441,Z2691,Z3977⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4141,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z910 82),(R u109 Z1893 109),Z3071⟩,⟨Z402,(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3578⟩,⟨Z590,(R u82 Z1316 82),(R u127 (R u109 Z2420 109) 127),Z3903⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1498 u94 94) u125 125),(R (R u117 Z2748 117) u125 125),Z4003⟩⟩,⟨⟨Z281,Z962,Z2003,(R u126 Z3220 126)⟩,⟨(R u65 Z447 65),Z1210,Z2218,Z3691⟩,⟨Z615,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z3928 u39 39)⟩,⟨Z780,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 Z2837 127),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4070 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z806,Z1789,(R Z2911 u128 128)⟩,⟨Z336,Z1025,Z2056,Z3395⟩,⟨Z528,Z1234,(R Z2271 u112 112),Z3792⟩,⟨(R u109 Z657 109),Z1426,(R Z2645 u123 123),Z3961⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4112 u39 39),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),Z2968⟩,⟨Z378,(R u82 Z1103 82),Z2106,Z3495⟩,⟨Z555,Z1274,(R (R u109 Z2327 109) u125 125),Z3866⟩,⟨Z715,Z1447,Z2699,Z3983⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,Z917,(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z414 1),(R Z1179 u95 95),(R u98 Z2161 98),Z3613⟩,⟨Z595,(R u82 Z1329 82),(R u127 Z2427 127),Z3912⟩,⟨Z754,Z1503,Z2753,Z4010⟩⟩,⟨⟨Z293,Z966,Z2008,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z455,Z1214,Z2223,Z3722⟩,⟨Z619,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨Z784,(R u34 (R u1 Z1668 1) 34),(R u127 (R u117 Z2846 117) 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4075,(R u1 Z92 1),(R u1 Z92 1)⟩,Z814,(R Z1794 u97 97),(R u61 Z2919 61)⟩,⟨Z343,Z1057,(R Z2062 u112 112),Z3437⟩,⟨Z539,Z1247,(R u109 Z2303 109),Z3828⟩,⟨(R u109 Z663 109),Z1430,Z2655,Z3965⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4121,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),Z2995⟩,⟨Z387,(R u82 Z1115 82),(R u34 Z2126 34),Z3540⟩,⟨Z559,Z1285,Z2344,Z3881⟩,⟨(R Z721 u94 94),(R u61 Z1465 61),(R u117 Z2732 117),Z3987⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4156,(R u65 Z231 65),(R u65 Z231 65)⟩,Z948,(R u98 Z1937 98),Z3113⟩,⟨(R u1 Z424 1),Z1186,(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨Z600,Z1349,(R (R Z2458 u47 47) u64 64),Z3918⟩,⟨Z772,Z1617,(R u117 Z2783 117),Z4019⟩⟩,⟨⟨Z308,(R u18 Z984 18),Z2025,Z3319⟩,⟨Z497,Z1218,Z2230,Z3758⟩,⟨Z632,Z1400,(R (R Z2616 u55 55) u59 59),Z3938⟩,⟨Z788,(R u98 Z1736 98),(R u127 Z2852 127),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4085 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z825 u112 112),Z1799,Z2947⟩,⟨Z348,(R u117 Z1064 117),Z2080,Z3460⟩,⟨Z544,Z1260,(R u109 Z2309 109),Z3832⟩,⟨Z677,Z1437,Z2680,(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z176,(R Z4135 u112 112),Z176,Z176⟩,(R u82 Z903 82),(R u117 Z1881 117),(R u126 Z3004 126)⟩,⟨Z396,(R Z1150 u31 31),(R u98 Z2145 98),Z3561⟩,⟨Z563,(R u18 Z1297 18),(R u109 Z2364 109),Z3899⟩,⟨Z726,Z1490,(R u117 Z2739 117),(R Z3994 u39 39)⟩⟩,⟨⟨(R u65 Z238 65),Z952,(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z440 65),Z1192,Z2205,Z3635⟩,⟨Z610,(R (R Z1367 u31 31) u59 59),(R Z2513 u53 53),Z3923⟩,⟨(R Z776 u95 95),(R (R Z1631 u31 31) u64 64),(R u126 Z2794 126),Z4032⟩⟩,⟨⟨Z328,(R u82 Z1000 82),Z2031,Z3328⟩,⟨(R Z510 u66 66),Z1225,Z2252,Z3763⟩,⟨Z647,Z1412,Z2626,Z3945⟩,⟨Z792,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2883 u55 55) u64 64),(R Z4056 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,Z1778,(R Z2907 u128 128)⟩,⟨Z333,(R u82 Z1012 82),Z2044,Z3341⟩,⟨Z522,Z1231,Z2265,Z3784⟩,⟨(R u109 Z653 109),Z1423,(R Z2642 u123 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u39 39),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z372,(R u18 Z1087 18),(R u109 Z2096 109),Z3488⟩,⟨Z550,Z1268,(R (R u109 Z2323 109) u125 125),Z3860⟩,⟨Z702,Z1442,Z2693,Z3978⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4142,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z912 82),(R u117 Z1894 117),Z3091⟩,⟨Z404,Z1156,(R u98 Z2157 98),Z3579⟩,⟨Z592,(R u82 Z1322 82),(R u127 (R u109 Z2422 109) 127),(R Z3906 u39 39)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),(R (R u117 Z2750 117) u125 125),Z4004⟩⟩,⟨⟨Z282,Z963,Z2005,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u65 Z449 65),Z1211,(R Z2219 u123 123),Z3706⟩,⟨Z616,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨Z781,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 Z2840 127),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4071,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z808,Z1790,Z2912⟩,⟨Z340,Z1051,(R Z2058 u112 112),Z3397⟩,⟨Z530,Z1235,(R Z2272 u112 112),Z3813⟩,⟨Z658,Z1427,(R Z2646 u123 123),Z3962⟩⟩,⟨⟨⟨Z139,(R Z4115 u112 112),Z139,Z139⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),(R Z2990 u62 62)⟩,⟨Z382,(R u82 Z1108 82),(R u109 Z2109 109),Z3496⟩,⟨Z556,Z1277,(R (R u109 Z2328 109) u125 125),Z3868⟩,⟨(R Z718 u94 94),(R u61 Z1454 61),(R u117 Z2727 117),Z3984⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4150,(R u65 Z225 65),(R u65 Z225 65)⟩,Z924,(R u34 Z1923 34),(R (R Z3096 u59 59) u64 64)⟩,⟨(R u1 Z415 1),(R Z1180 u95 95),Z2170,Z3614⟩,⟨Z597,(R u82 Z1334 82),(R u127 Z2428 127),Z3914⟩,⟨Z757,Z1512,(R (R Z2778 u53 53) u62 62),Z4012⟩⟩,⟨⟨(R Z296 u66 66),Z967,Z2009,(R u127 Z3260 127)⟩,⟨(R Z484 u2 2),Z1215,Z2224,Z3724⟩,⟨Z620,Z1394,(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z785,(R u34 (R u1 Z1669 1) 34),(R u127 (R u117 Z2847 117) 127),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4076,(R u1 Z100 1),(R u1 Z100 1)⟩,Z815,(R Z1795 u97 97),Z2922⟩,⟨Z344,(R u117 Z1058 117),Z2064,Z3439⟩,⟨Z541,Z1248,(R u109 Z2304 109),Z3829⟩,⟨(R u109 Z664 109),Z1432,Z2665,Z3966⟩⟩,⟨⟨⟨Z172,Z4122,Z172,Z172⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R u126 Z2997 126)⟩,⟨Z391,(R u82 Z1121 82),(R u34 Z2134 34),Z3542⟩,⟨Z560,Z1286,(R (R Z2354 u45 45) u62 62),Z3895⟩,⟨(R Z722 u94 94),(R u61 Z1466 61),(R u117 Z2733 117),Z3988⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,Z949,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z426 1),Z1189,(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨Z604,(R (R Z1363 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3919⟩,⟨(R Z773 u95 95),(R (R Z1628 u31 31) u64 64),(R u126 (R u117 Z2787 117) 126),(R Z4022 u39 39)⟩⟩,⟨⟨Z314,(R u82 Z997 82),Z2026,Z3321⟩,⟨Z498,Z1222,Z2233,Z3760⟩,⟨(R Z643 u45 45),Z1401,(R (R Z2619 u55 55) u59 59),Z3940⟩,⟨Z789,(R u98 Z1737 98),Z2859,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4103 u39 39),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z826 u112 112),(R u34 Z1800 34),Z2948⟩,⟨Z349,(R u117 Z1065 117),(R Z2089 u45 45),Z3463⟩,⟨Z545,Z1262,(R u109 Z2311 109),Z3848⟩,⟨Z679,Z1438,Z2681,Z3973⟩⟩,⟨⟨⟨Z184,(R Z4137 u112 112),Z184,Z184⟩,(R u82 Z906 82),(R u117 (R u109 Z1886 109) 117),Z3007⟩,⟨Z399,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3572⟩,⟨Z564,(R u18 Z1299 18),(R u126 (R u109 Z2365 109) 126),Z3900⟩,⟨Z735,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u117 Z2742 117),Z3996⟩⟩,⟨⟨(R u65 Z239 65),Z953,(R u98 Z1948 98),(R Z3123 u128 128)⟩,⟨(R u65 Z441 65),Z1197,Z2211,Z3639⟩,⟨Z612,Z1369,(R u117 Z2525 117),Z3924⟩,⟨Z777,Z1649,Z2795,Z4034⟩⟩,⟨⟨Z329,(R u82 Z1007 82),(R Z2033 u39 39),Z3333⟩,⟨Z512,Z1226,Z2253,Z3764⟩,⟨(R u109 Z648 109),Z1413,Z2627,Z3946⟩,⟨Z793,Z1746,(R (R Z2884 u55 55) u64 64),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

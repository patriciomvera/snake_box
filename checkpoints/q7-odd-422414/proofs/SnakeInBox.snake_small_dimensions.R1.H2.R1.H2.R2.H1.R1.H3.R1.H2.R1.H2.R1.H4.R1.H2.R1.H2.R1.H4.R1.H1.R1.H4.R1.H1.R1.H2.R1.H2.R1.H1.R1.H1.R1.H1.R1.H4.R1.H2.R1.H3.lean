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
private def s2568235 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416524455) (lf 132505178546321) (lf 3522871)) (node (lf 7600770206283894702214) (lf 132503030849681) (lf 14967005387) (lf 13825605648)) (node (lf 84628054252200188107210772) (lf 106115288719541) (lf 136904835670185) (lf 15369355310)) (node (lf 18144022470673) (lf 127008023060679) (lf 2007157) (lf 18144022470673))) (node (node (lf 13355835527) (lf 102816082649227) (lf 6241820755) (lf 3342661)) (node (lf 1812111379) (lf 92487031301390908245950482) (lf 14832803997) (lf 15369175064)) (node (lf 1269787) (lf 9150449853405433594024) (lf 130857723052202) (lf 12483035194)) (node (lf 53328528744465) (lf 14564335817) (lf 1693419987324829752) (lf 53328528744465))) (node (node (lf 10403045515) (lf 26941189349415) (lf 1540279456911376406) (lf 3228003)) (node (lf 99516339658901) (lf 7852204085) (lf 860261) (lf 10603487262)) (node (lf 102815008776331) (lf 1532077) (lf 1958119) (lf 1687619)) (node (lf 811043) (lf 1663115) (lf 3293443) (lf 811043))) (node (node (lf 87420906365067) (lf 62125695688745) (lf 66526963769417) (lf 3424633)) (node (lf 118208171548823) (lf 100617327796375) (lf 131407143526567) (lf 12215148598)) (node (lf 18144022454287) (lf 12953460897) (lf 1085498367919390896) (lf 16107044960)) (node (lf 1368103) (lf 8191291231262545068174) (lf 3522847) (lf 1368103)))) (node (node (node (lf 1335431) (lf 11879653513) (lf 1080978823360086160) (lf 3350935)) (node (lf 82209907429036952849072140) (lf 132504104607913) (lf 122060556353738) (lf 131951059927056)) (node (lf 101715631349911) (lf 106115288719513) (lf 9150666052578913616040) (lf 13825916982)) (node (lf 35736342749209) (lf 127007486173319) (lf 136905641320661) (lf 35736342749209))) (node (node (lf 84122371432583) (lf 6862972516324592599178) (lf 14564368595) (lf 3359063)) (node (lf 10403094675) (lf 133602945179827) (lf 1826975) (lf 136349643374616)) (node (lf 32437673615371) (lf 3959840795) (lf 1974509) (lf 131953878499386)) (node (lf 88521357631633) (lf 14564270217) (lf 136905574121656) (lf 88521357631633))) (node (node (lf 13624369291) (lf 1360113478899417102) (lf 118211661586583) (lf 3457383)) (node (lf 17044108140563) (lf 16443154611) (lf 1941733) (lf 102265185058846)) (node (lf 12550627467) (lf 12953428125) (lf 16040911023) (lf 1876174)) (node (lf 1859747) (lf 14832738507) (lf 3482023) (lf 1859747))) (node (node (lf 96216999387271) (lf 35737416605713) (lf 136903762043081) (lf 3219847)) (node (lf 100615985488019) (lf 828762948696850582) (lf 1071984270166769830) (lf 1687587)) (node (lf 1288047087694561294) (lf 811075) (lf 7852679267) (lf 16108003440)) (node (lf 127005338443943) (lf 1712209) (lf 3326245) (lf 127005338443943)))) (node (node (node (lf 89070240874630) (lf 15637749897) (lf 133605092925651) (lf 3506497)) (node (lf 97316510998665) (lf 8855234388183685070992) (lf 122059885199514) (lf 86871619387416)) (node (lf 119307817394325) (lf 136901614297241) (lf 15906660523) (lf 126456051843126)) (node (lf 53330676293663) (lf 1035945575462789254) (lf 16712114389) (lf 53330676293663))) (node (node (lf 110511187370119) (lf 15906218155) (lf 16443449557) (lf 3244381)) (node (lf 12013723795) (lf 133603213631667) (lf 1585320401323098144) (lf 102265050841116)) (node (lf 10671595675) (lf 12550824091) (lf 1941677) (lf 117660629778496)) (node (lf 88521223381137) (lf 13893214411) (lf 25368084538) (lf 88521223381137))) (node (node (lf 112709673787531) (lf 792729753094504590) (lf 999917878962077846) (lf 3457393)) (node (lf 47830836371475) (lf 2007221) (lf 1612345848116297766) (lf 10603986974)) (node (lf 10477894764999764770828) (lf 1417373) (lf 1657386792527921200) (lf 16644685944)) (node (lf 1482915) (lf 15906513101) (lf 3490073) (lf 1482915))) (node (node (lf 113811198713999) (lf 106114751783085) (lf 136903761928345) (lf 83572547584016)) (node (lf 118208171532423) (lf 35737953558553) (lf 66528037642281) (lf 1876131)) (node (lf 720663361889681550) (lf 1876169) (lf 7718199347) (lf 133056342933606)) (node (lf 100617059360903) (lf 53331750363153) (lf 3506479) (lf 100617059360903)))) (node (node (node (lf 10134560903) (lf 96218878664843) (lf 14430134419) (lf 3195205)) (node (lf 7674638247921714299016) (lf 1466419) (lf 1567303803253391388) (lf 105563317338136)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 16040681643) (lf 105565599039546)) (node (lf 35736342732817) (lf 5436416009) (lf 66527500640313) (lf 35736342732817))) (node (node (lf 900812294115631238) (lf 1417357) (lf 16443416725) (lf 3473761)) (node (lf 14161436819) (lf 8929043885775664726162) (lf 13060808269526108487714) (lf 15369207836)) (node (lf 10537361547) (lf 12953542829) (lf 1974511) (lf 126456722931776)) (node (lf 864779649745649816) (lf 13758980235) (lf 16376496348) (lf 864779649745649816))) (node (node (lf 1171471) (lf 1071953480082833550) (lf 53332287348761) (lf 3309941)) (node (lf 100615582834835) (lf 1396146674501730326) (lf 128108608643239) (lf 131951999451166)) (node (lf 10805813397) (lf 175926222979104) (lf 132507057856689) (lf 133055269191766)) (node (lf 1482925) (lf 8707854109071898132620) (lf 3408159) (lf 1482925))) (node (node (lf 96217938911367) (lf 97318524493969) (lf 14967087315) (lf 95667175669776)) (node (lf 7895918115861830975622) (lf 66524816023605) (lf 136904835915977) (lf 16644333688)) (node (lf 999887088878010510) (lf 1630279) (lf 134156727894226) (lf 136355683172466)) (node (lf 6715398561535624495238) (lf 132505178595529) (lf 3359031) (lf 6715398561535624495238))))) (node (node (node (node (lf 9518817198302440800262) (lf 11342766217) (lf 1080978823360118984) (lf 3211577)) (node (lf 7600842263877932630150) (lf 106114751766673) (lf 14967005339) (lf 9664462864)) (node (lf 84628054252200188107210760) (lf 101717107974297) (lf 9150666052579048063144) (lf 131953073193006)) (node (lf 35736342749213) (lf 118210990497927) (lf 66528306159701) (lf 35736342749213))) (node (node (lf 11208417415) (lf 12550791339) (lf 7852499029) (lf 3211591)) (node (lf 3422724115) (lf 92487031319405306755432466) (lf 14832738461) (lf 126454038577176)) (node (lf 17044376608779) (lf 9150449853405299277976) (lf 129757540335786) (lf 12483076154)) (node (lf 53330676293657) (lf 15638077641) (lf 136905641238745) (lf 53330676293657))) (node (node (lf 11476787339) (lf 26941189316623) (lf 1540278906820018198) (lf 3342691)) (node (lf 954862087519248530) (lf 12416622771) (lf 958565) (lf 10940039198)) (node (lf 10671579275) (lf 1532061) (lf 1958095) (lf 14362984534)) (node (lf 1368227) (lf 6241787981) (lf 3326211) (lf 1368227))) (node (node (lf 96216999387275) (lf 35737416622097) (lf 66526963769369) (lf 3449251)) (node (lf 100615582834823) (lf 828762948696850582) (lf 1071984270166999238) (lf 12483584058)) (node (lf 17044242358287) (lf 106115221553312) (lf 1085498367650955440) (lf 16241279072)) (node (lf 56628540203047) (lf 8781587041621250719886) (lf 3178789) (lf 56628540203047)))) (node (node (node (lf 1204363) (lf 15637815465) (lf 1728595) (lf 3375425)) (node (lf 114908697059469) (lf 132503030800529) (lf 122060556353690) (lf 133050571571216)) (node (lf 119307817394327) (lf 136902151184567) (lf 16040960227) (lf 117659958689846)) (node (lf 53328528793625) (lf 127008023044231) (lf 136905641320629) (lf 53328528793625))) (node (node (lf 92918464454791) (lf 11879686315) (lf 14832804051) (lf 3424599)) (node (lf 12013707411) (lf 133603213615283) (lf 14967038159) (lf 86871887822876)) (node (lf 87421711769747) (lf 3959775259) (lf 16175177933) (lf 136351925076026)) (node (lf 88521357598865) (lf 15638012041) (lf 136905573990584) (lf 88521357598865))) (node (node (lf 13624500363) (lf 1360113478899384334) (lf 122609976533143) (lf 3539303)) (node (lf 30238650343447) (lf 1515701) (lf 2007269) (lf 105563719991326)) (node (lf 6862900449933387776138) (lf 1581229) (lf 16040714415) (lf 15436726374)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 3514795) (lf 10773348927599370633250))) (node (node (lf 113809185431687) (lf 62126769446957) (lf 119311441666201) (lf 3244411)) (node (lf 118208171532435) (lf 101167352037526) (lf 1071983720075411622) (lf 1687715)) (node (lf 1288046537603203086) (lf 11953940565911115726914) (lf 7852679251) (lf 16242221170)) (node (lf 100616656707719) (lf 62128917192781) (lf 3359023) (lf 100616656707719)))) (node (node (node (lf 1105927) (lf 8560118009301034123400) (lf 118211795902611) (lf 3522881)) (node (lf 114910844559501) (lf 8855301943827497320592) (lf 1810525) (lf 10939990040)) (node (lf 119309428072601) (lf 106115288703129) (lf 15906463915) (lf 131953610063926)) (node (lf 18143888220177) (lf 1035945575865442438) (lf 16712114357) (lf 18143888220177))) (node (node (lf 92919001391241) (lf 1450157) (lf 14564368533) (lf 3318163)) (node (lf 14161207443) (lf 133602945163411) (lf 1585320401323032608) (lf 105563585773596)) (node (lf 102814874558611) (lf 12550758555) (lf 16175177933) (lf 12885688384)) (node (lf 106113677893785) (lf 113813212455051) (lf 2007277) (lf 106113677893785))) (node (node (lf 112710479093899) (lf 1071953480082866342) (lf 999917328870719638) (lf 3482023)) (node (lf 47830836371463) (lf 1499191) (lf 1612345298024710182) (lf 10604027934)) (node (lf 10805813403) (lf 864793395117523100) (lf 1657386792527724592) (lf 14362083414)) (node (lf 1417385) (lf 14027432077) (lf 3522841) (lf 1417385))) (node (node (lf 96217938911371) (lf 97318524526737) (lf 1117012018962530504) (lf 85771570872336)) (node (lf 118209782210711) (lf 66524816023607) (lf 136905372803303) (lf 15436374118)) (node (lf 8191075032088930599054) (lf 1745101) (lf 134706483716307) (lf 136354877866086)) (node (lf 127005875364007) (lf 62128917192721) (lf 3522863) (lf 127005875364007)))) (node (node (node (lf 11208302727) (lf 11745468587) (lf 133605092909203) (lf 3227973)) (node (lf 7674638256168252850316) (lf 32439284441139) (lf 1810645) (lf 13825671192)) (node (lf 7969822186296669536392) (lf 136902151184553) (lf 15235375275) (lf 12482797626)) (node (lf 53328528777233) (lf 14027399367) (lf 1693419988130267224) (lf 53328528777233))) (node (node (lf 9597722763) (lf 1941677) (lf 1761367) (lf 3490145)) (node (lf 7748434236364146507923) (lf 8929061900174174208146) (lf 16309346531) (lf 126454307012636)) (node (lf 12550643867) (lf 1581243) (lf 16175194343) (lf 131954281152576)) (node (lf 864779649745649808) (lf 1695947) (lf 1958111) (lf 864779649745649808))) (node (node (lf 25840603766799) (lf 1071952929991475342) (lf 66526426882073) (lf 3342709)) (node (lf 118207768879251) (lf 1396146124410372118) (lf 131407277777095) (lf 133051511095326)) (node (lf 14832345237) (lf 175926222913568) (lf 132506789224625) (lf 136353804124246)) (node (lf 1876141) (lf 131405532717199) (lf 3440927) (lf 1876141))) (node (node (lf 113810124955783) (lf 132503030849705) (lf 14967087307) (lf 100065222246416)) (node (lf 7896026202252887867526) (lf 66524816023593) (lf 136904835915945) (lf 105564793733166)) (node (lf 999886538786652302) (lf 12027736542807803314182) (lf 134156727894194) (lf 999886538786652302)) (node (lf 8486285992611741450374) (lf 114912858284177) (lf 3424567) (lf 8486285992611741450374))))) (node (node (node (node (lf 1138823) (lf 15637749927) (lf 941365585509941392) (lf 3359035)) (node (lf 7600842271574514024582) (lf 132503030833297) (lf 14966939803) (lf 15369109520)) (node (lf 119307280507029) (lf 136901614297269) (lf 8855486620552901755048) (lf 102266795671606)) (node (lf 53328528793629) (lf 127008023109831) (lf 13724904574675183108148) (lf 53328528793629))) (node (node (lf 13355901063) (lf 11745452171) (lf 6241820693) (lf 3277139)) (node (lf 5570224147) (lf 102816619602099) (lf 1827031) (lf 131951596797976)) (node (lf 32437673631771) (lf 1531963) (lf 130857051963562) (lf 15369453626)) (node (lf 53330676293649) (lf 14027399305) (lf 136904835801273) (lf 53330676293649))) (node (node (lf 13624270987) (lf 25841409253391) (lf 119311441748119) (lf 3359079)) (node (lf 954862087519273109) (lf 1482931) (lf 1876195) (lf 95668115193886)) (node (lf 12550660251) (lf 12953493661) (lf 1958063) (lf 1687648)) (node (lf 1400995) (lf 6241755149) (lf 3350935) (lf 1400995))) (node (node (lf 113809185431691) (lf 62126769446959) (lf 136903762043093) (lf 3539321)) (node (lf 118207768879239) (lf 101167352135846) (lf 1071984270166999206) (lf 12885426211)) (node (lf 1288047087694594070) (lf 581699) (lf 1085497268139327664) (lf 16643981408)) (node (lf 100617059377319) (lf 8781650092566125297806) (lf 3195173) (lf 100617059377319)))) (node (node (node (lf 1335435) (lf 12416524425) (lf 12470512450370236071954) (lf 3440961)) (node (lf 97316511015049) (lf 7084346957107568115856) (lf 122060556288154) (lf 136349106503696)) (node (lf 101715094462601) (lf 101717107875993) (lf 16040960203) (lf 12214599734)) (node (lf 35736342749201) (lf 963883583378350214) (lf 16443662549) (lf 35736342749201))) (node (node (lf 110510650499207) (lf 1417387) (lf 16443416787) (lf 3490135)) (node (lf 14161191059) (lf 133602810945683) (lf 14967038111) (lf 10940022812)) (node (lf 87421711769739) (lf 1414162721943142426) (lf 16175177901) (lf 12885450816)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 136904768684216) (lf 106113677910169))) (node (node (lf 7453250302387237781643) (lf 1360112928808026126) (lf 999917878962176198) (lf 3285391)) (node (lf 47830836387863) (lf 16443187381) (lf 1892455) (lf 13825720350)) (node (lf 1286173) (lf 1581213) (lf 1974385) (lf 16107815024)) (node (lf 1384611) (lf 13758980237) (lf 3547567) (lf 1384611))) (node (node (lf 96217938927759) (lf 35737416572945) (lf 136903762043033) (lf 3416479)) (node (lf 118209782145171) (lf 100617260679318) (lf 1908841) (lf 14362632278)) (node (lf 88521357615255) (lf 1679561) (lf 7852679219) (lf 16644874360)) (node (lf 127005875314855) (lf 53331750395921) (lf 3440943) (lf 127005875314855)))) (node (node (node (lf 2617368583) (lf 1400875) (lf 16309199059) (lf 3547567)) (node (lf 6493974569610265067656) (lf 8855301943827497287824) (lf 53332555767837) (lf 100065759117336)) (node (lf 6789122479188201341064) (lf 136902151184565) (lf 16040878283) (lf 133053121708086)) (node (lf 35736342732825) (lf 1646665) (lf 9150688575524852891828) (lf 35736342732825))) (node (node (lf 110511187435657) (lf 11879686285) (lf 16443482325) (lf 3375457)) (node (lf 12013756563) (lf 133603213598867) (lf 1585320401054597152) (lf 13825703964)) (node (lf 10537361555) (lf 102816283967642) (lf 16175177901) (lf 12885729344)) (node (lf 106113677861009) (lf 1679563) (lf 2007261) (lf 106113677861009))) (node (node (lf 95118293082253) (lf 8781442908838841073806) (lf 1777753) (lf 3506545)) (node (lf 47832447049751) (lf 1396146674501828646) (lf 131407277777123) (lf 15369224222)) (node (lf 10537361557) (lf 1581121) (lf 1657386792259289136) (lf 15369683030)) (node (lf 1482921) (lf 15906611405) (lf 3391773) (lf 1482921))) (node (node (lf 113810124955787) (lf 132503030849709) (lf 977398781112287384) (lf 86871082516496)) (node (lf 118209782145159) (lf 66524279136281) (lf 132506789404873) (lf 16107462768)) (node (lf 999887088878043286) (lf 1876181) (lf 134706483716275) (lf 133057014022256)) (node (lf 127005338427527) (lf 132505178595533) (lf 3309875) (lf 127005338427527)))) (node (node (node (lf 10134610055) (lf 12550774955) (lf 16309182611) (lf 3260741)) (node (lf 7674638256168252850312) (lf 32439284424723) (lf 1810637) (lf 117657945423896)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 130857723248842) (lf 13825949754)) (node (lf 53330676293661) (lf 14564270279) (lf 1693419988130267192) (lf 53330676293661))) (node (node (lf 10403029131) (lf 15906218125) (lf 1540279456911474758) (lf 3514795)) (node (lf 46731190542357) (lf 1482805) (lf 1089997568963535010) (lf 131951865233436)) (node (lf 102815008776339) (lf 1532085) (lf 16175194319) (lf 133053792796736)) (node (lf 864779649611399312) (lf 13893197963) (lf 1949918) (lf 864779649611399312))) (node (node (lf 25840603750411) (lf 1450033) (lf 66526963769429) (lf 3252619)) (node (lf 87421443301511) (lf 101717107957927) (lf 131407277777063) (lf 136350046027806)) (node (lf 8117288054694580748428) (lf 1441187618644951072) (lf 1085498367919587536) (lf 1876064)) (node (lf 1876149) (lf 131405532684431) (lf 3473695) (lf 1876149))) (node (node (lf 113811198697607) (lf 106114751783057) (lf 14832787659) (lf 102264245534736)) (node (lf 7896026205551422750854) (lf 66524816023577) (lf 136905372803273) (lf 13825851438)) (node (lf 1318945) (lf 118211393167559) (lf 134156727763122) (lf 1318945)) (node (lf 8486322021408760414342) (lf 132505178595473) (lf 3473719) (lf 8486322021408760414342))))) (node (node (node (node (lf 1204359) (lf 12416589993) (lf 1080978823360118928) (lf 3391803)) (node (lf 44533509398541) (lf 106114751733905) (lf 14161633435) (lf 126453501706256)) (node (lf 88520954929289) (lf 106115288719529) (lf 9150634525732254580904) (lf 105565330604086)) (node (lf 18144022437905) (lf 118211393151111) (lf 16712114419) (lf 18144022437905))) (node (node (lf 13356032135) (lf 12550758539) (lf 7852433429) (lf 3342675)) (node (lf 10134659219) (lf 100617462112403) (lf 1827023) (lf 133051108442136)) (node (lf 32437673615379) (lf 3959840811) (lf 1941613) (lf 126456320278586)) (node (lf 88521357631641) (lf 15638143177) (lf 136905574121688) (lf 88521357631641))) (node (node (lf 11476885643) (lf 1360113478899417126) (lf 119311441649815) (lf 3424615)) (node (lf 1237015) (lf 12148170901) (lf 1908965) (lf 100066161770526)) (node (lf 12550627475) (lf 1581237) (lf 16040911055) (lf 1687653)) (node (lf 1466531) (lf 14027432139) (lf 3449251) (lf 1466531))) (node (node (lf 87420906365063) (lf 62125695688721) (lf 119311441764505) (lf 3187075)) (node (lf 118209782161559) (lf 101167352135830) (lf 1044962122311188646) (lf 12886237248)) (node (lf 1288047087694594062) (lf 680003) (lf 1990771) (lf 15436914790)) (node (lf 96218610196615) (lf 8781650092016033906830) (lf 3309861) (lf 96218610196615)))) (node (node (node (lf 1335443) (lf 15637881001) (lf 14430150867) (lf 3473729)) (node (lf 114908697059465) (lf 8855301943827497320616) (lf 120960373571738) (lf 85772107743256)) (node (lf 119307280507017) (lf 136901614297257) (lf 15906660555) (lf 15369420854)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 16443662517) (lf 53328528793617))) (node (node (lf 92919001325703) (lf 11611234445) (lf 14832836821) (lf 3539287)) (node (lf 10403111059) (lf 102816619585683) (lf 14966972575) (lf 100066027552796)) (node (lf 102815008792731) (lf 12550824107) (lf 1941709) (lf 13825998912)) (node (lf 106113677910161) (lf 13893214411) (lf 942139) (lf 106113677910161))) (node (node (lf 86321394720907) (lf 131403384971407) (lf 999917878962176150) (lf 3375473)) (node (lf 47832447000599) (lf 1482901) (lf 1612345848116297798) (lf 117658348077086)) (node (lf 51129237069837) (lf 1482909) (lf 62129454063665) (lf 16242032754)) (node (lf 1417379) (lf 14832771277) (lf 3522833) (lf 1417379))) (node (node (lf 113810124972175) (lf 62126769446929) (lf 136903762026649) (lf 3383707)) (node (lf 100615985488007) (lf 1515577) (lf 66528037642343) (lf 1335392)) (node (lf 122606218076311) (lf 1745097) (lf 64329148424243) (lf 131956831289446)) (node (lf 127004935774343) (lf 62128917192777) (lf 3457327) (lf 127004935774343)))) (node (node (node (lf 9597689991) (lf 32438747504683) (lf 16309215443) (lf 3178821)) (node (lf 7674566190327676371080) (lf 8855301943827363070096) (lf 53332555702301) (lf 102264782405656)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 16040878251) (lf 136351656640566)) (node (lf 53328528777241) (lf 5436416071) (lf 2039929) (lf 53328528777241))) (node (node (lf 110512261243017) (lf 15906250925) (lf 14832803989) (lf 3440993)) (node (lf 14161240211) (lf 6863008549520194945170) (lf 1859683) (lf 10469769244)) (node (lf 102814874558603) (lf 12953542837) (lf 15906480301) (lf 15369502784)) (node (lf 725166411895472272) (lf 13758980235) (lf 1941725) (lf 725166411895472272))) (node (node (lf 918828892453707914) (lf 1071953480082866318) (lf 66526963769431) (lf 3539313)) (node (lf 87421443301523) (lf 1396146674501828630) (lf 128108608643271) (lf 126454441230366)) (node (lf 10537361549) (lf 175926222979120) (lf 132507057856721) (lf 131955757547606)) (node (lf 1876137) (lf 15906480269) (lf 3359007) (lf 1876137))) (node (node (lf 113811198697611) (lf 106114751783081) (lf 1117012018828214424) (lf 10939924496)) (node (lf 6715326495144419672198) (lf 35737953542169) (lf 132506789404841) (lf 16241680498)) (node (lf 999887088878043278) (lf 125358554317000) (lf 133605898215603) (lf 136355548954736)) (node (lf 127005875298439) (lf 114912858316945) (lf 3326259) (lf 127005875298439)))) (node (node (node (lf 11208351879) (lf 11611234443) (lf 1089988771796639890) (lf 3293509)) (node (lf 7674638256168252833928) (lf 63225878470707) (lf 1810589) (lf 10201333784)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 130857723248810) (lf 117660227125306)) (node (lf 35736342700049) (lf 15638012103) (lf 1693419988130136120) (lf 35736342700049))) (node (node (lf 11476770955) (lf 1433647) (lf 1540279456911474710) (lf 3539297)) (node (lf 86321931657363) (lf 7852171315) (lf 827491) (lf 136349911810076)) (node (lf 10671579283) (lf 12550774941) (lf 16175194287) (lf 136352327729216)) (node (lf 417827) (lf 13893197963) (lf 3162371) (lf 417827))) (node (node (lf 25840603750407) (lf 62125695688749) (lf 66526426865689) (lf 3375481)) (node (lf 100615985504407) (lf 101717107957911) (lf 131407143526599) (lf 11678277678)) (node (lf 1302559) (lf 12953526449) (lf 1085498367919587504) (lf 15435874400)) (node (lf 1026919682631073954) (lf 8781650092566125297862) (lf 3490079) (lf 1026919682631073954))) (node (node (lf 113811198828687) (lf 132504104607919) (lf 14832787611) (lf 105562780467216)) (node (lf 1253401) (lf 94298575369917379513745432) (lf 136905372803241) (lf 11677728814)) (node (lf 18144022470681) (lf 127007486189767) (lf 133605831098546) (lf 18144022470681)) (node (lf 11879653543) (lf 132505178579089) (lf 3506487) (lf 11879653543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bea3bdc4170899 0x19fa3bec26704de 0x19e63be867904ca 0xf923bec3a106ed) (w 0x19123bfc3e70736 0x19bc2eb46458cde 0x5943c0c60b0baf 0x17b633185ec8f07)) (q (w 0x1e163af84ef0ec9 0xf923c3c66f0c15 0x1734309478987ee 0xd742e586108c27) (w 0x198c330478b8bbe 0x16743c7c60d0f1b 0x1e4e25d84e28f23 0x17aa3cac46b06ed))) (q (q (w 0x198c31b47978cde 0x1e6625a86618cc2 0x64425a479b8b3e 0x1e7e277859a8f3b) (w 0x5a43d0c5d70c69 0x1e96337865e8f47 0x197a3d3c66f0c69 0x13bc3cf84cf0c8a)) (q (w 0x181633786048f53 0x1dbe3b783f30d0d 0x72c30f86330bcd 0x1e1c2f547ab86d6) (w 0x1e1e3d285f88bd7 0xb9a3d2c3bb0911 0x81428447ad85de 0x1ec620b84888f5f)))) (q (q (q (w 0x1ece1fb83fb06ed 0x17823dac2b305cd 0x88c12d45e18b9a 0x1ee60f182468f6f) (w 0x1eee07181f105d5 0x193a3dec5730a39 0x9941ae47bf8f2e 0x17bc32985dc8f83)) (q (w 0xfcc0d084b48ca7 0x1f1607284508f87 0x1f1e0c8818d0d05 0xd7425a85990aa9) (w 0x166630586350c9e 0x1f260e382b50021 0xb523e5c0f302f5 0x13c42a847cd85e6))) (q (q (w 0xe8422844f184c2 0x11429047cf8736 0x9d429687d184ae 0x182c1ac47d38436) (w 0x62c06581688fab 0x1f6616182b68faf 0x1572302c6050c15 0x11b42d647db8a52)) (q (w 0x1f762c3857c88db 0x1f7e1ad878102d1 0x1f861a683430e31 0x423f1c0e102f1) (w 0x18f431d46ed8dda 0x12cc3f3c6110fcb 0x171e2e385fa8fd3 0x423f5c7a10965))))) (q (q (q (q (w 0x181a3f6c1350272 0x1b8c3f646078cda 0x1fa41ad47ed8276 0x1b9e37380108fd3) (w 0x42377c6ef0021 0xebc24646e38dc6 0x119c3ca43af893a 0x1fbe0f982528f2b)) (q (w 0x17ba3f8c7e706b5 0x183c12585ef8b92 0x1d1403f86fe8fe7 0x1bc6378801080ff) (w 0x19bc2fc46ff86ee 0x1fde3c7859e8feb 0xb643fcc7f50c15 0x17fe2e585fe8ff7))) (q (q (w 0x16e23fec5df05b2 0x18aa3ffc4c90996 0x20062ed862b8cc6 0x19bc31448038882) (w 0x176a337c65f0c53 0x17fc16d48058b8e 0x2bc07e48078bbe 0x1b86370801081fb)) (q (w 0xbb22e6c5cd0be5 0x12741bb45f383e6 0x1c2c22b87169013 0x18a431a480b8e1a) (w 0x172e2e585de901b 0x1c3439982f30ec9 0x50403a81768bbf 0x72c2e285e8901f)))) (q (q (q (w 0x17a606b81748b8b 0x161c2d54811827a 0x2056265857a9027 0x113a40bc14502f5) (w 0x1d437348198832 0x70c0e382ec80eb 0x1d603a872e9037 0x15ea40ec2230a41)) (q (w 0x12ec28f481f8b0e 0x208e3f9835a9043 0x169a412c13f02e9 0x14cc2b048278b0e) (w 0x17b62f685fa9053 0xb3c21b815b0185 0x7cc2a484e882b7 0x17ee0f9825a886f))) (q (q (w 0x423c5c78b02d1 0x206c00846df8dbe 0x1bae37580109037 0x15e2415c2c70185) (w 0x5a2416c4c50996 0x113a417c24b0ca6 0x7ea209c4670826 0xe8c28341fb8386)) (q (w 0x1aea418c5610abe 0x20ce39386d7024a 0x20d626384cb0b51 0x20de06c82af05cd) (w 0x148241cc5c90ca1 0x25241dc22d0476 0x5d241ec03f0086 0x2106070883f834e)))))) (q (q (q (q (q (w 0x932421c38707cd 0x199c2df45ed8bda 0x72c00185e30b7f 0x199e276859c8bc7) (w 0x167a2c1c5830b3d 0x10cc061484588c6 0x2126305835a908f 0x212e12485eb06b5)) (q (w 0x1bba426c39b0721 0x1e1c2d0484f827e 0x21341f2478785b2 0xbcc354484d87ce) (w 0xfe41bb485185e2 0x215617a859e90a7 0x134a422c2f51089 0x131425e44d383c6))) (q (q (w 0x1ec0bc44bd8392 0x21662e485fc90af 0x216e02380490a49 0x177c17a81ad0d3d) (w 0xf9a42ec76505a6 0x114292485f8776 0xbcc1ae48618086 0xfcc133855490c7)) (q (w 0x219e27785a090cb 0x183a434c5290a3d 0x16042dc45c98b92 0x17262e4865090d7) (w 0x1b2a328c5290b71 0x16dc28e486d85e6 0x202624d880890df 0x106424848718912)))) (q (q (q (w 0x10c42ca4873828e 0x21de3fc82d690eb 0x149c435487986b2 0x21ee0a3848a90d7) (w 0x95a43ec2d10b71 0x95a43fc22d0466 0x2164324488183fe 0x2166249886a8c93)) (q (w 0xcd2441c42d083d 0xeec2484885828a 0x1c0c1318688910f 0x222611f82650e07) (w 0x1cfa381c6790e05 0x105c248488b85ea 0x191e3318646911b 0x198e2a3838507cd))) (q (q (w 0x1d2447c42f06ed 0x141a03ac72f00f6 0x141e2ae85610416 0xa4a448c45b0b3d) (w 0xcd2149c29503a6 0x83c28242958532 0x1242449c5a70b56 0x8040fd48958782)) (q (w 0xbb444cc2e7112f 0x1a4e34980109137 0x185a44ec2cb06c5 0x16fe1b580030b7e) (w 0xada30bc57d0e9d 0xa742f1489f858a 0x734008429b8536 0xa760308176839b))))) (q (q (q (q (w 0xbb22f1c4b70af5 0xac419a48a18562 0x229611983629147 0x169a453c4310b71) (w 0xe741c648a98a02 0x22b63f884b09157 0x1952457c3f30969 0x105c22748b18c7a)) (q (w 0x12741da848c9167 0x1f163ca87c4916b 0x105424584350af1 0x150c1dd83de916f) (w 0x22ee22c84b09173 0x22f628084690b4d 0x22fe2d3820f0b55 0x2306229839d089d))) (q (q (w 0x230e2d784170ee9 0x10fa410c5411041 0x122a462c1651002 0x592463c4910792) (w 0xac42bf48c9819a 0xa9e15382e69197 0x5a2466c4bb0af1 0xd62402c2d7100a)) (q (w 0x13cc2b147f78fee 0x233e3d084b48ac7 0x1682468c12502c9 0x1e6627784630f32) (w 0x232406684591005 0x12ac1c2845291a7 0x2206440825a91ab 0x1041f248d78a96)))) (q (q (q (w 0x14bc28e48d98092 0x18ee458863a91b7 0x1492458c13102ed 0x17fc31648dd8782) (w 0x20040b445ff85ae 0x233c0b2462d887e 0x200e40181649003 0x15e2467c2271145)) (q (w 0x7fc0fd48df8b1a 0x7ac18682ea91c3 0x1886310836a91c7 0x17e2472c5430b79) (w 0x155c2d345f98f4e 0x180630a86008f4f 0x239e2268025089d 0xf7e1f2802107bd))) (q (q (w 0x1132474c50b0b79 0x7ea475c8e7071e 0x23b617282e70046 0x133a477c0d502c9) (w 0x18ac21f44cf89de 0x7b427248f18c6e 0xaa42bd48f389f6 0x186c1b548f58b16)) (q (w 0x1394013838c8c37 0x1ebc27548f789c6 0x13cc2d347af89c6 0x23ee2c385b891f3) (w 0x23ea47ec2050a09 0x187c1b548ff9012 0x2406330859a8c3f 0x1222481c5390b79))))))) (q (q (q (q (q (q (w 0x5242484905885e 0x24262a1851c920f 0x16e2283c5390a0d 0x1e3c1ac490b8936) (w 0xf3c244490d8b42 0xe161c2844c921f 0x1fda488c4f30ab9 0xbc41ae491385fa)) (q (w 0xb9c01182e4922b 0x2ae055882a922f 0x7e215dc1c70575 0x132c2ca41f98386) (w 0xae60e382b88b2b 0x7f2114c1c50451 0x71c15b41fd8386 0x140e2638502856f))) (q (q (w 0x1422282c4c70a09 0x129c1d74509898e 0x1f660e387d8875f 0x1c0a415c4a51119) (w 0x132c43a470386aa 0x1616261858490eb 0xa82151c1bf0545 0xd9c20642a1837e)) (q (w 0xd961b2837a86cf 0x104a1bdc1c10971 0x38c471440d81b6 0x12e625387a48827) (w 0x227a3d2c53f0fa5 0x170400147d3838e 0xe2e180028b83 0x72a2e1c5e50395)))) (q (q (q (w 0x18641b541cb8bce 0xdae30e836a8bcb 0x17522d8c66b0b61 0x18f42e845d58cda) (w 0x173e30a85ce8ba3 0x170a2e9c6150ba5 0x19a42f245c38cd2 0x179e32e86408bcb)) (q (w 0xdaa30ac65d0c35 0x18cc2e0436b8c9a 0x1866319861e8b83 0xa2fbc6090bed) (w 0x70c00840038c12 0x7460e880108387 0x420e4c1c90021 0x71c00841c5838a))) (q (q (w 0x73e0e78010838f 0x42304c6c30021 0x1bdc008461b8de6 0x187e37a80108c3b) (w 0x42319c6ad0021 0x19dc008463d8df2 0x2600481de8023 0x77a006c00d03bd)) (q (w 0xda41bd400f801e 0x62c46941df897e 0xdee0fb82b686d3 0x12fe0068009038d) (w 0x190600380b31135 0x154a326c61306b5 0xb5a2e4c35b0b92 0x10b42bf465d8c02))))) (q (q (q (q (w 0x14ec2de46698af6 0x34c06880028cd7 0x1e3c2d040d382d2 0x974276866d86ba) (w 0x1b7a33bc5610aba 0x1ab6006800f0012 0xb9a2f1c2990bc5 0x2312361c2b301d2)) (q (w 0x184c1ac46f3819a 0x1bde00f81c28deb 0x5e237cc6f50c5d 0x514246478f80ce) (w 0xd8c1198290911b 0x227e2c885b88523 0x1652320c0b90c81 0x8422948d385a2))) (q (q (w 0x234e46985b891c7 0x22b2356c7010d59 0x3842274701833a 0x128c1bb4919895a) (w 0x10bc45344a18942 0x246e0d18358914f 0x157227ac4f509c5 0x157a48ec39f0736)) (q (w 0x114248fc5610746 0x15043c9492181c2 0x150425d851c8f27 0x168416085849247) (w 0x16342088578924b 0x2496492859a924f 0xaa4494c58f0af5 0x110405283669257)))) (q (q (q (w 0x18c424c40a5887a 0xed428e44998c2a 0xf3404b46158a56 0x18c629c87da879b) (w 0xd643edc7e70961 0x24be1168228925b 0x22ca498c1391055 0x52444a493381ce)) (q (w 0x24d62a085bc912b 0x52449bc3c10919 0x5241e0848e9273 0x24f6055811a9277) (w 0x13922b5c56b087d 0x15f249fc4eb073e 0x23c425849418b6a 0x14a43de865091e3))) (q (q (w 0xb1415c47bd8a72 0x11424a2c3351287 0x247422649478706 0x1fae3f581649293) (w 0x252e1d083a70c61 0x25224a6c4a51205 0x252629c85291296 0x15ea3c8c79106b1)) (q (w 0x107a4a7c58f0556 0xb9a4a8c48d016e 0xac41724953816a 0x47c05380c292ab) (w 0xb0c15d40a7823a 0x7dc08fc2ed05d6 0x14ac28e495781de 0x11a423283768a57)))))) (q (q (q (q (q (w 0x256627c84e288cb 0x256e271839d11ed 0x11be238846f06ed 0x1df24aec31d06c5) (w 0x12223bec42f079e 0x129449a495192a2 0x258609a848a92bf 0x258e2c983050b51)) (q (w 0x148a46dc3b511b5 0xed445a852f0666 0x259e25285bc92cb 0x259646d85bb12c9) (w 0x16f44b4c5410979 0xbb24b6c96512d7 0xc3c2d6496f855e 0x16b24b9c4fb12e3))) (q (q (w 0x13fc2af8975840e 0x4724bbc5290a72 0x10742bf49798066 0xf541e5848892f7) (w 0x25f424e88fa92fb 0x25f620b84a508ca 0x15f21e7c3cf06ed 0x2524bfc58b0556)) (q (w 0x12a40bb405580aa 0x260e10585049303 0x1bf24c2c4290971 0x8c4114498791ca) (w 0xdbc2c888929313 0x1ac03286de9317 0x1b7e2c8837680d7 0x10d621a842d0971)))) (q (q (q (w 0xdda4c6c5470b79 0x34a44fc809113e 0x11ca069c1670246 0x48e294894b114e) (w 0x1942239c42f1309 0x14aa21ac4351012 0x12c2295c5430762 0x15bc16b46618cc2)) (q (w 0x261606a81688adf 0x15e24c7c3e90c61 0x5244674991882e 0x106c076844e9327) (w 0x1e261d88788932b 0xdda429c3f510a5 0x229e294894b114e 0x19624a5c3790881))) (q (q (w 0x129c4c346198c32 0x18ec25a49878dfa 0x266622b84b4932f 0x16f24b0c41d12c1) (w 0x10c41c2499b8956 0x2bc46a4385885a 0xe9c3d748d5816e 0x240425a499d89c6)) (q (w 0xdcc29988d29203 0x13ec18f85ac91a7 0x151c1bf8958933f 0x2566253898c8a8f) (w 0xfcc457863b0aa9 0x22be3ca89208c77 0x1132490c0e902e9 0x16aa4d0c41706fa))))) (q (q (q (q (w 0x1df42d349a38b26 0x32c40249a58b72 0x26a606f8178934f 0x5e4104808d0521) (w 0x12ec3d7408d823a 0x8c05981c28f5f 0x26b609586e09357 0x26be1dd841d0921)) (q (w 0x1c5a4d8c19d0e19 0x88c19a49b385fa 0x26de25d8524936b 0x26b24dcc27d04b1) (w 0x66c38649ad825a 0xcd24dec6af1377 0xbf449649bf844e 0xbdc1ac492d88c6))) (q (q (w 0x20a61ff882885ef 0x1b824e0c2c50669 0x24387800f001a 0x10c421485789387) (w 0x271603482588863 0x5ea4e3c4bb0861 0x18ba4e4c13f01ae 0x20343ce49cb8c9a)) (q (w 0x123405b8488901b 0x273e0f484e4939b 0x24924e8c4930961 0x1c3c4e146198c32) (w 0x270e18c8362924b 0x13bc33649d3850e 0xe9c1bb466d84ca 0x12ec2a089c712b6)))) (q (q (q (w 0x27560d7836292b7 0x15824ebc1e904a5 0x18d425849d98466 0x2bc46c86e093b7) (w 0xc4c18c892491b3 0xafc32c858493bb 0x277e0cd86aa8cb3 0x92a4f0c8090915)) (q (w 0x26ac22849e383c2 0x7843c349e5889a 0x279e27184eb09da 0x20c24f4c42f0915) (w 0x10124f5c1d304ea 0x27a41bb49ed878e 0x113c1ce89e093d3 0xb8419a49ef88a6))) (q (q (w 0x1fee3fd835c93e3 0xf3a4f9c0b1038d 0xe6c248848d0856 0x15e416482b6879f) (w 0x3ac41249f58afe 0x113c1ce838e904b 0x105c2bf49f788a6 0x15e4164857e93f3)) (q (w 0xadc2bf49fb882e 0x25124fdc41713f6 0x231c4f449fd8442 0x27fe0f982ea93d3) (w 0x28060e281c304b5 0x1fea501c1130379 0x8140fc47fb85e2 0xd6a0fcc4e309d6)))))))) (q (q (q (q (q (q (q (w 0xfdc3414a058332 0x213e0a1884e87ef 0x1472503c49f0d6d 0x5d24c4c5251312) (w 0xcd438e4a0981d6 0xf92505c299053e 0x5da1e7c3e7079e 0xe041bb4a0d8286)) (q (w 0x28461dd8524941f 0x804509c2bb05cd 0x285608f81fb03aa 0x91c16d82150529) (w 0x1db214ac7970fea 0x99448a4a17906a 0x17ae2f58246922b 0x286630587f505a9))) (q (q (w 0x1a02482c5151209 0x7c08f4a1b8132 0x842754a1d942a 0x127c2464a1f803e) (w 0x3a43764a218262 0x10ac2464a2381de 0x3ea512c907083e 0x107a07dc0050016)) (q (w 0x78c3af442b8856 0xddc20a89e0944f 0x28ae27984e49453 0x5ea516c1e1048d) (w 0x13f42ae4a2f80b2 0xada519c53d1463 0xf241628523065e 0x148a51ac52f0b72)))) (q (q (q (w 0x28de2dc847d065e 0x28e629285bb0919 0x28ee28684810b79 0xcbc2db83311471) (w 0x16a43ec8a371476 0x2e451a8377074e 0x10c42c3857b0af2 0x132451b82b6946b)) (q (w 0x15e405c8a3503ba 0x12fa51ac5870af6 0x1f6416184c70682 0x28d42d588bf0b4e) (w 0x161c2bd85790172 0x147c1e58524946b 0x1b3402d86808797 0x289e513870c946f))) (q (q (w 0x19fa51cc0d5087d 0x28ee39986cb031e 0x1c7436681250d69 0x28fe065878a947b) (w 0x290629c852d0a3d 0x1cba402c0d51009 0x29162a88a4384ca 0x1872523c19d0d55)) (q (w 0x29263b5800d0012 0x1c9400680090dc5 0x37403c81789497 0x293e09f85e8949b) (w 0x240e281c304a5 0x10437b4a51801a 0x292a37bc25704a6 0x12bc42b4a4b801e))))) (q (q (q (q (w 0x29460078a5090af 0x1b54004800d0c11 0x1b9a529c6d5001e 0x1cdc004800d001e) (w 0x7c407182ec94ab 0x296603c86e694af 0x296252dc53f04a5 0x44c0bc4a5980e6)) (q (w 0x167a52ec4ad1232 0x50437346618cc2 0x24fc1c64a5f827a 0x298e25d84ea94c3) (w 0x94a532c4bb09c9 0x1e3a533c2070402 0x19142684a698356 0x29b611d85b894d7))) (q (q (w 0x27aa537c0b505d9 0x147a4f5c5350a7e 0x151410d8a718a62 0x29d62a084e894e7) (w 0x1bba53bc3f30e99 0x29e63908141027a 0x16f252ec0df14b9 0xfcc3cc4a7b8a92)) (q (w 0x15244fb47998342 0x29fe294855e94fb 0x27da540c12b1411 0x4f45044a838836) (w 0x1cc0084a09895a 0x5ea542c07900da 0x206a543c0f100f2 0x7c41764a8981e6)))) (q (q (q (w 0x2a3605c83349517 0x3cc03080671035 0x2a46010817a951f 0x2a4e4f9808302f5) (w 0x2a4625680f11521 0xbc08e88470229 0x82408a484781ba 0x1ede2a287b6952b)) (q (w 0x23da54bc2230a49 0x299a54cc371098e 0xc6c1b14a9b8446 0x287c0fa8258953b) (w 0x27160f389c4953f 0xf441d185570805 0x7401182588aaf 0xb944f985bb1543))) (q (q (w 0x86c5204aa385d6 0x16ac1d388fc954b 0x4e424648fd8b52 0xdb42044aa78782) (w 0x13bc2a84407880e 0x294a554c2650813 0x12d2555c2850516 0x12ac1c247f18fe2)) (q (w 0xb44328438590a6 0x13cc29d855e955b 0x2ac629c891e955f 0x20ea559c5350466) (w 0x2ad655989ed0a72 0xe1436784571201 0x16e436e88310b02 0xfd41f4849b113e)))))) (q (q (q (q (q (w 0x13b436886d510a6 0x66455a853d0abe 0x1aac11981d30cea 0x2acc1a586cb06a2) (w 0x1240a543858a6a 0x1294206848913c2 0x115c23186cf0d22 0x1b542af84ed1202)) (q (w 0x16e421685810dba 0x67444f85390936 0xe141ff86d106ee 0x8cc1a586ab0d96) (w 0xfa4559834106a2 0x20221c2c5350daa 0x1df4318440d89fa 0x263e4c784b49567))) (q (q (w 0x157a55ac6110fca 0x6741ad825d0a72 0x2ad255bc3430d56 0x14a455b8343148e) (w 0x1b2a523c4ff08aa 0x25dc3688a470676 0x1b6a523c33d14a6 0x1b242c38ab58b5e)) (q (w 0x16aa523c8bf148e 0x294c55bc5930596 0x168c3284a47948e 0x291c36a84fd1012) (w 0x291c36a8ab29573 0x6943f84ab39572 0x1b2c1f484550da2 0x97455582890cea)))) (q (q (q (w 0xbbc2d447f18c62 0x12d431f861306b2 0xc6c2d44aab8346 0x1b442c88aab0d96) (w 0x14cc23783770d22 0x115436a87f10abe 0x14e431883a107d2 0x1fc655c8a4714a6)) (q (w 0x2acc3f885930ca1 0x291e20083768fe3 0x2aae1d3839d0f25 0xec61d8852f1245) (w 0xec41bb841511bd 0xdfe25d86d506fe 0xec620e83c10c11 0x20821bfc37f0d99))) (q (q (w 0x23cc5298531045a 0x161c51a857b0552 0x294a46fc4bb0a82 0x89410f81f91256) (w 0x15042758205000a 0x87e1bf87930976 0xaac30481f50451 0x163c2bc857b0172)) (q (w 0x8141188a530557 0x1e4c25d854109d6 0xaaa479c21f06fe 0xdfc25d84eb03b2) (w 0x1822155c541043e 0xacc0fc437b86f6 0xdee275837b000e 0x87410f821b12f6))))) (q (q (q (q (w 0x13ac10282ab14a6 0xdfc3c984bb0a82 0xe161c285609247 0x193c2aa83f30da1) (w 0x19d413382470f2e 0xeac3048a1f0132 0x1b6428489230746 0xdec2bd8587070a)) (q (w 0x8bc10d821d0d8a 0x23cc1558a530456 0x7842768215043e 0x12ec2a084eb040a) (w 0x161210fc37f0f26 0x97c2e2845f0cb6 0x154427885a10b3a 0x17f43fa88390cbe))) (q (q (w 0x46c34882f505aa 0x1b0411f81f90046 0x1b1c27581e10da6 0x1b140fa83b0845f) (w 0xaa416182c7045e 0x163c2bc857b0532 0x267452983ab057a 0x14c436e86d90a12)) (q (w 0x159c36a88df0a52 0x1e4c275820509da 0x147c293852506fe 0x87e2a084bb043e) (w 0xf8a117c3bb07c9 0xb92155c3e10b76 0xc2c2d642bd8616 0x115c22d869e8587)))) (q (q (q (w 0x1aa422c8764858f 0x118c34e437b858e 0xc1c1b1437f8ea6 0x3a453789208757) (w 0xdec1bf875a8763 0x1a6c22c874287c3 0x117e2a485fa87c7 0x13c6226839f11d5)) (q (w 0xaea2e2c04304a5 0x17ee17582e50162 0x1f422fec5450b79 0x171412c46a9844a) (w 0x87e10f86da8b8b 0x1b06105820504b1 0x1b16226839f0b59 0xdd426384750b4d))) (q (q (w 0x1b42369c3710996 0x1b563e38675034a 0xa0e14182871249 0x1b823a9c49f0d5d) (w 0x11d206bc0d701ba 0x1aa3adc36d06e6 0x12943bd406b80e2 0x185629c861480e3)) (q (w 0x24423bdc5451039 0x3cc51147c78a76 0x1f2e25687ca8fa3 0x2772331c4ab0cc5) (w 0x1b5451d481d8612 0x237e2548a208dab 0xdfa475c1b513a5 0x37c06b42c7858e))))))) (q (q (q (q (q (q (w 0xdfe2c6890a81af 0x22c2479c4a91391 0x12b441248b18952 0x12fe00784be904b) (w 0x239232cc56d0cb1 0xfe4519490b894e 0x248e2a489d69223 0x293a4bdc0dd14d1)) (q (w 0x76c4f5499d8952 0x275e29c8a7e9393 0x26824eec0f51515 0x16ec53e49a18956) (w 0x1aa62a286a893d7 0x262a362c4690d89 0x1c4ab498b86ea 0x22be25688ae92af))) (q (q (w 0x211a47ec83511f9 0x129c1e7484783aa 0x22e625388b8879f 0x27f24f5c54b13d5) (w 0x1c42349fd8016 0x24b60d1892c908f 0x292a3d7c5410f5d 0x744714a218e4a)) (q (w 0x14003814a91c7 0x28ce249848a9447 0x16f251dc3bb079d 0x13242af4a4b8952) (w 0x741754a4f898e 0x29be2c385a894d3 0x248253ec58711f9 0x8640e74a7f8256)))) (q (q (q (w 0x86615482b314aa 0x1422545c1970d65 0x2482284c4e5127e 0x5d2559c0e912a6) (w 0x12c1144ab981be 0x1eaa55dc51f0a3a 0xb442d440bd817a 0x2af60078a008f57)) (q (w 0x24006800f0c79 0x2984275476d8eda 0x254e074895294c3 0x213600283bf1099) (w 0x113a1c2c5350709 0x2bc07b4abf885a 0x296e10d8a5a9583 0xb9a561c3d700ad))) (q (q (w 0x3c0e44ac581ce 0x2b1e2628009001a 0x70a564c2a5097d 0x2b360068acb801e) (w 0x239a567c4a70921 0x4ec24648e7882e 0x2b4e140825695a3 0xcfe19a833f1591)) (q (w 0x148a56ac06904b5 0xb9a4b4c52112d2 0x2b5e15889550046 0x8c0f58ac905cd) (w 0x114c1ce888e95b3 0x7c534488f889e 0xe8c1d085ac94d3 0x2b760f8825a95b7))))) (q (q (q (q (w 0xb9a56fc2670ce9 0x7cc1724ae181da 0x28ce2058a3295c7 0xb9c17581ed1591) (w 0x2b9e07a82ea95cb 0x1e1a37bc1470ded 0x1e1e17a845b019e 0x2b1a14fc29f05ad)) (q (w 0x2b1a574c2cb14ce 0x1a4a575c305061e 0x2a7a576c0e901de 0x175c4244aef8b76) (w 0xc340f282ea9093 0x3c00481c495e3 0x3400486ea95e7 0x1c2257ac749001e))) (q (q (w 0x288257bc74b03c6 0x292419d8af98b5e 0x3c56384bf103e 0xd1c1a58597142e) (w 0xa2427f89d695f7 0xffc1bb4afb95f6 0x21a629c886895fb 0xc5418d8ac7038a)) (q (w 0x8a44344aff95f6 0xc5418d8ac7064a 0x1c92580c23f15f6 0x2bfc0048b010676) (w 0x2bfe57d831b062a 0x2c06263835f13ad 0xc5418d8aff001a 0x2c040074aff95f6)))) (q (q (q (w 0x2bec18a831b15fe 0x14fc5278a5095ff 0xc5457f86ad04fe 0xc561a58afb0636) (w 0x1a72356c5af0ee1 0x1bba34ec0d50196 0x2bfe006800f0012 0x2c060cd81970ce1)) (q (w 0x1a7434a80cd0e15 0x61c0c586828d3b 0x1c2e0068010830f 0x292257fc75d15fd) (w 0x78c3b94a49801e 0x105c4f747738e2e 0xe9c03849ef894a 0xe840384b03873e))) (q (q (w 0x35416c4b058736 0x16742b484d0960f 0x13442c085e28ad3 0x171c323859d0f9a) (w 0x874538459d8f1a 0x192632484d08bc7 0xd6a3e6c01d02e9 0x6241ac4a7184ca)) (q (w 0x129c3a24b0985e2 0x98c02d878a9617 0x17de2fb865a8f17 0xe61d2808f0071) (w 0x23e26584c70b4d 0xe9644486790e75 0xa3a32dc207051d 0x26e04d80970412)))))) (q (q (q (q (q (w 0x82618b831f15e9 0x2452586c2b10af9 0x2b4a43bc2f110ee 0x129c1174ad380da) (w 0x184c48d422f8a86 0x246e17e891a961f 0x1422588c5670bf5 0x17a2589c4e50d82)) (q (w 0x78c26845e98256 0x2c5e20e887a962b 0x298258cc22504ad 0x4b414e4b1b943e) (w 0xf7e1dd83de963b 0x16a258fc41d0af9 0x14fc2de4b2189e6 0x13de27b89d69647))) (q (q (w 0x2022333c5810ccd 0x11e42be4b25923e 0x2ca62eb8166964f 0x2cae2eb832902c9) (w 0x1c7c3acc5af0eb1 0x13fc23785ac965b 0x275a597c31f0a66 0x6b44e14b31841e)) (q (w 0x218402383ce9387 0x2cce4858742879f 0x28d259ac59110a5 0x12a40bd4b378976) (w 0x2bf61bf8afc9673 0x170259dc561123e 0xada59ec05f00ba 0x14e42b04b3f8172)))) (q (q (q (w 0x1a743674b418a52 0x2d1625d8a609687 0x14821e7c3cf0a49 0x8dc2904b478436) (w 0xffc5234b498456 0x1e5c4f182ea87ff 0xd6c3ef860b018e 0x171455089f293c7)) (q (w 0x27fe0f989ff05ca 0x2a8a523c27b1661 0x185444f4aa18b8a 0x1bb606c86ec9547) (w 0x260a598c64d0cad 0x260e4098a6f074e 0x164c28283a70b55 0x12c497496392c6))) (q (q (w 0x12ec495404b8a3a 0x124c29388fa9697 0x115427688ad0aa2 0x16b25a6c81314de) (w 0x2d3e18884f908e2 0x1aba5a8c2f306b1 0x98c4314b5385e6 0x175c4c286cc90c7)) (q (w 0x1e8c25a4b558c16 0x340e182ec96af 0x2d66564800f0012 0x12c45adc4570ea1) (w 0x2d7e3fa87d496bb 0x5a4126c6530499 0x90c12c89868ca7 0x2d8612e805903c2))))) (q (q (q (q (w 0x276a5b1c4a7146d 0x1dc46b49db88aa 0x2d9602d87de91af 0x2b525b3c0330235) (w 0x15dc51a4ad58446 0x2dae28085ac96d3 0x2aba5b6c1e10f6d 0x96a5b7c23b0466)) (q (w 0x98c5b24b7180fa 0x29de53b868096cb 0xb5a5b0cb611309 0x129c5ae45f98bf2) (w 0x10bc1d3847496bb 0x95a217c5ab0b52 0x26cc34a4b7384e6 0x222c34c49b390a2))) (q (q (w 0x33c348485190a2 0x2902445c43b0d3a 0x79412c4a41843a 0x345794b7584f2) (w 0x164c18b85aa95e7 0x2ac058811a96ef 0x22fc40985910572 0x12fc5bb8033063e)) (q (w 0x2bfa5bcc08f16ee 0x19325bdc341067a 0x14a43bb4b7d84c6 0x17845b0835c96ff) (w 0x2d625b0c5bb0c26 0x2e06173830d0606 0x6ea5c1c82d0ed5 0x2cc42a84b858686)))) (q (q (q (w 0x161c29385a909da 0x11bc5bc4b3184ca 0x6c426485310a5e 0x2de4416846e970f) (w 0x23ec1a08479093a 0x20241da848e9713 0x11c4089883508de 0x51c05c834116f2)) (q (w 0x2e1c19e8b890572 0x16a2089cb850362 0x20e452284ed0412 0xae6132835b0c1e) (w 0xd0429485b30e9a 0x129c4c3817d0a4e 0x161c59388fa948b 0x13fc145855e964f))) (q (q (w 0x1dac5244b798b76 0x13a422a894a8ed7 0x78c3a5899f09f6 0xcd410a824703c2) (w 0x2bd406a88ef0242 0x1e5c31485bb0e12 0x9941ad860b0bae 0x2bd45bc874c9297)) (q (w 0x2b1c579851e9493 0x252c5244b878b76 0x44c522833d0682 0x129c4c38b8502fa) (w 0x129c36684a70e5e 0x2cbc5bc41138952 0x1a34179867a9297 0x15c42c08616948b))))))))) (q (q (q (q (q (q (q (q (w 0x199451c859f0816 0xb5c5b082990c5e 0xbcc22b8b5f05b2 0x1b34384875101aa) (w 0x1f6a524c4a90c2f 0x29223edc3590926 0x44c3a2872f02fa 0x220c2474113894e)) (q (w 0xbac1028b589493 0x16cc2d585a90216 0xc4441a8341067a 0x2d7e1e08520965f) (w 0x2bd420986eb044e 0xcf418888370b76 0x2de62dd8b5e96c3 0x345c2c1c305c9))) (q (q (w 0xd045b04b898012 0x2cbe2538113165e 0x14925b0c2270dd5 0xccc19889170392) (w 0x2e2e2dd8149090a 0x2b5c5c6cb610669 0x23725c7c8370562 0x1d242dd8ae5097a)) (q (w 0x9944e5843e9723 0x14a449d874d0816 0x2e440638b790b6e 0x2bd422b84130dd6) (w 0xcf41a088370ea2 0x272e0be832f1277 0x2e3c4e589171719 0x1cbc41b89871716)))) (q (q (q (w 0x1d140898b2f094e 0x115c3ed49cb894e 0x2d643b68a550ffe 0xc34181834116f6) (w 0x2cbc4e582ef0212 0xcd2089c17d0226 0x1d0a3edc4bf15e6 0x125431049cb894a)) (q (w 0x129c4e54497892e 0x2e02089c1130c43 0x3545b249cb9592 0x12dc2768b14965f) (w 0x26141318848962b 0x57c51b87050cfa 0x3545b2868096f3 0x149c15c871296f7))) (q (q (w 0xd442c388fb0ca2 0x127c5bd85af0e2a 0x57c0dd8b790e2b 0x1b225bccb3302fa) (w 0xae436c4b7b8952 0x161c47d87f10a4e 0x127c2d786db06a2 0x2dec0be84a90376)) (q (w 0x44c4c384a716f2 0x16a458a874a8573 0x161c59b8a3505de 0x191c305874f06b2) (w 0x23442ed85d70b5e 0x1c2436680d50d6a 0x261c0be86db8e3a 0x129c15c81ab0362))))) (q (q (q (q (w 0x1a3215cc1131666 0x175c3058b6516a2 0x57c51b80d5130a 0x1fc6599817d0e12) (w 0x1b7433a8b5510c5 0x218e0be84a9146e 0x1fc443184a90d8d 0xae45998987094e)) (q (w 0x2ccc30b87448fe3 0xae43f881ab094e 0x129c39742b982fa 0x1c7215cc2b90fe3) (w 0xd6a431c113094e 0x14cc47f4b158c22 0x2d34238846f0e9a 0x20e42d7874f1026))) (q (q (w 0xc4441a835b0c1e 0x14a423888fe969b 0x1d342d7874f1026 0x2d34132883516ab) (w 0xc444c3817d094e 0x18ea15cc8630572 0x204c537845509da 0xae615c8b0a90c7)) (q (w 0x2ca2146c20b0519 0xd6c425860b0656 0x125c1cb80a49653 0x2ca2052c0030c4e) (w 0xe5e0af8a3702fa 0x160427683e91201 0x127c32889d71682 0x98c381868d08ae)))) (q (q (q (w 0x5f40dd839704ba 0x129c38e815f1666 0xe5e08989870572 0x125406885af0149) (w 0x115c38088d10f3a 0x1d0437487470d6a 0x2ca402f805d0ea2 0x18442eb86290fca)) (q (w 0x2cea052c35b0c16 0x1d342d7874f0a52 0x189e12e85bb0e92 0x166a346cb410e99) (w 0x189a260c4c30982 0xe5c0d880a504ca 0x2ccc4c3817d0e3a 0x1d1425382b90226))) (q (q (w 0x12a43664113894e 0x44c1cbc4a70573 0x14a42008afc8227 0x44e08987f08987) (w 0x14845a0891f13d9 0x44a313c5bb0a52 0x13cc2d64113894a 0x98c0c889e28e07)) (q (w 0x2cbc38449e380b6 0x129c0c887430d02 0x21240694afd930e 0x115c3ce83f1092e) (w 0xc444f140d396ba 0x34c3a84497930e 0x98c5be863f092e 0x1d1c51b86810d6a)))))) (q (q (q (q (q (w 0x129c3a187410dd2 0x261c0af834315fa 0x1fe458340d38322 0x1fe618b8ac6892f) (w 0x4841ad82950c15 0x3540c8884911de 0x125c1ae429584ca 0x212447749e38322)) (q (w 0x2bf638481910242 0x22ac24780071105 0x16a42748809076a 0x267c27d847108de) (w 0x7840f1874b166e 0x2bd44a5874d052a 0x1d0c38485bb0682 0x26a14ac749067a))) (q (q (w 0x14dc1eb853307a2 0x204c238846f11fe 0x2bd44a5874c8137 0xa5457e834104ca) (w 0x1d0c0698749067a 0x82214ac987094e 0xa5625382950682 0xcf41a0894b15e9)) (q (w 0xa5430b43d18e92 0x6440af84a70e86 0xf5e19e800c852b 0x38c20983411395) (w 0x51c37545378e92 0xa3c04a46178292 0x272c4768b21021e 0xfc02181d50b56)))) (q (q (q (w 0x76415282d1066a 0xac45988b26807f 0x16a41db8a48821f 0x2b6c10588090806) (w 0x2b92455c097012a 0x21840b484bd018e 0x16ec02c8b150b96 0x29a430c7490322)) (q (w 0x14423789731316 0xcc08788611156 0xd043a68af504ca 0x185c3a4803f07a2) (w 0xd0c29b88370dd6 0x261c0c880d3052a 0x20f201fc4a70226 0xac44aa833503fe))) (q (q (w 0x1445b0893a80a3 0xd0419e8af50066 0x185c41b86eb007e 0x34c14a87430a6e) (w 0x129c08989870322 0xc0c1a08af4807f 0xa54253803f061a 0x24007870a807f)) (q (w 0xcf41a087da80a3 0x43e16484be81a7 0xa5630e85af0dc5 0x1d3a164c5af0c39) (w 0x1f7c2d780590136 0x1d3413287490322 0xd441048af51296 0x1c2438a834f01aa))))) (q (q (q (q (w 0x44c253871d0e92 0xfc5998191130e 0x1584146855c8137 0x12fc476428d8b76) (w 0xc4441a8b4f0a02 0x306060811487a3 0x16b42d583d10dbd 0xc4441a846f16ee)) (q (w 0x204c10285fa87a3 0x240e145378b5a 0x204c29b85fb001a 0x12fc5c4461d906a) (w 0xaec1028a6e8dbf 0x57408282e705d6 0x1b7c20981cd00a6 0x128c18888350c3a))) (q (q (w 0xbac101811480a7 0x14c05f80d9001e 0x2400d80c080a7 0x6e071841305d6) (w 0x4d4082c1c71709 0x80c175461d8272 0xc4441a80528e17 0xf4400d861d069e)) (q (w 0x26c188883506a2 0x1b6a00dc03f0226 0x261c253819102be 0x6e00d803f1666) (w 0x1c745a6826516a9 0x6c1888835094e 0x6e01f8191130e 0x1d2a029c04f0129)))) (q (q (q (w 0xde4276809b8f26 0x108c21e859b0f3e 0x115c1f784990842 0x44e1e187470e82) (w 0x2ab45c3828b0519 0x44c3a6868d0a52 0x1f941a8879d07d2 0x18443a786290f1a)) (q (w 0x22b42d7860b0c1a 0x115c3a4849f06b6 0x6444c380a5029a 0x1d3c261868c814b) (w 0x1d243a686810b5e 0x294131826504ba 0x6c253871d0ea2 0x6e4c3803f1666))) (q (q (w 0x20a201fc30d12f1 0x129400d40a58b76 0x17b416d401b9616 0x98e2dd8b1a8227) (w 0xa360ce81a50ce5 0x16821e8c0d90c11 0x5c2210c2f308ae 0x1afa211c0dd00ce)) (q (w 0xbcc3a8443d96a6 0x6c1cb44c38e12 0x2400786328037 0xd3c510459b801a) (w 0x67435a45ed86a2 0x16ec025851e8c3b 0x15e459f857a8097 0x476385811c8db7))))))) (q (q (q (q (q (q (w 0x1fc2385c5bb0bc5 0x102c247401b8036 0x15d62ba85a88e2b 0x87441d84850669) (w 0x1f6e0c286b28f27 0x1b9a414c5af0e31 0x8ac579483d826e 0x21860c286b08457)) (q (w 0x59a455c1850d69 0xd1c563493b824a 0x2556144894b8696 0xc644a5497986c6) (w 0x63c339497992f2 0xd1c3b64a49830a 0x59c366476d8696 0x1b6257ec63f0bc2))) (q (q (w 0xb144944adf95be 0x2c5606f82ea9253 0x2b1236fc00f0dbd 0x19d249ec0e7127a) (w 0xbaa4efca4913be 0x37c1b1829103fe 0x1a02562c309035a 0x12a590c74d04ce)) (q (w 0x25e600d852912f2 0x3c00686db0591 0x12c26485b30012 0x274c164c94b1442) (w 0x6c1a383630466 0x2c9e5ad84b493a7 0x1d3c599863514de 0x59c2d784a50bae)))) (q (q (q (w 0x82c38e86cd147a 0xa4453b89df146e 0x25e41b184a913a6 0x1d1400d834d130e) (w 0x274e0c288d092f3 0x234c0238573091d 0x202420282290ca2 0x2d0448f851b045a)) (q (w 0x131418a85bb0c4e 0xd84313c5290096 0x2ca600d8979036a 0x1d3c22b88630ea1) (w 0x16bc06a880104ce 0x1c243468a3d0d02 0x5f459986cd0e3a 0x101c4c381ad0366))) (q (q (w 0x25e40da8b2914ee 0x6a346c4a50036 0x1d144bc868d06c2 0xc641a582c886c3) (w 0xcec00d83610626 0x60435b42c98036 0x12c26486de8303 0xd861a583471296)) (q (w 0xb9448b80d90385 0xc241b0468d85ce 0x23b2431c01b0592 0x259c47b851f065e) (w 0x2b1c1b884c70992 0x16ec19b83390dbe 0x6c164830910c6 0x270c1448ac4866f))))) (q (q (q (q (w 0xf040e6433991d6 0x1b7422b863a90c7 0x2b7c36c86750d9e 0x2c842aa874c8d9f) (w 0x1b3c0b485dd1072 0x41c29b821309da 0x75417580c70216 0x41e53b817d146e)) (q (w 0x17c42e58a3d02cd 0x7843668b210496 0x5f42528a37020e 0xc241b186270e8a) (w 0xce44c3834d11d6 0x41e19b801b0592 0x148429385530e99 0x20e42f78249042a))) (q (q (w 0x29dc36681690bba 0x1d1451b85bb13be 0xbac06380d910c6 0x41c12e828903fe) (w 0x23ac2098309069a 0xb244c383370672 0x129c00d833b0036 0xd2c1a386de8037)) (q (w 0x42e08582ea820f 0xb2635281a30e75 0xcde0c8818b0d31 0xce60c881a30d21) (w 0x7b427d8a6f0bf5 0x90612085508b97 0x17c60c581850d1d 0x17c434881970d55)))) (q (q (q (w 0x189e31a89d08be3 0x186427684ef0135 0x18d43a788bb092a 0xfac2d783790f1a) (w 0xda42ed85d707de 0x1d4451e89d31002 0x1c743a387410d6a 0x1a6c04dc74d019a)) (q (w 0x1d0c11f801b07c2 0x1b3e1448b4086d3 0xddc25e858d0ca1 0x13dc294804b1012) (w 0x294367840103ae 0xda41448363036e 0xd8419d823f0036 0x902025c23f0676))) (q (q (w 0xcb447d84d10a4e 0xa6424984ed096e 0x12c453785870af2 0x20e431a874f0fba) (w 0x16bc20586070c8e 0x17642ed85dd0bae 0x28f43a588d10de6 0x33438e874d0d6a)) (q (w 0x29611f801b0d36 0x1d0a0dbcafd0969 0x14dc2e58455014a 0x2bec19d8347020e) (w 0x8fc00d804b0da6 0xc1c1a58af48097 0x1d42025c04b0602 0x12a052c69b08c6)))))) (q (q (q (q (q (w 0x2ad4364404b894a 0x17c402586cc820f 0x1caa025c23f0036 0x294258424188c6) (w 0xd86277863a8513 0x268a025c34d0095 0x12c3974369860a 0x1a14028404b894e)) (q (w 0x1a3c0d0867280a3 0x12a402544019602 0x14de27787388097 0x2322120c2410d2d) (w 0x1a42303c69b147a 0x19c2323c18f0342 0x191e32386750316 0x1b3e34d81970d69))) (q (q (w 0x1a043a687990e95 0x2d5a45dc69b0ea2 0x207a464ca3714ee 0xd1c4a588d1897e) (w 0x11d248bc58714da 0x29bc40984310a02 0x11d44a5843092f3 0x268e5378813074e)) (q (w 0x1d3c4e8c5af0e39 0x10ec07f89a313a7 0x24d255ac90b0616 0x26a562c3550096) (w 0x11640c58903069a 0x23941aa804b156a 0x2aea55ac3550096 0x12f456fc5390a52)))) (q (q (q (w 0x232a335c66b0696 0xcec55a4afb8a2e 0x15e42878488956b 0x161c205842f0b72) (w 0x3fc51e809b0de6 0xd3422c843b0316 0x12c55a83071206 0xd5402588e506aa)) (q (w 0x26c48589d28137 0x9c4fb409b8676 0xa2255ac2eb08a6 0x48424981650f42) (w 0x13842bf47a18912 0x13542ba42bd857a 0xb0c26d807089ab 0xb8422384e689b7))) (q (q (w 0x13544c884db0b46 0x124215ec417057a 0x28f40b244d58f42 0x175c4ed807089b7) (w 0x124c3628165071e 0x20ac24484d50242 0x31c07a80ed10c6 0x139e20b8935156a)) (q (w 0x15d608f81f71035 0x190408f80271429 0x11542278451004f 0x12fc004889a823f) (w 0x1b1620b8ab48b47 0x1e861aa804b1205 0x276e00680091595 0xbaa50ac3470575))))) (q (q (q (q (w 0x13ec26e89a3057a 0x1244f942bd94de 0x11da26ec4d50916 0x114c1ce84df124e) (w 0x137447644df889e 0x31c2738917082e 0x12c424987ff01ea 0xd3426d85d70c6a)) (q (w 0xd54025823f0e86 0xd5402588e5018e 0x27e428a84d489bb 0x62c07f8743082e) (w 0xc2c16f88e5018e 0x26c0c580ff09ba 0x2b141aa804b0b7a 0x12c362874289bb))) (q (q (w 0x230c39444e786aa 0x2b1404d84e69187 0xe7423b44e789ba 0x139a23bc44f08a6) (w 0x139e1aa804b11ca 0x27bc2d183511445 0x12c20b882d13ee 0xc0426e823f06aa)) (q (w 0x2b142738743060e 0xd5402588e50136 0x115440980a489bb 0xc2c183876c89cf) (w 0xd5402588e509ce 0x137607f84dd08c6 0x1234020803d0131 0x80c0ff81c310c6)))) (q (q (q (w 0xfa450a82e511da 0x18d425884b50926 0x23241a684db0bae 0x8fc06380f501da) (w 0x2852273c3550096 0x139c1738ab50c82 0x139e11f83550096 0xd2c2d1caf90ed5)) (q (w 0x2cb42738301060e 0x23b400382ba8603 0x164c2fd820503f6 0x1de2161c2c30b56) (w 0x17ee12084e78b5e 0x118c2fd830b0585 0x3fc11f830108aa 0x13743d0809b0316))) (q (q (w 0x12c472409b958a 0x2afc2ca42c386aa 0xb0c04d430190ea 0x124c49c409b8676) (w 0x12c47286cc8587 0x26e04d84dd86aa 0xa9a2cac34d0be1 0x13bc43242a781b2)) (q (w 0x12c472869a8bf7 0x257204dc09b06aa 0x204c4c18a7d0216 0x39c362410b8612) (w 0x13e440489168d8b 0xc24537810b09f6 0x1dae47287508217 0xc2450b89030216)))))))) (q (q (q (q (q (q (q (w 0x1db61aa804b0136 0x22941a3828715e9 0x6da432c1b506c6 0x28f44328a77146e) (w 0x1e8404d8309069a 0x1e8622b8742836f 0x12c472876d036e 0xc2436241b786aa)) (q (w 0xd5402588e5036e 0x18ea0dbcac50136 0xa1c2cd46c584ce 0xd8c45286b9068e) (w 0x6dc0be81851492 0x274c04d8309069a 0x26e1aa804b11ca 0x274a0dbc4e70e55))) (q (q (w 0x26c26e44e791ca 0x13760e285248137 0x26a2cdc6b90b35 0xef4082409b8676) (w 0x1a9422c87568d73 0x21960308a0c8edb 0x27ba43ac0ef0f1d 0x20b620b8143105a)) (q (w 0x239c23b89050861 0x235440d4431882e 0xec2452c0410106 0x24821d8c00703f6) (w 0x28740bc48c9827e 0x2b0a46ac0f30762 0x5c01c423d847a 0x239e25288e68073)))) (q (q (q (w 0x2bb21d2c23f0749 0x15044db48ed81be 0x222e169888a920b 0x217a2f6c3430bd9) (w 0x14fc569485f894e 0x1e262a187888a7f 0x2d8a48bc54b16e1 0x6a458e492782be)) (q (w 0x2196254886492bb 0x2ba2426c5431099 0x15244ff49b78a8a 0x28362dd8aa093ff) (w 0x2d92418ca4f1061 0x6343c54a15831a 0x172e18785ca831b 0x23520dfc1bf0535))) (q (q (w 0x130430c429b895a 0x186625687e28983 0x2b523c5c54310bd 0x7542e547e38a8a) (w 0x217e0228a248b97 0x235607780e90389 0x2bca524c1c70669 0x99c1b042318462)) (q (w 0x1ca4393872b0cfa 0x1de42fd877084cf 0x16bc41c868b0eea 0x2a8625887798c72) (w 0xeec53b87790969 0x99c5508493091a 0x12c11f866b126a 0x37c046426786aa))))) (q (q (q (q (w 0x2361b1845507c2 0xcec1aa804b09cd 0x19ae35c848c89cf 0x18e441c85fb0e95) (w 0x1d44340874d096a 0x2394481863994ee 0x6bc0be83e1126a 0x26c1aa804b035a)) (q (w 0x25e428588fa8d73 0xc2c2c389a3085e 0x16f404d81ad0d72 0x1ae61aa804b09ce) (w 0x2361f083090119 0x2c521d5c2870755 0xd8c148840103fe 0xd342004291869a))) (q (q (w 0x239431c82910612 0x1ae4481808d126a 0x8fc1aa804b0136 0xd2c1d58af4811b) (w 0xd5402588e5011a 0x260a046c6b9068e 0x20d41b1810b057a 0x1ae4046830b062a)) (q (w 0xd5402584e70b7a 0xc1c4a98a12811b 0xcec0be85a304ce 0x26c07981af068e) (w 0xcec08f808d0696 0x3cc1aa804b126a 0x42e11f808d0136 0x42c20b843113ed)))) (q (q (q (w 0x12c47289350b7a 0x6b404680f306aa 0xf742de410b8136 0x2e43e58a9308a6) (w 0xaec003800b016a 0x3cc18582e70676 0x29f208fc1af068e 0xbac08f85bd057a)) (q (w 0x6b4085830b062a 0x3cc1aa804b047e 0x2aca085c09b011a 0x5e414d8a1d060e) (w 0xdd4007411f81e6 0xd2c1d5830908ee 0x15d44528ab3016e 0xd1c19d811f12ae))) (q (q (w 0x3cc0ba81790082 0x2acc534881a823f 0x3cc0ba81790082 0xa4620b88e284cf) (w 0x5d40bc80411036 0x137c1d8429b81e6 0x47c2de829b0836 0x99c184830701e6)) (q (w 0x23408582670616 0xd5411f804b0136 0x26e2d78720811b 0x42e04688e50e89) (w 0x19f208fc3791171 0x1a5a133c68b0b5e 0xaf6353829b8b5e 0x1d8a184c95d0ddd)))))) (q (q (q (q (q (w 0x70c530430b8136 0xdd6004800d001e 0x1c821d5c2af038d 0x1b421d8c71f08ae) (w 0x6064ef86830302 0x1ada218c5450a3d 0xfcc338447782fe 0x42c4c344df88c6)) (q (w 0x181c366410b8bfa 0x15d62d7872689cf 0x1b7436883610ce9 0x1d5c22b876086c3) (w 0x16bc39546078eee 0x115c3ac83b08c73 0xd8a1d8c30b036e 0x1e34260468b84ee))) (q (q (w 0x1a9e1578ae08983 0x135620b83c109a9 0x206235cc0631631 0xbf4336471f81da) (w 0x1b9c30f86930eaf 0xbf434947598c36 0xce436547638dce 0x80c0fd4777866e)) (q (w 0x6860d0867e8ef3 0x168240cca43048d 0x184c3c687c10a6e 0x14de25a863f0c6e) (w 0x229652c81a51509 0x228615888991141 0x226a471c1a91241 0x25ba4a9c2af01da)))) (q (q (q (w 0x20de06c8837112e 0x2ae2408c1ab1021 0x64435e86d9025e 0x1944264897833a) (w 0x268e4ae861e92af 0x2266157889912dd 0xcd21ebc34107ad 0x28924efc2210292)) (q (w 0x28764678a138782 0x297c07480f30dce 0x20241fd82aa94fb 0xef4567848d0892) (w 0x112639783fb80ca 0x13bc362867f0e6e 0x1b9c07c8149130e 0x1cba542c69908c6))) (q (q (w 0x2a1405780b3110e 0x25a2443c73914fa 0x24e41e08a7d8b6e 0x221c37388a1044e) (w 0x150c43789cc950b 0x12f4542872f0776 0x1aca437c8871142 0x21bc0cb88878686)) (q (w 0x20dc03a486f8d32 0x2a1652f80df02f6 0x36437381491439 0x255c3974a1d81ce) (w 0x13bc362867f1527 0x56c08d4aa18e72 0xef41d7848d0f2a 0xc34019872f02b7))))) (q (q (q (q (w 0x1cdc3738aa107ae 0x13bc362867f143a 0x28764c388370e72 0x28740a481470dcd) (w 0xf140a78498943b 0x1f940b380890966 0x195c32a85e10b9e 0x19fc02d83f30bf6)) (q (w 0x1cd439689870cf2 0x53e1868b668113 0xcc01f81b11279 0x22420783d7061a) (w 0x20dc073844f0dce 0x115c22e84610e62 0x2a143658a1d08aa 0x221a01fc7390e6e))) (q (q (w 0x5f455c86cb030a 0x1acc099883c8113 0x6c652f86cb030a 0x42c437803f0112) (w 0x1b1417e8670807f 0x14da044c4ef0cda 0x224351876f05fa 0x1b5c17e818c878b)) (q (w 0x22604486a30d0e 0x1a6a22ec5d702d1 0x19b417e86a107f6 0x1d9c1fd874a88c3) (w 0x22b2044c08908c2 0xfc4c382650586 0x124c059887a88c3 0xc8c106809c8b9f)))) (q (q (q (w 0x5ec17181b90cb6 0x12d40f083e90b9e 0x1643cb87e5048e 0x22b4425860b0c22) (w 0x8541a183c506b6 0xabc19a833d043a 0x99408584610eb2 0x1d62106c987007e)) (q (w 0x42c1068149028e 0x16c22e420d930e 0x99426f86710b32 0x1a841fd445d88c6) (w 0xfee348845d014a 0x31c23183e101e6 0xd0c0de445d8292 0xdf41d7837689bf))) (q (q (w 0x118c350840f014a 0x11541f08451089e 0x254c349845d0292 0x261c106846307c2) (w 0xd0c347420d807e 0xfc106819d0346 0xdf610a884a841b 0x2c50943af866a)) (q (w 0x173e07388cf08bb 0x17ee3cf886b1551 0x12342fd83bb0e95 0x183c249878d1072) (w 0x9941ad88ad0c1a 0x29c22fdc987007e 0x19562eb860f8c16 0x31c40d467982ca))))))) (q (q (q (q (q (q (w 0x51c0a286090cf2 0xfc2fd812108c2 0xef43a14461930e 0x2c07388cf144a) (w 0x10c53e848c8bf7 0x6ea3acc17b008a 0x476186811d029e 0xf5c26483c112d1)) (q (w 0x113c20780ab023a 0x89c19a834308ba 0x42c2fd88a10eb2 0x118422b8455041a) (w 0x47607386ec8157 0x182c17187971459 0x854579835b061a 0xcd419e87550682))) (q (q (w 0x47440d82af12a6 0x261c01f82650156 0x2ae2308457041a 0x52408e81471035) (w 0x83423084570156 0x2ae41a186aa8157 0x6440ce817d041a 0x1aaa0a7c03f0156)) (q (w 0xf420ddc141026e 0x4bc319420d81be 0x4cc304413d827a 0x53c0dd813d0d56) (w 0xfc055819d0322 0x1a94161892c807f 0x2ae01f810b0e76 0x103c49e88b50f29)))) (q (q (q (w 0x2c1a1815b13ee 0x228422e82eb0ef2 0x173c3b483d7061a 0x16e2055c03f0156) (w 0x124c2c0848d0a26 0x53e17e892d0fee 0x1a920adc5eb06b5 0xcd4303814f106e)) (q (w 0x2ac30f82af12a6 0x2ae01f810b0e76 0x2ac0a481470c3d 0x225c16440ab807e) (w 0xfc39d80ab02fa 0x2134397403f8216 0x13bc362867f00c2 0x2ae07989870e72))) (q (q (w 0x53e3808493126d 0x99433682fd0d1e 0x6ec0a786ba8377 0x2ac13283c512ba) (w 0x261c08580f307c2 0x1b14224867e8157 0x1ce434c84ef08c6 0x118c1fd414f8e6e)) (q (w 0x3e40a78089018e 0x2c4c3810b0156 0x255c3664089818e 0x1c0433940ab86c2) (w 0xef42468493093e 0x124c478414f8d02 0x6ee248848d0816 0x39c59984570782))))) (q (q (q (q (w 0x1552044c0c70112 0x150c1f242c3932e 0x2a4a032c065077e 0x19fc2d7873d13de) (w 0x1cf2164c7370d8a 0x2ccc4f782e38b5e 0x1c6427782c908ae 0x1ad2164c7370e72)) (q (w 0x1234249849f0e02 0xfa40a780650782 0x13bc13286c50586 0x114420b8026829f) (w 0x115c5998027889e 0x53e4c3814f08aa 0x1d2a1dfc4931159 0x9941df848d077a))) (q (q (w 0x113c20b86ac877b 0xef422a84571666 0x224164814f0e4e 0x22601f89870216) (w 0x53e55c829d0ce1 0xa740d0c1a10d31 0x24da164c17d1572 0x61435983bd893e)) (q (w 0x1aaa164c2c90d96 0x6440d1814f077a 0x5f4164819d034a 0x1cf2044c10b0112) (w 0x1c6439785af135e 0x22401f810b0dce 0x1f444ca881a829f 0xb2622a84571666)))) (q (q (q (w 0x99e00886c304cd 0x99c03781ab0d35 0xbf4476817502f6 0x13bc33686c505de) (w 0xaf420c891884cf 0xb2459987d11036 0x99c22a845708c6 0x1a6c4d782bc84cf)) (q (w 0xeec0dd42c98ec6 0x31c06c811d0dd6 0x71c0e182e88377 0xeec2a18988877b) (w 0x1ed41e8c4bd078b 0xeb4088809c87cb 0xd40fd820511c2 0x28a417483930176))) (q (q (w 0x22d44f782b3083a 0x1d2434085af0e9e 0xef41f280850e3a 0xbf41f482c90376) (w 0x19b436282c305de 0x261c13384ef04ca 0x4744f785a2810b 0x1bc40e681cf03a2)) (q (w 0x118c599871f0d26 0x42c042845508ae 0x115c4ca8b32810b 0x107424583bf08aa) (w 0x1c9c30d85af0ee2 0x994044803f010a 0x5d2042c987029e 0x6ee3498609041a)))))) (q (q (q (q (q (w 0x2484083849f12c1 0x68c0dd89210d56 0x2140be819d0322 0x21601f8089029e) (w 0x1961f480650e5d 0x2cf430180c905fd 0x17840e585c302ce 0x18fc160826104be)) (q (w 0x240429b82c31002 0x1b1433f8065096a 0x13bc37287350e5a 0x24cc34c40658e72) (w 0x115422b84631666 0x1cf40a186cb00ca 0x4844c382d30b5e 0x113c59940658e32))) (q (q (w 0x1cba044c45508ae 0x1ea41f483791172 0x15f425b85811202 0x2242d7873d0afe) (w 0x1b9c05a80af016e 0x1ce4277871900ca 0x37c0cb869880cb 0x5f409681790d66)) (q (w 0x4e4359414f8082 0x1940a786cb030a 0x6ee3ed86ca829f 0x53c373813f026a) (w 0x19e4348406580ca 0x12220a7c66d05fa 0x59420585d70c4e 0x39c59980ab118a)))) (q (q (q (w 0x2ae13280c7029e 0x2620a7c22f0d01 0x53c17588e10ef2 0xb0c17783e90156) (w 0x484277866d0d8a 0x50c01e804904ca 0x261c01f80650082 0x1d2a01ec0850216)) (q (w 0x12243b88417109a 0xf439383bf0b5e 0x194020804904ca 0x2140858987007e) (w 0x105c4d08870807b 0x1a8434882bd09aa 0x2ccc01380c701ce 0xf422a845708c6))) (q (q (w 0xfc04280490286 0x231420584b8804f 0x52c304811d093e 0x2bc47686930dd6) (w 0xef201ec121018e 0x47c3d440ab827e 0x15fc2be84b70b02 0x1304306411f87a2)) (q (w 0x16bc380835b092a 0x47c38e87410d6a 0x13bc0a580b5016e 0x47c09a83bc823f) (w 0xfac1f7803d0156 0xb0c17782fd07d2 0xf613284ef0cda 0xefc05b84b90e95))))) (q (q (q (q (w 0x261c132803d0c36 0x2bc08e8692807b 0x2dc20b82948157 0x118c59980ab0112) (w 0x194013803d08ae 0x9e085803f010a 0xf609680df0d1d 0x5e2055c1390d55)) (q (w 0xf60558041007a 0x2ae098813f0c65 0x2ac30481350d55 0x6740c881a3007a) (w 0x214032802702fa 0x1d32013c03f0216 0x1af4380888912ae 0x12343038493093e))) (q (q (w 0x16bc3ba83c11056 0x1ca4085873b130e 0x21c201ec027007e 0x8bc4268b051186) (w 0x1ca42d787750ed2 0xf402480410e9a 0x16f201ec03f004e 0x10742bf84910a2a)) (q (w 0x1ca42d787750566 0x1eb43fb40498c3e 0x16bc3ba857d0b02 0x2d405780b70112) (w 0x1cec01e861f0092 0x9c01f87290216 0x1b6453f89a2807b 0x6940c886bd0d12)))) (q (q (q (w 0x1cec01e817d033a 0x2372013c10b004e 0x9a01ec545044a 0xabc19a40278bfa) (w 0x242c4fb403f8446 0x6740c886aa8093 0x64436640658376 0x127c24540858e5e)) (q (w 0x2ae0c886088113 0x47603281b10266 0x1f2a055c0ab0dcd 0x151435c411f80e6) (w 0x4e61dd87508267 0x2922013c0270ed5 0x9a01fc03f0446 0x8b4434414b9206))) (q (q (w 0x16dc592414f95be 0x2d405b857e8377 0x6940d1867083f7 0x5040ce813c841b) (w 0x4dc08e413d8362 0x674319411d80ca 0x99e17187188363 0xa34359819b0cfd)) (q (w 0x26241c484bc851b 0x141dd85430f16 0xbb406f8322852b 0x7340e181c7020a) (w 0x13242ae41d183a2 0x52424642c1898e 0xe7c1c742c9876e 0x1f0413287f285c7)))))))))) (q (q (q (q (q (w 0xbfe20c887a85d3 0x1e3a191c88b1685 0x116c34d438981e2 0xede06e8856871f) (w 0x15a1dec143126d 0x25c04e8235846a 0xf465078070877f 0x11421f2c8510e0d)) (q (w 0x1b421f5c021003a 0x61e323869f030e 0x1a02042c0850e89 0xfbe3a2872f034a) (w 0x1acc34c817f0d95 0xfee0c4868e82ff 0x279a224c0f113e5 0x32c3c1446185ea))) (q (q (w 0x67c34144c19612 0x1bba0cfc20d0d3e 0x13fc4b8420d8346 0x13560478892898f) (w 0x1a2a1fdc18307f5 0xe0c3e245378632 0x1adc0c186d08aab 0x592032c0650e66)) (q (w 0x14a4558455d8ffa 0x173e2fe89868b87 0xd4a2f5c0f5128d 0x9941ab45fb83aa) (w 0x67c0d087328c07 0x181e595865c8343 0xd7230ec61d0e5d 0x65435546279366)))) (q (q (q (w 0x5fe0bf83fb0d22 0x4be09784ad1081 0x16721fdc95d0d25 0x18743a2459d85e6) (w 0x1c340c886c68c3b 0x197645d87448c8f 0x2342339c2071305 0x19e43a64689958e)) (q (w 0x712345c72f0d9a 0x1a8617689dd01da 0x2d6456482cb05cd 0x79453382ea8d57) (w 0x2b72355c5bb0d56 0xc8c36346ad803a 0x78c08943238d3a 0x8400b83ac8227))) (q (q (w 0x1c2440286cc802f 0x7c0fe469d8e86 0x1ae62c888f88d67 0x8840a489f104a1) (w 0xcfe09d833e8d7b 0x1b0e002800b01f1 0x109621280a10b7d 0x27622b1c53b0ac5)) (q (w 0x8dc2b145bf8a6a 0x14b455746ed8f8e 0x40405081648e03 0x5044df40a18192) (w 0x1c7e1dd874e8193 0xa8e2c285f70545 0x22e22c2c1ad02e9 0x11721cec3a1073a))))) (q (q (q (w 0x18a421f445d8952 0x1c9e2058b0c8bef 0x71e48b8077038d 0x1cf615780af0669) (w 0x88443f88810019 0x1c9e2c087268eab 0xb9a3acc04b0e65 0x8e404f47638606)) (q (w 0x2455e42398466 0xb2c5794767801a 0xf964d983e48ed3 0x2a8a278c4f10b4d) (w 0x2dbc57a476b8a52 0x1dbe47c859312ee 0x2429985470dfd 0x1f1c563800f001a))) (w 0x164c3b788530dda 0x23e435c89770996 0xa67 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,8560262142083443318919),(13,14966702233),(19,74962256289212361784475745),(28,114910240563337),(30,15168037003),(31,6899906538516784431238),(36,8486502191235264069766),(37,1004403328727646255),(40,810742502202146832),(41,53198639728292136364368008),(42,53199119357155448965939336),(50,105563720744993),(53,932325396946477102),(56,133605160050886),(58,864778549428609088),(63,87420771762222),(66,113262583857185),(68,122059884830874),(70,106115153797167),(71,16711983320),(77,12483190880),(80,708186330525489717430808944659),(82,1117005967486885977),(83,534854176828936409132123234440),(85,58034269170230913495998497),(94,136125575894832257351907518491613175422997),(96,55617266144289887205113992),(100,102816283877515),(105,125356876300442),(107,716156463526002742),(125,963870386017198219),(126,7896026205551691227270),(130,828762946549137542),(131,133053390503966),(133,14899749047),(135,1103507265045233832),(137,31131869222130632009891854),(142,58035339135439730027274273),(143,7932924206644854997131),(145,136355616858326),(151,968376734893449369),(153,96768768483467),(156,16644661368),(158,58035339139943329654644769),(165,9150621010532305518689),(167,132506319274158),(173,2398292928205697630240),(191,864778000343957537),(192,86871888756769),(195,86871620321313),(198,2398328957001978265617),(207,83572547919905),(208,105563317993505),(216,47153494035810483368894497),(219,136355683713144),(221,1085498367382626480),(223,2028404386284037923462673126735878),(225,91819019944070),(226,94018043199622),(227,62568515887658852229988495),(228,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(232,74960485190077466081837190),(239,23757471843),(252,71939609680754869359984774),(253,133605830647955),(254,1035927981128999046),(260,1121509569329463449),(262,5387070839943407607833),(268,4929100957977402469016370397888576),(271,127004197142558),(276,837765199746654346),(277,1026919682966642856),(279,13960339598),(280,1067478468093370536),(282,918831641232777354),(284,936843840987472008),(286,130302598029450),(288,9150422813660022513722),(294,1292558934397468686),(305,69823805015486530030190735),(307,133053793386560),(321,7121262966551994310710),(324,106394622638973019944091680),(326,864776900026572833),(328,1094496769671291015),(329,1080969475564880016),(330,8929156479064548163719),(333,102264782872600),(334,8191075032088930558091),(335,11437499272096421175318),(336,11289920813158069854226),(337,35365286459710967164330002),(339,828762948898070675),(341,936862535504150670),(347,837769598330101906),(348,14966964254),(349,1089973376486105234),(350,133053390454808),(352,132507124932816),(353,34155991763778153507848224),(355,117657945710681),(356,999920077314154635),(369,1049465170840576134),(372,34154552733070276633559054),(379,1441187618443493401),(383,999920077985243283),(384,74962440810696296556298390),(388,67101249760372774411485280),(389,16241868896),(394,16712081601),(401,963870386419859479),(411,864774697848676383),(412,711652310518341665),(415,8412557571358597644445),(432,5030428814283527379512238442545182),(434,1468229558448218118),(435,1522279351851835410),(436,136903694672053),(437,14794739153262386675778),(442,4827785482884358016825210912997544),(445,136349643120727),(446,6309079233575879180302),(447,16309387477),(450,8892402597007952429086),(452,8191322730618527293575),(455,927825094242934871),(459,1826846),(462,14564319433),(466,1080969473349263407),(469,842273747645841542),(471,463043377573595008880301309966),(472,1117025762857664601),(475,932333094467477639),(478,122060555935883),(479,515044717463179285298995609736),(482,1017927327722881162),(485,130857051988138),(486,62871706699349633019265160),(487,8781677124059494170763),(488,73450766964290252902662348),(491,125356876300427),(495,1071978771065200775),(496,136353804386393),(497,963883580156289113),(498,1116998272919207993),(501,999917878961627271),(503,113262583742497),(507,941366135332012048),(509,549693438037000790127145959448),(511,1085492868750647441),(512,702645114417979425),(515,131955422773392),(516,13577348635934797389872),(518,1121528814004633821),(521,100616656593031),(528,113643491624268673533354039),(529,5903674260600472608903),(530,16617236399593237087901235419493253126),(533,1089992620221554834),(535,9187577548526832779416),(536,129757540114602),(538,1085492868817739976),(539,1044962120432017583),(542,9150404801458388541468),(548,968372336846889098),(558,8929188004810689036427),(559,1040432130981970062),(560,4827785482278861670450123669446678),(562,1121521666105204940),(566,1121523864993988761),(567,1121521666105114777),(569,14564368591),(571,702614320642777113),(587,11843201539279130247199),(588,30226576963107594317611036),(592,125359158263965),(604,14765670607),(606,16242229475),(607,1026919683100868776),(608,2398324445156013719577),(609,1117005969499889721),(611,1121528812863414441),(615,13208413754460270772294),(617,13208332681418425950255),(618,9187577558973267247304),(621,708163969013848120569928867862),(622,8781668103662005731462),(623,864793943598104720),(627,708163969013848120577982390304),(632,616567892525618061064776859854),(634,8892402627248079315142),(635,132506654736553),(641,1117024664621465768),(642,1080992019110232232),(643,74962293209726508034818248),(644,74962256325246109491724454),(661,132506319446221),(665,136905372786904),(667,869290946692645017),(671,1085463728873529489),(682,68916963040788673559994503),(683,130307765969102),(686,16926990787607296603275286),(689,1121528813870252208),(692,931039112868091513011654033446),(693,12618099930801560543254),(695,93696068076206599713513494),(698,126456320385126),(705,13872496542212319518776),(706,8191223650876633850006),(714,869281599702442017),(716,1020099166546597742856454406176),(717,810742502202245148),(718,1042418959786412277015595376678),(721,1089973376486047912),(728,26576044090),(735,132507124760749),(736,14942159955973048975366),(737,16174882992),(738,1071953480082833547),(739,3449143),(740,4169450593402942259232),(741,1121523313292009641),(742,3547439),(743,1818670),(744,3514649),(745,3547417),(746,3416349),(747,3383583),(751,1116998272918749241),(752,3547423),(753,130857051840685),(754,14499591248083033849922),(755,3252579),(756,8191075032089131950227),(757,8191327264457543311495),(758,11275575354),(759,3481903),(760,711654513232846881),(761,1040432131183337622),(763,1860035030454779926),(764,1589801458478759958),(765,864793394580627612),(766,1818799),(767,1544765462205054998),(768,3547447),(769,1441214007528063023),(770,2629947),(771,1072180897788982561040507330582),(772,711649014735487006),(775,1855545173246074912),(777,3547457),(778,16175087821),(779,113262248288390),(780,968361891486441614),(781,1035908187906162790),(782,113262583840801),(783,1080944184179867760),(784,1826902),(787,96723215973969593341706272),(788,3383639),(789,3449175),(790,26599578134303431016497166),(792,16175136976),(793,702641815480746012),(796,136351925076083),(797,34155991763778151360233489),(798,1116972981198831736),(800,1035943925054292115),(802,3383655),(803,819741997962543137),(804,1400676665629884454),(806,238048629882912),(808,16376537308),(809,14206428078128464511811598),(810,1292595219824762912),(812,222109201236019),(813,8855301948225745174700),(814,74962256289203563611160632),(816,36574286124867380446691360),(817,1040449725315760270),(819,1693488165703065656),(820,133605831123122),(821,549711876000568456122660438150),(822,299615645461891771489036132384),(823,3088727),(825,9187573055373639557289),(827,4888650045273050160963861810184224),(828,34154552692529633180205078),(836,9187573048773214306472),(837,594273485620954004240340303894),(838,828762948696744074),(841,684627416971264024),(846,529900603209179353420405145614),(848,64986515114354248252702858),(851,968376736571383955),(852,129754184671371),(853,564568062428483459448483168406),(854,8781474434036232544391),(857,1035927981128999055),(862,56524034368044643432644747),(864,1071984816164249742),(865,963857191877664907),(866,34155991763778151293124625),(871,927827295346630689),(873,136904567341208),(874,105563720646689),(877,9003105606937009897652),(879,8412544060560386654376),(880,819735405792378934),(881,837749804301860922),(883,864771402066083904),(885,113259496685702),(887,80273610948704),(888,125903880405126),(889,26599578134303431016529945),(890,238048629948448),(891,8781492448984833540251),(892,188570606698528),(896,1121528813869990061),(897,1121528813870317752),(901,124259780747437),(906,120959836307539),(911,16242008178),(915,1094477526070108243),(926,842273747041968275),(937,121508249124892),(938,71939498824640145560551563),(939,299615645461891771488432029721),(940,1004408282301333551),(941,119311374590104),(945,824258249557745814),(947,71939498793112199188775054),(948,1026922431410167976),(949,1121528813669073096),(950,8855401009271242760281),(953,9150620988537844391975),(955,864778000075071521),(957,129755929600175),(958,125359158403281),(959,8781650092016033931406),(960,2629919),(961,1445673074652561430),(962,1117019159009239136),(963,4464580488031405129753),(964,999912930488230030),(965,13893157006),(966,3449209),(968,4464634540573453647904),(969,1071979319411490989),(970,1026940026482163865),(971,3383599),(972,36574175471427282584936465),(973,36574286124865180886564896),(974,12986944725439260139551),(975,13872496542763753201752),(976,963883578075914329),(977,1589788262728384526),(978,132502896615563),(979,9187577559523492823249),(981,136904768422069),(983,74962367014717751138255046),(984,1094496770007425226),(985,1026937277300465809),(987,102816082608270),(988,11142297321521979711530),(989,828762948495417479),(990,1094507215367856330),(991,3023151),(992,11806425149669892284448),(993,12987016787981636935697),(996,1094477525801844870),(997,968374535870169230),(998,8191075032088930541703),(999,999917328803635350),(1000,824246153117778006),(1001,102266796662930),(1002,226503757856800),(1003,10551974489564368805902),(1004,837771247731761298),(1006,136905506832562),(1007,2398292919958622093326),(1008,10536615994),(1009,842269348726972551),(1010,3514721),(1011,2892097),(1012,3579082725450198679584),(1013,29319845686869884500394006),(1014,86322065752122),(1015,8781690611216795689130),(1016,14966849600),(1018,3383607),(1019,4464634531777360625696),(1020,9187500967539139477657),(1021,19647073926779507122053142),(1023,1876188),(1024,29319698112917294823981078),(1025,26599578080260235488083990),(1027,1292563332980850710),(1028,15302631624),(1029,1117010367546597430),(1030,12654903332112488210463),(1031,8191286716664982528139),(1032,8191196629278802469009),(1033,136905506881720),(1034,133606032556210),(1035,999901932284985486),(1036,91281500304216125042147366),(1037,824241204979908742),(1038,869296444452053046),(1039,136905506963634),(1040,133606502359210),(1041,2398292928205429145614),(1042,118208238706835),(1043,136905507012824),(1044,105565599457344),(1046,1094492917622554763),(1047,14508844000472858901004302),(1048,74962293218737005958398120),(1049,8486340030308973068315),(1050,16711983288),(1053,15973564589),(1055,8191070527389791625366),(1057,71939277589826895831220359),(1058,13872496542762679066649),(1059,55616823422433217888854151),(1060,157784281055264),(1061,2398292928205697581070),(1063,87421577379936),(1065,1085492868750647503),(1066,13872496542762075086873),(1068,7852630109),(1069,130857051578507),(1070,9150310227517561577527),(1071,599230082293161386320573096075),(1072,6862891410292029530143),(1073,111611772813446),(1074,87971601719435),(1075,13872496541113814548536),(1076,16175087786),(1078,7084261359569871495198),(1080,1026942774925672648),(1081,999917328333758611),(1082,8191178615430451437703),(1083,279794095952431733781381193750),(1084,2398328961401299927062),(1085,999920077649698963),(1086,15839494325),(1087,130853629173902),(1088,1071952929991499918),(1089,1103514963975757970),(1090,102816283967647),(1094,999920077112828063),(1095,68916963067816319242567830),(1096,13872496542762007986201),(1098,122059885076619),(1100,69520134534379144305860742),(1101,8486326530506415587462),(1102,106115020226720),(1103,1121526064889823432),(1104,73450729886136376067539078),(1105,1094477526070542490),(1106,58034896418080613427060769),(1107,132506453745868),(1108,1121530462131003561),(1109,927827291655118879),(1110,3579082729848245190688),(1111,8412683683694915084441),(1112,87971601817742),(1113,1094496769738989718),(1114,14899847322),(1115,1094498969164882074),(1116,13960339654),(1118,1121530462063894697),(1119,136905573990569),(1120,999917328870744214),(1122,26599578134303431016529942),(1123,122059885224090),(1124,999899733328912531),(1125,1094498968359362743),(1126,134156727935186),(1127,1094477526070411403),(1129,1117025764669882573),(1130,824252750724522122),(1131,932341341543014539),(1132,4827763193918320661489088323436598),(1133,15973761229),(1135,13557293213),(1137,67102135213101559642742929),(1138,1818831),(1139,133605160050823),(1140,15906660574),(1141,106114214731921),(1143,10551929453568162258970),(1145,87421443268750),(1146,1121529913046130869),(1147,71939646596776410226475208),(1148,1121530463808970968),(1149,136905507045596),(1150,9187577558973266985127),(1151,1121529913717588168),(1153,1974494),(1154,133606166577322),(1155,999914579554689163),(1156,129757540376778),(1157,207),(1158,4464580488581832179744),(1159,999914580024598730),(1160,1121528814205788361),(1161,4464634531777360429081),(1162,96718234826095207838384153),(1165,1441218407722131481),(1166,1085498367919333575),(1167,1085498367919333552),(1168,8191178615430451511443),(1169,1040428282691272873),(1170,819754099772031030),(1171,1004381884895191055),(1172,16309305525),(1173,133605830877365),(1174,544988887400325145),(1175,102266259726474),(1176,1094492920508293259),(1178,1892574),(1180,122060556165259),(1181,10551803340134145040398),(1183,1071983720075436198),(1184,133605495554226),(1185,133053122240658),(1186,8929066404872709161106),(1188,1085489570417098953),(1189,15235293352),(1190,1974487),(1191,133605830910133),(1192,8929224051753341321418),(1193,69521167570066619963170950),(1194,132506386440369),(1196,1892559),(1197,73450766964290802591318220),(1198,999886538987937931),(1199,1892567),(1200,1094496770006950035),(1201,75264487744095128357609640),(1202,15168282811),(1203,1949911),(1204,133056746307754),(1205,16242204894),(1206,133055806808251),(1207,842273746773524627),(1208,1121523865061089449),(1209,1121523315305275561),(1210,1121523865061040297),(1212,75264598406561664846864536),(1213,999886538719502471),(1214,1121529913180627159),(1215,1121529911972421813),(1216,87971601793166),(1218,10551929453568162258958),(1219,1425454),(1221,1121528264047395029),(1222,15503966415),(1223,12987593322951579729952),(1224,134156727894231),(1225,133603213631627),(1228,12987052816778589241376),(1229,15973671119),(1230,87971601784979),(1231,1121523315305160857),(1234,9187577556774378307793),(1235,16926990841650492131713038),(1236,8191178615430451503246),(1237,116009685147786),(1238,6715331001493094449206),(1240,819690869933482013),(1241,1116992773347090489),(1242,102816284008602),(1243,1022418831984132266),(1244,8781519470032237764750),(1245,819684821210210321),(1246,819740897712545809),(1248,102816485294234),(1249,869291496448450713),(1250,8781442908838773792903),(1251,133606166700245),(1252,1117025214175502509),(1253,68915671624570731414888598),(1254,122060556288147),(1255,8781695141208057569449),(1256,13825949811),(1257,16242032826),(1258,869295894964723857),(1259,16175136944),(1261,1026919682631073959),(1262,968374537145409671),(1263,102816284008587),(1264,1026942774925656218),(1265,240186664156269352916145717279),(1266,8191327264457341853834),(1267,4827785482278861670450123736801302),(1268,8412715216039937900698),(1269,8818512056613516525702),(1270,941365585442832528),(1271,1094500068206264470),(1273,98416425255046),(1274,8966135548799832473746),(1275,69521425950599287017750662),(1276,133605831139506),(1277,8966135551548611543186),(1278,8929066404873044705419),(1279,1040432681274704047),(1280,8781438389294415822982),(1281,8006751720834031911056),(1282,1441187618107924497),(1283,14831845404),(1284,968376734960574611),(1285,7600824254975101558835),(1286,8228076619823022727334),(1288,130857052004522),(1290,292759816382890001),(1291,15369437304),(1292,1445686270402904102),(1293,62871743471230694559121424),(1295,1071983720074961031),(1296,837768498281513018),(1297,837756402579759239),(1299,1035927976296177703),(1300,8966144562597365088410),(1301,9187564047074940698790),(1303,999886538786652175),(1304,9187564047075276095689),(1305,122056126210131),(1306,136905506963638),(1307,927828394320977935),(1308,12617969311018801094687),(1309,1071982069532541070),(1310,927843788424183835),(1311,160949132097932079029763121166),(1312,132506319282349),(1313,927847083938291759),(1314,9150404794861318774800),(1315,132503567720617),(1317,1949855),(1318,8191142586633432539271),(1319,132507124932784),(1320,71939498793112749145948328),(1321,810742502202261534),(1322,864790096045736000),(1323,824256600088977543),(1324,7084337941660231131200),(1325,1085464278965002406),(1326,64987511270063823201181838),(1327,7084391984856363483200),(1328,71939609680763667063554182),(1329,1094505566838505638),(1330,1094505566905884838),(1331,1071958427885191337),(1332,101167351849095),(1333,1860043827621675046),(1334,16376365229),(1335,136905507012792),(1336,1441214007527989280),(1337,15168037037),(1338,127558852591782),(1339,1080977169931051089),(1340,716157561896435770),(1341,15503966383),(1343,8191178615430451536019),(1344,8191322730618527391891),(1345,601708380518645410685210747014),(1347,8191322738864864575623),(1348,7932924197847889428614),(1349,7084252339176946802713),(1350,950362337122140307),(1351,7932924197847889485967),(1352,968383331963191431),(1354,55617118610871343442477204),(1355,1071980969685639343),(1356,8781690636508918890702),(1357,1071959528067948713),(1358,1121502421899878560),(1359,8781690634856295686279),(1362,132506319184045),(1363,122060555919499),(1365,133606166700233),(1366,16175038645),(1369,8191183131674529751187),(1370,569519521387309359251695526038),(1371,16711876789),(1372,8191178615430451511449),(1373,8781713152855103619244),(1376,6715326496793754263686),(1379,124806650757288),(1380,8412557571359201657000),(1382,8412526040113757872262),(1383,115462614106266),(1384,999920077112828061),(1387,1094477526137757831),(1388,68915671629080378624761991),(1389,136903225057464),(1391,1085491767493902508),(1393,1040432681274720431),(1394,69823878640316744065187990),(1395,968375087236694151),(1397,1121521114201645228),(1399,8523413698176957669511),(1400,824254950418882710),(1401,1026919682631098536),(1402,113261778665640),(1403,1035941176207073319),(1404,837768498281513075),(1405,8966194095595055407275),(1407,98967590600800),(1409,133606300901577),(1410,133605092892873),(1411,11437373169657520111647),(1413,1826912),(1414,1099011913835569335),(1415,1950111969327906841),(1416,6863017558368784269427),(1417,614090803816416128956676489358),(1419,1094496770007195795),(1421,71939609680763667063554191),(1423,134156727500947),(1425,16175055023),(1427,106394622638942782703140896),(1430,133055269781590),(1433,1753174),(1434,9187582063122516156623),(1435,136905507004598),(1436,87421510402190),(1438,122406174417886809864421391),(1440,16174940336),(1442,73451025232216983602512006),(1443,1071986467243679917),(1444,130855441146029),(1445,133606166421685),(1448,1441218405574565920),(1453,1117005963795832919),(1455,130857722790027),(1460,1121529912039489715),(1461,1121515067961442473),(1462,102816082411559),(1465,8781438404139701903502),(1466,8781474434036165386382),(1471,136355347628144),(1473,15369650290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568235,get4 s2568235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb045638af310d1 0x16fc29e863109fe 0x227a160cab70a7a 0x132c59a44ff9222) (w 0xfd43d384fe8a8f 0x1fa21fac7ff0a8e 0x293c24981a504ba 0x1cdc3ff875d0d0a)) (q (w 0x13fc1fc880889ff 0xfd429e83e907fa 0x10040cf873287eb 0xb061fa82c087fb) (w 0xfd62d3840d0b71 0xda457a85350e92 0x290438e440d898e 0x161c25e874f0b5e))) (q (q (w 0x131c1b48af5081a 0x10363a4876a86d3 0xda629982c106d1 0x1bf4263caf702b5) (w 0xffc38e83ef0446 0x170c51885af04ba 0x10343a7821506de 0x1cbc3a48a3510d2)) (q (w 0xfd2206c5390a52 0x14a420684bd0b0e 0x14cc16083690e92 0x29b423e85228583) (w 0x83c57a8531045a 0x161c2bc8a35060a 0x1d121b4c813104e 0x1e5c305835d0346)))) (q (q (q (w 0x1bf457b8265048e 0x16bc38e82150446 0x51450543f58d36 0x1fd406582d50d9a) (w 0xd5c0ca860b0ff6 0xd0c57b82650d6a 0x1a6c1fa84310dfa 0x16bc38e82ef0412)) (q (w 0x25c42d687090e9e 0x1d343978af50a02 0x1d2444f833d0582 0x1d3c2d7871d12ca) (w 0x16bc38e834106d2 0x1fea104c3690e9e 0x2bd216ac0cb0312 0x1c742d9833d117e))) (q (q (w 0x14c41b4874f0b5e 0x2bdc53542098412 0x14c42a88aeb0c9e 0xfd625b874b0a4e) (w 0x12c457b831107c5 0x1f94581874509a2 0x182c308861d0c8a 0x124c563835706a2)) (q (w 0x9941fa88fb0596 0x12f425b874b0e5e 0xf8e10784ed05de 0x2b1c41d847b0bf9) (w 0x151410788fb0596 0x14c41658ac687eb 0xf8c37e820f07ea 0x204c413858709aa))))) (q (q (q (q (w 0xb043a68209097a 0xda625d83688413 0x152437b892301a5 0x2bd427d897481a7) (w 0x88c1a080d3156e 0xda43a785af0e3a 0xd0438e40d38e92 0x8241b4874f0b5e)) (q (w 0x21dc2b8844287c7 0x1ad430581950c52 0x1d0c067834306ae 0x1c74397874d04ca) (w 0x1a6c384874f0b5e 0xe044b6837687eb 0x13a41bc83f5094a 0x16b42c882ef0402))) (q (q (w 0x13ec4b9899f117e 0x1c7419e83e315ea 0x15041b4874f0b5e 0xb0410480d30dfa) (w 0x62426040d38e92 0xda60f28a0c8413 0xe6c27143e3861e 0x130c397439b91ee)) (q (w 0x116c066843e87eb 0x98c36084e4881b 0x2dca131c5bb0a12 0x62437a44438436) (w 0xb44162857c88f7 0x13061dd8ace85a3 0x130e2ad84d904a5 0x16841ae854f0969)))) (q (q (q (w 0x175c3c6860b0c6a 0x2fc0ae44d18bb6 0x57616587aa817f 0x135612b86b304a5) (w 0x1dea16ac26505a9 0x21a2271c52f076a 0x219c38844e58446 0x116425a44e98e2e)) (q (w 0x96c44081fc89ff 0x14ce2d787048a47 0xa5a29ec9ad02e9 0x151e2e2825b00c6) (w 0x1c622a7c78306b1 0xa3a2a8c72b05e6 0x1cca0e7c1cf039a 0x250c064428f866e))) (q (q (w 0x74c29a8830866f 0x91e13282468ab7 0x214a160c8a70581 0xf3a1fcc3f9086a) (w 0x19540b343cf8776 0xf1e1e383cc886b 0x1d3a1e6c49f15a1 0x164e4b585250a86)) (q (w 0x164c1a885fd0451 0xc6018811a8b27 0x18c22c9c71f0b25 0x1c722d3cb410416) (w 0x18c624685c58776 0xbc08b464f893e 0x1bcc46282bd018e 0x2cb41d8830b0322)))))) (q (q (q (q (q (w 0x10a420788bf022f 0x41c2e284890816 0x1fb4098815502a6 0x127c2d9864f0242) (w 0x45a327c5ed0fc2 0x45e2058429081e 0x41c08b84b90e39 0x1fb4098815502a6)) (q (w 0x227c2f687e10242 0xdcc392849f0c9e 0x22421685b8822f 0x16bc24f864f022e) (w 0x39408a41178b26 0x29d415e8211041e 0x1c1425e82090716 0x15144ee81e711b6))) (q (q (w 0x25a408382bb0452 0x4d40aa815312a2 0xed409087ed0262 0x45c1bb852f116a) (w 0xd3c1a887e10bda 0x164c2d78725093e 0x8a42438968822f 0x1c1407a89dd08a6)) (q (w 0x15541c182bd0412 0x79e090836d0e4a 0x79c104c5c512a1 0x4d415d810706de) (w 0x45c1a887ed0262 0x16bc3f0834f093e 0x2b408d41e78b26 0xc7c236841f0166)))) (q (q (q (w 0xdbc1b6803708de 0x1f9c3ce40378a02 0x6dc15e82411236 0x127c0f38630815b) (w 0x1dfa0f3c5930b5e 0x79a15dc3bb0a86 0xdb42aa41e78b66 0x1c943f6820906e7)) (q (w 0x127c318849f06de 0xe0e2c985af022e 0x2b42c183c30931 0x1c6c3918241125a) (w 0xd64306878d0b5e 0xaf40c481b705fa 0xe540a688bd0616 0x127c3f085ed0412))) (q (q (w 0x164c2d7811706de 0x237a056c38303ce 0x16bc05681070b8a 0xbc451f40ad8b26) (w 0x95c0ff87b6822f 0x10d20dbc2230a8a 0x79e13283af0242 0xb62104c56b1121)) (q (w 0x19942b4424185e2 0xed44b442578c96 0x2a5a11ec23d00ae 0xb843db42bd8a8a) (w 0xc2e16f83ab14d2 0x8d604b83430469 0x8d41c1c3430371 0xb041494235850e))))) (q (q (q (q (w 0x129c11a8745011a 0x20d45348213130e 0x84e1d38adb06da 0x12f410985e30011) (w 0xb8415883a714ea 0x16ec012801901de 0x38c16f830b106a 0x178a109c2a50756)) (q (w 0x140427c8009097a 0x16ec15882130b5a 0xa941d582df106a 0x8d60c4828e8427) (w 0xa1e3bb869f0da2 0x82c50a823d1435 0x16a4025832f0686 0x12fc1bb84030b22))) (q (q (w 0x1d142f188db0ed6 0x31c15284a7072e 0x84c2dd801914d2 0xac425e82df106a) (w 0x12e18589870756 0x13ec109c341158d 0x16ec02584eb14ea 0xeac01282e1054a)) (q (w 0x220c28685b88097 0x10ba11ec48b091a 0x16f4198823d0b6a 0x38c16f82af0562) (w 0x12e1d5804b01ea 0x1c0a11ec53b1455 0x25a425e83b9114e 0xac411388690a52)))) (q (q (q (w 0xa3e16f88350096 0xa4e232846f01f1 0xac4079814108b9 0x111445441418096) (w 0x241c1eb88090b6a 0x5242528045091a 0x16d4164430b8096 0x82c2d685a90526)) (q (w 0xc2c35e8233097e 0x1415282af094a 0xb7c41a81410096 0x504025800501f2) (w 0x231a152c987055e 0xcc4110825b0b76 0xf62164c2e10096 0x16cc16480450076))) (q (q (w 0x101c14988830b6a 0x82c13c85ad0b52 0xa3c00282af0562 0x20d41eb82a501ce) (w 0x5044c3804b05be 0xf8c42f82508077 0xac419883d70076 0xb7c41a82e1055e)) (q (w 0x12c11082a501ce 0x129407c403b930e 0x290c3a642518036 0xf241ea8968851f) (w 0x142da85ab0526 0x94449c42a5906a 0x8fc19782a5000a 0xb7c02581410076))))))) (q (q (q (q (q (q (w 0x1d1201dc2b1055e 0xd0c03242a594ee 0x6c25580f88593 0x140a4866a85c3) (w 0xe5622383908617 0xe5402683d30555 0x14149836d0766 0x16ac2da830a8527)) (q (w 0xb8441a898d0526 0xcbc19883d711ae 0x50401d8835000a 0xa4e15782df0096) (w 0xa4c03b82e111c9 0xec0258005055e 0x88c218403b8282 0x1de23c85788097))) (q (q (w 0x9dc0f283071419 0x16d403b8ac70283 0x1b7a03bc3470696 0xa4e2dd8a5106be) (w 0xa4c3ff80770b45 0xcec0a0834b068e 0x506154876280ef 0x1dc4c3808d1615)) (q (w 0x236100876880ef 0xa4e22c80cf0881 0xbaa03bc0770215 0xb2c109410b8076) (w 0x23456388148427 0x80415888a3045a 0x224434c42ab8596 0x1e3430583590e7e)))) (q (q (q (w 0x2bea16fc5db0bae 0xbb2170c73d0166 0xaae15882e70556 0x7ec2a284e11141) (w 0x1c17082ed0556 0x80410942e18562 0x84e15882ed05ce 0xb3426583410011)) (q (w 0xbb417382010af6 0xd0456643078562 0x132c1768201060e 0xb9c109857b059a) (w 0x233c0e242138562 0x3bc0a283079146 0xc2e2de821305c2 0x4402c87b30139))) (q (q (w 0x42408681830fbe 0x4143198265142a 0x152c09d8987039e 0x18240e486eb0cd2) (w 0x1dc373861f0de2 0xb8407c80c70562 0xc2c48182130292 0x239434541098b7a)) (q (w 0x4dc0bf8545130e 0xc2c48180c700ee 0x42407381210b7a 0x19e44c3410d8426) (w 0x1bac349854b0312 0x434373861f0c12 0x1dc090810901ce 0x31c2de82e11206))))) (q (q (q (q (w 0xb84183830b0426 0x1c9c20640e78b7a 0x182c22d86290fee 0xc3c0c483570ea2) (w 0x1b3434d874304ca 0x1dc3a6872f15ea 0x1bcc398410985de 0x422086c6cb0d32)) (q (w 0x151456b89870a86 0x2b5c07180f50596 0x240c1a0830b01ce 0x234a073c2130b7a) (w 0x6e404f4109893a 0x4de22b879e813f 0x12c20e7ca190f81 0x42c172421388ae))) (q (q (w 0x1ee03d817a8217 0x17aa172c25d0fbd 0x42a183c37708ca 0x9420f5c1eb061e) (w 0x132411842518952 0x62437c843e8463 0x10542be430b819a 0x224032432f8b1a)) (q (w 0xd5e25488c88663 0x15e21afc4a50f61 0x12a444643958b0e 0xece2a08a64875f) (w 0x8d217fc4a505fd 0xc0c15340ff81fe 0xa9e0038952846b 0x17a2095c12b11c5)))) (q (q (q (w 0x12bc03d41a7834e 0xee62a489ce80f7 0x45a1e4c0071131 0x57c26d41178312) (w 0xf3e2a183ce8313 0xda160c3150581 0x14ec261403783ae 0xcde0058336862b)) (q (w 0xdca1e9c5970295 0xc144b1437386e2 0xf66039875487ab 0xc4e18c83130011) (w 0xafc21380a30545 0xbd442a810105ae 0x18042e9845b019e 0x28e314865f0c5e))) (q (q (w 0xa8e2548131107d 0xafe30584550bed 0x2b1a185c45b0615 0x1b1a1f1c341067a) (w 0x11dc34f441f90da 0x82c49144278be2 0x86c26a43b98772 0x1c0058080885f)) (q (w 0x111620f86dc8863 0x23ea223c5510e09 0x9cc099445b8476 0x1b64137867488bb) (w 0x9e42dd89c488db 0x1d44052875688ef 0x2963a5874d0d36 0x21e2243c2b5163d)))))) (q (q (q (q (q (w 0x71c12d449985e6 0x130e0d48874838f 0x10ae246842b0921 0x149226dc3450301) (w 0x1cca118c51d0462 0x1eec08244e18296 0xd4a275c303046a 0x13e616585a30636)) (q (w 0x7740eb81db0b45 0x127c55380ac83af 0x25a42978464815b 0x1234214804712a2) (w 0x25a2292c3c10912 0x152e1da852f125e 0xddc2fe849d0a4a 0x274c2538473073a))) (q (q (w 0x17f42a5447383ae 0x14bc4b488b5008e 0x9641144047876a 0x29d41c680050042) (w 0x13ec2d68201040e 0x16ec25288db097a 0x8b42d1890b008e 0x14bc24e896910fa)) (q (w 0x86239836d076a 0x2ada023c4a713a5 0x13e42d5420188e6 0xddc44f85910a62) (w 0x2b4010847303ae 0x22e44e94021808e 0x8601083a3073e 0x75e100822d0b45)))) (q (q (q (w 0x75c4b483bb13a5 0x75e10085a30a62 0x75c05681d309f1 0x11cc01085ad008e) (w 0x202426289908043 0x285c18e8352808f 0x11c0ee81db0da6 0x161c2cb849f1012)) (q (w 0x14145a58b36808f 0x261a0ebc1d502ba 0x11c01041dd8a8a 0xc6c24f8352808f) (w 0x80616580210d12 0x1f94258839d0e89 0x1cba114c4550c22 0xbbc1148359073a))) (q (q (w 0x5f411c83fc8453 0x8041a8834b0452 0x124c23883a10752 0x34a100c04706e2) (w 0xd2c1cf83a31172 0xb2c2c388bf0d12 0x804413804706e2 0x66434142018042)) (q (w 0x66614686b70e66 0x29bc114c3a71025 0x11e01080470402 0x75a100c3c11261) (w 0x2adc0ae83a70a52 0x2d4247423991f6 0x1d3218ec2b7051b 0x26415283a50b92))))) (q (q (q (q (w 0x155c1438157003a 0x129c254848f04a2 0xacc3ac82eb06a6 0x94c4c3831d00ee) (w 0x10a428785110fba 0x814108847512f2 0x149c1d385a50416 0x11bc29484a50b76)) (q (w 0x1a2445f88fb0a5e 0x11c3ff845b0472 0x1f6204cc0210b0e 0x28d428787dd051a) (w 0x26453788fb061e 0x1ffc22d82390d12 0x1cba108c021008e 0x10fc317861306b2))) (q (q (w 0x129c25482870646 0xc6c18782110816 0x11bc04c8a6f05de 0x129459988fb0a5e) (w 0x8e434488bf08aa 0x161c02387ff08b6 0x2c3c36840998042 0x2314086862f0d22)) (q (w 0xc8c090840b087e 0x237c2468489050e 0x2dc05a87dc821b 0x28d4287810c816b) (w 0xbbc18d830f06a6 0x11540ea809908b6 0x22fc2328b3308de 0x842c388fb0a5e)))) (q (q (q (w 0x25e205bc0470ffe 0x11bc23280b711d2 0x2642c387ff117e 0x11c01088fb0a5e) (w 0x57411481d68133 0x14a404c86890596 0x11c22d88fb0ffe 0x28e438440218042)) (q (w 0x10243a840478d9a 0x8942a340998e96 0x43613d8368816f 0x115422b88e71665) (w 0x75e2f886d082bb 0x98a108c587117d 0x844344422983d2 0x9460f6810a8473))) (q (q (w 0x147a146c27b09ed 0x16ec2af8561062a 0xc6e2538750862b 0xc7600384a51505) (w 0x10fa1a9caf11395 0xda631487f50ade 0x1a221b6c5431475 0x204c108808f0596)) (q (w 0xdc625d81fa811f 0x12942088467089d 0x2aac4f2893e871b 0x150425d84a50702) (w 0x1a7c0ce86988703 0x65435b439d8d1e 0xe7e08488a6832b 0xe9e02c8b6d0e31)))))))) (q (q (q (q (q (q (q (w 0xea607f8463131d 0x1f5c16c829f074d 0xa7e06585e10c02 0x8bc33f89cd00d5) (w 0x1cbc3e184a70776 0x124c27683a90e76 0x12d425885a107d2 0x8fc14f863f0cca)) (q (w 0xf94383873f08c6 0x269a035c69901fe 0x1cbc2b6822f00b2 0xfa407f8665108a) (w 0xe661cc8424853f 0x40416c801500ba 0x18043eb81650206 0xf0c14f85e10ba6))) (q (q (w 0x1cb439a84b50962 0x32c07f84630dca 0x160c59e8658802b 0x1f5c05082d7108a) (w 0x17842e986010f1a 0x261c00a863f0c6e 0x1cb407f80cb00d6 0x1cfc34c84630dca)) (q (w 0x23200ac3e50e0e 0x22f4270406b843a 0xb74564880915ca 0x1cdc1d783350b6a) (w 0x11400f84ad01e6 0x114373408d8f96 0x8ec501896907d6 0x1cdc564821d067e)))) (q (q (q (w 0x28418684de8143 0xbb415584ad02ea 0x3cc4b78a8f05d6 0x8ec4b440a18f96) (w 0x1f2c0218045011a 0x10e05080f30556 0x1a9c157806b0669 0x28400f80430dce)) (q (w 0x298a021c7cb0e6e 0x1294148406b8a82 0x2863e489b4811b 0xdda047c45b011d) (w 0x243a07fc9c71556 0x2c1420b840513da 0x12a43e688b08477 0x128425c42918262))) (q (q (w 0xdbc1b684151446 0xb7625588e4853f 0xf7a161c2650585 0x244a176c543094e) (w 0x150c50842c7858e 0x13021b7c1c9067f 0xdba1d3c0b3015e 0xde4149436f838a)) (q (w 0xebe43286328753 0xf7e50f81f51625 0x5ca1fec7d31281 0x2702096c12d00c2) (w 0x1612110c3d90442 0x2b1c11e43d981c2 0x6a4096423d93b6 0x6a62568a80825b))))) (q (q (q (q (w 0x1c3434f87870ec9 0x1026485874e880b 0x26d21e2c3cf0789 0x743db43cf93e6) (w 0x6ec32840238046 0xb9e18882e68377 0x10460f881f307a5 0xeec1c3807d07cd)) (q (w 0x8cc4db407d8a8a 0x1dc52f8042870f 0x94c1c38ae28087 0x1cba1c3c54903e6) (w 0x7cc2a482af038e 0x1b9a0e3c0770446 0xe1c05786ad10b6 0x88c0e385f3136a))) (q (q (w 0x1b0a0e3c54900ee 0xc0c21b8b230896 0x2d2414b8a550ab2 0x94c2f980770a42) (w 0x15245718a6703e6 0x1b9c22f804500c6 0x11603b845f14b2 0x2c13983a70101)) (q (w 0xb342be8266852f 0x3a4059829714aa 0x117c1298a67008a 0x1dc0e3854903e6) (w 0x84a022c5f315c6 0x124c39982870f46 0x2bac28d873f091e 0x2b8c2a484c114c2)))) (q (q (q (w 0x1a84398821b018e 0x36405780b303e6 0x89446a86cb0dce 0x16403b85f3008a) (w 0xb344668266852f 0xa5c12c820715e6 0x86c11286e70166 0x15240f98737008a)) (q (w 0x2b8c2f98077038e 0x940358266808b 0x7cc03b85f3008a 0x83c10c4045838e) (w 0x1dc4ff8253153e 0x2082103c54903e6 0x82c1158a55046e 0xecc25d82a9040e))) (q (q (w 0x1140f980770e6e 0x1dc37d81c704ce 0x71e2a08b44808b 0x81e25d861512b5) (w 0xce2035c06b0811 0x1a4a105c69f0952 0x83e4ae83890352 0xfea096c0fb0259)) (q (w 0x102210cc87514fe 0x2cc044421b946a 0x86409682910d26 0x4c40be8175033e) (w 0xe74105869f0672 0xe74105820f06aa 0x5f41aa819f0672 0x27e4204412d8d3e)))))) (q (q (q (q (q (w 0x4b41a68698833f 0xe2441286928417 0x82c2f8840110ca 0x82e34f817d094a) (w 0x1d7c3b084ef0809 0x43a107c765144e 0x15fc204410f8996 0x8ae2c784088433)) (q (w 0x1d4211bc7dd0811 0xc7420442599216 0xa5e485872e84cf 0x1d9a157c12d0d31) (w 0x9ce2dd827904e6 0x296a18ec5bb0fdd 0xc34086433984ea 0xd564108408821b))) (q (q (w 0x10221c3c4170811 0xab420442a98552 0xe762c58408855b 0x10221f3c57b0811) (w 0x15f420443fb8af2 0x105e25d8408880b 0x1022212c5770811 0x161c20444298ae6)) (q (w 0x105620a8408886f 0x102220ec41d0811 0xac4204441b8836 0x112e2c484088563) (w 0x102215ac2b50811 0x159c25e42b38566 0x11ce465840888cf 0x102223ac8b70811)))) (q (q (q (w 0xdfc20444ab91f6 0x1c6038840886ff 0x102225cc97d0811 0x159c4b644bb8f7a) (w 0x132e3d78408897b 0x102226fc9610811 0x28a420444e193f6 0x13e62b389fc89ef)) (q (w 0x1022282c81f0811 0x2644204451b91ce 0x149656b84088a43 0x1022298cb0d0811) (w 0x25fc204454794de 0x15464fa84088a97 0x10222aac8ff0811 0x253c204455793de))) (q (q (w 0x15a62b389688ab3 0x10222b5c8130811 0x23d420445739256 0x15e659b84088aef) (w 0x10222bdc9050811 0x1b6c204457d962e 0x160e49484088aff 0x1022180c5670601)) (q (w 0x20b42044585919a 0x162645084088b0f 0x41a084c5670211 0x159c14a41078ace) (w 0xec62b383b0852b 0x10220fdc1fb0811 0x159c4a1435f86be 0xf461e884088b17))))) (q (q (q (q (w 0x10222c6c59d0811 0x19cc204458f96d2 0x165e45184088b27 0x10221cac3950811) (w 0xb4420443b38766 0xcde2b3833685a3 0x102201bc567006d 0xaac20440e781ce)) (q (w 0x16762b389448557 0x1022170c2e10811 0x159c215432f865e 0x116e22d84088857) (w 0x102205ac0b50811 0x84420442398472 0x2b62b380ac8423 0x10220aec15d0811))) (q (q (w 0x121c20442018402 0xe061c08408890f 0x10221b8c3710811 0xff420440ff81fe) (w 0x23e047840887fb 0x1022050c0a10811 0x22cc20445a39326 0xe361c684088b4b)) (q (w 0x102211dc23b0811 0x159c1cf429f853e 0x2360468408873f 0x10220e3c1c70811) (w 0x5042044207840e 0x1026522867e8283 0x159e2568145150d 0x16ae111859d0141)))) (q (q (q (w 0x10cc0ac82cf0189 0x2ee22780bb0222 0x16f41278a8d13d5 0xad420d80ba818b) (w 0x2ee25680eb1412 0x312088ca890dc1 0x12b4075817b0ace 0x3162b38111028a)) (q (w 0x29ec23385b70095 0x159c25680a105fe 0x31416985ab028a 0x882025c1450ace) (w 0x13e41c38b830a8a 0x12e0a2804b023e 0x1403982250a45 0x201c0b540a18a8a))) (q (q (w 0x4460ea83d4818b 0x14f208fc3890611 0x129425e415981ae 0x93e25387088443) (w 0xad635781970e19 0x1a5438681970ea5 0x27541a3828285ff 0x19ea141c34b103a)) (q (w 0xbfe17f82831376 0x1b1a184c1850e19 0x26c4383830905fe 0x13c06b42ff8ea6) (w 0x1c1a027c173012e 0x1b820b9c647069a 0x18403389ad017e 0x26b2045c1770116))))))) (q (q (q (q (q (q (w 0x13a045c08b12f6 0x13e045809702ae 0x13c030806702b1 0xd441a78924809f) (w 0x14c06b40338066 0x1b41a7817104e6 0x9cc02a892480a7 0xb2c06040558e1e)) (q (w 0x26b40b7847700aa 0x13c00d806d00a6 0xbfc0be81730066 0xa0c36340338e1e) (w 0x1abc4d883090e0e 0xad434a40338066 0x68c386404f8066 0xcc34a834d0e0e))) (q (q (w 0x6943864033809e 0xcc33d834d0e0e 0xce019867b137a 0xd5411985390ab5) (w 0x1592027c535045a 0x8cc44f84fd134a 0x13c22d8437093a 0x1c52027c53503b6)) (q (w 0xd0401040538242 0x22e0ce872080ab 0xd0423389c9029d 0x19204bc04f00aa) (w 0x2c8a05fc1990a7e 0xf9416f40c18952 0x3f459989850236 0xe1402c80391446)))) (q (q (q (w 0x30412a89e1089a 0x76419080bf062a 0xd041a581d305a6 0x135c1cf85bf06a2) (w 0x157c116851f09b2 0xddc21684390b02 0x14d40dd891f0212 0x8cc0ed80970a76)) (q (w 0xb7a01cc04f00aa 0x3542de81890036 0xfe41a88341070a 0x14ec0dd85810b7e) (w 0x15411981db012e 0x2ccc525834b0072 0x113201cc0970a76 0x16bc22340bf894a))) (q (q (w 0x292c03240c185a6 0x10b405f80c10072 0xe7c26b81bb06ee 0x14ec48f855f0a3e) (w 0xd44119822d012e 0xd2c02a81090682 0xe629a81db009e 0x13e38c808b0d61)) (q (w 0x1cba045c91d09e9 0x25e1fa87510f22 0x2fe4eb895515bd 0x42060c4db0da9) (w 0x109a06bc6ef031e 0xe2437340fd82be 0x42625681a912ba 0x1cca08dc1a30329))))) (q (q (q (q (w 0x46e157811b1516 0x1bba0abc5af0d61 0x12b41c48865104a 0x1a7c0c986b682b3) (w 0x26a0b7c4010d06 0xcec0ab833b030a 0x55e032833b020e 0x1d7c39c819d0d75)) (q (w 0x12dc2c0852082e3 0xde438884cf0f3e 0x1c6387807107a2 0x101419d80b107f9) (w 0x13a41f2879f0b02 0x1c407f87950e22 0xe1c44789490e26 0x1c3c404849b093a))) (q (q (w 0x18dc3c686350c8a 0x1c5c01984930962 0x7ec058855680e3 0x1c22058c4e1033e) (w 0x20240b9c35f0776 0x1c438641778e1e 0x5cc0bb846908aa 0x1fac3634071894a)) (q (w 0x1b8446c814307d2 0x13041d385430242 0x124c1c380330e1a 0x1694063851b02e6) (w 0x1c638484a500e2 0x14a41bf808b06ed 0x29c2045c4170c2a 0x1b043b341738c26)))) (q (q (q (w 0x1e445286ee82ef 0x6c4373407380e6 0x1bbc0d286e680f3 0xbc08a41898022) (w 0x4562628a98805f 0x8f2022c7590089 0x9d438188f9059a 0x2bac1ba419584f6)) (q (w 0x45608a830f060a 0x4fe09f81430dc5 0x132426283bb1211 0x2ac377419d8e92) (w 0x10fc33785a08157 0x76e406843e8363 0x1b2a06bc0d70c11 0x62c34b4015802a))) (q (q (w 0x12bc40741fb8d92 0x23e22a808e845b 0xdda11ec3870111 0x6743ca4255833a) (w 0xa0e0ce880884e7 0x32007c19d001d 0x674004400d833a 0xad60ce889e8013)) (q (w 0x229a166c19d08c9 0x67425c42df833a 0xc260ce877c85ff 0x11ba18ac19d0941) (w 0x6742654321833a 0xdd60ce88ae86ab 0x13da1bbc19d097d 0x6744f44385833a)))))) (q (q (q (q (q (w 0xe9e0ce8870873f 0x2b221e8c19d14a1 0x67456c43d5833a 0x109e0ce888e87f3) (w 0x155a216c19d0aa9 0x6745794433833a 0x11360ce86de8873 0x141a1ebc19d07ad)) (q (w 0x6741ff445b833a 0x11960ce86aa87ff 0xb02234c19d0ecd 0x6744ed42c1833a) (w 0xc4e0ce831288df 0xd4a183c19d060d 0x67411c4353833a 0xdb60ce836c8473))) (q (q (w 0xf1207fc19d01fd 0x6740dd43c5833a 0xa7e0ce829e8377 0x2c2103c19d040d) (w 0x67404540b1833a 0x5de0ce81768117 0x40a0cac19d0329 0x4061e181010732)) (q (w 0x18441ae824305b1 0x17c17881010ba2 0x1d043a386e900ba 0x32c3eb81650e5e) (w 0x12c425a87f50bae 0xc141fc810a8203 0x16d4202410383b2 0x105c29580fe833b)))) (q (q (q (w 0xc1623384e48487 0x180a1aec90b0e81 0x15144b343998c26 0xee423785088787) (w 0x88c2bc85590bc6 0xef21dcc4170a92 0x14b45a343bd8952 0x81e121820687f3)) (q (w 0x70a121c0df0545 0x7c401e803f028e 0xf430b803e8937 0x8c23285bc807f) (w 0x151411185e3007e 0xfe266846713a2 0x4ac261895d0dcd 0x12861ff8560893b))) (q (q (w 0xfa0f5c1eb0011 0x17e2257c5751216 0x62c33084b10ada 0x210a25bc2f50196) (w 0x19c0bd44b98a86 0x12fe0a280f102f7 0x2742261c4a5145d 0x205c261813f052a)) (q (w 0xa5625280590b5e 0x205c252807d13a1 0x130c09f8295094a 0x16425285af102e) (w 0x4fe23e842680fb 0xeec1e2866308cd 0xf0c02c85af0e3a 0xc0416680d2852b))))) (q (q (q (q (w 0x143419d833d0b72 0xa5425285bd027e 0x6e209fc3bb076a 0x16451b83bf0676) (w 0xaf40fa84668603 0x7d62a287b71402 0xefe12a840f074d 0x1f3c1b9802d0601)) (q (w 0x12e425e83bf146e 0x21cc0fa898700fa 0xa5409f83cd00b2 0x150c26e407d894a) (w 0x21cc03e81c90dd6 0x1f62528295027e 0x124c04d8463096d 0x122c29986c90536))) (q (q (w 0x2bc07680eb01b6 0x8431c86e30832 0xcd2057c4a50b5e 0x185c4f988730a32) (w 0x2bc4b385430dd6 0x2062057c07d094a 0x17343a68af70676 0xc041f484b30c7e)) (q (w 0x123424981570e8a 0x167410a8519079a 0x261c0728019000e 0x943c580f10046) (w 0x1f405780f500b2 0x129425e85410a72 0x196c2d680a481db 0x100c04a83a30742)))) (q (q (q (w 0x1643a283010372 0x5fc3978057146e 0x3b409d83410676 0x129429c8541097a) (w 0x8c4c380e50032 0x2bc012878b01e2 0x27444b3805900fa 0x1f405780250f16)) (q (w 0x16dc2b4401980b2 0xf0414a82271272 0x11a200cc4a50032 0x88c0db887f1382) (w 0x74c21740238a8a 0x1f62dd8a9a804b 0xb5c2058299046d 0x25631487f5087e))) (q (q (w 0x105c1d9866707cd 0xb5c16c829903c2 0x3fa057c5c70f1a 0x105c25285a511b6) (w 0x240c1aa40ed8a82 0xe0403581f70436 0x105c25280050716 0x40e08181ea8277)) (q (w 0x9209fc22b0b09 0x10120abc5bb0466 0x119c15982550896 0x7c40e18831123e) (w 0x9d41da848103e6 0x1e941fc8aa50672 0x5fe2dd852d03a6 0xfec10c8a73021d))))))))) (q (q (q (q (q (q (q (q (w 0xf428481c3083a 0x43e2dd841707be 0x1c240dcc0770e5d 0x200431d80d504de) (w 0x1d443a6845709de 0x2ccc3a58a3d0d02 0xa942548181094a 0x43a0e1c397094e)) (q (w 0x129c0e184170452 0x43e585801b094a 0x43c0e1c4a713a1 0x5fc0a08af4821f) (w 0x3543848af113a2 0x1294599817f818e 0x74e25383970036 0x7ae2d38aad15e9))) (q (q (w 0x16bc1b341f19392 0x7c426683650002 0xdac2f286250c46 0x10fc1098493092a) (w 0x176c2eb862b0c6a 0xfc40e981651006 0x6c0c083e907da 0x1c741cb8747021e)) (q (w 0x1a042548a3d0d6a 0x2c2c253875108ae 0x61ae84a51666 0x115c000817f1001) (w 0x43c1cb8a3d0ea2 0x6042528b33094e 0x84585801b0952 0x9b405e81508003)))) (q (q (q (w 0x281417b808704d2 0x175c30585d90baa 0x13fc3a2408786ba 0x2ccc2548181094e) (w 0xd2c0f540bd894a 0x139c24980870e5e 0xfc43a386e9147a 0x1d1414486b507da)) (q (w 0x129c05e83e9054a 0x8425481811666 0x139a043c4a50002 0x2ccc253863f0bc2) (w 0x129400084a90302 0x2f4043869a817b 0x129c3408001094e 0x1640908022810f))) (q (q (w 0x1d3205ec98511de 0xed41d3410f9216 0x5fe11f889a82a3 0x1d320e9c3bb074d) (w 0xb842de41f1894e 0x7d61ae85c083e7 0x2cf2001c35d0005 0xd740df41f786ba)) (q (w 0x84e0a88272837f 0x1692114c4a70575 0x1dc0224233894a 0x3f607e81d6808b) (w 0x110a0ebc0770fa5 0x12b41c442378a8a 0x47609e811c84d3 0x21ca09ec0770939))))) (q (q (q (q (w 0x1514012426d894a 0x74603b81d0804b 0x8ea13ac54907bd 0x151405b423b894a) (w 0xa261c3848a816f 0x167a014c029078d 0x1ad214ac2f30ade 0xa6e38e86cd1276)) (q (w 0x1f9421f8a330961 0xaee30586110c52 0xb5e3a882f50d35 0xd141a4853700a1) (w 0xb8620b855080a3 0xbde38c81910d91 0x2d7a118cac70461 0xc3c1284301844a))) (q (q (w 0x218436442518b96 0x9a441283ae8673 0x5f42ca834d0802 0x47a0cbc20b032e) (w 0x1bba08fc1a9094a 0xc945048a79053a 0x1a0a0d4c269094a 0xd3435b819302b2)) (q (w 0x5660cb869f02fa 0x5640c9c34d01f9 0x294c0c28afe82b3 0x5641a588eb0b36) (w 0x220cbc347069a 0xbe0728313005e 0x36004800d01ad 0x65c06bc34d0301)))) (q (q (q (w 0x4420d845281cb 0x186425283b707ba 0x234041401181c2 0x66c2518632832f) (w 0x114c1ba841b0dde 0x1041db83dd0022 0x3844b383d90c32 0x5f40ac84a501ca)) (q (w 0x442a281968023 0xf640be86190082 0x3944b38159094a 0xbc1a680c28023) (w 0xf6c1af402f800e 0xd1c2fe802f0106 0xe344b380110696 0x5f430c804101c2))) (q (q (w 0x56425280e507b2 0x270c18c8a948023 0xdba017c0a9001e 0xf6430c8041076e) (w 0xd3442340a9894a 0x2a404183130012 0x186402080e1005e 0xd1c1a584a507b2)) (q (w 0x2a60be815901ca 0x12c1a5853715f1 0x3941a380110152 0x67a008c17d02b2) (w 0x72437182b70b5e 0x9a419d834b005e 0x38403b83470022 0xf640be86190082)))))) (q (q (q (q (q (w 0x460ac84a501ca 0x19c00882a30331 0x6943af402f81e2 0x5e2025c7390d0e) (w 0x3c40be84a5005e 0x5f413481a0805f 0x9ca017c02f0022 0xd7c14386d50052)) (q (w 0x146c017801102fa 0x11ac1434029811a 0x19428d8029062a 0xb22014c02f0022) (w 0x12940568011005e 0x4401780650052 0xbe00882868053 0xcc2033c2f70e41))) (q (q (w 0x1942528419026a 0x1e442740a98022 0x230412a40798262 0x60c36440c3894a) (w 0x36c13340e58d62 0x4c4056823c81b7 0x44252802f0236 0x10cc2c38078805f)) (q (w 0xa4008817d104a 0x13a017c02f01c2 0x129401780ad0b5e 0x394414402f8022) (w 0x2aa027c0ad0b5e 0x13c03280a90402 0xa400884a5005e 0xbc00882c8805f)))) (q (q (q (w 0x6a408e8174809f 0x129408d819901c2 0x13c014801102fa 0x68c0844029805e) (w 0x4bc15781a1023e 0x44017804f0052 0x1124442401182fa 0x1064075844e8053)) (q (w 0x13e19d8020805f 0x1e61f487e509fd 0x138c03e8b6b04a9 0x2a6253869a80fb) (w 0x129405484591665 0x18ac10440ab9616 0x18341ac40e58f1a 0x2ac18d82fd01ca))) (q (q (w 0x3ae03b84a70e5e 0x188407580cd072d 0x5600a873281d7 0xf94072860d06b2) (w 0xc8c3a889d10676 0x129405580eb1666 0x26a072c4a9094e 0xa1c2d7833b03f6)) (q (w 0x19da072c4a901ca 0x1e430840eb87d2 0x16ec2948b510cee 0x1604205853080f3) (w 0x18bc332840d1122 0xb1a084c2fd08f6 0xc2c20585850b02 0x11410f811f85fa))))) (q (q (q (q (w 0x127c328412f894a 0xffc3cd80870b02 0x14a41bf867707d2 0xd3c57a41598b76) (w 0x1641a8898716ea 0x5a4273865d014a 0x16ec06681f109a2 0x56425384a9025e)) (q (w 0x39418d862105fa 0x129c25486cd0156 0x1b32097c0770fe2 0x1fc425484a70212) (w 0xc6c03b80e5025e 0xa1a084cb0b0c42 0x42403b812f8952 0xa4c19485fe8213))) (q (q (w 0x11842ed837911de 0x33c2dd8417015e 0x181c32f40af85ea 0x9fc05f41598cca) (w 0x105c4f340bf8072 0x1e0405e41698b76 0x424127417986b2 0x1d2c0ac88668307)) (q (w 0x129408f81f10e3a 0x1b340558079094e 0x2ccc07289b30636 0x12942548323094e) (w 0xea208fc1830212 0xbd405781690146 0x2be05f81ba8147 0x2bc3a684ef0e95)))) (q (q (q (w 0x21542d0858109da 0x28c397871d02b2 0xe5c17a84a70b76 0x2ccc055811f0636) (w 0x39425284a90646 0x1d42057c1830212 0x261a051c4a70146 0x1d3426880bd014a)) (q (w 0x26cc051875100f2 0x129c59980e50156 0x42425284a90646 0x1cba03cc183015e) (w 0x2bc25380790676 0x2c2c25484a70d9a 0x12a40c9828680f3 0xa5421f407980f2))) (q (q (w 0x176c3c685c70c56 0x1e603c80a88147 0xcf422640af8042 0x94425285bb022a) (w 0xe0c04e40bf894e 0x16449382550742 0x7fc101882f0b22 0x42c13281e111fa)) (q (w 0x2bd401f830f130e 0x2fc088874d0e96 0x34c02a875b05be 0x129c0af80790e5e) (w 0x2bc2528621019a 0x1a742b8862c807f 0x1f94080409d82be 0x261c48a860b0c22))))))) (q (q (q (q (q (q (w 0x2bd404e8059036e 0xbc43ad82c10e9a 0x1294397870901a6 0x15425380cd0156) (w 0x129c3a2833d00f2 0xfe310803f015e 0xe742bb84870391 0x840818af50b46)) (q (w 0x151a04ec4a700f2 0xc3c010810b040a 0x27601f8079013a 0x27405782b10f25) (w 0x1f5204ec03f0b76 0x1cbc38482f1012a 0x33404e84a70156 0xe5c01f80790c42))) (q (q (w 0x13c03c403f825e 0x9c4012403f807e 0xfc054402580ee 0x16406382e4807f) (w 0x11422f8465063a 0xd0401f801b0446 0x182c2ef8358808b 0x11440580bd0bae)) (q (w 0x12941d8803f0036 0x96422b86d10e66 0x2742027c4a90c42 0x2f2022c4a7008a) (w 0x1cbc38489d10146 0x1c2203cc4a70ea2 0x129c03c809581aa 0x13c01f801b008a)))) (q (q (q (w 0x12a425386cd0c42 0x6541cd8562808b 0x13e25285bb09e6 0x1c0c02787010ff1) (w 0x13e01f899f032a 0x11a4563846f1635 0x138c190899f156e 0x11401084a700aa)) (q (w 0xfc00d84a50b76 0x16bc1a18066808b 0x116254804500ca 0x14e400805303b5) (w 0x288202ac52f10f9 0x79401f8b11061a 0x2043db40799442 0x88c24d83530d5a))) (q (q (w 0xfc2dd84eb00f2 0x10c42ce4079807a 0x88c15e84850046 0x1e40af84670e3a) (w 0x6c539846702be 0x1142d78467007e 0x12143f183ce80f3 0x1c2c15e849b06a6)) (q (w 0x6c257803d007e 0x1a7204ec467007e 0x26d402c829907ea 0x1c7415e84850046) (w 0x57c233803f0036 0x12940228079013a 0xc1401040238b5e 0x11401f801b0046))))) (q (q (q (q (w 0x276010802280f3 0x26d44c5807d06ed 0xf2c242833d0642 0x274111870b057a) (w 0x6c2dd802300f2 0xae40228467007e 0xb240334023894e 0x8e01185af0952)) (q (w 0x6d444e834b07a1 0x16ec000827d11d6 0x242378a60808b 0x36007800c80cf) (w 0x3e25285bb00cd 0x8e011833b0385 0x160a033c10d007d 0xa0425040798046))) (q (q (w 0x2bba04ec5bb00fb 0x15ec0e282750502 0x4fc01e8481083a 0xfc00d8023082e) (w 0xf6010803f0002 0x8c20b8a73001d 0x28e01f84a70036 0x71a04ec37f0139)) (q (w 0x8c25281e908ee 0x28c253803f0036 0xd3c01e803f0002 0x127c2dc403d8146) (w 0x105c14682628147 0x7a42538023094a 0xf4054c03f0036 0xc7c27d85468157)))) (q (q (q (w 0xfc011803d0156 0x14a41408830807b 0xafc1ad40ab8b76 0x9540498091075a) (w 0x120c297825d009a 0x18c09982250816 0x10141c983c10602 0x1eec0e480c7065e)) (q (w 0x50415485730456 0x12942dd8303046a 0x129c01f801b0046 0x8c42408218809b) (w 0x8c2dd8ac706ee 0x182c2eb829a80c7 0xacc34682ef06b2 0x117402c80690392))) (q (q (w 0x1340318a73046e 0x1943f880ab0a06 0xfc00d80230002 0x129459984a9094e) (w 0xd440314001807a 0x94a000c001069e 0x16ec13c8133038a 0x14a026c03f0036)) (q (w 0x115c1b0405396b6 0x1b7436b86d908da 0x1b5439782a500a6 0x134043849f0e8a) (w 0x79406380d910c6 0x4578841300ce 0x12a4253803f0036 0x601e84a51666)))))) (q (q (q (q (q (w 0x740a981550231 0x5dc25d8081091e 0x170c4eb830113da 0x9ec52385290b4e) (w 0x6c25285bb0246 0x18c25484a7007e 0x21c24f834f06a2 0x9bc204404d8046)) (q (w 0x2c9a029c35b06b2 0x1cba033c6110fca 0x2ccc087806700a6 0x12a436a8001094a) (w 0x1d1402684a7054a 0x14a404e404d894e 0x14e01f801b0046 0x72420e82ad0809))) (q (q (w 0x7641158079016e 0x19e01f801b0046 0x21e01f81570035 0x21c03181fd00cd) (w 0x18c23c82d080cf 0xf40118001010e 0x182c31480468123 0x974018835b08aa)) (q (w 0x96c12a840b1356 0xcbc20282cf09aa 0x15416582c50a22 0xfc00d85bb10fa) (w 0x8c11584a9094e 0x14043806300f2 0x12a403287f10122 0x19c03484a51666)))) (q (q (q (w 0x6c01e800100a6 0x18c1a7804d007e 0xc601e8001010e 0xf400080870bf6) (w 0x1d44277809680ab 0x143c2bf40678e96 0x19a034c0230b66 0x14c01e810f094e)) (q (w 0x123c03480a30b02 0x4cc0e68135083a 0x13423b802304f2 0x75424f803f0036) (w 0x21402a80010062 0x10b2000c4a9094e 0xc623883210a5e 0x136011803f0ad6))) (q (q (w 0x14e000803f0622 0x13418f831700c5 0x14c026c03f010e 0x165a000c03d0002) (w 0x7240e284730906 0x51c155403d8046 0x277c52b803d01b2 0xfc00d80230562)) (q (w 0x1c2c2c1800e807b 0x129c01184170152 0x81c027400f8002 0x6c01184a50772) (w 0x3c01e84a7007e 0xfd40bc400f8002 0xfc00d872f0e12 0xf42528b33094e))))) (q (q (q (q (w 0x132011c3970002 0x8c000800f007a 0x600084a90592 0x401f80450035) (w 0x6cc29b8062801f 0xfc00d83450692 0x419d800f0002 0x77c00186428003)) (q (w 0x3e00089028007 0x6e13783f30b31 0x22a011c0011269 0x42de403d8a82) (w 0x10541b882e0807f 0x116000841708ea 0x17f2026c4331665 0x242c38e404f8002))) (q (q (w 0x2c8a02ac5af00a7 0x22435b40638002 0x104417540678002 0x3d41e940698002) (w 0x10a455d40798002 0x127c04483510b72 0x153435f8b7f0a72 0x1e421940858002)) (q (w 0x212c0b182ba810f 0x22e000812106b6 0x445a85c30709 0x2ccc045825d0123) (w 0x4841e9815d010e 0x403189870656 0x1944214814e8127 0x24c0338a07012f)))) (q (q (q (w 0x4940908063010a 0x1a4071869a80cf 0x22a034c2ef05fa 0x1a40e5898704d6) (w 0x7d448682f905f6 0x1d2c3a386e909de 0x5740098b330e9a 0x4a409083d3010e)) (q (w 0x9643a28001024e 0x8c033890b0656 0x132009c05300aa 0x21e4026c0c701aa) (w 0x1c22033c43d0d5e 0x11c317861316a2 0x1a61dd804788ae 0xeec04a84990e19))) (q (q (w 0x102c599813900d2 0x127c044848d0512 0x494194801300ce 0x1540af812100a6) (w 0x13c4c340138002 0x14a44a4845a80cf 0x25c24440698002 0x2d04250828313da)) (q (w 0x14a41bf85390b86 0xd6c12e80858002 0x242c0b385d70c16 0xf4a043c05500c6) (w 0x124c3a288ad02ba 0x97414283ff03d6 0x1d44294808506fe 0x18c4c38087146e)))))))) (q (q (q (q (q (q (q (w 0x154009815f1216 0x30a043c0010046 0x1e41c6837302a2 0x1d143a880a5004e) (w 0x242c1c3804f130e 0x10d42e740798002 0x226000890b0e9a 0x85c53886050659)) (q (w 0x7dc2fa81cb0542 0xbec424816501a2 0x9c0ae866d05f2 0x13c4c382650e8a) (w 0x1d343a587470dd2 0x1e459980890ea2 0x4029890b05a6 0x1540098023010e))) (q (q (w 0xe1c11d806880f3 0x2304109869a810f 0x153c06380cb0466 0xe1c03882dd05e6) (w 0x2542a740898002 0x224599890b07ea 0x15403c801304b2 0x1d12009c90b0e5e)) (q (w 0x1cbc48580130322 0x18c4c340139216 0x1e6190869a80c7 0x13c2044c0210025) (w 0x41c3843705fe 0x3540768b328117 0x11ba049c9d1018e 0x2a9c1a386eb03de)))) (q (q (q (w 0x424f835109be 0xd409f80a6812b 0x102c17782d7036a 0x2004462855d054a) (w 0x24fc0f08095147a 0x2ccc07f825508ae 0x11401e80b111b6 0x1d443a28541082e)) (q (w 0x57c03b89d10126 0x19c40d98050806b 0x1c240108034807b 0xd6000898d00ee) (w 0xce2028c38f0ea1 0x40af8721015a 0x32049c0350b5e 0x9dc13e82710182))) (q (q (w 0xf4204bc17d06c6 0xd1429b800d04fa 0x932006c17d0692 0x276062816b064e) (w 0x24fc3a280951155 0xd402288db04aa 0x24c2a0841712b2 0x97c0df403580ee)) (q (w 0x14dc57a404584c2 0x11602287b88127 0x132001c1c10005 0x44c3a540958242) (w 0xb6c27786488147 0x1d2c57b87510006 0x242c051805f0e9a 0xcac04a83290042))))) (q (q (q (q (w 0xe2d78129024e 0xe1c1a68a230091 0x31c01a815f009a 0x16bc00080d51666) (w 0x1d2c3a380448093 0x17c02e874d064e 0x171c57b809d05b6 0x5942ee85ef0bb6)) (q (w 0xc02489871216 0xd4027898700ee 0x11648587088007 0x602001c0770006) (w 0xc6407e403d807a 0x25c44e834d07a2 0xf4024c27d02fa 0xd40af8545004a))) (q (q (w 0xf6001818b031e 0x261c089834d1065 0x35401a815f007a 0x1dc01980111666) (w 0xcac194800302c2 0x13c0898986807b 0xca4195803d0ebe 0x2ccc06a803502c2)) (q (w 0x1dc00180330022 0x61c0068180807b 0x57c2a280250092 0x57c06b400d806a) (w 0xd3435d40498006 0xd3435a404d806a 0x95414f8390809f 0x1e2402ec2290f16)))) (q (q (q (w 0x78c04e8059009e 0x57c0c28049009a 0x4459980d5006a 0x261c01e80770066) (w 0x400185af001a 0x8bc1fb805c8093 0x27402c874500b6 0x344c38049144e)) (q (w 0xcc06a85af007a 0x1dc00180111666 0x202001c03502be 0x5dc03e80911446) (w 0x275c1a3837f0d52 0x14e40af8529069a 0x8401a89c904fe 0x3600185af1216))) (q (q (w 0x16bc0a789550109 0x14c4858003001a 0xb5c02888668007 0x363a6874b0ea2) (w 0x14141ca80b903ad 0xf60018106806b 0x10aa024c06d1371 0x400581430782)) (q (w 0x242c00186cc8017 0x14541fe835e809b 0x2c41c3882512ce 0xd1c049404f80ee) (w 0x19740f0804880a3 0x14434d82d70f0e 0x1d2c27780250a8a 0x2bd2012c74d0ea2)))))) (q (q (q (q (q (w 0x1261a588eb068e 0x1b143c386810d36 0x115c012898715ee 0x1d44277804f1666) (w 0x13403b874b0e9a 0x242c3a2890b00aa 0x252c2c98a9c804b 0x24d402a8025006a)) (q (w 0x1dc022800f0002 0x1e6449a8574804b 0x19f4010863905ea 0x16bc00087290d2e) (w 0x9401e81af035a 0xda442240358136 0xf634d82d7019e 0x12441d3816d1181))) (q (q (w 0x2c41c389670a2a 0x1e34006404f8002 0x2ccc1f084b50c6e 0xa940d68077009e) (w 0x242c012804d035e 0x360118021006a 0x6c4114840b03a5 0xf8410780cf00fe)) (q (w 0x1a7c2a1899b1666 0x43b087850eca 0x6bc0d680770cba 0x24d400186d110ba) (w 0x9400680210002 0x1142001c0011206 0x4229400d8002 0xd6000848c804b)))) (q (q (q (w 0x5d2027c0010921 0x445a40518002 0x16e000893880a7 0x21ea02ec0011241) (w 0x426f405f8002 0x1f6000838480db 0xe9a03fc001073d 0x452640818002)) (q (w 0x24e00089f68123 0x225204ac00112f5 0x455940978002 0x276000857c8137) (w 0x2572051c0011569 0x443a40a78002 0x2ae00083d28153 0x2ae2013c001004d))) (q (q (w 0x409540ad8002 0x2c60008810815f 0xdca05bc00107d5 0x40a540b98002) (w 0x2fe00081a6817b 0xc1a060c00101cd 0x421540c38002 0x33600089a8818b)) (q (w 0x12fa067c0010279 0x40bd40d18002 0x35e00081f281ab 0xba06cc0010575) (w 0x8fc04140018002 0x20e11f8640805f 0x7e2072ca01130d 0x2444c340e7847e))))) (q (q (q (q (w 0x3b611f85888123 0xf1207ac23f054d 0x8fc1e440fd847e 0x286050898681ff) (w 0x212039c073130d 0x445994085847e 0x41e48586cc8203 0x1b3a084c34d02dd)) (q (w 0x1dc024820f069a 0x1ad2024c0030202 0x1a04375819b0522 0x42e0be899d02fa) (w 0x237c340819b0d69 0x1d14084810b0782 0x242c02680030092 0x8c010800f00ce))) (q (q (w 0x41a001c077008a 0x19a009c0030026 0x1264e8846701fa 0x1c643e0858d0c19) (w 0x13bc00182d3088e 0x1cba026c1e30e56 0x115c48640fd8006 0x13bc17989671666)) (q (w 0x42e485874a8213 0x242c0ee80fd0212 0x242c3a6890b0e8a 0x267403980e48213) (w 0xc0d1812d0122 0x42407e874502fa 0x4c16980a11216 0x73a039c25903ba)))) (q (q (q (w 0x78c02687b9064e 0x1f04305879704ca 0x1cc48580490e96 0x242c07e82f30e9a) (w 0x10841cc8664809b 0x186a048c2f309de 0x4c41de806d0846 0xc0258171093e)) (q (w 0x244087404b82fa 0x4c0d1812d0096 0x1cc026810101fa 0x242c3a280491216) (w 0x2662025c90b0ea2 0x12a026c45701d6 0xffc034406380c6 0x14a41bf8087070e))) (q (q (w 0x1b6001829680d3 0x961bc80c70049 0x1a6025804900d1 0x1a4599804d0e89) (w 0xbcc30887e51216 0x12c294853916a2 0x2bd2034c25900da 0x18741f7834f0516)) (q (w 0x242c00180850072 0x1a402580630092 0xb6401284d28073 0x960f187f50c8a) (w 0x13bc3e0861304ad 0x8c01080388093 0x2d443f3804c8073 0x1360d580fa8097))))))) (q (q (q (w 0x68437780a70d6d 0x1a605e873280c7 0x1ce0018089020d 0x292042c03900e1) (w 0xe1c04680a314ba 0x214036802701e6 0x242c033807300aa 0x15648580550116)) (q (w 0x21648580390e11 0x13bc04a82a50585 0x1d44052874b08ae 0x242c033802700da) (w 0x1cc04280551666 0x9e08780230042 0x9e013890b0e89 0x15605780a703a1))) (q (w 0x334020835703a1 0x154001811b015a 0xcc009817d0152 0x11ba02ac039004e) (w 0x90c0d0406d83da 0x9c01980030332 0x8402a80130072 0x7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,118761685508243),(1,1966266),(4,98967590600839),(5,117658415620211),(6,118761685827734),(7,241),(8,1761313),(10,74960485185573317101117504),(11,8560262142083443318919),(12,14429347855),(13,124523824041332731275378705),(17,231),(18,1022603459960624828984276213807),(20,7932942218294585385098),(23,7600707155339020124207),(24,136903761535090),(26,14765605018),(27,9187428918740993122419),(29,1121499123834839191),(30,562208948899739891632966947610326737805367),(31,238),(33,7932942225441410826304),(34,1490998),(35,4178627036283578409493885272727584),(36,2454456322406842484918067816349728),(37,40047821170850531896591118626793644064),(38,64684246689392452439253131),(39,14094516378),(40,87971601793174),(41,1679514),(45,14765482123),(46,824246703410593939),(47,120960373448851),(49,475417035495383504697979838492),(50,105563720744993),(51,46),(52,9150620994039631102016),(53,127006881923186),(54,1040432131317530791),(56,118209714733110),(58,864778549428609088),(59,1581239),(60,1121515618052964376),(61,932332544376094855),(62,112163609067634),(63,119311106113690),(64,14094516424),(65,1035943925054070831),(69,1121522765482541170),(71,136903962542169),(73,8486470663288824971398),(74,87421443252359),(75,14094393483),(76,111230326025547615587631152),(77,828762947488833683),(78,120958829617266),(79,4219216619733198971022679922016392),(82,5030631862445306618670889816154144),(83,87421711687819),(84,824246703410520199),(85,1035928528602734689),(86,824246703410593945),(87,824246153520504977),(88,842260551761551505),(90,136899600736370),(91,118761685377159),(92,118210990121095),(93,7932942212246935855218),(95,87421711753363),(96,12550856818),(97,9187446939189165613191),(98,963881381267652723),(100,102816283877515),(102,824246703410585742),(103,824246153520488512),(104,968376734893351047),(105,136903694860480),(106,716157013214765191),(107,102816619323506),(108,97021979058146242017361942),(109,8486470661086244921458),(115,71939609680754869359657007),(118,69520134534365949092315183),(122,8486470650642897723439),(127,8486344547652093501487),(129,1121499123834781831),(130,828762946549137542),(133,1884262),(135,1966192),(136,1121528264047124661),(139,2398324453952106733582),(141,105563586494497),(142,7084391982655930638369),(155,113643491678320666228826199),(157,127008022519922),(173,2398292928205697630240),(185,1950120765420855328),(191,8486326530504804843567),(196,7084207329024163233825),(198,2398328957001978265617),(204,105563586428961),(206,121510129188978),(208,105563317993505),(220,13825925184),(226,94018043199622),(227,8523359645634908962930),(228,124804368777350),(232,9150409306712719835270),(239,23757471843),(243,463043376060961994285355622414),(262,5387070839943407607833),(263,614090803521047506708350033967),(264,136903694557298),(269,136904365752434),(271,127004197142558),(272,118211258835059),(278,932347937941610635),(284,1121515066552057970),(288,11437274089914821189654),(291,11142342363015744405542),(310,118211057508499),(313,119311441690777),(321,1810632),(323,105563720712225),(327,1080977173151883311),(338,131955220938833),(341,842273745968218226),(343,105563317084184),(344,102816619585650),(346,136905037021384),(358,136903762043084),(362,34154552728566677006180377),(367,16175014092),(369,1049465170840576134),(371,1121496924475826326),(372,34154552733070276633559054),(374,13960339591),(388,14832836817),(400,136903761952921),(401,963870386419859479),(411,842273196547858547),(415,15168299178),(438,13892796558),(442,968386083359547545),(445,136349643120727),(446,6309079233575879180302),(447,15839436914),(451,14430134386),(466,1080969473349263407),(469,842273747645841542),(473,127558852329586),(475,932333094467477639),(490,842273747646120104),(491,12550733963),(496,136353804386393),(497,15235244200),(498,1116998272919207993),(503,113262583742497),(506,1117005970171936825),(511,132505379938449),(515,131955422773392),(521,100616656593031),(523,15504007282),(526,14161174642),(527,7084369466306188484638),(530,124808731189362),(537,118207835979890),(539,16712114290),(540,98967590625448),(546,9150449851754554531870),(563,15436898419),(579,134152969150578),(587,11843201539279130247199),(597,136905037152370),(608,14094557338),(611,569514684465892683053583908896),(653,118761685311602),(658,842274297670066290),(677,1121511768487010418),(692,129755929460851),(700,136904701296754),(705,15168086130),(709,100067571810419),(710,1042382087290659613793833115686),(711,1121512317907263602),(713,9187559539073642471538),(718,6899902032168378056819),(721,102816619257970),(728,26576044090),(747,3383583),(753,130857051840685),(755,3252579),(759,3481903),(768,3547447),(772,711649014735487006),(775,1855545173246074912),(779,113262248288390),(787,96723215973969593341706272),(788,3383639),(798,1116972981198831736),(806,238048629882912),(809,14206428078128464511811598),(827,4888650045273050160963861810184224),(885,113259496685702),(887,80273610948704),(941,119311374590104),(950,8855401009271242760281),(953,9150620988537844391975),(962,1117019159009239136),(966,3449209),(971,3383599),(976,963883578075914329),(988,11142297321521979711530),(991,3023151),(992,11806425149669892284448),(1000,824246153117778006),(1007,2398292919958622093326),(1018,3383607),(1037,824241204979908742),(1041,2398292928205429145614),(1063,87421577379936),(1068,7852630109),(1076,16175087786),(1090,102816283967647),(1119,136905573990569),(1122,26599578134303431016529942),(1130,824252750724522122),(1143,10551929453568162258970),(1145,87421443268750),(1157,207),(1190,1974487),(1199,1892567),(1207,842273746773524627),(1208,1121523865061089449),(1216,87971601793166),(1221,1121528264047395029),(1265,240186664156269352916145717279),(1273,98416425255046),(1281,8006751720834031911056),(1299,1035927976296177703),(1307,927828394320977935),(1322,864790096045736000),(1336,1441214007527989280),(1352,968383331963191431),(1376,6715326496793754263686),(1395,968375087236694151),(1402,113261778665640),(1403,1035941176207073319),(1411,11437373169657520111647),(1427,106394622638942782703140896),(1433,1753174),(1436,87421510402190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568235 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x33404d80410209 0x18a009c311015a 0x53405780cf0346 0x2a400982af0236) (w 0x2ac377401382fa 0x2a4053820c8043 0x9e0be81a1055e 0xce02780830189)) (q (w 0xc94001c00f0005 0x10619d80028073 0xa02ac3430005 0x8740014063867a) (w 0x20e113800280e7 0xa042c1490005 0x5140014087828e 0x23619a80028113))) (q (q (w 0xa048c2b10005 0xccc001409b8682 0x16e02d80028143 0xa01cc0390b61) (w 0x25bc001405f80be 0x29e1ea80028147 0xa04bc0970005 0x27400140a98a96)) (q (w 0x2ae30b8002813b 0xa057c0ed0005 0x3fc00140bd81ea 0x2c60588002819b) (w 0xa064c0c90005 0x30400140cf866e 0x3961f180028183 0xa075c5e30005)))) (q (q (q (w 0xaac001403b8076 0x3ce2ce800281db 0xa07ac1e70005 0x168c00140fb890e) (w 0x10e021800281fb 0xa07fc8850005 0x14940014101823a 0x4261108002820f)) (q (w 0xa05dc0bb0005 0xeac001410d845a 0x40e08180028227 0xa08ac26d0005) (w 0x35c00140d181a2 0x4661eb800281af 0x18f2001c0290005 0x15403240218042))) (q (q (w 0x406080884e8053 0x2ce2013c0270235 0xfd4583411d91aa 0x125c1ac411f8c02) (w 0x10740ce809c8247 0x22fc280807e813b 0x17e02f85b50b52 0x1fe06280b90389)) (q (w 0x1d1439780470ea1 0x2943a240479666 0x45403f80150173 0xd42058283008e) (w 0xfc4858519009e 0x19c02a80650106 0x2bdc12340158082 0x11c3cb860e808f))))) (q (q (q (q (w 0x1cbc233833f008f 0x540338041067e 0x5419f874d08ce 0xcfc397406588ce) (w 0x119c00a804100ff 0xbcc57b82e8822b 0x1dcc411412580ce 0x994233833f024a)) (q (w 0x278c3a2412580ce 0x641228b3307ea 0x54020833f024a 0x454132806508ce) (w 0x5419f870900ce 0x78c024401588ce 0x1b5c36386dd083e 0x19c0208115002a))) (q (q (w 0x560208029021e 0xa0c06580370d31 0xeec02c80350ca6 0x1cbc03384c106da) (w 0x5410a807314aa 0x1c1c39c81e30d96 0x119c03f80670082 0x78c0ad40498082)) (q (w 0x1a8a032c06704ca 0xd408b8283006e 0x13041b683bb00b2 0x1cc21c80650e96) (w 0x1241328015042a 0x1e4069403580ce 0x2bdc033805305aa 0x1042338035067e)))) (q (q (q (w 0x1140338049002a 0x99410a815a802b 0x1b1c36b81e30092 0x1b3201ac067002a) (w 0x119c00a8035067e 0x3c0208029021e 0x284434401580c6 0x1d34538872e806b)) (q (w 0x78c147824a806f 0x182c01b40498216 0x48403388ef0bae 0x5401a80411216) (w 0x17bc024403788ce 0x2ccc00c81670bba 0x242c0208035006e 0x54090846700ce))) (q (q (w 0x1ee43df8552806f 0x147410a83e90a4e 0x150c1dd833f05da 0x182436c82650d9a) (w 0x1b2c0438085006a 0x19c01b86d70082 0x8c022801508ce 0xf040418568802b)) (q (w 0xde0dc8014806b 0xb8c40d89710231 0xec4c5800d0186 0x43c08480f5059a) (w 0xdc03380bd0032 0xd2006c0150046 0x2e201ac05b0b6e 0x6e407a80a70826)))))) (q (q (q (q (q (w 0xd401080190136 0x540068067017a 0x17a006c10f0046 0x2bd405580b3061e) (w 0x5fc00a81030dd6 0xd404d81030226 0x8c00a811100ce 0x26442c8136806f)) (q (w 0x18fc32b86650962 0x1d443a1864d08ae 0x19c132874b0e8a 0x543a680770e5e) (w 0x1b3401b800d0046 0x1a2006c90b001e 0xa4006401580ee 0x714079400d8082))) (q (q (w 0x3441668001006f 0x600680891666 0x1f4406a80cd1035 0x3404480670002) (w 0x14400e802e8003 0x2a44017403b9302 0x19c07083751672 0x401d81bd1666)) (q (w 0x15402980350046 0x600680670112 0x27cc07f8215098d 0x3fa022c06704ca) (w 0x2bdc411404986fa 0x11459c805904ca 0x8c033810f0e5e 0xd62022c00d019e)))) (q (q (q (w 0x1c4c3b682f101b2 0x85402387610d4a 0x25407980c70e5e 0x19c022800701aa) (w 0x8c000843b001a 0x6f2023c00d0112 0xbc01b805511e6 0xbe033800d0076)) (q (w 0x2ce400b85010871 0x3741908063056a 0x14c06281bd0a26 0x1c079807300aa) (w 0x19c067803b005e 0x101c000843b001a 0x5e0068089008e 0xcc08985190119))) (q (q (w 0x40a017c067006a 0xfc044802f0136 0x421d8023002e 0x1344c04001801a) (w 0x200bc0611672 0x2c401b40019216 0x1540cc811b002e 0x1444c0801d0022)) (q (w 0x4017c00d02fa 0x37c00981a08067 0x3404480510066 0xf2000c00102fa) (w 0x18343a887090f1a 0x9941bd86270c16 0x642c580488027 0xce003800d00ce))))) (q (q (q (q (w 0x1e5c3a8801b0d01 0x37459c80590492 0x1cbc1328013012a 0x9940198b330e8a) (w 0x854000872f00ce 0x34022800701e6 0x34044890b0e9a 0x18c04d806c8027)) (q (w 0x2c0e880e90146 0x400a800d0086 0x44c02440158026 0x340338019006a) (w 0x3fc02c811c8033 0x6400581130092 0x43a005c00d00ce 0x4c033800b04ca))) (q (q (w 0x154501400b802a 0x5600f80b715ce 0x18fc25a87a10ea1 0x1ec00a81730e8a) (w 0x3bc59c80d500a2 0x1d403d80d5054a 0x1d3400380ef1672 0x19c00580ef00f6)) (q (w 0x2240098001001a 0x2240174001801a 0x1d2003c00d0002 0x260402e80ad004e) (w 0x34044800702fa 0x90434d40018002 0x3c000400795ee 0x68405f81888003)))) (q (q (q (w 0x260400e806f0332 0x2e0be810d00a2 0x232000c0410001 0x7240418097084a) (w 0x421b821b01f6 0x28dc1d287de801b 0x4e03382870d9a 0x3405a80850391)) (q (w 0x27a006c0010436 0x8e402b85930742 0x18c04d805501ca 0x4029807d005a) (w 0xc2404f4015800a 0x1d6c28580570956 0x8e42c9802b007e 0x2a404d805501ca))) (q (q (w 0xc8c39780130436 0x1400085790116 0x23c4624005801a 0x102c00a812108fe) (w 0x1cbc009800d000a 0x86c0458b330646 0x414386cd0af2 0x40c07c80ae800b)) (q (w 0x8c04d80d70116 0x392006c00100ce 0x5610d80138422 0x54002875b05bd) (w 0x400685790116 0x3dc4f9809c800b 0x41c38433012e 0x1c40638006801b))))))) (q (q (q (q (q (w 0x1fd403380010866 0x4ec39787c10c16 0x141f28067001a 0x1e000810f050e) (w 0x257c56083870125 0x1d2a003c0070002 0xe42f381df004a 0x4033838700e2)) (q (w 0x4ec39787c10c16 0xf94000810f000e 0x1e0338287000a 0x1104317811f0e11) (w 0x71c07381e106f2 0x19c2a08417043e 0x83a006cb330002 0xa1c3978015814a))) (q (q (w 0x197c2d087508033 0x13b41bc84410c52 0x240f783b300d6 0x105c006858301d6) (w 0xc8c1f080190a82 0x403380071666 0x19da003c00507ca 0x1a043a8837f07fe)) (q (w 0xf8439786cd031a 0x14e4294894d0646 0x40338287000e 0x302002c00507ca) (w 0x3b2002c0050002 0x235407640078112 0x4048808901fe 0x3604880050192)))) (q (q (q (w 0x25c07881c50005 0x2241c380bb0866 0x13c2c780fe8007 0x86c28a85170112) (w 0x68c1574019807e 0x1400080188037 0x1d943c2858c800b 0x19c3868a270ebe)) (q (w 0x183401180a50002 0x19c08780110f82 0x6600283e50e5e 0x83c00d801500cd) (w 0x1439780670046 0x3400780191666 0x1b72002c90b0002 0x14a436386d10096))) (q (q (w 0x160208004801b 0x4a001c0010005 0x410d80310002 0x2bdc4f14013800a) (w 0x35c0718104802b 0x244173831101fa 0x660098001000a 0xe1c04b851b0dd5)) (q (w 0xed4040401b8002 0x36c00d827308d6 0x8c0028001070e 0x9941fa80148037) (w 0x2ccc03387450e5e 0x8c00d874d0d9a 0x5648587090032 0x1cbc1fa8af70245))))) (q (q (q (w 0x544a68b3300ce 0x3200dc0230032 0x14e400d86cb088a 0x6400a894d1666) (w 0x22006c90b0e12 0x41c20983030136 0x3407e80d70042 0x1400080230032)) (q (w 0xedc08040098052 0x22005c17d0016 0x5c37540038006 0x3600280b1012a) (w 0x5600480030112 0x19c0b9863f164d 0x2ccc3a2872f054a 0x1d3400a80130006))) (q (w 0x40400640039216 0xc0058011012a 0x2c1f78009000a 0x3c00480050006) (w 0xc06f80068007 0x10400280010012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2568235 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z998 82),Z2056,Z3579⟩,⟨Z348,Z1218,(R u109 Z2313 109),(R Z3906 u39 39)⟩,⟨Z588,Z1421,Z2693,Z4027⟩,⟨Z779,Z1780,Z2965,Z779⟩⟩,⟨⟨(R u65 Z127 65),Z1063,(R u34 Z2122 34),Z3641⟩,⟨(R u1 Z411 1),Z1259,(R u126 Z2374 126),Z3933⟩,⟨Z618,Z1442,(R (R u117 Z2750 117) u125 125),(R Z4056 u112 112)⟩,⟨Z795,(R u98 Z1836 98),(R (R Z3096 u59 59) u64 64),Z795⟩⟩,⟨⟨(R u65 Z231 65),Z1130,(R (R Z2195 u47 47) u59 59),Z3769⟩,⟨Z497,(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3961⟩,⟨Z658,(R u126 (R u94 Z1535 94) 126),(R u127 (R u117 Z2843 117) 127),(R Z4079 u39 39)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u117 (R u109 Z1898 109) 117),Z3325,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z328,Z1189,Z2240,Z3860⟩,⟨Z545,Z1381,Z2633,Z3984⟩,⟨Z726,(R u94 Z1646 94),(R Z2909 u128 128),(R Z4137 u112 112)⟩,⟨Z917,Z2006,Z3467,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1008 82),(R Z2062 u112 112),Z3613⟩,⟨Z377,Z1226,(R (R u109 Z2323 109) u125 125),Z3914⟩,⟨Z597,Z1426,Z2699,(R Z4038 u39 39)⟩,⟨Z783,Z1791,Z2994,Z783⟩⟩,⟨⟨Z172,Z1070,(R u98 Z2145 98),Z3716⟩,⟨(R u65 Z437 65),Z1265,(R u127 (R u109 Z2424 109) 127),Z3938⟩,⟨Z632,(R u61 Z1466 61),(R u126 (R u117 Z2781 117) 126),Z4061⟩,⟨Z805,(R u98 Z1840 98),(R (R Z3119 u123 123) u128 128),Z805⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1153 u31 31) u55 55),Z2211,Z3789⟩,⟨Z513,(R u82 Z1323 82),(R u98 (R u82 Z2586 82) 98),Z3965⟩,⟨(R u109 Z664 109),(R u94 Z1540 94),(R u127 Z2850 127),(R Z4107 u39 39)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3335,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z332,Z1196,Z2257,Z3868⟩,⟨Z550,(R Z1391 u123 123),(R Z2645 u123 123),(R Z3993 u39 39)⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u61 Z2917 61),Z4146⟩,⟨Z950,Z2011,Z3496,Z950⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1012 82),Z2093,Z3618⟩,⟨Z391,Z1231,(R (R u109 Z2328 109) u125 125),Z3919⟩,⟨Z604,Z1430,(R u117 Z2733 117),Z4044⟩,⟨Z787,(R Z1796 u97 97),(R u126 Z3003 126),Z787⟩⟩,⟨⟨Z176,(R u82 Z1109 82),(R u98 Z2157 98),Z3745⟩,⟨(R u65 Z446 65),Z1274,(R (R Z2458 u47 47) u64 64),Z3945⟩,⟨(R u109 Z648 109),(R u94 Z1479 94),(R u126 (R u117 Z2788 117) 126),Z4068⟩,⟨Z814,(R u117 Z1881 117),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),Z814⟩⟩,⟨⟨Z277,(R Z1176 u95 95),(R Z2221 u123 123),Z3829⟩,⟨Z525,(R u94 (R u82 Z1332 82) 94),(R (R Z2616 u55 55) u59 59),(R Z3972 u112 112)⟩,⟨(R Z692 u30 30),(R u126 (R u94 Z1546 94) 126),(R (R Z2881 u55 55) u64 64),(R Z4112 u39 39)⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z3437,(R u82 Z903 82)⟩⟩,⟨⟨Z336,Z1210,Z2269,Z3895⟩,⟨Z556,Z1400,Z2665,Z4004⟩,⟨(R Z771 u95 95),(R u98 Z1737 98),(R u61 Z2931 61),Z4155⟩,⟨Z960,Z2029,Z3542,Z960⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1052,(R u109 Z2103 109),Z3633⟩,⟨Z402,Z1235,(R (R Z2354 u45 45) u62 62),Z3925⟩,⟨Z614,Z1437,(R u117 Z2742 117),Z4050⟩,⟨Z791,(R u34 Z1812 34),Z3091,Z791⟩⟩,⟨⟨(R Z190 u66 66),(R u94 (R u82 Z1119 82) 94),(R u98 Z2163 98),Z3761⟩,⟨(R u65 Z452 65),Z1285,(R Z2513 u53 53),Z3954⟩,⟨(R u109 Z653 109),(R u94 Z1528 94),(R u127 (R u117 Z2834 117) 127),Z4073⟩,⟨(R Z826 u112 112),(R u117 Z1888 117),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z826 u112 112)⟩⟩,⟨⟨Z300,(R Z1180 u95 95),Z2230,Z3848⟩,⟨Z541,(R (R Z1366 u31 31) u59 59),Z2624,Z3977⟩,⟨(R u94 Z709 94),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2898,Z4121⟩,⟨(R u82 Z910 82),Z1955,Z3462,(R u82 Z910 82)⟩⟩,⟨⟨Z343,Z1214,(R u109 Z2303 109),Z3900⟩,⟨Z560,Z1407,Z2681,Z4014⟩,⟨(R Z775 u95 95),Z1746,(R (R Z2959 u123 123) u125 125),Z4165⟩,⟨Z964,Z2043,Z3572,Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z999 82),(R Z2058 u112 112),Z3582⟩,⟨Z349,Z1222,(R u109 Z2315 109),(R Z3909 u112 112)⟩,⟨Z590,Z1423,Z2695,Z4030⟩,⟨Z780,Z1781,Z2968,Z780⟩⟩,⟨⟨(R u65 Z128 65),(R u117 Z1064 117),(R u34 Z2134 34),Z3644⟩,⟨(R u1 Z414 1),Z1260,(R u126 Z2375 126),Z3934⟩,⟨Z620,Z1446,(R (R u117 Z2751 117) u125 125),Z4057⟩,⟨Z796,(R u98 Z1837 98),Z3111,Z796⟩⟩,⟨⟨(R u65 Z232 65),Z1135,(R (R Z2196 u47 47) u59 59),Z3774⟩,⟨(R Z510 u66 66),(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z3962⟩,⟨(R u109 Z659 109),(R u126 (R u94 Z1536 94) 126),(R u127 (R u117 Z2846 117) 127),(R Z4103 u39 39)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),Z3327,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z329,Z1190,Z2242,Z3861⟩,⟨Z546,(R Z1388 u95 95),(R Z2641 u123 123),Z3986⟩,⟨Z735,(R (R Z1657 u95 95) u128 128),(R Z2910 u128 128),(R Z4138 u112 112)⟩,⟨Z935,Z2007,Z3488,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1009 82),Z2064,Z3614⟩,⟨Z383,Z1227,(R (R u109 Z2325 109) u125 125),Z3915⟩,⟨Z598,Z1427,(R u117 Z2727 117),Z4039⟩,⟨Z784,Z1792,Z2995,Z784⟩⟩,⟨⟨Z173,(R u82 Z1103 82),(R u98 Z2148 98),Z3719⟩,⟨(R u65 Z440 65),Z1268,(R u127 Z2425 127),Z3940⟩,⟨Z645,(R u61 Z1467 61),(R u117 Z2782 117),Z4063⟩,⟨Z808,(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),Z808⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1154 u31 31) u55 55),Z2214,Z3792⟩,⟨Z518,(R u94 (R u82 Z1325 82) 94),(R u98 (R u82 Z2587 82) 98),Z3966⟩,⟨Z665,(R u126 (R u94 Z1541 94) 126),(R u127 Z2852 127),(R Z4108 u39 39)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3337,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z333,Z1197,Z2258,Z3869⟩,⟨Z551,(R (R Z1392 u95 95) u123 123),(R Z2646 u123 123),(R Z3994 u39 39)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R u61 Z2918 61),Z4148⟩,⟨Z951,Z2025,Z3536,Z951⟩⟩⟩,⟨⟨⟨Z88,Z1021,Z2094,Z3619⟩,⟨Z395,Z1232,Z2329,Z3921⟩,⟨Z610,Z1432,(R u117 Z2736 117),Z4046⟩,⟨Z788,(R Z1798 u97 97),(R u126 Z3004 126),Z788⟩⟩,⟨⟨Z184,(R u94 (R u82 Z1113 82) 94),(R u98 Z2158 98),Z3756⟩,⟨(R u65 Z447 65),Z1277,(R (R Z2459 u47 47) u64 64),Z3946⟩,⟨Z650,(R u94 Z1481 94),(R u126 Z2793 126),(R Z4070 u112 112)⟩,⟨Z815,Z1882,(R u126 (R u94 Z3221 94) 126),Z815⟩⟩,⟨⟨Z282,(R Z1177 u95 95),(R Z2222 u123 123),Z3830⟩,⟨Z530,Z1341,(R (R Z2620 u55 55) u59 59),Z3973⟩,⟨(R u94 Z700 94),(R u94 Z1547 94),(R (R Z2883 u55 55) u64 64),(R Z4115 u112 112)⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z3439,(R u82 Z906 82)⟩⟩,⟨⟨Z340,Z1211,(R Z2270 u112 112),Z3896⟩,⟨Z557,Z1401,Z2678,Z4006⟩,⟨Z772,(R u98 Z1739 98),Z2946,Z4156⟩,⟨Z961,Z2031,Z3543,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u117 Z1053 117),Z2106,Z3635⟩,⟨Z403,Z1236,(R u126 (R u109 Z2361 109) 126),(R Z3928 u39 39)⟩,⟨Z615,Z1438,(R u117 Z2745 117),Z4051⟩,⟨Z792,(R u98 Z1826 98),(R (R Z3092 u59 59) u64 64),Z792⟩⟩,⟨⟨(R u65 Z221 65),(R u94 (R u82 Z1120 82) 94),Z2170,Z3762⟩,⟨Z455,Z1286,(R u117 Z2525 117),Z3955⟩,⟨(R u109 Z654 109),(R u126 (R u94 Z1530 94) 126),(R u127 Z2837 127),Z4075⟩,⟨(R Z827 u112 112),(R u117 (R u109 Z1892 109) 117),(R u127 Z3260 127),(R Z827 u112 112)⟩⟩,⟨⟨Z308,(R Z1181 u95 95),Z2233,Z3849⟩,⟨Z542,(R (R Z1367 u31 31) u59 59),Z2626,Z3978⟩,⟨(R u94 Z716 94),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2904,Z4122⟩,⟨(R u82 Z912 82),Z2000,Z3463,(R u82 Z912 82)⟩⟩,⟨⟨Z344,Z1215,(R u109 Z2304 109),Z3901⟩,⟨Z562,Z1412,Z2682,Z4019⟩,⟨(R Z776 u95 95),(R Z1769 u39 39),(R (R Z2960 u123 123) u125 125),(R Z776 u95 95)⟩,⟨Z966,Z2044,Z3575,Z966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1000 82),(R Z2059 u112 112),Z3589⟩,⟨Z352,Z1224,(R u109 Z2317 109),Z3911⟩,⟨Z595,Z1424,Z2696,Z4034⟩,⟨Z781,Z1789,(R Z2990 u62 62),Z781⟩⟩,⟨⟨(R u65 Z129 65),(R u117 Z1065 117),(R u34 Z2135 34),Z3703⟩,⟨(R u1 Z421 1),Z1262,(R u127 (R u109 Z2420 109) 127),Z3936⟩,⟨Z621,Z1447,(R (R u117 Z2752 117) u125 125),Z4058⟩,⟨Z797,(R u98 Z1838 98),Z3117,Z797⟩⟩,⟨⟨(R u65 Z233 65),Z1141,Z2200,Z3784⟩,⟨(R Z511 u66 66),(R u94 (R u82 Z1319 82) 94),(R u98 (R u82 Z2577 82) 98),Z3963⟩,⟨(R u109 Z660 109),(R u94 Z1538 94),(R u127 (R u117 Z2847 117) 127),(R (R Z4105 u39 39) u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1923 34),Z3328,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z330,Z1191,Z2252,Z3864⟩,⟨Z547,(R (R Z1389 u95 95) u123 123),(R Z2642 u123 123),Z3987⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R Z2911 u128 128),(R Z4139 u112 112)⟩,⟨Z948,Z2008,Z3489,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1010 82),(R Z2089 u45 45),Z3616⟩,⟨Z385,Z1229,(R (R u109 Z2326 109) u125 125),Z3916⟩,⟨Z599,Z1428,(R u117 Z2729 117),(R Z4041 u112 112)⟩,⟨Z785,(R Z1794 u97 97),(R u126 Z2997 126),Z785⟩⟩,⟨⟨Z174,(R u94 (R u82 Z1107 82) 94),(R u98 Z2151 98),Z3722⟩,⟨(R u65 Z441 65),Z1271,(R u127 Z2427 127),Z3942⟩,⟨Z646,(R (R Z1468 u30 30) u31 31),(R u117 Z2783 117),Z4065⟩,⟨Z809,Z1850,(R (R Z3122 u123 123) u128 128),Z809⟩⟩,⟨⟨Z244,(R (R Z1155 u31 31) u55 55),(R Z2217 u123 123),Z3823⟩,⟨Z519,(R u82 Z1329 82),Z2594,(R Z3969 u39 39)⟩,⟨Z671,(R u126 (R u94 Z1542 94) 126),Z2859,(R Z4110 u39 39)⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),Z3339,(R u82 Z901 82)⟩⟩,⟨⟨Z334,Z1199,Z2259,Z3875⟩,⟨Z554,(R (R Z1393 u95 95) u123 123),Z2647,Z3996⟩,⟨Z751,(R u98 Z1735 98),(R u61 Z2919 61),Z4150⟩,⟨Z952,Z2026,Z3539,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1023,(R u109 Z2096 109),Z3620⟩,⟨Z400,Z1233,Z2342,Z3923⟩,⟨Z612,Z1433,(R u117 Z2738 117),Z4047⟩,⟨Z789,Z1799,Z3015,Z789⟩⟩,⟨⟨Z185,(R u82 Z1114 82),(R u98 Z2160 98),Z3758⟩,⟨(R u65 Z449 65),Z1280,(R (R Z2460 u47 47) u64 64),(R Z3949 u39 39)⟩,⟨(R u109 Z651 109),(R (R Z1499 u95 95) u125 125),(R u126 Z2794 126),Z4071⟩,⟨Z820,(R u117 (R u109 Z1886 109) 117),(R u126 (R u94 Z3222 94) 126),Z820⟩⟩,⟨⟨Z287,Z1178,Z2223,Z3831⟩,⟨Z531,(R (R Z1363 u31 31) u59 59),Z2621,Z3974⟩,⟨(R u94 Z703 94),Z1606,(R (R Z2884 u55 55) u64 64),Z4117⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3452,(R u82 Z907 82)⟩⟩,⟨⟨Z341,Z1212,(R Z2271 u112 112),Z3897⟩,⟨Z558,Z1404,Z2679,Z4010⟩,⟨(R Z773 u95 95),(R u98 Z1742 98),Z2947,Z4162⟩,⟨Z962,Z2040,Z3560,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u117 Z1058 117),(R u109 Z2109 109),Z3637⟩,⟨Z404,Z1247,(R u126 (R u109 Z2363 109) 126),Z3929⟩,⟨Z616,Z1439,(R (R u117 Z2747 117) u125 125),(R Z4053 u39 39)⟩,⟨Z793,(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64),Z793⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3763⟩,⟨Z472,Z1288,(R Z2538 u97 97),Z3957⟩,⟨Z656,(R u126 (R u94 Z1533 94) 126),(R u127 Z2840 127),Z4076⟩,⟨(R Z829 u112 112),(R u109 Z1893 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z829 u112 112)⟩⟩,⟨⟨Z314,Z1182,Z2235,Z3854⟩,⟨Z543,Z1369,Z2627,Z3979⟩,⟨Z719,(R (R Z1631 u31 31) u64 64),(R Z2906 u128 128),(R Z4134 u112 112)⟩,⟨(R u82 Z914 82),Z2003,Z3464,(R u82 Z914 82)⟩⟩,⟨⟨Z345,Z1216,(R u109 Z2307 109),Z3902⟩,⟨Z564,Z1413,Z2690,(R Z4022 u39 39)⟩,⟨Z777,Z1777,(R (R Z2961 u123 123) u125 125),Z777⟩,⟨Z967,Z2047,Z3577,Z967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1007 82),(R Z2061 u112 112),Z3591⟩,⟨Z369,Z1225,(R u109 Z2320 109),Z3912⟩,⟨Z596,Z1425,Z2697,Z4035⟩,⟨Z782,Z1790,(R u126 Z2992 126),Z782⟩⟩,⟨⟨(R u65 Z130 65),(R u117 Z1069 117),(R u34 Z2137 34),Z3706⟩,⟨(R u65 Z434 65),Z1264,(R u127 (R u109 Z2422 109) 127),Z3937⟩,⟨Z630,(R u61 Z1465 61),Z2753,Z4059⟩,⟨Z804,(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),Z804⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1151 u31 31) u55 55),Z2205,Z3787⟩,⟨Z512,(R u82 Z1322 82),(R u98 (R u82 Z2583 82) 98),Z3964⟩,⟨(R u109 Z663 109),(R u126 (R u94 Z1539 94) 126),(R u127 Z2849 127),(R Z4106 u39 39)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z3333,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z331,Z1192,Z2253,Z3866⟩,⟨Z548,(R (R Z1390 u95 95) u123 123),(R Z2644 u123 123),Z3988⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2912,Z4142⟩,⟨Z949,Z2010,Z3495,Z949⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1011 82),(R u109 Z2091 109),Z3617⟩,⟨Z386,Z1230,(R (R u109 Z2327 109) u125 125),Z3918⟩,⟨Z600,Z1429,(R u117 Z2732 117),Z4043⟩,⟨Z786,(R Z1795 u97 97),(R u126 Z2998 126),Z786⟩⟩,⟨⟨Z175,(R u82 Z1108 82),(R u98 Z2154 98),Z3724⟩,⟨(R u65 Z443 65),Z1273,(R u127 Z2428 127),Z3944⟩,⟨Z647,(R u94 Z1478 94),(R u126 (R u117 Z2787 117) 126),(R Z4067 u39 39)⟩,⟨Z811,(R u109 Z1880 109),(R u63 (R u61 Z3137 61) 63),Z811⟩⟩,⟨⟨Z275,Z1171,(R Z2219 u123 123),Z3826⟩,⟨Z522,(R u94 (R u82 Z1331 82) 94),(R (R Z2615 u55 55) u59 59),Z3970⟩,⟨Z680,(R u126 (R u94 Z1545 94) 126),Z2878,(R Z4111 u39 39)⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),Z3399,(R u82 Z902 82)⟩⟩,⟨⟨Z335,Z1202,Z2265,Z3881⟩,⟨Z555,Z1394,Z2652,(R Z4000 u112 112)⟩,⟨Z763,(R u98 Z1736 98),Z2922,Z4154⟩,⟨Z953,Z2028,Z3540,Z953⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1025,(R u109 Z2102 109),Z3632⟩,⟨Z401,Z1234,Z2344,Z3924⟩,⟨Z613,Z1436,(R u117 Z2739 117),Z4048⟩,⟨Z790,(R u34 Z1800 34),Z3071,Z790⟩⟩,⟨⟨Z187,(R u82 Z1115 82),(R u98 Z2161 98),Z3760⟩,⟨(R u65 Z450 65),Z1282,Z2488,(R Z3952 u112 112)⟩,⟨Z652,(R u94 Z1527 94),(R u126 Z2799 126),Z4072⟩,⟨(R Z825 u112 112),(R u109 Z1887 109),(R u126 (R u94 Z3223 94) 126),(R Z825 u112 112)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1179 u95 95),Z2229,Z3832⟩,⟨Z539,(R (R Z1364 u31 31) u59 59),Z2623,Z3975⟩,⟨(R u94 Z705 94),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2897,Z4120⟩,⟨(R u82 Z909 82),(R u98 Z1950 98),Z3460,(R u82 Z909 82)⟩⟩,⟨⟨Z342,Z1213,(R Z2275 u112 112),Z3899⟩,⟨Z559,Z1406,Z2680,Z4012⟩,⟨(R Z774 u95 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2958,Z4163⟩,⟨Z963,Z2041,Z3561,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u117 Z1059 117),(R Z2114 u97 97),Z3639⟩,⟨Z405,Z1248,(R u126 (R u109 Z2365 109) 126),(R Z3931 u112 112)⟩,⟨Z617,Z1440,(R (R u117 Z2748 117) u125 125),Z4054⟩,⟨Z794,(R u98 Z1828 98),(R (R Z3094 u59 59) u64 64),Z794⟩⟩,⟨⟨(R u65 Z226 65),Z1129,(R (R Z2193 u47 47) u59 59),Z3764⟩,⟨Z486,(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),Z3959⟩,⟨(R u109 Z657 109),(R u94 Z1534 94),(R u127 Z2841 127),Z4077⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 Z1894 117),Z3317,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z317,Z1186,Z2239,Z3858⟩,⟨Z544,Z1370,Z2632,Z3982⟩,⟨Z724,(R u94 Z1643 94),(R Z2907 u128 128),(R Z4135 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2005,Z3465,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z346,Z1217,(R u109 Z2309 109),Z3903⟩,⟨Z565,Z1415,Z2691,(R Z4025 u112 112)⟩,⟨Z778,Z1778,(R (R Z2964 u123 123) u125 125),Z778⟩,⟨(R u82 Z997 82),Z2053,Z3578,(R u82 Z997 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

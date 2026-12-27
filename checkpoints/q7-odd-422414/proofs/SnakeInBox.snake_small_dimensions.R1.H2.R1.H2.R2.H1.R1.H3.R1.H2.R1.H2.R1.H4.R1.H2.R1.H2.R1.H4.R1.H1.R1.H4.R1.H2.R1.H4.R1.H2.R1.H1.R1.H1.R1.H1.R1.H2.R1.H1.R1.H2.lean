import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2381272 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 47834058006599) (lf 3522863) (lf 141838208024582)) (node (lf 118209782145159) (lf 132505178595533) (lf 3539327) (lf 118209782145159)) (node (lf 95669055742090) (lf 23220420690) (lf 95669055742090) (lf 95669055742090)) (node (lf 16443187381) (lf 62129722499121) (lf 16443187381) (lf 16443187381))) (node (node (lf 109962438189190) (lf 14027399367) (lf 3162439) (lf 109962438189190)) (node (lf 19193315342) (lf 8855446076609772716176) (lf 1753174) (lf 19193315342)) (node (lf 1360113478899384334) (lf 12987084341976316379168) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 136901614297269) (lf 8121131061) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 5301985295) (lf 1679437) (lf 3490145) (lf 5301985295)) (node (lf 1417385) (lf 14832836821) (lf 113261912113206) (lf 1417385)) (node (lf 35737416572945) (lf 127558852591782) (lf 35737416572945) (lf 35737416572945)) (node (lf 532541) (lf 3129472) (lf 532541) (lf 532541))) (node (node (lf 7674638256168252850316) (lf 1504246261309063182) (lf 3252619) (lf 7674638256168252850316)) (node (lf 1035923583082487942) (lf 1777753) (lf 136353804124246) (lf 1035923583082487942)) (node (lf 8855234388183685070992) (lf 15906660555) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 11806492703664302850080) (lf 3547567) (lf 11806492703664302850080) (lf 11806492703664302850080)))) (node (node (node (lf 9799024774) (lf 118211393167559) (lf 3359035) (lf 9799024774)) (node (lf 10478164998020239958036) (lf 123709085573265) (lf 105562780467216) (lf 10478164998020239958036)) (node (lf 12684992683) (lf 6510321749) (lf 12684992683) (lf 12684992683)) (node (lf 1396146674501730326) (lf 132506789224625) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 9597722763) (lf 15638077641) (lf 3490127) (lf 9597722763)) (node (lf 6509830173) (lf 5839151123) (lf 2031736) (lf 6509830173)) (node (lf 97318524477583) (lf 123709823844512) (lf 97318524477583) (lf 97318524477583)) (node (lf 136902151184565) (lf 13872528070710125199448) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 113811198713999) (lf 7315628109) (lf 3228003) (lf 113811198713999)) (node (lf 1368103) (lf 1761367) (lf 113262583201856) (lf 1368103)) (node (lf 132503030849709) (lf 66528037642313) (lf 132503030849709) (lf 132503030849709)) (node (lf 4362575925) (lf 1056833) (lf 4362575925) (lf 4362575925))) (node (node (lf 12013723795) (lf 114363102478534) (lf 3187075) (lf 12013723795)) (node (lf 12416524455) (lf 66526963769431) (lf 131956831289446) (lf 12416524455)) (node (lf 3691405331) (lf 1859755) (lf 3691405331) (lf 3691405331)) (node (lf 106115288670369) (lf 3359007) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 4764917767) (lf 118211393151111) (lf 3350935) (lf 4764917767)) (node (lf 8117414157133615939724) (lf 132506252353737) (lf 126453501706256) (lf 8117414157133615939724)) (node (lf 15906250925) (lf 761933) (lf 15906250925) (lf 15906250925)) (node (lf 101167352135846) (lf 132506722107568) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13624500363) (lf 1663051) (lf 3539287) (lf 13624500363)) (node (lf 106113677893777) (lf 14228807826) (lf 123155772080156) (lf 106113677893777)) (node (lf 96768768655502) (lf 1859683) (lf 96768768655502) (lf 96768768655502)) (node (lf 172627352502314) (lf 136905574121656) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 927820697673220230) (lf 15906513101) (lf 3244397) (lf 927820697673220230)) (node (lf 56628003266567) (lf 1540279456911376406) (lf 117661569302606) (lf 56628003266567)) (node (lf 106114751783057) (lf 136904835915977) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557073053) (lf 8657969217) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 116560313360530) (lf 113813011087502) (lf 3441021) (lf 116560313360530)) (node (lf 15637881001) (lf 123709622509769) (lf 15637881001) (lf 15637881001)) (node (lf 1482805) (lf 1941613) (lf 1482805) (lf 1482805)) (node (lf 106115489988768) (lf 3490079) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 13355835527) (lf 1035945575462789254) (lf 3547567) (lf 13355835527)) (node (lf 157232310435854) (lf 8855446076609906966728) (lf 1425454) (lf 157232310435854)) (node (lf 1433647) (lf 123709890863261) (lf 1433647) (lf 1433647)) (node (lf 1515577) (lf 203417436569650) (lf 1515577) (lf 1515577))) (node (node (lf 43433863553039) (lf 13893214411) (lf 3539291) (lf 43433863553039)) (node (lf 105563922071696) (lf 7852433429) (lf 105564793733166) (lf 105563922071696)) (node (lf 35737416622097) (lf 1612345848116068390) (lf 35737416622097) (lf 35737416622097)) (node (lf 1548349) (lf 1711438234930479196) (lf 1548349) (lf 1548349))) (node (node (lf 114910844559503) (lf 8707854109071898132620) (lf 3506545) (lf 114910844559503)) (node (lf 100617059360903) (lf 118761685926086) (lf 136353267253326) (lf 100617059360903)) (node (lf 132504104607917) (lf 1080992019110232232) (lf 132504104607917) (lf 132504104607917)) (node (lf 35738222010401) (lf 3350935) (lf 35738222010401) (lf 35738222010401))) (node (node (lf 3691175943) (lf 62127843434513) (lf 3408255) (lf 3691175943)) (node (lf 3154468875) (lf 136904298930377) (lf 3154468875) (lf 3154468875)) (node (lf 12685058227) (lf 16175177933) (lf 12685058227) (lf 12685058227)) (node (lf 1745097) (lf 3309861) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1138823) (lf 56630687948871) (lf 3424567) (lf 1138823)) (node (lf 100065692762246) (lf 123709085573321) (lf 1179664) (lf 100065692762246)) (node (lf 7315234859) (lf 23220420682) (lf 7315234859) (lf 7315234859)) (node (lf 16443220149) (lf 13577380161132188794928) (lf 16443220149) (lf 16443220149))) (node (node (lf 1006739467) (lf 14564270279) (lf 3342667) (lf 1006739467)) (node (lf 1318945) (lf 1728595) (lf 1835104) (lf 1318945)) (node (lf 1360112928808026126) (lf 12987084341976047943712) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 106115288719529) (lf 136905641074869) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 96216999387275) (lf 5436448843) (lf 3514795) (lf 96216999387275)) (node (lf 1482921) (lf 16443449557) (lf 123157516910646) (lf 1482921)) (node (lf 62126769446953) (lf 127008761233574) (lf 62126769446953) (lf 62126769446953)) (node (lf 499765) (lf 1056889) (lf 499765) (lf 499765))) (node (node (lf 7674638256168252833928) (lf 1504246261309030414) (lf 3375481) (lf 7674638256168252833928)) (node (lf 1035927981128999046) (lf 53332287348821) (lf 126458870415456) (lf 1035927981128999046)) (node (lf 8855301943827363070096) (lf 1941707) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 106115557171377) (lf 3383707) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 1105927) (lf 127007486189767) (lf 3391803) (lf 1105927)) (node (lf 10478164998020239958028) (lf 132505178595473) (lf 113259361976336) (lf 10478164998020239958028)) (node (lf 15906218155) (lf 6510321741) (lf 15906218155) (lf 15906218155)) (node (lf 1396146124410372118) (lf 132506990739664) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 10403045515) (lf 15638143177) (lf 3408215) (lf 10403045515)) (node (lf 4362346513) (lf 679955) (lf 105563585773596) (lf 4362346513)) (node (lf 792729753094504590) (lf 123709823778976) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 136902151184553) (lf 13872528070710125199416) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 113811198697611) (lf 14027432139) (lf 3309923) (lf 113811198697611)) (node (lf 30239724216359) (lf 48934106587159) (lf 123158187999296) (lf 30239724216359)) (node (lf 106114751783081) (lf 66528037642281) (lf 106114751783081) (lf 106114751783081)) (node (lf 4362575917) (lf 8658034801) (lf 4362575917) (lf 4362575917))) (node (node (lf 14161207443) (lf 936862535504150670) (lf 3375485) (lf 14161207443)) (node (lf 15637749927) (lf 66526426882121) (lf 136354877866086) (lf 15637749927)) (node (lf 450611) (lf 15235375275) (lf 450611) (lf 450611)) (node (lf 869298094524989600) (lf 3408159) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 9597689991) (lf 127007486173319) (lf 3375425) (lf 9597689991)) (node (lf 8117414155484147122316) (lf 123709085524113) (lf 131951059927056) (lf 8117414155484147122316)) (node (lf 12684992653) (lf 761885) (lf 12684992653) (lf 12684992653)) (node (lf 101167352135830) (lf 1085497268139327664) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1171471) (lf 5302231115) (lf 3359067) (lf 1171471)) (node (lf 123705863938193) (lf 14363025554) (lf 126454307012636) (lf 123705863938193)) (node (lf 96218677297294) (lf 23757373539) (lf 96218677297294) (lf 96218677297294)) (node (lf 21072674866) (lf 136905573990584) (lf 21072674866) (lf 21072674866))) (node (node (lf 927837190347636870) (lf 14027432077) (lf 3375473) (lf 927837190347636870)) (node (lf 100617059377319) (lf 1540278906820018198) (lf 123159127523406) (lf 100617059377319)) (node (lf 132504104607919) (lf 136904835915945) (lf 132504104607919) (lf 132504104607919)) (node (lf 103915929829532) (lf 3162371) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 1237015) (lf 1712209) (lf 3539325) (lf 1237015)) (node (lf 15637749897) (lf 136904298930391) (lf 15637749897) (lf 15637749897)) (node (lf 3825639475) (lf 7584194637) (lf 3825639475) (lf 3825639475)) (node (lf 106115221553312) (lf 3522847) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 11208417415) (lf 5436416071) (lf 3178821) (lf 11208417415)) (node (lf 19193397270) (lf 8855378520966094717072) (lf 1490998) (lf 19193397270)) (node (lf 26941189349391) (lf 121510263619740) (lf 26941189349391) (lf 26941189349391)) (node (lf 66524816023607) (lf 203417436438578) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 3154239499) (lf 13758980235) (lf 3318163) (lf 3154239499)) (node (lf 123156108116112) (lf 14564368595) (lf 123156980039726) (lf 123156108116112)) (node (lf 62126769446959) (lf 128108608413863) (lf 62126769446959) (lf 62126769446959)) (node (lf 4362575925) (lf 1711438234930479164) (lf 4362575925) (lf 4362575925))) (node (node (lf 114910844559501) (lf 1695823) (lf 3539313) (lf 114910844559501)) (node (lf 127005875364007) (lf 118761685926038) (lf 123159664394326) (lf 127005875364007)) (node (lf 106114751733905) (lf 1117020816129196200) (lf 106114751733905) (lf 106114751733905)) (node (lf 11806492703664571351088) (lf 3449251) (lf 11806492703664571351088) (lf 11806492703664571351088))) (node (node (lf 5838659591) (lf 62128917192781) (lf 3441023) (lf 5838659591)) (node (lf 96218878664843) (lf 1008925627905638600) (lf 96218878664843) (lf 96218878664843)) (node (lf 12148170901) (lf 16175177901) (lf 12148170901) (lf 12148170901)) (node (lf 1745101) (lf 3326245) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1204359) (lf 47834057990151) (lf 3473719) (lf 1204359)) (node (lf 117657878806662) (lf 132505178595529) (lf 85771570872336) (lf 117657878806662)) (node (lf 7315365933) (lf 23220338762) (lf 7315365933) (lf 7315365933)) (node (lf 9002857885867424759956) (lf 13577380161131920359472) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 5033287691) (lf 15638012103) (lf 3359055) (lf 5033287691)) (node (lf 2214830097) (lf 696403) (lf 1884262) (lf 2214830097)) (node (lf 97318524510375) (lf 123709622460577) (lf 97318524510375) (lf 97318524510375)) (node (lf 136902151184567) (lf 16443408564) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 113809185431691) (lf 6241755211) (lf 3539297) (lf 113809185431691)) (node (lf 1482925) (lf 14564368533) (lf 131953610063926) (lf 1482925)) (node (lf 62126769446929) (lf 1908841) (lf 62126769446929) (lf 62126769446929)) (node (lf 499757) (lf 1056881) (lf 499757) (lf 499757))) (node (node (lf 1543675923) (lf 1504245711217672206) (lf 3424633) (lf 1543675923)) (node (lf 7046897705) (lf 66526426882133) (lf 131956428636256) (lf 7046897705)) (node (lf 1466419) (lf 1941675) (lf 1466419) (lf 1466419)) (node (lf 106115557171361) (lf 3391773) (lf 106115557171361) (lf 106115557171361)))) (node (node (node (lf 1543626759) (lf 127008023060679) (lf 3506491) (lf 1543626759)) (node (lf 6936696433977169445004) (lf 132506252353741) (lf 117657408552976) (lf 6936696433977169445004)) (node (lf 12685025453) (lf 794717) (lf 12685025453) (lf 12685025453)) (node (lf 101717107859607) (lf 132506990739632) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 11476787339) (lf 14564270217) (lf 3424599) (lf 11476787339)) (node (lf 6509830161) (lf 118211795902611) (lf 113260167282716) (lf 6509830161)) (node (lf 96768768688294) (lf 123709555343520) (lf 96768768688294) (lf 96768768688294)) (node (lf 864792845495992488) (lf 13872528070710125068344) (lf 864792845495992488) (lf 864792845495992488))) (node (node (lf 113811198697607) (lf 14832738507) (lf 3342691) (lf 113811198697607)) (node (lf 56628003282983) (lf 1540279456911474758) (lf 131954281152576) (lf 56628003282983)) (node (lf 97318524493969) (lf 136905372803303) (lf 97318524493969) (lf 97318524493969)) (node (lf 4362575901) (lf 8658034753) (lf 4362575901) (lf 4362575901))) (node (node (lf 14161436819) (lf 114363102478478) (lf 3391869) (lf 14161436819)) (node (lf 12416589993) (lf 123709622509781) (lf 136355548954736) (lf 12416589993)) (node (lf 100617462112403) (lf 1663147) (lf 100617462112403) (lf 100617462112403)) (node (lf 106115490054320) (lf 3440927) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 10134610055) (lf 963883583378350214) (lf 3408193) (lf 10134610055)) (node (lf 8117414157133615890572) (lf 132505178546321) (lf 136349106503696) (lf 8117414157133615890572)) (node (lf 15906349229) (lf 6510321693) (lf 15906349229) (lf 15906349229)) (node (lf 101167352037526) (lf 7852417075) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 3154255887) (lf 5302214667) (lf 3391835) (lf 3154255887)) (node (lf 123708011454621) (lf 1744981) (lf 131951865233436) (lf 123708011454621)) (node (lf 1450033) (lf 1884387) (lf 1450033) (lf 1450033)) (node (lf 21072674858) (lf 136904768684216) (lf 21072674858) (lf 21072674858))) (node (node (lf 97317584773263) (lf 15906611405) (lf 3457393) (lf 97317584773263)) (node (lf 100616656707719) (lf 119311441748119) (lf 126457662455886) (lf 100616656707719)) (node (lf 132503030849681) (lf 136905372803273) (lf 132503030849681) (lf 132503030849681)) (node (lf 1581121) (lf 3187075) (lf 1581121) (lf 1581121))) (node (node (lf 3691175955) (lf 62128917192783) (lf 3359103) (lf 3691175955)) (node (lf 1400875) (lf 136903762043081) (lf 1400875) (lf 1400875)) (node (lf 4094107701) (lf 7584194605) (lf 4094107701) (lf 4094107701)) (node (lf 178126521466952) (lf 3178789) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 13355901063) (lf 5973286983) (lf 3293509) (lf 13355901063)) (node (lf 19193397262) (lf 8855446076609906966672) (lf 1572928) (lf 19193397262)) (node (lf 25841409253391) (lf 1843297) (lf 25841409253391) (lf 25841409253391)) (node (lf 66524816023605) (lf 2007157) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 5301723147) (lf 13893197963) (lf 3375457) (lf 5301723147)) (node (lf 123158188531856) (lf 14832804051) (lf 131953073193006) (lf 123158188531856)) (node (lf 62125695688721) (lf 127558852821190) (lf 62125695688721) (lf 62125695688721)) (node (lf 4362575917) (lf 1711438234930348092) (lf 4362575917) (lf 4362575917))) (node (node (lf 114910844690577) (lf 44535523139599) (lf 3391859) (lf 114910844690577)) (node (lf 127005875298439) (lf 118761685827734) (lf 126458199326806) (lf 127005875298439)) (node (lf 132504104607913) (lf 1117024664621220008) (lf 132504104607913) (lf 132504104607913)) (node (lf 11806492703664571351072) (lf 3482023) (lf 11806492703664571351072) (lf 11806492703664571351072))) (node (node (lf 5838921751) (lf 62128917192721) (lf 3473791) (lf 5838921751)) (node (lf 11745468587) (lf 1117012018962530504) (lf 11745468587) (lf 11745468587)) (node (lf 16443154611) (lf 131957301805228) (lf 16443154611) (lf 16443154611)) (node (lf 14228750536) (lf 3457327) (lf 14228750536) (lf 14228750536))))) (node (node (node (node (lf 1204363) (lf 12027736546106405347334) (lf 3522871) (lf 1204363)) (node (lf 10403070090) (lf 132506252353743) (lf 95667175669776) (lf 10403070090)) (node (lf 11879686315) (lf 1810525) (lf 11879686315) (lf 11879686315)) (node (lf 1396146674501828630) (lf 132507057856689) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 5033517067) (lf 14564335817) (lf 3457359) (lf 5033517067)) (node (lf 4362346525) (lf 712787) (lf 1966192) (lf 4362346525)) (node (lf 97318524510351) (lf 123709823844560) (lf 97318524510351) (lf 97318524510351)) (node (lf 136901614297257) (lf 2039929) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 113809185431687) (lf 5436448781) (lf 3162467) (lf 113809185431687)) (node (lf 12081004712) (lf 16443482325) (lf 136351656640566) (lf 12081004712)) (node (lf 106114751783085) (lf 66528037642343) (lf 106114751783085) (lf 106114751783085)) (node (lf 499741) (lf 1056865) (lf 499741) (lf 499741))) (node (node (lf 10403094675) (lf 113813078204559) (lf 3449251) (lf 10403094675)) (node (lf 11879653543) (lf 53332287348809) (lf 136354475212896) (lf 11879653543)) (node (lf 3691421747) (lf 1859787) (lf 3691421747) (lf 3691421747)) (node (lf 106115557105825) (lf 3490077) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 4764852231) (lf 127008023109831) (lf 3522875) (lf 4764852231)) (node (lf 8117414157133615939732) (lf 123709085556881) (lf 123154966773776) (lf 8117414157133615939732)) (node (lf 11879686285) (lf 761941) (lf 11879686285) (lf 11879686285)) (node (lf 100617327796375) (lf 132506990543024) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13624270987) (lf 15638012041) (lf 3490135) (lf 13624270987)) (node (lf 6510092321) (lf 117661972979858) (lf 117658213859356) (lf 6510092321)) (node (lf 96768768688270) (lf 1013430876934635680) (lf 96768768688270) (lf 96768768688270)) (node (lf 1116994424628740264) (lf 136905574121688) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 783705509597364358) (lf 14832771277) (lf 3457383) (lf 783705509597364358)) (node (lf 56628540203047) (lf 1540279456911474710) (lf 136352327729216) (lf 56628540203047)) (node (lf 132503030849705) (lf 132506789404873) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115557138589) (lf 8657969249) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1220629) (lf 114363102445710) (lf 3416479) (lf 1220629)) (node (lf 15637815465) (lf 136903762043093) (lf 15637815465) (lf 15637815465)) (node (lf 12081062034) (lf 129757540335786) (lf 12081062034) (lf 12081062034)) (node (lf 106115490054304) (lf 3473695) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 11208351879) (lf 1035941177416278150) (lf 3522881) (lf 11208351879)) (node (lf 2214780943) (lf 132506252353681) (lf 1277980) (lf 2214780943)) (node (lf 15906218125) (lf 123709890928797) (lf 15906218125) (lf 15906218125)) (node (lf 100617260679318) (lf 203417436569682) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 5301739535) (lf 1486230763086635018) (lf 3490139) (lf 5301739535)) (node (lf 123708011454609) (lf 6241853525) (lf 136349911810076) (lf 123708011454609)) (node (lf 62125695688745) (lf 1892455) (lf 62125695688745) (lf 62125695688745)) (node (lf 21072592938) (lf 8657805373) (lf 21072592938) (lf 21072592938))) (node (node (lf 114909770817679) (lf 14832738445) (lf 3482023) (lf 114909770817679)) (node (lf 127005875314855) (lf 119311441649815) (lf 131955220676686) (lf 127005875314855)) (node (lf 106114751766673) (lf 136905372803241) (lf 106114751766673) (lf 106114751766673)) (node (lf 35738222010417) (lf 3326211) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 5838659603) (lf 53331750412305) (lf 3383707) (lf 5838659603)) (node (lf 3154485291) (lf 136904298930389) (lf 3154485291) (lf 3154485291)) (node (lf 12416622771) (lf 1639371844329504812) (lf 12416622771) (lf 12416622771)) (node (lf 1679561) (lf 3227941) (lf 1679561) (lf 1679561)))) (node (node (node (lf 13356032135) (lf 5973352521) (lf 3342661) (lf 13356032135)) (node (lf 157232310435854) (lf 8855446076609906933904) (lf 1687630) (lf 157232310435854)) (node (lf 1360113478899417102) (lf 12987084341976316444704) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 106115288719541) (lf 991349) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 3154239495) (lf 113263389532298) (lf 3408225) (lf 3154239495)) (node (lf 160532187676712) (lf 16443416787) (lf 105565330604086) (lf 160532187676712)) (node (lf 35737416605713) (lf 127558852821158) (lf 35737416605713) (lf 35737416605713)) (node (lf 4362575901) (lf 1711438234393477180) (lf 4362575901) (lf 4362575901))) (node (node (lf 7674566190327676371080) (lf 43435743043599) (lf 3424627) (lf 7674566190327676371080)) (node (lf 819750800968704134) (lf 118211594469526) (lf 131955757547606) (lf 819750800968704134)) (node (lf 132504104607889) (lf 1941731) (lf 132504104607889) (lf 132504104607889)) (node (lf 11806492703664571285536) (lf 3514795) (lf 11806492703664571285536) (lf 11806492703664571285536))) (node (node (lf 118209782145171) (lf 123709085573325) (lf 3506559) (lf 118209782145171)) (node (lf 11745452171) (lf 190221686292554) (lf 11745452171) (lf 11745452171)) (node (lf 12685090997) (lf 1974385) (lf 12685090997) (lf 12685090997)) (node (lf 1630279) (lf 3506479) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ee247813d0975 0x12e609e81450971 0x12e4243813b0911 0x12e611381fc890f) (w 0x104c1f4c47707d1 0x138c1a384e689df 0x13ce23b841289e3 0x119220bc3e1082d)) (q (w 0xd1c1d4446588ce 0x13de1f4843c89eb 0xf8e1f184750781 0x10f427cc47708e9) (w 0xc8c27ec3c109f7 0x102623b84088647 0x13a6274827d0921 0x118a27fc3dd089d))) (q (q (w 0x14061e084f989f2 0x3ac1ae450389ea 0x141e00a826e8a0b 0x9bc25cc24b0971) (w 0x142e1f083f28a13 0xf04240850d813a 0x144609d81e08a1f 0x1202289c47f0781)) (q (w 0xfce1f983c107c2 0x14561fe845707dd 0x9c228bc0730325 0xcec1ad45098a12) (w 0x7040ed4519844a 0x88411382dc83b7 0x145628a809c8a37 0x12e228ec4090825)))) (q (q (q (w 0x11bc21f44b98576 0xa1c196443f88da 0x148622184408a3f 0x7ca213c457084d) (w 0xa44196452382ba 0x10a622184288a4b 0xc821edc3db0805 0x26604c840389ee)) (q (w 0x77c236846f0829 0x10ce23b8432882b 0x102a27bc3df0819 0x149e1f5840b88de) (w 0x11aa27bc4f7086d 0x4340e944338866 0x107a294c1ef03e6 0x14ae1fd81f507b2))) (q (q (w 0xf02296c20f04d1 0x36c096447b88f6 0x14c61ee83fc8a5f 0x10b2299c27f03f9) (w 0xf6c1f6442d88ce 0xe141f0845a87b7 0xff422b847c88b7 0x100222bc1210782)) (q (w 0x51c0f8453587c2 0x14e606d81968a6f 0xfc229dc46f08d9 0x66c273453d87be) (w 0x31a29fc4c30996 0x51c06345418296 0x4841ef83fe8a87 0x106c0fa43df87e2))))) (q (q (q (q (w 0x2fc1ec83fa87e3 0xfee0a5854287b3 0x10922a1c15303d9 0x11bc21a442588ee) (w 0x1516107826e88ef 0x151e131842707dd 0x15261e383c309cd 0x129a2a5c15903e1)) (q (w 0x3ac28c454d878a 0x9a4017804e8a33 0x9340fe454f84de 0x27a2a8c32b04d2) (w 0xff61fe83dd07de 0x15422a9c1790321 0x154c1fd455584fe 0x36c1a0455381b6))) (q (q (w 0x156606d81328aaf 0xf040ef84f308e9 0xe3c085812c88eb 0xce2279c2870292) (w 0xff4090455b868e 0xab615682da87fb 0xe3c1c6822906b5 0x157e0be816e8abb)) (q (w 0x1586069814b0261 0x27a23fc44308fd 0x8ac1c8456387e6 0x92c1504565844e) (w 0xa861378271044e 0x12c222ac3dd08a9 0x9441be45678626 0x15a6109826e86fb)))) (q (q (q (w 0x6be06080c5035d 0x74a22fc46708bd 0x41c063446782fe 0x15ae23483d2820f) (w 0x15b605f800107ea 0x222ec46f08b9 0x8621e9c3d507a6 0x7413743d58442)) (q (w 0x15c61cf839a8adf 0xf5613883d504d9 0x7b22b9c19b0951 0x30c2bac15d03a6) (w 0xa140fe45778182 0xf861f0840e8af3 0x11aa207c39f0779 0xf74202457b8812))) (q (q (w 0x101607380e087bb 0x15f6084810d025d 0x113a2bfc0e7025d 0x5ac0d943dd87ba) (w 0x16060d181ec889f 0xe2a0d8c3e10361 0xa1c1934583869e 0x8b611680628b0b)) (q (w 0x12f625e81390925 0x12f22c3c1190276 0x88c10b44bd890e 0x64a2c4c2df05b6) (w 0x83c138458b82de 0x163e16081fc8b1b 0xd6a25cc4b905b9 0x16461c5838f01de)))))) (q (q (q (q (q (w 0x7f22c9c2c303f9 0xb7a2cac2ed05e2 0xbe40fe45978422 0x16662ca82dc85f3) (w 0xe922cdc2bd03f9 0x16761d783b50302 0x62619c83dd0311 0xebc1d980f106b1)) (q (w 0x167e07f813287bb 0x9a2299c2830a65 0x116c20045a1850e 0x7cc0bf81f08803) (w 0x42b5841a88b7 0x5a42b6441b83ea 0xaf4194416782ce 0xa440fe416985b6))) (q (q (w 0xcb412783288523 0x7dc0fd82fd0ad7 0xa4e14981fc8b47 0x7ba295c52b017d) (w 0xca22d2c1f3021a 0x8522d3c32b044e 0x110c22c42158446 0xebc07883b288b3)) (q (w 0x1fc04080088b53 0x16b60cf83fa8b57 0x2722d7c46f07d5 0x16ce0d985b18a4e) (w 0x16d605b828f0655 0xe7c1e084f90759 0x13e627e831e875b 0x106a27ec47708f1)))) (q (q (q (w 0xb6a2dbc233046a 0x7340ee45b985e6 0xa6a2dec3c90b77 0x7e419383290166) (w 0x16bc21a45bf83f6 0x16be181809b086b 0xa4217cc2f705f1 0x3ec0634291851a)) (q (w 0x120c05284968b83 0x18400980208b87 0x83c16f401380c6 0x18e2bf813280c3) (w 0x15fe13780170a9d 0x8dc1eb84110845 0x116422042378002 0x11061ed81868847))) (q (q (w 0x64a22cc1ab018d 0x11fc21745c5810a 0xb46168847f8782 0x13e22e3c4790781) (w 0xc3427c45c9862a 0x11b423784788b97 0xee61dc846d8782 0x31a20fc41f03e9)) (q (w 0x110c21744798346 0x17361f08480885f 0x220dbc3c1036e 0x106420345cf847a) (w 0xf040c38481080f 0xb6400e82da8833 0x9b400c82688ba3 0x17560e381b28ba7))))) (q (q (q (q (w 0x62a138c01d04e1 0x85c16c45d7880e 0x174c10c45d98ba2 0xbcc1ee45d384d2) (w 0x177617983268bb7 0x6440c9801b01c1 0x178603e809a8bbf 0xd0a2f1c0d7067d)) (q (w 0x14141a145e58426 0xd341d74505867a 0x17a600b826e8bcf 0x7f429982390ba5) (w 0x17ae07583588ba7 0x17620fac41d03e9 0x110c21b441d85e6 0x6cc2e683c0886f))) (q (q (w 0x17b60ac80c68b9b 0x13ee1e084fb0641 0x13f61e084fd0601 0x17be19582c10659) (w 0xb622f8c0690011 0xd341c545f3841e 0x17de01b809c8beb 0x151e01b85470139)) (q (w 0x12f22fcc1a50765 0xf2c27a44bd83aa 0x78e0f1855289eb 0x15522a9c3170b7d) (w 0xf5c000455583ee 0xf5e1fa80be8003 0x2fa1fac3f7017d 0x12041e040bf87f2)))) (q (q (q (w 0xf0623e83c087ef 0xf9a1f2c46f07c9 0x11a422343e78886 0x1086234842087f3) (w 0xfd2221c4610891 0x10ec0fa43f588c2 0x6208800083eb 0x172a0edc3c903b5)) (q (w 0x4340634411878e 0x111e12a838e8877 0x2224c3e30825 0x11a603d846180ee) (w 0x7c20e5c1cb07b1 0x1ac15743d983a2 0xa3c059832a855f 0x11240f0446f8632))) (q (q (w 0x11f61a980c683c3 0x26a240c0e70321 0xc022dfc5130a7a 0x6640f744338866) (w 0x11660d484588bf7 0x10ce0e384330779 0xef42ea83950601 0x17fe1bd838e8bfb)) (q (w 0x31a1cac3950779 0x7c40cf80ed02ae 0x10541de460183de 0x7361cf8313039a) (w 0x145a20ac07305b9 0x8042db451782ca 0xe741cb4201840a 0xc4c21942058662))))))) (q (q (q (q (q (q (w 0x180e0e780c68867 0xdce1ba83730a55 0x7cc0f7810d02c1 0x181615182da8a57) (w 0xc022fec3130bf9 0x19c03846078626 0x7fc16f40678122 0xb6403582b080e3)) (q (w 0x11441bb409185ba 0x182e0af81f08c13 0x18361a18225067d 0x26a307c50b0135) (w 0xa4419544038806 0x184e0e084748c23 0xca230ac2030599 0x24230bc61105da))) (q (q (w 0x24230cc1f90442 0x181230dc1f9041a 0xa8c1cd460580e6 0xccc1cb461d82ca) (w 0x18860af81f28c3f 0xefa311c1a503d9 0x7c06f443f887e 0x5ba06fc33f067a)) (q (w 0x18960cb819502ee 0xbbe17a82ef03f9 0x179c313c2c70b39 0xd542ce4629869a) (w 0xde41c5462b83f2 0x18be0e081dc8c5b 0x16720efc1c103bd 0xe5a318c1f90452)))) (q (q (q (w 0xe921cbc47b08be 0x9342ee46338306 0x30c1d2424b8496 0xa9c30a463586b2) (w 0x18b6148862c8c2b 0x17f223fc47f0c29 0xde40fe45fd838e 0x18de1d183b28c2b)) (q (w 0x141e108850705b9 0x38231cc2bf03f9 0x81a31dc357069a 0x4616782cd0022) (w 0x8260fc82090121 0x7ba31ec02d04d9 0x9342c7463f834a 0x190e11c82688c83))) (q (q (w 0xe422bcc2810af1 0x4540f8464581da 0x1926126859a8c8f 0xd022f2c0dd0bc9) (w 0x17ca325c0dd0426 0x193610782dd00d6 0x193e19e822b0a09 0xb3a211c4230709)) (q (w 0xa9c16642cf854e 0x194e0b281908ca3 0xbe232ac3e10369 0x6ac1da465784fe) (w 0x10fe21f831e8cb3 0xec432dc2c30749 0x197e10882dc8cbb 0xd2e1a4834b06e5))))) (q (q (q (q (w 0xdce18c831703f9 0x7440634661864e 0x5240974663839e 0x12c02680088ccb) (w 0xbdc31682f88ccf 0x19ae1b2838e8cd3 0xcaa157c2bb055d 0x55c1ec466d8512)) (q (w 0x19be0e781ee87b3 0x9b2075c0eb01c5 0x3240904671809e 0x189e31383ae8ce7) (w 0xf762ce863507b9 0x19ca2cec28504d1 0x100409046358a6a 0x42e08580c68803))) (q (q (w 0x65225cc4b904dd 0xaec16e467381b6 0xd0a33ac2110b2e 0x3a42c54677841e) (w 0x3a631280e10186 0x33606880cd0ad9 0x182068c17d0761 0x186107858d0972)) (q (w 0x12e6115822505b9 0x16a40bf81e50359 0x5c31241ad8766 0x641a1456d81d2) (w 0x159430a4019802e 0x89611282188b17 0xe2a2d4c2230431 0xd4245461586aa)))) (q (q (q (w 0x80c13146798082 0x19f602085628cf7 0xc7a33fc0cf08ad 0x9f42414681862a) (w 0x7040d883f68d07 0x1a161cf84328363 0x4ca219c2a70865 0x9f426b468781fa)) (q (w 0xdec2ae468984ee 0x1a360cf80c68d17 0x31a347c2910721 0x94c04a46918d0e) (w 0x65a129c3190656 0x364099419781b2 0x1a360d1868c8d27 0x1a56194856b0635))) (q (q (w 0xa6a076c0ed020d 0x1a56196869503f2 0x1a5e0fb81f90635 0x169a2b3c30d0acd) (w 0x6ac0f946998d2e 0xc1c17083288d37 0x1a7e14782928d3b 0x1a8600a801b0261)) (q (w 0x17aa351c33506dd 0x1a961d883b30456 0xb0c0fc85eb0769 0xa7a2f5c6a5074a) (w 0xc8214ec29d03ee 0xd341c6429f84ea 0x1aa614883268d4f 0x1aae143828b0175)))))) (q (q (q (q (q (w 0xafc29946ad871e 0x10ae29d842a8d5f 0xac40488005042d 0x1ace0d283b48d63) (w 0x1ad625482e90945 0x5ba35bc1a303e5 0x4ba35cc17d00da 0x1aee11483590712)) (q (w 0x64235ec6b50941 0x1ae40c946bf82fa 0xb6016812c8d83 0x644361c06902dd) (w 0x36c2ae46c5832a 0x3040848115025a 0xb601681308d8f 0x1b2614382970cf1))) (q (q (w 0xed41d882c30b15 0x89435d826e8b17 0x1aee1d181fc844b 0x612365c5950659) (w 0xef40378165073a 0x102c29d80890366 0xaba037c1c707ca 0xf240ef418585aa)) (q (w 0xa16142861483bf 0x1992157c3c3081d 0x2040cb42d581fa 0xf961138618832f) (w 0x155214fc3cf053d 0x304345440f83f6 0x140e1e585028aab 0x7321d6c3c30759)))) (q (q (q (w 0xbd410441cd8786 0x18561e486128413 0x8920d8c3c90361 0x364312422580c6) (w 0x1a2e0cf81ec8c33 0x1aa2366c2f90bf1 0x17fc06346cf8d2e 0x1b4e1b6812e8da3)) (q (w 0x1a3236ac1790325 0x1a360f981f103a2 0x1b140b7800501c1 0xb7236cc1790daf) (w 0x34c2ae46db842e 0x540ca46dd81b6 0x1b8602b80ba8dbf 0x654371c0db0d49))) (q (q (w 0xcfc306835c8dcb 0xd140ff8556867f 0xcac2c7832c8aaf 0x60c1d8458f8b46) (w 0x123c13c84d28b47 0x1b9e02580088c1b 0x1ba61d8817d0325 0xdf2375c1c7055d)) (q (w 0x3f409641118222 0x86117802086fb 0xe92117c15d0b01 0xc4c25b4581857e) (w 0x1bbe00f826e8ddb 0x212378c01d0329 0xb5c04246f385e6 0x1a435080088deb))))) (q (q (q (q (w 0x1b7e00b86de8def 0x64237cc07f0325 0x11b415746fb81b6 0x197435946fd8786) (w 0xed2380c3570dff 0x6ac1a983b10cb6 0x193632680088e07 0x1302382c0370a1d)) (q (w 0x642383c4d5019e 0xd3406f470982da 0x166e2cd85d081bf 0x622385c07d0941) (w 0x1c2c24d40cf819e 0x1c2e01a84828313 0xf0236cc6d90bbd 0x6940c8470d878a))) (q (q (w 0x161c24384cc8e1f 0x161e0cd81e0890f 0xeaa388c0350139 0x7240e547138a02) (w 0x11e02385688393 0x13e20e5c55704c5 0xd341d845578d7a 0xfd61fa86088ad3)) (q (w 0xfda304c0730ac5 0xa2419646558caa 0x1c5e18385848e2b 0x62e03980c90315) (w 0x13ea38cc0b503dd 0xf1426d827d062a 0xf4e03c83d28e37 0x194006821f0835)))) (q (q (q (w 0xef412380230572 0x27404d831f0642 0x1484235808b0112 0x103420483e70a7a) (w 0xf1c0e383150366 0xf1c1868402801b 0x5e40bb85428047 0x22600b80ea80cb)) (q (w 0xca2045c3550d1d 0x252075c61105ee 0x9540fe4095858a 0xf4a10fc38f0aca) (w 0x6a40f7407580ea 0xcb2123c663018e 0xc6429982b985f2 0xc6417c42c5862e))) (q (q (w 0xe621e9c32b065a 0x112c05f83330742 0xe6605b866c817f 0xe4210fc2c1043d) (w 0x170409743a1850e 0x100e039809a87cf 0x19cc0c8802d0ded 0x5f42f5440981b6)) (q (w 0x3c42f1440d8d4a 0x106e14a858281e3 0xa561a782950721 0xd3e0bc817f0321) (w 0x1b12225c0410139 0x162c1c6452181a6 0xd340a985de8b07 0x4c424c458b834a)))))))) (q (q (q (q (q (q (q (w 0x1f422085e08b83 0x45408686a68883 0x184602681328bc7 0x1a2424582750925) (w 0xb0411582fa8d13 0x126a17dc3b30762 0x15cc24e46f78ae6 0x53406981308ae7)) (q (w 0x1c7609d8474829b 0xb2e21b82cb0601 0x16fa11bc245046d 0xb2e27c85130596) (w 0x9d613a8423053d 0xfdc03986350329 0x14ec2fe429f8ac6 0x18d606b86c48847))) (q (q (w 0x195429e811b0139 0x46e0e085130c2a 0xc0a32ac34d0769 0x171c27d84770486) (w 0x1404342438616 0x1aec1d940878006 0x1c7e1a583848d77 0x1c7208dc3c90235)) (q (w 0x5ac2e6471d87a2 0x11ce23983bc8e43 0xc02391c1150719 0x2b42424725854e) (w 0x3140b047278152 0x4f424541618186 0x2a404d448b89ae 0x102c23b842289af)))) (q (q (q (w 0x294211c09d07d6 0x2bc24e40a5806a 0x1cae225849e8e53 0x1caa054c0a9092d) (w 0x9dc241472b8a16 0x125a13bc321093e 0xc5425b472d862a 0x1cc618a84b48e5f)) (q (w 0x272399c30d04ed 0x2c434d470b8e16 0x2c40f9469b82b6 0x155e2b385568e6b) (w 0x148a39bc0ad0905 0xd3c36245238346 0x64c06e80848e73 0x7aa39dc5df0322))) (q (q (w 0x18820f5c0b102ae 0x2c4305473d8162 0xb7c00f85888e7f 0x56c05d4741832a) (w 0x30c0e981ef03da 0x7440f547438182 0x56439181ec83d7 0x56c39a87428e8b)) (q (w 0x180e30181ee8e6b 0xf623a1c1eb0162 0x73c34543d98162 0x116022858c8e8f) (w 0x1d260d286e90dfd 0x1374281c39f0a05 0x137627086bd09be 0x1d2e1cf84f50965))))) (q (q (q (q (w 0x83c327861b0a09 0x15b437780e88a0b 0x30c31a40e98c4a 0x124c1cf84f48adb) (w 0x15b2274c49509d2 0x30c38044f58346 0x83c16e46358346 0x177c07381ec8c9f)) (q (w 0x83c28446ef8322 0x7416b82148e03 0x1c7e38f8382842b 0x12da3a6c34d0d65) (w 0x1c42052c495014a 0x2b6289853d015a 0x1d3e0b081830c45 0x1b12056c0ad0905))) (q (q (w 0x7c07045eb8bd6 0x3428b84d68ea3 0x180a006c0a9092e 0x3405881eb0e6a) (w 0x2b418e85130a7a 0x135e36b85de801b 0x67c06383d90159 0x1bf2056c00d0346)) (q (w 0x2b424b8315038e 0x3600681a50952 0xc8c274827d0e61 0x2b61f1846309f2) (w 0x123426f871b095d 0xe9c18e80ad05d2 0xba60608574815b 0x10f4393872d04ed)))) (q (q (q (w 0x39c362427787c6 0x56439181f0862b 0x137e1a280c7074f 0x82274c1d10a95) (w 0x464243402181e6 0x121e0d086e881e7 0x14422a5c0c30e05 0xd5c2c543d187a2)) (q (w 0x15d60bf86d48a23 0x1bfa045c1f90115 0xf1c27c458b834a 0x1b561e1871e89f3) (w 0x9d2113c2270c61 0xf342c34275879e 0xc560b08314879b 0x128a2c3c15b0d6d))) (q (q (w 0x142c3854631801a 0x2dc05186b787ee 0xc5429546d78c62 0x1a741d6431583e6) (w 0x15b4295469d8dfa 0xe7c21984968dd3 0x1bfe15384fc8867 0x67c2f646ed8dda)) (q (w 0x1c0e29181ef03e2 0xcb41c9822b0b1d 0xc5c04a83288727 0x139c2b386fc812b) (w 0xcb413986d48e17 0x1a7417082e50386 0x66434e46d5875a 0x128238dc1f30d3b)))))) (q (q (q (q (q (w 0x66409a84a70daa 0xf8c22981ef03e2 0x46418a46d58952 0x1b540dc869d0dae) (w 0xc5636b86310952 0x31c0b8834b094d 0xb8417e83a9056a 0xeec18383290b4e)) (q (w 0x11ac231839f0dfa 0x1c6c08681b907c6 0x161c31886010372 0xad625486d7062a) (w 0x198c17ec5c30d6d 0xad40af86d70a46 0xc5636b82b50e06 0x4541c9829705f9))) (q (q (w 0x116c0f9847909d2 0x342518703062a 0x12c215ac2b50dae 0x11f42f542fd8bfa) (w 0x11dc17e81cf0b16 0xf8c2e3846b0816 0x6940f9810d001a 0xc5636b82b50c7e)) (q (w 0x3be06180ef0b15 0x17a1c9c74303a5 0x16d412b840f00a6 0x1cec00386cd0d3e) (w 0xecc17b83b10042 0xec406e833b034a 0x5e40c1834f0bbe 0x46418a852b0726)))) (q (q (q (w 0x7cc077863f021a 0x8615a86d7034a 0x5e40c185110761 0xd3426b4053834a) (w 0x3bc01080530b16 0xad40d2863f03e6 0x19ea010c6d70232 0x8b4009405f84f2)) (q (w 0x148424c422d865a 0x95e0d180210186 0x172a15ac0db067d 0x138a18ac6bd0146) (w 0xc541c9c4e50a06 0x1ad419143158d7a 0x1384276849504fa 0x7b40a8831509ce))) (q (q (w 0x6641d6427d8146 0x8424c827d0d7a 0x9f420884e684fb 0x21213ec0a30d7a) (w 0x31c33986df0e12 0x1564096814703d2 0xc5606d833f06d2 0x95c010849904fa)) (q (w 0xcfe1cf83aa84fb 0x118c25384a5068e 0x4d40f6819907c6 0x129c28184a488fb) (w 0x1446375849689db 0x9cc193858b860e 0xf8c229846b070a 0x129425382e1068e))))) (q (q (q (q (w 0x2d4254847d09da 0xc5424c427d84fa 0x9f612b802104fa 0x118c3a585c90945) (w 0x28c35e84a707c6 0x1bb427043158cc6 0xc5618a866308fb 0xc54270c0db0e71)) (q (w 0x79412b80210932 0x10cc250425784fa 0x95c05a827d8952 0x6641d684a884af) (w 0x95c35e84990a86 0x1cbc21f43158042 0xe7c1dd443389ce 0x13b61f1846b087f))) (q (q (w 0x15741b8843306e2 0x1af40f381b90146 0x95c18a81e50aee 0x74429080c68867) (w 0x12642708433039e 0xc5618a81e50042 0x31c1be837b0db9 0x12640a9822f0d16)) (q (w 0x12a2117c2570042 0x15dc2ae837109da 0x8bc0dc81e509c2 0xc5405a849902a6) (w 0x2b20f2c02104ae 0x54423e83930e4e 0x67c0f740ad8d7a 0x52c06381e3045f)))) (q (q (q (w 0x2b60568257828e 0x1af41c980a90aad 0x42429784dd0dda 0x2b422d81f103a6) (w 0x2b42d68602815b 0x2b434681470296 0x2b60f280210932 0x16b40f7866304f9)) (q (w 0x79401084990296 0xc1c236851084fb 0x12a41d682e10652 0x116c056847903a2) (w 0x9f40f9819903e2 0x116c06340ad83ca 0x9f6291849902a6 0x5640f886c70931))) (q (q (w 0x840f280ad04fa 0x31c0e885368043 0xc5c1f281fc815b 0x7962b5832d0652) (w 0x1c4a18ac6090325 0x1394273839f09e2 0xe4e0ff841486fb 0xf9636280e709ad)) (q (w 0x63c03680710671 0x5e4362816f0192 0x1a8c093826c80db 0x11ac2b3851080e3) (w 0x5841f2412787c6 0x30c06081d28673 0xce40f6806d0bbe 0xc4c03780c68673))))))) (q (q (q (q (q (q (w 0x28c0f381470296 0x1b4201819280df 0xce424b806f03da 0x1c3427f80a3068e) (w 0x12942e383f70a16 0x1b60108127016e 0x8ec17e85950d29 0xdbc2e7800904ee)) (q (w 0x11ac23b843f06e2 0xfdc1f185c707c2 0x177c0cb8151024a 0x39c0e981790df2) (w 0x7cc0dc8739021a 0x1be19a802103de 0x71c25a83130df9 0x1bc0368127896a))) (q (q (w 0xd1c388849080db 0xdf405b839f0756 0xfdc28580a3001a 0x12ca037c3e308c6) (w 0xa8c0ff855b0d0a 0x3240c682db05ba 0x1bc24c80fd025a 0xeb427f82e1018e)) (q (w 0x67c0cc80210e1a 0x49c03681e90346 0xdf42c5832880df 0x6641d682e1001a) (w 0x1b403783e308d6 0x9942ad84d4824f 0xb7411881ff04ce 0xcc064818d06de)))) (q (q (q (w 0x7c4097812d022a 0x49c24c814701fa 0xcd4386842709fe 0x1bc06383ad05c2) (w 0x6640d1819f0042 0x1482036c4a700da 0x51c0f6406f8186 0x1a0c1c2412783a2)) (q (w 0x31c0e781ed026a 0x3424c806f024e 0x129422a84a3068e 0x51e05a80b10e1a) (w 0xd1c2318199067d 0x51e25283e3028e 0x7440e7854107c9 0x1b40a381ef03e6))) (q (q (w 0x340568498832f 0xdf417081e4815b 0x1b40a380ad075a 0x68c0cf81990042) (w 0x94a036c4a7032e 0x19e2ca831900ce 0x1c2a036c06d0951 0xb72056c4b1038e)) (q (w 0x9a401983250c12 0x83c28283670b1a 0x19e428741478146 0x2dc0a38499032f) (w 0x28c0368021015a 0xfda0a3c499001a 0x182433941e58e56 0x1564096803303d2))))) (q (q (q (q (w 0x51c06d82b506d2 0x51e03684f50146 0x1162e780450b55 0x48402085fd0959) (w 0x14d41f0846b08ee 0x1141fb83e30b8e 0x3740bc85750df2 0x126439c81d30192)) (q (w 0x7cc09a810d0dd2 0x51c036802103de 0x1a7c2ca8168808b 0xc1c37e4169851e) (w 0x6342cc423b8652 0x94e1078341081e 0xd7412985c303c9 0x8ea0f2c0ad0d32))) (q (q (w 0x5a40c6834105ae 0x7c40dc8113045a 0x68c0cf80c702ae 0x2b40f2869906ba) (w 0x1140d18499001a 0x1160a3806d0042 0x7c4096810908cd 0x11406d825703e6)) (q (w 0x128a022c06d028e 0x340228113816a 0x186c0fe41478932 0x43c04a80670ad6) (w 0x128c06381d103e2 0x3427a86e9033e 0x1b402281470932 0x8bc06340678042)))) (q (q (q (w 0x51c27a80958cc6 0x11403383d900da 0x68c0a5840880cf 0x9d421281ca821f) (w 0x1ccc344849f087a 0x123c38284d2828f 0x24c18384a7028e 0x5ec025802b0052)) (q (w 0x19cc0c886c50b56 0x79c0a880a3016a 0xcc09a825703d2 0x1141b48559025a) (w 0x8406d810f056a 0xae254806700da 0x1cc0c9861d0e81 0x171c22e86790ac6))) (q (q (w 0x1cc33e4045873e 0x2c4388848e80cf 0x28c1fb80ad0a16 0x1aac0b680e880db) (w 0x15dc2ef804509ae 0x144c29e809b00e6 0x31a022c4990146 0x67c0d181e90aaa)) (q (w 0x1b405b80b5008a 0x126400680210056 0x1b60cf866e808b 0x7ba049c4e90129) (w 0xe9c063819f0db2 0xac291869906b6 0x51e24c80450c62 0xac27485230129)))))) (q (q (q (q (q (w 0x1162548045028e 0xcc36485450cf1 0x126400680ac812b 0xb7c19d8744815b) (w 0xe6c0bc82a303a6 0x65409a816503da 0x171c22e829f0326 0x143a0a3c56300e6)) (q (w 0x5a605b80950146 0x2b20c6c3130dd5 0xac022802102d2 0x126400681130932) (w 0x67c26f83aa815b 0x118c1cf81470332 0x13d404a85c307c6 0xe3c08b8466812b))) (q (q (w 0xa5414b81f30026 0x254009c60b02be 0x11405684f50946 0x24c006802b0042) (w 0xac02280ad09ea 0x139c00980a4812b 0x254049802b001a 0x11427a80ad0932)) (q (w 0x68c17440138056 0xcc18a40458186 0x31c0978065033e 0x1142ae855506ca) (w 0x28c015801302a6 0x2560d1806e8127 0x24c1bd8747018d 0x4c0a980950aba)))) (q (q (q (w 0x191c13e40938056 0x46404a855d0126 0x24e015801302a6 0xda433b801900a1) (w 0x4241c781f100ae 0x10240cf80c70216 0x4b4098802d021e 0x4c0a9809301b6)) (q (w 0x177a009c0210056 0xfec1f340198902 0x1a8c088826c8043 0x3fc11e804b025e) (w 0x7e415d86da8057 0xc431e40938562 0x24e04985888063 0x125a047c0bd011d))) (q (q (w 0xac42cb40a5837e 0x9ba056c0050cea 0x198405c40bd805e 0x43e113829a8217) (w 0x126a078c0f10ad9 0xc408041118336 0x314126825506de 0xc616383a503fa)) (q (w 0x176a062c6330359 0xbcc15e82c70be6 0x44e11082d88203 0x12fa08bc5590931) (w 0xf240ee41478ae6 0x6b639b84a282d3 0x12620dfc7290945 0x93c22341498292))))) (q (q (q (q (w 0x93c12a85908397 0x79e055848283cb 0x125a113c0b507a5 0x554098422d814e) (w 0x3fe07f849882ab 0x1272117c3cf094d 0xf0c254422d845a 0x8f630384ac8477)) (q (w 0x93615e82c10bb1 0x139a129c44308a1 0x93435840af815e 0x15ec2ea424d8bb2) (w 0x15ec157418d831a 0x5434942578366 0x99e279849884cb 0x18da13ac3570cb1))) (q (q (w 0x197413a42778352 0x6ae06183570356 0x129213ac3c90939 0x7c378427d8406) (w 0x13a2147c26f003f 0x5c0714295816a 0x177c0be84d6853f 0xabe0d2874d0bf2)) (q (w 0xbe413b837b018d 0x1a9c1c882510d1e 0xeca128c34d0a96 0xb4a15dc66b064a) (w 0x60c15d42c1854e 0x150c0f980b503a6 0x5c0d580e28577 0x116415d812d025e)))) (q (q (q (w 0x22409742bb84a2 0xdec07e838d025a 0x16ba044c2510576 0x109c13084ad0626) (w 0x24c0c4809f07de 0x1c33c85c30106 0xa34118823f0006 0x1a8c1398297050e)) (q (w 0x12641bd838f0d4e 0x8f2049c2950112 0xaba11ec4d1054e 0xb4c166818905c2) (w 0x8fc2868430847f 0x9f408c81ab054e 0x8fe250849f0cf2 0x144003816f0b89))) (q (q (w 0x150c044857d0dbe 0x8fc24c8153018e 0x8fe0d580b70146 0xc940fe8379071d) (w 0x2240c185f905ee 0x9460a985430116 0xe941638585047d 0x1d3415783b304a2)) (q (w 0x19a405a8045034a 0x81419e427d869a 0xb4c17081ff0bce 0xfb422e842d059e) (w 0x9f40c4809b07d6 0xa9c05182c9069a 0x80c30384b2840b 0x8f615382c9047a))))))))) (q (q (q (q (q (q (q (q (w 0x1684183823105fd 0xb840ff823d0b0a 0x11dc21682cf05a6 0x81404d83eb07da) (w 0x81605180b5054e 0x59421c83e10ba9 0x69424b81930c0e 0xa9c10280730312)) (q (w 0x12840c4c0b50592 0x69436085f8840b 0x19242a18670847b 0x3140028007049a) (w 0xafc15882910d52 0x2dc1da83b3069a 0xc6a062c2f30c56 0x1c1a0e5c6a90396))) (q (q (w 0x14c4213812304c6 0x48c1f7809c8247 0x1264049867901ea 0x1614139808908b2) (w 0x179c0e582bd0bba 0x3140d481e90b02 0xb7416d81ff047a 0x2d4051820505e6)) (q (w 0xedc18040c5816e 0xfac2058477036a 0x116404980f50136 0x17e41d783b30712) (w 0xac415e82bf0bba 0xa8c0c2806b0566 0x1ae06280730146 0x31c0f483690125)))) (q (q (q (w 0x179c06f83b50302 0x18ac10b834d0e9a 0x12842e882d90356 0xbcc25040df8312) (w 0x62408c80df0247 0x36c128823e81bf 0x2240d286230e72 0xbcc16c418582a6)) (q (w 0x1ce406d8217030a 0x22c04481a50c46 0x37c24c81530d42 0x17e206fc06b018a) (w 0x54c04481cb058e 0x19ac04940898b0a 0x9dc1d980c703d2 0x9b412581fd0062))) (q (q (w 0xabc0418007009e 0x2dc2e881ab0112 0x2d434b806b018a 0xa1c2c28629066a) (w 0x48c0c484a101be 0xd424640318312 0x20e01b809e80d7 0x1602044c39304c5)) (q (w 0x24e2f386550302 0x31604e84ef0c5d 0x37e14181010a65 0x4060d086bf0765) (w 0x1aea091c43b03e5 0x1fc156418185de 0xc84124838280ff 0x61613d843d08a6))))) (q (q (q (q (w 0x18e2040c0810cbd 0x6261da83b306aa 0x15a20d4c4b906b1 0x212102c1a10d7e) (w 0x1a9a10bc003000e 0xfcc050423d86f6 0x9263598012847f 0xc12128c2a70609)) (q (w 0xb54063427b886a 0x41408181b484fb 0x51e37b81468207 0x7720dac27b0139) (w 0x11541e041dd8892 0xa5621782d284f7 0x1584069802d00a1 0x1b605a806c805b))) (q (q (w 0xb4a156c0410141 0x97e18280a104be 0x4b20bfc17f0b45 0x144a096c12f053e) (w 0x4e423a429f8852 0xabe23683be8273 0xac617182e7083d 0xee2157c1c1055d)) (q (w 0x88c32042b3873e 0x9d2111c26d04de 0xbcc12642bb8b4a 0x29c2dd42bf8bba) (w 0xb2613a85c6814f 0xfda166c0c908ad 0x5ac0db42d38bae 0xb5629385d4836f)))) (q (q (q (w 0xf5a16dc22b06b1 0x16fc03a81b30376 0x9d41fb83e102ce 0x154c14c416783aa) (w 0x128c117800c8377 0x80c16041d58932 0x9ee13d8384845f 0xbbc0424299894e)) (q (w 0x9bc19282a08583 0xb7e1e3800c8543 0x862174c6f30765 0x1a2404c421985ae) (w 0x2662cf804b0066 0x128a17ec67907f9 0x1a7c1e942ff878e 0xa4a18ac3170166))) (q (q (w 0xc54194832b05ee 0xc56059829388de 0x7ca18cc30d0595 0xa82190c0b702a2) (w 0x82411243398dea 0x54419c824907ba 0x4c00d80db0252 0xd6606d8498867f)) (q (w 0x10321aec0150dcd 0x6940ca81930ce6 0x60c2f543658026 0x10240f687390dc6) (w 0x14221bdc013034a 0xdf611282490b52 0x18fc1be86f9067d 0x4a42f581830746)))))) (q (q (q (q (q (w 0x63c06d86e3024a 0x49600981a50036 0xd74150801d0671 0x1b14034863f0202) (w 0x694092870f0e72 0x127c1bd81510026 0xcec150412586ca 0x4c0d285f90762)) (q (w 0xb4403583fc8673 0xb0c150870103fe 0x28c039849905c2 0xa66139829880d7) (w 0x9241a2833b04de 0x55c31f833900d6 0x6407380c7021a 0x32400981a5026a))) (q (q (w 0x28c04d406b831e 0x7cc0abc5130a7a 0x1ac0398013034a 0x1d3c19c852a80d7) (w 0x9260618013034a 0xcec137827304f5 0x116c0bf8135068a 0xa860ab80130c7e)) (q (w 0xa241cc82230e29 0x92415084e5016e 0x3403580c301c2 0x1ae00d80730932) (w 0xff2124c1a50bd5 0x17ca150c4e50976 0xba410b852d0d5e 0x1c01782a10de6)))) (q (q (q (w 0x35c29580a3009e 0x6c0648073034a 0x60c12442178066 0x69410b86ef0d4a) (w 0x85e0c78499001a 0x92631180550c7d 0x128a150c07302ad 0x16413486410656)) (q (w 0x8ac19d82a108b6 0x3840c1817f0bf2 0x6c24c800d0186 0x4c03582170492) (w 0xa842c3812280b3 0x1ac10b824900b2 0x18fa02cc013034a 0x55c035c1a50e72))) (q (q (w 0x26a091c01300e6 0xd42b1415785aa 0x1b7c00e8508842f 0x157c2fc82e905ee) (w 0x9260b086c48457 0x8aa02cc0590245 0x48e0348013034a 0x8ae0f980e70a55)) (q (w 0xd1419d82990a9d 0x7b40dc85cc8533 0x3740b28299026a 0x6540c9840d0e92) (w 0xa6600981a500b2 0x2dc14485ef0aa1 0x1d241a8833b0532 0x1640c98195081a))))) (q (q (q (q (w 0x342518013034a 0x32436240598932 0x2741f785310242 0x4c0d280a30cf2) (w 0x49424c80590916 0x18fc11587388533 0x4c09281a50532 0x6e433c85b28533)) (q (w 0x6940f981ed0146 0xb0c0b082988587 0x126402c801302ca 0x28c17e4161824a) (w 0x1c3c03980c90456 0x69424581610326 0x49424c80590026 0x134418386fe82c3))) (q (q (w 0x17e436682f30b6a 0x161c08680c70306 0x58405b863f03e6 0x1264006805909a6) (w 0x153400981a5024a 0x18fc01882fe80b3 0x1ab2092c059069e 0x7b40e88161822a)) (q (w 0x49406381590576 0x1b42092c059034a 0x5940c8819f03d2 0x2741f5840b0baa) (w 0xf0c24a84b7006a 0x152405a80b70146 0x7ba0e8c549050e 0x31c0f4c19f069e)))) (q (q (q (w 0x147c195821f02b2 0x4942a4828703a2 0x17b40f9412580b2 0x85c24741d183d2) (w 0xd3c311815f0246 0x1cc0e880a30d86 0x340d2870f032a 0x48e02c81250026)) (q (w 0x121c2b4838901d1 0x6940c7816d02fa 0x21416b854e81d3 0xd8c13641258af2) (w 0x494003804f02db 0x15a41d185790bea 0x64c00c801b0e9a 0x660d2815f01d2))) (q (q (w 0x5e40c185690bbd 0x660d280190c46 0x188c06385e30db1 0x6600c85ed034a) (w 0x154412a833b0715 0x31c03686990636 0xcac1118017080a 0x564143851f0bde)) (q (w 0x1b628a8120802f 0xe2c036803302d9 0x5c051857f0a32 0x32424c813502be) (w 0x640098549050e 0x14641b18268802f 0xa1c00b83a1071e 0x48c00c80130a92))))))) (q (q (q (q (q (q (w 0x17a200bc0590932 0x4a00cc0e10ea2 0x2d40d580e98a92 0x16400b80450a46) (w 0x14c2f64017893e 0x694291863f03e6 0x16fc28b85cc8247 0x31c14385fe824b)) (q (w 0x15240a9819f0346 0x9ba0b6c1a50026 0x86435580bb0092 0x3640c983550bf2) (w 0x1940bf8183039e 0x10240f98543069e 0x3a6074815302da 0x3a4063812702c1))) (q (q (w 0x54c0b681f30a86 0x1b3a074c16d00de 0x1b341ad81f90aca 0xa1c1c783a106f2) (w 0x45402280c70306 0x3a414380b5071e 0x5b42a181f30812 0x16400b8153093e)) (q (w 0x4e11d8012802f 0xfdc20b83d1094d 0x16606a8018808b 0x9d206ac1fb0c59) (w 0xf1c34040318062 0x5861e4862e81d3 0x7920b6c3cf0309 0xf24062417f83ee)))) (q (q (q (w 0x6160fc81ba818b 0xaca0c7c6350db1 0xf24157419f8786 0x6160fd81848347) (w 0x63a016c14b0059 0xd342c1414b834a 0x6ee05a8328831f 0x5a0f2c3df0141)) (q (w 0x7a437184990082 0x7cc08680c70306 0x115c009863f034a 0x3240c186e30932) (w 0x18fc08680c703d2 0x4c0d281f3026a 0x3bc0f9410d8a9a 0x3be009810d034a))) (q (q (w 0x5a086c1d30c45 0x4920f4c0a30e0a 0x6940f48485038e 0x3bc05180b7016a) (w 0xd0a077c0130a9a 0x7520f4c26506d2 0x740f441d581de 0x36c37d86730be2)) (q (w 0xec200ec013034a 0x2540be810105b6 0x75400e81a50bd6 0x18fa04ac0130e1e) (w 0x153420681930542 0x25435285eb0306 0x75400981a5003a 0x17e14f805e803b))))) (q (q (q (q (w 0x158c03981a9090d 0x4c0d285eb0186 0x17c26d80958a9a 0x139424784e3006e) (w 0x17e00b80ef0a9a 0x109c252867b0941 0x1a242a680950782 0x25600b825b00be)) (q (w 0x64c2c486b90dc9 0x4c0d2801704b6 0x2520d4c01d0006 0x123204ac017006e) (w 0x8c16580730352 0x96c3448095061a 0x17c0068499002e 0x60c01040238a9a))) (q (q (w 0x10c35280d30043 0x6940a88623003a 0x74a02fc0230026 0x17c1a7812b01f6) (w 0x10c31181f30162 0x7400981a502a2 0x55c258405f8046 0x1ac0b280730162)) (q (w 0x4c0d2870f032a 0x30434d810c812b 0x25407084050186 0x8c02f8499001a) (w 0xc077854d0026 0x39c0104023803a 0xc35284050252 0x28c31f81f300d6)))) (q (q (q (w 0x7400981a50046 0x1ac05180948043 0x69412440238026 0x126400680230026) (w 0x188a02fc0ef0a9a 0x4c0d2805f0e72 0xc1c04c84a280bf 0x167c160802904b2)) (q (w 0x8541a1835f06ce 0x18fc14e81010146 0x10240f1815107f6 0x96c0ca807300be) (w 0x153400981a5002e 0x74003800301de 0x1d3c32d401d8042 0x10041a283b10d66))) (q (q (w 0x12ec247860d0072 0x32400981a504b6 0x126400684e5002e 0x1534010801d01b6) (w 0x104036402981de 0x1040f2405f8146 0x17c31f857500e6 0x32401080db0932)) (q (w 0x14a40098017003a 0x1d0c064801700be 0x4c0d280d70052 0x8400e80db0932) (w 0x28c020842280bf 0x5c02f813503e6 0x35c01487430962 0x12640068013034a)))))) (q (q (q (q (q (w 0x3bc010801d01b6 0x63c0a5400d8a9a 0x4c311800d034a 0x5a010c119003b) (w 0x14f4014c0a30896 0x123c01c812107fe 0x57c09a80c9002e 0x57406380530c7e)) (q (w 0x4c010800d02b2 0xfbc014402185be 0x69400681ab03a2 0x6d2014c0130042) (w 0xdbc06682310556 0x47c07a80f701f2 0x28c01485310242 0x5c42718335070e))) (q (q (w 0x4d42b483b103a2 0x742af81ab0d8a 0xb7c011848f0072 0x84387819500d2) (w 0x4c0d280170232 0x1b841c7401d801a 0x150c093857d022a 0x7424c815303e6)) (q (w 0x860068013034a 0x2437c80e9095d 0x28c04f83e9087a 0x7424c815303e6) (w 0x1b7c01984a3001a 0x4c0d2819300e6 0xb3c21583be8047 0xdc40118567078e)))) (q (q (q (w 0x2ec0218057071e 0x64c2fc807305c2 0x6e40e980650306 0x12640a981f30a86) (w 0x128c00981a5003a 0x31a011c021001a 0x8c39e81cf005a 0x150c00b825b0dbe)) (q (w 0x694006801d0932 0x1112011c0210026 0xb842b3831f0c1e 0x60c0c985f900e6) (w 0x31c1e38065039e 0x150c01080230ac2 0x12640a981f30146 0x4c0d2800d003a))) (q (q (w 0x1940b7401d8946 0xa340c44021801a 0x1bcc04282bf083a 0x14400380210326) (w 0x54c190808b0812 0x74006801704b6 0x1e00981a50dbe 0x4a010c0b70c41)) (q (w 0x5a011c00d0246 0x4c01880a300ce 0x7401181530932 0xb340ca4029801a) (w 0x54c24c86790052 0x8400b825b026a 0x8c0098031034a 0x1992014c00d003a))))) (q (q (q (q (w 0x188c084800d000e 0x65a016c0130052 0x74c016849904b6 0x28c0d28021002e) (w 0x7401180b50062 0xa43118179001a 0xc941c840178026 0x74011800d0d66)) (q (w 0x19aa010c0130052 0x60c09785f9064a 0xd5c31d80c7000e 0x74011800d0042) (w 0x64400d80290c46 0x4c0d280170326 0x30401685de800f 0xa400b818f000e))) (q (q (w 0x1e00981a5001a 0x10d404e400d893a 0x2bc26740138602 0x6e0cd8160802f) (w 0x9d426487050911 0x860a28474803b 0x8e2c882f1064d 0xa2434f82970309)) (q (w 0xa623786cb0b2a 0xaf429980bd0a59 0x113a016c20f0be6 0x63201cc30109ee) (w 0x6641d9404382d6 0x1461fb84170b7a 0x1932029c0070935 0x141c296826f005e)))) (q (q (q (w 0xa2414380f2805f 0x1334055849280af 0x1960f3849c80bf 0x1182033c007037d) (w 0x195c19440698076 0x8b2035c3d3058a 0x364348406d8526 0x842534085809a)) (q (w 0x53413a84830382 0x340038085029e 0x19c02680d90262 0x68406881908043) (w 0x232042c0d90042 0xb6a02dc05d00b6 0x9ac1b581010bca 0x1844003816300b6))) (q (q (w 0xd3c061804d0262 0x6840c8817b003e 0xbec047401f81b2 0x1a1c003801f02aa) (w 0x6440bd817d069e 0x68402680d9010e 0x55c24b401f8042 0x1cc0338085003e)) (q (w 0x6840c88165032a 0x11200fc0d90042 0x8624c800704ea 0x7040d940458332) (w 0x16fc034850c80b7 0xb9c253816d083e 0x1761f183f705c6 0x9d41918273051d)))))))) (q (q (q (q (q (q (q (w 0x75c02e86df000e 0x34005800704ea 0x2e00f84990942 0x2c02ec71d094d) (w 0x126400680210946 0x7c0068045003e 0x861a6864a8017 0xe00185ab0159)) (q (w 0x31a022c11b0931 0x37430880fd0202 0x17a034c64b06a6 0x1a425e804504f6) (w 0x1c13a86570512 0x84006864b068a 0x4ec13d405f84e6 0x17c00f8499094e))) (q (q (w 0xd14003827504e6 0x84001800d0c96 0x126409d861280bf 0xc00681bf003e) (w 0x84253800704ea 0xbe408585ee8043 0x84321804703fa 0x84c325835100be)) (q (w 0x1430c4021800e 0x11c1b68270808f 0x13602680d90c22 0xdc417b87170345) (w 0x15c045838f0ba6 0x7040ef805d026a 0x1c13a83f7082e 0x13424c800d0042)))) (q (q (q (w 0x28c035822c809b 0x136003804d00af 0x13602682f30101 0x189202ec0150add) (w 0x1401081a70032 0x1602e804d003e 0x17400280590329 0x16026801f0042)) (q (w 0x204108864305dd 0xbbc0404005800a 0x4e200cc0050502 0x1c13a84830382) (w 0x7c24c80670516 0x1340028019001a 0x134001800a800b 0x9d41fb4003800a))) (q (q (w 0x19c0014005800e 0xe040d14003809a 0x2fa005c61509f6 0x19141da401982e6) (w 0x44c2ec401f86ae 0xa605980288043 0x1752026c1b90bf5 0x1dc12f40598b62)) (q (w 0x5dc29c405d8552 0x19e01b80c480bf 0xa6c016859b0c99 0xb62ca86cb0652) (w 0x12a2034c52506e5 0xbcc25282e10a06 0x5fc1bc802280d7 0xbcc03584a70522))))) (q (q (q (q (w 0xea2011c2ed0b2a 0xb841cf83c30a02 0x3541a282f30952 0xfe430f406b8b2a) (w 0x4141a583d7054a 0x1c6424e4081873e 0xc3c24b841f0392 0x5d4040819f0626)) (q (w 0x11ec22f81990372 0x2061a480e50796 0xdd41a581f50031 0x2041de83bb061e) (w 0x117c1f1846b073e 0xd2407283cb08f6 0xeb41f184630752 0x165412082e1073e))) (q (q (w 0x12a41e58023066e 0x6603584a705e6 0xef405183070c2d 0x12740a381c102c2) (w 0x1a2011c4a90786 0xef40e38497016a 0x120a034c019060e 0x28c05b849f0bee)) (q (w 0x8c03483290b0a 0xf8c20b850b08d6 0x12a41e1801907ee 0x12a2011c4a9073e) (w 0x1c24e81c10dfa 0xeea034c3070046 0xc44235819d07ea 0x11d40ee813f0282)))) (q (q (q (w 0x120c1cf83e30dfa 0xca419380a3052e 0x1c24e81c100d2 0x6425483c30046) (w 0x6ec24b402386fe 0x11dc0b085fd093a 0x171c20b83e108d6 0x6240cc83f707c6)) (q (w 0xa3401080a30062 0x8c00c85dd0652 0x28c285808280d3 0x1a4315824c80d7) (w 0x14a034c0230032 0x12c24c80b90cfe 0x54c02740818066 0x9b402a80810172))) (q (q (w 0x7f40e5824b026a 0x31c0678266809f 0x1c13b849b01c6 0x7fc0cc8051093a) (w 0x16e416c83b300e6 0x141c25282bd058e 0x147c01880a30b0a 0x13c00c8287003e)) (q (w 0xdcc24b8627068a 0xa1c28380310c56 0x8c03485850a3e 0xba00fc019094a) (w 0x242017c287041e 0x13e19382d9057a 0x120a028c371033d 0x73424e80b70e0a)))))) (q (q (q (q (q (w 0x1561e180a3026a 0x12a402a8051071d 0x8341b984970c52 0xc9c1968307009e) (w 0x6400f802f093e 0x1ac0e38472809f 0x19c24e40518626 0x127c02884970376)) (q (w 0xa5c241801f005e 0x6419480a3009e 0xca42dc803100e6 0x18a40498199073a) (w 0x7c01186550bce 0x9d4092401f8032 0x51405586148047 0x1c84011849a805f))) (q (q (w 0x125c11680a70332 0x104c01784830052 0x7c25381c107c6 0x20a011c49d04ea) (w 0x162017c0370112 0x2dc24b8483006e 0x6419481bb0146 0x1c24d816b093e)) (q (w 0x93c087404f8046 0xf140e3872080a3 0x144014849700ab 0x8c003849b009e) (w 0x8fa014c01f094e 0x7fc16e8073078a 0x120c13c80370a8e 0xa419680a3016e)))) (q (q (q (w 0x7c2538019093e 0x15425340298046 0x1c24d801f006f 0x13e0118227092e) (w 0x125c00380370935 0xa402780df0376 0xa60118019003e 0xa2432782a10059)) (q (w 0xf2c00c828304fe 0xa4254801f094e 0xde0218496805b 0x126c00f80190aa6) (w 0xa42548023000e 0x146c0c583408087 0xba027c2210452 0x13c14d856b0146))) (q (q (w 0x10a4021869f0906 0xfdc289850b080e 0x12a41e5801902d6 0x8c003849b0052) (w 0x129c016849f04e6 0xdcc01b402d803e 0x12a4003849b0506 0x8c00c83290052)) (q (w 0x841518570805f 0x126c23d845f02d6 0xa425483cb000e 0x6400f84a7005a) (w 0x4b2010c02f0046 0x6dc01980f500c6 0x120c09e809d0932 0x4d401080a3016e))))) (q (q (q (q (w 0xfdc229850b070a 0xb4252834707c6 0x7c25383cb04e6 0x1c24d80290952) (w 0x15424d40218046 0xcb405a8497000e 0x129c00c80210046 0xc2c1f84019803e)) (q (w 0xf64123401f8612 0xa441e940218d36 0x642504023862e 0xa2016c4410053) (w 0x71c01c402980fa 0x3ac1838023092e 0x6425082a70936 0x8e2a68275000e))) (q (q (w 0x8ec01180310a99 0x11ac1ca402385fe 0x8c1f185cd09fa 0x8c020850e805f) (w 0x2a401081ac8063 0x144a010c31d0146 0xe7c1cb40378046 0xc1201cc023054e)) (q (w 0x8041304041846a 0x5ac08e82d28087 0xea2027c023036e 0x8c1dd40518046) (w 0x166011841880ab 0xfda031c02307c5 0x8c23d40678046 0x1ae01185be80d3)))) (q (q (q (w 0x11fa040c0230bf9 0x8c19140838046 0x21e01184fa810b 0x1c82044c0230485) (w 0x8c27e408b8046 0x23e01186fe811b 0x6da048c02303c1 0x8c11f40938046)) (q (w 0x2660118318812b 0x77204fc0230249 0x8c28740a78046 0x2e011800a8157) (w 0x1a2011c16b00b1 0x942034c2cf085a 0x13c04a4025804a 0x32c09b8120809f))) (q (q (w 0x1d604b807507ae 0x7c21082a70021 0x7e0cd81688023 0x256199825306ed) (w 0xda04fc199013d 0x10c13140ad852a 0x2be03980608087 0xbac17285b70609)) (q (w 0x27c05340b1854e 0x29e38486c4813f 0x26e0c383db0135 0x9cc01b84290085) (w 0x2ce06d82048087 0x127200ac015008d 0x66432940478122 0x18c20981db0362))))))) (q (q (q (q (q (q (w 0x4cc07a8007093a 0x36400a8131026a 0x6fc051845a802b 0x2d6183808e8123) (w 0x7a02fc05f0ce5 0x67a00fc44f0a3a 0x13402c40b7861a 0x1d2026c16b0116)) (q (w 0x24c29a81c301f2 0x126c02780670116 0x714045404f800e 0x13e003849b009e) (w 0x16600381af03d5 0x6e40b5830d04ad 0x1d405181f080eb 0x56c003849b0952))) (q (q (w 0x2a40108059018e 0x24202cc31d035a 0x6b4027849902a2 0x129a027c31d00b2) (w 0x1d40d6804f0e7e 0x12a4003849b0152 0x128a010c31d0042 0x6fa010c0210032)) (q (w 0x4ca00cc0210032 0x8a010c13101da 0x1262011c08b03b2 0x70426540498092) (w 0x13e1cf80b700aa 0xbe0e0830d005d 0x16603586050119 0x1d61f88421040d)))) (q (q (q (w 0x42045c1c1013d 0x21421786510436 0xad2008c03709f2 0x11a4158408581e2) (w 0x46008806b0112 0x194417080b5065d 0x22601b842f0146 0x130c00880250155)) (q (w 0x14f42f08037086e 0x19ca008c4a1006e 0x8606d805f0042 0x96043825d0605) (w 0x8202fc0310931 0x1ac04e80730066 0x92043c0370a7a 0xdc29e809d061a))) (q (q (w 0x139c00d84c2804b 0xb2423b80250996 0x2360438067082e 0x13c01c81030129) (w 0x5c15383050466 0xcdc04680190942 0x14ec23b840b06fe 0x23602f804f8592)) (q (w 0x422683330071 0xab4020807b0003 0x128400b82a700ba 0x11dc19b808d0032) (w 0xdc217853d0592 0x126a00bc04f0932 0xcc01080418052 0x2ac018849900e6))))) (q (q (q (q (w 0x1aa010c01700d6 0xc1c39240318082 0xa5c164832b08ee 0x28c00c84a100ca) (w 0xb200bc0170042 0x2ba010c49b02d6 0x8dc12840418066 0x184250808f00ee)) (q (w 0x1cc019803b007e 0xdc03580ab086e 0x132404380448077 0xec24c403f802e) (w 0xfc00b803b810e 0x136400d84c0807f 0x104055401b8992 0x178424d404180d6))) (q (q (w 0x105c00d80410942 0xfc01b80670a7a 0x1194028401b802e 0x15419e8471068a) (w 0x16741cf837106c2 0xb840e0820b0836 0x6fc28f84a90b1e 0x19414580190146)) (q (w 0x127400d8017093e 0x127c043805e802f 0xfe00b84a68037 0x127c01b84370049) (w 0xf40a18166804b 0x6f403c80ab079a 0x13940b5801f0136 0x134c261853f09ce)))) (q (q (q (w 0x7e00d8017004a 0x6e00f801b0061 0x7e00d825b0075 0x96c19b80410021) (w 0xb2008c01f0036 0x444263816b028e 0x46008801f0042 0x6e04283310071)) (q (w 0x87400782e500e9 0xab405680690142 0xc1412280670a16 0x23c1538037086e) (w 0x47c0138000801f 0x3c04b807b00ee 0x12a400d84990276 0xdc29a8437060a))) (q (q (w 0xfc153801700ce 0xcdc00880190942 0x128403e80228003 0x44000849b0032) (w 0x29c0044001893a 0x19b4032400f81b6 0xb8402c40118146 0x58200bc30d0822)) (q (w 0x22c0318413028e 0x1ec058401b893a 0x14f4041805d045e 0x7e01b8437085e) (w 0x10a010c1bf0035 0x20c04482b7012e 0x80c047822f00ba 0x14f425084eb09b2)))))) (q (q (q (q (w 0x6401b8437085e 0x7c00084a48047 0x8401180190942 0x624f80010036) (w 0x128404783070021 0x6c00080118032 0x5ac02d40018042 0x128a00dc06707c2)) (q (w 0x264250401f805e 0x8e17a862a8043 0x128a012c1a700dd 0x1ac03e84a1002e) (w 0xb601980aa804f 0x128403e80a30099 0x14a00cc49b0032 0xa40038019004e))) (q (q (w 0x6403580070936 0x12c24c4007800e 0x9e33384988033 0x1262014c2250931) (w 0xac24c402f80e2 0xc636984988057 0x126201bc27d0931 0x5424c40398166)) (q (w 0x960128498802b 0x2007c00f0931 0x1c24e4001800e 0xf600381be8077) (w 0xe3a00dc01b0075 0xde41408239005e 0xfe0038010805f 0x1314261830d0015)))) (q (q (q (w 0x2e00d8007097e 0x8200dc01b0935 0x22c2654017802e 0x2e003800b002e) (w 0x5e00380170995 0x3fc08381a1001d 0xd6401281170b82 0x2e01e800a8043)) (q (w 0xbcc104807f07b9 0xed40cc8046807b 0xdb417c81350052 0xf41ea82390062) (w 0xac00a80070012 0xb400d80010016 0x2600580070022 0x6400781990189))) (q (q (w 0x3400080210066 0x26004801b002a 0x26004803f0015 0x7f2005c0230301) (w 0x3601182ef00fe 0xa141d885930769 0xf541b683630052 0xc01b81a10016)) (w 0x3805e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,248),(1,616566985831185777953388740654),(2,3539127),(3,193),(4,16107823150),(6,9187564034428744687763),(9,50583038066702),(11,15032909856),(13,182),(14,927847086018789408),(15,1835073),(18,136901479964718),(19,113809252540462),(23,1085493967926698030),(28,9187564043223428407342),(29,64),(36,113809185431598),(43,1121520016166486049),(49,413),(50,12886081569),(54,9187491964187369938977),(64,208930431516701),(69,12281454624),(79,100609676509216),(82,10469515325),(85,262158),(133,68010047283621420145582224),(141,4362461216),(164,132503030833198),(223,15033958433),(286,1121528813869990061),(348,1121520016233693344),(356,3408064),(380,136904298930380),(394,136904298438801),(496,3547451),(571,3416411),(789,136905372664009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2381272,get4 s2381272 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2381272 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x6c004800d004d 0xa9c18680128017 0xcc017800b0942 0x6c00080250006) (w 0x42a005c4a30012 0xa1c17c82b90c56 0x9400180490016 0x240038001005e)) (q (w 0x52411e40038036 0x401c8025018e 0xe00d80030012 0x260038057037d) (w 0x46c001c0030002 0x12aa006c0170017 0x11dc0408489062a 0xb2423583e1006a))) (q (q (w 0x1c03180050156 0x2c00180010036 0xe0008009001a 0x27a002c01f0075) (w 0xec0028315014a 0x72004c0010036 0x6c00380090116 0x1b400240038006)) (w 0xc00080a3000e 0xc00380648003 0x2 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h31 h55 h59 h61 h76 h79 h95 h117 h123 h125 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u29 := (R (R (R Z3924 u12 12) u76 76) u93 93)
  have u45 := (R (R (R Z3930 u12 12) u76 76) u109 109)
  have u57 := (R (R (R Z3937 u12 12) u76 76) u121 121)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2381272 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1751,Z3543,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z558,Z2040,Z3886,Z558⟩,⟨(R (R Z1070 u81 81) u93 93),(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R u82 Z1329 82),Z2875,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u98 Z1826 98),Z3642,(R (R Z191 u66 66) u76 76)⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z2063,(R (R Z3929 u12 12) u76 76),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2459 u47 47),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1424,(R u57 Z2969 57),Z1424,Z1424⟩⟩,⟨⟨(R u15 Z320 15),Z1905,Z3762,(R u15 Z320 15)⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z4038,(R u82 Z906 82)⟩,⟨Z1199,(R (R Z2645 u119 119) u123 123),Z1199,Z1199⟩,⟨(R u62 (R u29 Z1504 29) 62),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩⟩,⟨⟨Z403,(R (R Z1982 u47 47) u55 55),Z3854,Z403⟩,⟨(R Z966 u81 81),Z2223,Z4122,(R Z966 u81 81)⟩,⟨Z1231,(R u117 Z2732 117),Z1231,Z1231⟩,⟨(R Z1631 u31 31),Z3339,(R Z1631 u31 31),(R Z1631 u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1777,Z3589,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z694 u13 13),Z2046,Z3903,(R Z694 u13 13)⟩,⟨(R u82 Z1107 82),(R u45 Z2330 45),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2904,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1837 98),Z3686,(R u65 Z221 65)⟩,⟨(R u15 Z781 15),(R u45 Z2077 45),(R (R Z3938 u12 12) u76 76),(R u15 Z781 15)⟩,⟨Z1161,(R (R Z2484 u111 111) u128 128),Z1161,Z1161⟩,⟨Z1433,(R Z3092 u59 59),Z1433,Z1433⟩⟩,⟨⟨Z336,(R u34 Z1922 34),Z3769,Z336⟩,⟨Z917,Z2170,Z4067,Z917⟩,⟨Z1212,Z2664,Z1212,Z1212⟩,⟨(R u62 Z1513 62),(R u63 (R u62 Z3268 62) 63),(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2005 u111 111) u119 119),Z3866,(R u65 Z446 65)⟩,⟨(R u82 Z998 82),Z2229,Z4154,(R u82 Z998 82)⟩,⟨(R u29 Z1247 29),(R u125 (R u117 Z2744 117) 125),(R u29 Z1247 29),(R u29 Z1247 29)⟩,⟨Z1649,Z3460,Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1790,Z3613,(R u1 Z103 1)⟩,⟨Z721,Z2054,Z3912,Z721⟩,⟨(R u82 Z1115 82),(R u62 (R u45 Z2337 45) 62),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2910 u119 119) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),Z1852,Z3724,(R u65 Z239 65)⟩,⟨Z817,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3952,Z817⟩,⟨(R (R Z1180 u95 95) u119 119),Z2488,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z3119 u123 123) u128 128),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1943 98),Z3813,(R Z348 u79 79)⟩,⟨Z936,(R (R Z2195 u47 47) u59 59),Z4103,Z936⟩,⟨Z1216,Z2681,Z1216,Z1216⟩,⟨Z1540,(R u63 Z3273 63),Z1540,Z1540⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R Z2010 u111 111) u119 119),Z3876,(R (R Z509 u66 66) u76 76)⟩,⟨(R u82 Z1011 82),Z2254,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1288,Z2753,Z1288,Z1288⟩,⟨(R (R Z1656 u95 95) u128 128),Z3465,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1796 u97 97),Z3620,(R u65 Z127 65)⟩,⟨(R (R u15 (R Z746 u13 13) 15) u47 47),Z2058,(R (R Z3922 u12 12) u76 76),(R (R u15 (R Z746 u13 13) 15) u47 47)⟩,⟨Z1129,Z2370,Z1129,Z1129⟩,⟨Z1394,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1394,Z1394⟩⟩,⟨⟨Z310,(R u117 Z1881 117),Z3741,Z310⟩,⟨(R (R Z824 u76 76) u79 79),(R u34 Z2137 34),Z4019,(R (R Z824 u76 76) u79 79)⟩,⟨Z1190,(R (R Z2619 u55 55) u59 59),Z1190,Z1190⟩,⟨Z1500,(R u62 (R Z3198 u61 61) 62),Z1500,Z1500⟩⟩,⟨⟨Z389,Z1955,Z3831,Z389⟩,⟨Z960,(R (R Z2217 u111 111) u123 123),Z4112,Z960⟩,⟨Z1223,(R Z2696 u114 114),Z1223,Z1223⟩,⟨Z1618,Z3328,Z1618,Z1618⟩⟩,⟨⟨(R u15 Z529 15),Z2021,Z3882,(R u15 Z529 15)⟩,⟨(R u29 Z1037 29),Z2266,(R u29 Z1037 29),(R u29 Z1037 29)⟩,⟨(R u82 Z1319 82),(R u117 Z2782 117),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1736 98),Z3495,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1763,Z3575,(R u65 Z24 65)⟩,⟨(R (R Z559 u76 76) u79 79),Z2042,(R (R Z3895 u12 12) u76 76),(R (R Z559 u76 76) u79 79)⟩,⟨(R u18 Z1083 18),(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u82 Z1332 82),(R Z2883 u55 55),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1827 98),Z3670,(R u1 Z195 1)⟩,⟨Z777,Z2064,(R (R Z3931 u12 12) u76 76),Z777⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2460 u47 47),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1425,Z3007,Z1425,Z1425⟩⟩,⟨⟨Z329,(R u34 Z1906 34),Z3763,Z329⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z4041,(R u82 Z907 82)⟩,⟨Z1200,(R (R Z2646 u119 119) u123 123),Z1200,Z1200⟩,⟨(R u62 (R u29 Z1507 29) 62),(R u63 (R u62 Z3265 62) 63),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩⟩,⟨⟨Z405,(R (R Z1983 u47 47) u55 55),Z3858,Z405⟩,⟨(R Z967 u81 81),Z2224,Z4135,(R Z967 u81 81)⟩,⟨Z1234,(R u125 (R u117 Z2734 117) 125),Z1234,Z1234⟩,⟨Z1643,Z3341,Z1643,Z1643⟩⟩⟩,⟨⟨⟨Z88,Z1778,Z3591,Z88⟩,⟨(R Z695 u13 13),Z2047,Z3906,(R Z695 u13 13)⟩,⟨(R u82 Z1109 82),(R u45 Z2331 45),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2906 u119 119) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1839 98),Z3718,(R u65 Z231 65)⟩,⟨(R u15 Z785 15),(R u57 (R u45 Z2083 45) 57),Z3946,(R u15 Z785 15)⟩,⟨(R Z1176 u95 95),(R (R Z2485 u111 111) u128 128),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1438,(R Z3093 u59 59),Z1438,Z1438⟩⟩,⟨⟨Z342,(R u98 Z1932 98),Z3773,Z342⟩,⟨Z922,Z2174,Z4070,Z922⟩,⟨Z1213,Z2665,Z1213,Z1213⟩,⟨(R u62 Z1515 62),(R u63 Z3269 63),(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2006 u111 111),Z3873,(R u65 Z447 65)⟩,⟨(R u82 Z1000 82),Z2231,Z4156,(R u82 Z1000 82)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u117 Z2745 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z1653 u95 95),Z3462,(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1791,Z3614,(R u65 Z115 65)⟩,⟨Z722,Z2055,Z3914,Z722⟩,⟨(R u82 Z1119 82),(R u62 (R u45 Z2339 45) 62),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2911 u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z300,(R u45 Z1854 45),Z3733,Z300⟩,⟨Z818,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3955,Z818⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R (R Z3120 u123 123) u128 128),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1944 98),Z3826,(R Z352 u79 79)⟩,⟨Z948,(R (R Z2196 u47 47) u59 59),Z4105,Z948⟩,⟨Z1217,Z2682,Z1217,Z1217⟩,⟨(R (R Z1551 u93 93) u126 126),Z3317,(R (R Z1551 u93 93) u126 126),(R (R Z1551 u93 93) u126 126)⟩⟩,⟨⟨Z512,Z2011,Z3879,Z512⟩,⟨(R u82 Z1012 82),Z2255,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1290 18),(R u62 Z2767 62),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3467,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1800 34),Z3632,(R u65 Z128 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),Z2060,(R (R Z3923 u12 12) u76 76),(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨Z1132,(R (R Z2380 u109 109) u126 126),Z1132,Z1132⟩,⟨Z1401,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1401,Z1401⟩⟩,⟨⟨(R u15 Z314 15),(R u117 Z1888 117),Z3756,(R u15 Z314 15)⟩,⟨(R (R Z825 u76 76) u79 79),(R u98 Z2145 98),Z4025,(R (R Z825 u76 76) u79 79)⟩,⟨Z1191,Z2630,Z1191,Z1191⟩,⟨(R u29 Z1501 29),(R u62 (R Z3199 u61 61) 62),(R u29 Z1501 29),(R u29 Z1501 29)⟩⟩,⟨⟨Z395,Z1958,Z3832,Z395⟩,⟨Z961,(R (R Z2219 u111 111) u123 123),Z4115,Z961⟩,⟨Z1225,(R Z2697 u114 114),Z1225,Z1225⟩,⟨(R Z1628 u31 31),Z3333,(R Z1628 u31 31),(R Z1628 u31 31)⟩⟩,⟨⟨(R u15 Z530 15),Z2025,Z3883,(R u15 Z530 15)⟩,⟨Z1052,(R Z2271 u76 76),Z1052,Z1052⟩,⟨(R u82 Z1322 82),(R u117 Z2783 117),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1739 98),Z3496,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1764,Z3577,(R u65 Z25 65)⟩,⟨(R (R Z560 u76 76) u79 79),Z2043,Z3896,(R (R Z560 u76 76) u79 79)⟩,⟨(R u18 Z1094 18),(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1337,(R Z2884 u55 55),Z1337,Z1337⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1828 98),Z3680,(R u1 Z207 1)⟩,⟨(R u15 Z779 15),(R u57 (R u45 Z2070 45) 57),(R (R Z3934 u12 12) u76 76),(R u15 Z779 15)⟩,⟨Z1156,Z2479,Z1156,Z1156⟩,⟨Z1427,(R (R (R Z3016 u114 114) u121 121) u126 126),Z1427,Z1427⟩⟩,⟨⟨Z330,(R u34 Z1910 34),Z3764,Z330⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z4046,(R u82 Z910 82)⟩,⟨Z1202,Z2647,Z1202,Z1202⟩,⟨(R u62 (R u29 Z1509 29) 62),(R u63 (R u62 Z3266 62) 63),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1984 u47 47) u55 55),Z3860,(R u1 Z408 1)⟩,⟨(R u18 Z985 18),Z2226,Z4137,(R u18 Z985 18)⟩,⟨Z1235,(R u125 (R u117 Z2735 117) 125),Z1235,Z1235⟩,⟨Z1644,Z3452,Z1644,Z1644⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1780,Z3595,(R u1 Z99 1)⟩,⟨Z718,Z2051,Z3907,Z718⟩,⟨(R u82 Z1113 82),(R u62 (R u45 Z2332 45) 62),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1375,(R (R Z2907 u119 119) u128 128),Z1375,Z1375⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1840 98),Z3719,(R u65 Z232 65)⟩,⟨(R u15 Z786 15),Z2094,Z3949,(R u15 Z786 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2486 u111 111) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1441 u76 76),(R Z3094 u59 59),(R Z1441 u76 76),(R Z1441 u76 76)⟩⟩,⟨⟨Z345,(R u98 Z1936 98),Z3774,Z345⟩,⟨Z924,(R (R Z2191 u47 47) u59 59),Z4075,Z924⟩,⟨Z1214,Z2678,Z1214,Z1214⟩,⟨(R u62 Z1516 62),(R u63 Z3271 63),(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2008 u111 111) u119 119),Z3874,(R u65 Z452 65)⟩,⟨(R u82 Z1007 82),Z2250,Z4163,(R u82 Z1007 82)⟩,⟨Z1264,(R u125 (R u117 Z2746 117) 125),Z1264,Z1264⟩,⟨(R (R Z1654 u95 95) u128 128),Z3463,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1794 u97 97),Z3615,(R u65 Z125 65)⟩,⟨Z723,Z2056,Z3916,Z723⟩,⟨(R u82 Z1120 82),(R u62 Z2345 62),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u57 Z2922 57),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z308 15),(R u45 Z1867 45),Z3735,(R u15 Z308 15)⟩,⟨Z819,Z2117,Z3957,Z819⟩,⟨Z1182,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z1182,Z1182⟩,⟨(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R (R Z3122 u123 123) u128 128),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61)⟩⟩,⟨⟨Z387,(R u98 Z1948 98),Z3829,Z387⟩,⟨Z951,Z2200,Z4108,Z951⟩,⟨Z1218,Z2690,Z1218,Z1218⟩,⟨Z1606,Z3318,Z1606,Z1606⟩⟩,⟨⟨(R u15 Z524 15),Z2019,Z3880,(R u15 Z524 15)⟩,⟨Z1023,Z2257,Z1023,Z1023⟩,⟨(R u18 Z1299 18),(R u62 Z2768 62),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3488,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 Z1801 34),Z3639,(R u65 Z129 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),Z2061,(R (R Z3925 u12 12) u76 76),(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨Z1141,Z2435,Z1141,Z1141⟩,⟨Z1407,Z2965,Z1407,Z1407⟩⟩,⟨⟨(R u15 Z315 15),(R u117 Z1894 117),Z3758,(R u15 Z315 15)⟩,⟨(R (R Z828 u76 76) u79 79),(R u98 Z2148 98),Z4030,(R (R Z828 u76 76) u79 79)⟩,⟨Z1192,(R (R Z2641 u119 119) u123 123),Z1192,Z1192⟩,⟨(R u29 Z1502 29),(R u62 (R Z3200 u61 61) 62),(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩,⟨⟨Z399,Z1962,Z3835,Z399⟩,⟨Z963,(R (R Z2221 u111 111) u123 123),Z4118,Z963⟩,⟨Z1226,(R Z2699 u114 114),Z1226,Z1226⟩,⟨(R Z1629 u31 31),Z3335,(R Z1629 u31 31),(R Z1629 u31 31)⟩⟩,⟨⟨(R u15 Z531 15),Z2031,Z3884,(R u15 Z531 15)⟩,⟨(R u117 Z1053 117),(R Z2273 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u82 Z1323 82),(R (R Z2805 u114 114) u126 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3540,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1769 u33 33),Z3579,(R u65 Z28 65)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z2045,Z3900,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1103 82),Z2329,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2898,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1836 98),Z3684,(R u1 Z213 1)⟩,⟨(R u15 Z780 15),(R u57 (R u45 Z2076 45) 57),(R (R Z3936 u12 12) u76 76),(R u15 Z780 15)⟩,⟨Z1158,(R (R Z2482 u111 111) u128 128),Z1158,Z1158⟩,⟨Z1429,Z3071,Z1429,Z1429⟩⟩,⟨⟨Z333,(R u34 Z1918 34),Z3765,Z333⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2160 98),Z4048,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1210,Z2652,Z1210,Z1210⟩,⟨(R u62 (R u29 Z1510 29) 62),(R u63 (R u62 Z3267 62) 63),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨(R u65 Z437 65),Z1997,Z3861,(R u65 Z437 65)⟩,⟨(R u82 Z997 82),Z2228,Z4139,(R u82 Z997 82)⟩,⟨(R u29 Z1236 29),(R u125 (R u117 Z2743 117) 125),(R u29 Z1236 29),(R u29 Z1236 29)⟩,⟨Z1646,Z3456,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1789,Z3596,(R u1 Z101 1)⟩,⟨Z720,Z2052,Z3909,Z720⟩,⟨(R u82 Z1114 82),(R u62 (R u45 Z2335 45) 62),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1381,(R (R Z2909 u119 119) u128 128),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1841 98),Z3722,(R u65 Z233 65)⟩,⟨(R u15 Z787 15),(R (R Z2112 u97 97) u109 109),Z3950,(R u15 Z787 15)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2487 u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1444 u76 76),(R (R Z3118 u123 123) u128 128),(R Z1444 u76 76),(R Z1444 u76 76)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1942 98),Z3789,(R Z347 u79 79)⟩,⟨Z935,(R (R Z2193 u47 47) u59 59),Z4077,Z935⟩,⟨Z1215,Z2679,Z1215,Z1215⟩,⟨Z1538,(R u63 Z3272 63),Z1538,Z1538⟩⟩,⟨⟨Z459,(R (R Z2009 u111 111) u119 119),Z3875,Z459⟩,⟨(R u82 Z1009 82),Z2252,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R u117 Z2749 117) u119 119),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3464,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1795 u97 97),Z3619,(R u65 Z126 65)⟩,⟨(R u15 Z729 15),Z2057,(R (R Z3918 u12 12) u76 76),(R u15 Z729 15)⟩,⟨(R u82 Z1121 82),Z2368,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1875 u33 33) u53 53),Z3739,(R u15 Z309 15)⟩,⟨Z823,(R u34 Z2128 34),Z3959,Z823⟩,⟨Z1189,Z2594,Z1189,Z1189⟩,⟨(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R u62 Z3193 62),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61)⟩⟩,⟨⟨Z388,(R u98 Z1949 98),Z3830,Z388⟩,⟨Z952,Z2205,Z4110,Z952⟩,⟨Z1222,Z2691,Z1222,Z1222⟩,⟨Z1617,Z3327,Z1617,Z1617⟩⟩,⟨⟨(R u15 Z525 15),Z2020,Z3881,(R u15 Z525 15)⟩,⟨(R u29 Z1025 29),Z2261,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u82 Z1316 82),(R (R Z2776 u50 50) u53 53),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1735 98),Z3491,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 Z1810 34),Z3641,(R u65 Z130 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2062,(R (R Z3928 u12 12) u76 76),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2458 u47 47),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1421,(R u62 (R u57 Z2966 57) 62),Z1421,Z1421⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1900 u97 97) u109 109),Z3759,(R u15 Z317 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2151 98),Z4035,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1196,(R (R Z2642 u119 119) u123 123),Z1196,Z1196⟩,⟨(R u29 Z1503 29),(R u62 (R Z3201 u61 61) 62),(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩,⟨⟨Z401,Z1971,Z3837,Z401⟩,⟨(R Z964 u81 81),(R (R Z2222 u111 111) u123 123),Z4120,(R Z964 u81 81)⟩,⟨Z1228,(R u125 (R u117 Z2731 117) 125),Z1228,Z1228⟩,⟨(R Z1630 u31 31),Z3337,(R Z1630 u31 31),(R Z1630 u31 31)⟩⟩,⟨⟨Z554,Z2039,Z3885,Z554⟩,⟨(R u117 Z1065 117),(R (R (R u45 Z2297 45) u47 47) u61 61),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u82 Z1325 82),Z2859,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1746,Z3542,Z1746,Z1746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

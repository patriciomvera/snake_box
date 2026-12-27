import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2206856 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443154581) (lf 62129454243881) (lf 3219847)) (node (lf 10403111059) (lf 127008023060679) (lf 13577380161131920359472) (lf 15704342563)) (node (lf 270363) (lf 1728595) (lf 139104597409980) (lf 131956831289446)) (node (lf 1400875) (lf 14698561738) (lf 3260741) (lf 1400875))) (node (node (lf 13355901063) (lf 16711622809) (lf 1080992019110232232) (lf 9664151568)) (node (lf 3691175955) (lf 1044949476249747592) (lf 1666395090623021106) (lf 827438)) (node (lf 10805780625) (lf 133605361377491) (lf 3293443) (lf 10805780625)) (node (lf 12684992683) (lf 6510338139) (lf 3473751) (lf 12684992683))) (node (node (lf 13624500363) (lf 12684992669) (lf 129207784521898) (lf 131951596797976)) (node (lf 828750302635278484) (lf 1679437) (lf 139104933028083) (lf 15033172026)) (node (lf 1384611) (lf 134154714497172) (lf 3309863) (lf 1384611)) (node (lf 16174686381) (lf 106390194929471083827036192) (lf 3342691) (lf 16174686381))) (node (node (lf 1187857) (lf 630857) (lf 139104127639757) (lf 136349911810076)) (node (lf 85772310036618) (lf 1712209) (lf 13872528070710125199416) (lf 16912449614)) (node (lf 92370185240710) (lf 66526963769431) (lf 3178809) (lf 92370185240710)) (node (lf 98968060313746) (lf 958565) (lf 3408241) (lf 98968060313746)))) (node (node (node (lf 1335431) (lf 1396146674501828630) (lf 108807456308923179341512744) (lf 3359103)) (node (lf 14161240211) (lf 126457260597382) (lf 132506789224625) (lf 16241680498)) (node (lf 1318945) (lf 63228026216531) (lf 25636634718) (lf 136355146301546)) (node (lf 58827831861259) (lf 120410617757850) (lf 3293511) (lf 58827831861259))) (node (node (lf 110511187435657) (lf 1414163272303001642) (lf 59930565173323) (lf 128652524994576)) (node (lf 5838659591) (lf 58829979623499) (lf 134156727894194) (lf 16241279022)) (node (lf 319523) (lf 1089988771796639890) (lf 3482023) (lf 319523)) (node (lf 15906250925) (lf 6376087639) (lf 3440987) (lf 15906250925))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 62129722712109) (lf 10940022812)) (node (lf 1269787) (lf 6241787981) (lf 139104664576181) (lf 16643981370)) (node (lf 1482921) (lf 12617996333166656897094) (lf 3326251) (lf 1482921)) (node (lf 132503030800529) (lf 1859683) (lf 3506535) (lf 132503030800529))) (node (node (lf 936845490254913672) (lf 1679561) (lf 139104396091565) (lf 442403)) (node (lf 1286173) (lf 62128917192783) (lf 16712106216) (lf 14630559834)) (node (lf 7046766631) (lf 53332287332377) (lf 3440955) (lf 7046766631)) (node (lf 4094074931) (lf 1612345848116297766) (lf 3391859) (lf 4094074931)))) (node (node (node (lf 89070240874630) (lf 66524279136309) (lf 132506789404873) (lf 3473791)) (node (lf 99516339658901) (lf 7047028807) (lf 132506722107568) (lf 16912769148)) (node (lf 6509830169) (lf 102157552558725185994768402) (lf 8658034801) (lf 138555109113976)) (node (lf 1417261) (lf 53332555816989) (lf 3359055) (lf 1417261))) (node (node (lf 221195) (lf 1548349) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 83573018345606) (lf 99739700883462732043010058) (lf 68727597867123) (lf 639030)) (node (lf 1368227) (lf 6241820755) (lf 3408159) (lf 1368227)) (node (lf 3154468903) (lf 778319) (lf 3342685) (lf 3154468903))) (node (node (lf 385041) (lf 1515697) (lf 68727060930637) (lf 10469531676)) (node (lf 3959644179) (lf 13758980237) (lf 136905641074869) (lf 14630469710)) (node (lf 30239724216359) (lf 118211661586583) (lf 3522863) (lf 30239724216359)) (node (lf 32439284441139) (lf 106994141370980030466244642) (lf 3391851) (lf 32439284441139))) (node (node (lf 5570224147) (lf 1630279) (lf 1135037413930401964) (lf 1335363)) (node (lf 103914386186389) (lf 123709085556881) (lf 2072701) (lf 138553095848026)) (node (lf 11879653543) (lf 51133398278219) (lf 3178813) (lf 11879653543)) (node (lf 12685058227) (lf 127558852821190) (lf 3178869) (lf 12685058227)))) (node (node (node (lf 2617434119) (lf 12416622745) (lf 136905372803273) (lf 85771570872336)) (node (lf 1237015) (lf 14027399367) (lf 64329148424243) (lf 639022)) (node (lf 123705863938201) (lf 133605092925651) (lf 3187075) (lf 123705863938201)) (node (lf 4094042157) (lf 68725987057741) (lf 3277139) (lf 4094042157))) (node (node (lf 10403029131) (lf 11658617006051033448476) (lf 129758144512202) (lf 117657945423896)) (node (lf 101715094462613) (lf 129206375243915) (lf 68727329415221) (lf 16107044918)) (node (lf 368681) (lf 7852499029) (lf 3195173) (lf 368681)) (node (lf 62125695688745) (lf 53332287299617) (lf 3490145) (lf 62125695688745))) (node (node (lf 647179) (lf 581699) (lf 110016824881924623227781164) (lf 10469810204)) (node (lf 6107389979) (lf 44535523139655) (lf 2039929) (lf 15704342606)) (node (lf 56628540137479) (lf 14430027926) (lf 3424567) (lf 56628540137479)) (node (lf 63225610002451) (lf 133056612294818) (lf 3244397) (lf 63225610002451))) (node (node (lf 10134659219) (lf 47834057990151) (lf 62129722695761) (lf 14631067738)) (node (lf 720662262378037388) (lf 132505178546321) (lf 14020102025498824769596) (lf 136354475212896)) (node (lf 15637815465) (lf 12765570287955625000986) (lf 3547567) (lf 15637815465)) (node (lf 12416622741) (lf 127008761233574) (lf 3375481) (lf 12416622741))))) (node (node (node (node (lf 9518817198302440800262) (lf 31339772796951) (lf 66527500755017) (lf 3375485)) (node (lf 12013723795) (lf 118210990497927) (lf 132507057856721) (lf 15704809578)) (node (lf 270359) (lf 50033618231379) (lf 16980541628) (lf 136354877866086)) (node (lf 32438747504683) (lf 14698561690) (lf 3293509) (lf 32438747504683))) (node (node (lf 13356032135) (lf 136901614182553) (lf 1117020816129196200) (lf 9664315408)) (node (lf 5838659603) (lf 1663051) (lf 134706483716307) (lf 15435874350)) (node (lf 15100813465) (lf 120410953375891) (lf 3326211) (lf 15100813465)) (node (lf 11611234445) (lf 6510338135) (lf 3490135) (lf 11611234445))) (node (node (lf 86321394720907) (lf 16980091053) (lf 1941613) (lf 136349643374616)) (node (lf 828746454143238280) (lf 5436448843) (lf 136905641320661) (lf 827450)) (node (lf 1417379) (lf 1761367) (lf 3195179) (lf 1417379)) (node (lf 132503030833297) (lf 1843408) (lf 3359079) (lf 132503030833297))) (node (node (lf 97316510998665) (lf 696393) (lf 139104127639725) (lf 138548935098396)) (node (lf 119857237680274) (lf 53331750412365) (lf 13872528070710125068344) (lf 123159664394326)) (node (lf 126455045701766) (lf 53332287348761) (lf 3309881) (lf 126455045701766)) (node (lf 133052988022946) (lf 1892455) (lf 3457393) (lf 133052988022946)))) (node (node (node (lf 1204363) (lf 1396146674501730326) (lf 108807751456828358694338600) (lf 3383707)) (node (lf 14161436819) (lf 1646665) (lf 132506990739664) (lf 16643981347)) (node (lf 2214830105) (lf 50033618214931) (lf 8658067577) (lf 138554169589866)) (node (lf 90067113590792198824411146) (lf 53332555817045) (lf 3342663) (lf 90067113590792198824411146))) (node (node (lf 110512261243017) (lf 1414163272303001626) (lf 59930565173291) (lf 131951059927056)) (node (lf 5838921751) (lf 58829979639883) (lf 134156727763122) (lf 16643981358)) (node (lf 352291) (lf 1089990970819895442) (lf 3514795) (lf 352291)) (node (lf 15906349229) (lf 6376087631) (lf 3490139) (lf 15906349229))) (node (node (lf 112710479126669) (lf 1135011022027194524) (lf 68726792478797) (lf 10469359644)) (node (lf 3959660571) (lf 7315628109) (lf 134706483601589) (lf 16912449594)) (node (lf 1482925) (lf 12617996333166656897046) (lf 3408175) (lf 1482925)) (node (lf 16174686353) (lf 63229100089443) (lf 3211625) (lf 16174686353))) (node (node (lf 7674638256168252833928) (lf 1745097) (lf 132507057627309) (lf 1335350)) (node (lf 33537319477275) (lf 53331750412305) (lf 136905574121656) (lf 126458467762266)) (node (lf 3825606697) (lf 66526963769417) (lf 3473723) (lf 3825606697)) (node (lf 4094107701) (lf 1612345848116068390) (lf 3424627) (lf 4094107701)))) (node (node (node (lf 188423) (lf 66524279136297) (lf 132506789404841) (lf 3506559)) (node (lf 117108525703317) (lf 5973352521) (lf 1085497268139327664) (lf 442414)) (node (lf 6509830161) (lf 102158438002440724053245970) (lf 8658034785) (lf 6509830161)) (node (lf 3288703019) (lf 68725718605853) (lf 3457359) (lf 3288703019))) (node (node (lf 352267) (lf 68723570860085) (lf 1630362445917274154) (lf 10200924184)) (node (lf 117657878806662) (lf 99740291233316286277107722) (lf 66528306159701) (lf 14362001462)) (node (lf 1400995) (lf 7852433491) (lf 3490079) (lf 1400995)) (node (lf 1360113478899417126) (lf 1843297) (lf 3318163) (lf 1360113478899417126))) (node (node (lf 647185) (lf 1515681) (lf 68727060930605) (lf 10469621788)) (node (lf 6107127827) (lf 15906513101) (lf 1117027414004367540) (lf 15033172046)) (node (lf 56628540153895) (lf 14430126278) (lf 3178801) (lf 56628540153895)) (node (lf 63225878454323) (lf 133606435250403) (lf 3457387) (lf 63225878454323))) (node (node (lf 3422773267) (lf 47834058006599) (lf 1135039063399170220) (lf 639011)) (node (lf 103914386186381) (lf 132505178579089) (lf 68727329366109) (lf 126458870415456)) (node (lf 12416524455) (lf 51133398278171) (lf 3244349) (lf 12416524455)) (node (lf 12148170901) (lf 127558852821158) (lf 3277173) (lf 12148170901)))) (node (node (node (lf 4764917767) (lf 16711622837) (lf 136905372803241) (lf 10939924496)) (node (lf 3691192343) (lf 15638012103) (lf 1666395641519816786) (lf 14362001454)) (node (lf 10805813393) (lf 118211795902611) (lf 3195139) (lf 10805813393)) (node (lf 7315267629) (lf 53332555702301) (lf 3342675) (lf 7315267629))) (node (node (lf 11476770955) (lf 11658900734476825231388) (lf 129758144512170) (lf 119856968712216)) (node (lf 101715094462601) (lf 129207314768011) (lf 68727597867093) (lf 639034)) (node (lf 434217) (lf 16443416787) (lf 3309861) (lf 434217)) (node (lf 62125695672337) (lf 106390194929471084095537232) (lf 3514795) (lf 62125695672337))) (node (node (lf 385031) (lf 614467) (lf 139104396091627) (lf 126454307012636)) (node (lf 50031738707987) (lf 5436465227) (lf 66528306077785) (lf 16107044942)) (node (lf 88858040197222780681601030) (lf 118211594469526) (lf 3473719) (lf 88858040197222780681601030)) (node (lf 63225878437907) (lf 827491) (lf 3309933) (lf 63225878437907))) (node (node (lf 10403094675) (lf 56630151012359) (lf 13577380161132188991568) (lf 15033720928)) (node (lf 846764701413228692) (lf 132506252353681) (lf 14020102025498287898684) (lf 138553498501216)) (node (lf 15637881001) (lf 12765570287955624935450) (lf 3178821) (lf 15637881001)) (node (lf 16443187381) (lf 1908841) (lf 3424633) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 30239992635415) (lf 66528037642313) (lf 3391869)) (node (lf 14161207443) (lf 127008023044231) (lf 132507057856689) (lf 16107044899)) (node (lf 221207) (lf 63227757764691) (lf 16980476092) (lf 138553901154406)) (node (lf 32438747488267) (lf 14698496154) (lf 3342661) (lf 32438747488267))) (node (node (lf 84122371432583) (lf 33539064487963) (lf 1117024664621220008) (lf 119856431841296)) (node (lf 47832446984211) (lf 50033081294923) (lf 134706483716275) (lf 15704342574)) (node (lf 15100813457) (lf 133605092909203) (lf 3350935) (lf 15100813457)) (node (lf 15906218155) (lf 6510338127) (lf 3359067) (lf 15906218155))) (node (node (lf 95117487743115) (lf 16980091037) (lf 68727060930667) (lf 138548666662936)) (node (lf 828750302635278472) (lf 6241755211) (lf 136905641320629) (lf 15435874362)) (node (lf 1482915) (lf 48934106587207) (lf 3244331) (lf 1482915)) (node (lf 11879653521) (lf 1843360) (lf 3424615) (lf 11879653521))) (node (node (lf 792721505079361672) (lf 696397) (lf 130307900154029) (lf 376867)) (node (lf 119857237680266) (lf 62127843434573) (lf 13872528070709319761976) (lf 136353804124246)) (node (lf 3288670247) (lf 66526426882073) (lf 3359035) (lf 3288670247)) (node (lf 1482805) (lf 57731273482311) (lf 3482023) (lf 1482805)))) (node (node (node (lf 1335435) (lf 1396146124410372118) (lf 108807751488355205353373736) (lf 3408255)) (node (lf 86321931657363) (lf 5436416071) (lf 132506990739632) (lf 16644333688)) (node (lf 6509830173) (lf 63227757748243) (lf 8658067569) (lf 136355548954736)) (node (lf 129204227498123) (lf 53332555817037) (lf 3162443) (lf 129204227498123))) (node (node (lf 900812294115631238) (lf 1414163272302936090) (lf 58830516477995) (lf 136349106503696)) (node (lf 118207768879251) (lf 50033081278475) (lf 133605831098546) (lf 16912449582)) (node (lf 417827) (lf 1744981) (lf 3547567) (lf 417827)) (node (lf 15906218125) (lf 778331) (lf 3539291) (lf 15906218125))) (node (node (lf 112711552966797) (lf 1548473) (lf 68726792478765) (lf 10469425180)) (node (lf 6107144219) (lf 14027432139) (lf 139104933028053) (lf 639043)) (node (lf 98967590600866) (lf 12617996333166656798742) (lf 3440943) (lf 98967590600866)) (node (lf 1080961228892078224) (lf 106993846205060452603936802) (lf 3309929) (lf 1080961228892078224))) (node (node (lf 1812127763) (lf 1745101) (lf 139104127393965) (lf 475171)) (node (lf 51131384602653) (lf 62128917192777) (lf 16712106168) (lf 131956025983066)) (node (lf 7046832169) (lf 66526963769369) (lf 3506491) (lf 7046832169)) (node (lf 7852204085) (lf 1612345298024710182) (lf 3506547) (lf 7852204085)))) (node (node (node (lf 319495) (lf 66524279136281) (lf 136904835915977) (lf 3539327)) (node (lf 954862087250813074) (lf 7047094345) (lf 1990771) (lf 475182)) (node (lf 88521223381137) (lf 102158438020455122562727954) (lf 8657969249) (lf 88521223381137)) (node (lf 4094009387) (lf 68725987057749) (lf 3490127) (lf 4094009387))) (node (node (lf 614411) (lf 68723570860077) (lf 1630361895557480490) (lf 10200989720)) (node (lf 31338296188951) (lf 129207314784459) (lf 66528306159669) (lf 14630469686)) (node (lf 1466531) (lf 6241853525) (lf 3522847) (lf 1466531)) (node (lf 1450033) (lf 53332555800657) (lf 3375457) (lf 1450033))) (node (node (lf 5301985297) (lf 1450145) (lf 110016382146554406048989228) (lf 119857237147676)) (node (lf 3959644171) (lf 14027432077) (lf 1135041812513849524) (lf 827470)) (node (lf 30239724199943) (lf 14430126230) (lf 3309875) (lf 30239724199943)) (node (lf 32439284424723) (lf 128658297348258) (lf 3506539) (lf 32439284424723))) (node (node (lf 5570256915) (lf 56630151028807) (lf 1974385) (lf 1335374)) (node (lf 103914386137229) (lf 132506252353737) (lf 14020102025498824900700) (lf 128657893703776)) (node (lf 15637749927) (lf 51133398212635) (lf 3309885) (lf 15637749927)) (node (lf 16443154611) (lf 1044962122311188646) (lf 3309941) (lf 16443154611)))) (node (node (node (lf 13355786375) (lf 12416524441) (lf 132506789159081) (lf 9664053264)) (node (lf 5838675991) (lf 15638077641) (lf 1666395641519816754) (lf 14630469678)) (node (lf 123705863938193) (lf 133605361361107) (lf 3227907) (lf 123705863938193)) (node (lf 7315365933) (lf 68725987057693) (lf 3359063) (lf 7315365933))) (node (node (lf 11476885643) (lf 12685058205) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 101715094446217) (lf 119860459298954) (lf 68727597867061) (lf 14362001466)) (node (lf 827433) (lf 14295916693) (lf 3326245) (lf 827433)) (node (lf 11216124826914660876304) (lf 106390194929471084095537184) (lf 3162467) (lf 11216124826914660876304))) (node (node (lf 647175) (lf 680003) (lf 132507057873101) (lf 128653330300956)) (node (lf 120407060603027) (lf 5436465223) (lf 66528305946681) (lf 16241279054)) (node (lf 88859811084653856798556166) (lf 53332287348821) (lf 3506487) (lf 88859811084653856798556166)) (node (lf 92487031301390908245950482) (lf 860261) (lf 3285391) (lf 92487031301390908245950482))) (node (node (lf 12013707411) (lf 98531217785703672605851654) (lf 13577380161132188991536) (lf 1335397)) (node (lf 846764701413228684) (lf 1008921229187940496) (lf 139104664527037) (lf 15435874405)) (node (lf 15637749897) (lf 12765570287405265141786) (lf 3195205) (lf 15637749897)) (node (lf 12685058197) (lf 66528037642343) (lf 3449251) (lf 12685058197))))) (node (node (node (node (lf 1204359) (lf 1396146674501828646) (lf 66528037642281) (lf 3416479)) (node (lf 12013756563) (lf 117661167575174) (lf 132507057660081) (lf 16107462768)) (node (lf 1288081172622163990) (lf 63228026200147) (lf 1056863) (lf 131957099724906)) (node (lf 58827831894059) (lf 120410617757850) (lf 3211591) (lf 58827831894059))) (node (node (lf 92919001391241) (lf 32439015923739) (lf 1925227) (lf 123154966773776)) (node (lf 3691175943) (lf 58829174317131) (lf 134156727894226) (lf 16107044910)) (node (lf 1335331) (lf 981902380739747986) (lf 3449251) (lf 1335331)) (node (lf 12685025453) (lf 794719) (lf 3391835) (lf 12685025453))) (node (node (lf 95118293049483) (lf 139100905971869) (lf 62129722712141) (lf 10469269532)) (node (lf 828750302635262088) (lf 7315497035) (lf 139104664576213) (lf 16107044922)) (node (lf 1417385) (lf 48934106488855) (lf 3309867) (lf 1417385)) (node (lf 16174686377) (lf 15101198496) (lf 3457383) (lf 16174686377))) (node (node (lf 936845490254913676) (lf 11953940565911115726914) (lf 139104396091597) (lf 1335342)) (node (lf 119857170497674) (lf 53331750412361) (lf 136905641238713) (lf 123159932829786)) (node (lf 3825541159) (lf 66526963769429) (lf 3391803) (lf 3825541159)) (node (lf 3825639475) (lf 1612345848116297798) (lf 3359091) (lf 3825639475)))) (node (node (node (lf 1335443) (lf 1515577) (lf 136905372803303) (lf 3441023)) (node (lf 117108257235091) (lf 5973286983) (lf 132506990543024) (lf 16912449571)) (node (lf 2214797329) (lf 63228026183699) (lf 8658067553) (lf 138554572243056)) (node (lf 94569476931722) (lf 68725987057755) (lf 3244363) (lf 94569476931722))) (node (node (lf 1138699) (lf 1414162721943142426) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 118207768879239) (lf 58829174300683) (lf 2007157) (lf 475190)) (node (lf 811043) (lf 5973385299) (lf 3383707) (lf 811043)) (node (lf 8707709976289488486540) (lf 778327) (lf 3244381) (lf 8707709976289488486540))) (node (node (lf 918828891648401546) (lf 1548449) (lf 59930564993069) (lf 10469457948)) (node (lf 50031738724379) (lf 15906480331) (lf 139104933028021) (lf 14362001486)) (node (lf 1368103) (lf 12617996332616565440534) (lf 3457327) (lf 1368103)) (node (lf 1466419) (lf 106994141352965631956762658) (lf 3342697) (lf 1466419))) (node (node (lf 3422740499) (lf 14228750536) (lf 1080994218401956012) (lf 1335354)) (node (lf 88521223397525) (lf 132506252353741) (lf 16712007864) (lf 136354072559706)) (node (lf 7046897705) (lf 1794139) (lf 3522875) (lf 7046897705)) (node (lf 12416622771) (lf 128108608643271) (lf 3539315) (lf 12416622771)))) (node (node (node (lf 581639) (lf 11511308765289616048152) (lf 136904835915945) (lf 83572547584016)) (node (lf 954862087519248530) (lf 7047159881) (lf 64329148555347) (lf 548910)) (node (lf 10805813401) (lf 120410953392339) (lf 3162371) (lf 10805813401)) (node (lf 7315234859) (lf 53332555767837) (lf 3162451) (lf 7315234859))) (node (node (lf 2885902347) (lf 68723570860061) (lf 130307900334283) (lf 10201186328)) (node (lf 84122774184073) (lf 120410282221707) (lf 68727329415253) (lf 15033172022)) (node (lf 1859747) (lf 7852466261) (lf 3178789) (lf 1859747)) (node (lf 62125695688749) (lf 53332555800609) (lf 3408225) (lf 62125695688749))) (node (node (lf 385035) (lf 103366442483872) (lf 110016824868412175078228012) (lf 123155772080156)) (node (lf 6107127819) (lf 1062963875027697804) (lf 1135043461982617780) (lf 15435874382)) (node (lf 56628540203047) (lf 118211594469526) (lf 3408183) (lf 56628540203047)) (node (lf 63225878470707) (lf 133056343859362) (lf 3539307) (lf 63225878470707))) (node (node (lf 5570453523) (lf 56630687948871) (lf 70926084186217) (lf 14630469667)) (node (lf 6936696433977169445004) (lf 123709085524113) (lf 14020102025498824900668) (lf 131956428636256)) (node (lf 12416589993) (lf 12765570287955625001034) (lf 3350935) (lf 12416589993)) (node (lf 12685090997) (lf 127558852591782) (lf 3252619) (lf 12685090997)))) (node (node (node (lf 11208417415) (lf 16711622825) (lf 136904835670185) (lf 9664118800)) (node (lf 47832447000599) (lf 15638012041) (lf 1666395641519685682) (lf 15033172014)) (node (lf 15100813469) (lf 133604958691475) (lf 3260675) (lf 15100813469)) (node (lf 11879686315) (lf 105181121517887267174711324) (lf 3424599) (lf 11879686315))) (node (node (lf 13624369291) (lf 16980091061) (lf 129758144315562) (lf 128653061865496)) (node (lf 6789122479188201341064) (lf 128656552321162) (lf 112434676543674628493180980) (lf 14630469690)) (node (lf 10773348927599370633250) (lf 16443416725) (lf 3211559) (lf 10773348927599370633250)) (node (lf 11879686289) (lf 106390194929471084095471648) (lf 3309923) (lf 11879686289))) (node (node (lf 647215) (lf 811075) (lf 132507057873069) (lf 131951865233436)) (node (lf 120407060603019) (lf 12322848423588720623686) (lf 13872528070710125199448) (lf 16643981390)) (node (lf 127004935774343) (lf 53332287348809) (lf 3522871) (lf 127004935774343)) (node (lf 133602810945683) (lf 893029) (lf 3375473) (lf 133602810945683))) (node (node (lf 14161191059) (lf 98531217821732469624815622) (lf 13577380161132188794928) (lf 15436374118)) (node (lf 846764701413179532) (lf 1080978823225868432) (lf 16980541676) (lf 16912449637)) (node (lf 8560118009301034123400) (lf 120410684874907) (lf 3227973) (lf 8560118009301034123400)) (node (lf 16443220149) (lf 62129454243913) (lf 3187075) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115a389c32106a5 0xe9416f471587be 0x17f42a6471785d2 0xff437c454d8b8a) (w 0x17f42fd47198de6 0x1c7606c86c08e37 0x137a38fc3d307e1 0x364362472187fa)) (q (w 0x182428447238dd6 0x182c2fc47258a5e 0x1ca630586088e4f 0xf04395c5090b6a) (w 0x159630585648e5b 0x17e2397c5290b8d 0x1cc628487298e52 0x177a399c1750849))) (q (q (w 0x14b429a47358c16 0x15fc2fb85d88e6f 0x6ca22bc26708ae 0x184c284473982ae) (w 0x142429686148e77 0x9c41a445358a6a 0x1cfe05783588e7b 0x13da3a0c1fb09ad)) (q (w 0x1d0e28584bd0466 0x170a3a2c29906b1 0x7822e1c47b0e6a 0x116c245473583de) (w 0x1d2612280fc8e8f 0x180a3a5c1230789 0x16ec2dc452f8a5e 0x1d3e2f285928e9b)))) (q (q (q (w 0x15622cac5bb0b29 0x182c2d245278a4e 0x159e30385668ab3 0x19e400845318a62) (w 0x19e634880108b4b 0x4233dc67b0021 0x14942c2466f8cde 0x14223a8c53d04ce)) (q (w 0x14a42a747538c1e 0x39400580e28a9f 0xec41d786ce81c7 0x1d560e7822a81cb) (w 0x16723abc5fd0b3d 0x19ac00847598c16 0x1d6e2f286108cd7 0x16d22a8c52d0aa1))) (q (q (w 0x181c302475d8eb2 0x14ce29585328ebf 0x14ae29585b9077d 0x5323b0c57b04cd) (w 0x149429e46918d22 0x13042764525827e 0x1d8e04380108a7b 0x10ea3b2c4c10951)) (q (w 0x182c2c8476787a6 0x169a3b5c5b50ed3 0x142c37c476d8c0e 0x145437c476f8a1e) (w 0xebc34d47718a22 0x1dd61d886988ee7 0x423bbc3b10dbd 0x19d400847798cce))))) (q (q (q (q (w 0x1dee0f980968ceb 0x124218dc31b06a9 0x196a3bec17102ea 0x184a362c6c50196) (w 0x144c38646138b76 0x178a386c7710dee 0x10fc1ec45298a52 0xd843554771807e)) (q (w 0xe4c373477f8d36 0x10fa3c0c6570df6 0x8b23c1c1a10356 0x17aa3c2c237030e) (w 0x1e1e2b485eb8bfa 0x1baa3c4c03b00c9 0x9ba3c5c6b502ae 0x181c2ab478d862e))) (q (q (w 0x14bc2f3478f8bd2 0x179e2ff85168a5f 0x1e4609f80030a6e 0x17a23c9c4b309c5) (w 0x1e3c10447958c0e 0x145c0014797893a 0x1d7c2f045178a32 0x1786258849e8a33)) (q (w 0x1aaa3ccc6070a95 0x15ba3cdc6c9030e 0x4dc1eb452d8a5a 0x15962b2860287af) (w 0x127a3cec4f90456 0x116c21d478f8f1e 0xe9c1d886d28f3f 0x1e8625784fe874f)))) (q (q (q (w 0x17a23d1c45b09fd 0x110c3d045e98f32 0x17942e947998936 0x8aa3d2c56b0ba7) (w 0x1e9411647a783ae 0x181c2e847a58866 0x1923d4c5570ba3 0x121c23747ab838a)) (q (w 0x1eb62218504890f 0x165a3d7c4430915 0x1ec62bd85978bfe 0x1b822c6c5ff0b19) (w 0x111427d47b38962 0x1d663ac85de8f6b 0x17123dbc3210711 0x8c1ad47b98bfa))) (q (q (w 0x1c9c2c847bb803e 0x123c0bc84228e4f 0xdfc1aa47bd8916 0x13bc0fd84d486ff) (w 0x1e6421741fb89d2 0x1efe25784e88f33 0x5ec21047c187f6 0xfca3e1c4e909da)) (q (w 0x179c2bd47c582c2 0x1e422bdc2670006 0x3da2f3c1d103aa 0x423c8c0470482) (w 0xbd413741418282 0x1d463a8813e85eb 0xea634d83a90d39 0x1f1e34c83a50d3d)))))) (q (q (q (q (q (w 0xe123e4c32106a9 0xc741c147cb856a 0x13a40bd84ec8f9b 0x1a4c028861e82f7) (w 0x142439484e28c3f 0xef23e7c4b10e53 0x1db430647d18e56 0x1f5628483770fa7)) (q (w 0x1f5e1d0850f071e 0x1f6615282ad0af5 0xafa3edc3d3094d 0xafe1c18381007e) (w 0x13fc0fb81ab0299 0x12823eec4ed02f6 0x137a3efc435044e 0xfc425383fb095e))) (q (q (w 0x1f8e0e3848c8fc3 0x41a3f2c445085d 0xc0c2bd47e781b2 0xd341a480a30fd3) (w 0x1fa618587e88fd7 0x41a17ac2ef05e9 0xc5c15e47ed8196 0xe3c1bd47ef84de)) (q (w 0x1fce23084388fe3 0xbb61ff82ed08f5 0x130c0a6845f0849 0x1dac16f47f58996) (w 0x24c325476b8782 0x1fe622d86ac8fef 0x7bc3fdc45f0299 0x7be276817b0f86)))) (q (q (q (w 0x142c3fcc7f90d4d 0x104c1f947fd8a22 0x200617383c08fff 0xf9a401c10d0c95) (w 0x18ca402c5bf07a2 0x184c2d148078222 0x1f9a309c34d0a12 0x183428447e78a6a)) (q (w 0x1814303860c9013 0x203627a880b8a12 0x12bc26386ad071e 0x16162c28266901f) (w 0x1fe2408c0c10c65 0xef41e0838f05d2 0x1fe601280be877b 0x1ffa409c60309ed))) (q (q (w 0x57e0a6847302be 0x1fd41f8802307e5 0x132c263815f028e 0x57e13683d3094e) (w 0xf9c284875b0b8d 0x1f0a2e3c6a707fa 0x13b23adc17b0ff6 0xd5404187fb8e6a)) (q (w 0x205617083c28fff 0x7ce0f081f30681 0x179440bc6110a11 0x171e2e386a29033) (w 0x13a22e1c5c307cd 0x36434a44838906 0xf9c1fd84e89037 0x142430785fd0b8a))))) (q (q (q (q (w 0x1a8c13b83ab103b 0x130c25383c90986 0xff417485c2903f 0x168e2dd85a28b87) (w 0x184e34980ab0c25 0x1dfc410c2770756 0x208434c48238d36 0xd4c410c69b0d46)) (q (w 0xd02412c69d0512 0x209e1c987f78fee 0x1d2e1b2874b0c65 0x208c34f86ab104a) (w 0xa241a9869b103e 0x207e351869d0d32 0x208e0f0800b031d 0x1852412c2e105bd))) (q (q (w 0x142411788298a5a 0x207e1c0881e9057 0x1c82144c28906a5 0x20b635387318e62) (w 0x2c417c66703c1 0x132c256826d057a 0xe0a418c437094e 0x12b441882bb0ec6)) (q (w 0x1d8e40f84370cce 0x18542afc5790abd 0x85440fc5090412 0x841aa409f813e) (w 0x1cac1dd402186a6 0x2082418c2e10e57 0x20863b1869d0042 0x12ac26186670ff5)))) (q (q (q (w 0x84003877f0986 0x1d2c35548338ec6 0x20d241bc4c3106b 0x199c41b84ab0ff6) (w 0x1d8c010869b000e 0x13823fdc8330d3e 0x1fec4104833841e 0x140c0f881e08ff7)) (q (w 0x132c41748218cce 0x20d621b84a7095a 0x1c41a83810ff5 0x1fd43e240078ec6) (w 0xd5404181e08ec7 0x129c25684cb0cce 0x1d8a3e2c00707a6 0x8323b1c3d3028e))) (q (q (w 0xa1c1f847f58abe 0x1d8c239814d0826 0x199c0af826d0f8a 0xf4c25384c70996) (w 0xf4c0f74007800e 0x1aac26184a70956 0x1e33380070ffa 0x20320afc0210511)) (q (w 0x143425381ef895e 0x9c41a942898d5a 0x1f0c35585c30ec7 0x1a8c353850d0d32) (w 0x170c3e186aa8f8b 0x1f1434d869904ee 0x129435186a70a1a 0x7bc25544a58792))))))) (q (q (q (q (q (q (w 0x14342218289094a 0xe3c1d0845d0d4e 0x1c13784610d5a 0x129613b86128513) (w 0x9bc2e1c2d30785 0xa2434f80070c27 0x1f1601e818e8513 0xb3c14483810d39)) (q (w 0x208a144c00704de 0x129c256844103ea 0xb3c232828907a6 0x1e333800704de) (w 0x110c3e1851503dd 0x1184356838f0d4e 0xcec3e141ef8742 0x1c0f7828984de))) (q (q (w 0x1fee40c85e283df 0x1a64174881988f6 0xff428a83a10886 0x1a7c0f786a30d56) (w 0x1d641a441ef8d4e 0x1454174827708f6 0x204605a88108eb3 0x1d6a3acc7590d31)) (q (w 0x1d6e33384ed0436 0x192a411c0ab0695 0x8c406480eb01f6 0xef427d83790212) (w 0x17f42da86030b52 0xd242ce859f0c16 0x1d6c3bf869904ee 0xc6419e833b0d36)))) (q (q (q (w 0x1ab4137850f071e 0x110c0f7845b08ba 0xe8435180070602 0xff43ac40eb8d3e) (w 0x18720f7c6ab0efe 0x1f1422043bd8226 0x11941c286670946 0x1a7418e826f059e)) (q (w 0x41a3acc00701d6 0x1d643e1475b8156 0x1a7418e826f08ba 0x1a9c0f7800701d6) (w 0x1a6c13783a308ba 0x3ac34e8321063a 0x1c18084430d3e 0xc6430940eb8d46))) (q (q (w 0x3ac2e1828883df 0x120c1e14289800e 0xa2422e826f0676 0x3aa144c0eb000e) (w 0xf0c07544838b86 0xff417088188c27 0xea430984430d4e 0x120c137831d0632)) (q (w 0xa2435587fd000e 0x14c30e42898d46 0x1a6417dc2fb0907 0x3ac14483c30c27) (w 0xfcc0b984ee81d7 0x11940a64289882e 0x1d6619d84c504de 0x20661e9828909da))))) (q (q (q (q (w 0x2c41ac18f0881 0x9bc19382cf08ca 0x13043ee8502906f 0x11043e283848fbb) (w 0xc7413782cf08ca 0x99a232c69d07a6 0x22c39a457f8afe 0xa2440c87590952)) (q (w 0x199c00380eb07a6 0x1f16174872a8eb3 0x1ab41c783a10d32 0xefc08480c09033) (w 0x181c1f885b706a2 0x13d40a48605084a 0x12bc3a084d70402 0x11ec28c84f486a3))) (q (q (w 0xfcc14281608a33 0x20ba2dbc42507e2 0xd4425485b70292 0xc94319869905d2) (w 0xe3c40c877f06da 0x199c13784610d5a 0x3ac1e980070886 0xe843ac86ab0d4e)) (q (w 0xfcc011828686a3 0x1094302c3f10b6f 0xfec3024819828e 0x17942d08348905f) (w 0x11ec1fc85e304e2 0x18141fd842502ea 0x1a6c3bf869905d2 0xc0422183510632)))) (q (q (q (w 0x1a9c07583d3000e 0xfe21a8c3a10eb2 0x11ea2f1c3f10e66 0xd44232473387f6) (w 0xd4607580070cce 0x20da0f7c1ef000d 0x7bc1b780070cce 0x3ac1e983510d3e)) (q (w 0x20e612783c4906f 0x2064254882108e5 0x20dc136831f0676 0xd4434f81ef000e) (w 0x11943ac80eb07a6 0x7be07580070cce 0x20d218fc40f09d1 0x5841fc4351857a))) (q (q (w 0x104c1a88005050e 0xc7418c83d30c0a 0x7bc22f845d04de 0x7be07580070cce) (w 0x103c137833b09d1 0x1ab428686a708ba 0x7bc3fe86ab0fba 0x1e003866701d6)) (q (w 0x13fa075c0d9045d 0x1efc27a41ef8982 0x440568806850f 0xa8c21f43518cce) (w 0x1d6615a838088cb 0x7bc35647bf8d3a 0xd3a3fec50d0fbb 0x5643f487d9014a)))))) (q (q (q (q (q (w 0x16cc2df83d107da 0xd7415682670b06 0x164c1dd871706be 0x17942da859f0b8a) (w 0x183c308860b0bfa 0xba413b83a30c12 0x1a5c1c785090d32 0xb0421386a10cca)) (q (w 0x1a4c35186a704de 0x9bc3df869b0746 0x1fa4055834e9033 0xf9c1f683ff02b2) (w 0xa8c15684390792 0x17142c9881505be 0x18442fe85e50b3e 0x199434b85090c1e))) (q (q (w 0x1a4c13782c10d42 0x1a7c34c82770ee6 0x57c34d84951032 0x1a8c00386a70ffa) (w 0x1c3ee826f0f7e 0xffc2d988048c23 0x4c00187e90a42 0xd241a682ad0616)) (q (w 0x17242c8859d0e2e 0x16e42da85bb0c16 0xba413b83a30776 0xe8e06b837a855b) (w 0xc0c05487eb0fb2 0x169c1a4834d0616 0x17f42cf860d0c0e 0xf241f343ff8c1e)))) (q (q (q (w 0x1f7606c837a8b3f 0x1d761a6875d0775 0x129a3f5c58304cd 0x1c841f384af0792) (w 0x182c2fe85f90b8a 0xff428886090c1e 0x12b40fa84d68ffb 0x1ff42844805894e)) (q (w 0x205635587fd8a22 0x1a9c1d087fd0d45 0x1a8c3bf869904ee 0x1d6434d869d0d56) (w 0x1aac3a588148ffb 0x1a7c34c82770d36 0x57c34d83a90ffa 0x184413786a30eb2))) (q (q (w 0x66c22b43a98d4e 0xeec17383fe88af 0xeac35086650d2e 0x182c2da838f0a1e) (w 0x5a420643ff8c12 0x17341e883e707da 0x99c2c185b30b7e 0x17141ff835f06ba)) (q (w 0x9dc284860f0bfa 0x1a5c287815f0d36 0x109c24a86a10cca 0x1a8c26c84750582) (w 0x9bc1d486990756 0x123c12a83c682d3 0x1c0b4869f05de 0x18ca0b4c3a904de))))) (q (q (q (q (w 0xffe1b68355015a 0x1dfc2c1c8310f79 0x1a7c1d0838f02be 0x1aac28583a9000e) (w 0xbbc3de45c582d2 0x9bc00381690b8a 0x36411641698752 0x142430a85790ade)) (q (w 0x60428982310d2a 0x10fc34f87c70a0a 0x1aac3de82cd05ea 0x1c0b486ad03de) (w 0x1f620b4c3a904de 0x100c00c830b0606 0xf9c1f682df0692 0x182c2e485910b3a))) (q (q (w 0x1d742dc85b50b76 0xea613b85130776 0x1efa2cec7b104cd 0x18720b4c26f02d2) (w 0x171608985b98396 0x73c0c080eb0d29 0x1726104869281d7 0xf12304c5bb0b55)) (q (w 0x1a7c276860f84a6 0x9dc3b9881d0a1e 0x199c3ff869b0d32 0x20a428446118d46) (w 0x32441586948e97 0x73c21f83890302 0x7bc30886ac8ebb 0x129c1e484ab000e)))) (q (q (q (w 0xab2308c1690986 0x1a9a156c38f08a2 0x1a6440782ad0b06 0x1a5c0af869b0efe) (w 0x109c24a86a10cca 0xe3c3518611000e 0xab60b484c70d5a 0x1c822c1c82d0d45)) (q (w 0x2042393c7170e4e 0x138c1a6820f0132 0x182c2f285f90b42 0x1dac2c885930212) (w 0x1a9c3de82e105be 0x1a6c3bf82770e4e 0xe04151869902be 0x1aac00382ad0d3a))) (q (q (w 0xcfc25786a30c22 0x49417f42ad82d2 0xbec1e283c304da 0xab434f83c30d32) (w 0x57c3b942ad82d2 0x1a4a156c2ad0b27 0x33c34a409f813e 0x179604983408b43)) (q (w 0x209c1bd85a10fed 0x169c075843f0546 0x18342bc86070ade 0x27c28486330c2a) (w 0x1aac0b484ab039e 0x1a6c0038611055a 0x15be3a5822a813f 0x27c2bcc4ff0d59)))))))) (q (q (q (q (q (q (q (w 0x7ca04fc2ad000e 0x199c04f83550106 0x27e15684ab02d2 0x1f415d80ef01c1) (w 0xd041c083c50706 0xeec1ce87f681df 0x1644319860b0b6a 0xb843b582df0222)) (q (w 0x1d7415185c70f7a 0x1a6c35186ab04ee 0x15e4077869f0efe 0x27c34e869902be) (w 0x12ac3088169000e 0x164c15684a70792 0x10e402082bc813f 0x131c27f40ef8876))) (q (q (w 0x15e20f9c50b0d5a 0x1a5c1d482ad871e 0x1a4a1d4c6a10cca 0xa8c21c45918156) (w 0x7cc04f45938792 0x1c0b486110d56 0x14243e98378813f 0x7ce13b82de82d3)) (q (w 0x63a2d0c2770e2d 0x21c0f045a78342 0x10433382bd0706 0x129c25681f504da) (w 0x9bc16683c28c0f 0x1d9c1e984390c0e 0x1a52305c007013e 0x6043e680c9045e)))) (q (q (q (w 0xfec26f460d839e 0x181635586050efe 0x17ec2fe85690c19 0x21c00880210c0a) (w 0x12b425786670f9a 0x10415e84a70986 0x1fc215ec69f04da 0x15b42dd85ab01b2)) (q (w 0x3ae1d080eb0d2a 0xf4c21c82bd0ecd 0xaf6305809f000e 0x1a7428280eb0d59) (w 0x1a7c15e826f056a 0x1042d382a30c16 0x1d9c1e984ad0872 0x3ae3338007013e))) (q (q (w 0x1434353840f0915 0xb3428286ad100a 0x1042d3860704de 0x1d9c21c80eb0cce) (w 0x27e003809f07a6 0x1dea075c22d0d29 0x4dc1ea407d80fa 0x5860988160857b)) (q (w 0xf620b1c13102c5 0x4cc0c743d5826e 0x78e09a81e2831f 0x1cd20f0c13503c1) (w 0x144439043d9826a 0x10261ee84088adb 0x9fa25fc3e1097d 0x96c159427f84b2))))) (q (q (q (q (w 0xac612d82b08567 0x1032205c3dd0815 0x4b40ee440d87ba 0x56e094815a83bb) (w 0x115222cc3df08b1 0x97418a445587be 0xc4612e8310862b 0x62a189c25d0625)) (q (w 0x4a40ae418b8256 0x96612c827c82bb 0xf3213ec12f079d 0x4bc1e843cd825e) (w 0xc6e056831a879f 0x1dc21e8c3a10fe1 0x96c3ec45a7826e 0x16ee12e87e88b57))) (q (q (w 0xa290c5210005 0x146c00145238a46 0x147628e80028a37 0x4fa001c51f0005) (w 0x14e409f451f8a6e 0x4fe29d813e8a6f 0x99a29cc57d04cd 0x185428442678b02)) (q (w 0x14ee2ff85bc8a13 0x146a2a1c6010a85 0x180429b451b8c02 0x14e630085388a6f) (w 0x15fa28ec5f70a39 0x1774001457d8bee 0x99e2ee82668007 0x14822bfc5b30b11)))) (q (q (q (w 0x16cc3f545218b66 0x15262bb85488b03 0x42291c5770a45 0x51400841318262) (w 0x4de09b8010828b 0x42093c1270021 0x4d400841338266 0x50e0a18010826b)) (q (w 0x422bbc6710021 0x19fc00845898cfa 0x16f634480108b67 0x422eec6870021) (w 0x1a3400845f78c92 0x17f634180108bf7 0x532008c61b0021 0x340a640098012))) (q (q (w 0x3e007814c801b 0xf320a6c25f04f9 0x97c1e7427d84be 0x5361ed814c84bf) (w 0x97a13ec3db04f9 0xb4c243425f87b6 0xf3e1d7875a879b 0x13b2243c03d0b4d)) (q (w 0xaac0f945a787b2 0x34004813483e7 0x1806067864a8bff 0xc9e193808b0951) (w 0x11fa303c46709fd 0x157c104460b8ff6 0x12a419d84ac8c1b 0x18561e786928c23)))))) (q (q (q (q (q (w 0x11c230dc0db0315 0x192624584910352 0x1a9c3f285d3102d 0x47c07046678d4a) (w 0x19c60f881e0823f 0x1d842a3861b0a2d 0x9cc0cb82cb0b02 0xddc1be803304f2)) (q (w 0x182416f842f086a 0x205c39d874f0ba6 0xaac33286970d42 0x11be0d5846e8a8f) (w 0x178a30dc4ff0a06 0x9cc2bd467d84e2 0xf24217467f84f2 0x1a1e1e4882e8d07))) (q (q (w 0x41a344c3010e79 0x16e424845358a6a 0x1c86291859a8d1b 0x3400780090ef1) (w 0x1cd618084aa8e4f 0xd2a127c24f0a09 0x1114305473d8b22 0x1d2e14287788c17)) (q (w 0xc041c1435b86b6 0x1d7616683808eb7 0xde41bd830f0b55 0x9c416f43ab8756) (w 0x1dc622184f48ed7 0x1dce10d821f0e4d 0x11ca3bdc4430871 0x1a8a3d8c441034a)))) (q (q (q (w 0x6643a847bf8bc6 0x13dc3a18405080e 0x177c301847b08fe 0x1f4e018837c8f8f) (w 0xf243ecc4af0935 0x1fa62c085cc8fcb 0x137a3f5c5230b9d 0x1022343c49b0d0e)) (q (w 0x1de229bc5370b96 0x1fc61aa80210102 0x1fde1c08383007e 0x75c34947fb862e) (w 0x1efa3ffc6950ffb 0x120a3dfc27104ee 0x11443a8480f824a 0x111423d475188a6))) (q (q (w 0x205612984ee9023 0x118c40cc1f70e4d 0x5ec27684ff0a06 0x133430d481d899a) (w 0x203e40783c48c37 0xa8c1c048218d32 0xd3c16f8301104f 0x1d4c39d87570b2a)) (q (w 0x20b618083549053 0x15e625784b10af1 0x252417c1ff09a5 0x25607f80fd00f6) (w 0x20c626f83fb0915 0x1a1a2d4c5a90e36 0x160c3a985eb0e36 0x16a62d483768d0f))))) (q (q (q (q (w 0x20be27f882f0a09 0xab4281800708dd 0x1aa4395826f098e 0x16ea237c6a705d2) (w 0x10d438b82790066 0x199435082ab0a8e 0x165440485d105d2 0xf4c30245478e76)) (q (w 0x16fc0a685470d4a 0xeec202838b0b02 0x1cec38d874d09be 0x1a5c350869b0ea6) (w 0x1a6417486a90d56 0x161c13f472b87c6 0x1c5c20280170a72 0x1cec38d859509be))) (q (q (w 0x1a5c350838b0ea6 0x160c1f182c10d4e 0x1a7415583430d56 0x9fc1318312906b) (w 0x1d4291858b0b36 0xddc1bd80170062 0x16d43b485590e2e 0x1a5c15588350776)) (q (w 0x11bc35382e90cca 0x1aac2c183e30d3a 0xae43a548358686 0xf4c19284390bc6) (w 0x20d43528007013e 0x1aa435585830e56 0x1a7423782c10d4e 0x914325446f8d32)))) (q (q (q (w 0x178e1c885030b07 0xba439d874d0776 0xc041a9472b8d4e 0x20d61bb82710e97) (w 0x1a6423784af0e55 0x160c282446f8d3a 0x1a7441bc3910e57 0xb84245483b88ce)) (q (w 0x1d34233883b0776 0xf8c204483b8e76 0x14e425385cb057a 0xddc14a82e30602) (w 0xcb426385e30776 0xfec0b7883b04de 0x1c6c3b6874d09be 0x1d4c404873b0e52))) (q (q (w 0x1a5c35086a50556 0x11d4354869d0d32 0x9240c7843a8bc7 0xab4282864b0946) (w 0xb342d4483b8722 0xb841d445a98546 0xf4c25186a30f7a 0x27c00386ab0792)) (q (w 0xae441d85a88753 0xc041d480ef0872 0x1aac2f18007013e 0x1a6c354869d0d32) (w 0xd2406d867e8753 0x129c0e783010456 0x9bc0c483c90c22 0x1a541188433085e))))))) (q (q (q (q (q (q (w 0xab4281844308ce 0x1a5c350838d0672 0x36e15584af0cca 0x10d4217819708b1) (w 0x15f41e485d9032f 0xc0c17382e3094e 0x36c1bb83bb0602 0x1d5c3b685d10e9a)) (q (w 0x1d4c404873b0a5a 0x1a5c35082ab0a12 0x36e25784750d5a 0x12bc06d87a30d49) (w 0x1a7434c869b0752 0x14121d4c6a90d5a 0x192c2338459848a 0x110c34145e38722))) (q (q (w 0x131c18c82ad094e 0x129a33fc5e304de 0x10bc13783c9098e 0xb84245844308ce) (w 0x19fc1bb83bb0602 0x17443a684df07f6 0x202439d871b0eda 0x140a33fc2ab0ea6)) (q (w 0x9bc263883d848a 0x20fe1c8864b0bc6 0xb7a420c23f0e4d 0x16d43b48559106a) (w 0x69c39347698776 0xb84245848f0826 0xc4a3b4c5010ed2 0xb9c17188438b3a)))) (q (q (q (w 0xddc1bd83bb00ea 0x10bc2ea86090e9a 0x19fc35448458886 0x128c15c84388cff) (w 0x1e8a156c2ad1076 0x16a421c483b8946 0xc6413782ad1076 0x1a94003809f0602)) (q (w 0xab635486ab0cfe 0x211428081f10ed1 0x1a941e482bd0556 0xc6404f84a70956) (w 0x20fc303826f065a 0xea41a182ad095e 0x1a6434b86a108de 0xab635486ad0d3a))) (q (q (w 0x9dc35183d30f7d 0xea604f83010692 0x148a237c5790d0d 0x10cc1be803700da) (w 0x1f4c29145798556 0x9f4250806f0b56 0x16fc23784430af2 0xe341c585810b0a)) (q (w 0xeec13b827304f2 0x17443a683490696 0x1cec3ab85eb0eda 0x1a9c17487531012) (w 0x1a6433286970d42 0x1612237c69b0612 0x9cc13c838d0af2 0x17441a4834b06ee))))) (q (q (q (q (w 0x1d4c40487570eda 0x9bc352832d0556 0x1a84221846708b6 0xc2441b86650d2e) (w 0x1f522d4c69f0d32 0xb641dd467f8556 0x1db43a6834906ee 0x1d4c404873b0eae)) (q (w 0xc2423785a90d0f 0x1aac34c869f0d36 0x16a600b827e88df 0x64c11647698e2e) (w 0x140c09f86950462 0x199435084af096a 0x1efc1b8849a8f7f 0x1da4155837504fa))) (q (q (w 0x14e42c085870b7e 0x11fc1fe8407080a 0xe3434b86a108f6 0x142429682e90716) (w 0x1cec2ca87530bd6 0x11621bac7250bbe 0xd0c35583750886 0x15ea3dfc3910c96)) (q (w 0xb9c01987d380ba 0xfec1f8827105be 0xdf4187849709be 0x10cc1e586a31036) (w 0x1a5c3508443085e 0x109c1ea82ab0cca 0x20dc22d86a5092a 0x1c6c3b685d10b2a)))) (q (q (q (w 0x1aac3a988090e76 0x1efc353838b071a 0x11be23786990d3e 0x1efe26f816f0811) (w 0xf2c24b87d58e52 0x65c41dc7530e36 0x14e42be85cb0bb2 0x1744155867f060e)) (q (w 0x72c24741979012 0x1a94423c45b108b 0xb8c175861d032e 0x1d341dd82e105ce) (w 0x1ab434b86a10e76 0x212635587c50d4e 0xb8417585b9091d 0xde2425c3bb0b73))) (q (q (w 0x11bc424484d9036 0x11be35686990d3e 0x1a9415583cb085d 0x1a1a424c44308b6) (w 0x11bc156484f8612 0x16a2156c69d0d3e 0xaac21782df0796 0xdd4353845b0d4a)) (q (w 0x17442ca88370886 0x161c35588090e76 0x1a841c683b50a72 0xd9c1b0836b0d2e) (w 0x148c2c5446f8d56 0xc3c01b858b802e 0x10cc1bd87170ed2 0x17443b682ab0cfe)))))) (q (q (q (q (q (w 0x20de39d85951012 0x1da418780310b15 0x162e1bb837b0e2e 0x126c187805d0b55) (w 0xa942c085bf04fa 0x136c1fe88370b16 0x199434b86a108f6 0x17ac1b3836106d6)) (q (w 0x1654404876d0ea6 0xba439285df0e76 0x1cae086872a906f 0xba41df88370886) (w 0xdea428c73b0e9a 0x1a94155881b9036 0x16e41df485388b6 0x1a9c429872b10ab))) (q (q (w 0x20243b6869910a2 0x1a64237873b0e9a 0xefa428c6ab0d3a 0x1db43a6837b0202) (w 0x214e15588090e76 0x215e17480070d4a 0x1cec3a6872b077d 0x10e415183768e57)) (q (w 0x27c1e9830110b3 0xba442b872a90b7 0x182440d485d8d3a 0x129c1e4842f0baa) (w 0x9bc15584c70632 0x110c00384670d4a 0x1d341dc88548bab 0x1a642ea873b0e56)))) (q (q (q (w 0x1a7434c885d0d4e 0x1ab442886a90efe 0x1c5c1f2847a8bab 0x16542ef842f0ed2) (w 0x202439d87250ba2 0x110c00386a50556 0x11643b4c36106d6 0x192c1da86a90d4e)) (q (w 0xe3429c85870722 0xdac1b386970d42 0x131c18c85e49037 0x17942f1826e8bcb) (w 0x17541c8864b1036 0xdb431988510d52 0x1aac34f82ad0efe 0xab6356869d0d32))) (q (q (w 0x175639d874d1095 0x1c9a2f1c85b0f79 0x7260e485e58386 0x16a23efc7df06f9) (w 0xed429c82df0b0e 0xb8c0cb481b86d6 0x20320cbc3bb05ce 0x110c00386a90962)) (q (w 0x12040b584e09097 0xff413e4851880e 0x7a40f5849d09c2 0x16042df8851027e) (w 0x13d427c845308a2 0x1d7c294836b06ce 0x205c3e285eb0e36 0xba425887531012))))) (q (q (q (q (w 0x1cc108820890bb 0x56c2d5813f00da 0xfa4229827b02ca 0x97c23d84810b8e) (w 0x1a8c29f85bf07fa 0x216c1bc85390b02 0x14a41b58367054a 0x1f5c2af87b90eda)) (q (w 0x1d4c40488170f8a 0xc0442582e90a12 0x1a9c42e86a9013e 0x1a8434b8665071e) (w 0x13d2036c6ab0d4a 0xe3c258885d088a 0xab2425c8090ebe 0x1aac425836f0766))) (q (q (w 0x217e35086970cca 0x9f4140874b0935 0x12041fe84db0d46 0x17642df87150336) (w 0x1a5c350857d0b02 0x20d438b419b8516 0xba40cd82a50e2b 0x214c355877f06ce)) (q (w 0x1d4c2f586090b2a 0x1a8434b86651096 0x20dc174873b10be 0x1aac40b85290f8a) (w 0x11be23786ac8337 0x1a8434b86651096 0x1cf241ac19b0d56 0x20bc22183750612)))) (q (q (q (w 0x217c13585a3092a 0x1ab441a819b0e76 0x1a5c33286ab1096 0x59409f419b8d42) (w 0xd4c042832a86eb 0xf5c41ac28106b2 0x116c134826b01de 0x1dfc1d986ad055a)) (q (w 0x95c1fd8832906f 0x110c11885c5091a 0x20dc25884f509f2 0x1d7c3a9871b092a) (w 0x2152419c6ab1012 0x67422a483788b6 0x12c422ac4f509f2 0x15f42ec88370d5a))) (q (q (w 0x1a8441983bf05c6 0x20243af86a70d2e 0x1a94355836706d6 0x14d400983aa8bb3) (w 0x187408a864b019a 0x1a8408483bf05d6 0x10441f843ab8cca 0x17429148338502)) (q (w 0xdec332869701ae 0xc3c39d86090556 0x214c17185850cfe 0xdb431983ab0bb2) (w 0x1a5c350836b06ce 0x1d34304819b06de 0x175206bc6ab0e76 0x1eba1d5c6ad08b6))))))))) (q (q (q (q (q (q (q (q (w 0x12c426f84f507f6 0x1d7c3a9871b0756 0x1d341dd82e11012 0x113409f43ab8e76) (w 0x13d427c81eb02de 0x12c43e7858109be 0x1a9433f8197060e 0xeec17382e30756)) (q (w 0x1d3438d875f01ae 0x1a8439d87531012 0x1a9c35586650d2e 0x9ac41a40d78336) (w 0x35c1c7846e832f 0x1a8c41982ac8757 0xecc22d884907aa 0x11be356849506de))) (q (q (w 0x1756156826b105d 0xdbc23786ad0766 0x15e4352446f892a 0x199434b844308b6) (w 0x9e413985850baa 0x1a6c184834b0692 0x168c30485d108de 0x1a5c350873b1012)) (q (w 0xe3424a836f0766 0x35c1c786ad0716 0x35e1d5819b0d4e 0xf4c0cdc28107e1) (w 0xfec1fe86a30757 0x214c29486a508f6 0x215c237c2e9102e 0xc0442645798886)))) (q (q (q (w 0x171c13883530bab 0x20243b683c907a6 0x1a9c17488530d4a 0x1a94156826901de) (w 0xba41b783b310a6 0x1aa43bf86a70af2 0x13822bcc6ab01ae 0x56c09f84bd0422)) (q (w 0x9ec1f4848102ca 0x1a8435185c707fa 0x1d4c38d87b90cca 0x56e35388170a52) (w 0x97c0ad83d301dd 0x14e42c0853f0b7e 0x11bc221845308a2 0x214c352806d04d2))) (q (q (w 0xdac1b786970d42 0x35c354877f06ce 0x15e435382e90d56 0x56e13480ee80db) (w 0xc4a0b2c2ab0d49 0xdec13380d30b32 0x2024429876d05c6 0x1a5c35082ab0cfe)) (q (w 0x12f61e9883288df 0x95c10e82190e4d 0xc4a2bcc1090b8a 0x1f5c1e8831380ea) (w 0x16fc12f83e705b2 0xb8c13385810b32 0x136c1188579077e 0x1d7c3a684f509f6))))) (q (q (q (q (w 0x202439d87b90eda 0x110c34b86a10ea6 0x1a8c22d86ad08be 0x11bc3528007097a) (w 0xd841b3836d0c66 0x122a2bcc6a906d6 0xef22ecc29b0532 0x178c18c826f05e6)) (q (w 0xa742464835813e 0x20d42e28837891e 0x1cec3b6874d10aa 0x11bc35286a91012) (w 0x15e41b5836106ce 0x1aac06b877f00da 0x11be0cf818e80db 0xdda2bcc4bd000d))) (q (q (w 0xb7a189c3d10626 0x20d62dc85a98b52 0x216a424c2850e7d 0x56e1b783d302b6) (w 0x1242425c06d0f89 0xf9c426c3fb0396 0x16fc189825f05b2 0x99c2c0861d0b32)) (q (w 0x12ec17082e305d6 0x1d7c3a684f50776 0x202439d87b90eda 0x1ab4351828b0ea6) (w 0x109c22d8579000e 0xd0c35486970d42 0x4041bd43138886 0xaac40487d10eda)))) (q (q (q (w 0x178a189c3130d4a 0x1db43a683bb05c2 0x1b418988090e76 0x1a9c06b86a90d56) (w 0x72c41b45e39096 0x1d341dd82eb0c3a 0x1a9c18985e30e76 0x1aac06b806d1096)) (q (w 0x210c19988308bc7 0x1d417082e705c6 0x1db43a6837b0776 0x1d4c404873b0e36) (w 0x178c35282ab0cfe 0x1a5c35083430626 0x1a9c03680d70d56 0xf4c40243139096))) (q (q (w 0x16ac1d185168bc7 0x97c1a683ed0032 0xb8c2c087610b7e 0x1ee43b6874d0776) (w 0x1d4c404873b0eae 0x9dc34383030616 0xa2c2f186a30747 0x109c22d800704d6)) (q (w 0x1aa433286970d42 0xc0442586a701ae 0x1b4189869b0d0e 0x9e4009834c900b) (w 0xb9c17185bb1063 0xdec21983bb006e 0x1d5c3b685d10e9a 0xaac3a988090e76)))))) (q (q (q (q (q (w 0x1a8422188050d4a 0xc4c34d86870cca 0xf4c351480580da 0x9a414580ef0746) (w 0x1a5c3508427013e 0xc04354836f0cca 0xc428b43a38d0e 0xb9c17187611062)) (q (w 0x1db43a6837b0776 0x1d4c404873b0eae 0x20141d186a50556 0x1a6c343830b0606) (w 0x199434b86a10626 0x1a92036c06d01ae 0xa0415583138e3e 0xfec1fe86a31036))) (q (q (w 0x205c2ca852908f6 0xed41b087690e76 0x1a841b585390b0e 0x110c1c5838d0d2e) (w 0xdcc03885348747 0x1a1c069837c8d0f 0xb7c13d80330a46 0x17442ca84331036)) (q (w 0xaac404873b0eda 0xe8c353845b0d4a 0xe3c35686650886 0x16141da83b706c2) (w 0xe3434b86a106d6 0xf4c21c43a38716 0x192c1d184588d0f 0x1dfc1c786ad0722)))) (q (q (q (w 0x1b435580d70d52 0x1a941d580068747 0x14e42c385a90556 0x110c23d83fb080a) (w 0x1a8c1a186970d42 0x9a433e87168757 0xf4c21c80ef0546 0x1a8c1d585a902ca)) (q (w 0xba41a1836f0d56 0x1a8429c85870d4e 0x7b425f41658d2e 0xff42b681ed89ca) (w 0xa2c13385f302ca 0x1c6c2ca8529055a 0x1a9c3a9873b102e 0xecc35586970d42))) (q (q (w 0xe3c1c5838d06de 0xe8c06b86a900da 0xab618c84a682cb 0x10bc1e48833107d) (w 0x110c2bc86a50556 0x174422c838f0d5a 0x1ab41c8864b1012 0x59406b86a9071e)) (q (w 0x131c15643ab80da 0x7b60f684de855b 0x1ab439484af1079 0x19f612282568af3) (w 0x15e4107811b0396 0xf9416f82eb0c3a 0xa2c13385f303da 0xaac21782ad04de))))) (q (q (q (q (w 0x116c23386a5057a 0x1aa434b86a10886 0xe44325838b071a 0x1d4c38d838f0d5a) (w 0x1cec2ca88090ba2 0x5941d584590d46 0x1ab41c8864b0d56 0xe8c06b806d071e)) (q (w 0xd241b8871682cb 0x5342a383128757 0x16042df86a90d46 0xfec13b86970d42) (w 0x9cc13385f303da 0x1c6c2ca83ab04e2 0x1a843a9873b0eae 0xe2c1c7838d0d2e))) (q (q (w 0xa2c06d86048627 0xf240a685bf0b02 0x116c35282ab085e 0xe3434b86a10886) (w 0x1aa41c786ad0716 0x1a6c18986a70d46 0x35c03683a302ca 0x17443a9871b0d56)) (q (w 0xe4432584591012 0x36e036838f0d5a 0x110c22d84330d49 0x141411880ea8a8f) (w 0xb9c2dd80330a8e 0xdc41b9883105be 0x1d5c2e885950692 0x1d4c404873b0a5a)))) (q (q (q (w 0x1a9c06d82770a12 0x1a840b2869b0626 0x1ab41c686ab0cca 0xe8c06b806d071e) (w 0x35e23382be80db 0x16441a640db88b6 0xb2416282de81d7 0x12340e482fc82cb)) (q (w 0x20bc135826d0916 0x12bc0ff84df07f6 0x726355850509fe 0xb7c01a80130a45) (w 0x1dfc252869a8627 0x5bc25f872886e3 0x17d40f684090276 0x1c6c29c85810b96))) (q (q (w 0x1a0c1f843738ea6 0xe8e208827105b2 0x1c9c257823f0a05 0x12441fd841309be) (w 0x1a4a252c61d0396 0x127c1a585798406 0x16ee25983310f26 0x1c6c35184690949)) (q (w 0x1c7a252c2e10ea6 0x104432485e30d12 0xc522f9c26904d6 0x19261a4834d00e2) (w 0x1c352842f05b2 0x1a8c354814d0be6 0x1f3a2f9c2e10886 0x165c2f984b10f7e))))))) (q (q (q (q (q (q (w 0x16043b085cb0b7e 0x129435683950a72 0x1a8417382e305d6 0x1a6c03686ab0d2e) (w 0x1d5c1b884750efe 0x20242e887530e36 0x9bc18e80da894b 0x1a5c35083730516)) (q (w 0x1aa423384f108ea 0x17ce052869281b7 0x173421782af0a42 0x5bc1f884090792) (w 0x137c208801b04e2 0x9bc1a583490e52 0xcb413183310672 0x11d4332869701b6))) (q (q (w 0x1d4c38d87570d46 0x119c22188090ba2 0xc4a00dc45b0d4a 0x9cc1a4834d061a) (w 0xe7c2d785b10afa 0x1a8400d85bb01b7 0x1d5c34e86650d2e 0x16543a9871b0bd6)) (q (w 0x1d341e0810d09e2 0xfec0f6401b8e76 0x53429d83f10be2 0x20ea0f6c3c90d46) (w 0xd2a131c30d0fd6 0x7b413184098206 0x151c21782710066 0x99416281651062)))) (q (q (q (w 0x116c352801b04c2 0x11d4332869709e2 0x17443a9871b0eae 0xf0422185951012) (w 0x166a00dc73b0e9a 0xd3403883150626 0x209c21742638692 0xc043f083d30d4a)) (q (w 0x20242e887530e36 0x99613886a90d3a 0x151e00384110e3d 0x151c35282af085d) (w 0x9941a585f30a46 0x16042c285bf029a 0x98c138827304f2 0x199434b86a10d52))) (q (q (w 0x17443a987570d46 0x110c39d85951012 0x8c42e282568b37 0x12c43e784f7041e) (w 0x1ab41cc83950b36 0x12941e081090036 0x1dfc34d806d0d56 0x1d34404875f06e2)) (q (w 0x1a9200dc4430e76 0x9c416c8547085e 0x16fc2cb814d0c92 0x1a8417385810ec2) (w 0x1aa422186a30d2e 0xb9c1398262894b 0x1d4c38d87d48b37 0x13cc13284088b63))))) (q (q (q (q (w 0x19242dc83c10b62 0x172c2df8597029a 0x14e42c0876106e6 0x1d3435184750d42) (w 0x1d5c39d85950b36 0x102634b86650ea6 0x40c0f682650695 0xb240b283c104e2)) (q (w 0x1a8c20483990596 0x16543a9871b0eae 0x16c2132c73b0e9a 0xd32204c5390b96) (w 0xb9c13983c10206 0x1ab41cc84b10812 0x1a8413284950392 0x1b41d986ab0d2e))) (q (q (w 0xdc423a877f0d36 0x1d343a9871b0eae 0x1c9a132c01b0e76 0x92412383f702e2) (w 0x141413883fb091a 0x192c356834909be 0xe5c1ca83310672 0x1d5c38d801b04ca)) (q (w 0x1dfc34d86ab0ea6 0x1c7a00dc3710d46 0x1c9c13784130bb2 0x6840ff84c7056a) (w 0x141427f87670d0e 0xaec1c2426588b6 0x1674324433981be 0x27c145826686e3)))) (q (q (q (w 0xd2432483010b32 0x16e635486970d42 0x16ee137831d013d 0x123417085c50781) (w 0x66427b45cb8916 0x79c09f845308fe 0x16042df827d093a 0x1f3c42884df080a)) (q (w 0x1d4c38d85eb0962 0x205c29488090ebe 0x11ec27984de8b9b 0x16e4138871e8bb3) (w 0x1a8421385cd0d52 0x1d4c3ab86650d2e 0x66411c45f18d46 0x1f3c27b87c703d6))) (q (q (w 0x1d0c0c542398962 0x10c41578193027e 0x11fc11c814d0cce 0x1a842f886a5088a) (w 0x174439286650d2e 0x205c29488090ebe 0x15cc1fe85bf0d4e 0x10142be85810a8a)) (q (w 0xe542ec83fb080e 0x1a5c350839d0732 0x205c29487530e36 0x19f22a2c6a705d2) (w 0xb2c2ecc47f036a 0x43432580db0be3 0x199434b86a1041e 0x19f6356810905d2)))))) (q (q (q (q (q (w 0x1a5c350810d01b5 0x91c39340db8cca 0xd2c24c85c88d07 0x157c33e87290206) (w 0x16543a987570a12 0x1d341e088170a52 0x18ca24cc2e90e76 0x26405a820f018a)) (q (w 0xfec14f834b09ca 0xea43f083f10602 0x1aa413183d304e2 0x1d5c33286970932) (w 0x4242ca87530e36 0xba439d874d0782 0x1dfc00d85450d4e 0x2d603686ab0d36))) (q (q (w 0x10bc08184970695 0x1ca406d82cb058a 0x17443a987570cfa 0x205c29485951012) (w 0xba439d874d0782 0x15f42d7839e81b7 0xb140f6842e873f 0x1a84086839f0596)) (q (w 0xc0425341ed8d2e 0x98c13881ec8753 0x2d435280db0b36 0x1d5c33286970d46) (w 0x20242e887530e36 0x1cec3a683c10b2a 0x6c2a286a705d2 0x1b4355869b0efe)))) (q (q (q (w 0xd2424b8262816b 0xf8c13b856d0b8e 0x1aac3328697016a 0xba43bf869b00da) (w 0x16543a9871b0eae 0x6e00d86a70e76 0x1cf205ac579093d 0x1d4c3ab801b0662)) (q (w 0xc4200dc69b0efe 0x36e24e849b00ee 0x7b619084bd013d 0xe041c182bb0fe1) (w 0x117415a84388933 0xa143dd83f6897b 0xe0c15d80dd0ef2 0x1fec41745458702))) (q (q (w 0x11743c6457988b6 0x1de22a2c5cb0a8a 0xe041c2832301be 0x171e11e800c8b5f) (w 0xf541f882850b5d 0xa4416f82a30a8a 0x137c14582e707f6 0x1a8424a84b10812)) (q (w 0x16543a9871b0d2e 0xf8c23a873b0e9a 0xe0c15b87f08a8b 0xc840f682bf0702) (w 0x6c35585450d52 0xe541cc806d0d3a 0x1a322a2c39d0c96 0xaca2e4c2e105d6))))) (q (q (q (q (w 0xf2c2e5c2df006a 0x165c2e480db07ca 0x100c2be87610b1e 0x1a8425884df07f6) (w 0x1d4c38d85eb0d2e 0xe541cc873b0b2a 0x172619087f68807 0xba420484030d4d)) (q (w 0xe6434b86a105ce 0x1a8a204c4b1072a 0xd0c35585450806 0x1a7400d85c90d52) (w 0x8e423f440380da 0x17342be84450ae6 0x100c353856d080a 0x1aa425884df0812))) (q (q (w 0xe741cc83950b92 0x1aac33286970d42 0x6c1a1806d0d3a 0x1d7c3a9871b0e4a) (w 0x8e640b85291012 0xe7c08682db0781 0x126c21784b3054e 0xa2c41986a30796)) (q (w 0xafc180831704de 0x116c23386a507aa 0x1a5c35081c90886 0x17ac00d83b30d56) (w 0x20242e887530e36 0x8e4356873b0e9a 0xb6e24a806d0d3a 0x43432585f1073d)))) (q (q (q (w 0x1ca426f820f080a 0x1d4c38d86970d42 0x42435688170a52 0x100e39d874d0782) (w 0x12bc281810d0b05 0xba41e086ad0806 0x1762201c73b0e9a 0x20bc325820f0886)) (q (w 0x100c19683970f26 0x1a9c17483c10212 0x1c6c355849505b6 0x14a439d874d0ea6) (w 0x1b411c86ad102e 0x1a742e486a88473 0xd44057880685b7 0x6c11c82da86a3))) (q (q (w 0xa0439f423980da 0xad415d826f0ef2 0xa8c42485ae85b7 0x1a5c35086a31036) (w 0xdb431983670686 0x1cfc1918778872f 0x16ba201c2bb0932 0x9c41ac8403015e)) (q (w 0xe5c1e586a50b96 0x1a842be858f076a 0x18cc1b583670d2e 0x192c1cc869d06da) (w 0x17ac2ca80db073a 0x1d842cb87530e76 0x1a5c35083990962 0xe5e1b3836b0686)))))))) (q (q (q (q (q (q (w 0xf54233883304dd 0x9fa204c579105e 0x163c15985cb0002 0x14e42be881b0b0e) (w 0x61da836706d6 0x192c138873f0b5d 0xb6c000839b02ca 0x1a8421384990646)) (q (w 0xdb431983430d2e 0x634e86a30ff6 0x20aa0b2c099020d 0xc4c0ed84a1085a) (w 0xd6413886950a6a 0xe1418080c902ca 0x161440d82a30702 0xd0c33286970d42))) (q (q (w 0xed41db836706d6 0x1d4c2f585090e6e 0x62a0edc73b0b2a 0x127c2a1813f03a6) (w 0x161c2bf80330326 0x10cc18084db080e 0xafc23d847f0b52 0x76c16082cb058a)) (q (w 0x102435380010d4a 0x199435086a30ff6 0x17ac1da836b0686 0x165440485d10ea6) (w 0x1ab440b85290e76 0x12543558239072e 0x6036869d0036 0x11ec24082cb08ad)))) (q (q (q (w 0x63a13fc3fd03b7 0x10e421d81a10576 0x9fc353845b0a0a 0x1aac34b86a1084e) (w 0x9fe1f183d70d5a 0xf9c159c27106b1 0x126c06484db02ca 0xafc1518301070a)) (q (w 0x20bc2218467085e 0xf2c24a86ab0ff6 0xb1421741658d4a 0x59434e42cb8596) (w 0x17ac3dc85090e6e 0x59640485d10ea6 0x11ec240844906e9 0x136c1f481650d4e))) (q (q (w 0x1d842cb80db096a 0x1a941e582cb0b02 0x1744294800104fe 0x202440b87b90bd6) (w 0x12541cb86ad0ea6 0xd0c33286970d42 0xdac036869d0036 0x8e41da83b706ce)) (q (w 0x6c2e486a90d56 0x95a000c06d0d3a 0x13e410782310396 0x5963e784b10037) (w 0x161429181890d29 0x8e633286970d42 0x8e425980b50f25 0x9e416c84330be6))))) (q (q (q (q (w 0xafc18083490696 0x110c22d84670d4a 0x18740b286ad0392 0xeec17382e305d6) (w 0x17443af874d0212 0x1f443ab85eb0e36 0x1aac3a988090e76 0x1a6c036869d0766)) (q (w 0x125400087c50d4e 0x5bc1458536816b 0x138c302819d03d6 0x1a8427a84f909be) (w 0x59635186ab0cca 0x1a1c11cc2b50b75 0x9fe38f85470822 0x59413884bb0b71))) (q (q (w 0x1a7435583d304fe 0x1a9c35186a90d36 0x11340f5852482cb 0x13e426f816f0b9e) (w 0x1c6c39485b109ea 0x9fe404875f0ea6 0x9fc25d84a51089 0x199435081650d4a)) (q (w 0x1a9c34d806d0d56 0x1c6c3ab80b50f8a 0x20243af85d10ea6 0x187417182e705c2) (w 0x1cec3a683bb05d6 0x6c39441658002 0x6e08488090ebe 0x9dc00d84bb06e1)))) (q (q (q (w 0x1aac34b86a102ca 0x1f14353869b00da 0x1d4c3ab87d1016a 0xbac30e82e305ce) (w 0x439d874d0776 0x1c6c42684de82cb 0x110c1d1427f8ea6 0x181c27f834904de)) (q (w 0x1a9413f84af0666 0x1a8c1b98265065a 0x1d5c35486970d42 0xb8440485d10ea6) (w 0xbac30e82e305ce 0x1ab439d874d0776 0x3aa132c7c50d4e 0x1d4c3ab826504ee))) (q (q (w 0x1aac34d80b502ca 0x2d6000806d0d3a 0xadc043835106b5 0x3ae15f83810706) (w 0xaf20b2c32103da 0x129c25581650932 0x12bc25886a90642 0x102200dc7d10036)) (q (w 0x35c0e441658ff6 0xc043ff84a081af 0xf2c24a83b301ae 0x59435188470d4a) (w 0x1d4c38d85eb092a 0x12ac07582bc81af 0x9fc2578847094e 0x1ab406b86a90642)))))) (q (q (q (q (w 0xb84175861d0036 0x1cec3e8874d0776 0x435587c50d4e 0x6e036869d016a) (w 0x1a5411b81d70f39 0xe2406480df0c96 0x843bc82bb0d26 0x36a05ac4b107fe)) (q (w 0x165c13e84550a5e 0x16043b085bf0bb6 0xefc17c83bc81af 0x17b4015874d0542) (w 0x1cfc1fb849b02c2 0x20cc14084110792 0x35c16082e304de 0x109c05a8301062e))) (q (q (w 0xd841b586970d42 0xdb4319869d06ce 0x35e1f184b108ea 0x165c06d84291069) (w 0x112c29c87610b0e 0x1d7c2ca84f50886 0x1d4c404873b0bd6 0x1a841f180d70d4a)) (q (w 0xd9c1b0836b0d2e 0x100a06bc6a90962 0xc8c3f787790506 0xad41b68633016a) (w 0x13d422184390576 0x167406d40b58962 0x2d435283cb0896 0x20242f5875f09ea)))) (q (q (w 0x35c35183d70ea6 0x1a5c35086a90962 0xd9c1b0836b0d3a 0x1a743bf80010b92) (w 0x2d6355801b00da 0x127406d80770e41 0xbc26d81590936 0x1de434983e707da)) (w 0xffc1a9802104e2 0xd9c1b086650d2e 0x1af 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74958123619490725620211758),(1,14794586003383372562438),(3,1094505017351143470),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,74958123619490725284667438),(16,14430126215),(54,74958123619490725485994030),(62,116560246309013),(74,64080005226082965445083276),(79,1094503916161794094),(90,614091101989109883913431015470),(107,4126125181804858057416418292803265232854786094),(109,916177787583101432530488442964),(113,14631010459),(114,1753183),(119,1062978719844090060),(143,1013398437247467658),(147,80273610948643),(152,91819019944070),(153,94018043199622),(154,98416089710726),(155,124804368777350),(159,14905419600110310195234),(160,92918531571846),(161,95117554827398),(162,99515601338502),(166,194621209362531),(173,7018315433057865028860311860109358),(174,10847144907794660253702),(175,126458267320520),(176,11275657350),(177,15436406918),(178,626472622208528152301699522606),(180,4722789871818260496410),(189,16712106153),(197,10994520702001000833034),(199,11544125578),(203,1089998118048161993),(205,1044962122311327945),(237,4103511361706824287961998168311513385435463746),(238,11289920813158069854226),(240,12081062034),(241,16241819827),(247,139104933011692),(249,826976288808761382545797021775),(253,1135044011537268948),(284,8966176086145422131246),(295,16980476065),(300,12027736546106405347334),(303,194621209395299),(305,31243321877580584061201579937868077580969868541986),(307,14794739153262386675778),(318,194620672491619),(323,114857140386843969637417052),(324,136904701657257),(342,1139544311555875029),(344,12175256455500821782538),(345,14429634631),(350,15705358563),(351,128657559011532),(365,4766938251352914074041981571579950),(374,111225898279994892151955529),(378,132506252378321),(381,1085491219280814126),(392,12470404365078758055954),(393,67963555842068352477073370509482319890),(394,12470512453668838203410),(397,118211795427475),(399,136905574195431),(403,73753441132045579415355603),(412,129207314391179),(424,7932780071111652392993),(440,3813582614325309221811945441273082303073534018),(447,986406529518493846),(463,2515266406971510306941989988876316),(467,1835103),(468,134156727894099),(469,465561775508820312249038583808241466728518),(486,1067481768574460076),(487,1288077325875019802),(488,12765709902292852490266),(490,16242262243),(491,16242229475),(492,12416606354),(513,71032472544649282401280046),(517,13282196222757367775272),(518,13282196226605859799080),(554,7708216908426472954105779570049100),(556,16980476061),(562,129758144053323),(567,11879669898),(577,9664323630),(579,1090000867430719627),(588,1058466323385434158),(594,18180583259938991825845744911552994735391679976987941122179118),(606,1085496717980950733),(607,13724936101522781667380),(644,28992077918),(651,14351864145614343323654),(652,316950433269073898775002185808),(653,14499438098204019736582),(654,14647012050793696149510),(655,14315123789751604543522),(656,14942159955973048975366),(657,15089733908562725388294),(658,15089887040847405711394),(659,3449143),(660,3481969),(661,129662016957052695708565536),(662,3547451),(664,2580767),(665,3514655),(666,576512431497625622),(669,3187043),(670,139104933011640),(676,3350827),(678,2941231),(679,3481903),(680,3547439),(684,3383643),(687,3547447),(690,3121467),(691,3416379),(695,4722789854223926706202),(699,80273610948675),(700,626472622208528154500722778158),(701,2028448957264014187361744988487686),(702,14647165200672710262850),(704,14942313105852063088706),(706,15052993570294320398402),(708,80273610948709),(709,2121223767536190012285094666074478974222569455955999211554),(710,3187019),(712,5838848023),(713,129758143471691),(714,3514703),(715,3187027),(717,31243321877581082602834589758426393108004337106978),(719,1612413468148555846),(720,100949475365906288218857546),(721,3514711),(722,981864992377716826),(723,136905573687442),(725,2028466290842674116885172300431366),(727,8080642289265879859246),(729,1035908187906162790),(731,8560329705974331408583),(732,465545326332647454669417052266203812773934),(733,8966176086145489240110),(734,1089951383434608754),(737,15906644173),(738,1085464823485284385),(739,851274898848587915),(740,133605361377326),(741,6775141880085588885621298107613254),(744,3416427),(745,3481963),(746,12766097210211606159406),(750,1080944184179867760),(752,13651153631026661179442),(753,76171477315286115515269330),(754,8892141388778985103406),(755,16616688732438838669006218255830958086),(756,3039535),(757,3449203),(763,702641815480746012),(765,1116972981198831736),(766,1053922586415644778),(767,810746350761476242),(768,702611573608661019),(772,3514715),(773,38690238422652149052342320),(774,1950089428668399638),(775,1843385),(776,133605831123122),(777,132506252353582),(778,1288077325271040026),(781,9335174029561348923596),(783,1179702),(804,6937420966373282454330931436748870),(819,594281945740359474463745065006),(821,80273610948662),(823,80273610948666),(824,12685041810),(826,80273610948686),(828,1134987379708313724),(829,1008886590141939808),(831,38689574254288856049926223),(833,9334903776195881705518),(835,1094504467595583690),(840,1135006073687965820),(866,126454307012635),(902,136355549806721),(905,133605361377478),(906,57495885674853603787220624468131569738),(907,12322934001327489499206),(908,9150621011627119288416),(910,123151745507355),(911,1094503917638443206),(912,12507189738243388162054),(913,126458467762203),(914,27717009502),(915,98967590600750),(916,4722911482202540408888),(917,626468991224563065936985849902),(918,4722803383716452892704),(919,3481959),(920,38690090862213657397018712),(921,13577853047339735679056),(922,134156727500883),(923,3547423),(924,11142297321521979711530),(925,28723642462),(928,1135043461982617785),(930,118211527385238),(931,1139543212648366288),(932,1139498677192310924),(933,14430027859),(934,3514721),(935,3481935),(936,20771479616325677961960456857401491490),(937,28186771550),(938,1414228693312036890),(939,3449175),(940,129207314825421),(941,14698102867),(942,120410617815245),(943,3416445),(944,14315123807345938333762),(945,14430126151),(946,1139547611231699122),(947,1094504467595583658),(949,12323321309246243070026),(950,3416411),(951,136354475286653),(952,14020592919508079771740),(953,136901614207022),(954,778286),(955,16643981407),(956,80273610948654),(957,129207784521837),(958,132505111175335),(959,1117010361842343982),(960,9298167939323382202461),(961,129206173802669),(962,94905289007684416478355482),(963,3039547),(964,6494024117452704669832),(965,1035947767102824487),(967,1400683263504826418),(968,6383294111765882896523),(970,3416435),(971,35063091961344752762634262),(972,916185046192427001450292985930),(973,136347495784491),(975,1139543212648317098),(976,16980476021),(977,139104597450987),(978,32644945066126123295129626),(979,11585073225236054728730),(980,2974007),(981,761196307687768200),(982,16980082797),(983,132506722107501),(984,76171182140359338062610634),(985,1134973634403524686),(986,114852675792884724251983932),(987,1094495120404332698),(988,3449191),(990,9150670557827942711496),(992,16711065705),(993,1121530463741853896),(994,38689795628729639025442895),(996,133605361377430),(997,129207314784410),(998,133605361361050),(999,38690238458685344117882936),(1000,4722803383716721393696),(1001,2028448958170856153064497570005002),(1003,563003285842837578),(1004,1666466560019808338),(1005,1099011915513651410),(1006,12765570287955624935483),(1007,503678057627796674783938580335646133010491),(1009,132506990739625),(1010,1666466567536140370),(1011,4722789871266356789270),(1012,13318999627365622546498),(1014,10551960980964577091606),(1016,968389379008577582),(1017,1139539913509281994),(1018,1950088878576943126),(1020,55616491349509745386070151),(1021,120410953392174),(1022,63225878437934),(1023,7717937198),(1024,871548476862227118711013711904),(1025,85768416903201),(1028,27918336094),(1029,25569525854),(1030,4722929496601989464156),(1031,15100141614),(1032,111225898334040836727963728),(1033,15200693646216236204092),(1034,16712007841),(1035,28455207006),(1036,851282045942693934),(1038,1139547610694721582),(1039,4722789852024635015190),(1040,1843246),(1041,12617996333166656897079),(1042,12323366345242449625158),(1043,14698561611),(1044,542256426301603971550151229462),(1045,4722789853673566847002),(1046,14429634643),(1047,1139547061408858324),(1048,12617996333166656872455),(1051,132506990485680),(1052,1843389),(1056,1139514621117661230),(1057,2312442308819152052944432278290450),(1063,2596433184796368979650289248952399),(1064,931042135440921994812029796393),(1068,856725842479827993193997885522),(1070,11693407059937907043924207853760447532603768586274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2206856,get4 s2206856 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2206856 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147c153844f085d 0xbc29185170b0a 0x1a4c3bc81d902a6 0x9c413d8359015e) (w 0x136c25a83e707d2 0xc04191849b0942 0x199434b86a101ae 0x18cc34e836706d6)) (q (w 0xbe35183cb06da 0x1ee42f585d102ca 0x15e435287531012 0x1aac00d877f0d52) (w 0x2d4356806d0d3a 0x1b434e877f0b92 0xfec0cd40b58036 0x110c230847b04de))) (q (q (w 0x110c41740d78872 0xf2424d84db08f6 0xc8c18b82db01ae 0xdb431984990602) (w 0x3ae3bf86a90d56 0xaec38b83510565 0x11ec22184390546 0x3ac35183d707fa)) (q (w 0x1a84213885d0d5a 0x1a743bf86650d2e 0x17ac355801b00da 0x205c29485950ea6) (w 0x439d874d077e 0x1aa405a86a705d2 0x9c4413871681d7 0x16bc401415386a6)))) (q (q (q (w 0x9c414287170546 0x207c26e849e82b3 0xd6404c87ff0d26 0x1dfc0a9830102b2) (w 0x17ac00d806d0d3a 0x1d341df85950ea6 0x1a9c35482e90e76 0xbc3558001016a)) (q (w 0x1dfc35480eb0d4a 0x1ee4355801b00da 0x20242e887530bd6 0x192c06f87b6805f) (w 0x9c438b810d0546 0xc841aa835306a2 0x16543a683bf005e 0x2d435382e90e76))) (q (q (w 0x1b434e877f0002 0x9a423940018036 0x1a1c2208007034a 0x7d40f0401b87a6) (w 0xfe414d83f2805f 0x2d602c857a80db 0xca2075c28506b1 0x1d640acc3850112)) (q (w 0x1a7a0b2c26d056a 0x1d52000c001101e 0x66e1c184ab0192 0xddc06980a90b55) (w 0x1a8a054c379069e 0x114423d41c98e3e 0x26441641ed85ca 0x9fe180849e84cb))))) (q (q (q (q (w 0x3140638079012d 0x1c9c20c87e280f3 0x133c15a81a104de 0x141421c843b099a) (w 0x1d82141c45b0f46 0xb14150c5cb0b1a 0xba42d0835f04ee 0x14ac39d42c5866a)) (q (w 0xb6e3f4840a8597 0x5b414b83950732 0x11ec23f83bf0782 0x205c39d85290e9a) (w 0x8e0118160852f 0xe1418082a30f31 0x8c1f842e58706 0x884319402387e6))) (q (q (w 0xd621adc4ef0653 0xcec0fd43738502 0x8a1bac40f063e 0x179417e43898512) (w 0xe5e246848b02ee 0x9b42688381086e 0x7ec277837504d6 0x42078389063e)) (q (w 0x12840ec869286eb 0x145c13e839b861a 0x1a6c13987610a76 0x5c02c832d0ff6) (w 0xa8c15a871704de 0x11ec0f684430872 0x1a841c483fb082a 0xf8c21386650d2e)))) (q (q (q (w 0xe6c28b43a385d2 0x5c02c832d0ec2 0x1a6c38b826f04e6 0xe041a982a3056a) (w 0xcb633286970d42 0x13b41df81110651 0xc0424d84af09e6 0xfbc23d81ed065a)) (q (w 0x17ac00083fb082a 0x205c294874f0ea6 0xf24174873b0e9a 0xcb41cc87c48737) (w 0xa8c38b8271068a 0xcec34d849b0702 0x13a413587fb095e 0xe8c1e4839b03f6))) (q (q (w 0x17ac35686a90002 0x205c294874f0ea6 0xcb634f83750d4e 0x28e18680a3069d) (w 0x1d841ca84b708a9 0x28c29085170bb6 0xb9c171805900ba 0x1fc434d827705be)) (q (w 0xe041c182a30576 0x109c33286970d42 0x9dc2c8834e861b 0xdd618086a30d36) (w 0x7ec1cdc41904dd 0xc341ba87fb0747 0x11d435186ad0d52 0x2d2186c3d7097a)))))) (q (q (q (q (q (w 0xb7c18282e705c6 0x9dc41880a30692 0xf0416283be816b 0x109c13b88290206) (w 0x1cec3a688170e9e 0x76428b430585d2 0x13cc3498761093e 0xd441e083bf06d2)) (q (w 0xd4c1ac86330602 0x9ec13a80590806 0xa8c15d871704e2 0x11ec0f684430872) (w 0x1a843fd81fb07f6 0x1ab435486650d2e 0x1a9c182869b05d2 0xcb435183d7061a))) (q (q (w 0x1d7c3a785290e9a 0x205c39d87570bd6 0x1a5c35087531012 0x76634e869f0002) (w 0xd4a186c03d031d 0x9bc3bc82810646 0xeea196c2b50576 0x1f4a1bac39506ba)) (q (w 0x28c05a835d00b2 0x28e17182e704ee 0x2d6135841903f5 0x1c9a1d9c0cb0459) (w 0x133c27781a702ee 0x1e8c2078505091a 0x1f9427443bd88b6 0x9bc1a284150712)))) (q (q (q (w 0xffe15182b505be 0xd6a0acc1590701 0x9bc1e084150222 0x1a6c0ac82b507fe) (w 0x7c1fb43ff8d52 0x9bc0758285082a 0x2062142c2b5065a 0x140c276817b0f06)) (q (w 0x35c1e4849b095e 0xffc0a98301050a 0x1a9c174881d0d52 0x1e0c28240d7877a) (w 0x88c393428588c6 0xfec27484ef099e 0xd8c1af863303b6 0x1a841df83c1066a))) (q (q (w 0x35a196c4f10d2e 0x17ac3a785290e9a 0x43a988170e76 0xf943ec84e881af) (w 0xefc1b481db07f6 0x18cc18083510782 0x9d4201835306b2 0xa8c15d82df04e2)) (q (w 0xba421386970d42 0xa14186844086d3 0xc1434d8369070a 0x17ac27886970d42) (w 0x205c294874f0ea6 0xa0c353873b0e9a 0x13ba141c0010d3a 0xf5c14142858442))))) (q (q (q (q (w 0x1a7c35480d70d46 0x1c9a06bc1d90d3a 0x76641b81770382 0xa12141c40f0711) (w 0x44423d863307f6 0x1a8439282970bbe 0xa5e1f184d90d2e 0xe0a16dc16d05b5)) (q (w 0xadc3bc832301ba 0x111414b43058b5e 0x1ab414186a705d2 0xc14325430d8002) (w 0x1a941ea830c860b 0x9b419d82be861b 0x145a1b4c1fb09d2 0xf9629a807300b2))) (q (q (w 0xd4408680050609 0xb0425b876107ca 0x9bc04c849b0942 0xd4c3fd83590602) (w 0x9dc13d82750d36 0xda41fd83e704e2 0x199434b86a1016a 0x1ee41e586ad0002)) (q (w 0xc3435187530bd6 0xc1635286a90d3e 0x62c25c81d30939 0x199435085490a4a) (w 0xe5425b84f48317 0x64c200818b0b0a 0xbb4218847b08fe 0xba422282af054e)))) (q (q (q (w 0x1a5c35086a70cce 0x1c9430185df0796 0x20242e887530bd6 0xc3435183050d4a) (w 0x1a7c34e86a90d5a 0x28c16f418b81ae 0x28e13b85a30b2a 0xa8c1c380c90c29)) (q (w 0x12bc24d83010146 0x9dc1f383fb09d2 0x14cc33286970d42 0x126c3e083e68147) (w 0xd541ac830104e2 0xb9406485350132 0x1cec00080a30d36 0x17443a985eb0f72))) (q (q (w 0x95a051c3cb1012 0x192c31982450442 0x42408681110b8a 0x414186a30146) (w 0x1a541a387ec8327 0x13340ac82a30e2e 0x110c22384ff073e 0x1a5c35083fb08f6)) (q (w 0xcd4174869d09e2 0x1a94142869b06be 0x1a6c1b186330002 0x165429985df0d3e) (w 0xba41e083bf0e76 0xf540c581930d4e 0x1c942da86a90d3a 0x74e34f80d70d4a))))))) (q (q (q (q (q (q (w 0x92432583b30d29 0x8c424d87270856 0x13fc28284af099e 0xfec20b847b0886) (w 0x74c0a983010712 0x1cec2ca87250bbe 0x20242b387530bd6 0x62c0c986a705d2)) (q (w 0x1a7406b86a507aa 0x54e000869f0d52 0x141427784430e65 0x192c31982450442) (w 0x54c0e9c10d0222 0xba439285df0002 0xf540c581930d4e 0x1aa434e80d70d4a))) (q (q (w 0x74c05141538d3e 0x1a9c17481530d46 0x1aa439285df0326 0x35c35283d50d3e) (w 0x28e34e818b0002 0x1a9a06bc2b50fe5 0x54e1fd841908f6 0x62e135829d03f5)) (q (w 0x16aa051c8210145 0x2a41bc827901a6 0x1cec3eb85a30c12 0xd7c18486650d42) (w 0x1ab41c7884f06ba 0x2a634f86a90146 0x13441368771072d 0xc7c0fd84ef095e)))) (q (q (q (w 0x12720c9c6ad081e 0x75c25783d10b26 0x88434a84ed01b2 0x44422186330d26) (w 0x1a9c17483bf052e 0x180c2da81970326 0x17ac39d86090e4a 0xe3c054869b0ea6)) (q (w 0xdbc354869f0d5a 0x57a0c9c0010146 0x1ab41c780b50baa 0x28c39d86090002) (w 0x11ec151877a816b 0x13bc06c83fb07a2 0x44431982210d2a 0x2d435382e9077e))) (q (q (w 0x177c304819307ae 0x1a6c392873b0b6a 0x1a7c356838f0152 0xd3a054c0010146) (w 0x1a9c13c82e90626 0x12bc039831f0b56 0xf8c13e849b0942 0x16fc2c283090cca)) (q (w 0x1a5c35082a50b02 0x2d60ff84d480e7 0x11920c9c2890e4d 0x92428241d3833e) (w 0x9f43ec427988c6 0x16041fd85bf09d2 0xedc1d5827303b6 0xe443258279065a))))) (q (q (q (q (w 0x1a5c350838d0716 0xc241f184f1084e 0x76e1de86a705d2 0xddc1af835d00e5) (w 0x17ac0ed884f06f2 0x177c2ca85a30c12 0x1c9439d87530b6a 0x1aa405180010612)) (q (w 0x1ce054869f084e 0x1a0a0edc3bd0001 0x13ba139c50302f6 0x1c9c20b82838ee6) (w 0x192c13c8273099e 0x133427442978722 0x118423d826f07f6 0xdbc0cb872b0886))) (q (q (w 0x1a6c14b87250bbe 0xba400080a300e6 0x1a7c05481db0d4e 0x12340bb84ee80e7) (w 0x13ba0edc45b0836 0x11ec1fd8297843e 0x11640ed86a70886 0x1c9c0ed86a705d2)) (q (w 0x192c13c8273099e 0x2a4000869f0722 0x9ce05187250bbe 0x1e8c0cf84cf0e4d) (w 0x3bc21d82cd091e 0x67e22d81db0872 0x118c23d83fb0505 0xba439541db8886)))) (q (q (q (w 0x67c35382e903b6 0x177c139836f07ae 0x2a403980a30e4a 0x1ce41080010d3e) (w 0xba422284970a31 0x19fc15586a70cce 0x1a9435480a3071e 0xdc225857a8153)) (q (w 0x10d4217827b04ea 0x103c35183cb07ce 0x1ee42e883d10152 0x2024183830f0c12) (w 0x1a8433f873b0ea6 0x1aa400086650d2e 0x28c1c786a50556 0xe5c353403787f6))) (q (q (w 0x134427a8443088a 0x13bc135826d095e 0x1c9430181fb09d2 0x28c1c786a50002) (w 0x1cc34f86ad006e 0x91c1248726806f 0x2a61c8864b0a0a 0x1f14184828f0b15)) (q (w 0x11ec22180a90cfe 0x105c35382e90e2e 0x199434b83e3081e 0xdc34f82ab0002) (w 0x165439285df07f6 0x1cc352873b0c12 0x148a0cfc6a90146 0x1a543ef8189061e)))))) (q (q (q (q (q (w 0x1a841c6838b0b0a 0x62621a86650d2e 0x1a6c0c4874b0cfd 0x9c413b827b04ea) (w 0x67c35183cb07ce 0x18243dc85eb0ba2 0x1aa439d87531012 0x28c03986a50556)) (q (w 0x64a0c4c3fb0d3e 0xa4416d419388d2 0xba438b847f08f6 0x1a8422181930d4e) (w 0x64e1f184d90d2e 0x122c1f882e10ed5 0x2a40b983f4833f 0x67c353871704e2))) (q (q (w 0x13a427784cf0326 0x1272054c38b071a 0x1a5427484af0ffa 0x17ac05486a30796) (w 0x1cec3a985df0b2a 0xaac1ea86a90e4a 0x1a7c05180730d4a 0x2a60c48001006e)) (q (w 0x64c38a819f0d4d 0x1a6c0cb826f0582 0x16543048309060e 0x1c9439d867f0bbe) (w 0xaac1ea86a906de 0x1a7c05180730d4a 0x13a426784cd0152 0xde01b80010312)))) (q (q (q (w 0x12bc24e82270d29 0x17441bd843509d2 0x1d4c40486090bd6 0xdc35183cb0e76) (w 0x1aa400081890152 0x28c03986a50556 0xa6c1ab40379042 0x70c30e4073813e)) (q (w 0x28e17082eb091e 0x6e20a82390035 0x1c9a054c4430a01 0x41a0b9c1f70486) (w 0xb3c1c041898136 0x67e17488108327 0x16542d1839504c5 0xba413b873b0f8a))) (q (q (w 0xe642cd82da83b7 0x76c3e2837508fe 0x16d41748445033e 0x168c2ca87250bbe) (w 0xdd413141fb8e76 0x13d417087ae8473 0xe3c2da86030776 0xc7c257872504c7)) (q (w 0x43e286a7081e 0x56a139c69f071e 0x67c23d86a50886 0x1a9c2ef860905d2) (w 0xfec20787250e76 0x1a7c1c780370002 0xb9c14782de84eb 0xf4419780751086))))) (q (q (q (q (w 0x1a94155867f0896 0x12bc27a844302b6 0x180c2ca860909d2 0x1a5c35087250e76) (w 0xe3c0008037092a 0x56e13a82730d3e 0x1a9415e83a90cfd 0x26440f869284e7)) (q (w 0x83c2558073039e 0x3f43004073806e 0x10fc3c181a30d2a 0xa8c0d1c7730192) (w 0xc0413cc37906ee 0x1a94221810900e6 0xba40cf8153077e 0x1a7c1c786a70842))) (q (q (w 0x1c942ef85b50d36 0x1ab40ad873b0c12 0x40bd84ed07f6 0xefc08481a280e7) (w 0x10e41e483e705b2 0xc041bc83770546 0x1064139809f000e 0x401b84ed00e6)) (q (w 0x1c942da869f071e 0x1d4c3dc873b0c12 0xfec356815b0d46 0x6d40848256800f) (w 0x8c41748481077e 0xc04251885880e7 0x57a0d1c09f02a7 0x68c352867f0602)))) (q (q (q (w 0x110c03986a70832 0x12bc27384f509f2 0xe3c0008037000e 0x177c2da869b0d3e) (w 0x1cec30487250c06 0x1e35683fb02b6 0x110c39d860902a5 0x12bc27a84450d4a)) (q (w 0x1a7c1c787250c06 0x1c440f4153806e 0x9e4197884300ee 0x1a4c0a9809f0516) (w 0x11441df86a50212 0x1a8417487c5088a 0x1cec30484950d2e 0x13d422184ef041e))) (q (q (w 0xdc00384e9095e 0x1a7c1c780010b6a 0x1de35687250c06 0x13141c781d90345) (w 0x210a04fc0370002 0xeec16f832f051e 0x18740bb85e482a7 0x56e17082eb0926)) (q (w 0x112c1e8807502a6 0x27c35282ab0cfe 0x13d422180770d4e 0x13a427784af098a) (w 0x180c2ca8609000e 0x1a84392873b0b6a 0x401b84950d2e 0x1e34f86ad071e)))))))) (q (q (q (q (q (q (q (w 0xd7c1ae82a50b01 0x16fc180834906ee 0x1254213825f094e 0x542bd40778792) (w 0xc2c17382e30062 0x19fc0f983d10606 0x18242ca838f0556 0x10640d141538e76)) (q (w 0x5dc03986a682ef 0x139c27a84f90886 0x54c3528077095e 0x1ee413b83e707d6) (w 0x177c30185a30c12 0x1cec3a986a30b6a 0x1a841fd82750e4a 0x401b86650d2e))) (q (q (w 0x2039c69f071e 0xd8c194407789d2 0x27c35387c502a7 0x13d4221800109de) (w 0x180c0398077095e 0x182434f838f0e4a 0xd14412409f8e76 0x13d422182630916)) (q (w 0x1114353838f0c06 0x27c35282ab0cfe 0x165403b84af09ea 0xe3c392873b0c06) (w 0x1ab400380730d3e 0x1c2e4869c800f 0x167c25e4073806e 0x106435185bb04ee)))) (q (q (q (w 0x1a8a03bc3fb081e 0x163c2e582770036 0x7b41ba835f0afa 0x1dc35382e90f8a) (w 0x434b86a1084e 0x1c34e86ad0d3e 0x1c942ef85b5006e 0x1d4c3dc873b0b2a)) (q (w 0x27e1fd80730d36 0x129c18081530691 0xdc34f800109da 0x28c16f417784ee) (w 0x13d439384430852 0xf9c0bb84af098a 0x106c35182bd04ee 0x1a940cf86a7081e))) (q (q (w 0xdc00083fb013e 0x180c2ef86ad0d3e 0x1cec2d185950e4a 0x1cc34d87530f72) (w 0x9c413b81c8813f 0x13d422882a08147 0xdd41af84e9095e 0x1a5c35082e90f8a)) (q (w 0x1c356869f0002 0x165439286030b6a 0x27c05184270e76 0x68e01b80730d36) (w 0xb8416f81d30ee5 0x13d4221848b091a 0x1a9c27484ef095e 0x1ab400080a30346))))) (q (q (q (q (w 0x16543928603006e 0x27c039869b0e76 0x422282868347 0x27c39286030d5a) (w 0xeea0d1c1a30d4a 0x13d4221815b02a6 0x13a427784af098a 0x1a6c04f81a30d4e)) (q (w 0x1c942da860300e6 0x1ab434f8001006e 0x1a8c16281da80e7 0x11d40cf86a50036) (w 0x125433286970d42 0x1c942ef86ad0d3e 0x172434d873b0b2a 0x1c34e800100e6))) (q (q (w 0x120a00dc3fb006e 0xb7c15182d705e6 0x1ab41ce864b009a 0x1314393846b0d3e) (w 0x9dc0bb84c304de 0x1d4c3dc8077057a 0x1a6c20d840f0d46 0x16542d180730b92)) (q (w 0xdc003869d0e76 0x400d86a70832 0xb9c1da837080ef 0x103c351827700ee) (w 0x1a5c350801b0d4e 0xe5439d85a3092a 0x1a6c34f86ad0732 0x1a7400080730b92)))) (q (q (q (w 0x15f200dc037000e 0x172c2dc858f06be 0x1a5c35084270146 0xd8c1ad4077892a) (w 0xba403b86a503f6 0x136433286970d42 0x1cec2d18595092a 0x1a7c3568399072a)) (q (w 0x403985c90d36 0x6c01b80070d3a 0x1dc1da85b8813f 0x122a03bc4950146) (w 0xe0415f8193059a 0x1a8c0a380230946 0x1a5c11c82770ee6 0x54c34e84950cca))) (q (q (w 0x13bc27487250b6a 0x6c03b809f0d4e 0xe541cc85c90d36 0x1cec2ca85a30d5a) (w 0x1c000869d00e6 0x122a03bc0370d3e 0x16643248277094a 0xb8417383b504ce)) (q (w 0x6c04f86a700ee 0xe541cc85c90d36 0x202403985a30ba2 0x125434b86a10e76) (w 0x1c34e86ad0d3e 0x1240324007806e 0x11ec0b980a88037 0x1a7c17487250bbe)))))) (q (q (q (q (q (w 0x13a41fd84ed02f6 0x400380370982 0x1de234850080e7 0x1cc353877302e6) (w 0x1c26084ed02f6 0x129a000c001006e 0x20840004007864e 0xde25784ea8003)) (q (w 0x962000c0010d31 0x6940c7407384c2 0x28e26884ec813f 0x2a613584cd0f85) (w 0x14020a9c4cd04dd 0x186c137415b88c6 0x9bc230882e82e7 0x67e25884f882ef))) (q (q (w 0xd520d1c2431081 0x104c3f141c9864a 0x7660f8850283a7 0x137a0edc40f0045) (w 0x88c27741ed8bf2 0x13b20fdc41703e7 0x119c0a94223899e 0x106c0d185050a06)) (q (w 0x133c28041538832 0x1f8c0e081a30e4e 0x11a414141a3891a 0x144c35581530346) (w 0x143c35685150d4e 0x41e181538d3e 0x1a9c0a986130347 0x8e600086ad0a1a)))) (q (q (q (w 0x93a12cc2fb0345 0xf1409282ff0b86 0xa7440a83c4849f 0x144435581a3049e) (w 0x8e400081530d4e 0x8e626485028347 0x54c34c82590345 0x14b411640018002)) (q (w 0x68e234877282a7 0x4c2116c0cf06f1 0x1d42042c01f010a 0x148a127c405080e) (w 0x19aa12cc0d101aa 0x986004800f001a 0x1ee07e807b01fd 0x69e0d381a90a09))) (q (q (w 0x98e34383d30f61 0x1832133c4db09e9 0x15943da42738132 0x4d213ac2370f0a) (w 0xbc25342798106 0xc84256427b895a 0x129c0fa84ac8507 0x78425642878642)) (q (w 0x582143c321050e 0x5d61f883f902ea 0xa2e36081870de9 0x27e220809f0871) (w 0x9ba147c27107d9 0x1e1c24f42818502 0xa963ca849e8543 0x81a153c5510365))))) (q (q (q (q (w 0x55c37942af83ae 0xb1620783f28583 0x8ce0e882330451 0x12a4253808b0b4d) (w 0x110216dc4c105b3 0x188a167c43b059e 0x216fc05f00a2 0xb0435b42e58eea)) (q (w 0x1aec06586528583 0x1b1c065865e85d7 0xbee22f843a85db 0xc0e00680090b79) (w 0x3c00680090cdd 0x12441698470860b 0xf4c1f942d3891a 0xe3c1c88662860f))) (q (q (w 0xc3617a84908617 0x22187c5c10299 0x1bc2189c21b043e 0xc7e1858655073a) (w 0x1402193c7b30db9 0x12bc39a43298982 0xc7e18f8780865b 0xbc617882f704dd)) (q (w 0xfcc1f882990ef9 0x184413742f7883a 0xd16207848c866b 0xa5a01fc03f01c1) (w 0x86c27640e18836 0xd1e10f84ea852f 0x10c217cc2f904dd 0x10940114349830e)))) (q (q (q (w 0x1040c74351828e 0xd6e00581e086af 0xb6a1b4c1710045 0xf0c1d3437187a6) (w 0x1174208826e86eb 0x1bec289871086ef 0xd9431e43878ede 0xd8c37c436586c2)) (q (w 0x18e21b2c3650c86 0xd9437286e306da 0x18dc1b186ce86cb 0x129c041802e86db) (w 0xbe308831906aa 0x6221c4c41b05a5 0x3c2fe41898216 0x87c10d8313001a))) (q (q (w 0xd4c14d84ee8627 0x177c3d6847e8537 0x1ac2174c2e90e4a 0xe76349839780be) (w 0x10fa1cfc4610a09 0x24406341818302 0x108c14f80c68753 0x6a60d483cc8757)) (q (w 0x17fa1d9c3ad0fb9 0x142c0cf43bd801e 0xf0628687b4833f 0x9d21d7c3af1045) (w 0x51c1c442758a1a 0xf3628887308713 0x21421f2c50b0f9d 0xf7412743e78a22))))))) (q (q (q (q (q (q (w 0x14541d282e8849f 0x1bec086866285d3 0x184426b84a887e3 0x1c7c1e985b687eb) (w 0xfe61e583e887ef 0x10921ffc27707d5 0x10e2200c3f300da 0x11ba1abc43b06ae)) (q (w 0x100e3b386870082 0x102621d82cf08e5 0x24006800f0bf5 0x108e19d83548843) (w 0x17ec33c84b10605 0x10a6004800d001e 0x24006800f026d 0x4c600781308857))) (q (q (w 0x138219dc33b09a9 0x1334276442d87fa 0x10de14e84ee885f 0x67e285880b033d) (w 0xcb61bc832d09f1 0x1cec39286090c06 0x87c20b84ee888f 0x11360eb82088897)) (q (w 0x13ac1a3821b0855 0x113e1d88636868f 0x32418082a1045d 0x17f2150c3850702) (w 0x1156007800d0012 0x115e00780090265 0x3c00680090ce9 0x1b5c0ab86b088cb)))) (q (q (q (w 0x13ac27e848c88df 0x11ce233850488e3 0x9ba240c4cd04de 0x12042808467085e) (w 0x1952217c4ef0832 0x17a40d944818196 0xfec01b4483893a 0x17ac1f48037893a)) (q (w 0x15a41e581570e5e 0x76c11485b30ad6 0x115439381d7030e 0x4cc18282310f3e) (w 0x10ac1de87650606 0x90c007800d0012 0x90c130842f047e 0x1e92245c42f047e))) (q (q (w 0x3642404493830e 0x71c20d84708903 0x1402217c42f0916 0x1ea4103447189ce) (w 0x10ba245c1570692 0x139c2814497849a 0x10ba24bc497085e 0xf2c24541a38346)) (q (w 0x16cc182848b83ae 0x16f424b81a30046 0x3c00484550eca 0x984215800d077a) (w 0x83c221845b08d2 0x68e217821f0436 0x103416383330fd1 0x128424e829102da))))) (q (q (q (q (w 0x6cc1f483ed086a 0x153c1e581870916 0x1e542ad85d30e5e 0x55c0eb82070aae) (w 0xa443cf83128523 0x16cc3b28303060a 0x4d409985890aee 0x98410784d908ea)) (q (w 0x10bc10d821f0856 0x10bc10f821b0012 0x10bc10d821f001a 0x10bc10f821b001e) (w 0x86c10f842b03b6 0x87c10d8727085e 0x139c03b4135885e 0x90c0e0842f091a))) (q (q (w 0x18e203bc1a3026a 0xd5209ac0ab0136 0x2433d41a38132 0x13a130c00d001e) (w 0x13e07f80fb0072 0x4d431a809d0d65 0x43c0888626813b 0x110c1518432821f)) (q (w 0xa9e1538508826b 0x205a163c3210705 0x83c12b43038a1a 0x62606581888627) (w 0x83213cc27906a9 0x17c369433383aa 0x10be2228348881b 0x1612219c3950b01)))) (q (q (q (w 0x2002245c399072a 0xe64219449786d6 0x12662df814c8867 0xeea00cc01902b9) (w 0x844292426784ce 0x55c1f4449b8426 0x174c21844a587fa 0x12de06a85168967)) (q (w 0x12ce22284b30605 0x10fa0a9c1530a11 0xcb225cc45d056a 0xa5a196c75f0eda) (w 0x29c28b4297898a 0x13461c8822c8977 0x140a13fc4af04fd 0x121401144d58982))) (q (q (w 0x1a6c02f86ce890b 0x84c0a8820689af 0x83226ec51f09b7 0x34425b44e3820a) (w 0x5540a8851f096f 0x8a411984e3046a 0x1424296855f1056 0x55605084ba82a3)) (q (w 0x9f225dc1090789 0x1272273c51f0a76 0x16fc09f827d096a 0x13d620b834689e7) (w 0x13fe02d80570a41 0x13fc2df413f827e 0x131c2814519829a 0x11f414a840a8a57)))))) (q (q (q (q (q (w 0x6760cc819d08fe 0xcb214ac45b091d 0x3643aa838f01b2 0x1244235839a865b) (w 0xbcc17c439b891e 0x19e024806685f3 0x13842728337097d 0x102e20e826e866f)) (q (w 0x198a1e1c4370785 0xe3c27c447d8962 0x139614f802c897f 0x27227cc50d0ded) (w 0x3422b409d8686 0x9bc20f84648687 0x18bc1c78624883f 0x1f619f807c88af))) (q (q (w 0x13ba297c1cf0add 0x70c0334537881e 0x1db4161837a80cf 0x70e1c688090596) (w 0xef2161c02700c9 0x364357437b83ea 0x14ee02580f88a73 0x3ea07cc09301f1)) (q (w 0x19d2123c091048e 0x1c222a1c0df01ba 0x24406045458f36 0x7e00f80c48a8f) (w 0xffa2a4c1d70add 0x111436d43ff82ae 0x3c2fb454f8db2 0x17722b2c00d0012)))) (q (q (q (w 0x15b60068009001e 0x15ce24681ab05a5 0x193a2bbc4c509d5 0x55c1fc4579821a) (w 0x1c1c03b870887f3 0x704215457d8e16 0x90c11f842a8aff 0x10022c5c4170b07)) (q (w 0x143c387440182c2 0x61c383458d8a2a 0x17c35d45918d8e 0x3400485a48b27) (w 0x4343184595801e 0x116c0e9459b8222 0x1bbc06c86c88b3b 0x168602886208b3f))) (q (q (w 0x16960df81cb0ad9 0x169e08981110c2d 0x16a608d81bf04ad 0x16ae120823d0b29) (w 0x14d22d7c3bd0ec9 0xd5a2d8c05f05d6 0x9042d445b388b6 0x1b2c06c86f08b53)) (q (w 0x16e612085c68b6f 0x16ee36581870e15 0x4c600680090261 0x17c2c980d90da1) (w 0x90c0ad45bd820e 0x108e21184d282b7 0xb4a2e2c11b01f5 0xb4e0a381c70826))))) (q (q (q (q (w 0x171e08b85b904ad 0x33632780cd0d7d 0x16922e4c4451019 0xe8426845a5838a) (w 0xe961d2849689a3 0x179a09cc1390339 0x144c133419d825a 0xcb61d0832c84cf)) (q (w 0x12fa1d0c5130749 0x143430543a58a1e 0xcb6287832c892f 0x1bd20d2c1a50685) (w 0x8f413044bf888a 0x17360d584088b97 0x175635e83610d81 0xe02085c10b0cad))) (q (q (w 0x32c11545d98642 0x175436445db846e 0x102609984088bab 0x2fe0468115017d) (w 0x3da2eec3190955 0x6842d945e5822a 0x7d40ec45e78f3e 0x21c04484ac83b3)) (q (w 0xeb41d886d0810f 0x17a61d886da875b 0x1b822f6c3b10ce9 0x131c2ee45f18762) (w 0x17ce18c83548bbb 0xbfa2fbc3b10db9 0xec435d418b8316 0x194c2ed86ba85ff)))) (q (q (q (w 0x17ee1d886228bb7 0x17fe15f82bb0701 0xafa1d8c3b10d61 0xb7c17242bf8eba) (w 0xafc18b82f10c03 0xafe1ba83a701ca 0xe0c2ff80810bd9 0xc5c01083550103)) (q (w 0x3941d382ef05ea 0xd543ac808085df 0xa82040c0e50042 0xe9c16685c30302) (w 0x854091844e8303 0x1d12150c3b1074e 0x178413785ef04e6 0xbfc25881d70302))) (q (q (w 0xec42fb87770542 0x20418b8301078a 0xe9c1ba80e5057e 0x10fc01e811e84e7) (w 0x62c16685c30f96 0xc8c18b82f104e6 0xe9c1e282ef0102 0x13c415f837501ca)) (q (w 0x12d409784e6807b 0x5b40dd83dd07fa 0x11fc23d849f0942 0x156c2ab85290f2a) (w 0x110c3a28099089a 0x1ddc41781770542 0xf1421382e10a0e 0xe9c17885fb01ca))))))))) (q (q (q (q (q (q (q (q (w 0x47e2fb83b103ae 0xe9c2e187a10301 0x1134257878e82ef 0x10dc04c84e9041e) (w 0x5dc1378745053a 0xec42fb81d7023e 0xc5c18082ef0bd2 0xdd401e85f10102)) (q (w 0xeb417f80e5057e 0x157c04e8208807b 0x20204ec5d709ae 0x39415f803d0642) (w 0x7041a1403d875a 0x4dc0a184088103 0x47e140871281cb 0x103c1f981710711))) (q (q (w 0xa641a9417183b6 0xf406c837882ef 0x169c087863c8303 0xf42978446821f) (w 0xf62067c237019e 0x159c196418b8106 0x13a41f784a68377 0x9ce25f86f683b7)) (q (w 0x1c92008c0550021 0x20c2564281807a 0x8ba14ec35504f6 0x144c36f42a18a62) (w 0x144c21042bf8da6 0x144c37a42e184c2 0xf400081870a8a 0xbbe27a82bc8003)))) (q (q (q (w 0xbc6369850f0dc1 0x1b8436c854f0861 0x9ce13986fa85ff 0xc8e38081570d71) (w 0xcb62c684f90df5 0x5a21bac7370bad 0x71c0404169807a 0xe2621585ae8103)) (q (w 0x41a193c3270dbd 0xf41bc4107807a 0xe9e01e83be86f3 0xd321d6c03d0775) (w 0xf41a7434d807a 0xd2e01e834a869f 0x1f421bec03d06f9 0xf41f243b1807a))) (q (q (w 0xefe01e87ec8777 0x1ca21f2c03d103d 0xf42844409807a 0x111e01e8752886f) (w 0x1cea227c03d1011 0xf440b447b807a 0x12d601e882a8943 0x1cb225fc03d0a69)) (q (w 0xf411644e7807a 0xb2e01e82ca845b 0x20321e6c03d0799 0xf40cf44f9807a) (w 0x141e01e856e833f 0xc0a0c4c03d0311 0xf42594303807a 0x125e01e84968967))))) (q (q (q (q (w 0x99a0a8c03d02a1 0xf41534267807a 0x70e01e81c2854f 0x15220a9c03d02a5) (w 0xf42e44509807a 0x14be01e85b08a53 0x1f9a298c03d0b79 0x86c051403d807a)) (q (w 0x14d62d1834c8147 0xae416b803b087d 0xb5e0e0839a8077 0xe6e12a8489078d) (w 0x95c2a4c12505bd 0xb9441c84ef0736 0xe341d3439b8c1e 0x1d42bd42e385c6))) (q (q (w 0x1140d743318662 0xb0e0e282c2874f 0x12d2212c1490849 0x664292454f830e) (w 0x163622d85048adf 0x120e0ab81d70905 0x14120f9c41b03e5 0x106e234879f0342)) (q (w 0x1b82067c393019d 0x168c1a743938a1a 0xa96152844e8b4f 0x16be095812f0869) (w 0x16c602582f300d5 0x12822bbc21b0aed 0xa0440945bd8ba6 0xf122e4c4450a1a)))) (q (q (q (w 0x133c28145d7824a 0x46608c83c48bd3 0x1c7c1e982990669 0xaae155837c866b) (w 0x1c419780350af5 0x18240e1822d0766 0x32c25f847b0026 0x4e16583b10526)) (q (w 0xd61ae835f0b09 0x70e13b853508f5 0xe0a116c4b109f1 0x10d201fc381007e) (w 0x36436342938b7a 0x1fd421b42cb8dda 0xd7e0eb84b486bb 0xd341a7832f0629))) (q (q (w 0x14140d0843a869f 0xe0602f82e486fb 0x94e1e282530785 0x1d1a1d9c3810db9) (w 0xd2a14ac29502f2 0xf0e22387570eb6 0x1b0225ac17d00f1 0x62a280010a26)) (q (w 0xafe15f807705e1 0x18b21c9c3930db5 0x1b7a27cc6270a26 0x102c18645358a16) (w 0x102e18b8382861b 0x15160e2821d04ad 0x15122bdc4c1094d 0x143429445458242)))))) (q (q (q (q (q (w 0x97612e83308a53 0x22116c50b0459 0x18aa198c21d0432 0x123a2dec62d0a22) (w 0x142c316446b88d6 0x8fc11c450b8c5e 0x17b60c584aa8473 0x18f20edc4c303b5)) (q (w 0xef2085c59b0216 0x26c35a459b83b2 0xe407f45ef8c76 0xb2071c0e701c6) (w 0x30e06180c10242 0x17c636880d90d75 0x63a155c0d90555 0xe44009435b86b6))) (q (q (w 0x13540d581ee8027 0x2fe05680be8723 0x1b6a2fbc38f0dc1 0x38c07d45fb80be) (w 0x17de2fb86d081c7 0xa2421c81a50881 0x131416c41a587a6 0x10e6261826e85b3)) (q (w 0x95a220c0250035 0x120406645ff8432 0x1206260817a819b 0x1ad2302c18702a5) (w 0x29419945398a72 0x5bc0b383e8814b 0xdf6231837c8667 0x14f424081f70711)))) (q (q (q (w 0xf4c043448189aa 0xc6413c8610810f 0xb4e169857e84f3 0x12022bfc1870e71) (w 0x5f427244818722 0x181e028862a89cb 0x15f6289850f0af9 0x16d41d684790459)) (q (w 0x8d432743ad8502 0x11e427b81eb0a4a 0x11e60b786470cb2 0x13dc23f81eb0add) (w 0x93c0f384f288ff 0x11e423f844508a6 0x5bc202848b0866 0x191c32c83cd09be))) (q (q (w 0x177c1ca84b10ca2 0x17ac14086030bf2 0x19320b7c511088e 0x11fc22981e78936) (w 0xdac1da848b07ce 0x177c2fc860302de 0x194432386590502 0x79a0b7c4b10a22)) (q (w 0x191c32c864f046a 0x8d61dd866083cf 0x178410480710621 0x66429281e90c9a) (w 0x36c13e85c9092e 0x10dc223855f0bd6 0x17e4270842d080e 0x1d842df85970502))))) (q (q (q (q (w 0xdac1da848b0866 0xe640b7823506c2 0x191c32c830b072a 0x12c427885110ca2) (w 0x13ca038c6570cc2 0x10b4203824f03d2 0x114c258851109c2 0x11442c2858103ce)) (q (w 0x111c0cf822d0bd6 0x144432886470cb2 0xa042fc84b10a52 0x1984288836706d6) (w 0x7b206dc0710cae 0x1c406d8281075a 0x198425885110cae 0x1864029865280e3))) (q (q (w 0x1c603883c5024a 0x146206dc5cd0875 0x4fa0b7c1870e72 0x10bc0b781b70372) (w 0x5be2c58346827f 0x4c6098842b0589 0x13b20f3c36907e5 0xc6426183550bda)) (q (w 0x5dc0af41ed84de 0x12a4192867082ef 0x8b626a84c10af6 0x8d611e8241001d) (w 0x76e13781db06a5 0x93e1a983ef0539 0x66a08ec11d0789 0x66e1d984af0642)))) (q (q (q (w 0x49431b80530c2d 0xe343b0429d878a 0x61c0a842c58716 0x18cc02f86368617) (w 0x7440ea813e8623 0xc2c2a885d303ae 0xeca09fc4370942 0x1dc32042838506)) (q (w 0x191428985150c86 0x6ec1d943478a1e 0x1ae428a86b68377 0xd1e1a3863c86d3) (w 0xdae37685150dcd 0x1dc2c885150515 0x18a2000c2e50002 0x15f2145c0510bae))) (q (q (w 0xa2c37a438b8a2a 0x143c2dd428b8716 0xa2c0c380010d82 0x1b821c6c3c50003) (w 0x143431543958a6a 0x143c34843998c5e 0x12041d943ad84c2 0x409285a0876b)) (q (w 0x61c6828b030e 0xa2e317850f0c4d 0xfe21c5c38b0de9 0x13aa1c6c7390a9a) (w 0x13b21ddc38d07f6 0xe1c1d6821b03ea 0x71c2cd81c1038e 0x6a41e343cd8382))))))) (q (q (q (q (q (q (w 0x9541de81f50a02 0x6a61e681c1038e 0x6a41cd80510a15 0xf120d4c1cb079a) (w 0xf1e0d4832d04aa 0xf3609280510b79 0x78c26a83c50e19 0xf1c12a850303ea)) (q (w 0xf341e241a98352 0x119c186837a84ab 0x95417a848f08d2 0x6a40f18503098e) (w 0x12040f142f583b2 0x10c217ac2f50bd2 0xf241078221013a 0x110c1aa84a70a7a))) (q (q (w 0x130419480830116 0xda42f481e303c2 0x2761c581cf0e1a 0x107424882f905bd) (w 0x9bc41b846906f6 0x2740d48503098e 0x27423982f50002 0x78a04ec2f50002)) (q (w 0xbc204ec09d03b2 0xe520d4c09d00be 0xe4a0ecc39b00be 0xa720ecc1d900be) (w 0x7640d4429d8136 0x6a641c809d813a 0x7660d4805f057d 0x15ec15e84f50855)))) (q (q (q (w 0x19c40f1808b0982 0x7c4386832d0486 0x22e04e81a903b2 0x103c0b8857707a9) (w 0x6a6028828a813b 0xf120ecc4ad0765 0xa2e15f81e38a92 0xb86121823f05c1)) (q (w 0x1b02145c05f0515 0x195a178c6c70a2a 0x98217ac65f0a2a 0xe62186c56d0a2a) (w 0x8fc2f4432980a2 0x189c28a860686f7 0x12bc1dd439380a2 0x11dc1488483041e))) (q (q (w 0x174421a843104b6 0xf2c1c6854b07ba 0x1c0212dc4d90e72 0xe4a148c6f30a2a) (w 0xa821c6c28b0236 0xe3417a81890196 0xbc41d981d70002 0x4841c942a18516)) (q (w 0xa8614582a1068e 0x79c20b81a70619 0x40da825b0522 0xbc41d983d506f6) (w 0x6b428241a78516 0x8bc17a80c90e92 0x155c29985670312 0xd1c04d844d0aba))))) (q (q (q (q (w 0x83c10f8221061a 0x75c15081a704ae 0xbc41bd80010766 0x5ca0c4c4d50516) (w 0x5ce28282530b86 0x5ca0c4c28b0312 0x5ce0c4838b0516 0xda40c4c5d70c3d)) (q (w 0x5ce0b981a78516 0x1d9426082ef0711 0x79e41c8172835b 0xa441e5803707f1) (w 0x15a439785eb0512 0xf540eb82290ad6 0xc3410f81ad0766 0x22c000838b05e2))) (q (q (w 0x8fc12182310516 0x60f381a702e6 0x414582550e19 0xcb409283288003) (w 0xcb201bc0010516 0xdc1458001078a 0xde1e983568003 0x52c14b83d706ad)) (q (w 0xb3421c83d68117 0x95c0d0878305f6 0x22c1d681c1091e 0x403b84ed03c6) (w 0x9ba092c53701c2 0x117c22e83ad0146 0x1dc0708419024a 0x95a092c00103c6)))) (q (q (q (w 0x118c27e830d02f2 0x5ce0f1832d0002 0x90c12284b50619 0x133c26681730a0a) (w 0xa142768125065a 0xe4a092c22103c6 0x5ce092812103c6 0x4840b980770351)) (q (w 0xe8a092c1e3024a 0x1de03b82970146 0x12bc10783c90f2d 0x112c27484ef0046) (w 0x5e6126847082e7 0x88c1868243073d 0x5cc225846102f2 0xdc41d982f103ae))) (q (q (w 0xd1c04d832d0002 0x78c1458369024a 0x28c0ad830c82f3 0x5e420a826f099a) (w 0x112c1d981d702e6 0xbc4196800106e2 0xd1c14583690136 0xc32051c1e3024a)) (q (w 0x56c276817b0436 0x56e0f1832d0002 0xdac0b2837d083d 0xd4c26b830907fe) (w 0xb6c1d9849f0602 0xfa41f583c904e2 0x156c2ab872f0f2a 0xd1c04d8001041a)))))) (q (q (q (q (q (w 0xa440ab80a9024a 0x133c25783690146 0x78c145832d02b6 0xdf418640a987f6) (w 0x75c05484ef043e 0x133c26083b307ae 0xcb417880a302b6 0x78c000828b06d2)) (q (w 0x1674170858c8147 0x28c38683870002 0x163438640a983c6 0x40f180a3070e) (w 0xe1c38680010bce 0xafa092c1e30146 0x131c17c84f900aa 0xe1c2c182950f46))) (q (q (w 0x78c051870d0002 0x1634054812507ae 0x78c051870d070e 0xeca000c2e50002) (w 0x63407340558392 0x28e03d81af01fa 0x7dc07f82d5009d 0x132c3ed40a983f2)) (q (w 0x4433a41258bc6 0x75c0d8835c8023 0xeca0adc00106be 0x151c31b41658ece) (w 0x8a20b9c0990136 0x6c42e7851f0272 0x96425b816702ae 0x5cc0ad844d041a)))) (q (q (q (w 0x1b3436a86730db6 0x13640f2805f00b6 0x177c1cb81d70436 0x111c29385930502) (w 0x4e600084370a5a 0x75c2ed82230dc1 0x4e402f83970b26 0x410d84370a5a)) (q (w 0x18dc04d852e8273 0x42408d812100be 0xecc0e583970272 0xeca09cc2df0002) (w 0x77c1d941738642 0x5ee26283b282f3 0xeca0d3c4c90765 0x129c1d941a98952))) (q (q (w 0x72625583b2835b 0x134a0efc3d30765 0x128c1d941e3892a 0x79e24a832a83cb) (w 0x137a0fbc4c10765 0x427041f98002 0x88e18c83b28437 0xeca117c31d0765)) (q (w 0x427d4253864a 0x96600084f684ab 0xec212dc495090d 0x1f341d942898002) (w 0xa4600083e48517 0xeca14ac5e30765 0x1c7c1d942a1855a 0xa060008280855b))))) (q (q (q (q (w 0x10da15fc0010811 0x422342db8002 0xbbe000844e85c3 0x12fa178c00108f5) (w 0x1a1c1d942f58002 0x65e24a819685f7 0xeca0acc49502b1 0xa1c1d94007800e)) (q (w 0xc2600084e6850f 0x2d2131c2630765 0x1d941d940b5892a 0xc661fa83b2861b) (w 0x10a218ec3f70765 0xbc1d94321892a 0x9ee13d83b2805f 0xeca192c0010a0d))) (q (q (w 0x1f241d942c7858e 0xcae26a83b28653 0xeca196c4030765 0x419b434786e2) (w 0x5460008150866f 0x54a153c001054d 0x428441538002 0xda624a842286bb)) (q (w 0x14ba1b5c7db0765 0x17741d943718002 0xf6000803c86f7 0xeca1c3c5d90765) (w 0x40b4411f823e 0xecc00080ce82d3 0xc9e24a8326819f 0xeca171c00105c5)))) (q (q (q (w 0x125419d4297852e 0xcd619a83b28677 0xeca1afc00106bd 0x40e14307860e) (w 0xa4e00082928387 0xf0a009c0010025 0x415243898002 0xe2e1c883b2854b)) (q (w 0xeca0d2c1a50765 0xb641d942398472 0xe36000854e85b3 0xeca116c22d0765) (w 0x430243918a56 0x21e04383b28727 0xeca0edc1db0765 0x17cc1d9427984f2))) (q (q (w 0x93e12783b2872b 0xc2a0f6c1ed0765 0x409f430b8002 0xde01b83b28003) (w 0xeca09fc1ef0765 0x125409c4125824a 0x1b9c1b086ee8273 0x1ec07380fc83df)) (q (w 0x1be4268866081cf 0x48e091829c8733 0x197214ec1d70521 0x75c1c6439b821a) (w 0x72425782be873f 0x90c23485048747 0xe661cc86ee875b 0x661048019040d)))))))) (q (q (q (q (q (q (q (w 0x81e1988025018d 0x82610c821d0019 0xec632a810d0dcd 0x32c34f810302b5) (w 0xece1ce810d0d82 0x40e081810102b5 0xe741d9864f05ca 0x25c03f81d88767)) (q (w 0x1f619f820100fa 0xa1c14180830651 0x20e1b686d280ff 0xf0404bc75f05dd) (w 0xa1e2d382f08403 0xcfe18f80cd06f1 0x18921b6c1110c75 0x1b221bcc6210302))) (q (q (w 0x9c30043998732 0xf0600280b10777 0x3dc02380430399 0x2ec1e085c70b72) (w 0x10e00280b1022e 0x10c06387910411 0x10e00280b1022e 0x3de08b804701f9)) (q (w 0x340e6c5450c01 0x2c4021809101ee 0x1eac30040f7800a 0x2dc07b85b901ea) (w 0x1405881170086 0x8241dd80c68087 0x45c12085b901e2 0x2ec1288064816f)))) (q (q (q (w 0x3404880e281e3 0x45c30080f10b52 0x37c05b81cd0072 0xe600280b10086) (w 0x5fc111802b04dd 0x10e19a816302ee 0xae015802705f9 0x58c1378339032d)) (q (w 0xac063817f0126 0x15cc248845d0086 0x91408c80050fc6 0x45c10e81c704ae) (w 0x57c19e80c68057 0x16c416f404384de 0x104c20e817d0086 0x8740e381e10056))) (q (q (w 0xae17281170292 0xb6002802d0751 0x2440168269009d 0x171c0e581c1001a) (w 0xb7a016c5b9022e 0x8240e0804700ca 0xb94015802d0176 0x2cc05881170072)) (q (w 0xa0c0714005800a 0x83c1ec866f053a 0x45c126866b026e 0x2e40028099015e) (w 0xcc400d82de8057 0x45c172802b0166 0xb6a015c2510176 0x50a016c20b0abe))))) (q (q (q (q (w 0x7042354039815e 0x9b415a81588087 0x95c1108094808f 0x2041a18241009a) (w 0x13e22e826d0116 0x20600780090021 0xb94040823d01cd 0xb3424782d70396)) (q (w 0x12e421f82d10572 0x117413680e1009e 0x1ef41798600809f 0x13e22e8269009e) (w 0x123c0e5801105c9 0x10ac004843d059a 0x74c1a1800d001e 0x3ac023400d88ba))) (q (q (w 0x6340a1802b05f6 0x1ec04a82cd0146 0x1340218257035e 0x9b400681c10482) (w 0x2a2006c45d009e 0x52c247825705e6 0x96c0c74011847a 0x122407e8023087e)) (q (w 0x11740e982cd05aa 0x39a021c23d0296 0x63c25c843f05a2 0x52c22e803b08ba) (w 0x52c01b8043047a 0x1174027800d0022 0x46065835c801b 0xcbc03a87210629)))) (q (q (q (w 0x17413b81c3050e 0xb4a01bc2f50062 0xee0b88345013a 0x1b32021c0dd01f5) (w 0x16ca023c69700be 0x77c13d404d875a 0x77c0a48022809f 0xbe4247407583c2)) (q (w 0x22e1b9826e8103 0xd5c134841b06a1 0xa840458461027e 0x9e414a409583be) (w 0x2760ef800b04a6 0x1d60f0842500e9 0x1d418c81490801 0x9ec111808b04d2))) (q (q (w 0x1d6075809d03be 0x1d2045c3950115 0x10417d808b08ba 0xb3c075809d0266) (w 0x692020c1df0116 0x77c04582b905b2 0xd6a020c0950082 0xc1c0bc8161028e)) (q (w 0x4cc129824f03b2 0x22c16780eb0082 0xc5c0af404183be 0xdaa03ac0b504d6) (w 0x6a2045c125034e 0x5541624095895e 0xc2414482e700b2 0x2b41aa409d808e)))))) (q (q (q (q (q (w 0x2a6023851c8147 0x1482001c0470005 0x11c29140b1808e 0x2de0238760816b) (w 0x146a070c0470a2d 0x11c0a840e7808e 0x3de02384fe81e3 0x67207dc04702a9)) (q (w 0x11c25b4119808e 0xd60238034824b 0x2009c0470025 0x11c1624001808e) (w 0x4de023830a8267 0xb201bc047006d 0xb635c82e50646 0x4a002c00b0009))) (q (q (w 0xb741a64013821a 0xa34164825c808f 0x1b7c10a8636827f 0x77c242832c828f) (w 0x12412480fe8297 0x2dc1b3828882a3 0x2741b380b682ab 0xe7204ec05901f6)) (q (w 0x87c12b40b78206 0x4441884159838a 0x58e180816882c3 0xb920b8c3c90949) (w 0x61408c4177816e 0x14b411581530306 0x16a42e5415385b6 0x1034172417984ae)))) (q (q (q (w 0x58608e816102fb 0x42a011c1df0045 0x43a085c1610976 0x42e084810b078a) (w 0x1c633180710cbd 0x502087c15b0b25 0x2fc06280af000a 0x4240858027043a)) (q (w 0x50605e801a817f 0x1a4025874504dd 0x24c05e80b900ca 0x3a0adc25701c6) (w 0x8640ad808d02a2 0x1a420a8c24504ae 0x56a0b0c23d0482 0x1a440bfc04900f6))) (q (q (w 0x5440b082570432 0x546084810b017e 0x95c10c817f0b29 0x9040bf418d8b56) (w 0xe3c0bc821904c2 0x42c25d8151031a 0x27a0a8c0bf0212 0xe7c2fe802b06fe)) (q (w 0xcc4182807f05ca 0x42c10c839d0856 0x5e606f80dd0192 0x5e40bfc4410285) (w 0x54405f80dd01be 0x376085810904ae 0x9bc1ac829900d1 0x12c04980bd0172))))) (q (q (q (q (w 0x95c06e80fd0b8a 0xa92025c1090216 0xcec27681d70642 0x3241ae40698602) (w 0x1fc12680690706 0x8f4120842b060a 0x5440258231048a 0x1d2025c0bf073a)) (q (w 0x4dc2fe80e50262 0x75c11082e509da 0x1a600481270b12 0x1fc034819f0841) (w 0x8d40b0842b060a 0x91411e82410b72 0x2fc1ce810b0462 0x994152404b8096))) (q (q (w 0xc140eb84b10522 0x140c015836880d3 0x108403f80690d22 0x83c05f839d0856) (w 0x12c12b82190442 0x3f2015c10b0212 0xac024817f01be 0xae084804b0216)) (q (w 0x12c015808d0085 0xd52015c1090216 0x3c02485e50112 0x8640ad80ad011a) (w 0x2fc084810b04ae 0x17c33a400f8056 0xe92004c00905ca 0x14b430187a7012a)))) (q (q (q (w 0x10ac0c085ad0ab2 0x22015c30501b2 0x8f412085b9046a 0x1fe2004c0bf001e) (w 0x2b4060400f815e 0x1406040438122 0x2440078043028a 0x40c03f40058432)) (q (w 0x3e2158305073a 0xe3c06c816303b1 0x10e1de842b0d22 0x2dc02182e908c9) (w 0x1694130800f0b2a 0x42c25d8005060a 0x6fc0da80bf0212 0x762002c00905ca))) (q (q (w 0xe3c05b802b0602 0x10ac130800f0b2a 0x8d43388161060a 0x141188245047a) (w 0x2fc00481bf05ca 0x982002c4bb073a 0x152004c565021a 0x3e08580ad0766)) (q (w 0x6bc14c846d04dd 0x2ec022878900d6 0x841aa83530286 0xdf41c986f48043) (w 0x140c0b481e501da 0x8418081730762 0xb9408583b306f6 0xf6408686c10196))))))) (q (q (q (q (w 0xae08481bf04ae 0x33c3738173007d 0xfc411b832503ae 0x1b04065800f0056) (w 0x1514004839d021a 0x3e08584bb000a 0xe42218789074d 0xee41db82670176)) (q (w 0x1d0415f821b072a 0x83c08481c9095e 0x180c2fc85b509e2 0x68c226402b8502) (w 0x28c1ec802a8073 0x884107839d0072 0x42c08481bf04ae 0xa92015c2db0abe))) (q (q (w 0xec201cc47d03ae 0xe401fc173067e 0xbc4304802b0602 0x198432b839d09e2) (w 0x193c0df82570442 0x42c2a280090212 0xae00780050976 0x5a425783b7057d)) (q (w 0x5cc1d88503019a 0xdec01040398602 0xe41aa80ad0316 0x83c01586630766) (w 0x95c11086610cae 0x15140048109037e 0x3c00284bb0216 0xdec0478670801f)))) (q (q (q (w 0x9c010c079018e 0x141d9402b8496 0xe6c37a40398976 0x75c09b82e48087) (w 0x4342bc86470cb2 0x443604045873a 0xe7402180450cae 0xe401580088023)) (q (w 0x934084810b000a 0xe1a015c00f0976 0x9d4249831f0546 0x1bdc32b804304e6) (w 0xa6c0f6404587e2 0xfa40b982b50e32 0xc0c067872f0dce 0x5941e486f30582))) (q (w 0xfc4022878301b6 0xac12181a10356 0x1b0406582e5049a 0x12ec00286570dee) (w 0xae01c800f0462 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,309519165923802806174831992866),(1,1805962143481282566),(2,118208037265441),(3,9003029041347177382002),(4,8264952087524081369121),(6,1085496716571181213),(7,968377286058450977),(8,70730425291431097663979553),(9,3689785713937504026653),(12,767611684168065468537604784168),(13,6494033124652764766344),(15,6789154008234084860039),(16,42041196552759701668848592042291429490),(17,1058473471284412530),(21,8855405528266247503905),(22,1080990361922764822),(23,124259244089458),(26,15052993577442018517068),(27,282281462117727569246540791830),(28,118207231713313),(29,9298280541963820024039),(30,50031738748950),(31,7018337712351056747060517927534625),(32,1058472920454709362),(33,1053965468576858145),(35,12617969311018734182422),(38,139104396075234),(39,1058472920119132274),(51,8892267487368991449233),(54,127008761258150),(56,9298276037809067155484),(57,12027736546106740891654),(59,136905372565685),(61,846764701413171340),(62,1103506163989913714),(63,124259512541298),(64,1085497266796888209),(65,1008923974476439630),(66,116009685147786),(67,1058472916428152946),(69,9150643533480057020530),(75,381),(78,164713282907300588285135744695686408699927),(79,129207784521866),(82,11437373171306787553299),(84,1787947744971800582),(88,1823976541990764550),(90,1841990940500246534),(91,63225878405153),(97,60453080139239443955613830),(102,14631010331),(107,1139539913509396685),(112,1751918947952836614),(113,8043627180838777684114),(115,1769933346462318598),(117,127008022642823),(119,1062978719844090060),(120,309515235143798960622326333474),(123,222654259019794),(124,7859033637662647066764),(125,1751930493898776586),(131,157232310468630),(133,1245217),(135,517944196871700502),(140,247605841542286926641138581510),(142,15100780689),(143,8523382168583935721586),(145,123705863102487),(146,1751932692922064902),(153,14315123814493904920648),(154,1630433370859986986),(155,309517352276634317415055220770),(156,1121495824896778287),(159,2028471242300673572443619741220870),(160,458091013654947857162178830481),(163,1116976275706552375),(165,8892389116445908598898),(166,194621209362531),(169,247606143921333798935885725702),(170,960678044181284150342656262176),(172,1121499672650973329),(174,10847144907794660253702),(175,126458267320520),(178,1062978720179241074),(180,50583642456090),(183,76473745668179320563540140),(184,108207236222316459504099375),(185,120410953375858),(186,127008761233542),(187,7718002721),(189,136905640812658),(190,1835104),(192,1558296054712647739),(196,1843254),(201,130306826453197),(203,1040451375120064627),(205,94908757481990923963826235),(207,563016481593065532),(214,134155586912370),(221,126035128894307208792604731),(225,463919145969901590),(228,134154512908402),(236,124258908258418),(237,75264155635162102235725938),(238,11289920813158069854226),(239,129208120270962),(241,1117027411990839411),(243,981901281160478835),(247,9150593986729276547159),(249,136905372278937),(251,139104933027954),(252,1693419988130267224),(253,136904701190297),(256,563012083009683516),(259,6346400621419037859975),(273,118211795902578),(278,1139547610090758258),(279,120410819158130),(281,11585118260682304167978),(284,16980025458),(291,9334867740801054752921),(298,1711436585126035516),(300,1711436585663037500),(303,194621209395299),(305,76171182131349938308202610),(306,14429085719),(318,194620672491619),(319,1666466566462398514),(320,413),(322,16712007833),(323,47834259308566),(324,53332488683552),(325,120410818691186),(327,1612398074918617126),(328,30790016974870),(329,58830449360938),(331,16711590002),(339,26391433527334),(341,12765628834200420999227),(342,1058473471284658290),(343,11437499272096421175334),(344,12175256455500821782538),(345,14429634631),(350,15705358563),(353,761196308224680076),(355,120410952908914),(357,131956025983003),(365,432),(367,1179695),(368,420),(369,12986944727088460570656),(370,46),(373,10469621787),(374,131951865233435),(375,416),(376,428),(378,2147696662),(379,1085494518957547689),(380,132505379938449),(383,109417084915129649931599914),(385,28455182449),(388,53332220182560),(390,1139547610090455154),(391,224308023312483),(393,103365905481785),(397,118211795427475),(398,8671014676764995158130),(399,1135030266030686301),(403,1135043453391888462),(404,120410952876146),(405,139104932561010),(408,101716369547399),(409,1612345298024603689),(411,931043344219167655751412285492),(419,1139547610694869106),(420,13355929156955920621615),(421,1540279456911474710),(422,1540279456911376406),(423,846853145309220564801958363154),(430,517946946456313882),(431,517946396431958042),(434,1117015867252736089),(438,981868288160776225),(440,85765061345302),(441,127008023060630),(442,2973983),(443,8892398125847945208020),(444,12766128762896788373520),(448,79),(452,986372986695770134),(453,139104932438130),(454,481917599077490714),(456,139102516641906),(457,481918149437284378),(458,118211795402866),(459,442415),(460,104581233990652157318070354),(461,1053928081825996833),(462,54),(463,4243233054552609906714),(464,12987052816778052313120),(465,7748434218219788238904),(468,6789217058629136621704),(469,614088687900872197106937569428),(471,1540279456911474743),(472,1008926173768138785),(473,123155772235809),(474,16980582514),(479,1288061931168702486),(487,1288077325875019802),(488,12765709902292852490266),(504,1135030261869674529),(517,120410953392282),(518,15033172015),(549,16711999657),(550,11437499272096421175318),(554,1053941280395296874),(555,9298140877039728304144),(556,16980476061),(562,98967590600782),(567,126449072070695),(588,222109000056931),(601,563012083009732650),(605,1843233),(606,1085496717980950733),(619,1753174),(621,11437526291494759424041),(622,64473845642157266535594521106070208546),(625,1396146124410372123),(626,128102769434758),(633,549957784193497929607120731413282958934050),(655,14315123789751604543522),(659,3449143),(662,3547451),(664,1288149343349768214),(665,3514655),(668,14630174747),(669,7563885732483294199953),(673,986374640459890766),(674,103365435662481),(680,3547439),(687,3547447),(700,85768417001505),(703,91277847448039477437923375),(713,475183),(714,981883686357368922),(719,136354072559643),(721,3514711),(724,101166680875153),(725,981888633891168346),(727,199018785882147),(731,138553095847963),(740,563013732679901244),(744,3416427),(746,1117015867252219962),(757,3449203),(759,119856968712215),(760,14630371355),(763,1135026959375114318),(765,16107044911),(767,846776247560437913),(768,144),(772,3514715),(866,126454307012635),(910,123151745507355),(913,126458467762203),(919,3481959),(924,11142297321521979711530),(934,3514721),(945,14430126151),(965,1035947767102824487),(988,3449191),(1051,132506990485680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2206856 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5cc1e4876307d9 0x1cbc0dd83b100fe 0xb9418182ef02ae 0x197c1ce81650cb6) (w 0x66c18f4045821a 0xb6c10085c90a5a 0x6ac1f880450086 0x8c425d82430342)) (q (w 0x10e086865f0af2 0x92c013821d0041 0xac02180098012 0x12ec002810b0212) (w 0x57a010c039001e 0x88c017835307de 0x123441b848f05f2 0x72c01c800f0356))) (q (q (w 0x3c01c80090042 0x12ec002810b0212 0x110c04b82548013 0x88c18f82f9091e) (w 0x42007c1c902e6 0x123c24883ab06ee 0xfc4276800f05f2 0x8c40ff81fd03e2)) (q (w 0x8fc25d80050292 0x42c10c81cb04ae 0xd02008c0090212 0x1982010c31f062e) (w 0x840cf86f9021a 0xfc4276800f0022 0x8fc0ff81fd03e2 0x4240e582570462)))) (q (q (q (w 0x2410c84bb000a 0x43432f400f8216 0xc0401f40118dee 0xae0b8865a8043) (w 0xe6c010808b035a 0xb8400086090f72 0x13b4038866105e2 0xb940078011073a)) (q (w 0x43432c86470af2 0xfc408580090432 0x762017c0050976 0xe6c010808b0056) (w 0xb8400086090f72 0xe74038866105e2 0x196432385790022 0x5ea008c3f1021a))) (q (q (w 0xbc0fa8011016e 0x15e417284bb001e 0x8e2007c009000a 0x14004800f0766) (w 0xb9425d840d0976 0x7427240058c02 0xde2004c0c506b2 0xadc1c2400f88ae)) (q (w 0x9bc044853a8023 0x2b4046831b06aa 0x8f41618454803b 0x31a010c1090482) (w 0x874013802101ea 0x42411e824108aa 0x95c03183a88043 0x42402484550432))))) (q (q (q (q (w 0x302013c0210a8a 0x2442d482070166 0x1408485a908aa 0x3fa015c0210a8a) (w 0x50401080270212 0xac10c8455037e 0x1ec01085450212 0x860848021004e)) (q (w 0x8601081110c7d 0xe6c01081130c51 0x9e1c086d88043 0xae17a826502d1) (w 0x47a017c0c90711 0x34c17a403984d6 0x5ac0b381b2807f 0xbc42d180468087))) (q (q (w 0x19cc09f40458612 0x11414483090daa 0xd2c17a8031002e 0x1b4c1a682f10b46) (w 0x5e17881c30b46 0x5c36b80450de5 0x5740588540802f 0x12e38e86e6808f)) (q (w 0x57429f805901cd 0x75c226820d0426 0x7e202ac2db0abe 0xdc36f406387f6) (w 0x5c1b0868b0e06 0xde05a85c0802f 0xe8404e406984be 0xb8c36186c90d5e)))) (q (q (q (w 0x1ae36082f10e9a 0x264055804109ad 0x77407b85548083 0x38a037c1e900de) (w 0x65c00e81e7067a 0xbe200ec11506aa 0x454024806701f2 0x8bc043804e8093)) (q (w 0xca426b40678516 0xbe01782f480e3 0x1d61b8811d05bd 0x1e604c80ab00e1) (w 0x962015c38f0055 0x1b8203dc3e107be 0xe2043c3b50056 0x37c008403984d2))) (q (q (w 0x1a04259868e8023 0xf12044c12b025e 0x14c4172408b8246 0x2ac046c2f10a66) (w 0x4a4023408f89ae 0x1d4172404782ce 0x2460c4808b00eb 0x8b4195838b02dd)) (q (w 0xe0435d409383ee 0x16a41f7807c812b 0x88414280c309da 0x17bc2ca8053001e) (w 0xd6418082ab0dce 0xa5c225835501d6 0x2641b982f10c12 0x1b841c78180801f)))))) (q (q (q (q (q (w 0x3c18086d10da6 0x264020802706aa 0x2541788609011a 0x3e04780910126) (w 0xb941a480f70931 0x1b8412285050886 0x1b64009802b0ca6 0x1b5436986730be2)) (q (w 0x2441f183810da2 0xbbc2e880a10082 0x1ac35d4041811a 0x234020866d0d7e) (w 0x1b42020c00f0122 0xf437381ef008a 0x1b0402286ba80a7 0x135c05580530baa))) (q (q (w 0xe74048800f0082 0x45c00e8008801f 0x88427786530462 0x17c431b801306ba) (w 0x1b4436a86d30ce6 0x2ac04d84d70702 0x3c048808d0132 0x5402a4009812a)) (q (w 0x167c2f880d10cee 0xbd401e8531041a 0xb8429382f10a66 0xe7c00c401d83ae) (w 0x8ec09d821109e6 0x1b5436980130056 0x15c429f83810dbe 0xcc07d80e70162)))) (q (q (q (w 0xd7c1ae812b032a 0x17ac29383e301b2 0x29c05081d705c2 0x641c086d08033) (w 0xf8c00e80ab09ae 0x3e004800f0122 0xfc070813302a9 0xb8c02e805900d6)) (q (w 0x1b0435f86bb0742 0x3c361866d0d92 0x24414085b50012 0x61401b4009873a) (w 0x4dc078849d04fa 0x19cc36a86e1064e 0x3e17085eb03ae 0xe7c0c180f709e5))) (q (q (w 0x149c26d85eb06be 0x78a00cc1d705c2 0x91408b8503048e 0x6406482eb0816) (w 0x135c31b82e5001e 0x2ac05080a70136 0x1b5436f800907c6 0x661c086730d76)) (q (w 0x9142a2824708c9 0x6440ae800f05be 0x39c08b851f0a7e 0x8440a3801501c2) (w 0x32406882eb0426 0xbd4148820d0062 0x75c17085270032 0x1b7c36a86bb0ce6))))) (q (q (q (q (w 0x1e4007c3e30702 0xd8401740198012 0x7416384d6803b 0x1b7c36982f50192) (w 0x24400780190702 0x9fc1aa400f8012 0x83200cc22109da 0x75c22680d1008e)) (q (w 0x135c00c86368067 0x75c04c80ab0136 0x4e423240198d76 0x8a4118825702b2) (w 0xb7c0d885a90236 0xbac10780150066 0xbd4226820d0062 0xe0435d81d70032))) (q (q (w 0xb6c29385eb0a5a 0x5600783e305c2 0x61c083837505fd 0x64c01380c90076) (w 0x76c1e481df0706 0x5cc03f83b50072 0x1192018c6bb05ca 0xa5c0fd82210b52)) (q (w 0xbc1b8808305be 0xe0403c803109ae 0x244007801505ca 0xc3a004c39d0012) (w 0x61c2d78293016a 0x8a007c2ef0ba2 0x2200ac41105ee 0x40408740318976)))) (q (q (q (w 0x1426b839d0156 0xdb2019c2e50012 0x12c2ca85ab0bfe 0x95a01bc10901b2) (w 0x19400d80f30662 0x8437a401b804a 0x1b5400086e08043 0x842fd805f0112)) (q (w 0x8ec0c88464804b 0x38431b85710a8a 0x7440ea810d0222 0x16c02b86730462) (w 0x17c1c9838d081a 0x13c411c81010c02 0x841728033004a 0x312012c009073a))) (q (q (w 0x73c10781d9010a 0xa40a7820d0416 0xaec15a826f00da 0x4404f402983be) (w 0x194c31b802904c6 0x103416f810d0222 0xb94055810900be 0x135c170852703be)) (q (w 0xa7c00f4011800a 0x9c41b282ad02ea 0x7641808287075e 0x83410581cf041e) (w 0x35c137806d029e 0x168c2938011068e 0x2ac08482f105c2 0x77c00284d7073a))))))) (q (q (q (q (q (q (w 0xcc012800900ce 0x27c005804e8023 0xf440b482a30602 0x18240ef86e10bee) (w 0x18a005c6d105e2 0x1c1b08023095e 0x9141c886df0a8a 0x194c31b800b068e)) (q (w 0x103416f810d0222 0xa042fc810100be 0xb94004800509ae 0x44019802503be) (w 0xe1400d8542800f 0x3c32986370546 0x75408681110396 0x103416f805b00ae))) (q (q (w 0xf8c080838d00be 0x1c01982e50212 0x46004839d0042 0x1b7c1d783010745) (w 0xaa41078221006a 0x3c05a82570c6e 0x1b5436881110396 0x8c409681cf03aa)) (q (w 0x103416f805b00ae 0x4041c9838d00be 0x8417885a30022 0x135c1ce810907c6) (w 0x1c0198009000a 0x77c00a401185ca 0x19c25e826e802b 0x117c077401b83be)))) (q (q (q (w 0x4240668037001a 0x17c005840c803f 0xc74209814b003e 0x77c02680150036) (w 0x2400282e50022 0xb942c980070066 0x17c23740078062 0x75c1cf800989c6)) (q (w 0x9c1708527072e 0x4382400b800e 0x1ec37f40118dfa 0x6dc10682250232) (w 0x442bf81570372 0x85a00ac0d50112 0x8cc2b1801b86c6 0x3dc1c4801d0086))) (q (q (w 0x1a1437b802d0e1e 0x180c0138187002a 0x154417085270502 0x32405582db0a5a) (w 0x14cc02d83cf01a2 0xe1200ac2e505e2 0x46200fc459026a 0xbb4010c1b9036e)) (q (w 0x19642bf8157041a 0x16c00a801f0cb6 0xf3c1df80c901aa 0x9c0c3839d0156) (w 0xb94005807f09ae 0xb8429382f10a66 0xbbc2e882db0aa2 0x1c0200ac007057a))))) (q (q (q (q (w 0xc4c10540238022 0x962bf8157036a 0xe4c09682310046 0xb842938101071a) (w 0xe7408482db0aa2 0xd3c03982b08047 0x16642c78587001e 0xc05480e7004a)) (q (w 0x15c09681d50462 0x17c1c6839300b6 0x4241ce80ab0202 0x168c2938551002a) (w 0x135c17882e105b6 0x1c15e836f00fe 0xe172800b004e 0xf41c6806f0725))) (q (q (w 0x9c29c86b50cd2 0x3e00182e50016 0x16dc33b86e90001 0xfa2000c0d90596) (w 0x4401083dd07b6 0xa9c09682e10f72 0xac3764011830e 0x15c00886f70e1e)) (q (w 0xe3426b80a7040a 0x14cc00083cf05ea 0x16c010400185e2 0x15fc0ab86e909c6) (w 0x1c8c06c80d50596 0xb6c2a882e10a4e 0xf740b681188023 0x8ec0748399066e)))) (q (q (q (w 0x15d42fa83010332 0x3dc18681d9054e 0x744102820300ae 0x284053812d039e) (w 0x4417a838d0726 0x17e4304800109e2 0xaf4007828105e2 0x2c0138187000e)) (q (w 0x8ea000c00305ca 0x53408683490892 0x16fc2ba86f30e02 0x174427880f7004a) (w 0x75411885270aa2 0xbbc011812d03a2 0xe341c982e105b6 0x135c1ce81010156))) (q (q (w 0x2c0008109000a 0x6013800705ca 0xe375802b0e09 0x2e02f846f0419) (w 0xb8429381d70011 0x3e003800985ca 0x136c23281390dbd 0x7ac12b851f037e)) (q (w 0xabc0908545041e 0x15c118818301f6 0x1b5423786370c46 0x1441ae835f0ce6) (w 0x2c04d800f00be 0x1c170852705ca 0x137436f400f83ae 0x8439c40118daa)))))) (q (q (q (q (q (w 0x1b5436d8015844e 0x17c02d800b0dae 0xb8429380d500f2 0x1c2010c2db0aa2) (w 0x8417a83cf0132 0x52010c2f10a66 0x1ba4082820d00b6 0x35439182cb0f16)) (q (w 0x1544170852701b2 0x1b4200ac00705b6 0x4bc0344023810e 0xfa41fe86de8053) (w 0x1b5c36d846f0046 0x8e02f82e10f72 0xb61ac8157051d 0x15c26b80290045))) (q (q (w 0xbd41e780a1014e 0x109c0078021002a 0xbc429982e50002 0xe74172840d000e) (w 0xccc1fe8216801f 0x3dc014856307d2 0x83410580a503a2 0x17ec36b867308de)) (q (w 0x17c17087b90a4e 0xb94055805700b6 0x4213811102ee 0xe7400284d7000e) (w 0x1c12000c17d001e 0x1bf43628137003e 0x138c094878b02ae 0xe7c0eb80c901b2)))) (q (q (q (w 0x17441708527030e 0x6a007c00705de 0x135c017801d0ac2 0x744105812502d6) (w 0x11bc339857f00fe 0x149c36b85f10016 0x17c16d855105c2 0x1c007810500b6)) (q (w 0x4c015823a8017 0x1bac15983ea8027 0x6f409e816d0026 0x1fc2a985710332) (w 0x135c02b80fb054e 0x4b40e882050132 0xe341c982f5079e 0x3c30080610016))) (q (q (w 0xbc417085330f72 0x61c00382bd08ea 0x4013839d05ca 0xb842f580188017) (w 0x42007c2e500be 0x3ec0d882af03d6 0x149c09581850306 0x75c170835f06ba)) (q (w 0x2400782e500be 0x1c00482f5000e 0x1ee401680028013 0xe54040400385c2) (w 0xc22d82df0396 0x109c02b80290652 0x135c05380a10132 0x41417280070156))))) (q (q (q (w 0x17c16385f08007 0x124232400f8192 0x46c0f9800d00ee 0xb7c1b880170106) (w 0x135c02f80070712 0x3c064805f0be2 0x2400182e501b2 0xc17a80010016)) (q (w 0xe7400580010012 0x260bb800382fa 0x17c11880250dad 0x149c2a881010726) (w 0x9c17282e105b6 0x135c05580070212 0x2e001839d000a 0x54a006c1010005))) (q (q (w 0x83c19982570462 0x72c052820b0052 0xb7c36b86d508de 0x15c17087b90a4e) (w 0x2ac084805f00b6 0x341ce800509ae 0x24005842705ca 0x164c0018001000e)) (q (w 0x624045800185ca 0x1d400040038002 0x84bb0006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h55 h59 h61 h95 h96 h97 h103 h108 h110 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2206856 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1334 82),Z2654,Z3868⟩,⟨(R u65 Z443 65),Z1780,(R Z2884 u55 55),Z4007⟩,⟨(R u15 (R u7 Z726 7) 15),Z2064,(R (R Z3225 u125 125) u128 128),Z4154⟩,⟨Z1023,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3637,Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1439 96),(R Z2696 u114 114),(R Z3902 u93 93)⟩,⟨(R u15 Z524 15),(R Z1850 u108 108),(R (R Z2938 u59 59) u61 61),(R Z4026 u87 87)⟩,⟨(R u96 Z820 96),Z2102,Z3325,(R u96 Z820 96)⟩,⟨(R u82 Z1107 82),(R u63 Z2385 63),Z3721,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1540 96),(R (R Z2752 u119 119) u125 125),Z3936⟩,⟨(R Z614 u108 108),Z1905,Z2992,(R Z4056 u93 93)⟩,⟨(R u82 Z901 82),(R (R Z2166 u108 108) u110 110),Z3505,(R u82 Z901 82)⟩,⟨(R u96 Z1223 96),Z2460,Z3774,(R u96 Z1223 96)⟩⟩,⟨⟨Z353,(R u34 Z1719 34),Z2787,Z3959⟩,⟨(R (R Z665 u79 79) u93 93),Z2011,(R Z3093 u59 59),(R Z4113 u103 103)⟩,⟨(R (R Z964 u87 87) u91 91),Z2229,Z3581,(R (R Z964 u87 87) u91 91)⟩,⟨(R (R Z1282 u91 91) u93 93),(R u34 (R u18 Z2561 18) 34),Z3827,(R (R Z1282 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1364 u31 31) u59 59),Z2670,Z3880⟩,⟨(R u65 Z450 65),(R (R Z1795 u97 97) u103 103),Z2904,Z4012⟩,⟨Z777,Z2076,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4160⟩,⟨Z1043,(R (R Z2328 u111 111) u125 125),Z3649,Z1043⟩⟩,⟨⟨Z185,(R (R Z1469 u31 31) u61 61),Z2706,Z3913⟩,⟨(R u15 Z530 15),Z1860,(R (R Z2960 u123 123) u125 125),(R Z4031 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2114 u97 97),Z3335,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R u63 Z2394 63),Z3737,(R u82 Z1115 82)⟩⟩,⟨⟨Z287,Z1546,Z2757,Z3942⟩,⟨Z618,(R u34 Z1916 34),Z2998,(R Z4063 u93 93)⟩,⟨(R u82 Z907 82),(R Z2191 u59 59),Z3525,(R u82 Z907 82)⟩,⟨Z1227,Z2488,Z3791,Z1227⟩⟩,⟨⟨(R Z404 u71 71),(R u98 Z1735 98),Z2794,(R Z3983 u91 91)⟩,⟨Z671,Z2019,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4125⟩,⟨(R u18 Z974 18),Z2236,Z3593,(R u18 Z974 18)⟩,⟨(R u18 Z1293 18),(R (R Z2616 u55 55) u59 59),Z3835,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1398,Z2679,Z3884⟩,⟨Z497,(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),Z4016⟩,⟨(R u15 Z784 15),Z2086,(R u63 Z3269 63),Z4167⟩,⟨Z1076,Z2333,Z3680,Z1076⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1500,(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨(R (R Z559 u79 79) u91 91),Z1874,Z2966,(R (R Z4038 u91 91) u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2122 34),Z3462,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u7 Z1141 7),(R u63 (R u15 Z2402 15) 63),Z3749,(R u7 Z1141 7)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u96 (R u95 Z1637 95) 96),Z2767,Z3947⟩,⟨(R u15 Z630 15),(R u98 Z1938 98),Z3007,(R Z4104 u103 103)⟩,⟨Z922,Z2211,Z3543,Z922⟩,⟨Z1236,Z2513,Z3803,Z1236⟩⟩,⟨⟨(R u1 Z421 1),Z1746,(R Z2804 u114 114),Z3991⟩,⟨Z703,Z2052,Z3177,Z4132⟩,⟨(R u82 Z997 82),Z2281,Z3598,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R (R Z2641 u119 119) u123 123),Z3842,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1432 96),Z2690,Z3896⟩,⟨Z512,(R u98 Z1826 98),Z2922,(R (R Z4022 u87 87) u103 103)⟩,⟨Z816,Z2093,Z3318,Z816⟩,⟨(R u18 Z1087 18),Z2343,Z3703,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1521 u32 32),(R (R Z2747 u119 119) u125 125),Z3929⟩,⟨Z594,Z1888,Z2972,(R Z4046 u91 91)⟩,⟨(R u18 Z890 18),(R u34 Z2134 34),Z3489,(R u18 Z890 18)⟩,⟨Z1189,Z2453,Z3762,Z1189⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),(R u34 (R u1 Z1663 1) 34),Z2779,Z3953⟩,⟨(R u15 Z634 15),Z1959,Z3071,(R Z4109 u103 103)⟩,⟨Z937,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3575,Z937⟩,⟨Z1251,(R (R Z2539 u97 97) u114 114),Z3813,Z1251⟩⟩,⟨⟨(R u65 Z434 65),Z1764,Z2871,Z3998⟩,⟨(R Z719 u110 110),Z2056,(R Z3200 u61 61),Z4139⟩,⟨(R u82 Z1009 82),(R Z2299 u61 61),Z3620,(R u82 Z1009 82)⟩,⟨(R u82 Z1328 82),(R (R Z2646 u119 119) u123 123),Z3858,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1344,Z2655,Z3873⟩,⟨(R u65 Z446 65),Z1781,Z2897,Z4008⟩,⟨(R u15 (R u7 Z729 7) 15),Z2065,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4156⟩,⟨Z1025,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3639,Z1025⟩⟩,⟨⟨(R u65 Z130 65),Z1440,(R Z2697 u114 114),(R Z3906 u103 103)⟩,⟨(R u15 Z525 15),Z1852,Z2946,(R Z4028 u87 87)⟩,⟨(R u96 Z822 96),Z2103,Z3327,(R u96 Z822 96)⟩,⟨(R u82 Z1108 82),(R u63 Z2388 63),Z3722,(R u82 Z1108 82)⟩⟩,⟨⟨Z275,(R u96 Z1541 96),Z2753,Z3938⟩,⟨(R Z615 u108 108),(R u34 Z1906 34),Z2994,(R Z4057 u93 93)⟩,⟨(R u82 Z902 82),Z2170,Z3519,(R u82 Z902 82)⟩,⟨Z1224,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3784,Z1224⟩⟩,⟨⟨Z391,(R u34 Z1720 34),Z2788,Z3960⟩,⟨(R (R Z667 u79 79) u93 93),Z2013,(R Z3094 u59 59),Z4115⟩,⟨(R (R Z969 u87 87) u91 91),Z2230,Z3586,(R (R Z969 u87 87) u91 91)⟩,⟨(R (R Z1283 u91 91) u93 93),Z2594,Z3829,(R (R Z1283 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1366 u31 31) u59 59),Z2671,Z3881⟩,⟨(R u65 Z452 65),Z1799,(R (R Z2906 u119 119) u128 128),Z4013⟩,⟨(R u15 Z778 15),Z2077,(R u63 Z3265 63),Z4161⟩,⟨Z1044,Z2330,Z3651,Z1044⟩⟩,⟨⟨Z187,(R (R Z1470 u31 31) u61 61),Z2707,Z3914⟩,⟨(R u15 Z531 15),Z1866,(R (R Z2961 u123 123) u125 125),(R Z4032 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2115 u97 97),Z3337,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),(R u63 Z2396 63),Z3739,(R u82 Z1120 82)⟩⟩,⟨⟨Z288,(R Z1551 u93 93),Z2761,(R Z3943 u87 87)⟩,⟨(R u15 Z621 15),(R u34 Z1922 34),Z3001,(R Z4064 u93 93)⟩,⟨(R u82 Z910 82),(R Z2193 u59 59),Z3538,(R u82 Z910 82)⟩,⟨(R u96 Z1228 96),Z2499,Z3794,(R u96 Z1228 96)⟩⟩,⟨⟨Z405,(R u98 Z1736 98),Z2795,(R Z3984 u91 91)⟩,⟨Z674,Z2020,(R (R Z3119 u123 123) u128 128),Z4127⟩,⟨(R u18 Z981 18),Z2240,Z3594,(R u18 Z981 18)⟩,⟨(R u18 Z1299 18),(R (R Z2619 u55 55) u59 59),Z3837,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1403,Z2680,Z3885⟩,⟨Z498,(R u34 Z1810 34),(R Z2911 u128 128),(R (R Z4017 u87 87) u91 91)⟩,⟨(R u15 Z786 15),Z2088,(R u63 Z3270 63),(R u15 Z786 15)⟩,⟨(R u18 Z1077 18),Z2339,Z3684,(R u18 Z1077 18)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1507,(R (R Z2724 u55 55) u61 61),(R Z3922 u87 87)⟩,⟨(R (R Z564 u79 79) u91 91),Z1877,Z2968,(R Z4039 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2125 34),Z3465,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2435,Z3756,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R u96 (R u95 Z1638 95) 96),Z2768,(R Z3949 u103 103)⟩,⟨(R u15 Z631 15),(R u98 Z1943 98),(R Z3015 u114 114),(R Z4105 u103 103)⟩,⟨Z926,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3545,Z926⟩,⟨Z1242,Z2525,Z3806,Z1242⟩⟩,⟨⟨(R u1 Z423 1),Z1751,(R Z2805 u114 114),(R Z3993 u103 103)⟩,⟨Z705,Z2053,Z3194,Z4135⟩,⟨(R u82 Z998 82),Z2283,Z3601,(R u82 Z998 82)⟩,⟨(R u82 Z1322 82),(R (R Z2642 u119 119) u123 123),Z3847,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1433 96),Z2691,Z3899⟩,⟨(R u15 Z518 15),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),(R Z4023 u87 87)⟩,⟨(R u96 Z817 96),Z2094,Z3319,(R u96 Z817 96)⟩,⟨(R u18 Z1089 18),Z2344,Z3706,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1526 u32 32),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨Z599,Z1898,Z2977,(R (R Z4053 u93 93) u103 103)⟩,⟨(R u18 Z891 18),(R u98 Z2151 98),Z3495,(R u18 Z891 18)⟩,⟨Z1198,Z2456,Z3763,Z1198⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u34 (R u1 Z1666 1) 34),Z2781,Z3955⟩,⟨Z637,(R u7 Z1962 7),Z3085,(R Z4110 u103 103)⟩,⟨Z938,(R (R Z2222 u111 111) u123 123),Z3577,Z938⟩,⟨Z1254,(R u34 (R u18 Z2551 18) 34),Z3816,Z1254⟩⟩,⟨⟨(R u65 Z437 65),Z1765,(R Z2880 u55 55),Z4000⟩,⟨(R Z720 u110 110),Z2057,(R Z3201 u61 61),Z4140⟩,⟨(R u82 Z1011 82),(R Z2300 u61 61),Z3632,(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),Z2647,Z3860,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1355,Z2664,Z3874⟩,⟨(R u65 Z447 65),Z1792,Z2898,Z4009⟩,⟨(R u15 (R u7 Z735 7) 15),Z2067,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4157⟩,⟨Z1037,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3641,Z1037⟩⟩,⟨⟨Z172,Z1453,(R Z2699 u114 114),Z3908⟩,⟨Z528,Z1854,Z2947,(R Z4029 u87 87)⟩,⟨(R u96 Z823 96),Z2106,Z3328,(R u96 Z823 96)⟩,⟨(R u82 Z1109 82),(R u63 Z2390 63),Z3733,(R u82 Z1109 82)⟩⟩,⟨⟨Z276,(R u96 Z1542 96),Z2755,Z3939⟩,⟨(R Z616 u108 108),(R u34 Z1910 34),Z2995,(R Z4059 u93 93)⟩,⟨(R u82 Z903 82),Z2172,Z3521,(R u82 Z903 82)⟩,⟨(R u96 Z1225 96),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3787,(R u96 Z1225 96)⟩⟩,⟨⟨(R Z400 u71 71),(R u34 Z1723 34),Z2789,(R Z3981 u87 87)⟩,⟨(R (R Z668 u79 79) u93 93),Z2014,(R Z3096 u59 59),Z4122⟩,⟨(R u18 Z971 18),Z2233,Z3589,(R u18 Z971 18)⟩,⟨Z1288,Z2597,Z3830,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1367 u31 31) u59 59),Z2673,Z3882⟩,⟨Z486,(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),Z4014⟩,⟨(R u15 Z781 15),Z2080,(R u63 Z3266 63),Z4163⟩,⟨Z1059,Z2331,Z3661,Z1059⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1471 u31 31) u61 61),Z2719,Z3916⟩,⟨Z542,Z1867,(R (R Z2964 u123 123) u125 125),(R Z4033 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2117,Z3339,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),(R u63 (R u15 Z2398 15) 63),Z3741,(R u82 Z1121 82)⟩⟩,⟨⟨Z293,(R u96 (R u95 Z1633 95) 96),Z2762,(R Z3944 u91 91)⟩,⟨(R u15 Z622 15),(R u98 Z1932 98),Z3003,(R Z4079 u103 103)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2195 u59 59),Z3539,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R Z1231 u87 87),Z2511,Z3799,(R Z1231 u87 87)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1739 98),Z2799,(R Z3985 u93 93)⟩,⟨Z687,Z2028,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4129⟩,⟨(R u18 Z983 18),Z2242,Z3595,(R u18 Z983 18)⟩,⟨(R u18 Z1303 18),(R (R Z2620 u55 55) u59 59),Z3840,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1404,Z2681,Z3886⟩,⟨(R Z509 u66 66),(R u34 Z1811 34),Z2912,(R (R Z4018 u87 87) u93 93)⟩,⟨Z814,Z2089,(R u63 Z3272 63),Z814⟩,⟨(R u18 Z1081 18),Z2341,Z3686,(R u18 Z1081 18)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1509,(R (R Z2726 u55 55) u61 61),(R Z3923 u91 91)⟩,⟨Z571,Z1886,Z2969,(R Z4040 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2128 34),Z3467,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,Z2446,Z3758,Z1182⟩⟩,⟨⟨(R u7 Z310 7),(R u96 (R u95 Z1640 95) 96),Z2776,Z3951⟩,⟨(R u15 Z632 15),(R u98 Z1944 98),(R Z3016 u114 114),(R Z4106 u103 103)⟩,⟨Z934,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3560,Z934⟩,⟨Z1247,(R (R Z2537 u97 97) u114 114),Z3808,Z1247⟩⟩,⟨⟨(R u1 Z424 1),Z1752,Z2859,(R Z3994 u103 103)⟩,⟨Z714,Z2054,(R Z3198 u61 61),Z4136⟩,⟨(R u82 Z1000 82),Z2285,Z3603,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R Z2644 u123 123),Z3848,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1437 96),Z2692,(R Z3900 u87 87)⟩,⟨(R u15 Z519 15),(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),(R Z4024 u87 87)⟩,⟨Z818,Z2096,Z3321,Z818⟩,⟨(R u18 Z1094 18),Z2345,Z3716,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1538 96),(R Z2749 u119 119),Z3931⟩,⟨Z605,(R (R Z1900 u97 97) u103 103),Z2978,(R Z4054 u93 93)⟩,⟨(R u18 Z893 18),(R u98 Z2152 98),Z3496,(R u18 Z893 18)⟩,⟨(R Z1208 u32 32),Z2458,Z3765,(R Z1208 u32 32)⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R u34 (R u1 Z1668 1) 34),Z2782,Z3956⟩,⟨Z651,(R u7 Z1965 7),Z3087,(R Z4111 u103 103)⟩,⟨Z940,Z2224,Z3578,Z940⟩,⟨Z1259,(R u34 (R u18 Z2557 18) 34),Z3823,Z1259⟩⟩,⟨⟨(R u65 Z440 65),Z1769,(R Z2881 u55 55),Z4003⟩,⟨(R Z721 u110 110),(R Z2059 u103 103),Z3221,Z4141⟩,⟨(R u82 Z1012 82),(R Z2302 u61 61),Z3633,(R u82 Z1012 82)⟩,⟨(R u82 Z1331 82),Z2652,Z3861,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u31 31) u59 59),Z2665,Z3875⟩,⟨(R u65 Z449 65),(R (R Z1794 u97 97) u103 103),Z2901,Z4010⟩,⟨(R (R u15 Z747 15) u31 31),Z2070,(R u63 Z3235 63),Z4158⟩,⟨Z1038,(R (R Z2327 u110 110) u125 125),Z3644,Z1038⟩⟩,⟨⟨Z184,Z1464,Z2700,Z3909⟩,⟨(R u15 Z529 15),Z1855,(R (R Z2959 u123 123) u125 125),(R Z4030 u87 87)⟩,⟨Z830,(R Z2112 u97 97),Z3333,Z830⟩,⟨(R u82 Z1113 82),(R u63 (R u15 Z2392 15) 63),Z3735,(R u82 Z1113 82)⟩⟩,⟨⟨Z281,Z1545,Z2756,Z3941⟩,⟨(R Z617 u108 108),(R u34 Z1911 34),Z2997,(R Z4061 u93 93)⟩,⟨(R u82 Z906 82),Z2179,Z3524,(R u82 Z906 82)⟩,⟨(R u96 Z1226 96),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3789,(R u96 Z1226 96)⟩⟩,⟨⟨(R Z403 u71 71),(R u34 (R Z1729 u2 2) 34),Z2793,(R Z3982 u87 87)⟩,⟨(R (R Z670 u79 79) u93 93),Z2016,Z3112,Z4124⟩,⟨(R u18 Z972 18),Z2235,Z3591,(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),(R (R Z2615 u55 55) u59 59),Z3833,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1394,Z2678,Z3883⟩,⟨Z489,(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128),Z4015⟩,⟨(R u15 Z782 15),Z2083,(R u63 Z3267 63),Z4164⟩,⟨(R (R Z1070 u87 87) u93 93),Z2332,Z3665,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨Z194,(R (R Z1473 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨Z547,Z1868,Z2965,(R (R Z4034 u91 91) u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),Z3341,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,(R u63 (R u15 Z2401 15) 63),Z3745,Z1126⟩⟩,⟨⟨(R Z296 u66 66),(R u96 (R u95 Z1635 95) 96),Z2763,(R Z3945 u93 93)⟩,⟨Z628,(R u98 Z1937 98),Z3004,(R Z4103 u103 103)⟩,⟨Z917,(R Z2196 u59 59),Z3540,Z917⟩,⟨Z1235,Z2512,Z3800,Z1235⟩⟩,⟨⟨(R u1 Z420 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2802 u114 114),(R Z3986 u93 93)⟩,⟨Z698,Z2051,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4131⟩,⟨(R u18 Z985 18),Z2276,Z3596,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),Z2623,Z3841,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1420 u32 32),Z2682,Z3895⟩,⟨(R Z510 u66 66),(R u34 Z1813 34),Z2920,(R Z4020 u87 87)⟩,⟨(R u96 Z815 96),Z2091,Z3317,(R u96 Z815 96)⟩,⟨(R u18 Z1083 18),Z2342,Z3697,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1510,Z2732,(R Z3928 u103 103)⟩,⟨Z593,Z1887,Z2971,(R Z4041 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2131 34),Z3488,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1186,Z2448,Z3759,Z1186⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R (R u96 Z1658 96) u128 128),Z2778,Z3952⟩,⟨(R u15 Z633 15),(R Z1955 u110 110),(R Z3017 u114 114),(R Z4108 u103 103)⟩,⟨Z935,(R (R Z2220 u108 108) u123 123),Z3574,Z935⟩,⟨Z1248,(R (R Z2538 u97 97) u114 114),Z3809,Z1248⟩⟩,⟨⟨(R u1 Z426 1),Z1763,Z2870,Z3997⟩,⟨Z718,Z2055,(R Z3199 u61 61),Z4137⟩,⟨(R u82 Z1007 82),(R Z2297 u61 61),Z3613,(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),(R (R Z2645 u119 119) u123 123),Z3854,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1438 96),Z2693,(R Z3901 u91 91)⟩,⟨Z522,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),(R Z4025 u87 87)⟩,⟨(R u96 Z819 96),Z2100,Z3323,(R u96 Z819 96)⟩,⟨(R u82 Z1103 82),Z2354,Z3719,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1539 96),(R (R Z2750 u119 119) u125 125),Z3935⟩,⟨Z612,(R (R Z1901 u97 97) u103 103),Z2990,(R Z4055 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2163 98),Z3500,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1222 96),Z2459,Z3773,(R u96 Z1222 96)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R u34 (R u1 Z1669 1) 34),Z2783,Z3957⟩,⟨Z653,(R Z1979 u55 55),(R Z3092 u59 59),(R Z4112 u103 103)⟩,⟨Z953,Z2228,Z3579,Z953⟩,⟨Z1271,(R u34 (R u18 Z2560 18) 34),Z3826,Z1271⟩⟩,⟨⟨(R u65 Z441 65),Z1770,(R Z2883 u55 55),Z4006⟩,⟨(R Z723 u110 110),(R Z2060 u103 103),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4151⟩,⟨Z1021,Z2320,Z3635,Z1021⟩,⟨(R u82 Z1332 82),Z2653,Z3866,(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

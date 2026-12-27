import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12214255651) (lf 155655) (lf 155655)) (lf 6912548903) (lf 1053962173263995018) (lf 64329148424243)) (node (node (lf 43432789794827) (lf 14362124374) (lf 43432789794827) (lf 43432789794827)) (lf 166029477363750) (lf 133604958691475) (lf 3211543)) (node (lf 30238650327059) (lf 12282290327) (lf 1558297154224209946) (lf 3277139)) (node (lf 120407194820755) (lf 1745101) (lf 66527500754985) (lf 3473791))) (node (node (node (lf 9597689991) (lf 15704809578) (lf 9597689991) (lf 9597689991)) (lf 7046766631) (lf 1695823) (lf 66528305913909)) (node (node (lf 927828394321764486) (lf 15704342629) (lf 927828394321764486) (lf 927828394321764486)) (lf 132503030800529) (lf 1777877) (lf 3309861)) (node (lf 118209782161559) (lf 33539064422427) (lf 778327) (lf 3490145)) (node (lf 10537361557) (lf 127007083520135) (lf 9150666052578913616040) (lf 131951059927056))) (node (node (node (lf 110511187435657) (lf 131953610063926) (lf 110511187435657) (lf 110511187435657)) (lf 7181017131) (lf 5436465229) (lf 206716307144792)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 92487031319405306755432466) (lf 118761685926086) (lf 3473719)) (node (lf 101715631349911) (lf 4094124061) (lf 106994141352965631956762658) (lf 3506539)) (node (lf 10671579279) (lf 14564270279) (lf 129207784521898) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 14630469699) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 1080978823360118984) (lf 3187075)) (node (lf 86321931657363) (lf 12148170901) (lf 5973286937) (lf 3178821)) (node (lf 32437673615379) (lf 12483739806) (lf 57731273252903) (lf 3539315)) (node (lf 1400995) (lf 58829979607051) (lf 62129454063665) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 6912532487) (lf 7315529805) (lf 1666395090623021106)) (node (node (lf 5301723143) (lf 131955757547606) (lf 5301723143) (lf 5301723143)) (lf 1450033) (lf 133605361344659) (lf 3244315)) (node (lf 47830836371463) (lf 101717107875993) (lf 14698504347) (lf 3424599)) (node (lf 120409073868947) (lf 1630279) (lf 136905372803303) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 16241680498) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 12322848423588720623630) (lf 136905641320661)) (node (node (lf 79724190736521) (lf 16241279077) (lf 79724190736521) (lf 79724190736521)) (lf 131953274978448) (lf 1745045) (lf 3359023)) (node (lf 100615985488007) (lf 1414163272302936090) (lf 6376087631) (lf 3309923)) (node (lf 10537312397) (lf 127008023044231) (lf 1630362445917470762) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 113262180548666) (lf 1138699) (lf 1138699)) (lf 7181000715) (lf 7583965261) (lf 136905574121688)) (node (lf 12013707411) (lf 133602945163411) (lf 118761685827734) (lf 3391803)) (node (lf 7969822186296669536392) (lf 4094009373) (lf 1089997568963535010) (lf 3309933)) (node (lf 88521357631633) (lf 15638077641) (lf 13429734148748914294828) (lf 10940022812))) (node (node (node (lf 9887797121270329483274) (lf 16241279043) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12684992683) (lf 63227623530515) (lf 3285391)) (node (lf 117108525703317) (lf 16443187381) (lf 119311441764505) (lf 3342661)) (node (lf 50031738740763) (lf 2621488) (lf 1612345298024710182) (lf 3252619)) (node (lf 1384611) (lf 120410416455883) (lf 1657386792259289136) (lf 102265185058846)))) (node (node (node (node (lf 89070240874630) (lf 14362632278) (lf 89070240874630) (lf 89070240874630)) (lf 127005875314855) (lf 15906480331) (lf 133605898215603)) (node (node (lf 87420906365063) (lf 15369715802) (lf 87420906365063) (lf 87420906365063)) (lf 7583703081) (lf 1744981) (lf 3408159)) (node (lf 87421443301523) (lf 136901614182553) (lf 14698586269) (lf 3359067)) (node (lf 8043618172539944263826) (lf 56630151012359) (lf 136904835915945) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 114912858300559) (lf 16712114389)) (node (node (lf 7674638247921714299016) (lf 128658296356966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878454323) (lf 48934106488855) (lf 3506479)) (node (lf 6715326495144419672198) (lf 103916399648939) (lf 6375989279) (lf 3457383)) (node (lf 17044242358287) (lf 1035945575865442438) (lf 130307900334283) (lf 113259898847256))) (node (node (node (lf 2885902347) (lf 15369453626) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 7583965201) (lf 136904768684216)) (node (lf 14161207443) (lf 8929061900174174208146) (lf 5973401673) (lf 3350935)) (node (lf 17044376608787) (lf 12685107373) (lf 893029) (lf 3441009)) (node (lf 88521290514576) (lf 15638012041) (lf 15906726093) (lf 113260167282716))) (node (node (node (lf 112711552966797) (lf 13825253454) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 102157552558725185994768402) (lf 3449251)) (node (lf 1237015) (lf 170427993604118) (lf 136903762026649) (lf 3244363)) (node (lf 87421711769747) (lf 811075) (lf 127558852821190) (lf 3506553)) (node (lf 1482921) (lf 120410282221707) (lf 132506990739664) (lf 119857371365406)))) (node (node (node (node (lf 2617368583) (lf 1876131) (lf 2617368583) (lf 2617368583)) (lf 1035927981128999074) (lf 14027432077) (lf 133605831098546)) (node (node (lf 113810124955783) (lf 133055537627226) (lf 113810124955783) (lf 113810124955783)) (lf 7583703085) (lf 14564368595) (lf 3522847)) (node (lf 100615985504407) (lf 1116994424628641944) (lf 1745053) (lf 3318163)) (node (lf 1279055281468424204) (lf 127007486189767) (lf 136904835670185) (lf 117657408552976))) (node (node (node (lf 110510650499207) (lf 12214640694) (lf 110510650499207) (lf 110510650499207)) (lf 15637749897) (lf 114363102478478) (lf 2039929)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 12617996332616565440534) (lf 3309875)) (node (lf 1253401) (lf 846779546229620890) (lf 23623041104) (lf 3342697)) (node (lf 1288081172555022350) (lf 5973352521) (lf 129758144512202) (lf 15369175064))) (node (node (node (lf 13624254603) (lf 133053390143546) (lf 13624254603) (lf 13624254603)) (lf 1053936882281627786) (lf 114912858284177) (lf 1941693)) (node (lf 7748434236364146507923) (lf 4094074901) (lf 8120901717) (lf 3473729)) (node (lf 32437539397651) (lf 851282596235411612) (lf 1941733) (lf 3539313)) (node (lf 352291) (lf 58829174317131) (lf 132507057627309) (lf 126454307012636))) (node (node (node (lf 2080514063) (lf 131955220676686) (lf 2080514063) (lf 2080514063)) (lf 8707709976289488486540) (lf 133605092925651) (lf 3383707)) (node (lf 30238650343447) (lf 12416639143) (lf 1117012018828214424) (lf 3457359)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 127008761233574) (lf 3359103)) (node (lf 1876149) (lf 129207314768011) (lf 132506722107568) (lf 128653464518686))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12215148598) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540153895) (lf 1679437) (lf 1666395641519816786)) (node (node (lf 5301723147) (lf 15369683030) (lf 5301723147) (lf 5301723147)) (lf 166029477363726) (lf 133605361377491) (lf 3293463)) (node (lf 47830836371475) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3293523)) (node (lf 102815008776331) (lf 1876173) (lf 66528037642281) (lf 3506559))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (lf 3288670217) (lf 44535523139655) (lf 13724904574675183108148)) (node (node (lf 927828394254614662) (lf 15705350250) (lf 927828394254614662) (lf 927828394254614662)) (lf 97318323159184) (lf 16443449557) (lf 3326245)) (node (lf 100615985488019) (lf 32439015923739) (lf 778319) (lf 3514795)) (node (lf 10537361549) (lf 127008023109831) (lf 1925227) (lf 133050571571216))) (node (node (node (lf 110512261177481) (lf 133053121708086) (lf 110512261177481) (lf 110512261177481)) (lf 58827831877675) (lf 5436465225) (lf 206716307046488)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 133602945179827) (lf 972895731106496662) (lf 3506487)) (node (lf 101715094462601) (lf 33539064504349) (lf 106994141370980030466244642) (lf 3539307)) (node (lf 10671546511) (lf 15638012103) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 15435874371) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 941365585509941392) (lf 3195139)) (node (lf 99516339626131) (lf 16443154611) (lf 8120901657) (lf 3195205)) (node (lf 50029859659795) (lf 21475328048) (lf 1612345848116297798) (lf 3277173)) (node (lf 1466531) (lf 99739700883462732043010058) (lf 1657386792527921232) (lf 10603487262)))) (node (node (node (node (lf 1204363) (lf 13825064995) (lf 1204363) (lf 1204363)) (lf 56628540137479) (lf 5436448781) (lf 134706483716307)) (node (node (lf 5301854223) (lf 133055269191766) (lf 5301854223) (lf 5301854223)) (lf 401453) (lf 981902380739747986) (lf 3391773)) (node (lf 47832447049751) (lf 136901614297257) (lf 120410684874907) (lf 3490135)) (node (lf 120409073868939) (lf 47834058006599) (lf 132506789404873) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 12322848423588720590862) (lf 136905641320629)) (node (node (lf 97317584773261) (lf 16242221170) (lf 97317584773261) (lf 97317584773261)) (lf 1466419) (lf 16443416725) (lf 3408175)) (node (lf 118208171532423) (lf 1414162721943142426) (lf 6376087583) (lf 3342691)) (node (lf 12684861589) (lf 963883583378350214) (lf 13355929156955920744490) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 58827831861259) (lf 5436448785) (lf 136905574121656)) (node (lf 14161191059) (lf 133603213598867) (lf 118211594469526) (lf 3506491)) (node (lf 7969822190145161576584) (lf 11658617006051033448476) (lf 1089999767986790562) (lf 3342701)) (node (lf 88521357598865) (lf 14027399305) (lf 16175177963) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 16643981379) (lf 86321394720907) (lf 86321394720907)) (lf 11611234445) (lf 63228026216531) (lf 3293443)) (node (lf 954862087250813074) (lf 1499191) (lf 136903762043081) (lf 3162439)) (node (lf 50031738707987) (lf 581699) (lf 128108608643271) (lf 3375481)) (node (lf 1417379) (lf 129206509478091) (lf 132507057856721) (lf 10603749406)))) (node (node (node (node (lf 1105927) (lf 14630469667) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 13758980237) (lf 134156727894226)) (node (node (lf 113809185431687) (lf 126458467762266) (lf 113809185431687) (lf 113809185431687)) (lf 401425) (lf 5973385299) (lf 3440927)) (node (lf 100615582834835) (lf 833265998702641304) (lf 1794253) (lf 3391835)) (node (lf 8043618172539944263818) (lf 98531217785703672605851654) (lf 136905372803273) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 113261912113206) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 113813078204559) (lf 16712114357)) (node (node (lf 7674638256168252850316) (lf 131956831289446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225475784723) (lf 12617996333166656897094) (lf 3522863)) (node (lf 7895918115861830975622) (lf 12550824107) (lf 23623090264) (lf 3539303)) (node (lf 10551960965571011592206) (lf 1646665) (lf 130307900334251) (lf 117657945423896))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 132505178595533) (lf 2007277)) (node (lf 12013756563) (lf 1482805) (lf 8120901719) (lf 3375425)) (node (lf 17044376608779) (lf 12685107357) (lf 958565) (lf 3457393)) (node (lf 88521156264080) (lf 8560262142083443769480) (lf 15906726061) (lf 117658213859356))) (node (node (node (lf 918828892453707914) (lf 15369617486) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 102158438002440724053245970) (lf 3482023)) (node (lf 17044108140563) (lf 1396146124410372118) (lf 136903761928345) (lf 3293515)) (node (lf 87421711769739) (lf 630857) (lf 127558852821158) (lf 3187075)) (node (lf 1876137) (lf 129207314800843) (lf 132506990739632) (lf 10604027934)))) (node (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 1035920284480454790) (lf 1941709) (lf 2007157)) (node (node (lf 711647915559436422) (lf 136354072559706) (lf 711647915559436422) (lf 711647915559436422)) (lf 7583703081) (lf 1745107) (lf 3178789)) (node (lf 118208171548823) (lf 1531963) (lf 1679517) (lf 3375457)) (node (lf 1279055281468375052) (lf 113812943986823) (lf 9150666052579048063144) (lf 119856431841296))) (node (node (node (lf 92919001325703) (lf 15369420854) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 114363102445710) (lf 66528306077785)) (node (node (lf 1812111379) (lf 133056611369066) (lf 1812111379) (lf 1812111379)) (lf 63225878437907) (lf 119311441748167) (lf 3359031)) (node (lf 1261056275853262868) (lf 1548349) (lf 1859683) (lf 3359083)) (node (lf 10805829787) (lf 7047094345) (lf 129758144512170) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 136351925076026) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 132505178595473) (lf 16376496316)) (node (lf 15944596496403) (lf 7852236853) (lf 5973385241) (lf 3506497)) (node (lf 50029725442067) (lf 1532087) (lf 2007269) (lf 3359091)) (node (lf 417827) (lf 58829979639883) (lf 8855504637150434525356) (lf 128653330300956))) (node (node (node (lf 43432789811215) (lf 133054732320846) (lf 43432789811215) (lf 43432789811215)) (lf 3288686631) (lf 118211795902611) (lf 3178765)) (node (lf 47830836387863) (lf 12416639127) (lf 1794139) (lf 3490127)) (node (lf 102814874558603) (lf 1679561) (lf 1908841) (lf 3383707)) (node (lf 1026919682631073954) (lf 1053962173398221003) (lf 1085497268139327664) (lf 131951999451166))))) (node (node (node (node (node (lf 1138823) (lf 12482723875) (lf 1138823) (lf 1138823)) (lf 3691307015) (lf 5436448843) (lf 1666395641519816754)) (node (node (lf 2080497671) (lf 126458199326806) (lf 2080497671) (lf 2080497671)) (lf 166029477330958) (lf 120410953375891) (lf 3490073)) (node (lf 47832446984211) (lf 101717107974297) (lf 14698569931) (lf 3342675)) (node (lf 120407194820747) (lf 1876181) (lf 108807456308923179341512744) (lf 3539327))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 44535523139599) (lf 13724918087123332661300)) (node (node (lf 1187857) (lf 16107044965) (lf 1187857) (lf 1187857)) (lf 131953275011240) (lf 14564368533) (lf 3211559)) (node (lf 118208171532435) (lf 1414163272303001642) (lf 778271) (lf 3539297)) (node (lf 10805813397) (lf 118211393151111) (lf 58830516477995) (lf 136349106503696))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 3959775243) (lf 7583965263) (lf 136905641238713)) (node (lf 5570256915) (lf 102816485367955) (lf 118761685926038) (lf 3522871)) (node (lf 6789122479188201341064) (lf 33539064438813) (lf 133606435250403) (lf 3178861)) (node (lf 720663361889681550) (lf 13490512009) (lf 62129722712141) (lf 86871887822876))) (node (node (node (lf 13624500363) (lf 15704342595) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 1728595) (lf 3227907)) (node (lf 117108525670547) (lf 12685090997) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 32437673615371) (lf 2621500) (lf 1612345848116297766) (lf 3309941)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 1657386792527921200) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 13825761358) (lf 1335435) (lf 1335435)) (lf 88859811120682653817520134) (lf 14027432139) (lf 134706483716275)) (node (node (lf 87420906365067) (lf 136353804124246) (lf 87420906365067) (lf 87420906365067)) (lf 7583703085) (lf 1089988771796639890) (lf 3490077)) (node (lf 84023517438318590189256710) (lf 136901614297241) (lf 120410617757850) (lf 3539287)) (node (lf 6862900449933387776138) (lf 56630151028807) (lf 132506789404841) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 12322848423038629232654) (lf 16443662549)) (node (node (lf 6493974569610265067656) (lf 16643981413) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284441139) (lf 1761367) (lf 3440943)) (node (lf 118209782210711) (lf 12685107379) (lf 6376054863) (lf 3359079)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 1630362445917274154) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 119859250413626) (lf 2885804043) (lf 2885804043)) (lf 90068884532266470469812234) (lf 7583965257) (lf 136905573990584)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 1777753) (lf 3522875)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 827491) (lf 3285391)) (node (lf 88521223381137) (lf 15638143177) (lf 132507057873101) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 117661569302606) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 63227757748243) (lf 3326211)) (node (lf 954862087519248530) (lf 170427993702438) (lf 119311441666201) (lf 3342663)) (node (lf 50031738707979) (lf 614467) (lf 128108608643239) (lf 3424633)) (node (lf 1482915) (lf 113813212455051) (lf 132507057856689) (lf 113260301500446)))) (node (node (node (node (lf 1006706695) (lf 14631067738) (lf 1006706695) (lf 1006706695)) (lf 127005875298439) (lf 1712333) (lf 134156727894194)) (node (node (lf 113810124972175) (lf 128657491050586) (lf 113810124972175) (lf 113810124972175)) (lf 925745) (lf 7852433491) (lf 3473695)) (node (lf 118207768879251) (lf 1116994424628740264) (lf 14698520733) (lf 3490139)) (node (lf 1286173) (lf 98531217821732469624815622) (lf 136905372803241) (lf 9664225296))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 114363102478534) (lf 16443416757)) (node (node (lf 7674638256168252850312) (lf 133056342933606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284424723) (lf 12617996333166656897046) (lf 3162419)) (node (lf 7896026202252887867526) (lf 12550824091) (lf 23623090256) (lf 3178857)) (node (lf 1288081172555055126) (lf 5436416071) (lf 130307900137643) (lf 119856968712216))) (node (node (node (lf 9597722763) (lf 128655343566906) (lf 9597722763) (lf 9597722763)) (lf 837764100167843978) (lf 114912858316945) (lf 16443613373)) (node (lf 14161240211) (lf 4094074931) (lf 5973401625) (lf 3408193)) (node (lf 32437673631771) (lf 12685058205) (lf 1876195) (lf 3482023)) (node (lf 1335331) (lf 1663051) (lf 16175177933) (lf 119857237147676))) (node (node (node (lf 1171471) (lf 126457662455886) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 102158438020455122562727954) (lf 3514795)) (node (lf 30238247673875) (lf 12416639155) (lf 1117012018962530504) (lf 3342667)) (node (lf 120407194837147) (lf 827469) (lf 1044962122311188646) (lf 3219847)) (node (lf 1482925) (lf 120410416439435) (lf 1085497268139327664) (lf 15369224222)))) (node (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 1679501) (lf 66528306159701)) (node (node (lf 927820697673220230) (lf 15435874405) (lf 927820697673220230) (lf 927820697673220230)) (lf 7583703057) (lf 16443416787) (lf 3195173)) (node (lf 100615582834823) (lf 33539064487979) (lf 119860996178076) (lf 3440993)) (node (lf 10805813403) (lf 127008023060679) (lf 8855486620552901755048) (lf 126453501706256))) (node (node (node (lf 110511187370119) (lf 126456051843126) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 113813011087502) (lf 1693419988130267224)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 92484965266054652776169490) (lf 119311441748119) (lf 3408183)) (node (lf 1261056275853262856) (lf 4094124085) (lf 63229100089443) (lf 3391851)) (node (lf 10805829783) (lf 7047159881) (lf 129758144315562) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 13825065027) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 132505178579089) (lf 3129438)) (node (lf 46731190542357) (lf 12416622771) (lf 66526426865689) (lf 3522881)) (node (lf 32437539397643) (lf 1532063) (lf 1892455) (lf 3391859)) (node (lf 811043) (lf 50033081278475) (lf 1974385) (lf 131951865233436))) (node (node (node (lf 5301739535) (lf 136353267253326) (lf 5301739535) (lf 5301739535)) (lf 3288686607) (lf 133605361361107) (lf 3490065)) (node (lf 30238247673863) (lf 101717107859607) (lf 1558297154224275530) (lf 3539279)) (node (lf 120407060603019) (lf 1745097) (lf 66528037642343) (lf 3408255)) (node (lf 1368103) (lf 981897982156300426) (lf 1990771) (lf 133051511095326))))) (node (node (node (node (node (lf 1204359) (lf 12483584058) (lf 1204359) (lf 1204359)) (lf 6912663591) (lf 7315497035) (lf 1666395641519685682)) (node (node (lf 43432789794823) (lf 128657222615126) (lf 43432789794823) (lf 43432789794823)) (lf 166029074677774) (lf 133605092909203) (lf 3522841)) (node (lf 30238650327047) (lf 136901614297269) (lf 14698569883) (lf 3359063)) (node (lf 120409073901723) (lf 125358554317000) (lf 108807751488355205353373736) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 16241279011) (lf 13355786375) (lf 13355786375)) (lf 7046766601) (lf 12322848423588720623686) (lf 16712114419)) (node (node (lf 10035389090457605750792) (lf 16108003440) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 131953275011216) (lf 2007253) (lf 3309867)) (node (lf 118209782145171) (lf 1414163272303001626) (lf 6376087639) (lf 3162467)) (node (lf 10805813389) (lf 127007486173319) (lf 1630362445917470794) (lf 85772107743256))) (node (node (node (lf 900812294652502150) (lf 12482797626) (lf 900812294652502150) (lf 900812294652502150)) (lf 7181131819) (lf 5436465169) (lf 136904835801273)) (node (lf 5570453523) (lf 133603213615283) (lf 972895731106496662) (lf 3359035)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 1053968771944571042) (lf 3244397)) (node (lf 88521357631641) (lf 14564335817) (lf 62129722712109) (lf 10469269532))) (node (node (node (lf 7453250302387237781643) (lf 16107044931) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686315) (lf 63228026200147) (lf 3260675)) (node (lf 99516339658901) (lf 12416622741) (lf 136903762043093) (lf 3293509)) (node (lf 50029859659787) (lf 21475328048) (lf 1612345848116068390) (lf 3342709)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 1657386792527724592) (lf 100066161770526)))) (node (node (node (node (lf 1335443) (lf 14362001443) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 1679563) (lf 134706483585203)) (node (node (lf 113809185431691) (lf 14630559834) (lf 113809185431691) (lf 113809185431691)) (lf 401449) (lf 1089990970819895442) (lf 3359007)) (node (lf 84023517546404981246148614) (lf 136901614280857) (lf 1794261) (lf 3211609)) (node (lf 8043492070650799079562) (lf 56630687948871) (lf 136904835915977) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 102266795671606) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 114912858300615) (lf 16443662517)) (node (node (lf 7674566190327676371080) (lf 16644874360) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225610018867) (lf 48934106587159) (lf 3457327)) (node (lf 118209782145159) (lf 12685107371) (lf 6376054815) (lf 3424615)) (node (lf 1302559) (lf 1035945575462789254) (lf 1630361895557480490) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 12483076154) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 5436416017) (lf 1121530463204868280)) (node (lf 12013723795) (lf 8929043885775664726162) (lf 5973401685) (lf 3277117)) (node (lf 1269787) (lf 12685107381) (lf 860261) (lf 3375473)) (node (lf 88521290514584) (lf 14564270217) (lf 132507057873069) (lf 10469531676))) (node (node (node (lf 112710479126669) (lf 119860592590926) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 63228026183699) (lf 3350935)) (node (lf 954862087519273109) (lf 170427993702422) (lf 136903762043033) (lf 3162443)) (node (lf 85231410240267290920763402) (lf 680003) (lf 128108608413863) (lf 3449251)) (node (lf 1417385) (lf 129207314784459) (lf 132506789224625) (lf 117658348077086)))) (node (node (node (node (lf 1543626759) (lf 1335397) (lf 1543626759) (lf 1543626759)) (lf 819747502366670982) (lf 15906513101) (lf 134156727763122)) (node (node (lf 113810124955787) (lf 131956025983066) (lf 113810124955787) (lf 113810124955787)) (lf 7583703057) (lf 7852466261) (lf 3490079)) (node (lf 87421443301511) (lf 1116994424628740248) (lf 1794205) (lf 3539291)) (node (lf 1279055281468424212) (lf 118211393167559) (lf 132506789159081) (lf 113259361976336))) (node (node (node (lf 84122371432583) (lf 119858981978166) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 936862535504150670) (lf 9150688575524852891828)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 12617996333166656798742) (lf 3277107)) (node (lf 7896026205551422750854) (lf 12550758555) (lf 193520355442768) (lf 3211625)) (node (lf 1288081172555055118) (lf 7047028807) (lf 129207851638955) (lf 10201374744))) (node (node (node (lf 11476770955) (lf 131953878499386) (lf 11476770955) (lf 11476770955)) (lf 1053944578930204834) (lf 132505178595529) (lf 2007229)) (node (lf 14161436819) (lf 7852171315) (lf 66526426882073) (lf 3440961)) (node (lf 50029859676187) (lf 12684992669) (lf 1908965) (lf 3506545)) (node (lf 319523) (lf 50033081294923) (lf 16175177901) (lf 10469810204))) (node (node (node (lf 17043571204103) (lf 128656685744206) (lf 17043571204103) (lf 17043571204103)) (lf 15906218125) (lf 120410953392339) (lf 3547567)) (node (lf 17044108140551) (lf 101717107957911) (lf 977398781112287384) (lf 3359055)) (node (lf 102814874558611) (lf 827477) (lf 127558852591782) (lf 3416479)) (node (lf 1876141) (lf 129206509461643) (lf 132506990543024) (lf 126454441230366)))) (node (node (node (node (lf 4764917767) (lf 15704342563) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 15906480269) (lf 66528306159669)) (node (node (lf 927828394321764490) (lf 15436914790) (lf 927828394321764490) (lf 927828394321764490)) (lf 132503030833297) (lf 14295916693) (lf 3260709)) (node (lf 118207768879239) (lf 33539064487963) (lf 778331) (lf 3473761)) (node (lf 86322065875085) (lf 118210990497927) (lf 9150634525732254580904) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 128655075131446) (lf 92919001391241) (lf 92919001391241)) (lf 3959791659) (lf 1712209) (lf 206716307144808)) (node (node (lf 3422740499) (lf 133057014022256) (lf 3422740499) (lf 3422740499)) (lf 92487031301390908245950482) (lf 118211661586583) (lf 3424567)) (node (lf 101715094462613) (lf 4094124077) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 10805829775) (lf 14027399367) (lf 1062978719843958954) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 14362001475) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 132505178546321) (lf 3162371)) (node (lf 46732801187861) (lf 12685058227) (lf 8120901705) (lf 3547567)) (node (lf 50031738724379) (lf 1499295) (lf 57731273482279) (lf 3424627)) (node (lf 1368227) (lf 58829174300683) (lf 62129722695729) (lf 133051376877596))) (node (node (node (lf 2080497675) (lf 119861129461846) (lf 2080497675) (lf 2080497675)) (lf 3288653839) (lf 120410819158163) (lf 3162391)) (node (lf 47832447000599) (lf 12282388631) (lf 1558297154224275482) (lf 3162451)) (node (lf 102815008776339) (lf 1876169) (lf 66527500755017) (lf 3441023)) (node (lf 3691323431) (lf 1053955576194228362) (lf 64329148555315) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x109a462c4830981 0xf1c1c344278a46 0x10f41df8438918f 0x232e14a85e89193) (w 0x1a3a466c77b0e59 0x233e369868f8ef6 0x1cbc356c76f0d59 0x234e27187ba91a3)) (q (w 0x1efa46ac77b0da5 0x6d246bc8c109c6 0x236e28f88d982d2 0x237644d87ff10b6) (w 0x10e246fc05d0135 0x19dc36e48e188aa 0x22da471c3690dbb 0x19d436d48d391a6))) (q (q (w 0x1db2472c69706d2 0x23a636b88e78ede 0x15c2475c3690c7e 0x13b41c348ed8a8a) (w 0x23c63bd86a891df 0x1db63b6876f0e39 0x23d632088f38a6e 0x18f247bc5250a6d)) (q (w 0x1a3c38d463d8afa 0x197247dc1b911f3 0x1daa33cc6790ef2 0x1dec3bc48fd8ef6) (w 0x240632e871b11ff 0x23343b549038a6e 0x1b1e3bd86c6920b 0x241e3fd84510f15)))) (q (q (q (w 0x79c37387190d41 0x19cc398490986f2 0x1daa486c5691217 0x235435448ff91fe) (w 0x1aea487c3690d53 0x8b42d048fd91fa 0x244e014843a9223 0x10ec48ac40d118d)) (q (w 0x24663bd874e922f 0x246e22a8459070d 0x1a6248ec3ed070d 0x1c8c33e491f8cee) (w 0x248610382808cfb 0x1972491c29506d1 0x19dc3c249258f06 0x1a5234cc6990cba))) (q (q (w 0xa02493c6af0eaa 0xd043ee490f921e 0x24ae1c4843a9253 0x21fa496c11f0991) (w 0x6da497c51f0a42 0x245c21e493182d2 0x232e2be88ca922f 0x24ce28f85250fe1)) (q (w 0x1fa449ac2470505 0x24e63698368926f 0x24ee0f182cb0021 0x24f643f83a31125) (w 0xafc34d87730d69 0x160c2f246b583ce 0xf1c26442918522 0x24643964583877e))))) (q (q (q (q (w 0xeb422983868e5b 0x3e40dc493f877e 0x250e16e82cc9283 0x2516134826d0cb5) (w 0xc944a3c6c70da5 0x172c2f8494986ca 0x245624c89149297 0x185a4a6c4ef0ca1)) (q (w 0x164c324494f8c4e 0x254e408801092a3 0x255608d84ed028d 0x1c824abc3090289) (w 0x256e36d89598e46 0x257e1b3895d8a6a 0x1bea37cc7550df1 0x19c435f46fb8e46))) (q (q (w 0x258647c85348ce3 0x1fc20d9c5250366 0x1dec38849638a4e 0x1b2a4b2c71b0e23) (w 0x1ddc36446cb8cea 0x1b2e36587148d93 0x4240ac8150021 0x19bc3744807900e)) (q (w 0x10d24b3c6a306f2 0x1dfc32e49698746 0x23be27488ee8eff 0x21ba4b5c95b06cd) (w 0x1aba4b6c815012e 0x1b64142896f8ce6 0x156c1ac865a92e3 0x25ce0fb81f90ab2)))) (q (q (q (w 0x204443680970021 0x6424bac5230a42 0x21b20c8c1930016 0x1fba0c9c7ed0a5e) (w 0x64e0c985310a5a 0xe1c40cc8190021 0x25e628f889092ef 0xbc235dc77b0d75)) (q (w 0x1aec36948fd91fa 0x1b0a4bec2f112f7 0x25fe34b82f10cea 0x1a4c384c76f0e11) (w 0x1c1a4c1c4b71303 0x26163b587078ef6 0x1d624c3c6710d25 0x424c4c5e90cee))) (q (q (w 0x1d543c048039006 0xa14357c65d0d5e 0x263633b86b29317 0x21124c7c513070d) (w 0x1c6a4c8c83509a6 0x19d434b49938e0e 0x19d43908534932b 0xb0433486b68ceb)) (q (w 0x20440fd42c18d3e 0x1b841bc46699106 0x15642ad865a9023 0x79c33786a2932f) (w 0x1a8e313864c8cdf 0x26662aa855b0c29 0x1c6a4cdc4bf0879 0x212a4cec28511e2)))))) (q (q (q (q (q (w 0x189c30a499f8a42 0x268e2a285ba9343 0x1bda4d2c97106cd 0x26a638d89a78ef6) (w 0x19224d5c7770e25 0x1be434a49ad8c4e 0x26c62ea85f6935f 0x26a356c6ad0d7d)) (q (w 0x1afe21d843500be 0x1fba4d9c9830371 0x14ac43f496392c6 0x224a4b1c9630a5e) (w 0x1de24dac8b508d6 0x1de632e836711aa 0x235642983410fb1 0x26de3ef834110b1))) (q (q (w 0x17a24dcc8e50371 0x2034008472d8e5a 0x148429287ee901b 0x26f629e87f89377) (w 0x270629289bf8ffa 0x1fd24e1c2e101d9 0x14943f249c58a4a 0x15542ad8612938f)) (q (w 0xa1449381b89393 0x272e49f85f8924f 0x2736274847b0989 0x17e210dc1df0435) (w 0x167a4e7c229045a 0x27462fb85f30792 0x214c3fb81550fb1 0x1e0e391878293a7)))) (q (q (q (w 0x1a640dc46978d2e 0x155c2ad864a93ab 0xf1c1e685f893af 0x276e339875293b3) (w 0x277613482750b79 0x10ea39dc77b0e75 0x7c418b49df874e 0xa4c1b443178632)) (q (w 0x27864b883688633 0x1dbc3af49e38526 0x1d6e3bd875a8ebf 0xc523bdc23713a1) (w 0xffa18ac1ef03ea 0xa8a1ffc50d081e 0x8ac10c49e5845e 0x279e4f1879a8433))) (q (q (w 0x21bc4f4c095040e 0x27ae03a85230a3e 0x27b641b82071125 0x1af24f7c20713c5) (w 0x190a4f8c75d0eee 0x10fc21d49f38ed6 0xd944a3832693eb 0x27e6356828693ef)) (q (w 0x1a6c4fdc7730cbd 0x9244fec1e70006 0x15ec31f49ff8482 0x1d763bb875c9403) (w 0xa1a501c2890bed 0x1aa41b34a05848e 0x197c00146a98506 0xefc1d7465f8cc2))))) (q (q (q (q (w 0x281e018843a8cc3 0x198621e86610871 0xd92504c33b06c9 0x251c1944a0b928e) (w 0x2836123885a928f 0x20ca507c52310f5 0x148c4374a118a46 0x115c1c34a138a3e)) (q (w 0x19de33b86cc942b 0x1522366c2070ad1 0x1b022a4c1e50aaa 0x18c2e04a178ce6) (w 0xfcc21e4a1980c2 0x17402f85c09437 0x287e290886c943b 0x2886291892f07e6))) (q (q (w 0x288e22882970bd1 0x16ea512c57d0c85 0x246437b4a278b96 0x19ce33986d88def) (w 0x246629185250fd9 0x27da514c93307e6 0x19cc3a949f78682 0x1d4e15b89f68ce7)) (q (w 0x1822515c5250fcd 0x143c4c74a2d856e 0x287e2918a1e945f 0xbba4e3c9c70021) (w 0x1fe2518c36512f6 0x1d5439f4a338a4a 0x1cc650b87308e7f 0xc9a3aac56905da)))) (q (q (q (w 0x91c2d64a17856e 0x1cf63bb873c946b 0x203235ec5af0d7a 0x115c21d4a378a46) (w 0x28ee29e85ae9473 0x17c251ec6770649 0x276c5114a3f8b16 0x26428f896c9483)) (q (w 0xbb24b6ca130842 0x147c4264a43840e 0x291e28f8892948b 0x21d2524c51f1129) (w 0x1dcc37f4a4b8a46 0x1dcc37746ff8dc2 0x29361f9850c8ddf 0x293e14a82930f41))) (q (q (w 0x1432528c3970991 0x1dbc3974a538906 0xa0446885668e5f 0x23461d1843c8edf) (w 0x132a47ec8fd0c7d 0xe1a52ac02f0066 0x160c2628a578942 0xe5c21a4a59882a)) (q (w 0x245648a84c894b7 0x17c42fb82330b3d 0x297e1d284ca94bb 0x1ab617886ad0501) (w 0xe1a530c3c1070d 0x135c3204a638936 0xaa40f782a694cb 0x10545318a58854f))))))) (q (q (q (q (q (q (w 0xb7418942a9872e 0x193411b859c94cf 0x1cfc2d64a698c92 0x1ace4c486b294d7) (w 0x1b823d5c7ab0021 0x1b861bc800313f6 0x262615682b513f9 0x15f4103872d0ac9)) (q (w 0x7a60f480108e5b 0x1f4a4fdc53b0c29 0x151a536c87f02be 0x10c1c345478aaa) (w 0x148c43b404383e6 0x25ae4b5853294df 0x13123abc7230ead 0x23bc4964a718906))) (q (q (w 0x29ce2538612925b 0xfcc21a4a7588fa 0x1664275864894ef 0x192411b864c94f3) (w 0x132c1e084c494f7 0xbbc4bd836894fb 0x2a0603c879094ff 0x2c2160c2c103cd)) (q (w 0x1432541c415083a 0x3ec0da4a85881e 0x1ddc3484a878a5e 0x197447f86409513) (w 0x2406480853291ff 0x13f4545c9ab0ef9 0xf743704a8d8cba 0xefc2bb43dd87ae)))) (q (q (q (w 0x15143094a8f8792 0xbbc4c381b89523 0x16bc19186089527 0x9c1e28046952b) (w 0x17e254cc235152f 0x264c29b4a9b8b12 0x2a243894993896e 0xa242bd85f88e27)) (q (w 0x1402544c3690c86 0x14da54ec3db02ae 0x5540da4a9f91f2 0x138c47986429543) (w 0x13544c148f38afa 0xff24c1ca8701f6 0x11a551c38708ee 0x8605b80b30042))) (q (q (w 0x1afa552c3a30995 0x10e2553c43b0056 0x6da031c06300b6 0x1a5e045865d0d2e) (w 0xf9433686d10de9 0x17442dc43e58006 0x1c82554c3eb0deb 0x125c4b347218eae)) (q (w 0x2ac033475783ce 0x259e4c382ee8157 0x178a4c3ca9f0369 0x110c29b45e3888a) (w 0x2aae2718532953f 0x1e0e32e87830e15 0x197234cc69911b1 0x1ba41bc477d8efa))))) (q (q (q (q (w 0x236617f84c48dd3 0x1e12385c7230e15 0x19741958aad8cee 0x1b1636f86c4955f) (w 0x2ac632e82ef0f0a 0x2ace26080310989 0x10d2327c30d0c9d 0x130255ac439005a)) (q (w 0xeba55bcab3075a 0x179a55cc435156a 0x17441c34abb888a 0x2afe08581b4957b) (w 0x12d2560c57d0ac5 0x1942561c71d0e12 0x2b162c885730456 0x15ca563c2f50c29))) (q (q (w 0x2b2e2c88ac98422 0x2b3631582c30c29 0xeaa372c6e506f1 0x2b3e2b885730066) (w 0x15e2568c3a70af1 0x1922488c5711222 0xac21d4ad38b12 0x2b5e313861295ab)) (q (w 0x2b6611e83d50b79 0x131a195c1690655 0x8b42ce4adb8712 0x18ac161861695bb) (w 0x2b860b4850095bf 0x1972373c6e706f1 0x8842c347818f02 0x14d2110c5630ad2)))) (q (q (q (w 0x2b8e03d84291352 0x1c5237fc6ff06f1 0x62c28647158e46 0x2ab6556865c95cb) (w 0xbba573c57b0ac5 0x2ab41934ae98216 0x16e403283fc955b 0x2a2c27f4aeb8b76)) (q (w 0xe8c2604a8b8cba 0x2bbe2c485f095db 0x270a03dc07b036d 0x7942a340c98192) (w 0xb460f182d08a8f 0x18da10bc1df042d 0x7942a546378ab6 0xb3e0f182ce8a97))) (q (q (w 0x95a12ac1e104a9 0x78412c425783c2 0xb360f182cc84b3 0x166a2edc5590bb5) (w 0x155c2ce459b8aae 0x16862ab85a08b3b 0x250a2cfc5570b3d 0x25b4499494383c6)) (q (w 0x8660ef821892db 0x188a2c2c54f0b09 0xdac1ca46238aa6 0xf9e1b683e6872b) (w 0x9321f1c36d07c5 0x153c2c3424d83b2 0x18962a986248b0f 0xaf215fc1db057d)))))) (q (q (q (q (q (w 0x15442e442bd83b6 0x11d61b784748b93 0x11ca238c36f08e1 0x75c106447386de) (w 0xe4e1b58392841b 0x14fa2a0c1dd0a81 0x7742a1453f83ba 0x250629289408a87)) (q (w 0x27324bac9751375 0x149449849c3822a 0x1ad60ed86b49263 0x24ca1f2c36d07c9) (w 0x7644ff49cd93d6 0x264e290899293d7 0x260a1eec36d07b9 0x14944c349838a4a))) (q (q (w 0x19ae3358002930f 0xa336c66d0005 0x199400146638cc6 0xe33380028ccb) (w 0x79a333c69b03cd 0x1a7c0f3469b8d3a 0x79e35081e68d3b 0x19721bcc6e306f1)) (q (w 0x1ddc345465d8f0a 0x1a1639186848d17 0x1a1a346c7230d19 0x1dcc39346878dbe) (w 0x1a863b986ea8d3f 0x198a33fc7730cfd 0x1dd434d46638eea 0xde63ba83788d37)))) (q (q (q (w 0x1b92332c7690cc9 0x1d3400146df8ed2 0x1a763a6869c8007 0x1bca341c7190d05) (w 0x1c6438146e38e32 0x19ae38c866a8dcb 0x19b2373c7190dcd 0x77c008466d8da2)) (q (w 0x7b60f6801083bf 0x420f2c1e50021 0x78400841d583aa 0x78e0f1801083c3) (w 0x420f5c1eb0021 0x205c00846d19012 0x1bce3f280108dd7 0x42381c81d0021))) (q (q (w 0x209400847199052 0x1c9e3e480108e47 0x423a6c82d0021 0x1e3c00847699042) (w 0x2600481fa8023 0x7ea006c00d03f5 0xdc42a0400f801e 0x14fe1b8853e83f7)) (q (w 0x7ea2a0c3710a85 0x153429f41fb8a9a 0x15062a685408a7f 0x2afa2a1c5550a95) (w 0xe2421a454b8a5e 0x1dd610a82cc8ee7 0x78a17bc2f71285 0xd923bbc00d0012))))) (q (q (q (q (w 0x160448447858682 0x19e4369478f8afe 0x19044c284b48f93 0x20261f48ab88fcb) (w 0x29ca40bc5d514b9 0x127430c481d8936 0x26bc0db48218c2a 0x17c2004825885a)) (q (w 0x20b621d84351053 0x2bb24c2c62915a5 0x276c2f349ff88f2 0x2afe553857694e7) (w 0x1caa578c0d70915 0x17412c472b8cda 0x2bd63e4836895e7 0x2bde1b488e90c85))) (q (q (w 0x17dc2f882890af6 0x1c16336870495f3 0x6d24fdc2ab13f5 0xf7257dc925132a) (w 0x1b741b243dd88de 0x1f9607f87e495fb 0x10ea57fc7c906c9 0x2c0602f8005075e)) (q (w 0x77a581cab90802 0x172c5754b058056 0x1a6c39b8584960f 0x2c26395853e8e6f) (w 0x2bfa495c0751255 0x1bb41c94b0b8682 0x11942624b0d8cda 0xda433985e8961f)))) (q (q (q (w 0x2c4e01684ca9623 0x16e258ac4650981 0x9842e44b17881e 0x1bfc23942618b4e) (w 0x1bfe1ed8a8c88e7 0xe1a58cc11b0989 0x182258dc5190a36 0x19bc3a54b1d8a76)) (q (w 0x1304068848e963f 0x2c8e1ce8b218992 0x2c961ce858b0ae1 0x15c2591c37d1645) (w 0xe742644b27873a 0x2cae2a28b249653 0x2cb61e183bf0be1 0x2cbe2fb83c90be5))) (q (q (w 0x16e2598c11b0991 0xa243bc4b338a8a 0x18b423c8612966b 0x2ce61ce8576966f) (w 0xb0c59dc62f0c29 0x2cfe29d8570967b 0x181430180c708e1 0x17341f785b8818f)) (q (w 0x2d0e20980ae9683 0x13025a2c6530be1 0x256c2994b47873a 0x1c925a5c3651693) (w 0xc042bb4b4d95fa 0x2d3e1ce858b14fa 0x294a5a8c39d145d 0xf0c2b94b5382fa)))))))) (q (q (q (q (q (q (q (w 0x2b0c2994b558af2 0x2d5e1a0896a9587 0x2baa5acc0810dc1 0x15145998b5b881e) (w 0x2d7e1d484c896bb 0x13025b0c39f0991 0x25840da4b63965a 0xf1c1e6894a96cb)) (q (w 0x2da615582ee96cf 0x2d8e2e58b6716c5 0x2dae31782c70c29 0x2db6575860b0cb5) (w 0x2dbe1fe800b0915 0x2c825b8c38f0965 0x2c3a5b9c37d077e 0x14441c34b7581e2))) (q (q (w 0x4ac5af4b778a2a 0x2dee09584c896f3 0x11145bec6751249 0x15c4019821696ff) (w 0x13ac2644b818ae6 0xbe45c04b83873a 0x2e162b98ac50ca2 0x11b623681030971)) (q (w 0xe1a5c3c5cd0b71 0x11045ac4b898b26 0x13ac273838696b3 0x2e362c785709717) (w 0x2d7a593c58f164d 0xf045674b8f825e 0x13c41c34b918ae2 0x10544634b9389e6)))) (q (q (q (w 0x16245c248c78942 0x18cc183864a972b 0x1bd61f786f4972f 0x2e663bf875f0c05) (w 0x19425cdc3070c99 0x8bc3284b9d8616 0x2e7e2e585950be6 0xa8a5d0c03f0295)) (q (w 0x10fc33a4ba384ce 0xf7623383dc8ceb 0x1df2233c43f0bf1 0x11ac5b84ba58eba) (w 0x18ac5cd47838f06 0x2e6e5628b8096e3 0x17ea5d3c4890c31 0xcd41664ba9853e))) (q (q (w 0x2eae16e80d305ea 0x2e2a5d6c0f90369 0x10541c34baf8a26 0x18ac16386169763) (w 0x196c1a9851c9767 0x175c32d4bb58c4e 0x184c5788614976f 0x2ee605e866a95e3)) (q (w 0x16723b9c3d50ee5 0xe8c2b84bbb8466 0x10d41e08ab8977b 0x2f061f58386977f) (w 0xf9437683730725 0x7c02980bd0cda 0x12d425984fd09fe 0x1bb613682548727))))) (q (q (q (q (w 0x13225e1c21f1211 0x29a2489c3a51226 0x2e6a5e2c37d0c62 0x19225cdc651061a) (w 0x11ac1c94bc78ca6 0xdf41cb8b208727 0x2f2e02e84389793 0x28ba5e6c3f70b82)) (q (w 0xfac5c34bcf88ae 0x1db63b68532970f 0x19ba5e8c37d0a39 0x15925e9c2990536) (w 0xbba5eac5810406 0x42c0dc46018c02 0x2f6621f894a97af 0x10e25edc40f14ad))) (q (q (w 0x49c2624bdd87ee 0x18a43094bdf890e 0x12240c4850c97c3 0x23861f588e097c7) (w 0x16244b484110be1 0xfac21a4be588a6 0x28562298a1497cf 0x13125f4c45714b5)) (q (w 0xfac55c4beb890e 0x2d9c52b4bed86f6 0x2fc6471872497df 0x10ea5f9c22f0bf1) (w 0x20a61d189691052 0x2cba5fac3971059 0x103c5314bf78b96 0x1c1c388839294c7)))) (q (q (q (w 0x19221c9c5330e36 0x1c8429b4bf98b1e 0x2ff612585ae97f7 0x15da568c21515a1) (w 0x123a5ffc215074e 0x3445764c018932 0x1932601c3a30992 0xf3448842fd85fa)) (q (w 0xc443284c058ae2 0xe645c64c078b22 0x30261148216971b 0xe1a605c43f1205) (w 0xc2c3254c0d882e 0x17841b44c0f8b22 0x239c36985370c86 0x24943bf867912b2))) (q (q (w 0x304e39085e89823 0x12d260ac39b0875 0x23bc5984c1788d6 0x30660b881c49663) (w 0x1302365c6cb0651 0x20b260dc483072e 0x30761bd83c116ce 0x196a60fc6330c99)) (q (w 0x231c3244c218836 0x309633b83289847 0x309e1c3841b0be1 0x77a614c15f09fd) (w 0x1322615c02f01a2 0x5c44014c2d874a 0x132c219850c985f 0x46c3d64c31890a)))))) (q (q (q (q (q (w 0x30ce422899109c6 0x10f261ac5450b81 0x142e52f83a50a16 0x30de2648499122d) (w 0x30ba61cca5f074a 0xf6c41b4c2f82e6 0x2d2e2718b4a9877 0x30f60b081650cd9)) (q (w 0x30fe145828f0ccd 0xd92620c4090b91 0x11744d84c43867a 0xa2c14781e6988b) (w 0x2a6411c8650988f 0x344014a99952e 0x3022624c83b001e 0x246244c098056))) (q (q (w 0x128c24c86129893 0x245a626c5451897 0x12642454c4f80ea 0x314e02783e498a3) (w 0x10024d9c0fb1365 0x10441fe4c55881a 0x20ec6244c578b76 0x2cc1188a969893)) (q (w 0x15f457b4a97815e 0x24142b34af7852a 0x82482c57d0c86 0x316605b823907a2) (w 0x316e049808f1005 0x2e9a62ec3cd070d 0x185262fc8031276 0x17da630c2c70c56)))) (q (q (q (w 0x2544194c6384de 0x319622884450f22 0x319e06680631005 0x31a60ab852b036d) (w 0x144c635c399070d 0x31be10382f098db 0x160c6064c718d8a 0x28aa639ca770b72)) (q (w 0x231c55a4a2b86b6 0x26ec4e283a50992 0x26c21c4c759232 0x2714517893298ef) (w 0x31ee46384c098f3 0x31f648c845918f1 0x24644dd8a5b18f1 0xe5c5174a5b98fa))) (q (q (w 0xe94049843a98f3 0x271463c843a98ff 0x26ec499891918fa 0x96432c83389903) (w 0xf3414f85f106c2 0x33c0938a2f13b2 0x10cc26084cb019a 0x31fc4e384851902)) (q (w 0x28a463e89bb138a 0x24644998a5b07ea 0x15dc0fe82849903 0x2bdc36987f711e2) (w 0x10ec03a829506d2 0x133464087fb18fa 0x26ec2608b8b0ffe 0x24cc48c8a5b07d2))))) (q (q (q (q (w 0xe5c26083cd138a 0x1ffa640c9bb1232 0x15ec2be83d31716 0x121463f89c69907) (w 0xfd463e89bb1902 0x28bc52d89191266 0x31d252dc933138a 0x105c5e64c758052)) (q (w 0xe941cb89c7070e 0x24642dc89bb138a 0x31ec53b4c7d9452 0x1744e34c7b98f2) (w 0x31f4639843d0052 0x120c23b85490b82 0x27145148c7b090a 0x31ce49989191376))) (q (q (w 0x26343968a2b126d 0x179c32487590ffe 0x31cc51985c30ca6 0x296c3c582970aba) (w 0xd9c19d865a8e5b 0x1ffa3acc7590dba 0x10fc3ac88cb1846 0xd6c17182ce8eb3)) (q (w 0x1d663ac86570672 0x171c16b82270ead 0x29c29c8a230b8a 0x1d3c2d486030c12) (w 0x1cf43ae867d12b2 0x91c35586b111e2 0x1cb43ac87e9126e 0x115c1e487fb052e)))) (q (q (q (w 0x144c1c388c70766 0x31d44e3805d00b6 0x10d421e843f00ea 0x1fac3f18919138a) (w 0x28cc52d878b0fe6 0x1ff423b848508ca 0x26ec49984831382 0x179a053c55d18e6)) (q (w 0x27c417842278b86 0xb5e324861b0c06 0x26ec48c8c79014d 0x24cc28289c51266) (w 0x10ec01486be814f 0x28bc1cb845714fa 0x296c48c89bb138a 0x1c7a2e2c0a71266))) (q (q (w 0xf3c29c8c831482 0xe5c26084cd118e 0x1fec2288a2f0a26 0x24644dd89c50b8a) (w 0x29c52d878b1266 0x231c1e68abe814f 0x296c4e28aed145e 0x246405387f70746)) (q (w 0x301229cc9331376 0x150c5c58387164a 0xe8c4e28a2907d2 0x120c48c80a70fee) (w 0x171649989bb08ee 0x27142e288c712d1 0x29c3fb89191376 0x1d3c11345c58a72))))))) (q (q (q (q (q (q (w 0xa142a188f10b7a 0x7f43fd8bbd052e 0x1745478be90792 0x1d428989c7070e) (w 0x25a421e8c75087e 0xe8c52d878b138a 0x121448c80a70fee 0x26ec29c84770906)) (q (w 0x30ac5aa42279266 0xfa41fa8543070e 0x171426482271452 0x271429c848308ee) (w 0x29c3fb83a31266 0x1322053c9bb1232 0x29a113c4c11856 0x1cc42b440a78a4a))) (q (q (w 0x17164c682828a73 0xd9a33ec6b30509 0xd0451846ab928e 0x1cb64be83688d67) (w 0x78a398cc010991 0x126c5d84757819e 0xb8c16647598a1a 0x246630c86131197)) (q (w 0x10ea499cc550875 0x25f41b24947922a 0xf041d6497d8682 0x18624ddc4cb098a) (w 0xb8c30c49c18906 0x18624e2c4830c26 0x271e24189c5059a 0x29c0c28181146d)))) (q (q (q (w 0x2a1452b49f19426 0x4ac09288149453 0x15e411682169457 0x238c3b04a318ae2) (w 0xadc518853b0c12 0x121c3cd88990526 0x245c4b680950132 0x2a9426484650932)) (q (w 0x284c1d18979014e 0x19aa3b0c837125e 0xbc462382b5040a 0x1b141b48c4305de) (w 0x91c2d787430dba 0x14ec1ea83f7112a 0x70c5188049087a 0x1d84078812b1456))) (q (q (w 0xd7c1ae8837109a 0x24bc50980a70746 0x1d864308813111e 0xa4c44b845b0f35) (w 0x30dc265496d852a 0x1b4c35d82f101e2 0x28ae21d896d06d2 0x81c515807513d1)) (q (w 0x279a4f4c35f106e 0x10e24f3c075012a 0x28ae49f8a5d0822 0x279c5158af7112d) (w 0x23bc27484ef1136 0x13341cb83a5040e 0xab42c089fc93cf 0x8fc1228017017e))))) (q (q (q (q (w 0xa1417882ed0ace 0x23c435d88cd0502 0x28ae10383690da6 0x1e6c2cf82390169) (w 0xa4c4b6859f8bf2 0x241444b8a2b0512 0x2184409888f1136 0x104c54b4905840e)) (q (w 0xa4c4b6879b0872 0x14ec30c88988827 0xbb42b482ab056e 0xda436986bb119a) (w 0x27344828b8b0826 0x213426684bb13ce 0xd7c41b820706ba 0x104e4f483970712))) (q (q (w 0x2fc15b872b0a81 0x15a41238245002e 0xa0414282f105da 0x1b4c47886bb119a) (w 0x2052395c20706d2 0x16454c83871386 0x17dc05980b50822 0x25b444b879b0872)) (q (w 0x1cac14482950526 0xe244308813139a 0x225a482c397074a 0xa54149896d0b3e) (w 0x24144e6872b0512 0xe5c1c488611026 0x20dc42689e90826 0x25e4053835f06ba)))) (q (q (q (w 0x1d84523892f1426 0x167e1a083668827 0xe9452f84990991 0x104e28f84128ec3) (w 0x277a482c53b0b5d 0x29f4514496d8132 0x279e24289cd898a 0xca462382450cd5)) (q (w 0xab436e867706c6 0x15a43aa8733056a 0x1bb42dc4733840e 0x70405346ed8b82) (w 0x1d561e685768383 0x170420d8549070e 0x27bc5254a2b8b7a 0xfbc55183cd0aee))) (q (q (w 0x8f41238a6f1456 0x1f42519c4770906 0x296e1a08a418a2e 0xa4c5198a998d52) (w 0xb43cb84cb0992 0x104c00280910056 0x1484436887300ea 0xd74424835f1422)) (q (w 0x2a62519c523014e 0x28ac2644a998526 0x106c2a48387073a 0x91c53785bd0b82) (w 0x17c02e87971532 0x11dc242880d011a 0x21b443980750826 0x29c1ae88490a42)))))) (q (q (q (q (q (w 0x278a515ca330a46 0x120c5154a9983fa 0x203404687971532 0x29c51989cd090a) (w 0x21b443980750826 0x70c0e085210a46 0x4943d541c1814e 0xe8c2bc4a2b8f66)) (q (w 0x77c4f787031467 0x1d44ba81e50022 0x29c04c8095012e 0x2a660e180a692eb) (w 0x1f4a4bac9751005 0x30de1a08abf8a2e 0xfcc44382470d52 0x31ce149850d18ab))) (q (q (w 0x182412382451611 0x23c43ad82b70506 0x122410286d31116 0x278c4f7836908ca) (w 0x20d44cf829318e6 0xd74407885f0f32 0x2e40c0835f1862 0x25403a85210826)) (q (w 0x278e54c80a70382 0x26404b835f12e9 0x7060e089e3014e 0x7944e387530e31) (w 0x25d640188070e4e 0xe241d487331495 0x120c4e384cb0a76 0x28440098753141e)))) (q (q (q (w 0x202c42487d10682 0x25d4285887110ba 0x53c1ae835f0a46 0x104c0e2818502ea) (w 0x15a2285c0a70382 0x14ec44281ff0712 0x17042a281e7087a 0x914443866b07e6)) (q (w 0xca411e8247047e 0xad436986c7119a 0x27dc1b2888b055a 0x1f4c00983410ea6) (w 0x22044a98835133e 0x142c50f880f10be 0xd740a78175030a 0x104c05381c506be))) (q (q (w 0x2412285c1c10a42 0x221436985790e76 0x25f41a0820706ca 0x29c1ae899f048e) (w 0x10f41f9888707aa 0x7042908a1f0826 0x293c10386ac8e67 0x11645478457110a)) (q (w 0xfcc443824716ee 0xd7421d843d133e 0xbc01887330fa6 0x3c40e08413014e) (w 0x1cce2908883143e 0x10f421c83bf0eb1 0x25d61fa81850ea7 0x254c09487331069))))) (q (q (q (q (w 0x29c50f888312ea 0x142c0e085210826 0xbc429e86bc8253 0x201c4e382470e32) (w 0x200c10381e506ba 0xf541f987030ed2 0x77c0f2843d0af2 0x2ddc39346bd92ea)) (q (w 0x81c1ae880712fa 0x1af41d183970e06 0x25d4096880301e2 0x266c28646bd8256) (w 0x1af2393c3f5030a 0x1af609587271032 0x7f410385771495 0x2bc3cb82930d5a))) (q (q (w 0xe1c12383cd079e 0x1641fc84a114de 0x13042868a85118e 0x27c4406887301e2) (w 0x148c1ae88490256 0x104c0e086bd1422 0x142c0538129025a 0x1c9e3598a408d5b)) (q (w 0x129c399c39d070d 0x2a1435683f90a8e 0x120c52989c70c2e 0x1c9c15582b7141e) (w 0x27c4508835d1092 0x4ac35e8873101a 0x142c0788129025a 0x7042918413014e)))) (q (q (q (w 0xbc40fe8a8e8253 0x1d0c1cc86c50876 0x151c25385af070e 0x142e30c86170a76) (w 0x222c15b86b3157d 0xfcc44382470a16 0x20d42868a8507aa 0x3444cf8a1f1106)) (q (w 0xd740788125019e 0x4a40c0835f038a 0x148420980a70382 0x7061d18a308253) (w 0x27f2209c3f30b81 0x29a285c2090402 0x1472356c1290376 0x192a359c65b0836))) (q (q (w 0x1e4a35ec2d105c6 0x170c2de4727852e 0x25f61c4872a92eb 0xaa621c82a90879) (w 0x121461c87ab07ea 0x266e3da87b9139a 0xfa41c383971661 0x278e4e684770552)) (q (w 0x200a396c2950e59 0x30e4154848507ea 0x6f41af883b139a 0xd7c094851f106e) (w 0x181a4f7c0a70d5a 0x263414046078eba 0x27de0de812893e3 0x12144034a41814e))))))))) (q (q (q (q (q (q (q (q (w 0x29be4288c39139a 0x12940d281f901dd 0x121406c84c5139a 0x15544e388aa81df) (w 0x27342418718834b 0xadc07781a51872 0x1b4c35d82ed0556 0x3be537813906d2)) (q (w 0xd740e3897313c5 0x25ce15b82ec834b 0xaa435d88ab10a2 0xda41fa86d314a6) (w 0x13ec0d2899b01de 0x27a2077c35d06be 0xd74430884d12fa 0x23c414081d912f2))) (q (q (w 0x81c05383690da6 0x81c14a80ef0a3e 0x1ab452089ef0252 0x77c5aa40ef814e) (w 0xfd42a183870e06 0x11dc24283f307d2 0x30e44e682a90906 0x155c5de889e834b)) (q (w 0x6f40d2497d8aaa 0x29c356812912fa 0x147c41b41a581de 0x290448a8aa49337) (w 0x291c1d188d10876 0x3be077897d034a 0xe8c46889471549 0x126425d8916834b)))) (q (q (q (w 0x251e28f8896922b 0x91c4f1c289121d 0xfac2088a490bee 0x251c1c3893f0872) (w 0xd745228c3901de 0x266c0d28a47040e 0x245453e84cb06be 0x27a625080a712f2)) (q (w 0x91c144857b0edd 0x104452485f70be2 0xe1c49f843907d6 0x13241c483970936) (w 0x291c10389e9098a 0xd7461c8a45034a 0x29c1af899b12f2 0x27f23b7c0ef128e))) (q (q (w 0x1dba4a3c3710a9a 0x25da3b7c0a713ee 0x273423b891514a2 0x17c445349799032) (w 0x273421785570ab2 0xa8c2f9499b8996 0x155c2ac88a708b6 0x10ec4f4c1f303ee)) (q (w 0xaa24f7c3a51872 0x25e64bc881907d2 0xaa24cdc99b0a19 0x25e41fa843913d2) (w 0x29044f7899b090a 0x3be35680ef0ede 0x1d62154c52310e5 0x28bc50946ad8b06))))) (q (q (q (q (w 0xf34264476f8552 0x13224bcc5f1165a 0x74a4f4c3cd0786 0x2d9c28b82570156) (w 0xdec1ae84c91662 0x25e44f485f904e6 0x4a40dd86ad0ede 0x3bc50982a9014e)) (q (w 0xe743958a4a8157 0x17e414480ab0712 0xd7c508876f13d2 0xaa409481bb0d5a) (w 0x2124405885d1426 0x3bc053835d0a46 0x1b4c35d82ec8157 0xd41b481fd03a7))) (q (q (w 0x13242fc83cf0512 0x28dc517839f13d2 0x212443c82b70156 0xd7c508835d0a46) (w 0x6ec3568a53141e 0x284c15480a70252 0x9ec19240ab81de 0x1b4c35d86c705da)) (q (w 0x7243e8834106ca 0x203212bc2930f2e 0x2c941d4838707e2 0x7f41038a4b0af2) (w 0x14ec17682a91426 0x24e435d875b0c12 0x212443c82b704ae 0x28441ae80ab0a46)))) (q (q (q (w 0x283c23b846506be 0x6ec15489cd0906 0x3bc50980a70252 0x292c5aa8a2e8157) (w 0x14ec17681fd040e 0x1b4c35d875b0c12 0x148c42482b71246 0x11941af8a1106ba)) (q (w 0xaa44e68483141e 0x2ac50981290376 0x28ba055c0ef014e 0x6044f3425793d2) (w 0xaa450980a70156 0x6fc05389f701de 0x15e2055c129014e 0x28a2077c02b005a))) (q (q (w 0xaa626584c5073a 0x1bb21f8c4870a85 0x160c5fa46ad8866 0x1d74304472b86f6) (w 0x221c4ba85e68edf 0x1b6411e824713b6 0x1f4c1a0859f0d52 0x287c4cf8c550a2e)) (q (w 0xa5c29080ab125e 0xd74053497588a2 0x179a4bac97512f3 0x10e44f3c5c3087e) (w 0x276c4438a210b7a 0x1aa436c823d048e 0x2ac50f834106ce 0xd7442549ef852a)))))) (q (q (q (q (q (w 0x2540e487d313de 0x4a405389750f32 0x25d629080ab143e 0x28842de89e71569) (w 0xca411e8247110e 0x1b4c36c86c713b6 0x1f4c4a9834106ce 0x53c0ba81850302)) (q (w 0x25e44cf892f143e 0x2ac0538521052a 0x287c510875293cf 0x251a4f7c0ab125e) (w 0x12c06182ad0b8e 0x16b42d7801903fe 0x1cec1408329064a 0xd9c36988f10d8e))) (q (q (w 0xf541af8835186e 0x203c4978a1f0ea6 0x279c4f78887048e 0x267c441897500ea) (w 0x29c290829512f2 0x126c24640198156 0x2ac2908888891b 0x1b4c1b240198032)) (q (w 0x30dc15b89488b8f 0xe6c51c49759116 0x12241c3895312f3 0xaac29d861914ea) (w 0x1b1c39d83250b5e 0x91c4ba83650da6 0xfa41fa89ef110e 0x6fc441875307aa)))) (q (q (q (w 0xd744cf835f106a 0x24bc00c8a1f0376 0x30dc05381290156 0x24bc053835d133e) (w 0x15ca00cc5210156 0x7f414040a78b12 0x4a620784388157 0xeba0ddc3990ea9)) (q (w 0xf041d741bf8786 0x56c06d8196925f 0x56e29e860481b7 0x1dda4bac5930be1) (w 0x155c19985bb0ba6 0x29ec324894305ba 0x2e2c578499f8c9a 0x16ec2e085590a0a))) (q (q (w 0x189c30986150666 0x7e462e864a93cf 0x267c4f382cd1286 0x189c30a861301ae) (w 0x16fc19882cc933f 0x174432d840f05be 0x174c1a8865a8663 0x250c16e85570eee)) (q (w 0x16fe3268a7b0c92 0xcc42df8c4b133d 0x189c30a861301ae 0x16ec20885c08663) (w 0x1f4045878a8b7f 0x1fb403c8796933f 0x22c4ea49e7933e 0x1fb40aa87d093df))))) (q (q (q (q (w 0x5543ee49f79092 0x2a4a507c8570ff6 0xe3c2164a118216 0x1792509c8791166) (w 0x28f432e4a1f852a 0x3400487189443 0x244034a299156 0x28de0078851001a)) (q (w 0x1bca51cc49b091d 0x3c3fa8009001a 0x129c31b4a3d8fea 0xeaa520c65b0c6f) (w 0x15142bc4a4596aa 0x29262a28572948f 0x292e1a885d31481 0x16ea528c49b0915))) (q (q (w 0x114443c4a6f8ba6 0x138c3d34a99888e 0x138c3da47a78fc2 0x11444794b099136) (w 0x2fd64d3842891e7 0x26ea618c5cb0be5 0x189c32d4c37890e 0x317629e883c98ab)) (q (w 0x2b405a841900e5 0x196c20d85da8833 0x131455981308bb7 0xf242f5846098e7) (w 0x129c5d84461882e 0x19341e68adc9763 0xe042314add8c96 0x31e611785f298eb)))) (q (q (q (w 0x31ee04780930de5 0x273a63ec4450a69 0x165c2b98571077e 0xa7c1508a3c9903) (w 0x321602081469907 0x17ca5d8cbb10cb5 0x175c6314c878b12 0x322621f8b7c98c7)) (q (w 0x10542314c8b8032 0x18cc1a7865a991b 0x98c2028bc2991f 0xd9429a85650b4e) (w 0x1c6c485873f06d2 0x19e43c084e10dba 0xc3c3d489010cba 0x1f8c630864d137e))) (q (q (w 0x6416987f30fd6 0x151c324857b0ff2 0x12442508ad30fee 0x164c5178b1b0a3a) (w 0x106c31987f50bf2 0x2f0e64785cb0b86 0x32463fa85eb1845 0x14ca649c0191201)) (q (w 0x6432484cd17e2 0xa242f68bf18c66 0x18cc6478c911786 0x324611785fa9787) (w 0x29ec328865318f1 0x16545f94c798b2a 0x32563fa88c717e7 0x231c64a8b450c95))))))) (q (q (q (q (q (q (w 0x2d162ca87f518f2 0x28f25d2cba50c09 0x2f0e5e18b45968a 0x1fdc15b89bf1749) (w 0x8ac18585730fce 0x16545cf86510a86 0x1fa431387fd0c36 0x26fe53d80191786)) (q (w 0x11ca5d2c6330c91 0x102c06e83b909aa 0x65c29a8533056e 0xc9c61480db0332) (w 0x1b1c388868b12b2 0xd9436986d50db6 0x1fc43e2834102be 0x1f9c00c8a2f1636))) (q (q (w 0x1fd418783070f52 0x36e2c987f30fd6 0x193206ec5cb0cb5 0x28f43198ba501b6) (w 0x36e5e187e9137e 0xe1c2ea8a0316ad 0x2c6c46384a10f8a 0x1fa43fa85930032)) (q (w 0x65e06d84cd1786 0x231c2fc828917e1 0x65c06d8b450fea 0x65e1ed87f081b7) (w 0xe1a0ccc3db0a01 0x1c1d6440b88be 0x3142345c48f1642 0x2b1c19846d59716)))) (q (q (q (w 0xf342d049bf8a8a 0x16a2323c647046e 0xf044764a03848e 0x17445994ac7879a) (w 0x151440e4b4587d6 0x1fd41cc8b45070e 0x2d5e0328254968b 0xf0c1d582a916b9)) (q (w 0x33c5ab81ef1702 0x1c06b82c901a6 0x16d45a285450fea 0x2d142da8b5c8553) (w 0x2f0e53a8386974b 0x1bcc1d08ba507de 0x1942a287f50552 0x1c24542a98666))) (q (q (w 0x121c3794ba58756 0xfbc5d24bf18752 0x12243794ba5870e 0x2e941bd83a115d6) (w 0xaa430c882117e2 0x15143fa85b500ca 0xfe437942a9968a 0x184a5b7cb6f0912)) (q (w 0xe845b78ba58ca6 0x16ec5a2837d073a 0x2dbe2a282a90b7e 0x1fd415485bf1786) (w 0x2cdc1d54bc38a8a 0xe1c5e183fd000a 0x1fd415485bf16de 0x2cda154cb450a8a))))) (q (q (q (q (w 0x2ccc3fa8abd0a8a 0x1c1c4f94b6f8552 0x1ea426b84b313e7 0x8dc232849f0292) (w 0x172c31685a10c26 0x9c0188abd189a 0x1fbc56783ab0af6 0x1fd43f8852916de)) (q (w 0x2d143f683890a8a 0x2dbe1548b330ffe 0x2ccc3fa8a751579 0x2dbe5b785450552) (w 0xa044f382890161 0x111c2154bc3850e 0x267e058878b133e 0x8a451e8b3d1701))) (q (q (w 0x2f0c35886fb133e 0x1fb41c48a1d00ae 0x170411e8b3304da 0xf141e183bf0552) (w 0x7f41ce8b450326 0x15e2a28b6f16aa 0x1f92358c4891749 0x32c0a487a909ae)) (q (w 0xb2c30c84651856 0x8ac10887e70dda 0x2ccc136862f147a 0x2bc430d85450b82) (w 0x64c02b86f30d62 0xe841e28b550fde 0x2dbc1be83c1073a 0x15143ff82a91666)))) (q (q (q (w 0x25144d14057968a 0xb0c5658a3d0ba6 0x151431383310c2a 0x28f202bc0570327) (w 0x141288a31167a 0x23b42a28579045a 0xb1c12a425180ae 0x28f4154c62f0c2a)) (q (w 0x15142bc822d04da 0xe86128805711da 0x9442a281f50551 0x1ac63ba86f28553) (w 0x1ac400382c91461 0xf5454646b18af2 0x258c23283a11666 0x186424487f1090e))) (q (q (w 0x28f412782510d62 0x15142bc822d0552 0x17da3bac05711da 0x11442f447e59916) (w 0xa5c14088f10e9e 0x1bcc07780b10f16 0x16843ba83c907a2 0x185431387e50ff6)) (q (w 0x99c135824f0d62 0x9441d082a9147a 0x8b40fe857b047a 0x15c47685450af2) (w 0x9ae3b3862284a3 0x18fc146866f09ba 0x1dac2f282910c86 0xbb436086bb13b6)))))) (q (q (q (q (q (w 0x28c401781490f52 0x15e40fe87f30fc6 0xb0c16e82e10fce 0xb4c31786150556) (w 0x16846028a3d07a2 0x172c2e987ff0ff6 0x15ec2fe87f50326 0x15c4768579045a)) (q (w 0x151412885bb0b86 0x64e18084c880af 0x1e02128c3f30871 0x1682146c53d121a) (w 0x13543e142918792 0x138c3d942a989a6 0xb8627187a88587 0xb8c30780d705a1))) (q (q (w 0xe8623286188603 0xb0e15482c31119 0x13763d884d510d9 0x183e26083c3156d) (w 0x184c06782ff1195 0x20846258479098a 0x15e02b87fc85ff 0x1ac61bd84011191)) (q (w 0xe142ab84f70c91 0x20ca360c37f0ab6 0x5323bac841088a 0x22c41948cb81ce) (w 0x1ba403f866c921b 0x257e1a0895e92c7 0x232e5c9830f1195 0x267e08881171005)))) (q (q (q (w 0x2a361bd838109ed 0x267a5a2c09518f5 0x14ac570499f8232 0x1dde007877695c3) (w 0x305a5b7c45712e9 0x14a454e45278a4e 0x1ee298807a953b 0x11b25b9c3c716e5)) (q (w 0xf1c60e446d8a5e 0x2f0e2978bd6974b 0x251a5ebc5251249 0x7d4525494783ba) (w 0x11ce1b784729497 0x1e0a5e2c3851789 0x275c56e47838a52 0x2fc60fb8b1a95bb))) (q (q (w 0x2022465c1f91195 0x75c285480986f6 0x1e3e2a7878e8a17 0xe4a4d9c52f1365) (w 0x1405043938a3e 0x13ac5e4409f813e 0x305e2918c7c8143 0x1de237fc5290dfd)) (q (w 0x1f42154c1d8682 0x1486290838f088e 0x2c4a51bc851146d 0x1c0c64b138052) (w 0x14f42b24c79800a 0x31f61f9875298f7 0x2baa64ac9590a65 0x15642f94aeb8ab2))))) (q (q (q (q (w 0xeb42644c978aae 0x326e313864a9933 0x168256ec62715b9 0x16e264ec57316aa) (w 0x327e2dd8b5796ae 0x2ccc032826704a9 0x2644bc4ca19346 0x34007874c9947)) (q (w 0x15e2652c8af0012 0xfdc3304a45948a 0x18442864ca7800a 0xf6c2d74ca98a86) (w 0x1db63b686429957 0x4c20c7c0cd031d 0xf440234cad819a 0x107e20f8072995f))) (q (q (w 0x2eda301c46b0c05 0x3c0f24cb18c6e 0x32ce2aa8009001a 0x1b3a65ac00f03bd) (w 0x15f431f46cf8d3a 0x32e62418612996f 0x19b265dc4831565 0x19b20a8c15302a2)) (q (w 0xfe45724cbd81ee 0x1a6034819a95cb 0x295a0cdcbd30dd1 0x295e26284cb0782) (w 0x2f4e1e483c70ca1 0x1e2a65fc1210f51 0xadc1774cc1852e 0x249437d842c9987)))) (q (q (q (w 0x331e189864c998b 0x28ae256812b1455 0x1ee4006800f0f55 0x1da23d5c7b90012) (w 0x228c007800d0012 0x3c00481e08f73 0x34004880c9993 0x20ca665c873001e)) (q (w 0x1f52666c875040e 0x6dc4988ccf82aa 0x334e2c48b8099a3 0xc9c12381550fb5) (w 0x334434886c9064a 0x335e29e889299ab 0x2eda667c169199d 0x1f443d4cd98c8a))) (q (q (w 0x42c07c87b299b7 0x20bc123883e99bb 0x338607884c499bf 0x1ebc671c4e31201) (w 0x338c3e04ce58032 0x5a43e24ce78032 0x3ec4254ce982be 0x20d2675c7af0fd2)) (q (w 0x337666e87ad01f6 0x33b610380f90f75 0x1c0a677c9ab1539 0x227c006800f0012) (w 0x28a60078a28913f 0x3e403c8207124d 0x1ebc3c988530fd2 0x27c64f8865c99e3)))))))) (q (q (q (q (q (q (q (w 0x33ce4228207116d 0x273267ac45b0bf1 0xf344624cf78906 0xf1c4624cf98786) (w 0xfd43074cfb877e 0x185c2b580cf03c6 0x129c40e8cbb118a 0x294c67c838717b6)) (q (w 0x33e62418a8519ee 0x23ee60b808b11f5 0x10b2412c5311049 0xbc267ec38f0116) (w 0x1d5c2624cff8216 0x159430d89fa9a03 0x19c4397863f05da 0x93c53749fb91ce))) (q (q (w 0x340e14a836694df 0xbca2fac45b0be9 0xc1c0984d05856a 0x341e0058005061e) (w 0x342614980791371 0x192255fcabf10fd 0x22c2685c55b0aae 0xa1449a883f040e)) (q (w 0x343e11782a49a1b 0x344618783111995 0x10aa689c0cf0989 0x1b2c2804d15871e) (w 0x345e58d87d28d97 0x6da68cc88312be 0x1fba68dc16900f2 0x6433c4d1d80f2)))) (q (q (q (w 0x2a7a690c6d31a3f 0xd3c3344a9f89be 0x1d421d4d2386a2 0x277e04989de9a4b) (w 0x30aa693c73f0b51 0xfcc55a4d2987ea 0x23c1fa84389a57 0x34be0b2865e9a5b)) (q (w 0x1972698c5890c95 0x149457f4c25984a 0x34d61f585bc9a67 0xfbc2de4d378b9a) (w 0x208424543ef8b9a 0xb0c4814d398c32 0x41c32f4d3b8032 0xd541ab86689a7b))) (q (q (w 0x350623984fe9a7f 0x2c6a6a1c58d1861 0x28026a2c5d7165e 0x11240cd4a018c36) (w 0x351e5978a2e8337 0x1de257fc01915fd 0x352e1a08d498032 0x1df224ac4950c49)) (q (w 0x55419346258032 0x353e00c865c9a9b 0x199a6a8c16d155d 0x22c3544345868a) (w 0x15a412385409aa7 0x43400b801f050e 0xad461f869f0cfe 0xbb41788973055a))))) (q (q (q (q (w 0xedc2c342ad840e 0xe1a2c3c5650ad2 0x35562fb89d90836 0x34ba6abc1ff05d9) (w 0x35663338d2f82c2 0x288269ec1011a79 0x3c41784a21848e 0x181424a86089ab7)) (q (w 0x35762a28330892b 0x262403f8ce30559 0xa1c1408017051e 0x1cbc17682f1063a) (w 0x19743bf898d0d8a 0x2a22156c33f040e 0x43443684e308b6 0x1e6433f807f0106))) (q (q (w 0xa3c61f89891112 0xa0400b82950526 0xbc415a831d050e 0x203c440885f05da) (w 0x15ca15ac33d067e 0x28062a286151402 0x13c2e482951269 0x221c2d785a9080e)) (q (w 0xaac18e89891402 0x2204337874b10be 0x280619e880f067e 0x220c2a28b551635) (w 0x212c57f83410fa6 0x2abc0298bb899c7 0x338c44382470b5e 0x1a7c0fd8a011562)))) (q (q (q (w 0x8140ff81e70cce 0x1b1447382b503fa 0x1dfc39e86dd131a 0xcfc2fe877d0cba) (w 0x22341568885067a 0x212c41a801915fe 0x7ee42f8881101e 0x11c433582451aa1)) (q (w 0x1814304861d0182 0xad6372877d0eba 0x34ec4918c410b59 0x434335813900a6) (w 0x91c5578d2f017a 0x1a7c3a582b50a7e 0x79c333866f0d06 0x1b144b98d57040a))) (q (q (w 0x1974558873d0dba 0x7ec44582b70efa 0x203c440885f055a 0xcf419f8019106a) (w 0x4e6446884b15fe 0x22240fdc29515e9 0x2bc42a385cb055b 0x189c62a85190a2e)) (q (w 0x222a15ac55d0032 0x197436282b512e6 0x1f4c19d8019040e 0x32543a042b58682) (w 0x151426688871406 0x163c57886490a76 0x170c28c8b1b0a2e 0x64441862718aa)))))) (q (q (q (q (q (w 0x145c43f4471910a 0x5ac55f468382da 0x91c55786830cd6 0x1a7c3b384950a7e) (w 0x7fc0f386670cde 0x1d743628973040a 0x222c15b877d0cba 0x220442f82b508e2)) (q (w 0xcfc19d8019101e 0x18e41a087d3067a 0x20d44258aff0272 0xad65478a3e8273) (w 0x79c29f861f0c09 0xb3430a453f8e52 0x21403f866a8d07 0x1b9606b82cc8d3f))) (q (q (w 0x1fba3a0c5cb0bed 0x125c1354a0199ba 0x12846aa426b8cde 0x29162a28a44957f) (w 0x170450e80610ea5 0xc1c185866880c3 0xde438784e495e3 0x99c13985bc86f3)) (q (w 0x17e42ec8b8889cb 0x117420545d98bee 0xc922ecc5d90817 0xa7c334470f848e) (w 0x1b40594b898542 0xba4172865a9773 0xb0c6058a88992b 0x19e43b586d3111a)))) (q (q (q (w 0x44c4a94c0b8032 0x326c1e68bba92a7 0xf3458d4bbb8d46 0x1932671c6a31936) (w 0x2e5c319859d079a 0x35461448af49a77 0x220c6a8877b1861 0x9bc658477b8b96)) (q (w 0x8bc6508d558cd2 0xd926abc5cb192a 0x10fc5d8833b12ba 0x355c4aec741165e) (w 0x1dee44185cb0ef6 0xab211bc2371591 0x1de23bdc0190ef6 0x18bc32d8ac98676))) (q (q (w 0x15245ab8a269aaf 0x7d44e882891aae 0x172c00c888303e2 0x2b2600c8ac896af) (w 0x8cc6abcc891295 0xc0a6afc0190cd2 0x2634078828503fa 0x1fbc03c865d13aa)) (q (w 0x2edc3cc860d06be 0x99c137829f144e 0x4e400c82891abe 0x2ec458d83588c1b) (w 0x1d044e88b2f03de 0x172c3bd88830c1a 0x9a4658460d96ae 0x289c2dc806504aa))))) (q (q (q (q (w 0x172c5ab860d0a92 0x1dee2a28b3c8c1b 0x1c441948ad90a01 0xd041b386d30d8e) (w 0x2c6c43f8a6d0fa6 0x28fa363c883145e 0xa8c3638a6d88be 0x1d02363c5cb0512)) (q (w 0x7c40fa86c71912 0x2ec2363c0191096 0x350c597866904d2 0x220c65089a30e82) (w 0x2a3c68c49a38b96 0x1634114894b087e 0x355414480191096 0x1a5c43649a39346))) (q (q (w 0x2b24149879908b6 0x1f4c1af87ef02aa 0x350c5978bb11a7e 0x183436389a30e82) (w 0x4e442588830b96 0x6457a460d8032 0x2224363c2950d2f 0xf4a306c60d1347)) (q (w 0x165c022843f099a 0x19a45be8533165a 0x220c32d862f1636 0x1fba022c6790e36) (w 0x2b6603c8ac986be 0xfc11d85eb0169 0x2b643cc82a1039a 0xcec03a81fd008a)))) (q (q (q (w 0x1de449a82810fa6 0x19744c68247183a 0x11609c83091096 0x18fc32184970c45) (w 0x15ec64485f8892f 0xcf43378767092e 0x114144828b06ca 0x203c4408669043a)) (q (w 0x212c33c876b0da6 0x2b643cc40458bfa 0x2744144829f126a 0x4e444181ef0bae) (w 0x17ae425865d131a 0x11609c8b3d0089 0x1b7a56ccb1f0b91 0x158c4368491071a))) (q (q (w 0x116c22e83870e8e 0x2cbc3cc85c90af6 0xa4c14585f30bee 0x170c2038af50512) (w 0x222c29e8a030b5e 0x177460585eb008a 0x2234441888110be 0x1df439e8885048e)) (q (w 0x212c00c877f0e5e 0x222414a8938808b 0x642a38679008a 0x101c2e44045910e) (w 0x1cf450185af071b 0x280c57e87428bd7 0x17cc2b985c30a76 0x17e23a1c58d0422))))))) (q (q (q (q (q (q (w 0x345a58fc58b08be 0x5545644b3d8682 0x2c6c09c884b0fa6 0x212c12388830652) (w 0x197433b8b3d163e 0xa241498799163e 0x221c00c88830d2e 0x183415680451096)) (q (w 0x9bc3a040458032 0x1a8c29a8af1087e 0x25ac36d84cd12b2 0x4e462a833b06ce) (w 0x99c6a242ad8b96 0x1941a082550fa6 0x152451385b90ef2 0x172c4258883055a))) (q (q (w 0xab4144895c855b 0x2bc2156c8830b96 0x220c3138ce3176e 0x101c1008ad88c1b) (w 0x25bc50185af0502 0x14f43be87810e7a 0xcf43e9860d1116 0x1de419d833f0682)) (q (w 0x177409c880f1102 0x2522100c84b048e 0x252642589a10556 0x19bc203874b0b91) (w 0xac44aeca030b5e 0x14f43be8a210e7a 0x203c44089491116 0xa3c42582470bba)))) (q (q (q (w 0x1df24a4c2010516 0x1d2c445853d0bd6 0xcf43e9866f0c1a 0xa2c4a4833b0682) (w 0x151c1238201051e 0x220444282ad110e 0x177409c884b101e 0x8042c48d568403)) (q (w 0x175c3a18668855b 0x212c3bc8289190e 0x221c09c8589172e 0x175c5968bf08bd7) (w 0x150c56585710cd2 0xcec1a087d308e2 0x16245cb82ad0bd6 0x6442582010aba))) (q (q (w 0x11602289a30272 0x176a100c2950ef1 0x29b458d42ad8c66 0x1df439e85ae88e3) (w 0x7469745eb8a7a 0x22c14381b713aa 0x1e044b78925132a 0x19bc39c85868c1b)) (q (w 0x252604589308e87 0x2e9a4d1c69f188d 0xf6c51a4ac98592 0x2bc62c68cf4946b) (w 0x210259ec66b188d 0x19725abcc490b2a 0x259c2a545c58b8a 0x13344b549678216))))) (q (q (q (q (w 0xd2e367834a974f 0xe3c36646cf85aa 0x9d41378c8697e3 0x1344221899284eb) (w 0x11143d0438b8716 0x13da54cca990f2e 0x193432584a1079a 0x165415085f8879b)) (q (w 0x24343f34c0b88b6 0x337407f87a8921b 0x22c0dc4ca1895a 0x33260068cc89a2f) (w 0x3466319830f0c99 0x13fa69ac5d11a69 0x16e269fc715095e 0x262a55ecabd1782))) (q (q (w 0x8a45c0498b840e 0x101404289629783 0x1404634846f0926 0x26ac1dc891f09fe) (w 0x1df45be865d1202 0xa843bb496382ae 0x34fc57d4d45853e 0x28a269fc901124a)) (q (w 0x29cc34a4a299156 0x119e2bd84669aab 0x305a55dc2951575 0x178a55dcabb0e42) (w 0x305a2f1cc170e42 0x248a390c4451826 0x355e60b8c1392b6 0x21926afc65f0e89)))) (q (q (q (w 0x35861b788610dfe 0xd9437483470cdd 0x359626c88109ac7 0x34fa6b3c91f18d1) (w 0x57c3e84d6982d2 0x26545eb4d6b90de 0x6dc19085c49adb 0xc8414145c59ada)) (q (w 0x35c62c486509adf 0x33fa6b9c99518d1 0xa7c5dc497b92f6 0x35d64bd83689773) (w 0x2df44d584050a01 0xcec59a4d778efa 0x3a44ec84f4966b 0x35e60b4882e89eb))) (q (q (w 0x22f20a2c0e70289 0x219c59e4a0d941a 0x17e259ec295114a 0xb541764d7b8b1a) (w 0x2e826bfc34b1afb 0x1a0408743098612 0x36061a087889743 0x360e2e9835718a9)) (q (w 0x30fc0db83210c19 0x22c5eb85c5132a 0xa8457845c5867a 0xbce4fc82f28c1b) (w 0x5ba4fcc2b71559 0x21020b7c6650d12 0x44c3794689982e 0x14041ee84fe95e3)))))) (q (q (q (q (q (w 0xc3c315864c87bb 0x361e26986429b0b 0x2ec26c4c38f0ad1 0x30c43a085cb0792) (w 0xc442c8864a9b17 0xd5c1aa8a369b1b 0x24007872286af 0x11ac3044d8f801a)) (q (w 0x21844844d91856e 0x24226c9c88f1026 0x365641188a510ce 0x5ae0b5816d0cd5) (w 0xcaa0b6c3510eed 0x1754577432b848e 0x59c1f085029b2f 0x366e1338cc89b33))) (q (q (w 0x367642a8a9d0f99 0x1c5a6cfc20718f5 0x1e7a38bca9d1ace 0x359e42a87f91a36) (w 0x214c42b8cb710b5 0x368e4b08c689b43 0x34e2660ccc10ff5 0x24d443b4da58eee)) (q (w 0x91c45c4da79092 0x22c3f44da990ae 0x1c9c42b4dab9092 0x359e6b388948e4f) (w 0x36b63ec853d1405 0x1ed43d789490f51 0x13544804daf8f62 0x3c6598da49b63)))) (q (q (q (w 0x3400488149b4b 0x229c6c74db3801e 0x36d61c788b29b1f 0x36de3d884e310f9) (w 0x36e642b8949112d 0x216a6d9c8911b65 0xc1c60f4dbb89c6 0x30d41368b329b7b)) (q (w 0x36ee6dd87ae9b7f 0x14d46db844511ad 0x12a40754dc18a66 0xfcc37640eb835a) (w 0x370e3bb89a08953 0x1a8c625859909ed 0xe3c4d945999936 0x37162e58c9e9367))) (q (q (w 0x26ca6e3ca1d194d 0x111448149b38116 0x36ec55087a69b93 0x25a420885f69b97) (w 0x30142644dcd9052 0x1e6c0b487929b9f 0x37460dc81b500f2 0x7926e9c38109f1)) (q (w 0x225a6eac127025e 0x373a6ebc8571262 0x25a26e7c3a312fa 0xa445768b231a52) (w 0x25f45de8c051222 0xa4664e855d0746 0x2fd2488c55d1b9d 0x13225fac71b088e))))) (q (q (q (q (w 0x94c2e04c058746 0x340048cb4993b 0x36ac0b4886e996b 0x34a60dc81b50116) (w 0x131426583c109f1 0x245e1d1891689f3 0x21326e7c3d3070d 0x288a6ecc7cd02ae)) (q (w 0xcc10d4a238afa 0x216c51088bc9bb7 0x377e34f86b89bbb 0x1f524f8c50b13e1) (w 0x5226f0caa111b6 0x1354444449f893e 0x28d43e84de38f7e 0x216a51ac7d50fb6))) (q (q (w 0x272467b4de599ca 0x11a6f3c483030a 0x37a605680b30796 0x32ba66dccdb0f45) (w 0x9dc20f4caf8472 0x28ae08d8a2a883f 0x328267cc55719f1 0xd4c1ab4ca185d6)) (q (w 0x34562968d1486af 0x36626f5c51f1851 0x14b467e4d998a56 0x2a7e2918a9e8a5b) (w 0x32c24e8cc9713a1 0x14bc5084cb183ea 0x28462a88ad88a5f 0x2d924e5cc971395)))) (q (q (q (w 0x148c47d45258a4a 0x23ee0ed89888a47 0x27ba2ecc1f70bb1 0x147c6d145318a62) (w 0x27be2948cc49313 0x66228fc51f12c5 0x14ac68d41998a52 0x258e64b8abe8a57)) (q (w 0xf722ecc29f0bb1 0x111c21443dd8a52 0x2afe1be8c748a53 0x1cc256cc48d07fd) (w 0x3322398cb13005a 0x36b43ed426d84da 0x7e45174b658fbe 0x2ab40af87da98eb))) (q (q (w 0xa5c3cf4cc59442 0x225267ec2471b52 0x212a662ca21198a 0x1db442d484b89a6) (w 0x244411682909a37 0xe1a148cbbd1466 0x13345874b47968e 0x1e4c03c8c68961f)) (q (w 0x8325dec84d0f9a 0x1a6c35a86a50002 0x1544501400183b6 0xb5410f80010a9a) (w 0xcac194828704c6 0x1cf44b78247126a 0x5a434886950d92 0x83649b87f88003)))))))))) (q (q (q (q (w 0x154633484d31949 0x1a4646084d31111 0x66234dc84b10b5 0x57e0af8c1712ca) (w 0x2522352cbbd0fd1 0x13e235ac08b0002 0xb2409386170946 0x73a364c48717be)) (q (w 0x24de05a80b100d6 0x263a4b2c2950501 0x4844a9498f872e 0x46608c8af092a7) (w 0x2b0e28684651585 0x2f72578cbfb0bd1 0x10458d4bbd811e 0x134c262804497f7))) (q (q (w 0x2cf44f84ca5899a 0xca416a80bf067e 0x208c45c8da90656 0x197433b88a510ce) (w 0x2ef24f8c85702d2 0x2143d089f11912 0x1a64498852b10f2 0x12442b88971b72)) (q (w 0x309259ec925132a 0x6dc1a08c1d04fa 0x2cf428b8a0f0fba 0x24944ca835f0ff6) (w 0x7ec459835b10ae 0x168c1f28ae0967b 0x21403f8d7713e2 0x36e434c893102d2)))) (q (q (q (w 0x208c44b835f0ff6 0x1c544ca80b910ae 0x121465243e5924a 0x134c46b869112a6) (w 0x2cf439183e51202 0xf960fd88b306b6 0x3c40908dcb0f51 0x36ec46d8b0893e3)) (q (w 0x2cf607881210f52 0x2ba612c4790c2d 0xd046994c898082 0xf940fd88c09b47) (w 0x36b628b87e087cb 0x2c3c27f4db982aa 0x2c3e49287151202 0x22326e5cafb01e2))) (q (w 0xcf415f4d3f9a7e 0x1f263e483189bdb 0x123c1be84991931 0x76c0ee86089933) (w 0x1bdf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,95),(16,515043509127709532471063355532),(33,954875282531164297),(34,14362820694),(43,1058472916629209118),(48,71032804635591001771688075),(49,114363102093451),(52,5760867886269935744369492626636810),(61,1288072926217846801),(79,113260302041231),(80,9187568539678377894089),(83,1121528813870399654),(85,166037463367722),(99,916177787583101432530488442964),(100,116560246309013),(109,1121528809910419486),(110,134156593750204),(117,465519862336850895076083253388),(119,127008760782983),(140,6752197464743073595422),(148,114363102503054),(156,117660227911766),(162,55617266144289887205113992),(168,123615100178952994481725446),(173,13651113095330943262770),(175,4169446095851568455709),(181,122407096840672632358789126),(182,8412566580757546819752),(183,1338782645162543749576811622776838),(199,8043492070650799120522),(200,981886983952629915),(201,972895730301067431),(203,8043492043707663343646),(204,1558304301049831450),(205,2292159898610926742703633380810786),(210,8523422700980246069390),(217,360305014364880910),(221,1040450824827379878),(223,1049465171377447046),(224,8523413693780991590534),(233,176475307655206),(234,80273610948643),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,124804368777350),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(253,925790),(256,7584071740),(262,91282533294887394091450382),(267,100066833784966),(268,126456253825191),(269,126455112851590),(272,7302553858654636807934968194465862),(275,972895730300936330),(283,1040455771153162409),(294,10994736881380184383498),(296,1058466322915647630),(298,102266125508746),(299,1049464072201494678),(300,128654404575370),(304,901329760518984575619112189995),(309,289712427268387664956875931682),(310,1067478468093370536),(314,1121528813870096557),(326,4243233078744483151910),(328,74962330121229603585056975),(339,16107577488),(340,136349643120727),(342,9187559541273404022956),(346,1085497268072161446),(350,11289668611578937106450),(351,11289920813158069854226),(352,2312442300355490579888528234397714),(353,136353804386393),(358,837769598330101906),(359,1089971177462849682),(360,1089973376486105234),(363,5050894460773731803735194545209366),(368,711652312129151006),(377,2029367051181713702926),(379,837771247530205330),(382,9187577545775973195927),(383,1094498968695120058),(384,134704335896755),(388,65288746528717261354746001),(394,136351858475181),(395,136351858475160),(396,2621457),(405,11585037213481465954335),(408,1121529913650462902),(418,960671695881713977011655163933),(421,247606446115881701997610811420),(427,103915124400186),(444,2434136767347830231678982132613144),(453,47834058006550),(454,1639371844329496620),(457,2332739578539236703331272805072930),(458,12027736550504451858438),(464,133605830836307),(486,1121530461996646552),(494,7017998479299016757760075512365062),(497,12175256455500821782538),(498,9150666050926625734750),(499,12175328519691929477130),(503,1085496717511073962),(504,1053967121804583059),(511,8634062630277010899082),(517,1085492868750647441),(521,1058470171944542378),(524,435806883542358030672054009992),(527,130302598029450),(531,1504246261309063238),(560,130307765969102),(563,132502963167313),(566,12618090908207934595091),(568,8892393620048958431377),(569,282280555275775397087943393298),(570,12470512453668838203410),(582,133055269986450),(586,112443752355270242096021554),(587,13873626949019069382708),(591,65289853522526062416937096),(596,8670987648569691291786),(622,963883580156223566),(626,129206173704365),(634,614091105273031192835504939157),(636,9150553451042148909206),(645,255045873673483131460744527882),(655,34760307072599182939512861),(656,1504258906229694481),(657,62127708823574),(658,43982545698838),(659,12618090910408166268950),(660,12322848423038628798478),(661,1288079525166702609),(662,12322888959833657655327),(663,391843407506694158),(664,5301854230),(668,1400676115538296870),(671,549957784193497929607120731413282958934050),(672,194621209395299),(673,16242262243),(675,15705358563),(676,16242229475),(677,1288077325875011610),(680,9150548929847785488473),(705,118211527385238),(706,13282160193960348811304),(707,891425031574052344718489354278),(716,75264598406561664846864536),(717,1117024664621465768),(718,1080992019110232232),(719,175925820260381),(720,1117024664621220008),(735,129207784546474),(738,247616420528719833526010396703),(739,3375164),(740,1639371844329504812),(748,1121528812594897041),(749,1099010266178748588),(753,62129655578703),(757,4243233078744483184682),(762,8892393620597305114769),(768,11437508310083813433366),(769,13651113095330339184727),(771,1878064824006098994),(774,1085494517682217105),(775,8597218685024632193230),(785,1675403390463148084),(786,416),(795,136355885498548),(798,13872496542763753201752),(803,131957033476281),(807,9187577554574280941721),(814,3539038),(815,14351864145614343323654),(816,8486466158039661658246),(817,14499438098204019736582),(818,14647012050793696149510),(819,14315123789751604543522),(820,963869287847886934),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,3023169),(826,28791414878),(827,3547451),(828,3383390),(830,4169432579003291844622),(831,3186967),(833,73753441132027985081565330),(834,3514649),(835,3547417),(836,1585399022444208182),(837,4908912642396202648349303235002568),(838,3514653),(839,3383583),(840,1117024663345430617),(843,48),(844,423388396711567382),(845,1117010367815032890),(846,14794739135668052885538),(847,14942159955973921456143),(848,3187015),(849,136905506881720),(850,86446239720618525935665210),(852,32988570402830),(853,270248416456818714),(854,71032730763035317487394954),(855,2482270),(856,8634058125027780444298),(857,1098998170074448028),(858,282282671486287056044932120607),(861,3383607),(862,75264561540079722029277330),(863,7674777888648294695046),(864,136904567341208),(866,3547447),(867,113),(868,9150679553479170785427),(869,28413114401664562478006298),(870,1612345298024710199),(871,247606446115877198397983440924),(872,80273610948675),(874,75264044968212307621019794),(878,3547457),(879,14647165200672710262850),(880,2028448957264014187361744988487686),(881,3318091),(882,950361788171845811),(883,14942313105852063088706),(884,15052993570294320398402),(885,80273610948709),(886,1058470170803519626),(887,3187019),(889,711649014735487006),(890,129207784661197),(891,3023183),(892,3481935),(893,3514703),(895,58829979664463),(897,1035908187906162790),(898,12507189738243388162054),(899,3383639),(900,3449175),(901,3514711),(903,1414189110893436978),(904,3383643),(905,2842911),(906,3514715),(907,3948013102772724670478),(908,1089951383434608754),(912,62129386938416),(913,1080944184179867760),(915,1080966174814453809),(917,8634058129426230091926),(918,62126098268182),(919,3449191),(920,73148055835457595490033799),(921,8523422700980582056135),(923,2271889873848535090615370251567138),(925,3383659),(926,3416427),(927,3481963),(928,132506923434160),(929,487304290122605574901487157182466651111458),(934,1116972981198831736),(937,8412701699742960402574),(938,1040450824424702118),(939,98416425255046),(940,8412701700842472407194),(941,3383667),(942,3416435),(943,3449203),(944,968391031765778567),(948,1053922586415644778),(950,66527433572440),(951,1878064273109434418),(953,114363101438023),(954,1080977172481056822),(955,1026919683100868776),(956,6308724784),(957,1094503917570941109),(958,3407966),(959,3440734),(960,3473502),(961,4243215057748501389391),(962,21475319837),(967,2454431560583041301546289728946210),(979,1116978479696125980),(981,810742502202212376),(988,1053941280395296874),(996,770065),(1010,16175169712),(1025,819735405792378934),(1027,837749804301860922),(1028,8486488679886492393677),(1030,927821796849270862),(1032,14315123807345938333762),(1034,981864992377716826),(1035,74962293182703809416765640),(1036,125903880405126),(1038,16309305557),(1040,133605831123122),(1042,2914918868503522131982),(1044,70730683825120790760251596),(1046,8634058125577939419334),(1061,963872582959571002),(1103,1035926881885814886),(1122,1094495120471548102),(1123,15302598865),(1124,113813011112078),(1125,75263159357832243644145800),(1126,3383655),(1127,2629919),(1128,1040449725315760270),(1129,1117019161626460249),(1130,1035930179346415677),(1131,1117024659184681049),(1132,972895731106373811),(1133,1288079525166702614),(1134,86447346669393529881427990),(1135,770202407363797126),(1136,1058459725644046478),(1137,3547184),(1138,2351152),(1139,3449209),(1140,3088705),(1141,66528238960688),(1142,1094503917638443206),(1143,1026940026482163865),(1144,3383599),(1145,4464621029226761625617),(1146,544999332895195216),(1147,193519952723999),(1148,2892063),(1149,2028404386284037923462673126735878),(1150,4464634540572782411798),(1151,66528238878808),(1152,770136),(1153,6308954192),(1154,1630427866859126826),(1155,1080950781651853342),(1156,2028448957264014187371642338213922),(1157,3481959),(1158,927841589400092687),(1159,3221569574),(1160,74962256293718162583183510),(1161,972895730972352647),(1162,8412692696942356586638),(1163,69823878775441777262977166),(1164,8966135548799832473746),(1165,1026937277300465809),(1166,8412670174545636294795),(1167,3547423),(1168,1360143716006101034),(1169,2621553),(1170,3506270),(1171,3468204079532310970382),(1172,1080949679992578107),(1173,114363101405199),(1174,8412683683694915035271),(1175,1035947225669755014),(1176,1288079525166702606),(1177,70730204160228680669446282),(1178,1360145915297792014),(1179,515036254908636992201424986248),(1180,3375152),(1181,1094477525801844870),(1182,8043712770668483002454),(1183,72846267160992591470190726),(1184,1288059732078305294),(1185,837771247731761298),(1186,16375980203),(1187,29922832695026112912244742),(1188,1288079526509109279),(1189,132506923630800),(1190,1121523864993988761),(1191,136905506832562),(1192,1121530463808848073),(1193,6752197464743073595478),(1194,64987179116067311202762888),(1195,55314591967526261657600136),(1196,3514721),(1197,2892097),(1198,492747478663925329136632426847865212829730),(1199,423382349397753885),(1200,19261014096),(1201,132505715474608),(1202,166033839439910),(1203,391843407506694170),(1204,1040449725382910154),(1205,51682952577072),(1206,1040445877024710791),(1207,3481903),(1208,176474837794830),(1209,1396179110363324454),(1210,1121528814205796553),(1211,7822338331537795268742),(1212,1085481323139809415),(1213,1445703312833036319),(1214,125908511481958),(1215,157783609884694),(1216,2810143),(1217,391851652568793113),(1218,9187573055923462799573),(1219,396360749754302486),(1220,409871548636438542),(1221,463922442357047310),(1222,3547439),(1223,8412701704141678436551),(1224,1117010367546597430),(1225,396364601333694486),(1226,3514655),(1227,1876156),(1228,16309330098),(1229,66196621669722373959630960),(1230,194067023839246),(1231,716156463526002742),(1232,136905506963634),(1233,247607957051781775102520213519),(1234,32988570370062),(1235,3383631),(1236,2892111),(1237,3416411),(1238,136905507012824),(1239,2744607),(1240,132505111470256),(1241,3800425643785433899033),(1242,8929260079443331440723),(1243,1089973374874959933),(1244,423364755332448270),(1245,8486470663288824971398),(1246,8633787858466026315806),(1247,9187577560622870356153),(1248,1094498968963571890),(1249,118211795427475),(1250,1094498968963571893),(1251,73450582456316567458594962),(1252,16309330130),(1253,72846340956976084891861126),(1254,8412701704141543784598),(1255,132505111175335),(1256,9150670557827942449320),(1257,8486340030308973068315),(1258,51679127060494),(1259,16711983288),(1260,132505715417264),(1261,3481969),(1262,129206173802669),(1263,1040445877024596103),(1264,3221536782),(1265,11878613030),(1266,101716705247376),(1267,113260302041103),(1268,128107534688406),(1269,264949393987766173110248816646),(1270,1035947773277192231),(1271,409871001766641678),(1272,389324238186601568388069992672871293067288),(1273,188574365188184),(1274,113812742193233),(1275,7600896314770914394139),(1276,4243174508307478405146),(1277,127248408177052279909048358),(1278,2028404384168011861222355525255174),(1279,8966158070098450620623),(1280,7896026205551489368087),(1281,1630362445917470779),(1282,1360145915297710094),(1283,936862532081139847),(1284,2621629),(1285,2580540),(1286,1117021362931564587),(1287,8855274911783164182555),(1288,33853944681719847509622818),(1289,6774919088359350094984720541106190),(1290,1085492868750647503),(1291,11585073225236054728730),(1292,129207784136843),(1293,1058466322848465038),(1294,129207784038539),(1295,202317723697256),(1296,481936841202163762),(1297,1657391190909968401),(1298,1693419987928932440),(1299,132506923581610),(1300,1089970077414260850),(1301,968361341193633816),(1302,13651108582383788974135),(1303,15302615240),(1304,1040455772025569414),(1305,1040455773166624934),(1306,896339318646771018263444283420),(1307,837768498281513018),(1308,133055538421906),(1309,13355960682153647882282),(1310,810742502202261534),(1311,1085497268072218825),(1312,1117025764334076084),(1313,170431214968882),(1314,73450914551752541345202310),(1315,1094503917571063974),(1316,1094503917638443174),(1317,1117025764266959021),(1318,1058466323049865370),(1319,16107307057),(1320,119861130453138),(1321,1094495120404332698),(1322,118211594215559),(1323,1026938926634991766),(1324,1026938926635032726),(1325,986401573326790715),(1326,74962293209726508034818248),(1327,968389382498336903),(1328,1026940026280837319),(1329,125358487199944),(1330,1693419988130127897),(1331,833265998635532440),(1332,75264635363109006095352008),(1333,1914089222441615402),(1334,1085497268072161425),(1335,129207784399021),(1336,1094495120471548054),(1337,1914091971287842864),(1338,133605831172309),(1339,1058466322915647686),(1340,1121530462063894697),(1341,136905573990569),(1342,118211594494102),(1343,30239925600278),(1344,819734300642762767),(1345,923334690366144648),(1346,120410617782426),(1347,1288077324264357913),(1348,13873392827815452155992),(1349,51683154083866),(1350,119311374590104),(1351,127007620407462),(1352,1099011915513651410),(1353,3468235611326772330510),(1354,7505387856700126030729720984199195),(1355,62871485144761566481203340),(1356,131955220938833),(1357,1121528813870252208),(1358,12765628834200219279389),(1359,193522167308361),(1360,10551960980964509982742),(1361,564565645462391544464620978314),(1362,1040449725517127830),(1363,7674777888648898789520),(1364,129207784562893),(1365,193522167431193),(1366,423371354281492506),(1367,423370803921633306),(1368,51680737902614),(1369,118761685926023),(1370,114363102478471),(1371,8486475169637500305608),(1372,8486466158589753508040),(1373,7584186447),(1374,8670996659617572446408),(1375,117112015798416),(1376,13208413754460270772294),(1377,66196141802112751541870614),(1378,1121523315976634537),(1379,1094503917571219657),(1380,1094498968963309715),(1381,1121523315976364201),(1382,1121529913046130869),(1383,8560329705974331457736),(1384,1040455772629557383),(1385,1121530463808970968),(1386,936862535235461255),(1387,136905506963666),(1388,599233709255209296722970951818),(1389,972895731106103367),(1390,9187573055373639614631),(1391,1121529911972389045),(1392,1558295503815794719),(1393,3468348217263260950545),(1394,1058466323049701515),(1395,1612416766616289350),(1396,1396163716932059167),(1397,8671001163217602461900),(1398,1040450275608510671),(1399,1121528814205984976),(1400,4169432586702557937712),(1401,128654404575375),(1402,770096),(1403,66528037625944),(1404,1085497266528002136),(1405,51679127093270),(1406,3547196),(1407,60),(1408,69521130771167260804972683),(1409,579425459663930110651060027592),(1410,91819019985034),(1411,8892389113699881304268),(1412,1117012564556595289),(1413,6308716573),(1414,2068998919981883390543564107759622),(1415,968356389565718554),(1416,62129386946608),(1417,118211594018951),(1418,118761685827667),(1419,129758144512205),(1420,972895731106177177),(1421,15302459549),(1422,1666456664415027250),(1423,1085494517279621265),(1424,8929206035155875692742),(1425,8929264583050610270409),(1426,1085494518957662409),(1427,1121523315976626377),(1428,1040450275608436886),(1429,8966203116541158547657),(1430,132506990485703),(1431,132506990485680),(1432,8412683683694915084441),(1433,1094504467595583690),(1434,12685025374),(1435,133605831139541),(1436,1044962121573015718),(1437,133605830860978),(1438,47524931426699291824819368520814632984),(1439,127558852591715),(1440,1085496717980950733),(1441,62871706699349633019265160),(1442,932325396946477086),(1443,69823878770938177635631308),(1444,21542715480),(1445,66526762205209),(1446,2891836),(1447,8892371093253520957623),(1448,1040456872946753735),(1449,8966104026352293486731),(1450,127008761258150),(1451,75264229273503114548084790),(1452,136126905305401921187107603790487418429446),(1453,8707921672962785788107),(1454,8966180598543021719758),(1455,1040450275608019079),(1456,972895730502123655),(1457,1085496717242679497),(1458,896341737088814144271556239388),(1459,132506923507913),(1460,170436315242518),(1461,133605830910133),(1462,601710194387003692096840892604),(1463,1121528814205788361),(1464,1121529912375042229),(1465,1089990971021205705),(1466,118761684885527),(1467,125359024046237),(1468,1040450275608092807),(1469,972895730300870791),(1470,770128),(1471,7584071759),(1472,1044962122311057576),(1473,1121523315238314134),(1474,1121523866068074712),(1475,1085496717980852429),(1476,8892294512816187121750),(1477,1121521666105204940),(1478,1121523315976560841),(1479,1040450275608289415),(1480,8560329705974532849870),(1481,1121521666105114777),(1482,1121528813870399704),(1483,136904768413877),(1484,522480785271013458),(1485,9187523510829668040857),(1486,1121523865061089449),(1487,1121528814138753193),(1488,118477903405421912725274630),(1489,97318256050320),(1490,1085487371528036553),(1491,119303320338480),(1492,8892393620597372199057),(1493,12416606363),(1494,10551960978765486702617),(1495,1121521666239439063),(1496,1062974870412394684),(1497,1121529911972421813),(1498,75264598451599862023159995),(1499,134156593365165),(1500,72845455256526777952116878),(1501,9187573055373639614641),(1502,1058460275534078091),(1503,8486479672687237652682),(1504,8560329705972183736487),(1505,1288077325875011598),(1506,1121528264047395029),(1507,136905104359640),(1508,8929206035155875651785),(1509,936862535503929483),(1510,1058470171206344843),(1511,1085492869220409551),(1512,119860459282588),(1513,136903225057464),(1514,13208413748962376736809),(1515,3506207),(1516,132506923630673),(1517,125358889853128),(1518,1058460275534053515),(1519,1094493471136735379),(1520,1121529913046376658),(1521,1094495119531794579),(1522,9187564043225576104141),(1523,1058460275534569670),(1524,1085485721589465289),(1525,1094493471136465043),(1526,8671005660219488985293),(1527,1085496718115152076),(1528,13208332681419566997559),(1529,1121528812326559913),(1530,13023824697839591759886),(1531,132506923376816),(1532,1121530463137759433),(1533,1026907036972097673),(1534,13355924648406880313355),(1535,1044962121035997319),(1536,1089990971155439762),(1537,1040450275608486035),(1538,1040450275608486038),(1539,1121523315305160857),(1540,100067437764751),(1541,1121528812259319953),(1542,1067478470241165512),(1543,1121530463137489065),(1544,66528037552216),(1545,2891889),(1546,936862535436583047),(1547,23623245903),(1548,5903674262249538740366),(1549,8966104026902922125513),(1550,51681006321693),(1551,136903694680245),(1552,16376242364),(1553,1121530463204966609),(1554,1099011914171326642),(1555,8892375604000108183752),(1556,12765570287405265018909),(1557,116009685147786),(1558,972895730904776839),(1559,6715331001493094449206),(1560,132506923630768),(1561,9150404803113427607606),(1562,1094503917571096746),(1563,73450730012249808406995078),(1564,8412683685340961161351),(1565,8043600130098720235574),(1566,123615100291544634567647238),(1567,1747451634491203618),(1568,1639371844329545772),(1569,21475319861),(1570,132504909906065),(1571,1819509228529131554),(1572,819754099772031030),(1573,133605831155925),(1574,1094503917571219669),(1575,8412692695292820635663),(1576,981904030141407378),(1577,262466865186225991416331493382),(1578,136905507045564),(1579,71032730812578762820239498),(1580,70427603630808318149271692),(1581,7637771781922016583734),(1582,8486321992267675230262),(1583,601707171482019217629267410998),(1584,1121529913046163637),(1585,132505111339181),(1586,6715330993793694048310),(1587,62871780391747587306209334),(1588,1288079523287638030),(1589,8523422699330979070151),(1590,8523422703179605336263),(1591,170431214968854),(1592,238051180077078),(1593,65289927304997658451706002),(1594,14698479797),(1595,62871780481821228651331718),(1596,837756402579759239),(1597,13208386729564038815782),(1598,8670996655768945770638),(1599,968388282986668167),(1600,1085494518957547689),(1601,8892141388778314014750),(1602,65289410570967669760229521),(1603,1121528814205984944),(1604,62871558931738411075223692),(1605,209),(1606,114912791167120),(1607,136905036882101),(1608,8892393620597372297385),(1609,88),(1610,15839207605),(1611,16175112368),(1612,4908912642396165736843454677401734),(1613,136905507012792),(1614,1058470170803527819),(1615,1062978719843827884),(1616,711652309847171095),(1617,1085481323139948679),(1618,945858186396508249),(1619,8671005660219421343883),(1620,8634098664021563957402),(1621,13355924648408021327914),(1622,6715326496793754263686),(1623,128103306305670),(1624,1117025764669620397),(1625,124806650757288),(1626,1026919682631073959),(1627,1693419988130340967),(1628,1099011914909573335),(1629,1094495120471548039),(1630,1012654900665982928595003260938),(1631,7932924197298468274200),(1632,1080950781651591198),(1633,1396179110363324438),(1634,70730203930485167028133938),(1635,75264635254996223537774744),(1636,1026919682631098536),(1637,927840490828922958),(1638,1035941176207327271),(1639,981870484633411611),(1640,86446239585475346231975950),(1641,9187564043226314096808),(1642,4746623636263194528108324619280398),(1643,8486484121854260568154),(1644,9187564044323275612333),(1645,1089984369185931279),(1646,963870386016215063),(1647,1053944579600334891),(1648,118761685925911),(1649,1121529913180356765),(1650,102264782921786),(1651,133051108499570),(1652,711654509138894875),(1653,7896044219949998620695),(1654,8486186851288941322263),(1655,15385066492666975608861),(1656,4665414770292676692516417655201840),(1657,1117019163639873575),(1658,1085495067438088337),(1659,8966144560948835467414),(1660,1094502817254269082),(1661,1094495120404390089),(1662,72544183090852946040463403),(1663,1396163716931960863),(1664,7969961829223145488518),(1665,21475762236),(1666,11437247068317056942099),(1667,9187311814154826997899),(1668,51679127060497),(1669,16711983320),(1670,91282533493058972573630478),(1671,131953811923116),(1672,9187406391946964574286),(1673,972895731106341011),(1674,12322888959833724805134),(1675,1288081175776321558),(1676,136903694655641),(1677,9150422787271542112314),(1678,963857187447382031),(1679,413),(1680,321),(1681,963874236656844886),(1682,114363102445583),(1683,1914089222441812010),(1684,708167596529302829299073802262),(1685,1058466322915647623),(1686,986402681496150155),(1687,117570471193471488694116358),(1688,1121530463808970936),(1689,491551),(1690,129206509478058),(1691,1085496716705767594),(1692,8966135553199758000274),(1693,75264487744095128357609640),(1694,117570471175457090184601610),(1695,74961296563054194958000154),(1696,470969739345992489083287644380229103992850),(1697,1085496718316142761),(1698,8892357563211104788625),(1699,1085497267870982320),(1700,491568),(1701,3959816221),(1702,11584825526706189361181),(1703,432),(1704,1450078),(1705,355817359132672031),(1706,1292595222710714416),(1707,925775),(1708,16616688732437931716369072554770653190),(1709,170434436194342),(1710,1121529913650503862),(1711,13466420430076284846086),(1712,128657490829379),(1713,53171148280353898930339649655237001245),(1714,117270269065093763763339330),(1715,708172432675303145588157923422),(1716,423388398590844959),(1717,8043708243427744768027),(1718,2351135),(1719,11142108172536653242382),(1720,1121528813870317752),(1721,1932094270001618958),(1722,391843407372533791),(1723,51683154042906),(1724,6863008500583537827867),(1725,1085494517749383337),(1726,1396149423280922662),(1727,51509613228672071488605752456156299292),(1728,702640710801121296),(1729,1121529913650028701),(1730,1121529912375025817),(1731,206716307046487),(1732,13208332681419566997542),(1733,1085496718114914480),(1734,1121530463137374361),(1735,1080962878159519856),(1736,111829881506892948957519927),(1737,539769061058762446553242501160),(1738,594245071879327059109264850984),(1739,1121528813870252237),(1740,12765628834200420605963),(1741,1026919682966642856),(1742,856725236208822013031818412063),(1743,13208386729564038815799),(1744,113648177709826069249294394),(1745,3959676957),(1746,73450656238788712510881960),(1747,91282533384974781815062542),(1748,1080992565912535083),(1749,927843788423381007),(1750,136354139668508),(1751,86446239810705911780147224),(1752,6308945945),(1753,981883686357368922),(1754,8855473044873370263623),(1755,1117005967486820430),(1756,9150571414852989083675),(1757,1116994972370542650),(1758,136903694672053),(1759,1094503917571096749),(1760,12987624852554333225054),(1761,75264598415575460902961320),(1762,1085496717980680364),(1763,8671005666816961405067),(1764,62128715923535),(1765,968325603038322714),(1766,596757829619378413292138127536),(1767,574473094970082798742581854344),(1768,86446239720610825192595478),(1769,1117012018358452376),(1770,1022435325195247754),(1771,86447051521488347440865294),(1772,8043618171433854951451),(1773,126457193234599),(1774,74962034730069012599242802),(1775,11326598117526849339407),(1776,86446239585475346231975958),(1777,1080981568514555993),(1778,136351925338170),(1779,8966104026349407748235),(1780,435805674616520401644369838214),(1781,1558295504352665629),(1782,92487031332919954129707026),(1783,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24025e5c0651795 0xd6c6f8c04509a6 0x1dfc4738a889be7 0x240c21f86790da6) (w 0x2cf26fbc3e51beb 0x28e46524df9825a 0x37cc6fb84e31bf2 0xd6c0058925132a)) (q (w 0x326664c89ba9473 0x37ee1ed8dab0859 0x21226fec817070d 0x24fc6fe872b1bf6) (w 0x249437d885110aa 0x1cac6fe4dfb8712 0x5a43fa87ed1bff 0x2df458786ff087e))) (q (q (w 0x24c403a80ae9c03 0x37f40358041039a 0x1ef46b387f9127e 0x37ac70088a30fb6) (w 0x329426484651bf6 0x37dc26684e31bf2 0x265438a835f05fe 0x28e46f88547124a)) (q (w 0x2f2a700c3e506b6 0x16e42de8555127e 0x11e459683ad07ee 0x1146fc8ca50992) (w 0x265426684d309c6 0xf942e589251202 0x28e61ad8a391c02 0x3806596893f1bf9)))) (q (q (q (w 0x2cf44e18dfb0991 0x1334271869b1b76 0xf94403835f1bea 0x37f259ec925132a) (w 0x37d63fa87a91386 0x1bca6fdc28906d1 0x2c3c21f81691bea 0x7344f24b0f96fa)) (q (w 0x32c5b281470292 0x36bc2e185d70bf2 0x2cb44f483c5091e 0x13241be8b731792) (w 0x11946f5835f161e 0x138c0228df9194a 0x2cf46fb84cd09a6 0x1df44ca87150e7a))) (q (q (w 0xd6c51c83e5124a 0x1bcc4a4880c8197 0x2c3c50a8dfe961f 0x2f7c17f8819100e) (w 0x138c1af80451bf2 0x26546fb84cd09a6 0x151c51c83e5124a 0x32c2065c0cb06b6)) (q (w 0xbfe6e28a2704d2 0x32c1ad88198a92 0x7845134b0f87ca 0x114c52e4b3d83ca) (w 0x272447784ed0b9a 0x2f7c09386c91376 0x2c3c59e8df3090e 0x32e51c83e50196))))) (q (q (q (q (w 0xdec1c1841114b9 0x37f2208c82d086a 0xf8a364c38108a6 0x204464c86ef0842) (w 0x138c26c84df1bf2 0x265440a80491202 0x16bc2d48407124a 0x91c29e877d0e7a)) (q (w 0x224c44c82ff112a 0xf942a48861111e 0x270c70046ef909a 0x24042668b090992) (w 0x16a42e186ef024e 0xbfc44a82470a7a 0x22441f2877d0e7a 0x22642a4884d1126))) (q (q (w 0x1bbe1ad80cb1be6 0x2254144808b1269 0xe5c4a585f910de 0xd7c6fe87f113d2) (w 0x32942648479127e 0x240426684e31bf2 0x249432e8995131a 0xf946f8884d1122)) (q (w 0x32e1ad80cb0dde 0x9a651382691b89 0x17e2377c6591a8d 0x10fc6fd8c9704ae) (w 0xd7c28b8b7d13e2 0x240426984e3008a 0x19e449286d3132a 0x32e065835b07ca)))) (q (q (q (w 0x10e2cb804307a5 0x11212bca150869 0x134c2718ca51bf2 0x34c06a8618927f) (w 0x1fe40cc87ec93e3 0x2c3e22d8bbc9473 0x2d966fe89e91295 0xa4c14182ff1419)) (q (w 0x28341ea8a3a96e7 0xbfc22d8439117a 0x252403a87a510fa 0xd6c42d89310a56) (w 0x24943be89950e7a 0xd7c3ff83e51136 0x32c4618549116e 0x2f2622d8d2c9477))) (q (q (w 0x142a5b9c07916e5 0x28346ee82870562 0x19744c688ad10d6 0x58414582ff10b6) (w 0x22c2e281b70ef2 0x2dcc3d28bc910fa 0x26544c6835b10b6 0x20ac1f289250cba)) (q (w 0xd7c3ff88ad10d6 0x152445b874d0092 0x28ee51d80cb1186 0xcac28182ab0741) (w 0x10e42a388bd07aa 0x1e9443e845b161e 0x24c4295894900ea 0x19dc1ad885b02d2)))))) (q (q (q (q (q (w 0x249432e89950e2a 0x28ec1af87ff07ca 0xe86065874d1136 0xa4c0db8d6f0ef1) (w 0x2f243a987a500ea 0x24944ca88af07ea 0x34ca295c65d131a 0x14ac2e2c87d0b8a)) (q (w 0x216c456886b1056 0x1ffc1f283a106b6 0xe86065874d06be 0x116c21c86c90801) (w 0x1d443e82ff0d62 0x2dcc49889490f4a 0x26544c6835b10b6 0xf9444d89250cba))) (q (q (w 0x2c1af87ff115e 0x14ae06585490742 0x6fc14182890be9 0x170c330843500ea) (w 0x14f42f58a0307aa 0x230c45b88bd141a 0x266a2f5c45b10b6 0x12a42f58127090a)) (q (w 0x26342a4800b0bba 0x17143be873d0cba 0xd6c42d8b730f4a 0x20ac1f2865d131a) (w 0xd7c3ff88ad10d6 0x14ac06585490742 0x226c0b48d3e8a57 0x129450a8dfc8b8b)))) (q (q (q (w 0x49c5ef80d914fa 0x22bc1f285c5090e 0x14ac1ad885b0592 0x32c1af87ff0742) (w 0x17166b68948894b 0xd6c42d84a510fa 0x32c1af87ff1136 0x17ae0938cf6894b)) (q (w 0x22341c78db91049 0xfcc43e808b0bd6 0x216c286854707aa 0x12941ad84890c32) (w 0x22dc457852b0592 0xe84065835f0ffe 0xfcc3ac8a768743 0x1bb41d38548894b))) (q (q (w 0x14ae00283f31436 0x297a2fac2471175 0x19860038761091e 0xc0a398c0070e61) (w 0x28cc30885770c8e 0x1d363168c248c8f 0x1e4a3bcc05f0875 0x17c2457c3651b02)) (q (w 0x25c24cdc5570ab2 0x2f724b8c923052a 0x7945194a3b812e 0x2c3e1d18c03044e) (w 0xe745b9c1930aed 0x32845004bdd8b16 0x273c01282169403 0x300e2c5857707a6))))) (q (q (q (q (w 0x30964b4840f1051 0x22ca650c2af05d9 0x2faa521c8411486 0x142004beb824a) (w 0x34b639988c4994b 0x18525bdc3a516f5 0x299e3268a7b14ce 0x7e40f9831313ad)) (q (w 0x351e2c48b909a7f 0x5fe0bf81830e45 0xe1a0c1c3bf0981 0xe9c50d4d6d914e) (w 0x52c17380ec9b03 0x103c1fd40ed828e 0xb401484c887f7 0x1fb437f87f89b5f))) (q (q (w 0x5a427f4ddd8fe2 0x236c3898deb8032 0x37ce6db89009be3 0x5a46e54df58032) (w 0xf6c67486ca9bef 0x1db43f046cb8032 0x91c3654df98032 0x2bae2aa8aea8d97)) (q (w 0x111c03e8bf50a69 0x119437f4bf58032 0xa241238d529bff 0x81c35782869aa7) (w 0x173c51e46af8032 0x38062fc85f70b2a 0x64223896100f5 0xa8414f8db280f7)))) (q (q (q (w 0x26c620a89b092c3 0x26c240bc415102d 0x2e72701c40f09ca 0x27245a34b9d8b2a) (w 0x37766f58ddc968f 0xbda6f5c08d0ed1 0x27c0334e05819e 0x29a66858a68813f)) (q (w 0x381e20a841d18b1 0x1304324856b0c25 0x382e12a85bc9c13 0x21bc706c445112d) (w 0xca650583289c1f 0x21dc1a08a0b848e 0x1f6a6b5cd6b0fa2 0x384600c86ff1852))) (q (q (w 0x2fac262812d1231 0x1df44d58e109c27 0x64c6014e118032 0x64e2c5839d0aee) (w 0x38564378df10fd9 0x385e00c8b0b0fa1 0x1fe426280f11bc1 0x33a4708819908ca)) (q (w 0x24944ca877d1356 0xe7c4964de18032 0xd043d38df89c33 0x30743ea47a786c6) (w 0x1e9c58c84651c22 0x26c42f882890af6 0x347c36984150836 0xd043e547a78032))))))) (q (q (q (q (q (q (w 0xaac0788cc51562 0x147424d874d098a 0x35ac00c835f0f4e 0xe745988df48f4f) (w 0x307628d88731636 0x256445e8aab0f79 0x2aae00c89250dfe 0x331600c8b091201)) (q (w 0x155c5c04aab9556 0x2aaa0f9c55503e6 0x7cc58d839d1662 0x2d1c1af8465183a) (w 0x35ae3d385190a36 0x272c03a82891b4d 0x2cc44f481c5073e 0x21cc18d81c70236))) (q (q (w 0x263427f814f1be6 0x2c6c3be865d1356 0x146428d887310de 0x37ac3cf49cb8032) (w 0x53c223839f038a 0x228c27f85351636 0x249437f89ab12b2 0x1e3a1cfc0190efa)) (q (w 0xd942b3828b067a 0x81c57a84d90882 0x224c41b85330a6a 0xe241cf88131136) (w 0x1b7449289591ac2 0x643bf872f0cba 0xa3c14588fa9b4f 0x37ae17680890106)))) (q (q (q (w 0x46c264835f1b4d 0x11944e58aab038e 0x1e9c6b585471c26 0x37023d3cbeb0636) (w 0x272e00c892512b2 0x272c58c84651c21 0xa544af49cb9c2e 0x272c3ea8897088a)) (q (w 0x257e3d380191c2e 0x1bfc4ac8c171171 0x2d1c2328019124a 0x272e60e851b0a32) (w 0x2c6c1ce8b311989 0x146c3d389cb1122 0x7ec43c49cb92be 0xe7c2644c1d8032))) (q (q (w 0x307455581c70236 0x11944af87a717d6 0xc6c4e585471c26 0x21bc5bf8896873f) (w 0x643d3839f12bf 0x33a46e587ec873f 0x2ab23d3cde10032 0x311428e874d0556)) (q (w 0x333c03d879b1aa6 0x1f5444a87f10682 0xe7c00c87a710de 0x272c3d3895e9397) (w 0x2c6a3d3c019073e 0x18624e5c1931336 0x24662628919019e 0x2464078893f11b9))))) (q (q (q (q (w 0x151c6ee8465098a 0x2df4480843f1396 0x1df449289ab132a 0x643d3839f0636) (w 0xcf43c7849691bb 0x1d944498365067e 0x10fc22086e71396 0x2df436e876b09b2)) (q (w 0x17f432e86791202 0x226c409888f10c2 0x644488b1b0766 0x1e9c46e886f0f1f) (w 0x4842a3891891bb 0x377423284c5168e 0x24944d589591b82 0x146c00c831b0efa))) (q (q (w 0x23743d3839f0a32 0xe7e00c88dd12be 0x1e9e00c897f0369 0x23760708115028d) (w 0x1f1249fc06b1029 0x131407886991616 0x1df44d584ff08ca 0x147227fc01919d2)) (q (w 0x2d742a2841b166e 0x305c6fe87dc92bf 0x26ac4ac8e171852 0xe0c20a877d124a) (w 0x2adc232849b0a3a 0xdec5e84aab8032 0x2d9460b8896955b 0x1ed436d811b12b2)))) (q (q (q (w 0x1f541a08b4b06ca 0xe0c555886f1136 0x2adc24d851d082a 0x641cf895f155a) (w 0x1f546d187f09557 0x1a0a27fcaab09fe 0x2c6c0fc85550ab6 0x2cd45b641f986be)) (q (w 0x642e58b6317ee 0xc5468780b68aab 0xd7c4aa814b0352 0x2a640e3811b0082) (w 0x10fc4ac85551b82 0x6428d8b7d124a 0xe7c18d8beb03f2 0x37dc3fa41a989fe))) (q (q (w 0x37da0fcc0191122 0x11143fd43158032 0x155418a86838fda 0x383218ac01916fa) (w 0x21bc00c8b7d0f1e 0x146c0fc8b1b062a 0x6a61cf84ff0352 0xc4a0fcc12f16c1)) (q (w 0x1acc26482e50236 0x250c4d0874d0ad6 0x29ec32486a306be 0x18521cfcbeb0c4e) (w 0xe7c2a3835f1286 0xe7e351862717d6 0x2e3c703809f03d5 0x27e20e81cf0626)))))) (q (q (q (q (q (w 0x1f143fc815f0ff5 0x333c292415f9be2 0x2dc54c815f0fe2 0x3c40a181411c2a) (w 0x250c4d0856b0992 0x9bc4a2809f061a 0x105420e82e506b2 0x121c24d851d0d66)) (q (w 0x29ec2c48e0908ca 0x189c32486a307f6 0xc6c0d4839f0322 0x1fb436587f8813f) (w 0x844f38cd50fe2 0xc341ac81cf04de 0xb7420a841d0676 0x147435982ab1286))) (q (q (w 0x2adc59b8615090e 0x29ec351809f0a8e 0x6a4556839f0c4e 0xbda010c0190636) (w 0x151c3078615090e 0x8458d858f13d2 0x192468586a30636 0x26fa010c1a90c4e)) (q (w 0x27741ac409f8c4e 0x2ab43598a6305ca 0x1a8c68586270636 0x2a645be41438936) (w 0x5cc0d6806b0032 0xc4c0f2835505ce 0x4b409581bd0662 0x225a0afc4871662)))) (q (q (q (w 0xc5443781919aae 0x164c1e189e902be 0x183c0a1851b1636 0x342c3518021013e) (w 0x6a4313864914f6 0x248c3398a1e8043 0x13240178a30813f 0x50e2a2839d16aa)) (q (w 0x2bac5b68b63070d 0x2ec452e415f8b96 0xb9e26689008353 0x205a010c0190042) (w 0x228a17bcaad12be 0xc5643989c91bfe 0xbda173c01905cd 0x14ca1aacbef0a36))) (q (q (w 0x33bc3be439f8032 0x21140ab8bac87f7 0x643e187e10ffe 0x1e74103879089ff) (w 0x19ce2238ae28aab 0x19ca365cd1318e5 0xa8451b46738032 0x119456d478f853e)) (q (w 0xf6c37f842d0feb 0x136423948178032 0x110c35083949147 0x10a42168c3f01ee) (w 0x247c4d383691a2e 0x14cc392871b0dba 0x200404587ad09c6 0x7924aac0191072))))) (q (q (q (q (w 0x111445c49bf82ee 0x2aae12c83389393 0x6443c8b491245 0x26fe0bd89be95b7) (w 0x10b421583db1391 0xa5439049c98032 0x1e4407c878695c7 0x126c2508ab695d7)) (q (w 0x81c67687f6966b 0x22cc1038840968f 0x2ecc53d8cc69693 0x228a5a5c49b094e) (w 0x31429a85330882 0x1c6c38a8a9f0332 0x216c37f8679124a 0x212442a884f095a))) (q (q (w 0x37fc3094b618032 0x1c5a5b2c8550a8e 0x2db642487e91b56 0x1acc392833b15f9) (w 0x6426684a10a66 0x2eb66ab8856971f 0x2f463138b8f15a6 0x146c58d8b8b17f1)) (q (w 0x2d843138b6517a2 0x212442688510bfa 0x1b746b14b618042 0xa6414d84d909be) (w 0x305c3908d1b0e4a 0x100c17b88570afa 0x213c424880510a2 0x214c3e6885b108e)))) (q (q (q (w 0x2d9600c802112be 0x257c5b28b350a39 0x178a5b2cb61155a 0x170c47688570af6) (w 0x21245ae839d1656 0x2cae01088511636 0xa245988dbb12d5 0x57c5fb8b2d0676)) (q (w 0x2c6c28c851b0b96 0x2cc600c802110a2 0xa542f489fb0ea1 0x2cc442b84450afa) (w 0x214c42d8849040e 0x20bc1b080211656 0x1d460108b6116ca 0x6b20a1cac70285))) (q (q (w 0x19d43a04b31827e 0xd641b2826f0db6 0x172c62a8c950676 0x2ab45c786a314d2) (w 0x215a33ac0190c4e 0x15ec2c985c30bc6 0x32cc3518649192a 0x2c6c6c18b8b14f2)) (q (w 0x189c42886750a36 0x2d843a88d5d0662 0x22422f1c0211092 0x25fc68b4315862a) (w 0x3c45b446758032 0x197452b86190d8a 0x1d4600c86ff08ca 0x1f8445e83fb0ffd)))))))) (q (q (q (q (q (q (q (w 0x4046a043fb8032 0x35dc1dc84d91356 0x2df4480877d15f6 0x1fb40ab88918032) (w 0x21c4437887d0fa2 0xd742fe84ad12ff 0x35444d84b5d8bc6 0x9fc40b4b698032)) (q (w 0x1b1437c80f105da 0x19743c08af51562 0x4045ac48178032 0x31a454f8535020e) (w 0x1b6c3478959036a 0x2d6600c81570da6 0x17e421f808b1311 0xcec5db87b90b1a))) (q (q (w 0x1e7c6a28b5906ca 0x22843fc815700f6 0xaac1638817103e 0x1244253874d0942) (w 0x35841ae8b690a3a 0x110422188a280f7 0x22445be890102c6 0x1f5c3ed87c50dfe)) (q (w 0xd742fe84ad00f6 0xc541ae83fb0032 0x1e6a03dcb5d0bc6 0x14d4169844712c2) (w 0x1d944738959092e 0xda437386d70db6 0xa242bd84df09b2 0x106c4d885f115f2)))) (q (q (q (w 0x223c4308403082a 0x338417743fb8032 0xbbe15586d30d76 0x137c4738585092d) (w 0x188c29a88f50e3a 0x17e439c8767087e 0x36cc10e858d0cde 0xcec1a48347176e)) (q (w 0xbbc1b483650512 0x129c3a684a1058e 0xfec28e84910936 0x223c40987d51136) (w 0x17f42ee8b5d00f6 0x1ee00c855d0bc6 0x1f72177c35d0bc5 0x26ac2228683153a))) (q (q (w 0xd2600c877d16fa 0xa6414d83470ccd 0x1b7469e836906ca 0x14944c487250102) (w 0x22e40ab8445182e 0x207c45087db0ff2 0x6441a4cd610692 0x12b403d82ef12fe)) (q (w 0x22c38b407b8bfa 0x20dc3e5835d0fce 0x178c03d8833107e 0x2fc26c86e080f7) (w 0x15fc29980890106 0x256414282ed05e2 0x1b6c47886bb13f6 0x81c1b486d30dae))))) (q (q (q (q (w 0x2ab46fe41918032 0x2cdc28e8415062a 0x25fa18ac07b0a8e 0xfee256883306ba) (w 0x364a1a4c35d0691 0x190c1a384df09b2 0xa6c36e88e706ca 0x1c84392871d0532)) (q (w 0x224c44b857d182e 0x100c1a487d51136 0xfec2a38b370a3a 0x17f42f1807b062a) (w 0x1ec5bf884080f7 0x178c2fe831507f6 0x27ec36b407b8032 0x15f44198ccd1246))) (q (q (w 0xc5643e887910ea 0x2a7c1a384d91b29 0x1b5c38e83650a66 0x36bc54143498032) (w 0xb9c26483ad004e 0xd2433882f101e2 0xa24527828f0516 0x1f7445982070322)) (q (w 0x2304452882310ce 0x2ab46ab83150806 0x15f45714191862a 0x21141a4c83d1082) (w 0xe0c17b83150322 0x1ec4af8b350a3a 0x64c43c407b955a 0x2df40fd84ed087e)))) (q (q (q (w 0x28e20c8c0191bea 0x22405f87f102de 0xbc40ec804d0116 0x1c44140828505da) (w 0xda436988f10d76 0x3c433a404d9ac2 0x2c7c4ec878b0992 0x7f402682890526)) (q (w 0xd741ce858b0aee 0x2c520b7c1910042 0x225c45c86ff05ce 0x6540c8816f1aae) (w 0xd4c4cb8b1b073a 0x25520b7c5e300f6 0x31244e582d309da 0xa8422f87e70bae))) (q (q (w 0x12b41ae8a6d163e 0x15741a989971636 0x6465fa8791108a 0xf6c0c881fb1081) (w 0x5bc41b8833107e 0x5be00c807b0bc6 0x1b4c3628d7f06c9 0x19e432e828f0516)) (q (w 0x21c44058ccd15ea 0x27a42fc41918032 0x19d414480f10b06 0x1fe44588207009a) (w 0x24fc05b4193832a 0x73402084871c32 0x1e6c2c18a570f6a 0xa2414980f101f2)))))) (q (q (q (q (q (w 0x1fc4103804d0cea 0xd740c987511126 0x2c6c28d81950042 0x6442a38353132e) (w 0x5bc03d81950042 0x1d4445c404d8bc6 0xc542a38d57112e 0xd4c4cb851b009a)) (q (w 0x1360b7807b0bc6 0x66423981630fcd 0x26ac22084d91866 0x1df45be890114ae) (w 0x20e441f86ff08ca 0x13441b8833108a 0xecc28d85fd095a 0x178c1a989971636))) (q (q (w 0x290a026c01900f6 0x1ca415585410a72 0x94c0bd866b0672 0x132439183890092) (w 0x1efc24384ed1c32 0x3e4083810114ae 0x1fec103867501e2 0x355c41188671166)) (q (w 0x26720b7c5a30bfa 0x1ffc14a8c170116 0xd220c8c8c119e6 0xc541ae819102de) (w 0x146c026815f0286 0xd4c4cb8b1b0a32 0x2a2a026c07b0bc6 0x65c3fc407b8032)))) (q (q (q (w 0x265c2e581a88287 0x5be1178bba82bf 0x25aa0c8c4a11695 0x65e00c8193949e) (w 0x1ddc2ca8c911935 0x66657785471342 0x343c11a80b7032d 0x164453d8c9b099a)) (q (w 0x332a0cbc1cf0c4e 0xd441a78d8f1aae 0x151c19689a08353 0xbbc0cc81a9032e) (w 0xd3c1a88415083a 0x1acc28e833b0cb2 0x189c2f18d3f0322 0x5b43594191809a))) (q (q (w 0x178c2a38b351342 0x5b6556804d0c4e 0xd440cbccb31b85 0x5b4704849b0d66) (w 0x342c3518a7b061e 0x189c2f1819109de 0x13340c9416d809a 0x16542f841918032)) (q (w 0x64662c81908333 0x326c11a80b70325 0x73c0cc816f0322 0x29ec26684ef05de) (w 0xd4420a841d1966 0x147419d8659069e 0x178c5568b350d66 0x5b4198895f0c4e))))) (q (q (q (q (w 0x6b20b6c019009a 0x4fc0a081e302f6 0x299c16589e91c32 0x176c2a382771342) (w 0x19242c7859319c6 0x189c1a989971716 0x27c0d987fa827f 0x316407889e71532)) (q (w 0x53c0ce81a313d2 0xc3c687833906ba 0x174c2d98cb3058e 0x29e42e1813f0662) (w 0x164c230857b19c6 0x189c28d8b8b0c92 0x2ed41a989971636 0x1340b6851b0a32))) (q (q (w 0xd7c5b6404d8bc6 0x2154426804d0f9a 0x2f74065409f8042 0x339209fc01903f2) (w 0x2eb442d813f09da 0x2144424809f1636 0x13204fc04d0042 0x346a04fc09f06b6)) (q (w 0x13341aa88570afa 0x2cac065885303f2 0x27c0268b651636 0x64010885b10a2) (w 0x1aa204fc04d06b6 0x16f41448dab047a 0x4fe20789b106be 0x215c5348295174d)))) (q (q (q (w 0x147419d8659027e 0x2ab44af8b350d66 0x1345b080210c4e 0x28da09fc019013e) (w 0x2c6c5c58a7916e2 0x2144313851b1b06 0x1340108b61027e 0x86026835b013e)) (q (w 0x8455b8b350d15 0x27e00c88fe809b 0x6e209fc0190369 0x6425941418032) (w 0x64600c853682db 0x14020c9c019036d 0x6427e41998032 0x6ce00c85348353))) (q (q (w 0x12e20dac019096d 0x6425a41b78032 0x7ee00c85028373 0x10aa13bc0190851) (w 0x6421642ef8032 0xc5600c89d485ef 0x26e21a4c019124d 0x6454943558032)) (q (w 0xeb600c896a8707 0x2ac21fdc0191541 0x643bf441d8032 0x10ae00c89248853) (w 0x2aba216c0190f01 0x6457d44618032 0x12d600c8a128967 0xa3225bc0191205))))))) (q (q (q (q (q (q (w 0x645cc428d8032 0x13f600c88f28973 0x3342280c01916f9 0x6467845038032) (w 0x14d600c8a208a67 0x262a29bc0191ad1 0x646bb45398032 0x15fe00c8d088a83)) (q (w 0x8022edc0191b61 0x644fc42018032 0x188e00c8d668bc7 0x3742294c0190a51) (w 0x643b6465d8032 0x1a0e00c8d288cf3 0x32a345c01915e1 0x643e440cb8032))) (q (q (w 0xf9600c83e48d53 0x3042370c0191b91 0x6434c46ff8032 0x1c4600c8d168d33) (w 0x2c2a38bc0191585 0x641d047218032 0xe866b9842a8033 0x6d2394c22f1451)) (q (w 0x28043f347518e16 0xbd44a1476599ba 0x14ce299882e85eb 0x13962e784e50bed) (w 0x1fb22e7c981036d 0x1db643688330a5e 0x22143fb852f1079 0x10040058c728a5f)))) (q (q (q (w 0xebe21d8439075e 0x2c3a3becd1d0f31 0x25a422a808f1716 0x23e44a0477f91a2) (w 0x1cc601487308f03 0x7ea3e4cdaf161d 0x18c4569481796ea 0x136c27086e890a3)) (q (w 0x228e17483129123 0x5542cf88cf0325 0x23ce047843a8b3f 0xbba47ac12f1859) (w 0xd6c18048ff8116 0x6ca180c64d0606 0x27a42ce49018882 0x24960aa81929207))) (q (q (w 0x1ca2493c0f30cd9 0x2c099472984ce 0x1c6c0c8493f800a 0x2a924aac68f1287) (w 0x164c2fc495f890a 0x2bbc1398a9a92c3 0xc04116890292d7 0x4fa4bfc4c50ca2)) (q (w 0x2ee079813b0176 0x25fe277830d12fd 0x19ac0f3833d06c5 0x7fc102823f048a) (w 0x1b744c682850506 0x262626984b686c7 0x353a0d1c1a3015d 0x247c0a0498b923e))))) (q (q (q (q (w 0x26e612384609363 0x272e36d8959073d 0x26a417749d59246 0x2bfa4d4c4450322) (w 0x19c467f49f98676 0xf0453b4a018d26 0x1c1c0dc4a13878e 0x1d6e3ad86089443)) (q (w 0x1c6a499c9330879 0x11ac03d475b8eb6 0x2a0e23581fa94f3 0x7ea545c0db0ffd) (w 0x357c2e447138e26 0x2a7620783fc9527 0x10e40588059083d 0xc441878cc8883f))) (q (q (w 0xe1c5778bec9543 0x2c0a556cb6f142a 0x2a6c2fc85d50b26 0x196a557c7410bee) (w 0x191655785ed0c8a 0x28bc5b78593178d 0x26040dc4ab19a16 0x24bc6528bbe9303)) (q (w 0x1722561c82d1716 0x90c5494ae38e8a 0x183c32442438496 0x2ec2578cad31527) (w 0x2e5257ac5f1165a 0x150a57dc5cb0a86 0x16544d68ac5173e 0x1b6c4ac81b29607)))) (q (q (q (w 0x10fc3cb8b0b8632 0x2144665896b0bb2 0x2c5656986331606 0x242ea8b8d12ed) (w 0x2bbc659800f001a 0x18cc58a8a1512d6 0x2b4c4288b030ab6 0x25de14486968ab7)) (q (w 0x1dcc2d34b158bf2 0x1894397873d0ac6 0x2684514853d0852 0x32cc3bb87b9113e) (w 0x266c2e185d70b96 0x1dce58a85950af6 0x10ec51b80751269 0x81c1c48b5706b6))) (q (q (w 0x263439785650ac6 0x14f42bd8d4f0852 0x32cc3bb89a11452 0x332444f8a270ed2) (w 0x32cc007800d0012 0x2c542ca899b0bba 0x363b985f70512 0x1934189849b1631)) (q (w 0xfb41af83870c62 0x3e04b84391602 0x25bc35289350c45 0x10ac2168339132a) (w 0xfb4289806700ea 0xe1c58d80630d4b 0xb3c66c864d0c62 0x289c138829f0512)))))) (q (q (q (q (q (w 0x17dc1338c550a92 0x1dcc0068c63001e 0x266c58a85930b2a 0xd6c16886a49603) (w 0x18c41c38b1b00c6 0x1e40c946a598aa 0x1a9466c864c9633 0x9c414f82891602)) (q (w 0x99c62a8549144e 0x318c0f5800f0bee 0x164c2ca8773001a 0x31da007c99b162a) (w 0xe1c1af86a5881e 0x164c4cd865b0c62 0x14e44174b018016 0xe1a595cd0d10a6))) (q (q (w 0x1d432d86310252 0x266c216896f1656 0x3c58082890b26 0x15245138b15053e) (w 0x341338c6318aa 0xe1a094c7730bee 0x196c318835d0d4a 0x266c007800b0252)) (q (w 0x17dc14f8b150b26 0x3e3b9800d18c6 0xe1c094c40f1569 0x164c4cd865b0c62) (w 0x34631800f162a 0x63c555400d8ee6 0x2abc52b835d1a0e 0x172c2f686b30936)))) (q (q (q (w 0x323c5588b1b0baa 0x7d458a85931336 0x18cc32682e505ba 0x1d418a400f801a) (w 0xebe06d83af031f 0x347c3698319115d 0x3c41d781c3083e 0x2c6c24d8aaf14ae)) (q (w 0x193418381f51562 0x17541c385ed0c66 0x3c2e5899b0b26 0x2c540068d19195e) (w 0x28bc3228913192a 0x34319864d05ca 0x156c4cd8b150b26 0x18c453d400d9916))) (q (q (w 0xb962e58bb0801f 0x1343248593145d 0x1b6c4ac839f09ba 0xc345db833b06ca) (w 0x21cc324864d0b26 0xebe5ce8dbd1996 0x18c42ec86a90f2d 0x2e746de8ccb075e)) (q (w 0x2c521d7c55b001a 0x28bc2c98501087e 0x131a20fc00d10e6 0x333414683891ab6) (w 0x10a4338887510da 0x156c30d84b908ca 0x3443d83af1066 0x28bc6458974898f))))) (q (q (q (q (w 0x21cc263846b10de 0x3443d861b0972 0x33342b244b98ca6 0x21d425c86490af6) (w 0x156c1d784290e5e 0xd4416644b9801a 0x346468880d7176e 0x189c53386130c2a)) (q (w 0xb3600683af0d46 0xb3443d853d0971 0x3443a85a30a8e 0x107c54e42cd8ab6) (w 0x289c2e585b900ca 0x107e00682cd10ee 0x315225cc2891a91 0x172c20f85491412))) (q (q (w 0x347c36982cd10ee 0x2c42166c55b001a 0xefc2b8441f852a 0x19642de44c7959e) (w 0x17b638581b68ab7 0x17da303c6070c49 0xd743f7464588b6 0x1a96535842c8cb3)) (q (w 0xee01d811d12ad 0x1176037845d016d 0x6423b9c56b0c91 0x13c426687b30f02) (w 0x1e6421f840b130a 0x220c14482931536 0x7c40fa82a489e3 0x19244518650854b)))) (q (q (q (w 0x1ece39f842c8f03 0xf32439c27f05e1 0x1a8a451c6a31726 0xfa463548af9726) (w 0x255e48d84390876 0x299e3f7876506a9 0x6ca06bc0d7059d 0xb5416042cf88a2)) (q (w 0x2aae222819094d7 0x1cda156c1f50559 0x128427b4737844a 0x2ac637d842a955f) (w 0x10bc55f4acf84ee 0x2e245478577070e 0x16346a182291296 0x103c1a783510cd2))) (q (q (w 0x2afe2e588830cb6 0x12ac1d580310291 0xe1c2178bef14ce 0x2a3c2bb840d0efa) (w 0x8bc4a582891712 0x16346a182290462 0x222455f888303e2 0x1e62217c1390d8e)) (q (w 0x2ec41668a6d0ce6 0x152444183511496 0x2fda3bec5430b96 0x2c065d8840b0546) (w 0x1df4334834f0c6a 0x172c441840d17de 0x23aa3bec3d50a86 0x2234475c2890af6))))))))) (q (q (q (q (q (q (q (q (w 0x1df457785f70be2 0x1fbc55f861b085e 0x4e42a485bd06ba 0x1b1c44485430b96) (w 0x17dc47585f0885f 0x18cc4468b010efb 0x129c30d88830cd2 0x1b1c44485cb0cb6)) (q (w 0x8a457a857691d7 0xcbc475858d1a86 0x1b1c44485cb1106 0x23aa55fc139049e) (w 0x23ae09c8669069e 0x15242a18abf085d 0x93c11988ea885f 0x222451387411296))) (q (q (w 0x10be09c842f0d8e 0x322c3638b151111 0x186c691865a91d7 0x147c32c4abf8efa) (w 0x31d443f8b1b0fa6 0x203c44085d70cd2 0x2afc445888310be 0x162c2c68c8b0272)) (q (w 0x22244758589111a 0x1cbc21446598d8e 0x222c4438d9f157f 0x2bd604a843a95df) (w 0x1964442842f15dd 0x20d464588eb0af6 0x19661ed86a4885f 0x10fc2058b0b0f31)))) (q (q (q (w 0x17e2352c8830efa 0xda43cc82890816 0x22323ccc8830632 0x315430d862d0d4a) (w 0x22241a885d7176e 0x221609c842f0d8e 0x165c475cd210f31 0x223435285d5070e)) (q (w 0x18bc313862d0cd2 0x1b1c44488830c36 0x122a317c885085e 0x1a9624d850701aa) (w 0xe7c69e83d91ac9 0x1cec4ac87110b56 0x1e6436986db0d1e 0xf6642f880f1102))) (q (q (w 0x326c55084f114cd 0x1b1c4448883106a 0x4e41ae87ef085e 0xf6444644f1910a) (w 0x1d4c436808b09e2 0x2c02480650916 0xce411e8af304b2 0xe1c1d9858b0d4a)) (q (w 0x185c29d85470936 0x1fbc44188350c2a 0x10bc20d888506ba 0x196c2e588870b86) (w 0x1b1c44481390c5e 0x22241be88ea8093 0x40423942598d8e 0x324c20e807b09be))))) (q (q (q (q (w 0x21fc3e981570a82 0xe1c5178b1b0922 0x9621d9c8831102 0x17f441a83b30b2e) (w 0x196c20d835d0fde 0xaac36388890c5e 0x4e402482c70cd2 0x258a12cc885085e)) (q (w 0x26b411783b3918e 0x96444685951936 0x220c02482c70cd2 0x4e421786c71112) (w 0x10d2024c9f9110a 0x5043f34139881e 0x2a3c2448b0484b3 0x246a1ecc7590a1a))) (q (q (w 0x34c04d8617094e 0x141c51881e50302 0x10d421e81f307b2 0x129c19a861681a7) (w 0x2a3c5bb838718f2 0x141c06980990056 0x10d420a843d07b2 0x293c4d240d383e6)) (q (w 0x10b219ac3390676 0x33f439343d992de 0xcd41ec8285050e 0x32a422b8a8f03fa) (w 0x16c5188c350eb2 0x34c002805d011e 0x10f403a843503e6 0x133c26886e881a7)))) (q (q (q (w 0x2114512883c83e7 0x1b4c3b58a88866b 0xe3c3a8842a885f 0x98c16c89fc88e7) (w 0x2ec09d8223002a 0x560a0813d06d2 0x2ee225844f1021 0x10e421d83c117b5)) (q (w 0x4f629e88b28277 0x88e1a783511b1d 0x16ba00ac01506c9 0x5a442b42d98f66) (w 0x17f4658444b912e 0x7bc2eb89d0889f 0x129e15b84608917 0x2192278cbef0599))) (q (q (w 0x165e1b683710b4e 0x16ae46d8169102d 0x2cc65781cb06c1 0x81c4f18cf50162) (w 0x12842d5462f9086 0x353c4d5891f0b57 0x18bc1af87fd0c4a 0xfb402c8899070e)) (q (w 0x10e41ea88ab1792 0x22d442c8397074a 0x17da317c43b0746 0x91c2d685c312ee) (w 0x22642d583868cd3 0x19a445d84a9170e 0x353c4d5873d123e 0x22ac1af87fd0c4a)))))) (q (q (q (q (q (w 0x15241cb843907aa 0x16ae21d83a310b2 0x1cbc2b3857b1629 0x16ac42182070852) (w 0x10ec1d188b50712 0x2f342fa862e8acf 0x10ec1d185490ace 0x2c6c4db456790b2)) (q (w 0x159c45f88ab0402 0x230a2b3c43b072e 0x2ab22d5c4d3001a 0x1b1c45f45f58b9a) (w 0x19a621f81b28c5f 0x1d8c24b857b0bf2 0x1c6c1b2833d0d3a 0xa3c68f86dd11ce))) (q (q (w 0x353c21482890516 0x216441388a90d2e 0x12da34ec62f06ba 0xa242bd85f9087e) (w 0x37aa39dc6970cf2 0x353c48786af0d8a 0x22a443488bb048e 0x28ba3a8c20710b2)) (q (w 0x99c70183fd17ee 0x289c6e285b900ca 0x152445a87510b96 0xd7c421835d1156) (w 0x230c17382cd0842 0x269c29447518d3a 0x1e8c66d86d307aa 0x1ca420583690b7a)))) (q (q (q (w 0x17c417485430512 0x2e545698afb0be6 0x1d4442885891ae2 0x22ac17382cd0842) (w 0x14a6317869d1186 0x22622f8cd3d1085 0x22ac0a7816918fa 0x24c2317c5290ffa)) (q (w 0x40c19e82bf1bbe 0x1a641948461123e 0x1a760b482471a9e 0x13c417f856b14b9) (w 0x172c470894b165a 0x10ec445869d1176 0x22ac41388690ace 0xd84175845b0842))) (q (q (w 0x1ff442c86c7117e 0x262c49845678a52 0x1ff42b380750d3b 0x252a2b3c8590a52) (w 0x12a453b85490ad6 0x30fa394cbc908b6 0x64c00e8d2f1886 0x91c49a8315050e)) (q (w 0x247c4c68d1f0da6 0x2ddc3ef47519a9e 0x191459682891a96 0x10ec1ea85ad0b86) (w 0x1cf43a880750872 0x1ca445d82470c4a 0x21a422d85671132 0x1ff445588271152))))) (q (q (q (q (w 0x1b1c45f88590a52 0x1ca603c87508acf 0x34f4193833d0ccd 0x19dc47d841d0362) (w 0x1ca445d43279a9e 0x1ff441388a910d2 0x159c3d188590a52 0x14a403c87fc8e53)) (q (w 0x1e664c581928ec7 0x14a43fe862f0ec6 0x21642b387a30e52 0x2dbc51f88188c5f) (w 0x1f7c2e58b1b08ae 0x1ff445582930b3e 0x18bc03a88590a52 0x22fc2b387a30e52))) (q (q (w 0x2fdc5bb45678d8e 0xa2444c81550fbe 0x247c47189490326 0x1ff4455808b1a9e) (w 0x167e43d88bf0a52 0x167c45d808b0ea1 0x21a4363856710f6 0x14a43fe88271152)) (q (w 0x35540c9456790b2 0x1822cfc07908a2 0x3c409f406187e6 0x10345a1462f923e) (w 0x14a629487fc8e53 0x32123a8c03d0291 0x8cc4a54763839a 0xfcc46442338e82)))) (q (q (q (w 0x1ff61bd8e188fa7 0x6b2407c11d12a5 0x6740d1417782ee 0x18c45308650833b) (w 0x22c17b41a38c96 0x206603c8348902f 0x173e08585cf1785 0x9ce1398975054d)) (q (w 0x4ca41ac4d50f0d 0x2252436cb8b1726 0x26d40dc415b82b6 0xa5443c487f88e6) (w 0x1c444d788169107 0x23441fb8542910b 0xc34360488d9466 0x1d44d846c193ae))) (q (q (w 0xc1c3158d3091d7 0x128c4ec84f692a7 0x6d2251cd311ae2 0x103421d496381fe) (w 0x376c56a440d887a 0x49c265421b8436 0x2da4bac3a3090e 0xfa421b49a5839e)) (q (w 0x74e0e98922935f 0xe7a4d8c37d145d 0x134c0c849b589a6 0xe1c5c581f8936f) (w 0x10845c5800c93a3 0x27f6049897893c7 0x185a136c55904d9 0x1afa2acc62d08fa))))))) (q (q (q (q (q (q (w 0x47408c4a2591e6 0xe161c289b08233 0x29721d9cc970765 0x265c5d849b19336) (w 0x1a0e0d7868294bb 0x1cda530c37d1669 0x1451247378a9e 0x10e1be8042944b)) (q (w 0x90a323c6471549 0xa5c2cf424383b2 0x275627189d48b3f 0x1ff2065c6390195) (w 0xc1c69d437f86fe 0x10e22f8042860f 0x25fa323c3a30c8d 0x16442a347fd8242))) (q (q (w 0xd441a78cb292ff 0x2a2620d8c5494cf 0x2a8601088c91635 0x89a556c91b18fd) (w 0x3bc1d18005122e 0x10e2113c1c11466 0x1d6256ac8c9181a 0x185a577c05b00be)) (q (w 0x5a44244af39c0a 0x64a57dc7ed10de 0x1862281c5031bb2 0x1402580c4870596) (w 0x32dc3ff4b05888e 0x13f43c54b0b8fee 0x1fdc3ff87a90ff6 0x102c1df846289fb)))) (q (q (q (w 0x118e2f985f90baa 0x64a2f9c6e11181 0x73446e495592aa 0x21f46db8af691bb) (w 0x21e258ac87510f2 0x185a59ac7fb0116 0x1e6a5a1c4890596 0x12342864b4b8526)) (q (w 0x10a43978568891b 0x16e413685c096b3 0x2d7616181b884db 0x1fda5b0cdb510f1) (w 0x309a5b2c83d0216 0x2d4a5b4c4a1118e 0x111442b4b5387f2 0xdc0e5814696db))) (q (q (w 0x2df60968cbe96df 0xe5c50a877917d1 0x134c65d80448ef3 0x15bc1804b7f899a) (w 0x48418684c9098a 0x345437b85e88243 0x33a43e643018afa 0x15be667884d02ae)) (q (w 0x1f422f4c62714f5 0x15f43ce46f78682 0x35e441b4b878f4a 0x2e3e2f481969713) (w 0x2e563ff84d70f51 0x25a421d805f161d 0x17cc43e4b999226 0xd0434785c68be7))))) (q (q (q (q (w 0x2e9e0038c368b8f 0x2ec612280830d5d 0x169a082c1051a09 0x17d2202c4050812) (w 0x28544b044098702 0x2eac32645f5870e 0x18a423e84a10c2e 0xfcc22b8a150eb2)) (q (w 0x11e427484c48eb3 0x20846258d009757 0x25a40104bb588f2 0x825dbc513081e) (w 0x2d3c10b48299052 0x273c414848314aa 0x2fbc1ce858b0aee 0x265c4638bb7070e))) (q (q (w 0x215429e88529053 0x2eee62e883e976f 0x2fba5e3c2471241 0x284c1c34bd18a26) (w 0x114c5f34bdd8942 0x2fd637d82f697db 0x2c4a5fcc6a70499 0x1c2c2154c118906)) (q (w 0x30a64c58924984f 0x2c1e2e58b17160d 0x29c643822919a5 0x228e31388a28453) (w 0x2c5e6268ac7070d 0x3232616c2e51295 0x45c0e24c3599f6 0x111c25b4c378122)))) (q (q (q (w 0x31760b481fa98b3 0xa4c4714c6388d6 0x22a4301888098d7 0x180e2a9854d111e) (w 0x22063d080790ff5 0x2e4a63bca4f0d2d 0x346417182df1842 0x1a8c463812885c7)) (q (w 0x1c17182d1115e 0xfac37642d193ae 0x4a620a812885c7 0x4741ad82d10605) (w 0x12ac1c342d1861a 0x2e4c0a48bd30c9a 0x47410d840d0d82 0x83c10a802b061a))) (q (q (w 0x9616880250066 0x30fc3fd8d2f150d 0x208c42b8c4306be 0xa543df8867114a) (w 0x353c34b89950dba 0x1efa015c0130856 0xce3fd844b150e 0xd6c012802b0089)) (q (w 0x5262c48bfe8057 0x163c094850f070d 0x1982094cbff0aae 0x146ea8b5f0c8e) (w 0x2c42107cad1042a 0xa545ff821b8af6 0x10dc207840085a3 0x10fc1d38215148e)))))) (q (q (q (q (q (w 0x12ae094800505a2 0x504311824719d5 0x1d40498283041a 0x1b4c34788f10956) (w 0xb4421f896d1246 0x854523835b052a 0x4a41078025074e 0x176c3df42158292)) (q (w 0xd6c0228025042a 0x8560a48129041e 0xcc23580fb1301 0x22fc44b87fb0f7e) (w 0xd7c01286c71bc6 0x83c1ad8045042a 0x1af2019c1490252 0xa8c4f283030b32))) (q (q (w 0x27f41398aa70052 0x17d41cd859312f2 0xd6c4cd8007070e 0xfcc2a38809004a) (w 0x4a61c28033156a 0x4a20a4c029140d 0x13c4561412986be 0x345d284f70702)) (q (w 0x94094899b0842 0x13ac53140258066 0x23d40978a5f156a 0xeba012c99b004a) (w 0x10fc25b8421099a 0xce63b8025804a 0xa5421f89af1ad9 0x13342758697096e)))) (q (q (q (w 0x4bc1d287610cc2 0xcc049802511ea 0xaa094c0250056 0xbd44cc420f804a) (w 0xd6c09780071872 0xcc0498129041e 0x24c0978c388253 0x4a44eb80250056)) (q (w 0xc140a240258066 0xce50a84108057 0x1c6038841b04f1 0x297a094c2950d15) (w 0x2f2c2de4145825e 0x334526420f87ee 0x1d42e7421581a2 0x8e42d042738712))) (q (q (w 0x2340e2423987a2 0x32cc053427982e6 0x10341c340a7996a 0x30945638bda85a3) (w 0x841d184351732 0x285446389fe85eb 0x193217ac02105ea 0x11e431484c515e6)) (q (w 0xfac2728254860b 0x2ada12ac4531a6e 0xe061be84e708f2 0x109a0c1c183156d) (w 0x9e21d7c71b134e 0x25f416843d18392 0x2bb423c82d18746 0x12ae3b984c08823))))) (q (q (q (q (w 0x50409f80771a5d 0x13ae6218d5880ef 0xb3e14b899d059d 0x12a22abc0f90a61) (w 0x138c649406180c2 0x210c1ad85668b43 0x19bc1038d7c8acf 0xa3c54d86e9116a)) (q (w 0x10fc22082890516 0x230c26d84e10ce2 0x10a4280869715fe 0x21a44138ce71926) (w 0x1f0436388bf1152 0x230c26682cc8b9f 0x1b1c45f8ce71926 0x324a2e7c5670b9e))) (q (q (w 0x10ac4ac89011122 0x188e14786968beb 0x7ea323c6a90f45 0x1c540b184b30182) (w 0x270c1c3468b8856 0x22ac1d283970e32 0x16ac44546bd8b9e 0x10845e483e90d7a)) (q (w 0x133422d843b0872 0x17dc2da833887d3 0x28a4200834d058a 0xfc037806b0e32) (w 0x2ee405a80b3006e 0x53c0ab87df039a 0x2264570819910b2 0x1a5c1448c9307d2)))) (q (q (q (w 0x1c542e7843907aa 0x1b1c45f845b0856 0x2a44fc8176858b 0x1f7c0e680e1028e) (w 0x173c4988c6910b2 0x24c38c842b132a 0x1d418a80f1011e 0x1d8c5bb40a9858a)) (q (w 0x17c461f417781c2 0x21a4413834706b6 0x249442c8d331152 0x22640bb87df02a6) (w 0x1c642e788ab0152 0x353c471808f0126 0x1d40c9831501e2 0x2a62158995058a))) (q (q (w 0x256405484cd073d 0x10c51440a98856 0x2dc1c3802d00da 0x22ac01b845d016a) (w 0x6ac0384043839a 0x10401f83871452 0x1ac05980b700ba 0x39c20580430e32)) (q (w 0x73445580e101d2 0xfc3b18b1a807f 0x173c4558c93099a 0x14c407886c7117e) (w 0x21ec6a788e30512 0xd1c034403f8152 0x1ba4623867b01be 0x11040a8866b0cbe)))))))) (q (q (q (q (q (q (q (w 0x205c13b83b5003e 0x54c05e828b0116 0xa1c2d285688087 0x1a4103856680d3) (w 0x2fdc58f88bb116a 0x10c2808423145e 0xfc3ef81571132 0x14c447181930512)) (q (w 0x25bc054887b0116 0x1a344ca86fb0e5e 0x10ac214842d1a9e 0x22ac4548869104e) (w 0xfe36388bf014a 0x10e28683d5159d 0x1a6347871b0365 0x10e021814f0326))) (q (q (w 0xfe294803f0c8d 0xb92038c4d712c5 0x12c417740a597ee 0x131a054c6e1088a) (w 0x224206fc96b0b12 0xb6c48440e7924e 0x18fc13183b909b2 0x10a447383650cf2)) (q (w 0x10720a8cd1f0da6 0x5de2598aff063e 0x6ae1bd85d51361 0x1b7c15984690c11) (w 0x28443a287470cbe 0x99411285df0b92 0x243c1db804f0036 0x353c4c68c7b050e)))) (q (q (q (w 0x18943ae842d1216 0xace29e82d9080e 0x2e62162c37d0ef1 0x291c01f434d8746) (w 0xede0788c6e876b 0x10721f4ca89007d 0xc141c34423856e 0x1bc54b44699716)) (q (w 0x2bd222ac455081a 0x135e48d8387072e 0xfa198c331007d 0x3fc42045299382) (w 0x29742fb45678f7e 0xfa2d2c37b0baa 0x2cbc52e45ab8c32 0x11ac0d445b58bee))) (q (q (w 0x1fc46748a388353 0xc9647d83248b9f 0x14ca2efcbc10ae5 0x253c01f45338e4e) (w 0x18665c58c1e8be3 0x3522323cba7007d 0x1e6233dc8571252 0x75c179468d8116)) (q (w 0x1ffa179c1d903b6 0x120c01f42e185c2 0xb1e163803e8907 0xfa315c62b007d) (w 0x184c01f46158c2a 0x185e30b803e8c27 0xfa2a2c545007d 0x17f42a146bd9276))))) (q (q (q (q (w 0x1846308803e8a87 0x123a305c60b007d 0x189c01f448f8bfa 0x18b6316803e8c4f) (w 0xfa23cc479007d 0x120401f447d88fa 0x1226244803e8903 0xfa243c487007d)) (q (w 0xb2c01f46298c52 0xb26164803e8597 0x1522360ca53007d 0x29d401f45498bfa) (w 0x1c6656f803e8dbf 0xfa393c5fd1641 0x2cdc01f4747930a 0x1dce476803e8ec3))) (q (q (w 0xfa3bcc81d007d 0x2ccc01f47999042 0x1f062fe8b228f47 0xfa3efc8c5007d) (w 0x2dc401f480997be 0x20865f1803e903b 0xfa413cc4b007d 0x17f405048439836)) (q (w 0x2166626803e8143 0xfa434c9c7007d 0x318401f487b938a 0x226662f803e9117) (w 0x292a31bc5fd0c6d 0x268401f48a98bfa 0x22d665d803e9157 0xfa45dccb9007d)))) (q (q (q (w 0x2cec01f48bf98aa 0x23162fe8a409187 0xfa476cc9b007d 0x33e401f48fb9766) (w 0x249e67d803e9213 0xfa49dccf7007d 0x1a8c01f494f96d6 0x1dee3bd803e8d47)) (q (w 0xfa4b1cacd007d 0x357401f496d9a72 0x26066df803e92fb 0xfa148c5fd0521) (w 0x166401f49859522 0x266656e803e8b33 0xfa4cdcde7007d 0x1d3401f499d9592))) (q (q (w 0xbfe2fe82fe8e9b 0x1982398c5fd0e61 0x17f464c46618bfa 0x14ae2fe852a9343) (w 0xfa2f5c5eb007d 0x8401f49af93e2 0x246648c803e8043 0xfa4e0cd83007d)) (q (w 0x27ec01f49c39a5a 0x271e5f5803e938b 0x2b620b7c16f007d 0x369401f49d78bfa) (w 0x27ee56b803e93e3 0xfa4d6c9ad007d 0x292401f48af915e 0x34e069803e93ff)))))) (q (q (q (q (q (w 0xfa43fc5fd10fd 0x17f4600495392a6 0x15662ac803e940f 0xfa446c5fd1119) (w 0x25d401f4a299542 0x28e65f0803e92eb 0xfa246c5fd0919 0x2e3c01f4197832e)) (q (w 0x17a62f4803e9483 0xfa523cb7f007d 0x1d6401f4a4996a6 0x292e580803e8eb3) (w 0xfa529cb43007d 0x20a401f42f585ea 0x228e451803e9053 0x180a52ecb17007d))) (q (q (w 0x104401f46038bfa 0xc16182803e8823 0xfa53acbb5007d 0x2eac01f4a7194e2) (w 0x2a4661a803e9513 0xfa06bc5fd01ad 0x304401f43818702 0x2916522803e8bfb)) (q (w 0xfa234c469007d 0x24a442b403f9b0a 0x486090894c9253 0x2a8618687fd09de) (w 0x349a553c53d1955 0x21dc55bc42d0a7a 0x335c2d44ac390ea 0x2b1e216873f0cb2)))) (q (q (q (w 0x2132564c4d31135 0x20ca566c8490cb2 0x214a567c83f0cb2 0x179a56bc855051a) (w 0x280a56cc7fb120e 0x26f63fb87f9137a 0xac438782db0c0d 0xc1a303cd4f0cee)) (q (w 0x1d44fa430783e2 0x66e226819a8e1f 0x113642b86e11091 0x26e24fac4231081) (w 0x1b844194add856e 0x1f2c390882e95bf 0x2bce1bd8dd295c3 0x200a293cc270a4d))) (q (q (w 0x13b446e827906fe 0x200a580c0410236 0x9e613c876301c2 0x19245e986571661) (w 0x10fc1e48989108a 0x267c046806b015e 0x1240208c2f04f2 0x9e641d8b1b1602)) (q (w 0x30dc08b81a10ec5 0x68641d8b1b04f2 0x67661b80910339 0x714057806b133d) (w 0x2764144893484f3 0x31944208bef107e 0x674617827900ea 0x21144c48d4f131a))))) (q (q (q (q (w 0x20bc0d088c709e6 0x124020851b06ba 0x67641d8b1b1602 0x2b4057840b1a1d) (w 0x22fc13786ee8343 0x324a137c5d703ee 0x10fc4c4427989a6 0x164c22f8ba88ec7)) (q (w 0x175c0fb8b1b133f 0x216c5e388b683ef 0x216c4258c9293b3 0x1f4439088489097) (w 0x175c4bb87e49603 0x1d0e14787428fcb 0x23a631f88e906c9 0x20bc41b869d0fcd))) (q (q (w 0xa7c03680b6962f 0x2c862698af680db 0x1cce00287331461 0x353a1e0c3c10ea9) (w 0xf3c26047558d8a 0x179254bc0af152e 0x22ea2f2c6d913b6 0x2b0431e853b0c36)) (q (w 0x1f7c4e18389107a 0x297419a463d9076 0x120c5b188410c7a 0x20ec517850f0a26) (w 0x1c74473871b119a 0x24ea19ac845073e 0x21a429489af019e 0x2e2c04f88448c7b)))) (q (q (q (w 0x20ec45d861b099a 0x1c762418a850a8e 0x21043c88d450161 0x2c641d8445088e) (w 0x16405883af0365 0xe241e2883300be 0x22d43ef88431006 0xe1c1ea89270e3a)) (q (w 0x120c36f86c1150a 0x18f429482cb10f6 0x2b9402cc83b0a8e 0x2e2c45a89c31006) (w 0x14a41658483150a 0x295a058c83b0c7a 0xe7c28987250c5e 0x22643f388b5099a))) (q (q (w 0x18f4241818b030e 0xcd402c41879076 0x295401884cd0aea 0x20ec49d8909116a) (w 0x2c624187790162 0x200c572873300b1 0xb2c2418a850162 0x1de441d863d0a52)) (q (w 0x1640a7818680b3 0x21042668ade80b3 0x1b746fd83b28163 0x2c4266839f0e4a) (w 0x3c409282588163 0x14241fa893b03ca 0xe7c392891f00b2 0x1d405884cd1076))))))) (q (q (q (w 0x6043f341878bfa 0x53c031819303ca 0x1d42fe81870d82 0x247c46380590276) (w 0x133441d839f0e4a 0x14943f340b18162 0x200c6338185087e 0x151c5268215029e)) (q (w 0x22d402c848315da 0x4ee0588a7101e2 0x1a3c38d894b0d11 0x20bc3f387cb07f6) (w 0x200c57281851492 0x29c407888b5019a 0x15140c1860f1066 0x120c058813b00b2))) (w 0x19b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,1026919682631073927),(6,1121528812863610958),(7,136903694917801),(8,657604719695413264),(10,435608955238972847604703758254281460989962),(12,1117019163707261062),(16,119861197521010),(18,136903090692231),(21,55315034689386229911437448),(25,5030634339535196795101708847538374),(29,6752269527285920596103),(31,1121515066619011186),(33,8080619704192298377230),(34,14362820694),(36,14362787926),(38,8486484177386846404808),(43,1058472916629209118),(44,8338914727844826202166),(48,8670996659618042208442),(49,114363102093451),(52,2351184),(54,72845455256526777952116872),(56,12618117929805699014681),(59,963203791195364248658964037649),(61,6107578394),(79,8121122904),(80,9187460451637516640371),(82,8892389114798788804784),(83,75264524642111064458494120),(84,12322933995829930942478),(85,166037463367722),(88,8080651303613637738550),(93,14315123807346273828881),(99,916177787583101432530488442964),(100,116560246309013),(101,126456119214201),(102,71032472544637734643187766),(105,69823546689005306452033650),(107,950359589014364275),(109,1121528809910419486),(110,134156593750204),(111,75264524642109967228846253),(115,16617155269953007911884985071055224838),(117,465519862336850895076083253388),(118,534854175943384603354314457224),(119,127008760782983),(130,11437373171306787553299),(140,824242854582894622),(144,75264155639668449299849369),(148,62129387012176),(156,114363102503110),(157,8080642292016336486454),(158,8855473046524315656291),(159,157232243359766),(160,157232243326990),(161,8634058098081557733406),(162,968389382498607239),(164,114363102060679),(168,2454429083796157685610325590999074),(173,916146359274931756155043266610),(175,9150670557278186832060),(181,122407096840672632358789126),(182,1540279456911474758),(183,9187559539073642471538),(187,32439284260886),(191,8855279415932480438384),(199,9596821526),(200,23623041104),(201,157232243359758),(203,9187505468389987778674),(204,190221619118106),(205,279804675123404140096965189666),(206,55012028466727877189181494),(208,4624914332128403415690150440697992),(209,9187523509178924064952),(210,8523422700980246069390),(212,1558308699096408138),(213,1117025214175772877),(217,2883664),(218,1540279456911376406),(219,1540278906820018198),(220,1540279456911474710),(221,1040450824827379878),(223,1049465171377447046),(224,8523413693780991590534),(233,62126098366502),(234,80273610948643),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,124804368777350),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(249,15052993573043837698114),(251,1121528809977520273),(252,972895730502393991),(253,1558295504352788506),(256,925756),(262,91282533294887394091450382),(263,1062978718636040331),(267,100066833784966),(268,126456253825191),(269,128100688592944),(272,7302553858654636807934968194465862),(273,1080967826968477808),(275,69823878815974173909311670),(276,9187564045975429071030),(281,132506923434153),(283,1040455771153162409),(284,136355549880457),(289,2271899778879121177442568313651206),(294,10994736881380184383498),(296,1058466322915647630),(298,8892389103253648261258),(299,8892357580805170086086),(304,901329760518984575619112189995),(308,1085496717980704954),(309,289712427268387664956875931682),(310,1058470170803470504),(311,1121528813064659058),(313,7342448203917374709791),(314,1121528813870096557),(315,1504246261309063182),(316,991319),(326,517972787932479526),(328,74962256293718162583183475),(338,16107610289),(339,16107577488),(340,136349643120727),(342,1121528264315601077),(345,19109863487005265641663498873737625634),(346,1085497268072161446),(350,11289668611578937106450),(351,11289920813158069854226),(352,2312442300355490579888528234397714),(353,136353804386393),(354,8892357582454437519499),(355,102816485367922),(356,100617327632498),(357,102816350888050),(358,136905372663886),(359,62124957245454),(360,69823399137573463825432678),(363,5050894460773731803735194545209366),(364,58830449360938),(368,1116979579207753758),(369,8670987641972487307402),(370,8892389114798788903100),(371,217),(375,1504246261309030414),(377,30238918754318),(378,8892371100400883523698),(379,1504245711217672206),(382,9187577545775973195927),(383,9150670557277918281843),(384,299615645461887276137289482254),(386,9187451444438664429682),(387,1121528264047124661),(388,65288746528717261354746001),(394,2080555022),(395,136351858475160),(396,2621457),(402,427411269541433626037819477481425268195334),(403,136123914096138964260731154650329780404230),(404,32989308600346),(405,11585037213481465954335),(408,1121525514999611506),(418,960671695881713977011655163933),(420,216193674915266574),(421,247606446115881701997610811420),(422,1040450275608494287),(426,26390359621646),(427,103915124400186),(433,8782530966338483356790588807725070),(444,2434136767347830231678982132613144),(447,118210990121095),(448,9187514494833447780466),(449,247725469376626702),(450,1794261),(453,47834058006550),(454,1639371844329496620),(457,2332739578539236703331272805072930),(458,12027736550504451858438),(463,2883672),(464,50029859676174),(470,5906071600),(474,1058472919313989746),(475,170434436587575),(480,127008157278374),(486,1121530461996646552),(488,716158662482206859),(492,303),(494,7017998479299016757760075512365062),(497,12175256455500821782538),(498,1117024664419754118),(499,12175328519691929477130),(500,136902956515442),(503,1085496717511073962),(504,1053967121804583059),(511,8634062630277010899082),(514,1630361895557537869),(516,75264524660125465249964237),(517,1085492868750647441),(518,113813212414094),(520,571993588077137183757495582822),(521,1058470171944542378),(524,435806883542358030672054009992),(526,3691397142),(527,7584153680),(529,63225878470678),(531,1504246261309063238),(532,420),(533,428),(534,424),(535,1855615551587426392),(549,8855419042361449373723),(550,1080977172749549626),(551,1117025211356913779),(554,62569475050789542951002254),(558,72845344589573134576918664),(560,32438948806682),(561,72846340947968886107070640),(563,132502963167313),(564,75264044954694361174982770),(566,12618090908207934595091),(568,8892393620048958431377),(569,463919145969901590),(570,12470512453668838203410),(572,118211795902578),(574,120410819158130),(576,117112149532786),(577,120410953375858),(579,118211661160562),(580,120410684416114),(581,1117025214175510701),(582,8080637785666051260531),(583,981901281160478835),(586,112443752355270242096021554),(587,13873626949019069382708),(591,65289853522526062416937096),(593,75264524642103368145567896),(594,71032804604059206840533146),(595,517946396431958042),(596,8670987648569691291786),(597,75264635322574959376261330),(601,2080587798),(602,827016490278240978391219650574),(603,720976),(604,1450044),(611,8560329705974331482318),(619,68916704772862492212977809),(622,963883580156223566),(626,1085496716772851885),(629,53171148235782918548197830368667328518),(632,9187564045425471750222),(634,614091105273031192835504939157),(636,9150553451042148909206),(638,74962256289177175332093982),(639,708176662587380121594640662619),(640,80),(641,10552519497145680912398),(645,255045873673483131460744527882),(655,34760307072599182939512861),(656,1504258906229694481),(657,62127708823574),(658,43982545698838),(659,517963990832963606),(660,1017933926738837618),(661,71032472508611135775236211),(662,12322888959833657655327),(663,69521130654046725679235086),(664,5301854230),(665,594280738954618910552880185402),(666,58827899101234),(667,50033618018335),(668,56628540211214),(671,549957784193497929607120731413282958934050),(672,6107537434),(673,15705333875),(674,129208120270962),(675,15705358563),(676,15436898419),(677,1288077325875011610),(680,9150548929847785488473),(682,1035927979517337616),(683,43434400538649),(684,120410818887794),(685,129206173802666),(691,8855256894083166822423),(695,8043618172539943247899),(703,2080555025),(705,118211527385238),(706,13282160193960348811304),(707,891425031574052344718489354278),(715,199027308986435),(716,75263971163203469512474738),(717,1117024664621465768),(718,1080992019110232232),(719,508966133601353745),(720,991257),(722,132504910004400),(725,124258908258418),(730,132506990379184),(735,129207784546474),(738,50033081147423),(739,19260727325),(740,1639371844329504812),(743,856725237389638850569405161502),(748,1121528812594897041),(749,712729),(751,1044962122311057585),(753,517946946456313882),(754,1445717610041507888),(756,136903694557298),(757,68916852360312683276427378),(758,1932092074401251350),(760,136903291977842),(761,1117024662808625240),(762,1837523628850692121),(768,11437508310083813433366),(769,1666451723256750181),(771,517972786523103285),(773,134705409843314),(774,1085494517682217105),(776,124808731189362),(777,134155586912370),(778,134155586650226),(779,134154512908402),(780,9187505487633588879541),(785,41),(786,416),(787,16712114290),(788,136905641074802),(789,136905640812658),(790,16443416690),(795,136355884990579),(798,68917110632761708053446770),(802,1085497266461343889),(803,8486470661086043594866),(807,9187577554574280941721),(812,486447589735653418),(814,10552519497144875606038),(815,14351864145614343323654),(816,8043748803866770071667),(817,14499438098204019736582),(818,14647012050793696149510),(819,14315123789751604543522),(820,2883793),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,43435675607057),(826,355814609682423830),(827,3547451),(828,8121024600),(829,1080966175620202544),(830,4169432579003291844622),(831,3186967),(833,10552519508142810456086),(834,3514649),(835,3547417),(837,50032745373715),(838,5301854234),(839,3383583),(840,1117024663345430617),(843,48),(844,50031738740758),(845,1117010367815032890),(846,50031738740750),(847,14942159955973921456143),(848,3187015),(849,136903694680178),(850,14363025563),(852,17),(853,270248416456818714),(854,71032730763035317487394954),(855,56628540162062),(856,8634058125027780444298),(857,1098998170074448028),(858,282282671486287056044932120607),(861,3383607),(862,842271545871089778),(863,7674777888648294695046),(864,986406529451376754),(866,3547447),(867,113),(868,74962293182703809349656776),(869,65289927304997659861041304),(870,1612345298024710199),(871,247606446115877198397983440924),(872,80273610948675),(874,75264044968212307621019794),(878,3547457),(880,7584022607),(881,3318091),(882,950361788171845811),(883,14942313105852063088706),(884,15052993570294320398402),(885,80273610948709),(886,1058470170803519626),(887,1085492869220245680),(889,711649014735487006),(890,129207784661197),(891,927827290380279867),(892,3481935),(893,3514703),(895,8121098328),(897,1035908187906162790),(898,12507189738243388162054),(899,3383639),(900,3449175),(901,3514711),(903,113812741693455),(904,157235464626198),(905,1292583126337929242),(906,3514715),(907,8080583716077814079510),(908,1121511768218574962),(912,483357),(913,1080944184179867760),(915,8043753311868605218931),(916,7564079388915934544008),(917,8634058129426230091926),(918,62126098268182),(919,3449191),(920,981902925864427635),(921,571997215260460432664879874187),(923,277330306866150144393750085666),(925,16174227544),(926,3416427),(927,3481963),(928,132506923434160),(929,487304290122605574901487157185215698616354),(931,9187564043225643262066),(934,118211795632242),(936,65289410679054060817121415),(937,8412701699742960402574),(938,311),(939,98416425255046),(940,616566986015747814076620333170),(941,1589833896957722674),(942,3416435),(943,3449203),(944,124259244089458),(945,14026743895),(946,963870386419859479),(948,1053922586415644778),(950,64685132227683028016971790),(951,1878064273109434418),(953,1058473471284658290),(954,1080977172481056822),(955,1026919683100868776),(956,15168348274),(957,1058472918307479666),(958,1085497266528002164),(959,616563963442885807079053992070),(960,9187523502580377649304),(961,4243215057748501389391),(962,21475319837),(967,8892168412026620747834),(972,124259109585010),(977,1062978720179503218),(979,247718872306892822),(981,810742502202212376),(985,363),(988,1053941280395296874),(992,8523377665534265466995),(996,8523368657784717566090),(1001,1058466322848489614),(1007,986407080079966322),(1010,1974445),(1018,972895727079022663),(1022,9187559539076192723097),(1025,819735405792378934),(1027,837749804301860922),(1028,972895729294139506),(1030,927821796849270862),(1031,824242854582894678),(1032,14315123807345938333762),(1034,981864992377716826),(1035,1504245711217672223),(1036,216193674915266577),(1038,1121515066753458290),(1040,986399381619105906),(1042,2914918868503522131982),(1043,124259378307186),(1044,72846304004942792456896626),(1046,8634058125577939419334),(1050,684626314170916880),(1057,8080646800015688802418),(1061,136353804664890),(1064,1121528813870317781),(1068,1058472920589443186),(1078,616563056342643159948204327046),(1081,1396146124343132175),(1087,846820508149126327687409426454),(1088,1080950781652107279),(1089,131955220398129),(1090,355825057190371350),(1093,1121520564580032626),(1094,69823399115032921807872115),(1096,15052993573043099418649),(1100,559615093345517799776568885302),(1103,1035926881885814886),(1105,9187505487083833065586),(1108,1117021912754921587),(1109,136904365719666),(1111,9187505481584932495474),(1114,986407080079450226),(1117,1099002568590942322),(1119,136905036890226),(1121,124256962101362),(1122,1117022462577901683),(1123,15302598865),(1124,113813011112078),(1125,75263159357832243644145800),(1127,2629919),(1128,1040449725315760270),(1129,1117019161626460249),(1130,1035930179346415677),(1131,1117024659184681049),(1132,972895731106373811),(1133,1288079525166702614),(1134,65289927066290934544212104),(1135,770202407363797126),(1136,1058459725644046478),(1137,3547184),(1138,2351152),(1139,3449209),(1140,66528238960700),(1141,238053864235030),(1142,136904768422002),(1143,1026940026482163865),(1144,3383599),(1145,936862535235281035),(1146,972895730905047175),(1147,193519952723999),(1148,2892063),(1149,1121511768487010418),(1150,4464634540572782411798),(1151,1504246261309030431),(1152,23622967373),(1153,8855486620552029077654),(1154,1630427866859126826),(1155,1080950781651853342),(1157,3481959),(1158,927841589400092687),(1159,3221569574),(1160,74962256293718162583183510),(1161,972895730972352647),(1162,8412692696942356586638),(1163,69823878775441777262977166),(1164,68312278770055771986509938),(1165,1026937277300465809),(1166,8412670174545636294795),(1167,3547423),(1168,1360143716006101034),(1169,2621553),(1170,1288061931101593614),(1171,986406529921523826),(1172,1080966175620202557),(1173,114363101405199),(1174,8412683683694915035271),(1175,1035947225669755014),(1176,1288079525166702606),(1177,8634058125027579117706),(1178,1360145915297792014),(1179,515036254908636992201424986248),(1180,3375152),(1181,8412701704137785655410),(1182,8043712770668483002454),(1183,963857191877664907),(1184,1288059732078305294),(1185,27649572944),(1186,16375980203),(1187,29922832695026112912244742),(1188,1288079526509109279),(1189,132506923630800),(1190,1121523864993988761),(1191,124257364779122),(1192,1121530463808848073),(1193,9187564043223428407410),(1194,396360749754302478),(1195,69823878784447326914224270),(1196,3514721),(1197,2892097),(1198,492747478663925329136632426847865212829730),(1199,8523382168583599734931),(1200,1121528812326690992),(1201,1121520564311597170),(1202,166033839439910),(1203,391843407506694170),(1204,1040449725382910154),(1205,1121528813870252205),(1206,8338910223695174844530),(1207,3481903),(1208,7583612942),(1209,1396179110363324454),(1210,8523364149785433104498),(1211,177),(1212,1085481323139809415),(1213,1445703312833036319),(1214,1121525515335155826),(1215,1121524965713928361),(1216,1058472919582482546),(1217,391851652568793113),(1218,1099007517198532722),(1219,396360749754302486),(1220,8120885328),(1221,287),(1222,3547439),(1223,8412701704141678436551),(1224,1117010367546597430),(1225,396364601333694486),(1226,3514655),(1227,1876156),(1228,9187559539074112217202),(1229,8080642265625910141042),(1230,1017933924591100018),(1231,9187564045973415370897),(1232,569518312461471699435135221875),(1233,247607957051781775102520213519),(1234,515036254908655010448426500232),(1235,3383631),(1236,508955141706661902),(1237,3416411),(1238,136904768684146),(1240,9150670557827942711496),(1241,3800425643785433899033),(1242,23623311447),(1243,193522167373904),(1244,58827831918618),(1245,8486470663288824971398),(1246,896339319089276680710371368990),(1247,1022419930287661190),(1248,1121525511442636914),(1249,571997215002210520882378014834),(1250,127243907139973097386860582),(1251,972895727683526770),(1252,100954161428869262558674958),(1253,2629720),(1254,8412701704141543784598),(1255,132505111175335),(1256,75264044954698759489904775),(1257,8486340030308973068315),(1258,8121098265),(1259,579422134970316159343226077299),(1260,747790745615525802462866235440),(1261,3481969),(1262,129206173802669),(1263,1040445877024596103),(1264,3221536782),(1265,9187564041576308662476),(1266,101716705247376),(1267,113260302041103),(1268,128107534688406),(1269,264949393987766173110248816646),(1270,1035947773277192231),(1271,409871001766641678),(1272,68916815462319288170643570),(1273,188574365188184),(1274,8855256873742201479190),(1275,7600896314770914394139),(1276,189),(1277,136904365981810),(1278,1085481323139833991),(1279,1058473471284396146),(1280,1292580925502439455),(1281,1630362445917470779),(1282,1360145915297710094),(1283,981904029939548275),(1284,2621629),(1285,58827899101210),(1286,1117021362931564587),(1287,8855274911783164182555),(1288,33853944681719847509622818),(1289,1058466323519627465),(1290,1085492868750647503),(1291,11585073225236054728730),(1292,129207784136843),(1293,1058466322848465038),(1294,129207784038539),(1295,202317723697256),(1296,1860035030454779926),(1297,1657391190909968401),(1298,936862535235387531),(1299,132506923581610),(1300,68916815466834981419073650),(1301,968361341193633816),(1302,13651108582383788974135),(1303,15302615240),(1304,1040455772025569414),(1305,1040455773166624934),(1306,896339318646771018263444283420),(1307,837768498281513018),(1308,1121520566325100658),(1309,1058460275534192779),(1310,810742502202261534),(1311,1085497268072218825),(1312,9187505488181733982322),(1313,11438062316066542846002),(1314,71032915262005098922950770),(1315,8080511648040630501465),(1317,1017931725836279922),(1318,1058466323049865370),(1319,16107307057),(1320,119861130453138),(1321,1098998718152204402),(1323,1026938926634991766),(1324,1026938926635032726),(1325,986401573326790715),(1326,8671010171516301705330),(1327,968389382498336903),(1328,126458267345102),(1329,125358487199944),(1330,1693419988130127897),(1331,124807254859944),(1332,9187577558973267247304),(1333,2312442301262406305528384630046738),(1334,1085497268072161425),(1335,129207784399021),(1336,986407080079573106),(1337,1914091971287842864),(1338,8338896712343852466290),(1339,1058466322915647686),(1340,63228026216474),(1341,136905573990569),(1342,118211594494102),(1343,30239925600278),(1344,819734300642762767),(1345,12765664862997775466522),(1346,120410617782426),(1347,1288077324264357913),(1348,968391028141899890),(1349,1085462078800461854),(1350,119311374590104),(1351,127007620407462),(1352,8080642293117458972786),(1353,75264635318065312367788238),(1354,7505387856700126030729720984199195),(1355,4361238062473167932601977978077324),(1356,131955220938833),(1357,1121528813870252208),(1358,119860593516682),(1359,193522167308361),(1360,1121528263040491673),(1361,564565645462391544464620978314),(1362,1040449725517127830),(1363,109412029908202684592807978),(1364,129207784562893),(1365,193521630511183),(1366,8412683688093565460615),(1367,119311374549144),(1368,335),(1369,118761685926023),(1370,114363102478471),(1371,517973337956999210),(1372,8486466158589753508040),(1373,7584186447),(1374,8670996659617572446408),(1375,359),(1377,70730646877534465519370282),(1378,1121523315976634537),(1379,69521277926230652866912298),(1380,1117012560395837527),(1381,1121523315976364201),(1382,65894058065284569856688170),(1383,70729761325728686972256298),(1384,1040455772629557383),(1385,1121530463808970968),(1386,8744783628215493673102),(1387,70730646787462470421659686),(1388,111230030553349177867632670),(1389,131955220480078),(1390,517972784979566618),(1392,102266796474422),(1393,1747458235386396716),(1394,1058466323049701515),(1395,1612416766616289350),(1396,1396163716932059167),(1397,6715299469140554866704),(1398,1040450275608510671),(1399,8412701700842337722507),(1400,75264635367604908268863694),(1401,136354006147224),(1402,936862535235395729),(1403,66528037625944),(1404,1085497266528002136),(1405,8043708259925788049435),(1406,3547196),(1407,60),(1408,113262181187662),(1409,1121528813870317737),(1410,647185),(1411,1085496717980942542),(1412,1117012564556595289),(1413,113648177664750485859344414),(1414,2068998919981883390543564107759622),(1415,8523368657784717525126),(1416,62129386946608),(1417,118211594018951),(1418,9150666050928169386062),(1419,8043618185734217187342),(1420,157232243359761),(1421,15302459549),(1422,1666456664415027250),(1423,1085494517279621265),(1424,66528037625943),(1426,1085494518957662409),(1427,1121523315976626377),(1428,1040450275608436886),(1429,91282533493061179851276302),(1430,132506990485703),(1434,1080977170870697999),(1436,1044962121573015718),(1438,1085496712611577990),(1439,127558852591715),(1440,1085496717980950733),(1442,932325396946477086),(1443,8486213926214093299735),(1444,1080990366620844071),(1445,119856431841329),(1446,2891836),(1447,8892371093253520957623),(1448,1040456872946753735),(1450,127008761258150),(1451,75264229273503114548084790),(1452,56631426072614),(1453,8707921672962785788107),(1454,103372308125965243355119638),(1455,1040450275608019079),(1456,8855473096552094556231),(1457,1085496717242679497),(1458,8486322015906839584791),(1459,132506923507913),(1460,1085495068847710408),(1462,1080966170586767418),(1463,65287861012938631364616327),(1465,8560329700476840362167),(1466,118761684885527),(1467,125359024046237),(1468,1040450275608092807),(1469,972895730904850567),(1470,968374535332282392),(1472,1044962122311057576),(1473,1121523315238314134),(1474,1121523866068074712),(1475,9150620967646654177296),(1476,8043618185727237677083),(1477,1121521666105204940),(1478,1121523315976560841),(1480,8560329705974532849870),(1481,1121521666105114777),(1482,9150296712869919252510),(1483,136904768413877),(1484,8523368657784785199302),(1485,9187523510829668040857),(1486,1121528812863414441),(1487,1121528814138753193),(1488,118477903405421912725274630),(1489,97318256050320),(1494,131953878229050),(1495,1121521666239439063),(1496,463914196288331787),(1499,8634112156672665083962),(1501,8634112154473641828406),(1502,1058460275534078091),(1503,8486479672687237652682),(1505,1288077325875011598),(1506,1121528264047395029),(1510,1058470171206344843),(1511,1085492869220409551),(1512,1085496718115168473),(1514,13208413748962376736809),(1515,3506207),(1516,132506923630673),(1517,125358889853128),(1518,8670996655769617293516),(1522,9187564043225576104141),(1523,1058460275534569670),(1524,1085485721589465289),(1526,1085496716705767622),(1527,1085496718115152076),(1528,13208332681419566997559),(1529,1121528812326559913),(1530,1932087675817869326),(1532,14905446625006609326090),(1533,1026907036972097673),(1534,13355924648406880313355),(1535,1044962121035997319),(1537,72846304000435343800713398),(1538,1040450275608486038),(1539,1121523315305160857),(1540,100067437764751),(1541,1121528812259319953),(1542,1067478470241165512),(1543,1121530463137489065),(1545,2891889),(1546,936862535436583047),(1547,23623245903),(1548,5903674262249538740366),(1550,16107814990),(1551,136903694680245),(1553,1121530463204966609),(1554,8634116677871190278351),(1555,343),(1556,32437673631758),(1557,116009685147786),(1558,8892389116999087227068),(1559,6715331001493094449206),(1560,132506923630768),(1561,9150404803113427607606),(1563,5903674260600472608903),(1564,8412683685340961161351),(1565,8043600130098720235574),(1566,123615100291544634567647238),(1567,1747451634491203618),(1568,1639371844329545772),(1569,21475319861),(1570,132504909906065),(1571,1819509228529131554),(1572,819754099772031030),(1575,8412692695292820635663),(1576,981904030141407378),(1577,262466865186225991416331493382),(1579,71032730812578762820239498),(1580,5906227217),(1581,7637771781922016583734),(1582,12765556771658043711519),(1585,104576326557677776622018591),(1589,3547153),(1590,8523422703179605336263),(1592,238051180077078),(1593,65289927304997658451706002),(1594,14698479797),(1595,1966224),(1597,13208386729564038815782),(1598,8670996655768945770638),(1599,968388282986668167),(1600,1085494518957547689),(1601,8892141388778314014750),(1603,1121528814205984944),(1604,62871558931738411075223692),(1605,209),(1609,88),(1610,15839207605),(1611,16175112368),(1614,1058470170803527819),(1615,1062978719843827884),(1616,1396179110094872614),(1617,1085481323139948679),(1619,8671005660219421343883),(1621,13355924648408021327914),(1622,6715326496793754263686),(1623,128103306305670),(1625,124806650757288),(1626,1026919682631073959),(1627,1693419988130340967),(1630,1012654900665982928595003260938),(1632,1080950781651591198),(1633,1396179110363324438),(1636,1026919682631098536),(1638,1035941176207327271),(1641,9187564043226314096808),(1647,1053944579600334891),(1653,7896044219949998620695),(1654,8486186851288941322263),(1657,1117019163639873575),(1658,1085495067438088337),(1663,1396163716931960863),(1665,21475762236),(1676,136903694655641),(1679,413),(1680,321),(1682,114363102445583),(1685,1058466322915647623),(1687,117570471193471488694116358),(1689,491551),(1690,129206509478058),(1691,1085496716705767594),(1694,117570471175457090184601610),(1697,1085496718316142761),(1698,8892357563211104788625),(1699,75264524642109967430238414),(1700,491568),(1701,3959816221),(1702,11584825526706189361181),(1703,432),(1707,925775),(1709,170434436194342),(1718,1080980472493310064),(1719,11142108172536653242382),(1720,1121528813870317752),(1722,391843407372533791),(1725,1085494517749383337),(1728,8671010166567827783815),(1731,206716307046487),(1732,13208332681419566997542),(1733,1085496718114914480),(1734,1121530463137374361),(1735,1080962878159519856),(1736,111829881506892948957519927),(1739,1121528813870252237),(1740,12765628834200420605963),(1741,1026919682966642856),(1742,856725236208822013031818412063),(1743,13208386729564038815799),(1744,113648177709826069249294394),(1745,3959676957),(1748,1080992565912535083),(1749,927843788423381007),(1750,136354139668508),(1756,9150571414852989083675),(1757,1116994972370542650),(1762,1085496717980680364),(1763,8671005666816961405067),(1766,596757829619378413292138127536),(1767,574473094970082798742581854344),(1770,1022435325195247754),(1771,86447051521488347440865294),(1777,1080981568514555993),(1778,136351925338170),(1780,435805674616520401644369838214),(1782,92487031332919954129707026),(1783,203417369329699),(1784,409872650027130902),(1786,136353267515470),(1790,74962293182703809685225672),(1792,616566986015657720641381187614),(1797,8707921659766498492554),(1799,1080983771161509969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c040866d1121 0x109c17b839f0882 0x1a5434786f90e36 0x20c440088390e22) (w 0x1f7c41980f10712 0x1eb405c83d50276 0x79409287e7022a 0x33436083f900b2)) (q (w 0x33605888b514e2 0x20ec0668b510a8d 0x16605887df00b2 0x28bc3138b6712a1) (w 0x3360038a308163 0x17dc21f8b4d0365 0x60e0a789548277 0x18920c2c75f0851))) (q (q (w 0x1b1c2b341879356 0x2c0c3c04215883a 0xd944ad89b484b3 0xebe14a8920866b) (w 0x265a1d9c4b9192d 0x14021d9c3b30676 0x4bc330419b8336 0xecc36388a687f7)) (q (w 0x114414e85e68767 0x1146354878a884f 0x1bcc08c80251729 0x116c5e2891a8973) (w 0x6dc266838911e6 0x119421487090372 0x1ffc22883b30fde 0x46408e80f10196)))) (q (q (q (w 0x12e461381b88a13 0x11940788509127e 0x2942284c7ef01a2 0x27cc0dc457581a2) (w 0x945ff87ff0af6 0x3c449f81330972 0x14243f780d108ca 0x10f45a284508973)) (q (w 0x10a438481b70712 0x1194078857507ea 0x12e408c87ef01a2 0x29a417e888c8233) (w 0x27543ff41b7811e 0xbf40db845085fb 0x11e424e8b7d0ff6 0x34447a86f306fa))) (q (q (w 0x23ca0dbc119097a 0x1bcc25f845108b6 0x34408c84bd11ea 0x247412b41b7836e) (w 0x1fea162c3b3058a 0x6dc16282fd8d8e 0x34425e88f50de6 0x10da08cc119097e)) (q (w 0x63a0dbc08f1236 0x12e621e811901e2 0x1974284c1690e25 0xfd41ad879b0f26) (w 0x11942bf83d50022 0x223454784108aeb 0x15d425c44118aba 0x34408c84bd11ea))))) (q (q (q (q (w 0x142446d457581e2 0x179e36388568a13 0x23c21d849b1235 0xc522fec3b30aea) (w 0x11dc48d860f9a4a 0xd6c4038509102a 0x12e41ea85750bfa 0x119407884bd11ea)) (q (w 0x12e61d9811901a2 0x114214870916b9 0x4cc012835b0a13 0x12e4068846501e2) (w 0x12742ce864e8267 0x246c22d84590aa2 0x1c24008843b0372 0xc5421486a900ea))) (q (q (w 0x7b40f581e908ca 0x1264627449d8766 0x474407849d062a 0x46406880f10266) (w 0x1422099c3b30972 0x7941ad802508ca 0x15e40f2811d0af2 0x12e406880f10266)) (q (w 0x12e452841339856 0x262c32e449d81a2 0x14263348a248973 0x10f20dbc3b3036d) (w 0xfd4284872511d6 0x4cc24e811901e2 0x4ce2f6842a8233 0x1194099835b0089)))) (q (q (q (w 0x293c1b3449d8712 0x12fc078849c8a13 0x141421e41198232 0x34409b80290062) (w 0xa5c40c40318232 0x3440188a50852f 0x289c0cb859a8063 0x7b41c3804107a6)) (q (w 0x7840f481e503d6 0xd344798be70262 0x464068891b155a 0xc423c84bf097a) (w 0x10c46e741eb8766 0x2cf42e085bf0b36 0xecc0f081e903ca 0x225c4f6829683d3))) (q (q (w 0x2d2214bc7f10f36 0x5041a4869514e6 0x15f433e434d80ea 0x1fdc3fd87ff040e) (w 0x293c03a834d0fce 0x10d42de843f0b86 0x7a41fb82c500ba 0x151451841e988f2)) (q (w 0xf2c60685bc858b 0x26c35f88df07ee 0x34407881e90766 0x47c16281eb08f2) (w 0x46401884bd097e 0xe1c1e489ac83d3 0x237c1fb85bd082e 0xecc23c809b0d7e)))))) (q (q (q (q (q (w 0x7ac25f84bd03d2 0x167a0f4c031023e 0x1a644038339029e 0x16ec30a86550b86) (w 0x1d5c40a80110e46 0x285437981e103ca 0x7a421e843b07ee 0x12fc06880f1023e)) (q (w 0xecc0f5803108f2 0x14cc34c829683d3 0x29bc004429789fa 0x253c15383170476) (w 0xd361d98331052e 0xc5c11d8a670cb5 0xa5c30585b1054e 0x7ac07889ad069a))) (q (q (w 0x10f401783b50046 0x10341c383c9142a 0x244c23c84bf0052 0x34408c81e90262) (w 0x8e1d98031097a 0x8c0f4c49b0e4d 0x8e01884bd097e 0x2b620f5c71503f5)) (q (w 0x247c4ed81411982 0x170c0d987250e3e 0x1d41f9805d0b7a 0x17653b843f1436) (w 0x1740f081e50b81 0x29dc01482571236 0x8c23b8a1b07e6 0xc425f80d101e2)))) (q (q (q (w 0x50437940238766 0x34407880750052 0x12fc2158995087a 0x15ec16b40298062) (w 0x2c4429e82070ffe 0x241c66087f71446 0x1f9c3fc878b0ff6 0x7ee6388d4e80bb)) (q (w 0xc5211dc57f0f39 0x8ee11d81fb1502 0x70468f874f00ba 0x95c0148005036e) (w 0x12f408c846501e2 0x120c2a18477097e 0x14141d980230062 0x353c36283b68053))) (q (q (w 0x17608c87e70fee 0x30ac3e48a8f05a1 0x12fc25e8b990aba 0x353c36282f0852f) (w 0xc5e20881fd054f 0x15da1a6c1fd13c1 0x1d4660834d0436 0x246c3fd8297062e)) (q (w 0x1f9c0788479142a 0x12f45cc843f0232 0xecc018805d097e 0xc425f84bd03d2) (w 0x12f40f4405d8052 0x7a60188029097e 0x1ac0e68c8914c5 0xecc48d808f036e))))) (q (q (q (q (w 0x1943088338836f 0xd4c11d88d10e66 0x5ec23c843b082a 0x11e40db818f0766) (w 0xfb420a843480cb 0xa407880650a3a 0x12fc0f4847900ba 0x46400281310062)) (q (w 0x3c4307406581a2 0x11e448d84b88233 0x3c403281190766 0x12fc0f4805d0052) (w 0x1d449940658062 0xa425f80f1062a 0xc4032805d0046 0xa638389428047))) (q (q (w 0x20d40c88a210e35 0xc6232843f08b6 0x294202ec35f0045 0x10fc01440658a0a) (w 0x4d416181490372 0x34423280f10092 0x126c50a402980ba 0x1aa400841198766)) (q (w 0x46421d8af500be 0xa425f812b01a2 0x12f416640118046 0xc2008c0110842) (w 0x12409a81490d52 0x17406880f10022 0x1c0c103872c8023 0x3c43918b0f1006)))) (q (q (q (w 0x8c095805d01a2 0x248c5a44029897a 0x1b1c42040319ab6 0x10a4338803100bf) (w 0xc602e8d1f0da6 0x150c23c84d718ed 0x4ac02e80310382 0xfdc1f683b30046)) (q (w 0x34403280110052 0x4408d80648023 0x4ca008c0d10046 0x1241c4846501e2) (w 0x1aba014c05d097e 0x70c21e4031848e 0x4601180110052 0xa12011c48f0041))) (q (q (w 0x1bec4c682ef199a 0x2532014c42b1a9e 0xecc1c3405d8b2a 0x4661d988ee80cb) (w 0x28ba09ac3b314b1 0xecc496417b8766 0x6461d98aa2831f 0x2e2a004c3b30011)) (q (w 0xecc5f741b78766 0x86e1d98bae83d3 0x2dda11dc3b3118d 0xecc61142978766) (w 0xd361d98b92862f 0x2c6a1c3c3b31399 0xecc61c43cb8766 0x6961d981a487a7))))))) (q (q (q (q (q (q (w 0x1dda1f6c3b30ea5 0xecc48a440d8766 0x105e1d98c6c8823 0x1b52218c3b31429) (w 0xecc5ed448f8766 0x12e61d98a56893b 0x11c225fc3b31275 0xecc66444718766)) (q (w 0x15461d989168a67 0x95a2bac3b31bf9 0xecc36442578766 0x166e1d985ea8b2b) (w 0x263a252c3b30949 0xecc6a2459d8766 0x16fe1d989c28b3f 0x1dfa205c3b30815))) (q (q (w 0xecc4f845c18766 0xb961d982e48bd7 0x366a2f6c3b3115d 0xecc48d45fd8766) (w 0x183e1d989568c17 0x13c2317c3b3179d 0xecc55e44f18766 0x19561d98aac8c9f)) (q (w 0x68a32ec3b31969 0xecc57741a38766 0x89e1d982268cc3 0x278a33ec3b310d9) (w 0xecc51446898766 0x1b261d98ad48d7f 0x65a36ac3b313a1 0xecc52041978766)))) (q (q (q (w 0x1c4e1d98b688dbf 0x1022231c3b308c5 0xecc3ac44098766 0x1c7e1d98c7c8e3b) (w 0x228a17ac3b305e9 0xecc52e472d8766 0x2961d980a48e67 0x29a3a9c3b31859)) (q (w 0xecc01940a78766 0x1861d980608067 0x2f72377c3b30ddd 0xecc5e847598766) (w 0x11a61d984688eef 0x135a3bfc3b31b15 0xecc30c44d78766 0x1f261d98bfa8c33))) (q (q (w 0x18f20d0c3b30341 0xecc058463d8766 0x197c1a183448163 0xadc0ae81590a6a) (w 0x5660ff820515ba 0x11d20aec0ff05e1 0x4cc24980c50e0a 0x12c043838f08e6)) (q (w 0x1fda062c3150966 0xe242b0857b0aee 0x574038867903fa 0x1c2c6a786c50f52) (w 0x18e43f78b950856 0x5761ad883080e3 0x21741a1cab1102d 0xa2414987950c8a))))) (q (q (q (q (w 0x219c2e1836d06d6 0x1ecc2cb86c70d2e 0x91c16c43458b46 0xece423837106da) (w 0x11ce57680111809 0x1faa23ac35d0fd5 0x6dc2394345868a 0xd122b0cbe50927)) (q (w 0x195c30b434586ba 0xd161a283b28b2f 0x1c16144833b0efd 0x28b23d9c36906ca) (w 0x317241ac36f06e2 0x20d241dc36f06da 0xdac1a14185830a 0x42c099434386da))) (q (q (w 0x7a241ac36f06d6 0x21a61d1847317da 0xd14432883510be 0x21b61a1885c906b) (w 0x327a23ac475106a 0x219423a85450fca 0xd1443285cb068a 0x11d44234185830a)) (q (w 0x3c42924185830a 0x81c5ac4135826a 0x1496314806488eb 0xdac0c2847510c5) (w 0xd34189418586e2 0x20d6363886688eb 0x84c1da4185830a 0x21ee2a2806090c7)))) (q (q (q (w 0x15142398827044d 0x5ec5098842844f 0x61e0c3883a911b 0xdbc1b58c2702d9) (w 0x5760c2815c82db 0xa546a585170f9d 0x2192448c15d108e 0x28e2451c3b310f6)) (q (w 0x2244433447d88fa 0x229e2a389fa9123 0x18c3f5843f0269 0xfd4360814f06be) (w 0x4d624181851062 0xdac0a7808b1049 0x2212412c7eb06da 0x1fac41284bf01e2))) (q (q (w 0x4d442e836d06d6 0x4d4096899a826b 0x632096c1851062 0x12fc1ad84b90a2a) (w 0x61441886d1025e 0x12e2096c12d0906 0x4b409381358a26 0xd7c24181851062)) (q (w 0x20c2096c1851062 0x5b20c6c18506be 0x5b6096885f09a6 0x13945ce881d1965) (w 0xfcc4518bbf00c2 0xd0c432885d0e3a 0x6343f5812d0766 0x614418835b1122)))))) (q (q (q (q (q (w 0x1faa096c16d10d6 0x614418818706be 0x21840ae884702db 0x121c2f8412d825a) (w 0x1dbc312415d8592 0x61e096836f06e2 0x21821b5c3411a99 0x20ec432885d00c2)) (q (w 0xd6c42383b30686 0x4b42a486251356 0x614418818d0fd6 0x1e5422d8834825b) (w 0x1fac03a807904a2 0x95c4334251831a 0xa5c68185110732 0x24940c987cf063e))) (q (q (w 0x353c4ca86dd04a2 0x6343f58bd7030e 0x5b443083f3025a 0x5b60a784b2825b) (w 0x1fac436812d108d 0x614418835b031a 0x4b41a28864825b 0x2040b38192825b)) (q (w 0x4b40798cbc830b 0x63620585f6830f 0x1822128c29d0d2d 0x64a1a1c5630fea) (w 0xad40bd434591ca 0x1cda15ac28503fa 0xdb632186410c3e 0x646559837f0321)))) (q (q (q (w 0x31fa1b7c485070d 0x128427c437188b6 0x1b1467f43b3898a 0x16644bf88ec8a23) (w 0x1b1c10a88408b33 0x66e096819a842b 0x704368c12712bd 0xa3c508471d800e)) (q (w 0x19ba132c265052a 0x2bfc311828b05aa 0x4b434b85f5083a 0x29c437a87328edf) (w 0x1ccc59446f58a8a 0x120c011473380ca 0x21642a884cb0047 0x1c5af83a901de))) (q (q (w 0xfac01045518a8a 0x1bd439985d10f46 0x197a37ac5450ec2 0x20e09680890106) (w 0x4b434680511a79 0x1e561ae87fa8e67 0xa1c18e88570e66 0x2fc16a8c3f0106)) (q (w 0x2d2417882ed0d2e 0x1b1c45288231082 0x25bc2148671183a 0x215a399caff085a) (w 0x1fae18e87cf86ba 0x225a3fac35d1251 0x7240e281750332 0x197c027804b0fea))))) (q (q (q (q (w 0x2543f586af002e 0x18944d58c771166 0x2d2417880f1017e 0x19c452182d5187e) (w 0x1a5c4528aff0852 0x1fae09688231082 0x1a7c14380510325 0x311c3f582fd1a7a)) (q (w 0xbc405f82d5187e 0x19c44b789951486 0x10b42158aff0d2e 0x208c4528b490852) (w 0xfc23f5c12d1082 0x24c305872317ce 0xe8c24c8119011e 0x24443df8c05034a))) (q (q (w 0x3c407c8049154a 0x265442083151786 0xb5433343f18856 0x1fc17882ed1a7a) (w 0x293c14783f104fe 0x2bfc34b86710516 0x210441188a50852 0x6921f8c12d0fd6)) (q (w 0x306224cc04901e2 0x188c337481d8392 0x1442412c12d0bea 0xc546a7869704fe) (w 0x6c58648318216 0x4cc268804b02c6 0x11ac29383150966 0x100c032401b825a)))) (q (q (q (w 0x7746c4881a89a3 0x27a459c41dd83ae 0x20ee3058bbc906b 0x154401783a90769) (w 0x15460788530805f 0x1cda423c4210041 0x48242ec28b05b6 0x2ac447f4121861a)) (q (w 0x2186318806490bf 0x21960c4818b0e45 0x2bfa433c74d09f1 0x9f4492486b9252) (w 0x10ac33d8329132a 0x24a43ee88570ff6 0x5e40c08189029e 0x230446b809e82f3))) (q (q (w 0x33c30b861b0be2 0x12240bc84bf022a 0x21b606785f08cf7 0x224633d8de31925) (w 0x72c03a85df0169 0xbdc2c785450082 0xec41ff8a990756 0xf54005800710f2)) (q (w 0x10fc0bc84890a1a 0x24a428443ab8712 0x10cc0e281cb038e 0x44433d850d0756) (w 0x12240bc85011122 0x347c369842d0df2 0xb6429d89fa8757 0xec652688b91b52)))))))) (q (q (q (q (q (q (q (w 0x204404182c50969 0xec443c83ff0882 0x1be41dc84cf0756 0x1c21685011926) (w 0x229441180b90016 0x19ec444850d07aa 0xb16096848902f2 0x1de09680770175)) (q (w 0x53411782711b1d 0x10405a80af1196 0x38403b87a1039a 0x133c03a8a0f052e) (w 0xc542598995087e 0x208c21585011926 0x1fec1a68857114a 0x224416287fb0216))) (q (q (w 0x22242448179150a 0x24a2020c8410cf6 0x230419a80778a2e 0x106020867b1112) (w 0x17c405dc6911925 0x10416481790b36 0x195c19c40418912 0x1af42d58a530b6e)) (q (w 0x12242868041000e 0xb620a6c00b02f2 0x195c29d8339047a 0x16ac0a688b90c2e) (w 0x14341ea80410d7a 0x12240bc800b000e 0x53628b87dc8083 0x14d2117c757070d)))) (q (q (q (w 0x42c18a407780ee 0xb163fd8b3504e3 0x1fec1f680751785 0x1a4219ac99502f2) (w 0x1c3c5e143ab971a 0x1fec4ac89950366 0x6d41d5817a8763 0x21043fd810b0e16)) (q (w 0x1041f985431112 0xeac1c483b08757 0x222419a88411112 0x29da19ac35d1082) (w 0xeae0bd83990cd2 0x25bc50281590299 0x1d41d588b9085a 0x2294411850507da))) (q (q (w 0x4b4020885702f2 0x29342a180cc829b 0x5e428684330082 0x28141ad8856819b) (w 0x10cc066857903fa 0x150c45c850d00ea 0x5e4526842d12de 0x293c05540cd8082)) (q (w 0x143c032860f16aa 0x3346d4842d12de 0xd6c0208543150a 0x21aa055c179149a) (w 0x36a416c41598a2e 0x293445c88b30a7a 0xd6c055804102f2 0x2ae0bc850d07aa))))) (q (q (q (q (w 0x2e3421d87631181 0x2224066817b0732 0x347c38d814d0e3a 0x1d6a066c0410a86) (w 0x12a423283ab0a76 0x5e400580cd149a 0x3360208857056e 0x53638f827314ed)) (q (w 0x42c18a892b0265 0x182c1ae87fb08ca 0x2104242888908fe 0x243a099cc7706b6) (w 0x15245a484a91b52 0xd7c4208a4f019a 0x9ce02081330016 0xf6449a43ab9102))) (q (q (w 0x9cc04d43d99172 0x1c52783d90e3e 0x4cc42b81790016 0x42469742738756) (w 0x208c3fd81410326 0x4b4215899510ae 0x28144d1890e8757 0xffe096842d12de)) (q (w 0x1a5c13f83ab187d 0x2e41af87fb07fe 0x121444488a51046 0x119445c86071b52) (w 0xeae020813310ae 0xadc066813d0c11 0x18943ae83ab1082 0x4cc42b84651172)))) (q (q (q (w 0x105c2a440cd8082 0x182c06684a914ee 0x2c23f813304e6 0x2ae05580cd8082) (w 0x2ac42082b700ed 0x33452688b90082 0xec203bc85702f2 0x2d24146838906ba)) (q (w 0x22e444483351166 0x10ac03b835b1082 0x1040bc80cd149a 0x27e411783388157) (w 0x22cc29e82d9047a 0x14341ea80ab0382 0x22e42a1807706b6 0x2c00380cd149a))) (q (q (w 0xb14020c04102f2 0x22241ae835b1082 0x12142a8838680ef 0x5e41ae87fb00ee) (w 0x1060ac804110f2 0x22cc2a286ad1461 0x25452783d90a72 0x215c420800b000e)) (q (w 0x2d24178407780ea 0x210421486710157 0x72c04a81c4819b 0x4f635487a08267) (w 0x14220bcc1110266 0x72e0e581c70fea 0xcf433781f31925 0xa2c14783651202)))))) (q (q (q (q (q (w 0x215c03a8d4f06c6 0x1c6c0e5835d038a 0x5e443c8d1f0da6 0x44445288230172) (w 0x5e609688411112 0xb9c117c7c911b9 0xd740e2809d10d6 0x1c68f86d30396)) (q (w 0x2760bc81110016 0x19c41ae897310ad 0x271c6028b490852 0xc620e5c8410222) (w 0x1e840e584cd1396 0x4440bc809d0266 0x5c4435409d86be 0x276003809d02fe))) (q (q (w 0x2a940e084651639 0x4ce5a489728223 0x1b1415b80070222 0x2104312875d1a9e) (w 0x20743ee411186be 0x1dc18c87850f42 0x4441af8d1f0da6 0xbac05541118636)) (q (w 0x1b4c3c287dc8157 0x20743d041799a3e 0xc6c4fa831900ee 0x347c369809d0ace) (w 0x5e4088888906be 0x4466f1839e80ef 0x1ac422a85251181 0x186c2a287a114ca)))) (q (q (q (w 0x185c2d583190fba 0x2ac0e189f50f0a 0x1b4c3b586c5037a 0x21044448d1f1a9e) (w 0x48c06880cf024a 0x1efc005807701e2 0x1dba03bc041013a 0x229441188890ace)) (q (w 0xd7c420807710f2 0x31da055c09d0f7e 0x2ae0558125103a 0xa2c067cc431049) (w 0x347c6a786d306c6 0x21040bc80ab00ea 0x229441180b906be 0x1dc43c809d0f7e))) (q (q (w 0x2f0a03bc7cf025a 0x32aa04ec365119e 0x22e2055c3db04c2 0x25d437a88790d6a) (w 0x1fec1758041112e 0x23b2068c55d00ee 0xc0c4cc88ab0ada 0x48e08982c9061a)) (q (w 0x1fec0208537112d 0x22241ad885700ee 0x5e406883e482f3 0x44c003835b10ae) (w 0x57443340d18246 0x3441648487024e 0x1a3c38d839e8227 0x22246f18a870247))))) (q (q (q (q (w 0x1fec06887bf0226 0x37c416040d180ee 0x17c416a821f08ca 0x96c155836506d2) (w 0x34646c78cff12ce 0x42c45288230bd2 0x1a3c36986930ce2 0xe7c2668de30a96)) (q (w 0x225c2a5868f0e36 0x210402080b91112 0x44e03b87fb01a2 0x1a4442081230a95) (w 0x1dc3fd88890226 0xeec33c411381a2 0x5e608a84c482bb 0x121c64984cd11ae))) (q (q (w 0x21b4262417f8226 0x5fc0898487099a 0x3e4091813e837b 0x1efc27781788247) (w 0x121c0bf81bd0246 0x1fec06888410226 0x4b44f540d180ee 0x5e609686648227)) (q (w 0x19aa001c12d0005 0x4b4336417f825a 0x70e09686e6837b 0x1ba20e5c12d1021) (w 0x4b432f425b825a 0x9ce096866284c3 0x30f2160c12d0725 0x4b428542c5825a)))) (q (q (q (w 0xc0e096869e8593 0x34ba19ac12d1a79 0x4b428f4363825a 0x5ae096816a8727) (w 0xc9a121c12d0485 0x4b400a4327825a 0xde60968378802b 0x17d20f9c12d03e5)) (q (w 0x4b427543ab825a 0x54609681508763 0xc92159c12d0565 0x4b40734325825a) (w 0x31609680c481cf 0x4fa096c865097d 0x1a1c00a89410096 0xe7c39286dd123e))) (q (q (w 0x4bc08f88410f7e 0x208c45284bf01e2 0x4621ecc8b5099a 0x48c3df83e58a26) (w 0x22d426683d9029e 0x48e3ca835b1082 0x46426083891109 0x21e41ae87fb0262)) (q (w 0x3c41ea83f506b6 0x4b4391850d150a 0x104241812310ca 0x11cc1ad87ea8247) (w 0x48e17381230042 0x26ca096c1af0add 0x140c843d989aa 0xffe35487888323))))))) (q (q (q (q (q (q (w 0xffc61486a90f25 0x1f141498d4a87ff 0xffe1ff878b0fd2 0x64c219cd6f06cd) (w 0x353c4ca86dd131a 0x1d41ff44558856 0xfd41f643ff86b6 0xfb404783fe87db)) (q (w 0x8321ffc35f0a2e 0x5ea106c78b0526 0xffc02d847f9192 0x160c33043ff87ea) (w 0xfb41fa8011086a 0xfd428684770b3a 0x1e441288840890b 0x1d9415487168953))) (q (q (w 0x24bc1e289ad01da 0x4dc0248417037e 0xfb404b83ff000a 0x126c242800b091a) (w 0xfd428b817b0a1a 0x1fdc10382ce81db 0x4de3f387fb0f16 0x4dc254807504e1)) (q (w 0x744076825701a6 0x25c04780750a2e 0x12341ff804907da 0x143424d84850016) (w 0x10fc034408f87ea 0x11fa034c14d1786 0x16e047805b07ea 0x34cc34b844310b9)))) (q (q (q (w 0x23e4c4809f0cf2 0xa0a04fc2610395 0x31ea069c29300fa 0x83c12a40ed957e) (w 0x190209bc4530b9a 0x4bc1e9414d8c02 0x9561ef8bfc841f 0x2adc2d4855f092d)) (q (w 0xcf433782650ece 0x280a12bc42d0e7e 0x188431f855f0b92 0x98416487450396) (w 0x1cfc29a8a0b0186 0x69402240c3885a 0x26b42f489028553 0xf161308666859f))) (q (q (w 0x10a1efccb304d9 0xacc55b43ed888a 0x43e1d5810e8567 0xfd61c78bf50855) (w 0xffe2398af30eb1 0x11bc12d83e10379 0x1ec2a08199002e 0x1c540ab83a10966)) (q (w 0x58c0de41578856 0x61c18a84b3010e 0x61440088390756 0x14020c3c42b132a) (w 0xa846bd43a18882 0x64c04383dc882f 0x114e273885087bb 0xe541eb86a10395))))) (q (q (q (q (w 0x1c6c4d382ef04ee 0x247c0a080f70366 0x9de22284e109b6 0x9dc0d9c7250365) (w 0xb541b24277888a 0x383c17742bd857a 0x14c0de43959392 0x11be1398ba087af)) (q (w 0xcd464984d90395 0x11fe2158995030a 0x1c544ca844307b9 0x139c18243dd8856) (w 0x110e18181e6860b 0x3462242c5451701 0xe74032449789de 0x132450384ca8953))) (q (q (w 0x133e1f481b6896b 0x606092818106dd 0x2bc0598231008d 0x2ce53e8064808f) (w 0x185a118c49b00c9 0x454323436f8c52 0x3c43b78a2a822b 0x347c36980ce89b7)) (q (w 0x9941238658819f 0x2bfc5138769067a 0x7840f282950e46 0x1a5c270c80d03aa) (w 0x53c0ba88150a82 0x17e44f4829689d7 0x20541c384770816 0xa2414a84e10e46)))) (q (q (q (w 0x136c27583a10d2e 0x1bac4038803101a 0x135a14bc35f03aa 0xcec1448a750b4a) (w 0x2bfc34b89730e46 0x81c6a786c50d8e 0x79414b81c10e06 0xd741af8803100e)) (q (w 0x5d44b98020852f 0x2440e4812b038a 0x4ac1e98755040e 0x6421c3c2970122) (w 0x31143d685bd03d2 0x337c14480cf0b96 0x3524420823d047e 0x20e440082010652))) (q (q (w 0x6743d641919066 0x20e40c8833f019e 0xd7c1c388331002 0x7140a783d306ba) (w 0xa5c04881c90256 0x5d41e98020819f 0x4ac04881c9038a 0x5d41d484b50323)) (q (w 0x2440e4812b038a 0x22c456e8020833b 0x7140a78175033a 0x4ac04883d30392) (w 0x8f462b86ec847f 0xca601084a70a92 0xca41d484b50de9 0x53c0ba80cf047e)))))) (q (q (q (q (q (w 0x2441e981c9038a 0x8fe1ae82970256 0xd7c11f819d1079 0x7aa067c297019e) (w 0x119442a842b07b6 0xea425a84cb005e 0xff20cec84d0256 0x9c56b86ed0e52)) (q (w 0x64425a85490712 0x21240ce8853040e 0x53c0ba80cf105e 0x24409583d3038a) (w 0xd741af81c9052e 0x27a420d8064819f 0x646205818d0bf2 0xa240c8829500ed))) (q (q (w 0x263454e86ed1656 0x26ec2a4847b1a9e 0x604003835f0c8e 0x49440e809500ea) (w 0x67641a83ca8303 0x263414a828503fa 0x207403a80771a9e 0x30240ce41eb824a)) (q (w 0xd7c23d81eb0322 0x33c0c08125103a 0xb7c0d6419d86ba 0x2cc0c8806f0b3e) (w 0x176415080a680df 0x39427c840b1536 0x1ba070c0e101c6 0x72407080d90942)))) (q (q (q (w 0x1be09284c502e2 0x67403786c700ed 0x1be067835d0302 0x1e02023ca97008d) (w 0x33e6578651046a 0x2bc15085ef0f01 0x2112056c0cf015a 0xd7c08d87ad0b42)) (q (w 0x3792057c06f07a2 0xf4408d80f10846 0x8c1ae80af00de 0xf4400580110936) (w 0x117c1e5402380de 0x140e48023008e 0xf4408d806b011a 0x8ec023402380de))) (q (q (w 0x23400281c9097a 0x11e1e8811b00d6 0xd7c0e480ad0045 0x46c035808d000a) (w 0x8e037804707a2 0x5cc03589f901d5 0xf4408d81c90016 0x7c41528de8808f)) (q (w 0x1ac08d8023008e 0x1bc002808d07a2 0x12c16440238392 0x347c369890f0866) (w 0x132a023cd4f131a 0x1ea025c4c90822 0x297a035c4b316ea 0x240423f406f823e))))) (q (q (q (q (w 0x1ee68f871b0d32 0x23625b84670cf1 0x15ec2f085f91171 0x2b621f82890c7e) (w 0x175459282310971 0x3c42b2865b1162 0x150c17682f10bfe 0x10a43978d4f0d8a)) (q (w 0x18ec30d84d3110e 0x81c23988b0815f 0x87c0a8844110ee 0x187c0cd88b9015e) (w 0xcec28080ad0c76 0x13641b4888715fe 0x1b4c450881f09a6 0x2b62668d1f0ed6))) (q (q (w 0xb62057c37307c5 0x5ea067c05100a6 0x3864d680d98b1e 0x224a071c53b15cd) (w 0x20f2072c813018a 0x3ae41988370f06 0x2c1a08dc43f15f1 0x5340dc41258a8a)) (q (w 0x53647386710e12 0x1a144ca86d30029 0x10fc1448a9a802b 0x149c43f886e82a3) (w 0x3ac21480ff0e12 0x2a0c629819281d7 0x10ac38a89950a82 0x5c6020872281ff)))) (q (q (q (w 0x7cc08181090379 0x5ce649801b0a82 0x10ac0b987151b31 0x2b2429b87fe8303) (w 0x64602284d30d36 0xa1a0cec2610e69 0x5ea0d6c1d903ae 0x28045e141b989e6)) (q (w 0x1404212819883d7 0x18dc0f882a2847f 0x113c3bf80dd08e2 0x21c04f42978b96) (w 0x11fc046831509b2 0x216c34b8a9f0512 0x2e24480884f100a 0x6144ac816902c6))) (q (q (w 0x11fa04fc42b132a 0x213c42d882f153e 0xa8621589591202 0xb4c089801f13dd) (w 0x215451b8acd07b6 0x1d046bd85c30bae 0x10fc42784210bee 0x238c2808289051e)) (q (w 0x1a34341893102c6 0x22c21589950842 0xcf447442a59a9e 0x96c61f85850c3a) (w 0x740de82610e72 0x7c40b425b851e 0x14fc371817f07ce 0x96c50282870646))))))))) (q (q (q (q (q (q (q (q (w 0x5940b0828f0516 0xe8434686830866 0x223c426889b153e 0x263404581ad054a) (w 0x265437d89590dba 0x18942158d4f0eba 0x96e21085dd0aba 0x10ac4ca823f0325)) (q (w 0x114564808e847f 0x204c2ee855d108e 0x96e12d82a51136 0x21c41c983cb0fa1) (w 0x1a744f38a6d1016 0xa962e581af1092 0xa5c3c9860d06ad 0x20141c987cd0d52))) (q (q (w 0x29e40224297909e 0x1a740788075034a 0xa9414b81690d32 0x311c34b429784b6) (w 0xcac15d82b10606 0x21dc6a7869d0cee 0x96c438880b1092 0x212c22d8c24854b)) (q (w 0xa5c15286a90f26 0x11ac6f781728563 0x1fc0d280450c06 0x1a743ae80f100ea) (w 0x5a42ae86250d32 0xa5c152825b0562 0x87c1258326852f 0x129c4b98107067e)))) (q (q (q (w 0x1a6434e85e30d2e 0x212457d88771066 0x1b140d788711016 0x1b741b342a59a9e) (w 0xaee59283ca8563 0xc8e23c88d90e99 0xafe15f83030d71 0xca6425829705e9)) (q (w 0x11209cc1391059 0xca417a83578a6e 0x2fc15f4297852e 0xd82194c69905aa) (w 0x44984367835e 0x116c1448dcc8003 0x91c4c6879b0502 0x28cc0fe8d4f0d52))) (q (q (w 0xa064348543112a 0xdce2e58af91135 0xcec39282930561 0x116c17289b70f36) (w 0x2b241b9843f08ae 0x1d450242b19136 0xb962bc843b03fa 0x6bc14081910e75)) (q (w 0xa5c437889b109a 0x2b24649425b84b6 0xa5c12d82f5008a 0x26dc1dd836c84b7) (w 0x226c4098ac91b0e 0xa5e2e28c1c8503 0xa5c1b6c6c7112d 0xdce12d82978bce))))) (q (q (q (q (w 0x1ee03d84df1925 0x11214ec29d1271 0x1d403f81a502e6 0x96c2f3417381e2) (w 0x23441fb8dd4870f 0x5cc34c4393834a 0x5a4210855d0d3a 0xe4e1c9829082e7)) (q (w 0xea641188a502e5 0x133426984730089 0x96c36383a88777 0xdb21d4c38706e6) (w 0x216a1d4c3a904b6 0x127c3df43d18dfe 0x260c4c2823901e2 0x216431689ff130e))) (q (q (w 0x8dc02286910712 0x234421e86c90422 0x26043d183df087e 0x1c8c1fb8bcd143a) (w 0x3442a2877b15a2 0x282c194800081a3 0x112c06888b91372 0xbac2ae88571046)) (q (w 0xdcc1d4825b0d8e 0x1bfa000c25b06da 0x96c1f840d19322 0xaa2108c00106e6) (w 0x1a6403a80f10216 0x1bfa11bc8450d3a 0x1a6211cc473099a 0x8e402280d10216)))) (q (q (q (w 0x41b98211046e 0x612d836d070e 0x238c14486ef0efd 0x8de00082119a9e) (w 0x230211cc68d10f9 0x145c507425b8d8e 0x8dc000868d035e 0xaa611b8c1d0d8e)) (q (w 0x353c4c681ad011d 0x134c37084d30116 0x18bc2728e0a811f 0xca602d83f30b96) (w 0x60e03a843f0305 0x25a426684ed094a 0xffc23983a30726 0x8dc12d437387e6))) (q (q (w 0x34ac0c1852a870f 0xfcc0208171091a 0x11426986c700b6 0xaa411b838706e6) (w 0x42c0a640418002 0x60e36383f0829b 0x21ec1548041046e 0x10d2020c0010552)) (q (w 0x1a6a11bc39908b2 0x150c649817b164a 0x352404586f68553 0x131c2fc828908aa) (w 0x150c0bd8b250b16 0xaa602080010552 0x283a1b9cbad1091 0xe1e0d7868d182e)))))) (q (q (q (q (q (w 0x1c6c1c386f71a65 0x145c15483731a3e 0xadc1b542a98002 0xdae42d88450fc2) (w 0xe1e49c88f10505 0x116c172839902f5 0x22f442d8c6b0f4a 0x42a18d4f131a)) (q (w 0x1b440ef43938082 0x77e568805b1466 0x1121d4c2e708e5 0xf8e1d483df84f2) (w 0x5c21c9c2a90726 0x402d8ad10d8e 0x1042a182a90726 0x19dc28b836a87cf))) (q (q (w 0x34442043fd9a9e 0xff421484d3029a 0xe4c148804507ce 0xaa402085430002) (w 0x120c5a7817a81a3 0x77c6ea8aa4829b 0x36b20efc05b0906 0x216c00082a99b46)) (q (w 0x40a6884a8727 0x36ac02143e781a2 0xff642481af0906 0xff40228c13136d) (w 0x21241f38857088a 0xf9e1c9800101a2 0x536068814d0001 0x27dc1fec6f71415)))) (q (q (q (w 0x157404743ff90ee 0x145c02081af07fe 0xe4c1f3814d008a 0x30a43ee414d8002) (w 0xffe0458043088a 0x21e412382950d55 0xffc43b89f70dee 0x10462418517035e)) (q (w 0x1044022808f1839 0x34402080010aba 0x23e0a683e70726 0xe7449388291805) (w 0xf9e39b8678829b 0xf7a047c08f06cd 0xe4c047800103be 0x2594411400181a2))) (q (q (w 0x41b3408f83ae 0x6b41b18c3e8003 0x2122068c1930866 0xff20efc84d1b3a) (w 0x9843a243938d1a 0x32c055868b0026 0x2edc48083db030a 0x212442d8855105e)) (q (w 0x347c38d884d100a 0x21da1fec42b132a 0x10ac4ca88951292 0x6406a89a08823) (w 0x3540fc804c81ab 0x3544dd404d898a 0x170c5638ac281ab 0x281c53e82471362))))) (q (q (q (q (w 0x12dc21f80d5000e 0x1a0c078804d099a 0x2c1c21589950822 0x644649404d8a92) (w 0x136000804d035e 0x20dc4198b89047d 0x1c5439e83fd009a 0x1524583842b0c4a)) (q (w 0xbfa026c5dd0002 0x11ba06ac0010a92 0x1a3406780bd0b42 0x212c00984ad0a62) (w 0x21544178bb70196 0x7e6402884910b6 0x2a7c12b82090185 0xa2c1478247140a))) (q (q (w 0x11543ed87e10fae 0x5540b283a1035a 0x6bc346808b13a6 0x347c3b5871b0002) (w 0xe4a061cd4f131a 0x8fe0d7887713ee 0x3540fc85dd0186 0x13602685170002)) (q (w 0x1ea061cd210f65 0x1bdc0ec87d50fae 0xdac50b84a71b46 0x1c54175812d03be) (w 0x1ee6a786770856 0x2f5420e825d0d9d 0xa8434b8365154e 0x216c42a8853176e)))) (q (q (q (w 0x213442788051092 0x1cbc68f86d305d6 0x4312873d0852 0x21ba03dc07b032a) (w 0x22c01841df854a 0x77c2e28893112a 0xc600082eb00f6 0xd1c0f389010385)) (q (w 0x187c16a860480f7 0x136403d81df8696 0x2a7c6498bd504c6 0x214c5db869706ca) (w 0x213c402884910b6 0x1cbc68f871b0da6 0xf120fcc4290ebe 0x80c10582550202))) (q (q (w 0x14f40bb833d067e 0x1f1c3eb836505da 0x347c36987d90fb6 0x368c15b84290ce2) (w 0x7e46d185170fa2 0x354312873d0062 0x1002018c001009a 0xdc44fe8ab90356)) (q (w 0x14354879308b6 0x1f32026c85b0196 0x2134402884f02ae 0x55c0ca81de82af) (w 0x98c04684d909be 0x1a5c5ea83650512 0x213c018804d105e 0x2edc4298855100a))))))) (q (q (q (q (q (q (w 0x1cbc42d8d4f0dba 0x406a84290ebe 0x77e5f4817a82af 0x16d42e185a707aa) (w 0x324c144833b0d36 0x1cf40ab869706ca 0x2edc6a786250dba 0x354018800110aa)) (q (w 0x169c345824282af 0x1a6434e801705b2 0xef4256837883f3 0x12442b1819101ce) (w 0x10fc2188389096e 0xf541f08439087a 0x5c397873d03f2 0x10a4312854100ea))) (q (q (w 0x5a434e86990a7a 0x20ac44d88b7117a 0x177400081af115a 0xe944c480448323) (w 0x100421c843d087e 0x82e00289790b2a 0x24c4988b4b08a9 0x10ac4ca820b00ea)) (q (w 0xc400081910196 0x10e2121c15701aa 0x1cf40fc83d51916 0x2c5c03a86250a82) (w 0x20dc5c4883f1776 0x177400081af0486 0x7e60ab80d50062 0x353c33b82b70655)))) (q (q (q (w 0x14f431d83428487 0x2b4121889302b6 0x42c0468045099a 0x1cbc3af828901e2) (w 0xadc214869702ee 0x35401880010322 0xb620adc15703f2 0x8820c8c8bd141a)) (q (w 0x1cd43788389015e 0x13c1308179087a 0x64c084810300ea 0x77c0228db90966) (w 0x13ec21085dd07aa 0x10ac4ca882b115a 0x14f40c884290e5e 0x2be00088b7117a))) (q (q (w 0x1aa43cf89fd02f5 0x10ba0bcc83f0196 0x64606588f5099a 0x2eec26184651529) (w 0x504078819105ce 0x10c42ce843b00ea 0x10ac4ca8d1f070a 0x32a0c8c4290ebe)) (q (w 0x145c3e541f9841e 0x64c03a81f90f0a 0x265468f86d30322 0x5e60bc83df0856) (w 0x77c0c8c9b50089 0x347c38d817907aa 0x16b4125894682f3 0x170c0ef83d50b4e))))) (q (q (q (q (w 0x16d40568101008a 0x5dc574801d043e 0xcec19e833f1926 0x1a5c1b282ed0512) (w 0x19c439e8179056e 0x347c21486250da6 0x55c0ad80af0002 0x66a018c03101aa)) (q (w 0x1a5c6d084d90c3e 0x215c68f876b07a2 0x4427880510b6 0x1a3460e40af8062) (w 0x55e018829681ab 0x56e06583fb07bd 0x5a41b1888f0ccd 0x5e413f819282f3))) (q (q (w 0xcfc0eb801d043e 0xd941768177067a 0x56c02f82b70d2e 0x265468f86d304b6) (w 0x421486710856 0x2be057803102ae 0x22ca0abc6c702b1 0xc40ab41598d8e)) (q (w 0xe3416c4031815e 0x1d9c24a831d0b52 0xcf419f866f0e96 0x3b2057c4290ebe) (w 0x1a5c0578225043e 0x5fa0abc53d15fe 0x91c4ae404f809e 0x1f643e387d70a7a)))) (q (q (q (w 0x70c3a4415b8fb6 0x10141dc8c4109b2 0x201a0efc5011926 0x146441d8655045e) (w 0x1a6c6dd87931092 0x2bdc14e8c17099a 0x216c09680c30896 0x83e68f871b10a6)) (q (w 0x1a0c2968681021d 0x32c0098273037a 0x10ac37d899505d6 0x213c42483db013e) (w 0x59c429885b100a 0x27e000884d02c6 0x246403280110e55 0x133434d85a50a32))) (q (q (w 0xd9464982890676 0x4b404f804d0d2e 0x151c68f86d30062 0x66a026c8550002) (w 0x1a5c1b28da105b6 0x1342258af709b2 0x214c42d8805109e 0x83c68f876b0da6)) (q (w 0xcf457e404d8002 0x32c009808b01a2 0xe840e5409f931a 0x5dc649833509b2) (w 0x59454f809f1712 0x1b4c6a7888f1026 0x10ac4ca8d1f0e36 0x24c3cd409f82d2)))))) (q (q (q (q (q (w 0x226c065820b0d52 0x5e410182ec81a3 0x98c19e831f020e 0x204c34b836502ee) (w 0x19c468f86d302d2 0x34457d410f8852 0x2e240d780c3013e 0x5a444d8893021e)) (q (w 0x2a241bf84d0813f 0x2c24022880f0396 0x2bdc26984d909be 0x4c1b1809f112e) (w 0x223c40980cb000a 0x226c449810f1712 0xc4000804d02d2 0x32c523839e8027))) (q (q (w 0x1a6a026cd1f0e36 0x1ecc64985470c7a 0x1b4c42d8031009a 0x212204fc0011a3e) (w 0x1f7c1c2859d182e 0x216c57b84cd0d36 0x347c38d809f10ae 0x27e018800110a6)) (q (w 0x151a068c4310875 0xf7c087c63d0f66 0x468f86d3009a 0x4c04f8db90062) (w 0x133442187d0825b 0x5ec3ee8c93182e 0x64468f871b0a2e 0x36e468f871b02aa)))) (q (q (q (w 0x4b40188013013e 0x26a40d889928027 0x662096c4d3088a 0x1e4c22d843907aa) (w 0x1c540d78b191b56 0x10ac4ca819300ea 0xa6416d826a82c7 0x2bfc57b8da10536)) (q (w 0x1dac0b188570d2e 0x213c00980311a3e 0x4429885b100a 0x10c40314163909a) (w 0x23d41918019167a 0x6609b81e91012 0xcc09bc3970ae9 0xce2a387610862))) (q (q (w 0xd5c11c80198032 0x4da0bbc25b1136 0x1d411c80d10862 0x368c3f085190d3a) (w 0x12cc08580451136 0xc9a09bc177108a 0x1a5c040829b0532 0x238412887a482f3)) (q (w 0x3c4025839700ca 0x66c50683ae8337 0x4dc460817910fa 0x1d43f080450a32) (w 0x368c4c6810b020e 0x21146a784b30d3a 0x20ac45b889b02ee 0x4c0188001115a))))) (q (q (q (q (w 0x14dc437413782c6 0x5de01080450d1a 0x26dc4bc843f1361 0xf0c4d841798196) (w 0x1d42e581788337 0x5e410580ca82f3 0x1c6c4ca819300ea 0x640228d1f0856)) (q (w 0x27a4231401982ee 0x13342d284c900ca 0xd941448c930676 0x5de68f86d30d2e) (w 0x4018801906cd 0x172c0cd894a8033 0x4dc00c80d482f3 0x6420cdc01302c6))) (q (q (w 0x1d468f871b03f2 0x66c21589950326 0x6460098001026e 0x58c09b80190305) (w 0x6600981910336 0x38e58380e31295 0x4de3168c150ae9 0x26c204fc09f0031)) (q (w 0x21f20b1c5cb16c6 0x14a20c8c68d009a 0x16c241814503c6 0x1ae46f64145933a) (w 0x66e18189b91416 0x64c026882b117a 0x12cc081842b132a 0xca42a38145008a)))) (q (q (q (w 0x4dc0f1404d85d6 0x64209bc5ab0c26 0x120c09a404d809a 0x64625980f1028b) (w 0x5ea06ac04d01a9 0x22e20e5c0750fa6 0x72c36388230336 0x644022810301aa)) (q (w 0x10ac25989950326 0x404f82eb009a 0x13600c80130062 0x29c442b84cd15ed) (w 0x20bc0858045021e 0xc4000885b10a6 0x2644649409f81e2 0x43c022854b01ab))) (q (q (w 0x347c369842b132a 0xc400c804d0026 0x2c84420410f8002 0x514022854b16ca) (w 0x6bc04f82a9021e 0x347c36980310032 0x12cc215899501e2 0x60098001009a)) (q (w 0x4e2418a9102c5 0x10ec1f583971ad9 0x171c0c940198872 0x4fc0a787168063) (w 0x27e4bb8c30809b 0x516000810f8b12 0x252c18b86310815 0x6dc42880648323)))))))) (q (q (q (q (q (q (w 0x66c20a8d968337 0x35c20cdc001164e 0x37c6a38a9b13ca 0xa8a06fc589098e) (w 0x72e4b58a9b139e 0x5142a1819b01bd 0x2e5c669419b8002 0x16244b58417014e)) (q (w 0x102c22984c68407 0x66c101c5890406 0x66e00081450a86 0x26b40e583c10e25) (w 0x162431383170b12 0x18ac187864a8397 0x40cd81ca8417 0x29c4a983608397))) (q (q (w 0x66c0d7896b082e 0x1d1a107c1cb0002 0x72c107840b0942 0xf720cdc0010336) (w 0x112c43c8823114a 0x2bec03541cb9c1e 0x383c0d781cb088a 0x14dc2f3406b8336)) (q (w 0x66c03580451c1e 0x9dc370406b85ce 0x22c42788570f5e 0x18c417d864c8397) (w 0xbbc1c487270992 0x72c4a486950df2 0x22c09084ad0aba 0x72c20f88968397)))) (q (q (q (w 0x72c20f88788397 0x247c4918dd68397 0x22c47f86fd0dba 0x1a0c07388f6841f) (w 0x1fc042868f12b2 0x248c1a286d30db6 0x202c57d87b1052a 0xe24201820f10f2)) (q (w 0x1924318872700ca 0x6bc0e5854f0af6 0x2552042c1210f82 0x248c0d7844b166a) (w 0x133447b87250dba 0x60407f4085810a 0x23fc6f7886f15f6 0x6bc25b84b1095e))) (q (q (w 0x10a43af86030df6 0x265434181030212 0x157404280450856 0x40cd806b06ce) (w 0x21614d836880d7 0xd5a073cb6d1091 0x383c07380ff8042 0xa5447181b281cf)) (q (w 0x3fc44b410390ae 0x1ac07381030d8e 0xe4440b406b8336 0x2ac3a2826101cf) (w 0x1bec39e8901030a 0x1894345871b132a 0x215468f842b07b6 0x20144298849176e))))) (q (q (q (q (w 0x189439e815681ff 0x21d4438880b10ee 0x1a34081c0010c72 0x177458380ff02d2) (w 0x38c42a40ff8a92 0x10a421f83db0e5e 0x36ac1c7850107ea 0x14dc0d788531092)) (q (w 0x1ac07f8021008a 0x2c1c0ab889481c7 0x204c42685dd0c72 0x1cf44498549111e) (w 0x38c03580010c4a 0xc3428d85ec81ff 0x22c3da89950a06 0x11407280fb0856))) (q (q (w 0x11a2072c86f0042 0x17dc2fc85cd0b26 0x5940b082c881f7 0x49e09386468243) (w 0x1ac07180ff01c9 0x17142f3406b8002 0x188c19f844281c7 0x1ec46818c4301e6)) (q (w 0x1a6434e86d31542 0x21c443c880b1a3e 0x1ac00085e701c6 0x11429b837281c7) (w 0x1ac1b6806b01c6 0x2c9c0bd406b86ce 0x37a072c54301c7 0x150c07280df8406)))) (q (q (q (w 0x29a079c1450002 0x254c313826f181e 0x179c00080f301ff 0x13345b940f380d6) (w 0x1c9447f88f70712 0x263415a41458dfa 0x252c144843f028a 0x39404585cb1862)) (q (w 0x150c06f40e58b12 0x39406fc589013e 0xb32072c00100d6 0x1ac07280df0436) (w 0x20d40bd40df8002 0x86c32882f905f6 0x1ac06c800100d6 0xc43ee40e58002))) (q (q (w 0xc60d78517141e 0x1bec04585310152 0x3cc03580450856 0x340a072c0e501be) (w 0x21e468f86d314b6 0x3cc03580df01ca 0x22c6ab803081bf 0x3cc06f800101fe)) (q (w 0x1bdc1d6403180d6 0x38426682950a2e 0x37c01880ff10f2 0xc6035800101e6) (w 0x2984205896102f5 0x4241eb81f281bf 0x37c0228c930a5a 0xe8405e87930512)))))) (q (q (q (q (w 0x1a3429886a911c6 0x1bec6a78805109e 0x37e00088530856 0x289c6e282670efd) (w 0xcf40ad40e584d2 0x1e1439e828f0516 0x1b4c312845515fe 0x3942ee85171a3e)) (q (w 0x37e04580df0a92 0x145c64987d703e5 0x3fe0f98c9281e7 0x37e01880df00d5) (w 0x22943df80f70761 0x115414a828f0516 0x22c3468531035a 0x353c369898d0ffa))) (q (q (w 0x37c2f380011a3e 0x2a418a40f78062 0x3fa054c42b0df6 0x2a408482c5114a) (w 0x26541d083150326 0xe8407f40a98856 0x2040de8d57114a 0xe3c23680a9010e)) (q (w 0x7740ac842b0e16 0x3dc02284290e5e 0x20601880df0bce 0x21242a480e50205) (w 0xc40408c1d0bba 0x1e3c07d88a68103 0x215c21f84470f26 0x120c38c83ed0086)))) (q (q (w 0xc3428985ec8087 0x10c02280c519d6 0x13ec0d7880510a6 0x86c57840438116) (w 0x1f7a043c4830c4e 0x4bc33e88850712 0x12fc54283d501e2 0x2a624181af0a1a)) (q (w 0x5f40b885150da9 0xfb4054808707fe 0x22c24181270702 0xe8407940a98086) (w 0x55408481dd058a 0x10a434685310e5e 0x402180a9008a 0x10e03580810062)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,1805962143481282566),(4,98967590600839),(6,1121528812863610958),(7,136903694917801),(8,14161666199),(9,5030634339837428209471319824269426),(10,8702173812785330035682021367529482),(12,594282251181939720594805342320),(13,284757040001736913736708644886),(16,119861197521010),(17,118208171581585),(18,136903090692231),(20,69520835506098663225425934),(21,55315034689386229911437448),(23,1058472920454586482),(24,1040444776103993375),(25,614091105900292572029304561778),(29,6752269527285920596103),(31,1121515066619011186),(32,1117021915707818015),(33,927843790101274655),(34,14362820694),(35,2089335795017553646617967015976978),(36,14362787926),(37,968387732626915470),(38,86446276686125779854286870),(39,14942200488369695350790),(43,1058472916629209118),(44,986406528108871734),(45,14698537099),(46,9187564034427402395801),(47,16107618358),(48,1058470171944542394),(49,114363102093451),(50,14228750536),(52,4766908537162942700278023450779662),(53,119860593377311),(54,72845455256526777952116872),(55,968389382498361479),(56,7895918115859816964126),(59,131952066846832),(61,58488060263494469116297070870102556701),(64,927843790101569567),(65,1751943688038268943),(66,21475762217),(67,9187564036628506329202),(70,132502963298392),(71,166042362265635),(78,391846156621307918),(79,16175161576),(80,9187460451637516640371),(82,1085496716839846064),(83,9187564043223227007144),(85,901329760518984575620118863948),(86,8633621225280014852151),(87,492748808054210104164257477494990757494818),(88,1121528814138777714),(89,968390482211733654),(93,136355549724784),(97,1974507),(99,916177787583101432530488442964),(100,116560246309013),(101,126456119214201),(102,1080990366620844054),(103,58830448975883),(104,1085484072321990798),(105,166031557738513),(106,136353804632118),(107,950359589014364275),(108,136904835915995),(109,1121528809910419486),(110,134156593750204),(112,1121523315506872434),(113,1121523315976659159),(114,132506923581626),(115,12322888955435275247623),(117,569518312129322200471960215577),(118,517972787999858726),(119,127008760782983),(130,11437373171306787553299),(135,136905372819687),(136,1585399024592289904),(137,32342455257716895141478406),(138,8486470661086244921458),(140,119311441690777),(141,1085497260689260625),(144,255045873415228714428810911771),(145,1080982120619196528),(146,8892389116448660373618),(148,62129387012176),(150,36574175399359793881931803),(153,767595368392434640455949836343),(154,120410953367702),(155,337600155644457797560260334780218801733746),(156,1053962173532463302),(157,132506990280764),(158,16107307120),(159,157232243359766),(160,157232243326990),(161,8634058098081557733406),(164,114363102060679),(166,4888632708974824096584567916773490),(168,1121528813869211697),(171,7342529416892083051269772156559394),(174,66526359724105),(175,9150670557278186832060),(177,74962293205222907535048912),(181,14942272559708702466054),(182,10402127894),(183,9187559539073642471538),(184,1080984316354281584),(185,4685749181839093828992827581022239),(187,1085485721925042326),(188,9150670557278186897607),(189,1794248),(191,1823976541990764550),(193,1117024662876241951),(195,6715024713830700933145),(198,1085497266796888209),(199,968386083359498375),(200,1121528814138884241),(201,157232243359758),(203,1121495274805854322),(204,190221619118106),(206,1625818158386462726),(208,524942495822559030177147486344),(209,1121523864255914168),(210,1040449725315334286),(212,1558308699096408138),(213,1117025214175772877),(214,20267163662),(218,1540279456911376406),(219,136903762043084),(220,136903896277145),(221,1040450824827379878),(222,1841990940500246534),(223,1049465171377447046),(224,8523413693780991590534),(225,1824012830304206920),(233,62126098366502),(234,80273610948643),(239,896305162581220285260407521324),(240,94018043199622),(241,98416089710726),(242,124804368777350),(243,14905419600110310195234),(244,132506923507916),(245,391843406701387790),(246,99515601338502),(251,1121528809977520273),(252,8486470661638013960313),(253,6912663574),(256,925756),(257,9187564043226314293393),(261,1121523862712033394),(262,91282533294887400533901326),(264,16175161563),(266,1080963976328306738),(267,100066833784966),(268,126456253825191),(269,136903896277207),(273,1080967826968477808),(275,8671010164368804855922),(276,9187564045975429071030),(280,14161641672),(281,132506923434153),(283,1040445326933696657),(285,1777873),(287,70729761343769472888430623),(294,10994736881380184383498),(300,75264524646616315769307288),(304,1751918947952836614),(306,490934144315301922),(310,1058470170803470504),(312,47832447049742),(314,1121528813870096557),(316,991319),(320,511843170911483343670815712036551628562476),(326,517972787932479526),(328,74962256293718162583183475),(339,3691298838),(342,1121528264315601077),(344,74962293205216309927428183),(345,284758551601791832739608313890),(349,1085494518957662365),(350,11807294340549549907986),(351,282266651374322586111426314255),(352,284758249333402917887118262306),(353,136353804386393),(355,102816485367922),(356,31133529438102815655477258),(357,102816350888050),(358,136905372663886),(359,75264487744112722690883698),(360,69823399137573463825432678),(363,5050894460773731803735194545209366),(364,58830449360938),(368,1116979579207753758),(369,8670987641972487307402),(370,747785607533317614725862613051),(371,217),(377,30238918754318),(378,1085494518420791410),(379,1504245711217672206),(382,16107421726),(384,299615645461887276137289482254),(385,1823976542863245327),(386,1121514519010951282),(387,1121528264047124661),(388,65288746528717261354746001),(394,2080555022),(395,136905574121681),(396,2621457),(402,52174227224088951577941800193437548550),(404,1085496717511090362),(408,1121525514999611506),(410,14351814606019314769930),(420,216193674915266574),(421,247606446115881701997610811420),(422,136903761952921),(426,26390359621646),(435,12483739679),(438,16107913306),(439,1121513419297931378),(440,1085485721588998279),(449,247725469376626702),(450,1794261),(451,3221569550),(453,47834058006550),(458,827016490425869025852934111246),(464,647245),(468,15503909071),(469,224307083599897),(473,1117010919181975702),(474,1058472919313989746),(475,170434436587575),(477,1040445325859299417),(485,1638557),(486,1121530461996646552),(489,968387729405624455),(492,463918595676823577),(495,14362820729),(497,127007486066809),(498,120411087626393),(499,2454448891441507397896975407218722),(500,136902956515442),(503,1085496717511073962),(504,9150666038282174726175),(516,9187564045424532250829),(517,132505379938449),(518,98968060395688),(521,1058470171944542378),(524,435806883542358030672054009992),(526,3691397142),(531,202317723697169),(532,420),(533,428),(534,424),(535,1855615551587426392),(536,132505379938511),(549,8855419042361449373723),(550,1080977172749549626),(552,10604380190),(558,72845344589573134576918664),(560,32438948806682),(567,212942008510136900825406062598),(569,127008090284239),(570,75263639076774697095299240),(574,1121520566727778418),(575,20106601902536183983818464085584109591),(576,117112149532786),(577,120410953375858),(578,8671014676762847412338),(579,118211661160562),(580,120410684416114),(581,1117025214175510701),(583,9187460452737296728210),(585,1121523315238363340),(587,136903627546777),(588,8523328107241766830103),(590,14564286664),(593,75264524642103368145567896),(595,517946396431958042),(596,1040449725651321031),(597,75264635322574959376261330),(601,2080587798),(603,720976),(607,986406526230118514),(615,1121515618656813170),(622,963883580156223566),(632,1121528814138654798),(634,614091105273031192835504939157),(638,74962256289177175332093982),(639,708176662587380121594640662619),(640,80),(648,1950106471098531871),(656,1504258906229694481),(657,62127708823574),(660,1017933926738837618),(663,69521130654046725679235086),(664,5301854230),(665,98967590625448),(666,58827899101234),(668,56628540211214),(673,15705333875),(674,129208120270962),(675,15705358563),(676,15436898419),(677,1288077325875011610),(682,1035927979517337616),(683,43434400538649),(684,120410818887794),(685,129206173802666),(688,1121528813870309583),(691,8855256894083166822423),(703,2080555025),(706,13282160193960348811304),(707,891425031574052344718489354278),(715,115461405950066),(716,75264266311108648865300594),(722,132504910004400),(725,124258908258418),(730,132506990379184),(735,69823546729544850863652978),(736,75264155635160452833616006),(743,856725237389638850569405161502),(748,1121528812594897041),(749,712729),(751,1044962122311057585),(754,1445717610041507888),(755,16107651130),(756,136903694557298),(757,8043744285425212391538),(760,136903291977842),(761,1117024662808625240),(766,98967926169768),(769,1666451723256750181),(776,124808731189362),(778,134155586650226),(779,134154512908402),(780,1121514518406955189),(785,41),(786,416),(787,16712114290),(791,132505849700559),(798,8338914727845095194738),(802,1085497266461343889),(807,1058470171474780360),(810,968390482009923719),(814,98967590600871),(819,14315123789751604543522),(820,2883793),(824,3449143),(825,43435675607057),(826,355814609682423830),(827,3547451),(828,8121024600),(831,3186967),(836,1121528812796502220),(838,5301854234),(839,3383583),(840,1117024663345430617),(843,48),(845,1117010367815032890),(849,136903694680178),(850,14363025563),(852,17),(855,56628540162062),(857,1098998170074448028),(861,3383607),(862,842271545871089778),(863,8043748801118460821618),(864,986406529451376754),(866,3547447),(867,113),(869,65289927304997659861041304),(870,1612345298024710199),(879,1121515066552057970),(880,7584022607),(882,950361788171845811),(885,80273610948709),(886,1058470170803519626),(889,711649014735487006),(890,1058472920454709362),(892,3481935),(893,3514703),(897,1035908187906162790),(898,132506922229809),(899,3383639),(904,157235464626198),(905,132506722181320),(906,3514715),(911,1058466322848104590),(912,483357),(913,1080944184179867760),(918,1121513968651141234),(919,3449191),(920,981902925864427635),(921,131956832059574),(926,3416427),(927,3481963),(928,132506923434160),(929,487304290122605574901487157185215698616354),(934,118211795632242),(936,65289410679054060817121415),(937,1085496718383448252),(939,98416425255046),(940,1058466323519627468),(942,3416435),(943,3449203),(944,124259244089458),(946,963870386419859479),(948,1053922586415644778),(950,64685132227683028016971790),(953,1058473471284658290),(954,1080977172481056822),(955,132506923524313),(956,15168348274),(958,1085497266528002164),(959,132506923270320),(960,9187523502580377649304),(962,21475319837),(972,124259109585010),(979,247718872306892822),(981,810742502202212376),(985,21476810987),(988,1053941280395296874),(992,8523377665534265466995),(1001,1058466322848489614),(1010,1974445),(1025,819735405792378934),(1027,837749804301860922),(1030,927821796849270862),(1035,1504245711217672223),(1036,216193674915266577),(1040,986399381619105906),(1043,124259378307186),(1044,72846304004942792456896626),(1048,5838921759),(1070,289711822990003856170797113378),(1071,43985767284767),(1072,136905641001160),(1073,8671010155020405497970),(1076,1085496718316462287),(1077,131953878859888),(1081,1396146124343132175),(1085,8671010166567828144242),(1089,131955220398129),(1093,1121520564580032626),(1094,1058466323385409650),(1100,559615093345517799776568885302),(1103,1035926881885814886),(1108,1117021912754921587),(1109,136904365719666),(1114,986407080079450226),(1117,1099002568590942322),(1119,136905036890226),(1121,124256962101362),(1122,1117022462577901683),(1129,1117019161626460249),(1130,1035930179346415677),(1135,770202407363797126),(1137,3547184),(1139,3449209),(1144,3383599),(1148,2892063),(1149,1121511768487010418),(1150,4464634540572782411798),(1154,1630427866859126826),(1157,3481959),(1158,927841589400092687),(1159,3221569574),(1167,3547423),(1168,1360143716006101034),(1169,2621553),(1171,986406529921523826),(1179,515036254908636992201424986248),(1182,8043712770668483002454),(1184,1288059732078305294),(1186,16375980203),(1187,29922832695026112912244742),(1189,132506923630800),(1191,124257364779122),(1194,396360749754302478),(1196,3514721),(1197,2892097),(1201,1121520564311597170),(1202,166033839439910),(1204,1040449725382910154),(1205,1121528813870252205),(1206,8338910223695174844530),(1207,3481903),(1208,7583612942),(1209,1396179110363324454),(1211,177),(1212,1085481323139809415),(1213,1445703312833036319),(1214,1121525515335155826),(1220,8120885328),(1222,3547439),(1224,1117010367546597430),(1226,3514655),(1230,1017933924591100018),(1231,9187564045973415370897),(1234,515036254908655010448426500232),(1237,3416411),(1238,136904768684146),(1240,9150670557827942711496),(1242,23623311447),(1243,193522167373904),(1244,58827831918618),(1245,8486470663288824971398),(1246,896339319089276680710371368990),(1247,1022419930287661190),(1248,1121525511442636914),(1250,127243907139973097386860582),(1258,8121098265),(1259,579422134970316159343226077299),(1260,747790745615525802462866235440),(1261,3481969),(1262,129206173802669),(1263,1040445877024596103),(1267,113260302041103),(1268,128107534688406),(1276,189),(1277,136904365981810),(1279,1058473471284396146),(1281,1630362445917470779),(1282,1360145915297710094),(1284,2621629),(1285,58827899101210),(1286,1117021362931564587),(1292,129207784136843),(1295,202317723697256),(1299,132506923581610),(1304,1040455772025569414),(1306,896339318646771018263444283420),(1308,1121520566325100658),(1309,1058460275534192779),(1310,810742502202261534),(1311,1085497268072218825),(1314,71032915262005098922950770),(1317,1017931725836279922),(1318,1058466323049865370),(1319,16107307057),(1320,119861130453138),(1321,1098998718152204402),(1331,124807254859944),(1333,2312442301262406305528384630046738),(1335,129207784399021),(1336,986407080079573106),(1339,1058466322915647686),(1341,136905573990569),(1343,30239925600278),(1344,819734300642762767),(1345,12765664862997775466522),(1348,968391028141899890),(1349,1085462078800461854),(1350,119311374590104),(1351,127007620407462),(1353,75264635318065312367788238),(1359,193522167308361),(1364,129207784562893),(1365,193521630511183),(1367,119311374549144),(1370,114363102478471),(1371,517973337956999210),(1373,7584186447),(1378,1121523315976634537),(1381,1121523315976364201),(1383,70729761325728686972256298),(1385,1121530463808970968),(1387,70730646787462470421659686),(1389,131955220480078),(1390,517972784979566618),(1392,102266796474422),(1393,1747458235386396716),(1394,1058466323049701515),(1397,6715299469140554866704),(1402,936862535235395729),(1403,66528037625944),(1404,1085497266528002136),(1407,60),(1408,113262181187662),(1409,1121528813870317737),(1410,647185),(1411,1085496717980942542),(1413,113648177664750485859344414),(1417,118211594018951),(1418,9150666050928169386062),(1420,157232243359761),(1423,1085494517279621265),(1424,66528037625943),(1430,132506990485703),(1434,1080977170870697999),(1438,1085496712611577990),(1439,127558852591715),(1440,1085496717980950733),(1443,8486213926214093299735),(1444,1080990366620844071),(1450,127008761258150),(1451,75264229273503114548084790),(1453,8707921672962785788107),(1456,8855473096552094556231),(1463,65287861012938631364616327),(1468,1040450275608092807),(1469,972895730904850567),(1472,1044962122311057576),(1473,1121523315238314134),(1474,1121523866068074712),(1475,9150620967646654177296),(1478,1121523315976560841),(1480,8560329705974532849870),(1485,9187523510829668040857),(1487,1121528814138753193),(1489,97318256050320),(1496,463914196288331787),(1499,8634112156672665083962),(1501,8634112154473641828406),(1506,1121528264047395029),(1516,132506923630673),(1523,1058460275534569670),(1528,13208332681419566997559),(1529,1121528812326559913),(1532,14905446625006609326090),(1539,1121523315305160857),(1541,1121528812259319953),(1547,23623245903),(1550,16107814990),(1551,136903694680245),(1559,6715331001493094449206),(1561,9150404803113427607606),(1563,5903674260600472608903),(1565,8043600130098720235574),(1567,1747451634491203618),(1569,21475319861),(1571,1819509228529131554),(1572,819754099772031030),(1576,981904030141407378),(1580,5906227217),(1581,7637771781922016583734),(1585,104576326557677776622018591),(1589,3547153),(1592,238051180077078),(1593,65289927304997658451706002),(1594,14698479797),(1595,1966224),(1600,1085494518957547689),(1601,8892141388778314014750),(1603,1121528814205984944),(1605,209),(1609,88),(1610,15839207605),(1614,1058470170803527819),(1615,1062978719843827884),(1616,1396179110094872614),(1617,1085481323139948679),(1619,8671005660219421343883),(1622,6715326496793754263686),(1625,124806650757288),(1627,1693419988130340967),(1633,1396179110363324438),(1638,1035941176207327271),(1641,9187564043226314096808),(1647,1053944579600334891),(1654,8486186851288941322263),(1657,1117019163639873575),(1658,1085495067438088337),(1663,1396163716931960863),(1665,21475762236),(1676,136903694655641),(1679,413),(1690,129206509478058),(1691,1085496716705767594),(1697,1085496718316142761),(1700,491568),(1703,432),(1720,1121528813870317752),(1722,391843407372533791),(1728,8671010166567827783815),(1731,206716307046487),(1734,1121530463137374361),(1735,1080962878159519856),(1736,111829881506892948957519927),(1743,13208386729564038815799),(1748,1080992565912535083),(1762,1085496717980680364),(1763,8671005666816961405067),(1786,136353267515470),(1792,616566986015657720641381187614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c313821b1525 0x1662062c0010153 0x5ec0cb84f30616 0x151c11f896303ee) (w 0x442480b1059a 0x20406286a90f2e 0x3074018804300d6 0x150c10140318086)) (q (w 0xd9a021c5890322 0x119416b406b8062 0x15dc26080f103fa 0x2062c7839d1706) (w 0x12a2058c39d02f5 0x31626284c908ee 0x84c32e40df8232 0x13647c804c81e7))) (q (q (w 0x157423984e705a1 0x26d4269804c81ef 0x3204242404d87e6 0x140207dc5450b16) (w 0xafc0c940ff8892 0x12cc4ca80bf05aa 0x40e21589b91416 0x1a2084c54901c9)) (q (w 0x1c7c526807508ca 0x9740bf8bf880d3 0x6c4357853900a2 0x29da028c101020e) (w 0x18bc0bd85cb165a 0x5ec4938a3e8233 0x14ec2a38a030b86 0x49e312873d0c7a)))) (q (q (q (w 0x4be266847311a5 0x27ea0a2c0a101ed 0x1b320aac8ab0dca 0x9c0df415996c2) (w 0x25c6534027816a 0x163c430864c82b7 0x14ec6c8854482c3 0xa6416d81e682cb)) (q (w 0x18fc1b280ff0386 0x136426f8369010a 0x347c57b86d30ed6 0x1fec2be87f30fc6) (w 0x21600087ff0fee 0x190c3b889591555 0x30c04240ff8afa 0x21ac01180ba810b))) (q (q (w 0x2140b4c6c718ee 0x134c08d89b6810b 0x120c20581628237 0x212009c50f0026) (w 0xcec0af40858186 0x4e009802082fb 0x10a43978bf10092 0x10ea0c0c87d05d6)) (q (w 0x8c34d417982f2 0x2a60548020830b 0x1920c8c2eb06c1 0x28605081b7178a) (w 0xbac363813310ad 0x1c8a099cd4f0d8a 0x19a451d80190132 0x6618286c700ee))))) (q (q (q (q (w 0xe242bd83170875 0x1c8c36685650132 0x1b1c03b88b31692 0xcc429d801902b6) (w 0xbac0c881330c4e 0x10a43978d1f0e36 0x15343024019810a 0x56445940778aa6)) (q (w 0x14ec05480490d8e 0xbac00c81330662 0x6604284290e5e 0x13c204cc0bf05e1) (w 0x620acc4211552 0xa2409d41098212 0x172c45f833b1a92 0x6608480850032))) (q (q (w 0x2163d9895b0235 0x42609e802310d5 0x1b1c00c804105fa 0x1f82020c6c70176) (w 0x30c02040bb8f0a 0xa2c19e83e68083 0x1a5c57f88230d22 0x5744c4411b8d8e)) (q (w 0x124363811b0d22 0xd3468c411b85d6 0x36606c87808277 0x5ea09ecaa90925) (w 0x6402081b70102 0x1f0411884aa8103 0x12aa0adc633036e 0x1f0403286310936)))) (q (q (q (w 0x3c032415d836e 0x584328400f836e 0x14ec0404161869a 0x20600c804101c6) (w 0x2e042c7838500c9 0x2e4456240e385d6 0x10403080e30b22 0xadc10a40e38032)) (q (w 0x3642668759089a 0xbac0248cb30276 0x64289808101c6 0xd3410a40d98082) (w 0xadc302861b14f6 0xbac214875f0bce 0x11d4325419b8082 0x18142c7861b0c92))) (q (q (w 0x179c0fa82b702f6 0x10a40cd875f01b2 0x20402480e30a76 0x10400c82eb0a26) (w 0x15ec50f81088103 0x170c2e881b7170a 0x16e206ccd1f0e9e 0x36609e80d916b6)) (q (w 0x363c09d85670839 0xbac5c0857b143e 0x68a071cd1f0e9e 0x16442b985710456) (w 0x38c15b85e68213 0x327c2e881090b86 0xbac02480190082 0x163c430894481c7)))))) (q (q (q (q (q (w 0x9b45c085bb081e 0x38c0fa81ef0ba6 0x640c882eb01b2 0x307a06cc0810082) (w 0x1744071cc9505ce 0x1f04007410982b6 0xf2c1ac400f836e 0xadc302861b0cb6)) (q (w 0x3c1bd85d10bce 0x10a43af81091966 0x3e29d80190082 0x12ac32d849d13b9) (w 0x182430284650c36 0x5742f3837b056e 0x10a4007875f0ba6 0x3e29d80410032))) (q (q (w 0x1242f3816506d9 0x20406c8019001e 0x43c214875f05d6 0x28e2007c0190082) (w 0xb8c03240818902 0x102040c00b0102 0x3c175801912fa 0x6636388b8801f)) (q (w 0x293a020c1d9011d 0x230434b811b0046 0x2bfc1a086c70fba 0x2e341e5408f8aba) (w 0xf6c0d440d98a86 0x8c0248517112e 0x36443c80d30f42 0x14d41a086c70fba)))) (q (q (q (w 0xbac0478019048e 0x10ac38a8d4f131a 0x6440078133056e 0xb7c156408f8bce) (w 0x3c17588ab02aa 0x256460b40d3811e 0x2aea06ccd030db6 0x36419d88bf0b86)) (q (w 0x40b482fc81b3 0x170c4fc88be8213 0x1cf436388b91406 0x14ec04785e70c4a) (w 0x23e007810901a6 0x34e3fd80d90fd9 0x33d422d802715e9 0x19fc269810c804f))) (q (q (w 0xcfc1448667011a 0x740008aff0d2e 0x10746a786c505da 0x328200ec08f056e) (w 0x213c429834b040e 0x9e4024410d900a 0x25cc2aa8023021f 0x1aa40c882eb021a)) (q (w 0xa2c6a786c515fe 0x4360ca8697051e 0x46e3c981850119 0xaec02485170501) (w 0x9ec0f384a702d6 0x25cc03b81d7040a 0x157408d833d056e 0x6442ee82eb021a))))) (q (q (q (q (w 0x1dac21589590d52 0x1d7c6a786c51a3e 0xa3c14582890852 0x150c0478aff0d2e) (w 0x77c55b410d801e 0x2fc157801f0226 0x213c42a8bb715ae 0x81c4b982f105da)) (q (w 0x23c2ee800f11aa 0x1cf46a786c515fe 0x1a5c147828b0c4a 0x213c03d87cc8237) (w 0x2f400e407b900a 0x330c56e87d70f8e 0x2c0403d8341067a 0x138c26c84df0776))) (q (q (w 0x43408d808d015a 0x10ac4ac8aff001e 0xa240478d4f0d8a 0x7634b828f0516) (w 0x4363c981851925 0x134c024863d0065 0x151c04782eb1926 0x254013411b801e)) (q (w 0x46e00e811a804f 0x43c175863d0041 0x3c17585470236 0x2cfc501411b803a) (w 0x2c7c2fc879f077e 0x16d41e585c30b16 0x644007810d0236 0xa24312873d0d52)))) (q (q (q (w 0x23c57f833b0d2e 0x1f6c0938a34821b 0x2c042e1807b0682 0x12408d83bb0b6a) (w 0x324c13c84d909be 0xa3c19d801d021a 0x256439e82890516 0x10ac312869715fe)) (q (w 0x76047800f05d6 0x22461f833d0649 0x41443e80831762 0x8c0e48049004e) (w 0xbac679882b115a 0xa3c1458289116e 0x281405d82930f4a 0x64417589d919e6))) (q (q (w 0x1b4c50688bd10b6 0x19dc362898d1a3e 0x23c007801d1a9e 0x1ee58f83ca804f) (w 0x1aa434b87a50512 0x2ec013808f003a 0x7442d8d1f0da6 0x9e157834a803b)) (q (w 0xb7c1f486190e59 0x20e455815505ba 0xbb4131828f004d 0x353c3628aff0d2e) (w 0x9041458920804f 0x9c1a387428113 0x17745db8aff0d2e 0x213c4028639011e))))))) (q (q (q (q (q (q (w 0x224214872f040e 0x214c00e8d4f131a 0x151c041800f10aa 0x22600e800f05d6) (w 0x8ac0b081b70945 0x334c2ef85d51606 0x2ee2c485730452 0x41625b81510d2d)) (q (w 0x1584043c0870041 0x4162668104821b 0x162405d8543135a 0x3c17580890237) (w 0x224a044c01d011e 0x311c253816b0a2e 0x8143ec833d04f6 0x2bfc34b81d7040e))) (q (q (w 0x347c36989730f0a 0xadc03b8d4f0d8a 0x20c04484290ebe 0x7400782eb0a8e) (w 0x23c00782eb0236 0xdec389400f803a 0x1de00882ce803b 0x20e249837b01ed)) (q (w 0xdba044c40909e1 0x3c02f408f8902 0x262421f817881ef 0x1f9c3ff81f9008a) (w 0x46e0008109001e 0x32c08d809308a1 0x400787e70ffe 0x16b42e189b08237)))) (q (q (q (w 0x10fc093cab507aa 0x7e44bc80451312 0x42406586250e7a 0x91c00787e70ffe) (w 0x43f4811b0ff2 0x1d4049820c8267 0x2634065811b0266 0x3c3f387ff1a9e)) (q (w 0x1aa43c840938002 0x30bc0e281c90237 0x1e143e54133801e 0x3c41781330277) (w 0x10ba099cd1f0da6 0x211461984b7087e 0x24c08481331a3e 0x9141644133801e))) (q (q (w 0xcfc05c8283050a 0xd944018293067a 0x1d404a80970f22 0x353c369898d0266) (w 0x20e441780931a3e 0xd9204ac00f107a 0x328c68f86d302fa 0x1242668b7a812f)) (q (w 0x10fc4228989096e 0x25c66f883f024e 0x189404a873d1946 0xd7c0498109001e) (w 0xb0415840938126 0x21a402284210652 0x15c36387fb0776 0x1ffc2ae87e30b46))))) (q (q (q (q (w 0x241204ac0010126 0xe8c4b482e507aa 0x1cf421f83df048e 0x353c31284b7131a) (w 0xeec3f480950ff2 0x25600087ff0126 0x211204bc35f01ed 0xd7c049800f07c6)) (q (w 0x318c1b64093812a 0xcfc1908046812b 0x80454180b9067a 0x1fdc3f886f3052a) (w 0xf5430180950ff6 0x189437689ab0eba 0x2aa405080451b8e 0x1840498361004a))) (q (q (w 0x1b7a023c5e70a92 0x1b1c43589c105ce 0x24c1b08307008e 0x1f4c11b809a808f) (w 0x18602d83f302f6 0xfac69a85c111bd 0x2560308493028a 0x1fec04dc173112d)) (q (w 0x179c3638823114a 0x24c1b0802500c2 0x78c4b640b9808e 0x9b41f583f70926) (w 0x2b2c5c689630102 0x11c05c854510f6 0x11e0498361004a 0x229445981571171)))) (q (q (q (w 0x1cf44c680410d8e 0x24c31c86251a9e 0x482040c5e7008e 0x40c487833d067e) (w 0x1bac14a8201048e 0x1da4403870303aa 0x3c02d899d02e2 0x2e62a38093004a)) (q (w 0x1b1c6d4844b08c1 0x179c2a388ab0556 0x11c1b080930172 0x5ea040c2fd0102) (w 0x2e60498543171a 0x2e436388a50135 0x353c4c680410bce 0x112c02d81708137))) (q (q (w 0x179c36388b90206 0x353c4c680410136 0x2040498025001e 0x1852012c361008e) (w 0xbf2020c1e503c6 0xb9c0064025804a 0x962108093004a 0x92023c4210111)) (q (w 0xb9c1664025812e 0x9601280930842 0x94007806b0fcd 0x20401882fc8103) (w 0x632018c097004a 0x28f42e183090942 0x1524072848b137a 0x4740158c830fd2)))))) (q (q (q (q (q (w 0x3c3f380cb006e 0x1ffc01886250e7a 0x2a2402240818002 0xc421f840b1312) (w 0xec0c784f48113 0x2d451e802d0612 0x1174040808900da 0xdc08e802b1906)) (q (w 0x1f9c3ff80310196 0x1ea015c00f0002 0xae015803112ee 0x1a5c14482e10119) (w 0xc4015802d8ffe 0x734016402b8002 0xae00080310056 0xae015800108a1))) (q (q (w 0x1f1400087210fd1 0x1aa000c0010056 0x55c3fc402b804a 0x18e401885dd01ca) (w 0x1fdc3f987e30fd2 0x21c2a486250e7a 0xc4000802b004a 0x38040bd85ce805b)) (q (w 0x322c0fb829f133e 0x9406d81f50bae 0x1e2c3f480010062 0x1143fb87ed0a42) (w 0x10b437c86251356 0xb6012802b005a 0xc406d8c8b12d5 0x60158001005a)))) (q (q (q (w 0x36c4d6823b12d5 0xf7c422402b8b12 0x8c09d402d801e 0x20bc68f86d3005a) (w 0x41af8001001e 0x20cc5828790805b 0xb41af8025001e 0x9946a4402d8002)) (q (w 0x280c05785af080e 0x3945dd883f19be 0x1b4c39f86231886 0x17742a48d1f085a) (w 0x20e4400882f0c72 0xee0078031005a 0x25ac13a8a8f0ea5 0x2e6c05382170a86))) (q (q (w 0x2b4c1748589180e 0x96401882e71ae2 0xc4016803b0b12 0x17640d0403b85ce) (w 0x30dc0a580e9033e 0xc4048803716de 0x46c0008117038e 0xec00782e7005a)) (q (w 0xa4c2238028806f 0x13243c8838900fa 0x1140118b790256 0x3c012883305ce) (w 0x37140ba89d68047 0x10c0fb854901d6 0x12b426a8c590f22 0x1c01b87ad0046))))) (q (q (q (q (w 0x3c419803b000a 0xb40008031004a 0x1f2a011c00106be 0x3c41780230e42) (w 0x27a011c00106be 0x172c07189c116ae 0x8c018800f0bba 0xb7c0aa4029805a)) (q (w 0x170c29d88ab117e 0x8c0168acf05b2 0x94419883f07b6 0x20dc0148cdf001e) (w 0x3c570800f0a2e 0x27ea000c00106be 0xc6c000400f94a2 0x9616380008047))) (q (q (w 0x2014c34f0001 0x94c000402d849e 0xde35e80008063 0x201dc18b0001) (w 0xce400040458312 0x1b61a9800080d7 0x203dc0230499 0xd74000407d86b6)) (q (w 0x22619980008103 0x2048c3370001 0xcbc0004093865a 0x26e1658000812f) (w 0x204fc3510001 0x222c00040a79042 0x2d644c8000815f 0x205cc8a90001)))) (q (q (q (w 0x23ec00040cb95ca 0x3a64a7800081cb 0x2075c0230695 0x327400040f7937e) (w 0x42653380008207 0x208bca6f0001 0x294c000411b9496 0x4861118000823b)) (q (w 0xaf2000c1230001 0x8c02841238046 0x49e0118a6a80a3 0x1822011c023004d) (w 0x40405f80c11776 0x1ffc26980fe804f 0x2fe3fd87ed0fee 0x30607c81871065))) (q (q (w 0x27ea07fc27910f9 0xec381412b8a0e 0x25ec1b24133808a 0x4f624485968277) (w 0xee022803b03d9 0x10720a2c4ff1135 0x10a433882ed168e 0x1b1c1f887328297)) (q (w 0x1440c9415185fa 0xaac0354051862a 0x28467f804882ab 0x1d459a8aa90e3e) (w 0x10a44ca867100a2 0x208c0a885490856 0x2d2445988410ff6 0x44a0a8c5a30d8e)))))))) (q (q (q (q (q (q (q (w 0xa3c0138107068e 0x8c34b80cd15fe 0x1894146875d0566 0x22cc5a481511172) (w 0x208c45287fb1082 0x25c46240238d8e 0x8c2a48a270b96 0x187c2c2863e82a3)) (q (w 0xcd44a384df0e6a 0x16a42d680531926 0xc540c985c3004e 0xa2c13f827b118a) (w 0xd9434b88b10676 0x33cc103820503fe 0x1b4c215899503ae 0x10b439f8d1f0ed6))) (q (q (w 0xc0a0abc4290ebe 0x311c0adc2ed0572 0x202a0aec81f1142 0x153c1ea82b3087a) (w 0xa3407682d90712 0x1d4045815d0a7a 0x10b44b786af1242 0x57621486711942)) (q (w 0xa3c076854f0225 0x14e40288027020e 0x1d7c2158995062a 0x76421486711942) (w 0x3b613e869680a3 0x5760ae805180a2 0x41c0898303050d 0x87417882b9188e)))) (q (q (q (w 0x22c444f82ed0d2e 0x32840ae881b113a 0x25bc2ee87e502ae 0x55e2148671085a) (w 0x2adc2e18a091189 0x238a0b0cd1f0da6 0x48c302416584f6 0x44c001861f0d6e)) (q (w 0x9f418a8027003e 0x10a43af8d1f0da6 0x15a441f82491002 0x20e40b285650b02) (w 0x10b44858bbb1a9e 0x20fc0b088e3107a 0x353c0ab883d108a 0xcec11e81548247))) (q (q (w 0x2bfc103816105da 0x48c3fb87e70ff2 0x8c0a884290ce2 0x5641088b0682a3) (w 0x1ee4605887682ab 0x19143c641578f3e 0x153c15985c31016 0x55c6cf828d156e)) (q (w 0x248404580790512 0x81c02882070d5e 0x146216890b12de 0x1eec024831100b9) (w 0x21d429885570216 0x227c635879d1816 0x1466a787e500a2 0x824203826115c5))))) (q (q (q (q (w 0x25bc1438ab705b2 0xe440ce405d885a 0x17413d828d0b0e 0x2f4067828f0516) (w 0x1a34298808b0d2e 0xb9c5dd883f059a 0x17740288801107a 0x146216890b0c72)) (q (w 0x55402887e51515 0x8c2a481510c72 0x1034504806a80a3 0xcd4178405d8a66) (w 0x202c6508697187e 0x22c214867110e2 0x248c459407980fe 0x556103890e82a3))) (q (q (w 0x8c02885cb01c5 0x186c22f877c82af 0x1dfc06e815f1746 0x22dc0148a270b96) (w 0x1440f8854902ae 0xa240aa41578046 0xa4513877f047a 0x8c028854902ae)) (q (w 0x243459680d082af 0x18d4141815f00ea 0x37411e80e30512 0xa451385cb0efe) (w 0x15240ab842d12de 0x56a06ec02300a2 0x3ac1b2415784fe 0xc540c9833502a6)))) (q (q (q (w 0x30fc147828b02ae 0x22743fb8697188e 0x265402882d31036 0x19c468f86d30856) (w 0xaac17640eb8852 0x19c40aa823d00d6 0x54e01482070852 0xacc15c801f0225)) (q (w 0x1fe414682ed05e2 0xa3c0ae87e30fe6 0xb4c075820702a6 0x374214867100a2) (w 0x90401382c881d7 0xe1c14283150492 0x10a43af842d12de 0x16bc0b2828c82a7))) (q (q (w 0x10e421d83d50712 0x1d44868a8108b6 0x1cfc6a782d302a6 0x1f9c41e8839085a) (w 0x15a20a9c83f1776 0x33c0bf82c9003e 0x265418a8193004e 0x1d7c216890b0856)) (q (w 0xacc2b440278852 0x311c013827f04fa 0x2eec41f81530516 0x200441c883d0fce) (w 0x374216890b01d6 0x8e02882d30046 0x9e2a48091144d 0x11420983d303c1)))))) (q (q (q (q (q (w 0x152450c8aa90142 0x42c02480f10306 0x26540c980750966 0x8c0a780270856) (w 0x340c12f807a808b 0x202c18186a712ca 0x1fc0228ccd166a 0x1b4c4b781010326)) (q (w 0x347c21684b3132a 0x53c34680270856 0x1fea022c5a30046 0x347c36989230f66) (w 0x9c02f4045808a 0x24f2013c0450046 0x10ec09983d50332 0x54422d83710872))) (q (q (w 0x1160a788750f3a 0x572028c2b30519 0x12403a8045040e 0x152c58c868d0326) (w 0x247c68f86d3029e 0x11621587151a9e 0x1ee10380ed00a1 0xbc415c801f02fd)) (q (w 0x1ec1428c4705da 0x353c362898d1942 0x81c14680510492 0x1fdc3f187f30ff2) (w 0x1160138023008a 0x100463a839b0075 0x18c0d5843b0872 0x2104006845b0246)))) (q (q (q (w 0x2c643c882e70d8e 0x64c03a868d1066 0x353c48f8023029e 0x8e02287e7004e) (w 0x1a5a013c0830521 0x152c24c403b84fe 0x1166a7891f0966 0xda201dc03b00f1)) (q (w 0xec02281b110e6 0x347c6a786d30d8a 0x702022c0750046 0x9e013805181de) (w 0xa5465088a5188d 0xa1c142824902fe 0xc5408381010d8a 0x18e6a7898d035a))) (q (q (w 0x1e61c480b10729 0x133427786790be5 0x1e42bb84c90af6 0x238c49188830f7e) (w 0x347c369806303fa 0x3e4078842b0df6 0x42c02480271a9e 0x6600c8543062a)) (q (w 0x14c4a382d300b9 0x16d42e185a90b5a 0x15cc1b2858d0676 0x53c3f281fd04f6) (w 0x9e147828b0512 0x1d1438080ab018d 0x154c1ba837710e2 0x44c19a8003128e))))) (q (q (q (q (w 0x9c1438ca10492 0x177434b828b051e 0x347c36985430032 0x1cf4214875f0d8a) (w 0x6b408381010c4a 0x353c48f8193131a 0x232001c3150216 0xda445e8289015a)) (q (w 0x692013cd1f0da6 0x124013800300a2 0x2ec18a80f10216 0x8c02280190a86) (w 0x28f200cc2fd0007 0x16b42c6814318ea 0x150c0fe827b0ae6 0xa242da85c30ff2))) (q (q (w 0x1ea406f8142804f 0x44c00f80fd05ee 0x9c14382ed0572 0x1fcc1e587c5068e) (w 0x1bec6a786c5131a 0x1fe4312873d0856 0xa242d2828f0fca 0x1fba00fc0f10676)) (q (w 0x2c7c57f801f04f2 0xc643c586970512 0x347c36987e51516 0x7e00c80230006) (w 0x1b1400f802705e1 0xcec312873d1a9e 0x1a5c1448b1f15fe 0x1b4c3f283190f16)))) (q (q (q (w 0x6401180031a3e 0x7044da87ee803f 0x7c3f6845b13be 0x1f9454583190f16) (w 0x1b4c2a180230032 0x660018d1f0e36 0x311c15c804f0b59 0x328417685c3002e)) (q (w 0x9fc13e85b505e2 0x2bfc34b833b0512 0x353c36287f30fc6 0xc3fc86250e7a) (w 0xe00182fd0032 0xe240588c3b102d 0x3c4173810f0992 0x26d40244017862a))) (q (q (w 0x5c41984730033 0x211421586fb12b2 0xb9c2a180230176 0x17c001883f0fce) (w 0x26d442240178006 0x347c38d85430176 0x5c48684730092 0x17c00182e70046)) (q (w 0x5e06180038006 0x3604030401f85fa 0x144c3bb80c4804f 0x225c28980de808b) (w 0x1efc1d08a9f08fe 0x12414a88a51182 0x3e40858697035a 0x307438d898d01e2))))))) (q (q (q (q (q (q (w 0x8c68f8d4f062a 0x7c01d8017003e 0x363c016806a8077 0x301c26280d70242) (w 0x53c3df84ef092e 0x3e434b8193052a 0x353c18a891f01e2 0x8c00b801f0006)) (q (w 0x9c4024402d8076 0xb600f802d0077 0x5c01686c71669 0x2542898730802f) (w 0x6a016c0830926 0x208c08584210aba 0x1d401386c7112e 0xb402480470076))) (q (q (w 0x5c00f80230006 0x5c0c1801e8037 0x5e00180c30036 0x1e442de83d50ce5) (w 0x10c5cf80e30bfa 0x1b1c42085cb190e 0x1f9c17380031066 0x17a00dc023002e)) (q (w 0xb9c00d8421001a 0x15ac5ec401b802e 0x1141c48b0710be 0x7e29880f10992) (w 0x1d0405280291891 0x6442240279a86 0x9c14488e30e4a 0x20cc02f80b9003e)))) (q (q (q (w 0x8c00187e705ce 0xb0200cc0170036 0x20dc02488011322 0x157436388410232) (w 0x108400d80030b46 0xb9c011801908e6 0x16cc0354003802e 0x6f41d5846e802f)) (q (w 0xab200cc0bd02ce 0x1f4001401b8052 0x7e1fb81028007 0xbc2011c5b700d5) (w 0x2040014027999a 0x18442ad806a8007 0x79401880cb07f2 0xf3c20c402d823a))) (q (q (w 0x42436f816f09ee 0x189c3598029013e 0x1b400b865a8063 0xdc051808f0062) (w 0xb44be80a90082 0x5e00186270662 0x8ec49b8055016d 0xc4c0b785e9046a)) (q (w 0x2c52880e5079a 0xb44be80a9002e 0x2e00186270662 0xe0c3b680d91081) (w 0xaac01b806700ea 0x69c2d885b300d6 0x189c0e7806d0cb6 0x2a43b2833101a6))))) (q (q (q (q (w 0x2e005800312fa 0x34c4f38a4f06a9 0x248c08840178006 0x4fc34786d30e36) (w 0x5c069800b029e 0xc4be80a90eca 0x1434308806a8017 0x189c32d85b10b66)) (q (w 0x5bc1e389a4805b 0x1b408486df00e6 0xe40168029013e 0x14001851302f6) (w 0x14bc1ec87ac800b 0x133456d808b0706 0x189c1e683130bd2 0x394024876501a6))) (q (q (w 0x2a400185f10556 0x12014c00312fa 0x1c0148a5102da 0x2a43b280170016) (w 0xc069897d0662 0x16cc352806a800b 0xc4c32d802501ca 0x189c35185e90212)) (q (w 0x2a340f440078662 0x25f40548007000a 0x8a002c00300fa 0x4c43ab811b027a) (w 0x120c36084bf0196 0x46c09840078006 0x82005c5450dea 0x1e00380178006)))) (q (q (q (w 0x1c011c02f0e65 0x120c00b40078006 0xc0058cad1376 0x1e0018023000e) (w 0x247c288890d0281 0x7f41c481b50e1a 0x151402b8a451462 0x7aa00bc0490006)) (q (w 0x1fec59a88411692 0x21f2011cb150dc2 0x247c3b587110c86 0xe240da870d0e0e) (w 0x84c4ff83b50af6 0x5c07481170012 0xb0c011854500ae 0xc00380490eca))) (q (q (w 0xc0094007800a 0x24017800a8013 0xb0c649400b8006 0x14003800b0027) (w 0x24340458026800b 0xa5436983550d76 0xb8437040079246 0x1603e80048017)) (q (w 0xc02b85311839 0x2cc04883ee802f 0x2011c483097e 0xa600180258d8e) (w 0x53c07884bf05e9 0xc014868d0a62 0x21e40438df4805b 0xb6001802d0d8e)))))) (q (q (q (q (q (w 0x20ca018c6270799 0x1243b285311062 0x33b44b8402d805a 0xb540894007800e) (w 0x87457f86af0296 0x1edc3dd87bd0f56 0x14c408080f9020e 0x3a400380010fca)) (q (w 0xc002802d0a8e 0x30418a40058116 0x143d68059106e 0x7ea002c0030116) (w 0x1ec4419887501f2 0x14c2002c02d000a 0x1fc00a40078eca 0x9c0f586c30d76))) (q (q (w 0x1ec44198ccd09ba 0x1d9400388711016 0x1601680050092 0xc01582e11925) (w 0x34c0058000800f 0x143f68003000e 0x52c1458126800f 0x3d43118aff0d2e)) (q (w 0x1c3fb8207054e 0x1f9c3f987e30006 0x2a2a003c0050f52 0x1b1c3fd87e504f2) (w 0x1f400280070092 0x159c06640058102 0x2f9c24740078d8e 0x121c167823b0976)))) (q (q (q (w 0x223403e82270022 0x133c365400b8006 0x1f400585f10126 0x32dc097400b8006) (w 0x34d428e40158c82 0x5430d86b3012e 0x1d3403e888d028a 0x1d435f40278006)) (q (w 0x1ac11e85b70506 0xc446802700da 0x1f0c4a08844805b 0x12c585801500ea) (w 0x16ac1cb861b0022 0x1f4113864f0c2a 0x4fa00ac0030e9a 0x195427e8b1915d6))) (q (q (w 0x9c016814f01ee 0x89c000874d002a 0x56005800300fa 0x31cc098823b0291) (w 0x26c03e86110766 0x2e1c50f40278006 0xdc2e18655084e 0x9c3b0801f0b76)) (q (w 0x23c434780150112 0x89c36b88e70da6 0x2c1b486d913b6 0xc000829500fa) (w 0x3cc518400b800a 0x45c327839916aa 0x1f42a288c30f32 0x1c02440158006))))) (q (q (q (q (w 0x10341d38862804f 0x3a400f8117006e 0x560018545002a 0x1400a807d004d) (w 0x25c69b400b8016 0xc2e58689117e 0x58c00889e8803f 0x9e2e589b11296)) (q (w 0x10c40af80930e99 0xc00f802708ae 0x2143ff401f802a 0x116c57c40278b96) (w 0x15fc2ed87c30f0e 0x1242e582c3004e 0x2c00f80470eca 0x12005c00500fa))) (q (q (w 0x12ec09c402d8752 0x108400689fb0436 0xe600187610862 0x14a409b8b13006d) (w 0xe4019805b0906 0x151c3b0811b0862 0x140018029005a 0x6ec557402d8016)) (q (w 0xc4189822b0bd2 0xc00d800500fa 0x211201dc00b005a 0x1063d6884113aa) (w 0x124020883105f9 0x1c03e802d0076 0x1e03e802d0092 0x1c21081050019)))) (q (q (q (w 0x176c3d6403b800a 0x1ffa020c07d1062 0x12402087e700e2 0xee03e802d0076) (w 0xc4189843117e5 0x1f400680af104e 0xb400180050842 0x2c01d8547000e)) (q (w 0x140168012800b 0x31c443a40058102 0xe0a003cd4f0a62 0xaac282843700ea) (w 0x360268cf28017 0x4e001807d12f9 0x14a401780cb006d 0xb600185450906))) (q (q (w 0x20cc3ba812d12a9 0x21144c88841121a 0x1dcc1c480170216 0x5ec5aa865d045a) (w 0x15c00a811701d2 0xb402480030a8a 0x2d0407d8064802f 0x5c00185450a1e)) (q (w 0x22fa009c07d0026 0x17a436f81090ba6 0x5e0028003007e 0x1400183310372) (w 0x1bcc291880c805b 0x22c666402f81e2 0x19d2018cd7506aa 0x1fec43c8b490216))))))))) (q (q (q (q (q (q (w 0xb603e802c8077 0x32c53888b5005d 0x4541f280030906 0x4c00280030002) (w 0x42c14a8030805f 0x12401d80bf0092 0xbe0168013005e 0xa543ba83010091)) (q (w 0x2104419883d121a 0xc0178059108a 0x2232017c02d0026 0x53c3d3403b8006) (w 0x42c006810b00d2 0x1ffa006c03b0092 0xfe3fb87fb1642 0x15f4094843f1569))) (q (q (w 0x2644420883d1006 0x12401f800d108a 0xfcc02d80a70076 0xb40098003005e) (w 0x47c2748022801b 0x4540658b3d116a 0x8e00280030906 0x361c018885d0c81)) (q (w 0xe2c45b84d3013a 0x1a4c473808b05e6 0x19d2017c10b0e22 0x124085802f040e) (w 0xc4382813a805f 0x42c2ee802f199a 0xb400680230092 0x8c02480270026)))) (q (q (q (w 0x4e009802d001a 0xa24149818d0f21 0x4c2e5850f0d2e 0x1f40068119001a) (w 0x4e4188048801b 0xc3fd80011082 0x8ca000c07d0d8e 0x22fc00b81090476)) (q (w 0x5e2e580030662 0x5600180150249 0xc4228181116d 0x5400b8b070a76) (w 0xb62e580848047 0x5400480490046 0x19143d24023802e 0x5e2017c2890526))) (q (q (w 0xd243d2807508b6 0x33cc085802f1032 0x12401685cb108a 0x3400a8023003e) (w 0x22011c001002e 0x8c0138049003e 0x40068017002a 0x153c0ed81268003)) (q (w 0x2610389c505da 0x382000c07d0001 0x3600280030372 0x2a00ac01d0699) (w 0x122005c9ad0792 0x5e078810b097e 0xdc279839b0015 0xc002805b02f6))))) (q (q (q (q (w 0x27ec0958017000e 0x342a380031156 0x316c0e8400b8002 0xf410c8147006a) (w 0x2d427987510736 0x20cc02d817b0022 0x27ec06c809b0192 0x151c23e80051156)) (q (w 0x145c42080030002 0x13cc2c989ac8023 0x44002800302f6 0x1072005c00b001a) (w 0x17c402482ab0216 0x1943bc849b0956 0x106c1a689ad0b1e 0x36340cb809f117e))) (q (q (w 0xc002801b0c4e 0x36342f5400d8002 0x82c313810d0fca 0x3400280030b12) (w 0x1dc010400d8016 0x27ec04d800f09de 0x4600280031156 0x4005800d0a8e)) (q (w 0x26c2778c50802f 0x1f9445589fb0dbe 0x5c00180af000a 0x2c000800d0a8e) (w 0x15ec2f28922801b 0xfa42e1834d135a 0x36340cb809f117e 0xc002801b0c4e)))) (q (q (q (w 0x5e0008841052a 0x1400180151359 0x8200ac0170b12 0x22ac04d800f0072) (w 0x151c00880010006 0x4005800d002a 0xc01582fd0017 0xaac0e9400d8016)) (q (w 0xc00085471156 0x3e3fd87f7040e 0x3400787e501b5 0x4a005c00b0fce) (w 0x5ea006c05f0052 0xc0498385029a 0x20a428985be801f 0x3c2ac86170cae))) (q (q (w 0x342007c0030906 0x3fc0bd837d0732 0x42c298831500ea 0x34005800f0092) (w 0x5600182f48023 0x460098011001a 0x21140018059021d 0x6e008800b002f)) (q (w 0x211400d8015021d 0x36006800b0022 0xe0a008c0f10269 0x194c2fd401b8116) (w 0x279c144857b0816 0x21f41c18a7f11fa 0x186c3b0801b199a 0xc29482ab1176)))))) (q (q (q (w 0x120c00880010a8e 0x3400587330006 0x16c03780368023 0xc24185290022) (w 0x40068547000a 0x9e40fd88b6800b 0x3400280490216 0x1600580170016)) (q (w 0x3c4001876102ed 0x1e2a380070e66 0xc00380330049 0x2c00680010026) (w 0x39c00c4007800a 0x20cc0c9831507b6 0x1be441c8801121a 0xcc02f4011885a))) (q (q (w 0x20fc00184ad0022 0x265406a883d106e 0x3400080070856 0x22000c0050016) (w 0x1fda002c6710006 0x13340078a71076e 0x19c413c8c930092 0x1f9c00182fd0852)) (q (w 0x26417640038ffe 0x543fb8207000a 0xa3c33882790092 0x1a5c57f84290516) (w 0x1f9c3ff800305fa 0x20403e800b0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h16 h23 h28 h32 h48 h55 h59 h61 h95 h96 h97 h110 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u23 Z924 23),(R Z1903 u97 97),Z2922⟩,⟨⟨Z315,Z4116,Z315,Z315⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2100,Z3424⟩,⟨Z524,(R u95 Z1384 95),(R (R Z2300 u46 46) u61 61),Z3703⟩,⟨Z657,(R u98 Z1739 98),Z2656,Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z974 18),Z1958,Z2981⟩,⟨⟨(R Z351 u87 87),Z4143,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1227,(R u110 (R u98 Z2154 98) 110),Z3495⟩,⟨Z548,Z1455,(R u63 (R u48 Z2388 48) 63),Z3762⟩,⟨(R u110 Z704 110),Z1782,Z2699,Z3914⟩⟩,⟨⟨⟨Z185,Z4046,Z185,Z185⟩,(R u23 Z1027 23),(R u48 Z2013 48),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1260,(R (R Z2217 u111 111) u123 123),Z3577⟩,⟨Z597,(R u32 Z1503 32),Z2512,Z3808⟩,⟨(R u95 Z764 95),(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4083,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R Z2058 u112 112),Z3318⟩,⟨Z486,(R u82 Z1322 82),(R u48 Z2241 48),Z3632⟩,⟨Z630,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2604,Z3841⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z2878,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z936 23),(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u23 Z319 23),Z4120,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1182,Z2109,Z3445⟩,⟨Z530,Z1428,(R u110 Z2311 110),Z3719⟩,⟨Z663,Z1746,Z2678,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R Z1982 u55 55),Z2994⟩,⟨⟨Z380,Z4147,Z380,Z380⟩,(R (R Z1233 u87 87) u96 96),(R u110 (R u98 Z2161 98) 110),Z3536⟩,⟨Z555,(R (R Z1471 u31 31) u61 61),(R u63 Z2396 63),Z3773⟩,⟨(R u110 Z715 110),Z1792,(R (R Z2722 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨Z194,Z4053,Z194,Z194⟩,(R u23 Z1039 23),(R u48 Z2025 48),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z440 65),Z1277,(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨Z615,(R u32 Z1514 32),(R Z2538 u97 97),Z3816⟩,⟨Z805,(R u98 Z1837 98),(R Z2779 u62 62),Z3942⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4097,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1107 82),Z2074,Z3324⟩,⟨Z498,(R u82 Z1329 82),Z2253,Z3641⟩,⟨Z634,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u82 Z901 82),Z1880,(R (R Z2884 u55 55) u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3996,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z952,(R u98 Z1937 98),Z2958⟩,⟨⟨Z331,Z4126,Z331,Z331⟩,(R u23 Z1189 23),Z2117,Z3462⟩,⟨Z539,Z1440,(R u110 Z2362 110),Z3733⟩,⟨Z667,Z1765,Z2682,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),Z1988,(R u126 Z3003 126)⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,Z1242,Z2179,Z3542⟩,⟨Z559,Z1478,(R u63 Z2402 63),Z3789⟩,⟨Z735,(R Z1798 u97 97),Z2732,Z3928⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4058,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,(R u48 Z2031 48),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z447 65),Z1286,(R u48 Z2228 48),Z3613⟩,⟨Z619,(R u126 Z1535 126),(R u34 (R u18 Z2560 18) 34),Z3828⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1841 98),(R u126 Z2787 126),Z3949⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,(R u82 Z1114 82),Z2086,Z3333⟩,⟨Z512,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2265,Z3665⟩,⟨Z645,(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨(R u82 Z907 82),Z1887,(R (R Z2906 u119 119) u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4004,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z965 u87 87),(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z344,Z4130,Z344,Z344⟩,(R u32 Z1197 32),(R u98 Z2145 98),Z3467⟩,⟨Z544,(R Z1445 u96 96),(R u126 (R u110 Z2374 110) 126),Z3756⟩,⟨(R (R Z695 u16 16) u46 46),Z1778,Z2693,Z3907⟩⟩,⟨⟨⟨Z174,Z4042,Z174,Z174⟩,(R u82 Z1012 82),(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,Z1251,(R Z2196 u59 59),Z3560⟩,⟨Z565,(R Z1498 u125 125),(R (R u48 (R (R Z2461 u16 16) u46 46) 48) u64 64),Z3800⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1072 u87 87),Z2044,(R u126 (R u110 Z3223 110) 126)⟩,⟨Z455,(R u18 Z1305 18),(R u48 Z2235 48),Z3617⟩,⟨Z624,(R Z1547 u96 96),(R u98 (R u82 Z2586 82) 98),Z3832⟩,⟨(R u18 (R u1 Z836 1) 18),Z1855,Z2795,Z3955⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4110,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1126,Z2093,Z3341⟩,⟨Z518,(R u95 Z1372 95),(R Z2275 u112 112),Z3684⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨(R u82 Z914 82),Z1898,(R (R Z2910 u119 119) u128 128),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3984,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z926,Z1905,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u23 Z316 23),Z4117,(R u23 Z316 23),(R u23 Z316 23)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2102,Z3428⟩,⟨Z525,(R Z1391 u123 123),(R Z2302 u61 61),Z3704⟩,⟨Z658,(R u98 Z1740 98),Z2665,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4009,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z982 18),Z1959,(R Z2990 u62 62)⟩,⟨⟨(R Z352 u87 87),Z4144,(R Z352 u87 87),(R Z352 u87 87)⟩,(R (R Z1229 u87 87) u96 96),(R u98 Z2157 98),Z3496⟩,⟨Z550,Z1464,(R u63 (R u48 Z2390 48) 63),Z3763⟩,⟨(R u110 Z706 110),Z1789,Z2700,Z3915⟩⟩,⟨⟨⟨Z186,Z4047,Z186,Z186⟩,Z1032,(R u48 Z2016 48),(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1265,(R Z2218 u111 111),Z3578⟩,⟨Z599,Z1506,Z2513,Z3809⟩,⟨(R u95 Z767 95),(R u98 Z1828 98),Z2753,Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4091,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R Z2059 u112 112),Z3319⟩,⟨Z491,(R u82 Z1323 82),(R u48 Z2242 48),Z3633⟩,⟨Z631,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R u82 (R u65 Z864 65) 82),Z1874,(R (R Z2880 u55 55) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3993,(R u65 Z28 65),(R u65 Z28 65)⟩,Z937,(R u34 Z1918 34),Z2946⟩,⟨⟨(R u23 Z320 23),Z4121,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u32 (R u23 Z1184 23) 32),(R Z2112 u97 97),Z3452⟩,⟨Z531,Z1429,Z2320,Z3722⟩,⟨Z664,Z1751,Z2679,Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R Z1983 u55 55),Z2995⟩,⟨⟨Z393,Z4148,Z393,Z393⟩,Z1235,(R u98 Z2163 98),Z3538⟩,⟨Z556,(R (R Z1473 u31 31) u61 61),(R u63 Z2398 63),Z3774⟩,⟨(R u110 Z716 110),(R Z1794 u97 97),(R Z2723 u55 55),Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1043,(R u48 Z2026 48),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z441 65),Z1280,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z616,(R Z1525 u62 62),(R Z2539 u97 97),Z3817⟩,⟨Z808,(R u98 Z1838 98),(R u126 Z2781 126),Z3944⟩⟩,⟨⟨⟨Z275,Z4099,Z275,Z275⟩,(R u82 Z1108 82),Z2076,Z3325⟩,⟨(R Z509 u66 66),Z1341,Z2257,Z3642⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2623,Z3858⟩,⟨(R u82 Z902 82),Z1881,Z2897,Z3967⟩⟩⟩,⟨⟨⟨⟨Z88,Z3997,Z88,Z88⟩,Z953,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z333,Z4127,Z333,Z333⟩,(R u32 (R u23 Z1190 23) 32),(R u34 Z2119 34),Z3463⟩,⟨Z541,(R Z1441 u96 96),(R u126 (R u110 Z2363 110) 126),Z3735⟩,⟨Z668,Z1769,Z2690,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z1997,(R u126 Z3004 126)⟩,⟨⟨Z403,Z4154,Z403,Z403⟩,Z1245,(R Z2191 u59 59),Z3543⟩,⟨Z560,(R u95 Z1484 95),(R (R u48 (R (R Z2458 u16 16) u46 46) 48) u64 64),Z3792⟩,⟨(R Z746 u16 16),Z1799,Z2733,Z3929⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,Z2040,(R u126 (R u110 Z3220 110) 126)⟩,⟨(R u65 Z449 65),Z1288,(R u48 Z2229 48),Z3614⟩,⟨Z620,(R u126 Z1536 126),(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R (R Z829 u96 96) u112 112),Z1850,(R u126 Z2788 126),Z3950⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4107,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z2088,Z3335⟩,⟨Z513,(R (R Z1367 u31 31) u59 59),Z2269,Z3668⟩,⟨Z646,(R u34 Z1719 34),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u82 Z909 82),Z1892,(R (R Z2907 u119 119) u128 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4005,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z966 u87 87),(R u110 (R u98 Z1948 98) 110),Z2965⟩,⟨⟨(R Z347 u87 87),Z4131,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u32 Z1200 32),(R u110 (R u98 Z2148 98) 110),Z3488⟩,⟨Z545,Z1447,(R u126 (R u110 Z2375 110) 126),Z3758⟩,⟨(R (R Z697 u16 16) u46 46),Z1779,Z2695,Z3908⟩⟩,⟨⟨⟨Z175,Z4043,Z175,Z175⟩,Z1021,(R (R Z2009 u111 111) u119 119),Z3085⟩,⟨⟨(R u1 Z411 1),Z4159,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1254,Z2198,Z3572⟩,⟨(R (R Z588 u16 16) u28 28),Z1500,Z2488,Z3801⟩,⟨(R u95 Z753 95),(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4063,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,Z2047,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z460,(R u18 Z1306 18),(R u48 Z2236 48),Z3618⟩,⟨Z625,(R u127 (R u95 Z1592 95) 127),(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2802,Z3956⟩⟩,⟨⟨⟨Z309,Z4111,Z309,Z309⟩,(R u23 Z1130 23),Z2094,Z3372⟩,⟨Z519,(R u95 Z1373 95),Z2276,Z3686⟩,⟨Z652,(R u98 Z1735 98),Z2647,Z3881⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1899 u97 97),(R Z2911 u128 128),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3985,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z934 23),(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u23 Z317 23),Z4118,(R u23 Z317 23),(R u23 Z317 23)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2103,Z3437⟩,⟨Z528,Z1423,(R u110 Z2307 110),Z3706⟩,⟨Z659,(R u98 Z1742 98),Z2670,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),Z1962,(R Z2991 u62 62)⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,(R (R Z1230 u87 87) u96 96),(R u98 Z2158 98),Z3500⟩,⟨Z551,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3764⟩,⟨(R u110 Z710 110),Z1790,Z2719,Z3916⟩⟩,⟨⟨⟨Z187,Z4048,Z187,Z187⟩,(R u23 Z1037 23),(R u48 Z2019 48),Z3112⟩,⟨(R u1 Z424 1),Z1267,(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨Z612,Z1508,Z2525,Z3810⟩,⟨(R Z772 u111 111),(R u98 Z1829 98),Z2756,Z3940⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4093,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),Z2064,Z3321⟩,⟨Z492,(R u82 Z1325 82),Z2247,Z3635⟩,⟨Z632,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,(R (R Z2881 u55 55) u64 64),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,Z941,(R u98 Z1932 98),Z2947⟩,⟨⟨Z328,Z4122,Z328,Z328⟩,(R u23 Z1186 23),(R Z2114 u97 97),Z3456⟩,⟨Z534,Z1430,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z665,Z1752,Z2680,Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R Z1984 u55 55),(R u126 Z2997 126)⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,Z1236,Z2170,Z3539⟩,⟨Z557,(R u95 Z1474 95),(R u63 Z2399 63),Z3784⟩,⟨Z718,(R Z1795 u97 97),(R (R Z2724 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4055,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1048,(R u48 Z2028 48),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1282,Z2223,Z3596⟩,⟨Z617,Z1532,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z814,(R u98 Z1839 98),Z2782,Z3945⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,(R u82 Z1109 82),Z2080,Z3327⟩,⟨(R Z510 u66 66),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2258,Z3651⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),Z2624,Z3860⟩,⟨(R u82 Z903 82),Z1882,Z2898,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3998,(R u1 Z89 1),(R u1 Z89 1)⟩,Z963,(R u110 (R u98 Z1942 98) 110),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z335,Z4128,Z335,Z335⟩,(R u32 (R u23 Z1191 23) 32),(R u34 Z2125 34),Z3464⟩,⟨Z542,(R Z1442 u96 96),(R u110 Z2364 110),Z3739⟩,⟨Z671,Z1770,Z2691,Z3904⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,(R u82 Z1010 82),(R (R Z2005 u111 111) u119 119),(R u126 Z3010 126)⟩,⟨⟨Z404,Z4155,Z404,Z404⟩,Z1247,(R Z2193 u59 59),Z3553⟩,⟨Z562,(R u95 Z1485 95),(R (R u48 (R (R Z2459 u16 16) u46 46) 48) u64 64),Z3793⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1800 34),Z2736,Z3930⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4060,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1070 u87 87),Z2041,(R u126 Z3221 126)⟩,⟨(R u65 Z450 65),(R u18 Z1293 18),(R u48 Z2230 48),Z3615⟩,⟨Z621,(R u126 Z1545 126),(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨Z830,Z1852,(R u126 Z2793 126),Z3951⟩⟩,⟨⟨⟨Z300,Z4108,Z300,Z300⟩,(R u82 Z1120 82),Z2089,Z3337⟩,⟨Z515,(R u95 Z1368 95),(R Z2270 u112 112),Z3670⟩,⟨Z648,(R u34 Z1724 34),(R Z2644 u123 123),Z3868⟩,⟨(R u82 Z910 82),Z1893,(R Z2908 u119 119),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u110 (R u98 Z1949 98) 110),Z2968⟩,⟨⟨(R Z349 u87 87),Z4141,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u32 Z1202 32),(R u98 Z2151 98),Z3489⟩,⟨Z546,Z1452,(R (R u110 Z2377 110) u112 112),Z3760⟩,⟨(R u110 Z701 110),Z1780,Z2696,Z3912⟩⟩,⟨⟨⟨Z176,Z4044,Z176,Z176⟩,Z1023,(R (R Z2010 u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1256,Z2200,Z3574⟩,⟨(R (R Z590 u16 16) u28 28),(R u32 Z1501 32),Z2499,Z3803⟩,⟨(R u95 Z756 95),(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4079,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),Z2053,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z472,(R u82 Z1316 82),Z2239,Z3619⟩,⟨Z626,(R u127 (R u95 Z1595 95) 127),Z2594,Z3835⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z2859,Z3957⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4112,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u23 Z1132 23),Z2096,Z3397⟩,⟨Z520,Z1375,(R (R Z2297 u46 46) u61 61),Z3688⟩,⟨Z653,(R u98 Z1736 98),Z2652,Z3882⟩,⟨Z917,(R Z1900 u97 97),Z2912,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z935 23),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z318,Z4119,Z318,Z318⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2106,Z3439⟩,⟨Z529,Z1424,(R u110 Z2309 110),Z3716⟩,⟨Z660,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2673,Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z986 18),(R Z1979 u55 55),(R u126 Z2992 126)⟩,⟨⟨(R Z378 u16 16),Z4146,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1232 u87 87) u96 96),(R u110 (R u98 Z2160 98) 110),Z3524⟩,⟨Z554,(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3765⟩,⟨(R u110 Z712 110),Z1791,(R (R Z2721 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4051,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1038 23),(R u48 Z2020 48),Z3117⟩,⟨(R u1 Z426 1),Z1268,(R Z2220 u123 123),Z3589⟩,⟨Z613,(R u32 Z1512 32),(R Z2537 u97 97),Z3813⟩,⟨Z804,(R u98 Z1836 98),Z2757,Z3941⟩⟩,⟨⟨⟨Z244,Z4095,Z244,Z244⟩,(R u82 Z1103 82),Z2070,Z3323⟩,⟨Z497,(R u82 Z1328 82),Z2252,Z3639⟩,⟨Z633,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,(R (R Z2883 u55 55) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R u110 (R u98 Z1936 98) 110),Z2948⟩,⟨⟨Z330,Z4125,Z330,Z330⟩,(R u32 (R u23 Z1187 23) 32),(R Z2115 u97 97),Z3460⟩,⟨Z536,Z1436,(R u126 (R u110 Z2361 110) 126),Z3726⟩,⟨Z666,Z1763,Z2681,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),Z1985,(R u126 Z2998 126)⟩,⟨⟨Z401,Z4150,Z401,Z401⟩,Z1239,Z2174,Z3540⟩,⟨Z558,(R u95 Z1475 95),(R u63 Z2401 63),Z3787⟩,⟨Z724,(R Z1796 u97 97),(R (R Z2726 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4057,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R u48 Z2029 48),(R Z3121 u123 123)⟩,⟨(R u65 Z446 65),Z1285,(R u48 Z2224 48),Z3602⟩,⟨Z618,(R u126 Z1533 126),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1840 98),Z2783,Z3947⟩⟩,⟨⟨⟨Z288,Z4104,Z288,Z288⟩,(R u82 Z1113 82),Z2083,Z3328⟩,⟨(R Z511 u66 66),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2259,Z3661⟩,⟨Z639,(R u34 (R u1 Z1668 1) 34),Z2630,Z3861⟩,⟨(R u82 Z906 82),Z1886,Z2904,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4003,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z964 u87 87),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z341,Z4129,Z341,Z341⟩,(R u23 Z1192 23),(R u34 Z2131 34),Z3465⟩,⟨Z543,(R Z1443 u96 96),(R u126 (R u110 Z2365 110) 126),Z3741⟩,⟨(R (R Z694 u16 16) u46 46),Z1777,Z2692,Z3906⟩⟩,⟨⟨⟨Z172,Z4040,Z172,Z172⟩,(R u82 Z1011 82),(R Z2006 u111 111),Z3015⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,Z1248,(R Z2195 u59 59),Z3559⟩,⟨Z564,(R u95 Z1487 95),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3794⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1802 34),Z2745,Z3932⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4061,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1071 u87 87),Z2043,(R u126 (R u110 Z3222 110) 126)⟩,⟨(R u65 Z452 65),(R u18 Z1297 18),Z2233,Z3616⟩,⟨Z622,(R u126 Z1546 126),(R u98 (R u82 Z2583 82) 98),Z3831⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R u126 Z2794 126),Z3953⟩⟩,⟨⟨⟨Z305,Z4109,Z305,Z305⟩,(R u82 Z1121 82),Z2091,Z3339⟩,⟨Z517,Z1370,(R Z2271 u112 112),Z3680⟩,⟨Z650,(R u34 Z1726 34),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u82 Z912 82),Z1894,(R (R Z2909 u119 119) u128 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),(R u98 Z1950 98),Z2969⟩,⟨⟨(R Z350 u87 87),Z4142,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1224,(R u98 Z2152 98),Z3493⟩,⟨Z547,Z1453,(R u63 (R u48 Z2385 48) 63),Z3761⟩,⟨Z702,Z1781,Z2697,Z3913⟩⟩,⟨⟨⟨Z184,Z4045,Z184,Z184⟩,(R u23 Z1025 23),Z2011,(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1259,Z2211,Z3575⟩,⟨Z594,(R u32 Z1502 32),Z2511,Z3806⟩,⟨(R u95 Z758 95),(R u98 Z1826 98),(R Z2751 u125 125),Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4081,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),Z2056,Z3317⟩,⟨Z478,(R u82 Z1319 82),(R u48 Z2240 48),Z3620⟩,⟨Z628,(R u127 (R u95 Z1598 95) 127),Z2598,Z3837⟩,⟨(R u82 (R u65 Z859 65) 82),Z1868,Z2872,Z3958⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4114,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u23 Z1135 23),Z2097,Z3422⟩,⟨Z522,(R u95 Z1379 95),(R (R Z2299 u46 46) u61 61),Z3697⟩,⟨Z656,(R u98 Z1737 98),Z2655,Z3883⟩,⟨(R u23 Z922 23),(R Z1901 u97 97),Z2921,Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

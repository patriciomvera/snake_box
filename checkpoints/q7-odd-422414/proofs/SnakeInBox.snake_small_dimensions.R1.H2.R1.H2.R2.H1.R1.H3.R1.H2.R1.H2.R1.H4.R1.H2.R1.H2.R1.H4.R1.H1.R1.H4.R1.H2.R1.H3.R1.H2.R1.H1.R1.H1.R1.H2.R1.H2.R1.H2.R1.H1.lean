import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2523243 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133055537627226) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 133605361361107) (lf 3260675)) (node (lf 783713206245908614) (lf 4094107701) (lf 1794139) (lf 3342663)) (node (lf 50029725442067) (lf 1548349) (lf 123710025113761) (lf 123154966773776)) (node (lf 35736342749209) (lf 5973352521) (lf 134706483716275) (lf 1335398))) (node (node (lf 9597689991) (lf 3288703019) (lf 7852433429) (lf 3490073)) (node (lf 5570224147) (lf 1396146674501828646) (lf 53332555817045) (lf 3539291)) (node (lf 120407194820755) (lf 103916399599773) (lf 1941733) (lf 835608)) (node (lf 106113677910173) (lf 14698520779) (lf 136905641320629) (lf 12214640694))) (node (node (lf 2885902347) (lf 26941189316623) (lf 1540278906820018198) (lf 3162407)) (node (lf 10182981059645553156114) (lf 66524816023607) (lf 139103053766869) (lf 3285391)) (node (lf 103914654638235) (lf 1441187618913386528) (lf 15906463915) (lf 136349911810076)) (node (lf 1400995) (lf 14027432077) (lf 16577880247) (lf 119859653066816))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 48934106505241) (lf 3440955)) (node (lf 118208171532435) (lf 1116994424628740264) (lf 15101321435) (lf 3375485)) (node (lf 88521357582479) (lf 1745101) (lf 843823) (lf 136350046027806)) (node (lf 100617059377319) (lf 123709085556881) (lf 1121530463204868280) (lf 835662)))) (node (node (node (node (lf 1204363) (lf 15033221216) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 120410953375891) (lf 3350935)) (node (lf 114909770817679) (lf 93091568025198314593337364) (lf 1558295504352788506) (lf 3162451)) (node (lf 50029859659787) (lf 68723839311931) (lf 1013431976714764448) (lf 10469212184)) (node (lf 53330676293663) (lf 7047028745) (lf 1108019665061036210) (lf 16912769148))) (node (node (lf 13355835527) (lf 3288702989) (lf 14295916693) (lf 3391773)) (node (lf 10134659219) (lf 101717107957927) (lf 68725718605853) (lf 3408225)) (node (lf 120409073868947) (lf 139101174472885) (lf 7047274567) (lf 10940022812)) (node (lf 123708011454623) (lf 6241755211) (lf 139104933028053) (lf 12482887738))) (node (node (lf 10403029131) (lf 11745443982) (lf 122609976631447) (lf 3162419)) (node (lf 17044108140563) (lf 35737953443865) (lf 139103322218709) (lf 3506547)) (node (lf 6936696433977169445004) (lf 106115490054304) (lf 15839346858) (lf 100066161770526)) (node (lf 10773348927599370633250) (lf 5436465167) (lf 66528305946681) (lf 133053792796736))) (node (node (lf 43432789794823) (lf 133602945179827) (lf 66526963769369) (lf 3375425)) (node (lf 118209782210711) (lf 33539064487963) (lf 14967070879) (lf 3506557)) (node (lf 720663361889681550) (lf 47834058006599) (lf 1933544) (lf 12215148598)) (node (lf 783718705347707014) (lf 14027399313) (lf 1711436585126035516) (lf 119861129461846)))) (node (node (node (node (lf 1006706695) (lf 1876070) (lf 1006706695) (lf 1006706695)) (lf 102815948431499) (lf 1089988771796639890) (lf 3383707)) (node (lf 936836693155217544) (lf 12685090997) (lf 122610245001371) (lf 3424599)) (node (lf 87421711769739) (lf 68723839311917) (lf 13060754226330580041762) (lf 12214255640)) (node (lf 35736342732817) (lf 14564335817) (lf 68727597867123) (lf 123156980039726))) (node (node (lf 9740205152083120300038) (lf 12684992683) (lf 16443482325) (lf 3440927)) (node (lf 12013756563) (lf 1107986675685277862) (lf 53332555702301) (lf 3539297)) (node (lf 8043618172539944263826) (lf 139100905906333) (lf 1908841) (lf 105563585773596)) (node (lf 123708011454609) (lf 5436448781) (lf 9298276040563618513076) (lf 12483076154))) (node (node (lf 13624270987) (lf 35737416605713) (lf 9076798002144061472918) (lf 3391797)) (node (lf 47830836387863) (lf 106115288719541) (lf 139103322218653) (lf 3252619)) (node (lf 8117414155484147122316) (lf 614467) (lf 2072813) (lf 10603839518)) (node (lf 1482921) (lf 12322785372643846045710) (lf 1693419987324829752) (lf 14362001475))) (node (node (lf 96216999387275) (lf 133602945163411) (lf 123709622509769) (lf 3522881)) (node (lf 963870385950048390) (lf 1414162721943142426) (lf 1585320401323098192) (lf 85771570872336)) (node (lf 999887088878010510) (lf 47834057990151) (lf 64329148424243) (lf 639011)) (node (lf 7046766631) (lf 50033618231379) (lf 139104597278908) (lf 14362132566)))) (node (node (node (node (lf 2617368583) (lf 16643981414) (lf 2617368583) (lf 2617368583)) (lf 11745452171) (lf 7852433491) (lf 3195157)) (node (lf 3422724115) (lf 16443220149) (lf 999920078253801626) (lf 3359067)) (node (lf 120407060603027) (lf 106115557187757) (lf 893029) (lf 14362001432)) (node (lf 53328528744465) (lf 14564270217) (lf 112434528969722038816768052) (lf 12214452278))) (node (node (lf 1006739467) (lf 15906349229) (lf 1761367) (lf 3227941)) (node (lf 1220629) (lf 1515577) (lf 123709890978005) (lf 3211625)) (node (lf 1286173) (lf 9298023808193998979228) (lf 15638012073) (lf 123155772080156)) (node (lf 352291) (lf 14832738507) (lf 16712130803) (lf 136351925076026))) (node (node (lf 112709673787531) (lf 32439284441139) (lf 48934106603545) (lf 3506487)) (node (lf 47830836371475) (lf 136901614297257) (lf 8265136760400524181660) (lf 3506553)) (node (lf 1288047087694594070) (lf 11953940565911115726914) (lf 16980484269) (lf 10604027934)) (node (lf 1876149) (lf 53331750412305) (lf 1121531563521933528) (lf 14630469710))) (node (node (lf 96217938911371) (lf 8929043885775664726162) (lf 136904298930377) (lf 3227973)) (node (lf 84628054252200188107210760) (lf 103366643826858) (lf 123710025212121) (lf 102264245534736)) (node (lf 18144022470673) (lf 13423403142) (lf 1666395090623021106) (lf 14630469667)) (node (lf 7046897705) (lf 102158438002440724053245970) (lf 2015454) (lf 123159932829786))))) (node (node (node (node (node (lf 1138823) (lf 136354072559706) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 120410819158163) (lf 3285391)) (node (lf 1187857) (lf 7852204085) (lf 1558296054712647754) (lf 3162443)) (node (lf 50031738724379) (lf 35738222026805) (lf 123709890961617) (lf 9664512016)) (node (lf 53328528793625) (lf 7047094345) (lf 135805995344083) (lf 16241279011))) (node (node (lf 11208302727) (lf 4094009387) (lf 14564368595) (lf 3522841)) (node (lf 3422773267) (lf 1396146674501828630) (lf 53332555817037) (lf 3244381)) (node (lf 102815008776331) (lf 139100906021037) (lf 2007269) (lf 16643981336)) (node (lf 123705863954589) (lf 14698504331) (lf 139104664576213) (lf 12214648886))) (node (node (lf 5033385995) (lf 3288719375) (lf 122610110882003) (lf 3244331)) (node (lf 117110136348821) (lf 66524279136281) (lf 121510733455517) (lf 3359091)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 15839543498) (lf 138548935098396)) (node (lf 1466531) (lf 15906611405) (lf 16577650871) (lf 123158187999296))) (node (node (lf 17043571204107) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3506491)) (node (lf 118209782145171) (lf 1116998273120764072) (lf 15101321431) (lf 3391869)) (node (lf 122606352326807) (lf 1876173) (lf 647215) (lf 138549069316126)) (node (lf 96218610196615) (lf 14027432081) (lf 1711436585663037532) (lf 16241279054)))) (node (node (node (node (lf 1335435) (lf 136354475212896) (lf 1335435) (lf 1335435)) (lf 10994466657705893576714) (lf 133605092909203) (lf 3449251)) (node (lf 720655664502898824) (lf 12416622771) (lf 121510733373595) (lf 3342675)) (node (lf 50031738740763) (lf 33539064504349) (lf 1013431976714698912) (lf 10603446296)) (node (lf 18143888220177) (lf 14027399367) (lf 1108019665060905138) (lf 105564793733166))) (node (node (lf 11208417415) (lf 7315267629) (lf 14832836821) (lf 3490077)) (node (lf 10403111059) (lf 101717107957911) (lf 68725987057749) (lf 3440993)) (node (lf 120409073868939) (lf 106115557073053) (lf 7047274535) (lf 95667980976156)) (node (lf 106113677893777) (lf 7315497035) (lf 139104933028021) (lf 117660227125306))) (node (node (lf 13624254603) (lf 11745411214) (lf 9076798002144061571270) (lf 3277107)) (node (lf 30238247673875) (lf 66524816023593) (lf 123709890928797) (lf 3539315)) (node (lf 8117288054694580748428) (lf 12953551008) (lf 15168258218) (lf 102265185058846)) (node (lf 1384611) (lf 5302214727) (lf 1693419988130267224) (lf 136352327729216))) (node (node (lf 43433863667727) (lf 133603213615283) (lf 103972048106303450790821912) (lf 3408193)) (node (lf 118209782145159) (lf 1414163272303001642) (lf 14967038111) (lf 3539325)) (node (lf 8191075032088930599054) (lf 43435608825863) (lf 1933520) (lf 12482723875)) (node (lf 819747502366670982) (lf 15101206673) (lf 139104127525053) (lf 123159664394326)))) (node (node (node (node (lf 2617319431) (lf 16241279077) (lf 2617319431) (lf 2617319431)) (lf 12550774955) (lf 1089990970819895442) (lf 3260681)) (node (lf 1204243) (lf 12416622741) (lf 120410684874907) (lf 3490135)) (node (lf 102815008792731) (lf 68723839311901) (lf 133056209641634) (lf 12482723864)) (node (lf 53328528777233) (lf 15638077641) (lf 66528306159701) (lf 15369355310))) (node (node (lf 110512261177481) (lf 11611234445) (lf 14832803989) (lf 3490079)) (node (lf 14161240211) (lf 1107986675685277846) (lf 68725987057693) (lf 3195235)) (node (lf 8043618172539944263818) (lf 7084401006900703232156) (lf 13282128667113555558440) (lf 10469621788)) (node (lf 864779649745649808) (lf 7315628109) (lf 9150688575524852891828) (lf 15369453626))) (node (node (lf 11476885643) (lf 35737416572945) (lf 9076798001593970114710) (lf 3359031)) (node (lf 30238247673863) (lf 136901614297269) (lf 139103053717661) (lf 3375481)) (node (lf 8117414157133615890572) (lf 680003) (lf 1941709) (lf 117658348077086)) (node (lf 1876137) (lf 1712209) (lf 136905641238745) (lf 835651))) (node (node (lf 87420906365063) (lf 133603213598867) (lf 136904298930391) (lf 3547567)) (node (lf 963870386419851398) (lf 103916399648939) (lf 1585320401323098144) (lf 86871082516496)) (node (lf 999886538786652302) (lf 56630687883271) (lf 1666395641519816786) (lf 1335374)) (node (lf 3825606697) (lf 63228026200147) (lf 139104060407996) (lf 133055269191766)))) (node (node (node (node (lf 4764852231) (lf 16912449638) (lf 4764852231) (lf 4764852231)) (lf 12550758539) (lf 6241853525) (lf 3277077)) (node (lf 5570207763) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3391835)) (node (lf 102814874558603) (lf 106115557187741) (lf 958565) (lf 14630469656)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 112434676543674628493180980) (lf 117659958689846))) (node (node (lf 1812062219) (lf 1062952877763674252) (lf 1540279456911474758) (lf 3260709)) (node (lf 15944596496403) (lf 35737953558581) (lf 123709890977997) (lf 3309929)) (node (lf 51129237069845) (lf 1581121) (lf 136904835670185) (lf 15369207836)) (node (lf 417827) (lf 15906480331) (lf 16712130775) (lf 138550948364346))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 53332287348809) (lf 3522871)) (node (lf 47830836371463) (lf 136902151184565) (lf 9298167940976811344028) (lf 3539321)) (node (lf 1288047087694594062) (lf 1679561) (lf 16980484301) (lf 15369224222)) (node (lf 1026919682631073954) (lf 53331750395921) (lf 1121531563521933496) (lf 15033172046))) (node (node (lf 96217938911367) (lf 8929061900174174208146) (lf 1008925627905638600) (lf 3260741)) (node (lf 1269787) (lf 103366643826842) (lf 123710025212113) (lf 105562780467216)) (node (lf 35736342749213) (lf 14362927238) (lf 135806129692899) (lf 14631067738)) (node (lf 7046766601) (lf 102158438020455122562727954) (lf 3162371) (lf 14630559834))))) (node (node (node (node (node (lf 1204359) (lf 138553095848026) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 133604958691475) (lf 3293443)) (node (lf 44533509398537) (lf 4094074901) (lf 1558296054712647706) (lf 3342667)) (node (lf 32437673615379) (lf 35738222026797) (lf 123709622460577) (lf 136349106503696)) (node (lf 35736342749201) (lf 5436416009) (lf 135805995344051) (lf 16241680498))) (node (node (lf 10134610055) (lf 7315234859) (lf 14832804051) (lf 3244315)) (node (lf 5570256915) (lf 1396146674501730326) (lf 68725987057755) (lf 3318163)) (node (lf 120407194820747) (lf 139100906021021) (lf 7047274595) (lf 16912449560)) (node (lf 106113677910161) (lf 119860459298954) (lf 139104664576181) (lf 136351656640566))) (node (node (lf 5033517067) (lf 3154468879) (lf 119311441748119) (lf 3326251)) (node (lf 116560313360530) (lf 35737953542169) (lf 139103053766861) (lf 3391859)) (node (lf 103914386186381) (lf 106115557171361) (lf 15839543466) (lf 10940039198)) (node (lf 1859747) (lf 5436465227) (lf 1117028513516011702) (lf 15369502784))) (node (node (lf 25840603766799) (lf 102816619602099) (lf 53332287332377) (lf 3522875)) (node (lf 100615985488007) (lf 1531963) (lf 15101321375) (lf 3416479)) (node (lf 122606352326799) (lf 1876181) (lf 15906709713) (lf 11678277678)) (node (lf 100616656707719) (lf 15101206729) (lf 1711436585663037500) (lf 16643981390)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 133605361344659) (lf 3514795)) (node (lf 936836693155233932) (lf 12685058227) (lf 122610245066955) (lf 3359063)) (node (lf 85232590957988797898440714) (lf 68723570860061) (lf 1013431976446263456) (lf 1335320)) (node (lf 35736342732825) (lf 14564270279) (lf 1108019114164240562) (lf 11677581358))) (node (node (lf 13355901063) (lf 7315365933) (lf 16443449557) (lf 3359007)) (node (lf 12013723795) (lf 100617327796375) (lf 53332555767837) (lf 3490145)) (node (lf 6862900449933387776138) (lf 139101174472877) (lf 6913024071) (lf 100066027552796)) (node (lf 123705863938193) (lf 6241787981) (lf 136905641074869) (lf 119859250413626))) (node (node (lf 10403045515) (lf 96218677297294) (lf 9076798002144061571222) (lf 3309875)) (node (lf 47830433718291) (lf 66524816023577) (lf 139103322218701) (lf 3309941)) (node (lf 8117414157133615939732) (lf 12953518240) (lf 1941613) (lf 105563719991326)) (node (lf 1482915) (lf 5302214671) (lf 1693419988130267192) (lf 138551351017536))) (node (node (lf 81605370723237347941498886) (lf 102816619585683) (lf 123709622509781) (lf 3440961)) (node (lf 963857191810515078) (lf 1414163272303001626) (lf 1008928926708973726) (lf 3383707)) (node (lf 999887088878043286) (lf 56630687899719) (lf 1900752) (lf 12483584058)) (node (lf 1384489) (lf 1008921229187940496) (lf 139104597410012) (lf 14362124374)))) (node (node (node (node (lf 4764803079) (lf 16644874360) (lf 4764803079) (lf 4764803079)) (lf 102816082649227) (lf 1089990970954113170) (lf 3244303)) (node (lf 1543675923) (lf 16443187381) (lf 999920078253867210) (lf 3539287)) (node (lf 120407194837147) (lf 68723570745373) (lf 827491) (lf 12885426200)) (node (lf 53330676293661) (lf 14027399305) (lf 68727597867093) (lf 11677777966))) (node (node (lf 109962438189190) (lf 15906218155) (lf 16443416725) (lf 3522847)) (node (lf 14161436819) (lf 1107986675685179542) (lf 105180088500219139439820828) (lf 3309923)) (node (lf 8043618171440365453450) (lf 9298023808194401697964) (lf 16712016073) (lf 117658213859356)) (node (lf 1008911880453079196) (lf 7315496973) (lf 9298262528114529304756) (lf 12483084346))) (node (node (lf 13624369291) (lf 11215841098488869093392) (lf 1777753) (lf 3408183)) (node (lf 47830433718279) (lf 106115288719529) (lf 139103053652125) (lf 3424633)) (node (lf 1302559) (lf 811075) (lf 1941677) (lf 119857371365406)) (node (lf 1482925) (lf 53331750412365) (lf 136905641238713) (lf 16241279043))) (node (node (lf 96216999387271) (lf 6863008549520194945170) (lf 136903762043081) (lf 3178821)) (node (lf 48932092911641) (lf 103916399583387) (lf 1585320401323032608) (lf 10939924496)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 1666395641519816754) (lf 14362001443)) (node (lf 3288670217) (lf 63228026216531) (lf 1139544861982818492) (lf 136353804124246)))) (node (node (node (node (lf 2617434119) (lf 138555109113976) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 7852466261) (lf 3375385)) (node (lf 1812127763) (lf 1499191) (lf 999919527894007962) (lf 3440987)) (node (lf 120409073885339) (lf 139101174472891) (lf 1876195) (lf 15033171992)) (node (lf 53330676293649) (lf 1663051) (lf 139104933028083) (lf 119858981978166))) (node (node (lf 2885804043) (lf 1433647) (lf 1540279456911474710) (lf 3309861)) (node (lf 29139004497941) (lf 31339772813337) (lf 139103322218715) (lf 3244397)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 1117020815994978472) (lf 10469818396)) (node (lf 811043) (lf 14832771277) (lf 16712130743) (lf 12885540928))) (node (node (lf 918828891648401546) (lf 63225610002451) (lf 66526963769431) (lf 3359035)) (node (lf 47832447049751) (lf 136902151184553) (lf 9298167940976811278492) (lf 3187075)) (node (lf 1288047087694561294) (lf 1745097) (lf 16980484269) (lf 10604036126)) (node (lf 1368103) (lf 53331750363153) (lf 1121531563521802424) (lf 827470))) (node (node (lf 711647915559436422) (lf 1482805) (lf 1117012018962530504) (lf 3293509)) (node (lf 32437673631771) (lf 103366643761306) (lf 123710025179345) (lf 9664315408)) (node (lf 53328528793629) (lf 1646665) (lf 135806129692883) (lf 15033720928)) (node (lf 12416524455) (lf 120410953392339) (lf 3187075) (lf 15369715802))))) (node (node (node (node (node (lf 1335431) (lf 15369764960) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 133605361377491) (lf 3326211)) (node (lf 114908697059469) (lf 7852171285) (lf 1558296054712582170) (lf 3359055)) (node (lf 32437673615371) (lf 35738222026781) (lf 1013431976714764496) (lf 138548129792016)) (node (lf 53328528793617) (lf 7047159881) (lf 1108019665061036242) (lf 16644333688))) (node (node (lf 11208351879) (lf 4094042157) (lf 16443416787) (lf 3375389)) (node (lf 5570453523) (lf 1396146124410372118) (lf 53332555816989) (lf 3375457)) (node (lf 120409073901723) (lf 106115557138589) (lf 57731273482279) (lf 86871887822876)) (node (lf 123705863954577) (lf 5436448843) (lf 134706483601589) (lf 105565599039546))) (node (node (lf 9597722763) (lf 11745444006) (lf 122610110881943) (lf 3309873)) (node (lf 1237015) (lf 66524816023605) (lf 139103053766813) (lf 3424627)) (node (lf 121508719763613) (lf 12953551032) (lf 129757540335786) (lf 95668115193886)) (node (lf 434221) (lf 5436465223) (lf 2039929) (lf 12885737536))) (node (node (lf 43432789811215) (lf 100617462112403) (lf 66526963769417) (lf 3350935)) (node (lf 118208171532423) (lf 33539064487979) (lf 14967070935) (lf 3441021)) (node (lf 122606218076303) (lf 125358554317000) (lf 15839592656) (lf 12214255651)) (node (lf 100617059360903) (lf 123709085524113) (lf 1711436585662906428) (lf 16912449614)))) (node (node (node (node (lf 89070240874630) (lf 835685) (lf 89070240874630) (lf 89070240874630)) (lf 11745468587) (lf 981902380739747986) (lf 3547567)) (node (lf 936836693155233928) (lf 16443154611) (lf 122610245066907) (lf 3408215)) (node (lf 87421711769747) (lf 68723839311925) (lf 1013430876934635680) (lf 11677319192)) (node (lf 53328528777241) (lf 15638012103) (lf 2007157) (lf 119858445107246))) (node (node (lf 7305658333200028598407) (lf 7315234829) (lf 14564368533) (lf 3408159)) (node (lf 14161207443) (lf 828762948696850582) (lf 68725987057741) (lf 3514795)) (node (lf 8043492070650799079562) (lf 139101174472861) (lf 6912794663) (lf 102265050841116)) (node (lf 123708011454621) (lf 7315529805) (lf 139104664330421) (lf 123157785346106))) (node (node (lf 11476787339) (lf 35737416622097) (lf 9076770979996205891734) (lf 3326259)) (node (lf 30238650343447) (lf 66524279021593) (lf 123709890863261) (lf 3342709)) (node (lf 8117414157133615939724) (lf 581699) (lf 1639370194458083372) (lf 10603749406)) (node (lf 1417385) (lf 5302181903) (lf 1693419988130136120) (lf 639043))) (node (node (lf 87420906365067) (lf 133603213631667) (lf 136903762043093) (lf 3506497)) (node (lf 963870386419851410) (lf 1414163272302936090) (lf 1843297) (lf 9663873040)) (node (lf 999887088878043278) (lf 56630687948871) (lf 1990771) (lf 12886237248)) (node (lf 3825541159) (lf 1728595) (lf 139104597409980) (lf 15369683030)))) (node (node (node (node (lf 1543626759) (lf 16241279078) (lf 1543626759) (lf 1543626759)) (lf 12550791339) (lf 6241820755) (lf 3178773)) (node (lf 1812111379) (lf 12685058197) (lf 999920078253867162) (lf 3211609)) (node (lf 102814874558611) (lf 106115557187765) (lf 860261) (lf 639000)) (node (lf 35736342700049) (lf 15638143177) (lf 68727597867061) (lf 102266795671606))) (node (node (lf 1138699) (lf 12684992653) (lf 9003002018649834406036) (lf 3178789)) (node (lf 7748434236364146507923) (lf 1107986125593821334) (lf 105181121531399715324264476) (lf 3178857)) (node (lf 8043618172539877081226) (lf 9298010295745849426076) (lf 16712016041) (lf 119857237147676)) (node (lf 319523) (lf 14027432139) (lf 9298276040562678857908) (lf 133053390143546))) (node (node (lf 13624500363) (lf 1466419) (lf 53332287348821) (lf 3424567)) (node (lf 47832447000599) (lf 136902151184567) (lf 9298167940976811344076) (lf 3449251)) (node (lf 10551681742394114621454) (lf 630857) (lf 16980484301) (lf 123155906297886)) (node (lf 1876141) (lf 53331750412361) (lf 136905641107641) (lf 14362001486))) (node (node (lf 96217938927759) (lf 8929061901273753084066) (lf 136904298930389) (lf 3195205)) (node (lf 84628054252200188107210772) (lf 846779546229620890) (lf 1585320401054597152) (lf 100065222246416)) (node (lf 18144022470681) (lf 14362935495) (lf 1666395641519685682) (lf 14362632278)) (node (lf 7046832169) (lf 63227757748243) (lf 2023647) (lf 138552827412566)))) (node (node (node (lf 4764917767) (lf 1417261) (lf 6241820693) (lf 3424537)) (node (lf 3422740499) (lf 31339772796951) (lf 1810525) (lf 3490139)) (node (lf 102815008776339) (lf 139100906021045) (lf 1908965) (lf 1875992)) (node (lf 88521357631633) (lf 12175202411205714526218) (lf 136905641320661) (lf 123157516910646))) (node (node (lf 5033287691) (lf 3288719403) (lf 1540279456911376406) (lf 3326245)) (node (lf 46731190542357) (lf 35737953558553) (lf 123709890977949) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 15906660523) (lf 133051376877596)) (node (lf 1368227) (lf 15906513101) (lf 16577880279) (lf 117660629778496))) (node (node (lf 918828892453707914) (lf 92484965266054652776169490) (lf 53332287348761) (lf 3391803)) (node (lf 100615985488019) (lf 864792845495992488) (lf 9298167940976408625308) (lf 3219847)) (node (lf 1288046537603203086) (lf 1876169) (lf 843855) (lf 133051511095326)) (node (lf 88859811084653856798556166) (lf 15101206733) (lf 1121531562716496056) (lf 1876046))) (node (node (lf 783713206245908618) (lf 7852171315) (lf 1117015867454554312) (lf 3342661)) (node (lf 50029859676187) (lf 102816283967642) (lf 123710025179297) (lf 119856431841296)) (node (lf 18144022437905) (lf 5436416071) (lf 134706483716307) (lf 835619)) (node (lf 11342766217) (lf 133605092925651) (lf 3227907) (lf 14630568026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18b240fc39106cd 0x2086334862d8dda 0x11a4390482382b2 0x209e0858158904b) (w 0x2022338c60f0ce1 0x19ba412c819104a 0x20a631983430c1a 0x1b52415c0fb05f5)) (q (w 0x20be336882d8dae 0x1b54418c6d70d55 0x20ce2e784f70dab 0x1a9a41ac18909ed) (w 0x20e60ae88378c5a 0x173a41dc6ed0da5 0x1bb4353483d859a 0x1976376865c907f))) (q (q (w 0x1c6241dc83b0ca5 0xae4159484188d2 0x21161db881e9087 0x93231ac60f0c69) (w 0x118c38e4847842e 0x212e06e88269093 0xae4426c0c70565 0x2146085815a909f)) (q (w 0x61438048538312 0x9cc00748558312 0x69c0b848578386 0x192636e864890b3) (w 0x216e0e482610c6e 0xa8242ec0e902e5 0x1442a4485f8582 0x83c2aa88618492)))) (q (q (q (w 0x20ae180882a90c7 0x21960c180cf02b9 0x17ba433c28b04e9 0x19a2434c231046a) (w 0xcfc175886b8cba 0x572436c1890612 0x15442b3486f8c62 0x142c211884490e3)) (q (w 0x138424c84970a12 0x1a8c3688678908b 0x162a25ac4b506b2 0x15442a148738b3a) (w 0xd04410815c90eb 0x1b8c37286a890ef 0x21ee29a85d890f3 0x1b8243ec777001d))) (q (q (w 0x1abc35646118c22 0x13d4440c66f10ff 0x22161f2850c9107 0x13d2305c60b0cad) (w 0x1b943354887906e 0x1bb434c48898dc6 0x198a445c6a70d33 0x1b9432f488d8c1a)) (q (w 0x1a7a447c62f0cbf 0x1dec007488d911a 0x224634c86e08ef7 0x3a3c4c789001d) (w 0x1df4007476f8ede 0x1db63b6800e8efb 0x18fc1ac86090cfd 0x133426483669127))))) (q (q (q (q (w 0x101c2df844a912b 0x22664408340912f 0x4c609980090261 0x173a099c6ed0ca5) (w 0x4cc334489b905e 0x227e2e182b2913b 0x1962450c25705d9 0x148c2f648a38c1a)) (q (w 0x1b5c34848a58a42 0x10fc454c631114f 0x1a36376868c9157 0x182c31848ad8da6) (w 0x1da63b4800e915f 0x1a9a458c4c506cd 0x1b9437148b38d1a 0x18ce30686328dc7))) (q (q (w 0x183630686ad09e9 0x192a0abc8ab02ad 0x180e31d82630c06 0x18ee3f7877703b5) (w 0x17ba3bbc67506b1 0x18fa3f7c5210a46 0x17e2304c1c90c12 0x16742ee463f8b82)) (q (w 0x22de27185f8916b 0x162245cc319068d 0x102422648bb8a46 0x6fc0e182b6917b) (w 0x230610b8246917f 0x1522461c07902e5 0x4840b648c5842e 0x1a1e3768686918f)))) (q (q (q (w 0x1a3c464c6e50d35 0x186636f86189197 0x23362dc859d0bb1 0x195e32b86d710dd) (w 0x1d42437c8ab02b9 0x1d0a467c75d0abe 0x1cf2468c309060e 0x1ef2469c7b5060e)) (q (w 0x235e3c588d58ac6 0x3a414c82902b9 0x22fc00747658eca 0x157c3e348bf8b86) (w 0x1fc246dc7bd11b3 0x3a46ec7d70abe 0x148c2c347738ee6 0x6fc0f448df8a3a))) (q (q (w 0x15a41c9853c83d3 0x784125453d8ad6 0x1d7407e873c91c3 0x99417c48e38f6a) (w 0x148c2ed48e5862e 0xe5c2b648e78a3e 0x12a43fc48e98722 0x1522475c739101a)) (q (w 0xb82476c2310472 0xd0a477c1cf03aa 0x1b5c36348f1849e 0x1bb637686c28d8f) (w 0x179c479c889067d 0x23de372865491eb 0xcda308c6110d85 0x16fc40b46c38522)))))) (q (q (q (q (q (w 0xa4417d48f98fe2 0x4cc37048fb8516 0x23fe36e85fa91fb 0x24060e480010c6e) (w 0x173a2c9c5930b9d 0x1b94362490388d2 0x241637686d28d8b 0x2483c257055d)) (q (w 0x15da2fdc5fd0bf6 0x20ec2e845fd8b22 0x21ac1774909854a 0x74419b83469217) (w 0x183c332490d839e 0x19962c885e68c1f 0x243e3eb85bb0fc9 0x144a481c2c31205))) (q (q (w 0x1b82488c1c50a3a 0x1542a549138cba 0xe4c1f6491580a6 0x152a48bc5690ad6) (w 0x174248cc04f00a2 0x15442a2491b8daa 0x247e10b8248923b 0x17b2490c2c30e2d)) (q (w 0x13c0b749238aa2 0x16e4289492580a6 0x24a62e08512924f 0xa8a458c4c11161) (w 0x125a495c33f113a 0xa642f6492d8252 0x8c4124492f8be6 0x24ce12d82ec9263)))) (q (q (q (w 0xd1a49ac4270821 0x10c42f9493785aa 0x1a2636e86889273 0x1b74341493b8cea) (w 0x24f60d4816c8d07 0xde249fc5910fcd 0x114c2268941871a 0x251625d83669287)) (q (w 0xd9a4a3c30d0e61 0x11c41b349498856 0x68c285494b88da 0x253e23c8366929b) (w 0xd9a47bc8f70d35 0xa542da4951884a 0x25124a9c5d90bbe 0x118c2e749458972))) (q (q (w 0x7a24abc59112ab 0x256e159895983fa 0x1c34007495d856e 0xd34148834a8e1b) (w 0x447f867492bf 0x72c007467586b2 0x23fe1f283668397 0xbfa4b0c06f02dd)) (q (w 0x224c0e4496384de 0x142c1c885089127 0x259e21685ec92cb 0x25a63f481030e69) (w 0xce0e9803306cd 0x137244cc89909e5 0xada26dc4db06c2 0x161a26ec26f0b82))))) (q (q (q (q (w 0x16e445a496b8862 0x176410285dc916b 0x180e30181c892db 0x10841da822f1125) (w 0x179c2f482c70596 0x1b8419f813d027e 0x13ca449c6690c4e 0xee424b496f906e)) (q (w 0x3440ac4971893a 0x25d6137858c92e7 0x18ba4bbc2670565 0x223c0ad49798dca) (w 0x25ee184818505da 0x25f60d883e10a15 0xa8a289c5bf0a25 0xfd412d848511ee))) (q (q (w 0xc4c07f889291ef 0x223c177489382f6 0x260607e897312ff 0xcfa32bc6570545) (w 0x226c19f49838626 0x10fc45984f69137 0x1a6e4bc869a930b 0xb342e885310ad9)) (q (w 0x253e23b894e92f3 0xbe247fc3df11fd 0x13da4c3c28f0532 0x262e0ad8989906e) (w 0x5624c6c06707b2 0x117c455498f81fa 0x1c224c8c97301a2 0x121a4c9c6ef02f2)))) (q (q (q (w 0x222c2794995894a 0x199c3424997890a 0x2666000839f0c0e 0x16222abc5570a85) (w 0x4540b7499b84de 0x228e4518692933b 0x22be0ac88af0545 0x13ca3cac55f0f29)) (q (w 0x1e32348c6911062 0x26240ac48318f2a 0x37445581589313 0x267e10d89629157) (w 0xd624d0c379089d 0x16fc2fc467f8cfe 0x194e41f86529347 0xcfc41fc8890bd1))) (q (q (w 0x13d2444c3090336 0x15942ec49a587a6 0x26a643c85e2934f 0x1a4a4d5c5370bb5) (w 0xde422546938d5e 0x1ac43388982935b 0x196e339865a935f 0xb6225802d0899)) (q (w 0xd324d8c30d05d9 0x26d62b689b3840a 0x1ab435786e90bd1 0x26de32d82a68d5b) (w 0x56a4d6c02d1359 0x141a4dcc4f5106e 0xac0f449bb88e6 0xd9a4dec2b10566))))))) (q (q (q (q (q (q (w 0x3740ac49bf8aa6 0x19f435286cc9383 0x10f24e1c3590b36 0x271e35589c5914e) (w 0x177a4e4c0af0565 0x9a42c449cb83fa 0x19e41ac49cd8b42 0x273e2ce85ec8cf3)) (q (w 0x27462d082690b15 0x13c24e9c10b090d 0x19f41ac48b39166 0x275636a85ca8cfb) (w 0xd624ebc4731359 0x1abc34f493b9276 0x4ae095849c8d3f 0x17b24ecc0dd0545))) (q (q (w 0x26bc27949db8982 0x150c02b83a4935f 0x20bc19f49dd8a8a 0x17b24efc5d1105f) (w 0xd1a4f0c5a30992 0xc6c17d49e38602 0x279e298856893cb 0x56a4f4c2cd1135)) (q (w 0xac15849eb80ce 0x1541d249ed8566 0x27c616b85dc93df 0x16ca13dc1c304f5) (w 0x148c2da45b38a46 0x9e60e182788b6b 0x7aa10ec1c10439 0x148c2d841eb837e)))) (q (q (q (w 0x9de0e182768b63 0x16da13ac1c304e9 0x70c43345b78a46 0x249e0e2892690cf) (w 0x25d2494c1c51251 0x71428949758b82 0x26ee27189ba8a27 0x14ca105c1b90415)) (q (w 0x146c2cd45338a2e 0xe7e1a8839e8b37 0x98a2ccc51b0b31 0x6ec13042638376) (w 0x97e0dd825e84c3 0xfea2a7c5190a9d 0xd4c1fc43fb86a6 0x6de0db81de87f3))) (q (q (w 0x14420efc34f06e9 0x6ec42d434f837a 0x14461a8899886eb 0x2302c6050001) (w 0x17fc00046078c0e 0x630080008bff 0x722300c6370391 0x18f40e446378c72)) (q (w 0xa2632882888393 0xd6231cc67706b1 0x1b9431443598cf6 0xa2637282888c53) (w 0x188230fc6d70c3d 0x1abc31546218d5e 0x188e33986228c57 0x1aca31ec6dd0c81))))) (q (q (q (q (w 0x1b7c31c46418dbe 0x17fe36885fe8c73 0x19e231bc6d10c6d 0x1b0430946518da2) (w 0x636080008c27 0x18121acc6c106b1 0x1a9433e46058d4a 0x191633386448ce7)) (q (w 0x181a327c6670c9d 0x6fc00746078cce 0x7360e6800e837f 0x3a0e2c1c5001d) (w 0x70c00741c18382 0x199e3a2800e8387 0x3a33bc781001d 0x1ca400746798f0a))) (q (q (w 0x19f63c3800e8cf7 0x76a007c6f5001d 0x2c0ed4007800e 0x3600681da8017) (w 0x76e28a8355069d 0x26321a7c1771301 0x60c4c846a5830e 0x1ace08189b08d5f)) (q (w 0x70a360c2ab10cd 0xcfa368c00b000e 0xf0c2b546d7860e 0x1b7e4ac82b68dbb) (w 0x10f2326c6050c99 0x1742372c5cf115a 0x1ca631886f5905a 0x15aa3a2c0ff1381)))) (q (q (q (w 0x10944b547818ab6 0x1624213858c8f0b 0x17a444884868f0f 0x216e18684a90206) (w 0x256607280df0389 0x103a4b5c32b0695 0x2d42074981815e 0x2a414b80c4931b)) (q (w 0x2a60b6814b029e 0x133c1f081ad0a15 0x3400387649323 0xfbc2c547658016) (w 0x5724d8c2571333 0x1409a49f38c6a 0x17a448982ee93eb 0x18c423189c493ef))) (q (q (w 0x27e618e85f2938b 0x12124f1c2b913c5 0x232c21e48919122 0xfd423180d1090a) (w 0x1b9606b86e493f7 0xc3408188910bcd 0x1acc2b884849123 0x3444e249fd8bce)) (q (w 0x27fe06b843c938b 0x2132500c027037d 0xb0c372484d84ae 0x280e2a889dc8dcb) (w 0x1afa502c0d10879 0x5c235fc54f0ce6 0x19c0ab407380e6 0x20b44bc415786de)))))) (q (q (q (q (q (w 0x12a44484a078c62 0x282618c834a9123 0x15a2505c5a90bd9 0x163c2ee4a0d8aaa) (w 0x27f2507c5e70572 0x16ca4fec4a90206 0x28462f989230532 0x95c17d4a138ab6)) (q (w 0x285e0148452942b 0xfe23b2c7930ec9 0xf1c27843f99276 0x286627585f89277) (w 0x15aa50dc1f90a65 0x13541b34a1d87a6 0x10ac4b34a1f89a6 0x28860cd833e92cf))) (q (q (w 0x114422580af0825 0x153e35e854e9447 0x159a35ec32f0695 0x15a21c7c38f0716) (w 0x166a512c56b0726 0x161a2cdc5d10506 0x289e2df85a307fe 0x16222cdc59b0b95)) (q (w 0x2841fd45a58b4a 0x173a050c43b087e 0xd2a50dc5cb1436 0x63c3874a298356) (w 0x154c1d085429457 0x28be27385f8945b 0x22c2518c1ab0699 0x21e42794a33944a)))) (q (q (q (w 0x13ca51bc5e7146b 0x1caa51cc33f1102 0xc7417e4a2b9456 0x271e4e384f29477) (w 0x9e251ec57b0a89 0x28fe17f82fd051a 0x21c21c7c38f0895 0xe3c225c391072e)) (q (w 0x15fc2f7438f8aa2 0x86c08d82fc9483 0x290652089dc9487 0x224a522c8ff0a15) (w 0x11b428448938952 0x2772523c4e3148a 0x29261ad85511222 0x292e2e0826f0561))) (q (q (w 0x293631b86430415 0x13d2527c2d7068d 0x156c2f64a518d5a 0xad4145827a8ab7) (w 0x11542ee4a53856e 0xfdc06c844094ab 0x11d4237836687ef 0x10ac1de881e94af)) (q (w 0xd7429a8952903f 0x296e4a889ac94b3 0x29762ac88ed0be5 0x125a52fc309067d) (w 0xc241a04a618232 0x155e1d0855694c7 0xbe417e80b104f1 0x60c068898494cb))))) (q (q (q (q (w 0xd741c9895294cf 0x29a616985dc92a7 0x16d22d6c5f70b5a 0x14dc2b44a6b8532) (w 0x21c2537c55114db 0x154c2b44a7191fe 0x29d6184889894e7 0x29a253bc5510ad1)) (q (w 0xbe2534c5b90b42 0x29ee1378a798426 0x56253ec8b1139d 0xd8423d4a7f819e) (w 0x9bc17d4a8186b6 0x2a1622185f89507 0x2a1e2d0826b0b15 0x1622544c55d0bdd))) (q (q (w 0x26f24c6c587131a 0x14d42b64a8b84de 0xc344fe4a8d91fe 0x1a041ab81de93fb) (w 0x10c04e86070a22 0x10ec2418485003e 0x109c1b3401f887a 0x1ddc341839e83bf)) (q (w 0x1a0622f89fe86af 0x1a0e4588a0b06cd 0x7a4ffca1306cd 0x1b54279401f87ea) (w 0x282e1ae84d88dab 0xd9a547c0dd02b9 0x2a462a8844b12ce 0xbfa549c05502dd)))) (q (q (q (w 0xee44a84a9584e6 0x1a3434c801e92a3 0x97a00fc4f30d4e 0x19cc366425f8c96) (w 0x2a5e22e84f68d9b 0x24ae184825b1255 0x104a530c40d14c1 0x275427b4a998846)) (q (w 0x2a6e34986c893ab 0x10f2509c3611425 0x43c0b54a9d87ea 0x2a7e1fa843a82d7) (w 0x5b2550c5911135 0x22341774aa381be 0x2a9e2dc85f8954b 0x17724ffc89513fd))) (q (q (w 0x16ac2f84aa98b56 0x142c23c88949557 0x33c32b44798a1a 0x23de06b88f6955b) (w 0x29aa557c2dd0bbd 0x29ae2ee83490862 0x16d2558c6ad09e5 0x17e2559c5db085a)) (q (w 0x12cc51b4ab58b7a 0x12cc0c98a36956f 0x2aee51a85e29573 0x177a55ec1030909) (w 0x2bc0df4abf8b7a 0x129453a4ac18056 0x26be25989ae94eb 0x2b0e18984b31131)))))))) (q (q (q (q (q (q (q (w 0x2b163d284630e21 0x17a2563c21705fd 0x20fc5314ac9861a 0x2b2e10d82fe907f) (w 0x28e623482cd1471 0x2b3608281070c0d 0x2b3e163830f067d 0xc3c19f82830bcd)) (q (w 0xc244858a628507 0x133c26583669217 0xc0c162833e95a3 0xbf414682fe858b) (w 0x344033883895a7 0x129c4cb483989ee 0x2b5e2a8856a95ab 0x2b663d1855f0f31))) (q (q (w 0x2b6e21684230b0d 0x92a56ec4a5003d 0x42c3524adf80ea 0x2b8e2af87a295c3) (w 0x922388c0d10e21 0x85c17e4ae58432 0x2ba6211840e95cf 0x2a7a575c28d0be1)) (q (w 0x1252459c4a51166 0x21ba576c4990166 0x5d41a5486f81a2 0x2606211898095df) (w 0x222e279888b0905 0x152c2a283bb0749 0x166e366859a95e3 0x7aa366c3270691)))) (q (q (q (w 0x6941a64af38402 0xbf405882f895eb 0x3c600480f08163 0x52c0a6823700b9) (w 0x2be607f815a95ef 0x15f62be84270b65 0x70a57dc8b1092d 0x14f257ec0ad004a)) (q (w 0x24142b94aff839e 0x2c061db83ec920b 0x1142581c28d0671 0x39c3be4a999532) (w 0x2c1e05681c2960b 0x250a463c0e1118d 0x85451f4b098812 0x7040df824c9617))) (q (q (w 0x2c360cd871a849b 0xd2a36fc6df113d 0x3840b64b0f8d86 0x1c64070870c9623) (w 0x2c56092816e9627 0x17c42f783c309b1 0x15de12d8576962f 0xa8258cc8e71029)) (q (w 0x145448042a184b6 0xa44a0435586aa 0x21f24a0c453089a 0x3c258dc0e501be) (w 0x109424c40f18006 0x20f258ec12b0822 0x394583483d88c6 0x1c6a58fc2b50562))))) (q (q (q (q (w 0x23a44df4b2188c6 0x2c8e146827a937f 0x4f2592c11102dd 0x266a05dc1010176) (w 0x12342fc41018b3a 0x15141dd854a9337 0x2c9e06e843c8777 0x1f0c3a681870df5)) (q (w 0x1d4407e87329653 0x12cc2794b2b8f52 0x14844748366965b 0x2634516848d0a86) (w 0x161c56d85f90886 0x15542a24b2f8b72 0x27be4f782fc9663 0x10042a282390a96))) (q (q (w 0x1b4410983bb06ce 0x1774433896d0516 0x176428f8589016a 0x2cce2dc8587165e) (w 0x266e2c3899b1319 0xd744cd840713dd 0x152c2a282391666 0x1b4443382130776)) (q (w 0x147c4b685dd0516 0x161c05a8b2f0bb2 0x5c2433c5b90b12 0x6fc123499b80f6) (w 0x27be00580070382 0x924123804d1401 0x27ba597c0b11403 0x2cbc17e49ef801a)))) (q (q (q (w 0x1c0058666965f 0x199e3ad800d0eb6 0x173a448c5911121 0xa4417c4b338daa) (w 0x2cde0fe8246966b 0x2bfa2d9c9390b65 0xa2c59a49398aba 0x16c62d985b0966b)) (q (w 0x16ce25284a70e85 0x2ce640184690e35 0x7aa59dc8ff0ad9 0x924123807b03fa) (w 0x2cfe0878b10967b 0x2c425a0c40b1285 0x3a588c4eb023e 0x2d0e03d807700f2))) (q (q (w 0x2d16073807b02e5 0x265a5a3c0e9117d 0x12cc4024b49894a 0x1f8a2d9c5b30e6e) (w 0x16444004b4b927e 0x5bc02782fc969b 0x2bf417d4b4f8246 0x16742f74afd82de)) (q (w 0x2d4e1b7879896a3 0x1ada348c6911539 0x2d3c57e46b78c7a 0x2d3e10b8af095fb) (w 0x26625aac2170a95 0x2cdc4f749998b1e 0x23aa5abc319062e 0xb741a648eb8b66)))))) (q (q (q (q (q (w 0x2d6e0f18ade96b3 0x2d761f083e706cd 0x2d7e012802b0495 0x17dc15a82b1160e) (w 0x225445884d896c3 0x2d8e2188a1f077a 0x1c2a5b2c20f1661 0xd841f64b6788d2)) (q (w 0x261c02982fa96d3 0xd1a5b5c28f0532 0x15444974b6d863a 0x17bc5b185f2925f) (w 0x2dbe2ae8a2496c7 0x2bfa5b8c5630ea1 0x22542f688ff0b52 0x16a63ad855d16de))) (q (q (w 0xfb458083bd14b9 0x23b22d4cb6f0b52 0x1a9c34c8487073a 0x654253810309ea) (w 0x14c45b389d494bb 0x17b42c787610ad2 0x29743aa86830982 0xf8c3ab8367032a)) (q (w 0x1c9c3a685a907d6 0xc8c198832d0e96 0x1d6c1e98b6f16c6 0xc7c2f745a98aba) (w 0x15b252ec5510b56 0x66c3854b678a6e 0x2dce47f850696df 0x297652e8a6f0ccd)))) (q (q (q (w 0x17ba5bac2d9157d 0x17841488b778aa2 0x22542f84b798b56 0xe0422f83f896f7) (w 0x13cc12d83b1017e 0x2ec09f813d09ea 0x18a443f82ed157a 0x19ac337865d0d32)) (q (w 0xc1c081833f0cd2 0x22c450f87550e4e 0x1d5c0cd8923093e 0x1d34385874916f6) (w 0xae414882db05a6 0x16ac3ac874f0eb6 0xc045bb40bb8a6a 0x1a8430782ed017f))) (q (q (w 0x1c9c1fa8103157a 0x127c4588a1f0eaa 0x96c491875f0eb6 0x16e43a487530ebe) (w 0x2ec2ee85bd0b76 0x199c2d58b790a6a 0x2ee52e874b14de 0xd9a1fcc5d31245)) (q (w 0x207c21585d38f02 0x2ec3ad853507f2 0xfa41b340bb94ee 0x1d3e27189d687f3) (w 0x104c511800506f1 0x1e0652b8ae88eb7 0x275e393818f0e15 0x15aa372c4630dc9))))) (q (q (q (q (w 0xb5c45c45a98b52 0x287c19885f49447 0x297616b82b08beb 0x21225bcc2d7157d) (w 0x117c405484988ba 0x1faa5bdc8490e46 0xb541a647eb9082 0x2dec3f587f49083)) (q (w 0x1c5c22f87d696f7 0x2dfe196834696fb 0x9ea027c04f048d 0x2e0615a82b1015a) (w 0x92a430c21910c1 0x10b44df404f809e 0x1c2a216c5df0bb6 0x2a6c2bc49bf81ae))) (q (q (w 0x92a54dc3f5153a 0x5dc53f4b838402 0x19163228684970b 0x2154379819d0ead) (w 0x211625f88448d0b 0xa6a42ac94b0a19 0x179c05c82570b1e 0x197c371813d05da)) (q (w 0x1e6a05cc30d0c52 0x1474493429b8e22 0x249e28e89288e23 0x2602289c51d0a25) (w 0x139c44b4445888a 0x1e562b18794912f 0x2172494c0e91635 0x1a14594485d89d6)))) (q (q (q (w 0x1fae42487ea8d0b 0x276a424c5bd13a1 0x13a44ce49818b46 0x231e27588c6933b) (w 0x1b42080c5c10201 0x16f44f846d1801a 0x24e60eb893893a3 0x2a2a4edc20f0491)) (q (w 0xd7c52c49f18b82 0x6f60de835494b3 0x299a1aac5bb0e9d 0xd441ab474f88be) (w 0xd5e2e186de86a3 0x17d236fc1951585 0xc04045f583ae 0x14079407f80fe))) (q (q (w 0x75c57f408181de 0x3ce0048b0a81df 0x1b251cc19b1471 0xd1a036c5ff0c2a) (w 0x16dc2c44615852a 0x9450b4a678f0e 0x2a2e0f38a52942f 0x4b600180050259)) (q (w 0x125a561c31311e9 0xc4fa4aff893e 0xb44194834693eb 0x1f9c1ec87069617) (w 0x1bc41ec87329637 0x2e1e16883469653 0xb444f74b8993de 0x37c4bb4b8b85aa))))))) (q (q (q (q (q (q (w 0x2e361db83a492ef 0xd8c5c7c52113b9 0x1d925c9c51d1723 0x15a25cac2d505a2) (w 0x206a5cbc51f0a42 0x11425ccc7e706de 0x78429e4b9b86f2 0xabc2e08b22973b)) (q (w 0x2c8e0028025056a 0x1cc25cfc10f1545 0x14c5004ba1831e 0x24f6272893c9747) (w 0x2c924bbc9770019 0x15c10e4ba580f2 0x1b3202bc5450a86 0x79c0df4ba78342))) (q (q (w 0xa642ed4b1f963e 0x216603b88589753 0x19925d5c1990e15 0x341264bad861a) (w 0x2c006867c975f 0x150a5d8c815000e 0x85c5974bb38916 0x1b5636a85d0976b)) (q (w 0x91a2d4c55d0b51 0x13403e4bb7841e 0xc6418b89ee9773 0x2ef605582fa9777) (w 0x1405581e9055d 0x27e62a889f883d3 0x2a225dfc3f50ae5 0x252a5e0c55d0b62)))) (q (q (q (w 0x12a44fd4bc3899e 0x14745c54bc581fe 0x2c00681c49717 0x1b425e3c51d000e) (w 0x340df4bc984ca 0x16d25e6c00b1797 0xc5c1a345b5884e 0x2f4616e8346979f)) (q (w 0xb23cdcac50f35 0x162a016c5bf080e 0xe8c0954ac58b82 0x2f4e13782f88257) (w 0x9bc525802b0565 0x7945e482b29497 0x11cc0764bd58056 0x114c1c6894897af))) (q (q (w 0x118c54e438d889a 0x9c01282b488a7 0xe4c1c885de9293 0xbfc02689308727) (w 0x38c44f404d85f2 0x2f661f78afe913f 0x179a308c6110cc9 0x19924ccc4851332)) (q (w 0x2de243cc4f310f2 0x275a5edc5371566 0x23043a34bdd8636 0x1d1e100875d0ac2) (w 0x15b42a683d314a1 0xc045ee87470ad2 0x12cc18c83170cce 0x1c9c18e87630eae))))) (q (q (q (q (w 0x4a450047478636 0x2f761b7875094a3 0x24225efc5bf145d 0x2426161846301ae) (w 0x2f1a5f0c25b0545 0x2f1a5f1cb35166e 0xbea5f2c2d305b2 0x39c5894be7863e)) (q (w 0x343864b138872 0x1c7c003871f0016 0x3400381c097d3 0x2fb65e38a6697d7) (w 0x1f625f7c2d705aa 0x1c3b94bf189ce 0x2fce3ef800d0016 0x1cda5fac1e3048d))) (q (q (w 0x56c4288bf781fa 0x2fee0e0891c97f3 0x2f1c006800b000e 0x2fee5e38bfa97fb) (w 0xcb42e38b1917f9 0x2fea5fec3470652 0x11ea5fdc329065a 0x22942f085670a06)) (q (w 0x148c1b2851f0a42 0x16ec003850386be 0xd1c196832917fa 0x2fec281800a97ff) (w 0xcb41948bfd0b76 0x325fdcbff068e 0x2ff42dd8bfb0a06 0x29bc1a38329065a)))) (q (q (q (w 0x2fde0858bf68a07 0x19da5fdc31d05f1 0x15844084bfd8ac2 0xb6c5fe800717ff) (w 0x2a5fec50305ba 0xb6c16e8bfd17fe 0x2ffc0064bfd8a06 0x140c16e82db17fa)) (q (w 0x2ffe5cb89ee97fb 0xb7416d8bfd0eca 0x82412347658a06 0x17545444bfd83ba) (w 0x1d9419685030ad2 0x33c38c45038aa2 0x1c3be471981ba 0x1c723b2c00b001a))) (q (q (w 0x300638087390316 0x300e0c9818f0ddd 0x54c0a6804900b9 0x29fe0858a7e829b) (w 0x3016081810b0e4d 0x1eaa603c0ff0e5d 0x3026389874b01a2 0x1c0214dc7190535)) (q (w 0x1d9238cc17f0306 0xca41a44765900e 0x25c41c684969817 0x225a1c6c4e7080e) (w 0x2e121c5c38b0722 0x6941a5489781fa 0x169613585a492e3 0x1c725c2c02502d9)))))) (q (q (q (q (q (w 0x60419f4c0d8302 0x158c3ed4c0f857e 0x2ef40df4c118f22 0xacc015829916d6) (w 0xa3c2fb82950562 0x93c032882896d7 0x93e1fa857680cb 0x9842cc864f0d9d)) (q (w 0x163c52a457784fe 0x17622ccc5e709e6 0x1d72291c5230a3e 0x91a327c7210302) (w 0x2b12367c2f90552 0x1dc124482984de 0x2b16255867294ab 0x5b2609c2cd1441))) (q (q (w 0x12ac33f4afd95fa 0xe8c2a54c15895e 0x2b162578ac4982f 0x13260cc29b0ea5) (w 0x45c43e404d842a 0x307603b816e9837 0x2b9231ec63d036d 0x12cc39a4c1f9232)) (q (w 0x308e08889609843 0xc6c08981a115f9 0x153e31b854e95fb 0x6de0db86b70a65) (w 0x103e2c68787081d 0x163637188c91331 0x57a31bc9310d85 0x177235bc2ef111e)))) (q (q (q (w 0x19d24ccc5a105b6 0x108404a80170702 0x13d42f383b10072 0x4f40ad815909e6) (w 0x18cc43f86e1027e 0xbb4331865d0c56 0xe618680fd0966 0x256146828b068d)) (q (w 0x15742f98a25143d 0x30960138af2827b 0x125a613c4a71579 0x11dc2844c2989c2) (w 0x163c4914477948a 0xa845fe82ea948b 0x15445124c2b84b6 0x24ca617ca1f185b))) (q (q (w 0x29da618c6690cba 0x26942b54c33840a 0x23a41e18366934b 0x20ec5f04c358ad6) (w 0xd2241dc2c31206 0x12942f3434985b6 0x23be47786c2986f 0x253a61cc94f1109)) (q (w 0x30ee285850d099e 0x9d2249c4930a95 0xfac2854c3d816a 0x10ac61a4c3f834e) (w 0x310644a8508986b 0x2284252810b0b19 0x16f44e64c438216 0x18e434b846a939b))))) (q (q (q (q (w 0xf8e1f183f888d7 0x1974413884d05d9 0x42c1a086690c5a 0x18e614885ee87f3) (w 0x18e234bcb9d048d 0x13c5b04639852a 0x2d86488891c909b 0x15a2622ca2d0d05)) (q (w 0x14e41b34c47840a 0x2e060f08b809893 0x30ea625c88f10a1 0x15a261dc4cb11fe) (w 0x16443a1442d885a 0xfd42fe4c4d8e7e 0x19363268262989f 0xada628c1e71099))) (q (q (w 0x34003800b037e 0x1f92629c5f71792 0x13cc27a845d07b2 0xbfc118833898ab) (w 0x18940864c5785f6 0x8d417e410d8bfe 0x17dc2cc42358472 0x18b4353862f0dc6)) (q (w 0x189612588308b33 0x90603081dd0482 0x28e0dd80a30c99 0x1cb2326c2530685) (w 0xc4c3994c5981ba 0x317629b842c98b7 0x1cda62fc0b315d1 0x1c12630c72709d2)))) (q (q (q (w 0x315662a84f308ba 0x318e3a08b29152d 0x12cc40e8b1b152d 0x1f8262acc5518c6) (w 0x31962b18c638ac2 0x319e0a3814305f5 0x1bf2634cc651061 0xe5c23d4c6b8ac6)) (q (w 0x31b62ee85db0856 0x26fa36ac4a50da9 0x1c5a4dfc4390536 0x1ac0ae4c6f8ac6) (w 0x27b62fb89ec98e3 0x148a5f5c00b17d5 0x129c4b74c738bee 0x2c09747458e8a))) (q (q (w 0x2dac2f74c75801a 0x2fac2a24c77863e 0xf4c56b4c79978e 0x31f61d1854898f7) (w 0x2c63fc1bf0561 0x13644524c81800e 0xbfa452c36306ca 0x17ca63acbeb18ea)) (q (w 0x12b433f4c839466 0x8fc1a044ad8962 0x18b432f866905de 0x40c399423f8c5e) (w 0x16a405d44b18fb2 0x90c122890a8177 0xc24085823f10a2 0x146c28b85ca847f))))))))) (q (q (q (q (q (q (q (q (w 0x9164db86948487 0x151228bc11b1835 0x31d2109c2350426 0x8cc0a442358da2) (w 0x2a3a2d4c32105fa 0x17dc439490b8c5a 0xc002813690e7 0x8ee180823a826f)) (q (w 0x26de2fb86d11901 0xde260dc1c318fd 0x31d61d2844f0006 0x31fe3a884e90fb1) (w 0x32060ca819d0de1 0x3216160845d0ba1 0x1f92643c81f0295 0x19ea644c7990582))) (q (q (w 0x322e0058007001a 0x31762fb88e718b9 0x1622646c1950e65 0x16262fb8587187a) (w 0xd44288836d07ed 0x121424484a10946 0x5f439843f787ea 0x30f61968bc08a23)) (q (w 0x103a647c0fd02b5 0x2f1a648c6d1001a 0x2be2649c32d0652 0x2ec264ac4a7110e) (w 0x103a64bc32d0652 0x17dc6484c998da2 0x326e5e384e909d6 0x18ea5f6c6d117d9)))) (q (q (q (w 0x2fb231dc23509ce 0x11542274bed8bee 0x26de00689b6889f 0x8d65e38b910469) (w 0x2f1c5788b9117d5 0x32761d181ca9723 0x17c23a2c17d0e89 0x60c38a45f198da)) (q (w 0x6245b74c9f8312 0x345e38c9896df 0x2c003877a9933 0x5f43844ca1801a) (w 0x1f924ebc9d70306 0x3282651c71708d2 0x11a43dc47fd8ffa 0x2aa61698aa89943))) (q (q (w 0x1fbc5e48beb17f5 0x1c240cc86f0994b 0x63c6454c039806 0xcb44b84ca797d2) (w 0x32a625287e692e3 0x32ae39284691039 0x1f5a650cca10e25 0x139c59c4cad97e2)) (q (w 0x1fda59cc4ef16f6 0x13bc47584e71842 0x1c5c59589729843 0x32c62598740995f) (w 0x32ce39984b30fcd 0x13dc27984a51635 0x32c6658881c996b 0x32de15989ed01d9))))) (q (q (q (q (w 0x152265cc5630e65 0x6ac5ac4cbb8aaa 0x61e0c38baa997b 0x61c37981830ddd) (w 0x2eae22f8720830f 0x32fe38b818f0e65 0x329c5f4818f0e75 0x53c21980c497d3)) (q (w 0x25bc41340c58292 0x2c643684149894a 0xcac19387fc829f 0x1ea40a487d88ffb) (w 0x25be0ea8c3c8293 0x209a02bc55100ad 0x29ea61eca9d1152 0x9426e4ca78632))) (q (q (w 0x249e49385f89983 0x1dfc3e98add102d 0x2fba56ec7ff1036 0x2fbe16885c10da2) (w 0x5263f38ca30291 0x330e3dd810b1009 0x712662c3bd09ad 0x2f6a663c0e301d6)) (q (w 0x152a5edc2d503a2 0x1c1ab4cc98436 0x1c5e54ccb8da2 0xb546654bcb8016) (w 0x1cbc07f87ac9997 0x263c4138736999b 0x322e39d8c8a999f 0x1fc42c8845d1571)))) (q (q (q (w 0x206c40b873d0e06 0x4bc2a88bb29573 0x2fac0f48053125e 0x22e45e48bfb05f6) (w 0x2ca2097c31d0fde 0x1cd20f4cb1b0966 0x87258dc70908be 0x1bc58a421d924a)) (q (w 0x2a4e0378a92924b 0x22c04683950069 0xb6273802c806b 0x26fa1cac5bd14b9) (w 0x139461f49bf853a 0x2c560cf8c2294bb 0x2c8a492c4e91249 0x2b45de4b23804e))) (q (q (w 0xe362df838c9767 0x14f25dec50317b5 0xd7c4a9453d972e 0x2f060ea8bc092a7) (w 0x153a35fc5190d7d 0xd74546454f8a32 0x1960c28064951b 0x4f201cc17d0071)) (q (w 0x2e5c216413d83ae 0x166e121859a885b 0x2162525c5c11495 0x16e4543485989ca) (w 0x2ef62de8bbc950f 0x2f3a4a9c39112a5 0x2e5c61a4bcf85a2 0x26be0ca89ae97b7)))))) (q (q (q (q (q (w 0x4f2611c17d1929 0x7a4279413d8662 0x148436841e989ee 0xcc6472854505f2) (w 0x7025b4c35d16d1 0xbfa06fc0e501be 0xa454c4c358386 0x40c56a4a99942e)) (q (w 0x13641de856a95ab 0x30fe2f985ef0862 0x2db2605c2d11815 0x2db618e87ef1996) (w 0xbb264ac5c30bf1 0x157c3ed4ccb8c1e 0x279608e89e499a3 0x263a5eecbdd0eb9))) (q (q (w 0xc341a74cd381a2 0x335e58a877c99ab 0x1c6a66cc4b911fd 0x336e3aa86ff02fe) (w 0x1c2a66ec17f0de1 0x5dc66e49939326 0x40c3ff4cdd9326 0x33444044cdf8e7a)) (q (w 0x33860f088c099a3 0xcc20e1c26d0385 0x11743d74331842e 0x412f4ce38f56) (w 0x1fc4231872084bf 0x2e5c2aa89ee99cb 0x20c41a382d10a7a 0x2eea673cc65126e)))) (q (q (q (w 0x31944188b9719c2 0x1b8c5644ce999ce 0x1ea43998cb319d7 0x2ae40f4855f0d52) (w 0x33be2af87e699db 0x15346688ab919da 0x20746588ab09573 0x69455c4ab19016)) (q (w 0x2ae60ba854d1562 0x1bac31a815d119d 0x17942598c4c9963 0x21bc3904ced8bd2) (w 0x13dc1e483c70abe 0x1ba431a887f195e 0x233c46e8ced0dd6 0x33c62a6817519a2))) (q (q (w 0x1eec07e8b990d5d 0x1fdc3a187630e4a 0x2ac455c8cf1101a 0xc040ba853d0a9a) (w 0xd14674890d16f6 0x2c8c03e474399ce 0x7844708ab1809e 0x684193832b13de)) (q (w 0x20c45cb87430356 0x339c1a28c6519d2 0xaa45dc82f68e87 0x834123824903ce) (w 0x24dc1a38b8713de 0xbde5cb81b10352 0xbcc1578b5f00f9 0x7844708247009e))))) (q (q (q (q (w 0x6a417b83451776 0x92a17bcb970362 0x12a46264ab19562 0x302255cc5e90bca) (w 0x1bac658863517f2 0x179455c8b4c9773 0x2d362af87029573 0x32bc46e4c0980ce)) (q (w 0x1bac5dc86351812 0x206a55cc8cf1572 0x2ae655c8bb999de 0x127c2c88aed0cf1) (w 0x56a576c5e90bca 0x32bc2af8c0911c6 0x1bac31a88dd119e 0x21ba55ccab915da))) (q (q (w 0x1c943f38b9900ce 0x2bb63fb87630e0e 0x1c8c3b0834f0f71 0x2bb25ccc7f50e82) (w 0x1fdc576c72508c6 0x8642a08b991572 0x153463288310412 0x92448c807c9573)) (q (w 0x14f455881e71572 0xc041a2890d1222 0x6c441882f719ce 0x5d43a181af0352) (w 0x257c5ff42f798ca 0x1a5a1a2c8411062 0xd2c41882390462 0x319417b834503ae)))) (q (q (q (w 0x203422e87f685ef 0x1d0e25284f28d2f 0x1ce217bc63f05ed 0x12943ff47f782ee) (w 0xbb44d88abc9563 0x2e0255cc65d0d32 0x3f41764b8183a2 0xb443664b99861a)) (q (w 0xbde64a82f68d9b 0x13625d6c4a91759 0x16bc24583b90352 0x50c2f78543025e) (w 0x2f9c16889f90aa2 0x2f046528bc91816 0xc7449b87ef1222 0xcc2097c2f70c7e))) (q (q (w 0x244418e896f19c2 0x2e22097c2f7025e 0x4ba198c9371272 0x62c379412f8c7e) (w 0x16be66e89930e4e 0x25be180820905d5 0x264e3ae898f0e79 0xedc1f681a900f9)) (q (w 0x2b5c2a18a250112 0x23840278b230aa2 0xcc448882d503c2 0x2c2c31f89ef068a) (w 0x31a411e8939172e 0x2b92097c2f7025e 0x14a437a42f780e2 0x1bd607188bc8663))))))) (q (q (q (q (q (q (w 0x8ce12482330069 0x22f664f8b6f0e99 0x1c324fcc1990df5 0x256c26e4b6f8336) (w 0xd5a4adc26f0b82 0x30da1abc26d01c6 0x70251ac4a5146a 0xbee17e82fb04da)) (q (w 0x2f9e08f81130cf5 0x12641f7849f138d 0x27e438a49c7893a 0x30de0ba896113f3) (w 0x444398818f0e29 0x1446288874c993f 0x117446e85c30899 0x2ac386444d88aa))) (q (q (w 0x48449488be994b 0x24a610c8c16917f 0xbfa1ffc3ff0b15 0xb8a60bc21704da) (w 0x170c60d81cb039a 0x6540c487269837 0x6243a845118a22 0x131c24b4cb18f7a)) (q (w 0x1f1c0c4875c99bb 0x2dbe5b7876e99cf 0x1c2217dc32505f5 0x4440cac1950336) (w 0x1e442e4c9f993e 0x33a61b787e290bb 0x2e6a3c7c5610f1d 0x104e209835d0846)))) (q (q (q (w 0x86c48c824918d1 0x1f624cfc99f1222 0x33c63ff8b9b8abe 0x306a679c0710491) (w 0x129c39e435786ae 0x117456e801f05f6 0x1dfc3e987f1102e 0x20c41ab85610ac6)) (q (w 0x30d217dc99f025e 0xbec1abcc17042e 0x1ffa17dc63f133e 0xd5c17d84a78f1e) (w 0x33a440b42fb933e 0x250a3c7ca9d087e 0xb2c32644138826 0x1dc408583f68c9b))) (q (q (w 0xfde2af87a90fc6 0x1ed456e8ae10e05 0x230c46780db07ee 0x20b4121878f018e) (w 0x1a9c355868d0d32 0xdc46e845d196a 0x18d4604815c87ef 0x32d446786b10292)) (q (w 0x20942af8ca28293 0x104c06381490f1f 0x33cc1fb85c310ba 0x24446348219123a) (w 0x18fc00482fb09de 0x24741188bc08293 0xc2451a405780ae 0x206c412c59107ef))))) (q (q (q (q (w 0x19e4412878890bb 0x172a3b6c76f0eda 0x1a344168a9f0a52 0x129427986a70d56) (w 0x1ed43db87bb0b22 0xfdc3de482588ba 0xfde2af87e71696 0x4bc46e882508ba)) (q (w 0x21743e3499f85f6 0x2374412845d133e 0x1f8a17dc2fb025e 0xbec42ec8170abe) (w 0x1ed42af87a885f7 0x150c50983a4933f 0xee41d24add8aa2 0x2b762a18add15c3))) (q (q (w 0x24440a482fb0aa2 0xbee1fb881a8293 0x52631f8c950291 0x3ba1fbc1e1048d) (w 0x5246784bc18aaa 0xd5c1d18b1c8293 0x170c37a4b1d982e 0x28ce2f58a328deb)) (q (w 0x31a42fc85c31639 0x127c55d4b1d8292 0x2aee2a184990a9a 0x286a61ac55f0e2d) (w 0x1ad435d81db120a 0x100c1b3837d158a 0x1f4c40788110cee 0x21e42c883ef186a)))) (q (q (q (w 0xb3457f899f0612 0x267c18488791542 0x28b42c88abb0746 0x2ee446d891110ba) (w 0xe8e05a89c886fb 0x4bc0a48b1d06f9 0x1bd44948c1a86fb 0xdf422a845d11ba)) (q (w 0x24440a4812f18d2 0xa3e1478aea86fb 0x2c741be891100ad 0x248c497857c9023) (w 0x5241be85f9092e 0x5cc03b89168afb 0xc1c177490581be 0x1ef459587331393))) (q (q (w 0x234c47182ee9437 0x241450d855f0f8e 0x24744948209133e 0x13cc358860f0aa2) (w 0x15f424f84c7098a 0x17e42e188dd08ba 0x244458e837d1022 0x18fc0a484ef025e)) (q (w 0xdf63b6877a8293 0x15f63e684b30e61 0x21f43b6c3f51691 0x1dee3bd86790f12) (w 0x1ffc40b801f0fe1 0x15842b1877f0fa6 0x121c6768804803f 0x2c41ce854d0602)))))) (q (q (q (q (q (w 0x20c410b854b0a8a 0x1aa434c86e3003e 0x45c2d984f30d4e 0x244448a80fb0ef6) (w 0x18b40308af8803f 0x20c444982170492 0x1cd408f85610ea6 0x1fc43ba87d10fda)) (q (w 0x1fa443e85170f7e 0x7c34b845d08ce 0x2454277812f192a 0x21e200fc1491222) (w 0x21f418984b308ba 0x306c33c87890ede 0x7c08e81290cf6 0x24440a4812f122a))) (q (q (w 0x244448a8148803f 0x1f243b687cc8a2f 0xb2c11083748ac3 0x183c19f82ed05de) (w 0x146c2cb86b10ce2 0x129451a84f310f2 0x158417d8a750612 0x237404980fb104a)) (q (w 0x145c1be829d19e2 0xbee0a4812f003e 0x2ac17d85c31285 0x7c28b837d0166) (w 0x306a17dc149025e 0x2374652844d0166 0x145c17d845d08d2 0x1dca17dc149025e)))) (q (q (q (w 0x21e21bec6770abe 0x1cc42be8517861a 0x15863d387c90f9a 0x1cca2bec313156d) (w 0x15f433bc73d0abe 0xdd411082ee8afb 0x1ac416580390c1e 0x1f543c1875f0f6e)) (q (w 0xc4c59686df135e 0x146c62685970b22 0x4642b08bb90afa 0x3ec1be80930242) (w 0x124a049c911122a 0x329437a844d0382 0x115422e846911ba 0x7c17d89150126))) (q (q (w 0x24440a4812f053a 0x247448a81c0803f 0x247417a8c3e8127 0x24c08b89110aa2) (w 0x7c0a484ef1222 0xb2c09480928597 0x24e00f89110292 0x5242a8891515b9)) (q (w 0x22fa165c01f1222 0xcca092c439024a 0x70449785f30232 0x24542a180ef0916) (w 0x24c1658551123a 0x5240978911003e 0x66c377401f8c7e 0x30dc4b08093833a))))) (q (q (q (q (w 0x5d45518b6f02ea 0x52600f812f117a 0x2352165cc9f06f9 0x7c165810f032a) (w 0x22f40a48831025e 0x1bea0cac01f025e 0x1dc64087310326 0x2dbc055810f02e2)) (q (w 0x52445e8175193e 0x7e0ca801f025e 0x5263f2855f1031 0x64e32f83091885) (w 0x1c5a0cac01f0291 0x1454c42cb8302 0xdd62d183fe85f7 0xffe28f85210acd))) (q (q (w 0x38e2e180e31611 0x1ea2204c4091259 0x11363a887331732 0x24ca249c8f30bc9) (w 0x26fc60c451f8602 0x6460c886ee8ac3 0x1c7a039c0e700e5 0x118c38b4567831a)) (q (w 0x6340cb86f08afb 0x6460c887088cf3 0x142234bc1fd0699 0x23bc1a546df8352) (w 0x96414446f1869a 0x19e40c840bd817a 0x9664af82e08323 0x1a6c144c10b0909)))) (q (q (q (w 0xc2451c4679904e 0x1db65b48cc48deb 0x61c38e87190ead 0x1c6665887da830f) (w 0x1f6c3de819d0df9 0xd261938348833b 0x1cc438a81770e99 0x1dee0c087088eeb)) (q (w 0x22da3c1cb0d0f81 0xb3438b47898b7e 0x303c06788228f7f 0x1f4628e8b8e8f93) (w 0x135a3eac5bf1431 0x1c02408c35b06ba 0x24e049871d032e 0x10c430788a10b15))) (q (q (w 0x17a426b86eb084a 0x209624f854d0786 0x21f61ec888713d5 0x269236ec3bd0db9) (w 0xc240c988250d52 0x6260c4810b093e 0x33c20c9c55f0ffd 0x233c66888db0312)) (q (w 0x6263c487d50b7e 0x1f560858aa50511 0xd1a412c9b30ad1 0x135c0a387851716) (w 0x20c45e086dd068a 0x1d92443c4db18ca 0xd265ac896b0692 0x224e00280ad1341)))))))) (q (q (q (q (q (q (q (w 0x224c13a89d1110d 0x1094218858b012a 0x20442df86dd09ae 0x6263c482e50312) (w 0x2ee2443c53716e9 0x60437741898312 0x1432450c1850ddf 0x2b436048bf87ce)) (q (w 0x234e32f8c428d83 0x5ec3bd48ef8c5e 0x207e40f8bda8ef7 0x16fc4d1844311be) (w 0x61437e41898312 0x1c6a46fc7bd0ea2 0x1d5a479c3071472 0x14443e1873902f6))) (q (q (w 0x1f0c60687568a23 0x23cc39b4905917a 0x250e2718cd091e7 0xd6c50549619346) (w 0x200c47987c09343 0xb1e163860091e7 0x95c4d2cccb0d61 0x2d8c1ba84f50602)) (q (w 0x1b742b584d907a6 0x26842df849f0aa2 0x26ce0c48c0509de 0x23ca4dfc1d10665) (w 0x2294275849f1366 0xd9a479c4ef0312 0x13543e884d3185a 0x25844d188f31367)))) (q (q (q (w 0x22f44b048f38312 0x22f647989a309d6 0x24e04989f90f85 0x1b0622486c110e5) (w 0x23b41dc895118e9 0x15445a8863918f2 0x25b429188b51342 0x21ce27185bf0b3a)) (q (w 0x1b044398535143d 0x22d429185d91346 0xb942df88bd0b3a 0x6c445f46c18312) (w 0x29041c7836690e7 0xe3e2df85510fa2 0xdd4194889304e9 0x15ac26c8b63084a))) (q (q (w 0xb942df85510dba 0x26840c488a50d82 0x6244d989a309c6 0x22fe5b1856a917b) (w 0x31a2479cc0505d9 0x29dc16a8201109a 0x15ac4ee8b631926 0x62445286dd0aa2)) (q (w 0x268c36084e31342 0x4f44f74951917a 0xcbc49b8b0b172e 0x1b044a888bd18d2) (w 0x32343de46c18312 0x11fe4d0847e917b 0x11fa4a8c7d11521 0x1b0421589a309f2))))) (q (q (q (q (w 0x11fc26a895088ff 0x121223fc6c10312 0x183c60288f31362 0x13e635386990d62) (w 0x162a479c1031571 0x23b45e3828d150a 0x16fc43885370a86 0xef41e183b90b3a)) (q (w 0x11cc21584d9162e 0x1b0423f81890b3a 0x13543e88a1e90e3 0x1b0423f847510e2) (w 0x63439341898312 0x11fe3ba877b0e16 0x136a360cc5b0fcd 0x252c52d44db8f12))) (q (q (w 0x16fc5c984e30dba 0x9ac10686d08eeb 0x50c0a38c6705fa 0x45c0e08a008287) (w 0x45c0e0477b8236 0x21c65e98a8300a6 0x46e08d81170389 0x2cba4a8c189133d)) (q (w 0x23124b0c33f0602 0x15b24d8c3c30772 0x6fc57980710eda 0x1b44123824903c6) (w 0x162c13582731782 0x1f4421284311052 0x85c3c489b109ae 0x26b2038c9510b7e)))) (q (q (q (w 0x31a23b6c4250856 0xd9426b407180e2 0x10c441449eb86c6 0x28042d449f9884a) (w 0x25b41398143178e 0x10c43c28a870b16 0x135c52b84250866 0x27ac2df82171362)) (q (w 0x1e244cf84db18d2 0x2dda038c18900e2 0x10ac4498275051a 0x1364212843106ea) (w 0x1c42df89a10dba 0x1ecc0388c2f0f12 0x69c28641438312 0x14e45e3418987ce))) (q (q (w 0x1f4418f832314e2 0x15443ba838f13ba 0x1c426484cd09c6 0x10962b3873a871f) (w 0x22a1c7c38f0285 0x81c1d2804b00a2 0xbcc53b8549036a 0xc7c1918375046a)) (q (w 0x15ac5b184d916d2 0x26842df85510dba 0x268c03888a509d6 0x1f6a025c38f0286) (w 0x154446241b5917a 0x290c1d28c69040f 0x12c0a1832509aa 0x154445f404b80e2)))))) (q (q (q (q (q (w 0xf0c2a142358fde 0xc7e51384d90772 0x12c18e89a10469 0x268c27180710286) (w 0x169429f86388097 0x1c44d9804a8287 0xdd61918a7a8097 0x331c26e81e512b5)) (q (w 0x152463b821b0c76 0x13641e183b91362 0x27e421c88a5063e 0x138c038804b06ea) (w 0x50c171431f89d6 0x3ac52584dd03ca 0xc7c192887117a6 0x1c42df89511346))) (q (q (w 0x3ac5b641438096 0xc7c63388711816 0x2fec65382170bf2 0x50c4a8826f063a) (w 0x50e02580710b7e 0x2f9445a84450565 0x404137882906ea 0x50c4a8859d0b7e)) (q (w 0x1d6a025c0710096 0x1c602589ad0eda 0x1aca080cb4b0fc9 0x26e20a1cbad1226) (w 0x13d20f2c3cd078a 0x18d4353815b0792 0x79424386a10d32 0x2f2459a82b283cb)))) (q (q (q (w 0x2cdc15a42e398a6 0x1c2171c2e303c2 0x924418431f928a 0x2acc29b8aae864b) (w 0x140c0e8853705ba 0xa6c2b0874886eb 0xee628e88fe871f 0x16e44c685a11921)) (q (w 0x16e42918a8c8787 0x111645484408867 0x147444a894f0865 0x132426684bd131a) (w 0x2252219c5b90b3a 0x11cc29185d90a6a 0x10ce2dc859d0866 0x135e39e830d0f69))) (q (q (w 0x266226dc1af12d5 0x9c0f5451d8b72 0x1c5c66a87a88a73 0x15863f387330ea2) (w 0x159e1ef856513b9 0x17722d2c88d1579 0x27ba27fc5f709fe 0x9222d4c2dd05b6)) (q (w 0x301a31dc247184a 0x5723adc159104e 0x9417d476d80ce 0x1dd629f8b3685f7) (w 0x21443c2c82114bd 0x1ece5ed850c8f13 0x99e0df8267113d 0x177c2ee853503bd))))) (q (q (q (q (w 0x38e27380e283bf 0x1f46001800901d9 0x29620b80a50ce9 0x107e20f80970ce9) (w 0x56233ac55d0ad5 0x25e06480f7012e 0x2e8a064c1231595 0x88430448718012)) (q (w 0x227e1f78828911b 0x9b613680ab05fd 0x132452c17f0e29 0x22b44aa404d8552) (w 0x922154c4530b22 0x163c44f4453842a 0x15ac4888566913f 0x31b22b3c4e10ad2))) (q (q (w 0xfd424448a98522 0x22f611b8090915b 0x2eba34dc69b0911 0x276c45fc00b000e) (w 0x244e1cb85da918b 0xbba4a8c00915ed 0x284a116c22d044a 0x96c153495b899a)) (q (w 0x69c0c48c40931b 0x13440d185088313 0x26664428c40834f 0x12124d0c5511889) (w 0x100c21b448587ea 0x1eb214bc297039a 0x2d8a201cccf0eb6 0xedc4ee475b8aa2)))) (q (q (q (w 0x14d445849a38a86 0x2aa24d8c5d90bda 0xec41a849b38b7a 0x1f8c09f83f3008a) (w 0x23cc1778c27090e 0x1ccc3ee84810962 0xd4634c865d0f52 0xd444d88bf100e1)) (q (w 0x13d4279838116fa 0x19ac337862910fe 0x22543ed833f0cd2 0x17b41808323093e) (w 0x1c5c399818d1512 0x177429a82b90bea 0x15742de87df0bb2 0x1c644389b317e6))) (q (q (w 0xd466328b650f19 0x1ef4038859d1222 0x1c644389b317e6 0x1ea41e984f909e9) (w 0xc8c33a81b5167a 0x17d43ec87db10d2 0xc0424f8433178e 0x273c31c85351362)) (q (w 0x22d4466859d16a2 0x1f7c388891114de 0x31943c6855100e2 0x18e429a85e080e3) (w 0x29b45708bf31342 0x15442a187df1246 0x16ac5378bf2836b 0xd4448e8219036a))))))) (q (q (q (q (q (q (w 0x1c6632878d00e2 0x6220dacb350bb9 0x6043e4418989ca 0xec60f0884c8647) (w 0x85c4b0443385b2 0x13e60d8834c8963 0x1c5a02ac05515c1 0x32243de45d981a2)) (q (w 0x17d62318a048bc3 0x191410546298e2e 0x88c02283a9073e 0xbc417682890912) (w 0x1b2c364860f0d3e 0x1632022c10b0af2 0x197c226825705ce 0x12a43a887a90216))) (q (q (w 0x6044b942e78e66 0x19c431a833f1056 0xa342c5439f8302 0x1f2226c5f70532) (w 0x18e647081e1009e 0x3b2322c1af0d99 0x2d5c1a646758746 0x20c2364c217165e)) (q (w 0x321a365c8f10962 0xc6c17e4087810e 0x1e361488ba885fb 0x91a3e4c9a90e85) (w 0x9e229cc2490a72 0x85c48e482b816a 0x221e1618b3290d3 0x20c245ac91b1659)))) (q (q (q (w 0x47c03e48e1976a 0x23c612488711402 0x2c9c5f085c9049d 0x229c350865b01ba) (w 0x17261fa869d0d8e 0x115e22b845b0cfd 0x13da22dc6d312f1 0xf040a546c788be)) (q (w 0x52e2fb8af70a16 0x2402479c5511421 0x7d40088227050a 0x3e41a1809701ee) (w 0x94c163422782ba 0x9461a0833f04a2 0x94e1ed83dd0eed 0x26ec23985bb063d))) (q (q (w 0x5ec36b428589c6 0x89e113833e858f 0x2afa1edc823067d 0xfd44e243dd9566) (w 0x24062de812e9047 0x2e6248dc2d70699 0x96c44b8979911e 0xc60fa80309343)) (q (w 0x1b3a0facbbb1711 0x1b3e45c820d0632 0x35c21f88a317c1 0x1c654880709147) (w 0x7224d4c3cf087d 0x11c02f41c98606 0x259202fc08f0122 0x1c442a240918346))))) (q (q (q (q (w 0xafc0c08aac8607 0x1460288b8c92cb 0xf724d8c2171061 0xab442343dd8b7a) (w 0xaac2de81c31292 0x20240c18720855b 0xab463449b38eba 0x9bc10d8b60855b)) (q (w 0x84459849b9855a 0x24441ee85370da2 0x239c13782651372 0x84615682ab0b7a) (w 0xaae16c853707b9 0xfb2156c5d51419 0xd8c29183ff09fa 0x218c171436386be))) (q (q (w 0x31a410a8cf306c6 0x1b42171c2110b7a 0xaae132826f0556 0x31a21b1ca2b0f21) (w 0x2e5c5dd43dd8d9e 0xbcc63483f707ff 0x85c2a242f3868e 0x14846328b950a8b)) (q (w 0xbcc16a86d1178e 0x26da132c3dd04ca 0x732179cbcf03c2 0x239418b821b1766) (w 0x17dc2e38b19136e 0xbcc63441cd85ae 0x9942fb82b11172 0x2ae0558c168437)))) (q (q (q (w 0x6fc10a887105fd 0x17dc15982b10156 0x86c632879313da 0x1b3c0fa40ab84ca) (w 0x31945ca41f585aa 0x85418c8a78842b 0x2ac1328b9703ea 0x7d65bf89b68157)) (q (w 0x2cca10acbdf0095 0x2bbc0fa82b90b1e 0x2c2c2d8821516f6 0x24dc2f785f3093e) (w 0xb5442641f58fde 0xca45ff421b83c2 0x7d60fa821b065a 0xcb4194821b13dd))) (q (q (w 0x7d41a382f38a42 0x148449b89ef05a2 0x7d42ac81f505e6 0x1b7464184d883eb) (w 0x17bc2f98431027a 0x7d440a832d0ab2 0xbce10d8c96827b 0xbcc49b8b871761)) (q (w 0x2cb209ec1f5027a 0x1c8c59c8cd3106e 0x1d840be84e70fea 0x2ec20fac80309d2) (w 0xbce366884112d6 0x1c8c59c83d91071 0xbcc0ba81ab0e0a 0x1f943fa81f50e82)))))) (q (q (q (q (q (w 0x200c27484e70ec2 0x42c43e87e483eb 0x6ac0d087050ec2 0x7d425282f302ea) (w 0x4f440e80ab0f72 0x10642b8857685e7 0x129456a8a37014e 0x7943f2432d861a)) (q (w 0x40c40e84a50ec2 0xf7605587b90e82 0xf761ee84eb16f5 0xf74596832d1349) (w 0x40c40e830d053a 0xcb605587b90e82 0x1d04196818f0e45 0x1ee440e81f505e6))) (q (q (w 0x2bd20fac13d0156 0x275c03b834b0c6e 0xd12179c1751806 0x5d4179832d92d6) (w 0x86c5ff42f39062 0x9a4359873e87bb 0x42c0f2443184ae 0x156604a82b289b3)) (q (w 0xb442fb8827018e 0x15de27986b10c6a 0x79465145b1919e 0x16c4234870b0216) (w 0x11343f945b183ea 0x1aa41f788790172 0x1cd42798997061a 0x13ac5d387eb12d2)))) (q (q (q (w 0xb4424081f50b62 0xacc0b183448b63 0x313c21845d58bee 0xb445d385d504ae) (w 0xfbc226875e8863 0x1c9c4cb80b913fa 0x1a64358860f180a 0x13cc35486e30d4e)) (q (w 0x17be19383468173 0x183c37684310172 0x13cc2bb86b10d4e 0xb445dc85b108ba) (w 0x4f40fa82f307ba 0x1f9a05cc0ab1062 0x1d8c383810b0d4a 0xcb45d381ab1956))) (q (q (w 0x120405c84a511d6 0x20c409e83dd05a2 0xf7416885ee8173 0x31c20141ab9062) (w 0x2ac2fb82690566 0xeac2a7432d85a2 0x172c2f1831503f2 0x1edc2c888791666)) (q (w 0x1cbc07f8487065a 0xf7413e84810356 0x1a6435886350ed6 0x20b435486e30d4e) (w 0x1eec25284f30d56 0x4f40fa82f30172 0x6f20d5c0ab1062 0x15cc04e80d503f2))))) (q (q (q (q (w 0x255c2e58315132e 0x164443c83f5153a 0x20b435386ed0d1a 0x27625284f30d56) (w 0x2743db82690ba9 0x1eac3978713006e 0x13ac5d38977163e 0x86c2fb81ab0e96)) (q (w 0xf74168827d03b2 0x2e43dd81f505e6 0x32840558831027a 0x32ea01bc0ab0172) (w 0x2f0401b409d841e 0x22458088ec806f 0xd3411c8a250ad6 0x2f04527893105ae))) (q (q (w 0x111c0b184ec8173 0x2e411e89d1068a 0xb442fb8558827b 0x6f622e8b2c8357) (w 0x18b42cc86a703ea 0x1cf44c987f10966 0x334405587b51036 0x9f6595815883f3)) (q (w 0x18b43538b2d0e65 0x11742af8c7f04fa 0xdc0ba88dd19de 0x334411e80ab03ea) (w 0xd1c180832703f2 0x6ac06381631616 0x166213ec2d102ea 0x31fc65787e71966)))) (q (q (q (w 0x4f424088dd0abe 0x334405581f904fa 0x5d40d58163018e 0xa6419383011616) (w 0x21e209ec2d1068e 0xdc40288011672 0x308422689d103ea 0x10e42738449088e)) (q (w 0xc041938299027a 0x334411e8b0b068e 0xd340ba81ab05a2 0x2e41ee403785a2) (w 0x2e66348037806e 0x2faa09ec17512bd 0x10fa0b1c1fd11f6 0x7d622f81ab81ae))) (q (q (w 0x2f220fcc5f71201 0xad415988b903c2 0xbce0fc85f884fb 0x2f5a18ac979131d) (w 0x16343f1432d8352 0x1c5c65789fb0c5e 0x13fc18084a90fca 0xa643f3873302ea)) (q (w 0x19144af8b87051a 0x1f5c2fb82d11616 0x13843ec810b09c6 0xbcc27287510f52) (w 0x18bc17387e28757 0x1c5c2b08caf13f6 0x1bf448d81790fca 0x1f5c2fb83eb0a02)))))))))) (q (q (q (q (q (q (w 0x1d443d4810b09c6 0x1ccc3f384a909ca 0xbcc05c84e10fb2 0x32bc675862e82f3) (w 0x153411c834b02ea 0x1f9c25481790ad6 0x1f643d484e50ea2 0x1ccc27187d709c2)) (q (w 0x5e617980b909b6 0x5e60bc85031271 0x14040d78ad7066d 0x5e45f989371082) (w 0x5e617980b90756 0x7840f38bcf1799 0x22e413e82110562 0x9f62de82d711ce))) (q (q (w 0xe54108c2110569 0x18fa173c2d70b7a 0x17e2179c1790156 0xacc1798bbd039a) (w 0xb9c51182ab17aa 0x16f416b88e70a06 0x5e20e6c12f02f2 0x3302055c1cd0156)) (q (w 0x8c45d94179804e 0xb2c3a841cd84da 0x58c5e388ba8597 0x9bc2e089630462) (w 0xadc541829103fa 0x58e13785c10566 0x2cea173c2f514a1 0x117427942f39892)))) (q (q (q (w 0x16f410882b085eb 0xe560918be68423 0x2a321d5c4e70811 0x5dc669435f86be) (w 0x100e2628a1287bb 0x242071c00501c5 0x2e5c40f409189ca 0x10c63f78b628813)) (q (w 0x2fba16ec2dd18b9 0xc2c05e42d585aa 0xc2e0dc8a4c817b 0x2152223c0b51125) (w 0x140c038444989c6 0xa5e14c829680e3 0x8ca052c3530149 0x13940d34233839e))) (q (q (w 0x7e2e3801e834f 0x114a05ec2bd0179 0x138c18f42bd80f2 0x43401d8a8e863f) (w 0x114e22e8b3286a7 0x4ba2acc0990c05 0x138409740b98172 0xf2c21f45618172)) (q (w 0x1b8442d80c70d1a 0xa342f4874b0566 0xb445c38301062e 0x31a2168c4a90156) (w 0x155416886670436 0x2b5c3b1856b0a9a 0x6bc39385610eaa 0x1d4c23185010bee))))) (q (q (q (q (w 0x6a4385876109c6 0xd1a168c12f0172 0xac43e88ac1089a 0xb545f682690566) (w 0x86c2718b970352 0x2ac2b1883103f2 0x205a0fcc12f0172 0x1ffc40c8721178a)) (q (w 0x7e446e881b0e7a 0x138c16881af0ac2 0x2e409780ab0abe 0x4bc2808ad71782) (w 0x24c41a540b98172 0x1b4407682b6825f 0x1e0068bcb000e 0x2e5c88b930015))) (q (q (w 0x2ac5e085630689 0x158c05540b98172 0x53c5e582b08157 0x16f416b85c71632) (w 0x2ac418414f8172 0x16f401b85f88157 0x2e201bc0ab0172 0x167c4e841f984fa)) (q (w 0x8e42b5850511fe 0x2c6404a827b029e 0xd1c01b85bd0b8e 0x2e416b834d03f2) (w 0xd541ef81de83f3 0xacc19680ed050a 0x18e403e800903f2 0x13e41af834d0352)))) (q (q (q (w 0x252401b85c71632 0x7e605c82d70b7a 0x92210dc91b0171 0x2e4527823103f2) (w 0x17e4280856a83f3 0xcdc0fc80aa84fb 0x140c14681af04ca 0x2e401b821b149e)) (q (w 0x2de4282856c8157 0x99605c80370436 0x53c14c84ff0bf1 0xdc10d82650a6e) (w 0x2e416b85bd149e 0x73c0fc89bc806f 0x16f416b80ab006e 0x1fdc38e40378172))) (q (q (w 0x3fc0f240ab93ae 0x2d3c48c891e8173 0x267c5638581029f 0x7e627385631062) (w 0x219c3688be31355 0x2b9c4b1828d0642 0x1cf44cf8217158e 0x7e42b188310abe)) (q (w 0x7e62738b930b7e 0x9ac67384d9133d 0x86e2af88cf012a 0xb0442f889d0961) (w 0x95c3d188db03ba 0x2b1c13782fd048e 0x42c39e899f042e 0x26cc0f280b901f6)))))) (q (q (q (q (w 0x20242b18831119e 0x2b1c4cf42658abe 0x792146c0fb0216 0x129413242b19366) (w 0x202449182659036 0x138c27388190ffe 0xb462af84eb042a 0x27540148b5f089d)) (q (w 0x14c45c1807d0afe 0x21841e989a307c6 0x2c56b89b314ee 0x16fc49785510b46) (w 0x139c5c9821509d6 0x99427188090b1e 0x20643ff88091782 0x157c27584e309ce))) (q (q (w 0xa616885631062 0x2d94221896d0015 0x99627385bf0b0e 0x14dc2ed87750ad1) (w 0x15ac5c6854885a3 0xb562aa820f10c6 0x16fc13282d10015 0x339a132c4e705aa)) (q (w 0xa3422181e50a3a 0x1294132821b0b16 0x8542df89231036 0x139c3ff84eb119e) (w 0x158c41880291012 0x7e210dc55f09c6 0x79405c80fb0216 0x167440d89b3094a)))) (w 0xa43ff88090436 0x13ac46784e309ce 0x298abe 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,609135415996155850360414863518),(5,119858848432296),(6,1026919682631073939),(7,657604719695413264),(15,999899731583770721),(20,133605629812815),(22,1094495120471548039),(24,9740205157030922625030),(25,954875282531164297),(26,6198826664430912241798),(27,1581239),(28,2535548817783202240660741470543901),(34,2332719768173730046861926101008415),(37,133605495619799),(38,56524108186546137139044491),(39,11745411211),(40,119860794843279),(42,121510666264731),(43,9335169527060696088750),(47,62871669666249897889898632),(50,2398328957001978265617),(54,1582191371073917348503010435743750),(56,1139547610224885838),(57,8191322730618527293575),(63,95668115996815),(64,117659959279767),(67,4624926718781908451817054773846159),(72,1013430875927601309),(73,123158188392481),(74,12953493683),(75,708186330525489717430808944659),(78,13557424301),(80,846853145309220565352855535686),(81,282270278373146871828672757766),(82,2028471242300489109506482273075206),(84,549711876184927797274760921228),(85,1008893188418838559),(88,103366643761299),(93,139104932315166),(94,126034796605192810220724249),(95,16980541501),(98,56826155070416369027793036),(100,102816283877515),(111,824252750724522122),(113,120410953146515),(119,16644931757),(120,117659959222411),(121,8929066404873044705419),(128,1135043461780512846),(134,1825580289944514897476308764278790),(141,1022419930287661190),(146,8080642278820653785222),(149,999919527893885067),(150,837756402579759239),(151,869290946961080462),(152,981886983952629915),(153,3383607),(155,981886983952621703),(158,12953493537),(161,37783396492986988307562525),(164,2031736),(165,5010312311616464759896681164701834),(166,544755279439118145865691332752),(167,124259445203119),(171,2089306092920087586909012038434833),(177,1094477526070411414),(181,67101286662874168734933134),(188,1094477526070321287),(195,123155906691105),(196,9335079445721628532881),(200,85771571175457),(201,14630469711),(202,1117014765660586081),(206,1008911879311573025),(211,1139534415279677597),(213,12617969311017995788313),(218,75264709168092000109895850),(219,31738066224959517207355398),(222,106390084357094681826557981),(223,91819019944070),(224,94018043199622),(225,842273747645841542),(226,124804368777350),(228,1000285777286429109445917474850),(229,92918531571846),(230,842273747243294867),(237,23757373539),(239,75264709096034407682769080),(242,29319845736435318991872026),(244,106394769987741230205435936),(245,100066833784966),(250,12618009843414642122777),(259,139101778436271),(261,1342097980676988938),(264,1121499123901980838),(265,124257364713626),(266,16309264599),(270,67102245961128243788775583),(275,239478555724302879372056982676053456799775627191435274),(278,1414190210337841178),(281,6457139636504540332166),(282,16980181180),(285,1062944631224893501),(287,37782289463144991374442527),(288,3288653839),(289,206716307021912),(290,1544764912113598486),(294,788210208669253766),(295,111829918476942290041921591),(296,7870367244415686452791706793541649),(297,117269494288329120636485649),(300,9150454357005060866208),(303,1338782651207984607975840436797446),(304,11289920813158069854226),(305,11289920815357093109778),(307,64986552030363692074877062),(310,842273747041968275),(314,837769598330101906),(315,1089973376620331187),(316,1089971177462849682),(317,1089973376486105234),(318,135255769751713),(321,114859759342597481028821024),(322,9187505493131885412552),(324,12765561280206010277919),(327,139102986346675),(331,544759813944144032382082695302),(333,117659958239255),(336,11437499272096421175334),(340,309521584070549423609117614102),(341,76171514141193877023252652),(342,136905640845485),(344,4543650971101575838035594818347034),(350,102816082550923),(354,11806208973589042167833),(355,11806208973589243486237),(357,86866653618209),(362,14631166125),(366,136904164516009),(369,9187482954240879911051),(371,986392234793754779),(377,1026944424327348393),(378,12987052816778924843040),(379,11745239179),(381,74357867130350348140667015),(385,136905775481002),(389,30225064158939170161885194),(394,37781108803955435071840278),(399,74357350635028732490473672),(401,2398346975798534291481),(402,11409670190),(408,15532703502249109282872),(420,9187487461137498480736),(423,26296350451642499535708185),(424,15168020558),(425,26125345419253054536899987026500122338348511674374),(426,1121520016703504584),(427,6899906538516784431238),(428,14794739153262386675778),(433,1008901984511967265),(442,1121531563387396265),(446,9799024774),(453,1094495120404390089),(454,8966144560948835467414),(455,117659959279639),(457,1121531561172869304),(458,842260551895662620),(463,1072112597870639041122626953241),(465,1108001519159402643),(469,990912328974688403),(472,1004403884255731881),(476,124809670983889),(477,15168282794),(481,5050921699085469258634026959601832),(493,19647258430245742634549270),(494,10551929455767118389273),(497,125358554357905),(507,100617059385513),(508,40877493286866794838342464823359701023),(509,12470512453668838203410),(511,869298644482121896),(513,1139547061408719053),(516,1810649),(519,74357904041852894002430098),(521,609139647531830051968814039174),(527,16617236399593237087901235419493253126),(530,125904550895649),(534,136905708339384),(536,1139540462124204220),(537,1121518915044106409),(546,1292580927314640918),(547,9076770979995534647443),(548,8412728725739174199456),(549,16980320457),(550,1094497319091937461),(553,36574286124867380379582496),(555,123314123386405015691821122),(557,15201053931985523187737),(565,2434136767347830231678982132613144),(571,9187505493132355272864),(572,76473745596118427655340192),(575,105563720744993),(578,12765664863547799822362),(585,37783211994006760236449824),(595,14631157850),(598,123314123386407213708361757),(600,11806758476516061282336),(602,2028478672963555933725056765018140),(619,837755300987322429),(621,123708011552925),(622,1094477526070509718),(636,123708011643025),(641,16980582593),(648,1008911880251736097),(649,16577749207),(651,2535600816706162261670368614023197),(654,1121529912375124149),(655,11585406521845049909274),(657,136905708314840),(665,1621353597059530792),(668,100067303571624),(670,16644931752),(674,129757540212911),(679,4021732510230617849890),(683,139103389311181),(684,2312442300355490579888528234397717),(685,139104597278925),(691,133056746496223),(702,66526426882126),(708,73753441132048326315131060),(710,8458373944670886119360754182750234),(713,13872496542212319518776),(716,5821668117791996939387748397580320),(717,62476231120297846563851675032787419202),(722,11621863147636018077725),(724,9187505475537685831852),(726,9187482970185811812533),(727,86871888756769),(729,1135026963334570077),(730,1135041812513841332),(731,1135043461982617780),(740,859166961513258265664530341919),(745,1139536064279085256),(748,47833990553623),(752,1116998272918601785),(760,626472924587570515498925260984),(762,12618117929806504124441),(765,14351864145614343323654),(766,13651153631026661179442),(767,14647012050793696149510),(768,14315123789751604543522),(770,14942159955973048975366),(771,15089733908562725388294),(772,15089887040847405711394),(773,3449143),(774,1932097572630560800),(775,3547451),(776,13688047119174080364604),(777,3285257),(778,134703127953589),(780,3219733),(783,3449113),(784,3514649),(785,3547417),(786,11141234734),(788,12618117929806504509471),(789,3514653),(790,3383583),(793,3514655),(794,3547423),(797,128105319882922),(798,14352026281799475060742),(799,16309272759),(800,3219811),(804,3186995),(806,11806461178465904492561),(807,86868264230945),(808,14647165200672710262850),(809,2892087),(811,16926990841650492131688462),(813,3547447),(814,3383611),(815,3416379),(818,14020088512500852293692),(824,3547457),(825,14942313105852063088706),(826,609131184645111239964001230982),(827,1277980),(828,27808651527885493341773846),(829,702641815480746012),(830,1116972981198831736),(831,15052993570294320398402),(832,12618009843415447429145),(833,76473745632148873740386504),(834,1008911880251637793),(835,3383631),(836,3187027),(838,3383639),(840,284755528881373903497283764246),(841,3514711),(843,106114214846624),(844,3383643),(845,1292583126337929242),(847,3514715),(854,1589839395187032124),(855,3579060201952221806617),(857,11585118278274758623261),(859,18136064199188363872485390),(862,139101174235293),(863,4021768552223655608364),(864,1134992873239355453),(865,9298010295746184970396),(866,3416435),(867,12986944724889504055321),(868,1026926830463344800),(869,11806758416042317578257),(872,1026919683100868776),(874,309521583664748077786442694688),(875,11806208973589243494429),(878,1810637),(879,8302034753247350628511),(881,3416445),(882,4464634531228745654297),(886,3383667),(887,648554082684100624),(888,76171477090079192823103644),(890,37783396411922745173434393),(902,80273610948632),(904,16712130787),(908,1008911880251097121),(916,1292599620488855608),(929,12987070831177367224352),(930,29319808829440772280672285),(931,8265010643666361106462),(935,3579060207452397232153),(941,1139536064077693116),(946,1008905284121591904),(948,819735405792378934),(950,10551893412126692392977),(951,864771402066083904),(953,80273610948686),(955,14315123807345938333762),(957,842269348123074694),(958,1008886590141939808),(960,75264044968212307621019794),(961,981890278393331745),(962,10588994084000791724064),(963,1108019114164265138),(964,309512515282083774287235506190),(966,1121531562716274869),(967,136354475024473),(970,1425487),(973,1117010367546597430),(985,1013431976781807776),(991,66525688504377),(996,309520072655047512639608127520),(1000,117658348609675),(1002,27808651527886044909617183),(1013,123159664599129),(1022,8043649714780571410522),(1032,1135030266232520905),(1040,2629919),(1041,86744892187379471762055193),(1042,129755325472928),(1043,10551947470165694996502),(1044,1099011913835569335),(1045,1089987120515678387),(1046,3449209),(1047,1697892797673570336),(1048,1425454),(1049,36574286124865180886564896),(1050,12986944725439260139551),(1051,2892063),(1053,299616552599018869327990562838),(1054,13872496542762008059929),(1055,309517654212968340240143351840),(1057,1107986125593690169),(1058,8412728727934975844506),(1059,102816082608270),(1060,1121529911972389045),(1061,86441553801713007995387935),(1062,1004403884255731878),(1063,1107986125592928279),(1064,10551947470165694996494),(1065,86441775180659589822799886),(1067,1094477525801844870),(1068,1013406134097330321),(1070,1982578),(1071,11437526296992653131814),(1073,11745468555),(1074,10551974489564368805902),(1075,1121530463943147702),(1076,139103389049007),(1077,2629947),(1078,309514328670813196232205615135),(1079,26599578080260235488075790),(1080,11745321099),(1081,8302034751047320739985),(1082,16980394186),(1083,19647258394216945615552526),(1084,309521584070576447957808676896),(1085,1121531563521802441),(1087,3514721),(1088,2892097),(1089,1445708812874547232),(1090,1013431976446206112),(1091,299616551934913580619228512281),(1092,309517654397557380915957006361),(1093,29319845736440270149992480),(1094,123616354638624696568184866),(1095,2580767),(1096,37783396492986989851140125),(1098,1139536065151606984),(1099,10551803352778528759833),(1100,29319845722916825407553568),(1101,36574286084320138514333728),(1103,1094477526070108243),(1104,79169199546399),(1105,284752808613717738307371589657),(1106,864726315042070545),(1107,3449175),(1108,616568497505045712391198187701),(1109,26599578080272879938953242),(1110,12765664862997775466522),(1111,16926990841650492131721238),(1112,1139536064883155144),(1113,309519770017737215563648335942),(1114,309521583664748076135027572765),(1115,16510623959),(1118,7674696810111240904840),(1119,8412526041763293757582),(1120,12550791334),(1121,8191142586083341156491),(1122,1026919682832400526),(1123,986406526632845459),(1124,3416411),(1125,2842967),(1126,1139547611231748312),(1127,1294366),(1128,1134992872366907451),(1129,8458373944668930638387599567708191),(1130,12885426223),(1131,12886327360),(1132,12885549120),(1133,1572928),(1134,1753174),(1135,864777999538044961),(1136,12617998382),(1137,837756402579324955),(1140,1777865),(1141,1135030266030686301),(1143,5821660696194213483274456900526111),(1144,6899870506971053555846),(1145,1139547061408727252),(1146,37783211921949166198521888),(1147,2332704912893443004169322554933273),(1148,135797337276502),(1149,102816753819802),(1150,3121463),(1151,125359426797777),(1153,13872496542762679066649),(1154,123158188507169),(1155,828762947891413043),(1156,4464580488031405129753),(1157,15237402448290388369422),(1158,9298028310144627318940),(1159,135797739798606),(1160,1982691),(1161,9187586568370672705720),(1162,15167873163),(1163,129757406134416),(1164,15167774859),(1166,16980394154),(1167,12550791310),(1168,66525688438839),(1169,16980541660),(1170,986376289995858059),(1171,15235530935),(1172,124259512213643),(1173,309519768837001462063827255318),(1174,8191345281055680061587),(1175,16980345013),(1177,11585073225236054728730),(1178,1103514963975757970),(1180,16980574381),(1181,12986944727638820380743),(1182,1013416029702013078),(1183,1134973634403524686),(1184,9076798001593969721487),(1185,14967038048),(1186,1026944424931451080),(1187,7084252354570109820987),(1188,1107986675684991111),(1189,1026944424662982860),(1190,8302034753246813479069),(1191,1121521666642092236),(1192,544755278406032920444407013520),(1193,9298280544713001541833),(1194,13872496542762007986201),(1195,113643639274792352479641625),(1196,1022417731398590602),(1197,1139547061408768205),(1198,9076622340865121239174),(1199,12953493664),(1200,96720965439677298989531168),(1201,1094477526070542490),(1202,2398324455051618361358),(1203,139104060383445),(1206,1121531563521802409),(1207,1414234198319259698),(1208,1139516820207952017),(1209,10551929440923711389721),(1210,1094498968359362743),(1213,309504657042854804172140847118),(1214,8302034753246612430993),(1215,1292566082363932698),(1216,1139544312226996437),(1217,11806479192865420607517),(1218,29319698144468883111936022),(1219,134702725243050),(1220,29319698112917294823981078),(1221,29319698112917294823981070),(1222,11437499272096353927190),(1223,10551803340134145040406),(1224,1013431975707648145),(1226,12765709902292852490266),(1227,29319845736440270149648410),(1228,9335079445722031653024),(1229,8191142586633432514695),(1230,986376289995956366),(1231,1523770),(1232,37783174879836731571675161),(1233,129757540466897),(1235,9187586568372015005905),(1236,12617969311018599497743),(1237,1121531563521540265),(1238,9076798002144061571272),(1239,4612122915974116999197),(1240,12550758446),(1241,123155906347041),(1242,114362162684064),(1247,7084401006900166336668),(1248,10551929453568162258970),(1249,2515308503280075497729613917339700),(1251,4503237210804313755287719671758870),(1252,11584848044703789326362),(1253,9187586561773535568039),(1254,1121529913046130869),(1257,12765561280205473407007),(1259,86871888371745),(1260,11437373169657520209951),(1263,36573843362462369485094944),(1264,1139544312227045589),(1265,12952510521),(1266,986394433817034909),(1267,1933417),(1268,36574286084320138514137113),(1270,1004403884255756423),(1272,8965959894120512471208),(1273,1950076232918024206),(1274,981886983818403975),(1275,37782916774041237999403034),(1279,76473708765682324488224968),(1280,96218677207186),(1281,139103389302988),(1283,10589367913558135283737),(1284,106115422855328),(1287,940909694565930950099722534969),(1290,103366643630131),(1291,9076798001593969664135),(1292,16510541983),(1294,1933393),(1295,1139536064882999453),(1296,11806353092076122865689),(1298,1933513),(1300,106115489833105),(1302,15168397517),(1303,16510574807),(1304,106115221397649),(1305,1139536064883155133),(1309,1139516821147566234),(1310,1112523814444302506),(1311,8929066404872709161106),(1314,16980344949),(1315,1026944424864309408),(1316,139104463044809),(1320,986391134476779675),(1321,74357866968201516813566098),(1322,96218677239953),(1323,1121521666105204940),(1324,9298280544713001599177),(1326,123709823377553),(1327,11806479192865622130720),(1328,8966117539901095518355),(1329,11806479192865622065184),(1330,8929070911221921120426),(1331,76171477328801312108085426),(1332,1121529912375042229),(1333,5111783788617652192057254613549216),(1334,16712040617),(1336,1139538264376221908),(1337,1900749),(1339,2072808),(1342,76473745663678469782593736),(1343,86441553675610017862246425),(1344,123159866687693),(1347,1121529911972421813),(1349,609139646203506830684535799943),(1351,10551929453568162258958),(1352,139103523512524),(1353,8191268687422998847627),(1354,1094477525197996179),(1355,12987052816778589241376),(1357,34760233285634986286137366),(1358,12618090910408166268950),(1359,12618090910408166268998),(1360,309521584070535900715876286496),(1363,16712098014),(1365,1139547609687883957),(1366,16926990841650492131713038),(1368,981853445089402973),(1370,16711925943),(1374,12765561280206010277917),(1377,37783211921949165929889821),(1378,122408351372412926619615298),(1379,102816284008602),(1380,14020088505352482938909),(1382,123615100291544634567647238),(1383,11806479223652350337056),(1384,1026944424931295389),(1385,102816485294234),(1386,29319808829438023770046493),(1387,2072784),(1388,1490998),(1389,1108019114164297941),(1391,96218408689799),(1392,121510666264714),(1393,12214460470),(1394,11745214603),(1395,103366643802266),(1396,981904030141407378),(1398,623986463161000755026406858784),(1399,12953550881),(1400,124259445063818),(1401,128105319817350),(1402,106115221414033),(1403,544755278406032920444406988938),(1404,10551947455322220896270),(1405,76472970805842434749694106),(1406,999905232698990749),(1408,1008921229120831632),(1409,9298023808193931870364),(1410,67707778714526292569571424),(1411,98416425255046),(1415,76169447916705336953929884),(1416,968376734960574611),(1417,968361341193633816),(1418,999886538987937931),(1421,963856088674541596),(1424,981851245260775511),(1425,6973707030560253272199),(1426,8191075032089131860107),(1427,12617969311018801094687),(1428,702640713217220636),(1429,837756402579128347),(1430,12987070831177165439005),(1433,36574286124867380446691360),(1435,101716571013289),(1436,1117015309644677209),(1438,833265998367113375),(1439,8191322730618527391891),(1440,74357904023836841930285190),(1441,788217355763310608),(1442,8191322738864864575623),(1443,7932924197847889428614),(1446,9664323600),(1447,1017933375103950986),(1449,819711762869313590),(1450,124258371461295),(1452,136902151053472),(1453,96218610016391),(1454,1026944424327389329),(1456,16980525226),(1458,15168037037),(1459,16711811241),(1460,123159598211216),(1461,1103504516803125429),(1464,10603585566),(1465,8412728729588270301396),(1466,1121523865061089449),(1467,16980541628),(1469,136354475982937),(1470,117654254461006),(1472,74357866968202067710435497),(1473,128104850071694),(1474,8191075032088930541703),(1478,119860794843274),(1483,229),(1485,14630576218),(1486,9150648035428604960935),(1487,8191178615430451536019),(1488,7084252339176946802713),(1490,8191142586633432572043),(1493,56081603305559),(1498,12617998511),(1499,11745468582),(1500,2064508),(1503,13651113095330339184727),(1504,2031789),(1505,8412728729038313152669),(1509,1026919682631073959),(1512,136902151209129),(1516,999919524135018579),(1518,86867257647134),(1519,16309248215),(1520,11437499272096421175318),(1521,8375664084311025746090),(1522,1121521114201645228),(1524,6641602578040792817697),(1525,1026919682631098536),(1526,623996742166792328703500452008),(1529,98967590600782),(1530,96218677321863),(1531,981870484633411611),(1532,86446239585456102966550542),(1534,11744403495),(1535,98967791960232),(1536,1008892088102420513),(1537,85771571437601),(1538,711654509138894875),(1540,79170139054095),(1543,11806208974138932191257),(1544,15033811040),(1545,11806461196059701379097),(1546,123315045737123898500644930),(1547,842273747377537171),(1550,8191142586633432547473),(1551,15168037003),(1553,3579078221848289452046),(1556,1013430877135978650),(1557,777520042879117319142489129015),(1558,2072777),(1560,11843327642267988451354),(1561,16980058281),(1562,843800),(1564,75264044999740253321896096),(1565,75264044999740254462410909),(1566,284753715345052498618726211606),(1571,15839207593),(1573,11621858626440848990222),(1576,1004403884255731847),(1578,871585959133831136440144814112),(1579,76169411027718040785748122),(1580,6715317452202982998039),(1583,981904030141407387),(1584,1004388484850630684),(1585,639023),(1586,47),(1588,174),(1589,9664061456),(1591,385048),(1592,10551893420373096783894),(1593,136904567415000),(1597,2072657),(1598,129757070311563),(1599,122601586933790),(1602,113643491624268673533354039),(1605,810742502202245148),(1607,10551803340134145040398),(1609,1139535513248047272),(1612,609139949984645883962880000168),(1613,73450656261288018413158559),(1614,986399930166952070),(1616,1116994968679555130),(1617,136345952133198),(1620,1134960438653182030),(1622,122601586999374),(1625,1134992874514653262),(1627,609133904838885837323243864210),(1628,10469367836),(1630,1121502421430018193),(1631,85768417165345),(1633,9298140900131283918875),(1636,124258371461259),(1638,8043618171433854951451),(1639,86446239585456102966550550),(1640,1835104),(1643,554664238849610735929219137632),(1644,1026944424931451089),(1645,981871589849776161),(1646,9335052420824926757018),(1647,981870487519322139),(1648,102816619552937),(1649,8265105217604838694970),(1650,117655865180249),(1656,1785946),(1657,96218677125259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523243,get4 s2523243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x308a05cc13d0e31 0x225c38b413d80c2 0x1e620fcc0370f32 0xcfc15c829f0566) (w 0x209c06381f90f7a 0x95c469866b0c5e 0x1f743e78039061a 0x2e0a01cc17d0ee2)) (q (w 0x2b5c53b83d3027a 0xe43f3892f0016 0xbba01cc2d50fb2 0xcbc104819d1896) (w 0x17cc2a483e30602 0x1f7c49185510b46 0x23bc429413d8216 0x2bbc27a417d8612))) (q (q (w 0x18b446986a70602 0x1c5a0cec4a50c5e 0x1e640ce81f990ca 0x1f9c0be87bd006e) (w 0x1f641e98051027a 0x1f6a09ec0610fb6 0x67601b879903f2 0x162c10280950da1)) (q (w 0xc041f7858f068e 0x1b8c46982890bc6 0x15340ce862f1192 0x5f43de856d0ad6) (w 0x1f7c3ed87d9094a 0x2b5c3f3417d85aa 0x4f6030813d02fa 0x299c1ae8adb088d)))) (q (q (q (w 0x162421681bf0b6e 0x14fc0f081fd03c6 0x92c2b48a770432 0xb540058b830492) (w 0x1f6c01c8733027a 0x85446780290f52 0x16fc27384eb09c6 0x1ef430a858a82fb)) (q (w 0xc04184825707de 0x1a6446982f10512 0x1ac435386a90c1e 0x328a0cec4a50216) (w 0x27da0fcc4550a3a 0x15340fc87bd0612 0x13d43a183d30ad6 0x42c1248209033a))) (q (q (w 0x24bc05c87e7094a 0xe4399813d02fa 0x233c10a85bf0f52 0x1f6c27387d909d6) (w 0x280201cc4e30052 0x261c563858b0816 0xe410b85bf04d6 0x1ba438c860c8173)) (q (w 0x129439985e90636 0x15341e987e71846 0xc042b4856d14ee 0x247c5da863b00c2) (w 0x85c05c800b19c2 0x13ac46782d50072 0xa43ed84e70fb2 0x268c2b5402989c6))))) (q (q (q (q (w 0xa463440398aa6 0x1c6c067879c8053 0x1f6408587a88173 0x83c29c413d8ea2) (w 0x56a0cec00b02fb 0x1f20fccbf9199a 0x280a004c0050012 0xb0452f42158072)) (q (w 0x1c5c18483228437 0x1e6409e87a90f7a 0x15b429f863a84cb 0x14fc623428d8ad6) (w 0xa7e0f083f7109a 0x234439783130f75 0xb5e65487d885a3 0x1ae217ec309107d))) (q (q (w 0x14bc48443178c82 0x15bc488432d8a52 0xd7e2a08568868b 0x102e3d180dd0eb9) (w 0x110e2d089cd10cd 0x10ec5938b530815 0x10ee21d8bdd087a 0x17a4141822b0c01)) (q (w 0x8ae1a0833f03e6 0xbac02082210615 0xb343b0444785da 0xacc074844f8e16) (w 0x237226cc5c30572 0xb622a845d005a 0x112225ac3b30969 0x1b9227fc99107d6)))) (q (q (q (w 0xee456b450587ea 0x13342648a030773 0x5dc38f452f897a 0x301439745538e76) (w 0x15865fb87ad01fe 0x1d7202fc03300bd 0x16744b645738abe 0x15fe48882148aef)) (q (w 0x7e40af817b18b1 0x184035832482f7 0x7e6231845a80d7 0x15b22c0c4e5119d) (w 0x278c4994587840a 0x182c317865f17c2 0xf2c22045898c62 0x16c61a282148883))) (q (q (w 0x248c2d183b90429 0x1f021dcc52f09c2 0x15fa2d1c71b057e 0x1c6a1dcc3b909c2) (w 0x1fa43e08803107a 0x16de22a87428aff 0x20d2165c2cb0f79 0x18c4453843f078e)) (q (w 0x2af22e5c62d0d4e 0x17561fa8a9d1196 0x178e00280291681 0xe22f7c56f14b1) (w 0x63439c4039945a 0x180e2018a908c03 0x2532306c385083d 0x16fc50b461595a2)))))) (q (q (q (q (q (w 0x2b1a31bc4e7080e 0xa42fc463990ae 0x229437d46418b7e 0x172414446459142) (w 0x164412745c987ea 0x2c041de8494849f 0xef61c5840707da 0x2672203cb9d0495)) (q (w 0x199e08a84e9170a 0x12261fa810b0911 0x1a9640d83130e79 0x1fec4098bbf0fd9) (w 0x209a366c51b0a2a 0x2a2a367ca5f1042 0x330c4b946e5800a 0xcfa382c7250ec6))) (q (q (w 0x170413d423b8476 0x58a13dc2b5055e 0x25d420780b3015e 0x27a2157c26f0b82) (w 0x2bc0e042b58fd6 0x79c1068246815f 0x2b1c5818ae6881f 0x1c664408a5e8e0f)) (q (w 0x39c5898199001d 0x2eac404471f81c2 0x68c272816e8e47 0x1c9e2758b3e8e4b) (w 0x5c40b981a113e9 0x178a39ac4eb01ce 0x1a5c0f545e38b7e 0xdc03b81a50496)))) (q (q (q (w 0x8c431d4697800a 0x1b5623486d48e7f 0x253a27fc1ad09fd 0x25123a9c50912fa) (w 0x138423b84bb1872 0x1d7e3d9850a8977 0x6aa3bac2c30549 0x1e4e1e781ab88c6)) (q (w 0x248a3d5c217130d 0x30b43ad47b39466 0x79c00f475b95ae 0x1f8e03387888f6f) (w 0x1026204888515a1 0x5623b6c17f0ed9 0x30d4390435386a6 0xe2e1c589448fd7))) (q (q (w 0x1fb61848a0f14bd 0x11f21c5c38b0095 0x11f62a8844b12ce 0x1c823f7cc6f0e1d) (w 0x43c0e047f38abe 0x128c3bb410f8222 0x280438747f78942 0x1bc0b7805318de)) (q (w 0x1fba387c0730e1a 0x1c3c070817100ee 0x1c3e38e817513ae 0x20c218ec31d1769) (w 0xc743ca831d18c6 0x16ec291831e863b 0x200606787ea8a47 0x562378c0370de1))))) (q (q (q (q (w 0x289421845898b12 0xfac3af44318ad6 0x15ee2bd885c9027 0x21722f6ca3d0bd9) (w 0x2e3456b4815954e 0x2a5442e4817840e 0x178e2f1885c9033 0x18d434689a9151d)) (q (w 0x207e06e86b10d4e 0x14f42a783b10ecd 0xb04114854d076a 0x4fc2f482b903e6) (w 0x1b844c18341159e 0x8a618986690c4e 0x56424383cd0bb1 0x8a4316869915f2))) (q (q (w 0x3fc63281491062 0x8a601488dd0952 0x27c21e6c4e11735 0x85c62b81d111f6) (w 0x1ffa243c96304de 0x236c23f8229079a 0x8a633b88cf09c2 0xb5413484330015)) (q (w 0x260c4278158879b 0xf342c6866b0c5e 0x17dc2548c651062 0x11fc33b8cf10626) (w 0x8a446784e111b6 0xc4e56388308453 0x1e8c07f83230e41 0x157c39e87ff0d4a)))) (q (q (q (w 0x233c27083b911b6 0x3fc1918716879b 0x1b043ec87330f32 0x13841dc88db079a) (w 0x121c2b040ff919e 0x233c1dc84e101f6 0x8a45dc432381fe 0x3fe19180ff0772)) (q (w 0x1f9c3ec823f0f51 0x2d645e542298ac6 0x268a097c24b025e 0x23fa191c4e11222) (w 0x31a21e6c4fd18e6 0x25b464c848785aa 0x31cc27084e30bee 0x167c1e6454f89fa))) (q (q (w 0x269c2b3454f8a9e 0xab42a784fd0bee 0x17dc00382de855b 0x31a2003c4e309ca) (w 0x5ea027c1cb009e 0x19a4467862d0ac2 0x18446d82d1067e 0x13941dc8377005e)) (q (w 0x13c27188dd09c2 0x5342d78131016e 0x16d421a808104ee 0x7f4101896d16ea) (w 0xab419a8007040a 0x139427183cd06c2 0x13f4639850109f6 0x153c4a984e10572))))))) (q (q (q (q (q (q (w 0x1bf2017c3b90bee 0x235c2b1875100ca 0xe3c4608831009f 0x138c10281fd16ea) (w 0xbc15c84fd09ca 0x91c026807c80cb 0x834272840f0492 0x13c2ec8750809b)) (q (w 0x134418856311ba 0xbc03282df000e 0x13f463984e509c6 0x8c41a540078572) (w 0x1ea44d08732805f 0x1d443f387170f32 0x4bc0288548809b 0xcac02685631062))) (q (q (w 0x2824017834b0472 0xee4270885d18e6 0xdc27284fd0a02 0x2d64005854f000e) (w 0x1e28084e1000e 0x1a027c4e10015 0x3fc191400787d6 0xfac1ef89a7029a)) (q (w 0xb6c14a82930522 0x13942fb800703aa 0x1e28084fd09f6 0x17741e6859f0acd) (w 0x17dc27e85df0aca 0xf040a64007800e 0x146149829102a6 0x1c2a032c6ef0de5)))) (q (q (q (w 0x1960328197030a 0x7640e981d7009d 0x2cc4a8404f91fe 0x53414c8437082a) (w 0x2061b081d50186 0x3024381825b12f5 0x157c1a688db0f46 0xaa439040b790ba)) (q (w 0x2dc15c840b0292 0x160408580070a02 0x237442e84e50abe 0xb5436140b789c6) (w 0x139407f834d0696 0x30e28083b909c2 0x4be0c282c10fc5 0x20c4098c4e105a9))) (q (q (w 0x4bc46d414d8ac6 0x14042af834d0f46 0x9d43c3412f8b02 0x15a4125853f0012) (w 0x2fb410281fd166e 0xee427285f700a2 0xd94003850109f6 0x4bc3814153809e)) (q (w 0x30c0a681530292 0x158c2af8831016e 0xd3413240b7800e 0x1384632883102a6) (w 0x4be2c0850109ca 0x17843de878502b1 0x136c097414d91be 0x4bc0618c68825f))))) (q (q (q (q (w 0x23743cc80dd029a 0x160408580b709c6 0x1c5a061c4e5000e 0x30c42e81010a0a) (w 0xee405b87e50f32 0x33c427188dd000e 0x2de1dc8bb909c2 0x232445384411159)) (q (w 0x1c82061c62f0c62 0x236c0c287e3059a 0x160400381490e06 0x157c4cf80b7006e) (w 0x4be270855f0ffe 0x92c15c80610f11 0x2fca0a6c3b103c2 0x2244399808105aa))) (q (q (w 0x13f427d885d07ea 0x1f9427188dd0a02 0x8fc418814d000e 0x139401b88df0f7a) (w 0x2dc270812f0fb2 0x2060278581133e 0x162c4f686750565 0x2c2d3826900a2)) (q (w 0x53404080ff0262 0x237c3de823f1062 0x13842fb812f0fb2 0x140427d84e509c6) (w 0x2dc01b8581009e 0x13e1dc8bb9133e 0x1b2a028cb4d0df9 0x1db415f862d0cd2)))) (q (q (q (w 0x1b2439088db02fe 0x13c280840b0f46 0x138c5cb805111ba 0x13942b188310abe) (w 0x18448540518b02 0x2584040c91f0cd2 0x1b2446f85e10f7a 0x13c0038501042e)) (q (w 0x13943a884e311ba 0x31a402887df0f32 0x17d444f895480a3 0x9bc1cf86950db6) (w 0xb3415480b790ba 0x1ef438b812f81a2 0x1f9c3ec87d70fca 0xee427084e50ea2))) (q (q (w 0xdc027800709c6 0xdc46d413180a2 0x5240978720829b 0x1440a6804f0abe) (w 0x2072027c131000e 0x534032804f15da 0xee4271800700a2 0x13e27188dd09ca)) (q (w 0x19c437836f0ffd 0x200c37f871b08c6 0x534032804f0fd2 0x1c27284e309c2) (w 0x1e2c0813100a2 0x13e085830905d9 0x2ed2003c3eb000d 0x102c15340518602)))))) (q (q (q (q (q (w 0x305c46e82570f46 0x6fc17383ab158e 0x9c48c81dd074a 0x127c5da891f048e) (w 0xeec5dc854d0bd2 0x24445b0854516aa 0x14410b86e90cb2 0x1462af85631062)) (q (w 0x24641d282e70c71 0x9c5da8b550776 0x4c610b8247123e 0x95c3d189650e41) (w 0x2ed41738ac712c6 0x157c10b891f00c2 0x5220a9c5631062 0x1e8c31d885f085a))) (q (q (w 0x2b1c4b182570b0a 0x4c45f1824703ba 0x158c418855f042e 0x1eac414853882f7) (w 0x2cc40b833903a2 0x5ec3bd88711402 0x9c5da833b02a6 0x20c410b8247123e)) (q (w 0x9b442140b38ac6 0x8ec0e288570b82 0x8dc431853908fe 0x2cc0e782390642) (w 0x247c12380270262 0xcec32c866f176a 0x1442b18831042e 0x1d6c5dc405182aa)))) (q (q (q (w 0x111a059c3010612 0x4c60f9825b0576 0x5741e783c91309 0x54e068845f0b96) (w 0x157c46e8cd10e42 0x40416b8b3282f7 0x4046598b32830b 0x72e2df885c8203)) (q (w 0x21720e9c5b910b9 0x9ac42e41d784d2 0x7862d0885c83b3 0x21720f9c58b10b9) (w 0x160c42e420d90ae 0x8e62c2885c846f 0x217211dc56f04f1 0x100442e423f8b3a))) (q (q (w 0x9a6202885c84cb 0x2172135c56f0821 0x15bc2e2426d881a 0x9be137885c84eb) (w 0x217213bc59f10b9 0x9c442e427384e6 0x9e62b7893484e3 0x2172149c63f10b9)) (q (w 0x212442e429589ba 0xab64f0885c8533 0x217215dc78710b9 0x15bc4a942df9302) (w 0xc8e534885c8643 0x27fa195c56f1491 0x298442e433b8ade 0xdde2b78a6a86cb))))) (q (q (q (q (w 0x21721cfc56f14a5 0x15bc07943a590ce 0xec6543885c81e7 0x21721e6ca7d10b9) (w 0xe3442e440197be 0x101664d885c871b 0x15a205c56f1701 0x15bc20140578ade)) (q (w 0xbee2b782fa8807 0x2172206c56f0825 0x15bc1ba404b8096 0x103e2b7895a86eb) (w 0x2172208c96310b9 0x15bc53244139932 0xf0e1e1885c882b 0x217221ac8cd10b9))) (q (q (w 0x15bc47944378a3a 0x111e226885c8883 0x28fa0b1c16310b9 0x5e442e444d8ade) (w 0x110e221885c82f3 0x217226ec57710b9 0xb442e40298052 0x13ee320885c805b)) (q (w 0x1b9227ec56f0d99 0x18e442e45018ade 0xef61de885c8a0b 0x217228ec56f1055) (w 0x15bc30142af855e 0x159631b885c8a9f 0x21721c5c38b10b9 0x3fc42e45678bda)))) (q (q (q (w 0x6162b7818481ff 0x1142080c56f0201 0x1ec39a445189d6 0x15de0d08ba48adf) (w 0xc50c8513169d 0x160e2758b45024e 0x161610b811f1401 0x161415e83450a09)) (q (w 0xeac5b484de8b17 0x6fc5798b4f0ada 0x295412382bd0352 0x15141dd85210d92) (w 0x2bf42c28a3b0b16 0xdc2c184eb042e 0x7140938b4e8a43 0x16160918583023e))) (q (q (w 0x160c10b844d0a09 0x2c0a2c5c29d0b0a 0x51c1a28b65123a 0x144c2fc458d8756) (w 0x2c44290858d169e 0x161417f80b109d6 0x3842f182170b16 0x2d1c3b445138b16)) (q (w 0x148460b8ad88a43 0xaf42c285830a26 0x144e2d286b2857b 0x1c3203cc07915c9) (w 0x230c0df4521832e 0x255a2c1c4eb168a 0x66c3f54585905a 0x16360398cd68b17)))))))) (q (q (q (q (q (q (q (w 0x17922cec82312e5 0x12d62c88665096a 0xf061b383c10151 0x10bc078808715ed) (w 0x5b41e0836108da 0x12fc048850b0e4a 0x21e0d184e5022a 0x1af2048c0770495)) (q (w 0xc0419f40f182ea 0xf061e984f086c3 0x31a2218c55d0861 0xa742ae85690e7e) (w 0x1d143a544318862 0x1cbc3d687af19c6 0x2d9441844f191ba 0x167e41785cc8abb))) (q (q (w 0x16862f087e50f7a 0xd2a2cfc2c10b3d 0x275c3ab45a58652 0x1af42dac0ab0b4f) (w 0x1d022dcc90502ea 0x16fe39b872f0b92 0x5dc38985d50e35 0x21cc23c84550b7e)) (q (w 0xee42d7817507ce 0x2ac01b8ad91002 0x55423f831d11ba 0x2ac25e849f112a) (w 0x2d74224447982aa 0x1324266855308f2 0x5540ba85af0156 0x2ac26885b88157)))) (q (q (q (w 0x162c66840ab82aa 0xd9a268c4d108f3 0x3c426887c50656 0x3c626a84c709a6) (w 0x1c9c58a80730edd 0x1c7c3be432b89d6 0x13ac0ba873502e2 0x134e5d2879489a3)) (q (w 0x180226ac0e11609 0x2e843e145538336 0x1caa2a9c7eb0aa6 0x16e603b87330ac6) (w 0x1dc2dc818d0fdd 0xe645ae8175011e 0x154c23f84250312 0x236c21288950322))) (q (q (w 0x62607885530992 0x35c47b80f50ba9 0x5d42d243998206 0x2fa41f1805e884b) (w 0x63c39d8175084a 0x169c4b8835d06b6 0x62405580f10a5e 0x1dc2b1836286b7)) (q (w 0x5d40708171197e 0x80c57a44c989d6 0x10945f482038116 0x19ec037816f0092) (w 0x5d427580730992 0x2bd2212c18f12e2 0x1a5432d8be10572 0x2c6c06b872f153a))))) (q (q (q (q (w 0x1cdc21288dd063a 0x63c39d835b1162 0x14bc2d3803715b2 0xd6e0c480ab01e2) (w 0x1d921f4c3e900bd 0x22c426283e90b4a 0x1ebc1cc87f90982 0x127c0ba88dd063a)) (q (w 0x169c4b8803715b2 0x1ce440381890156 0xe66078852f06b6 0x1cc49288c70ef9) (w 0xd1457843e989d6 0x5c45888077043a 0x1cc4b884d50efa 0x152210ec3e909d6))) (q (q (w 0x2a4c0b780530aa2 0xe64275821d00de 0x14bc2d3817506b6 0x14e0c480ab01e2) (w 0x147a10ec4eb0e1d 0x40c350834b0c1e 0xf02081c3f5157a 0x2d6402f887f16f6)) (q (w 0xca44998be90cc6 0xdc56c81750602 0x3074632836280bf 0x13a41a5805f01f6) (w 0x40c38d84c1098a 0x87446e831d0e26 0x25c4029871d0e12 0xdc56c849f02ea)))) (q (q (q (w 0x2ac078852f0b4e 0x300c60040538312 0x14e078852f00a6 0xf3411f844b10f5) (w 0xa6a02fc55103a6 0x13ac03940ab8802 0x3c65c188be80e7 0x17c2017c02f17d5)) (q (w 0x1f92081c5ab0652 0x24ec54f41018202 0x1a7434c88a70d4e 0xf141e588b28313) (w 0x6261fa81890906 0x6220e9c611049d 0x96c122421d894a 0x8fe22a8ad9153a))) (q (q (w 0x13da122cb7d0fb5 0xb0419f424f8ca6 0xb444a387cc8537 0xd8e2a2883086b7) (w 0x1a6a075c0eb0a01 0x1e9a1ccc8270216 0x13fa1adc35b05a2 0x81453943c1972e)) (q (w 0xd9e5cb8366878b 0x252a1e6cb971129 0x2e5c47f43e9972e 0x365cb800c884b) (w 0x295a241cb970d05 0x2e5c54844c1972e 0x13265cb8a46898b 0xcea27fcb9714e1)))))) (q (q (q (q (q (w 0x2e5c50f433b972e 0x147e5cb86d08a03 0x2dca2a4cb9715f5 0x2e5c3c045a5972e) (w 0xe365cb838c8b4f 0x10122d5cb9717d5 0x2e5c2e94405972e 0x16fe5cb8bc28b73)) (q (w 0x23122e0cb9715a1 0x2e5c1f145c5972e 0x17265cb88be87c7 0x16a2209cb970825) (w 0x2e5c18f45a9972e 0xf0e5cb83c2863f 0x77a2e5cb971331 0x2e5c22441df972e))) (q (q (w 0x174e5cb88448893 0xa122eacb970d91 0x2e5c66c4285972e 0x1c65cb80708bb3) (w 0xbca155cb970555 0x2e5c20342f3972e 0x177e5cb8614880f 0x12ea2f1cb970f65)) (q (w 0x2e5c2a744bb972e 0x17b65cb87528a9f 0x2ca23bcb9708ed 0x2e5c20440b3972e) (w 0xe2e5cb838a8813 0x30ea2f8cb970eb5 0x2e5c0434601972e 0x17e5cb805e810f)))) (q (q (q (w 0xba078cb9701e1 0x35c3ba402f972e 0x2f444b782488c07 0x3dc30680f88c23) (w 0x2dc441843ad875a 0x18562dd8a2e8c1b 0x17c20dbc1f1036d 0x167a313c29b0602)) (q (w 0x14c41808501148a 0x15442b485f1185a 0x1f4c2af87ce8a03 0x12f422585a48c6f) (w 0x10d2225c35d09c2 0x16dc3f64435898a 0xd5c09481be8b6f 0x1f0a094c1e71252))) (q (q (w 0x15aa1abc80d063a 0x138c1e0463987c6 0x18fe01484ec8783 0x16aa11dc28f0475) (w 0xd2c29c895f0462 0x14e2118c03716b2 0x1adc2fc820905ba 0x33c01b80fd061a)) (q (w 0x2ed416e83fe851f 0xa3c4cf830d8bf2 0x1c0c390873d00ce 0x157c5dc88cf0f46) (w 0xf0a033c503006e 0xb742aa82570576 0x22dc2708007051a 0x17e413e80cf062a))))) (q (q (q (q (w 0x1ea438b87990e66 0xc340268bb9119e 0x5d401b850300ce 0x19e0d781b10352) (w 0x5620bec1cf02f9 0x9a41b3427d92fe 0x111c2ee853515d2 0x17dc0f082910f1a)) (q (w 0xc3c188855884d3 0x3dc15188050612 0x188c32d84351442 0x35c27b86b10ce2) (w 0x1fe438d85a308be 0x1e741e98007077e 0x129c2198b670ad2 0x7b416e85370f82))) (q (q (w 0xa43f487fb0ef2 0x1fe42728754851f 0x1f0438d87830302 0xa3e147817516b2) (w 0x1d3215dc17516b1 0x19438a86fb02fe 0x13942b182ca80cb 0x1e2a186c2bb1062)) (q (w 0x1fac63287910336 0x11ea186c2bb061a 0x23c2ed839304ee 0x2e0c12581ff03fa) (w 0x17dc482809300ee 0x193a047c1750052 0x7fe16588d90abe 0xaec047831189ca)))) (q (q (q (w 0xdec1cd408f861a 0x17045ad80330a76 0x3fc2878065099e 0x5d401484e5000e) (w 0xce2fb896d04ee 0x1dc5c189cb0495 0x23c01989050126 0xce2fb82bb061a)) (q (w 0x1ec0b38819037d 0x23e48f88c1042e 0x13120b3c00716cd 0xa42fb84dd1502) (w 0x91c63442bb82ce 0x8141d285690a7e 0x2d9a186c5d703fa 0xa413b847b0722))) (q (q (w 0xc342fb89ab06f7 0x59c1bd430d82ce 0xc3416c85f70bb6 0x12943e4430d8a6e) (w 0x157c391437b99a2 0x2ee446e837b048a 0x163c0148a6d0a9a 0xaec18685f712da)) (q (w 0xa6147803302ce 0x18dc25184a11385 0xa3e08a85d28067 0x5aa15dc18d0dad) (w 0x1c8c3f8416b833e 0xd9c13b81f2861b 0x14f4512834504e2 0xe8424681e7037e))))))) (q (q (q (q (q (q (w 0x2745b28bb705aa 0x15540e785f710c6 0x6fe1188830813b 0x145a0e7c55f0619) (w 0xb2444642718966 0xb1c162834f0682 0x203c3e384ad060e 0x206c31b85030efe)) (q (w 0x13cc33483d70abe 0x237431686a7165a 0x2ec3b1427789ce 0x157c3da40bb89d2) (w 0x1a9c59680bb04ee 0x157c47142778c5a 0x23743a58973058f 0x2b242a68a1c869f))) (q (q (w 0x12cc59686a90dc6 0x9dc1a783dd0176 0x2ee27388dd09d2 0x1fcc05d855f0e79) (w 0x8244e487148177 0x323c1c7806b006e 0x1c2438580fd131e 0x1ae27384e90e26)) (q (w 0x1ac431a83dd0ae5 0xb1c4c440fd89ee 0x139c274834e84ef 0x1ac431a860f00d6) (w 0x9da163c0bb09ee 0xb1c07e8c6101a2 0x2374274848100d6 0x1ac4307863509ce)))) (q (q (q (w 0x3ca035c0bb09ee 0x84205dcb4f122a 0x3f616c8b750402 0x158c05dc0bb1061) (w 0xc340c44201868a 0x129427784eb0fe2 0x1ffc1a282151772 0x1d7408582b08313)) (q (w 0x8545dc84a50312 0x1ffc1a282010f6a 0x18448f418989de 0x20dc17a4211951e) (w 0x33c0c0892a84ef 0x220c52f42b1857e 0x247c41842c7894a 0xd3e1088830861b))) (q (q (w 0xee422484cd0a15 0x9fc1c1803286f7 0x173c2e884f30e86 0x18c4316882d0d4e) (w 0xe460ac8989115e 0x21c9c6370bfd 0x18dc30240018c6e 0xe8631b86068737)) (q (w 0xd621d2c6370ca1 0x18dc33943598c6e 0xf7631b87768787 0x17ea1ffc6370cfd) (w 0x18dc56644358c6e 0x112631b859a888f 0x2b12246c6370d7d 0x18dc60a44a18c6e))))) (q (q (q (q (w 0x43631b810c894f 0x107a051c6370145 0x18dc113441f8c6e 0x11ae31b846a844f) (w 0x94a22bc63708ad 0x18dc03642538c6e 0x97e31b825e80db 0x1fda1a9c63706a5)) (q (w 0x18dc25a44ad8c6e 0xeb631b83ac896b 0x3fa266c1550ac1 0x139436f40ff89ca) (w 0x13761dc85ca899f 0x177a28bc2bd0add 0x180423b453b89ca 0x54e0c1815288ef))) (q (q (w 0x27021dec4e70779 0xeb2222c0dd088a 0x10d41ee453f8586 0x976151859304ba) (w 0xa6416983a315d1 0x22f406245558646 0x1fa02dc05b035a 0x4dc003805b013a)) (q (w 0xa2c01084e509c2 0xe7c07f8949056e 0x17dc0028025004e 0x161c2094021806e) (w 0xadc1cf828b0042 0x1401380251292 0x138c27080070bee 0x16e0f3824a8043)))) (q (q (q (w 0x84632807f9062 0x1c5c09787e48043 0x31c43f387d70fb2 0x31611e803711ae) (w 0x2d3c423834502f1 0x84632883103ce 0x2d3a010c00309c2 0x3fe0108003124e)) (q (w 0x2cc3c48b211541 0x2ee4467899f0292 0x9ec15c806511b6 0x23742de803703a2) (w 0x15fa097c39f0b86 0x1b9c31a882d10a2 0x19142c885e50dd6 0x233c4cf81490166))) (q (q (w 0x14f42a68bb911b6 0x16f42e18215025e 0x1401b839f068a 0x1ec03a806103ce) (w 0x84149802501fe 0x4be010829281ff 0x4de471855f1655 0xcfc17682b9120d)) (q (w 0xd6c225823482f3 0x197c33481790602 0x4dc0ad862f0c5a 0x9ee4cf88cf006e) (w 0x18b432f866902f1 0x2c8a0adc15b0c5e 0x248c0a883350522 0x30a413582790852)))))) (q (q (q (q (q (w 0x12fc059815b01f6 0x233c4cf864504f6 0xd145168bb700ba 0x170c46d800301fe) (w 0x1401281e7073e 0x18403a807b025e 0x79c1234003806e 0x24ba001c003042e)) (q (w 0xc1254005897a 0x104176400383ce 0x30c41a0402585d6 0x10f45ec84f28083) (w 0x19a4337868d10fe 0x10fc00a83528167 0x18cc34980f9012e 0x33c4ec86590c42))) (q (q (w 0x25c008810c81ff 0x107a04bc03b01f2 0x13dc1c280110946 0x21fc07c80f709e6) (w 0x22bc01d86590c42 0x33c0c18aad0546 0x4408483ac8077 0x56443284f309ee)) (q (w 0x1884319887f01f2 0x265a008c0cf0306 0x98c08484a30ae2 0x186c324843506b2) (w 0x26421080c10c2e 0x3e407b83890026 0x28a04cc27f0306 0x64251838304ba)))) (q (q (q (w 0x219427984f70212 0x188c31686b102b2 0xa9413f80990c3a 0x1b6432c89030ba2) (w 0x60c067803b0022 0x214018401188d2 0x6643904019870a 0x24843f240318e06)) (q (w 0x15b410282e08077 0xc2042c34d12be 0x66437e80318abe 0x28e4af88da8133) (w 0x28c2086c19b11b5 0x83c5ff412f83fa 0x924051810d025e 0x26403b819b02ea))) (q (q (w 0x28e0c7855f0e7a 0x22c0b481451451 0x8e03b80230056 0x257c0fe85a905c1) (w 0xdc0118233069a 0x28c65f87bd00ee 0x8e0cd81750132 0x8c04881990df9)) (q (w 0x233c01180910062 0x1fac011cc690306 0xc610c8c7c8057 0x233a045c5270ae9) (w 0xe04235409989d6 0x13d427983f3074e 0x21fc53f89d30512 0xbc433186330d3e))))) (q (q (q (q (w 0x18ec3cc820904b6 0x99a051c7dd0216 0x28c005884d18a2 0x42c0f2842d0a6e) (w 0xb5460f8b4f133e 0x10e41a28c651062 0x13ac273863f0bee 0x33c42e3809909c6)) (q (w 0x1f5467840a389ce 0xc2447a886d0ae2 0x2d3c46d8209133e 0xb5460f85a915e2) (w 0x319410a88311772 0x26405182b9068a 0x139c27184eb0c7e 0x43606788ae8147))) (q (q (w 0x2ac2097c345029d 0x51616b8bb90abe 0x5120a8c53714ee 0x139c0a8800b125e) (w 0x139c24380a3093e 0x432051c4e319a2 0x96c38b810d8586 0x4320a8c7e50f32)) (q (w 0xf4c503410d84b6 0x101a0adc98b10a6 0x6140ad80610aa2 0x1f9438b8ca3059a) (w 0x18fc65680370f7a 0x264051894318d2 0x10e427584e709c6 0x8540a281e482b7)))) (q (q (q (w 0x5a62af83450ffe 0x2644a1863f02b6 0x56e27584e709c6 0x56c08581930279) (w 0x13ac273809905ca 0xa8c1e4824e82b7 0x1c6c59c82c3155a 0x96c3ce88030172)) (q (w 0xb94085813d0f3a 0x24cc435829a82f3 0x6262af8188831f 0x138c31f894302b6) (w 0x5e40a884eb09ce 0x13ac273863f02b6 0x250c051809909c6 0x26409787a88133))) (q (q (w 0x139c27184eb0c7e 0x13ac097863e8147 0x31a2097c4e709c6 0x4bc41840a38146) (w 0x1c4a051c0a30ac6 0x4be3dc8ca1110e 0x26604c80a3133d 0x28e3e0810b0f4d)) (q (w 0x2644a181830fd5 0x544011870a82a3 0x26627580991286 0x1e520a8c7270b1a) (w 0x4443be84d100f6 0x5443938113022a 0x44e01581750fb6 0x44c0b684d309a9))))))))) (q (q (q (q (q (q (q (q (w 0xac0ba87db0132 0x12410180348227 0x1cc04c806f02de 0x44c39c818b0e02) (w 0xd60ba802b0fd6 0x13540b880771821 0x1ce40c58701006a 0x1fac0ba80990226)) (q (w 0x16fc05440358056 0x151a024c09908da 0xedc28b81c50382 0xfa4043853b077e) (w 0x15dc393803708e2 0x132c21240878132 0x21c26781138a1a 0xc8429140878132))) (q (q (w 0xe2c02986f10b76 0x319441882bd010e 0x133c0ba80990a1a 0xcec0e54053806a) (w 0x11c423680990bf2 0x14c23986f108e6 0xaf401a8175010e 0xc7a01acc651062)) (q (w 0x11cc2dd85ed10e6 0x14e1e080990de2 0x5dc64581fd1181 0x1fac02988cf1412) (w 0x5d41a58291006a 0x1422029c3c109f2 0xf841f383e9079a 0x5d404c805306f6)))) (q (q (q (w 0x26420484c880a7 0x5d402985af010f 0xc6c5da4053806a 0xe1c18b853282b7) (w 0x17342e7852503b6 0x4cc36286d30aea 0x164412d8be10caa 0x1af4161880d09f6)) (q (w 0x1fac0f68cbd1016 0x28c20b7c15b0f5e 0x5bc01b834904b2 0x61c2da8757019e) (w 0xdc56c817500a6 0x31a401a802b0fd6 0x23540cb8c6a8057 0x5c403d87eb1062))) (q (q (w 0xac0ba809900e6 0x62c398403581ce 0x192029c1910df6 0xac032c47f0782) (w 0xd40158905006a 0x5d404c850a806b 0xac0328904819f 0x39e015855280cb)) (q (w 0x546073817502a1 0xac0ba858b0655 0xac049815101ce 0xac02987ea8127) (w 0x3c0cb87ea80a7 0x1c9c01a802b0ede 0x44c264400f82ea 0x44459280470092))))) (q (q (q (q (w 0x14c0ba8099001e 0x264286400f8126 0x2954418404782ea 0x1dcc0e085630093) (w 0xd601a80e100a7 0x16fc46b818d1971 0x2164418802b019e 0xfac3f58047006a)) (q (w 0x3a015c00f0126 0x23201ac09307d6 0x26428683e900b2 0xac01a817500de) (w 0x3e0328093001e 0x14a015ccf31061 0x2640398727162a 0xdfc27b4035833e))) (q (q (w 0x12bc2538457087e 0x14e43f86c6808f 0xf24437405987a6 0x19640f86c7078e) (w 0x7ec256852b0c79 0xbd42e883850026 0x1a9c36980f90c06 0x1a5434686230cb6)) (q (w 0xb0c06b81ab130a 0xa9c47e85e480df 0x52406e820d127e 0x1f9c3cc81dd004e) (w 0xfdc31d88c1085a 0xc0428f8b3710d2 0x2b9c56982570a9a 0x85c48f8ac70a8a)))) (q (q (q (w 0x2852039c2130bee 0x1ea439980ff023a 0x1dc415f892b135e 0x13843ed81830902) (w 0x23604c87d701a2 0x24e1698b6b0bb9 0x70a067c09911b9 0x17dc04940e185c6)) (q (w 0x123c47d85dc8127 0x39e2fb83b103c2 0xb2452f82bb096d 0xe9416286090d46) (w 0x18b41d4866907fe 0x3441cc88270cf2 0x44e0e782448223 0x118c0a4411d8132))) (q (q (w 0x1fac04c88dd02a3 0xfe4110827c82df 0xc24088810b02e3 0x1f1c407899f0efe) (w 0x13bc2fb855f1036 0x5e606880370772 0x1ef418481710221 0x1f743b887e70f52)) (q (w 0x17dc1fa8179027a 0x138427283b909de 0xb4c67880d1006e 0x42c4cf417189c2) (w 0x5e4061897282f3 0x2a061c3f501a2 0x1ef40888b67043e 0x30c3ee87710f52)))))) (q (q (q (q (q (w 0x138400384ef07ea 0xdc270817119e2 0x24e22a80928187 0x4462b1809d1061) (w 0x4440b8c34506a1 0x30c07e80930016 0x47427084550b02 0x33c22c846102de)) (q (w 0xf2c46488ac8127 0x5e44b984450c5e 0x157c3d187ff07ea 0x111429680448187) (w 0xfd412d8c650fc2 0x4f43ec87a90f32 0x11627084e50186 0x17dc10b87ab0369))) (q (q (w 0x11207ecc690187 0x138427288cf0402 0x44608e80cf0126 0x4445b381710015) (w 0x33c049804501fa 0x1c272816f119e 0x1fac22a811d09c2 0x5e447b899e808b)) (q (w 0x136c39b4093893e 0x24c18c841481fb 0xb6c017800b01fa 0xdc5ac837715b2) (w 0x233c0c0817711b6 0x13842fb80f502a2 0x26446e84e50772 0x1c02281750a1e)))) (q (q (q (w 0x1163f5811d08aa 0x104c191828d0885 0x59c632883105aa 0x11542fb84630292) (w 0x26427088dd000e 0x116022811d0fd6 0x89a049c09909d9 0x41c33886350c46)) (q (w 0x3d636389890d62 0x2ee207ec3091541 0x854088c1450dea 0xdc1a2899f11b6) (w 0x53c418411d8292 0x4741a28c65029f 0x54c3b0411d99a2 0x304a0a8c7cb0fca))) (q (q (w 0x1ac42c78671017e 0x2b5c1e986c71066 0xdc2748151059a 0x64309861a817f) (w 0x10fc04d80c1002a 0xd0c07b80f9087a 0x19c4311868d0956 0x1b4c5998833061e)) (q (w 0x164455089af0db6 0xb3405f8bb912ae 0x5601b84e902a2 0x5400cc0d1119d) (w 0x114067811d09d2 0x167200ac14d19a2 0x61204dc7c10146 0x2b6410a82c30312))))) (q (q (q (q (w 0x540228149068a 0x1943f240a399a2 0x2b6205fc7a50ec2 0x13a405f811d8586) (w 0x26400a88dd0146 0x1943d44167808a 0xeb4279416f8f2e 0x188443f801b0d8e)) (q (w 0x1dc432c8657020e 0x2f8412d810d0fba 0x5bc56c80651146 0x28c27480bf071e) (w 0x11404c801511ba 0x164337416f82ce 0x1662a886270ad6 0x2ee455083010119))) (q (q (w 0x2fc0a9879900b2 0x5446e80a309d2 0x2360b380450132 0x4e44f2825701fd) (w 0x1dc43de831d0202 0xb940468ad900ca 0x5446e804502de 0x59c05184810132)) (q (w 0xf1c0298658811b 0x19b2029c8a317c2 0x1642588bb90b0a 0x1d343a38bb481ff) (w 0x20c4029874b01fe 0x2343a487510ac6 0x237402280bf02ce 0x26405184e9071e)))) (q (q (q (w 0xf3c32b4053802a 0xd5a046c8a304b6 0x20b433489570962 0x1ebc10886310c5a) (w 0xb0c2b18831011a 0x1d5c405879f0fb6 0x28c274838f00a6 0x264022801511ba)) (q (w 0x540118cd0802b 0x14e38c8742802b 0x2da046c0150c7d 0xa7c29e40a3859a) (w 0x8542a88c651062 0x3fe088899e816f 0x79c1ca4101816e 0x319414a81631062))) (q (q (w 0x26bc13780c912b2 0x40415780b71772 0x524046814d059a 0x23600a80450132) (w 0x114a05bc1510fe9 0x1a2c1fd84170832 0x17d421f801b0742 0x5743468107020a)) (q (w 0xf4c50381f912e6 0x1f743b887a901ea 0x33c06881530146 0x53446780b7059a) (w 0x264046848109d2 0x334401b8015008a 0x5340cd8cd08037 0x4e4008401b8036))))))) (q (q (q (q (q (q (w 0x1dac3d884f10e96 0x16456c40118f2e 0x6c07f809911ba 0x14a429940598292) (w 0x128c1e184490d76 0x10f4279874307e2 0x20b445386a706fe 0x18c431686af1312)) (q (w 0x1e5c3a488270216 0xb0c16787a10f3a 0x1abc19887a2811b 0x1d24413810b0c62) (w 0x2de046879d0f2e 0x18c41c8882d0485 0x1ba064c8270216 0x18343ae823d065a))) (q (q (w 0x23400880c90eb2 0x14fa008c8dd016e 0x3e415284f30026 0x41c311865b0d4e) (w 0x22ac3a786950d1a 0xcb43ff401383ea 0x1fec3aa87ad0026 0x23405b80110ef2)) (q (w 0x26446e8045071e 0x1be00d811c8023 0x255414383850065 0x3e427987430486) (w 0x188c35386d301ee 0x7d44c286950d1a 0x5941a6403381ae 0xca464980f1040a)))) (q (q (q (w 0xb5410a85f114ee 0x17a41748994811b 0x1b8c2a683cb0546 0x15a43f0865b0d32) (w 0x14a435886a70d52 0x51436a87430a62 0x236c418808d1772 0x35c4cf803318ca)) (q (w 0x2b64678809911ba 0x1140a4801100de 0x4602c801b002a 0x31944188079011d) (w 0x4600880150c7e 0x334200ac0810961 0x182c30140118022 0x844123863103ba))) (q (q (w 0xcb43f04033842e 0x25c09d84f280b3 0x18d431186a701ee 0x21bc00986950d1a) (w 0x16416181f51156 0x2b6403287dd0ee2 0x237402288cf017e 0x44274838f0902)) (q (w 0x8c668801b0132 0x26c3a6401199a2 0x16616688da8037 0x1b6c54e89571009) (w 0xaa43d6406f8d2a 0x6c19f87050612 0x158c06287508037 0x13941dc84e10132))))) (q (q (q (q (w 0x20c425888da8103 0x19c431a801b0102 0x5241dc805900de 0x4427084e5019e) (w 0x1d2a00dc037008a 0xc2441886710962 0x255c55085630db6 0x1d8c3a8874d089e)) (q (w 0x2b6401b801b01a2 0x33c27283b90292 0x4f200dc0450022 0x25cc0ae868d1352) (w 0x233c503845b0146 0x11456c803711b6 0x6427084e5000e 0x33c272801b0292))) (q (q (w 0x1e4c09e40198022 0x25cc0ae868d0422 0x3194503845b1062 0x13940038045119e) (w 0x1ca200dc4e101ae 0x6bc2b68ccf0a62 0x20c40198085133e 0x6c46d88cf18ca)) (q (w 0xa7406b81490586 0x138402280cf0032 0x6600884e5000e 0x139400c803703fd) (w 0x214188401b8022 0x1c00c81750036 0x169a008c7eb0022 0xa641698a810746)))) (q (q (q (w 0x4404c85f70646 0x2642fb85548033 0x11ec47d89128037 0x39c1d88423091e) (w 0x4404c85f703c2 0xdcc223403389c2 0x229c353843f008e 0x114318862d0b32)) (q (w 0x55404940478022 0xb642058c6880b3 0x8a446b406f8bee 0x30f467840819062) (w 0x23740688045133e 0xb54040408d8132 0x20620980590772 0x17dc04680290036))) (q (q (w 0x89a00dc0110132 0x188c15f89730212 0x1dac3d886710c6a 0x30f434a87970f4e) (w 0x89a046c0d1153a 0x41c31086330cd2 0x2f8445786590266 0x1e743d682bf04b6)) (q (w 0x2343bc87fb0f82 0xafc151408d81a2 0xfbc0f9825715b2 0x17dc30588a7087a) (w 0x23e00881e1008a 0xafc184866d067d 0x236c5dc899f011e 0x34402c83b915b2)))))) (q (q (q (q (q (w 0x26446e801b011a 0x2340148081008a 0x2642fb88dd0036 0x3b200dc011008a) (w 0xaca040c099039a 0x20c41698b4f0fa2 0xd145b38c650016 0x4404c85f70556)) (q (w 0x2572003c3b9000e 0x1c04080e105aa 0x442fb80590042 0x2ea003c01b02aa) (w 0x6c003834518ca 0x2b1c62f80c2800f 0x2e04c81d90762 0x20c400582d50825))) (q (q (w 0x6c003802918ca 0x1e00880990bee 0x20c3a7837300d9 0x15042b5891707a6) (w 0x41c082849b02ba 0x82413e80fb008e 0x1f843b887dd01a2 0x1c45dc830918ca)) (q (w 0x33440a98345145a 0x236c04c88dd09c2 0x108c21582d3000e 0x952005c0110b5a) (w 0xf6c32382210592 0x11c2cc84a104fa 0x57443b808306da 0x924030807d10de)))) (q (q (q (w 0x14d41b3800b18a2 0x1f740688155008a 0x20c449487e10ee2 0x1c45dc830918ca) (w 0x33440a98345145a 0x236c04c88dd09c2 0x10b400882d3000e 0x2fcc00885f705a6)) (q (w 0x267c158879900de 0x28b40388bb906a2 0x33440a98011068a 0x236c04c88dd09c2) (w 0x12445aa400b800e 0x20c4494800b00e6 0xd1446d8c6502a6 0x138404c88dd19a2))) (q (q (w 0x9b465b400b800e 0x17dc14c81d717ca 0x6e0ea80110132 0x1e64047866d181d) (w 0x55400884430036 0x10cc5f9401b81a2 0x866328831013a 0x2d9c0ae80610b89)) (q (w 0x3d433483d30c5a 0x843cc82bf181e 0x34402283090036 0x1dc43ee8c651062) (w 0x33440a9805f1772 0x4404c88dd09c2 0x1e6415f80148037 0x6c3d480330042))))) (q (q (q (q (w 0x236c63281531062 0x138400588dd19a2 0x1e0088099000e 0x2e2af821d0ffd) (w 0x10d412f82e90455 0x35429680430af2 0x222c2428681019a 0x1f841fa8a9d153e)) (q (w 0x13f4005877118fe 0x1a6437686e30506 0x1a9c35486710d1a 0x5145dc84f30d62) (w 0x13942748cd1042a 0x11446788dd11b6 0x5604c8345000e 0x78404c855b04d1))) (q (q (w 0x22a45bb401b9556 0x78404c85f70036 0x35c56c401b8022 0x51427986ab011e) (w 0xb5420280190036 0x13a44188cd10052 0x237446d8c6509ca 0x440228099119e)) (q (w 0x236a003c015000e 0x334427288cf0302 0x40a003c0070046 0x4404c85f705b6) (w 0x35c34887d8802b 0x2b645dc800b028a 0x2374022801519a2 0x2e04c8007006e)))) (q (q (q (w 0x319416e819d1061 0x1c01b80110016 0xc9c035804c8017 0x16a45ff8217068e) (w 0xb744188b650a72 0x13a46328cd10a06 0x4402283450016 0xd1a005c007006e)) (q (w 0x10dc16d8a8104d2 0x5f200ac0110132 0x104c6348019806e 0x2642fb8029002a) (w 0x5600580070022 0x23a423d826503e5 0x2ffc21b81e1012a 0x319416e883102fa))) (q (q (w 0x2642fb800b002a 0x2e00380370022 0x319441880670461 0x2c00380110bee) (w 0x5663281be8017 0x1c00581750022 0x2e00c8830800f 0x4c2003c0070fd5)) (q (w 0x3744c64011867a 0x8613b884a8037 0x236a011c6ad05e9 0x1c149402980a2) (w 0x10e184818e8067 0x1f943cc821b0fcd 0x17e2022c7bd0f52 0xc140e44047800e)))))))) (q (q (q (q (q (q (w 0x10d41cd82510c9a 0x1660aa82ca80a3 0x17e1ea84af09e9 0xd9c2f184270a91) (w 0x1c20185f1185a 0x14cc25086ba80cf 0x2ca4441862680d7 0x17cc24f84c70e5a)) (q (w 0x1b62a88301060e 0x167c23381f700d5 0x1ae2c88aa111ea 0x1a41eb836b07a1) (w 0x76c35a839b0942 0x12641f7839d0af2 0x1a6003849f092e 0x107411283d70919))) (q (q (w 0x22642f382fd09ea 0x21fc175805f00d2 0x197434386ed0dc6 0x19bc07d8107020a) (w 0x298c02086690cd6 0x2372020c30904b6 0x4b4033405f871a 0x5546688149003e)) (q (w 0x2d6c0e04069800e 0x15ac66e83ed0232 0x24bc1ae84270b56 0x1a426384411246) (w 0xc45b2891d0806 0x1c1a280570aa2 0xcca034c5b115b2 0xf8c245812d052e)))) (q (q (q (w 0x2b5c03385f1122e 0x155c0aa854f0aa2 0x15c01880690862 0xd142a88543042a) (w 0xc428081488063 0x170c075403180d2 0x1a6003801f00cf 0x23740348ae30089)) (q (w 0x1bac160845d0ce2 0x20c433288f510f2 0xc240a4859118ca 0x2a82037c99f1772) (w 0x23740bd845d0f7e 0x31944188cd100d2 0x1a64cf8bb90612 0x1e8c02082c100d5))) (q (q (w 0xc242af880f0efe 0x14ac099885e80d7 0x1e642d0866904b6 0x1a403580450fc2) (w 0x1644184806f028a 0x267c5dc814919a2 0x112c57040318062 0x8642a882350be6)) (q (w 0x268c0a08cdc808b 0x11042838333084e 0x1142978923125e 0x103c5b284c509ba) (w 0x154402b891d10ea 0x2ee40038031068a 0x8d449c8332808b 0x1faa002c44b000a))))) (q (q (q (q (w 0x42c25a4069859a 0x6cc2468139045a 0x141c2e683eb070e 0x142432e86e3105a) (w 0x127c20d85190766 0x1154334866b0cda 0x3f452f88f50926 0x1644277815500d2)) (q (w 0x5244cf80070612 0xc646d80450062 0x17a022c3810919 0x14202fc0c701ba) (w 0x14044df405180c6 0x10c42a885f10a7a 0x16e2b2805a80c7 0x20c2034c3bd15ad))) (q (q (w 0x14642f2406b80ea 0xab42d240718a36 0x2b62039c0070a5e 0x24bc2f983330a02) (w 0x1782025c5510096 0x2dda03ac2c115c6 0x1ac42c7867106c2 0x15ac1e98a971066)) (q (w 0x12c46e845d00ea 0xcc668855101de 0x14437b404b8062 0x36406d86710ece) (w 0x262c358851b01ba 0xf4c54b88331312 0x16e2028c45d0ad6 0x1cc21284ff072e)))) (q (q (q (w 0x12c039c551055a 0x12e5dc81490062 0x144040c0fb0165 0x1a446e80ab08ba) (w 0x334431c806d067e 0x1d42a8807305be 0x12c4cf81490066 0x12e5dc80070062)) (q (w 0x82c0e3880104c1 0xe4c00086430c96 0xbbc0dd809f007a 0x19a400b865d009e) (w 0x1d452f87890d9e 0x3194678810b0526 0x12c18480310292 0x94a000c007133e))) (q (q (w 0x21fc0508a970d12 0x19a433785950d1a 0x277c52f889b0a52 0x1f843ee87bf0dfa) (w 0x2b7c02d88dd02f6 0xc2400f87b7005a 0x5e0038cd10902 0x2ac22e808107b5)) (q (w 0x1d452f840111ba 0x5241848cd1002e 0xc44cf804b0002 0x18a200bcc69000e) (w 0x6b424b8c0907de 0x3ec09b85d3097e 0x1a3405583db02ba 0x100433488dd0c5a)))))) (q (q (q (q (q (w 0x524149807514be 0x44cf804b0612 0x1c00b81550062 0x1fcc02c400191b6) (w 0x646d80010302 0x26b200bc0071569 0xb600383fd08de 0x245a018c4750bdd)) (q (w 0x174a01ec5510aae 0x15f43f2404b835e 0x1662c8883a80a3 0x16e401871b100a) (w 0x27ca034c591025d 0x13dc08586b10172 0x12a4289406d9316 0xa04111830a80eb))) (q (q (w 0xbc4244803f03de 0x23240af8be11266 0x145431a865b0c1e 0x2a7454d86950d1e) (w 0x237406e8455047e 0x42c56c825b001e 0x1be40bf8712807f 0x20e200838e8103)) (q (w 0x3ec01b805f0171 0x2fd403e824880bf 0xc9c4e38bff0a82 0x16a446e834708be) (w 0x2ee402c81490c2a 0x4dc48b803d0fd6 0x200407d801902aa 0x1c1a28929145a)))) (q (q (q (w 0x16a43fe834680fb 0x17c2046c5bb06ea 0x183c308408f865e 0x1b427b80610d62) (w 0x1ff422f8b6707a6 0x16a4046834711ba 0x133438d808f00b6 0x200412d8019006e)) (q (w 0x1640a4405b8216 0x28c404785a91772 0x16c03e81370fd6 0x16600c81551002) (w 0x1f743b8832d0025 0x117c16180650fc2 0x72c46e87eb0292 0x1642fc805f102a))) (q (q (w 0x1622009c0070216 0x18ea02cc0131002 0x15ac2b684950a82 0x10ec1e9849f07de) (w 0x52422e8a9705ea 0x20540038155006e 0x1c2fc81cb11ba 0x2a5c63d814480b7)) (q (w 0x16c67881490042 0x18b43538631114e 0x17e40e588dd1382 0x1c0098059102a) (w 0x86104827c8027 0x4c02cc03715b1 0x26ca009ccd118d2 0x4c0c18155186a))))) (w 0x15ec01e401399a2 0x17e42f886390bc6 0xf6003855105be 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(1,123707340480647),(2,76473708689116180805795996),(3,223),(4,86871284777103),(5,12953428014),(6,98967590600851),(7,1761313),(8,6368961371981203983421693099384878),(9,1008912431885803551),(10,16711688352),(11,2039991),(12,12953444525),(13,93695994163116321102151711),(15,999899731583770721),(16,51683792663544214646374422),(17,309521583812322030925807845408),(18,1414163272303001611),(20,1927646206180843551),(21,93468220284974),(22,9187586554626643239112),(23,869293695605997728),(24,9298280544711189536883),(25,1499250),(26,118208171581585),(27,1581239),(28,1851597),(29,136344676802615),(30,139103255093362),(31,537320987417808501891636928543),(32,163886674854612830829923349399139887857241776999104543),(33,309521584070432314625576140826),(34,4021791074620443033644),(35,246),(36,93469159858222),(37,1013430325634900122),(38,76169189644259062029639758),(39,94905288935630121780789279),(40,136345415245902),(41,309514329630174497402702463008),(42,121510666264731),(43,9335169518261918613619),(44,1581110),(49,626472620363605986467763380256),(51,7932937721842857205875),(52,41209840707040255341293321013225250848),(53,79724190687278),(55,5111781296415008543715967264890912),(56,208915598712892),(57,16980385906),(58,4612095891077415190557),(60,11745353867),(63,100614844506158),(64,837748699420696607),(65,986388384556400663),(66,1117007069750673568),(67,123709487841437),(69,111829918476949987696984103),(72,96218408804497),(80,846853145309220565352855535686),(82,2028471242300489109506482273075206),(84,549711876184927797274760921228),(87,950353539753918598),(88,103366643761299),(94,126034796605192810220724249),(111,824252750724522122),(113,120410953146515),(121,6899902034917157068915),(126,309521584070535900715809177632),(134,299616248301339463385859964953),(135,770202957992124550),(137,15034138713),(141,1022419930287661190),(146,8080642278820653785222),(148,8338914712451731021991),(149,999919527893885067),(153,3383607),(155,102265185861659),(161,37783396492986988307562525),(162,138553095626845),(164,2031736),(165,5010312311616464759896681164701834),(167,124259445202990),(171,2089306092920087586909012038434833),(173,106115422871709),(180,65890700357026839930331162),(181,67101249760374973569048718),(190,12215247021),(200,85771571175457),(202,1117014765660586081),(211,1139534415279677597),(213,12618117929805699014681),(219,3874275662226503557126),(222,106390084357094681826557981),(223,136902150979630),(224,94018043199622),(225,842273747645841542),(229,16577650802),(233,2535600816705977789725482202652727),(236,102816485367922),(239,9187586552977107288248),(244,106394769987741230205435936),(245,100066833784966),(250,12618009843414642122777),(259,139101778436271),(266,16980394202),(269,96718677800160054364004384),(280,136902151102624),(283,135804921471090),(284,135804921208946),(285,9335043393282626437235),(288,3288653839),(294,788210208669253766),(306,120410819158130),(312,309521584070576445756839034909),(313,102816350888050),(314,1117028511636701299),(318,18136064199188913963876374),(322,1121520016703488200),(327,1013430323420323997),(333,11806461178467179749408),(336,11437499272096421175334),(344,37783174906860529969782809),(346,554661819595834264948295598105),(350,118210050777247),(355,309514329630138468605683499040),(360,1135009371148263485),(363,1135026959375114318),(371,986392234793754779),(377,123709286875305),(378,12987052816778924843040),(379,11745239179),(381,74357129242571347149774963),(385,136905775481002),(389,30225064158939170161885194),(390,12550520878),(393,102816283836462),(394,37781108803955435071840278),(402,11409670190),(418,1859699),(423,86445095576572960602062879),(426,1121520016703504584),(431,15570919595),(433,129757540212782),(434,8191345281052122964082),(435,14228750536),(442,1121531560098865267),(446,9799024774),(463,74355800919345115539062899),(464,1841990940500246534),(469,990912328974688403),(477,15168282794),(482,13758832809),(494,1747451636638908488),(497,14228791441),(511,1837523629186318408),(512,14698602610),(516,1013431976781414557),(518,609133602755144479699985547379),(520,842273747041992818),(530,15101231313),(536,16979959863),(550,6899902032168378056819),(552,9076770979995400265878),(571,1121520017172856989),(572,15032918049),(574,139104865689814),(577,9335174027361318961352),(585,37783211994006760236449824),(605,136904298946720),(608,136903762043084),(610,16980320460),(615,1013430876934512799),(619,837755300987322429),(620,74961333740315296645193758),(622,139103322177696),(637,1761394),(641,16980582593),(642,6899870498173819601010),(648,1008911880251736097),(649,37782326473739374294351901),(651,8043748796171866595463),(654,950359589014364275),(655,98968060395688),(656,5387070839943407607825),(665,1621353597059530792),(668,100067303571624),(681,123158188490785),(686,15168020526),(691,9335165020162131050610),(701,135806129561714),(705,64986219916900675764797586),(708,477879613958434222971333853206),(709,6510092321),(719,36574286156377732552253472),(724,1121502422503907500),(729,1135026963334570077),(731,4237620758467613838740568924691081802153418784),(736,123709890822301),(740,810744151738220686),(746,106115422871712),(748,123709890978001),(759,9298280544711256645747),(766,13651153631026661179442),(769,11437526309087280939033),(773,3449143),(778,16711901399),(780,3219733),(783,3449113),(786,11141234734),(787,11807055684404653776928),(789,3514653),(790,3383583),(793,3514655),(797,128105319882922),(814,3383611),(819,986376289995956359),(827,1277980),(830,1116972981198831736),(834,1008911880251637793),(836,3187027),(838,3383639),(843,869290946021449873),(857,11585118278274758623261),(859,18136064199188363872485390),(865,9298010295746184970396),(878,1810637),(881,3416445),(886,3383667),(888,9298276011972557537436),(899,76169411027715291604025498),(904,16712130787),(915,968361891486474387),(922,65894390138245978464043143),(943,123709957996704),(951,864771402066083904),(958,1008886590141939808),(967,136354475024473),(973,1117010367546597430),(1013,24),(1017,647192),(1024,3691241495),(1032,1135030266232520905),(1033,123709957603473),(1034,16711925874),(1042,129755325472928),(1046,3449209),(1048,1425454),(1061,86441553801713007995387935),(1076,139103389049007),(1087,3514721),(1092,309517654397557380915957006361),(1095,2580767),(1096,37783396492986989851140125),(1107,3449175),(1114,309521583664748076135027572765),(1123,986406526632845459),(1127,1294366),(1133,1572928),(1134,1753174),(1136,12617998382),(1141,1135030266030686301),(1144,6899870506971053555846),(1148,135797337276502),(1154,123158188507169),(1158,9298028310144627318940),(1159,135797739798606),(1162,15167873163),(1163,129757406134416),(1164,15167774859),(1166,16980394154),(1169,16980541660),(1172,124259512213643),(1173,309519768837001462063827255318),(1174,8191345281055680061587),(1182,1013416029702013078),(1184,9076798001593969721487),(1194,13872496542762007986201),(1199,12953493664),(1229,8191142586633432514695),(1231,1523770),(1240,12550758446),(1242,114362162684064),(1267,1933417),(1280,96218677207186),(1294,1933393),(1302,15168397517),(1320,986391134476779675),(1326,123709823377553),(1329,11806479192865622065184),(1351,10551929453568162258958),(1355,12987052816778589241376),(1360,309521584070535900715876286496),(1377,37783211921949165929889821),(1380,14020088505352482938909),(1385,102816485294234),(1386,29319808829438023770046493),(1387,2072784),(1388,1490998),(1395,103366643802266),(1409,9298023808193931870364),(1411,98416425255046),(1415,76169447916705336953929884),(1435,101716571013289),(1438,833265998367113375),(1441,788217355763310608),(1447,1017933375103950986),(1459,16711811241),(1460,123159598211216),(1467,16980541628),(1469,136354475982937),(1487,8191178615430451536019),(1490,8191142586633432572043),(1500,2064508),(1504,2031789),(1534,11744403495),(1535,98967791960232),(1550,8191142586633432547473),(1557,777520042879117319142489129015),(1558,2072777),(1561,16980058281),(1578,871585959133831136440144814112),(1586,47),(1588,174),(1602,113643491624268673533354039),(1609,1139535513248047272),(1614,986399930166952070),(1636,124258371461259),(1640,1835104),(1645,981871589849776161),(1647,981870487519322139),(1650,117655865180249),(1656,1785946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x20a009c013133d 0x2b6202dc155006e 0x4da02fc0371002 0x55400980fb0096) (w 0x1942c48ad880cb 0x17e01b899f00be 0xd2c50083010041 0x6bc25f804b06ca)) (q (w 0x14a40d5404b800e 0x1c5c01d80510ba2 0x9f201dc1490fc2 0x1c8426b860317fa) (w 0x3194418803b0abe 0x18c4453860b105a 0x55a028c14902b2 0x1bdc3d187990f36))) (q (q (w 0x12c37881b100a2 0x205446e80731772 0x319403288310802 0xdc02f805b133e) (w 0x432025c0070026 0x11dc67881490216 0x1cf202dc007035e 0x1342af8bb9062a)) (q (w 0x55440087eb00b6 0xd1410a80370026 0x2b644cf825b0096 0x8459b404d806e) (w 0xd341a58bff0602 0x6bc028402192be 0x23745dc80dd0042 0x6440a81cb00e6)))) (q (q (q (w 0x33c4418810b0bf2 0x12c009899f18ca 0xdc56c8007009a 0x12ec13a85f88043) (w 0x8400781750026 0x2c3a025c007006e 0x64284834d0812 0x31946788831007e)) (q (w 0xd140258215133e 0xdc01081750026 0xd7c24a403f800e 0x17641028b3704ca) (w 0xd344af8bff084a 0x12ec01b8019010a 0x1c01081750026 0x13600388128097))) (q (q (w 0xfe01f804b18d1 0x82408580610d6d 0x7f459b8cdb0496 0x257c1a58bff0602) (w 0x55400c8081069a 0x2b6400788dd01ba 0x5d4026803f006e 0x4e63480130042)) (q (w 0xd344af8c3317fd 0x112010c50300ae 0x13d456483b5045e 0x21fc370813f09e6) (w 0x198c32e83f30c56 0x135c66f86b30a26 0x1ffc25287b50e7a 0x862188020807f))))) (q (q (q (q (w 0x702009c013119d 0xd2c59e83370cce 0x24a400c834d12be 0x844638c69006e) (w 0x5413a4021868a 0x4c2fc80370042 0x1c9c0e04015800e 0xd341a58b3d0d86)) (q (w 0x20c403c80190a2e 0x85401b801318ca 0xc040e94021868a 0x20c4118834b0292) (w 0x31945dc8cf1028a 0x23741a28215133e 0x5600a8cd10042 0x1cd2010c2471061))) (q (q (w 0xd32022c00705f6 0xba025c037167a 0x1c72017c04b12be 0x324a028c36f0356) (w 0x8542bd8b77104a 0x1c2fc8551007a 0x1f9416b82f4807b 0x2a424f802280af)) (q (w 0x43c02e8b690a9a 0x1b0c048807b0ad2 0x7f412582050602 0xd341a583c5136a) (w 0x1e400c804b005e 0x2ee40a4883111ba 0xf463281cb19a2 0x5400988150bf2)))) (q (q (q (w 0x2b2200ac059000e 0xe41f6405b8966 0x245a01ccad7185a 0xd142bd89230dba) (w 0x6942a885f90072 0x17e00380150026 0x1cbc3dc84b300d1 0x9c433b40618f76)) (q (w 0x1845dc81490f1e 0x17c00a80130342 0x14a434681f480c3 0xb0c0de88b50d4e) (w 0x1c4c39787b90f6a 0x279c45a40658f76 0x1c8402d82c30a9a 0x20b401d855f0e7a))) (q (q (w 0x1aa4355868d0dc6 0x2ee40a48c550d4e 0x72c46e8b7b00ca 0x6840d280610bf2) (w 0x1c02f80150026 0x1ccc22a8ad480b7 0x25042af845107de 0x96c125803f02c2)) (q (w 0x2ee44cf8cf11062 0x1141bc81eb18ca 0x16ec30a803106ea 0x5400981a1006e) (w 0x116003805b00be 0x198c43f811303d1 0xc0429c820905d6 0x642d48347121a)))))) (q (q (q (q (q (w 0x31944cf883104b6 0x6840d28037008a 0x16c02f80150026 0x56003805b102a) (w 0x5ca022c0070939 0x1c0b6405b800e 0x186003849680bf 0x24b2032c0070151)) (q (w 0x1c0954069800e 0x1f60038b9e80db 0x103200fc007003d 0x1c0ca4081800e) (w 0x2360038c1c8107 0x2e92047c0071029 0x1c3af4093800e 0x25e0038408812b))) (q (q (w 0x5aa04cc00708ed 0x1c4cd409b800e 0xa8404585cc800f 0x3342045c25b0b22) (w 0xf7c2b54015802a 0x4c0d484dd098a 0x10bc0a5409d8aa2 0x1ec2678047021e)) (q (w 0x7f4361824b0b82 0xd341a583e5084a 0xbc00c8079012a 0x31a40d4804d0096) (w 0x2560f388308033 0x20c204fc1e31061 0x1dc418407b80f6 0x28e126883080ef)))) (q (q (q (w 0x20c2054c0f31061 0x2d3c41840ab9402 0x2de5a188308167 0x20c205cca511061) (w 0xbdc41840bb9252 0x30e31d8830817f 0x20c2046c08d1061 0x2b9c41840c58b92)) (q (w 0x3262ea8830818f 0x20c2066c8f11061 0x14e441840cf90d2 0x356103883081a3) (w 0x20c206cc2e71061 0x141441840db8d2e 0x24e049883081c3 0x20c2073c7071061))) (q (q (w 0x30ac41840eb8b06 0x1e603c883081db 0x20c2077c2bd1061 0x5f441840f18252) (w 0x1e003883081e7 0x20c2001c0031061 0x12c41840f582b6 0x24604888308097)) (q (w 0x20c2033c0671061 0x3c46e402f805e 0x7f419380c481f3 0x1dc1a5834d026a) (w 0x2c04680db0122 0x9d401e400b80f2 0x3c0ba8037008e 0x2bc022403d802a))))) (q (q (q (q (w 0x454333854100be 0xf143618091122e 0xbc1a6834b03fa 0x31945e080790096) (w 0xf4009801502ea 0x5d4632800a808b 0x2e0228013002a 0x2da4087881100c9)) (q (w 0x21402e807b07da 0x1b0c0fe83c50c4a 0x12c017834d0696 0x319401b8bc100f2) (w 0x540ba80450016 0x6fa005c03d0026 0x3194005801502ea 0x27400c400b80b2))) (q (q (w 0x233a005c0130016 0x236a000c00b0002 0x2c03140138016 0xa740238275001e) (w 0x2a5a007c1490026 0x1443ed4015943a 0x1a3443f80151012 0x4c31386690cde)) (q (w 0x11c0e588dd0aa2 0x11e4009400f801e 0x2ee4007c149001e 0x1dfc00e80a4802b) (w 0x942fe84af08ce 0x3f4495808b0542 0x2c12d806f0086 0x1bb432e81330582)))) (q (q (q (w 0x1c4336882d0cd2 0xc2410d866b0dc6 0xf6401a87028033 0x14a41e387e0803b) (w 0xe0c1ee86890142 0x321402984af0956 0x237422e82f5152e 0x21fc038801909f6)) (q (w 0x19bc34686e3105a 0xc24334866b0cda 0x267c16080150436 0x3e668800f0026) (w 0x3344007858b0025 0x21c23e400f8292 0x85200ac1a70346 0x1cc00a8345000a))) (q (q (w 0x56000800f0016 0x1ae200cc2250615 0x29c29980c10c32 0x3dc0f885950b2e) (w 0x174421e83690546 0x6ac06b860312aa 0xec2af872119ca 0x20b430f808711ba)) (q (w 0x19a433681330d1a 0x4e40d18bb90436 0xec46e402f8582 0x157c04580470396) (w 0x2f40f88018806b 0x9417584930b3e 0xb0412d85910542 0x1c4334865d0266))))))) (q (q (q (q (q (q (w 0x6614d866b0dc6 0x17441b48371036d 0x23e467281ab0c06 0x1c8400c80470396) (w 0xb0401a87e10e7a 0x19a4376868d0266 0x2ee414d866d105a 0x267c01782d1005e)) (q (w 0x3c00080150026 0x25c52e401598ca 0x63437e87330033 0x5d42af8717032e) (w 0x1c0c00c873c805f 0xbc3908197031a 0x400a801302ea 0x13a007c149001e))) (q (q (w 0x16da00ac84b111e 0x197443f86690dc2 0x30b424140198cc6 0xd9a017ca2d0aa2) (w 0x16ec26085ef005a 0x6c1208a62805b 0x18cc3058669151e 0x6e33186610cba)) (q (w 0x157c40780110081 0x6c17581b90e2e 0x37449582b10612 0x2ee4516802d11ba) (w 0x233c1a2825b005e 0x2c4cf8cd111b6 0x460058905001e 0x13c0b4890f0031)))) (q (q (q (w 0x5145dc810b002a 0x4c66888cf19e2 0x3c2e3899f04b6 0x24141a28011042a) (w 0x35c49540118016 0x2ee438b8015857e 0x2c46d8345005e 0x3c30a88dd133e)) (q (w 0xbc5dc80150fe6 0x185446e899f11b6 0x6e1a2800f0016 0x641ff80250741) (w 0x119406580d3075e 0xb1c444890f0702 0xafc00a80531256 0x171c3ee87710e2e))) (q (q (w 0x237200cc30904b6 0xafc00a82c7003a 0x642af803f0e42 0x236c67881451772) (w 0x8544cf825b19a2 0xd14007800b0036 0x162c46d40118022 0x23c005801119a2)) (q (w 0x852008cc65001e 0x19740764019805e 0xae419f86690266 0xa141aa83df03be) (w 0x642dd84730062 0x543f5401b868a 0x2ee4184801b11ba 0x3c009899f0032))))) (q (q (q (q (w 0x23c63283450022 0x26433b4015801e 0x33c412d83f500ea 0xd1410a899f1772) (w 0x540ba84bb01f2 0x3c047800f0022 0x460d1828e801f 0x3a4071812501d5)) (q (w 0x19c074839f0102 0x1a00ac0e30b86 0x2c2a9400781ca 0x6e0078ad88033) (w 0x6000801d802e 0x23ac46d806f19a1 0x26c02d8121042a 0x2c05f80df0382))) (q (q (w 0x6c04a8049068a 0x9600080770c4a 0xad200fc01f0ef9 0x2ee43f583090b22) (w 0x2c46d899f0292 0x1ba016c01b002a 0xb446d8cd1028a 0x941a2800b0072)) (q (w 0x2ee2012cc650002 0xc1c16684631542 0x19dc3f588dd000a 0x440058015133e) (w 0x4c00080250036 0xdf2002cc650292 0x68c03e80070126 0x3c56c80250002)))) (q (q (q (w 0xfd426c88dc802b 0x50c4488ac304ae 0x8545dc85910952 0xd144cf8cf10cee) (w 0x400d81550026 0x31940a48005002a 0x1dbc29080b6800b 0x2c03e80930146)) (q (w 0x40078ad9000e 0x1e00c800182ea 0x4c003804d0321 0x319400281750002) (w 0x600d8033003a 0x4226848b0475 0x2d42f58068800b 0x1600080050162))) (q (q (w 0x2003c275008d 0x26c4000400b83b2 0x4e0938000801f 0x200ac1230001) (w 0x45c0004019823e 0x7617c80008037 0x2012c2ff0001 0x1a4000402d84e6)) (q (w 0xc60548000805f 0x201ac0b30001 0x2e4000403780da 0xee08d80008073) (w 0x201eccc90001 0x31c000403f8822 0x10e18980008083 0x2022c0c90001)))))) (q (q (q (q (q (w 0xd8c0004049819a 0x13606780008097 0x2027c8e10001 0xeac000405181aa) (w 0x16606c800080a7 0x202ec44d0001 0x3840004063829e 0x19e186800080cb)) (q (w 0x2034c0e70001 0x3bc000406d95a6 0x1c6078800080df 0x2039c1c30001) (w 0x3d40004075869e 0x6014800080fb 0x7600e80590049 0x224261804500d1))) (q (q (w 0x2d4017856d07c6 0xe4033805d0012 0xd1402680c3003a 0x11a004c00f01e6) (w 0xdc01e8029846e 0x2ac04f8065193a 0x2c016851f0042 0x3c0798009003a)) (q (w 0x841a280708017 0x3c01c800f007e 0x7c33e400b8016 0x7e48a8034803b) (w 0xb600f80310069 0x8e42b380550085 0x24742a88051068a 0xb2017c00f008e)))) (q (q (q (w 0x8c5dc402d868a 0x15a42d988dd0a9a 0x1f40e581490602 0x3c023804f0186) (w 0x15a011c02d005e 0x18b431986a70002 0xb427d88dd00ea 0x60118ad9005e)) (q (w 0x22411c80490085 0x30c2b6802700c6 0x11c0108067008a 0x233a011c02d001e) (w 0x23c668800b0002 0x192000c00b005a 0xc9401a806b0076 0x428886850056))) (q (q (w 0x2c007802d0046 0x2c1a280628003 0x1a000c0010066 0x19a005c00100de) (w 0xae03c806500f6 0x3c01580190155 0x16a005c00b0002 0xc604180e500f6)) (q (w 0x6400e807b00fd 0x46688031002a 0x2da45b3400b8016 0x17c2f5814709be) (w 0x12c05680610a3e 0x17403b851d0aba 0x1040368345145a 0x3c01580670086))))) (q (q (q (q (w 0x600080130016 0x23a00ac02d0055 0x5c000800b005a 0x12e417940018016) (w 0xeec2ae8053001a 0x1c007805d00da 0x2ea003c3450002 0x82005c0370052)) (q (w 0x19c0058065004e 0xb4003c007001e 0x11c11c80628017 0x1c005800f004a) (w 0x2e0078039000f 0x34400d81d10671 0x3c079804f0156 0x5e0078038801b))) (q (q (w 0x2c01780230019 0x240164007800e 0x2c0a004c007011e 0x1ec0028b07127a) (w 0x19c02180410022 0x23c03c80150aba 0x11c388854b0606 0x3c00380090002)) (q (w 0x14009801e800b 0x1c00480470e22 0x1cc1a28918800b 0xc0338043007e) (w 0x600780050002 0xd140194003802e 0x40028003003e 0x18ca)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h88 h95 h97 h103 h115 h117 h120 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523243 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4130,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),Z2096,Z3323⟩,⟨(R Z351 u103 103),(R u18 Z1299 18),Z2276,Z3651⟩,⟨Z625,Z1500,Z2470,Z3909⟩,⟨Z783,(R u34 Z1810 34),Z2947,(R Z4006 u115 115)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1077 18),(R u34 Z2137 34),Z3437⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2330,Z3741⟩,⟨Z657,Z1534,(R u98 (R u82 Z2586 82) 98),(R (R Z3934 u76 76) u115 115)⟩,⟨Z806,(R u117 Z1886 117),Z2995,Z4042⟩⟩,⟨⟨(R u1 Z211 1),Z1135,(R (R Z2196 u47 47) u59 59),Z3498⟩,⟨(R Z484 u2 2),Z1401,Z2361,Z3823⟩,⟨Z700,(R (R Z1630 u31 31) u64 64),(R u117 Z2736 117),Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R u127 Z3057 127),Z4069⟩⟩,⟨⟨Z300,Z1259,Z2232,Z3593⟩,⟨Z551,(R Z1444 u76 76),(R u127 Z2411 127),Z3873⟩,⟨Z755,(R u98 Z1739 98),(R u63 (R u55 Z2824 55) 63),Z3979⟩,⟨Z948,Z2052,(R Z3123 u128 128),(R (R Z4108 u103 103) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4135 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,Z2103,Z3328⟩,⟨Z388,Z1311,(R (R Z2302 u47 47) u61 61),Z3697⟩,⟨Z633,Z1504,(R Z2484 u128 128),(R Z3918 u76 76)⟩,⟨Z787,(R u34 Z1815 34),(R Z2960 u125 125),Z4016⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1088 18),(R u98 Z2152 98),Z3452⟩,⟨(R u65 Z434 65),Z1369,Z2339,Z3759⟩,⟨Z663,Z1539,(R u55 Z2600 55),Z3942⟩,⟨Z813,(R u34 Z1910 34),Z3003,(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2209,Z3553⟩,⟨Z513,Z1411,Z2367,Z3840⟩,⟨Z718,(R (R Z1655 u95 95) u128 128),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3964⟩,⟨(R u18 (R Z900 u2 2) 18),(R u55 Z1968 55),Z3087,Z4076⟩⟩,⟨⟨Z318,Z1265,Z2242,Z3614⟩,⟨Z557,Z1453,(R u127 Z2424 127),Z3878⟩,⟨(R Z771 u95 95),Z1751,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z3984⟩,⟨(R Z966 u115 115),(R u120 Z2056 120),(R (R Z3201 u61 61) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4142 u115 115),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1057,(R Z2114 u97 97),Z3341⟩,⟨(R Z405 u88 88),(R u82 Z1325 82),Z2317,Z3719⟩,⟨Z646,Z1515,(R Z2511 u53 53),(R Z3923 u76 76)⟩,⟨Z791,(R u98 Z1836 98),Z2966,Z4025⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1107 82),(R u98 Z2160 98),Z3463⟩,⟨(R u65 Z449 65),(R Z1389 u95 95),Z2344,Z3764⟩,⟨Z667,Z1546,Z2647,Z3946⟩,⟨Z823,(R u34 Z1918 34),Z3013,Z4057⟩⟩,⟨⟨(R u65 Z233 65),Z1196,Z2221,Z3564⟩,⟨Z519,Z1421,Z2371,Z3854⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R u120 (R u117 Z2781 117) 120),(R Z3969 u103 103)⟩,⟨(R u82 Z907 82),(R Z1980 u47 47),(R (R Z3096 u59 59) u64 64),Z4081⟩⟩,⟨⟨Z329,Z1277,Z2254,Z3619⟩,⟨(R Z562 u76 76),(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3896⟩,⟨(R Z775 u95 95),Z1764,Z2922,(R Z3993 u103 103)⟩,⟨(R u18 Z974 18),Z2065,(R (R Z3226 u125 125) u128 128),(R Z4118 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4156 u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u117 Z1065 117),(R u34 Z2125 34),Z3413⟩,⟨(R u1 Z414 1),(R u82 Z1332 82),(R Z2326 u125 125),Z3733⟩,⟨Z651,Z1528,(R u34 (R u18 Z2560 18) 34),(R Z3929 u76 76)⟩,⟨Z795,(R u98 Z1840 98),Z2989,(R Z4038 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1120 82),Z2170,Z3491⟩,⟨Z459,Z1394,Z2356,Z3794⟩,⟨Z671,Z1552,(R u120 Z2692 120),Z3952⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R u127 Z3045 127),Z4063⟩⟩,⟨⟨Z277,Z1236,Z2227,Z3578⟩,⟨Z525,Z1429,Z2377,Z3863⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R u117 Z2788 117),Z3973⟩,⟨(R u82 Z914 82),Z2020,(R Z3118 u128 128),(R Z4104 u103 103)⟩⟩,⟨⟨Z340,Z1285,Z2266,Z3635⟩,⟨Z590,(R (R Z1495 u95 95) u125 125),Z2462,Z3902⟩,⟨Z779,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨(R u18 Z985 18),Z2088,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4131,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),Z2097,Z3324⟩,⟨Z353,(R u18 Z1303 18),(R (R Z2297 u47 47) u61 61),Z3661⟩,⟨Z628,Z1501,Z2472,(R Z3912 u115 115)⟩,⟨Z784,(R u34 Z1811 34),Z2952,Z4011⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1081 18),(R u98 Z2145 98),Z3439⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),Z2331,Z3745⟩,⟨Z658,Z1535,(R u98 (R u82 Z2587 82) 98),(R Z3938 u76 76)⟩,⟨Z807,(R u117 Z1898 117),Z2997,(R Z4044 u115 115)⟩⟩,⟨⟨(R u1 Z212 1),(R u55 Z1139 55),Z2197,Z3521⟩,⟨Z504,Z1404,Z2362,Z3833⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3960⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R u127 Z3063 127),Z4070⟩⟩,⟨⟨Z302,Z1260,Z2233,Z3595⟩,⟨Z554,(R Z1446 u76 76),(R u127 Z2414 127),Z3874⟩,⟨Z757,(R u98 Z1740 98),(R u63 (R u55 Z2826 55) 63),Z3980⟩,⟨Z949,(R u120 Z2053 120),(R (R Z3198 u61 61) u64 64),(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4139,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1046 u53 53),Z2106,Z3333⟩,⟨(R Z400 u88 88),(R u82 Z1316 82),Z2311,Z3706⟩,⟨Z634,Z1506,(R Z2485 u128 128),(R Z3919 u76 76)⟩,⟨Z788,(R u98 Z1826 98),(R Z2961 u125 125),Z4019⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1089 18),(R u98 Z2154 98),Z3456⟩,⟨(R u65 Z443 65),Z1370,Z2341,Z3760⟩,⟨Z664,Z1540,(R u55 Z2601 55),Z3943⟩,⟨Z817,(R u34 Z1911 34),Z3004,Z4054⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2217,Z3559⟩,⟨Z515,Z1412,Z2368,Z3841⟩,⟨Z719,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3965⟩,⟨(R u82 Z901 82),(R u55 Z1970 55),(R (R Z3092 u59 59) u64 64),Z4077⟩⟩,⟨⟨Z320,Z1268,Z2247,Z3615⟩,⟨Z558,(R (R Z1469 u31 31) u61 61),(R u127 Z2427 127),Z3879⟩,⟨Z772,Z1753,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z3985⟩,⟨(R Z967 u115 115),(R u120 Z2057 120),Z3223,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u117 Z1058 117),(R Z2115 u97 97),Z3355⟩,⟨Z406,(R u82 Z1328 82),Z2320,Z3722⟩,⟨Z647,Z1516,(R (R Z2538 u97 97) u115 115),(R Z3924 u76 76)⟩,⟨Z792,(R u98 Z1837 98),Z2968,Z4027⟩⟩,⟨⟨Z186,(R u82 Z1108 82),(R u98 Z2161 98),Z3465⟩,⟨(R u65 Z450 65),(R Z1390 u95 95),Z2345,Z3767⟩,⟨Z668,Z1547,(R Z2670 u56 56),(R Z3949 u103 103)⟩,⟨(R Z824 u76 76),(R u34 Z1922 34),Z3015,Z4058⟩⟩,⟨⟨(R u65 Z237 65),Z1199,Z2222,Z3572⟩,⟨Z520,Z1424,Z2374,Z3858⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R u120 (R u117 Z2782 117) 120),Z3970⟩,⟨(R u82 Z909 82),Z2011,Z3111,(R Z4091 u115 115)⟩⟩,⟨⟨Z331,Z1280,Z2255,Z3620⟩,⟨(R Z563 u76 76),Z1478,(R (R Z2458 u47 47) u64 64),Z3897⟩,⟨(R Z776 u95 95),Z1766,(R (R Z2933 u59 59) u61 61),(R Z3994 u103 103)⟩,⟨(R u18 Z981 18),Z2070,(R (R Z3227 u125 125) u128 128),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4157 u115 115),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u117 Z1069 117),(R u34 Z2128 34),Z3417⟩,⟨(R u1 Z415 1),Z1337,(R Z2327 u125 125),Z3735⟩,⟨Z652,Z1529,(R u34 (R u18 Z2561 18) 34),(R Z3930 u76 76)⟩,⟨Z796,Z1850,Z2990,Z4039⟩⟩,⟨⟨(R u1 Z205 1),(R Z1126 u88 88),(R (R Z2191 u47 47) u59 59),Z3493⟩,⟨Z460,Z1395,Z2357,Z3799⟩,⟨Z678,Z1606,Z2693,Z3954⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R u127 Z3050 127),Z4064⟩⟩,⟨⟨Z287,Z1248,Z2228,Z3579⟩,⟨Z530,Z1433,Z2378,Z3864⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1735 98),(R u120 Z2793 120),Z3974⟩,⟨(R u82 (R Z916 u66 66) 82),Z2026,(R Z3119 u128 128),(R Z4105 u103 103)⟩⟩,⟨⟨Z343,Z1286,(R Z2271 u76 76),Z3637⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2463,Z3903⟩,⟨Z780,(R (R (R Z1798 u97 97) u103 103) u115 115),Z2940,Z3998⟩,⟨(R u18 Z986 18),Z2089,Z3317,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),Z2100,Z3325⟩,⟨Z372,(R u18 Z1305 18),(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨Z630,Z1502,Z2479,Z3916⟩,⟨Z785,(R u34 Z1812 34),Z2953,Z4012⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1083 18),(R u98 Z2148 98),Z3445⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),Z2332,Z3756⟩,⟨Z659,Z1536,(R u55 Z2595 55),(R Z3939 u76 76)⟩,⟨Z811,(R (R Z1900 u97 97) u103 103),Z2998,Z4048⟩⟩,⟨⟨(R u1 Z213 1),(R u55 Z1145 55),Z2200,Z3525⟩,⟨(R (R Z509 u66 66) u76 76),Z1406,Z2363,Z3835⟩,⟨Z705,Z1644,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3962⟩,⟨(R u82 (R u65 Z866 65) 82),(R u55 Z1961 55),(R Z3068 u115 115),Z4072⟩⟩,⟨⟨Z308,Z1262,Z2236,Z3596⟩,⟨Z555,Z1447,(R u127 Z2418 127),Z3875⟩,⟨Z759,(R u98 Z1742 98),(R u120 Z2897 120),Z3982⟩,⟨Z951,(R u120 Z2054 120),(R (R Z3199 u61 61) u64 64),(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,Z2109,Z3337⟩,⟨(R Z403 u88 88),(R u82 Z1319 82),Z2313,Z3716⟩,⟨Z643,Z1510,(R Z2486 u128 128),(R Z3921 u76 76)⟩,⟨Z789,(R u98 Z1827 98),(R Z2964 u125 125),(R Z4022 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1094 18),(R u98 Z2157 98),Z3460⟩,⟨(R u65 Z446 65),Z1381,Z2342,Z3762⟩,⟨Z665,Z1541,(R u55 Z2606 55),Z3944⟩,⟨Z818,(R u34 Z1916 34),Z3007,Z4055⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1181 u95 95) u119 119),Z2219,Z3560⟩,⟨Z516,Z1413,Z2369,Z3848⟩,⟨Z720,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2753,Z3966⟩,⟨(R u82 Z903 82),(R u55 Z1974 55),(R (R Z3093 u59 59) u64 64),Z4078⟩⟩,⟨⟨Z323,Z1273,Z2250,Z3616⟩,⟨(R Z560 u76 76),(R (R Z1470 u31 31) u61 61),(R Z2430 u103 103),Z3881⟩,⟨(R Z773 u95 95),Z1754,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z3986⟩,⟨Z970,(R Z2059 u103 103),(R (R Z3224 u125 125) u128 128),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4150,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1063,(R Z2116 u97 97),Z3385⟩,⟨(R u1 Z408 1),(R u82 Z1329 82),(R Z2323 u125 125),Z3724⟩,⟨Z648,Z1520,(R u34 (R u18 Z2551 18) 34),(R Z3925 u76 76)⟩,⟨Z793,(R u98 Z1838 98),Z2977,(R Z4028 u115 115)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1109 82),(R u98 Z2163 98),Z3467⟩,⟨(R u65 Z452 65),(R Z1392 u95 95),Z2351,Z3773⟩,⟨Z669,Z1548,(R u120 Z2690 120),Z3950⟩,⟨(R Z826 u76 76),(R u34 Z1924 34),Z3016,(R Z4059 u115 115)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1205 u56 56),Z2223,Z3574⟩,⟨Z521,Z1425,Z2375,Z3860⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),(R u120 (R u117 Z2783 117) 120),Z3971⟩,⟨(R u82 Z910 82),Z2013,Z3112,Z4097⟩⟩,⟨⟨Z332,Z1282,Z2257,Z3632⟩,⟨Z584,Z1481,(R (R Z2459 u47 47) u64 64),Z3899⟩,⟨Z777,Z1769,(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨(R u18 Z982 18),Z2076,(R Z3229 u128 128),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,(R u34 Z2131 34),Z3432⟩,⟨(R u1 Z417 1),Z1341,(R Z2328 u125 125),Z3737⟩,⟨Z654,Z1530,(R u98 (R u82 Z2577 82) 98),(R Z3931 u76 76)⟩,⟨Z797,Z1852,Z2992,Z4040⟩⟩,⟨⟨(R u1 Z206 1),Z1129,(R (R Z2193 u47 47) u59 59),Z3495⟩,⟨Z471,Z1397,Z2358,Z3813⟩,⟨Z694,Z1617,(R Z2697 u115 115),(R Z3955 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),(R u127 Z3051 127),(R Z4067 u103 103)⟩⟩,⟨⟨(R Z296 u66 66),Z1251,Z2229,Z3589⟩,⟨Z531,Z1438,Z2379,Z3866⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1736 98),(R u120 Z2794 120),(R Z3975 u115 115)⟩,⟨Z917,Z2029,(R Z3120 u128 128),(R Z4106 u103 103)⟩⟩,⟨⟨(R Z348 u103 103),Z1288,(R Z2273 u76 76),Z3639⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2466,(R Z3906 u103 103)⟩,⟨Z781,Z1799,Z2941,Z4000⟩,⟨(R u82 Z998 82),Z2091,Z3318,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),Z2102,Z3327⟩,⟨Z383,(R u18 Z1308 18),(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨Z632,Z1503,(R Z2482 u128 128),Z3917⟩,⟨Z786,(R u34 Z1813 34),(R Z2959 u125 125),Z4014⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1087 18),(R u98 Z2151 98),Z3451⟩,⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),Z2333,Z3758⟩,⟨Z660,Z1538,Z2598,Z3940⟩,⟨Z812,(R u34 Z1906 34),Z3001,Z4050⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1177 u88 88) u95 95) u119 119),Z2203,Z3550⟩,⟨Z512,Z1407,Z2365,Z3837⟩,⟨Z713,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R u117 Z2749 117) u119 119),Z3963⟩,⟨(R u18 Z894 18),(R u55 Z1964 55),Z3071,(R Z4073 u115 115)⟩⟩,⟨⟨Z309,Z1264,Z2240,Z3613⟩,⟨Z556,Z1452,(R u127 Z2420 127),Z3876⟩,⟨Z765,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3983⟩,⟨Z960,Z2055,(R (R Z3200 u61 61) u64 64),(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4141 u115 115),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u117 Z1053 117),(R Z2112 u97 97),Z3339⟩,⟨(R Z404 u88 88),(R u82 Z1323 82),Z2315,Z3718⟩,⟨Z645,Z1513,(R Z2487 u128 128),(R Z3922 u76 76)⟩,⟨Z790,(R u98 Z1828 98),Z2965,Z4024⟩⟩,⟨⟨Z139,(R u18 Z1095 18),(R u98 Z2158 98),Z3462⟩,⟨(R u65 Z447 65),(R Z1388 u95 95),Z2343,Z3763⟩,⟨Z666,Z1542,(R u55 Z2613 55),Z3945⟩,⟨Z819,(R u34 Z1917 34),Z3010,Z4056⟩⟩,⟨⟨(R u65 Z232 65),Z1190,Z2220,Z3561⟩,⟨Z518,Z1414,Z2370,Z3849⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R (R Z2776 u53 53) u56 56),Z3967⟩,⟨(R u82 Z906 82),(R u55 Z1977 55),(R (R Z3094 u59 59) u64 64),(R Z4079 u103 103)⟩⟩,⟨⟨Z328,Z1274,Z2252,Z3618⟩,⟨(R Z561 u76 76),(R (R Z1471 u31 31) u61 61),Z2435,(R Z3895 u76 76)⟩,⟨(R Z774 u95 95),Z1763,Z2912,Z3988⟩,⟨(R u18 Z972 18),Z2064,(R (R Z3225 u125 125) u128 128),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4155 u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u117 Z1064 117),(R u34 Z2122 34),Z3412⟩,⟨(R u1 Z411 1),(R u82 Z1331 82),(R Z2325 u125 125),Z3726⟩,⟨Z650,Z1527,(R u34 (R u18 Z2557 18) 34),(R (R Z3928 u76 76) u103 103)⟩,⟨Z794,(R u98 Z1839 98),Z2978,Z4034⟩⟩,⟨⟨Z194,(R u82 Z1119 82),Z2166,Z3488⟩,⟨Z455,(R Z1393 u95 95),Z2355,Z3793⟩,⟨Z670,Z1551,(R u120 Z2691 120),Z3951⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z3017,Z4062⟩⟩,⟨⟨(R u65 Z239 65),Z1235,Z2224,Z3575⟩,⟨Z522,Z1427,Z2376,Z3861⟩,⟨(R Z746 u47 47),(R u34 Z1719 34),(R u117 Z2787 117),Z3972⟩,⟨(R u82 Z912 82),Z2016,Z3113,(R Z4103 u103 103)⟩⟩,⟨⟨Z334,Z1283,Z2261,Z3633⟩,⟨Z588,(R Z1494 u95 95),(R (R Z2460 u47 47) u64 64),Z3901⟩,⟨Z778,(R (R (R Z1793 u97 97) u103 103) u115 115),(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨(R u18 Z983 18),Z2080,(R u127 Z3258 127),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1076,(R u34 Z2135 34),Z3434⟩,⟨(R u1 Z420 1),Z1344,Z2329,Z3739⟩,⟨Z656,Z1533,(R u98 (R u82 Z2583 82) 98),(R Z3933 u76 76)⟩,⟨Z805,(R Z1875 u53 53),Z2994,Z4041⟩⟩,⟨⟨(R u1 Z207 1),(R u55 Z1133 55),(R (R Z2195 u47 47) u59 59),Z3496⟩,⟨Z472,Z1400,Z2359,Z3816⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),(R u117 Z2733 117),Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R u127 Z3056 127),Z4068⟩⟩,⟨⟨(R Z298 u66 66),Z1256,Z2230,Z3591⟩,⟨Z550,(R Z1441 u76 76),Z2381,Z3868⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1737 98),(R u63 (R u55 Z2823 55) 63),Z3978⟩,⟨Z940,(R u120 Z2051 120),(R Z3122 u128 128),(R Z4107 u103 103)⟩⟩,⟨⟨(R Z350 u103 103),(R u18 Z1297 18),(R Z2275 u76 76),Z3641⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),Z2468,Z3908⟩,⟨Z782,(R u34 Z1800 34),Z2946,(R Z4005 u115 115)⟩,⟨(R u82 Z999 82),Z2093,Z3321,(R Z4127 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

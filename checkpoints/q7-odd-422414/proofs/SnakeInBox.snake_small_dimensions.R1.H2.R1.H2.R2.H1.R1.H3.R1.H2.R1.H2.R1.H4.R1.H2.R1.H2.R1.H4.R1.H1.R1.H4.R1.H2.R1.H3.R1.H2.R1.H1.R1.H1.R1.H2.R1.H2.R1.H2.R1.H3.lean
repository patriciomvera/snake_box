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
private def s2049018 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16912449603) (lf 155655) (lf 155655)) (lf 1548461) (lf 16443416787) (lf 3424537)) (node (lf 96217938911367) (lf 31339772796951) (lf 53332555816989) (lf 3391835)) (node (lf 102814874558611) (lf 106115557138589) (lf 6912794663) (lf 138548129792016)) (node (lf 352291) (lf 119860459298954) (lf 68727597867093) (lf 15033720928))) (node (node (node (lf 4764917767) (lf 136353804124246) (lf 4764917767) (lf 4764917767)) (lf 11745435793) (lf 14564384967) (lf 3326245)) (node (lf 10403094675) (lf 35737953558553) (lf 139103053766813) (lf 3211625)) (node (lf 121508719763613) (lf 175926223011872) (lf 16712016041) (lf 16241279000)) (node (lf 1876149) (lf 15906611405) (lf 9298262528114529304756) (lf 11677769774))) (node (node (node (lf 1812062219) (lf 16242221170) (lf 1812062219) (lf 1812062219)) (lf 92484965266054652776169490) (lf 66526963769369) (lf 3440955)) (node (lf 47830433718291) (lf 1116994424628740264) (lf 123159933796510) (lf 3252619)) (node (lf 1318945) (lf 1630279) (lf 2072813) (lf 133051376877596)) (node (lf 2751782921) (lf 14027432081) (lf 1121530463204868280) (lf 133053121708086))) (node (node (lf 95118293082253) (lf 4094074931) (lf 1558296054712582170) (lf 3342661)) (node (lf 963857191810515078) (lf 35738222026797) (lf 16309346531) (lf 85771570872336)) (node (lf 53330676293661) (lf 5973286921) (lf 64329148424243) (lf 133051511095326)) (node (lf 12550774955) (lf 133604958691475) (lf 3260675) (lf 12885540928)))) (node (node (node (node (lf 1335431) (lf 827470) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 16443482325) (lf 3391773)) (node (lf 10035389081661512728588) (lf 1396146124410372118) (lf 68725987057749) (lf 3178845)) (node (lf 102815008776331) (lf 139101174472861) (lf 127558852821190) (lf 1335320)) (node (lf 1400995) (lf 7315497035) (lf 139104933028083) (lf 16241680498))) (node (node (node (lf 13355835527) (lf 126458467762266) (lf 13355835527) (lf 13355835527)) (lf 1433745) (lf 14430036119) (lf 3326251)) (node (lf 12013723795) (lf 35737953443865) (lf 123709890863261) (lf 3244397)) (node (lf 8117414157133615939724) (lf 614467) (lf 15906660555) (lf 10940022812)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 1693419988130267224) (lf 136351119769646))) (node (node (node (lf 5033517067) (lf 16913309820) (lf 5033517067) (lf 5033517067)) (lf 100617462112403) (lf 136904298930391) (lf 3375425)) (node (lf 47830433718279) (lf 1414163272303001642) (lf 1585320401323098144) (lf 3449251)) (node (lf 53328528793629) (lf 127008023060679) (lf 16980484269) (lf 95668115193886)) (node (lf 7046766601) (lf 1008921229187940496) (lf 1711436585662906428) (lf 12482797626))) (node (node (lf 43431850270731) (lf 7852204085) (lf 14832853147) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 68723839311925) (lf 893029) (lf 100065222246416)) (node (lf 53330676293649) (lf 15638012103) (lf 1666395090623021106) (lf 11678277678)) (node (lf 11745452171) (lf 981902380739747986) (lf 3449251) (lf 15369502784)))) (node (node (node (node (lf 89070240874630) (lf 16643981390) (lf 89070240874630) (lf 89070240874630)) (lf 11745452199) (lf 1761367) (lf 3408159)) (node (lf 1812111379) (lf 100617327796375) (lf 68725718491165) (lf 3408225)) (node (lf 8043618172539944263826) (lf 9298023808194401697964) (lf 1908841) (lf 12885426200)) (node (lf 10773348927599370633250) (lf 7315496973) (lf 139104664576181) (lf 100067235512366))) (node (node (node (lf 13745036271623) (lf 15369764960) (lf 13745036271623) (lf 13745036271623)) (lf 12953395345) (lf 66526426882133) (lf 3326259)) (node (lf 14161436819) (lf 106115288719541) (lf 9298167940976811344076) (lf 3482023)) (node (lf 1288047087694594070) (lf 11953940565911115726914) (lf 15839543498) (lf 105563585773596)) (node (lf 127005875314855) (lf 5302181903) (lf 136905641238745) (lf 12214362166))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 102816619585683) (lf 9150593986187843240136) (lf 3506497)) (node (lf 30238650327047) (lf 103916399648939) (lf 15101305041) (lf 3219847)) (node (lf 35736342749201) (lf 126457260597382) (lf 843823) (lf 10603749406)) (node (lf 1515689) (lf 63228026216531) (lf 139104127525053) (lf 123157785346106))) (node (node (lf 43433863553039) (lf 12148170901) (lf 14698569931) (lf 3277139)) (node (lf 50029725442067) (lf 106115557187757) (lf 1941733) (lf 9664315408)) (node (lf 123708011454623) (lf 15638143177) (lf 134156727894226) (lf 12886237248)) (node (lf 4094009387) (lf 6241820755) (lf 3178761) (lf 138551351017536)))) (node (node (node (node (lf 1543626759) (lf 14362124374) (lf 1543626759) (lf 1543626759)) (lf 12953444525) (lf 1540278906820018198) (lf 3522847)) (node (lf 5570224147) (lf 100617260679318) (lf 139103322218715) (lf 3539297)) (node (lf 51129237069845) (lf 35738222010401) (lf 15638257833) (lf 14630469656)) (node (lf 1482921) (lf 13758980237) (lf 136905641074869) (lf 11677581358))) (node (node (node (lf 1138699) (lf 138553498501216) (lf 1138699) (lf 1138699)) (lf 864786797510852752) (lf 53332287348761) (lf 3506487)) (node (lf 117110136348821) (lf 136901614297257) (lf 1843359) (lf 3506547)) (node (lf 88521357615247) (lf 1745101) (lf 129757540335786) (lf 119857237147676)) (node (lf 127005338427527) (lf 53331750412361) (lf 136905574121688) (lf 123157516910646))) (node (node (lf 13624369291) (lf 6863008549520194945170) (lf 1794139) (lf 3195205)) (node (lf 118209782145171) (lf 103366643761306) (lf 15101206689) (lf 3441021)) (node (lf 35736342732825) (lf 5973352521) (lf 1941713) (lf 123155906297886)) (node (lf 10994466657705893576714) (lf 102158438002440724053245970) (lf 139104060407996) (lf 133053390143546))) (node (node (lf 96216999387275) (lf 16443187381) (lf 1810525) (lf 3424599)) (node (lf 50029859659787) (lf 139100906021045) (lf 7047274535) (lf 15369109520)) (node (lf 123708011454609) (lf 12175202411205714526218) (lf 2007157) (lf 14362001443)) (node (lf 7315234829) (lf 6241820693) (lf 3178773) (lf 15033172035))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001486) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417357) (lf 14832836821) (lf 3490073)) (node (lf 711647915559436422) (lf 1396146674501828646) (lf 68725718605909) (lf 3440987)) (node (lf 102814874558603) (lf 139101174472885) (lf 128108608643271) (lf 10469212184)) (node (lf 417827) (lf 1679437) (lf 112434528969722038816768052) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 1433769) (lf 14564384919) (lf 3162407)) (node (lf 12013707411) (lf 66524816023607) (lf 139103322218709) (lf 3228009)) (node (lf 6936696433977169445004) (lf 175926222979104) (lf 15638012073) (lf 16643981336)) (node (lf 1026919682631073954) (lf 15906480269) (lf 9298276040562678857908) (lf 15369355310))) (node (node (node (lf 2885804043) (lf 16643981413) (lf 2885804043) (lf 2885804043)) (lf 92487031301390908245950482) (lf 123709622509781) (lf 3506491)) (node (lf 17044108140551) (lf 1116998273120764072) (lf 1843297) (lf 3375481)) (node (lf 18144022470681) (lf 47834058006599) (lf 1941709) (lf 136349911810076)) (node (lf 7046766631) (lf 15101206729) (lf 2072701) (lf 136351656640566))) (node (node (lf 112710479126669) (lf 3557187605) (lf 1558295504352788506) (lf 3162439)) (node (lf 31338296188951) (lf 35738222026781) (lf 1089997568963535010) (lf 86871082516496)) (node (lf 35736342700049) (lf 7047028745) (lf 1666395641519816786) (lf 136350046027806)) (node (lf 11611234443) (lf 133605361377491) (lf 3293443) (lf 117660629778496)))) (node (node (node (node (lf 1204363) (lf 1876046) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 14832803989) (lf 3490077)) (node (lf 10035389081661512728584) (lf 101717107957927) (lf 68725987057741) (lf 3244381)) (node (lf 120409073901723) (lf 139100905971869) (lf 127558852821158) (lf 11677319192)) (node (lf 1466531) (lf 6241787981) (lf 136905641320661) (lf 16643981347))) (node (node (node (lf 11208417415) (lf 133055537627226) (lf 11208417415) (lf 11208417415)) (lf 12953428113) (lf 972895731106496662) (lf 3162419)) (node (lf 14161207443) (lf 66524816023593) (lf 139103322218653) (lf 3309933)) (node (lf 8117414155484147122316) (lf 680003) (lf 15906660523) (lf 95667980976156)) (node (lf 100617059377319) (lf 5436465167) (lf 1693419988130267192) (lf 138550143057966))) (node (node (node (lf 10403029131) (lf 133056342933606) (lf 10403029131) (lf 10403029131)) (lf 133602945179827) (lf 136903762043081) (lf 3408193)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 1585320401323032608) (lf 3506553)) (node (lf 18144022437905) (lf 127007083520135) (lf 16980484301) (lf 100066161770526)) (node (lf 1384615) (lf 1728595) (lf 1711436585126035516) (lf 12482887738))) (node (node (lf 43431850270727) (lf 7852171285) (lf 121510733439179) (lf 3359055)) (node (lf 1269787) (lf 35738221912093) (lf 958565) (lf 102264245534736)) (node (lf 106113677910173) (lf 13490512009) (lf 134706483716307) (lf 12214255651)) (node (lf 12550758539) (lf 1089990970954113170) (lf 3514795) (lf 126456722931776)))) (node (node (node (node (lf 1006706695) (lf 16912449614) (lf 1006706695) (lf 1006706695)) (lf 11745419407) (lf 1540279456911474758) (lf 3440927)) (node (lf 3422724115) (lf 101167352135846) (lf 105181121517887267174711324) (lf 3440993)) (node (lf 8043618172539944263818) (lf 9298010295745849426076) (lf 13282128667113555558440) (lf 548888)) (node (lf 1417379) (lf 14027432139) (lf 134706483601589) (lf 102266258800686))) (node (node (node (lf 22541666230281) (lf 126458870415456) (lf 22541666230281) (lf 22541666230281)) (lf 1581225) (lf 48934106603545) (lf 3359031)) (node (lf 15944596496403) (lf 136901614297269) (lf 8265136760400524181660) (lf 3359091)) (node (lf 1288047087694594062) (lf 1679561) (lf 15839543466) (lf 10469531676)) (node (lf 127004935774343) (lf 12322785372643846045710) (lf 136905641238713) (lf 12214452278))) (node (node (node (lf 11476787339) (lf 138554706460786) (lf 11476787339) (lf 11476787339)) (lf 133603213631667) (lf 1008925627905638600) (lf 3522881)) (node (lf 47830836371463) (lf 102816351084699) (lf 15101304993) (lf 3375485)) (node (lf 53328528793617) (lf 1646665) (lf 647215) (lf 10603839518)) (node (lf 1908905) (lf 63227757748243) (lf 139104597410012) (lf 12483076154))) (node (node (lf 43432789794827) (lf 16443154611) (lf 14698569883) (lf 3342675)) (node (lf 50031738724379) (lf 106115557187741) (lf 2007269) (lf 117657408552976)) (node (lf 106113677893777) (lf 1663051) (lf 134156727894194) (lf 1335363)) (node (lf 7315234859) (lf 7852433491) (lf 3244301) (lf 639043)))) (node (node (node (node (lf 2617368583) (lf 15369683030) (lf 2617368583) (lf 2617368583)) (lf 11745468561) (lf 14564384979) (lf 3178789)) (node (lf 3422773267) (lf 1515577) (lf 139103053766869) (lf 3162467)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 136904835915977) (lf 15033171992)) (node (lf 1876137) (lf 14832771277) (lf 139104664330421) (lf 117659421818926))) (node (node (node (lf 1006739467) (lf 15435874405) (lf 1006739467) (lf 1006739467)) (lf 1466419) (lf 48934106505241) (lf 3522871)) (node (lf 116560313360530) (lf 136902151184565) (lf 1794263) (lf 3539315)) (node (lf 10805829783) (lf 1876173) (lf 15168258218) (lf 123155772080156)) (node (lf 127005875298439) (lf 53331750412305) (lf 136905574121656) (lf 12214640694))) (node (node (lf 13624500363) (lf 8929043885775664726162) (lf 51133398278171) (lf 3227973)) (node (lf 100615985488007) (lf 102816283967642) (lf 1013430876934635680) (lf 3539325)) (node (lf 53328528777241) (lf 7047094345) (lf 1908945) (lf 10604027934)) (node (lf 102816082665643) (lf 102158438020455122562727954) (lf 3162371) (lf 136351925076026))) (node (node (lf 96216999387271) (lf 16443220149) (lf 53332555817045) (lf 3490135)) (node (lf 50031738740763) (lf 103916399599773) (lf 57731273252903) (lf 126453501706256)) (node (lf 1008894837821505680) (lf 14698520779) (lf 68727597867123) (lf 14362632278)) (node (lf 1417387) (lf 7852433429) (lf 3277077) (lf 15435874371))))) (node (node (node (node (node (lf 1138823) (lf 14630469710) (lf 1138823) (lf 1138823)) (lf 1941677) (lf 16443449557) (lf 3522841)) (node (lf 783713206245908618) (lf 1396146674501828630) (lf 68725718605901) (lf 3490139)) (node (lf 120409073885339) (lf 106115557073053) (lf 128108608643239) (lf 10603446296)) (node (lf 811043) (lf 5436448843) (lf 112434676543674628493180980) (lf 15436374118))) (node (node (node (lf 10134610055) (lf 123159932829786) (lf 10134610055) (lf 10134610055)) (lf 12953444497) (lf 14430134471) (lf 3309863)) (node (lf 14161191059) (lf 66524279136281) (lf 123709890928797) (lf 3309929)) (node (lf 8117288054694580748428) (lf 106115490054304) (lf 136904835670185) (lf 16912449560)) (node (lf 1368103) (lf 8707854109071898132620) (lf 2039929) (lf 126455514972206))) (node (node (node (lf 2885902347) (lf 16644874360) (lf 2885902347) (lf 2885902347)) (lf 92487031319405306755432466) (lf 136903762043093) (lf 3522875)) (node (lf 30238650343447) (lf 1531963) (lf 53332555735073) (lf 3408249)) (node (lf 18144022470673) (lf 56630687948871) (lf 1941677) (lf 138548935098396)) (node (lf 3825541129) (lf 14027399313) (lf 1711436585663037532) (lf 138550679928886))) (node (node (lf 918828891648401546) (lf 7852171315) (lf 14832853203) (lf 3211591)) (node (lf 84628054144109948558278664) (lf 68723839311931) (lf 827491) (lf 10939924496)) (node (lf 53328528744465) (lf 14027399367) (lf 1666395641519816754) (lf 138549069316126)) (node (lf 102816082649227) (lf 133605092909203) (lf 3326211) (lf 119859653066816)))) (node (node (node (node (lf 1335435) (lf 15435874382) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 16443416725) (lf 3522845)) (node (lf 7674566190327676371080) (lf 101717107957911) (lf 68725987057693) (lf 3318163)) (node (lf 120409073868939) (lf 139100905906333) (lf 127558852591782) (lf 12214255640)) (node (lf 1859747) (lf 5436448781) (lf 136905641320629) (lf 16644333688))) (node (node (node (lf 13355901063) (lf 136354072559706) (lf 13355901063) (lf 13355901063)) (lf 1581229) (lf 1777753) (lf 3277107)) (node (lf 12013756563) (lf 66524816023577) (lf 139103053717661) (lf 3342701)) (node (lf 8117414157133615890572) (lf 811075) (lf 15906463915) (lf 100066027552796)) (node (lf 127005338443943) (lf 5302214727) (lf 1693419988130136120) (lf 102266795671606))) (node (node (node (lf 11476770955) (lf 136354877866086) (lf 11476770955) (lf 11476770955)) (lf 133603213615283) (lf 136904298930389) (lf 3440961)) (node (lf 30238650327059) (lf 1414163272302936090) (lf 1585320401054597152) (lf 3539321)) (node (lf 35736342749209) (lf 127008023044231) (lf 16980484269) (lf 102265185058846)) (node (lf 12416524455) (lf 63227757764691) (lf 139104664527069) (lf 117660227125306))) (node (node (lf 25840603766799) (lf 12416622771) (lf 121510733439131) (lf 3457359)) (node (lf 32437673631771) (lf 68723839311901) (lf 1876195) (lf 105562780467216)) (node (lf 123705863954589) (lf 14564335817) (lf 134706483716275) (lf 12215148598)) (node (lf 6862972516324592599178) (lf 1744981) (lf 3547567) (lf 133053792796736)))) (node (node (node (node (lf 2617319431) (lf 119861129461846) (lf 2617319431) (lf 2617319431)) (lf 96218744414351) (lf 1540279456911474710) (lf 3473695)) (node (lf 1812127763) (lf 101167352135830) (lf 105181121531399715324264476) (lf 3490145)) (node (lf 8043618172539877081226) (lf 9298023808193998979228) (lf 16712016103) (lf 639000)) (node (lf 1482915) (lf 14832738507) (lf 139104933028053) (lf 105564793733166))) (node (node (node (lf 40133852274697) (lf 133055940280416) (lf 40133852274697) (lf 40133852274697)) (lf 1384593) (lf 53332287348809) (lf 3408183)) (node (lf 46731190542357) (lf 106115288719529) (lf 1843419) (lf 3391859)) (node (lf 1288047087694561294) (lf 1745097) (lf 129757540335786) (lf 10469621788)) (node (lf 100617059360903) (lf 1712209) (lf 136905641107641) (lf 117659958689846))) (node (node (node (lf 13624270987) (lf 138555109113976) (lf 13624270987) (lf 13624270987)) (lf 133602945163411) (lf 1117012018962530504) (lf 3547567)) (node (lf 47832447049751) (lf 103366643826858) (lf 15101272273) (lf 3391869)) (node (lf 53330676293663) (lf 7047028807) (lf 15906709713) (lf 117658348077086)) (node (lf 15637881001) (lf 63228026183699) (lf 139104597409980) (lf 15369453626))) (node (node (lf 43432789794823) (lf 12685090997) (lf 14698504347) (lf 3359063)) (node (lf 32437673615379) (lf 139101174472891) (lf 1892455) (lf 119856431841296)) (node (lf 123705863938193) (lf 50033081294923) (lf 134156727763122) (lf 639011)) (node (lf 4094009357) (lf 5704933397) (lf 3457297) (lf 14362001475)))) (node (node (node (node (lf 4764852231) (lf 126458199326806) (lf 4764852231) (lf 4764852231)) (lf 1433773) (lf 119311441748167) (lf 3195173)) (node (lf 5570453523) (lf 35737953558581) (lf 121510733455517) (lf 3309923)) (node (lf 85837127663781805736280076) (lf 175926223011896) (lf 136904835915945) (lf 1875992)) (node (lf 1482925) (lf 15906513101) (lf 9298276040563618513076) (lf 119858445107246))) (node (node (node (lf 1812045835) (lf 15436914790) (lf 1812045835) (lf 1812045835)) (lf 63225878470707) (lf 66526426882073) (lf 3359035)) (node (lf 1237015) (lf 136902151184553) (lf 1794207) (lf 3309941)) (node (lf 10671579287) (lf 1876181) (lf 1941613) (lf 15369207836)) (node (lf 6715398561535624495238) (lf 53331750363153) (lf 136905573990584) (lf 15369420854))) (node (node (lf 24740957921293) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3260741)) (node (lf 118209782210711) (lf 1548349) (lf 1859683) (lf 3383707)) (node (lf 35736342732817) (lf 5436416009) (lf 15839592656) (lf 15369224222)) (node (lf 11745468587) (lf 133605092925651) (lf 3187075) (lf 138550948364346))) (node (node (lf 96217938927759) (lf 16443154581) (lf 53332555817037) (lf 3539287)) (node (lf 85232590957988797898440714) (lf 139100906021037) (lf 6913024071) (lf 133050571571216)) (node (lf 1008911880453079184) (lf 13758980235) (lf 66528306159701) (lf 14630469667)) (node (lf 12684992683) (lf 14564368595) (lf 3326229) (lf 16241279043))))) (node (node (node (node (node (lf 1204359) (lf 15033172046) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 14564368533) (lf 3244315)) (node (lf 783713206245908614) (lf 1396146674501730326) (lf 68725718605853) (lf 3539291)) (node (lf 102815008776339) (lf 139101174472877) (lf 127008828350631) (lf 286744)) (node (lf 1368227) (lf 6241755211) (lf 112434676557187076642734132) (lf 16241279011))) (node (node (node (lf 11208351879) (lf 15369715802) (lf 11208351879) (lf 11208351879)) (lf 1581231) (lf 14430134423) (lf 3309867)) (node (lf 10403111059) (lf 35737953542169) (lf 139103322218701) (lf 3342697)) (node (lf 8117414157133615939732) (lf 581699) (lf 9150634525732254580904) (lf 86871887822876)) (node (lf 30239724199943) (lf 5436465227) (lf 66528305946681) (lf 133052584837166))) (node (node (node (lf 5033385995) (lf 16912449637) (lf 5033385995) (lf 5033385995)) (lf 102816619602099) (lf 123709622509769) (lf 3350935)) (node (lf 47830836387863) (lf 33539064487963) (lf 1585320401323098192) (lf 3424633)) (node (lf 35736342749213) (lf 98531217785703672605851654) (lf 16980484301) (lf 10940039198)) (node (lf 7046897705) (lf 15101206673) (lf 1711436585663037500) (lf 105565599039546))) (node (node (lf 1171471) (lf 4094107701) (lf 14832853195) (lf 3342663)) (node (lf 84628054252200188107210772) (lf 68723570860061) (lf 860261) (lf 95667175669776)) (node (lf 53330676293657) (lf 14564270279) (lf 1666395641519685682) (lf 11677319203)) (node (lf 12550791339) (lf 133605361344659) (lf 3350935) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 16241279054) (lf 1335443) (lf 1335443)) (lf 3154468879) (lf 9003002018649834406036) (lf 3359007)) (node (lf 1543675923) (lf 101717107859607) (lf 68725718556701) (lf 3375457)) (node (lf 8043492070650799079562) (lf 7084401006900703232156) (lf 127008761233574) (lf 12482723864)) (node (lf 368681) (lf 6241755149) (lf 139104664576213) (lf 16912769148))) (node (node (node (lf 13356032135) (lf 138553095848026) (lf 13356032135) (lf 13356032135)) (lf 1417361) (lf 53332287348821) (lf 3309875)) (node (lf 14161240211) (lf 66524279021593) (lf 139103053652125) (lf 3285391)) (node (lf 1302559) (lf 630857) (lf 15235375275) (lf 102265050841116)) (node (lf 100616656707719) (lf 5302214671) (lf 1693419987324829752) (lf 105565330604086))) (node (node (node (lf 13624254603) (lf 138553901154406) (lf 13624254603) (lf 13624254603)) (lf 133602810945683) (lf 136904298930377) (lf 3473729)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 15101305049) (lf 3187075)) (node (lf 53328528793625) (lf 117661167575174) (lf 843855) (lf 105563719991326)) (node (lf 15637749927) (lf 63228026200147) (lf 139104664527037) (lf 119859250413626))) (node (node (lf 43432789811215) (lf 12685058227) (lf 121510733373595) (lf 3162451)) (node (lf 50029859676187) (lf 106115557187765) (lf 1908965) (lf 9664225296)) (node (lf 106113677910161) (lf 15638077641) (lf 134706483585203) (lf 12483584058)) (node (lf 1417261) (lf 5973385299) (lf 3383707) (lf 136352327729216)))) (node (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 96218677297294) (lf 1540279456911376406) (lf 3490079)) (node (lf 3422740499) (lf 101167352037526) (lf 123709890978005) (lf 3514795)) (node (lf 1286173) (lf 1581121) (lf 15638257865) (lf 14362001432)) (node (lf 1417385) (lf 15906480331) (lf 139104933028021) (lf 11677491246))) (node (node (node (lf 9740205152083657170950) (lf 136354475212896) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1581201) (lf 66526963769431) (lf 3424567)) (node (lf 10182981059645553156114) (lf 136902151184567) (lf 1843415) (lf 3424627)) (node (lf 1288046537603203086) (lf 1876169) (lf 15839346858) (lf 117658213859356)) (node (lf 127005875364007) (lf 53331750412365) (lf 136904835801273) (lf 119858981978166))) (node (node (lf 11476885643) (lf 133603213598867) (lf 1117015867454554312) (lf 3178821)) (node (lf 100615985488019) (lf 103366643826842) (lf 15101272225) (lf 3416479)) (node (lf 18143888220177) (lf 4899528713) (lf 1941737) (lf 119857371365406)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 139104597278908) (lf 126456320278586))) (node (node (lf 43433863667727) (lf 12416622741) (lf 990912328639266970) (lf 3408215)) (node (lf 32437673615371) (lf 103916399665309) (lf 7047274567) (lf 123154966773776)) (node (lf 123708011454621) (lf 50033081278475) (lf 133605831098546) (lf 1335374)) (node (lf 7315365933) (lf 6241853525) (lf 3522833) (lf 14630469699)))) (node (node (node (node (lf 2617434119) (lf 133055269191766) (lf 2617434119) (lf 2617434119)) (lf 12953444521) (lf 119311441748119) (lf 3309861)) (node (lf 10134659219) (lf 35737953558569) (lf 139103053766861) (lf 3178857)) (node (lf 121506840682651) (lf 1441187618913452064) (lf 16712016073) (lf 15435874328)) (node (lf 1876141) (lf 14027432077) (lf 9150688575524852891828) (lf 123156980039726))) (node (node (node (lf 2885787659) (lf 16241279077) (lf 2885787659) (lf 2885787659)) (lf 63225610002451) (lf 66526963769417) (lf 3391803)) (node (lf 17044108140563) (lf 864792845495992488) (lf 1761439) (lf 3342709)) (node (lf 720663361889681550) (lf 125358554317000) (lf 1639370194458083372) (lf 126454307012636)) (node (lf 8486285992611741450374) (lf 15101206733) (lf 136904768684216) (lf 126456051843126))) (node (node (lf 9887797121270329483274) (lf 1482805) (lf 1558296054712647706) (lf 3293509)) (node (lf 118209782145159) (lf 35738222026805) (lf 13060754226330580041762) (lf 9663873040)) (node (lf 53328528777233) (lf 7047159881) (lf 1990771) (lf 126454441230366)) (node (lf 102815948431499) (lf 133605361361107) (lf 3227907) (lf 12885450816))) (node (node (lf 96217938911371) (lf 1499191) (lf 68725987057755) (lf 3359067)) (node (lf 102815008792731) (lf 139100906021021) (lf 6913024039) (lf 136349106503696)) (node (lf 319523) (lf 14698504331) (lf 68727329415253) (lf 14631067738)) (node (lf 15906218155) (lf 14832804051) (lf 3375385) (lf 16643981379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183a42bc36d067d 0x2166324860f8dba 0x1b74324485b8262 0x217e42c832090bb) (w 0x554430c0fb0261 0x218e41687630fb6 0xc8c329c5ed0ca5 0xc8c2f5865090cb)) (q (w 0x3ac16b48678c2e 0x21ae36486c690d3 0x21be2d5886d8c9a 0x1422438c36d08ad) (w 0x1b24349487389c2 0x1334363c6c710eb 0x55426648778b5a 0x21ee307868e90f3))) (q (q (w 0x1b74361487d826a 0x18f636e863c90ff 0xc8a440c1690999 0x22162d6888390da) (w 0x1c5a43fc87f0c65 0xe4c42b48878882 0x222e2f586ca9113 0x85a30cc5ed0c31)) (q (w 0x10f438d488d83ce 0x224606a8860911f 0x4ca449c0bd0529 0x95c008489581f6) (w 0x1b3c31548978316 0x226615182828c57 0x168a44dc2e50639 0xb74434489d84f2)))) (q (q (q (w 0x53c062813490d3 0x22861368258913f 0xb24451c63d0c91 0x22960aa82e5063e) (w 0x1572453c6130269 0x6dc28548a98a82 0x15d2456c5151157 0x216409a48af8b12)) (q (w 0x1b5c34848b18642 0x147c2dc48b38daa 0x22de17f82d6916b 0x1a5245cc77b0021) (w 0x22ee32886958d2e 0x1ac433648bd8996 0x17a62f486368cdb 0x192a45fc87b0995))) (q (q (w 0x19fa460c6d50dae 0x231634788c38dba 0x18fa463c5eb0c85 0x2326308863f8dae) (w 0x42463c8c70d09 0x230c369477f8efe 0x233645e83209197 0x42467c78f0021)) (q (w 0x1e0400847718ee2 0x1dbe3b780108f03 0x188419885e70cc1 0x129c251833e91a3) (w 0xc1c10285d891a7 0x235e45d832091ab 0x446089800b0221 0x16b2089c6dd0c65))))) (q (q (q (q (w 0x21b42d646339116 0x236608986489117 0x18e246dc23b0595 0x13cc2e948dd8bd6) (w 0x1b2433c48df89e2 0x105c471c61311c3 0x239e36e867491cb 0x17a430948e98d86)) (q (w 0x1db63b6801091d7 0x2082319c6330cf5 0x23b63f187b50546 0xcfa477c1b70531) (w 0x239c347449f893e 0x23ce36b86d491e3 0x19d22f5c5eb0c2d 0xa8c41b461790ba))) (q (q (w 0x68a33ac7b90fce 0x1dec3cd82ef043e 0x217610087cd1036 0x1dee40d877b0345) (w 0x175247ac6570661 0x68a47bc4f109e6 0x18823c7c8490f1e 0x16f22f3c1910bce)) (q (w 0x7ec16a46218b12 0x15ca47dc2f111f3 0x15c16a48fd89e6 0x79c29b48ff85ae) (w 0x240e27085329203 0x1a02335c6dd0cd5 0x241e33b89058dae 0x16e2484c515109d)))) (q (q (q (w 0x19b430a490b8b12 0x243628a881c8cdb 0x18de31b86c9114d 0x1e6c487c8e50269) (w 0x6dc28649118e92 0x24560db82169227 0x245e3af854f0ea5 0x246617282e30e89)) (q (w 0x246e3a082e30fb1 0x247639582ed0f55 0x1e5448fc5530fc1 0x248e43381349243) (w 0x42492c515122d 0x153c3f549278ed2 0x2072495c7e11253 0x42496c8030a9e))) (q (q (w 0x13cc2b847778eee 0x61c0df492f89da 0x13bc27985ba837f 0x24ce02c85369263) (w 0x24d63cd84370f51 0x1cec41c84871049 0x7f41048536926f 0x1ade36486b69273)) (q (w 0x8e249dc6dd0d65 0x230418f493d83a2 0x9d416b493f8b92 0x228c165494184da) (w 0x59c38b4943863e 0x251e36785da928b 0x25260c880030c36 0x16b24a5c5110b55)))))) (q (q (q (q (q (w 0x11042d6457d8afa 0x253e2bd8762929b 0x159235ac6d70d69 0x192411d85ef0d66) (w 0x1ace156871a8bdf 0x254641b82a50e35 0x1c5a4a7c94f0ec9 0x176c00149538542)) (q (w 0x15ec2b345db8bba 0xa1c43f85ae8bbb 0x2556156871690ff 0x255e15082a30e45) (w 0x1e52451c8a30599 0x19124acc7910546 0x15ec2e445ed8bda 0x2536152894c8c8b))) (q (q (w 0x138e0c684ed09c5 0x256e02b80590a75 0x257602980550a75 0x14ca4afc2a30645) (w 0x75c10b49618a82 0xa9438a4963834a 0x15e416e85d692cb 0x25a62a085d292cf)) (q (w 0xa1224fc49b093d 0x25ae18f88d991b2 0x25b62ec827b0ba5 0xb2a4b7c2010bb1) (w 0x145c2ae4971847a 0x25d629e855c92e7 0x19ba4bbc4090bb1 0xf5c337c6570d9e)))) (q (q (q (w 0x15ec40943d78662 0x25ee28885ae92f3 0x1fba4bec2f50bad 0xb9c398497f854a) (w 0x15740e985269303 0x260e227833e8a4f 0x16824c2c3ff067d 0x261e2dc85bf04f2)) (q (w 0x15ec4c4c43d0b59 0x26360e985be9317 0x6fa4c7c1e9042d 0xa644c8c295039a) (w 0x1c2638480109327 0xcc400189470cad 0xc940e882c08caf 0x26561e1833e928f))) (q (q (w 0x265e2dc84f3130d 0x6424ccc25305b5 0xb742ec48d191a2 0x267620285d29337) (w 0x13224cfc367069d 0x94c14c49a191ae 0x7840e681a29347 0xb6c14a829904ea)) (q (w 0x15c24d2c25305ae 0x112c2dc49a78812 0x7542de49a98a4a 0x21ec26449ab8b72) (w 0x4c24d7c131135b 0x94c2bb49b1818e 0x26d612482949367 0x3a24dbc6d70c21))))) (q (q (q (q (w 0x195a019c033055e 0x1432157c37506ee 0xb324dcc36f06ca 0x26ee07689b11192) (w 0xc7a31bc6370509 0x15bc2cf49bd85da 0x222c18f456f84e6 0x42e08582d69117)) (q (w 0x12fc3db83d10f69 0x23c426649bf897a 0x26dc34049c1882e 0x270e1568322936f) (w 0x26524c1c44d1305 0x9ec16a4995877e 0x21ec26649c584e6 0x1bc1dd8133138f))) (q (q (w 0x272e07681309393 0x26c4063843911c9 0x1b7c0a28702939b 0x274623f8460939f) (w 0x13224e9c1cb042d 0x19a24eac45f118a 0xc1bc85e50c8e 0x2766129857293af)) (q (w 0x168a4edc1cb0379 0xa2c0d185bf0a92 0x15dc13989db0362 0xda41f4850b0ae2) (w 0x14cc1a7899f066a 0x15140d149db89c2 0x27724efc59313bb 0xcfc4ef85730496)))) (q (q (q (w 0x73c0de8517039e 0x1e8c3b485090a1e 0x50418f49dd89c2 0x49416e879512b2) (w 0x1cac4d282d905e6 0x274407d80ef0f26 0x1b5c36e864b0cfe 0x11fc2e286d50da6)) (q (w 0x103420487a90f56 0xcfc2bc858b0b1e 0x10a43a485710f3e 0x12fc21284b70692) (w 0x14f43ce89dd13b6 0xdfc1be804f00b2 0x1da429d853306e6 0x1b5600584e10f46))) (q (q (w 0x15dc0f5859304b1 0x1da427086d50ae2 0x53c38549a58016 0x237646e867a93b7) (w 0xb7416c49dd850a 0x23ae475828493c3 0x153c3d249e38262 0x19e443a84c893cb)) (q (w 0x21d64f287988cf3 0x10544f3c8e30269 0x271e4e3813093d3 0x354472c8e50261) (w 0x26964d2887493d7 0x142a4f6c1eb1331 0x27c60d889ef8a32 0x15c40f185930346))))))) (q (q (q (q (q (q (w 0x1e8c3b484e10daa 0xc9236ac9a510ea 0x138443a49a58612 0x225c0ff81ec93e7) (w 0x1b544f985770a76 0x73c4ef49f38ed2 0x12ec1a785090a1e 0x14a42b8838110ea)) (q (w 0x1e8c3b486d513e6 0xbfc39546d58672 0x11fc24087ab13e7 0x27de063870a93eb) (w 0x1c2a4fcc9db0e91 0x198419849fb8882 0x1e540b3870a8cc3 0x27fe21e870a93fb))) (q (q (w 0x27ba500c3390701 0x277a0d9c1a30366 0x15c42c981b3032e 0x1da436a887509c2) (w 0x23042e546d58f46 0x280e2aa85b893bf 0x16ea502c8b30b89 0x1a5c33d4a078a42)) (q (w 0x28260f588968cf7 0x282e34c86531379 0xb2a31dc6550c75 0x21ec0994a0d85ce) (w 0xac0df4a0f8996 0xcfa508c293052a 0x1e8c36a8a138a86 0x285646284ca8dab)))) (q (q (q (w 0x4c250bc1270e55 0xab43854a1981aa 0x197c34686bc9437 0xa5a2c2c3310b0a) (w 0x238420a46bd83a2 0x287e0558294943b 0x2886287802d0531 0x147428581cd0b7d)) (q (w 0x28960f6853a9447 0x289e28e81b10a15 0x28a62c6824b0ae5 0x28ae1c08005069d) (w 0xd3a32dc65b0661 0x1424516c50b005e 0x16e2518c511145f 0xe045124a338a2a))) (q (q (w 0xd3c0de850e944b 0x92c1268a25000a 0x138451785190346 0xf7c1ee84010ae6) (w 0x1da42a28543067e 0x21d427086d50f46 0xb740758a168dab 0x28962c485d2942f)) (q (w 0x15d251ac1690dcd 0x118251bc58d0496 0x23c42634a3981f6 0x197e32f83309477) (w 0x15c42bb82730b45 0x131c36385a8947b 0x17642ea84790af2 0x3bc4f98792947f))))) (q (q (q (q (w 0x19bc19849f381f6 0x1e5411b86e68cdf 0x1a1634b86849483 0x174a521c0d50509) (w 0x282c2644a458936 0x14c402d83809417 0x286c3ca4a478a66 0x163c25185d29437)) (q (w 0x11fc2e987aa9493 0xbcc16b4a4b88f2 0xb440fe81ec949b 0x24d428885a8949f) (w 0x68a528c7a9145e 0x28bc28c8a5383f6 0x9cc3d183810976 0x15c419c876900b6))) (q (q (w 0x138429889030aee 0x294a52ac8750daa 0x9cc3d187690a3a 0x288c12a81bc94a7) (w 0x28bc01784210022 0x28f452985090a16 0x16c52785710bb2 0xe543b489030aee)) (q (w 0x14c43d18a55067e 0x1da643a86d509c2 0x222a527c5150ab9 0x5e43734a53855a) (w 0x4cc48e806f0f2a 0x1b5c36986110b92 0x117c33f86810dba 0x5043d5872b01de)))) (q (q (q (w 0x19fe037813282f3 0x1a0614a802b0525 0x1b9a36ec0590701 0xadc2de4a5580de) (w 0x9760c5825c94af 0x167a0dec1870379 0x13cc2d0459f89e6 0x96e0c5825a8b43)) (q (w 0x16720f6c18903d9 0x62c12c459d89e6 0x2276279889c84b3 0x22822d1c4f30b45) (w 0x13cc2b748a18316 0x6060c081d88adf 0xde20ecc4e70a25 0x13ac2c343798652))) (q (q (w 0x160e27585828a27 0x90a122c1830489 0x60c12042438306 0x13a6274853e8483) (w 0xf621edc32b07b5 0x5fc0d443d98656 0xd1e19383468353 0x263a26fc18509bd)) (q (w 0xca44eb453f80fe 0xabe19482ae8b0f 0xa0d9c0090365 0x179400145e38bc6) (w 0x177e2ef80028bcb 0x642001c5e10005 0x18740c845e18c36 0x64630f81908c37)))))) (q (q (q (q (q (w 0xcc230ec6590661 0x1b5c30443318cba 0x180636486008c13 0x180a2fac6b10be9) (w 0x1a5c30546038d2e 0x17de32a85f68c17 0x1832302c6550c09 0x1b3c34d460d8caa)) (q (w 0x195636786628c3f 0x186a311c6cf0c45 0x1b4430e461b8da2 0x196636086a28c3b) (w 0x196a2efc6c10bbd 0x1abc001465b8d82 0xcc635783308007 0x197a2f1c68d0bc5))) (q (q (w 0x191c2fe465d8d1a 0x18a632386288bfb 0x1792318c6470c61 0x61c00845e58c8e) (w 0x6560ca8010830f 0x420c6c18d0021 0x62c00841898312 0x64e0c980108317)) (q (w 0x42323c7730021 0x1e14008465f8e8e 0x1a363c480108cc7 0x4234bc7290021) (w 0x1b94008469b8f1a 0x2600481a28023 0x68a006c00d0345 0xcb426f400f801e)))) (q (q (q (w 0x10042b741a389ca 0x15be02b893289bf 0x2722351c1431375 0x53c4e646af82a6) (w 0x6ce27881b28d63 0x2c40c5834d07d1 0x17640fe800e8d83 0xa542d9889d04f2)) (q (w 0x15cc28781cf037a 0x1c05580b1069e 0xe0419c839507d2 0x16c25b84b5145e) (w 0x21d427089030a62 0x1b263d186d50ed2 0x2832367c63f0595 0xa3445046d181e6))) (q (q (w 0x34004818a8daf 0x1ca6171831e8dcb 0xc823a3c3250f29 0x26dc09947738ca6) (w 0x1e262f1862e8f0b 0x10523c6ca1b0b5d 0x1842499c5ad11d2 0x3bc50c46cf8d9e)) (q (w 0x269e1ff89a69377 0x27262b984010aed 0x17924e6c1330e91 0x275e09a80d3019e) (w 0x28362e588cb08c1 0x2966173848701e6 0x63252dc58b1465 0xc7a52ec0db01ae))))) (q (q (q (q (w 0xc8252fc2e5055a 0x13745184a6193be 0x298e05583e89463 0x15742df82051279) (w 0x2c41f4493d8a2a 0x115619c845494cb 0x1444191886d0b5d 0x24493486d8aba)) (q (w 0x15d2533c00d001e 0x6942864a698796 0x29b607789b094d7 0x5040bb870b0e56) (w 0x95406b829494df 0x16ec282829294e3 0x157429e8a6094e7 0x10f450e4a618a2a))) (q (q (w 0xbd42ec4a1d8c26 0x29de2bc857094eb 0xaba52dc44d14b5 0x14f42e24a7987aa) (w 0x29f6465845e94f7 0x31c22f89070829 0x291a53fc3d1087a 0x158c2e284dd0a7a)) (q (w 0x1a0c46186b70da6 0x1d241e880ef08be 0x2a0625b84b90f36 0x2a02499c0cb1265) (w 0x1eac23c87a90af6 0x1e74252872b0946 0x1e9c3d1833f092e 0x28cc43a44978d92)))) (q (q (q (w 0x1e8c19f84090806 0xaf45334497892e 0x117a43ac7a30576 0x1c2c07789b1136e) (w 0x2a060a081710e92 0xb9c0798a7d0b91 0x185e30b832294fb 0x2a0e38580ef14fd)) (q (w 0x2872542c2ff0bad 0xf445378a1d818e 0x5c638581710e92 0x224a537c0cb0829) (w 0xa9449948938476 0x291c2aa8a2e9267 0x31c0a589e8950f 0x1bc3858a89887a))) (q (q (w 0x1b9c1e887991517 0x12e43a484db078e 0x1e9c24b84b70f36 0x158a546c7a90d92) (w 0x28c42d44a8f8d6a 0x25a43d54a318ac6 0x153c3d28a310af6 0x19dc47386b50d86)) (q (w 0x1e643a480c7082a 0x1e6c1e8842d0972 0x101438586c90f4e 0x1e8c19f8a8d0886) (w 0x291a221c7a9092e 0x31c20a4a318a82 0x12e44738749151b 0xab42bd85ad0d86)))))))) (q (q (q (q (q (q (q (w 0xc7c4b385ac9523 0x19f447386530d86 0x31c25c87489527 0x2a443d58a93082a) (w 0x1e544ff870b055a 0x5c60a083d102e2 0x1aae274865d0d55 0x125c0b884b70f35)) (q (w 0x7620b8c6c90f4e 0x186e30d89ff8d42 0x5c63d481710885 0x5c60b884b50f39) (w 0x270a221c14b1361 0x2a4630789c38c92 0x16fa53ec48714f9 0x8b443a855b8ab6))) (q (q (w 0x5c4226849709b6 0x19fa54ac7a3067e 0x18644de831f142e 0xa6c2b186bb0ca6) (w 0x15e420685bf09ba 0x1e945198515150e 0xf1c37381510a9e 0x1e6426d8a950f2a)) (q (w 0x12d43ce83d10e92 0x1b243d384b70f36 0x5c422684970972 0x25a2206c7a3067e) (w 0x125c20687ab0b2a 0x10363d1833f02e2 0x175c2a4827514cd 0x16544d585bd0ba6)))) (q (q (q (w 0x121c5404a178f46 0x2792540c1770e56 0x1cac48e848714c2 0x24f43d24a878f56) (w 0x1e5454381750a9e 0x13643cd83d11502 0x125c50b87ab096e 0x1e8c19f8171089a)) (q (w 0x1e9c3ce840d0282 0x5c625a87990d92 0x28ba206c5950ba5 0x15e42de44978a2a) (w 0x1caa49ec5c90536 0x5c423c84a91506 0x117a50bc6c90f4e 0x136a540c0ef090e))) (q (q (w 0x1e6c3a48a17077e 0x1ea40b884b70972 0x5d454586e6942f 0x15ec24381789507) (w 0x167a0bcc72b0b86 0x2a1e2ec896904f6 0x5e43d58a8b8a96 0x1e6c3a483d11506)) (q (w 0xce426984b70972 0x1e9c3d4879902e2 0x285e3ce8a170d92 0x1a0a54ac23b05ad) (w 0x28405d4a978d6e 0x1572050c12d0252 0x1a0c43585a90a22 0x1a74241865c9533))))) (q (q (q (q (w 0xeb41a181a308ba 0x239c49d84130ac6 0x144427a85a90d86 0x150c54c855d0a4e) (w 0x1e6c1e8857b0706 0x1e843d184b709aa 0x10b43cc81710f2e 0x2a6e3d486c90f4e)) (q (w 0x5c254eca9908b9 0x1b2419c8a870a8e 0x2a6c3d58171094e 0x14c250bca170f3a) (w 0x28d41904a9b872a 0x14ca51ac55d0782 0x15ac4fa830d03da 0x120452585d90e56))) (q (q (w 0xe4c54e456b88f2 0x13844f249f586e6 0xdf42b589f4953b 0xf2c54e8a470a62) (w 0x1e643d486d50ed2 0x291a2b5c7a70f3a 0x1b5454e89691536 0x1eac3cc856b0af2)) (q (w 0x8dc50d456b8f4e 0x1b9c34a888093eb 0x157451a83c10ca2 0x28d63d18a669103) (w 0x14642ae83b51101 0xc241868795146a 0x292c2ec859105ba 0x120439584790a96)))) (q (q (q (w 0x2a7e0b089a094cf 0xf221ecc66f07b1 0x2a8628c855d046a 0xc3451a854f0f4a) (w 0x1764395859b0672 0x11e42408a4b150e 0x1e7c3cc85410abe 0x2a8e1d484c69497)) (q (w 0x241447086910826 0x23c42094aa58d06 0x11741d383ad098e 0xf445258aa5954a) (w 0x2a9e3cc879f0f36 0x28d2554c4bf0e91 0x166c19c830d1542 0x2aae0e381d89543))) (q (q (w 0x1b9c11b85110f19 0x131c1da83bb0aba 0x1a0c482886b0d22 0x17544f98aa88f1b) (w 0x24ec2b18aad8af2 0x14c426384dd0d1e 0x117422f8373074e 0x2ac61198a34955f)) (q (w 0x17642cd82011436 0x15043d48969150e 0xe6c4fa83c89437 0x16b4288855d1436) (w 0x27d62a087a90b52 0x157c349886b155a 0x8dc4fe4a1b8a82 0x131c26483bb0dce)))))) (q (q (q (q (q (w 0x12fc0b089cc93fb 0xbfc17a872b0f2a 0x17540eb82cf0f26 0xebc2bc85610a6e) (w 0x21ac23089f506e6 0x1a4c50d86190bda 0x1e3455789fd0d32 0x1e7c5538a4b0a82)) (q (w 0x1ea42af87ab0f32 0x27361e88aa48f1b 0x1e743cf878d0ad5 0x12b4257833e8ad7) (w 0xc244fac5d90f1b 0x5240aa872b0f2a 0x27d439549fd8f46 0x27ce3d180ef13e6))) (q (q (w 0x27cc23083af0265 0x230c34c86190a82 0xdcc22e49f38d1e 0x1da427083cb0a62) (w 0x1e7c4fd856a9437 0xc2c2ea456b8f52 0x2676201899c9497 0x8d4553c22f1469)) (q (w 0x2ace0b3831e955b 0x17142e481f709d1 0x2ade28b8508956b 0x27ec3d44ab98692) (w 0x171428889749577 0x13742b249758b52 0x59c0b28a40957b 0x1d2452a81349483)))) (q (q (q (w 0x157425f80bd078a 0x1e941a485170856 0x27cc5544a558a9e 0x18643d5854114aa) (w 0x21c44b949f38d32 0x29044f9899d08ae 0x230c55783cb0e16 0x150455d84c30d1e)) (q (w 0x21c62a787a50f56 0xed42ae85170ad5 0x21c42a084c3098e 0x153c3d284590f56) (w 0x15ae55d89cd0f36 0xf3c0e3861d13fd 0x21ac22e85a90b5a 0x1b6636986d91186))) (q (q (w 0x2a6432d83cf08b9 0x171455a853d0d52 0xe9c1dc83b70db2 0x1b662bd854f076a) (w 0x1ab40ec832f1569 0x71c13385e70d4e 0x17242d485ad03ee 0x1a4c479886b0b8a)) (q (w 0x1b64438c4c70d22 0x1e5c3d0856b0af6 0x2aec2a787a90ece 0x176419a8aa08ad7) (w 0x1e942a08a870ba6 0x12043d5872b0a9e 0x157c2b5847908fe 0xd24284456b8986))))) (q (q (q (q (w 0x27ce2708ab88db3 0x27fe1b483650ab9 0x1e5252ac9f30da9 0x29544f24a998646) (w 0x29043854a558f4e 0x9c011808c9483 0xeec0a0850f0dce 0x249c26384c9069a)) (q (w 0xdf41cc83930d22 0x138450d8531120a 0xf9419f854f0f4a 0x29543d1876907ba) (w 0x8e2b587a71576 0x1e9c01189f313c9 0x138451e40238ad6 0x1b5419a89e51437))) (q (q (w 0x15ac3d387a30a82 0x8c3cd8aa50796 0x2a745234a559576 0x1e9c22c87690666) (w 0x1e6c52a8aa50796 0x8e55d856b0046 0x15c252ac4e10a61 0x28c254ec58f07ba)) (q (w 0x11643d28a6709c2 0x1eac2b58abb0f4e 0x8e2a7802308fe 0x15ca2b5ca410999) (w 0x31c3a44a418b22 0x299e192816b0e16 0xce42ae8aad0791 0x16a42888a87066a)))) (q (q (q (w 0x17642e9857904f6 0xaac0c84aa18f52 0xc84191825f05d6 0x8dc11a8795146a) (w 0xf6a0c8c7670f42 0x26620984170132 0x21ca155c4bd0e91 0x1d1a175c6d50a2e)) (q (w 0x27fc43943198632 0xdec51a833f0a32 0x29540fe827b0b1e 0x15042ec85d31206) (w 0xeac4eb47478f46 0x12f43a489db099a 0x238401c86190d26 0xf9c20989270cfa))) (q (q (w 0xd2c51e86610796 0xbac19a83530682 0x1e5c3d087a30daa 0x138449a879b0ece) (w 0x19bc04c40398e8e 0x1da204cc3a90772 0x19be3d1833f07be 0x21cc1f3834b124d)) (q (w 0x19bc19a8517147a 0x240c52a805b06f6 0x1d1c3d5848b0072 0xe623c87a309c2) (w 0x1314373822f0321 0x1a2c249856b0776 0x1e5c3d0865b0cba 0x124e1dc856a8323))))))) (q (q (q (q (q (q (w 0xe2c26689fd0555 0x194c34a84930322 0x2a8419a86cd0d96 0x1ea43d58541150e) (w 0x1e7449a84790986 0x16a455585ac8323 0xc8c14082408927 0x98411b879505ca)) (q (w 0x104c20b83d304c3 0xea41dd84c50dce 0x275e25e89f88ad7 0x171c2b589f9899a) (w 0x24ec47986950aca 0x1b14365865311ce 0x68c24986cd0d86 0x1974350869d0c5e))) (q (q (w 0x122c3cb87a10c3a 0x11da2b5c53d0af6 0x29440828aab8a52 0x299c3ca82e50f26) (w 0x171c2d682dd0536 0x1a4434988f310d6 0x14f449a879b0f52 0x105c1e5893513f2)) (q (w 0x2ab649a879b0826 0xb740a0829b0631 0x1b0c2e384cd0b5a 0x238447388f30d26) (w 0xee41a18aad0cee 0x11e429e856b06a6 0x1e9c2bd89350f36 0x644246872b0f52)))) (q (q (q (w 0x153c3d2879d0072 0x9842b243198046 0x1b0c329893b0642 0x16a40d187950d9a) (w 0xf4c34e862f046e 0x105c32e86e70a22 0xeec262855d0826 0x1e841da83a90772)) (q (w 0x9862bd848b0f2e 0x124c365869513f1 0x1e5c3d0861d0d42 0x8ec55e44c58af6) (w 0x299c4ac829514a2 0xa6c05e879b05ba 0x1ea42bd89350b5a 0x299c1808a348ad7))) (q (q (w 0xc843ca8233045a 0x21ac2d6829b0ad6 0x1a3c34986531276 0x24d43cd84cd0d32) (w 0x105c4eb87a90af6 0x98426283530686 0x1e9c24589350f36 0x644246872b0f52)) (q (w 0x153c3d2879d0072 0x124a130c3190046 0x27e2262c61d0d42 0x16a4288855d076a) (w 0x238447386930d86 0x6442bd831904c2 0x24d43d480390f4e 0x8c3ce854f0f4a))))) (q (q (q (q (w 0x15043a38a868073 0xe41f684890f56 0x8c3ce854f0f4a 0xa543c8403988f2) (w 0x2f42b3823b0502 0x27cc3b441918536 0xdec298426187c6 0x12ec3ce42818a86)) (q (w 0xe601c80230633 0x1aa436288f31569 0x15ae2bd865b098a 0x2ad424986590d51) (w 0x19dc47388f30d86 0xedc2b583cd0826 0x15ec2a783a90772 0xf362a7857b10e2))) (q (q (w 0x22a43738519154d 0x1a5426383b50776 0x2a84543859b0d96 0xf343d5854112d2) (w 0x1e5c3d0854f0f4a 0x157c26187a90ece 0x2ac22b5c0390f36 0x8044d087950606)) (q (w 0x64420a459b85ba 0x1ac03485e48323 0x64402e83d30112 0x97c0e386a70bce) (w 0x15e42cf85ad0926 0x21ac2cd8a3f0baa 0x57c2fb88e71276 0x1b9c34c868f0d26)))) (q (q (q (w 0x22a41da83c5098e 0x12841a985170e56 0x1eac2a0849b093e 0x1e8c2a783cd0f4a) (w 0x1ea43b387970f42 0xe43cd80230f3a 0x26202ec56b0abe 0xee42a784c511d2)) (q (w 0x179c3534069876e 0x124c0fb8267038e 0x17142e485a90b5a 0x19dc47388f30d86) (w 0xfb450d83cb0826 0xee41d4854f00d2 0x8c4eb879c80d3 0x26447086930992))) (q (q (w 0x1e8c1db80690b02 0x1ea43b387970f42 0xe43a387ab0f36 0x153c3d2805d0f4e) (w 0x186a034c0230f3a 0x7dc13381c706a6 0x17242d485ad14a2 0x1ea43b387a10b8a)) (q (w 0xdec337406b8f4a 0x21cc175851714aa 0x1ac1e58a768133 0x239c479886b0826) (w 0x131c34786910d26 0x1e6c3a380690f56 0x1e9404c834109c2 0xe402e87a70a9e)))))) (q (q (q (q (q (w 0x1b9a034c0230f3a 0x5040268053011a 0x131c26489270776 0x1a4c1b583650696) (w 0x295429d88e10daa 0xf2c1f3846b0826 0x27fa029c34109c2 0x14c50d87690a82)) (q (w 0x138404c8069134e 0x1e6c3d1854f0f4a 0x1e7402e87a70072 0x8e01183190046) (w 0xe618f88bb0991 0x1e8c50d83350ed1 0x1ea44fd802280a7 0x143c1b4850a8047))) (q (q (w 0x1a61718a9e80bb 0x291a035c3b50ab9 0x2362708a55072a 0xb6c16c826f04b5) (w 0x64645f81308133 0x71e1b683711151 0x7ac0fbc10305b1 0x5b4541874884cf)) (q (w 0xbae28487a482db 0x6f42b982790529 0x151405580b1001e 0x291c1f481cb005e) (w 0x14c28b805d10e6 0xcd419987a309c2 0x2c1f4405393ca 0x12d450b43198702)))) (q (q (q (w 0x153c26e82ea86d7 0x105433b86b50ac6 0xd9c1b8870b018e 0x5b40bc42eb885a) (w 0xf44011879f0f52 0x34c157416d8f36 0x104c20c8431012e 0x24ec22e8567075a)) (q (w 0x171436988e71186 0x1e9428b855d0a7a 0x5b426d84790a9e 0xdac1a983c305d6) (w 0x12d43a4879d07a2 0x1e843d3857b0972 0x1e6c3d587a90ece 0x14a0b6c0230f3e))) (q (q (w 0x1e7c0b686c9096a 0x78416c40538046 0x21ac4ba416d85e2 0x12dc029417991e6) (w 0x2a02029c0230f3e 0x138a175c611120a 0x15044548a470a2e 0xdac19983c3076f)) (q (w 0x8c3cf84b500a6 0xf36129829286d7 0x153c3d285171151 0xdac36483c307a7) (w 0x8e02980230f3e 0x172414d85790b75 0x1a4432988f3063e 0x29841da84cb0d32))))) (q (q (q (q (w 0xaac3ce40538a2a 0xed428f88a88557 0xfb601781bc86d7 0x1422218c54b0ba5) (w 0x9721f6c50b07da 0x11ae14c829704da 0xc8a24dc0db0376 0x2a9c1e444c58536)) (q (w 0x16ea2b5c55d03a2 0x111419f45818536 0x146c36c459b8896 0x14341a086b08c37) (w 0x11dc0e680eb0e16 0x15ac2a28529146a 0xcd419c8401145e 0x28cc4c385bf0b32))) (q (q (w 0x1e6c3cf87a30a2a 0x5b411e87928803 0x18be15b88750f22 0x12ec01184010555) (w 0xd9c51744018f3a 0x194c26246598a12 0x8dc34c85bb0f2a 0x22241e484cd080a)) (q (w 0x15744ed83b506da 0x8c3d1837b0a52 0x2442262c42d0f3e 0xea41d589db13ee) (w 0x19be216879b025e 0x11dc07589db138d 0x1e5431785ba8d43 0x158c2b488790af2)))) (q (q (q (w 0x19dc47086b50d26 0x1a841e58473082a 0x1e9c25d879b13ee 0x13143378515085a) (w 0x1e7c28a865909ba 0x1e7420084bb0046 0x2442200c9e50556 0x1e6c06383a90756)) (q (w 0x261c216859b0e16 0x1e54029891d093a 0x1b9c1d089db046e 0x1e8c1da83bb0aba) (w 0x145423c87ab025e 0x10244c3449d8046 0x2a62262c5151466 0x15e42dd829b10ea))) (q (q (w 0x11e429e85450b8a 0x100c1cd88568c5f 0x15744ed862e8cdf 0x1a4432988f30cde) (w 0x131421684c70d32 0x1eac3d18515093a 0x261a24ec02308f2 0x2792317c3350a3e)) (q (w 0x150c2ae449d893a 0x100424e879e8d43 0x28d2200c79d0556 0x16fc100849d83a2) (w 0x25a428a85d90b2e 0x24e42ec46a78a82 0x1a9c01146a98a92 0x1b162a3833e8d63))))))))) (q (q (q (q (q (q (q (q (w 0x8cc34c87730f29 0x8041da8a35099a 0x15742cb89fd05ba 0x25a428a81c70bb2) (w 0x1ac436ac42d0a82 0xaac3cf89e50046 0x8b43ca46b18802 0xa6c0e88323146a)) (q (w 0x16e42df85970db3 0x8c3d1849f0a36 0x1e8c33783d28e8f 0xf4c3a389e487a7) (w 0x52426586990ca6 0x127c250836b0e56 0x1e8c20086b108f2 0xaac3cf879d0046))) (q (q (w 0xdae172831e8557 0x16ea1e9c2e50641 0x1762200c5970566 0x175a358c54905fa) (w 0x96a3a3c59705f2 0x96e16a82d9015a 0x1dce0a780c71381 0x1ea619a836f130d)) (q (w 0xaae3ce84b50555 0x127242bc5110a11 0xce42b5849d8a8a 0x18bc4c385bf0b32) (w 0x153c3d285151466 0xacc2de48718f46 0xb5a488c59910eb 0x168248ec2f7048e)))) (q (q (q (w 0x21c4011493584f6 0x152418685d890e3 0x132c45d86d892b3 0x8b4373879502d2) (w 0xe6c2b58a35078a 0x16fc2cb81d1076a 0x1454519855d08f2 0x8c3cf85410d4e)) (q (w 0x7442df456b90e2 0x279236cc5210d4f 0x14544f2456b8ad6 0x5c419c898710e3) (w 0x8c2b587a30c5e 0xcd419c817092eb 0x261e438802282e3 0x261c4ebc9951151))) (q (q (w 0x1e8c2b5817112ea 0x39605b80e48ad7 0xc41ab803d0cad 0xf604583b30112) (w 0xf5401e806f1551 0x1e844e8845d079e 0x166c1c187670f2e 0x1e6c38581650f46)) (q (w 0x17dc01187a7139a 0x1a3c461866b0d32 0x10b4155847f098e 0xf3c53c403d8ad6) (w 0x1e8c444853086af 0x15fc04d82ae8707 0xabe1ab85630ad2 0x117c15784dd0705))))) (q (q (q (q (w 0x22c018803506ae 0x230c49d803d075e 0x1a6434781650bee 0xed41e084c70dce) (w 0x1d9c3d085430aba 0x11143d1859b0a2a 0x10b44e6879b0e16 0x8c3d382ab08fe)) (q (w 0x19bc36a403d8ad6 0x15ac01187a31152 0xabe01e87ab130e 0x267a1abc3b51151) (w 0x22043ca4383805a 0x267416e8309067e 0x1e8c0e385410bb2 0x12043958479085a))) (q (q (w 0x1d2425f879b139a 0x1e9c15582af06ae 0xf43d5856b085a 0xf64f2879f130e) (w 0x5c4155c9950d41 0x8c01e87a31306 0x1da201ec9870ad6 0x13841b38659083a)) (q (w 0x163443a42af90e6 0xf3e12988f886af 0x24fc16e82e50f26 0x1e5451a870b02ce) (w 0xf5614d82b70572 0x14ea2b5ca2307d9 0xf9c238892703c6 0xd5c1458a350aee)))) (q (q (q (w 0xf9c2bb457f8b7e 0x19ae24f8a248bef 0x4c236ac2e500a5 0xce422946e7818a) (w 0xb5a3b3c3330e57 0xabc4f2476984a6 0x15d2157c987007a 0xf523c9c58d049a)) (q (w 0x16fc2b585790b1a 0x153c3d284e11466 0x8c01e847f130e 0xf563d582af0f3e) (w 0x142c1f6834b0afd 0x13841308a2f1446 0x153c43887a510e6 0xf415783d50f3a))) (q (q (w 0x12742ae42618046 0x175417f84b287ab 0x16e224ec589144a 0xf4157858910e2) (w 0x1752130c02304c2 0x29942b942af8a9a 0x94c508456b8ae2 0x186e270861a8aff)) (q (w 0x16e42df858d07a9 0x5c43d189950a3e 0x98401e86c9089e 0xcbc1a340238046) (w 0x2542f285870cce 0x117422f8021008e 0x7b2010c4150826 0x10e4537403d83fe)))))) (q (q (q (q (q (w 0x127c206833e82e3 0xcbe545833e84c3 0x1a4a010c3d10041 0x13240bcc69102f2) (w 0x71c4ce845087ab 0x1b1c264440d8a82 0x199e19a84b28b0f 0x4d2363c5610509)) (q (w 0x4344f646c981aa 0x1e862c585708f3b 0x15040e3899d067d 0x1e9643286988f47) (w 0x1eae199833908a1 0x8243ac3951309 0x132434788e71186 0x90631682408043))) (q (q (w 0x25aa316c4370999 0x1432440c2e5047a 0x19ec35c48898396 0x249e19c8a8a91f3) (w 0x104a4b5c3d10829 0x15ec445497587a2 0x31c1e889e8930b 0x11744838418930f)) (q (w 0x58c1568884933f 0x231e46382cc93a3 0xcba4edc0c70269 0x8c3cc432f91a6) (w 0x27962cb85bc8047 0x16e24f6c5970bad 0x18da4fbc5d30cde 0xe842ae49f9818a)))) (q (q (q (w 0x16c42ae49fb867e 0x24d24fec54b0ba6 0x24d62de83250812 0x117a2d0c4050b41) (w 0x2ac0c34a1781e6 0x154c3d94a258056 0xab43d284cc947f 0x282e2468a0a94a3)) (q (w 0x29863e1843d0e19 0xb6a532c2ad0f85 0x22f41e94a6783ce 0x138429d4a6f88fe) (w 0x29e617385ca94ef 0xb6a4efc9df07a5 0xab401c4a8383d6 0x8a437440398882))) (q (q (w 0x3d407b85e49517 0xc7c13485c89533 0x228c1e9426985d2 0x129419f42e985ca) (w 0x120403444a98952 0xb7c153831e953f 0xb6413782da854f 0x3c006876c9543)) (q (w 0x53c1ea4aa78f7a 0x15ec23f84bf0e96 0x111c38687c30f72 0xccc21687bd0b36) (w 0x153c3df88730f82 0xdb445487c506ce 0x15ec2b1444786e2 0x1a743e181a31553))))) (q (q (q (q (w 0x120c3dc865d1306 0xeb422e847f090a 0x111c3da83d112ea 0x1ef447388c31276) (w 0xccc21687bb0f62 0x1efc43987c106a6 0x22a43e283670a9e 0x124a223c37106da)) (q (w 0x260c35287c30af6 0x121424187b90cba 0x1eec3d887bd08fe 0x1f041a98333085a) (w 0xd9c2a787bf10e6 0xdc41b688a90f8a 0x29ea34ec4470d86 0x260c3e1855d0af6))) (q (q (w 0x1b4c34e89cd0f72 0xccc21687bd088e 0x153c3df88730f82 0xdb445487c506ce) (w 0x219436d444786e2 0x1ba42e282ad02c6 0x89c114853d0f5e 0x1f0c386855d0af6)) (q (w 0x1e4419987bd1306 0x1efc43987c10aa6 0x22a43e283670a9e 0x1ba22e2c37106da) (w 0x5e411484c70776 0x1ee42a98791085a 0x22a43e2857b0b8a 0x1efc43987c106da)))) (q (q (q (w 0x5e61b883670a9e 0x1cb4263c10505b1 0x1b5416e82ed0f5a 0x1edc3d7816700a6) (w 0x1ed422382270422 0x1f0c225850d0e1a 0xd9c2e287b902f2 0x154c3c8854f0f7e)) (q (w 0xdc41b688a90f8a 0x31c037887c82f3 0x59c1dd874b099a 0x8a43d786e9097a) (w 0x1c343dc87b5044e 0x1e44216844f0896 0x5e434e87b70aa6 0x1ba44e8870c82f3))) (q (q (w 0x10b411382290f5e 0x1f0c2bd85530f22 0xdb445487c502f2 0x153c3df88730f82) (w 0x5e63d9837106ce 0xf562bd847f07a9 0x1c32223c009154d 0x2a943da444f829e)) (q (w 0x1d2c25f89bf0f66 0xf5623f83d5089e 0x158c2d484dd10ad 0x19dc47386b50d86) (w 0x1efc38680c7082a 0x1ecc3a583d10a9e 0x1ee425b84b90f6a 0x10b43e1857b07aa))))))) (q (q (q (q (q (q (w 0x171628a87be87ab 0x260c3d982ab0a9e 0x166a34ec7bd089a 0x1efc3da85150d42) (w 0x10b43de854f139a 0x1a743dc847f0f66 0x11da1eac7c107aa 0xcfc075840307fa)) (q (w 0x1ba42a185290d5e 0x1454114855d0a12 0x1ee40bc842d0f7a 0x1efc25e874b096a) (w 0x1ecc2a987910a9e 0x11dc07586ae8d3b 0x142411485290dd2 0x1d2c25a87b90aba))) (q (q (w 0x1e442a787bf097a 0x2a2a294c7b30aa6 0x1b2c34a84cd0776 0xff429485110b52) (w 0x1f0c228857b0806 0x154c22787910d3a 0x12f43d987b90e96 0xf543db84b50976)) (q (w 0xf563e08179085a 0x12d425d869d0819 0x1e443578a8a889f 0x1ecc3a5855301de) (w 0x1ee4206872d097e 0x10b4493832f095e 0x26743de87a302f2 0x2a6c4b4432f8a82)))) (q (q (q (w 0xcbc28a85b109c6 0x15043d1844f0f6e 0x1ef41ea87c51152 0xf5603787b2865f) (w 0x10363df854f0f65 0x113e20283fd0ae1 0x844294c5530f21 0xcfc2a189030f66)) (q (w 0x1034270850f089e 0xcbe0bc87bd065e 0x143234ec0fb0d5d 0x1a743a546a18422) (w 0x114425d84bf0f6e 0x1eb429b86a10a2a 0xefc37487b91202 0xce41e0839d0726))) (q (q (w 0x1efc1978179085a 0x11462a987910a9e 0x135434ec2290791 0x11442a98791065e) (w 0x31c386432f82f2 0x1a860f382d888a3 0x113a197c32f0f65 0xff41f4485789c2)) (q (w 0x273613785d6924f 0x28ee23f8a3b12e9 0x1f0c3868a5f0f5d 0x243e063890e94bf) (w 0x113622682ab1305 0xf4c16e85d90f89 0x133434c86530642 0x1ba43d787ad02d2))))) (q (q (q (q (w 0xe4c1e082271202 0x150c52783b50cde 0x1ee42a98791085a 0x153c3df8515089a) (w 0x85a545c7bd0f66 0xbc34e8a4f0a56 0x166c1a78a2f0052 0x1ef428a844d1516)) (q (w 0x153c3df832f02f2 0x1a763d985530f22 0x3ac07f86af0e95 0x1eb439681e705b2) (w 0xc841e982dd05da 0x5a426686990ca6 0x8a43d786e90776 0x10144b487c5044e))) (q (q (w 0x10b43de833f0806 0x1ecc2a9879102f2 0x130c21087aa9517 0x1eae34e8a8b065e) (w 0x15742818455148d 0x5e421084d5096a 0x1a742a787bf065e 0xcbe3d987ab0f72)) (q (w 0x8a43d789d10dd1 0x1c343e0857b044e 0x150419f87c510ae 0x1a743e1832f0a86) (w 0x153c2a987bf0f22 0x10b43de81790f66 0xcbe23c84c882f3 0x117222ac3fd14c5)))) (q (q (q (w 0x1a762648503918a 0x1eae23189070825 0xe02462c24d05a9 0x274629d8533072e) (w 0xc92223c7bd088d 0xdc419f4a8b8602 0x1db444b85f6954b 0x9342c685728edb)) (q (w 0xb6405682d4954f 0x49c1038064955b 0x3bc0994125824a 0x2abe0af8726840f) (w 0x143c28881a510fd 0x228c1904ab18a12 0x2ad613783149147 0x2a40c54ab98402))) (q (q (w 0x15c413982589577 0xf8c2bb4abd8aee 0x2b060f28098957f 0x85a561c1b7052d) (w 0x6f2562c189030e 0x2b1e284850f039e 0xc82564c1670e31 0x14c2565c2e302ba)) (q (w 0x12ca01ec53b007a 0x2b362eb85d50742 0x2112567c23d0acd 0x8f41414ad19262) (w 0xcb4272894895a7 0x177c2f9805e89cb 0x9c014850e80bf 0x36c06b88b88053)))))) (q (q (q (q (q (w 0xa4c06d8aba8be7 0x14542854949852e 0x36c0e581be95ab 0x46a0dfc2950526) (w 0x2762059c0f10166 0x147c2ae40f18b12 0x68455285ba95af 0x962552c2591142)) (q (w 0xe54137853905a2 0x14e62a385d30baa 0x14ec16884650bad 0x15ac2dd88a108e2) (w 0x14e419f859b06e2 0x16242b985710162 0xbd415f4539889e 0x13c456882590baa))) (q (q (w 0x169429c81a10336 0x16242b985710162 0x152417e85d48a73 0x9b427786e50a8f) (w 0x16f44d585b91142 0x15cc2b880b10a72 0xe5c29d45398b12 0x1dc37145d38a66)) (q (w 0x1b43784ad980e2 0x105256ccad90ea6 0x3b439a4adb81aa 0x132256ec7cb0ea6) (w 0x7442dd4adf891a 0x13c4372833f0a4a 0x14c429d8aa703c2 0x15ac1408471154a)))) (q (q (q (w 0x15c4058844f0836 0x1514299444f8ae6 0x1b7636e82d88a4b 0xf7c29982090a76) (w 0x1b940f085d3067e 0x16f445089ab04da 0x16e427785730162 0x2b1a552c571089e)) (q (w 0x2b861c08005069e 0x2b8e2b884710ad5 0xcd457183e30db9 0x14ec2998209154a) (w 0x1b9445081e10ba6 0x13bc4d585bd04da 0x15c4058844f0b72 0x584393444f8ae6))) (q (q (w 0x1f8403b874e8dbb 0x34004868c9143 0x243b74aa59082 0x27523b7c7d5001a) (w 0x3c3b74ae387a2 0x2b9608482d88edf 0x1d74004800d0cbd 0x1dc2573c75d001e)) (q (w 0x1fa4004800d001e 0x15cc4e4889c95d3 0x2bb6040877095d7 0x2bbe03f80810329) (w 0x2bb253ec57b14f9 0xeec2654aed80fe 0x2bce2c385ac95e3 0x143a57ac05d069d))))) (q (q (q (q (w 0x13842854af789c2 0x2bee13a82d495f3 0x96a57ec3410a1d 0x25dc2cf425b85fa) (w 0x25de0ee82168b3f 0xb6257fc5490a65 0x2c0e0ed8b018402 0x167257dc26d15f5)) (q (w 0x12043a2459d8b3e 0x110438c459f88fe 0x6d414c4b05905a 0x2c261dd84cc960f) (w 0x167c39c848d105d 0x25e64bc880e9617 0x2c36380857b0df9 0x25aa587c5890ba9))) (q (q (w 0x79c57d46798cf2 0x2c4e0f389d09623 0x29a258ac1e70a75 0x13bc5174a698af2) (w 0x24da58bc4ed066e 0x2c4419249379616 0x12dc1f44b1185de 0x7fc5734b19896a)) (q (w 0x88c10e8ae69637 0x234c24f84b2963b 0x2c7e204878d0736 0xda590c1dd0a49) (w 0xf2201bc361002a 0x15c16b43618672 0x2c8e139827b138a 0x2c96117823515cd)))) (q (q (q (w 0x25b2263c2ff098d 0x2c7c2ec4b278a82 0x154c3a44b1f8baa 0x2cae2a987529653) (w 0x1752596c2a10e09 0x2cbe2a0859705f2 0x7442dd85cd0ab9 0x14843ae86d90cde)) (q (w 0x2cce0b387049663 0x194434a806b0999 0x1c9c0b0832080d7 0x2cd62ec82dd05fe) (w 0x2cd417f86dd00d5 0x2cc421685410bb2 0x8cc3a7406b8a42 0xefc4fe406b80d6))) (q (q (w 0x1ac3ac86dd9306 0x2b9c36c8b310eba 0xae42df406b965e 0x2cbe2a085d493fb) (w 0x2cc62cb85c104ea 0xf6259ac8d30bad 0xe3405a83590872 0x46c26584c9047a)) (q (w 0xb2c50b80b3023a 0x18f446186090d2a 0xc7c324864b0ca2 0x1d5c39382e301e6) (w 0x25a423c849f0f1a 0x1d2c59a875902ce 0xaec159874f0e0a 0x1d443ae829b04ea)))))))) (q (q (q (q (q (q (q (w 0x2ce28f85970eb6 0x16f205ac2dd165d 0x2b9c2cb8b310166 0x2ce035874d0db2) (w 0xf663ae88d312d1 0xc92304c5b112d1 0x1d3c3adc23702f6 0x1c9c3ac842d00d2)) (q (w 0xc0c54f874e9663 0x1e343ab87271662 0x1d643048479093e 0x16c42db8ae707b2) (w 0x1d343ae85210a3e 0x1ae059842d00d6 0x2cc3ae866f1151 0x235c26643d980d6))) (q (q (w 0xb744ca875902d2 0x10b43ae8b1f133a 0x1b8c3a7836d076a 0x22a459282330ab2) (w 0x1ae03580b315ce 0xf64035859712d1 0x2ce1e2833e80d7 0x249a1ecc30b0bad)) (q (w 0x11fc3ab45b78b36 0x1c9c0ad87048c13 0xdc41b3887291af 0x964005803c933b) (w 0x2b9c592c1b1035a 0x15c42bb858d1412 0x288c5734b3189c2 0x2cde28e850a966b)))) (q (q (q (w 0x2b9c28c8b250a15 0x295429d81ff1412 0x6b44f74b2589c2 0x138457381ed13df) (w 0xce451e4b3980b6 0x12ec04683810bb2 0x7741f68369069e 0x95459c819703fa)) (q (w 0x1d7400380b1049e 0x2ce602d852d09c2 0x14642ec820115cd 0x7560ea82969677) (w 0x28f42b585911675 0x2341c083390d82 0xd34517852d0eba 0x16c59c865f0696))) (q (q (w 0x7745944b3b89c2 0x164c12c81d515ce 0xdec19f83df0ae2 0xbc0168a2f1676) (w 0x2ce432f834d0696 0x16c3a984e10eba 0x2b9c28c8a2e83ab 0x225c0f0834d0696)) (q (w 0x16c27081d5049a 0xd3c00383e883ab 0xd341f2865e9673 0xcfc1bd8b389677) (w 0x291c1f3865e967b 0x2cec59e83330696 0x16c0ea85771392 0x756270875d0a5a))))) (q (q (q (q (w 0xc641f3837f0cbd 0xc642a08a3c8633 0x1d7419a83490696 0x13840ea85d30a66) (w 0x1c25d834e967f 0x197c29281b29683 0xf7c2b885931682 0x2cfc19f853306fe)) (q (w 0x13843ae81d50ba6 0x13842928ae69683 0x142c0d68b289687 0x15c42c98b430a32) (w 0xe04002834f07ba 0x174c59f833f1682 0x1d4c270875d03aa 0x15c42c98b2483ab))) (q (q (w 0x2c9627089c907ba 0x1d74002834f1426 0x28f2509c1d514aa 0xd3459d8b250d8a) (w 0x75452a84e10eba 0x28bc2ab8a548d8b 0x7542708a130d8a 0x1d4c0f48b288d8b)) (q (w 0x284e27081d50a76 0x28f405685cd08ed 0x2c961f385710aee 0x1c14594c43d1265) (w 0x95c2bb83cb167f 0x6c40d6874b007a 0x29540ff859115ce 0x95e2bc84e10a76)))) (q (q (q (w 0x10f449982950e95 0xf2c0588a250e0a 0x15e412b8a3d113a 0x284c32f8b250ad6) (w 0xd241a5805d0eaa 0x75452a86c5066a 0x756270875d0ec6 0x295429d81ff1669)) (q (w 0xccc1b3834b0632 0x7542c6858b09c2 0x295428e8b1a84af 0xcfc59e8a2f0ba6) (w 0x13843ae8b3b04ae 0x95e0ea858d0b16 0x1474285802f1661 0x138452a81ff15ce))) (q (q (w 0x95432f46c583aa 0x227628583ed005e 0x293a499c29704b1 0x174c3628393072e) (w 0x16342c5875d067e 0x22721cbc4e103aa 0x2cd427081971642 0x15dc1cb83670a36)) (q (w 0x754270858d04ae 0x15cc125844e84af 0x2802362c4e1072f 0x25dc01e8b3d08e2) (w 0x113a44ec4e10ae2 0x1b14573889d04a6 0xa40178a2f0a3a 0x2cec058865f0696)))))) (q (q (q (q (q (w 0x1d7412b85710ae6 0xd3a12bc1d509c2 0x16dc2dc84250a36 0x2c002875d0ae2) (w 0x78c29d837f0ba6 0xd2e27081d504ae 0x146c02e828b0b7d 0x162c19f83670517)) (q (w 0x2b9c0f185d30696 0x95c3ae824b144e 0x2b9a1a5c4e103aa 0xcfc1b38a23040a) (w 0x96450485330ba6 0x13843ae858b0b1a 0x75412b800b000a 0x13841a5844f0696))) (q (q (w 0xd2418c434b83aa 0x1d7429d85d3067e 0x27242bb8257000a 0x142a18cc4e10696) (w 0x2b9c28e86c58396 0x15cc2c6831903c6 0x13840ea82570696 0x150c28b833e83ab)) (q (w 0x2b9c12589c904af 0x7a40f18a55158e 0x73c3ae800500b6 0x75443984e10a1e) (w 0x2c40dc865e83c7 0x2a9c2b8857303da 0x6e40f643198b1a 0x15cc058824d0cbe)))) (q (q (q (w 0x2cac3a4434b8ae2 0xf9459f8754913b 0x1d2c44e81b90cbe 0x28f41e58a25052a) (w 0x164c13982790b22 0xc641a587630af2 0x1384287875d033a 0x2b9a0f1c1e303aa)) (q (w 0x143c0e781e303f6 0x78e0ea887309c2 0x4aa18cc4e112c2 0x6e432f804f00b2) (w 0x1d5c52c872715c2 0x15c43a683dd07be 0x92c126826f04e2 0x2b9c4d389c90b26))) (q (q (w 0x1d9428b852504ae 0x143c0e7875d0632 0xdcc2e981d510e6 0x78c299853d0a76) (w 0x93c4e4404f89c2 0x1d74292825715ce 0x754439850f039e 0x13c27081e30a66)) (q (w 0x1f6c21e870e809f 0x78e15b85be83ab 0x20da127c437111d 0xc6612787230872) (w 0x20841a5c887102d 0x10e440143198632 0x9cc14943df8e2a 0x1c8421c88348cbf))))) (q (q (q (q (w 0xa4c054825c8ebb 0xc045734887852e 0xf1c56c488f860a 0x28060658704913b) (w 0xf444b588f90ad1 0x1b9e0a186e691f3 0x282621685bf0631 0x111a334c6290cd1)) (q (w 0x111a509c233045a 0x1ed2513c22b0462 0x584466445188a2 0xc3c2ec48cd85c6) (w 0x107e20f845494b3 0x17ca22ac55310e1 0x93c1a540dd81ba 0xde0e08036849f))) (q (q (w 0x1b920e0c58f1489 0x37c583434b801e 0x18be19b862e8be7 0x1392372c14314d9) (w 0x13c412b4185830a 0x13964978a3c84af 0x1dca24dc0070935 0x1404347738872)) (q (w 0x2c5604085810a 0xede19983b6810f 0x1dba01cc1670071 0x168c2b9476f8faa) (w 0x6d423545a39392 0x24be176893e90e3 0x18ce4ba857b0c65 0x28b643984e11459)))) (q (q (q (w 0x28f640983bb0e01 0x291637083bb0e69 0xe024dac0d71369 0x1cac1e44a6d8726) (w 0x2a9e2788a468e57 0x2b862768ac18676 0xa62583c4cd0eb1 0x3a58dc0d704aa)) (q (w 0x16c0f649b5936a 0x2692592c5330a62 0x5ac54549a582d6 0x25240da81869663) (w 0x2cee13d85ba966b 0xa5259ec1650e09 0x2b1259fc5bb04e6 0x3c34d4ac5801e))) (q (q (w 0x2d064228009001a 0x205a57acaf50a1d 0x2d0e41a882512d6 0x2d1640f857b1045) (w 0x16ba5a3cb270fe1 0x232c2e445878b0e 0x29c16b48cb9502 0x2d2e2a08a749693)) (q (w 0x1c125a6c25315d5 0x16741574b4f887a 0x121c53f459d8a9a 0x15ec4244b5181de) (w 0x2a92424c8451082 0x3c34d88cf0af6 0x21264248009001a 0x24006800f0319))))))) (q (q (q (q (q (q (w 0x91c1a54b5389da 0x2d5e007818696ab 0x43a5acc57b0f85 0x2d6e55682d900b2) (w 0x1ed25aec0c712d5 0x1ec10b4b5f94c2 0x2d8612982d480f7 0x94c1e6802b0529)) (q (w 0x6bc5aa829496c7 0x10f44b54b658056 0x9c012829696cf 0xdbc1b685be96d3) (w 0x2dae053829486df 0xa4a5b6c95d1119 0x6c45aa4b6f836e 0x17225b8c295052e))) (q (q (w 0x1912534c45f14d2 0x16fa459c4c91166 0x14745b9c5bb0b42 0x32c43f4b75857a) (w 0xa1243fc2a5087a 0x8b415f4b77847a 0x9e40e6828f16a6 0x16fc51985090a1a)) (q (w 0xa3e28a84230852 0x2de657d81d116a5 0x2dee15982b916a5 0x1c22322c8c10c89) (w 0x2438e800d001e 0x10bc46847098e3a 0x3c00481888e3b 0x2df65a985a291a3)))) (q (q (q (w 0x1dda5bfc4bb1009 0x202c007800d0012 0x2e0607687388eef 0xfb25c1c133112a) (w 0x6244b04b858a2a 0x2d4c007800d0012 0x2cbc2798597170f 0x2e1a5c4c22d0466)) (q (w 0xc0c18385a515a2 0x1adc3094b879712 0x16ea5c5c5651713 0x8cc5c34b8d8b12) (w 0x2e0607d8b80970f 0x198a5c7c2f505a9 0xbd42ea4b918aa2 0x2e562a8883c9727))) (q (q (w 0xaf415d8b910012 0x2e540064b91970e 0x2e1c15d82bd1722 0x2e445ca800e9723) (w 0x2e145c382bd0576 0xaf45a982b7041a 0x28d25c8cb870576 0xaf415d8b91044e)) (q (w 0x1c5a51ac22d170e 0x20725c3c0d5018a 0x243c04b918aa2 0x1c6a3c0c00d001e) (w 0x2e5637b873b02ae 0x57e0af815b0dbd 0x4b4093804b00c9 0x3cc07d872680cb))))) (q (q (q (q (w 0x2e66077872e972f 0x1c3c3a680c70f99 0x11465c384509737 0x2e1e0a5814f0ded) (w 0x1e02008c00d0021 0x2433147819062 0x198e41e800d001e 0x2a925cec3030649)) (q (w 0x3541434aa5801e 0x2e8607686e6973f 0x2bfa5d1c24d1481 0x53438d4aff83c2) (w 0xa840a6831e974b 0xb2c0228180974f 0x154c4034ba98592 0x61a3cfc79f1757))) (q (q (w 0xac13d8b231692 0x9cc13c8293052a 0x48c03184b09647 0x1b44914063824e) (w 0x2b3e1e88ace975b 0xb2c2b3845b0b91 0x116e31f86b511e6 0x90c2c186310d7d)) (q (w 0x13bc2dc424384ca 0x5343af458389e6 0x121c46546318e3e 0x94c2ba48cb85da) (w 0x231e4638460975f 0x205c410831914a1 0x1b40994a518e2e 0x122432e4bb181f6)))) (q (q (q (w 0x2ace1568ab28cbb 0x2ece10d82210ef5 0x2ed624584890cc1 0x19721bfc37f0a75) (w 0x157c443448b8916 0x2ea40c781a88cbb 0x2ddc11e8ad3003e 0x1d520c7c63d0226)) (q (w 0x53438b4ba988a2 0x2ee64a28816976f 0x6a2460c8c10639 0x7c2f081a98c46) (w 0x2eee0148af48c47 0x1c5a5dec48d0e6d 0x3ec3aa4bbf8072 0x1dc0994bc1902a))) (q (q (w 0x2f160e583ec9787 0x15cc5e3c4e11259 0x19245d387169793 0x16ea5e6c63d1797) (w 0x9ec5e44bcf8a2a 0xc460fe85c30622 0xb945e6cbcd0591 0x2f325e8c7b50fc6)) (q (w 0xc445e6c81f047a 0x1f343f182e50f6a 0x4d2188c1d70eaa 0x2a6406882870036) (w 0x183c089863d059a 0x24fc21f8649176a 0x2084476888b063e 0x1ed43bc88190fea)))))) (q (q (w 0x10fe3f1815505ca 0x2a6627081ad166d 0x10fc2c6877b125a 0x7740eb8bc90af2) (w 0x207c11e8bd0887f 0x10fe0eb87b5087e 0xc7c23c8141024d 0x18f4342864908be)) (q (w 0x232c16687370c86 0x2c6440a80af01f6 0x286c1e582e5096a 0x75c2e1881b125a) (w 0x16342c9827d11da 0x2c662bc87550fc6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(16,156546838408199490898281799097936335093792),(17,1425454),(20,127008760782983),(25,693282995252667918627511648273),(27,1188999232510689289),(28,4464548965583463874585),(30,1017924578943811722),(39,133606166216734),(41,616563959642325039907743432736),(46,127008761258150),(47,1541626551262151097847801211600902),(49,41875225666782005104206695762565955729),(50,544755279439118145865691332752),(52,3579082729848245280797),(53,1139547606466412574),(61,788223404419457159),(66,95668115996815),(67,8929066404873044705419),(70,1094504467327066330),(76,8929066404872709161106),(80,66498742345067554189582476),(89,1026937277300441233),(90,16980541501),(110,824246153117778006),(114,381162111102365693441758055586132855504904),(120,9335174031210079281335),(133,986391685037965471),(136,981886983952629915),(137,3383607),(146,544755278406032920444406988938),(175,79171347030045),(182,106115422855322),(184,12618009843415447429145),(188,14564114486),(192,1342097980676988938),(194,29922832695026112912244742),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,68627440168401673616968937451056193582),(200,29319845686869884500394006),(201,95117554827398),(202,99515601338502),(209,23757373539),(212,14352026281799475060742),(217,8744797146709144993927),(222,819750800968704134),(223,8486331036855090659487),(224,1139544312226996437),(227,16980320457),(234,1116994968142667834),(236,1621353597059530792),(241,1121523865061171383),(246,837765199746654346),(251,846779545692643467),(259,10551947455322220896270),(288,14757656497436332810258),(289,36272091640008663909163026),(290,11289920815357093109778),(295,123159664599129),(299,130307766149332),(300,837769598330101906),(301,76473487157030168680571050),(302,1089973376486105234),(304,76473745632148873740386504),(307,103366643654795),(308,114859759342597481028821024),(320,15168397517),(325,75264155684704996470218931),(327,136904701567127),(339,11806208973589042167833),(341,1044960472976752845),(343,139104597016749),(372,4611978784841578840090),(373,10588994098295986184221),(392,35560743577887957336800638486036062294),(396,136354475982937),(407,1585388571379564576),(408,14794739153262386675778),(419,12027736546106405347334),(421,1026919683100868776),(427,1121529912375042229),(432,1008923428546740368),(437,11806479192865622130720),(439,136903225057464),(444,1486230763086635018),(447,124259512172683),(449,119311374540951),(459,1121530463943147701),(475,1139543761263132873),(486,1094477526137757862),(487,1094478076094898349),(489,1441220604597854240),(490,819684821075894287),(491,2028463815567242959403672777801746),(492,1139544860908757149),(493,12470512453668838203410),(495,117654254461006),(502,8560329705972183711912),(512,1139547610493149365),(518,15436529718),(527,119861331779735),(536,139104597278925),(543,291313611248061470121001925483824706707487),(545,10551929440373620023313),(547,819754099772031030),(550,1121523865866739929),(551,1121530463943147702),(552,117659958239255),(554,136904835448911),(557,1032479775976032695517148831794),(565,8929061901822569136274),(581,122408351372412926619615298),(585,113652309244507546731610184),(587,1121523315976618184),(589,8929264565456209174663),(590,5132066197314388150353245138157755),(591,1139536064883155144),(596,1026944424931295389),(610,76171514204268464082493656),(611,1139531114798727325),(623,136355885244595),(625,16242229475),(626,9298276039463033012434),(628,200118431744044),(641,1589821252104241226),(649,13724936103172250435636),(658,15168020650),(659,9150648036531136757960),(660,100067235717174),(668,1139547611231699126),(671,96218408804491),(675,139104597008557),(685,136903694885048),(693,9003105606939157643476),(695,15838961803),(702,13872496542212319518776),(703,73450729886136926427529384),(704,136905574121529),(705,16711983320),(706,2515308503280075497729613917339700),(707,36573843403009611417452576),(717,1121521666105204940),(718,9335169527058145902765),(719,1134992874514653275),(720,1135041812513890484),(721,9298276039463032750258),(731,75264044968212307621019794),(738,1121524412534538294),(745,15168282794),(749,14351864145614343323654),(750,13651153631026661179442),(751,14647012050793696149510),(752,14315123789751604543522),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(756,3449143),(757,3514655),(758,3547451),(759,1445753894462185570),(761,968374537145409671),(762,3481873),(763,1094498968963268755),(766,3350805),(768,3449113),(769,3514649),(770,3547417),(772,8043492053604476100638),(773,3514653),(774,3547421),(775,3383583),(779,188570606698528),(780,3547423),(781,1121529913381937353),(782,14499591248083033849922),(783,3187043),(784,1139547611231617208),(785,2069053383298060412922936460328983),(788,3350827),(789,3186995),(790,12987052816778589241376),(791,1135044011537137865),(792,1035914782559445025),(793,309521584070549424160954171448),(795,16926990841650492131688462),(797,3547447),(798,3383611),(799,3416379),(802,11843372711803125203004),(803,80273610948675),(809,3547457),(810,3187015),(811,2028448957264014187361744988487686),(812,1044962122311344342),(813,14647165200672710262850),(814,6863017558368784269427),(815,1103483076057931942),(816,15052993570294320398402),(817,1035926881885814886),(819,8265136760399987286172),(820,2711851),(821,76473745663678469782593736),(822,2744607),(823,125359158403281),(826,9150593972441799458873),(828,284755528881373903497283764246),(829,3514711),(831,10551893412126692425745),(832,101167352135815),(834,3514715),(838,1089951383434608754),(842,3514721),(843,702641815480746012),(845,1116972981198831736),(846,29319845736440270149992480),(848,103366643802266),(849,26296350451642499535708185),(851,136904768684201),(852,139102986518701),(853,32946918311657541894422572),(855,3579064710499651502097),(856,139102986395821),(857,1008872843427455033),(858,3416435),(859,3449203),(862,100616656699542),(864,69823509818040105039192202),(866,127558852821161),(867,93696068076206599713513494),(868,10551929453568162258958),(871,1292566082363998234),(872,11585118278274758623261),(874,616563959642325039907743424544),(875,837771247530205330),(876,16711876777),(878,9335174022963675234521),(882,10551947485558790660121),(883,10551785325185745502233),(900,98967590600728),(910,136129065463174156754390326623185152573474),(916,11806208973589243494429),(917,8265118743802790084752),(931,1139547609687875765),(941,8265010643116403966108),(942,1089994262777110615),(947,123159866687693),(948,1094478076094898330),(950,601707171482019217629267410998),(951,837768498281513018),(952,864771402066083904),(953,3579060207452397232153),(955,98967590600782),(957,963869287847886934),(959,981864992377716826),(960,1008905284121591904),(962,1562766664964194318),(964,11326598117525976858630),(966,1139536064882999453),(967,1135006073687965820),(969,1121529911972421813),(974,1094495118525128843),(975,15033811040),(976,1121529913046376658),(977,139103523512524),(978,194068164837408),(980,76171514204266814009647305),(981,27506309415048039130251290),(1060,76171477310752275358351477),(1067,133606166700245),(1068,2629919),(1069,1445673074652561430),(1070,7896075762185391259694),(1071,157784281153568),(1072,10551947470165694996502),(1073,5801383230797183359292692140400662),(1074,238048629948448),(1075,157784281120800),(1076,102816283074587),(1077,3449209),(1078,71334297747781722267123744),(1079,1445722008624889912),(1080,73146875099735434166681735),(1081,133606233923782),(1082,1026942225236975816),(1083,36574286124865180886564896),(1084,12986944725439260139551),(1085,2892063),(1086,1589788262728384526),(1087,4464580488031405129753),(1088,309519768837001462063827255318),(1089,207262304370720),(1090,4464634531777360625696),(1091,8929061902373466046630),(1092,127558852591785),(1093,36574286084320138514333728),(1094,102816082608270),(1095,7121294485151041167390),(1096,86441553801713007995387935),(1097,101167351095319),(1098,10551947470165694996494),(1099,1094477525801844870),(1100,11437526296992653131814),(1101,1441220604597854264),(1102,1013424825727049743),(1103,10551974489564368805902),(1104,864777994169081871),(1105,2398346977998295793690),(1106,309514328670813196232205615135),(1107,1891529437762207758),(1108,16980443344),(1109,1044962122311065775),(1110,1121523315976364207),(1111,1139547611231568050),(1112,2398346963154150539278),(1113,309521584070576447957808676896),(1114,136905573990601),(1115,1139513522008596634),(1116,963850593868234838),(1117,2892097),(1118,1445708812874547232),(1119,1292586425543950368),(1120,209461327659064),(1121,3383643),(1122,1094478076094881962),(1123,27808651491857247890653210),(1124,2580767),(1125,37783211917454912755327005),(1126,3579082725450198769693),(1127,1134987379708313724),(1128,8412526040113959207050),(1129,1139536065151606984),(1130,139102986444973),(1131,711654509541335070),(1132,1445686270402904086),(1133,1414228693312036890),(1134,2810167),(1135,16980418780),(1136,3449175),(1137,2810143),(1138,26599578080260235488083990),(1139,3383639),(1140,3088727),(1141,1292563883072307222),(1142,9150548936445525671993),(1143,1040432131183337622),(1144,2892119),(1145,3416445),(1146,14315123807345938333762),(1147,16980418748),(1148,34760233285634986286137366),(1149,106115422896301),(1150,133606032556210),(1151,103366643826827),(1152,129755929600175),(1153,133606502359210),(1154,3416411),(1155,2842967),(1156,1135044010932404326),(1157,1139547611231748312),(1158,1121524414682021974),(1159,26599578080260235488075790),(1160,1121515068766740661),(1161,1044962120432017583),(1162,1040432130981970062),(1163,15436333086),(1164,1134992872366907451),(1165,8929061886975671803965),(1166,842273747780214938),(1167,12885426223),(1168,12886327360),(1169,2398328948755641057294),(1170,136904835317790),(1171,981904030141407378),(1172,126456722743360),(1173,15436611648),(1174,15436791894),(1175,37783211921949165929889821),(1176,16711983288),(1177,56221839824645732097507474),(1178,623997044361322215168565248160),(1179,1135030266030686301),(1180,13557538989),(1181,3383667),(1182,114857140314784724117061689),(1183,37783211921949166198521888),(1184,102816753819802),(1185,19647258443769736931311642),(1186,963823652343128097),(1187,9150454358654328406176),(1188,828762947891486858),(1189,1693481561117065272),(1190,13872496542762679066649),(1191,9298275992726473170974),(1192,1117015859333111863),(1193,963817603619823671),(1194,963836846482661433),(1195,136343804387383),(1196,139102986281117),(1197,15167873163),(1198,15167774859),(1199,1441218405574565920),(1200,16980394154),(1201,96216797241383),(1202,66525688438839),(1203,139102985822269),(1204,16980541660),(1205,12618090910408166268950),(1206,139104060407989),(1207,139104060407981),(1208,11585073225236054728730),(1209,129757875929289),(1210,12618090910408166268998),(1211,96218878623886),(1212,1135040155125456974),(1213,1693481561116835896),(1214,1139544860908855483),(1215,9150449786876590481433),(1216,7084252354570109820987),(1217,1121521666642092236),(1218,309521584070535900715876286496),(1219,284753715345052483775252078606),(1220,13872496542762007986201),(1221,113643639274792352479641625),(1222,136903694680233),(1223,96218408665227),(1224,69519986937908557633470598),(1225,8486326530506415587462),(1226,125359426797777),(1227,9298280542513307254996),(1228,1094477526070542490),(1229,139104060407869),(1230,133606166700233),(1231,27808651550416138681237526),(1232,3579082729848245288992),(1233,1094477526070509718),(1234,1139516820946149533),(1235,133605831188693),(1236,1121530462063894697),(1237,136905573990569),(1238,1292586425544015904),(1239,29319845722898681519357974),(1240,10551929440923711389721),(1241,1094498968359362743),(1242,68915560944106289157628051),(1243,2842911),(1244,127007620407462),(1245,86441553801710807428620317),(1246,11806479192865420607517),(1247,819742551074037814),(1248,29319698144468883111936022),(1249,1855549571292463129),(1250,134702725243050),(1251,29319698112917294823981078),(1252,133605831123122),(1253,10551803340134145040406),(1254,1139544860908757171),(1255,702640708921843736),(1256,124259445063818),(1257,96218677321870),(1258,29319845736440270149648410),(1259,1139538264376221908),(1260,1099011914909311159),(1261,10551929440923711381518),(1262,1544765462205054998),(1263,37782916774043986845720608),(1264,102815746965565),(1265,16926990841650492131721238),(1266,1139547609419415733),(1267,1544752266454679566),(1268,26599578134303431016497166),(1269,26599578080272879938953242),(1270,1139547609687883957),(1271,127008761045161),(1272,127008761110697),(1273,133606166683849),(1274,9335115476166841434269),(1275,76473745668182069678473425),(1276,16926990841650492131713038),(1277,8560316192426536075464),(1278,1121523865061089449),(1279,15839338695),(1280,711616573571579927),(1281,1121530463540412625),(1282,1589839395724034140),(1283,136905573728425),(1284,1044958273215070297),(1285,37782510927659966457446429),(1286,37782916774058281436413978),(1287,29319845686869884500393998),(1288,8486331036855090659496),(1289,106115087368246),(1290,1562802403186180128),(1291,12765561280206010277917),(1292,10551929453568162258970),(1293,76171477315283916290687186),(1294,10588976081698453446681),(1295,950360688727310483),(1296,8523413676186859257991),(1297,1121523315976634537),(1298,116009685147786),(1299,869294795721416758),(1300,1121529913046130869),(1301,8043744298621432561863),(1302,1094502268303753416),(1303,1044962122311319752),(1304,139103389302988),(1305,136905574113496),(1306,16980582593),(1307,1121529911972389045),(1308,12765561280205473407007),(1309,309519770017737215563648335942),(1310,1134986279256858705),(1311,12214255663),(1312,1139544311555596466),(1313,11437373169657520209951),(1314,702640713217220636),(1315,129757540466892),(1316,1139544312227045589),(1317,1139544861982498973),(1318,869297544366366874),(1319,136905037242576),(1320,74961665921269635337429024),(1321,36574286084320138514137113),(1322,133606502359242),(1323,1121530462130938039),(1324,626468994619191868047584755868),(1325,1121529913382019285),(1326,1022417731398590602),(1327,792356585627828931104357138464),(1328,1116992769119412278),(1329,981902380739747991),(1330,9150404751430072582169),(1331,102816284008602),(1332,7708172377343631389729685710012442),(1333,127558852591655),(1334,119860794843274),(1335,37782510941179012280967200),(1336,1094475876803010707),(1337,75264635322574957228515506),(1338,1139540462862344379),(1339,133606166577322),(1340,14020088505352482938909),(1341,1711498158918238300),(1342,37783396492986989851140125),(1343,299616249518986732073845473305),(1344,12765709898993713274909),(1345,102816283836555),(1346,1139544860908806301),(1347,9335169527061367455956),(1348,36573216146123571549315086),(1349,869295895300276381),(1350,12617969311018800898073),(1351,1878064824006230098),(1352,1292599617871151129),(1353,849303339624973870246088081440),(1354,103366643630131),(1355,3039579),(1356,1121529913381609641),(1357,129757540491469),(1358,1139544311555875029),(1359,3579078226248617910301),(1360,102816485294234),(1361,12986944727638820380743),(1362,8929251051358054056050),(1363,125909249769676),(1364,13651153631026661310546),(1365,8744779129014718185626),(1366,103366643761299),(1367,5829873742162616893457),(1368,571996609764109550677930729494),(1369,11806461196059701379097),(1370,9298023808193931870364),(1371,127008761258182),(1372,1135012671898673308),(1373,98416425255046),(1374,8966135548799832473746),(1375,1094498968963571890),(1376,15369781466),(1377,1040432681274695830),(1378,564555066033151200969620537478),(1379,8523413684433464967302),(1380,981838051121045537),(1381,1441187618846122001),(1382,76473561110659443088392348),(1383,111829918476942290041921591),(1384,15369437304),(1385,11437499272096421175334),(1386,136904701657254),(1387,136905037054153),(1388,86871082655759),(1389,12617969311018801094687),(1390,837756402579128347),(1391,12987070831177165439005),(1392,1876186),(1393,284755528881373903497283764250),(1394,846779545692659851),(1395,810742502202261534),(1396,864790096045736000),(1397,9298276039463032791218),(1398,7084337941660231131200),(1399,815247750492995727),(1400,12986944727638216015889),(1401,36574286124867380446691360),(1402,1040455773099180166),(1403,133606166544550),(1404,133606233923750),(1405,102816753819818),(1406,127008760971335),(1407,139103389049005),(1408,102815948423322),(1409,102816082665626),(1410,1117012560865607769),(1411,106393736979049514258399262),(1412,12986944725439192760337),(1413,1135026963334570077),(1414,9298248963432396005392),(1415,1139547611231781052),(1416,869297544567840928),(1417,1017933375103950986),(1418,124258371461295),(1419,15504023766),(1420,22381953668460763378125648576070842445809045913659),(1421,1094475325906346131),(1422,98967791845406),(1423,9335115476167445512380),(1424,15168037037),(1425,134702725259445),(1426,1062973769357050028),(1427,16980345013),(1428,4464634531228745654297),(1429,10603585566),(1430,711604479078096926),(1431,16980541628),(1432,869295895300268189),(1433,711622071800832030),(1434,6789226074074862731402),(1436,8043744303020015943879),(1437,1121523863249158325),(1438,711622069653323793),(1439,9187523484988258820246),(1440,1116991675178483832),(1441,846824135148410040490903928854),(1442,9298249001915302977622),(1443,990897483285495872),(1444,846779546229465235),(1445,139102986444987),(1446,76171477315281164759933111),(1447,711635267551420446),(1448,309521584070549423607439925273),(1449,124806650757288),(1450,8412557571359201657000),(1451,68915413320611904489603206),(1452,9150404784419448447030),(1453,65893947393870761792094364),(1454,103367400738063698075312153),(1455,1117010367546597430),(1456,1094478076094898346),(1457,1094477526137757831),(1458,68915671629080378624761991),(1459,103367622207080622914215958),(1460,101167351849095),(1461,828762948696760467),(1462,1017916331868340363),(1463,1040432681274720431),(1464,69823878640316744065187990),(1465,9298280542513306992820),(1466,76171514204268461733347497),(1467,11437499272096421175318),(1468,1022419932166848682),(1469,1121521114201645228),(1470,76171477315255875388407976),(1471,14429143118),(1472,981870484633411611),(1473,86446239585456102966550542),(1474,9187519004478308466856),(1475,1008885483583037465),(1476,3039519),(1477,1292596872448065586),(1478,1139547611231748280),(1479,1139516821147631786),(1480,126458199195695),(1481,1139544861982597307),(1482,1008892088102420513),(1483,711654509138894875),(1484,6862891406993494630427),(1485,963872585442344983),(1486,1139516820946329760),(1487,11437373169657520111647),(1488,10551803352778528759833),(1489,1139544311555645621),(1490,1008859097451470879),(1491,11806208974138932191257),(1492,963870386419318807),(1493,15033172015),(1494,19647110815760756311769105),(1495,1099011913835569335),(1496,86441553675605619815735313),(1497,963869288049025110),(1498,123315045737123898500644930),(1499,963817603619627039),(1500,1008923970047057953),(1501,1040455773099180175),(1502,7895909093815544946774),(1503,64681995898348245719982140),(1504,8043744273324812230683),(1505,10551893420373096783898),(1506,8560329705972183711911),(1507,133605898240086),(1508,1099011914103930966),(1509,124527255014115658791575583),(1510,4908872988414821854045418060857375),(1511,136905574113464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049018,get4 s2049018 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049018 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b42708a990b45 0x7742e18b190ef6 0x1d5421f88171792 0x1f8c17287b5179a) (w 0x1cda21fc1d70eaa 0xc4421f4b1981da 0x8743bd43118f9a 0x194c44d443f8446)) (q (w 0x15cc2bc85c70db6 0xb9448184e10a7a 0x1f8c476892d0db7 0x16342a2877a9137) (w 0x240c2708a99089e 0x63a44dc89b125a 0x1142f186250c4e 0xb2c00f80cd008b))) (q (q (w 0x18f41418b770592 0x1fd45e5823d0226 0x13d440f82e50ef2 0x1ed43f18953125a) (w 0xc44106889b0eaa 0x85409f418f8f9a 0x2bd449f86db0282 0x205c00380ab08fe)) (q (w 0x20542bc83e9015e 0x15cc4e485770972 0xb9449684e1097a 0x85632c85be827f) (w 0x24b42a784e1121a 0x4fc14d88ed1006 0x7c022413f8fc6 0x2b4c16582c9012a)))) (q (q (q (w 0x1924089863d16ee 0x14a00fc23d063e 0x12e440a881708fe 0x1fd400f88ed097a) (w 0x1f8c17287b50ef2 0x8a4379404589ea 0x12e440b8169012b 0x4fc40f892d008a)) (q (w 0x1c5a022c7e3041a 0x27241f4413f82c6 0x1143e642838aee 0x153c00f4045831e) (w 0x8343bc87f51006 0x1161138044803f 0x29a20c7ca5b1329 0x4da188c8f3120a))) (q (q (w 0x52c38b45e39192 0x163415d85bc8c4b 0x1b6e15d8b308c4f 0x2e9a03ec07d0de5) (w 0x1c5c22882a111b2 0x11411d889b8f6a 0x1d543e687e305ca 0x232606885da808b)) (q (w 0xe441080531259 0x1f8c172847f0e2e 0x205a46cc4bd102a 0x236646c8a698972) (w 0x236459bc13f0129 0x11602287e30f9a 0x23c00c83590cad 0x17241c6803b07f6))))) (q (q (q (q (w 0x4cc09884c90996 0x1a54369811d0236 0x190c31e860b0bd6 0xb9c076848d0596) (w 0xee11380448033 0x11637981650e2d 0x23e185830d0ef5 0x252a08dc8bd0645)) (q (w 0x11942ba43598af2 0x23e111808e871b 0x2534410460b9046 0x182c2eb85790b12) (w 0x21ac43088150942 0xc8c324864d0c1e 0x182e1508823102e 0x1644321c2230ef5))) (q (q (w 0x17642eb8205117b 0x12ac047c08f11b3 0x182e3da88230c16 0xc6c324860f0dcd) (w 0x182c39b82e301da 0xc6e3da82a10eaa 0x1f8c38b875508a2 0x144a305c7cd0076)) (q (w 0x175c411451387e6 0x70c311494b85ba 0x16ac44c8b7709f2 0x1de440c882111da) (w 0xb843da881f047a 0x1dea0e1c7e305be 0x207428581d312b2 0x13fe26e81a509fe)))) (q (q (q (w 0x3dc16780430265 0xa7c06680d1030a 0x165c27f8ad30512 0x252c2bc85650386) (w 0x44c31e893b10d6 0x208c324864d0c1e 0xb843da881f047a 0x190a0c2c7e305be)) (q (w 0x23b42eb859712b2 0x208c10681850646 0x207a0c2c7e305ba 0x1ed43e6823d0c16) (w 0xb7e44d87548387 0x1d54228831b0309 0xb7c17187370e2e 0x70c01d87cd0fc6))) (q (q (w 0xfbc1c28656830b 0x132c06680d10086 0xb3c51c845f0992 0x230c34a81310266) (w 0x1924328860f0c7a 0xd4c40b832301f6 0x12843c684ab102a 0x1de440d88190fea)) (q (w 0x2e82021c2a108f2 0x1cdc17180ed0d9e 0x70c0c287170086 0xec41187b50f9a) (w 0x1762021c7550fc6 0x2edc02140d18a82 0x207a021c7e30eaa 0x208c047801f803e)))))) (q (q (q (q (q (w 0x1ed438b82a10076 0x29a2047c7cd0fc6 0x10c047871702ce 0x15e44b4408f8fc6) (w 0xec0688822830b 0x25a2047c08f05ba 0x208c100830f04f6 0x7a0e1c08f0076)) (q (w 0xec41181c311b2 0x1c5c0ac87b50542 0x1f34047873705c6 0x16242eb401f8fc6) (w 0x4fc1dd811a811f 0x1f8c47680950237 0x205c401801f08f2 0x46a09fc0430972))) (q (q (w 0x1dec37985970b02 0x147c10e82230452 0x46e23c881b0f1a 0x1cdc46683bb0129) (w 0x205c09f84790236 0x10c00f84b91006 0xec41187cd0fc6 0x15e4597401f844e)) (q (w 0x10e2a988028077 0x21e429e83b5149d 0x16fc2bc842d0b8e 0x25640e890d179e) (w 0x7c08dc0430f35 0x33606688c8803f 0x68c2b285130ad1 0x17842f3861f0d7e)))) (q (q (q (w 0x68e2708538827f 0x13842b983590a15 0xb7e4dc89728387 0xb863f189530f69) (w 0xc3e23f80fb0621 0x7c49681b70385 0x13845dd89148387 0x22940eb892d036e)) (q (w 0x193443581c30476 0x205c1728155063e 0x70e410801f0f9a 0x205c40a847f177d) (w 0x208425e87cd05ca 0x208c08d81c30eaa 0xc6e57582948387 0x1c5c18c81671309))) (q (q (w 0x70c40f8821102e 0x70e3e6882305ca 0x70a1a9c4e115e9 0xc3a0e1c82112aa) (w 0x1dea187c0fb11b6 0x14da1acc2b30572 0x13fe0fd8385840a 0x24b2059c3c10165)) (q (w 0x23cc34a809509ea 0xc841ac864b0ca2 0x208c1728817043a 0x1e6c00f81c30f9a) (w 0x14fc0db892c812b 0x88c1ac89b5166a 0x7c0e1881b043a 0x2563cd80950eaa))))) (q (q (q (q (w 0x70e03381d71229 0x25143f180430129 0xb3204ac8170fc6 0x70e07d88950386) (w 0xc6443683b514a1 0xf0614d88210a82 0x18f443088930595 0x3ec19086490c1e)) (q (w 0xb7445e85d48a27 0xe3440a45818a82 0x1604289824b0b22 0xe36593801f0f9a) (w 0x194434a8af11005 0x25822c0c8170642 0x2dbc14984e30422 0x160416e85d504e6))) (q (q (w 0x1bcc5938479071a 0x87411182290ef6 0x1d541e0801f0a82 0x9e413a85d4871b) (w 0x150410e877b0783 0x11941ff8a628b03 0x92c2c88575052a 0x1606111858088cb)) (q (w 0x7a40db84e312c1 0x2c9c59a84650a7e 0x874111843f136a 0xe342c0801f1036) (w 0x10fa1c6c0950fc6 0x160600f84658566 0x1e3421680690e6d 0x2c9c28f85bd08f2)))) (q (q (q (w 0x206c21f84010b2e 0x982034c01f0f9a 0x1a440b42618502 0x2543f1838d0b02) (w 0xdc43c640698f36 0x2563108b8d011e 0x13841c6c24b1481 0xf161e289728b03)) (q (w 0x27d2034c04300d1 0x251403445e1878a 0xa4a034c7e3102e 0x2dba305c26f04ea) (w 0x2c843bd824b15d6 0x37230fc4e113e2 0x8ec3aa82990a7e 0x6dc3e6845b0386))) (q (q (w 0x18f4307864b003e 0x207c5a288150c92 0x2084411861f096a 0x1a449683d3003e) (w 0x1f8c3e6882305ca 0x12d45e040dd8f36 0x10c06e41c38972 0x113423285be81bb)) (q (w 0x1a440d892d0a2a 0x225222dc01f01ba 0x2e443cd446580ee 0xd4045461f88b6) (w 0x171c37986ab00e2 0x17d41da83c71006 0x192c3278a4f11e6 0x7bc2a28483090a))))))) (q (q (q (q (q (q (w 0xd6449f831f0e2e 0x16e42df85790536 0x12d428a8815089a 0x206c40c87f50c3e) (w 0x1f3441182e500d2 0x1e6c00f80dd0fc6 0x148c19f407188b6 0xa641368bb281bb)) (q (w 0x1e6c49681b71586 0x19fc03b80bd0de6 0x7c307889510c2 0xd663e688151006) (w 0xd6422dc6490641 0x70c25c87550fc6 0x70e03484b50f9a 0xb8c39b84ab01a1))) (q (q (w 0x1c403487e30f9a 0x221a034c1c305ba 0x154c3cd40718356 0x200c3f18069166e) (w 0x12e45db875480d3 0xfc0fc805e8387 0x172c05f80c30722 0x23cc4e5811d059a)) (q (w 0x1a4430c860d0bda 0xfe07682e70d32 0xadc28a82271421 0x30e3c4824480bf) (w 0x47642a847f1059 0x7da0fcc3d10acd 0x61c14c41f783ca 0x2d540078009001a)))) (q (q (q (w 0xeec424887686b3 0x2d4c3bb8437169a 0x20421c8c29b1682 0x132426584370776) (w 0xb6c0fe83148907 0x181c07e431585ae 0x7fc16c40fd8bbe 0xcac20c44858412)) (q (w 0x26c0614523864e 0xef45da40c38306 0x28620c1c4c9099a 0x249a2a2c0d511d6) (w 0x13844274567815e 0x13c48b45cb8a9e 0x1ee0f3807a809f 0x177e39384bd0e71))) (q (q (w 0xd0c21a83b91381 0x132421b86fe8687 0x291431643b98906 0x28f431644358e86) (w 0xee421a848d10aa 0x10d62a8880c8773 0x153c41e44838aa6 0xcdc277880b145e)) (q (w 0x3bc4d7460789da 0x48408f82d68c1b 0x187e21c87108243 0x1474311c4830045) (w 0x190e2a988128c5b 0x133423f83bb1009 0x154c1ef46ab8992 0x100c1b884528d7f))))) (q (q (q (q (w 0x1c32367c5bd0b76 0x1c423bcc95714ca 0x161a3c4c95712fe 0x1144500458788fe) (w 0x154c38a48498822 0x11fc2a880209127 0x1fcc3ba8805101e 0x229603b81349137)) (q (w 0x226c40948bd818e 0x1af244dc0230aa6 0x3446841ab8356 0x26ec24089ac9193) (w 0x3c006810e919b 0x8bc11a834a91a3 0xbe459185d491b3 0x1836240860c927f))) (q (q (w 0x14ca4a2c8411549 0x1ba24a5cb531192 0x11da4a9c6ff0546 0xb5c2ec84df0a5a) (w 0x128417f81050bae 0x61c14944c7898e 0x237a26fc009001a 0x255619d833d0966)) (q (w 0x154c4abc2350eed 0x1c0423f86f492ff 0x18263048764935b 0xb6a4d7c22f12fd) (w 0x20a2468c8c911a2 0x6c444349b58a2a 0x225410782e89373 0x27d617280fb10be)))) (q (q (q (w 0x139e27584e70b51 0x632275c5150b7d 0x94c5b1828311fe 0x205406a87b69403) (w 0x1504117894a9473 0x2d8c0c682829483 0x1840944a5184a6 0x14003810e94c7)) (q (w 0x12140f08532821f 0x23461a588d0890b 0x46004800f0021 0xd2a532c60f0d91) (w 0x1c08a4a6984e6 0xc345314ad3800a 0x137e1a584de94c7 0xd42578c479164d))) (q (q (w 0xd461c0842b000a 0x10ae2a4830d161d 0xb5447f86810311 0x2cde04685d8966b) (w 0x2e363a984bd1009 0x2e863a584bd0f6d 0x15442a08b371019 0x2d4c4e84b378aa6)) (q (w 0x1cd417b87769767 0x2ede17b877a976b 0x12f4464800d1765 0x1ecc15188109767) (w 0x2400786969777 0xc2c3b74bbf801a 0xf442b44bc1861a 0x7f45924bc9847a)))))) (q (q (q (q (q (w 0x8242994bcb8a66 0x15044fb88a8979b 0x69457e49f78a2a 0x152e2a58a4e95fb) (w 0x74c5e8c1fb1191 0x1d4c1dd86e297a7 0x2f5e183859c97ab 0xa0a5ecc0ed0265)) (q (w 0x1bc25edc34b001e 0x2e0a5eec7531762 0x1d5c39c80770292 0x1b825c1c7cf100a) (w 0xa0a5efc14902a6 0x12fc5ed4be18696 0x9ec2b94bdb897a 0x81c5c14be384de))) (q (q (w 0x2f6e5a98bda97cb 0x1dea5bec34b16f9 0x137a5f3c8d10976 0x2abc37144df801e) (w 0x1dc3a64aaf97be 0x13c45e54bdf8f96 0x2f8a5f4cbb316a6 0x2f943974beb89c2)) (q (w 0x2fb62788b2497cb 0x2caa5f7cb531766 0x2fce30c8bf18266 0x2d4c4e88ac11191) (w 0x2fd60a2873a9583 0x233258ccb190f99 0xc0c26f48cd8292 0x1b3c2eb4bf7860e)))) (q (q (q (w 0x5540a7871097f3 0x2cce0aa8b3297f7 0x1c6438784650e09 0x2d4c5f044658e2a) (w 0x243bf4be1801e 0x1c223bfc00f001a 0x54c0a786df0456 0x53c0a4870297fb)) (q (w 0x1a3c19748d791ae 0x2c6658c8bc2865f 0x2f0e38a84411021 0x8cc5ffc22d0eed) (w 0xc0c3ad4c018aa6 0x300e2618c010562 0x1f6a3bfc8270efd 0x110436f48278882))) (q (q (w 0x132c5e183bb0dfe 0x21ec5d84c058992 0x1bc43e58c05100a 0x178449f84790942) (w 0x20344058b27146a 0x15442a985411802 0x2ff243dcc030612 0x50419282b1056a)) (q (w 0x2cac601830910f6 0x2e3a43dc20d1242 0x844074c039192 0x200c593858108f2) (w 0x1dd43f98b8d07be 0x15442a98c01101a 0x42603c12f097e 0xac460040118df2))))) (q (q (q (q (w 0x1c0c0b286e09803 0x56c5df415f82be 0x25545fb4bbf8e12 0x130c60089a5064a) (w 0x2fde6038141097a 0xad44d2823102bd 0x21ec48f8c0717ee 0x7e62bc81f88463)) (q (w 0x12fc25e8a711401 0x2b9c11586e290f7 0x280623f8812923f 0x2fde392844110a9) (w 0x2f92600c5531785 0xfa5efc74d17be 0x1d4c40987751762 0x27542a9832b0e6a))) (q (q (w 0x18642328bdf172e 0x130c49b84c90d32 0x209c387403f88b2 0xfe600803e88cb) (w 0x154c413cb7f1005 0x2ec62a98bfe96ff 0x12ec5824be58562 0x1d525ffc4c30632)) (q (w 0x209c5c184bb1632 0x12ec5de88229633 0x2c625c1c4c3126e 0x2e0c26486990c32) (w 0x1c5456e89b09633 0x18642a98b8d1707 0x2c665ff8b190d32 0x2ef639a848d1025)))) (q (q (q (w 0x247a603c4c90aa6 0x247e5fe870502ca 0x18642a98bdd0f95 0x11fc51e4bfd8d32) (w 0x2ff4604c4cd0992 0x2ff423f8c049817 0x137a605cc0b17ee 0x24c4116805f04e6)) (q (w 0x10b402fca5703c6 0x2ff4606cc0903c7 0x276c38a4bfd9816 0x2b645bf8553171a) (w 0x224a4edc6990c32 0x2dfe30c8135018e 0xeec37a84bb0de5 0x41ed4c0b904e))) (q (q (w 0x154424983470af6 0x105c35286650ce2 0x122c30e80c70662 0x1c543f98a89077a) (w 0x154c37888111012 0x5045bf867d0d9a 0x302c244838b17fe 0x28f45ea832502e6)) (q (w 0x5045ff8c05099a 0x122e192817315b2 0x78e60581e30999 0xd1c000803101c9) (w 0x184c3008551082e 0x31c2fe8655026a 0x1fcc0c183bd11ea 0x154c37888090e2a)))))))) (q (q (q (q (q (q (q (w 0x8b424484df04be 0x1334264838b147a 0x1afc5bf867d1262 0x10e458440018822) (w 0x1c1437187530063 0x2b6424581e30002 0x5cc5fe89db022e 0x1d6c5f283250282)) (q (w 0x611984c317ca 0x137c3bb83bb0df1 0x10442608105123a 0x2ffa072c4c31816) (w 0x394266842d00be 0x8dc261817b045a 0x2fda02fc3250002 0x3034072cc0508fe))) (q (q (w 0x17e02f82371812 0x8b41c886f906b1 0x130408282d7051a 0x130c60584110772) (w 0x8dc26682b70562 0x17c15b800117fe 0x3960728c0882e7 0x17c15b8173046e)) (q (w 0x24740758bf280bf 0x60e2a9877682e7 0x2b640bd81731761 0x3820b9c325046e) (w 0x5ca0f1c2950d02 0x3ac5f841738986 0xac430c818302da 0x402f869902e6)))) (q (q (q (w 0x8ac0c1416d95b2 0x17c34c81730562 0x6119816d0002 0xc9415882b5123d) (w 0x2842000c0010282 0x17e137827b179e 0x24c402f820109bd 0x301a02fc001041a)) (q (w 0x3004264416d97fe 0x2caa0b9c16d0b3e 0x186422c8bdf10c2 0x2f40b986991632) (w 0x4180826f052a 0xfc58c816c82e7 0x5cc01fc183060a 0x210202fc00100be))) (q (q (w 0x276424684411166 0x2d4c279873d15a2 0xbc426f878f0e12 0xb7402f82ef05e6) (w 0xbc40c1405f8002 0x17c15882b7007e 0x53c384403f8002 0x235c180888f060a)) (q (w 0x61198001007e 0x2cf201fc5531009 0x53c36f405f82a6 0x2fa202fc05f0dc6) (w 0xc9459882f3060a 0x8345f2816d82d6 0x24b20b9c2330002 0x9cc1258bcf1136))))) (q (q (q (q (w 0x4ec116829509be 0x24c425f84bd064a 0x8041894301856e 0x2f3c0df826f060b) (w 0xb7415b85c90af2 0x214c53b81be8627 0xf4411d81d706e6 0x285c16582cd08c2)) (q (w 0x1f74411874501e6 0xfc18082dd0626 0x1a442f688c311e6 0x83426486990d1e) (w 0x130c0b98937097e 0xb3600084bd056e 0xb32180c4390e3d 0xb3600084bf0d7e))) (q (q (w 0xa54177813b0649 0xb341168b5509be 0xade00082b71262 0xb36106889b0085) (w 0x8b414a824b17dd 0x6fa189c3250276 0xc141378be309c2 0xadc18c82cd0626)) (q (w 0x130c0b984bf041a 0x320b9c001097a 0x23ec14182ef09da 0x29c4129887b14a2) (w 0xb340b984bf097a 0x12fc26182b70632 0x2df20b9c001097a 0x5cc158822d0c0e)))) (q (q (q (w 0xadc2618319059a 0x8cc00084bd097e 0x5b411b815e82e7 0x5b6000820d02e6) (w 0x2fba0dfcb7d1549 0x5b4158820d045a 0x3fc16c416d8002 0x60c11581fb02be)) (q (w 0x60e0a083250562 0x2efc384815b0e79 0x60c17982ef05e2 0x8cc0b9800102da) (w 0x20845a285c88003 0x4490415b9046 0x2472000c20d0462 0x102c05d416d820a))) (q (q (w 0x114a05dc1230252 0xc5c00041238b32 0x5ce03689868253 0x2c920c1c19d17ad) (w 0x238c430422b8a82 0xbc41e7423192d6 0xb3601289a2856f 0xc160cc89b909c5)) (q (w 0x26b44178b050d55 0x20ba072cc0501ca 0x632189c7dd01f6 0x201218bc0d901be) (w 0x264a1c8c7cb17ba 0x2d5a1dec34b0012 0xaba205c00d0012 0x9cc12e42af860e)))))) (q (q (q (q (q (w 0xa5c0e58b548913 0x122e17a88f7052a 0xd2a15ac2b50779 0x28441258b5317da) (w 0x272c4308738877b 0x167e34780e48927 0x2f022e4c27f1091 0x28d40c145fd85fe)) (q (w 0xaae19d82aa8307 0x2d2230ec2b3167d 0x6645ba46658152 0x1a9619b87a88ce3) (w 0x2eb22cec19d0b39 0x52400c46ab82a2 0x1cf627085708033 0x18321b6c36d0d49))) (q (q (w 0x58450541498292 0xd8619a83608c1b 0x1a9606d80d70311 0x300a3a2c1ff1191) (w 0xac45ce475b8696 0x23dc15a848a8f53 0x17b416542b585ea 0x21262a788068917)) (q (w 0x293243dc553101d 0x4a45d5488f820a 0x1f360ea87cc8253 0x226e3e784870e5d) (w 0x1c12459c14b0dc1 0x50c45948d7939e 0x61c57a48b391ae 0x61e004800d001e)))) (q (q (q (w 0x3cc41448fb96a6 0x2124419491f8e7e 0x261e128818a9093 0x382001c0030481) (w 0x89c01142418152 0x26e64798a78935b 0x1bea4e7c54f1025 0x213a4ecc06f0a9e)) (q (w 0x2fd43ac49cf939e 0x13224edcaaf0dee 0x4d45834a0b88fe 0x1b3436586190d2a) (w 0x28f60a586fe9423 0x1c2526c47f1051 0x3b416540718332 0x15444274a5185ce))) (q (q (w 0x2a2e1588a8a94f3 0x1b8a094c1290045 0x22cc46b872702ae 0x22ce5c1875282af) (w 0x235e5fd8b330e9d 0x268a552c1650dd9 0x19e24c8c2531322 0x3fc34b4aaf8902)) (q (w 0x2a943884697820e 0xdfe0f4837e954b 0x1c9a568c3dd0ae9 0x1d4a0b0c16102aa) (w 0x1d7a582c7e102aa 0x17da583c7eb02aa 0x42434d45f784aa 0x149455a4b19820e))))) (q (q (q (q (w 0x2cae2a78804956b 0x153c4074b319052 0x153c3e54b339096 0xe541c04b3d8fae) (w 0x2d262a78714967f 0x2732058c0b1143d 0x183c2cf49cd84e6 0x1fc424687308b3f)) (q (w 0x1cfc2a78734943f 0x2dd60be806496af 0x2dfe05680af0aed 0x2e0e0b481670dbd) (w 0x21324d3c9a70961 0x1c52426c8110a9e 0x163c5684b9d829a 0x13bc278855c95a3))) (q (q (w 0x2ea62e48ba8975b 0x1eba5adcb5b0a75 0x154c4054bb18f12 0x2f0603b8812977f) (w 0x2f560a881470dc1 0x1c025ebc0fb08bd 0x26dc5eb4bdd80de 0xb9401c4bdf90c2)) (q (w 0x1c6c5c3875897cb 0x2c14403405f80be 0x1f840b486f0960b 0x194c1e94be9900e) (w 0x1c440a1874e97db 0x5343814bef8e62 0x3cc17388c697e3 0x2b2656487e4918f)))) (q (q (q (w 0x2ac25f9c06f113d 0x31442d4bf5854a 0x2a9a5fecba717f7 0x236c1884aa789da) (w 0x2ffe2c68a3291b7 0x2e0c38d81630ded 0x13841d089a69707 0xeec53749a7811a)) (q (w 0x29be3ac87530dc6 0x1924325863d11b5 0x11e453780fb07a6 0x22fc33f48db85ca) (w 0x8a446d4a6f8776 0x153c41448db82aa 0x24ac46d8b309803 0x245c24188490046))) (q (q (w 0x236e25b84bf134e 0x1ba2601c23700bd 0xe842934c07846e 0x120c4d64c098736) (w 0x12dc46d89a71817 0x303629089fc91b7 0x12dc4d3854f109d 0x1b7a46dc8db1026)) (q (w 0xf9412c4c0f829a 0x1b5e05486d69823 0x3042187c63f061d 0x16f42b885730576) (w 0xaf44c64a5794ae 0x26360a38bf0857b 0x1f843a981510de1 0x66c27783ec97e3))))))) (q (q (q (q (q (q (w 0xe438c4c1189da 0x2e943ac4c1385c6 0x1ce25d2c8d70fce 0x2a742594c139826) (w 0x305604684e10742 0x212260bc8db1092 0x20c460b878d13e6 0x199a418c8db096e)) (q (w 0x304c3f246678666 0x122c34c4c13905a 0x2b4426582dd0476 0x149c25983b5163e) (w 0x199c23c85411812 0x130c60a8b970986 0x12fc23c8c1311b6 0x122e26188db12aa))) (q (q (w 0x2a9c25689f3067d 0x236c418848b095e 0x2d4c2c88a4a9827 0x120c011821d0446) (w 0x2d4a525c541148e 0x12bc5254c178b22 0x304c46d88310916 0x12fc46b88308917)) (q (w 0x2a943f3448b8916 0x1b5c45748319706 0x21d41a846d7884e 0xf044a58939072a) (w 0x199c60a8541161e 0x16244d585830c42 0x147c3c64351896e 0x160c2dc86d706a2)))) (q (q (q (w 0xb1424585890c42 0x8b460b435191b6 0x150452385d50466 0xd82245c4af0612) (w 0x150429384b3046e 0x236c4aa8c151812 0x1b5e1a884b70cce 0x89c43acb370045)) (q (w 0x236c1a886d70612 0xaec1578b528daf 0x162431089ab14ae 0x236c16283510dae) (w 0xd463338456855f 0x115e3338c151811 0xd4236bcaa70f45 0xd461578403099e))) (q (q (w 0x236c1a884af0dad 0x106c2ba4351855e 0x14c449c8b5304de 0xe542c488a90a42) (w 0x12cc566839b0742 0x236c2c484490806 0x1e321cdc2af06a2 0x112c1cd84af154e)) (q (w 0xabe46d82af06a2 0x263438281590e4d 0x50c38a435197de 0x3bc373439b8e6a) (w 0x1cd454087528daf 0x236e2a9802291af 0xb5c12681db0695 0x37c4d1493985b2))))) (q (q (q (q (w 0x4040c4494b8376 0x26365b0876900ae 0x143a080c1010319 0x4020c6c34d0372) (w 0x252c4c641018206 0x12dc4d38b3c8207 0xe54480494b855e 0x88c1a54a4b8742)) (q (w 0x15d41268a57843a 0x12c455383ff0812 0x188c4a584b71496 0x2eba258c4b7134e) (w 0x1322204c3ff0812 0xc8c328869508ca 0x12fc3a681550fa2 0x1eb423c87c70546))) (q (q (w 0xabc25b87d10fb6 0x12c460a8b3c88cb 0x122c4a5c2af096e 0x119625884650917) (w 0xabc23281a31679 0x12dc60a44658962 0x57437149a78962 0x23645684a818e4e)) (q (w 0x2c7c259836105f2 0x199c2a084570a4e 0x269c23284b112aa 0x15044804457896e) (w 0x12bc133838110ea 0x12c422b846505fe 0xe541d0853084cf 0xf0222bca9d0966)))) (q (q (q (w 0x22ba293cba30a56 0x2f9c16889ab0836 0xbe417e83950a6e 0x104456684b30ba2) (w 0x106e25f84b70b12 0x1e4c4d5854711a1 0x12fc20d83ff0806 0x1624232853909da)) (q (w 0x2d4a20dc4b104ce 0x14e42a4852b15f6 0x1e342c480951352 0x12ac24e82ff11ee) (w 0x99c20d84af095a 0x2d8204ac4b108ca 0x2cf202bc76900ae 0x1f544a5878d13e6))) (q (q (w 0xf3a133c4b1055e 0x6bc4c842fd85fa 0x7ac5f383171346 0xe545258537127e) (w 0x115c60a84b30742 0xbf4204841112aa 0x12fc25b84b1012a 0x6bc29382c2862f)) (q (w 0x2d8406f8b631346 0x99c18b82ff131a 0x12c2133c0950962 0xad21cac2670916) (w 0x40c4c687a901be 0xadc0f383170242 0xe5412982f5171e 0x40e04a84b104ce)))))) (q (q (q (q (q (w 0x166c4d483570edd 0x1624257842b0f1a 0x2dec1de41218faa 0x115c11a8229045e) (w 0x40c09084b7182a 0x1bac15784b1012a 0x1d340b080ef14de 0x1cbc25b84bf0fa2)) (q (w 0x1f3c3e587c70242 0x40c04a82af08f2 0x107c14a41218962 0x2ebc17e8b7b0c42) (w 0x3c62c480f104a6 0x40c0788a350241 0x2a0204ac4b1012a 0x25e440840f197aa))) (q (q (w 0xebc1d38a0e8207 0x4cc1d584ca8243 0x1a1c46186190d1e 0x622090c12108c2) (w 0x58614c85f301b2 0xa6414d823b1285 0xa52133c1b71586 0x6ac1ac8b5515f6)) (q (w 0x62c0128216855f 0x1c8215ac2510522 0x2ea43a542b7818e 0x13b44ca42fd88a2) (w 0xd6624388c6862f 0x16fc2c681d117c1 0x2b5c28f82050b72 0x238c20c43958b06)))) (q (q (q (w 0x234c4c183948743 0x12642b584ed062e 0xe562c484a3094e 0x160c2dc851f11a5) (w 0xe562c483950892 0xef61df8555148d 0x235a204c4d70b79 0x200c409880507a2)) (q (w 0x4c44308b988837 0x112603781348857 0x2d6a228ca8f0c21 0x11fc415445783ce) (w 0x122e13c82be88cb 0xdaa24ec3bf0a95 0x16f2256c89510b2 0x4ca258c2b30cbe))) (q (q (w 0x12ce0768acb10b2 0x4aa26bc75d103d 0x744038420b8416 0x14e611486fc8a4f) (w 0x151e159865f179d 0x152e002800b01c1 0xfe61fc80910cad 0x293a2aac5951465)) (q (w 0x2440984595840a 0x1c82048c0bf01ce 0x21ec3d340bf82ca 0x195e0848a828ba3) (w 0x1f021cec39d0a6d 0x79c4e9465f8546 0x1f5654889b08f4f 0x1f9242cc47f08b9))))) (q (q (q (q (w 0xf2c5d7487592d6 0x94405382da90f7 0x37e06f877084a3 0x2d9c2bd88e91311) (w 0x21ee2bc887a915f 0x1f9a463c1b70a1d 0x7dc22b48d78002 0x115e25a84b91626)) (q (w 0x4da46cc1bb1441 0x2bf420c48e38742 0x23a62f488e10512 0x114a49fc2750d9d) (w 0x14840e885bf06de 0xd1428688329287 0x3b42a2494b8682 0x3744eb4955847a))) (q (q (w 0x25e61e8846281bb 0x16f44c6c2750bad 0x1ac3b149918b2e 0x157426a86a6934f) (w 0x88c01146a78a42 0x26de4db84629353 0x19624e9c14d0e49 0x2456249d78a2a)) (q (w 0x26dc4dd4a0f801a 0xdc42dd49bb81de 0x496005812486e3 0x288638880cb0f5d) (w 0xe92525c7791761 0x22f2026c04d00b6 0x8f414443a5829a 0x293c27989949503)))) (q (q (q (w 0x9862a082609507 0x155651985551505 0x1a5426584790bb1 0x201c5f483230ca2) (w 0x8bc1008555076a 0x1f843bb854d0b2a 0xa6c51985970db2 0xf4422f4a8389d6)) (q (w 0x1f44394873a951f 0x10ac3e74a9d8fce 0x150458f442b8926 0x57c5c187e68927) (w 0x14c41c98a46954b 0x120c5908798954f 0xf041008b52958b 0x138c36c8621161e))) (q (q (w 0x1702566ca830a82 0x1ddc13083c10a3e 0x202c4b489ab167e 0x1dda130c5410a62) (w 0x7a413085970446 0x1e645668ac512c2 0x16f2130ca830906 0x5345fe479995f6)) (q (w 0x28bc1b285089357 0x128c2e6856a8a13 0x138425b84b5011a 0x28be06387148b9b) (w 0x2a32541cbbb0fc1 0x6b40064a8d887a 0x115c5b6820117c6 0x79c25a84e113a2))))))))) (q (q (q (q (q (q (q (q (w 0xde43348180835b 0x118c0f88049070e 0x1a1416782cb17ae 0x15a435d86b90bda) (w 0x5344d841f181f6 0x186418f88690597 0x117a1bcc14d0ca6 0x12ac46a445788f2)) (q (w 0x9ec13785748bdb 0x21a60ee8bcc8cd3 0x112246ac1771515 0x382545c703018e) (w 0x23040ad4acd8162 0x6dc28285bb11da 0x2832282c7e309c6 0x14cc29d853d06e6))) (q (q (w 0x208c07584870a0a 0x271413782f905b6 0x72c1098a0f15f6 0x8040f382dd1036) (w 0x84e162820d10ba 0x51c0ae807d0ea9 0xb6c137843e80fb 0x14fc04088b9020e)) (q (w 0x192430782070eaa 0x85c033807d0642 0x1f8c0f382dd0426 0x1f6162820d10ba) (w 0x41e14b83830b7d 0x12441af823f07ad 0x16ac2b28563091e 0x2d1403e815b130a)))) (q (q (q (w 0x20843fa8819103e 0x23cc324893b1046 0xc74326886b0c96 0x1cdc0ae8bc705ba) (w 0x79c16a82f705f2 0x1bcc11387e309ba 0x1f8a03ec43f0452 0x1f8c5dc82370386)) (q (w 0x11440b415b846e 0x18943aa404582b6 0x1140ad86f30972 0x56e17d8bb6808b) (w 0x154c0aec43f0045 0x2cea0e1c803033a 0x2814505421384ea 0xbbc178877a85b7))) (q (q (w 0x16e424585be863b 0x2bc23983e886bf 0x2f8c16b85771392 0x12042304383849a) (w 0x11be2378b3e87af 0x122e17c89c50ba9 0x123e00f81e712c1 0x208428a86591465)) (q (w 0x16d431784968923 0x123c24882151042 0x2c4a10ac8210a2a 0x1a8439b895b020a) (w 0x23cc2e382dd05da 0x1f8c47683230c96 0x14f42d28045044e 0x208c00f81e70a66))))) (q (q (q (q (w 0x23b443789bc8923 0x14162d280450fc6 0x123c10a8b450921 0x17bc03e4215925a) (w 0x89c3f188ed0646 0x7c26e87b5008a 0x2f3c410881f168a 0x138c21f8afb138a)) (q (w 0x85600f821503ce 0x79c10a85410915 0x85608d801f087e 0x122e5e785a109d5) (w 0x2e4a247c5410781 0x164421f44918a82 0x10fa2b1c215165e 0x46c00f856305f2))) (q (q (w 0x11b405783e88237 0x14645c843ff87fe 0x15cc1688ab488db 0x56c2a8881d09c2) (w 0x7c08d821508da 0xb44236831c85a3 0xb1442e42d1803e 0x2052236c01f05a2)) (q (w 0x15d423a83cb08c6 0x299c0758373042a 0x240432488c3003e 0x1142ab8ab90642) (w 0x11b43f182dd0236 0x7c0ad82d10046 0xb4616880230446 0xc740ad85050e6d)))) (q (q (q (w 0x207448685191042 0x144408d8823003e 0x5742a882d10af2 0xb5208dc2d104f6) (w 0x10fc126815b83ce 0x85408d80430046 0x84c03e411b803e 0x93408d87b517c6)) (q (w 0x10fc00f82e1042a 0x10fc126815b044e 0xfb200fc01f042a 0x46c10a881d09c2) (w 0x1384362407d803e 0x85440e807d02b7 0x7c3cd85510236 0x2ddc2d38ace803f))) (q (q (w 0x1a1c31d80d515b6 0xf4434186b711c2 0xc940e88bd080fb 0x5762a787be8237) (w 0x25aa10ac4390999 0xb4621c84cd11e2 0x2962170c0f307ad 0x274218ec541164e)) (q (w 0x51c39443d789c2 0x141642d831e88db 0xa4410b80510569 0x158e1e88a1c856b) (w 0x15963ed82a30f8d 0x2dda175c2eb0dad 0x1686065841711ba 0x3b42f145a7887a)))))) (q (q (q (q (q (w 0x1e8c13045ab94a2 0x10641f783da8b6b 0xa8439043ef882e 0x178e1d884168b8f) (w 0x46a2f7c1d31151 0xb640b589a51282 0x248a08dc0ff05fe 0x27e2312c2a1018a)) (q (w 0x1eda343c2a1029a 0x7ac57246c58546 0x1bce0f380228daf 0x223239bc24714ad) (w 0xa344c38b690522 0x20cc0a7871e8ef7 0x1dec311479b8ebe 0x1ed628a850c8ef7))) (q (q (w 0x261c01682910ef6 0x205621c86de8ef7 0x20663f688750fc5 0x13aa1c9c3930739) (w 0x14dc271837d0f46 0x94c0f589610a82 0x7ae14689310ef6 0x14841a581df0a49)) (q (w 0x7ac24584e316e6 0xa344988253048e 0x10a428741eb8ef6 0x12ec070428d95ea) (w 0xe76304875886fb 0x122e15c852116e5 0x804102856f05b1 0x8c5df834b03be)))) (q (q (q (w 0x77e12382530916 0x160c5d684d50791 0xaba304c3370676 0x7941148609043a) (w 0xd2a0efc1eb03be 0x79612382530916 0x14ca094c2270251 0x12ec04a448b83ce)) (q (w 0x92c36887408c13 0x3ec09046d18476 0x75c1b983588ef7 0x263a1acc5330a62) (w 0x63c2ca47a3836e 0x2504464418f833e 0x16345e7481b839a 0xa44bb485b8566))) (q (q (w 0x2042014c1b715ea 0x32c20b485d8aa6 0x16fa43ac43910df 0x26e430848c19306) (w 0x1ea42698b2691db 0x1b4418844d38252 0x106c1738487101e 0x18fc48284d31026)) (q (w 0x1cd40a28bd90c22 0x1bc43bb8ad911aa 0x8b411b82330046 0x1f2c40280fb044e) (w 0x12e425a84b70ea6 0x7ac14b41298252 0xa543328b3483d7 0x1ddc5aa82b105de))))) (q (q (q (q (w 0x8cc11681291016 0xac6188864a8253 0x1992166c0270599 0x1d4a128c25103fa) (w 0x2d4c47e42e7973a 0x94c4cc81fd1036 0x6220e6c275039a 0x1da2188cb610cca)) (q (w 0x94c14a8299039a 0x96e0ce825a839b 0x132220dc1b900b9 0x7ac14944d3886e) (w 0x6be0d782b903d7 0x1d121bec4bd06f9 0xf8c070466589e2 0x9e44a343e387ce))) (q (q (w 0xaae19c82aa8da3 0x98234bc1090d2d 0x7842924261946a 0x15e02b83108e8b) (w 0x122a188c14d0c49 0x23dc58f448b840a 0x1da62f78a408c4b 0x3723d4c15314dd)) (q (w 0x51c25940dd8336 0x169e15285a68967 0x16d215ac2d30569 0x1a9c4a142d3946a) (w 0x1a9e42f81328b6b 0x104364481b80da 0xffc2ba48d581fa 0xffe17a82d712fa)))) (q (q (q (w 0xd1a47ec43715e5 0x15e44be44fb89f6 0x24c611388da921b 0x8b45f041298252) (w 0x38414c49438bde 0x3c20580090696 0xbd447b875a931f 0x2b04570800c8eb7)) (q (w 0x26e65ee8764934b 0x174a4dec0ef0241 0x2a6419f89a503ba 0x12ec570861b09c2) (w 0x1e9a30dc58b0b1a 0x2c4c1a5895d92ba 0x299c350856d05f6 0x163430d873f167a))) (q (q (w 0x2b842a980230a9e 0x2de450349c98976 0x9bc17d844f0696 0x79c53386a11332) (w 0x8c2a7873f167a 0x231c2274a058aa6 0x281439e84e1084a 0x2b842a980231392)) (q (w 0x27341a549c98976 0x7a412b8902939b 0x634439818b140b 0xf9421283dd0ae6) (w 0x2cf2503c73d09c2 0x89c1268b070ef6 0x154c011854f009e 0x25764ae8b128ef7))))))) (q (q (q (q (q (q (w 0x2cf2506c5531351 0x287607580fb14ce 0x2874520c79b0241 0x11fc50686630ef6) (w 0x20cc4b4821d109e 0x12dc25d8a071052 0x153c25f804f0c12 0x1bea3bdc5530046)) (q (w 0x4843d48b07046e 0x29462a78833009e 0x2c9c52cc2231349 0x2ad625d860914df) (w 0x294433182731439 0x2ad4427847f141a 0x12ec4148833043a 0x153c25f804f096e))) (q (q (w 0x198e3bd85530046 0x10940ca8a0510e5 0x164c2c88a1b07ca 0x13840c684bb15c2) (w 0x2c844f789a4940b 0x2872528c4e1143b 0x1dec33184e1140a 0x198e2a980230976)) (q (w 0x296230dc61b140d 0x281e25d8a05843a 0x26f407580fb1391 0x213c3cd847f0242) (w 0x20a4419877b0b12 0x12dc25d86630c36 0x8c2a784bf009e 0x300c582461b8aa6)))) (q (q (q (w 0x117e3c2845e8cc7 0x3ac0778bb51271 0xc3c325477b9016 0xc82187c2e507a6) (w 0xc3c3f042b18562 0x2c9c3318813044e 0x13c30487cb140e 0x201c25d8805097e)) (q (w 0x1f82187c4b70c36 0x11fc16e82ef0562 0x9343bd881305aa 0x18240cc8b270cc6) (w 0x201c40284bf009e 0x12ec10e84b70c36 0x87452c830f03ce 0xc6c3d942b18976))) (q (q (w 0x13945798427054a 0x164c13988111786 0x1c540a785790b1a 0x120c27084bf009e) (w 0x8c593881308fe 0x12ec40286090562 0xc3e25b861b100e 0x93443982571649)) (q (w 0x1cf42b9842507ba 0x120c270819d061e 0x1dda187c2b10046 0xcfc28c85d303f6) (w 0x202c21283dd10e6 0x120c4f984e10c36 0x109618782b10046 0x150c5538bd30ab9))))) (q (q (q (q (w 0x2f0c16d44278ba6 0x14f4409858b08fe 0x109c5238a31067e 0xc3c21285710af2) (w 0x120c0a784e113e6 0x202c15880230e2a 0x13c30d8805100e 0xac625b84bf0976)) (q (w 0xc3e0a0812706a1 0x10964e8895b05b1 0x2154392894d0f89 0x12c09644e59072) (w 0x1f6a025c1150222 0x1f2a088c70f055a 0x4563a9880501f6 0xe661d183990a61))) (q (q (w 0x1eb21d1c1cb0d79 0x109c51845658aca 0x1c5417289aa884f 0x1ecc08a87cb0fc2) (w 0x186e32483228c13 0x1bda325c1d30ab9 0x1f72331cb870892 0x1af648c872f05da)) (q (w 0x49a1ecc59107b1 0x2804402404b8096 0x1e1617289de8ef7 0x14ea34fc6550d3d) (w 0x21fa298c5310cca 0x106227bc4f70a02 0x1fc2144c28911ba 0x140623c847f12d2)))) (q (q (q (w 0x138c2b4823b11dd 0x27ea29dc55f09ba 0x7a332c4030cde 0x14c2034c0690252) (w 0xe5a3cdc4e11446 0xab43b143978b1a 0x13c3b0484f8e0a 0x23761e88b2890ff)) (q (w 0x183c09989d90e29 0x2e043ea83210c92 0x12e459e891701e2 0x16442ea82dd05f2) (w 0x8a41138b531256 0x254426821d125a 0x28c427180dd072a 0x12ac24180230a82))) (q (q (w 0x25624c84a70946 0x134425a83b711a5 0x1cba06ec4b70c0e 0x117a078c0ef172e) (w 0x1bac3ec806f07a2 0x3c43e742f98f96 0x173404a40f19702 0xb8c190409581ba)) (q (w 0x1924088874301bb 0x3c403489b10c1e 0x3721cac2ad06a2 0x1a44d8860f0c92) (w 0x117e36e8620876f 0x128e04a88df0fb2 0x128c1db845f0e81 0xd44078809511be)))))) (q (q (q (q (q (w 0x12e425b84b5072a 0x11b43ed43958536 0x23c2bc89890e86 0xc7c16e891b0bae) (w 0x184c4358095072a 0x1a44d8860f0c92 0xd4425a80f1096e 0x984408408f8972)) (q (w 0x118c20c842d075a 0xe561e8896b16ce 0xe5439c80dd0f9d 0x184448280c7011e) (w 0x183c324861311c2 0x3c425b80691362 0x23e25c8351096a 0x184448280c70729))) (q (q (w 0x1a44d8861311c2 0x2c9c21340dd896e 0x1fb449584e1076f 0x237c04787e501ba) (w 0xd4425a80f1012a 0x87418e408f8972 0x1c542a98023063b 0xeda047c095011e)) (q (w 0xc721dbc8df09c6 0x1d4c2a98749012a 0x2692047c4b9011e 0x60c593831d8466) (w 0x12e425a8095009e 0x26544a1445f811e 0x12dc2a08b271492 0x23c04a88df096a)))) (q (q (q (w 0x2554152881088db 0x1ecc1cd8715146a 0x1a439a87cb101e 0x117c0478129096e) (w 0x8cc047439b88da 0x1aa44c889a48947 0x10541b9842d14c2 0x184c48288e108c6)) (q (w 0x1cb437283d10c22 0x129e38687c10f6e 0x18fc4b88967159d 0xc1c4a244ab8d6a) (w 0x184425580d10606 0x181e11280228b9b 0x10ac09b815700ee 0x165c4d2415781e2))) (q (q (w 0x17642eb882d0a92 0x25c45bb82dd054a 0x129c2e687191056 0x11b40788069012a) (w 0x17a4308863f0946 0xbf41cd81570c26 0x23c22f84b70252 0x1dba253c4b9096a)) (q (w 0x26ec4c883730d52 0x25ac1e887db085a 0x1cbc3d6814316ce 0x129c38787cf0fb2) (w 0x2540ab861311c2 0x12d4236845f00d2 0x23c09482fd0946 0x23e1cd84b70972))))) (q (q (q (q (w 0x8c59382231289 0x1dfa0a1c80f0aa6 0x55e0118b270446 0x50c1ca88050aa6) (w 0x241425b8069096a 0x256430988e10c22 0x55a0a1c08f012a 0x45407d855312b2)) (q (w 0x23c25c80950286 0x9f40934143896a 0x298c3bf830b0bae 0x8c37a81750442) (w 0x1f940a683a50892 0x45407d87b70252 0x1a404a84b501d6 0x55e04784b9096e))) (q (q (w 0x12c0938b6b0f5d 0x175c13c827d064a 0x4a422343738616 0x237c4e6837315d2) (w 0x1bb4110802286e7 0x289c37443959142 0xdcc0cc83950252 0x4dc221814112b2)) (q (w 0x50c0ab82cb0262 0x12dc0348095096a 0x49a0a1c08f0972 0x9f414a804b014e) (w 0x273418585d704f2 0x88410d88df0e12 0x54403b86df0046 0x3ec43081370282)))) (q (q (q (w 0x49e09487110e32 0x118c0abc3ad0831 0x1844309890511c2 0x1c8407d83d1024e) (w 0x50c38a87190e1a 0x12d404784b9012a 0x109a093c4b700d2 0x154c0118b270a76)) (q (w 0x50e38a88df0d72 0x12541fb83ad12e9 0xdd41bb85db0d12 0x19ec342846317ae) (w 0x1c8407d83d10286 0x1c5438c87070e26 0xbf406980c7019e 0x130c2e18127017a))) (q (q (w 0x23c08b84b9012a 0x33e25b8069096a 0x2c9c4ac8a590e91 0x12d406787530aa6) (w 0x33e04784b9012a 0x34e0948309128d 0x163c21383170bdd 0xf6446f84b512d2)) (q (w 0x2f82093c095011e 0x49e1ec812712b2 0x237c25a84b7019e 0x49a067c08f012a) (w 0x23c04a88df096a 0xf1c3b44127896e 0x5340a586ed164e 0x18d20a1c09511be)))))))) (q (q (q (q (q (q (q (w 0x1c8407d8b770956 0x169c416421b8e32 0x15144fc80fb0762 0x266c4d54221847a) (w 0x20ac3f680fb0a82 0x25425a81430442 0x203c0a680dc8287 0x50c40287e1022a)) (q (w 0x49c3c480950436 0x33c25b80690b92 0x237206ec4b9096a 0x1c143b08763030a) (w 0x25425a80dd0eae 0x12e425b8069019e 0x1b442eb40dd824e 0x3741848177064a))) (q (q (w 0x33c13f808f012a 0x74415d89a4819f 0x17b41848177064a 0xa843f240dd896a) (w 0x25406841438e32 0x86e4c18554830b 0x6142e783b7093a 0x49c04a88df096a)) (q (w 0x33e04a8969019e 0x2cf424e85410435 0x49e067809511be 0x12d42a98a510045) (w 0x25404783d90f96 0x105c3ec83450fae 0x1f6c0888a9312d6 0x1f1c0a6812703aa)))) (q (q (q (w 0x1d343878069012a 0x2e6c3e584b50f9e 0x33e25c84b7019e 0x3742eb827901a5) (w 0x33c1848177064a 0x1bd2047c08f012a 0xb52067c7e502a2 0x23444e688c90bfa)) (q (w 0x1bca069c2c511be 0x206c01140dd8aa6 0x51c1e382230de2 0x1f8439a864b01de) (w 0x29d416e82ff01a6 0x1d4c2a085d912da 0x25425a84b9100a 0x12d453740d3811e))) (q (q (w 0x34c2a98023012a 0x1c087809881a7 0xb542b684248133 0x23c35880d2821f) (w 0x2d3c3b1408f812a 0xd1c32a85f8812b 0xfd41318035016e 0x27430080e701d2)) (q (w 0x10f409a8a890c26 0x5c30080e8806b 0x27e409a80350c26 0xd6152843d018a) (w 0x263204ec2e70fc1 0xea443c40d384f2 0x1a3c30988e1082e 0x99c42641278c1e))))) (q (q (q (q (w 0x4a43f782e301da 0x4c405e87430fb6 0x51e3a187db01da 0x51c3e186e70e45) (w 0x51e3a187db01da 0x51c01180771021 0x1de3a187db17b2 0xf444b58907142d)) (q (w 0x6162af862e828f 0x239c08986c70829 0x1f9c25987d08437 0xfe2110c73b0eb2) (w 0x17bc11c426386ba 0x150454d8a308597 0xbbe17788c485cf 0xc261e8807d17ad))) (q (q (w 0xcfa18bc57b159d 0x22a21a2c857133a 0x3ec23143478926 0x11e423f8b4686e7) (w 0x1c8c5ae876286eb 0xdde4108851105a 0xe56391814d0ec5 0x26c21cdc00710e1)) (q (w 0xe9639287650626 0xa0c05780ab0399 0x294a1dbc2531366 0x22ec1b5424f849e) (w 0x102c5a98ad487eb 0xc06180883287ef 0x1a72212c2ad115d 0x92c14144438872)))) (q (q (q (w 0x32c25f801e88bf 0x124e220858688db 0x127623c8b270239 0x23aa1cac3950fdd) (w 0x128e06286e7054a 0x21d4143834114d5 0x762253c0cb054a 0x69c1aa84fb0d3e)) (q (w 0xcc43a82870926 0x181421b80cb054a 0x1a3c47386990c76 0xb2a019c47f09a6) (w 0x22320d3c54112de 0x299a0ecc02b004a 0x7643468abb014e 0xa9414342cb8ba2))) (q (q (w 0x293c108839286ab 0x18743e043938a86 0x16ea249c0bd0196 0x12ae0f38afb138a) (w 0x60427486290d59 0x13a621e886e8303 0x79c4e244fb8762 0x152632f88508a8b)) (q (w 0x1556533826f0d41 0x11222b6c21d0ba1 0x12ec407881f056e 0x163e17b86a08b0f) (w 0x3bc07d87410fb2 0x1c722d3c0eb0ba2 0x132c0e2838f03ea 0x13341a188b11246)))))) (q (q (q (q (q (w 0x17d4347808b0112 0x183c03783bb056e 0x203c41a881f0c2a 0x20ac25a84bb0b0e) (w 0x25140a8825f0b4e 0x89c11186fd0fda 0x20fc3fe87870452 0x1d72044c56d0ba2)) (q (w 0x2f3c2a441c58986 0x7dc2a282cb16e2 0xbb417287410fb2 0x248c458829b05ba) (w 0x203c40f806f056e 0x210404784b710a6 0x87411189451666 0x1bf411387ed02a2))) (q (q (w 0x11920fac5d10452 0x2c9c40f88530976 0x1ea43578479038a 0x251411486fd0112) (w 0x20d42e8821d0446 0x1422044c80f03ea 0x135a0e2c5950a2a 0x2243b084b9097e)) (q (w 0x1b6c2e387ec83eb 0x6943e08741050e 0xeb4286891305c2 0x1c8424989c10682) (w 0x20ac28a84ab0fb2 0x230c34c863b103e 0x88c4a284cd0d1e 0x12f40fa854f1096)))) (q (q (q (w 0x12e441a880f0776 0x17440448761097e 0x9b447741f78ada 0x14fc4a48a5d04bf) (w 0x129c3e081b71156 0x20d425f881f0ba2 0xade04487610972 0xab43e081290fd9)) (q (w 0xadc28885af054a 0x25140fb88510e42 0x18ec473886b0446 0x1a6434786931096) (w 0x17440fa84cd0a9e 0x12e441a880f0776 0x2fc2b680890ec2 0x2243b084b9106a))) (q (q (w 0x12b2044c5d10a72 0x74c44440bf80de 0x1ee0dc807a83eb 0x6020fbc20116f1) (w 0x11840f980490712 0xf4c32488c30f0a 0x60633983ee8093 0x8745b78afb15d1)) (q (w 0x4a43f487370446 0x2dbc0fb82d483e7 0x7ce0f381f283ef 0x155c48984290a95) (w 0x245402a88ef0a6e 0x4a448a8aed0ee2 0x35c1148082856f 0x23bc48a82b70016))))) (q (q (q (q (w 0x2e9443e84d28107 0x11dc23c84b50fce 0x2bd45bd852f0fde 0x1f8c0ee80bd16de) (w 0x29c05581b702c2 0x7a4352874f0ee2 0x35e09488ef0106 0x186423c830f10c1)) (q (w 0x206407d867d14fe 0x1c4421e874f0fca 0x1bb215bc0890fc6 0x35c3f0806f0452) (w 0x182c3f7873d056e 0x74446482b304f2 0x2ac053809f0e9e 0x7a40b087710d4a))) (q (q (w 0x6dc3f4808303ba 0x2f409481f30f8e 0x4d2041cb6f11de 0x8a41d886ed0296) (w 0x1b0c30c88e7082e 0x1fbc21e85af0d9a 0x1f8c2888b7b0fc2 0x1434287874f0e22)) (q (w 0x36c01285f312ee 0x2f414d8083005a 0x6dc09488ef16de 0x16a41d48a108107) (w 0x52c2bd84b5121e 0x2cbc37687f100de 0x31c09781290452 0x137447c87e50a22)))) (q (q (q (w 0xb43f0850d0a1e 0x974235877104de 0x20c11d81b70912 0x1f8c06381f30112) (w 0xe8c161409f8252 0x92405488870157 0x20c0f981b70252 0x11ac2a5809e8153)) (q (w 0x7cc0db812f0152 0x9b4055409f8b4a 0x126c29f8abb1292 0x6dc2d2809f0e9e) (w 0x27e09481f30106 0x20c3f4824914ad 0x151c12e40a98252 0x6dc04f87ef0152))) (q (q (w 0x27e09481f30106 0x10f43f784b114ad 0x6dc3f4809f085a 0x1c4409487e30106) (w 0x240a04fc1290f2a 0x74c5e88ae9040a 0x4a43f48af90496 0x14d2054c083036e)) (q (w 0x9240ca80550aae 0x22ac0c685250696 0x149c04181290fd2 0x15648a81f30152) (w 0x1fc409a857b1715 0x2cbc376814b0fde 0x2aec03c87110a8e 0x11ac5b4874f017a))))))) (q (q (q (q (w 0x9cc137826d15de 0x6dc3f4834b0492 0x2a404480830476 0x874033812903e6) (w 0x149c48a805509ba 0x11aa02ac1f30152 0x7a45e8824901be 0x4a43f4852700aa)) (q (w 0x2a404181f3036e 0x4a43ca80a9013e 0x2dbc1258a5680ab 0x20e1e58a8880f3) (w 0x1c7a04fc8d50261 0x24f41b540a99692 0x224c38540d785ca 0x8a06fc22901b7))) (q (q (w 0x2220b0c5530452 0x11f447a418d95ee 0x37c5c141f388f6 0x92655f808881bf) (w 0x204212ec3d50dd1 0xbba15bc6ff00de 0x87c10c875b03ce 0x256c2378b148433)) (q (w 0xb2e4be82f50d42 0x434084808f0981 0x5ea084c2f50d42 0x223409c80990932) (w 0x138c084818b0372 0x47c16a8aad0596 0x4a44be86a103ce 0x2c44112821905ea)))) (q (q (q (w 0x1d6c2a2821f0eb6 0x76c12d4099843e 0x26609482190132 0x4262c8824d07fd) (w 0x43604c84350045 0x47e0368035121d 0x43604c88db0219 0x1eca09cc4791219)) (q (w 0x4a4294418b8252 0x19e20c5c18b0132 0x1d5c09cc8dd0272 0x76e38289a70eb2) (w 0x86646e85790921 0x47e10c811f0de9 0x47c37f81731059 0x25ac03689e6823f))) (q (w 0x47a036c7190dbe 0x131c0ed806d0aa6 0x7c0bd8023022e 0x13d4094822d0132) (w 0x8dc0a0818b021a 0x1b60448a350632 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,100611824025647),(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(12,2535548817783202240660741470543901),(15,14362787926),(16,156546838408199490898281799097936335093792),(17,1425454),(20,8523413693229625106605),(24,106389051186294267465375761),(25,1393961288523378245882914421360810006944096273),(26,1349333934173743100870158449731975586219433998),(27,1188999232510689289),(28,4464548965583463874585),(29,16980082805),(30,1017924578943811722),(31,14630469679),(33,14362001455),(34,14362001441),(36,2535529008929148051664053484126234),(37,4462669911486872350414054800654482),(38,8707854109071897878667),(39,16308748318),(41,616563959642325039907743432736),(42,127005874454574),(43,8965964399369407094918),(46,127008761258150),(47,123155906691105),(49,41875225666782005104206695762565955729),(50,544755279439118145865691332752),(52,14362820694),(53,1139547606466412574),(54,5132048860410628715492030448648214),(56,8929061902373466005673),(59,86447346525261846580297759),(60,8966158076693439766703),(61,1040434330005020807),(62,859166961513258265664530341919),(65,63775301488567738366566414),(66,95668115996815),(67,8929066404873044705419),(68,1982578),(70,1094504467327066330),(71,2072801),(72,708186330525489717430808944659),(74,1116979574979878942),(78,105563720106017),(79,26125345419253054536899987026500122338348176130054),(80,66498742345067554189582476),(84,1884184),(85,9150449853405500702870),(88,116010826260627),(89,125358554357905),(90,16980541501),(93,56826155070416369027793036),(95,2535526529422292022065112981692433),(97,282270278373146871828672757766),(102,117570471175457090184601610),(103,8043645186436696907807),(104,16980345020),(105,139102986379445),(107,7708108006276379231926934898696224),(109,1425432),(110,12550758479),(111,123149664657432),(114,106394770402113081007939616),(120,8043618172539943247899),(126,1825580289944514897476308764278790),(128,1022419930287661190),(129,1135043461780512846),(131,75264192524140601371189414),(132,9335146993667181863093),(133,986391685037965471),(135,9039999090686516748458),(136,1116994966531817529),(137,3383607),(138,981886983951990811),(141,9335079428127496331421),(142,9298276025712023183453),(144,29319845736435318991872026),(145,75264672184532411711291573),(146,544755278406032920444407013520),(147,710606902247952746125117874198),(148,1581239),(156,23112146916757877962244434431194289816401355153430),(159,503638508511097501600358499547805483597858),(161,981890277923299383),(163,284754017687192385712879280150),(164,3579078226246335963158),(171,12617964804670193491990),(173,133606233923753),(174,126456051654710),(175,85771571437601),(176,1187919),(182,986391135013740701),(184,12618009843415447429145),(188,14564114486),(192,1010262439420710375717817466898),(193,139104462839981),(194,1135044009792184435),(195,69823878815973622005727400),(196,94018043199622),(197,1139528366422450230),(198,127006881923186),(199,1121529913382019245),(200,29319845686869884500394006),(201,95117554827398),(202,99515601338502),(209,1139547611231740086),(211,9335043407577150242960),(212,14352026281799475060742),(213,100617059377302),(214,8966158076696191262895),(215,1121499123834757255),(217,8744797146709144993927),(222,819750800968704134),(223,76171477247701880575164530),(224,1139544312226996437),(225,14362714198),(226,1121523315976618157),(227,16980320457),(230,1094477526070411414),(234,1116994968142667834),(236,102816082485383),(239,9298280512273448853643),(241,7896035226496384876690),(242,76171514141193877023252652),(245,1121499123901980838),(246,837765199746654346),(248,2332719768173730046861926101008415),(249,117269494288334069109948482),(250,15503769769),(251,69823841746828046554751146),(252,13651694059681800183858),(259,10551947455322220896270),(261,71636972226331059042861204),(265,136904768463029),(266,12986944724889504055321),(269,1022573837773095336522956595222),(272,554655172902092315284620845070),(277,1139534963022348460),(280,284753715345052498618726211606),(288,963868737152409734),(289,36272091640008663909163026),(290,11289920815357093109778),(292,1017933926738837618),(295,554661819595834264948295598105),(296,842273747243294867),(299,130307766149332),(300,837769598330101906),(302,819734300642762767),(303,8523229028602338467990),(304,139104932790350),(305,136128400686889749762659555718424179056646),(307,4685689757393953241241532473016346),(308,114859759342597481028821024),(320,15168397517),(321,8966135553199758000274),(324,26297162157928486757777430),(325,75264155684704996470218931),(326,1040455769877831814),(327,136904701567127),(339,11806208973589042167833),(341,15571099853),(343,68915671624572380950904982),(344,1990871),(346,6899906540717217112215),(347,1116971880478400527),(350,136903694753961),(358,1094477526070321287),(360,284755528844462396549617623062),(361,1139547610224885838),(365,309520072655047512639608127520),(367,129757875871910),(371,139103389327578),(372,4611978784841578840090),(373,37782289539703984942719001),(380,40212919757234524331778939874890211354),(382,117659959279639),(384,1035951066443358295),(386,8929246551057766998185),(388,299616249518986732075724759071),(391,66498004475292510776885281),(392,292764214429425678),(393,9298140900131283918875),(394,76169411027718040785748122),(395,916113412467674390415538610231),(396,136354475982937),(397,76171477315281164491440278),(398,119859720913068),(407,1855604549021794336),(408,14794739153262386675778),(418,1094501718346637516),(419,1139538264376017084),(421,1026919683100868776),(424,105563720744993),(425,1094501717406695558),(426,11437526291493953937430),(427,1121529912375042229),(428,8707881085032278220829),(431,9187523502581048852648),(432,123159598211216),(437,11806479192865622130720),(438,1135044011537080521),(439,136903225057464),(440,1121530462198112440),(441,12765556771658043711519),(442,7084364929169577697344),(443,846825949201222249092370858072),(444,1072112597870639041122626953241),(446,120406657876102),(447,124259512213643),(449,1094498968627798197),(450,13557407914),(454,1139544311555612853),(456,708167595791306957863470358560),(457,1121523314567012519),(458,1116998271308333089),(459,136905506963637),(460,15168282765),(461,8929061901823173116039),(462,9298167939323516395550),(464,1292580927314640918),(466,708177872841491411418101768224),(475,8966135553199758074039),(476,871585959133831136440144814112),(478,1049462973092544721),(480,139104060121269),(482,129757875871889),(486,1094477526137757862),(487,1094478076094898349),(489,1441220604597854240),(491,1094501717675163786),(492,1139544311152943261),(493,12470512453668838203410),(495,117654254461006),(497,8966104024150317392006),(502,8560329705972183711912),(506,13023964301730452537376),(507,9187519005577685860520),(508,16617236399593237087901235419493253126),(512,1139547610493149365),(516,1121530462734844065),(517,1026919682631073959),(518,15436529718),(525,1040455772226838663),(527,119861331779735),(530,309521584070549423609721593878),(531,1139536065218691252),(533,86446239720617418101612566),(536,139104597278925),(543,117659825201238),(545,240188176272914189469111025689),(547,819754099772031030),(548,10551893412126692392977),(550,1121523865866739929),(551,1121530463943147702),(552,1292596872448065618),(554,136904835448911),(555,1558366973212639258),(557,226503757889568),(559,73450582451812417874075794),(565,8929061901822569136274),(566,819742547047030807),(577,1884207),(578,124257364713626),(581,124257364730029),(583,16980058293),(587,1121523315976618184),(590,9150566944792560541789),(591,1139536064883155144),(593,36572035410387666330664985),(596,1026944424931295389),(597,1121523863114916015),(600,1121515066753458342),(601,2398342459004633096206),(610,76171514204268464082493656),(617,12987052816778924843040),(623,8412544060560386654376),(625,16242229475),(626,113648325319804157141418100),(627,206716307021912),(628,12618117929805699014681),(629,136904701575352),(635,4464575984432851640345),(637,103367622080973234130591759),(639,1654957),(640,9002875852431272140864),(641,1589821252104241226),(642,19647258430245742634549270),(649,455617246170867498827846516767),(657,188022327369750),(658,15168020650),(659,1089973376687399081),(664,124258371403944),(669,111834013960417611940257874),(674,134702725243055),(675,1121523313090666662),(677,117658348609675),(682,102816485335194),(685,136903694885048),(689,86744892187379471762055193),(690,9150449853955188408377),(691,981904030141407387),(693,9003105606939157643476),(695,15838961803),(702,13872496542212319518776),(703,73450729886136926427529384),(704,1139544311891157173),(705,16711983320),(706,2515308503280075497729613917339700),(711,842272647865933978),(714,136904701509805),(717,1121521666105204940),(718,1139547061408465069),(719,86749725833375356918964256),(720,284752808613717738307371589657),(721,9298276039463032750258),(725,37781108803954885181751310),(730,9187541515881389105321),(731,75264044968212307621019794),(738,1121524412534538294),(741,1135040711994867791),(745,15168282794),(749,14351864145614343323654),(750,13651153631026661179442),(751,85767947010076),(752,76473265994284957074432145),(753,12617969311018599497743),(754,15089733908562725388294),(755,15089887040847405711394),(756,3449143),(757,3514655),(759,16980246697),(761,968374537145409671),(762,3481873),(763,1094498968963309715),(768,3449113),(769,3514649),(770,3547417),(771,12953198638),(772,539799892430775839478346530847),(773,103916131229862),(774,4612122915974116999197),(775,3383583),(779,188570606698528),(780,3547423),(781,226503757856800),(782,1121523862846480534),(783,864744460742484032),(785,1884334),(786,1139540462124204220),(787,1121529912375124149),(789,3186995),(790,136904835449001),(792,1035914782559445025),(793,309521584070549424160954171448),(795,16926990841650492131688462),(797,3547447),(798,3383611),(799,3416379),(801,16912449583),(802,11843372711803125203004),(803,80273610948675),(809,3547457),(811,102816283877515),(812,1044962122311344342),(813,14647165200672710262850),(814,6863017558368784269427),(816,15052993570294320398402),(817,708169407630230618701450911766),(818,1044960472708358344),(819,1008927827197239452),(820,133604757184693),(821,76473745663678469782593736),(822,2744607),(823,125359158403281),(824,9298280542513239957673),(826,9150593972441799458873),(828,284755528881373903497283764246),(829,3514711),(831,10551893412126692425745),(832,101167352135815),(835,2398324455051618361358),(842,3514721),(843,842260551895662620),(845,1116972981198831736),(846,29319845736440270149992480),(849,26296350451642499535708185),(850,824252750724522122),(851,2398346963154150572046),(853,2398328957001978265617),(857,1008872843427455033),(858,3416435),(859,3449203),(862,1135009371148263485),(863,117654254460975),(864,69823509818040105039192202),(866,8043600137796039745593),(868,10551929453568162258958),(871,9187577550176570228920),(874,616563959642325039907743424544),(875,103366643671179),(876,16711876777),(877,1121502422235340957),(900,98967590600728),(916,11806208973589243494429),(917,8265118743802790084752),(923,1026923531660058799),(926,134156727935186),(930,15168135341),(931,1139547609687875765),(941,9334921798841533825192),(947,123159866687693),(948,1139536064010420369),(950,601707171482019217629267410998),(951,837768498281513018),(953,3579060207452397232153),(955,98967590600782),(956,136351656190009),(957,1135026959375114318),(959,981883686357368922),(960,1008905284121591904),(962,4612172457769041354784),(964,136352327213111),(966,1139536064882999453),(967,1135006073687965820),(969,1121529911972421813),(972,9187577545776241746090),(973,9187573050424897913012),(974,1094495118525128843),(975,15033811040),(976,1121529913046376658),(977,1040432130981740683),(978,194068164837408),(979,102816082632846),(980,3579082724898160984081),(981,27506309415048039130251290),(986,136904701427878),(998,1117010367815032890),(1034,648571678628700176),(1043,6040502350),(1048,123158188392481),(1060,15436873824),(1062,16644882552),(1063,1116979573369020446),(1067,133606166700245),(1068,12765709902292852555850),(1069,1121529913381675189),(1070,16643981359),(1071,157784281153568),(1072,10551947470165694996502),(1073,5801383230797183359292692140400662),(1074,238048629948448),(1075,157784281120800),(1076,124257498947757),(1077,3449209),(1078,71334297747781722267123744),(1081,133606233923782),(1082,12618009843414642122777),(1083,36574286124865180886564896),(1085,1094477526070108243),(1087,10604134430),(1088,309519768837001462063827255318),(1089,207262304370720),(1090,4464634531777360625696),(1093,36574286084320138514333728),(1094,102816082608270),(1095,986394433817034909),(1096,86441553801713007995387935),(1097,385048),(1098,10551947470165694996494),(1099,1094477525801844870),(1100,11437526296992653131814),(1101,8043618171438351753274),(1102,1013424825727049743),(1103,10551974489564368805902),(1105,2398346977998295793690),(1106,10551893420373096783894),(1107,1891529437762207758),(1109,1044962122311065775),(1110,1121523315976364207),(1111,309521584070549423609117614102),(1112,2398346963154150539278),(1113,86445059002895914815307808),(1114,136905573990601),(1115,1139513522008596634),(1116,963850593868234838),(1118,86441406191725022686732313),(1119,1292586425543950368),(1120,9187523509180333392056),(1121,3383643),(1123,1040455772025577647),(1125,37783211917454912755327005),(1126,29319808829440772280672285),(1127,1134987379708313724),(1131,1008911881928704047),(1132,1040455771018903687),(1133,1425487),(1134,36574286205931623916429337),(1136,3449175),(1137,26297162157915291007500302),(1138,26599578080260235488083990),(1139,3383639),(1140,1042415336882693115867868577814),(1142,10588994107642506338333),(1143,1040432131183337622),(1144,2892119),(1145,3416445),(1146,14315123807345938333762),(1147,16980418748),(1149,8523422700428678496424),(1150,36574286124867380379582496),(1151,103366643826827),(1152,129755929600175),(1153,133606502359210),(1154,3416411),(1156,1135044010932404326),(1157,1139547611231748312),(1159,26599578080260235488075790),(1160,1121515068766740661),(1162,1040432130981970062),(1163,15436333086),(1166,842273747780214938),(1167,8486484144393913065499),(1168,12886327360),(1169,2398328948755641057294),(1170,136904835317790),(1171,981904030141407378),(1172,126456722743360),(1173,15436611648),(1174,15436791894),(1175,37783211921949165929889821),(1176,1581135),(1177,56221839824645732097507474),(1178,623997044361322215168565248160),(1179,1135030266030686301),(1181,3383667),(1183,75264635291046463315353781),(1184,102816753819802),(1187,9150454358654328406176),(1188,828762947891486858),(1189,70125962426643834552836167),(1190,13872496542762679066649),(1191,9298275992726473170974),(1192,1117015859333111863),(1193,9150404794861318774800),(1195,98967590412366),(1196,139102986281117),(1197,15167873163),(1198,1017933375103951017),(1199,1441218405574565920),(1200,16980394154),(1201,96216797241383),(1202,66525688438839),(1205,12618090910408166268950),(1206,139104060407989),(1207,139104060407981),(1208,11585073225236054728730),(1209,129757875929289),(1210,12618090910408166268998),(1211,96218878623886),(1212,12765664862997775466522),(1213,1693481561116835896),(1214,1139544860908855483),(1215,98967590412335),(1216,7084252354570109820987),(1217,1121521666642092236),(1218,309521584070535900715876286496),(1219,842273747645841542),(1220,13872496542762007986201),(1221,113643639274792352479641625),(1223,68916667748755110045745310),(1225,8486326530506415587462),(1226,125359426797777),(1227,9298280542513307254996),(1228,1094477526070542490),(1231,27808651550416138681237526),(1232,3579082729848245288992),(1233,1094477526070509718),(1234,119858848432296),(1236,1384494),(1237,2398346975798534291481),(1238,1581102),(1239,12080783407),(1240,10551929440923711389721),(1242,1121524414950457434),(1243,1292583126337929242),(1244,9297870661063897899023),(1247,819742551074037814),(1248,29319698144468883111936022),(1249,1855549571292463129),(1250,134702725243050),(1251,29319698112917294823981078),(1253,10551803340134145040406),(1255,16913318012),(1256,124259445063818),(1257,1134975280180633631),(1258,29319845736440270149648410),(1259,1121523315976642774),(1260,1035907084434268175),(1261,1008893188419747873),(1262,1544765462205054998),(1264,102815746965565),(1265,16926990841650492131721238),(1266,1139547609419415733),(1268,26599578134303431016497166),(1269,26599578080272879938953242),(1270,1139547609687883957),(1271,127008761045161),(1272,127008761110697),(1274,37782289463144991374442527),(1275,1139547611298848996),(1276,16926990841650492131713038),(1278,1121523865061089449),(1279,15839338695),(1281,1121530463540412625),(1282,14631207087),(1284,1044958273215070297),(1285,12987070831177367224352),(1286,1384527),(1287,8412526041763293757582),(1288,933474495296642634549762899982),(1289,106115087368246),(1290,1562802403186180128),(1292,10551929453568162258970),(1293,76171477315283916290687186),(1294,1040455773367730351),(1295,9298023790046486437952),(1296,864791189852258327),(1297,1121523315976634537),(1298,116009685147786),(1300,1121529913046130869),(1301,8043744298621432561863),(1302,1094502268303753416),(1303,47833990553623),(1305,136905574113496),(1306,16980582593),(1307,1121529911972389045),(1308,8043744286519219970071),(1309,309519770017737215563648335942),(1310,9150233644879191466009),(1311,12214255663),(1312,38219848529787432921822488577878253594),(1313,11437373169657520209951),(1314,702640713217220636),(1315,129757540466892),(1317,136352328237113),(1318,8486484127351483146333),(1319,136905037242576),(1320,1094501717675245743),(1322,133606502359242),(1323,125356406628527),(1324,119858848456876),(1325,1121529913382019285),(1326,1022417731398590602),(1327,792356585627828931104357138464),(1330,15237402448290388369422),(1331,102816284008602),(1332,1103507265045233832),(1334,119860794843274),(1336,1094475876803010707),(1337,75264635322574957228515506),(1339,133606166577322),(1340,138553901154351),(1341,1711498158918238300),(1342,37783396492986989851140125),(1344,11437499272096353927190),(1345,1116998272918601785),(1346,1139544860908806301),(1347,9335169527061367455956),(1348,36573216146123571549315086),(1349,708148853788291758570403495953),(1350,12618117929806504124441),(1351,12765664863547799822362),(1352,1292599617871151129),(1354,103366643630131),(1355,3039579),(1356,1121529913381609641),(1358,792349332072929274772731658272),(1359,3579078226248617910301),(1360,102816485294234),(1361,12986944727638820380743),(1362,1008911880117420065),(1363,129757540466897),(1364,13651153631026661310546),(1365,8744779129014718185626),(1367,284755528844466903997535723542),(1368,571996609764109550677930729494),(1369,11806461196059701379097),(1371,127008761258182),(1373,98416425255046),(1374,8966135548799832473746),(1377,1040432681274695830),(1378,126459005214798),(1379,8523413684433464967302),(1380,981890278393331745),(1381,1441187618846122001),(1382,64685316704144713632112774),(1385,981886983952621703),(1388,86871082655759),(1390,837756402579128347),(1391,12987070831177165439005),(1392,1876186),(1393,284755528881373903497283764250),(1395,810742502202261534),(1397,9298276039463032791218),(1400,16980025437),(1401,36574286124867380446691360),(1402,1040455773099180166),(1404,133606233923750),(1405,102816753819818),(1407,139103389049005),(1408,102815948423322),(1409,102816082665626),(1412,12986944725439192760337),(1413,1135026963334570077),(1414,9298248963432396005392),(1415,1139547611231781052),(1417,1017933375103950986),(1418,124258371461295),(1419,15504023766),(1420,9150427321111833264248),(1421,1094475325906346131),(1422,98967791845406),(1424,15168037037),(1425,134702725259445),(1427,16980345013),(1428,4464634531228745654297),(1429,14630576218),(1430,711604479078096926),(1431,16980541628),(1432,15436824666),(1436,8043744303020015943879),(1438,15436562490),(1439,121510666264714),(1440,1116991675178483832),(1441,846824135148410040490903928854),(1445,139102986444987),(1446,76171477315281164759933111),(1448,309521584070549423607439925273),(1450,8412557571359201657000),(1451,15436316700),(1452,9150404784419448447030),(1455,1117010367546597430),(1457,1094477526137757831),(1458,68915671629080378624761991),(1459,103367622207080622914215958),(1460,101167351849095),(1463,1040432681274720431),(1465,9298280542513306992820),(1466,37222846517228019213326998165016182928),(1467,11437499272096421175318),(1468,1022419932166848682),(1469,1121521114201645228),(1470,76171477315282263801692328),(1471,133605830647955),(1474,9187519004478308466856),(1476,3039519),(1478,6040436766),(1482,1008892088102420513),(1485,963872585442344983),(1487,11437373169657520111647),(1488,100061598367774),(1490,123158188507169),(1491,11806208974138932191257),(1493,15033172015),(1497,1026919682631073951),(1498,6973711527561803710492),(1501,1116992768381034553),(1502,1134992874514653262),(1504,1134975278972657679),(1505,136345952133198),(1506,8560329705972183711911),(1508,111829881506892948957519927),(1509,1062973769558474926),(1511,136905574113464),(1512,125356406562984),(1516,10551803340134145040398),(1517,8966144539505473159327),(1519,27808651527885493341773846),(1520,73450656238788712510881960),(1522,37783396411922745173434393),(1524,1008911879311573025),(1525,133606166470837),(1526,1950127362490720288),(1528,864777999538044961),(1529,86441775126610894857117713),(1530,571996609764109550677863374870),(1531,1135043453861503065),(1532,76473745668175471400419512),(1533,11843057410895304146969),(1535,1121529913381945525),(1536,126458467663951),(1538,12987624799770459734048),(1539,106115086336016),(1541,1884353),(1542,136903694672041),(1543,648554082684100624),(1544,127008962429102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049018 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2663a181390e71 0x15e410d832f12f9 0x2bcc23c8b4a821b 0x2abc41682a5021a) (w 0xbd447b811b0132 0x1c0c55787188133 0xbd447b811b0132 0x3ac22b8b4a8133)) (q (w 0x2414142823b05ae 0x19f433b83d10c76 0x2644a88b43104a 0x62c09482f5003e) (w 0x22451a83190282 0x1b425e810900da 0x8cc3ad406d8212 0x1c62036c22d00da))) (q (q (w 0xb5c08580eb15c6 0x2d2c597847904e6 0x8cc3ad81090112 0x1b417e80cb0e36) (w 0x8b417a801f0632 0x5040c58129146a 0x10f4416406d811e 0x105c20c83d10e32)) (q (w 0x1c6c0658b428133 0x4a424789468213 0xbd40368325146a 0x42e2798a6880db) (w 0x222086c5770111 0x2e2409b408d811a 0x46e06a80fb1792 0x47e28d83670a19)))) (q (q (q (w 0x2d0209cc59b13c9 0x79c55082d90402 0x211439b41738446 0x1fbc343872282f7) (w 0x8ec0bd87c3044e 0x2b434d80810ec6 0x1460b9805100ce 0x2b63f781510d4d)) (q (w 0x2b2040c0811631 0x19c11486ff044e 0x14416a82dd01d6 0x5cc040876303ce) (w 0x16545ff83f680a3 0x24ac0d689208103 0x224429e88ec815b 0x1543e38a470f5e))) (q (q (w 0x24ac2a980ad09c2 0x1f8415887e30fd2 0x1fc425a87e5090e 0x1b220bdc74f011e) (w 0x1a3c30c88e70bc6 0x1bb20c5c0d50d32 0xed41dd8b270ed2 0x13242668479143e)) (q (w 0x187c3f487e10316 0xac43f387e30f5e 0x86602a892a83b7 0x76e0ed821f91ae) (w 0x1cc43a7835102f6 0xd440ed874e82f7 0x28b412b835883b7 0x2b449587c709c2))))) (q (q (q (q (w 0x12d43f287e90562 0xce40ed808f0fe2 0x2b6398817b0666 0x28ba0bdc2ed08b5) (w 0x81c0988461075e 0x3bc0bd860f1186 0x5ee158892d090e 0x5ec41484b51655)) (q (w 0x13c25a80ad06a2 0x5ee04789cf16ae 0x204c40289f50f95 0x92c46c41db8aa6) (w 0xa41a981d317c2 0x76c01181b71156 0x2b41588351076e 0x13c25a8ae1011e))) (q (q (w 0x291a014c17b09c2 0xfa4103c3390aae 0x1c0dc8abd15f2 0x15aa12bc4e10562) (w 0x13845288273040e 0x9cc50e42078562 0x81c51683350ad6 0xf5a12dc2b109c2)) (q (w 0x96c141800b0422 0x76c011825706a6 0x138425a808f0562 0x1d1428c8be084b7) (w 0xb2e27082b10706 0x1d14165815b17c1 0x2b84158825b0706 0x5ec01484e1096a)))) (q (q (q (w 0xa60568351009e 0x2a9a0adc0df0e21 0x29b20bdc4b509c6 0xbc4014405980b2) (w 0x78408784b905f6 0x12dc47d410f896a 0x12e44c782be84b7 0x1aac37842e1896e)) (q (w 0x24842a9875305db 0xbbc517875285df 0x87401185530386 0x12e425b81d105c2) (w 0xb8614d84d50b06 0xb8415e89a5045a 0x2692170c4d5096a 0xf1c17042ef896a))) (q (q (w 0x194014817a85c3 0xf1c1df8a331406 0xaec13c827704ea 0x134425c82e1033a) (w 0x156a0bdc4d909aa 0x2820bdc17b09aa 0x192050c2030402 0x9dc13a812d073e)) (q (w 0x80e60786e2825b 0x80c0b181510e09 0x66c0cf82ee82c7 0x238a0d0c9950342) (w 0x2dbc3a54203875a 0x194382826f11ba 0x2b9c39380b9025a 0x8744a783d114fa)))))) (q (q (q (q (q (w 0x245c04480230446 0x1d5c3a6804f0aa6 0x12d43b187650ea6 0x136426884b9011e) (w 0xce425b806902f6 0x2bc092404f8342 0x19413d840f07d6 0x2be19c819d0172)) (q (w 0x8c506821d05dd 0x12d405781258aa6 0x68426c84d509a2 0x80c4bc426f896e) (w 0x1b8403e80d500de 0xf4407d8a7d0e5a 0x35411e85aa80fb 0x1f43e18743056e))) (q (q (w 0x1a40bd808904de 0xa203ec04f096e 0x8a101c4b9044e 0x1c7a137c553043a) (w 0xce405c806517d6 0x9dc041840e84ef 0x28345be80b90b26 0x1a426c84d509a2)) (q (w 0x9bc2a7833d096e 0x8c101817b0342 0x1bc03e808f0aa6 0xef45164083809e) (w 0x20c37d40b989c2 0x153c03e80b9109a 0xcd40bd84b7096a 0x89c304407d8342)))) (q (q (q (w 0x12d405c84830046 0x68419a84b9096e 0x1c52041c07d009e 0x20c044810311ba) (w 0x23c03e88110f66 0x1f625b806902f6 0x2bc11e85ab0e71 0x88c05c877f0112)) (q (w 0x1bc0118829043a 0x1edc51c85530a9e 0x12d403e88050dea 0x136426a84d1096e) (w 0x1f602781a1066a 0x8f408d84dd11d1 0x4dc044861307a2 0xc4c05c80d500de))) (q (q (w 0x1f144098701105e 0x23c25a807d139e 0x68419a84b700d2 0x51417c407d809e) (w 0x2bc078872f1136 0x87411180b90ede 0x1bac59e85530046 0x12e43ee87cb0f9e)) (q (w 0x1a426c84d509a2 0xcd425a808f096e 0x25e2041c04f0342 0x184c48288e102ae) (w 0x2f421580f18c22 0x2694057835104ce 0x134402a822305ca 0x1f409484d909aa))))) (q (q (q (q (w 0xf44041804f01f6 0x87425b80690112 0x154c01184b50342 0x88c26f411b8972) (w 0x2fc39f829b015e 0x1bec4958a7d02a2 0x12d410e811b109a 0x5ec26c84d509a2)) (q (w 0x4a402781a1067a 0x8c2a7808300fa 0x1a404483d10aa6 0x9dc26f411b896e) (w 0x2fc14d82ad0446 0x213437d892b02a2 0x46c01480b9043a 0x136426884b7096a))) (q (q (w 0x68419e833502f6 0x20c03e8129009e 0x12e42a980230a9e 0x2bc2598738817f) (w 0x87411180b90efe 0x1bd43f2882900de 0x154c2a78023017e 0x136426a84d1096e)) (q (w 0x13c0d08335096a 0x2fe041807d0252 0x1cd4057821d0eed 0x134404483d114fa) (w 0x12dc03484d909aa 0x8c111817b1022 0x4a45f887e113ea 0x12d405f88050972)))) (q (q (q (w 0x684027808300fa 0x1a0456682948237 0x164c125812d0aea 0x46c014821d134a) (w 0x1f844fa80230446 0x12d405f880517e2 0x136426884b9096e 0x1f4094804f0342)) (q (w 0x2a24392407d8106 0x1bc05c808907a2 0x21544098701105e 0x23c25a807d139e) (w 0xcd425b806902f6 0x1b82027c04f0342 0x441e880af1196 0x8743768089161a))) (q (q (w 0x265411380b90446 0x153c01186fb0786 0x1c0437a86e30aa6 0x12d437f86f10df2) (w 0x135426884b9011e 0x12dc00f817b09b2 0x156402c89008023 0x1660f384b51542)) (q (w 0x13c25a821d14b2 0x299203ec5530046 0xc8c3d3864900ce 0x2fc454187e10eee) (w 0x5ec113821d00b2 0x1d4c25b801f009e 0x16603e87b30972 0x23840448b670e29))))))) (q (q (q (q (q (q (w 0x1b2424186130172 0x12d4402817b1022 0x7c3d980d50786 0x8c44e8753096e) (w 0x16625c807d00b2 0x1d4c02c814b0e29 0x4625c801100fa 0x1b34546887b1311)) (q (w 0x22412983790cfa 0x31c15688af00b3 0x20443f087150107 0x1d4c40988051006) (w 0x12dc04784b50972 0x44094804f02f6 0x2be2a98054809f 0x6b404440b99256))) (q (q (w 0x46e4338448817f 0x262a027c07d009d 0xf1c027407d9106 0x286c2c9873c809f) (w 0xec41d589c0825b 0x31c21c8127026a 0x24b4424871f026f 0x22fc22441458a9e)) (q (w 0x240c04441518776 0x5ee236871482af 0x2bca0d6c4e1072d 0x2bca101c1030ef6) (w 0x22213bc103177a 0x934044424b8496 0x9ee2c68088849b 0x222170c5910111)))) (q (q (q (w 0x15c404442f18ae6 0xbe62ba808885eb 0x222197c4e10111 0x1624044433d912e) (w 0xd661ee80888687 0x2221b3c3e10111 0xf94044437987ce 0x94e12980888713)) (q (w 0x2221c7c58b0111 0x157c271425584aa 0xe8e2af8996873f 0x2221d7c9a30111) (w 0x286c04443bd946e 0xf562af8a86877f 0x2221ebca5b0111 0x29c404443dd90e6))) (q (q (w 0x7060e0808887c3 0x2221f2c55f0989 0x157c1b643e794aa 0xfae2b5808886db) (w 0x2221abc3570111 0x215c04443ef8afe 0x103e2af893487ff 0x22220cc55f08d5)) (q (w 0x157c0434429889e 0x10d63b68088810f 0x222227caeb0111 0x168c0444457969a) (w 0x1186516808888b7 0x222232c55f0b39 0xf34044446b96c6 0x11b65878088879b))))) (q (q (q (q (w 0x222237c55f0ce1 0x19ac04444778f26 0xf3e1e780888913 0x222248c5810111) (w 0x28a4044438d871a 0xa0e14180888927 0x2220d1c1a30111 0xc6c044449b94ee)) (q (w 0x129e54c80888637 0x222256c5cb0111 0x1cf404444b397b6 0x60e2af8182898b) (w 0x1c2182c55f0609 0x17dc04440718abe 0x13465bf8088898f 0x40a26acbff0111))) (q (q (w 0x266404441038abe 0x13662af852689af 0x222270cbe10111 0x189c04444e39216) (w 0xe0e1c1808889e7 0x222284caf90111 0x216c044450f8cd2 0x149e2af8b728a33)) (q (w 0x2220c7c18f0111 0x15c04441cd839a 0xf8e1f1808880af 0x222166c2cd0111) (w 0x1e6c04445298f42 0xf661ec80888a5f 0x2221cbc3970111 0x117c04442b18562)))) (q (q (q (w 0xd161a2808888bf 0xe6a1bbc55f06ed 0x1e74044439b8abe 0xede1db80888a6b) (w 0x22229bcb1b0111 0xd4c044407980f2 0x4262af810886a7 0x222040c0810111)) (q (w 0x95c04440ad815a 0x81e103808884af 0x222165c2cb0111 0x43c04440298052) (w 0x4b60968088821f 0x80a044c1ad0111 0x157c13b41ad8abe 0x9de4a986ec8407))) (q (q (w 0xa4a008c01109b5 0x6740cc82790216 0x14fe5fb88388a73 0x1e8a2a4c5c506bd) (w 0x23c44ba407f80fe 0x1566240843709a6 0x1ee22adc5631361 0x5340b3874b0972)) (q (w 0x52c603455f8e1a 0x1ebc38684b90e96 0x59460345638abe 0x157c3d785630f72) (w 0x5843d9455f8e1a 0x15ae2af8a5e8ac7 0xf944b98b5914f5 0x5e43de84790952)))))) (q (q (q (q (q (w 0x23c3e2804f081a 0x270c2a487c28adb 0x440bb87af0e1a 0x5e42af86d30ada) (w 0x1e44111856309ea 0x152620687b30aa6 0x225407585550f59 0x26942a4860f0cfe)) (q (w 0x12d4111821d0f6e 0x1e442b186e904ba 0x1d2c2af87b30aa6 0x129c22345498972) (w 0x1efc3c8818f09aa 0x1ecc0bc854f0aa6 0x972253c549088f 0x1d2c2af88950ac6))) (q (q (w 0x1eda26ac7ad0972 0x15aa26ac4d5096a 0x129c26a860f0c92 0xefc3df44d58f5a) (w 0x442a783cb094a 0x7c38681791512 0x158c374825d096e 0x1ef42e184d502ee)) (q (w 0x1f0c2a484b90e96 0x1f12252c7b3094e 0x1422252c4a5011e 0x145c05f832f178a) (w 0x1ecc3de854f0f7e 0x1ef40bc80110952 0x462b18549094a 0x1d2c2af82fd0235)))) (q (q (q (w 0x12e452587b3096e 0x5dc3d785630dd2 0x462a484470022 0x2eac552878911f9) (w 0x15e425d801f10ba 0x87410080230baa 0x153413f822f045a 0x25bc24c84a108f2)) (q (w 0x80423640bf8a9a 0x98205fc54d017e 0x87433780230aa6 0x67c24f851f0aba) (w 0x46e2a6896f0a9a 0x46c0bbc20108c9 0x9bc5f440bf817e 0x46e047822d045e))) (q (q (w 0x1654223c39f05cd 0x2fc186854d08da 0x111c236449992b2 0x29b2223c30d0a9a) (w 0xb7c27f81bd000a 0x1264223878d043a 0x2fc0cf819704fe 0x2ada0dec9590a9a)) (q (w 0xc3423242df93fe 0x55c24141bd837a 0x67410e8bd10046 0x15340de819f032e) (w 0x111e57f87d6837b 0x11962a88b210045 0x4fa223c39f088e 0x1ca414e829f0546))))) (q (q (q (q (w 0x190431e86b70c92 0x1e0c41d82e312e2 0x119448f873f0fd6 0x6f408d81ef0b86) (w 0x8f41cf80bf045a 0xf0c333411b888e 0x293c10083470bb2 0x5dc2a6819f0a2a)) (q (w 0x2fe0de80bf0236 0x43208dc15f1729 0xcbc0ae40a5814a 0x70416f833e827f) (w 0x57619782810a82 0x12241a181c71169 0x1ec080415f8a82 0x1dd43f9802080f7))) (q (q (w 0x1e7c0bbc553100a 0x89c28a80231412 0x12f425c84f5126e 0x50425f8129003e) (w 0x2fe20dec2bb02d6 0x6f40e0c5970606 0x6f625c84bf0576 0x60e25e81830639)) (q (w 0x1ecc0bd8479028d 0x2c9c39a88050f96 0x7c25e80230aa6 0xc640c18227097e) (w 0x4a425c806d146a 0x15620a3c16b097e 0x1cb43868443075a 0x26fc3d987b90f86)))) (q (q (q (w 0x12fc00f812f1742 0x5ee25e84b9126e 0x6f4237822d07ed 0x4a40a382271822) (w 0x1bc401988108307 0x201440387151026 0x8c0c1817b0aa6 0x5ac0b78147044e)) (q (w 0x12e425e84f50282 0xce25f8129003e 0x24dc35f8177003d 0x89c0118bab0046) (w 0x12e425f812909ea 0x46e25c811b097a 0x20420a3c57b1651 0x8dc08d416b8406))) (q (q (w 0x204408188dc8237 0x28fc0b7c553100a 0x26920bbc01f1126 0x11bc36d817b845a) (w 0x46c113802302ee 0x46e25f8129097a 0x60e181848f0649 0x4a451a82330581)) (q (w 0x6f6019811b0306 0x6f419283070639 0x46c01984bd0306 0x1a3c55189748067) (w 0x46e34188c311c2 0x11741d383ad1475 0x1e0208dc3d10236 0xc620c1c21d0446)))))))) (q (q (q (q (q (q (q (w 0x1c6423f811b0daa 0x1c44392871b0e2a 0xcc25e84b902b6 0x6f638784bf00d2) (w 0x150411183c11349 0x12f42a98023043a 0x24da0dec715037a 0xc62101c47901a6)) (q (w 0x80c4ea842d1466 0x9e44a080eb01fe 0x3fe25e84b9097e 0x1b5c0f08a6d0709) (w 0xb0c25e85950402 0xf4407f81d10e12 0x56c38d87190e2e 0x12f425c84bf037a))) (q (q (w 0x11fc08d40ff8066 0x80e0dc888c837b 0x1ee408482a10c2d 0x42600f88310fce) (w 0x15214ec3df100d 0x205437b429f91ae 0xb0e2a98b8c8583 0xfda084c1090e35)) (q (w 0xd844ac83d50b6a 0x69c59387350a82 0x8423c84810ef6 0x13d42a987750fe6) (w 0x20c4161820d162e 0x12fc02141a79756 0x69c2a9829c85bf 0x12f425f812f05be)))) (q (q (q (w 0xfda0d3c4b90066 0x8742758a3304f2 0x10b418c82e38446 0x8c25f8b170972) (w 0x2cbc0d64303834e 0x182c29c8811055a 0x201c25e81b70a8e 0x1c5401987e10972)) (q (w 0xa8430b8170860f 0x1ddc1e883070f66 0x201440387e10e2a 0x12e40198831097a) (w 0x8c10e82230606 0x25d437a4307834e 0x1a5426683bb0752 0xc8c324865111ce))) (q (q (w 0xa840de8724863b 0x5e40a183f70b2e 0xa6c52584eb179e 0xeec1684143863a) (w 0x1f9438886ed1442 0x20c458b81090286 0x6dc03f89488213 0x20dc4c5883880ff)) (q (w 0x182c29c886b165e 0x269418e864d0a8e 0x1fc14d80ff0646 0xc1c084829f036e) (w 0xcc41884bd097e 0x87411183030972 0x1a9207fc1a70046 0x2bec30588ef11fe))))) (q (q (q (q (w 0x10fc0db807f16aa 0x87407f801f00d2 0x2c5c0d380230446 0x3fe114807f897e) (w 0x4264d7859713ed 0x24840b3877b0cf1 0x154c40383df0212 0x7c58b80cb0586)) (q (w 0x12e409788930046 0x8c25f807f097a 0x8c51f803301fe 0x11e433c410981fe) (w 0x2014403896d02ce 0x24842a9854112fe 0x7c51f80bf0196 0x36a05fc3190046))) (q (q (w 0x4240bb80bf01fe 0x12e425f80ff0046 0x2fe03f8033097a 0x25b439a830d12fd) (w 0x21b423c84810c4a 0xf140b382ad0042 0x1dd43f988071022 0x13d42a98541100a)) (q (w 0x47441b40218632 0x1dec15688fc81b7 0x201c408810302ce 0x8602180210aa6) (w 0x2682084c22f00fd 0x9f403186bd1616 0x4ec09e84051646 0x187410984eb179e)))) (q (q (q (w 0x10e40b382b30802 0x145411a879f07ee 0xa7c010820d162e 0x12e4019807f017e) (w 0x42416f84bd097e 0xacc5bd81868043 0x224a019cb170572 0x8607f80230042)) (q (w 0x18e24b89d70309 0x1fe35e89810fe1 0x202a05fc54f1015 0xf1c11c40ff91b6) (w 0x13bc0cf819b0aba 0x142c41e410989e2 0x2fe27784ed017e 0x2fc08482110a65))) (q (q (w 0xf2205fc4f109da 0xcdc2ae880b02c2 0x2fc27884ef0676 0x132a05fc0ff044e) (w 0x3ec4db40ff8a06 0x1af43e3410990c2 0x218c3f7407f80fe 0x4ee1508880823b)) (q (w 0x141c144823b05e1 0xcfa09ec1a50682 0x2fc4c14143817e 0x61605f83be82ef) (w 0x32007c0bf001d 0x2fc004400d817e 0x61e05f83e48013 0x19ba0cdc0bf0b35)))))) (q (q (q (q (q (w 0x2fc226419f817e 0x8d605f834a834f 0x2d52144c0bf0b6d 0x2fc5b242c3817e) (w 0xb7e05f85e085a3 0x2eca0dfc0bf037d 0x2fc26f42f1817e 0xc1e05f84b28607)) (q (w 0xaba059c0bf0165 0x2fc50742af817e 0xc7605f84e0861b 0xb4a192c0bf17a1) (w 0x2fc0f242d3817e 0xcde05f840a83cb 0x199219dc0bf0e6d 0x2fc460433f817e))) (q (q (w 0xd2e05f8a568687 0xd121c2c0bf084d 0x2fc1a34345817e 0xe9e05f83f6868f) (w 0x96a165c0bf0595 0x2fc096425b817e 0x1e605f8078825b 0x4e2040c0bf0101)) (q (w 0x2fc0ae4139817e 0x57e05f815e82bb 0xd5205fc0bf05c5 0x15e417c42e38196) (w 0x39c13180e886ab 0x2bec2e042638716 0xb440f5438b938a 0x2aa2168c19d0566)))) (q (q (q (w 0x1c4a1dfc32b065a 0x19b41d943c38872 0xc9c03783bb17e6 0x8a437743b38652) (w 0xece38987f30766 0xf1e10e82f714b1 0x1e5a1d9c3b30ff1 0x1fcc1d983c98aa6)) (q (w 0x26942c787c88767 0x88c10e80eb01f6 0x24143cb873308c6 0x267c33b8553090e) (w 0x1fd43fb80d50a46 0x12dc25a87f31002 0xca419383b3011e 0x154c3f943b38656))) (q (q (w 0xcac194837287ab 0xf961ea879686e7 0xb2c17881cb0a11 0xecc3a884bd0706) (w 0x1d4425f832f0e8a 0x12fc3a842f18766 0xf6440043f78766 0x1ccc22e847908fe)) (q (w 0x1eac33b80f3120a 0xe5c3ff84370826 0x3ce1958329064e 0x1fdc0798a1d0791) (w 0x12e425e87f30ff2 0xbc43e483f70fea 0x841d98751065e 0x2162079c3b30ea2))))) (q (q (q (q (w 0x1f7a178c32b0652 0x19f432982270646 0xcac19384370826 0xf2647389c28767) (w 0x3cc1fbc54f0ff5 0x153c3f940f38fe6 0xf0c20944058ff6 0xfdc19788ac8787)) (q (w 0x3cc3d883e50fe6 0xa6c03c840487ef 0xac43fa81550766 0x12d43fc84bd0ea2) (w 0x3cc3d881290fbe 0xfdc3ff43b387ca 0x11fc50a43b38766 0xed43fc883105e2))) (q (q (w 0xe9c040818f045e 0x14642718c0d1002 0x3cc3d881290a2a 0x3fa0c7c3b30fee) (w 0x191a07fc32b0652 0x25640078009001a 0x1204400873307b2 0x5a407f847908fe)) (q (w 0x68405987f90dde 0x3cc3d881290fbe 0x361da83b30fee 0x1e4125838d089d) (w 0x154c3cb832f143a 0x1fcc1d980f30f62 0xc944b0400f831e 0x3fe19789f10922)))) (q (q (q (w 0x6320b4c24b0635 0x95436086470376 0x61420f816908b6 0x34046804d149e) (w 0xffc4f885430ba6 0x3cc3d8832f068a 0x115a006c00f0766 0x3fc006400f96f2)) (q (w 0x3620280f30f62 0x342a780210ff5 0xf0c3fa404d8fe6 0x32046c32b064e) (w 0x112437740ff8042 0x55456180bd0452 0x4a43ef804d0ea2 0x10143fc80f30f62))) (q (q (w 0x5a4136834a82d3 0x18643f983d50f2e 0xcb411d85690d76 0x248a0b4c00d0656) (w 0x7a448a818f80ce 0x2342f980d90c8e 0x2f414d88650cfa 0x5540b488ef16de)) (q (w 0x4a43ef804d0ea2 0x1e5c07987b10ff2 0xb52026c40507aa 0x79c399833b078e) (w 0x1fdc400857b1196 0x3fc3a884b5011e 0x13409487df0656 0x1ec41f2800d0ffe))))))) (q (q (q (q (q (q (w 0xefa046c40501e6 0x1fdc4008373152e 0x8425a808f0ea2 0x2343e4800d009a) (w 0x2fa006c7ff080a 0x1fec046c515034e 0x341f2804d0a9e 0x1b43f3400d8fe6)) (q (w 0x43c12c404d9072 0xf206cc2730216 0xfac19c83810596 0xcbc158828301b2) (w 0x6e40dd83dd039e 0x3660028007031a 0x3ce19782070505 0x3cc005821113a1))) (q (q (w 0xf741978ac70562 0x4aa079c0d9031a 0x2f2c12a84d1014a 0x2cfc29681890732) (w 0xedc01e89d10702 0x16c292403d8562 0x2c22f8531066e 0xac425c8029007a)) (q (w 0x3641ee81cf065e 0x63407981b70252 0x6145118080807b 0xe0400583e9011e) (w 0x126c0a183650692 0xf419785d3068a 0x28aa06cc3d7014b 0xf42e9849b06b2)))) (q (q (q (w 0x3ce19780a5066a 0x14940d982b1069d 0x29419a803d02ae 0x364079812d065e) (w 0xc843e340a5811e 0x183c31f86490592 0x107459c40d98c22 0x12dc2d8846081e7)) (q (w 0xcbc07982f5030a 0x24ca079c08f007a 0x1c017802d0b66 0xd3c230810f021a) (w 0x12dc18e83eb1672 0xf419783971446 0xe240ca402f81e6 0x1b0459c845b069a))) (q (q (w 0x291c199802f030a 0x16c047803d065e 0x291a02dc0a507ce 0x16e197805b0672) (w 0xcd4158855708c1 0x92c1f640f380b6 0x2ce207fc32f0332 0xf401781850562)) (q (w 0x7b2017c0f3011e 0xfb414183b70016 0xfac0e582110216 0xcbc02e83690692) (w 0x29402d81ff007a 0x602005c02f01e6 0x1d40bf809b0bca 0x35456e83b100e6))))) (q (q (q (q (w 0x28643648b9f1486 0x90a017c00d10fe 0x24bc4e58097085e 0x1cb400c8adf091a) (w 0x1dac3e287ad0f72 0x3443f802f0f76 0x183c08988e70d2a 0xd4418f86490ca2)) (q (w 0x66034807f015a 0x1302017c1af0011 0x219c099403d8562 0xc8415a89e080b7) (w 0xa6c3248293052e 0x19c099805b0c1e 0x83402a81e7111a 0x2a84186405d836e))) (q (q (w 0x1ce0f387a71606 0x147c49383670285 0x9d4109850f0b7a 0x69c36c407584f6) (w 0x196451140978a42 0x26e29082b1065e 0x53441284b90ead 0x2963f287191592)) (q (w 0x1c44376814b0e9d 0x26c24140ad82c6 0x24a42a7863081e7 0x6c4083850c821f) (w 0x26a2083c51d0572 0x556005812b8906 0xac43b383450255 0x11fc16d416382aa)))) (q (q (q (w 0x58e0b186d882d3 0x3423e847b0b09 0x122c4ae831c82ff 0x5fa0c0c2b10706) (w 0x16bc073835b04d6 0x14fc27284c9099a 0x6162d288471072 0x2c9a0acc1590e51)) (q (w 0xb44017418985ce 0x153c010871e805f 0x4b417084c4831b 0xcbc0448a1c825b) (w 0x844244195897a 0x14cc10580188343 0x774434829b0146 0x42c2df833d0326))) (q (q (w 0x50c086851b0836 0x119c2388475071e 0x14bc214837f06f6 0x6615881a3065e) (w 0x1dda051c3011039 0x177a0c9c5ef164e 0x2f645cd41a39516 0x1d3a0d7c06f0892)) (q (w 0x194c0d9cacb1262 0xeec21c84cd0d32 0x6bc3ac874d0e0a 0x1a422c88b30346) (w 0x12f425a89db0976 0x2e3401887048373 0x24c411040318eb2 0x776034806f042a)))))) (q (q (q (q (q (w 0x7a630786491595 0x1f440f489310fcd 0x183c34781dd0776 0x28c05f802283bb) (w 0x153c2a9842d03db 0x77438d83bb099a 0x6e4307868f0062 0x12d425d806913b6)) (q (w 0x1f820eec459097a 0x2b7c40981e9146a 0x77440383df0f96 0x12d425e89db0976) (w 0x7760dc860f0d1e 0x1cec52282150e05 0x6e4307868f03ba 0x12f44ed84bb00d2))) (q (q (w 0xab454e41b9896a 0xd544c441dd8fce 0x128c152823b047a 0xf2c0ee81290f72) (w 0x183c4f48a110c92 0x198c41b806f01da 0x85440387d10e76 0xc406381b90632)) (q (w 0x116425e84b513b6 0x23920eec4bb00d2 0x1cec07681ff8752 0x1a406388070fa2) (w 0x1f841168192840f 0x1f2c459847903d2 0xeec60283b9148a 0xc40ee83b5040e)))) (q (q (q (w 0x12f44ed806908b2 0x12ec25a81b90632 0x1d3425e81b28063 0x186445981a3035e) (w 0x1a422c86990ca6 0x12ec25a84bd13b6 0x1c6c58487148327 0x6e418c81930062)) (q (w 0x12d425e89db0976 0x271c0ff80688063 0x1b8c37080ed018e 0x1bc416086df0dd6) (w 0x12f44ed80310dee 0xc625d8069096a 0x21a076c54f0e3d 0x7aa043cb1312b6))) (q (q (w 0x64e15c89fd039e 0x154c0d1c0870045 0x6241c241af873e 0x2074051811a8313) (w 0x273c23f84c3097e 0x28e414839f0312 0x28c3af80fb1481 0x1f5c0c489cf08fe)) (q (w 0x130c414839f035e 0x92426388b88147 0x1ca08dc33d086a 0x1b2450c806701d6) (w 0x3140a6888080e7 0xa6c28241af8542 0x6dc29b41b38526 0x73e30b896a8373))))) (q (q (q (q (w 0x196a0eec00d0bc9 0x3419841e9801a 0x7fe00688f483d7 0x176a103c00d0cc1) (w 0x34066420b801a 0x3f600680fc819b 0xfe2061c00d0185 0x340014221801a)) (q (w 0x27e006809e8007 0x98a0f9c00d03e5 0x4a4509400d801a 0x92615883828487) (w 0xa7a014c4b90051 0x54c0a842558252 0x2860ce80a082a3 0x65209bc14f026d))) (q (q (w 0x52c0e741538042 0x6560dd84188297 0x35606a83a11431 0x89c3f881370e49) (w 0x12f43b284bb1046 0x236c25a88391026 0xa9400641cf9026 0x8fc10581fe84b3)) (q (w 0x249a0ffc2850afa 0xd5c1de82b30162 0x98e0db8546847f 0x1fc2141c2b90f1d) (w 0x29e2149c12913a6 0xa5e3ee8457065e 0x79c16a8201001d 0x1f7412982970046)))) (q (q (q (w 0x8240ab89ce801f 0x4ca0f0c1e1079e 0xc7c324860f1782 0x4a43f883ef0536) (w 0xc5407581570046 0x65c17d81fd0412 0xb740948253033a 0x73c014803c82af)) (q (w 0xf340d8878f05ee 0x9d414141978252 0x65c53c41b1801e 0x8c09781570362) (w 0x15c14a4157858a 0x1e3a02bc25308d6 0x3c15982b9079e 0x55e162815700ae))) (q (q (w 0x135c075885f0261 0x15c05e81e705ba 0x4a43f88253052a 0x7843c7405782ae) (w 0x3e00782b30572 0x3a02bc2c500ae 0x195c467400f858a 0x1d9400783e108d6)) (q (w 0x20e2007c25300ae 0x1fc439284b902ce 0x3c14987650252 0x5d410080ba801f) (w 0x874042405780c2 0x12e425a8ad300ae 0xa45b4829904da 0x1c01280270832))))))))) (q (q (q (q (q (q (q (q (w 0x74418e40578252 0xa6420c826d00ae 0x1c013802516d2 0x2a22012c4b7096a) (w 0x8a439287011372 0x2c2a983d10046 0x23c409876510aa 0x12dc03484b9096a)) (q (w 0x75c05682e8804f 0x8c02a8229042e 0x76a02ac1bb0252 0x8342a98921013a) (w 0x23c09480fb00aa 0x15601284b9096a 0x25442780ad1115 0x154c2bd80230452))) (q (q (w 0x1d4c3b1887f05ca 0x4a401380550e9e 0x9e25b80690972 0x4440ea814b0e1d) (w 0x65411480bd0dd6 0x1c2a9800b0046 0x1f1c25b8069096a 0x9c3a687cb0252)) (q (w 0x12d401f40278972 0x65405e88b080ab 0x33c37a800b00de 0xb9402a80230452) (w 0x1f3c3f28757100a 0x1c0948027105e 0x9e25c84b5011e 0xba44e740558906)))) (q (q (q (w 0x8a40eb80ad1256 0x15401181b5042e 0x12e40948b3101f6 0x9c012808f096a) (w 0x2cf401384b9122e 0x92c1864027804e 0x25dc0d5839b0532 0x6540054055836a)) (q (w 0x12d400380550c46 0xb43da4055804a 0xb601380550056 0x1fc06c842b122d) (w 0x8ec138804b061e 0x12c42048681099e 0x4a430585390566 0x12d4569808f000e))) (q (q (w 0x552003c0270972 0x75c003800909b2 0x9425a821712ee 0xb4311802b017a) (w 0x2bc3f0400780aa 0x165401740098252 0x1d4c38a80831022 0x12e404786430aa6)) (q (w 0x10c0048007009e 0x2625a803f096e 0x70c0ec81e7055d 0x76419d8298804b) (w 0x6ec00380090046 0x1c5404188108013 0x22944098803100a 0x9e10681291242))))) (q (q (q (q (w 0xb32015c0090905 0x6d4589888d073e 0x1c004802b0046 0x2b2002c005096a) (w 0x5c04f40078452 0x19ec0748091082e 0x290c31c86030bd6 0x4c07e4009818a)) (q (w 0x5e02080e90122 0xd74009847d0441 0x3a407384c9099a 0x10431c86030d2a) (w 0x53c4fc828513c6 0x3e4006402b818a 0x227c26484cd0026 0x17ac34a80e90262))) (q (q (w 0x4e062814f0c06 0x3e423e856113a9 0x18ac10581eb048a 0xfec05b85f90bf6) (w 0x39c1b180150126 0xb6132814f01d2 0x11f41ad81ff0185 0x132426680f90036)) (q (w 0x183c34c8131113e 0x99401685ff0c0a 0x18e44a685af050e 0x31401580130d96) (w 0x2042009c441029e 0xcbc227401b92ca 0x130c1138830805b 0x8dc490402f8452)))) (q (q (q (w 0x1bc40178167007f 0x59401780230aa6 0x1064988714805f 0x12e23c85d90739) (w 0x6dc58e8547109d 0xc8c48b85530046 0x12fc3a981290e9e 0x1d3c596832280ab)) (q (w 0x1d2c2a98023044e 0x1d4c34c865300aa 0x5843714055897e 0x1d4c02a84cb0776) (w 0x15625b84bf0eb2 0x12a02bc26f0ea5 0x12a030c201040a 0x12ec02a839d0a82))) (q (q (w 0x2b9a025c4bf096e 0x184025830b141a 0x1541ce84810e4e 0x1d643a984bb0eae) (w 0x4e2025c4b7097e 0x15618589ed095e 0x152030c0c513c5 0x12ec3bd873501a6)) (q (w 0x153c526405588f2 0x2c9c03fc77b139e 0x5e416182948107 0x1a6432983230542) (w 0x10b421184c90e2a 0x2142a285bc810b 0x88c25d821d134a 0x1c52042c2270fc2)))))) (q (q (q (q (q (w 0xacc19187b317f6 0x26943f080850536 0x12ec10e8223044e 0x10b41c540918096) (w 0x1a3c2ae84c90a56 0x4c40c8860f076a 0x18745c287b3018a 0x8c2418515134a)) (q (w 0x7d421084ea8127 0x15bc536409f83a2 0x81427f859505b2 0x27c04981fb0402) (w 0x8c2418715051e 0x12c25d81210122 0x24e0fd8b008123 0x1f8409580531025))) (q (q (w 0xb741798bb505fe 0x108428640538e6a 0x72c0e9812b09d6 0x2f3c311409f83a2) (w 0x14c16b810b010a 0x12ec04f89a51282 0x37455040538126 0x3bc04989a500a6)) (q (w 0x12c25d809101d6 0xe4c2864053813e 0x2fc042c4210336 0x12ec08a85530046) (w 0x204a048c515097e 0xcfc10986d513da 0x2fc4d287e10896 0x27c25d821d044e)))) (q (q (q (w 0x2cc1c840af8a2a 0x150c34c8a4f0c32 0x10b4222819b0992 0x1f8205bc4bb097e) (w 0x9e40ed89a5045a 0x2dc2758a3304c2 0x4843e580af0046 0x27c02584bb0122)) (q (w 0x124174409180a6 0x273c11381210fc2 0x2cf40c4802301f6 0x14c048839f0906) (w 0x12dc25f84bb007a 0x145404240498096 0x8c4148053817e 0x12ec40285530a9e))) (q (q (w 0x1cd44ac89a4810b 0x12ec2a9877b00aa 0x20c4d2405588f2 0x154011821d00a6) (w 0x21402484790902 0x8a024c4bb013e 0x201c424855300a6 0x182024c4b70092)) (q (w 0x17433a4053854a 0x79c55080eb00b6 0x1acc02d40558fce 0x1bc02a87d101f6) (w 0x8a44d287e70dee 0x8c10e8223044e 0x201c41288490aa6 0x12c25b84bb106e))))) (q (q (q (q (w 0x167c09840558092 0x12402584bb017a 0x97c561406180aa 0xc4c5f686988107) (w 0x2cbc041806101ca 0x9540db860b0a72 0x12402584b70976 0x1332030c2c500aa)) (q (w 0x1a5444c808b006e 0x19442f881130bea 0xc8c06686490c9e 0xa8c188823d0c6e) (w 0x1bd43db83bb00de 0x3dc3be882d0fca 0xde16280fb022a 0x8f444c8963059d))) (q (q (w 0x4cc03382b704ba 0x19e30781130c7a 0x2c9c042c2a30f89 0x9dc3d48479093a) (w 0x19241e983231776 0xdd4090406780ce 0xdc03387e10fca 0xf4c1728644806f)) (q (w 0x24ac0c4807f139e 0xdc030839f109a 0x12dc25f84bb007a 0xde02a80490096) (w 0x1860db828d0105 0x89c11480371349 0xde25d821d0446 0x2b6416f82dd1145)))) (q (q (q (w 0x150402d8735041e 0x120c0ed82ad153e 0x19e1628553022a 0x1ecc029c23d00a5) (w 0x204408a806704aa 0x120c38a8bc3104e 0x104401b80230aa6 0x12dc25f84bb007a)) (q (w 0xb1402a80490096 0x11fc59387dc806f 0x1594191406788f2 0x2f434c80830ca6) (w 0x19c1dd81510996 0x8a44d287c70dd6 0x8c10e8223044e 0x1f3c3e58b3d0aa6))) (q (q (w 0x88c2aa89a480cf 0x3ac04985530046 0x15401b80670242 0x22e25d804b0092) (w 0x2bcc16e803b0359 0x1c545e18039055a 0x12dc25f84bb007a 0x1f84024881100aa)) (q (w 0x4a01dc08b0252 0x2f0c00d80c50292 0x204401d87b30e2a 0x12c04588090eea) (w 0x4e01b80550092 0x1bd455080eb0f51 0x88c11481e70efe 0x20142a98023043a))))))) (q (q (q (q (q (q (w 0x15401b80670026 0x4e25d804b0092 0x3ac02e86c500b5 0x1bd43f28aa100de) (w 0x8a411381e70efe 0x8c414821d0446 0x201441685530a9e 0x174042805a8037)) (q (w 0x14044e789b901d6 0x12742a28b271542 0x8c23f847903ce 0x8a411389a50aa6) (w 0x4c25f821d0446 0x15401b80670036 0x8c25d804b0092 0xbfc068403b8aa6))) (q (q (w 0x120401d877b0e6a 0x19c00984790036 0x12ec0248055006e 0x24743ed40138096) (w 0x1f1a00dc0eb01f6 0x236a01bc7e501f6 0x2e9402f8807044a 0xee00984b7097e)) (q (w 0x2e9401d814f0081 0x12625b8013097e 0xec024802f0e09 0xbe2009c4bf0026) (w 0x1d8a01dc27904da 0x7441924049947a 0xbc5d5404b842e 0x16e34a821480ab)))) (q (q (q (w 0xeac487405d876a 0x19e0c582150752 0x7240f984f90351 0x134c2d7835d002a) (w 0x1a3c36180e905c6 0x19f447386050c76 0xa9406584e91382 0x22e3478ade810b)) (q (w 0x2a8411a89ef0255 0x24624281e714ce 0x93c01c8af10205 0xe64088715100e) (w 0x24e2a083c5068d 0x5ac172816d0f95 0xe416e80931026 0x12d4009829d100e))) (q (q (w 0xe638a8811055a 0xcbc0dd83e30635 0x142407f815d025a 0x1bc411789570072) (w 0x120c40882ad0d56 0x83438a814f025e 0xe625a88070002 0x1b544b984791555)) (q (w 0x29c3e581430166 0x28943b38b230b32 0x16ec0dd854b06fa 0xcc2a3861d09d6) (w 0x8bc24180130002 0x2a52000c4b5100e 0x1f2c39a8009020a 0x1dd415088810c1a))))) (q (q (q (q (w 0x12d4403814f08b2 0x24e0098803018e 0x18c00087b3007e 0x204c24180890426) (w 0x201c0a7829d025e 0x4c1068715096a 0x255a000c22f12ae 0x22c01a403f845e)) (q (w 0x1bc409a890f0c1e 0xe43d9803f15b2 0x10dc097881309ea 0x12d4403814f1022) (w 0xd60098803018e 0x22bc12182ad0fc1 0x2014260800b02de 0x31c0978813006a))) (q (q (w 0x1c5440880131006 0x4ac11180970046 0x12e43a9808f0eee 0xd6027855d040a) (w 0x1f8438a80c70849 0x12e43a98813044e 0x4c40184b5100a 0x248201cc08f1022)) (q (w 0x22bc3d982ad0252 0xe438a80c7028e 0x1d4c04788131022 0x12d440283d10972) (w 0x16e201cc0131006 0xe40bb834304f2 0xe8a01ac0350556 0x2a0201cc5b90b32)))) (q (q (q (w 0x229c3d987cb0bd2 0x14ac0d2812905aa 0x18c08f8ad90472 0x4c01184830002) (w 0xe4109819d0332 0xfe25e836d0aba 0xc403284790f09 0x12ac3f0817d0f96)) (q (w 0x31c01f8229044e 0x5a44028b8d097a 0x201c4098715005e 0x67401a80131006) (w 0x14f401c842d0426 0x16f2031c36d0aba 0x1a4032c2b31646 0x261a045c013003e))) (q (q (w 0x25042de409783be 0x27e23b827b08e6 0xaa41b581590929 0x7a415385e70d16) (w 0x183c1c38649040e 0x31c084886117be 0x154c2a781ec814f 0x4c18c842d053a)) (q (w 0x20b400d8076815f 0x4c034843d1362 0x4241d680988037 0x20b440888e107a2) (w 0x6c21e80c70c26 0x1a404a87cd096a 0x6e05784b90026 0x2f42a58abb0365)))))) (q (q (q (q (q (w 0x8c38f8267036e 0x3ec2a9854f05ca 0x1c6439287150e22 0x23c09480050036) (w 0x1a404a87cd096a 0x6e05784b90026 0x3ec08483ad01a9 0x1de416881107a2)) (q (w 0x1c944488b89062d 0xbf403b843d0e32 0x1a404a801b16be 0x12e404784b50f9a) (w 0x7da00dc013015e 0x8c030c06103ce 0x200c49680778aa6 0x213204cc2470026))) (q (q (w 0x1de123881100ee 0x153c01180610e3d 0x1dc21e87150aa6 0x2bc00282470132) (w 0x144101810080c3 0x1d0c011808702e6 0x21341e882eb0aa6 0x10f441688551022)) (q (w 0x1142028c013003e 0x8c043807309ba 0x1c541e8857b0aa6 0x14439187190e4a) (w 0x1845af801f012a 0x12d425c808f0036 0x269200dc013015e 0x200c0e185531352)))) (q (q (q (w 0x2042028c4b50026 0x49438a4077824a 0x2bc0288077087a 0x22c028401b8036) (w 0x1de00d80af085a 0x2cf4045c2e50a25 0x115448481b70fd6 0x256094808f0a9e)) (q (w 0x204c3e5808b0fc1 0x22e094808f012a 0x22c40284eb1801 0x12d401c82b30962) (w 0x16544d2408b811e 0x25607d8b3d0db2 0x31c04a80f11361 0x7bc4d2409587a2))) (q (q (w 0x1f2c3f080a70db2 0xf4404a88090eea 0x25625a804f0986 0x153c4d285951051) (w 0x22c04a88050db2 0x22e094804f096a 0x15c01c89fd05dd 0x25625c808f124a)) (q (w 0x2b12032c42d00c9 0xd428a80a7873e 0x64c03289a504de 0x12d421680950116) (w 0x10cc21d801b015e 0x145459e406580ee 0x24144bc408b81f6 0x26c406a8611075a))))) (q (q (q (q (w 0x17144da83d10116 0x13f40f8408b8a9e 0x8f4241880d01aa 0x1f2c3d9851507a2) (w 0x12e40458115100a 0x2814011408b896a 0xd401c80958aa6 0x22e04784b50116)) (q (w 0x245c01c86d9074d 0x1e6202bc92500ae 0x120a059c1e70a8a 0xe405980230a2a) (w 0x15c0458095016f 0x1dc03284b50972 0x10b4057808f0036 0x145405389a4812b))) (q (q (w 0x2dc04a80350db2 0x15c03b80650116 0x12d404784b90036 0x1c7a032c42d015e) (w 0x154c2a78023017e 0x10b400d80650e2a 0x1240b088108037 0x61c4954049887a)) (q (w 0x103c15d817a80cb 0x15c0a68065057a 0x12e404784b50092 0x50426d8013008a) (w 0x2bc216804f0036 0x157c09480068093 0x1e38284790612 0x2a841a8807b0159)))) (q (q (q (w 0x18404381e7044e 0xbbc39180070f9a 0x1c7c10e81870446 0x1c542a9854f0046) (w 0x11426d80490e32 0x10b4009801b0282 0x12e4047804f096a 0x2c4264007815e)) (q (w 0x126005892c8037 0x26ac18889d90229 0x2cf400882e50452 0xd5c05980291256) (w 0x8c10e831d09e6 0x55404089cf0906 0x13c216843d0036 0x12425c887f011e))) (q (q (w 0x1c7a00dc013096a 0x1c54024c54f0016 0x1c05784b50036 0x8c0758172800f) (w 0x24b200dc8bd1362 0x130202bc0130042 0x15e02b80618026 0x79c19d81f715e9)) (q (w 0x154c01181b7004a 0x15c22c8827125a 0x2132012c01300d2 0x8ec0fc40578042) (w 0x36c3a188b7150a 0x2abc08e80eb08f2 0x18644d886b50cf2 0x1d8c33e8677018e)))))))) (q (q (q (q (q (q (w 0x20dc416805706ee 0x1c01281290026 0x1fc5f289ce80cb 0x2cf4495818900ef) (w 0x4a40308021073e 0xb0c32b407b80ca 0x1d14011895d1626 0x184010839f0906)) (q (w 0x185c20a407b80f6 0x1f9c1e880c7055a 0x1ec41281a10eb2 0x1c012812900ca) (w 0x204409b876280cb 0x1504436407b8fde 0x2d45594081855a 0x21dc34c85790ca6))) (q (q (w 0xab404083b5042a 0x4a425e807b0103 0x22e03e81ce810f 0x12f403d82ad010e) (w 0x1c01280650252 0x256094821e810f 0x105c2d785111295 0x6dc432867d0d9a)) (q (w 0x31c15685530046 0x1d6441b88071092 0x19425e8095010e 0xaa012c007004a) (w 0x22dc036823b1496 0x286443080eb0fb6 0x19e430c874301b6 0x1d8c065867d119a)))) (q (q (q (w 0x1e2c3e1805706ee 0x7c003882d1086 0x270a015c013004a 0x156a02bcb770226) (w 0x28a01bc7e5006e 0x62415281ad0a9e 0x184010839f081a 0xae01280070056)) (q (w 0x1924026c3230099 0x51c07d821b0fa2 0x156c46e82fd054a 0x1d6441b87b907a2) (w 0x1c01588250342 0xae0098025003e 0x1f0c3b180671021 0x292c49887b280cb))) (q (q (w 0x12f40328087854a 0x4c012801f0056 0x15c3e540a3800e 0xbf400f81370f66) (w 0x19c3e540578026 0x24c43d740a78f5a 0x132205ac7b3015f 0x1a5400e8215001a)) (q (w 0x18e431b80f70c06 0x8f402988090eea 0x2d403385a116ee 0x19417e8057014e) (w 0x9400f802b097a 0x3605180070026 0x257c436805d0ca1 0xf2443a40538a82))))) (q (q (q (q (w 0xb7404940578682 0x1ecc02981cf130a 0xac25e8065026e 0x1c0098025003e) (w 0x8ec004405d8146 0x1b40b58117111e 0x2d403387750fc2 0x1c00682c500ba)) (q (w 0x11640098025003e 0x18e2004c0a30056 0x16845bb83a900b6 0x16e029808a801b) (w 0x8c02d82270e9d 0x243a587530aa6 0x7c00380650146 0x94009802b097a))) (q (q (w 0x8f41d886368013 0x262c026405b8b42 0x184c307886b0c92 0x8c02d87d100e6) (w 0x1ee440382a50aa6 0xbf40048759106e 0x9400f802b097a 0x181a004c013000e)) (q (w 0x965d2805f00aa 0x26004802f0342 0x117a015c3f51415 0x8c026ca1d0372) (w 0x21344088553065e 0xf202dc013007a 0xab402c405d8012 0x17e003808080b3)))) (q (q (q (w 0x13619780130099 0x1f2c409877b17c9 0x1de03b8b3c8103 0x2042a98023009a) (w 0x22e009806900be 0x24b4051c04d0045 0x1a5a021c0130086 0xebc0e68023036a)) (q (w 0x195c1978a5d0906 0x17c007860d04a6 0xab404583b70086 0x4c02d805d012a) (w 0xb2007c009000e 0x87403c81bf0496 0x46a016c32f13e2 0x94c13f832f11b2))) (q (q (w 0x10e00980690a6a 0x24b202dc07b1041 0x23f2021c0130086 0x19cc1ed83f107e6) (w 0x2a3420b801d03ba 0x4d447380f701ea 0x1f2c54889c31362 0x31c09b80590eea)) (q (w 0x21fc02d82ad0086 0x3c22c84bd012a 0x4a400480070026 0x21ac4bd83dc801f) (w 0x218447286130682 0x1e7a00ec0c701f6 0x205c00e8759009a 0x1f9c41b82ad0026)))))) (q (q (w 0x1f4442488250252 0x760078009000e 0x741db832f1091 0x7600780130012) (w 0x154c011815d0059 0x3c00e88071092 0x28c424400f8012 0x2540b384bd00aa)) (q (w 0x240078129174a 0x761978ab0801f 0x2154426832f0311 0x1c41687db0056) (w 0x10e00787790012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,623997043992378287454738047007),(1,143617366974359995321851920390),(2,15100993671),(3,89),(4,136354475171865),(5,127008694288498),(6,156546007458148055864755836975851614969878),(7,136354475728921),(8,123707273224246),(9,215),(11,214036185039945389884543622185169514101459907418177551),(12,186345023667912701628736031100312301641102809361170522),(13,5801383221425572967283468481585177),(14,571988144442542135725045243926),(15,14362787926),(16,15503450227),(17,1425454),(18,123155905781785),(19,389324903469998215299270967613916700729366),(20,123707944304754),(21,309514329630174497402702463008),(22,9298276032863077261426),(23,6509830169),(24,120409006768272),(25,9187518997881440100524),(26,127558449258574),(27,36225357568333127520697930367193309209),(28,9298280537014675087475),(29,115461137539186),(30,123159933337714),(31,23021427546557366220517181910064800313944945451030),(32,1581080),(33,5030592244736534013780069062017049),(34,14362001441),(36,1013429770576846872),(37,833264898855452814),(38,8523377647389638910066),(39,1843409),(40,15100969046),(41,42039289778446973532125724662303031321),(42,123148456697881),(43,492736709220684891147439702041),(44,463044887513605116125365133337),(48,15034171550),(49,343046002783698945016042667505798928556110),(50,5030488239636911673812072498724889),(51,240186967199484578607015387161),(52,14362820694),(53,1139547606466412574),(54,139102583791803),(56,6863017558368448749683),(57,86445095972907320600690719),(58,75263676015309286618341490),(59,623991301078077651921723203609),(62,309521584070531397115980283929),(63,1135033564565086301),(64,623987673119734440145594097689),(65,1040432131384664214),(66,164713282907300591005624658191025212489753),(67,1116992771266650137),(68,136904701288562),(70,136904701649071),(71,2072801),(72,124257364730010),(73,36391429787137328220418683153605189657),(75,9298280512273448853638),(76,842273747780026454),(77,136904701190258),(78,105563720106017),(79,9187464955785557483634),(80,990908477865197725),(82,119859653066785),(84,1884184),(85,9150449853405500702870),(86,105563720646689),(87,100060860252214),(88,116010826260627),(89,1121515067021893807),(90,12214337590),(92,105565397835840),(107,7708108006276379231926934898696224),(111,123149664657432),(118,15435685912),(121,136900539990063),(131,1121523315171057833),(134,124258908258418),(135,1035933478015328289),(137,3383607),(138,981886983951990811),(145,75264672184532411711291573),(147,710606902247952746125117874198),(148,1581239),(149,1884329),(150,1117019715275235442),(155,3579060206902305873945),(157,309519768837001461512527880214),(158,4949479931739378680936744920473622),(159,1022417178622287926),(161,14228750536),(162,69521499732999954753650719),(169,136904701239455),(173,123158187483160),(175,139104932814962),(176,1187919),(177,136903828775026),(183,623996741243946143484949684249),(184,12618009843415447429145),(188,14564114486),(191,2515308503280075556285756197109812),(192,1017933375103950962),(193,123157383340128),(194,281388759364315432095647388939581475090411104866869270),(196,16980394202),(197,106690950599804599530684447),(198,87418892574744),(199,5276061569845184159766),(207,14832836817),(208,123155973562464),(209,8338910208852036050990),(211,136904768757977),(215,37783174906860529969782809),(222,37783175050993312446734415),(224,76473745578097979885551797),(226,1121523315976618157),(227,16980320457),(231,16913227900),(237,76170370253843043344187423),(241,7896035226496384876690),(242,9298280512273448853676),(265,136904768463029),(268,105565397712942),(277,1139534963022348460),(280,284753715345052498618726211606),(287,9187460451086150049906),(288,963868737152409734),(292,124257364779122),(293,100617462112370),(294,102816485367922),(296,842273747243294867),(298,127008626892864),(299,69823509700930570197983346),(300,209531928449054416897175884165599798392596960473333766),(301,1040455221061714088),(305,1121523313090666671),(308,114859759342597481028821024),(317,136905640812658),(320,15168397517),(324,9187460452737296728210),(325,75264155684704996470218931),(361,139104932692046),(369,11437526309087280939033),(374,43524207490966914238504982),(380,134154512908402),(382,117659959279639),(385,828762948831117480),(386,8375659580162179407987),(387,810742502202269810),(398,8043744285425212391538),(407,15504007282),(418,127008157302898),(419,139103791808700),(425,1040449172807925874),(427,1121515066753458290),(431,9187523502581048852648),(432,123159598211216),(439,136903225057464),(440,1121530462198112440),(443,846825948315760488366927143000),(444,120410684416114),(458,1116998271308333089),(459,136904365744242),(463,15436898419),(466,708177872841491411418101768224),(467,1121523312889266344),(478,1121511768218574962),(480,139104060121269),(512,1139547610493149365),(518,15436529718),(536,139104597278925),(548,10551893412126692392977),(557,9298276030114096889970),(567,9298280536463375671411),(571,1121511768487010418),(577,1884207),(585,1121520564311597170),(598,1135031908989550671),(627,206716307021912),(628,12618117929805699014681),(629,136904701575352),(635,4464575984432851640345),(637,103367622080973234130591759),(659,9298280537012527595635),(660,1121520566325100658),(664,124258371403944),(669,111834013960417611940257874),(674,134702725243055),(675,1121523313090666662),(677,117658348609675),(687,12214255649),(691,981904030141407387),(714,136904701509805),(750,13651153631026661179442),(753,12617969311018599497743),(756,3449143),(768,3449113),(770,3547417),(773,103916131229862),(780,3547423),(781,226503757856800),(782,1121523862846480534),(790,136904835449001),(793,309521584070549424160954171448),(797,3547447),(809,3547457),(814,6863017558368784269427),(842,3514721),(846,29319845736440270149992480),(849,26296350451642499535708185),(853,2398328957001978265617),(858,3416435),(871,9187577550176570228920),(900,98967590600728),(917,8265118743802790084752),(931,1139547609687875765),(947,123159866687693),(953,3579060207452397232153),(955,98967590600782),(956,136351656190009),(978,194068164837408),(1060,15436873824),(1062,16644882552),(1063,1116979573369020446),(1072,10551947470165694996502),(1077,3449209),(1082,12618009843414642122777),(1087,10604134430),(1090,4464634531777360625696),(1111,309521584070549423609117614102),(1121,3383643),(1123,1040455772025577647),(1133,1425487),(1136,3449175),(1139,3383639),(1145,3416445),(1159,26599578080260235488075790),(1160,1121515068766740661),(1163,15436333086),(1168,12886327360),(1170,136904835317790),(1173,15436611648),(1174,15436791894),(1176,1581135),(1181,3383667),(1183,75264635291046463315353781),(1184,102816753819802),(1205,12618090910408166268950),(1210,12618090910408166268998),(1220,13872496542762007986201),(1221,113643639274792352479641625),(1225,8486326530506415587462),(1234,119858848432296),(1238,1581102),(1239,12080783407),(1240,10551929440923711389721),(1248,29319698144468883111936022),(1249,1855549571292463129),(1255,16913318012),(1262,1544765462205054998),(1269,26599578080272879938953242),(1270,1139547609687883957),(1282,14631207087),(1285,12987070831177367224352),(1317,136352328237113),(1331,102816284008602),(1337,75264635322574957228515506),(1351,12765664863547799822362),(1352,1292599617871151129),(1377,1040432681274695830),(1378,126459005214798),(1405,102816753819818),(1417,1017933375103950986),(1418,124258371461295),(1422,98967791845406),(1425,134702725259445),(1428,4464634531228745654297),(1431,16980541628),(1432,15436824666),(1438,15436562490),(1448,309521584070549423607439925273),(1463,1040432681274720431),(1466,37222846517228019213326998165016182928),(1467,11437499272096421175318),(1469,1121521114201645228),(1478,6040436766),(1490,123158188507169),(1491,11806208974138932191257),(1511,136905574113464),(1530,571996609764109550677863374870),(1541,1884353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049018 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x154c5fa83410109 0x1f2c065832f00b7 0x7c3d687d3167a 0x4fc0c4405d8026) (w 0x4c00f80530f66 0x32c02d4053800e 0x20403b84ad108e 0x17401580530f8a)) (q (w 0xae009801f000e 0x20a4197805717e9 0x20143db854f0196 0x7c00480070056) (w 0x10c00787790026 0x1fbc49888108057 0x132400a82588087 0x18ec34780e9050e))) (q (q (w 0x19f447380f70c0a 0x5643a89eb0ee6 0x5fa02bc00f010d 0x139c4c4826b06ba) (w 0x39c07484c91416 0x239c302868f0d86 0x32c43a89c10cfa 0x120c4d6892a80b7)) (q (w 0x16c1a0801d00bb 0x4c00f80cb00b7 0x201449887e480bf 0x10c02b80b500be) (w 0xac0078009000e 0x1a5450581848057 0x1934328886b0c02 0xcbc0c080228087)))) (q (q (q (w 0x204442680578aa6 0x1de197818080bf 0x154c2a780230f7e 0x10c19140798f66) (w 0x17c3bc800700a6 0x2401580790196 0x10e009800f003e 0x153c01180771051)) (q (w 0x2402188050aa6 0x277443a40438056 0x92422d83410476 0xa94065832f003a) (w 0x10c00780b480a7 0x32c152805a80ef 0x24003805f00ee 0xac009800f003e))) (q (q (w 0x14c598405b8086 0x20b400f8009000e 0x4c036800f0f6e 0xac021805b0fca) (w 0x95c0d283528057 0x154c31d802305c6 0xd0427488070cfa 0x7c0658849003a)) (q (w 0x10e3dc82a50026 0x14e4248057100d 0x1c01588370086 0x2ba015c00f0012) (w 0x4c00f87b3026e 0x2032021c4bd10fe 0xa941a0801d09ee 0x5c08c84c880af))))) (q (q (q (q (w 0x1864302868f01ce 0x243c00a867d11ce 0x15c152887513d6 0x10c03388090eea) (w 0x24003887f00ca 0x12f417e8459003e 0x5600780130056 0x243c03782290ded)) (q (w 0x154c00e80230682 0x201c3ac82a51092 0xbf400a88370f72 0x24003802b097a) (w 0x56009800f003e 0x15e45944017805e 0x4b41a983cb027a 0x8c00e818304ae))) (q (q (w 0x1c02a80531092 0x4c00f80cb0012 0x157c00b8837054a 0x92004c00f002a) (w 0x2600a8009097a 0x14034809900a1 0x1f6a007c013003e 0x31c30c88610036)) (q (w 0xddc3b188110cfa 0xdc3a74015905a 0x292c05c87e0802f 0x1f145a8872c8037) (w 0x7600887b70e96 0x20ba00dc2ad0035 0x19f4366896b1316 0xb9445787ce803f)))) (q (q (q (w 0x5e00b831f074a 0x4c2a980270ea5 0x9625c808f096a 0x5c01283230431) (w 0x6c00f86530c32 0x12e40078015011e 0x4c0038009096a 0x213c03e40258252)) (q (w 0x9406387650e9e 0x4c00a801d0252 0x3c25c808f096a 0x45200ec0070012) (w 0x26c409a88e70bc6 0x21fc54889c300b2 0x1c20681291256 0x9625a800b0972))) (q (q (w 0x213401280c710fd 0x12e425a801d0016 0x1d3a00ec009001e 0x32c00b832300e6) (w 0x194c30c8227054a 0x5401182a5003e 0x23c25a801302de 0x3c00e80cb0972)) (q (w 0x45200ac0070012 0x4d4473807309f6 0x2a444e180231362 0x32c25c887f0906) (w 0x213402e84b50016 0x3c00e80150016 0x26b2007c009096a 0xe5409487c302de)))))) (q (q (q (q (q (w 0x2425c808f096a 0x1d9200ac013008a 0x22ba00bc7f1029a 0x14ec463401b8036) (w 0x1b0c1a080231276 0x18cc3af801d8aa6 0x2f407180c71316 0xf442a780170036)) (q (w 0x1c09480a5013a 0x4c02284b9011e 0x7e00a8009096a 0x12d4052801b002d) (w 0xbf400a8045011e 0x2425c8013003e 0x157c0b78023044e 0x2404784b5003e))) (q (q (w 0x27200ac013008a 0x2c60584b9021e 0x2425a800f002a 0xa6c5b787788013) (w 0x1b0c2ee85ad0476 0x19dc47380230d6a 0xf444b5857b0aa6 0x1c8c2a7871f0016)) (q (w 0x2b0c46d400f8e32 0x18cc00e85ac802b 0x15ec38f80150536 0x1c8c00383d10a9e) (w 0x2439280130e2e 0x3c05e82fd0092 0x18404787250e2a 0x4c38b80070e32)))) (q (q (q (w 0x1b7a007c0090e22 0x49c01184490452 0x4c38b80070aa6 0x5e00480df0e36) (w 0x62c09a83ab0999 0x5c382401b824e 0x1c4400784b50e2a 0x540a240178012)) (q (w 0x37c17e80bd0e0a 0x2438a8013096a 0x741e080aa803b 0x24388800f0a82) (w 0x4c00b82fd017a 0x51414d8014803b 0x1c2bd88850026 0x5600480df0e46))) (q (q (w 0x4c0a2802d11b5 0xbf400e81cf002a 0x1c5406f8017017a 0x4c382800f096a) (w 0x1c52007c0090e22 0xcbc0764015831a 0x5438a84bd0312 0x1c7a00bc009001e)) (q (w 0x154c2a78023009a 0x3c00a84bd0e2a 0x1e94505401d8012 0x7452580170e4a) (w 0x12f438d80df0e32 0x1c388800f0972 0x2438a89310012 0x11a44a086ce8013))))) (q (q (q (q (w 0x2400987470b2e 0x2c4144400f896a 0xd5c1de82b30ece 0x2dba00bc0090026) (w 0x92c539401d8482 0xcc181827b0926 0xa2c0a1401f8026 0xd840cf80a0804b)) (q (w 0x1654275803102fa 0x9e25a8009045e 0x1caa008c0110051 0x165411784eb06de) (w 0x8fa014c0090026 0x25041b8402b8026 0x11dc1fe847308a6 0x24009827b013e))) (q (q (w 0x74041402d896a 0xc60978060803b 0x1c4316822b0a4d 0xde0cc82b9060a) (w 0x10e01181db1241 0x7459e82311661 0x144d282b30086 0x1c01b8031011e)) (q (w 0x1a4063812f0012 0x71c1a3401d8026 0x10c0ce8a04808b 0x74021c031011e) (w 0x10e021831c803b 0x4c00e81630056 0xa84191401d8012 0x19f43d687c70ca6)))) (q (q (q (w 0xae063896b0462 0xa845bb81130c35 0xac3f287b70f9e 0xa84142402b818e) (w 0xbe42de823b02f2 0x238420a83cb0076 0x2413d80070bd2 0xb94326831e8077)) (q (w 0x273c59e803b0542 0x23c008800b1256 0x7401580c70062 0x10c003801300d2) (w 0x1a400e802b02c6 0x4600480070026 0x76009825101c1 0xcc12d8b23179d))) (q (q (w 0xae0048013020e 0xacc589854b0529 0x4ac24189a50046 0x4c0f2802b073e) (w 0x264a015c08f0012 0x7404b821d0b2a 0x13c04780050056 0x4409780090062)) (q (w 0x2f3c09184ea800b 0x151457d8bce803b 0x44502802b83ce 0x145401a40438012) (w 0x2402180230aa6 0x120c0d140358062 0x440028035073e 0x299c2b380b2800b))))))) (q (q (q (q (q (q (w 0xd6009824d08ee 0x8c01a821d0639 0x58c018800b0906 0x240098011000a) (w 0x461318008800b 0x1f42018c0930fc1 0xc403387e70276 0xd7c0228179039e)) (q (w 0x2400385150426 0x1a40638005096a 0x44018c1990026 0xa6c0c7804a8087) (w 0x11612a81b70cba 0x88c1d382bf004d 0x4bc0048043008a 0x1a40638005096a))) (q (q (w 0xa4401f40278026 0xcc200861d003a 0x12d40ce80310a8e 0x154c0098069018e) (w 0x1401380230a2a 0xa6c17640318012 0x1bc2019c029045e 0x1ecc15086ab135e)) (q (w 0xfe01983a7020e 0x8c49085530062 0x4c03480c7004e 0x9e00284b50012) (w 0x154c28a80010471 0x674007802b0046 0xe9a000c0090332 0x40048223043a)))) (q (q (q (w 0xfa007c005004e 0x24842a98803018e 0x9c000800f0046 0x1425a80090026) (w 0x100c1148b748003 0x3e0048911080e 0x1cd400782110c15 0x2b1409781d70d46)) (q (w 0x73c17284830046 0x4dc1cf828105a6 0x4c49684b51092 0x2400280011256) (w 0x3c2ab8532801f 0xe7c140851f0286 0x3e00480050002 0x9f42cc806308a5))) (q (q (w 0xe42dd857904e6 0xa0416982b3001e 0x212409b8009073e 0x24ac009892d096a) (w 0xdc3bb80050002 0x2b1459e81af0f66 0xe7c14082d3039e 0x12d442481370012)) (q (w 0x44958013125a 0x11d458a400f800a 0x120c011800f0122 0x60028001073e) (w 0x4007c0890011 0x4340128018804f 0xdec23883450a52 0x169404d832f0a62))))) (q (q (q (q (w 0x2400cc4b508b2 0xcc3bb4025825e 0x8c490855301e6 0x1a40638027004a) (w 0x1425a80090026 0xcbc0e240278002 0x154c07987770063 0x9c01680250046)) (q (w 0x400280090026 0x2dec1bc81e2804b 0x2400983bd0496 0x19345d34027833a) (w 0xe5c01387b30076 0x9e063812f0012 0x8c10e812b0eed 0xb9401380338906))) (q (q (w 0x212409b815f039e 0x24009892d096a 0x1f2c0168032804f 0x21244958137004e) (w 0x12d40008025125a 0x32000c013000a 0x1d343a582fd0542 0x69c01582630eb2)) (q (w 0x154c03580390046 0x24003819d124a 0x843a980130eaa 0x154c58e8022800b) (w 0x1d3c0108753000a 0x20a2002c0010042 0xc82006c54f037a 0x11c2b48003058e)))) (q (q (q (w 0x5c406080c909fa 0x25ac4ba869d151e 0x1dd45c6880d07a2 0x24ec4798269001a) (w 0x1a4432988e71186 0x273c26486990d1e 0x12f40d0818900fe 0x245c496892b0972)) (q (w 0x141cf8001000e 0x4c0e240038026 0x12f41978163003e 0x3a002c00910fe) (w 0xafc014400d8006 0x58c002800d134a 0x2443f84b9097a 0x1d2002c0030002))) (q (q (w 0x27b413d80130862 0x3449f8b2e801b 0x36004827b0026 0xec06b80cb02f1) (w 0x1a44349865311e6 0x273c03f84c90d32 0x5c01a8b3d001a 0x21240b1821d060e)) (q (w 0x120c25c84bd0046 0x1448b892d1256 0x400480070026 0x15401140018006) (w 0x40048ba502a6 0x2b40b0809c8007 0xe00080030972 0x12e448b814d1255)))))) (q (q (q (q (w 0x4001802f1092 0x4c15d81c08003 0x4c01840038012 0xccc2a98062800b) (w 0x15e4139827d0046 0x14545e78227003a 0xc00482bb0026 0x8b41d340038002)) (q (w 0x400480030466 0x26c00283a68007 0xe00480030112 0xe0018c0b0001) (w 0xc28a81a709d5 0x8b412d40058012 0x2423780050576 0x302c0008003011e))) (q (q (w 0x2c60540058002 0x400184b5000a 0x2f430e82fc8003 0x1c32001c0090026) (w 0x154c00d80230022 0x2400385150006 0x1c1400987170e22 0xe0008715002a)) (q (w 0x8c111821d0e11 0xc00087150aa6 0x2a4000815b0e36 0x1601e80038002) (w 0x1e00480030111 0x140038031060d 0x2400181630026 0x3b2002c0010152)))) (q (q (w 0x1e0008715001e 0x242a980190045 0x140038715097a 0x1c5407680010006) (w 0xe00080410002 0x242a9808d0045 0xc38a854f0e3e 0x2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h88 h95 h97 h103 h117 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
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
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2049018 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4101,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u88 (R u82 Z1113 82) 88),(R u98 Z2151 98),Z3434⟩,⟨Z343,Z1344,Z2333,Z3735⟩,⟨Z650,Z1538,(R u55 Z2613 55),Z3917⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1900 u97 97) u103 103),Z2977,Z4000⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u88 Z1214 88),(R u111 Z2201 111),Z3496⟩,⟨(R u65 Z437 65),Z1400,Z2365,Z3794⟩,⟨Z713,(R (R (R Z1630 u24 24) u31 31) u64 64),(R u120 Z2691 120),(R Z3937 u76 76)⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3016,Z4026⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4148,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1256,Z2242,Z3593⟩,⟨Z516,(R Z1444 u76 76),(R u111 (R Z2430 u103 103) 111),Z3854⟩,⟨Z777,Z1746,(R u120 (R u117 Z2781 117) 120),Z3958⟩,⟨(R u18 Z973 18),(R u120 Z2053 120),(R Z3123 u128 128),Z4047⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨(R Z560 u76 76),Z1502,(R u117 Z2525 117),Z3896⟩,⟨Z793,(R u34 Z1814 34),Z2922,Z3978⟩,⟨(R u117 Z1058 117),Z2100,Z3323,(R Z4067 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4106 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1120 82),(R u98 Z2160 98),Z3452⟩,⟨(R Z377 u24 24),(R (R Z1367 u31 31) u59 59),Z2341,Z3742⟩,⟨Z658,Z1542,(R (R Z2641 u119 119) u123 123),(R Z3921 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z2992,Z4012⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 (R u88 Z1218 88) 120),(R u111 Z2214 111),Z3525⟩,⟨(R u65 Z446 65),Z1411,Z2370,Z3813⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),(R u117 Z2732 117),Z3942⟩,⟨Z940,(R u55 Z1964 55),(R (R Z3092 u59 59) u64 64),Z4032⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4152,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1264,Z2255,Z3614⟩,⟨Z521,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3861⟩,⟨Z781,Z1780,(R u117 Z2788 117),Z3963⟩,⟨(R u18 Z986 18),(R Z2059 u103 103),(R (R Z3200 u61 61) u64 64),Z4051⟩⟩,⟨⟨Z304,(R u18 Z1303 18),(R u111 Z2306 111),Z3670⟩,⟨Z590,Z1513,(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨Z797,(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),Z3982⟩,⟨(R u117 Z1065 117),(R Z2112 u97 97),Z3333,Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4112 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u88 Z1156 88),Z2170,Z3462⟩,⟨(R u1 Z411 1),Z1381,Z2349,Z3759⟩,⟨Z667,Z1548,Z2647,(R Z3925 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1924 34),Z2998,Z4017⟩⟩,⟨⟨⟨Z146,Z4134,Z146,Z146⟩,(R u88 Z1225 88),Z2226,Z3561⟩,⟨(R u65 Z452 65),Z1421,Z2376,Z3830⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3946⟩,⟨Z952,(R u55 Z1977 55),Z3111,Z4036⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1273,Z2270,Z3618⟩,⟨Z529,Z1478,(R u111 Z2463 111),Z3868⟩,⟨Z785,(R (R Z1795 u97 97) u103 103),(R u63 (R u55 Z2824 55) 63),Z3967⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2076,Z3223,Z4056⟩⟩,⟨⟨Z310,(R u82 Z1322 82),(R u111 Z2313 111),Z3703⟩,⟨Z625,Z1528,(R u98 (R u82 Z2586 82) 98),(R Z3906 u103 103)⟩,⟨Z813,(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z3988⟩,⟨(R u18 Z1081 18),(R u34 Z2122 34),Z3351,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 Z1210 88),(R (R Z2196 u47 47) u59 59),Z3467⟩,⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),Z2358,Z3764⟩,⟨Z678,Z1618,(R u120 Z2680 120),(R Z3930 u76 76)⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3007,(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z194,Z4140,Z194,Z194⟩,(R u88 Z1229 88),Z2230,Z3578⟩,⟨Z504,Z1429,(R u127 (R u111 Z2418 111) 127),Z3840⟩,⟨Z752,(R u98 Z1739 98),(R (R u117 Z2751 117) u125 125),Z3951⟩,⟨Z962,Z2016,(R (R Z3118 u123 123) u128 128),Z4041⟩⟩,⟨⟨(R u65 Z238 65),Z1282,Z2276,Z3633⟩,⟨Z554,(R (R Z1497 u95 95) u125 125),(R u111 Z2470 111),Z3876⟩,⟨Z789,(R u34 Z1810 34),(R u120 (R u88 Z2901 88) 120),Z3972⟩,⟨(R Z1046 u53 53),Z2088,(R (R Z3227 u125 125) u128 128),Z4062⟩⟩,⟨⟨Z329,(R u82 Z1329 82),Z2329,Z3719⟩,⟨Z633,Z1533,(R u55 Z2601 55),Z3911⟩,⟨Z823,(R Z1875 u53 53),Z2965,Z3995⟩,⟨(R u18 Z1095 18),(R u34 Z2135 34),Z3412,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4103 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 (R u82 Z1114 82) 88),(R u98 Z2154 98),Z3437⟩,⟨(R Z348 u103 103),(R (R Z1363 u31 31) u59 59),Z2335,Z3737⟩,⟨Z652,Z1539,Z2623,(R Z3918 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z2989,Z4005⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 (R u88 Z1215 88) 120),(R u111 Z2203 111),Z3498⟩,⟨(R u65 Z440 65),Z1401,Z2367,Z3795⟩,⟨Z718,(R (R (R Z1631 u24 24) u31 31) u64 64),(R u120 Z2692 120),(R Z3938 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z3017,Z4027⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4149,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1259,Z2250,Z3595⟩,⟨Z517,(R Z1446 u76 76),Z2435,Z3858⟩,⟨Z778,Z1751,(R u120 (R u117 Z2782 117) 120),Z3959⟩,⟨(R u18 Z974 18),(R u120 Z2054 120),Z3177,Z4048⟩⟩,⟨⟨Z288,(R u18 Z1296 18),(R (R Z2302 u47 47) u61 61),Z3642⟩,⟨Z571,Z1503,(R Z2538 u97 97),Z3897⟩,⟨Z794,(R u34 Z1815 34),(R (R Z2933 u59 59) u61 61),Z3979⟩,⟨(R u117 Z1059 117),Z2102,Z3325,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4107 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),(R u98 Z2161 98),Z3456⟩,⟨(R Z378 u24 24),Z1369,Z2343,Z3745⟩,⟨Z660,Z1545,(R (R Z2642 u119 119) u123 123),(R Z3922 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),Z2994,Z4013⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 Z1222 88),(R Z2220 u123 123),Z3553⟩,⟨(R u65 Z447 65),Z1412,Z2371,Z3816⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),(R u117 Z2733 117),Z3943⟩,⟨Z948,(R u55 Z1968 55),(R (R Z3093 u59 59) u64 64),Z4033⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4155,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1265,Z2257,Z3615⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3863⟩,⟨Z782,Z1782,(R u120 Z2793 120),Z3964⟩,⟨(R u88 (R u82 Z997 82) 88),Z2064,(R (R Z3201 u61 61) u64 64),(R Z4053 u103 103)⟩⟩,⟨⟨Z307,(R u18 Z1308 18),Z2307,Z3680⟩,⟨Z618,Z1514,(R u34 (R u18 Z2561 18) 34),Z3902⟩,⟨Z806,(R u98 Z1829 98),Z2946,Z3983⟩,⟨(R u117 Z1069 117),(R Z2116 u97 97),Z3337,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4113 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u88 Z1161 88),(R (R Z2191 u47 47) u59 59),Z3463⟩,⟨(R u1 Z414 1),(R (R Z1389 u95 95) u123 123),Z2354,Z3760⟩,⟨Z668,Z1551,(R Z2670 u56 56),(R Z3926 u76 76)⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z3001,Z4018⟩⟩,⟨⟨⟨Z158,Z4135,Z158,Z158⟩,(R u120 (R u88 Z1226 88) 120),Z2227,Z3572⟩,⟨Z460,Z1424,Z2377,Z3833⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1735 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3947⟩,⟨Z953,(R Z1980 u47 47),Z3112,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4166,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1274,(R Z2271 u76 76),Z3619⟩,⟨Z530,Z1490,(R u111 Z2465 111),Z3873⟩,⟨Z786,Z1799,(R u63 (R u55 Z2826 55) 63),(R Z3969 u103 103)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2080,(R (R Z3224 u125 125) u128 128),Z4057⟩⟩,⟨⟨Z315,(R u82 Z1323 82),(R u111 Z2315 111),Z3706⟩,⟨Z628,Z1529,(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨Z817,Z1852,(R (R Z2960 u123 123) u125 125),Z3991⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3375,(R Z4079 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4117,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u88 Z1211 88),(R u111 Z2197 111),Z3488⟩,⟨(R u1 Z423 1),Z1394,Z2361,Z3765⟩,⟨Z694,(R (R Z1627 u24 24) u31 31),Z2681,(R Z3931 u76 76)⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z3010,Z4023⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4141,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1235,Z2232,Z3579⟩,⟨(R (R Z509 u66 66) u76 76),Z1433,(R u127 (R u111 Z2420 111) 127),Z3841⟩,⟨(R u111 Z757 111),(R u98 Z1740 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3952⟩,⟨Z963,Z2020,(R (R Z3119 u123 123) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z239 65),Z1285,Z2283,Z3635⟩,⟨Z555,(R (R Z1499 u95 95) u125 125),(R Z2487 u128 128),Z3879⟩,⟨Z790,(R u34 Z1811 34),(R u120 (R u88 Z2904 88) 120),Z3973⟩,⟨Z1051,Z2089,Z3317,Z4063⟩⟩,⟨⟨Z332,(R u82 Z1332 82),Z2330,Z3722⟩,⟨Z634,Z1534,Z2604,Z3912⟩,⟨(R Z825 u76 76),(R u117 Z1886 117),Z2966,Z3996⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u34 Z2137 34),Z3417,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4104 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 (R u82 Z1115 82) 88),(R u98 Z2157 98),Z3439⟩,⟨(R Z350 u103 103),(R (R Z1364 u31 31) u59 59),Z2337,Z3739⟩,⟨Z654,Z1540,Z2624,(R Z3919 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z2990,Z4006⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 Z1216 88),(R u111 Z2207 111),Z3505⟩,⟨(R u65 Z441 65),Z1404,Z2368,Z3799⟩,⟨Z719,(R (R Z1655 u95 95) u128 128),Z2693,(R Z3939 u76 76)⟩,⟨Z917,Z1955,Z3071,Z4028⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4150,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1260,Z2252,Z3596⟩,⟨Z518,Z1447,Z2450,Z3859⟩,⟨Z779,Z1763,(R u120 (R u117 Z2783 117) 120),Z3960⟩,⟨(R u18 Z984 18),(R u120 Z2056 120),(R (R Z3198 u61 61) u64 64),Z4049⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1297 18),(R u111 Z2303 111),Z3644⟩,⟨Z587,Z1504,(R u34 (R u18 Z2551 18) 34),Z3899⟩,⟨Z795,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z3980⟩,⟨Z1063,Z2106,Z3327,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4108 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,(R u98 Z2163 98),Z3458⟩,⟨Z401,Z1370,Z2345,Z3756⟩,⟨Z664,Z1546,(R (R Z2645 u119 119) u123 123),(R Z3923 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z2995,Z4014⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 (R u88 Z1223 88) 120),Z2223,Z3559⟩,⟨(R u65 Z449 65),Z1413,Z2374,Z3817⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),(R u117 Z2736 117),Z3944⟩,⟨Z950,(R u55 Z1970 55),(R (R Z3094 u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4156,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1268,Z2261,Z3616⟩,⟨Z524,(R (R Z1471 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3864⟩,⟨Z783,Z1792,(R u120 Z2794 120),Z3965⟩,⟨(R u82 Z998 82),Z2067,Z3220,Z4054⟩⟩,⟨⟨Z308,(R u82 Z1316 82),Z2309,Z3684⟩,⟨Z621,Z1516,(R u98 (R u82 Z2577 82) 98),Z3903⟩,⟨Z807,(R u98 Z1836 98),Z2947,Z3984⟩,⟨Z1070,Z2117,Z3339,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1167,(R (R Z2193 u47 47) u59 59),Z3464⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),Z2355,Z3762⟩,⟨Z670,Z1552,(R u120 Z2678 120),(R (R Z3928 u76 76) u103 103)⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z3003,Z4019⟩⟩,⟨⟨⟨Z159,Z4138,Z159,Z159⟩,(R u120 (R u88 Z1227 88) 120),Z2228,Z3574⟩,⟨Z472,Z1425,(R u127 (R u111 Z2411 111) 127),Z3835⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1736 98),(R (R u117 Z2749 117) u119 119),(R Z3949 u103 103)⟩,⟨Z960,Z2011,Z3113,Z4039⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4167,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1277,(R Z2273 u76 76),Z3620⟩,⟨Z531,(R (R Z1495 u95 95) u125 125),(R u111 Z2466 111),Z3874⟩,⟨Z787,(R u34 Z1802 34),(R u120 Z2897 120),Z3970⟩,⟨(R u82 Z1011 82),Z2083,(R (R Z3225 u125 125) u128 128),Z4058⟩⟩,⟨⟨Z318,(R u82 Z1325 82),(R u111 Z2317 111),Z3716⟩,⟨Z630,Z1530,Z2594,Z3908⟩,⟨Z818,Z1854,(R (R Z2961 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨(R u18 Z1093 18),(R u34 Z2126 34),Z3395,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4118,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u120 (R u88 Z1212 88) 120),Z2198,Z3489⟩,⟨(R u1 Z426 1),Z1395,Z2362,Z3773⟩,⟨Z695,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2682,(R Z3933 u76 76)⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3013,Z4024⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4142,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1248,Z2233,Z3589⟩,⟨Z512,Z1438,(R u127 (R u111 Z2424 111) 127),Z3848⟩,⟨(R u111 Z763 111),(R u98 Z1742 98),Z2753,Z3954⟩,⟨Z964,Z2029,(R (R Z3120 u123 123) u128 128),Z4043⟩⟩,⟨⟨Z261,Z1286,(R (R Z2297 u47 47) u61 61),Z3637⟩,⟨Z557,Z1500,Z2488,Z3881⟩,⟨Z791,(R u34 Z1812 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3974⟩,⟨(R u117 Z1053 117),Z2093,Z3318,Z4064⟩⟩,⟨⟨Z334,(R u82 Z1334 82),Z2331,Z3724⟩,⟨Z643,Z1535,(R u55 Z2606 55),Z3915⟩,⟨(R Z828 u76 76),(R u117 Z1888 117),Z2968,Z3997⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3420,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4105 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),(R u98 Z2158 98),Z3445⟩,⟨(R Z351 u103 103),(R (R Z1366 u31 31) u59 59),Z2339,Z3741⟩,⟨Z656,Z1541,Z2636,(R Z3920 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z2991,Z4011⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 (R u88 Z1217 88) 120),(R u111 Z2209 111),Z3524⟩,⟨(R u65 Z443 65),Z1406,Z2369,Z3800⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),Z2697,Z3940⟩,⟨Z934,(R u55 Z1961 55),Z3087,Z4031⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4151,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1262,Z2254,Z3613⟩,⟨Z519,Z1453,(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨Z780,Z1769,(R u117 Z2787 117),Z3962⟩,⟨(R u18 Z985 18),(R u120 Z2057 120),(R (R Z3199 u61 61) u64 64),Z4050⟩⟩,⟨⟨Z300,(R u18 Z1299 18),(R u111 Z2304 111),Z3651⟩,⟨Z588,Z1510,(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨Z796,(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨(R u117 Z1064 117),Z2109,Z3328,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4111 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u55 Z1145 55),Z2166,Z3460⟩,⟨(R u1 Z408 1),Z1375,Z2348,Z3758⟩,⟨Z666,Z1547,(R (R Z2646 u119 119) u123 123),(R Z3924 u76 76)⟩,⟨(R u18 Z890 18),(R u34 Z1923 34),Z2997,Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 (R u88 Z1224 88) 120),Z2224,Z3560⟩,⟨(R u65 Z450 65),Z1414,Z2375,Z3823⟩,⟨Z724,(R u34 Z1719 34),(R u117 Z2745 117),Z3945⟩,⟨Z951,(R u55 Z1974 55),(R (R Z3096 u59 59) u64 64),Z4035⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4157,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1271,Z2266,Z3617⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),(R u111 Z2462 111),Z3866⟩,⟨Z784,(R (R Z1794 u97 97) u103 103),(R u63 (R u55 Z2823 55) 63),Z3966⟩,⟨(R u82 Z1000 82),Z2070,Z3221,Z4055⟩⟩,⟨⟨Z309,(R u82 Z1319 82),Z2311,Z3697⟩,⟨Z622,Z1527,(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨Z811,(R u98 Z1837 98),Z2948,Z3986⟩,⟨Z1076,(R u34 Z2119 34),Z3341,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4115,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3465⟩,⟨(R u1 Z420 1),(R (R Z1392 u95 95) u123 123),Z2356,Z3763⟩,⟨Z671,Z1606,(R u120 Z2679 120),(R Z3929 u76 76)⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3004,Z4020⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4139,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u120 (R u88 Z1228 88) 120),Z2229,Z3575⟩,⟨(R Z484 u2 2),Z1427,(R u127 (R u111 Z2414 111) 127),Z3837⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1737 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3950⟩,⟨Z961,Z2013,Z3117,Z4040⟩⟩,⟨⟨(R u65 Z237 65),Z1280,(R Z2275 u76 76),Z3632⟩,⟨Z550,(R (R Z1496 u95 95) u125 125),(R u111 Z2468 111),Z3875⟩,⟨Z788,(R u34 Z1803 34),(R u120 (R u88 Z2898 88) 120),Z3971⟩,⟨Z1023,Z2086,(R (R Z3226 u125 125) u128 128),Z4059⟩⟩,⟨⟨Z320,(R u82 Z1328 82),(R Z2327 u125 125),Z3718⟩,⟨Z632,Z1532,(R u55 Z2600 55),Z3909⟩,⟨Z819,Z1867,(R (R Z2964 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨(R u18 Z1094 18),(R u34 Z2128 34),Z3399,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4121,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u88 Z1213 88),Z2200,Z3495⟩,⟨(R u65 Z434 65),Z1399,Z2363,Z3793⟩,⟨Z701,(R (R Z1629 u31 31) u64 64),(R u120 Z2690 120),(R Z3934 u76 76)⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),Z3015,Z4025⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4147,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1251,Z2240,Z3591⟩,⟨Z513,(R Z1441 u76 76),(R u127 (R u111 Z2427 111) 127),Z3849⟩,⟨(R Z771 u95 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2776 u53 53) u56 56),Z3955⟩,⟨Z966,(R u120 Z2051 120),(R (R Z3122 u123 123) u128 128),Z4044⟩⟩,⟨⟨(R Z270 u2 2),Z1288,(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z558,Z1501,(R Z2511 u53 53),(R Z3895 u76 76)⟩,⟨Z792,(R u34 Z1813 34),Z2912,Z3975⟩,⟨Z1057,Z2096,Z3321,Z4065⟩⟩,⟨⟨Z340,Z1341,Z2332,Z3733⟩,⟨Z647,Z1536,(R u55 Z2607 55),Z3916⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 Z1898 117),Z2971,Z3998⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3432,Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

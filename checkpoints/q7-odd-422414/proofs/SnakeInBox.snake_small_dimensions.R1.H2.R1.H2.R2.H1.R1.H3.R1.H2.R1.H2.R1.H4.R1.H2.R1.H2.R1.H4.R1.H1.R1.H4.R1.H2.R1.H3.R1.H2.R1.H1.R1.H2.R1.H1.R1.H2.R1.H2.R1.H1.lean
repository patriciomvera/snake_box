import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2536538 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12482723870) (lf 155655) (lf 155655)) (lf 32439284424723) (lf 133605092925651) (lf 1693419988130267192)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 33539064487979) (lf 1794139) (lf 3440927)) (node (node (lf 6509830173) (lf 16913309820) (lf 6509830173) (lf 6509830173)) (lf 1679561) (lf 12986944728738600452128) (lf 3342673)) (node (lf 129204361732267) (lf 5436448781) (lf 129758144512170) (lf 3359103))) (node (node (node (lf 1663119) (lf 12482723875) (lf 1663119) (lf 1663119)) (lf 4094074931) (lf 14564368595) (lf 1711436585663037500)) (node (node (lf 84628054252200188107210772) (lf 119860592590926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 846779546229620890) (lf 53332555817045) (lf 3326251)) (node (lf 1482925) (lf 118211393167559) (lf 860261) (lf 3375457)) (node (lf 7315267629) (lf 12322848423588720623630) (lf 9298240007368016167084) (lf 119856431841296))) (node (node (node (lf 25840603750407) (lf 117659421818926) (lf 25840603750407) (lf 25840603750407)) (lf 31339772796967) (lf 119311441748167) (lf 2040033)) (node (node (lf 85837127663781805736280084) (lf 16107880534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021045) (lf 123709890977949) (lf 3211577)) (node (lf 127005875314855) (lf 14564270279) (lf 128108608413863) (lf 3309929)) (node (lf 11142112670088899674150) (lf 53331750412305) (lf 1666395090623021106) (lf 13825064984))) (node (node (node (lf 7674638247921714299016) (lf 123157516910646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825655861) (lf 66526426882121) (lf 3383707)) (node (node (lf 86441664369572064459407374) (lf 128657893703776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4094107697) (lf 9298167940976408625308) (lf 3227973)) (node (lf 12416589993) (lf 129206509478091) (lf 8855486620552901755048) (lf 3277173)) (node (lf 3288670225) (lf 8855446076609906966672) (lf 112434528969722038816768052) (lf 10469531676)))) (node (node (node (node (lf 1543626759) (lf 14630469662) (lf 1543626759) (lf 1543626759)) (lf 92484965266054652776169490) (lf 133055269994707) (lf 136905641238745)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 11584834534455804051498) (lf 12765570287955625000986) (lf 3178789)) (node (node (lf 123705863938193) (lf 136354877866086) (lf 123705863938193) (lf 123705863938193)) (lf 1876181) (lf 15101304993) (lf 3342675)) (node (lf 12550791339) (lf 14832738507) (lf 1941613) (lf 3473791))) (node (node (node (lf 909820593553129612) (lf 14630469667) (lf 909820593553129612) (lf 909820593553129612)) (lf 7852204085) (lf 14832836821) (lf 16980549853)) (node (node (lf 50029859676187) (lf 126457662455886) (lf 50029859676187) (lf 50029859676187)) (lf 4094124077) (lf 68725718605909) (lf 3178801)) (node (lf 1368103) (lf 117661570236615) (lf 1908965) (lf 3514795)) (node (lf 15906218155) (lf 114912858267791) (lf 16175177937) (lf 128652524994576))) (node (node (node (lf 9961593105863934074886) (lf 15369355310) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11437260579666835947558) (lf 118761685926086) (lf 3187075)) (node (node (lf 121508719763613) (lf 123159932829786) (lf 121508719763613) (lf 121508719763613)) (lf 1135011022429913260) (lf 121510733389981) (lf 3522875)) (node (lf 126456052383911) (lf 15638077641) (lf 127558852591782) (lf 3457387)) (node (lf 96218744414351) (lf 123709085573325) (lf 134156727894226) (lf 827416))) (node (node (node (lf 1543675923) (lf 128655075131446) (lf 1543675923) (lf 1543675923)) (lf 66524279136297) (lf 66526963769417) (lf 3457297)) (node (node (lf 2214846493) (lf 138553498501216) (lf 2214846493) (lf 2214846493)) (lf 1441185969646010416) (lf 6510338079) (lf 3162439)) (node (lf 15637881001) (lf 15772262603) (lf 59930565173323) (lf 3375481)) (node (lf 97318524493969) (lf 50033618231379) (lf 136905641320629) (lf 123155772080156)))) (node (node (node (node (lf 4764917767) (lf 15435874334) (lf 4764917767) (lf 4764917767)) (lf 133602945179827) (lf 6241820755) (lf 136904835801273)) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (lf 103916399648939) (lf 121510733439131) (lf 3309861)) (node (node (lf 352291) (lf 136355146301546) (lf 352291) (lf 352291)) (lf 56630151028807) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 1053944579064430763) (lf 15906611405) (lf 13429788191944442740780) (lf 85771570872336))) (node (node (node (lf 13758603405) (lf 1966115) (lf 13758603405) (lf 13758603405)) (lf 12685058227) (lf 16443416725) (lf 16980353213)) (node (node (lf 50031738740763) (lf 136353267253326) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860061) (lf 53332555767837) (lf 3277107)) (node (lf 30239724199943) (lf 5436416071) (lf 57731273482311) (lf 3342691)) (node (lf 15906349229) (lf 114363102478478) (lf 132506789224625) (lf 138548129792016))) (node (node (node (lf 13892968591) (lf 133052584837166) (lf 13892968591) (lf 13892968591)) (lf 101717107957911) (lf 118761685827734) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 128657491050586) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 516143) (lf 139103322218653) (lf 3408193)) (node (lf 3825606697) (lf 1663051) (lf 66527500754985) (lf 3342701)) (node (lf 96768768688270) (lf 132505178595529) (lf 2007157) (lf 1966104))) (node (node (node (lf 1812127763) (lf 12482797626) (lf 1812127763) (lf 1812127763)) (lf 3825541145) (lf 123709622509781) (lf 3490073)) (node (node (lf 53328528793625) (lf 15705350250) (lf 53328528793625) (lf 53328528793625)) (lf 1441184869865881632) (lf 6376054863) (lf 3244363)) (node (lf 58827026571307) (lf 15772377291) (lf 1630362445917470794) (lf 3539321)) (node (lf 132503030800529) (lf 63228026216531) (lf 9298262528114529304756) (lf 128653330300956)))) (node (node (node (node (lf 1400973) (lf 16643981342) (lf 1400973) (lf 1400973)) (lf 133053122248883) (lf 5973385237) (lf 68727329366077)) (node (node (lf 47832447049751) (lf 16241279043) (lf 47832447049751) (lf 47832447049751)) (lf 846779546229620890) (lf 120960977617050) (lf 3309863)) (node (node (lf 10773348927599370633250) (lf 16913399932) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 56630151012359) (lf 128658297356515) (lf 3490139)) (node (lf 3020251149) (lf 44535523139599) (lf 139104127639757) (lf 102264245534736))) (node (node (node (lf 43431850270727) (lf 100067235512366) (lf 43431850270727) (lf 43431850270727)) (lf 16443187381) (lf 12617996333166656897094) (lf 2072825)) (node (node (lf 14698127515) (lf 14362124374) (lf 14698127515) (lf 14698127515)) (lf 8389107757) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 88859811084653856798556166) (lf 7047094345) (lf 1612345848116297766) (lf 3457383)) (node (lf 26941189349415) (lf 53331750412365) (lf 64329148424243) (lf 11677319192))) (node (node (node (lf 82209907429036952849072140) (lf 12214362166) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 101167352135830) (lf 66526426882133) (lf 3449251)) (node (node (lf 17044242358287) (lf 138553095848026) (lf 17044242358287) (lf 17044242358287)) (lf 4228309039) (lf 8265136760400524181660) (lf 3522881)) (node (lf 11879653543) (lf 58829979639883) (lf 132506789404873) (lf 3391859)) (node (lf 3288719405) (lf 132505178595473) (lf 68727329415253) (lf 10469228572))) (node (node (node (lf 5570256915) (lf 123157785346106) (lf 5570256915) (lf 5570256915)) (lf 136901614297269) (lf 136903762043081) (lf 3391773)) (node (node (lf 18143888220177) (lf 16242221170) (lf 18143888220177) (lf 18143888220177)) (lf 811075) (lf 53332555800657) (lf 3457359)) (node (lf 10994736874783114616866) (lf 6241755211) (lf 130307900334283) (lf 3391869)) (node (lf 32439284441139) (lf 102157552558725185994768402) (lf 66528306077753) (lf 138548935098396))))) (node (node (node (node (node (lf 1161964990027153414) (lf 548894) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 63225878470707) (lf 133605361361107) (lf 1693419988130136120)) (node (node (lf 17044108140563) (lf 16107651130) (lf 17044108140563) (lf 17044108140563)) (lf 33539064487963) (lf 51133398278171) (lf 3473695)) (node (node (lf 2214797329) (lf 128658296356966) (lf 2214797329) (lf 2214797329)) (lf 1745097) (lf 12986944728738332016672) (lf 3162451)) (node (lf 12550774955) (lf 7315628109) (lf 1062978719843958954) (lf 3383707))) (node (node (node (lf 1400987) (lf 548899) (lf 1400987) (lf 1400987)) (lf 7852171315) (lf 14832804051) (lf 1711436585662906428)) (node (node (lf 84628054252200188107210760) (lf 123159127523406) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 102816283967642) (lf 53332555817037) (lf 3359023)) (node (lf 1876141) (lf 127007486189767) (lf 893029) (lf 3408225)) (node (lf 7315365933) (lf 12322848423588720590862) (lf 9298226494919463764140) (lf 123154966773776))) (node (node (node (lf 43432789794823) (lf 119858445107246) (lf 43432789794823) (lf 43432789794823)) (lf 31339772796951) (lf 119311441748119) (lf 1974497)) (node (node (lf 85837127663781805736280076) (lf 133055269191766) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399599773) (lf 139103053766869) (lf 3359035)) (node (lf 127005875364007) (lf 15638012103) (lf 127008828350631) (lf 3342697)) (node (lf 11142112670088899674126) (lf 53331750395921) (lf 134706483716275) (lf 14362001432))) (node (node (node (lf 7674638256168252850316) (lf 12214640694) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3825655849) (lf 66526426882073) (lf 3178765)) (node (node (lf 1318945) (lf 16107962464) (lf 1318945) (lf 1318945)) (lf 4094107681) (lf 6510338139) (lf 3260741)) (node (lf 11879653513) (lf 13893214411) (lf 9150634525732254580904) (lf 3309941)) (node (lf 11215841098488869093392) (lf 8855446076609906933904) (lf 112434676543674628493180980) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 15033171998) (lf 2617368583) (lf 2617368583)) (lf 92487031301390908245950482) (lf 133055538430163) (lf 136905641107641)) (node (node (lf 47830836387863) (lf 13825065027) (lf 47830836387863) (lf 47830836387863)) (lf 11584834534455804051482) (lf 12765570287955624935450) (lf 3195173)) (node (node (lf 15033704604) (lf 138553901154406) (lf 15033704604) (lf 15033704604)) (lf 125358554317000) (lf 1013430876934635680) (lf 3359063)) (node (lf 129205167055019) (lf 15906480331) (lf 68726792478797) (lf 3506559))) (node (node (node (lf 1207006484530167821) (lf 15033172003) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 4094074901) (lf 16443449557) (lf 16980549821)) (node (node (lf 50031738724379) (lf 128656685744206) (lf 50031738724379) (lf 50031738724379)) (lf 4094124061) (lf 68725718605901) (lf 3211569)) (node (lf 30239724216359) (lf 126457663258823) (lf 1941733) (lf 3539297)) (node (lf 12685025453) (lf 113813078204559) (lf 16175177905) (lf 16107307024))) (node (node (node (lf 11745239183) (lf 126455514972206) (lf 11745239183) (lf 11745239183)) (lf 11437260579666835947542) (lf 972895731106496662) (lf 3195139)) (node (node (lf 121508719730829) (lf 14630559834) (lf 121508719730829) (lf 121508719730829)) (lf 1135011022027194524) (lf 139103053766813) (lf 3277117)) (node (lf 1384489) (lf 14027399305) (lf 127008761233574) (lf 3178861)) (node (lf 792729753094504590) (lf 132505178595533) (lf 134156727894194) (lf 1875992))) (node (node (node (lf 1812111379) (lf 16107618358) (lf 1812111379) (lf 1812111379)) (lf 66524279136281) (lf 53332287234073) (lf 3178773)) (node (node (lf 53328528793629) (lf 15435874405) (lf 53328528793629) (lf 53328528793629)) (lf 1441185969646010400) (lf 6376087639) (lf 3211591)) (node (lf 15637749897) (lf 129207314800843) (lf 59930565173291) (lf 3424633)) (node (lf 132503030849705) (lf 63227757764691) (lf 139104664576213) (lf 10469810204)))) (node (node (node (node (lf 4765048839) (lf 15704342558) (lf 4765048839) (lf 4765048839)) (lf 133603213615283) (lf 7852433491) (lf 1121530463204868280)) (node (node (lf 47830836371475) (lf 15435874371) (lf 47830836371475) (lf 47830836371475)) (lf 103916399648923) (lf 121510733373595) (lf 3326245)) (node (node (lf 417827) (lf 138554169589866) (lf 417827) (lf 417827)) (lf 56630687899719) (lf 106994141352965631956762658) (lf 3539287)) (node (lf 1417261) (lf 14832738445) (lf 139104396091627) (lf 9663922192))) (node (node (node (lf 95118293082253) (lf 16241279011) (lf 95118293082253) (lf 95118293082253)) (lf 12148170901) (lf 1761367) (lf 139104664395965)) (node (node (lf 10404224882845128286226) (lf 138552290541646) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094074909) (lf 68725987057741) (lf 3309875)) (node (lf 56628540203047) (lf 5973286983) (lf 57731273482279) (lf 3359079)) (node (lf 15906218125) (lf 114363102445710) (lf 16174948529) (lf 10469212184))) (node (node (node (lf 1187857) (lf 136351119769646) (lf 1187857) (lf 1187857)) (lf 101717107859607) (lf 118211594469526) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 16107913306) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 516127) (lf 139103053717661) (lf 3440961)) (node (lf 3288670217) (lf 50033081294923) (lf 13282128667113555558440) (lf 3285391)) (node (lf 96768768655502) (lf 114912858284177) (lf 68727597867123) (lf 16241279000))) (node (node (node (lf 3422740499) (lf 113262180548666) (lf 3422740499) (lf 3422740499)) (lf 8120639529) (lf 136903762043093) (lf 3522841)) (node (node (lf 2214846481) (lf 1966181) (lf 2214846481) (lf 2214846481)) (lf 581699) (lf 6376054815) (lf 3293515)) (node (lf 58827831877675) (lf 1053962173398221003) (lf 1630362445917470762) (lf 3187075)) (node (lf 1080961229026328744) (lf 50033618214931) (lf 9298276040562678857908) (lf 16107405340)))) (node (node (node (node (lf 1663117) (lf 16912449566) (lf 1663117) (lf 1663117)) (lf 133053390684339) (lf 7852499029) (lf 68727329235005)) (node (node (lf 84023517546404981246148614) (lf 16643981379) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 103366643826858) (lf 120960977551514) (lf 3162411)) (node (node (lf 1417385) (lf 136355683172466) (lf 1417385) (lf 1417385)) (lf 56630687883271) (lf 133056343867619) (lf 3539291)) (node (lf 7315234859) (lf 44535523106831) (lf 139104127639725) (lf 9664225296))) (node (node (node (lf 25840603766799) (lf 102266258800686) (lf 25840603766799) (lf 25840603766799)) (lf 16443220149) (lf 12617996333166656897046) (lf 2072817)) (node (node (lf 120409073885339) (lf 15369683030) (lf 120409073885339) (lf 120409073885339)) (lf 8389107741) (lf 123709890978005) (lf 3424567)) (node (lf 88859811120682653817520134) (lf 5436416009) (lf 1612345848116068390) (lf 3539303)) (node (lf 26941189349391) (lf 44535523155985) (lf 1666395641519816786) (lf 12214255640))) (node (node (node (lf 114910844690577) (lf 113261912113206) (lf 114910844690577) (lf 114910844690577)) (lf 101167352037526) (lf 53332287348809) (lf 3482023)) (node (node (lf 86441664369572614550798358) (lf 15033213024) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228309023) (lf 9298167940976811344028) (lf 3547567)) (node (lf 12416524455) (lf 12175328513094859710530) (lf 132506789404841) (lf 3424627)) (node (lf 3288719401) (lf 123709085556881) (lf 68727329415221) (lf 10469269532))) (node (node (node (lf 5570453523) (lf 12483076154) (lf 5570453523) (lf 5570453523)) (lf 136901614297257) (lf 1117015867454570708) (lf 3490077)) (node (node (lf 2214830105) (lf 16643981413) (lf 2214830105) (lf 2214830105)) (lf 598083) (lf 53332555735073) (lf 3490127)) (node (lf 10994736881380184383522) (lf 7315497035) (lf 130307900137643) (lf 3416479)) (node (lf 63225610018867) (lf 102158438002440724053245970) (lf 66528305946681) (lf 286750))))) (node (node (node (node (node (lf 1006706695) (lf 13825064990) (lf 1006706695) (lf 1006706695)) (lf 63225610002451) (lf 133605361377491) (lf 1693419987324829752)) (node (node (lf 30238247673875) (lf 133053390143546) (lf 30238247673875) (lf 30238247673875)) (lf 33539064422427) (lf 51133398212635) (lf 3490079)) (node (node (lf 6509830169) (lf 16108011622) (lf 6509830169) (lf 6509830169)) (lf 1745101) (lf 15101305049) (lf 3277139)) (node (lf 129205167038635) (lf 7315496973) (lf 129758144315562) (lf 3408255))) (node (node (node (lf 1663131) (lf 13825064995) (lf 1663131) (lf 1663131)) (lf 4094107701) (lf 16443416787) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 13825253454) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 68725987057755) (lf 3457327)) (node (lf 1876149) (lf 127008023060679) (lf 958565) (lf 3440993)) (node (lf 11879686315) (lf 12322848423038629232654) (lf 9298240007367613317292) (lf 9664503824))) (node (node (node (lf 43433863536647) (lf 123156980039726) (lf 43433863536647) (lf 43433863536647)) (lf 31339772698647) (lf 119311441649815) (lf 138555110064352)) (node (node (lf 121506840682651) (lf 136353804124246) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021037) (lf 121510733455517) (lf 3391803)) (node (lf 100067236446375) (lf 13490512009) (lf 127558852821190) (lf 3359083)) (node (lf 11142112670088899641358) (lf 53331750363153) (lf 134706483585203) (lf 14630469656))) (node (node (node (lf 7674638256168252850312) (lf 15369420854) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825655833) (lf 66526963769429) (lf 3162383)) (node (node (lf 18144022470681) (lf 133055940280416) (lf 18144022470681) (lf 18144022470681)) (lf 4094042145) (lf 6510338135) (lf 3293509)) (node (lf 15637815465) (lf 129207314784459) (lf 9150666052578913616040) (lf 3342709)) (node (lf 97318524526737) (lf 8855446076609772716176) (lf 112434676557187076642734132) (lf 117658213859356)))) (node (node (node (node (lf 4764852231) (lf 827422) (lf 4764852231) (lf 4764852231)) (lf 92487031319405306755432466) (lf 1744981) (lf 16712016089)) (node (node (lf 30238247673863) (lf 14362001475) (lf 30238247673863) (lf 30238247673863)) (lf 11584834534455803985946) (lf 12765570287405265141786) (lf 3227941)) (node (node (lf 15033704592) (lf 16108044394) (lf 15033704592) (lf 15033704592)) (lf 1630279) (lf 1859683) (lf 3408215)) (node (lf 15772016811) (lf 14832771277) (lf 68726792478765) (lf 3539327))) (node (node (node (lf 10537279629) (lf 15435874339) (lf 10537279629) (lf 10537279629)) (lf 7852236853) (lf 16443482325) (lf 16980484317)) (node (node (lf 32437673615379) (lf 16107814990) (lf 32437673615379) (lf 32437673615379)) (lf 8389107771) (lf 68725718605853) (lf 3244337)) (node (lf 56628003282983) (lf 126458200129735) (lf 2007269) (lf 3162467)) (node (lf 15906250925) (lf 114363102478534) (lf 132507057660081) (lf 133050571571216))) (node (node (node (lf 13892722831) (lf 128654538260526) (lf 13892722831) (lf 13892722831)) (lf 11437260579666835849238) (lf 118761685926038) (lf 3227907)) (node (node (lf 6936696433977169445004) (lf 15369715802) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 516155) (lf 123709890928797) (lf 3350935)) (node (lf 3288670247) (lf 15638143177) (lf 1908841) (lf 3244397)) (node (lf 96768768688294) (lf 114912858316945) (lf 134156727763122) (lf 15435874328))) (node (node (node (lf 3422724115) (lf 136351656640566) (lf 3422724115) (lf 3422724115)) (lf 3825639449) (lf 66526963769369) (lf 3211543)) (node (node (lf 18144022437905) (lf 15436914790) (lf 18144022437905) (lf 18144022437905)) (lf 1441185969645944864) (lf 6376087631) (lf 3342663)) (node (lf 1400875) (lf 14698537163) (lf 59930564976683) (lf 3449251)) (node (lf 132503030849681) (lf 63228026200147) (lf 139104664576181) (lf 15369207836)))) (node (node (node (node (lf 13423149193) (lf 1966110) (lf 13423149193) (lf 13423149193)) (lf 133603213631667) (lf 6241853525) (lf 2072701)) (node (node (lf 30238650327047) (lf 15704342595) (lf 30238650327047) (lf 30238650327047)) (lf 103916399583387) (lf 120960977617098) (lf 3162407)) (node (node (lf 811043) (lf 16242311282) (lf 811043) (lf 811043)) (lf 56630687948871) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 3288703019) (lf 8707854109071898132620) (lf 132507057873101) (lf 9663963152))) (node (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 16443154611) (lf 48934106587159) (lf 778303)) (node (node (lf 10404369013426366930962) (lf 119861129461846) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8389107765) (lf 68725987057693) (lf 3326259)) (node (lf 56628003266567) (lf 7047028807) (lf 56631493189671) (lf 3408231)) (node (lf 8707709976289488486540) (lf 113813011087502) (lf 1085497268139327664) (lf 245784))) (node (node (node (lf 44532435656719) (lf 138550143057966) (lf 44532435656719) (lf 44532435656719)) (lf 100617327796375) (lf 1777753) (lf 3326211)) (node (node (lf 18144022454287) (lf 133055537627226) (lf 18144022454287) (lf 18144022454287)) (lf 4228341807) (lf 139103053652125) (lf 3473729)) (node (lf 7046832169) (lf 58829174317131) (lf 13282196222757233557544) (lf 3482023)) (node (lf 96218677297294) (lf 132506252353743) (lf 66528306159701) (lf 16643981336))) (node (node (node (lf 5570224147) (lf 117660227125306) (lf 5570224147) (lf 5570224147)) (lf 8120639513) (lf 123709622509769) (lf 3244315)) (node (node (lf 53328528793617) (lf 1966309) (lf 53328528793617) (lf 53328528793617)) (lf 614467) (lf 6375989279) (lf 3342667)) (node (lf 58827831894059) (lf 1679437) (lf 1630362445917274154) (lf 3219847)) (node (lf 1080961228892078224) (lf 63227757748243) (lf 2039929) (lf 133051376877596)))) (node (node (node (node (lf 1269903) (lf 11677319203) (lf 1269903) (lf 1269903)) (lf 1482805) (lf 6241820693) (lf 68726792364093)) (node (node (lf 1491095) (lf 16912449603) (lf 1491095) (lf 1491095)) (lf 103366643826842) (lf 120410617757850) (lf 3244331)) (node (node (lf 1482921) (lf 138554706460786) (lf 1482921) (lf 1482921)) (lf 98530627489893313900199942) (lf 133056612303075) (lf 3244381)) (node (lf 4094042157) (lf 43435743043599) (lf 132507057627309) (lf 113259361976336))) (node (node (node (lf 43432789811215) (lf 11677491246) (lf 43432789811215) (lf 43432789811215)) (lf 16443154581) (lf 12617996333166656798742) (lf 2072801)) (node (node (lf 14698373275) (lf 126458199326806) (lf 14698373275) (lf 14698373275)) (lf 95509714816837451367415836) (lf 123709890977997) (lf 3506487)) (node (lf 100617059377319) (lf 7047159881) (lf 1612345298024710182) (lf 3178857)) (node (lf 26941189316623) (lf 53331750412361) (lf 1666395641519816754) (lf 12482723864))) (node (node (node (lf 6493974569610265067656) (lf 117659958689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 100617260679318) (lf 66526963769431) (lf 3514795)) (node (node (lf 86441664369572614550798350) (lf 15369764960) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4228243487) (lf 9298167940976811278492) (lf 3178821)) (node (lf 11342766217) (lf 12175328519691929477186) (lf 136904835915977) (lf 3506547)) (node (lf 3288719377) (lf 123709085524113) (lf 68727597867093) (lf 100066027552796))) (node (node (node (lf 10182981059645553156114) (lf 15369453626) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 136351858458792) (lf 1117015867454570696) (lf 3359007)) (node (node (lf 53328528777241) (lf 16644874360) (lf 53328528777241) (lf 53328528777241)) (lf 827477) (lf 12986944728738600517712) (lf 3539279)) (node (lf 102816082665643) (lf 6241787981) (lf 129207851638955) (lf 3506557)) (node (lf 63225878454323) (lf 102158438020455122562727954) (lf 66527500640313) (lf 11677319198))))) (node (node (node (node (node (lf 2617319431) (lf 14362001438) (lf 2617319431) (lf 2617319431)) (lf 63225878437907) (lf 119861130461395) (lf 16712114361)) (node (node (lf 17044108140551) (lf 136351925076026) (lf 17044108140551) (lf 17044108140551)) (lf 32439015923739) (lf 12765570287955625001034) (lf 3522847)) (node (node (lf 6509830161) (lf 133056342933606) (lf 6509830161) (lf 6509830161)) (lf 1876173) (lf 15101305041) (lf 3293523)) (node (lf 15772000427) (lf 14027432139) (lf 129207784521898) (lf 3441023))) (node (node (node (lf 1663147) (lf 14362001443) (lf 1663147) (lf 1663147)) (lf 3825639445) (lf 14295916693) (lf 16980549869)) (node (node (lf 32437673631771) (lf 15369617486) (lf 32437673631771) (lf 32437673631771)) (lf 4094124085) (lf 53332555816989) (lf 3522863)) (node (lf 125356406571176) (lf 127008023109831) (lf 1876195) (lf 3490145)) (node (lf 12684992683) (lf 114912858300615) (lf 16175177961) (lf 126453501706256))) (node (node (node (lf 43433863667727) (lf 11677769774) (lf 43433863667727) (lf 43433863667727)) (lf 30239992635415) (lf 118211661586583) (lf 3162371)) (node (node (lf 121508719730843) (lf 138552827412566) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021021) (lf 139103053766861) (lf 3506491)) (node (lf 126455515512999) (lf 14564335817) (lf 127558852821158) (lf 3391851)) (node (lf 11142112669538808283150) (lf 12396576851988690042896) (lf 133605898215603) (lf 15033171992))) (node (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8120639543) (lf 53332287332377) (lf 3244303)) (node (node (lf 18144022470673) (lf 136354475212896) (lf 18144022470673) (lf 18144022470673)) (lf 3825606689) (lf 6510338127) (lf 3342661)) (node (lf 12416524425) (lf 14698520779) (lf 1925227) (lf 3252619)) (node (lf 132503030849709) (lf 1728595) (lf 136905641320661) (lf 119857237147676)))) (node (node (node (node (lf 2617434119) (lf 1875998) (lf 2617434119) (lf 2617434119)) (lf 102816619602099) (lf 5973385299) (lf 16712016057)) (node (node (lf 47832447000599) (lf 14630469699) (lf 47832447000599) (lf 47832447000599)) (lf 11584834533905444192282) (lf 121510733439179) (lf 3260709)) (node (node (lf 319523) (lf 133056611369066) (lf 319523) (lf 319523)) (lf 47834058006599) (lf 63229100089443) (lf 3424599)) (node (lf 15772115115) (lf 15906513101) (lf 13429720636300764741676) (lf 9663873040))) (node (node (node (lf 11611021453) (lf 15704342563) (lf 11611021453) (lf 11611021453)) (lf 12416622771) (lf 14832803989) (lf 16980484285)) (node (node (lf 50029859659795) (lf 133054732320846) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860077) (lf 68725987057749) (lf 3162419)) (node (lf 56628540153895) (lf 1646665) (lf 1892455) (lf 3309923)) (node (lf 12684992653) (lf 936862535504150670) (lf 16175145137) (lf 136349106503696))) (node (node (node (lf 113811198713999) (lf 16107552814) (lf 113811198713999) (lf 113811198713999)) (lf 11437260579116744491030) (lf 972895731106496662) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 126458467762266) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 516151) (lf 123709890863261) (lf 3375425)) (node (lf 3825541159) (lf 15638012041) (lf 66527500755017) (lf 3309933)) (node (lf 792729753094504590) (lf 123709085573321) (lf 133605831098546) (lf 15704342552))) (node (node (node (lf 5570207763) (lf 138550679928886) (lf 5570207763) (lf 5570207763)) (lf 8120639541) (lf 66526426767385) (lf 3375385)) (node (node (lf 2214846489) (lf 15704342629) (lf 2214846489) (lf 2214846489)) (lf 1441185969377509408) (lf 6376087583) (lf 3162443)) (node (lf 32438747504683) (lf 15772278987) (lf 58830516477995) (lf 3506553)) (node (lf 132503030833297) (lf 63227623530515) (lf 134706483601589) (lf 126454307012636)))) (node (node (node (node (lf 1171597) (lf 16241279006) (lf 1171597) (lf 1171597)) (lf 102266796671155) (lf 7852466261) (lf 68727329366109)) (node (node (lf 47830836371463) (lf 1966147) (lf 47830836371463) (lf 47830836371463)) (lf 102816351084699) (lf 990912328639266970) (lf 3211559)) (node (node (lf 434217) (lf 16644964472) (lf 434217) (lf 434217)) (lf 47834057990151) (lf 133606435250403) (lf 3391835)) (node (lf 4094009387) (lf 1695823) (lf 132507057873069) (lf 100065222246416))) (node (node (node (lf 17043571204103) (lf 16912449571) (lf 17043571204103) (lf 17043571204103)) (lf 12685090997) (lf 47834326425623) (lf 25636356158)) (node (node (lf 12550643867) (lf 123159664394326) (lf 12550643867) (lf 12550643867)) (lf 4094009373) (lf 105180088500219139439820828) (lf 3359031)) (node (lf 56628540137479) (lf 5973352521) (lf 1612345848116297798) (lf 3424615)) (node (lf 1433647) (lf 1712209) (lf 1990771) (lf 286744))) (node (node (node (lf 44533509398543) (lf 102266795671606) (lf 44533509398543) (lf 44533509398543)) (lf 101167352135846) (lf 53332287348821) (lf 3350935)) (node (node (lf 18144022421519) (lf 136354072559706) (lf 18144022421519) (lf 18144022421519)) (lf 4228341791) (lf 9298167940976811344076) (lf 3506497)) (node (lf 7046897705) (lf 58829979623499) (lf 136905372803303) (lf 3359091)) (node (lf 1450033) (lf 123709085573265) (lf 66528306159669) (lf 16912449560))) (node (node (node (lf 3422773267) (lf 119859250413626) (lf 3422773267) (lf 3422773267)) (lf 94300641405253634983526424) (lf 136904298930391) (lf 3293467)) (node (node (lf 6509830175) (lf 16241279077) (lf 6509830175) (lf 6509830175)) (lf 680003) (lf 1843297) (lf 3359055)) (node (lf 10994520702001000833058) (lf 5436448843) (lf 1630361895557480490) (lf 3375485)) (node (lf 1466419) (lf 63228026183699) (lf 66528306077785) (lf 136349911810076)))) (node (node (node (node (lf 1400975) (lf 12214255651) (lf 1400975) (lf 1400975)) (lf 3825639475) (lf 7852433429) (lf 1711436585663037532)) (node (node (lf 1753239) (lf 117661569302606) (lf 1753239) (lf 1753239)) (lf 103366643761306) (lf 1810525) (lf 3309867)) (node (node (lf 1876137) (lf 138555109113976) (lf 1876137) (lf 1876137)) (lf 98531217785703672605851654) (lf 827491) (lf 3318163)) (node (lf 3288702989) (lf 12322848423588720623686) (lf 9298240007368016167116) (lf 117657408552976))) (node (node (node (lf 43433863553039) (lf 113261375242286) (lf 43433863553039) (lf 43433863553039)) (lf 1499191) (lf 12617996332616565440534) (lf 2040049)) (node (node (lf 1286173) (lf 128657222615126) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 139103322218715) (lf 3522871)) (node (lf 127005338443943) (lf 14027399367) (lf 128108608643271) (lf 3211625)) (node (lf 25841409253391) (lf 44535523123217) (lf 1666395641519685682) (lf 548888))) (node (node (node (lf 7674566190327676371080) (lf 119858981978166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1515577) (lf 53332287348761) (lf 3547567)) (node (node (lf 86441664369572614550765582) (lf 126458870415456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4228358201) (lf 9298154428528259072156) (lf 3195205)) (node (lf 15637749927) (lf 120410416455883) (lf 136904835915945) (lf 3539315)) (node (lf 3288702993) (lf 132506252353681) (lf 68727597867061) (lf 102265050841116))) (node (node (node (lf 14228553877) (lf 126456320278586) (lf 14228553877) (lf 14228553877)) (lf 1531963) (lf 1117015867454554312) (lf 3408159)) (node (node (lf 2214830097) (lf 16912449637) (lf 2214830097) (lf 2214830097)) (lf 11953940565911115726914) (lf 12986944728738600517664) (lf 3260753)) (node (lf 11745468587) (lf 7315529805) (lf 129758144512202) (lf 3539325)) (node (lf 63225475784723) (lf 120410953392339) (lf 1693419988130267224) (lf 12214255646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f42490c4050891 0xd1c185492384ea 0xed419f83b0924b 0x1cce3c18732924f) (w 0x1b3c494c7830cf9 0x1f32496c0db1257 0x1e0c367492f88da 0x24ce49582ec9263)) (q (w 0x245c471846d0fa1 0xb4c05880da926b 0x221c27180f7126f 0xec249cc8d71032) (w 0x197c36c493b879a 0x242449788de8db3 0xbbc32e86d6925f 0x1db43b5493d8d0a))) (q (q (w 0x21e24a0c6d3127f 0x145c2a249438162 0x251e31e88e2928b 0x1a8a4a4c63b11c5) (w 0xb3c41c494b8f06 0x1db4392494d85a2 0x253e281876b8ed6 0x13a428149518c06)) (q (w 0x24a4390495381ee 0x255e3c5863692ab 0x256e34289598cba 0x1e0431b495d81be) (w 0x1da44b0c66112bf 0x259613a860292c7 0x1e024b3c95512a5 0x18dc4b4c7210f06)))) (q (q (q (w 0x1b0a4b6c50312d7 0x196c39c46c38f06 0x9624b7c53d0e73 0x259c06d497182b6) (w 0x1a8e49886a292cf 0x12524b9c46d0f85 0x97c12c497586d6 0x25e60af856492ef)) (q (w 0x24924bdc4050929 0x25fe1d9897d870e 0xc2a4c0c2d10389 0xc2a1e6c3cd07a6) (w 0xb344af498386c6 0x249c196495f8cc2 0x197c3434985876a 0x261e0c581d48d0f))) (q (q (w 0x1f1a4c4c1330381 0x85414d498b88c6 0x234c25387f2931b 0x258e4b18602931f) (w 0x264635287550d05 0x1fca4c9c30d0769 0xc341d949958556 0x266631d8882932f)) (q (w 0x9724cdc08104b1 0x215a4cec53d0252 0x3724cfc2cd059e 0x268e07b89a18162) (w 0x21aa4bfc97f0769 0x126a4d2c9050282 0xdb44d3c3b5003a 0x15240b482569353))))) (q (q (q (q (w 0x13a440449ab8282 0x13bc40549ad89c6 0x70a4d6c9ad1192 0x1ff440089af82ea) (w 0x3dc07987a29363 0xb44166883a9367 0x26d622e89729077 0x26de3cf83270f4d)) (q (w 0x26e645a8327119d 0x1a24357c7730d5d 0x9224ddc1190416 0x15042b149bd84ce) (w 0xab417449bf8686 0x270e11c85f29383 0x271619f834708a1 0xcfc19583cb0615))) (q (q (w 0x27264c880dc938f 0xb6c078808901bd 0x273611782169397 0xa244e7c6c30d9d) (w 0x274607b82ad05d6 0x1b824bec42112f9 0x12dc17f871d0ece 0x274e0a18546896f)) (q (w 0x37a4eac63b11d1 0x275e16982ed1256 0x27663bc877b0e45 0xbb24edc6610eed) (w 0x1ca439349dd859a 0x1be24f0c6d713bf 0x1ca437d46f98eaa 0x196632c86ba8df7)))) (q (q (q (w 0x140233ec9db0cf9 0x1dec36846bb92aa 0x278e17689db8ef2 0x1c524f2c4eb1011) (w 0x27a639089e78f06 0x1b124f5c65d0d8d 0x27be33f89ed8ef6 0x21da4f5c9eb0e31)) (q (w 0x1dda4f8c0b70172 0x195c37349f393ce 0xc2a4fac69305fe 0xc9c1d649f7879e) (w 0x27de25e89f693f3 0x126a3c3c7870c6d 0x1a924fdc4c706be 0x1b540e2865b8cb6))) (q (q (w 0x27fe1e4830a93fb 0x280640284f3113d 0x280427a84f1100d 0x1ade3c186b69403) (w 0x1b3a501c9410c05 0x281e1268a058d6e 0x1af2504c1f70515 0x1a141268a0b8cba)) (q (w 0x1c3e3b6870e941b 0x284621e8a0f8d02 0x1da4385c7830e15 0x285632c86809427) (w 0x282e3428a0b049d 0x18dc35287550f11 0x1a9a50bc1c50d4b 0x5fc0e846a78cbe)))))) (q (q (q (q (q (w 0x217413388c49433 0x28760a1825c9437 0x21b250fc4c70615 0x2886430885d08ba) (w 0x1de2511c70b0e41 0x19743424a258ef6 0x218413388e68cbb 0x1b043ba868a8d0b)) (q (w 0x194435846c18232 0x49a328c68f041a 0x1b7417f4a279176 0x240648081269453) (w 0x195e08c86570d25 0x1a4e17f82270dce 0x1ffa515c36d0935 0x13944054a2d859e))) (q (q (w 0x14b42e54a2f89e6 0xa6a519c5271463 0x28de14e8a358046 0x73251cc9e105d9) (w 0x62c2c24a3b8316 0x28fe28b8580947b 0x12624fec9fd05d9 0x1e0c37b4a41897e)) (q (w 0x1c5a521c7210def 0x1c363868a458ef6 0x2462523c5170b9d 0xeca524c90b0aae) (w 0x1be43414a4b8642 0x293e02883b2949b 0x29461d980210759 0x201a529ca1101bd)))) (q (q (q (w 0x13bc45a49e593ca 0x12524f2c9e509e6 0x50c0ea4a5586da 0xcb452cc02714af) (w 0x296e02883b30762 0x297615682ab0ff1 0x18dc17689310f01 0x1ff252fc2bb0f03)) (q (w 0x37a530c2d305a2 0x9da49ec2d3127a 0x201a13bc8fb0d82 0x1b0651788b709d2) (w 0x298e46f84e91021 0x205c532c50f1025 0x29a628788e094cf 0x29ae53384e911ca))) (q (q (w 0x29b640784e911b9 0x29be3f480a91191 0x29c6293852d0b91 0x144539c18903a1) (w 0x7144c880de94eb 0x16742da4a7785ba 0x1ca43c5459d8796 0x942c2851c8f17)) (q (w 0x210422e885294f3 0x23a425688c894f7 0x6c42c24a7d8fd2 0xe3c2d24a7f834e) (w 0x1e0c3a24a818a56 0xac40ba828c8e8b 0x2a160ee82ee9507 0x1723adc76d0eb5))))) (q (q (q (q (w 0x1d5a543c019003e 0x1e0e36787578f06 0x2a2631189db05d5 0x2a2e3ac877b0d71) (w 0x168a546c7690c09 0x8dc14e45a38a56 0x1b3c1754a8f845e 0xbac4e7828a9523)) (q (w 0x2a5608287c29527 0x1a2454bc7730c8d 0x5c454cc1190006 0x2a762a686009537) (w 0x180a54fc5d50c05 0x174c40c4aa188da 0x2a963bd87589547 0x1cd2553c175038d))) (q (q (w 0x206a3acc7590ef6 0x1a8c1764aa39546 0x191c00146a38386 0x174c2df46478c92) (w 0x2aa613a87c28c93 0x1f52555c42309c1 0xa32556c26504ce 0x5d44294aaf939e)) (q (w 0xc342254ab1910e 0x2ace13587b48897 0x1b2255ac3d10615 0xac4311465f8cbe) (w 0x9ac55046c9896a 0x2ade099853c9543 0x1dda28dc5270a35 0x2aee1458ab98d86)))) (q (q (q (w 0x161a55ec2a310f1 0x161a55fc023004a 0x1602560c01f0042 0x13a44024ac38b26) (w 0x13d44054ac589ce 0xdac562cac51146 0x62c0e84ac7935a 0x218427487fe9593)) (q (w 0x2b3610185c09597 0x125450fc4c3143d 0x1c0c3b98688959f 0x13a43fe4ad18232) (w 0x13a44094ad3908a 0x1d543a44ad591c2 0x69c0d581d08e93 0x2b660ac81d095af))) (q (q (w 0x1d1a56dc2030515 0x143c2bb47478ef6 0x2b7e32f828895bb 0x1b74381c7730e05) (w 0x1bbe3b986ee95c3 0x27da571c5d31165 0xdac24e49f78976 0x2b9e0ee87aa95cb)) (q (w 0xd041954ae9909e 0x1142575c453089a 0x1272576c4750642 0x1db439b4aef880a) (w 0x1db64b881468e6f 0xec24b8c3270769 0x12f41854af1803a 0x2bd6214830a95e7))))))) (q (q (q (q (q (q (w 0x2bde1c689c5089a 0x113257cc3210759 0xe2424c4afb8682 0x7d609081f495fb) (w 0xc2a4bec97d08a1 0x97257fc47108ea 0x46c13e4b0183ee 0x2c16211830a9607)) (q (w 0x1122583c4bb15e5 0xf3c4ff43a7874e 0x2c261ea83ac93ff 0x972585c15b028d) (w 0x1ddc3124b0d8eda 0x2a5c36e46618cc2 0x2a6254bc2ff0006 0x17ca100c1f90402))) (q (q (w 0x172a587c6330476 0x85412e4b118a1a 0x2c5610a82a29627 0x14624fac9f50231) (w 0xd0419445198a4e 0x28e651c84fe962f 0x136e26d830509b9 0x172226ec4050899)) (q (w 0x100c24c8b19885a 0x2c761b583ac9637 0x1e5a57dcafb08a5 0x2c8641c8b1f8076) (w 0x2ba2328c6510231 0x13fa591c1d703a2 0x1272592c0db12aa 0x22c06d4afd95fa)))) (q (q (q (w 0x8542e74b2789e6 0x2cae2a1851a9653 0x372596c77b0cfd 0xab4079828b13de) (w 0x174c4b14b2f85ae 0x2cce4b584fe9663 0x121c59aca450f09 0x138c2528b378c6e)) (q (w 0xd4e1a98a969673 0x2cee1a4833f0a91 0x2cf624c80250929 0x2cfe1258a1501bd) (w 0xbaa5a0c2bb05d5 0xa1c2e04a039406 0x198438a4b438aee 0x15342e885fe8cc3))) (q (q (w 0x525a2c5450b92 0x288c2814b47868a 0x2cb438b4b49887a 0x2c424589370e2f) (w 0xfcc1f48a96965b 0xd64054848a87d3 0x8d411d829a9697 0x3744aa8502969b)) (q (w 0x36a5a7c03d0782 0x28425a8c2d7014e 0x2d4e593808b08be 0x2d563c780e70f65) (w 0x122a5abc32708a5 0x2b640ea4b59894a 0x2d6e31e82ca95b3 0x13fa578c02515e1))))) (q (q (q (q (w 0x1bd25aec48913d2 0xc1ad86550d9a 0x2d862cc857e96bf 0x92a5b1c2150b95) (w 0x284406d4b65942a 0x2d9e16d80991423 0x151a5b4c18f1629 0x140a5b5c1410ab6)) (q (w 0x11b427f4b6d877a 0x18dc3c5871096df 0x24da5b8c43d0f17 0x1e1431b4b7392b6) (w 0x2dde25a8b3296eb 0x1ee25bcc4a51665 0x1dec3c24b7b88da 0x1e1631b87798ef2))) (q (q (w 0x1b9c17f4b7d8c3e 0x2dfe08287b88dcf 0x213a5c0c50d0b0d 0x256438c4b838c86) (w 0x276e4ed862492b3 0x14023c4c7890c6d 0x2e161d88721076e 0x1ee25c3c63f109d)) (q (w 0x1ca43884b8988be 0x26416d8b708e23 0xa3c32f878c96e3 0x2ae43124b8b8c6e) (w 0x2d0255cc2b10516 0x1afa5c6c72b0db2 0x92c3c686bf8db6 0x4145994b8f8c6e)))) (q (q (q (w 0x18dc3bc86209723 0x1ca43be86248ef3 0xcac22447278e4e 0x2e4e19683ac8efb) (w 0x51a5cac14704ad 0x36a5cbc257023a 0x1dcc36e4b998132 0x1d8a36ec2ff0e5a)) (q (w 0xbfc2f186e50e3e 0x2e760b0825a9737 0x157c5cfc1410a8d 0x17a410885ca9743) (w 0x1b8637082fe9747 0x152a5d2c3290a89 0x2dd24bcc54512f2 0xa34362c6c50ef6))) (q (q (w 0x2ea611d829c974f 0x161c5d5c01f0761 0x182c12c4bad86de 0x2ebe058828e8c17) (w 0x188a5d8c15f0ac1 0x8442e64bb38ba2 0x2c42454bb58bd2 0x10f451184fc976f)) (q (w 0x1b9637282fe9447 0x17ca5dcc4ef0c6d 0x2eee2e485cf046a 0x21525d5cbab0b09) (w 0x290c2804bbd8c76 0xbfa5dfc03d0742 0x1ca438c4ae195c2 0x2f0605e849c8e33)))))) (q (q (q (q (q (w 0x92a38ac9310e29 0x11c43be49318132 0x2e365c684fe9787 0x21545e2c63b109d) (w 0x2f26013857e978f 0x1b141454bcb8b02 0x25064a082ea8d8b 0x12945dc89690a01)) (q (w 0x18dc59a848892d3 0x25d25dcc0ab166b 0x145c5e44bcd8976 0xc9c2244bc9947e) (w 0x2f4601e80dc979f 0x26fa2f8c52d0be1 0x14b44e149bf8a52 0x17ce29685f29387))) (q (q (w 0x15922b0c5290ac1 0x14ac2d245658a52 0x167e295859e8b4b 0x158a2d0c52b0b41) (w 0x10b458745638a52 0x5e60888178961f 0x178a2a9c5210aa5 0xbd41ae45e38a4a)) (q (w 0xd6e17a835a86bb 0x15520bdc11102f5 0x14942f245558a42 0x178629285e08bcb) (w 0x82a106c1130419 0x44c104420b8226 0x164629185908413 0xff22c7c5230b1d)))) (q (q (q (w 0xbdc1fc43fd85ee 0xfee17b83fa87f3 0x4ea0bbc11102ed 0x43c09c413b821e) (w 0xc7e179831e8273 0x144a18ec2f30639 0x4542884513822a 0x145608a85148a23)) (q (w 0x24da4e5c4e91395 0x138c5ac493789de 0x270616689c096b3 0x2e624dec2cf1379) (w 0x13a44d14b9985b6 0x26ee08989ba9347 0x2d7a13bc83504ed 0x20ec4d84b5f85ea))) (q (q (w 0x274616989d09363 0x2cfa54dc1111535 0x13945a44b3f85b6 0xd4e17a83529693) (w 0x2de25a7c4f5169d 0x13a45a94b7989c6 0xfa617b83e896a7 0x259a272c4e51445)) (q (w 0x138c5ae496789d2 0x25a627489689447 0xa329c6530005 0x192c00146558caa) (w 0x193632680028c97 0x462001c64f0005 0x1a2c08c464f8d12 0x1a2e34681188d13))))) (q (q (q (q (w 0x462346c68f0231 0x1b7c17f41198d22 0xbfe37182fe8d1f 0x19e231bc78d0c6d) (w 0x1d5433446798ef6 0x19c639486708cd3 0x19ca33dc7290cf5 0x1dcc39646738db6)) (q (w 0x1b6e3b986e88d23 0x1a52332c7730cc9 0x1dcc34d46958ee6 0x192e3ba864a8d37) (w 0x1a3a344c7750d11 0x1d9c326468f8eea 0x1a2e3b3868a8c9b 0x1bfa36fc7670dc1))) (q (q (w 0x1d4c00146e18ea6 0x1a363a9868c8007 0x19da17fc75305fd 0x1c7c37946778e3e) (w 0x1ba638f87068dc7 0x1b92329c71f0ca5 0x1b3435046e58e3e 0x1ad636686b48d43)) (q (w 0x144a32ac6cd0ca9 0xbe4288451385f2 0x145617c85148a23 0x1442289c51f0a25) (w 0x147c28a45118a3e 0x1476293851c8a2b 0x2c3a366c15f137d 0x13cc5cc46f38a5a)))) (q (q (q (w 0x1c1e16b89a28dff 0x2cb216ac2d51505 0x8c53c471f89de 0x1cb607a8b4e8e53) (w 0x2dc23a9c0f116a5 0x9444e6475589e6 0x1dce15582ea8ecf 0x27d23bac359166d)) (q (w 0x15444fa477b866e 0x2584367478d8a9e 0x26fe32986b29347 0x10ea53cc3670935) (w 0x2c62509c6031426 0x10942e74a838846 0x293406e4b0f8b96 0x3743fe4b19874a))) (q (q (w 0x25c0498654965b 0xae432b4b3781be 0x18944f9848a969f 0x27ce15884ad0156) (w 0x195a5a9c9a305dd 0x19543844b5d82aa 0x2e661f385cc96e3 0x36a5e9c2731375)) (q (w 0x7dc5884bd592b6 0x25de0fb89769623 0x2945ebc3e70931 0x28943114bd98876) (w 0x2f7636c82ea97b7 0xbaa509c08f1425 0xcb41d94bdf9346 0x16e43114be18042)))))))) (q (q (q (q (q (q (q (w 0xaec4f1862297c7 0x16924f1c5d3095a 0x2f9e2c38be58352 0x2042284be98afe) (w 0x266e0fb899a97d7 0x1d3a509c26b1425 0x68c3a7c58f0dca 0x2fbe39f855297db)) (q (w 0xdac24d4bf18d12 0x10f401a899697e7 0x2fd60128498932f 0xc7a5fbc1f70b79) (w 0x126a376c6550dda 0x2fee1a88bf9814a 0x11325fec3510929 0xab43c04bff87ce))) (q (q (w 0x300e57083fa9803 0x17fc602c1570aa5 0x13541854c0792c6 0x195c3a844d389a6) (w 0x302e08282ea9813 0x1122606cb7f0a05 0x102c2244c0f87ce 0x163e3a6858e9823)) (q (w 0x304e19285590a89 0x151260acb7b10a5 0x145c6094c17864a 0x306e5bf8b329833) (w 0x145c5dd4c1d982a 0x308628b857e983f 0x308e30282290bc5 0x30962f584010b91)))) (q (q (q (w 0x2f1a611cc230bfd 0x15225e3cc1d094a 0x17b42e54c1d864a 0x127c59e8842984f) (w 0x1e1c387843907ce 0xde41cf4c29862a 0x2432a4c2b86fa 0x2f1c6144c2d8746)) (q (w 0x258a614ca7b1082 0x154c08b81570bc6 0x1b9439f87631846 0x30be3c3893f0d1e) (w 0x10e421e807507f9 0x30ce06b87fc9863 0x1d41fe8c2d0e11 0x15c2616c439087a))) (q (q (w 0x2d1428b884d17fa 0x1d1c3c3893f07ce 0xc34428884316ea 0xef41878c2c968b) (w 0x1e1c49f8c0697fb 0x195404987fc980f 0x301c30b8b450876 0x1c0c2898c31062e)) (q (w 0x28a4617873f0e5e 0x211c34786e50dce 0x1bec5fe884b093e 0x20743c3870f12ae) (w 0x12cc5de4317907a 0x1cfc6034317862e 0x30cc1d14b458d1e 0xef41878503087a))))) (q (q (q (q (w 0x215425985d3168a 0x20f442383170c76 0x29ec4208bc710a6 0x1bec3c3870f1852) (w 0x2ef2187c95713be 0x126a187c30f095e 0x2ff605c831786e2 0x30162ff8c050c05)) (q (w 0x3012603c2430411 0x12e2614c68f0e7e 0x20e225cc6df0e3a 0x16fc0fb824304b2) (w 0x213a38ec25f0102 0x1ec1fc430f861e 0x15fa616c5bd0b76 0x3032617c59506ca))) (q (q (w 0x211c2e98b45077a 0x14bc4ab89df107a 0x30362028b3c968b 0x127c4298b4510a2) (w 0x12cc5e38843061e 0x6841764b45895e 0x9bc08c82b90c42 0x13ee40e884709f6)) (q (w 0x143c619c35d073d 0x1c0c27d8c2d0a62 0x1b7c3728a290de2 0x174c2ff85510a9e) (w 0x1b6441e88471662 0x1e1c49f875b0c6e 0x255c37d8b75144a 0x303227dc4af0966)))) (q (q (q (w 0x13ec4254531893e 0x21442198853168a 0x2f1c421830f0a62 0x11fa187c84f177a) (w 0xc3422844fb8682 0xe0c1bc8570968b 0x214c5bd830e977b 0x1c7638e843a861f)) (q (w 0x11225e3c6570e85 0xc3c60d4c0d864a 0x27664ec84fe861f 0x278427f4c1b8c46) (w 0x2b846164c3585d6 0x30e605c8aee986f 0xc3e4298b7b061d 0x161a61dc0bd062d))) (q (q (w 0x30f61b8849b0046 0x30fe2a583430a8d 0x31062f989c3172d 0x862621c23b0be5) (w 0x866151829f0462 0x92a622c6bb01b5 0x9c14f4c4783ee 0x17b410985ca9893)) (q (w 0x313605b829e9897 0x1b3c1774c4f831e 0x314e3c2862298a3 0xc3e18786431089) (w 0x10e262ac2ad0c41 0xf9c21c4c57862a 0x316e2fd862298b3 0x3042187c30f109d)))))) (q (q (q (q (q (w 0x2ffa62ec303064a 0xd4424d4c5f8102 0x318e2048b3c98c3 0xc2a632c21504ad) (w 0x2f92633c4c9098a 0x2f962bf85870722 0x31a6345869d02f1 0x1402635c96b0a01)) (q (w 0x1c9e25a82b10e4e 0x86a636c1450a8d 0x31be12e825b045e 0x31c6192847908a1) (w 0x31ce1fa8093087d 0xc2a63ac5950afd 0x305a63bc47908e6 0xe344924c178aba))) (q (q (w 0xab417549258852 0x31ee15689dc98f3 0x16ea5b0c36516c1 0x17c263ec7870eb6) (w 0xd442464c7f8476 0x315e1f88c569903 0x182c2e5478b8f16 0x320e1c6830a8c17)) (q (w 0xa725fcc49f17f1 0x84c2e64c85842a 0x2e1c1874c878bd2 0x322636e8514861f) (w 0x2e52645c4070b91 0x1a443274b95842a 0x5942b04c8d8a2a 0x323e19385448ac3)))) (q (q (q (w 0x2cb2648c42112e9 0x2945964c93806a 0xd421c83e7093a 0x2cb61d683b1061a) (w 0x1aaa64ac14d13e9 0xd6a355c1e30d12 0x25d2377ca290dde 0xeca64bc42d084a)) (q (w 0xc9c4fc8c998042 0x32761db8c6a9937 0x16f264fcc670935 0xc7a650c5db03f6) (w 0xc7e21d84390022 0x304618183211821 0x13fa648c4291921 0x255c4ef8b7f16f6))) (q (q (w 0xd8463a4b7b908a 0x328e578849a98eb 0x324c4c94ca586d6 0x126c1f380a50872) (w 0x27e24c9c36b12ea 0x174c3114c9386da 0x32a63b584fe994f 0x1362655c3e708a5)) (q (w 0x4bc29c4cad8606 0x26406f4caf8aa2 0x32ce10f89ba9963 0xec265ac4430c25) (w 0x1d8c2f04cb786a2 0xe2457a45e18dca 0x8b420b85e09973 0x32f61b783b09977))))) (q (q (q (q (w 0x179e20085e70b91 0x32ee3128cbb0c3d 0xeb249dc3611275 0xf2c55a4cbf86c2) (w 0x33061e88af8956b 0x24da5c3cb8710a5 0x16242da4cc38132 0x331e1908a50998b)) (q (w 0x2e1a664c231042d 0xe245824b7b96f6 0x2e1e3588208960b 0x323a665c16d0aed) (w 0xedc4a74ccd8aae 0x1c2c4c9494f8bfe 0x140c39587210d0e 0x127c65283b7108a))) (q (q (w 0x264e187883f16f6 0x264c53dc63f14f5 0xf4418583ff1082 0x212465289750796) (w 0x2dec2528843093e 0x2126187883f108a 0x214c64d85d3129d 0x253e6478ccd0a9a)) (q (w 0x17fc616833915c1 0x140c31f88530ba6 0x2dd43908769154a 0x253c425850f12c2) (w 0x12cc257883d108e 0x21544228b7b094a 0xc3c41f8841109a 0x264e6668c14929f)))) (q (q (q (w 0x214c2e98469186d 0x143c5ba8aa50c7e 0x21044a789931096 0x12cc257883d108e) (w 0x20fc4228b7b094a 0x253e4268855061e 0x140c2ff83391851 0x29524c9c7210ed2)) (q (w 0x1c76301871d07ce 0x140c1db836d1659 0x1c743b789df15c3 0x20fc2528843093e) (w 0x1d5c3858929061e 0x12cc29785d31326 0x20f44228b7b095e 0x253c31f8853108e))) (q (q (w 0x213c42a88490a3a 0xce4514471d90a2 0x25c21b85370c8e 0xf9c24c80a517aa) (w 0x185c2de85bb00f6 0xedc59683510ae2 0x1d1c55287370a06 0x1e1c390865d0e22)) (q (w 0x143c4b0895716ea 0x20f4423871d1096 0x12cc257849f103a 0x21145bd84a51086) (w 0x253c426830f107e 0x213c42a88490a3a 0x253c2198a7b10a2 0x211442788490a3a))))))) (q (q (q (q (q (q (w 0x14c43fe885510a2 0x2dec42a84a51086 0x1c445704437908a 0x25844ab87210cba) (w 0xc3c41f84371082 0x211442a84a51086 0x10dc4208b8916f6 0x1084205430f908a)) (q (w 0xc3e5e2830e886f 0x14c62a2834d12f1 0x10ea38ec38f0615 0x2dfc187481d87e2) (w 0xfc421c430f908a 0xc3e5c1830e907f 0x10fa422c5d31405 0xa32423c4870e1a))) (q (q (w 0xc84490484993d6 0x21360fb82569097 0x214610486b50dcd 0x12224a7c089167d) (w 0x145c4bc49938156 0x17cc09085a493d7 0x127c5994a7b8c4e 0x21bc16387dc95c3)) (q (w 0x21aa596c4a5094e 0x2dfe4378b7b8c76 0x2e262c285ab03a1 0x1eea5e2c189053d) (w 0x21ac31f886d08da 0xe0420c8692982b 0x30c0608151033e 0x106631d886e833f)))) (q (q (q (w 0x21aa349c63f10d5 0x268c4ee4c298c86 0x12d45c64c378556 0xaec25a8a38971b) (w 0x18e431e8a209473 0x21b423187ba994b 0x333e13a886c999b 0xa8a668c69310d9)) (q (w 0x3f43dd4cd38316 0x335e28b858699ab 0x21ba4e0c9a31381 0xac43124cd98c7a) (w 0x276e4ed8c7a99b7 0xec266ec46d1665 0x26ea66fc04d07b2 0x1441d84ce180ee))) (q (q (w 0x11b413a8c3499c7 0x33960568654986b 0x339e13782b505d5 0xad417582290c45) (w 0x7640ed864e99d3 0xab45578c7a99d7 0x33b60578652955f 0x33be26784cd0615)) (q (w 0x33c6153826d05d5 0x33ce0ec81db0231 0x33d614f82310545 0x16ea67bc865024d) (w 0x2ec14f4cf98ba6 0x10ac21085c899f7 0x33fe321886099fb 0x1eea680c63f08fd))))) (q (q (q (q (w 0x7b40e84d038116 0x341e0c5829e9a0b 0x33f2684c5ad03a1 0x79c0e84cfd8a2e) (w 0x343602883b49a17 0x742687c421080d 0x5240ea4d118b66 0x16dc5954d1395b2)) (q (w 0x2bce2148af29657 0x74a529c08b14a5 0x4fc2a34d1583da 0x34663858a8c9a2f) (w 0x346e27f89e9090d 0x11ee23d830308f9 0x2f9a23ec2d312ad 0x172a5f3cc210a2e))) (q (q (w 0x15d268ec2130bd2 0x4fc0e64d1f86aa 0x2a427780dc9a43 0x3496191830a9a47) (w 0x7424e4d2793f6 0xeac36089ad088e 0x13a440b4d29958a 0x1b3c3ab85c111ca)) (q (w 0x9f431f8ae905d2 0xa7c15282cb0236 0x97c11781f70436 0x2b2c535825b04ba) (w 0x319c1f381330b0e 0x1274569851b143e 0x740288aef0936 0x29b431a801f009a)))) (q (q (q (w 0xeac1908129135a 0x1b04562832714c6 0x18ec40a43ab9a52 0xc9c00e83b49597) (w 0x2aea694cac50d82 0x2aee2e6862503ee 0x34ae56283d91029 0x34ac562804d0761)) (q (w 0x34b624e89ac9a57 0x1262697ca1f0931 0x34aa698c30b0852 0x34ae56289ad06da) (w 0x125a699c1290389 0xeb41da8925003a 0x2b145368d3586da 0x34de3608449135a))) (q (q (w 0x2b4c3bf865f05a9 0x16cc55181d10d92 0xf9454188170c7e 0x741c688010616) (w 0x29457880bd0046 0x29b463387d91a5a 0x206c695880b135a 0xc84297851915aa)) (q (w 0x29543608ac51a6e 0x26b41b689ad158a 0x1d642dd46c9958a 0x18fc1d58aa30a7a) (w 0x1014535881707ce 0x14bc4e383b1061a 0xffc190830b06c6 0x29b44d686c10d92)))))) (q (q (q (q (q (w 0x1da44b24759958a 0xdb41d649658eae 0x1d6455a8ac5135a 0x1b241ff8ac514da) (w 0x34ca364c6c1135a 0x1b2440a47598d4e 0x271e1c78bac8d93 0x1b0453683210616)) (q (w 0x34ae5638ac50afe 0xe3c5408cc10615 0x161c0d48d2b163a 0x10141ff851b0afe) (w 0x26b456286c114da 0x24942244d2d958e 0x2aea58ec975163a 0x200428d85890562))) (q (q (w 0x8c05e85870b0a 0x18d41c6830b192e 0x2b1c24e80a5093e 0x2c741908c670fb2) (w 0x26b456289750d82 0x34b424e8af114da 0x2b1440d86c9158e 0x2b3a364c52f135a)) (q (w 0xed255dcb1d0642 0x146c2c38d2b003e 0x2b1c55d840507fe 0x26b456286c114da) (w 0x1b2656586c89577 0x2c761858cc11029 0x34ae562836d1359 0x27e424d838d1639)))) (q (q (q (w 0x34ac4d68d2914da 0x2b1436488110d82 0x34a669a8bce963b 0x20441938b1d07fe) (w 0x2b143608a6d0d92 0xc9c69446c9935a 0x26b456286c114da 0x34a62da88e2963b)) (q (w 0x1254695c38d15e1 0x2b14699c35f15fa 0x162455c4d39935a 0x8c05e858510f2) (w 0x173405287e903ee 0x2bbc474849f098a 0x2b1c55d8975192e 0xc2c4d68b1d0c6a))) (q (q (w 0x2b1469b83211a72 0x1b242748a6d0d82 0x14645418a549573 0x29b469c830b1572) (w 0x34dc1908b1d135a 0x1fa255cc6c1158a 0x127c26286230562 0x34e631f88e2992f)) (q (w 0x1fa269dc6c909d2 0x2940538497098a 0x7f42a88ad09a7b 0xa2c29b8c2d02e6) (w 0x197c3998757051a 0x1fa43bf87770562 0x28bc31a84c5192e 0x20ac46d89ad0902))))) (q (q (q (q (w 0x174c20686c909d2 0x34f469d88e714aa 0x2b3c4748bc110f2 0x29b456a8a6b06da) (w 0xc3458e8a63135a 0x1b045628d370642 0x1b242748ab911ca 0x161c011849c8e67)) (q (w 0x146c4d68733158e 0xc2a399cb1d1572 0x34dc19087331a66 0x1b044d68ac514da) (w 0x28be0dc85728e67 0x238a55cc6a70385 0xffc1858ac50796 0x29b44d686c10e66))) (q (q (w 0x2b1465186c909d2 0xc844d34ac7935a 0x26b43608ac5158e 0xc2c1e888e2934f) (w 0x2b141b689a687a3 0x2aec69649a7935a 0x5d40fb8abc9577 0x2a940e385c102da)) (q (w 0x14e439d87350d4e 0x124447283e70c6a 0x2aec5358ad5134e 0x1ccc20286c909d2) (w 0x1cd653186c1135a 0x15340e281d71a51 0xe4439d87350d4e 0x144185853d15a6)))) (q (q (q (w 0xc3419080350756 0x2aec53583ad0762 0x29b431a89f914c6 0x101436484e9158a) (w 0x269c24786c107fe 0xf421d5c9ad0e66 0x1ccc1ff89a7071a 0xeac53689ad0d82)) (q (w 0xeae36484e9158a 0xd041e8cafd1a61 0xb2a360c453089a 0x1cce0d586c98462) (w 0x320a39aca0705dd 0x1cee24e849b0846 0x8d410b49a7867e 0x344a4d6c5cf0b92))) (q (q (w 0x25f41d94a078046 0x298e2c6862092fb 0x173a4eac2ad13a9 0x8d42e74a6b880a) (w 0x2a62536c4050b92 0x85c2e74abb832e 0x86255ec40514da 0x50c12d4ac58312)) (q (w 0x1cd61328734958f 0x15142a5815f0289 0x2b4e5c0853c95a3 0x2b5615580ff13b9) (w 0x238c58ec3d90f45 0xe442d24b8183ba 0x325e1a685489907 0xec2694c3270a95))))))))) (q (q (q (q (q (q (q (q (w 0xc2a4d3c3b5134e 0xc9c5684d2d864a 0x34ce1f385c09a63 0x4740ad821b04b1) (w 0x2a6269bcc6f028e 0x16ea69dc135025a 0x1a6c3274d3d8a1e 0x35061c683e49a7f)) (q (w 0x7026a1caa50b7d 0x80c1244d458d4e 0x14a464788ec9a8f 0x25f45ab4d498a4e) (w 0x25fa4bec32712e2 0x2a62220c4210882 0x15226a5c2f90a3e 0xd0c2284d4d864e))) (q (q (w 0xc945684d4f869a 0x31fe3198c7e9aa3 0xf426a9c1b10b49 0xf46229844d064a) (w 0x331a6aac32508a1 0xab41764d57938a 0x108c24d4d5983ba 0x32da6adcbc10812)) (q (w 0x108c2044cb7876e 0x357609988de8813 0x357e18584031a5d 0x23622abc5570a8d) (w 0x4a45804d618ba6 0x358e1a1832c9603 0xcb26b2c6430755 0x143c2de432d8682)))) (q (q (q (w 0x16041c585869acf 0xfc02387929ad3 0x201401d879c9ad7 0xc541d14d6b9ad6) (w 0x35be023895c9adb 0x10ea6aecd5d10c1 0xaec3f44d718132 0x201405387e29ae7)) (q (w 0x29c3f94d7590e6 0x1fa26bbc883102a 0x165c2c04d79814e 0x241418a83a49af7) (w 0x354c14f4d7d915a 0x18da6a9cd690b02 0x35fe1568adf95be 0x36060bb86530d3d))) (q (q (w 0xa7c6c1c01d03a1 0x203c093817d1b0b 0x28b61698a2c9b0f 0x124624884230815) (w 0x270a6c4c80f024d 0x180a4e1c5cb161e 0x30fc1944ca99952 0x363628b854a9b17)) (q (w 0xa6a6c7c5170a8d 0x56c0e64d91846e 0x108c2034d9382c2 0x365e2cd85809b2b) (w 0x36660be8ad7053d 0x72a6c8c22f1b21 0x22b26cdc16102b6 0x129c3fc4d9d8782))))) (q (q (q (q (w 0x153c6444d9f894a 0x1fdc23687b29913 0x235c23687c49b43 0x369632188829b47) (w 0x1bdc1d04da790f2 0x195c39885129b53 0x1cc618683a48a27 0x367c3f384b511b1)) (q (w 0x36ae57188ae9b3f 0x175c41b878d1215 0x32a26d6c5210ba6 0xc5442d4daf8c6a) (w 0x36ce28788669b63 0x1f726dac02115dd 0x62c2c34db7859e 0x2e662e88b989b73))) (q (q (w 0x36ee180830309bd 0x113253ecd9f14f9 0xf741854dbd813a 0x79c6c443db87b6) (w 0x4846c343dd83d6 0x36fe0d881ad0236 0xa6c15181ab1b05 0x35ea6e1c2151b83)) (q (w 0xc041f14dc58302 0x11b43da43e187c2 0x364c00f81d287c7 0x33ea6e3c16102b6) (w 0x1cc6034cfb858e 0x1bec1d04c07843e 0x3726276835912ae 0x1ed26e5c03503a1)))) (q (q (q (w 0x373e3ff8dcd84ca 0x2e4264ac3771929 0x374627b83ab059e 0x122a6e9c1050f69) (w 0x2ec24c4dd586b2 0x5a41a685649baf 0x5d42b946118c22 0x376e25288089bb3)) (q (w 0x1ed26eec3cb197d 0x25126efc7d901fa 0x85a6f0c34d0682 0x145c4e34de38282) (w 0x151a6f2c36f1842 0xa940694de78abe 0x2ac1448de98fb2 0x20ec5ba8b8b13da))) (q (q (w 0x63401180191002 0xdbc2c3816d031e 0x100c213880913ca 0x145c58781f71506) (w 0x156c6f1854693cb 0x2f9c0d4818f1b12 0x37ae28b8c210b0e 0x37b635f81291379)) (q (w 0x6cc0d880d30fb1 0x206c2c485a513e6 0x27ce2b28c6c8367 0x17bc2f5836f1bd5) (w 0xc2c58789e50b92 0x203c19383231bca 0x5a412d45eb8a2e 0x37961b8840693cb)))))) (q (q (q (q (q (w 0x37942e486271775 0x16044078303064a 0x31b2313c517004e 0x6cc4008dbf042a) (w 0x16046c48d7b0aca 0x35a41858b0f1506 0x37a20d9c517101e 0x1ddc30f8621095a)) (q (w 0x50409f894d12c2 0x46c2d2855b0a8e 0x17442f784310366 0x100461285c91036) (w 0x13b400d80250652 0xc2c54183711012 0x16046b485890c4e 0x145c4078351004e))) (q (q (w 0x37aa0d9c5eb100a 0x100461285c90bde 0x17be28b8305161e 0x844313c9c304b1) (w 0x379608e856518da 0x85c0a089e50a8d 0x37942f98d890b96 0x16542cc8bbb088e)) (q (w 0x63c19485ef0616 0x6a42f5880f031a 0x145c0d985871842 0x35ac0eb80608bdf) (w 0x202a4f2c1c70382 0x37a640a8de58c86 0x1ff441d86a513c9 0x2b040c6818f0032)))) (q (q (q (w 0xcfc0d9858702da 0xc942f58a01068a 0x145c2f78c3f0252 0x17ae2318a128367) (w 0x20522f7c25b042d 0x6ce0d987fd8c7e 0x27962ca85590615 0x27942b2830117cd)) (q (w 0x172c58785e90bda 0x30845688d890422 0x203c013818d030e 0x251428b854b02be) (w 0x169c40a45ed8366 0x17b42c081b3128a 0xdac1d841b38a2e 0xf5c02783b08b4f))) (q (q (w 0x4141328b528bdb 0x143c4b787889403 0x284e1f8884692df 0x37ae44384630f79) (w 0x262a1a4c3490ac9 0x117c473498b88ba 0x22da4c5c98b0faa 0xf9c2e7497392e6)) (q (w 0x262c4b988c49bdf 0x37c61ac891292e7 0x37ce3e0845f113d 0x37d622483430ef9) (w 0x95a6fbc01f0399 0x37dc0e94df98436 0xf541ef8d6a9bef 0x37ee0d9881687bf))))) (q (q (q (q (w 0x34426fec08f0f69 0x29f2688caf10046 0x1bd26ffc49f0932 0x41c4054e018d42) (w 0x2f6a4d9c9b30f26 0x2de45ba896305c6 0x11c42d42e3894a 0x340e681885c97b7)) (q (w 0x343a579c47515e5 0x10b463f4d0f8886 0x2ec62948bb098ff 0x35c25dbc4ef176d) (w 0x13ac40e4d7189e6 0x6060c08d0a903b 0x2d2a394c5270e51 0x13d45e84b4b89da))) (q (q (w 0x268627789a097a3 0x31ca62bc4ed18ad 0xb346784c7389e6 0x32c62798cb099e3) (w 0x352a23ec4e908f9 0x14ac4f24d0b822a 0x2eee5388bba93cb 0x1782601c2f71805)) (q (w 0xbd437745e18a4a 0x1e2e276878a8ddf 0x3562557c2cd155d 0x4446c04d4b85a2) (w 0x28e60808a389ab3 0x1a8a423c4eb108d 0xb3460046a385a2 0x1cd616787349803)))) (q (q (q (w 0x34ea6bfc2cd1afd 0x14843c64d3b821e 0x294e2798a528f1b 0x36b2500c2cf1401) (w 0x13cc59b4d818baa 0xb5e16b89a0966f 0x304241fc4eb107d 0xb6c65849a188f2)) (q (w 0x1dd627687749963 0x284a61ac1051869 0x199c02444eb89d6 0x17cc2e54a138c9a) (w 0x2243de45f3961e 0x380e24f84989b5b 0x14e2702c3291289 0xdac4d34e078a1e))) (q (q (w 0x22cc1e087b09c13 0x1e441e087e29c17 0x2f2e2958bca9c1b 0x383e45983151215) (w 0x1142708c23104b1 0x8c6c14e138656 0x151c61f85649c2b 0x357c50f8a789c2f)) (q (w 0x357e2e3851a94f3 0x169270cc31307d1 0x49a70dc5811ad2 0x362c2a54e1d91fa) (w 0x387e1b789849b17 0x230c710c5d3118d 0x38961ac85769c47 0x52713c18b1b09))))))) (q (q (q (q (q (q (w 0x1b341d9434f869e 0x8544e146cd83a6 0x17cc0a085189c53 0x16ea715c21518ca) (w 0x118c3da4e2d87e2 0x38c62678afe9c5f 0x38ce5ca815918c9 0x49a71ac527024d)) (q (w 0x10942f84e37841e 0x24642e989149c73 0x1b2e34686ca9c77 0xa7a71ec5d310d9) (w 0x333442e4e3f804a 0x390620285c8999b 0x126a721c0870ca9 0xdc45e04e458176))) (q (q (w 0xa7c1618e369c8f 0x83c14c4e498546 0x8452b4e4b857e 0x28f42c08dc30a36) (w 0xb34400818b1b7e 0x7341ee88149b7f 0xf761ee8a609b87 0xb34400818914c1)) (q (w 0x114c1a08af49c9b 0x1ff413e4af5889a 0xf7440a4e4f846e 0xb3440081211b0e) (w 0xa6a6c3ce4f14c2 0x298416688010312 0x394e00e8a569ca3 0x393c6c38e371ca1)))) (q (q (q (w 0x361e1668801101e 0x732727c2c51b11 0x29840b0815b1c9a 0x17c26c3ca2d1b0e) (w 0x392a2f8c215041e 0x4f46e14e4b816e 0x206c1608e4e9ca3 0xb3405b88009c9f)) (q (w 0x12242c486609cab 0x173428c83e7147a 0x3ec17846618b96 0x1dfc36c87b504ea) (w 0x2d343308817194e 0x37046c18d8903ae 0x1ff440c8635095a 0x39543ec80a5054a))) (q (q (w 0xa8c05e8809004a 0x50c09e82cd1002 0x361c516825714c2 0x95c530813d1c9e) (w 0x28b46c382cd1002 0x18d6560898685e3 0x203c1628e511c6d 0x20041788a2d041e)) (q (w 0x83c1654661859a 0xbc41078dc28eff 0x361e1668801145a 0x1ddc65384b51bd1) (w 0x1f6453385bd0eae 0x38dc72488111b7e 0x2a8c6c3813d0286 0x206440786611036))))) (q (q (q (q (w 0xa4c0fb82a50ffa 0x28b41788215102e 0xbc653082cd1002 0x198670d81ad0b01) (w 0x20541ee8d8314c1 0xbc414d829f041e 0xbc651682cd1002 0x95a1eec7fd1031)) (q (w 0x393417847fd8286 0x361e1f38e0285e3 0x36fe00f80270761 0x96412d81411c6d) (w 0x1e163c28ca69b87 0x2e662448b990c45 0x255c4b087190eee 0x380e6c385be9bd3))) (q (q (w 0x204a726c3151009 0x92a0d9c8170366 0x364c71a4e4f8406 0x9ec71a4e519b22) (w 0xb0414e4e5584f2 0x2ea65d48b629caf 0x39664ab86fb0749 0x396e011802715dd)) (q (w 0xeb272ec6430fa1 0x49a72fc449091e 0x229c0934e6191e2 0x399641d830e9cc7) (w 0xb5c733c0a70fcd 0xd644644e6981ba 0x2c47334e6b9146 0x26404487c29ccf)))) (q (q (q (w 0x215c0ba88689cdb 0x21e466e87bc9cdf 0x33743e94e718756 0x351a66ec3ab11ca) (w 0x22c43a4d47859a 0x340a739c7bd1002 0x2243e64d039cda 0xb5a73ac1331cdb)) (q (w 0x39de16681c31322 0x49a73cc8dd024d 0xec73b4e7b91da 0x35166a286369cef) (w 0x2482360c4050d81 0x24821a6c343069a 0x37d273ec33f068e 0x2a0c490853f06da))) (q (q (w 0x2bbc1a6830b1972 0xd36202849915fa 0xbb258cc4f51631 0x11c1d24cb983ba) (w 0x2641264df5862a 0x3a0655d81c09cff 0xa8a362c2cd0d89 0x2f40c785871abe)) (q (w 0x17445884d5f9782 0x1cdc30089bd0a72 0x365a588c93f0cb2 0x181c5b14d97830a) (w 0x5b40e046079c52 0x3bc3e34e83853e 0x3a1e1ec85b49d0b 0x3a2613280ef05d5)))))) (q (q (q (q (q (w 0x19862c085ab0cc1 0x228a745c2790139 0xcf42a94e8d808e 0x3a4616982f09d1f) (w 0x7ca749c2dd05e1 0x58c0f94e9582c2 0x2d4a0f9c06300be 0x8542e64b5384ce)) (q (w 0x2c0e0908b029d2f 0x342424c8490915 0xec06e4e99893e 0x5d473b4e9b8162) (w 0x3a7632188c09cef 0x3a7e74e83ab12c1 0x7642f9821d1a15 0x1cc00481f703b6))) (q (q (w 0x9344de81c1038e 0x143442e8a1b0266 0x2e5c2f94ea18bea 0x35fc43a4b979386) (w 0x3a845cb81f7042a 0xeac31b86a70d7e 0x231c2fa82d11d3a 0x14bc0db856f0a1a)) (q (w 0x26f25cbc50f1186 0x190c4b94e9d8d7e 0x18642fd8bde9d43 0x35945c887c29d47) (w 0x1452752c643116e 0x1e3434885ff0ba6 0x177c4b14ea78c9e 0x12cc2578ea704de)))) (q (q (q (w 0x1e1c49f8ea11d4a 0x223416881db03b2 0x359446288271172 0x18ec4638643116e) (w 0x1b342bd8e869d4b 0xf6402781d10762 0x388c5b188748d9b 0xbac30082ad0ba2)) (q (w 0x18dc3c386d9127e 0x3a1e31d88c71aca 0x7dc2e885cb1c45 0x1afc49f89bd0c02) (w 0x359431d86370f0e 0x174c2ef8c8c9d53 0xab47138874991b 0x3aae31d88c7054a))) (q (q (w 0x188c31281a11919 0x3abe0d086209d5b 0x302a750cea11181 0x18143e187710db2) (w 0x22dc462855104e6 0x3ac60eb8eab0c86 0x302a759c4af0dc9 0x2cc46444eb584ea)) (q (w 0xef436e4c898c0a 0x1b342e9889f0a2a 0x77c0d0879f0c42 0x9bc1738ea712da) (w 0x3ab425984af1912 0x2dd43c38a25127e 0x209c45c888d1d62 0x190c45b8d65118a))))) (q (q (q (q (w 0x3a944208eab118e 0x3a4445f863b03ae 0xbb228ac8c11d42 0x3aac31b86d9152a) (w 0x1b3632188b71aca 0x1e7c43a81071801 0x1b3433081ed0316 0x22dc6b288bf0a1a)) (q (w 0x230431d88c70c86 0x263471146cd8a2a 0xba4300816d054a 0x24fc42e88750382) (w 0x3aa44e0865b0db2 0x35943c486370f0e 0x1544139863b118e 0x2304462850d025a))) (q (q (w 0x4b636688410a2a 0x1f0a36ec2b5169d 0x22dc46287c39d6a 0x2ec74149c18c86) (w 0xb8c2ff88b50a66 0xab415c8875191a 0x28e43f289c1054a 0x196c36c893f1d42)) (q (w 0x4b43c486370f0e 0x209c45c86cd1082 0x190c45b8d65118a 0x1454460863b118e) (w 0x1b643e1412d9d22 0x186430042e38c6e 0x19840d88d848a2b 0x1b360c585811c36)))) (q (q (q (w 0x27062e88b631c45 0xbba51cc24910b9 0x2314554caa9152a 0x1f0a5a7c643116e) (w 0x32547544c89855a 0x186c42e857518d6 0x3a1c23284691d46 0x22e444686050c02)) (q (w 0x1d2432188b7104e 0x339c3c3893f0f12 0x18dc36c82eb033a 0x32366b2863b118e) (w 0x162430e8c9d0b69 0x12cc3c6461d9aca 0x32564b68c6b08ca 0x227c2d183011725))) (q (q (w 0x32541db83c10b6a 0x78c30e857506a2 0x15342a8868b0d5a 0x36140b6817d191a) (w 0x339c17582a5033a 0x22e444681b7152a 0x1d242b3852f104e 0x322443a81d70f12)) (q (w 0x231c6b286370db2 0x230432188b70c76 0x21740998ea88b47 0x24fc31d86011382) (w 0x28e24e0cd650f0e 0x5b414d898d03ee 0xb9430e8b970aea 0x153429987c3054a)))))))) (q (q (q (q (q (q (q (w 0x21d42d188411382 0x190c45b88c51912 0x75c35f87890e92 0x231c31b86d9169e) (w 0x230c4608d650c76 0xb96286812d0a1e 0x6846bf8ce10519 0xf140f145338ad6)) (q (w 0x46435686e502ea 0x7dc6bf81950d16 0x17ec25985cb0a06 0x188431285d10bba) (w 0x18dc32f850d0a66 0x2dd4512895713be 0x9bc170827304ce 0x8c5a642e785ce))) (q (q (w 0x8542f98ba90a67 0x286c173887516c6 0x18dc36c8b4f05ca 0x18ec6b288b7118e) (w 0x22e444688c10c86 0x230c462850d104e 0x2d32096c12d0a1e 0x2d8c10a85f30312)) (q (w 0x4b6748812c85cb 0xb9e25984af0dcd 0x4b42d1c63f1181 0x1ab61b88586825b) (w 0x2d324e0c17b0381 0x2d8c10a85f3031e 0x2d3e2348b6c9473 0x1b3a5b6c4b31d65)))) (q (q (q (w 0x11a42a94b939d3e 0x1f0c45b4b978c02 0x168c46288c10c86 0x37e2644c2ad0f87) (w 0x177c2894c8d8b6e 0x322443a45138ba6 0x2e4c3e14c899726 0x190c55488b68f87)) (q (w 0x2e4c2d188c51182 0x2e4e2ad8d169553 0x2e5a64ac1891b09 0x195c3b489630e86) (w 0x21040ed89610a26 0x190c6b288b7192a 0x2aa40eb82e11182 0xad415c85a3118a))) (q (q (w 0x22e464487c3054a 0x4e2096c12d104e 0x18ec46045a3801e 0x201a096c12d118e) (w 0x1cc1064b979a06 0x4b6748812c9913 0x37da64ac1891b81 0x274c0a18e1702ca)) (q (w 0x338603c8c02993b 0x22d43f280bb17e5 0x2fce24f84a5096a 0xb9c44f83331865) (w 0x140425284b317e6 0x22fc45c888d0a06 0x6340e846f58dea 0x31926e0cac11867))))) (q (q (q (q (w 0x3a0e12f8a1b0286 0x2862539c04b14e5 0x1d242b94a198096 0x3a7e02881d09d0f) (w 0x2d1c0304ea1831a 0x3a8e1b88d5e968f 0x21360a1825f1099 0x18fc4628d6505c5)) (q (w 0x18ec4638875055a 0xb8e4608643116e 0x25843bb8c5b1665 0x2d3c32b82e71d4b) (w 0x25843908ce705d6 0x2aa40eb8ea09d4f 0xf044b488b49d53 0x1e7c40385171abe))) (q (q (w 0x227c5398dc10042 0x231c0c581d11d52 0x2a5455481d70c76 0x230432188b705c6) (w 0x286c28c82e48f3f 0x258436782eb1d06 0x18ec31f8d650f3e 0x190c45b82e3152a)) (q (w 0x3a9454842e59182 0x1b3c753479f92c2 0x2ec5154a1b92c2 0x227c45a87e51523) (w 0x286c24f84a5096a 0x21040ed81d90f3e 0x209c45c888d05ca 0x231431d88c71aca)))) (q (q (q (w 0xb8c54a8aa90c7e 0xb964608643116e 0x35945f989731665 0x190c45b8a950c7e) (w 0x2304171863b118e 0x1b942328b328f3f 0x227c5a783b916da 0x1c8437c86f50f3e)) (q (w 0x359444689610f12 0xb8c54a863f118a 0x195c6798643116e 0x22fc755884103b6) (w 0xae445c8aa903ae 0x231c17282b5104e 0x187237ac8c10c76 0x25843b48619153a))) (q (q (w 0x6e4124461d9aca 0xa6c420885d03ee 0x15cc0b68d85131a 0x1e2435f87490c3a) (w 0xa9417086f50c6e 0x231c6b2812d05ca 0x75c31f88c50c76 0x22dc1718a951552)) (q (w 0x462096c8c10c86 0x2df45b6860102aa 0x258430e84690ed2 0xad415c82e112c6) (w 0x2a540968e230f86 0x22e44468aa903ae 0x190c45b8d65104e 0x18fc462863b118e)))))) (q (q (q (q (q (w 0xdb41d8412d9182 0x3a4409642e3809a 0x2c0c0c48e50825b 0x1bd609f8de685cb) (w 0x2f7a2c7c68b0b1d 0x1612345c4e901ee 0x2c3c203479f86c2 0xf0463547c38b9e)) (q (w 0x28945228b988fcb 0x217601a81d29083 0x72a54acb6d0231 0x25432341cb8252) (w 0x73e0b681ce953b 0x1a40048337152d 0x14043118381083e 0x30406e80db09fe))) (q (q (w 0x19744ef87770186 0xa2c36386c30cf6 0xb3415880a7096a 0x300c244406989d2) (w 0x2aa638b8b4a8703 0x1792581c4a71325 0xb3456d45e58826 0x249c6a083b095b7)) (q (w 0x256e4ad8bd09733 0x14e429e83350aa9 0x3506056864697e7 0x24454e4d5f8c9e) (w 0x370623484fc953b 0x2b7e166817515bd 0x17026f3c6910a21 0x16f22f2c5bd0bca)))) (q (q (q (w 0x1cbc08c85110bae 0x3a9602086529d07 0x21020b7c16f0381 0x362a753c4a50162) (w 0x8c4d34d8b8a2e 0x33ca754c5871582 0x28247534eab96da 0x1612504c2cd0162)) (q (w 0x32ca753c1a5035a 0xb34146828900ee 0x3ab60a18df69967 0x1e02758c50f0b81) (w 0x127c6354eb3854a 0x2e7e0b48b9e9d6f 0x178a613c211184d 0x178e3008605082e))) (q (q (w 0x1642604cc090b21 0x3c6a04eb986f6 0x11c0e380dd12ba 0x1e2432d89570cba) (w 0x1d0c5f94ebb859a 0x95a75fc6571d7b 0xb5a760c231046e 0x3a946794ec3808e)) (q (w 0x1fd42e987f89d8b 0x3b2613387dc9d8f 0x235a4dfc9bf0419 0x462765c91f094a) (w 0x6246264ecd99da 0x193433a80b4989b 0x37c4c881c69d9f 0x3b4e3298cf29da3))))) (q (q (q (q (w 0x3b5617982f7087d 0x4a40de81d3061d 0x26fa76bc1d7006a 0x18da4dfc11300ee) (w 0x7841774ab99572 0x2645b286fe9db3 0xaf636582bc96cb 0x34a365c05115b1)) (q (w 0x12943114edb8032 0x3b7e01d89d69dbb 0x3b3a770c2610c9d 0x77476f4ee38086) (w 0x3b966ce87aa9dbf 0x1522592c0a91649 0x75c3c04ee78abe 0x3bae21685f09dd3))) (q (q (w 0x2282776c03d12b9 0x13fc28184a50782 0x314e2528c529ddf 0x1eea5edcbdb0ffd) (w 0x37f2667caad199e 0x1ee26fec4331a06 0x11c06f47b985a2 0x1e7e2cc879e9de3)) (q (w 0x10d638c84350911 0x285a5afc37916bd 0x10454b4a178266 0x348c1fb840f06ee) (w 0xcdc34384890916 0x31ac31b8b33148a 0x3bce05484a716ea 0x3bd60f781f1024d)))) (q (q (q (w 0x23bc44a882f1de5 0x2f5277bc90f0fe2 0x10d65998957086a 0x10ea592c4a71649) (w 0x2ccc5ea87110906 0x29c447c448392ae 0x77401f86a29df3 0x1ec425287a09df7)) (q (w 0x376e6ed881a9dfb 0x3bfe3f982bb1231 0x3c063f980a911a5 0x113a4b4c3c112d1) (w 0x1dd444a444f8e62 0x96a398c2f7111e 0x1a1c69147598eb2 0x3c1613986dc9e07))) (q (q (w 0x31aa783c0b10869 0x2043ac4f099c16 0x1b123acc95d0c6e 0x5046fc4f0b83ee) (w 0x3c361988c309bf3 0x2e9c32e81bb05ad 0x2c415689571802 0x3c4632e847c9e1f)) (q (w 0x3c4406e82851571 0x149429085fe9573 0x9cc15481189e23 0x96a789c6e504de) (w 0x70a78ac12904be 0x3c541774f17850a 0x99c5ef4f15838a 0x217a78cc8190ffe))))))) (q (q (q (q (q (q (w 0x348a78dc8b50132 0xdfc5f64f1d8cba 0x122a5f6c61f0c46 0x31ac5228f1f86ee) (w 0x395a790c4a316ea 0xb9a791c1271c6e 0x8d40934f258dba 0x3c9e0588856846b)) (q (w 0x3c1a794c1dd1ced 0x3cae46b891f094a 0x2ae2558cab11221 0x3b4a55cc0f705a6) (w 0x26a796c8f3112e 0x2a74675409b8cda 0x3741428eba8cdb 0x11f455c865d19d6))) (q (q (w 0xa9c02380f705a6 0x33b40498bd49573 0x4ea75dc0411d4a 0x3c3a797cceb0d2a) (w 0x165c0da4f0f85a6 0x151a019c033030a 0x80c362459782b6 0x193433a80b29e63)) (q (w 0x41c3c840b380f2 0xef46e046758202 0x3cce252890a9b83 0x3cd6133845d0c09) (w 0x362279bc3150a79 0x1fda6c4c2c3057e 0x99c4584ec99d92 0x99c70e4f3990b6)))) (q (q (q (w 0xb444fe4cf799ee 0x3cee3a6859093fb 0x3cf622d83bd12d9 0x27d279fc101186d) (w 0x3d064658829111e 0x20c4479889713e9 0x3d1601a80629e87 0x3d1e48984a511a1)) (q (w 0x4d41f5c3eb152d 0x25bc21c8355077a 0x11746fa8d6d18e6 0x1c3c3c486f9062a) (w 0x3c8437343558f0e 0x10406b80d90caa 0x10ec70c843c9e93 0x1b9c2a78c229c33))) (q (q (w 0x3aec32a84a10ec6 0x35c0498b791666 0x1da422e80411c32 0x35e3c3870f12c2) (w 0x2ccc27e80d51e3d 0x1c8452280d70946 0x35622e896116ea 0x2d2a06bc175175d)) (q (w 0x6940934763894e 0x308e0998e06975f 0x1d8c0758f030e35 0x5160a28e169c33) (w 0x1fdc40c80a705a9 0x243275dc887123e 0x206a781c88302ea 0x200278fc88905ae))))) (q (q (q (q (w 0x2d427a5c873008e 0x39c3f44f4d81d6 0x3d3e08287d081cf 0x120a6e9c0f71ba5) (w 0x1f52241c45f0116 0x3ac3d94f518116 0x49a6efcddf01e2 0xc544824f5391ea)) (q (w 0x1f0423688b09eab 0x220c76188d29eaf 0x3d6e23688869eb3 0xf043d7846d0f1d) (w 0x3d7627f85011eae 0x3d7e66b81a91841 0x3d863eb846d123d 0x1fda7adcf5b0f79))) (q (q (w 0x12d44594f63896a 0x12947054f658fc6 0x1fca7b3c50309fe 0x3d827b4c919096a) (w 0x247a7b5cf5d094a 0x3dac7b34f639ec6 0x3db604587ce9ed7 0x1fe445980471a45)) (q (w 0x13dc49a84fe9edf 0x1f4407e87f29ee3 0x344217807e9ee7 0x2da428c40cd819a) (w 0x2f543878bd8885f 0x265a5ecc08b0f0e 0x265e3c3895d0e1e 0x265a5ecc49f17b1)))) (q (q (q (w 0x2cca4cbc96d076e 0x2f6622f80f117b2 0x3dd640e8a0f126d 0x35d251cc5171471) (w 0x3dde06f80db008e 0x3bba7bcca810b09 0x3dac77e88d91b46 0x3c7c46c4f7b9eba)) (q (w 0x222405888d89e3f 0x3d6c7a68da09efb 0x3e0629884509eff 0xec3d080b10f31) (w 0x3dda7c1c0df01b6 0x3aec4884f779d26 0x3e1605c84969d77 0x1eb645783c10f59))) (q (q (w 0x23ec48f80690fed 0x3e1e443889b106a 0x3e2648c8b311229 0x3e2e4578b311165) (w 0x3e061938d491f01 0x3e3644481751225 0x25e41a48c9318b9 0xc9c6a48c8f0a62)) (q (w 0x14bc7c043498a5e 0x324e08e8df898bb 0x3e2a6fcc5d30c41 0x14a42a24f819ade) (w 0x3e267c489169f17 0x36a639083c11b51 0x161a7c7c32708a1 0x25845464f91831e)))))) (q (q (q (q (q (w 0x3d2c05888a0951b 0x3a4c06f80db008e 0x113427d84529f27 0x1f7c054887689f7) (w 0x3e5e25287849f2b 0x24544868e3b1acd 0x3e6669d8d449acf 0x234a77bcef711a1)) (q (w 0x23cc48a87f31de6 0x1d627cdc8971062 0x5942a347598076 0x27240e14f9d8282) (w 0x382c25a8e0c9393 0x3682706cb3312da 0x38347ae8f61096a 0x3d764b087210cea))) (q (q (w 0x3e7e3e8845f1181 0x221a7b9cf731665 0xd2c00a4fa19ce2 0x2de21a5c05d00c6) (w 0x1c847bd4fa3859a 0xd3e0b5834e9f4b 0x28621a6c5290699 0x8fc6fe4a1983ca)) (q (w 0xa2e166828a9bfb 0xa3a146c2cd0519 0xb34144428f859a 0x26be16689ae8513) (w 0x2c0a6b6c4f11ad9 0x13a47a64b0389c6 0x13c62788df49e9b 0x3a225d4c20f1751)))) (q (q (q (w 0x139c5a74df5859e 0x2a161688a84969f 0x3842019c1ef0065 0x148c3a741ef846e) (w 0x144e08a85128e9f 0x2122708c2cd1cd1 0xb7474d4849859a 0x163e291858e9cd3)) (q (w 0x2d9a5b2c2db16c9 0xb6450b4b6789e6 0x3a260798ede942f 0x2e2a604c5231811) (w 0x13a46224b8b859a 0x2d4e1678b5289d3 0x802034c0eb00d1 0x138c59242018226))) (q (q (w 0x311627a8d6e964b 0x30da5d3c2cd174d 0x4747154c37859a 0x38ae2768e589adf) (w 0x3c624adc4f512b5 0x138c5044e5985e2 0x3a6e2718ef29413 0x344276fc5170b91)) (q (w 0xb6c73f4d1180a2 0x393e1668e4e9cff 0x24c2273c4e71b81 0xb0c019493185b6) (w 0x13b62768dd48067 0x39a2289c5250a25 0xb3406b4dc189de 0x1a2e169868a81af))))) (q (q (q (q (w 0x2c92271c4e318a5 0x4045c64b2581d6 0x311616e8c44971b 0xe82629c0eb1d35) (w 0x359c4824dd58782 0x20fc4464d67922e 0x49a734c2f31132 0x393440841a98352)) (q (w 0x3a6e07687909c9b 0x1fca5aacb550f69 0x3a6a779c81501ca 0x223274dcb5501ca) (w 0x6c470d4f199daa 0x28ee09e8a3a9c37 0x21e27d3c1431c2d 0x2e1a43ac87508ba))) (q (q (w 0x174c3eb4b878006 0x242c707896e9f53 0x3eae48e88c71226 0x19d43d180e71015) (w 0x21e45bb87de81cf 0x11744634fad9112 0x3bcc3e84faf91d2 0x39607287e89de7)) (q (w 0x1fa25f5c30d17d5 0x3e1c4734fb19b42 0x3ece200877c9f0f 0x323c694815f0691) (w 0x3ed6053828a8693 0x30341854fb78562 0x2ffe22a8bfe981b 0x1f7c3cc803b1a45)))) (q (q (q (w 0x2a0c5dd4d2390ee 0x4ea7dcc405167a 0x1a244dd86970002 0x148c6ec40018226) (w 0x8840a680010a3e 0x35c14681c7033a 0x1d1c32d8175135e 0x2c433f868313da)) (q (w 0x26c64d888128003 0x2d543ec80f90f25 0x117447140f99d36 0x221a5aac9171182) (w 0x2d1429b487590ea 0x1f3c5a8850f0102 0x11547d887b50fa6 0x1704580853c9d37))) (q (q (w 0x113422883e7061a 0x348e69188009603 0x3de61b78f791979 0x37da7ddc50f1601) (w 0x360c6da4fbd827a 0x30ca6dace5b03a2 0x22c3e84c338096 0x184016810a9f7f)) (q (w 0x5740a3406580ca 0x3f0608287bc828f 0x14647e1cba90be5 0x2c4a7e2c21516d2) (w 0x19123b6c2150eda 0x6b45404fc789ee 0x1440e885850762 0x1e020d6c18d06de)))))))))) (q (q (q (q (q (q (w 0xb9c5b686dd19e6 0xa9414c4fc99666 0x12944ec8edc9f97 0xbac156888493b3) (w 0x327a7e6c5fb0ba6 0x18cc24d4fcf8172 0x14640138b630f86 0x18ce5b4829d0546)) (q (w 0x3f4614f82c51e45 0x31927e9c25503a9 0x74093813d1b36 0x263415182c1058a) (w 0x18ca6cdc2150312 0x60c7914633842a 0x314c3e94f239fa2 0x1efc3da87b30f8a))) (q (q (w 0xc2a629c7c90f6e 0x1a8a7e8c32113f6 0xa8c14e816d054a 0x3f5e05b87d89fab) (w 0x24543a3848515b9 0x8545ba8b9117aa 0xa7c14e890d02da 0x2c943f982c7189e)) (q (w 0x153c3734fd991a6 0x2a3432a84a30942 0x3f6404180871722 0x23cc44b883111a6) (w 0x127c5c84fd984ea 0x1a2a7edc0270936 0x3f6c14f8fdd854a 0x1f4413a88151fb2)))) (q (q (q (w 0x3f1c74884f7126a 0x11c1aa4fd9920a 0x20449a8b2486ab 0x1fcc4698f9b0eda) (w 0x13dc05b80bd102a 0x3d3c7488fd9061e 0x20445b988ce964b 0x13465e4f9b90fe)) (q (w 0x3f6e226812c9fb3 0x3e627efc45508ba 0x88403982a91e5a 0x243478180d7051a) (w 0x197c47988971062 0x3cb644180b10c6e 0x3f641db893512a5 0x22b402087ab1e5a))) (q (q (w 0x3d645b987071b82 0x220c18784f711a6 0x255c32e89610e42 0x71c29a83a4926b) (w 0x3c0c4568577008e 0xd441b8836d121a 0x3cfc0dd8ba68a6b 0x3e663f980dd0556)) (q (w 0x14d424d84cb1aee 0x1a9c3a38815126a 0x18dc5ba865d0df6 0x3f1c441830f12ae) (w 0x14d64828b251d22 0x254c18584011fbd 0x161c1db83d30a36 0x3cb47ec8e1f1276))))) (q (q (q (q (w 0x20402088ad0f56 0x2f5406e8f591b82 0x23d418788d3102a 0x7401280a51106) (w 0x19744b087210046 0x205249ac90512ae 0x197449a80b91f32 0x294441830f12ae)) (q (w 0x3d3c5928e910a6a 0x2047bf87b48a6b 0x3d6c49b8da2926b 0x2d0a592c0810f6a) (w 0x10143e787d30a1e 0x12641a8837107ce 0x3d6c2658bd50936 0x197404089350f6a))) (q (q (w 0x2dd4552874712ae 0xfec20684fa9687 0x2403a86550e12 0xf9c343893705ae) (w 0x13dc27f8a230e56 0x634356440d8162 0x2045ea87b49447 0x3d6613a89629e5b)) (q (w 0x12627bfc0f71009 0x4143d94f998996 0x13dc5aa8b329fc3 0x3f960eb8df69fc7) (w 0x3c8c152813d0f02 0x1f427f3c189053e 0x3d6625c841b1eb2 0x225c599896d06fa)))) (q (q (q (w 0x25843908b4f11e6 0x11b45a18b549fd3 0x126c1b688ad1fd2 0x24dc6bb88d30996) (w 0x13dc04080db16a2 0x255c32e88150c2a 0xf140244b439106 0x193437386671e7a)) (q (w 0x199e00480930caa 0x33c454682a90f19 0x258436782751d6a 0x1e0478982ee9fd3) (w 0x25843678057078a 0x12847f487d080af 0x3c4e44b88311666 0x5e43c6856f0a6d))) (q (q (w 0x1b1414782a9054e 0x11442468073061a 0x1b9c1f3869f0caa 0x11a45aa8fdf0dca) (w 0x24789845508ca 0x2c43838f211e27 0x6dc27b88d316e6 0x197447988971062)) (q (w 0x18dc32f89570e32 0x3f9c44187870e6e 0x1cc3234feb91ea 0x3743628a290012) (w 0x35dc1558f4d0962 0x23cc44b88310fe6 0x220c4ab865d102a 0x12c405f8f588963)))))) (q (q (q (q (w 0x126c1b688ad169e 0x2ccc4b6849f06fa 0x258439088f3112e 0x288c48644b18902) (w 0x146c48a8b010a1e 0x12c422a8b550d82 0x1cdc7f38b431fd6 0x13dc5ba8787154a)) (q (w 0x205448288f50c2a 0x12c67e38e910a6a 0x1cdc04084551f75 0x2f54599890d154a) (w 0x3f8c2c38b750f0e 0x366c4c7851b122a 0x3a447e380b7017a 0x205448288f50a6a))) (q (q (w 0x12c40118025014a 0x20478987069687 0x197438c865f0e6e 0x18dc3c38bd51e42) (w 0x20c40db84f712ae 0x234c44188f3112e 0x2a62789c0a5102a 0x9bc1398073032a)) (q (w 0x3cfc34586c5174e 0x3c4c05c87f30556 0x2f5432e80dd0012 0x3a445a1888312ae) (w 0x23cc44b88310a6a 0x12c40528815120a 0x46400486528963 0x12c67a784b08a6b)))) (q (q (w 0x24e25a1c23301a5 0x13fc040872b0d0e 0x221c44d8835081a 0x2e12206c81911ae) (w 0x122418589e706c6 0x11441f384010642 0x32dc2744939889a 0x115449c80810e3e)) (q (w 0x2c416688fd081a 0x103646b88871032 0x1222241c4830fa9 0x255c38c8b3317fe) (w 0xe3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,390663100894647685971235939760735902752782),(1,1805979736741134342),(25,8892389092256384262289),(43,90552084902871517989027970119736193336190298560274447),(50,8265078190511127380104),(52,2535548817783202240660741470543901),(77,118477903405421912725274630),(89,205517995937372218446829543430),(102,6936786507619185672332),(106,90553363783714587061738571911579047778409317337915407),(107,94904624852840169098043423),(114,8264843959342521901081),(115,123155772473377),(124,10470162465),(140,14905419600110310195234),(150,1753174),(156,10847144907794660253702),(157,10847144912192706764806),(162,74962256293718160368320680),(163,126455515504777),(183,91276187042908412123127846),(187,1342104577880981547),(188,1342130966160048171),(189,1342130966965354539),(192,1085496714558021774),(207,212523165492200682788326650029407069528578917757329434),(212,1067478468093370536),(214,1135039063264977071),(217,127001244287006),(229,792729753094307879),(231,792729752825872427),(247,103916131229846),(249,594274089419844137426158207116),(250,1080963428250878096),(256,247607957310063223078939590662),(260,11289668611578937106450),(261,11289920813158069854226),(262,11289920815357093109778),(268,1089973926376063130),(282,1103507265045233832),(315,614054529363309102598229131288),(324,1414163272303001642),(325,1414163272303001626),(326,1414163272302936090),(327,1414162721943142426),(350,2515266397298923014271456770277404),(362,94905289007684416478355482),(363,10551947470165694996494),(369,120410483581073),(370,1117017514708508847),(371,123315045737123898500644930),(376,516126),(383,14794739153262386675778),(391,95663820357678),(395,129207382007962),(398,12027664488512367419398),(399,6937391252185562137352696987500616),(406,126458401571015),(420,74962330121229603585056975),(421,6494010606653822582924),(422,1094502817254269082),(423,1908873),(425,2028466290842674116885172300431366),(426,90553455172172494527156610262309212282533650985402399),(429,1486246156383649867),(430,1486246157188956235),(448,3858184104722370473047683692431122950143557650),(467,7969961829225159319755),(469,1835103),(486,1026937277300465809),(488,69823878784448976383066262),(493,1026944424327389329),(494,983070),(495,1085491219280551951),(496,1080987069898670224),(497,66526963769374),(500,247615514129579597174357114886),(501,19109680895795185690677187267669409798),(508,12470404365078758055954),(509,12470512451469814947858),(510,12470512453668838203410),(516,133055739773139),(518,185597830888919595902838504020571985149103912805646368),(524,132503365976118),(535,8966153572544257908890),(538,1967626492090249233019705156165658),(539,133055538471123),(544,8412692696942356586638),(549,972895731106103367),(551,6774859662704140318266040957616142),(573,136354476007638),(574,28723388447),(577,5030334716634962279820907998609439),(584,133055739748507),(600,74962256289190917146681438),(603,2028478672963555933725056765018140),(604,2515266406971510306941989988876316),(617,1139536064882999453),(621,1135030266232520860),(622,1094495120471548054),(625,4612208489316584243260),(626,29319845722928921377816598),(627,12987052816778924777545),(628,240188175866973202366140203030),(629,34760011924705551143452694),(630,12765628834750780792858),(632,100949106358957323512569887),(637,9150593985088197378198),(648,194620672491619),(649,37783396502000237560561704),(650,113643639274789055085649976),(652,15705358563),(653,16242229475),(654,16242262243),(664,74962256293719262833090758),(665,134702725243035),(666,2028404384168011861222355860865039),(681,1621353597059530792),(682,1621361843598065704),(683,1121528813870399654),(688,1080992019110232241),(689,1117020816129196200),(690,1117024664621220008),(711,32947139636544433371283490),(712,1639378441399271468),(715,1044962122311082153),(718,8892375592454766067885),(719,1135039063399416012),(720,1135039063399415980),(721,10847144907794660253719),(722,1135039063399170220),(723,1058466322915647630),(752,297140974714950986839901093940),(753,931043344219167655751412285492),(754,921139219441970303187357696050),(755,1121529913046393045),(757,36574286111353832382849049),(758,1013423729169260689),(759,6863017556719449718934),(760,9298262511619103187123),(761,9298276039463032750258),(771,9298253512116429856951),(773,75264598406563314047271062),(776,131957033476281),(782,40046563386632417214437304985979387936),(787,76171477315281164491440278),(793,76473524244190692732493978),(794,1058470169796796582),(795,28991799358),(803,1751936541212688390),(804,13651153631026661179442),(805,1769950939722170374),(806,1787965338231652358),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,1823994135250616326),(810,1842008533760098310),(811,15089887040847405711394),(812,3449143),(813,3481903),(814,3514655),(815,3547451),(816,1135036313881682090),(818,3186959),(819,613070808950964261389394465736163590547505966663692640271),(820,3481873),(822,2028404385075001414378051304939543),(824,3514649),(825,3547417),(826,85771571437601),(827,3318043),(828,3416349),(829,3514653),(830,3121439),(834,1117015865104793657),(835,3547423),(836,14499591230488700059682),(837,53330340937759),(838,14794739135668052885538),(839,14499591248083033849922),(840,3187043),(841,16711598134),(842,3186983),(845,3186987),(848,3350827),(849,2213825487468602064910),(850,20334755902),(851,3547439),(853,247603725700719154157431570448),(854,129207784661162),(855,3186995),(858,3350835),(859,3383607),(861,10588867999156358742048),(863,3547447),(864,8966144560948835467414),(865,3383611),(866,423371354281492506),(868,1135011021960085660),(869,113811198918825),(870,9298240006267967332527),(876,3547457),(877,3187015),(878,15089999657227509891106),(879,14647165200672710262850),(880,3285329),(881,3318091),(882,14942313105852063088706),(883,15052993570294320398402),(884,3318099),(886,252563344724350999822212415494),(887,32040223946947669793529928),(889,136355885326525),(890,1121523315976298665),(891,3383631),(892,3481935),(893,3514703),(895,10551929453568162258970),(897,3187027),(899,10551974509357457203214),(901,3383639),(902,2842967),(903,3449175),(904,3514711),(906,2842945),(907,2842911),(908,3514715),(910,1067478470241165512),(911,4361089476116814283152941304250394),(915,309517654397566396361548759069),(916,133056746512539),(918,29319698108430187871027217),(920,8634058061797673951294),(921,1135011021960126620),(922,2029358041783033077782),(923,3449191),(924,3481959),(925,8412701700842472407194),(930,3383659),(931,3416427),(932,3481963),(935,32947139672586426409041964),(937,29319661174409643805589529),(938,396364600662482975),(939,3383667),(940,3732416481538330180594455690862609),(941,3449203),(945,104576031436796394391986205),(947,102266997989527),(949,3088737),(950,8966153550553756844182),(953,11806195462790361382941),(954,3948017612972844769342),(956,4612208495364099522620),(957,16617155289764583561958767352223170594),(958,8486475169637500305608),(959,76169300347255247863120028),(960,423372453860212768),(961,3039553),(962,37783396492988639789695036),(963,28186492990),(964,28454928446),(965,34760417753075723381891134),(966,2454431560583041301546289728946210),(975,1139539912234213546),(982,8929151952371149709393),(988,11677458456),(993,1094498968896454834),(1010,29319919527915215470723089),(1022,1040432681274720431),(1038,12618090910408166268950),(1053,12483674175),(1055,12618090910408166268998),(1056,8458366497383650343857979038072858),(1058,309521584070535899066608844832),(1059,27808651550416138681237526),(1060,232760536037143348928926007322),(1061,8966104026902922125513),(1062,1040432130981044275),(1064,16617053857906804222975521130776256530),(1070,96768768655375),(1082,9150593984536695742522),(1152,1135006073687965820),(1168,1094495120471548102),(1169,16107118649),(1170,125359158403281),(1171,113813011112078),(1172,3383583),(1173,2629919),(1174,97019765291200619829477398),(1175,1117019166458298457),(1176,11437373169657520209951),(1177,1292567181942718496),(1178,5801383221124669966193394193211416),(1179,10551947470165694996502),(1181,1058459725644046478),(1182,28411823012470417455759374),(1183,3449209),(1184,1697891148406128672),(1185,8264979067335235330075),(1186,1094503917638443206),(1187,16980508768),(1188,16980377696),(1189,3383599),(1190,12215238719),(1191,232749654376493142173167067150),(1192,299616551934922587820161171488),(1193,1585320401054597151),(1194,2892063),(1195,28723363902),(1196,23287545918),(1197,2914864804417272758289),(1198,3468267126628559273998),(1199,27716730939),(1200,27716730942),(1201,4464634535077439062072),(1202,1670901989993283609),(1203,240186966941153587736965496854),(1204,309514329630133963354976542737),(1205,23690199102),(1206,3579091737048506679328),(1207,34760565381074805980643366),(1208,1040449725315760270),(1209,136354475982937),(1210,1058466873409683663),(1211,100615380738099),(1212,74962256293719262832951494),(1213,1094495670428688586),(1214,8523422700980246069390),(1215,8412692695292820635790),(1216,1360113478899384334),(1217,1026937277166215368),(1218,1035945575932575886),(1219,1058448728514674830),(1220,91277699689437103546294314),(1221,136354474958935),(1222,1094478076094898346),(1223,1080983767806124125),(1224,2482463),(1225,104575551798932480008347677),(1226,131951864815675),(1227,4198698976736520921278424522416150),(1228,16980066362),(1229,101167351095319),(1230,108205613165563492789141574),(1231,12483739711),(1232,9187568539678377894089),(1233,21542715454),(1234,1080956830509482038),(1235,8412701699742960402574),(1236,120960977592518),(1237,1040440377856114857),(1238,1094498968359354550),(1239,11142315338119512449038),(1240,91282533294896190184472590),(1241,15033565217),(1242,117655865139289),(1243,7637848342013284106256),(1244,8043712770668483002454),(1245,282280554095039643588122443794),(1246,1396182408629731366),(1247,34456821090472030252523526),(1248,6126025544605040431963892701560870),(1249,9298276039463032791218),(1250,118211527385238),(1251,1067482319471370445),(1252,1906700021816972425492386522808334),(1253,10551974489564368805902),(1254,102266998014131),(1255,2629947),(1256,37782510797050629058805791),(1257,1044962122311065775),(1258,1085490661941551163),(1259,28411970586423007132172302),(1260,309520072249205631669158510624),(1261,37782916774041237999452192),(1262,1441184870067208224),(1263,3514721),(1264,2892097),(1265,309521584070549409864685453341),(1266,8892398125847945208020),(1267,3383643),(1268,2892123),(1269,614091710584585833374241325254),(1270,3416379),(1271,2580767),(1272,86322065391674),(1273,614090803558139179633424580776),(1274,2028448957264014187371642338213922),(1275,8412728729038447321295),(1276,1040449725382910154),(1277,1139531116141191322),(1278,2213825487468333629454),(1279,1026944424327389391),(1280,436900844592824345),(1281,36574286084318489246892064),(1282,2629943),(1283,1035927981598662798),(1284,8458542304514273450104985848602655),(1285,10588710351726105116694),(1286,10588710352276196474902),(1287,2810143),(1288,1906764406486890646808698917437462),(1289,193138595101796551330933891078),(1290,2547999),(1291,3800452647788931833870),(1292,11745468561),(1293,11419330872861255715732745375888058031412900806688),(1294,1040432131183337622),(1295,1139536064883155144),(1296,9150593984536427307062),(1297,129207784661167),(1298,3416445),(1299,963869287847886934),(1300,14315123807345938333762),(1301,120960977592474),(1302,1491007),(1303,109411771653782901061181479),(1304,133606032556210),(1305,16309330098),(1306,103366643826843),(1307,12617998514),(1308,76171477315286115515064503),(1309,8670811988390934077609),(1310,1062978718233223343),(1311,1094504467595583658),(1312,1139534415481421978),(1313,2892111),(1314,3416411),(1315,1094503917571162290),(1316,1135044010932404326),(1317,968388282987126926),(1318,2744607),(1319,114363102445743),(1320,13960339654),(1321,217903743633626957657296543758),(1322,120960977617103),(1323,1040432130981970062),(1324,1040443126635159694),(1325,7896143326083057901743),(1326,138548934582331),(1327,4612109390880442679325),(1328,1425471),(1329,14020088509751536091181),(1330,1053905541636317214),(1331,1089999759597133854),(1332,8634085096041432768608),(1333,1094498968963571890),(1334,1094498968963571893),(1335,8265123215508995563547),(1336,16309330130),(1337,102816149790865),(1338,113812004274351),(1339,232747236229651964539936358414),(1340,9335147001365508194458),(1341,9150688574425945243852),(1342,1135030266030686301),(1343,129206173802669),(1344,1135039063399211180),(1345,133605831188693),(1346,1441182670238515217),(1347,792727553399988360),(1348,37783211921947516931080224),(1349,3039543),(1350,4464580491881910616120),(1351,102816753819802),(1352,990912328437817501),(1353,18740564079058765050282010),(1354,20771215915288153484462606280588328994),(1355,247613398103517356855681761286),(1356,247607957051759260403119570950),(1357,2170465435547780508135207559380998),(1358,14351864157160289329175),(1359,13872496542212319518776),(1360,13872496542762679066649),(1361,1135043453391888414),(1362,3416435),(1363,91277847263391892178780174),(1364,86744375574962615928217629),(1365,9298167940976341516444),(1366,16643465271),(1367,4611951757196500664346),(1368,9150639005139001606187),(1369,66524279136286),(1370,1085492868750647503),(1371,13208332681418425950255),(1372,16617317573799608729162561489792679967),(1373,2028404386888390116774549011972102),(1374,8966135553749580988598),(1375,15772434587),(1376,15772434575),(1377,1139543212648317098),(1378,1089973926376104090),(1379,1040432681274695830),(1380,1058448728581857422),(1381,2072606),(1382,13651108582383788974135),(1383,9335079442422691348680),(1384,1040455772025569454),(1385,108207531735044544755449894),(1386,1441184319573041169),(1387,103915594293390),(1388,96218677321870),(1389,11585073225236054728730),(1390,13355960682153647882282),(1391,3948026603128125538351),(1392,8153897781426429345824),(1393,9298086821201158496334),(1394,1058466323049865370),(1395,131951059410991),(1396,131953073455153),(1397,1035946125889749142),(1398,1013428127551529110),(1399,1094495120404332698),(1400,13960339611),(1401,8412728729038447386839),(1402,8412710711340798935190),(1403,8412710711340798976150),(1404,968388282987135177),(1405,118211594494102),(1406,120410617782426),(1407,1026944424662982860),(1408,7505377983709173572520184189345890),(1409,12765583798204147130397),(1410,1026942225236975816),(1411,1026944424931451080),(1412,1085491219147604166),(1413,126456253759655),(1414,1035928531555958934),(1415,133605831123122),(1416,1042418959786412277014991396902),(1417,1094477526070509718),(1418,1094477526070542490),(1419,119311374598343),(1420,195616893917576365164294520846),(1421,1094498968963555482),(1422,8892339564757392293904),(1423,6715263390866586460175),(1424,6715398548333900587023),(1425,1080957378722119729),(1426,5801383230797183327754849827946520),(1427,86441406115155582617075737),(1428,1094498968359362743),(1429,124807925784691),(1430,57128644878783260614418486),(1431,309513421755047010233657466894),(1432,37783396492988639521259576),(1433,3579091739248066805792),(1434,3468402267056396288026),(1435,8296213655892576266989453028089870),(1436,4612122917624525439038),(1437,127007620407462),(1438,14765744338),(1439,232749654376493142173167042574),(1440,11806479191216153165853),(1441,66497856869826268782346380),(1442,118761685434439),(1443,62871485216827956612153484),(1444,29319698144468883111936022),(1445,104576031414278396255133725),(1446,134702725243050),(1447,12987052816778052313120),(1448,86441664356061815668711446),(1449,544987235649716256),(1450,1117024664017354841),(1451,1040449725517127830),(1452,12765709902292852490266),(1453,1013413832088191132),(1454,123616539322239865447612450),(1455,32039965665507388009103366),(1456,1139539913509396685),(1457,1099011914909311159),(1458,26296202859679909463449626),(1459,26599578080272879938953242),(1460,1094503914618151066),(1461,1085494518957400233),(1462,122408351372412926619615298),(1463,106389936675054052161355801),(1464,1526756559844163590),(1465,28413114347620815381717014),(1466,27918057534),(1467,37782510954694209008042013),(1468,4612122917624927993888),(1469,16980033590),(1470,4612208495364099768382),(1471,12214829110),(1472,8265082711149895884847),(1473,15100919854),(1475,163425616602537183590800834566),(1476,8892389100502855794830),(1477,423370803921633306),(1478,37782510954694209008238621),(1479,3468267139824309649430),(1480,3579091739248066805785),(1481,1085494518957334697),(1482,73450729886136926427529384),(1483,117659958689815),(1484,72543814313632103021019278),(1485,2515308503280075497729613917339700),(1486,824256049930616982),(1487,1040455771153162409),(1488,1121523315976364201),(1489,1121529913046130869),(1490,8560329705974331457736),(1491,423371354281426970),(1492,8966135536155247419546),(1493,1062978718636040394),(1494,129207784571087),(1495,1026919682966642856),(1496,1080992019110232231),(1497,1711502556964552764),(1498,1121529911972389045),(1499,12765561280205473407007),(1500,28413151371725998391779357),(1501,9298276039463033012434),(1502,1630361895557636173),(1503,1967626492089843368627883596832785),(1504,120410617757883),(1505,69521536631065378811396296),(1506,103366643802266),(1507,13318999609771288756258),(1508,133606502392039),(1509,15772459234),(1510,8670983144970466771151),(1511,1040450275608510671),(1512,86441110967250403264249873),(1513,2454453842596057850413397265711122),(1514,3468267126628559306774),(1515,120960977158227),(1516,66192267715637444857815065),(1517,927841582420713487),(1518,1950092727538876448),(1519,423372453860278304),(1520,8486466158589753516232),(1521,114852565067372739238002739),(1522,9298240006267967611082),(1523,76171292834334579537576138),(1524,9298240006267967471818),(1525,118761684787223),(1526,63140865388218089759925032312006836290),(1527,1765468785135386664),(1528,259998239548003133278107533346),(1529,108816532174561988472799270),(1530,120960977617099),(1531,1666430276203339874),(1532,120410079993883),(1533,120960976511003),(1534,129207382007965),(1536,563001634427633696),(1537,282280555275775397087943393298),(1538,113652309244507546731610184),(1539,1378133375638200343),(1540,37480722140563735033741346),(1541,11806353090426855424025),(1542,69823878770938177635631308),(1543,118761685827667),(1544,8929206035155875651785),(1545,1085494518957662409),(1546,100062068416566),(1547,1121523315976626377),(1548,8966203116541158547657),(1549,309520072249205632218914324512),(1550,1044962121573015718),(1551,623996742166823858302160109778),(1552,1094504467595583690),(1553,108203104088588605979025455),(1554,1139544311555875029),(1555,1139544311555612853),(1556,15100985398),(1557,12322848430735546228806),(1558,916177787583101432530488442964),(1559,1085496717980950733),(1560,6937420966373282454330931436748870),(1561,129204428857489),(1562,36573585135081778856820761),(1563,423370803787333661),(1564,1094495120404332701),(1565,129207382007995),(1566,129207784669403),(1567,127008761258150),(1568,623996742240588306150480822446),(1569,1135043461982617789),(1570,355810211233259542),(1571,11437787504121840328726),(1572,111613048217754),(1573,1139544311555645621),(1574,103366643802269),(1575,129205234262173),(1576,1855517135095595040),(1577,73148055569716074779107352),(1578,1711436585663037499),(1579,103367400792108542938767439),(1580,12618523257621661278278),(1581,114852565094394337404878905),(1582,74962256293718162583183510),(1583,118761684885527),(1584,120960977158219),(1585,1089992070801309908),(1586,1094477526137757862),(1587,1026942225773822109),(1588,262473513392659557448776220706),(1589,3579091739247529934880),(1590,8560329705972183711912),(1591,1089973376687325334),(1592,1121523315238314134),(1593,12618090908207934595091),(1594,1085496717980852429),(1595,1121521666105204940),(1596,11806479191216354689056),(1597,1441220604195110944),(1598,4280162592940142247998),(1599,134706416558269),(1600,12766061181414520012826),(1601,1135039063399309484),(1602,1094478076094898330),(1603,1121529911972421813),(1604,11289920815357093109783),(1605,9003105606939157643476),(1606,6863017558368784269427),(1607,1044962122311327951),(1608,1058466323519676623),(1609,8929264565456276480169),(1610,102816284008621),(1611,1040450824424702118),(1612,114363102486726),(1613,127008023118031),(1614,9150666051479267631279),(1615,8412701696994047139994),(1616,13651153627726985224245),(1617,990912328505090250),(1618,1139528365683449910),(1619,14020088512500852293692),(1620,299616551934922590019721297952),(1621,118210788769875),(1622,8265136760399987286172),(1623,13208413748962376736809),(1624,10551929453568162258958),(1625,52174511276858908223245567086349860904),(1626,75264635327071961598066839),(1628,11806195463339513217041),(1629,517249969341432039186687935647780430217282),(1630,129206576603278),(1631,1058460275534569670),(1632,1085485721589465289),(1633,86441553801713007995387935),(1634,1085495067505197165),(1635,118211460325577),(1636,103916332564659),(1637,1630397080533745738),(1638,1117010367546597430),(1639,16644489273),(1640,12214796342),(1641,1058448728716075162),(1642,819708462119526429),(1643,1094503917571096746),(1644,123707272953910),(1645,14020088505352482938909),(1646,73148276773028320197984288),(1647,132505044336785),(1648,282280555275775397087943393307),(1649,114363102478511),(1650,123615100291544634567647238),(1651,11806479223652149010464),(1652,114859759342597480827494432),(1653,14315123789751940145186),(1654,122407096840658888262115334),(1655,1026944424931295389),(1656,1441184319908610073),(1657,14905419600110645796898),(1658,102816485294234),(1659,9150404814659709632569),(1660,13651153631026661310546),(1661,1139531114798727325),(1662,1094503917571219669),(1663,132503365746742),(1664,1085490670062960840),(1665,117659958239255),(1666,1085463728873414798),(1667,1058449279075868826),(1668,8892398111550401233038),(1669,3652689537967054798854),(1670,113813011087535),(1671,119861331779735),(1672,132505044115611),(1673,1035927981598785678),(1674,1085463728604979342),(1675,1044962122311000233),(1676,1544801199621603384),(1677,240188780772735502628699062304),(1678,1121529913046163637),(1679,13355929156954645700650),(1680,1040428282691272873),(1681,5801308944722312811832458984415264),(1682,8523422699330979070151),(1683,626467483757186866425871523994),(1684,1040455773166624934),(1685,121509928083611),(1686,8523422700980582056135),(1687,9335079442422691332250),(1688,8523413693780991590574),(1689,1666447868322136114),(1690,8412701705241055846598),(1691,8929260061856581927062),(1692,16711942240),(1693,255045873673483133110347685906),(1694,13651113095330943262802),(1695,11031603344631304355874),(1696,117570471193471488694116358),(1697,1878064824006098994),(1698,3468267135425726201894),(1699,11437499272096421175334),(1700,125908511481958),(1701,11806479189566281744401),(1702,1044962121573064870),(1703,128107534688406),(1704,8523413693780588937390),(1705,76171182131347188388020378),(1706,1040450275608436886),(1707,118211393167510),(1708,19949416053143706691321862),(1709,8929210537655118815386),(1710,8486511180284925698087),(1711,16616688732437931716369072554770653190),(1712,9298140864396686942298),(1713,128108541427911),(1714,1974367),(1715,916151800548492188690220367922),(1716,129207784546474),(1717,113259361722383),(1718,12322888959833724805134),(1719,623996742166819330510323900585),(1720,12617969311018801094687),(1721,1008892086827352125),(1722,927843788289327131),(1723,131953878859803),(1724,8264843959344266731547),(1725,1085496717980573866),(1726,827016490278240968495615000590),(1727,563001634427650090),(1728,5111736709112615321188628100038700),(1729,96768768688283),(1730,846779546095444138),(1731,120406858768467),(1732,851283145185796126),(1733,8966176092743230144678),(1734,1094503917571063974),(1735,1094503917638443174),(1736,102816753819818),(1737,101716571013289),(1738,121510666354899),(1739,1139539913509134509),(1740,842269349196808334),(1741,9335147001363360571567),(1742,1080977166776803345),(1743,1135026963334570077),(1744,1116978476005138460),(1745,1117012560865607769),(1746,15101018170),(1747,12483035194),(1748,106691282672723124969152526),(1749,9298248997517256466510),(1750,837701420219359255),(1751,299616551934913580619765579808),(1752,7600878270131204579382),(1753,8486321992267675230262),(1754,1094495120404119727),(1755,100066027626524),(1756,1058470170803527855),(1757,1135028616763613340),(1758,118761685926070),(1759,13960339627),(1760,86441553675605619815735313),(1761,69823878640316744065187990),(1762,1085496717980590253),(1763,12416573609),(1764,3948013103325701980174),(1765,96768768688143),(1766,3825655838),(1767,12214280222),(1768,436899747295846425),(1769,794657),(1770,100948885029553636389298190),(1771,990912328639144093),(1772,13355929156955920621615),(1773,1135026959375114270),(1774,1085496716705767622),(1775,10469777441),(1776,1094503917571219657),(1777,8523233530552564129959),(1778,16174022686),(1779,213862125977699),(1780,4929066278123741773621262914387994),(1781,1116994968142667834),(1782,1950150455992967218),(1783,133605830836307),(1784,9298212923638247186507),(1785,963883576465236046),(1786,1441184869798633497),(1787,11812593830),(1788,14020088512500852424764),(1789,129208119345182),(1790,5838921751),(1791,9298167934925336166493),(1792,2711851),(1793,111833718681875605451677746),(1794,73450914556265487358607560),(1795,13208386729564038815782),(1796,8670996655768945770638),(1797,9298086833846011830353),(1798,5111677298569826587672578735194144),(1799,9298194954321929101383),(1800,708167594684214036332414230542),(1801,8486475169637231820950),(1802,11812593819),(1803,9150666051479267508390),(1804,264948488215860273458540945422),(1805,76171182140359338062487722),(1806,1116991675178483832),(1807,1058472370632253582),(1808,9298122849998177460310),(1809,9298249001915302977622),(1810,13355924648408021327914),(1811,1058449279075877039),(1812,76171477315281164759933111),(1813,3357663246472329019406),(1814,13651113095330339184727),(1815,66526426882078),(1816,8412728729038313152669),(1817,73450729886136926427553966),(1818,124806650757288),(1819,8412557571359201657000),(1820,1135041812513841332),(1821,1135040163111444597),(1822,9150404784419448447030),(1823,111613048217770),(1824,1099011914909573335),(1825,123615100178952994213257234),(1826,990912328102273181),(1827,129207314825403),(1828,68915671624569631903293594),(1829,842273747780321437),(1830,1035941169831927838),(1831,11437499272096421175318),(1832,8375664084311025746090),(1833,1040432130981970075),(1834,1121521114201645228),(1835,1139513522210095258),(1836,9150404767373192331294),(1837,133605361377451),(1838,1843224),(1839,66801232180508277658476742),(1840,1053941280395296874),(1841,927840490828922958),(1842,102266259095598),(1843,981870484633411611),(1844,12618662935181008764995),(1845,8265123242997524987979),(1846,1035883993079472151),(1847,8633913996085943459883),(1848,67706708632200790344679456),(1849,117660226895895),(1850,8485749997727039873047),(1851,264946673646399610962649014289),(1852,1008905284121591904),(1853,1035926881885814886),(1854,1094495120404390089),(1855,11437373169657520111647),(1856,27586958531725566733702461551460960173513735553030),(1857,549957784193497929607120731413282958934050),(1858,123151745032223),(1859,1914089222441812010),(1860,3468258127675641741329),(1861,136901614280855),(1862,8265069139324829949967),(1863,1621353597059670056),(1864,63),(1865,516143),(1866,1080965627274182828),(1867,1099011913835569335),(1868,6936696433977169379421),(1869,2194747647783684571284806965398620750108427531980588187672),(1870,1950125162796302374),(1871,113811266068650),(1872,129206509240495),(1873,129208053096635),(1874,122406174417886809864421391),(1875,129206173704365),(1876,8670996659618042208458),(1877,20771215915288153484462606280923930658),(1878,127005875372207),(1879,14020088509748381884461),(1880,13651108587333000773682),(1881,851232010780672032),(1882,11806461196059500052505),(1883,8153897781425892474912),(1884,1639378441399263276),(1885,777502516148493539412450148399),(1886,123323642009937538569273382),(1887,59485386955573298366970991795922845730),(1888,103916131229862),(1889,86441553765684210439553055),(1890,2028404384168196360188290884845583),(1891,9298248970029465772060),(1892,1116992773615460380),(1893,9298276025712023183453),(1894,16617195810009183558124995084640542726),(1895,222849156487367541195838472198),(1896,1906700021514556485133593624100878),(1897,247607957051781782249547120646),(1898,1540282755446235158),(1899,423372453121941519),(1900,11806195461140087308305),(1901,8117414163180929892500),(1902,14020088509750865256508),(1903,1099011915513651410),(1904,117269494108169190139822114),(1905,14955417426364607916704153666395979791),(1906,1080977169931051089),(1907,1121523314097201318),(1908,797188815252324384),(1909,9298262516566905512115),(1910,28412671625748202878320657),(1911,7139947984606808248101965163397137),(1912,708130115142863273691581767702),(1913,16107405345),(1914,1085492866602901649),(1915,329432215520296704350263558927159906271263),(1916,15369650290),(1917,2914855805465093472273),(1918,9298140877039728304144),(1919,138554572505149),(1920,1080983767805583387),(1921,1080992565912002603),(1922,123617277286604795088936994),(1923,1967626492090249233019706968113183),(1924,5111677294942311259065743097446432),(1925,806196014372839450),(1926,56831352556529929865878990329846833225),(1927,37782400260703023943385119),(1928,206716307021912),(1930,6491118844266153455190125421264910),(1931,747734524329342228553292537870),(1932,1540348726613663766),(1933,8043744286519219970071),(1934,129660651740331165289259022),(1935,86447494243346117275418638),(1936,29319919523410516331724826),(1937,9335079424828693086362),(1938,2535548817784198423396314847182882),(1939,6863008500583537827867),(1940,32342123247850964247633937),(1941,343045836346037732088553771384438901702687),(1942,5571340082712265572376),(1943,16949685320931284633034605010952142854),(1944,4243174508307478405146),(1945,9298194897145512566875),(1946,13872496536165609562167),(1947,13208332681419566997542),(1948,1117005969499996217),(1949,1783493629475127340),(1950,29319919505397218072313888),(1952,539769061058762446553242501160),(1953,72538648572195291275821096),(1954,7674638256168252833807),(1955,9298212975316300472413),(1956,74837745233277449081823235187156316025572298632347663),(1957,927843781712404495),(1958,10551974491763392094230),(1959,16106922017),(1960,1116958684124274711),(1961,131953476337832),(1962,1080990360245231687),(1963,1117005963795832910),(1965,1116994968679555130),(1966,623996740801408964639542984766),(1967,1094503917571096749),(1968,1135043453861503065),(1969,9298275991627162722397),(1970,9298086840441269624910),(1971,7140032164530180630235459468591136),(1972,1135039057962475613),(1973,7140032177226189344125037742612512),(1974,1053900592759693335),(1975,47525012526609311545001972842673471519),(1976,106394622792065170503598112),(1977,72541304997929594938654782),(1978,284753715345052498618726211606),(1979,5801279234161369737517631954739222),(1980,76171182131336742020923534),(1981,7140032177226632345231822393425952),(1982,9298140900131283918875),(1983,113256207859745),(1984,2810223322576113280049084669699523003673731094),(1985,47524322875161557932398246693529968662),(1986,990912328639266973),(1987,5111781306086415285293226949607455),(1988,623996742129952812826934886456),(1989,127008962789574),(1990,9298212957725321977899),(1991,1040450275608486038),(1992,129207784521915),(1993,5801308950768048489361797980348438),(1994,8043618171433854951451),(1995,309521584070576449057521647676),(1996,1139531116342124698),(1997,569518311391092138006771138582),(1998,1040455771018895529),(1999,131955757424729),(2000,74961665795172143097921568),(2001,4612122917624927969312),(2002,8356976753445732570668657470586912),(2003,74962256293718160435437736),(2004,1134973634403524632),(2005,41875590789774393217032600710933889062),(2006,5111721873478627216815863781343264),(2007,9298167937122211668057),(2008,1117015863359905820),(2009,73450730016758360065032392),(2010,11584825526706189361181),(2011,11585118260681968443421),(2012,9298276039463033069783),(2014,100617126535337),(2015,131947234058263),(2016,102261091418145),(2017,623996742166783301713237786778),(2018,76171477315283363783172250),(2020,11419096710952784158928289563373307112108417368096),(2021,842270998262923325),(2022,6490970292367211502814737914642464),(2023,1026941125121343645),(2024,626466576730762747728709083290),(2025,6752314571529672384654),(2026,56523849801454888566390798),(2027,102814739316764),(2028,129206576603281),(2029,118761349890134),(2030,103910358843423),(2031,945838393240854617),(2032,85768416796700),(2034,11745411121),(2035,5132014186905821114193503683330080),(2036,11053754752737856225341794242176662488089826164761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536538,get4 s2536538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f12258c4b1122d 0x3a8c48846338c66 0x2f54040871e9273 0x1b140408976970b) (w 0x2ffe1668bd50d16 0x231221ac4351189 0x18ec6cf44838906 0x3c4e21880d2996f)) (q (w 0x2584390863b1ecd 0xb444d18a849e7f 0x3eee31d8dda9eb3 0x102c18184211c25) (w 0xf8c5994fc795d6 0x12c47dd83e385e2 0xa7c6bd877e9f77 0x1dfe0c78ac30546))) (q (q (w 0x129c6cf87ed1fcd 0x44c08a85c09fc7 0xc4c37386551fd7 0x207441f80970126) (w 0x18ec48e4fed87e2 0x1d6c3888fed1fdf 0x1e1c49f8f1116f2 0x277c27f84a30942)) (q (w 0xcc454b4ff192ae 0x207441f80970126 0x1c447f8882d120e 0x1e1c49f8f1112da) (w 0x277c27f84a30942 0x18ec4634ff192ae 0x1c445bc8e691fe2 0x3fc653089b512ae)))) (q (q (q (w 0xb4c48e88f91fcd 0x242c4768fe691f3 0x3f9c46348ed85a6 0x23e44768fed1176) (w 0x39a478884a10946 0x255c3888b3316f2 0xb4c3c3875b127e 0x18cc2588ff1136a)) (q (w 0x18ec46c48bb9f76 0x12c43f38b77136b 0x22d422e8fbb05a6 0xcbc5f04ff19176) (w 0xd401d83b1078e 0x1954767870101ba 0x22844cb80970126 0x20a4465888f06aa))) (q (q (w 0x2ccc5de89570cba 0x1d1c46888cf0a1e 0x11744b683b716ea 0x1ec4284355916a) (w 0x17fc2de85bb0a9e 0x236467384af0ba6 0x2ef41aa88431fce 0x1b3c3b4875b0e8e)) (q (w 0x143c3c38b751666 0x9fc11f88d112c2 0x233c46688cb111e 0xd5645a845d05a6) (w 0xa9446c85d30ef1 0x16046278ac30b12 0x3fc405f8355031e 0x146c45d88d505a6))))) (q (q (q (q (w 0xd567dd84b10c66 0x32dc599846d18a5 0x1eca319ca61061e 0x2ccc5c2846d0152) (w 0x12c431982d31fc6 0xa7a380c3551f76 0x25bc2bb81b91d66 0xecc1d8830d06a2)) (q (w 0x1de62878b750e8e 0x7747ac825f0eb1 0x1ec402687788eb3 0x5c479d48519b7e) (w 0x2d3c2b885770dbe 0x227442888b306b2 0x255c4ef850f0c76 0x3d1a428cb750e8e))) (q (q (w 0x18ec48548b58c76 0x22d47f788511177 0x128425183b70eb2 0x2ccc4b68b791e22) (w 0x29841878787127e 0x22d66df877890a3 0xd47ab899787b2 0x2044ae8c450f1e)) (q (w 0x1d6c39b850f1602 0x2f863ac84550f0e 0x244c63585d317d9 0x2f8447788951e8e) (w 0x119423689610eee 0x24bc5f0c63b08d2 0xc3c428846d0fa6 0x3eec25884f714c2)))) (q (q (q (w 0x12c682485186aa 0xc344b78e6098a7 0x7541d981e70252 0x3cfc0288a750d96) (w 0x2de41db88f911da 0x6246298e4b12da 0x23e60f3812691db 0xd40ea81d1027a)) (q (w 0x32de040895d0f96 0xcac53a86cb11f1 0x114420583030612 0x11542368cb7089a) (w 0x3eec25882d311da 0x21440c48e4b06aa 0x3ad43eb48518e02 0x23b64b086cf16f2))) (q (q (w 0x1a2c2fd84e31ec1 0x1c0462782a511da 0x2b0c33081d114c2 0x214428d8ac1031e) (w 0x3f12380cfbb0962 0x12c438088518c76 0x2c0421b8aea8e03 0x23544508c450102)) (q (w 0x1344cb48ed919e 0x1dfc77b850f11da 0x1cdc46a851b0962 0x1d643d087870eb6) (w 0x22d23bfc2d3119e 0x25b447683b7009a 0x12c44688be10a1e 0x1e1c3ad873711aa)))))) (q (q (q (q (q (w 0x233c16987590f42 0x22d67dd83550e02 0x16241528df911b1 0x63c2c08c4f1586) (w 0x25843bb877f116a 0x3eec16983550962 0x1dfe38088d50a36 0x1e1437484af07f1)) (q (w 0xa6410482a50d66 0x16f463e81f700f6 0x174c3c3875b04fe 0x2b0433081d0916b) (w 0x22d428788d10cc3 0x258446c86cf19ce 0xb4c466823f1fce 0x23543bf88430312))) (q (q (w 0xd542198fbb0a36 0x1f121aac701119e 0xa94345877f84ea 0x1c041aa8215053a) (w 0x67417543559f76 0x247444e8d8105de 0x2a344b186cf0946 0x1c064b08b3316f2)) (q (w 0x62c28c863b1f85 0x3f2245ac2150546 0x339c2ff82730a9e 0x1e1c49f85d31662) (w 0x2222476c9610d9e 0x3fb440249978c76 0x12145d34be198ae 0x37642bb8c090346)))) (q (q (q (w 0x242c13782730a1e 0x24743808f47106e 0x2dd43a388891f1a 0x121659984a316f2) (w 0x34da380c0811f35 0xfa262bc46d164a 0x10ec419831b0662 0x2074483881d087a)) (q (w 0x36060408d368637 0x22240408b731035 0x315c5bc863b1a6e 0x3a4425889570cba) (w 0xc345274dd986aa 0x204c40b896f17c2 0x199e33382d6949f 0x19747f688851066))) (q (q (w 0x1e1c3ad89570e22 0x37e659984a30942 0x4a40288dbf03a9 0x37e440b8a4f17c2) (w 0x1d6c4ab8711036e 0x2ccc25184a10f0e 0x199c43f4817876e 0xc6c40b8811105a)) (q (w 0x12842518e691e22 0x25b432e8711127e 0x6dc4ab87871666 0x1ed218dc12d08ba) (w 0x20043fd88031fd2 0x199c5b989968ccf 0x12845bc80810e02 0x1fba333cb330946))))) (q (q (q (q (w 0x34c3f887f512de 0x97c12c821b0466 0x75c3c082ef054a 0xecc0e8801b061a) (w 0x1446df81290762 0xedc3338fc718de 0x2ccc4b6849f094e 0x8ce4b086cf0636)) (q (w 0x87463584a30f19 0x5fc6df8127076e 0xbbc0eb819d03a2 0xbe453385fd0d16) (w 0x1cdc29e853b022a 0x11944b086cf0f0e 0x9cc76c45fd80a2 0x199432b80490ccf))) (q (q (w 0x28a437382a9054e 0xb5c7908bff0012 0x21fc4088f9b0162 0x17f4416889311d6) (w 0xe5c094813d0612 0x3f1c637840b061a 0x11a4592844d08a2 0x8cc22a846d08ca)) (q (w 0x255c4b0865d0d9e 0xd54748831b036e 0x3d9a024cdd90962 0x128c02b423392d6) (w 0x22743d88f1f0942 0x197447f8889106e 0x255c5bc8b3312da 0xec4684858280af)))) (q (q (q (w 0xc6e0c6836f00a2 0x3d843e982ad1f2d 0x314c02b8f5b08da 0x3764024818d1586) (w 0xd54258851b1d22 0x44c5c588208093 0x35478f45838222 0x3fa43eb40d59036)) (q (w 0x199641b889d0bfb 0x1c0648980d71035 0x12c23f7c26f19e5 0x205e41d8b79132e) (w 0x18ec25184a10cc9 0x12c45bc8b33102e 0xbba332c3551076 0x1b9467987811e0a))) (q (q (w 0x339c59c83570dce 0x22044cb89610d9e 0x119443d88711042 0x35fc7b0435788d2) (w 0x1f3a40bc7cf02ea 0x205a527c7c10eea 0xf9c0fb83570c76 0x11b45928fdf161a)) (q (w 0x39944ab865d0962 0x22ea1abc3551076 0x12c41ab8b790cca 0x3d221abc3551076) (w 0x206c78f8b7300e6 0x23fc41b889d0e02 0x18dc32f89570cba 0x12947488e708ccb))))))) (q (q (q (q (q (q (w 0x18ec27b88890e03 0x128425185fc902f 0x22ee41b889d1666 0x299e1668fa31216) (w 0x2ce4527835119c5 0xedc5928fdf07ce 0xb344ab8c6b0cba 0x178a527c4a508da)) (q (w 0x1d843c6865704e6 0xbfc37382a9054e 0x2c449f8f2117fe 0x20dc44e881b0f0e) (w 0x11a4527890b11fe 0x205c1668a6708ca 0x12c41ab863b0b6e 0x265a1abc04906aa))) (q (q (w 0x33cc17745e396f2 0xddc5f686e50bf6 0x12946738b3918d6 0x11944b087770d9e) (w 0xf9c4cb881788d2 0x178c2368b251fbe 0x21c441089570cba 0x3994258856710f6)) (q (w 0x5b46bf45e39076 0x2c340fb85c70b0e 0x3f7c1f38b3906a2 0x11b44ab865d164a) (w 0x20ec1ab85e316f2 0x22ca024c3550092 0x15c40d8fd91d86 0x25b41db89570cba)))) (q (q (q (w 0x242c7b088ba932f 0xd541ab85e31076 0x126258863b0092 0x3a8467185ad0b09) (w 0x31aa2d6c18d06de 0x21cc25283c11d22 0x314c31d88890f32 0x8ca45dc5ad031a)) (q (w 0x7ac7de4a4f859a 0x19860c6866094cf 0x3d8405884a51709 0x1174236812d0f6a) (w 0x314c45d82cd149e 0x12431d85ad031a 0x1261aa84b106ae 0x276416fc2df1b5d))) (q (q (w 0x221444485d3094a 0x18ec2584357859a 0x18840d0878c8b5b 0xab46008ce70bfe) (w 0x1da436784af0ba6 0x2ccc1be89610eee 0x223c4da82cd12da 0x235443b88cf1052)) (q (w 0x22ee258812d08ba 0x27660f5813d0399 0x339c3c284691d55 0x1b3c15688ed1802) (w 0x3c32527c2cd12c2 0x76c6798fc90dd2 0x2ccc60084af19ce 0x2584367845d12da))))) (q (q (q (q (w 0x2b0e16689570e22 0x3d045c2c3310a75 0x2f86414888f0f1a 0x25843678eb50f89) (w 0x18ec46c82ad059a 0x6e45f04ce390ee 0xbac0ec81db1966 0xab46008ce7095e)) (q (w 0x1cdc4b086cf1196 0xdf431b865f0f0e 0x26d41668b3312da 0x26d646785b7047e) (w 0x33cc2fd8b6d0c45 0xab46008ce705d6 0xb344b087770d9e 0x368c4da4be188d2))) (q (q (w 0x26d625888771cca 0x12c41aa804919c5 0x22644198a1a8093 0x3f221aac5d31b56) (w 0x16fc19c88991066 0x1d6c4b683550bfe 0x7643b48f110f0e 0xbac137878103b6)) (q (w 0x7421aac9610d9e 0x15346624d099dd2 0x244a662c5ff0c42 0xd54485891d1d62) (w 0xa7c15182a503ee 0x126c1f3836d004e 0x1e1c24f875b0932 0x3a44024830f1666)))) (q (q (q (w 0x36be2e98c1a86ab 0x126c0c480211a11 0x2f141528b33093e 0x3a8c0248e9106aa) (w 0x19247b043558092 0x126c1f3849f19ba 0xa7401381f7093a 0x1e1c3ad84f7053e)) (q (w 0x22ba66ec04906aa 0x16fc44c88331436 0xdb401382a303ee 0x148c24c849b07ce) (w 0x1ddc3118621093e 0x3d844b087870eb6 0xbac0ec81db0bf6 0x1b3c66e82a50f02))) (q (q (w 0x1243dc830f12c2 0x31f23dcc35508da 0x1e14287849f17ae 0x22f44618e23117e) (w 0x1e143d648af9f5e 0x8424d849f18d6 0x6246298d0900a2 0x1cdc3ad8b008f5b)) (q (w 0x83c3c38cb70a1e 0xa8c485891d1226 0x22bc0c487ad1036 0x1ee45e282a51d22) (w 0x115402484b109ee 0xd561aa846d08ba 0xd543dc818b0d59 0x12c431d80490a36)))))) (q (q (q (q (q (w 0x3e0430d881a86ab 0x2ccc13a8eb512c6 0x293a30dc9610d9e 0x1f343e987bf0f6e) (w 0x20430d87bd0fae 0x34dc4b087691e22 0x20ec732804906da 0x339c755461b86aa)) (q (w 0x20b443f890b18f6 0x127c30d849a8d5b 0x1241aa883b1666 0x1eb657083168c37) (w 0x21fc4428d3d1101 0x1ee67e68623055a 0x126c1f3849f0fae 0x25843bb86cf093a))) (q (q (w 0x2202457c7870eb6 0xbe428f850f149e 0x22f632485bb0226 0x23dc44c883317c1) (w 0x147c35648c3910a 0x230c2dd88bd05f2 0x1b3c2348fcd0f72 0x1e1c3ad89610eee)) (q (w 0x3e3456e89128f73 0x3d6a45ec90b123a 0x126424f8785055a 0x22f446187b907ce) (w 0x2dd43a388af06a2 0xdc424e47b988da 0x1b3c7e6861e917b 0x162424f87d70eee)))) (q (q (q (w 0x2584236857f0936 0x146c30d87b906e2 0x1241aa883b1cca 0x174c16f8dae8c37) (w 0x16ec4b287bc85bf 0xb7c24f849907ce 0x222444085d30a1e 0x1ee6166887f110a)) (q (w 0x1b7432b8eaf0f01 0x31f408a82f905ce 0x3c4424c833907ce 0x127c13782730bfe) (w 0x25b459887690eee 0x1ee42e989611666 0x4a45c28b6c9187 0x5b40b981cd0232))) (q (q (w 0x185c2fc83510aea 0xbac662849b04e6 0x1d1c24f83b719ce 0x1b3c3b487770e6e) (w 0x2dd4599896d03ae 0xab460089610f0e 0x23dc44c8833121e 0x1ee44618885120e)) (q (w 0xbac1398c088aeb 0x15c42eb828102e6 0xd4463e85c10aee 0xdf424c849b07ce) (w 0x1b3c3ad8747093e 0x2dd4599896d0a1e 0x222448989610f0e 0x15d44858837123a))))) (q (q (q (q (w 0x127c18b45758f72 0xb34442888905be 0x2ad216fc5750f5a 0xc5e4c283b107fe) (w 0x1241aa82df0c35 0xf46ea42df8962 0x300440088730f32 0xdb468281d103ae)) (q (w 0x15d61a88021004e 0x3a4428d8661115d 0x255c37d846d0aea 0xd5430d82df1d22) (w 0xb7c7b084b10092 0x31f216fc4b10c76 0x1f3c74d850f0bee 0x13dc7ad892f0fa6))) (q (q (w 0x1e1c39b89570cba 0xc54356435588da 0x21ca2fbc2f3025a 0xbcc70788251586) (w 0x10e419885f706da 0x1b3c3b487111e22 0x25844ab8b3312da 0x3994096845d0902)) (q (w 0x15d4707461b9076 0x1c4421c812d06da 0x4b474889570df6 0x117430d84b11f8a) (w 0xf9c2028fc5025a 0xb7c2db84990936 0x13145dd461b8092 0x113445e89350a32)))) (q (q (q (w 0x11b432e812d080a 0x2ccc4ab845508ba 0x127c02482df1f8a 0x12c431d8e910c36) (w 0xb7e5338f228093 0x18ca30dcab50759 0x18ce02484b1016e 0x1ab62368b251fbd)) (q (w 0x233c46a88ed11b1 0x1da42428f11111e 0x255c32e8c5712c2 0x18cc41d8e650b06) (w 0xf8a242c049014a 0x367c27f89df08fa 0x278a319c049016e 0x3d843e98fb105a6))) (q (q (w 0x367c0eb83e30f8a 0x13dc01180b71b06 0x18cc23684850092 0xd5c5bc8faa87c7) (w 0x941f188bb130a 0x121400e81d50252 0x21da319c0490046 0x20221abc2cd06ae)) (q (w 0x1a1c1ab80db00ae 0x3f1c0408f7b0e56 0xf8c05286331a22 0x124011848518a6) (w 0x24a47d243578962 0x4b46888fc7164a 0x314c1ab845d08da 0x12c424280490046)))))))) (q (q (q (q (q (q (q (w 0x2ddc3f8435787c6 0x29745d381751f1a 0x2bc21f1c4f71f5a 0x314c4b68e0d076e) (w 0x2e474883e31cca 0x2f41f1c0a50046 0x3f7c1f38354890b 0x4b423680a51e5a)) (q (w 0x121405c8e9108ba 0x1242588357017a 0x146c55f804886ab 0x744c2435586aa) (w 0x18ec1aa4357804a 0x18ec2f943558962 0x8545b18023169a 0x14641aa80490962))) (q (q (w 0x242c44e80d4890b 0x2de42c185b70c76 0x338c31b8687014a 0x39943c3893f1e22) (w 0x356096845d1076 0x8c62983570465 0x117406a863b1d22 0x1242588ce3025a)) (q (w 0x17f206ac48506aa 0x2224485889d0942 0x160c7908b791666 0x26d42d6883b014a) (w 0x8ce1aa8049090a 0x129431d86651111 0x18dc3438b250e3e 0x35402480a50962)))) (q (q (q (w 0x39941aa89b51076 0x11a4232846d090a 0x3bbc46c42338466 0xedc77e805715e2) (w 0x25844b68b330e42 0x160e252871e80af 0x2c942c18c0110ed 0x11b47b086370d0e)) (q (w 0x7440eb8e9100ae 0x29400e802318a6 0x8cc31d80d50092 0xf8a02bc4850962) (w 0x1214096863b08ba 0x356258804900ae 0x12c406a863b1f71 0x15e1aa851900ae))) (q (q (w 0xb2c08e8d911729 0x8c05b8a3714fe 0x35610a863b004a 0x2c32119cb79132d) (w 0x1a1c3568b250b8e 0x8cc2368abf0c6e 0x16142c989b50bc6 0x20ec73280250046)) (q (w 0xd5402b84b101aa 0x8c5c442338092 0x8cc1f1c025003a 0x8ce02b84b10092) (w 0x125479e85f718b1 0x1b6424f8f651e22 0x18dc599893f0e1e 0x387c096845d0f0e))))) (q (q (q (q (w 0x1df42d485a6890b 0x125427083030852 0x164c2ca8485080a 0x7401180b90b0a) (w 0x35441d8e65004a 0x15c258804909ee 0x15c1f1823306aa 0x2012024c4b10092)) (q (w 0x376c02bc81309da 0x374c02440d59012 0x8ce05b8dde8093 0x38921aac3d91fb1) (w 0x2a0c26b44858a1e 0x164e07b880e8b07 0x247a2d6c3d90765 0x214c6a585e38c76))) (q (q (w 0xfd41f545f7910e 0x3f1c0408ef087d7 0x1de448843f59162 0xf6402683551b7e) (w 0x1d643d7848307ea 0x3dc46b891b0962 0x24244ab865d1032 0x178a1fac0491d22)) (q (w 0x235c1fa88871e1e 0x214c40c80f70962 0x13c445843f58092 0x23146ad835106da) (w 0xb8e1ec82e28907 0x7dc2e0850f1271 0x2045758b0d07ce 0x120c17188b11de2)))) (q (q (q (w 0x197448d87590f5e 0x1e1c3ad89570df6 0x3bc2241c90910a6 0x1ebc17188b11b02) (w 0x197436784830bee 0x3a44258895712c2 0x124429881901ee 0x7dc6f743f587ea)) (q (w 0x24441a880d7091a 0xf641aa83b10a32 0x3b0c01a87af1162 0x221c05887071b82) (w 0x197438c865f10a2 0x3a4425889570c6e 0xfd4429881901ee 0x2822241c04911ae))) (q (q (w 0x1e02278c9ed055a 0xd40ee80dd1e2e 0xdb417189a70f5e 0x1a9c4ab865d11fa) (w 0xdc456945f78c6e 0x5b455881b9062a 0x7643608cb3118a 0x1a2c3c0808102a2)) (q (w 0x17dc4588ab91de2 0x18dc32e87370cbe 0x226c41a89570f0e 0x214c07b88fd11f6) (w 0x120c42888870b6e 0x2424258823f07ea 0xfd602488191d22 0x79c3c08e371f95)))))) (q (q (q (q (q (w 0x299c47e8a7503ae 0x25a445844838312 0x314c48f87af0906 0x3dc47e818905be) (w 0xfc464045f791ae 0x25ba2fec8c5130a 0x11040948453061a 0x1d6c2fe8b0118de)) (q (w 0x1e1c04087190e6e 0x24442878b7312ae 0x242447e831b00a2 0x221c058891b0a36) (w 0x5b424289108637 0x1ebc0f68c531866 0x2dd432e874717a2 0x2c418d88b112ae))) (q (q (w 0x242446b85f7110e 0xfd440c80f71d22 0xc6e024891b0962 0x120c7248c531eb9) (w 0x299c47e818905be 0xedc75b849685bf 0xdb402883b1062e 0xc646a0873c862f)) (q (w 0x37dc094896f17e6 0x1a2c5ff81d702a2 0x18ec48f82ad1802 0xb7c44383171162) (w 0x244428787870e6e 0x146c48d831b1446 0x242447e889b106a 0x12440c80f71d22)))) (q (q (q (w 0x103216fc4b107ea 0x16dc40c80f700a2 0x2f4462987ae862f 0x1c6c424868702da) (w 0xc6e05884ed06b2 0x13c462987231ef5 0x22c418d8911031a 0x12947958435062e)) (q (w 0x3dc74888d70162 0x18ec48f82ad1032 0xc5e2588049110e 0x189467481a104ed) (w 0x126c462849f17b2 0x75c0a885751b6a 0x1a2c37d86cf0eee 0x3a444ab89611802))) (q (q (w 0x221c156881901ee 0x22d431d891f062e 0x12c411f83f505be 0x25dc14542df8092) (w 0xc5e36b86c705d6 0x4b42798d651029 0x4b427988148637 0xeac47a8afe87eb)) (q (w 0x205427a88ac881b 0x205427788d2886b 0x13be0c482a28907 0x1252278c0bd1ab5) (w 0x23d418543a7874e 0x11d623a8c1089e7 0x13d61b380bd0935 0x14c22bac36d1945))))) (q (q (q (q (w 0xffc4ff45319f16 0x17f65cf8c928bef 0x10d61d586430869 0x10d2319c35f15fd) (w 0x23d44ff46658aea 0xf5420683a707fe 0xeac21a86650792 0x10361b684f0874f)) (q (w 0xeac33283d507e9 0x120a1d3c3a7086a 0xe9e1d383f59aca 0x13ca241cdfd172d) (w 0x190c2828e5f0642 0x10d41d584bb097a 0x141c1d34435874e 0xfd418d84350756))) (q (q (w 0x2eec5828be48637 0x149c5e543a79506 0xfd60fd89bc8757 0x241221ac643122d) (w 0x12f643589bd0266 0x13ce3d581030fa1 0x2482283c4bd109d 0x62468946659a5a)) (q (w 0x1c1e32188f48d5b 0x161238dc37112f5 0x3ec3ef471f831e 0xc6c4b047598f7a) (w 0x22cc27688d88ef3 0xe241b947ad9226 0x291424488d286e7 0x2243eb47b98636)))) (q (q (q (w 0x20143ba8812901f 0x2c424448499012 0xf43d8484f8636 0x214e1f3877490a3) (w 0x20643da82ad1869 0x221618d82cd1016 0x2382457cf7f1145 0xb3463c48bb81ee)) (q (w 0x230e07b8808917b 0x22f246ac8bb1025 0xc6c4ac48ed9346 0x3bc3d9490789da) (w 0xb347858de8921f 0x2a0c26f492f8636 0x24d65e485170722 0x22c449cc2750f81))) (q (q (w 0x37d4044892c92b3 0xc6c600492d8636 0xc0418184d692cb 0xfc6d4850092ef) (w 0x23b201fc31b0782 0x23b618d82cd199e 0x24ba4cbcccf1179 0x13b24d1c0b1055a)) (q (w 0x278e5e889b58e2e 0x2592497c0b1125d 0x289462d4a0983ae 0xc6c5ba8b330d16) (w 0x4cc35281c69437 0x374c40546a58636 0x2ae646188c8949f 0x2f2428b83910b05))))))) (q (q (q (q (q (q (w 0xef467485e08b07 0x1b6451284170772 0x2dd42718b7918d6 0x22142fa831b0c6e) (w 0x127c4058803100a 0x24bc15682cd0b6e 0x22161568643093e 0x3a12497c643149e)) (q (w 0x22144978a4f81ee 0x1aec5e848858c86 0x2eda35dc31b0782 0xab450d492f8732) (w 0x232440488c311ae 0xb3424f863f110a 0x368c59948858c86 0x29144978f1e9587))) (q (q (w 0x18dc5ba8c6b0d0e 0x206c46c827f059a 0x23a424f80f70636 0x221440d88b30c86) (w 0x3032497c815110b 0x3bc3c74ad394e2 0x24ba570c0f315bb 0x2432497c49f1346)) (q (w 0x24bc46949a386b2 0x3d3c471492f910a 0x49429385f29603 0x9a4097824c960b) (w 0x22144978918964b 0x24be18d8c6a910b 0x1f42487c0e9121d 0xc6c4718b4d9722)))) (q (q (q (w 0x2e2631e8884970b 0x23844888b6f0f9d 0xc6c4ab877513be 0xc6c56188c896df) (w 0x47c2948c6c9587 0x127c5b74b978a4e 0x1f146d18b90973f 0x23525c8c31b1192)) (q (w 0x127c5c88b9f0eea 0x2e7e31d888491ab 0x1f2a5e5c7751219 0xc6c7b84bd784ea) (w 0x1fa4074880a97b3 0x2edc4054be19bbe 0x277c7b888e11cd6 0xb345ba8957148a))) (q (q (w 0x202a5dbc49f0636 0x30066e98bff9d0a 0x234c5cf8b89176e 0x283406d4bb7973e) (w 0x18b45e44c0d8636 0x1bc1338bd29823 0x3044c982eb044e 0x19e452286d9032a)) (q (w 0x18dc3628ba70f02 0x1fa405582ab16ea 0x127c5c488db11ce 0x1be18d82cd0b6e) (w 0x2214055c4d11291 0x309426c406f80de 0x3065e485170722 0x1bc113c63d1191))))) (q (q (q (q (w 0xc04656406f910a 0x277c31d8f709293 0xb3418d849f12ae 0x193a037c88500de) (w 0x2ee43f4499384de 0xf9c31e831b059a 0x25225c4c49f0efa 0x22146088b890c7a)) (q (w 0x89c44280ab176e 0x18e40378dd3110a 0x145c6a8406f910a 0x89e4a4847e8157) (w 0x2e2642d8dd10f81 0x229c538885311e1 0x29c618d8f7290a7 0x1bc2148505044d))) (q (q (w 0x13445cf88e2844f 0x2d32113c885044e 0x127c5a6c31b08aa 0x89c5cf806f059a) (w 0x89e66782ee80df 0x1be442863900dd 0x3102442c83b0ee9 0x136a5cfcb63042a)) (q (w 0x333c5ef4bb78c86 0x21043684bb98636 0x205478082751682 0xc6c48b87f30fa2) (w 0x206c5548f6e97a7 0x2f4c45987f91226 0x1ed407d87d89553 0x3bfc5dc40fb921e)))) (q (q (q (w 0x3b045ad490f945a 0x2d6e51b8143192a 0x2d6c5c18a611551 0x243c10a8a37054a) (w 0x127c0378bb71106 0x14cc2f94aa989b6 0x243c10a8fc516c6 0x2edc4418aa90a32)) (q (w 0x136a299c0fb00de 0x3d1406e45098a12 0x256c34381d70f32 0x3a4405486370f02) (w 0x1f7c15d88731002 0xe341c987590636 0x1d66037888909be 0x1d62487c4231785))) (q (q (w 0x14cc49a890f0a12 0xe2438f8dbb09b6 0x24d448784df0722 0x137e2998dbb09b6) (w 0x234a284c1d71d59 0x21aa26fc4df176e 0x1e5a299c7d104ca 0x137a3acc7a70266)) (q (w 0xfa26dc4db0c82 0x39943cc887906b2 0xfe18d88731102 0x137e4bb84291a01) (w 0x3e82487c3c1177d 0x1bc24f8c4d1d22 0x136c32180c901c6 0x21c67649358c7e)))))) (q (q (q (q (q (w 0xbbc7c980dd19e6 0x13fc39586d90d0e 0x286c7ad8275056a 0x3d2c43c87bd110e) (w 0x208443d88711002 0x3d5c5c4495b8636 0x31ac4054aa99146 0xf9c5b74b5b8636)) (q (w 0xa7410a8dbd1552 0x38c037849f12b6 0x190c31f80c50192 0x24d4530830f09b6) (w 0x24d45308ac30636 0x190c071849f0c7e 0x311226fc64309be 0x313442a87d70112))) (q (q (w 0x222440d8c8510de 0x32406284df1166 0x31626d806f01c6 0x121c27680390165) (w 0x1c8437b89e70742 0xc6c1ac83c10a02 0x2ce18d890e8073 0xee460180af09d9)) (q (w 0x1dd423284690e32 0xc6c5bc847d18d6 0x137c31f888689bf 0x127c21988011d22) (w 0x21e4444887b0b6e 0x21e47e088810c86 0x2156037864310e6 0xf9c37c8081089d)))) (q (q (q (w 0xf43ba87891dda 0x238440587a306b2 0x27d2227c31b1146 0x78423284690786) (w 0x2de463582b50572 0x216c3ce8a1b16a6 0x222c41288b1100a 0x1e4a487c31b114a)) (q (w 0x204c40187fb0072 0x1ebc3d284de8073 0x243c01c89690f52 0x177c76684ec8073) (w 0x77c0f08a45012a 0x2dd4776845512c6 0x2184342844f16a6 0x228c470880b0f46))) (q (q (w 0x239c46d88911056 0xc6c51684330072 0x2fc2db849f0073 0x113e03784db0c86) (w 0x50c63282e51c51 0x113c78488e885cb 0x190c24f82e5145a 0x113e31f831b10aa)) (q (w 0x35426fc46519c1 0x35640c880d1092 0x39e2487c13f1bed 0x240470e8d891436) (w 0x127c1728a2d121e 0x313416182bf054a 0x113c49ac1ed0c7e 0x113e26d88550c86))))) (q (q (q (q (w 0x243c09385931cf1 0x7b462682bf0586 0x190c42a844f1366 0x1f943d0444f89b6) (w 0xc6c45088c9093e 0x23244618e91126a 0x1bc321844f10ee 0x190c01f444f89b6)) (q (w 0x2944f1403f893e 0xe40ee82151faa 0x228c47087a31016 0xe66b585b711d2) (w 0xc6c4b087211ed5 0x2fc530830f0072 0xfc321863f0636 0x113c26d806f093e))) (q (q (w 0xc6c4da80dc8073 0x20ec24f8fa0807f 0x18fc0378643089e 0x2546748ed28b27) (w 0xfc51286cf00f2 0x2dd44b08775188a 0x202c430804716a6 0x20ac45188e111ce)) (q (w 0xfe18d88db1122 0x2ccc5ba8a4501a9 0xc6c5ad83b9077a 0xe941f3844a81ab) (w 0x112e18d83590eea 0x205c3f2c4651805 0x112c41788ef1222 0x197404080dd015e)))) (q (q (q (w 0x115419b83b90df2 0x1e244ab8c450e62 0x16dc2198b3318d6 0x2aa406a831b008e) (w 0xc3c01f85b70866 0x127c227864314c2 0xee4601403f8636 0x3114207807508d2)) (q (w 0x247c3ba8b3318d6 0x22cc489881b11d2 0x127c219803f11fe 0x298418786430b6e) (w 0x321201fc31b089e 0x17206ac98d0046 0x7c6b781f102ce 0x32c16182a3024e))) (q (q (w 0x2c1406a80c7057e 0x31426d803f042a 0xe631f85930072 0x28943678ce91e81) (w 0x76423284690772 0x31ac5ba896103b6 0xb4442f8b531666 0x202201fc31b11ae)) (q (w 0xfc06a82a51436 0x210c168887711ae 0x236432188c90c7e 0x1bc24f80391142) (w 0x3f0443c4039889e 0x374c3218bfe807f 0x1dd201cc039018b 0x21cc44081f19d22))))))))) (q (q (q (q (q (q (q (q (w 0xa94626444b893e 0x22c44028e911436 0x112c5b788a31166 0xf9c037864309b6) (w 0xe428c8a831776 0x2dc45a444f893e 0x164c516844e8b27 0x2eec1f384db0896)) (q (w 0xe428c8a8300de 0x21243ba88ba8897 0xfc2c988af145a 0x1bc24f86430896) (w 0x2a0c5dd83e709b6 0x2202225c0390a32 0x2aa2227c873110a 0x25341f3849f11aa))) (q (q (w 0x112c2278643173e 0x1bc24f8bbb07ce 0xe601c85191506 0xe2225cd0f0c15) (w 0x190c5c840398c7e 0xe431f849f1d22 0x133c7188ad28073 0x2f2c456444f899a)) (q (w 0x182e1f3849f0b27 0xb942828a2d15a6 0x182a172c4cf099a 0x1b3c17444cd929a) (w 0x2b9c6b581c31296 0x97c74a8167150e 0xa8c093816d1ade 0xafc16180c9061e)))) (q (q (q (w 0x35453080b7054a 0x149c22785c7099a 0x33ba0b3c31b05ca 0x23d40b382e51aa2) (w 0x2d8c37980d485cb 0x220c322816705ca 0x59e03784db0072 0x2cc3d581e914e5)) (q (w 0x238c6e989a3102a 0x321c62682c31c6a 0x13ba059c641093e 0x171c62682e5818e) (w 0x113c05988ac889f 0x4fc77340b39106 0xb0c37a8126889f 0x347426b8307189a))) (q (q (w 0x1bc44180b31506 0x136c0b386410072 0x220c06a8dbc8167 0x2432266c06f0072) (w 0x13fc39087451c4a 0x3340b680e311c6 0x115428680b7053e 0x268c1d245058636)) (q (w 0x1414456460b8636 0xe4c6438641093e 0x220c266852718ee 0x1bc01c84db02ce) (w 0x171c05b829c899b 0xe426d8883099a 0x35ac35144cd80de 0x5b400f81f315ce))))) (q (q (q (q (w 0x171c26b82a3071a 0x1bc4418dbd0846 0x238c6e9894d061e 0x50412b45058636) (w 0x1414398c2151caa 0x244a282c06f1106 0x5b42e88e251836 0x1c843a282a30b9a)) (q (w 0x182a3a2c31b09fe 0xa42298035061a 0xa943a28291013a 0xc6c27f87210dee) (w 0xf9c4d18d1a8e8b 0xc6c2868dd30e8a 0x141422a88ad11c6 0x32c06382a506e6))) (q (q (w 0xafc71a87310192 0x190444184cd0586 0x127c037803909b6 0x184a065c0b302ce) (w 0x157c6de85c50b2e 0xa7c0c1812706e7 0x347418380b7053a 0x133644180d51106)) (q (w 0x7c77d81f30f55 0xdcc151450582da 0x14164d9850486e7 0x49c1b9801f03e6) (w 0xc6c4a6830f1a3a 0x49a1b9c2c3054a 0xb0c68e83731742 0x22b426680c70192)))) (q (q (q (w 0x220c1c9838d060e 0x22477843738c82 0xc6c43588150fa2 0x13fc3958687099b) (w 0x253418788e31ba6 0x165e18d88ad08aa 0x165c10a844b1651 0x2a0c26b888306e6)) (q (w 0x59c32080b30196 0xe426d806f093e 0x2f2a059c03911a6 0x313444140cb945a) (w 0x59e03784db0072 0x1bcc5b18a2d0b25 0x2a0c5dd83e7093e 0x29842c943738a32))) (q (q (w 0x220c1b9849f02ce 0x14645418bbb07ce 0x234c03780390166 0x2e120b3c6410072) (w 0x32a1b9c455145a 0x25dc1b9877d07ce 0xe40598167115a 0xb9406a40cb893e)) (q (w 0x141445642e5842a 0xa9406480670546 0x3540a3811b016e 0x181c6328e33172a) (w 0xb94530830f042a 0x220c065831b0a32 0xe3403784db0072 0x2a0c0b384d70726)))))) (q (q (q (q (q (w 0xe446980b30a32 0x127c7e08e708073 0x1bc033c879110e 0xc6c02440b3933e) (w 0x160c43c80b30093 0x1bc44380390c86 0x3612059c06f1106 0x32617581d7054a)) (q (w 0xa8c17285c71b79 0x2bfc62680c71aa6 0x136c26786430756 0x28f2065c0390316) (w 0x1df20a3c3910712 0x135c0b3c4230852 0x32c4bb8583028e 0xe9a065c0b30072))) (q (q (w 0x2ae28b8b970156 0xa6a172c0890fa1 0x71c0b682a3018e 0x12f4099804703ee) (w 0x22b4482886b102a 0x1e1c32c830f0166 0x190c05587890cb6 0xc6c26d80390196)) (q (w 0x32c4a68643122e 0x31e1338b108157 0x2ac51c80b71f89 0x2ae059803909b6) (w 0x135c1c883890e3d 0x160c4bb80b302ce 0x2042055c0390156 0x135a059c1331cea)))) (q (q (q (w 0x2aa065c3070612 0x18fc44143078c82 0x2ae055806f06e7 0xe4e482813310d5) (w 0xe242c2818f0155 0x25dc0b384d70722 0xe601c83070b06 0x267c03340ab8c7a)) (q (w 0x1bc05580390c72 0xc1e0b384d880cf 0x233215ec22d0579 0x283477843a790a6) (w 0x20462343ab8636 0x18dc57a85cf0d7e 0xc6c24f877507ce 0x291404883808897))) (q (q (w 0x2f54790833708ca 0xc6c6358b3316ea 0x12f631d80388703 0x1f8c40280a90701) (w 0x228c45288a11162 0x20545a587f28703 0x243418d8b75148a 0x12f45f0838111a6)) (q (w 0x2ac2db849f0866 0x2a5a1c0c03916f6 0x13fc022807308ca 0x7144de824d0a9e) (w 0x252c35b80c713be 0xbbc36786d30dae 0x31e18d82670266 0x3021c0ca2d0701))))) (q (q (q (q (w 0x3d0a060c0390c7a 0x13fc27382b308ca 0xc6c369872505d6 0x384c22a8a70897b) (w 0x12f432c824d0102 0x4cc06381db03b2 0x1fcc48288e304ce 0x245c4798831112e)) (q (w 0x25244568375093e 0x32417740c790d6 0x1fcc08088e28193 0x51c187863b018e) (w 0x2ac4a4816709b2 0x19c1c080390182 0x51c18340c78636 0x2ac4a480c7129a))) (q (q (w 0x2ae03383810182 0x24343ba8b4d181d 0x112c47040c191a6 0x25ac7b840c79192) (w 0x146424f8aad018e 0x2062063caa90636 0x22b20a3c8e701ee 0x134c19288e30182)) (q (w 0x2f24268849f074e 0x2ac01c863b0c5a 0xe9c31d80c68183 0xe426a84d10182) (w 0x21a2063c49f0156 0x2aa4063885f0eea 0x127c28c85c907ce 0xe431480ab09a2)))) (q (q (q (w 0x19c1638c4f0182 0x2c02060c0390156 0x2ac26880c10c76 0xb1c62640c18072) (w 0x304626894c818f 0x19c01c80ab058e 0x2ae18d8b3480cf 0x19e01c863900cd)) (q (w 0x1be03789990071 0x1bc10a8631146d 0x238a01cc0670072 0x22c2033c31b0962) (w 0xc6c654406f9b56 0xc1e7c388188183 0x97412f81f71525 0x36a1c0c143158e))) (q (q (w 0xc6c06f40db8636 0xe9e18d843881bf 0x13fa21cc31b0a05 0xc6c06e444b8636) (w 0x38618d80e081bb 0x1222245c31b0915 0xc6c24344898636 0x12f618d8500890f)) (q (w 0x10f2267c31b09f9 0xc6c21f443d8636 0x10ee18d843a887f 0xe82246c31b0919) (w 0xc6c1d143a18636 0xe7e18d839e8747 0x275a1d2c31b0749 0xc6c4ae44d38636))))))) (q (q (q (q (q (q (w 0x135e18d8a7689ab 0x297a26cc31b1279 0xc6c59f44db8636 0x13fe18d8b3289fb) (w 0x2cc2280c31b165d 0xc6c5a845038636 0x160e18d8b8e8a0b 0x18da2c9c31b12c5)) (q (w 0xc6c3c345978636 0x18a618d8b748b8b 0x1e22318c31b12ad 0xc6c2f546378636) (w 0x1bce18d8b8a8bd7 0x2f5238fc31b1861 0xc6c61547318636 0x1c9e18d87268e8b))) (q (q (w 0x30d23bec31b12bd 0xc6c18747878636 0xc7e18d831e861f 0x25b23c4c31b1af9) (w 0xc6c6bf48178636 0x210e18d896e9077 0x2542429c31b18f9 0xc6c50048558636)) (q (w 0x22be18d8c36910b 0x384245ac31b16f9 0xc6c73248bb8636 0x1e1618d87849187) (w 0x2d4a362c31b0d89 0xc6c56f48d58636 0x1e0618d8780921f 0x3512420c31b1081)))) (q (q (q (w 0xc6c72c49358636 0x252618d8f06927b 0x2e324a5c31b142d 0xc6c76b49518636) (w 0x256e18d8f2092af 0x3b524aec31b174d 0xc6c744495f8636 0x258e18d8eec92c3)) (q (w 0x253a4b4c31b1e1d 0xc6c798494f8636 0x25b618d89c892d7 0x3b424b7c31b1f11) (w 0xc6c6ea49778636 0x268e18d8f82933f 0x3dda4dac31b1519 0xc6c7c949c98636))) (q (q (w 0x278e18d8b7693af 0x36ba4fac31b1e31 0xc6c7ac4a018636 0x285e18d8c1a941b) (w 0x2842258c31b0961 0xc6c5b94a118636 0x28f618d8ef09473 0xb7a52fc31b1a35)) (q (w 0x3c7431842df8636 0x2986388843c8637 0x120e68184830ffd 0x10fa507ca0f087d) (w 0x4a45f94a71862a 0x2a1e01e80de94ef 0x2a360c58e3f0b0d 0xe8a549c03b01bd))))) (q (q (q (q (w 0x255425e43a397d6 0x2b0e01680ce9553 0x11ae233846b0dcd 0x372569c9e10871) (w 0x2b560538ad51256 0x12f256fc04d0765 0x372588c3b90946 0x20c32a4b2f814e)) (q (w 0x2cce05d8e489663 0x2cd62088079152d 0x107620e806b152d 0x1c4007814f1575) (w 0x37c06e81c50386 0x89611286870d4e 0x2a12521ca430979 0x8941764a8595a6))) (q (q (w 0x36a112c6d905de 0x1ae04180a100d6 0x2aee36c86a71e29 0x38459fc6870b2d) (w 0x2d3651286289697 0x15925a8c18b15b1 0x75c3c04b53823a 0x2dbe0ba86f296b7)) (q (w 0x2dce34086591cfd 0x1c8a5bac4a5090d 0x50c2a547239082 0x2dde1f880aa9083) (w 0x12325bec711107d 0x143c4884b8387e2 0x2e2638b848c970b 0x2e2e37e868701b9)))) (q (q (q (w 0x202a0c0c181024d 0x2e363d188e11cee 0x220a5c7c2650fa1 0x1440144b918406) (w 0x2e5e1b68af11b7e 0xa325cfc74b0b21 0x2f425d3c1a30336 0xe825dbc3a1149a)) (q (w 0x1de46284b8b9716 0x2efe01d80dc9773 0xa325e1c3f10911 0xfc421f4bc993de) (w 0x21e43b987e89797 0x24bc53787308ee7 0x1f1c537892c97a7 0x25341874a6f90c2))) (q (q (w 0x2f560818a0c929b 0x12f25efc75b0b89 0x3bc4964beb893e 0x2ffe0c580c8925b) (w 0xcfe5d2833f0a89 0x10ea5d2c08b0f81 0x5e2601c4630116 0x65c1bc835b1c02)) (q (w 0xa3c145884f091a 0x1d7c3ae865f0e32 0x2c9a1adc0b10b82 0x1c44318484f81de) (w 0x30466a18628981f 0x1234070839d087d 0x2f765ee85969837 0x36a615c4a50895)))))) (q (q (q (q (q (w 0x11c06e4c319256 0x30d63a486369867 0x349261bc48309b1 0xf341d883b306be) (w 0x3106039865086bf 0x2fc2623c2210ca1 0x9045f94bf182aa 0x314637d86308483)) (q (w 0x49a62bc4a5125d 0x123262cc2c3057e 0x216c43483f106b2 0x2d343124c5b90be) (w 0x16342c5877a98d7 0x189449784ff0bb2 0x17663bc87770c46 0xa3400481731531))) (q (q (w 0x18c432e873101ba 0x1dee166862913da 0x31f622b845b0dcd 0x24ba5dbc03d176d) (w 0xaac3c04c81896a 0x298431840ff81fe 0x2a62649c31514c3 0x54c002819d0456)) (q (w 0x28c177806b0142 0xab4635406b81be 0x8ae2e988b482a7 0x264a45acccf186d) (w 0xbb417581df03c2 0xf0c1e28a28986f 0x328e287885298d7 0x50c31c863d00cd)))) (q (q (q (w 0x3d4c11b82589953 0x32b609e88f51c6e 0x24a406e803515ad 0x96412f8b410d9e) (w 0xa4c40a8e9101d2 0x1fcc6548919014a 0x176265bccad0586 0xf9c2ed88e31bfe)) (q (w 0x359c2e085bd0c82 0x55412f825903ee 0x1d6c36c853905d6 0x17142cb84db0e6e) (w 0x20c444b890d0a1e 0x2464482812911e6 0x3a4448a87f3054a 0x2c5428d85811de6))) (q (q (w 0x6c40d382c3196e 0x136e6548143195a 0x32ac46045d9978a 0x210c5bb80ab061a) (w 0x2a343f9890d095a 0x4a405e80b711a6 0x17640528919120a 0x26340a1851b122a)) (q (w 0x5f60be8ca909b6 0x23d40be8e371469 0x3a442ec84db027a 0x3d4a26dc25b02fb) (w 0x8dc0e68d930356 0x136e26d818902fa 0x136c0ea801d1789 0xbaa0bec17d0312))))) (q (q (q (q (w 0x30c4175406b80d6 0x3a461882ec89b7 0xa946c181d71d22 0x2dc3f980a5102a) (w 0x17660be80810546 0x1eac40a80f309a5 0x73401a804b03ae 0xa942ec825503aa)) (q (w 0x7522ecc17d0102 0xa6c14f8255003a 0x1f420bec17d0bb2 0x6240be45d981de) (w 0x28d6748862882fb 0x221a546cc350aed 0x3a43fb4c3584ce 0x234c05888829953))) (q (q (w 0x32b61c1858e9957 0x174c2de4cb78c42 0x1bce10186f2998b 0x337634380df1029) (w 0x3482670c9ef1f6d 0x281445e4ce383d6 0xd1c1f24d019c9e 0xbe42b888949a13)) (q (w 0xb3456a4d0f85ea 0x344e153811895ab 0x98c1548d5f01b9 0x1e04343809504c2) (w 0x346e2cb84d51772 0x2a7414582a70c9d 0x35047704d1d81b2 0x80468e87310b06)))) (q (q (q (w 0x32b2100c5970cbe 0x10c1004cad8342 0xbbc68d82a904c6 0x8063bc86cf05da) (w 0x544124828105d5 0xb6c1784d1b829a 0x34961b58ea89a3b 0x3ad2696c4cb1c89)) (q (w 0x22426c4ad395a6 0x3bc4a74d3d84ca 0x11c1d24d4384ca 0x135e01d84d69a8b) (w 0x2fe2549c0f31525 0x283c6584bf986a2 0x2aac24e4d4b8132 0xa943c04aab8936))) (q (q (w 0x746fb81d7178a 0x95402589b31d22 0x276447c81cc978b 0x19045e249d9841e) (w 0x29a653488de978b 0x1e3a6a8ca451469 0x361c21d4d5b88be 0x35962e2870f09fe)) (q (w 0x27625e5c3151795 0x31dc04f4d6f8312 0x35fe05b8e489afb 0x17c67758f130be1) (w 0x238a6c0c2d10c61 0x10942054d899f3e 0x364677f82ec884b 0x36a640a8c451159)))))))) (q (q (q (q (q (q (w 0x35126d5cddb1015 0x36a2526ca3d149a 0x2dc5614da98102 0x2b0e0718be11366) (w 0x9540c48bc503a9 0xc3c31f8da8978b 0x184a6d4cbc51d22 0x27c03f843108e6)) (q (w 0x36a203fc251041e 0x172218c6411802 0x3924016816b02ca 0x38c5f089b3016e) (w 0x2b9c3c04da98a52 0x36ee77288e29b5f 0x36f6071805d1365 0x3a446e8c92f11c5))) (q (q (w 0x14dc28789149ba7 0x375479989b89bab 0x171439b88e31e8e 0x10cc7488dd3061a) (w 0xed41db855f1ac6 0x9c6df89a7024e 0x7c14b8183031e 0x10c431f820f042a)) (q (w 0x14a42a686390c82 0xd3c2b08064852f 0x234c275812d1a52 0xc341a1835106da) (w 0x1eac0268adf0762 0x20448a881512c2 0xedc578829f054a 0x19628e8e911ba2)))) (q (q (q (w 0xd3e05e80b714f9 0x12d44698a910fe5 0x2464471849f094a 0xc3c31c864100ca) (w 0x6c414f40659d22 0x157c1da8127003a 0x16147c8851b0a7e 0x14a414b806506de)) (q (w 0x18fc12a820f042a 0x27a032cbc50862 0x3e4428d8549064e 0x10c412a821506de) (w 0x1346d7429780ca 0xb41f244eb9d22 0x249c1d880290062 0xc3c32084eb0063))) (q (q (w 0x13ac01443e59d22 0x10c41f286c9035e 0x18fc5e28e91061e 0x6be14982a50c72) (w 0x2f042788e391969 0x129446942938c72 0x17445a6862311c6 0xd8c47a8d7d0c26)) (q (w 0x94415281af06da 0x3a4448c80650c82 0x6be31f84310c72 0xd3c1db8bd31029) (w 0x3a4405e80b715e2 0x17c453e8dd287cb 0xa4c1db84450c26 0x9c6df83b5130a))))) (q (q (q (q (w 0x83c14f801f0032 0x19428e854704a2 0x190431c829707ca 0x20412a863f0862) (w 0xa440d74065842a 0x2494309406580ca 0xdb45618c7f0196 0x36a401881f300fe)) (q (w 0x94410a82910586 0x38c5e286390c7e 0xb4218804d016e 0x19040328be11366) (w 0x26cc05b802d019a 0x190403280e317c2 0xdbc28e4031841e 0x202a032cd2912e2))) (q (q (w 0x2afc6a9407f8e62 0xbe017834a8197 0x112a066c18b0b01 0x2cbc40d41af92aa) (w 0xb5a0f9c8890ff2 0xb3451c420f967e 0xa46252894884a3 0x49a149c0db1029)) (q (w 0x2d2a14bc15b151e 0x63452b434b9a3a 0x8c52b835687cb 0x111616f88e28863) (w 0xeca275cfbd024d 0x14121c3c3b5070e 0x266c36244f199c2 0x15045d845618e62)))) (q (q (q (w 0x17c6018825a8a83 0xc344a4c3e7074d 0x17444d5870b1d2e 0x3ad45018e630d9e) (w 0x35415282c3057e 0x1f8c08282150092 0x11743e0827512a2 0x22c432188a3113e)) (q (w 0x18ec4598e910c7e 0x22842028dd692ab 0xa943c3849f094a 0x9d44a887e301aa) (w 0x25543e08e9108da 0x190c45188b31162 0x186a4aac63f0c76 0x2f3c2008ab51932))) (q (q (w 0x1243ea499b864e 0x854582899b1357 0x235c39184bc9373 0xd3c05e8233076e) (w 0x8ce48f80a515e2 0x18ec22a89b912e5 0x26cc5a447238c7e 0x150c0968b130102)) (q (w 0xed44b88b0f061a 0x9c1db83d9156a 0x8545828dbf003e 0x13924dcc63f0c76) (w 0xc342a18b130102 0x25c41da8b0f025a 0x9400e83b7156a 0x26e41518af1069e)))))) (q (q (q (q (w 0x18fc31d8215160a 0x139631f89ab0e46 0x1c8e6df8af10545 0x2f72272c4e50f8d) (w 0x1c8c15283d91366 0x854473827501aa 0x3a5a4d5c4e50c7e 0x266c55a842b0842)) (q (w 0x10ae10a8b050e46 0x1c8c15283b715a5 0x11b4082821501aa 0xc3c36c8cb89337) (w 0x10e43d78a750e56 0xa941db83d90b66 0x4144cd80d50e46 0x10ac4b9863f042a))) (q (q (w 0x26ac272863f0c76 0x8cc2178b0e8857 0x35439182a5156a 0x2c144d5842b0092) (w 0x255431f863b042a 0x28da119ce910c86 0x8542e586070c56 0x10be11988ac8857)) (q (w 0x27a272c2a517b9 0x9c215851912e2 0x10ae632818f003e 0x3ec1758c311029) (w 0x10ac15180a5016e 0x3541528c6504be 0x12f2215c081042a 0xf5c1878b81131e)))) (q (q (q (w 0xbb40eb8b231c2a 0x1b3c00e8023076e 0x24a414945b38e42 0x35415280fb0b66) (w 0x1c8c05e80b7014a 0x2ca2149c081042a 0xed44c28519088e 0x2ea429681268b67)) (q (w 0x16cc0a085430b96 0x69c00f8027076a 0x10ac1498b1516d2 0x28c2149c0d5042a) (w 0x2c540d382971c6a 0x69e11b815b042a 0x8542e5862b0c0d 0x38d464a8b0a852f))) (q (q (w 0x741da82970a86 0x56c11b81a7004a 0x354149825d04b2 0x8cc748842f042a) (w 0x9740d38c8482b7 0x360a0d3c21504b2 0x11742254233852a 0xa4e22e8438846f)) (q (w 0x34ba14ac5f104ad 0x6a214bc30307fe 0x6146bd41a98a56 0x10be16e8a3c8857) (w 0x213a2d9c2d91311 0xb4c54945f185a6 0x1c8e1668b2e8c57 0x427c2cf1259))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,390663100894647685971235939760735902752782),(1,1805979736741134342),(23,6494033129051012604046),(24,1121499123834839191),(25,8892389092256384262289),(28,1094496220117393614),(31,123157785034785),(36,1117019163706990689),(43,104580717400684026562592794),(50,8929264581400738447502),(51,1117024664420090039),(52,2535548817783202240660741470543901),(53,29233222134314316329596798736378567027281979711510),(55,9298276038911934242894),(63,8264573724673114849302),(77,118477903405421912725274630),(85,414381199000584218),(89,1035858154019414039),(96,36574286124867380446691360),(98,1974305),(99,139100771704989),(100,96720965439677298788204576),(101,9298240006267967332522),(102,1062978719843836079),(106,133603280773303),(107,94904624852840169098043423),(109,10551816850933027127318),(110,10551816850933027127310),(111,10551816850933027094542),(112,10551816850382935736334),(114,8264843959342521901081),(115,123155772473377),(124,10470162465),(125,1277985),(127,279255615711453201),(140,14905419600110310195234),(150,1753174),(156,10847144907794660253702),(157,10847144912192706764806),(162,74962256293718160368320680),(163,136354475212833),(169,563009333223735355),(173,133603213631566),(179,8486497687635838484680),(183,91276187042908412123127846),(187,1342104577880981547),(188,1342130966160048171),(189,1342130966965354539),(190,131953946189999),(192,72846451628415734097707150),(207,212523165492200682788326650029407069528578917757329434),(211,1094477526070411414),(212,130304208887976),(214,1135039063264977071),(215,1292586425544015904),(217,127001244287006),(229,792729753094307879),(231,792729752825872427),(247,103916131229846),(248,481935743771099215),(249,708177871660764664016010477582),(250,1080963428250878096),(256,16616952421096962606098828193041743903),(260,11289668611578937106450),(261,11289920813158069854226),(262,11289920815357093109778),(263,3357586677029776121870),(268,1089973926376063130),(274,71946493676245762094934293854143373326),(275,11807033199941420187680),(277,4612231017211466842174),(281,851283145722814619),(282,1103507265045233832),(283,12987052816778924843040),(288,7302553858654304744000000899833896),(296,409860003831472150),(315,614054529363309102598229131288),(324,1414163272303001642),(325,1414163272303001626),(326,1414163272302936090),(327,1414162721943142426),(328,309514329630169992153807454239),(329,12987052816778589241376),(330,1121499123901980838),(331,9335079442423026983066),(350,2515308499047396165929477815418908),(362,94905289007684416478355482),(363,10551947470165694996494),(367,1117019163707261025),(369,132505849684113),(370,131945086574615),(371,123315045737123898500644930),(376,516126),(383,14794739153262386675778),(387,623996741465626865880520867872),(391,11677450286),(395,1059731987518835362877464117274),(397,3357586662186302021646),(398,12027664488512367419398),(399,846849518089030855946956030024),(406,126458401571015),(415,8560329705974331482318),(420,74962330121229603585056975),(421,247715023680618510),(422,1094502817254269082),(423,1135030263950303325),(425,2028466290842674116885172300431366),(426,132506923425937),(427,126458200187035),(429,19109802617489906538005272892369387551),(430,1486246157188956235),(431,69823878784447326914224270),(441,16711630906),(448,4685689757393953227730733590904858),(451,113813212414094),(457,1080990366620311591),(463,1504246261309063238),(464,1504246261309063182),(465,100953275899579284265820174),(466,1504245711217672206),(467,1540279456911474758),(469,1602463880180344178788912194641942),(486,1026937277300465809),(488,69823878784448976383066262),(493,1026944424327389329),(494,983070),(495,1085491219280551951),(496,1080987069898670224),(497,132506923163803),(498,1058472918307430542),(500,247615514129579597174357114886),(501,2332724718724998253256492586385414),(506,11437526324480443850790),(508,12470404365078758055954),(509,12470512451469814947858),(510,12470512453668838203410),(516,133055739773139),(518,1089991520709894331),(524,132503365976118),(526,2028471240184721324206693776793606),(530,134706416533715),(533,1085496717980688557),(535,10551893420373096783894),(536,7896138809287613046926),(538,16644841592),(539,133055538471123),(540,1585320401054597152),(541,1540279456911474710),(542,1540279456911376406),(543,1540278906820018198),(544,8412692696942356586638),(546,9150666050929377599642),(549,1585320401323098144),(551,1121523314097250473),(565,123314123386405014953541657),(570,8929237561452778873033),(573,136354476007638),(574,28723388447),(577,14362787863),(578,109412029908202684592807978),(579,1558296054712647754),(580,1558296054712647706),(581,1558296054712582170),(582,1558295504352788506),(584,133055739748507),(600,1117024664419754081),(603,2028478672963555933725056765018140),(604,2515266406971510306941989988876316),(606,1585320401323032608),(614,86447051359299933628129312),(615,1585320401323098192),(617,2213825479221526577166),(618,279240771163570190),(619,14508844000472858901004305),(620,2066251526631850164238),(621,18740564065534770753519638),(622,1094495120471548054),(623,20106885878558996460207921833785753627),(625,4612208489316584243260),(626,103908010033184),(627,12987052816778924777545),(628,240188175866973202366140203030),(629,8412539555311223431340),(630,12765628834750780792858),(631,102816284008602),(632,37781108803955435071840278),(633,16107307041),(634,120960977576123),(637,9150593985088197378198),(638,16926990841650492131688462),(639,436899747295903776),(640,37781108803954884980383758),(641,4612231017210124419128),(642,10551803340134145040406),(643,93700606493217123155779634),(644,127005875363889),(648,194620672491619),(649,37783396502000237560561704),(650,113643639274789055085649976),(652,15705358563),(653,16242229475),(654,16242262243),(664,9150666051479267909830),(665,16107618361),(666,2028404384168011861222355860865039),(672,1080992017096958119),(681,1621353597059530792),(682,1621361843598065704),(683,1121528813870399654),(688,455617245100933824002987909146),(689,1117020816129196200),(690,1117024664621220008),(698,120960977600719),(705,279253966913945622),(711,32947139636544433371283490),(712,1639378441399271468),(713,544999332492329016),(715,3539006),(718,8892375592454766067885),(719,1135039063399416012),(720,1135039063399415980),(721,10847144907794660253719),(722,1135039063399170220),(723,1058466322915647630),(726,1085481322938507406),(729,11142297321521979711530),(738,3440702),(748,16106397727),(752,297140974714950986839901093940),(753,136355616096376),(754,921139219441970303187357696050),(755,1121529913046393045),(757,4464634531228745654297),(758,1013423729169260689),(759,6863017556719449718934),(760,1288077324264357913),(761,9298276039463032750258),(763,68917073739273562312286415),(766,8929264587446643253417),(771,9298253512116429856951),(773,100954161428869262558674958),(776,131957033476281),(781,8892357580805170086086),(782,40046563386632417214437304985979387936),(787,76171477315281164491440278),(788,3407934),(789,1288055334031769617),(792,3506238),(793,68917073739274662092333259),(794,1058470169796796582),(795,3473470),(803,1751936541212688390),(804,13651153631026661179442),(805,1769950939722170374),(806,1787965338231652358),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,1823994135250616326),(810,1842008533760098310),(811,15089887040847405711394),(812,3449143),(813,3481903),(814,3514655),(815,3547451),(816,138554237534383),(818,601708682971479263127449272524),(819,11806461176816637050897),(820,3481873),(822,2028404385075001414378051304939543),(824,3514649),(825,3547417),(826,85771571437601),(827,3318043),(828,3416349),(829,3514653),(830,3121439),(834,1117015865104793657),(835,3547423),(836,14499591230488700059682),(837,53330340937759),(838,14794739135668052885538),(839,14499591248083033849922),(840,3187043),(841,16711598134),(842,3186983),(845,3186987),(848,3350827),(849,2213825487468602064910),(850,3800308532600788828174),(851,3547439),(853,247603725700719154157431570448),(854,1035930730847658126),(855,3186995),(858,3350835),(859,3383607),(861,240188175830079714218721099793),(863,3547447),(864,8966144560948835467414),(865,3383611),(866,32989308665882),(868,1135011021960085660),(869,113811198918825),(870,9298240006267967332527),(876,3547457),(877,3187015),(878,15089999657227509891106),(879,14647165200672710262850),(880,3285329),(881,3318091),(882,14942313105852063088706),(883,15052993570294320398402),(884,3318099),(886,252563344724350999822212415494),(887,32040223946947669793529928),(889,517946396431958042),(890,1121523315976298665),(891,3383631),(892,3481935),(893,3514703),(895,10551929453568162258970),(896,554653357262693450726152552480),(897,3187027),(899,1876193),(901,3383639),(902,2842967),(903,3449175),(904,3514711),(906,2842945),(907,2842911),(908,3514715),(909,1094503916833038551),(910,1067478470241165512),(911,846853145309220565352855535686),(913,10551803340134145040398),(915,37782916796570231252451357),(916,133056746512539),(918,29319698108430187871027217),(920,279240771163602966),(921,1135011021960126620),(922,2029358041783033077782),(923,3449191),(924,3481959),(925,8412701700842472407194),(930,1504253408134668358),(931,3416427),(932,3481963),(935,32947139672586426409041964),(937,29319661174409643805589529),(938,396364600662482975),(939,3383667),(940,8486322008206566809616),(941,3449203),(945,104576031436796394391986205),(947,102266997989527),(949,3088737),(950,8966153550553756844182),(953,792349331851433204911765389344),(954,3948017612972844769342),(956,3383358),(957,1193225992035504769351963476334033625973735442),(958,3383355),(959,119854888337465),(960,34088887386144),(961,3039553),(962,4612231017210392854588),(963,4464548965583262547993),(964,100954161410918086504693774),(965,34760417753075723381891134),(966,2454431560583041301546289728946210),(975,1139539912234213546),(982,856730678146176996341057290266),(988,15385665541237277081626),(993,1094498968896454834),(1010,20106885878558996460207921833785753618),(1015,122105972343534686463975458),(1022,1040432681274720431),(1031,1134975279509528599),(1035,436897547735777312),(1038,12618090910408166268950),(1053,68723436568618),(1055,12618090910408166268998),(1056,1040455772025577647),(1057,4243233078742872473638),(1058,309521584070535899066608844832),(1059,27808651550416138681237526),(1060,70730204155664050361450526),(1061,8966104026902922125513),(1062,1040432130981044275),(1063,270246216292581401),(1064,9297807599670978142223),(1065,522480785270915134),(1066,36574286124865180886564896),(1070,96768768655375),(1082,9150593984536695742522),(1090,53330005327897),(1111,32438814507037),(1114,74961296842252079128109070),(1117,86446239585456102966550542),(1118,1441220604195176480),(1121,12483674158),(1130,66524144861216),(1142,1116992771535101984),(1148,8892357563210970554536),(1152,1135006073687965820),(1155,3948017612972643303450),(1159,481918149437308975),(1168,1094495120471548102),(1169,16107118649),(1170,125359158403281),(1171,113813011112078),(1172,3383583),(1173,2629919),(1175,436899746759032864),(1176,11437373169657520209951),(1177,1292567181942718496),(1178,279249568330498086),(1179,10551947470165694996502),(1180,113257818472505),(1181,1058459725644046478),(1182,1116992767172804638),(1183,3449209),(1184,1697891148406128672),(1185,8264979067335235330075),(1186,1094503917638443206),(1187,16980508768),(1188,1540347076943732806),(1189,463901001410535438),(1190,12215238702),(1191,16926990841650492131713038),(1192,4612122915973915672605),(1193,1585320401054597151),(1195,34088149114895),(1196,136353266909241),(1197,3579078220201102409754),(1198,32989308600346),(1199,188022327369750),(1200,270241818246037521),(1201,2914864804417272725521),(1202,68723436552224),(1203,240186966941153587736965496854),(1204,4612095878432226017311),(1205,517946946456313882),(1206,153519073715405641344901922830),(1207,76171477310785255069171768),(1208,1040449725315760270),(1209,136354475982937),(1210,1058466873409683663),(1211,153518771299465282552003215374),(1212,74962256293719262832951494),(1213,1094495670428688586),(1214,8523422700980246069390),(1215,8412692695292820635790),(1216,1360113478899384334),(1217,1026937277166215368),(1218,1035945575932575886),(1219,1058448728514674830),(1221,136354474958935),(1222,1094478076094898346),(1223,1080983767806124125),(1224,2482463),(1225,117270269065076169429549090),(1226,131951864815675),(1227,11807033199945648136224),(1228,16980066362),(1230,108205613165563492789141574),(1231,12322861933837510909966),(1232,9187568539678377894089),(1233,5801308944721869720671272428625942),(1234,1080956830509482038),(1235,8412701699742960402574),(1236,120960977592518),(1238,1094498968359354550),(1239,11142315338119512449038),(1240,91282533294896190184472590),(1241,15033565217),(1242,544992735422562360),(1243,7637848342013284106256),(1245,282280554095039643588122443794),(1246,1396182408629731366),(1247,34456821090472030252523526),(1248,6126025544605040431963892701560870),(1249,9298276039463032791218),(1250,118211527385238),(1251,1067482319471370445),(1252,708163969013839053447290413078),(1253,10551974489564368805902),(1254,102266998014131),(1255,2629947),(1256,37782510797050629058805791),(1257,1044962122311065775),(1258,1085490661941551163),(1259,708167596529302768272017711126),(1260,596756014607177867081553363110),(1261,37782916774041237999452192),(1262,1441184870067208224),(1263,3514721),(1264,2892097),(1265,4612122915973915475997),(1266,8892398125847945208020),(1267,3383643),(1268,2892123),(1269,614091710584585833374241325254),(1270,3416379),(1271,2580767),(1272,86322065391674),(1273,614090803558139179633424580776),(1274,188030850195478),(1275,8412728729038447321295),(1276,1040449725382910154),(1277,1139531116141191322),(1278,2213825487468333629454),(1279,1026944424327389391),(1280,309521584070576447957808676896),(1281,36574286084318489246892064),(1282,2629943),(1283,1035927981598662798),(1284,97315168149536),(1285,10588710351726105116694),(1286,30789479956497),(1287,1292580927314640918),(1288,217903743633626957657296551958),(1289,193138595101796551330933891078),(1290,2547999),(1291,37783211944482009621430304),(1292,11745468561),(1293,309521583406471126811574272031),(1294,1040432131183337622),(1295,1139536064883155144),(1296,9150593984536427307062),(1297,129207784661167),(1298,3416445),(1299,963869287847886934),(1300,14315123807345938333762),(1301,120960977592474),(1302,1491007),(1303,109411771653782901061181479),(1305,16309330098),(1306,416),(1307,12617998514),(1309,8670811988390934077609),(1311,1094504467595583658),(1312,1139534415481421978),(1313,1508759207657734176),(1314,3416411),(1315,1094503917571162290),(1316,1135044010932404326),(1317,968388282987126926),(1318,195616893917576373410698878998),(1319,15032655903),(1320,13960339654),(1321,217903743633626957657296543758),(1322,120960977617103),(1323,1040432130981970062),(1324,1040443126635159694),(1325,7896143326083057901743),(1326,138548934582331),(1327,29319845736440270149992480),(1328,396364600662540310),(1329,14020088509751536091181),(1330,1053905541636317214),(1331,132503433502889),(1332,8634112177563386011744),(1333,1094498968963571890),(1334,1094498968963571893),(1335,4543799548086983209760318250287135),(1336,12618036865013211848726),(1337,102816149790865),(1338,113812004274351),(1339,108816532386240517144068136),(1340,9335147001365508194458),(1341,9150688574425945243852),(1342,1135030266030686301),(1343,129206173802669),(1344,1135039063399211180),(1345,133605831188693),(1346,29319698112930490037305361),(1347,86441110967250403264217105),(1348,37783211921947516931080224),(1349,3039543),(1350,481939041164967978),(1351,102816753819802),(1354,20771215915288153484462606280588328994),(1355,247613398103517356855681761286),(1356,247607957051759260403119570950),(1357,2170465435547780508135207559380998),(1358,14351864157160289329175),(1359,13872496542212319518776),(1360,13872496542762679066649),(1361,1135043453391888414),(1362,3416435),(1363,91277847263391892178780174),(1364,1292586425543950368),(1365,76170591763467142023053466),(1366,16643465271),(1367,4611951757196500664346),(1368,9150639005139001606187),(1369,66524279136286),(1370,1085492868750647503),(1371,13208332681418425950255),(1372,123159932780577),(1373,1072111387911689159028580286478),(1374,8966135553749580988598),(1375,15772434587),(1376,15772434575),(1378,1089973926376104090),(1379,1040432681274695830),(1380,1058448728581857422),(1381,2072606),(1382,13651108582383788974135),(1383,9335079442422691348680),(1384,1040455772025569454),(1386,17833426870879088896253966),(1387,103915594293390),(1388,96218677321870),(1389,11585073225236054728730),(1390,79167052046352),(1391,114363102445713),(1392,9663946783),(1393,9298086821201158496334),(1394,1058466323049865370),(1395,131951059410991),(1396,131953073455153),(1397,1035946125889749142),(1398,1013428127551529110),(1399,1094495120404332698),(1400,13960339611),(1401,8412728729038447386839),(1402,8412710711340798935190),(1403,8412710711340798976150),(1404,968388282987135177),(1405,118211594494102),(1406,120410617782426),(1407,1026944424662982860),(1408,16107962401),(1409,12765583798204147130397),(1411,1026944424931451080),(1412,1085491219147604166),(1414,1035928531555958934),(1415,133605831123122),(1416,12986944727088460570656),(1418,1094477526070542490),(1419,119311374598343),(1420,195616893917576365164294520846),(1421,1094498968963555482),(1422,8892339564757392293904),(1423,6715263390866586460175),(1424,6715398548333900587023),(1426,93696215596104448922165270),(1427,86441406115155582617075737),(1429,124807925784691),(1430,57128644878783260614418486),(1432,123615100178952994213257222),(1433,68916852234211894783967389),(1434,2028471242300489109524074929020934),(1435,8296213655892576266989453028089870),(1436,4612122917624525439038),(1437,127007620407462),(1438,14765744338),(1439,2351166),(1440,11806479191216153165853),(1441,66497856869826268782346380),(1442,118761685434439),(1443,62871485216827956612153484),(1447,12987052816778052313120),(1448,1058448728514699406),(1449,1117024664621220021),(1450,1117024664017354841),(1451,1040449725517127830),(1452,12765709902292852490266),(1453,97310940299296),(1454,123616539322239865447612450),(1455,32039965665507388009103366),(1456,1139539913509396685),(1457,1099011914909311159),(1458,26296202859679909463449626),(1459,26599578080272879938953242),(1461,1085494518957400233),(1462,122408351372412926619615298),(1463,481917599077490714),(1464,1526756559844163590),(1465,10588822942266880737311),(1466,12765709902292852555850),(1467,4243165518152533000218),(1468,4612122917624927993888),(1469,16980033590),(1470,15827824379233628250182),(1471,12214829110),(1472,8265082711149895884847),(1473,12765664862997775466522),(1474,9150638968851158327395),(1475,163425616602537183590800834566),(1476,1292583126337929242),(1477,198094285300995596590237564942),(1478,4746638487916962420415619037257760),(1479,16106594359),(1480,1080966172868272179),(1481,1085494518957334697),(1482,73450729886136926427529384),(1483,986402681496395916),(1484,72543814313632103021019278),(1485,2515308503280075497729613917339700),(1486,824256049930616982),(1487,1747464832456163372),(1488,1121523315976364201),(1489,1121529913046130869),(1490,927789357228875799),(1491,1414190210337841178),(1492,8966135536155247419546),(1493,1062978718636040394),(1494,129207784571087),(1495,1026919682966642856),(1497,1711502556964552764),(1498,1121529911972389045),(1499,198094285300995596590237564945),(1500,34088618950688),(1501,9298276039463033012434),(1502,1630361895557636173),(1503,86440483710397902728937489),(1504,120410617757883),(1505,12765664863547799822362),(1507,13318999609771288756258),(1508,1292566082363932698),(1509,103367400792108542871592982),(1510,8670983144970466771151),(1511,1040450275608510671),(1512,86441110967250403264249873),(1514,30789479899153),(1515,15368921145),(1516,12987624852547017867296),(1517,927841582420713487),(1518,34088887451680),(1519,3039294),(1520,15033663521),(1521,114852565067372739238002739),(1522,9298240006267967611082),(1523,76171292834334579537576138),(1524,9298240006267967471818),(1525,1585388571379499040),(1526,63140865388218089759925032312006836290),(1527,1765468785135386664),(1528,259998239548003133278443110434),(1529,108816532174561988472799270),(1530,120960977617099),(1531,1666430276203339874),(1532,120402764980251),(1533,120960976511003),(1534,129207382007965),(1535,96722736381154319212675104),(1536,1835041),(1537,12618117929806504124441),(1538,113652309244507546731610184),(1539,1378133375638200343),(1540,37480722140563735033741346),(1541,11806353090426855424025),(1542,153521491862174761384094679062),(1543,2809918),(1544,522480784197009458),(1545,1085494518957662409),(1546,100062068416566),(1547,1121523315976626377),(1548,8966203116541158547657),(1549,471007626116393116615566973361070117437462),(1550,1044962121573015718),(1551,623996742166823858302160109778),(1552,1094504467595583690),(1553,108203104088588605979025455),(1554,1139544311555875029),(1555,1139544311555612853),(1556,15100985398),(1557,12987070831177367224352),(1558,916177787583101432530488442964),(1559,1085496717980950733),(1561,86441110967258649668608026),(1562,1116994966062047287),(1563,7870367244415686439280907911430161),(1564,1094495120404332701),(1565,129207382007995),(1566,129207784669403),(1567,127008761258150),(1568,2312442300355490579888528234397719),(1569,1135043461982617789),(1570,355810211233259542),(1571,2312442301262406305528384630046738),(1572,111613048217754),(1573,1139544311555645621),(1574,103366643802269),(1575,129205234262173),(1576,2744382),(1577,132502896590993),(1578,1711436585663037499),(1579,4612122917624391122976),(1580,1026924631440031901),(1581,7018293144695921571928420030791706),(1582,74962256293718162583183510),(1583,118761684885527),(1584,120960977158219),(1585,1089992070801309908),(1586,1094477526137757862),(1587,1026942225773822109),(1588,262473513392659557448776220706),(1589,117269494288329120636485649),(1590,8560329705972183711912),(1591,1089973376687325334),(1592,1121523315238314134),(1593,12618090908207934595091),(1594,1085496717980852429),(1595,1121521666105204940),(1596,11806479191216354689056),(1597,1441220604195110944),(1598,123314123386405015691821122),(1600,4612122911575868964893),(1601,1135039063399309484),(1603,1121529911972421813),(1604,11289920815357093109783),(1605,9003105606939157643476),(1606,6863017558368784269427),(1607,1044962122311327951),(1608,1058466323519676623),(1609,3800425643785434152982),(1610,102816284008621),(1611,1040450824424702118),(1612,114363102486726),(1613,127008023118031),(1614,9150666051479267631279),(1615,8412701696994047139994),(1616,13651153627726985224245),(1617,4280162597888548552766),(1618,1139528365683449910),(1619,14020088512500852293692),(1620,1116978477548183583),(1621,1080983769818849307),(1622,32947139713105627372126242),(1623,13208413748962376736809),(1624,10551929453568162258958),(1625,52174511276858908223245567086349860904),(1627,63140865388218089501526482497327923234),(1629,517249969341432039186687935647780430217282),(1630,129206576603278),(1631,1058460275534569670),(1632,1085485721589465289),(1633,86441553801713007995387935),(1634,13651153631026661310514),(1635,118211460325577),(1636,103916332564659),(1637,1630397080533745738),(1638,1117010367546597430),(1639,16644489273),(1640,12214796342),(1641,1058448728716075162),(1642,819708462119526429),(1643,1094503917571096746),(1644,123707272953910),(1645,14020088505352482938909),(1646,15975961265830048743438),(1647,132505044336785),(1649,1085494515534741673),(1650,123615100291544634567647238),(1651,11806479223652149010464),(1652,114859759342597480827494432),(1653,14315123789751940145186),(1654,122407096840658888262115334),(1655,1026944424931295389),(1656,1441184319908610073),(1657,14905419600110645796898),(1658,102816485294234),(1659,9150404814659709632569),(1660,13651153631026661310546),(1661,1139531114798727325),(1662,1094503917571219669),(1663,132503365746742),(1664,37783174879837282938126358),(1665,117659958239255),(1666,1085463728873414798),(1667,1058449279075868826),(1668,8855446081008154804368),(1669,3652689537967054798854),(1670,113813011087535),(1671,199027308986435),(1672,132505044115611),(1673,122105197404644304371384354),(1674,1085463728604979342),(1675,1044962122311000233),(1676,1544801199621603384),(1677,6491138614733418638985928229855264),(1678,516151),(1679,13355929156954645700650),(1680,1040428282691272873),(1681,5801308944722312811832458984415264),(1682,1058471271926030543),(1683,626467483757186866425871523994),(1684,1040455773166624934),(1685,121509928083611),(1686,1139531115805499549),(1688,8523413693780991590574),(1689,1666447868322136114),(1690,8412701705241055846598),(1691,8929260061856581927062),(1692,16711942240),(1693,255045873673483133110347685906),(1694,2029358038484431085582),(1695,11031603344631304355874),(1696,117570471193471488694116358),(1697,247725469376651278),(1698,12322780866295170981919),(1699,11437499272096421175334),(1700,125908511481958),(1701,26297162157928485549760526),(1702,1044962121573064870),(1703,128107534688406),(1704,347),(1706,1040450275608436886),(1707,118211393167510),(1708,19949416053143706691321862),(1709,648571678628700176),(1710,8486511180284925698087),(1711,16616688732437931716369072554770653190),(1712,9298140864396686942298),(1714,542264284430116438528821035030),(1715,916151800548492188690220367922),(1716,129207784546474),(1717,113259361722383),(1718,12322888959833724805134),(1719,72846193189352766977728678),(1720,12617969311018801094687),(1721,1008892086827352125),(1722,927843788289327131),(1723,131953878859803),(1724,8264843959344266731547),(1725,1085496717980573866),(1726,1121521666105114775),(1727,8412557571358597644445),(1728,3506223),(1729,96768768688283),(1730,846779546095444138),(1731,120406858768467),(1732,131956429471833),(1733,8966176092743230144678),(1734,1094503917571063974),(1735,1094503917638443174),(1736,96723363809133160227536928),(1737,101716571013289),(1738,121510666354899),(1739,1139539913509134509),(1740,842269349196808334),(1741,9335147001363360571567),(1742,1080977166776803345),(1743,1135026963334570077),(1744,1116978476005138460),(1745,1117012560865607769),(1746,15101018170),(1747,12483035194),(1749,1135030266030170142),(1750,837701420219359255),(1752,7600878270131204579382),(1753,8486321992267675230262),(1754,1094495120404119727),(1755,100066027626524),(1756,1058470170803527855),(1757,1080987069696835665),(1758,8264934056631018258465),(1759,13960339627),(1760,86441553675605619815735313),(1761,69823878640316744065187990),(1762,1085496717980590253),(1763,12416573609),(1764,3948013103325701980174),(1765,96768768688143),(1766,3825655838),(1767,12214280222),(1769,1080987062045900832),(1771,990912328639144093),(1773,1135026959375114270),(1774,1085496716705767622),(1775,10469777441),(1776,1094503917571219657),(1777,8523233530552564129959),(1778,16174022686),(1779,213862125977699),(1781,1116994968142667834),(1782,1950150455992967218),(1784,9298212923638247186507),(1785,963883576465236046),(1786,1441184869798633497),(1787,11812593830),(1789,129208119345182),(1791,9298167934925336166493),(1793,111833718681875605451677746),(1794,73450914556265487358607560),(1795,13208386729564038815782),(1796,8670996655768945770638),(1797,9298086833846011830353),(1802,11812593819),(1803,9150666051479267508390),(1804,264948488215860273458540945422),(1805,76171182140359338062487722),(1806,1116991675178483832),(1807,1058472370632253582),(1808,9298122849998177460310),(1810,13355924648408021327914),(1811,1058449279075877039),(1813,3357663246472329019406),(1814,13651113095330339184727),(1815,66526426882078),(1818,124806650757288),(1819,8412557571359201657000),(1821,1135040163111444597),(1822,9150404784419448447030),(1823,111613048217770),(1824,1099011914909573335),(1825,123615100178952994213257234),(1826,990912328102273181),(1827,129207314825403),(1828,68915671624569631903293594),(1830,1035941169831927838),(1831,11437499272096421175318),(1832,8375664084311025746090),(1833,1040432130981970075),(1835,1139513522210095258),(1837,133605361377451),(1838,1843224),(1843,981870484633411611),(1845,8265123242997524987979),(1846,1035883993079472151),(1847,8633913996085943459883),(1849,117660226895895),(1853,1035926881885814886),(1854,1094495120404390089),(1855,11437373169657520111647),(1856,27586958531725566733702461551460960173513735553030),(1857,549957784193497929607120731413282958934050),(1859,1914089222441812010),(1861,136901614280855),(1862,8265069139324829949967),(1863,1621353597059670056),(1864,63),(1865,516143),(1868,6936696433977169379421),(1870,1950125162796302374),(1871,113811266068650),(1873,129208053096635),(1874,122406174417886809864421391),(1875,129206173704365),(1878,127005875372207),(1882,11806461196059500052505),(1884,1639378441399263276),(1885,777502516148493539412450148399),(1886,123323642009937538569273382),(1887,59485386955573298366970991795922845730),(1888,103916131229862),(1889,86441553765684210439553055),(1890,2028404384168196360188290884845583),(1891,9298248970029465772060),(1892,1116992773615460380),(1893,9298276025712023183453),(1895,222849156487367541195838472198),(1901,8117414163180929892500),(1902,14020088509750865256508),(1903,1099011915513651410),(1904,117269494108169190139822114),(1905,14955417426364607916704153666395979791),(1913,16107405345),(1914,1085492866602901649),(1916,15369650290),(1918,9298140877039728304144),(1919,138554572505149),(1920,1080983767805583387),(1921,1080992565912002603),(1928,206716307021912),(1933,8043744286519219970071),(1935,86447494243346117275418638),(1937,9335079424828693086362),(1938,2535548817784198423396314847182882),(1939,6863008500583537827867),(1940,32342123247850964247633937),(1943,16949685320931284633034605010952142854),(1946,13872496536165609562167),(1947,13208332681419566997542),(1948,1117005969499996217),(1953,72538648572195291275821096),(1957,927843781712404495),(1958,10551974491763392094230),(1960,1116958684124274711),(1961,131953476337832),(1962,1080990360245231687),(1963,1117005963795832910),(1965,1116994968679555130),(1967,1094503917571096749),(1968,1135043453861503065),(1969,9298275991627162722397),(1970,9298086840441269624910),(1972,1135039057962475613),(1974,1053900592759693335),(1978,284753715345052498618726211606),(1980,76171182131336742020923534),(1982,9298140900131283918875),(1986,990912328639266973),(1991,1040450275608486038),(1992,129207784521915),(1994,8043618171433854951451),(1996,1139531116342124698),(1998,1040455771018895529),(2003,74962256293718160435437736),(2004,1134973634403524632),(2007,9298167937122211668057),(2009,73450730016758360065032392),(2010,11584825526706189361181),(2011,11585118260681968443421),(2015,131947234058263),(2019,8929260079450915717270),(2023,1026941125121343645),(2024,626466576730762747728709083290),(2025,6752314571529672384654),(2027,102814739316764),(2028,129206576603281),(2029,118761349890134),(2030,103910358843423),(2031,945838393240854617),(2032,85768416796700),(2034,11745411121),(2037,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba496c0ef1a79 0xc2414b402f8236 0x255616e896c852f 0x268a4b6c2dd12ed) (w 0x3d435d42dd85ba 0x25de16d8c0c8d77 0x31a20b3c30302cd 0xb3407f49898222)) (q (w 0x266e0748ad481ff 0x54a4d1c52117e1 0x742184153859a 0x26ae7498d228863) (w 0xeaa266ce910999 0xbc442443ab85b6 0x212617b8b3485e3 0x21f5c2f707d5))) (q (q (w 0x3a4c66e4001859a 0xc5e16683169373 0x8921c0c2cd0701 0xb4455d422585a6) (w 0x1262fa80489463 0x286a16cc2d90d49 0x24cc06e42d385a6 0x4b2352c03b03ba)) (q (w 0x117406049338dfe 0xb141608e349437 0xb1655987fe8583 0x8da51cc1d91345) (w 0x202c17589e193c2 0x29c604c8a70947b 0x26f2548c63d10c1 0x255c73f4a05940a)))) (q (q (q (w 0x21760eb885c92af 0x1c76493871d0761 0x3a62157c2af14c5 0x298e2468487014a) (w 0x206a1a1c3430a81 0x74017454190a2 0x21463bc8720805f 0x3966ef80e50f8d)) (q (w 0x2d42549c26517b9 0x1c5c06e4ab39582 0x22442f44898912 0x22443747178f8a) (w 0x9d44434abb8fae 0x9ac2c94ac38f7a 0x345c0b28d2095a7 0x2284058887295ab))) (q (q (w 0x2f2445d4b05900a 0x3e5406e4b0b9cce 0x5645ce48bb9176 0x2c8e59f80dc9627) (w 0x1cc2594cdf111b1 0xf044974b2f8112 0x87c4df40f581ea 0x2d267488780966b)) (q (w 0x2d2e07180d117c1 0x215a5a6c2c51031 0x99c48b4b69986a 0x2b9c4aa4b9d90d6) (w 0x99c45e49559ad6 0x28ec0b08c649763 0x3a344054a3b827a 0x2f4e25288b2978b))))) (q (q (q (q (w 0x20545f8c0471159 0x1f7c15d8888981b 0x2f4c4504a5d94ba 0x30c63c689a297a7) (w 0xe9a47cc1eb11f1 0x102424e4c35862a 0xab44ed44098936 0x1bbe1bb86ee93b7)) (q (w 0xb6239ec6db0e79 0x1c74187816d006a 0xc142bf8db90b0e 0x6a42c3436186c2) (w 0xdb47e741a98afe 0xab4101891c8b0f 0x22b2147c28d051e 0x264408491d9eaa))) (q (q (w 0xdc461c4c6990ce 0x31fe01a83a49873 0x31a2642c0990a09 0x10ec1d38d711b62) (w 0x1e02634c3a71c9a 0xef41734cb595d2 0x193a65cc44b0872 0x5443128ce90342)) (q (w 0x262266ec2ed05d6 0x20624c4c289032a 0x67a670c7b504ea 0x3264660419f866e) (w 0x300264cc321156a 0x190c40a4d178c7a 0x12de1c184b69a47 0x17aa697c6bf0b2d)))) (q (q (q (w 0xd641d045eb87e2 0x354e7338f949a7b 0x25726b1c2ab0fc5 0x3c9c42f4da982ea) (w 0x1eac07982249b5f 0x20c4479889715ce 0x374671788189b63 0xbac25e819f0895)) (q (w 0x19e4367872113ba 0xaac166867f1252 0x376657780389bab 0x193a6efc2750f65) (w 0x9841318ceb02de 0xddc1bf857082df 0x55c0a785389bd3 0x1f545568c0a9bdf))) (q (q (w 0x2204287887e9817 0x36ce6d988689be3 0x10726fcc45d102d 0x1d0c2aa4dfd8676) (w 0x383637d83a49c03 0x10fa707c69f02f5 0x130407d4e11981e 0xc6454b4e139802)) (q (w 0x37a419883f707da 0x34f43ba850f074a 0x18dc3a486f906b2 0x388e66785029a7b) (w 0x14c2714c36f1a19 0xc2a298c5450c1a 0x12322a2ccfd1bc2 0x1702306c3f10162)))))) (q (q (q (q (q (w 0xec1124cfd97be 0x183c14a4de183ba 0x16f41f88d608c1f 0x38b445c4d618b82) (w 0x149428f88cb11ee 0x23de22e83a69173 0x38b63d5803b1029 0x1f44717c0ef1029)) (q (w 0x38ce6f085969c63 0x24da71cc7110875 0x2c9a495c8bd1256 0x2c9e3eb881b1efa) (w 0x1ab25d5c36f1755 0xe442da46ad80a2 0x28246fb4e4b871a 0x127c24d8d9e9413))) (q (q (w 0x395631f87f29c9b 0x7d272cc03509a9 0x18bc71f41f5823a 0x165a317ca3f19ae) (w 0x7dc00e81d51bda 0x29740c48a37053e 0x36dc3ee82a50fee 0x35452e4db79caa)) (q (w 0x36a41874ded854a 0x295c74887df0fe2 0x8c00e80bd19ae 0x1fa402480a5004a) (w 0x37b472a87f70c86 0x1fba71fc7f30c76 0xcbc4b28bdd16da 0x2c54185830f0fbe)))) (q (q (q (w 0x3a441b3840314ae 0x126c6ff80270042 0x1fb424f8d9f1c7e 0x1fe43f087db0fd6) (w 0x1fdc32187e90092 0x1fcc31d8ded1caa 0x13fc2fd84e28fdf 0x1e1c3d94dff97ba)) (q (w 0x39543fb86430fd2 0x1fcc31d8ded0f0f 0x3b0416547b38fde 0x50c6b78a37192a) (w 0x337c3c847ef8c76 0x1fcc62289610fc6 0x7bc04087d9192b 0x1fcc31d82a50596))) (q (q (w 0x187a0f7ce91061e 0xa7c2c48777069e 0x16f40c785850eae 0x38dc5b5850d0a3a) (w 0x1fe40f78a3703ee 0x3a443d98ec70fea 0x1fa402487ef0c76 0x1fcc72a87f70c86)) (q (w 0x2047ed41ef8fda 0x1cc45bb845507ce 0x3f5c3f384ff1822 0x7dc05280bd069e) (w 0x3b1c3fa8a37053e 0x1fdc32187e90c76 0x1ecc0f781831caa 0x39320c1c7f31d22))))) (q (q (q (q (w 0x60c1528ca7069e 0x18ec3fc87790eee 0x1fdc3f986430fd2 0x3a443d987f51caa) (w 0x1f8c32e8c328307 0x1e4404082e3062e 0x295c18786a5192a 0x3934052801d0fb2)) (q (w 0x1fa40248e911b3e 0x1f7c72a87f70c86 0x1fcc31d818314ba 0xc5e6d08a0083df) (w 0x1fa472a87f703de 0x1ecc3fa87f90c86 0x18ec0c18a5d1d22 0x393418b41ef8fe6))) (q (q (w 0x60c52e81ef0046 0x39543fb87b30fea 0x18ec3fc86430fd2 0x1fca0c1ce910fe6) (w 0x29720f7ce910f0e 0x2a5218bc2a5053e 0x76c0ec826f169e 0x1de43c08bdd0e42)) (q (w 0x7bc6cf836d0fc6 0x8452b830f062e 0x1240c18025004e 0x1fdc3f087db0fd6) (w 0x1fe432187e91caa 0x60e74887f30c76 0x3b240f7ce9117b9 0x2aaa18bce550306)))) (q (q (q (w 0x297427a834f1892 0x127c6cf8317054a 0x1fcc32187e90c76 0x1b9468f87e2862f) (w 0x75c67983b10c3a 0x24bc46a8747076e 0x13fc23284690c52 0x9c0c7830f0fe2)) (q (w 0x1fac0b68189003e 0x1fa43fb87e10fb6 0x3b243ee8e910c86 0xad418b8e550306) (w 0x1fcc31d8a5d0ff2 0x160c336830e862f 0x1f6c3f58db711aa 0x1f7474887f70fc2))) (q (q (w 0xad472a81831d92 0x3f5c51b81f70ff2 0x29741528317053e 0x3b245ee87f30c76) (w 0x3f847488e550306 0x60e3f986430fd2 0x385a18bc5af0a8d 0x32c20b4c54702d2)) (q (w 0x1a1c35f82ef12ae 0x75c5dc44f58db2 0x160670d85808a8f 0x1f522d7c3870615) (w 0x11cc7d9461d8112 0x1bdc1cf461f8606 0x33245a1466d8e42 0x35242d746f7842e))))))) (q (q (q (q (q (q (w 0x27a424345af864e 0x2f3c20085ae8f0f 0x1f0e10887c28f67 0x20ba3f3c64310f1) (w 0x1fb608881151c4a 0x1fbe47089071145 0x37c06d80371a81 0x33c46af47f5859a)) (q (w 0x27a631f891492af 0x30c2428ce9110a1 0x8b40ce841b0672 0x2f745dc8593136a) (w 0x2144225843906fa 0x41474888991066 0x1f4e3e9846d04ea 0x1f4e3e989e91235))) (q (q (w 0x205c25083bd0dcd 0x277c588846b09fe 0x9c45dc48338c62 0x11b4542485183b6) (w 0x239244cc10504ea 0x1f4e48a87d30c86 0x2bc39880750919 0xe82472c6310e32)) (q (w 0x12641a8849f1486 0x2fac24a4915893a 0x2e2c49483510e42 0x245648a80a501ba) (w 0x32045ee867b033d 0x246e25a863113c6 0x3edc4f4c9ef0e45 0xfcc0498c1a93df)))) (q (q (q (w 0x28061178a1c87e7 0x11aa521c0270769 0x99c5ee4a859662 0x119427f4a958dba) (w 0xf0c08c8b6d0dca 0x339c33381df078a 0x122598c7790d9e 0x1c545ac4b438286)) (q (w 0xf2465f471598f6 0x2f7414185828793 0x17e45ee4b598e62 0x3ab410888f89717) (w 0xfbc2e04beb8ffa 0x1d3432386df03fe 0x5542c88c090e96 0x24d419a800d0342))) (q (q (w 0x165c3538e07038e 0x18a455286370e72 0x7fe2878a8d06f6 0x17321f7c3031931) (w 0x326a2c8c42d0846 0xe8c54346df87aa 0x36343e943a3807a 0x12842518a288e97)) (q (w 0x306e33684ce8e9b 0x216a535ca6b0fa5 0x22c2618c797007a 0x3972619c7af007a) (w 0x14b411a4c498112 0xf561ea83b0846b 0x34322e7c5cf0fa5 0x194264ac327004a))))) (q (q (q (q (w 0x9841f8807b056e 0x93c21f82ed04c6 0x24a432c870f0d9e 0x26437f89770d02) (w 0xed44368129061a 0x32a446b87f703aa 0x1440128431118a 0x325440c80bd016e)) (q (w 0x9fc052883511f6 0x25de6c181d71d22 0x146c4218db91221 0x56c094830d0fa6) (w 0x9435681d51a1a 0x24241cb8e9100a2 0x3b43ea497792ee 0x38740d58e9e81db))) (q (q (w 0x25dc3658cf5053e 0x23f46b789168357 0x3cc3c046cb8286 0x73402581d70f5e) (w 0x206414f82a503aa 0x25de58a886d1a3a 0x1e045ee81df1dc1 0x20d447d889b153a)) (q (w 0x2a1a64ac0f30296 0x3cc64a8cbf9416 0xa9415181f71162 0x21b468e8819053e) (w 0x56453987af0252 0x6ac4bb8b150292 0x24446e488d68293 0x34f447c8dca92ef)))) (q (q (q (w 0x23ec44d8617122e 0x1d6c2de88fd106a 0xd642b881f70b8a 0x185e31b87490a1e) (w 0x2b0455981810d99 0x23f448f86171222 0x60646b81ab1162 0x206465480430635)) (q (w 0x15c40cd83f71ab2 0x143c1ac8e250b82 0x1fdc09e86351222 0x1d240c082c71e46) (w 0x235c2e286370eb6 0x6dc13f88fd1136 0xa7c67a851b1162 0x1f4c0fb8e91158a))) (q (q (w 0x6060a489090356 0x239c0808b5b1bed 0x3c8c52087f7027a 0xa7c15288fd19f6) (w 0x1d40aa8a988203 0x381c0c987810022 0x206407989631086 0x299c3d78129024e)) (q (w 0x176c48b8c531ade 0x16f41f38101123e 0x171439b875b0b82 0x60451189110a1e) (w 0x33d414f8ac5054a 0x23ec44d81f71d22 0x242445888fd106a 0x52428d87d30356)))))) (q (q (q (q (q (w 0x366470e41018546 0x5260c58cf516a2 0xa7c70e802114fd 0x5260a4818b19ea) (w 0x5946c786cb1589 0xa8c0a48d21027e 0x7409fc18b0202 0x1ebc07688188293)) (q (w 0x10140108bc082cb 0x267c5fd8bd08303 0x18c424f86f90cba 0xc6e1e0892f0c6e) (w 0x14743218c9d1589 0x29401a831b11ce 0x604318865d17a2 0x206445881650292))) (q (q (w 0x606748804b0f5e 0x2940c081890201 0x3a44318865d17a2 0x5943d788b11032) (w 0x3d444b141818096 0x1ebc45888191d22 0x604462804b02ca 0x242420d8ca282cb)) (q (w 0x14741f688410eea 0x312443681a70fa6 0x4405286471452 0x239c1d28bd1061a) (w 0xeec37c865d0102 0x258c47283bf0782 0x226c4bb86370c62 0x235c1ac883511f6)))) (q (q (q (w 0x3a4401a80ed1222 0x5940a488b11032 0x3b402587ae81db 0x3f7c22540ed80a2) (w 0x265477987808293 0x1ddc5f141659106 0x6063bc86c50156 0x21ca18dc0471645)) (q (w 0xc6c45988a112d2 0xefe0d0858e8777 0x1ed230bcadd0f25 0x40e30b810301e6) (w 0x185e1f885d310a5 0x18d605882ad0515 0x26221f9c0af07e5 0x1b2e0a8820304c2))) (q (q (w 0x258e1e08aa9150d 0x25de1b68c671f09 0xdb42ba85f70929 0x2c1c4fb8cc68aeb) (w 0x28fc3e945758aea 0x101620287d28bef 0x1f4a10dc5b70435 0x84c3e942118422)) (q (w 0x17a62f487d28427 0x1f4a2e5c5cb0fa5 0x17343e945c98b92 0x145e28b87d28b9b) (w 0x1f4a28ec5b70a39 0x171c3e945c38b86 0x102e2db840a8b8f 0x1f4a200c4010fa5))))) (q (q (q (q (w 0x8543e944038806 0x1ca62db8728842b 0x146a4c4caef0fa5 0x2c6c3e9451b8b6e) (w 0x29065dd87d2947f 0x1f4a533cbb50fa5 0x30943e94a73983e 0x2a6660c87d294ff)) (q (w 0x1f4a4a2c9450fa5 0x2c3c3e94a839506 0x179e2f387d29553 0x1f4a559cc210fa5) (w 0x16dc63149219242 0x2bbe64587d295bb 0x1f4a587cb950fa5 0x212c3e949eb93d6))) (q (q (w 0x26862db89a09097 0x34da55ecabd0fa5 0x29b43e94b1b8b6e 0x2c8e2db8c6e94db) (w 0x2b125adcbe70fa5 0x16dc2484ac58b6e 0x270e4e187d28923 0x1f4a2f9c5f30fa5)) (q (w 0x39043e94b959c0a 0x29e653c87d2976b 0x1f4a5ddc5b71c75 0x26343e94b6396c6) (w 0x2f8e63287d2931b 0x1f4a5f3cc870fa5 0x396c3e949ad935a 0x2ea65d487d297f7)))) (q (q (q (w 0x1f4a26ec4dd0fa5 0x39f43e9434d869a 0x1b0636087d29833 0x1f4a60fcc4b0fa5) (w 0x2e8c3e946078c0e 0x308661387d29747 0x1f4a612ccd70fa5 0x3d7c3e946278c4e)) (q (w 0x25be2db896e984f 0x1f4a1a4c5b70691 0x16dc6b34c4b9dbe 0x11d62db847498c7) (w 0x1f4a632c5b71f8d 0x36d43e94c6f9b36 0x17f62db85fc990f 0x1f4a206c5b70819))) (q (q (w 0x25ec3e940398072 0x35606a87d292f7 0x1ba332c6650fa5 0x2c543e9406f8b6e) (w 0x291e52387d2962b 0x1f4a645cd8f0fa5 0x69c3e9415b82b6 0x8662db8218834f)) (q (w 0x19221bc5b7086d 0x28cc3e940658b6e 0x10962db84249467 0x1f4a204c5b70811) (w 0x37643e9471b8e36 0xa3e2db828e992b 0x1f4a61ccc390fa5 0x28ec3e9476d8eda)))))))) (q (q (q (q (q (q (q (w 0x18be31787d29477 0x1f4a3e1c7c30fa5 0x16dc45c45458a8a 0x1ece3d987d28b6f) (w 0x1f4a30fc61f0fa5 0x362c3e948b997d6 0x16462c887d297d7 0x89a3e9c9951105)) (q (w 0x23a24cac7790d9e 0x12b44834ca39ec2 0x79409349079d22 0x80c2c14ca983d2) (w 0x33260118eda998f 0x335e31b850f1d0d 0x337e464845d11ad 0x21fa678ce9d0b2d))) (q (q (w 0x38268ec8811086 0x1d842f240e19416 0x347e1018b6e9417 0x278a69bc9e310dd) (w 0x11547114d3d81fa 0x10626a4c86d1d22 0x1f7422a886b13c6 0x18e469b44199d22)) (q (w 0x11dc3dd886101fa 0x3f674887dd08aa 0x10663ee8cd50831 0x10644308d4919b1) (w 0x18e423d40fd81fa 0x3f654880fd09ee 0x19044308d3d0f75 0x3f443787dd08aa)))) (q (q (q (w 0x388c43644199d22 0x3f4437841908f7 0x188207ec4551d22 0x10662e98ca7096e) (w 0x28b422a85f51c45 0x12dc320886c896f 0x303c40e44b799b2 0x11ee22a847a903b)) (q (w 0x13fc19886470e99 0x20740498097102e 0xaa45ae8bb893c7 0x175c5c585f90dce) (w 0x1c8426745f98baa 0x1eec07787fe899f 0x2a460fb85cc945b 0x31e25aecccf00d5))) (q (q (w 0x13625c5ca2d199e 0x1b346364c7984be 0xd961b28e4499ab 0x3a7a66cc5170d99) (w 0x9042f24d3782fe 0x1a3432b87610e86 0x3afa120c26104c6 0x1a143b9476183b6)) (q (w 0x99c4a086009a7b 0x3a4054831a9283 0x92c2d182489a93 0xd061a08c968b47) (w 0x2f82268c4d11801 0x302268c4d10c7a 0x2bfc4368861199e 0x1744516845518ee))))) (q (q (q (q (w 0x2bf428c8865176a 0x325e2028499093e 0x21ac3cb8ef500c1 0x12f26afc8650782) (w 0x19b65168d5f0cda 0x218425f86411481 0x216c010801b0cda 0x2484425830d068a)) (q (w 0x127c1a88c19192e 0x12644c48afd0616 0x14645368405147e 0x31dc3328e4710ca) (w 0x219455e840515fa 0x29b605e8abc8cdb 0x2a0c3368b7b1481 0x1262336ca6d080a))) (q (q (w 0x101455e866d017a 0x10145fa897a8cdb 0x2a462e88a9094db 0x215c1588a170516) (w 0x131c3ee886f145a 0x36c0408af50992 0x1a1c20280a50ffe 0x2184225872b0cbe)) (q (w 0x1154516886515e6 0x215c1668a6d093e 0x132c5c5886e97eb 0xb3451685050fba) (w 0x2bf40408c770ffe 0x101442b8bf50d82 0x112c39586870db2 0x28b44328af310c2)))) (q (q (q (w 0x2e2e536849f08aa 0x31dc0408b5d0f75 0x218c24983890d82 0x1a1c36c8859103e) (w 0x2184225872b0ce6 0x1154516886515e6 0x3a443ff8a6d093e 0xe262028b8b1782)) (q (w 0x2bc41db84e90ffd 0x14644308ae5014a 0x212c5e78e91160e 0x19b42028865145a) (w 0x13740408a6d093e 0x336c5bf484b8712 0x14142c4867f144a 0x215c3ff87dd0b0a))) (q (q (w 0x124c7238c3917f6 0x204536849f145a 0x124e202838909ba 0x12f4225846717d9) (w 0x2622233c7210eee 0x285a249c49306e2 0x218424f8a2d182a 0x319c3ee82b1160e)) (q (w 0x14641928a1f10de 0x21941c489210cda 0x1a43ff4b5d94da 0x2d742e885cd03ee) (w 0x216440f886310ae 0x218463387dd080a 0xc9450f886f160e 0xe24490866d0a32)))))) (q (q (q (q (q (w 0x1a62498a6d10ca 0x8452681d51071 0x3a445e08bfb06a2 0x14642a180690ffe) (w 0x19b42028a2d0926 0x13740408921061a 0x1a6425885b0712 0x1d0460243899a06)) (q (w 0x19b61f8831e8927 0x218c5b68e3d0925 0xaf2249c86d10b2 0x5540ce83390bf2) (w 0x89c75a89b50b26 0x1b3c43687bb199e 0x205c3498b790946 0x217c74884ff0ef2))) (q (q (w 0x216440f886308aa 0x218407e80bf145a 0xce425c4227896e 0x11ec6678a9f136a) (w 0x3f405f885910c6 0x205c1be85c5127e 0x115425b886109fe 0x89c240886d145a)) (q (w 0x228a07ece910d26 0x356c3d142279be6 0x11ee31f8dba857b 0x239a25bc0811461) (w 0x99c17545f99d96 0x1d061f88c108d27 0x1f2a41cc9e10d25 0x1544300484b88da)))) (q (q (q (w 0x39ec0998cf08aa3 0x14a4293830f18da 0x3a440918125023e 0x3a4469749e190ca) (w 0x92c04787ca945b 0x3a4431f8cf7145a 0x2ed45138a3303ee 0x219408f81250246)) (q (w 0x2196293852d16c6 0x212c7488bd70a05 0x18fc47e870711ba 0x48c08f890110ca) (w 0x212c2814865824a 0x23f438388dd1d22 0x48c08f89010c7e 0x2f5c47e484b824a))) (q (q (w 0x1ab2425c84b0c7e 0x23c43ba88a7191e 0x18fc47e89e1019a 0x2d8c57781f707ce) (w 0x12944258a331df2 0x14b42938865119a 0x3a4429585290612 0x47c480870711ba)) (q (w 0x1f2a066c1250246 0x3a443bc86cf1d6a 0x21f438388dd055a 0x48c08f8901019a) (w 0x18ec31f88fd024a 0x1344d940cd91ea 0x186c4dc8596823f 0x8401a8e9107fe))))) (q (q (q (q (w 0x48e0668793020e 0x184c4d581290c1d 0x97c3ec8b03038a 0x33c522865b0cba) (w 0x18a431b863117aa 0x102c21284270846 0x1e4c08381dd07ce 0x186c40a41079012)) (q (w 0x43409181070802 0x20422184470f6a 0x8400b801d006a 0x206427b8e91061e) (w 0x27c06680510092 0x1ed444c83dc820f 0x844fc83b70f26 0x41c04f8e91061e))) (q (q (w 0x346421d410780a2 0x129c3c384bc8247 0x941db80cf0fb2 0xed41d983510036) (w 0x111c1f38107021a 0x109c6918c011016 0x27c1ff88090846 0x4961ec8ade820f)) (q (w 0x205404f8447020e 0xfbc4c1861a820f 0x41c40a8309819a 0xeba083c09f088e) (w 0xed21d7c04d079a 0x3a4472c440b809a 0x33404089ff1802 0x1352212c107075a)))) (q (q (q (w 0x14a604085279d22 0x3e2295c035020e 0x5c29580e3019e 0x108c213840b003a) (w 0xec26a40cf884a 0x33c1da440b9d22 0x10960588b88819f 0xb763d0879905ba)) (q (w 0x2a6c0dd826d05dd 0x239454680410d9e 0x143c26a877910a2 0x1e8416e87a902b6) (w 0x1e3c3d3836d06de 0xe5c74887a50f36 0x102e1f3840b06a2 0x14bc0328b3b0f65))) (q (q (w 0x135e0ee84d68a57 0x95426b82a305b9 0x9c012852b0252 0xd441f3840b06da) (w 0x110c06783b30206 0x24da16ec081020e 0xa643cc840b884a 0x10963d08b49054a)) (q (w 0x34c086842713fd 0x121c6a9849f14c6 0x354406683e7091a 0x9c401b895681a7) (w 0x1a1c17780df01b6 0x21dc15485970db2 0x223c41488cb0f8a 0x3a44152829901a6))))))) (q (q (q (q (q (q (w 0x40c5a440378206 0x10941d9801b006e 0x7440eb81d504aa 0xc3c1b68027004a) (w 0xd440818e9105ba 0x2041f38107019e 0x17201bc0cf0042 0x13940da405d8a8e)) (q (w 0x542cf805d00b6 0x3a2c13d8639024e 0x11140668c0104be 0xf5c1ec83d30a56) (w 0x94c2218e910766 0xdbc1b18037009a 0x9c06780250036 0xc4655401b819e))) (q (q (w 0x1d6c2e08a690962 0x95c0fb85c50e62 0xf9c0408e910a56 0x220a018c4010886) (w 0x95415188d30816 0x30041f380810062 0xecc1eb83cd07b2 0x13400d8351020e)) (q (w 0x9c1b7836d006e 0x6e06680cf004a 0x27a018c0cd075d 0x111c04f401b8036) (w 0x3ebc48f401b8036 0x1e8c77e84bc806f 0x17631d881a80b7 0x365200dc01b0139)))) (q (q (q (w 0x18fc66740cf891e 0x41e066830a81a7 0x287a0dac0cd15ed 0x3344ff4257819a) (w 0xb760668afe8533 0x25fa185c0cd12f1 0x3345394363819a 0x49e0668126875f)) (q (w 0x24921e9c0cd18ed 0x3346334425819a 0x110e06689ea884f 0x25f2222c0cd1a69) (w 0x33439d448f819a 0x139606689a689af 0xf42295c0cd159d 0x33422043d1819a))) (q (q (w 0x14b60668d268883 0x27da1edc0cd07b5 0x33455a4547819a 0x1c1e0668e368b3f) (w 0x29e239dc0cd1c91 0x33457a4775819a 0x1e3e0668dc28f0f 0x327a360c0cd0d81)) (q (w 0x33430d47b3819a 0x1f2e0668f228c37 0x18ca425c0cd1fa1 0x33477a4633819a) (w 0x1996066866490cb 0x33ba43ec0cd160d 0x3345994899819a 0x23360668c58914f))))) (q (q (q (q (w 0xf3246ec0cd175d 0x33469243cd819a 0x23d60668d7e91e3 0x2762275c0cd09d5) (w 0x3346be48fd819a 0x1c76066871c9203 0x161a492c0cd1931 0x33447c4587819a)) (q (w 0xd7e066835e91f3 0xd824bcc0cd1c11 0x3342a24361819a 0x25f60668c6e8a8b) (w 0x25da45cc0cd1171 0x3341f74977819a 0x15d6066857487df 0x2bca4bfc0cd1951))) (q (q (w 0x2dc41fe40cd819a 0x324c708840f00f2 0x13543988043062a 0x2846fe80a29307) (w 0x9145dc49a786fa 0x26e66288d449357 0x276617b82f919f1 0xbd446181751519)) (q (w 0xb3643882cd05f2 0x3e3a4f0c45f0f7d 0xe924f5cbcf0036 0x2a3437d816d1b96) (w 0xbe417a82f30c62 0x27fe31d889c93ef 0x226a4fbc2cf13ed 0x15446a8a1f8c7e)))) (q (q (q (w 0x18c437d83a5073e 0x1e6c16782f505e6 0x1564fb81d703da 0x360437d8d451005) (w 0x8fc4a682f505e6 0x223202ac88b00aa 0x26f40948d4d11ee 0x36042cb87110d7e)) (q (w 0x8fc17b82f3129a 0x624690439f859e 0x226c448839f11f2 0x1542ad863f0c86) (w 0x34da2adc21303ee 0x145417449f791f2 0x99c1cf81b90a9a 0x226c44889bd1a1e))) (q (q (w 0x1b3c3b486bf0e8e 0x18a4546863f0c86 0xbe417a87790b2e 0x253402a82cf0ace) (w 0x27ac44642e9847e 0x49c4fb82e8873f 0x84c31d889d0ab6 0x27aa174c05503ee)) (q (w 0x3f74448451587a6 0x226c13386430536 0x2a340b688030c7e 0x156e16782f505f2) (w 0x156a314cb391121 0x11741cf42e985d2 0x1d5c3b4860308aa 0x227413385d313b2)))))) (q (q (q (q (q (w 0x190c31d889b1122 0x1efa1cfc0550c7e 0xe7c174455b811e 0x1c442ad895e85d3) (w 0xbe410185c10eba 0xa0c498439f85ee 0x1efc1328df50be2 0x1c4c36c86870d7e)) (q (w 0x200c2adc09912be 0x226a4a6c2e910e2 0x18fc4d1893f0c0a 0x1e6c0fc81df0d02) (w 0x13c6a1892d1396 0x14bc17d8823006a 0x9944f58455059a 0x21c44a6888d0f7e))) (q (q (w 0x11120fcc05505d2 0xc9c44881f90882 0x224205888f13d6 0x1efc07782f705ea) (w 0xba4438894d111a 0x18cc58441f980aa 0x224205888f03f2 0xbdc17a87bf01de)) (q (w 0x27ac19382e910e2 0x200c02a894d111a 0x7e607887be80ab 0x1efa166c8cd1c4d) (w 0x8d2174c2ab109e 0x312c5238dc51726 0x21c217dc4050a2e 0x223a205cbff117a)))) (q (q (q (w 0x1d5c4ec82fb16ea 0x99c20586cf13ce 0x18fc31d889b113a 0x15444a82f705ea) (w 0xab434942fb85b6 0x1da455087be9047 0xbec448492d8eae 0x208c50f42fb8c86)) (q (w 0x2b24438863b113a 0xf436c879b03da 0x257c6a58713006a 0x7e417d888d0132) (w 0xbdc17986431122 0x7e616d8055112a 0x156e4f5855b1119 0x253628b8c750a89))) (q (q (w 0xdac4afcc910c35 0xd6c446888f064e 0x156c4a68203073e 0x15444a82f705f2) (w 0x7e60fc888b036e 0x21c40c58ce30599 0xb3602a889503f2 0xd46a582fb1119)) (q (w 0x225417b82f31592 0x29c17442fb80aa 0x1f8407482fb10e2 0x1e0c20540e9859a) (w 0x22742fb826713b2 0x18fc31d85ab1136 0xb6c02a88950316 0x3a40f6879b01e6))))) (q (q (q (q (w 0x3a40fc887081d3 0xbdc17c8acc81d3 0x123438689f483f3 0x223c44680b10132) (w 0xbd44a688f113d6 0x15444a851705ee 0xb344dc888a859b 0x20f416d82f505e6)) (q (w 0xb6c5ef42cd81d2 0x22420fcc2cd03f2 0x21f46a587e101d6 0x27e4191888d084e) (w 0xd4211859f0c36 0xdac4bc8ae50936 0x15444a82f705e6 0x41c216871a81d7))) (q (q (w 0x145c54c8c2f176a 0xbd417989b8859b 0x27ac193895e85d3 0x2f407542fb86d6) (w 0x20f416d82e91116 0x3ae0fc887101d2 0x227432184a51121 0xbcc04c88470c76)) (q (w 0x3ac44782f705ea 0x30042528a5e83f3 0x18ec16e889d1122 0x377422a82f705ea) (w 0x7e4446832713d6 0x3ac4478055112a 0x3ae174888a80ab 0x3a441e82db00aa)))) (q (q (q (w 0x174c49640559006 0xbd45ba40e993b2 0x11b43df41f985ee 0x190c448863f1136) (w 0x21941e0879a85b7 0x222c67a85b51836 0x3064520857d0af2 0x13141a6898915ca)) (q (w 0x375c05d849f084e 0xba620282f505e6 0xab45ee81050f7d 0x2ce444782e910e2) (w 0x25443f082f705ea 0x224431f82db113a 0x2cf216dc63b0c86 0xba62028a411506))) (q (q (w 0xb6c28c8b39111e 0x224431f82f705ea 0xb6e31d889d0c86 0x223422e8c0f074d) (w 0x227413380e905b6 0x18ec167889b1122 0xbdc179863f0c86 0x204274405580aa)) (q (w 0x15444b40e9836a 0xbdc17988f680ab 0x365c56a8126836b 0x145c66c818b183e) (w 0xb6e1b684e4859f 0x225a1adc3c905b9 0x22c3df439f8c86 0x156e4f083a68793))))))))) (q (q (q (q (q (q (q (q (w 0x3a624f83b701d1 0x19d40528af11006 0x295474885871312 0x22441f782e306da) (w 0xfbe2028897073e 0x11c2bccd051079 0x7435d879b1632 0x3a4417a82f3014a)) (q (w 0x224440180f7112e 0x29342bc457d873e 0x20401089630f36 0x3dc2be86c11312) (w 0xbd417988031d22 0x2fec44b839f1122 0x2cf21f7c3ef1116 0xfbe20283ef093e))) (q (q (w 0x18c22bcc63f112d 0x16ae388857d9d22 0x22441f7888d036a 0x15e444d41b5873e) (w 0x3a4431441b5836a 0xbd431d889d0c86 0x6d60da888f05ee 0x7e425289e7099d)) (q (w 0x6d60da889683f3 0x6d417b82f919f9 0x133e4ff889687df 0xbdc179855b1119) (w 0x15e61558fb48ab7 0xa0c12f829510e1 0x200c07b87811772 0x14f409483ef1122)))) (q (q (q (w 0x216474885c50e6e 0x224c17982f900aa 0x6f40e9883c8b6b 0x12444d85b503ae) (w 0x1cdc01a853d0252 0xbcc2e284d50e62 0x200c07b8e9105f2 0x224c448805510b2)) (q (w 0x1cdc4ce45b58102 0x16d41f785c503ee 0x3a4417c82f31126 0x27e22dac05510b2) (w 0x2d5a314c9eb084a 0x384233ac9eb086e 0x133a179c2f705e6 0x11141db888f03f2))) (q (q (w 0x27ac193845514a2 0x20400d82f3111a 0x7e62da88911d22 0x2d5c2108309112d) (w 0x133e2da89eb064e 0x133c44683c905e5 0x3ac748880303f2 0x3962075ce911006)) (q (w 0x5b450e8a570102 0xbd41f78a8d03ee 0x200c07b8e9105f2 0x16d4448805510b2) (w 0x38a20fcc0eb107a 0x2a1c3cd42f3864e 0x2b1c756808103da 0x216440180f71d22))))) (q (q (q (q (w 0xbd62da889100aa 0xbd412f840b13fd 0x200c07b8e91112e 0x2254075883d1122) (w 0xbcc44542f583f2 0x1a1c388855b05ea 0x17043af875d0db2 0x6d417b82f903ee)) (q (w 0x16d4075883d1122 0x37a0dac1f9112a 0x1b6434382ef10ba 0x75c01a84d885eb) (w 0x97c0c68df714ae 0x6d450e87fd0102 0x50c448880301ee 0x3ac41e805510b2))) (q (q (w 0x1560fc88950b6a 0xc9c4f5847106c5 0x1561cf805481d7 0x145c568863d0cc1) (w 0x110c18183ae836b 0x8d46bd859b0c82 0x57c28b85c90b9e 0x7e62fb874b128a)) (q (w 0x49c3208d7b0885 0x145c18184010f86 0x7e43a5894502be 0x29ec2e54235836a) (w 0x2794228855d04aa 0x7e411a8407020e 0x145c2fb8d690a8a 0x7e60da89450e96)))) (q (q (q (w 0x27942b2830116b5 0x8445d18c211552 0x7e40138ab30352 0x1d2c4a2815f0a2e) (w 0x19041d7415f836a 0x41c19284070c7a 0x6d60af85171ad2 0x46c2b2836f1729)) (q (w 0x100432181f98b4a 0xc0c6b48c250bee 0x8d63208517036a 0x159412a8cd51359) (w 0x7e408d844d1c2e 0x30942fb86430b4a 0x2aa41818d690a8a 0x8d43208517036a))) (q (q (w 0x9c55941b58c7a 0x190c5ad41f9836a 0x15ec31e8305046b 0x31b217bc1b503f2) (w 0xbe628b811d0422 0x322c17c8de30351 0x4742f742f98a2e 0xbe41a1856502d2)) (q (w 0x4744f941698a2e 0x63c0b485f30c4e 0xebc19484470cc2 0x145c08385950c82) (w 0x7e42bd863d02be 0x8d20afc2f7036a 0x7e42bd863d0602 0x271c0834169836a)))))) (q (q (q (q (q (w 0x7e40b4815f0a2e 0x20c721415f85ee 0x2cbc405416980aa 0x17c444f41b58f8e) (w 0x175c4d141f98f82 0x142a11ac6050c06 0x76c32b42f78982 0x59c24c434383b2)) (q (w 0xf6c285416787fe 0xe7e1ff810686c7 0x2d446cc8cf5024d 0xdac4c4418b8316) (w 0x113421484fa8793 0x101e1cf878687df 0x39fa205cbc901b5 0x1afc37f824f166a))) (q (q (w 0x322a214c0550d0e 0x31346b944438abe 0x2e6a238c2a511d2 0x133e02a84a30942) (w 0x21440ec82210cad 0x2214419858317ba 0x41602a810504ca 0x13ee08385451aa9)) (q (w 0x166455980271ad1 0x156e28b8a7f09f6 0x129e27f84a711a5 0x21ac48b88231105) (w 0x2d4c17c45659232 0x4740a2457b842e 0xe2c0c6857b0be6 0x100427d83011ad2)))) (q (q (q (w 0x11320a2c517135a 0x151427d857b8802 0xe2c7c8814489f7 0x51627d85170b2a) (w 0x1841c5ccab12a9 0xbe47ce816b1696 0x57c2f981270592 0x37ec46185171582)) (q (w 0x71c4c888ba82d7 0x2d2c66488ad008e 0x172c0948c43047a 0x5ac08e82111c2e) (w 0x3a442ca81451bf6 0x2eb400c8c951186 0x61c0c78ab3071e 0xc140118027031a))) (q (q (w 0x145c27d8d6902da 0x2e8c093414582be 0x37ea0b5c5171742 0x5740308dbd0716) (w 0x57c093844302b2 0x21da0acc5171582 0x354c6068b0b0912 0x37ec53e80fb14ba)) (q (w 0x5642f485cb0dee 0xe3c0b589ad07ce 0x15fc4618e910b2a 0x61c0c7848f192a) (w 0x2b0400c8369031a 0x13ec6b4816d157e 0x156c0a2815f0a2e 0x145c27d8d6917f6))))) (q (q (q (q (w 0xb445ce8bdc8033 0x26ac4318224828b 0x311402381c5021e 0x15431b865b0b2e) (w 0x154022864682b3 0x57602a8a9c808b 0x5b4140829b1105 0x33ac02281c702d7)) (q (w 0x23540fb80730442 0x245c5ce824d0492 0x23cc418886b0726 0x196c2e28659115a) (w 0x1160a282a50c6e 0x5ae0fb82a502d5 0x5ac16c80090c8d 0x2e741268073120a))) (q (q (w 0x141c1108ceb0726 0x23cc0a285c50cb2 0x245c43581b711aa 0x13520b5c0551062) (w 0x193a0c3c86b05ca 0x9341248a9d0442 0x7640ed8187037a 0x17140a288d50cb2)) (q (w 0x245c435883111e6 0x123a0a2c055173a 0x6f421441878102 0x13542cb8bb90082) (w 0x24620e2c09905a2 0x8b43a0423d8c72 0x3437642c98442 0x1cc4708845b015e)))) (q (q (q (w 0x1541f8881d09aa 0x14dc19985fe85a3 0x1246d342f98a9e 0x121c3a28a96860b) (w 0xfc4230845906a6 0x3cdc416433380aa 0x165a1a9c10f022a 0x9d43b943699d22)) (q (w 0x3a4459f438b9d22 0x116674888168887 0x13fc1de8a9d0e99 0x11867488055102e) (w 0x1bfc01a80a50315 0x285406d44899962 0x307227dce910496 0xf347ec45079a9e))) (q (q (w 0x13416e8d088a9f 0xb761da83ad0892 0x20c43e880890209 0x3a4440a886b11e6) (w 0x238c74888d3061e 0x32e0c780ca8ab7 0x3bfc06e867d0c49 0x3a4448c88151de6)) (q (w 0x33a41c2858e8aff 0x3bfc418857f0186 0x54433f8a250cf2 0x36443f989191682) (w 0x205406e89290d9e 0x36442bf81a11d22 0x205406e89290d9e 0x1f4c5ee40c39d22))))))) (q (q (q (q (q (q (w 0x6ec39143859d22 0x18c40b2895d0cba 0x1f4c3f98883102a 0x2942bfce911de6) (w 0x165e0db8b0c8b2b 0x6540a885350e45 0xe140b2865d03fa 0x18c439886c512ba)) (q (w 0x220c40a88f31062 0x15477987d30fe6 0x90c36241659d22 0x1f4c4418731070a) (w 0x54465942439d22 0x1b6432f89dd05d6 0x1fd463543859d22 0x2ecc2e6453580aa))) (q (q (w 0x13c433f81f7144a 0x166615880990a0a 0x205a2cdc7430aa5 0xe6e7488a610736) (w 0x1f4404584d51b12 0x3a4447180f71182 0x3a445ce896e89ab 0x16d604488148b4b)) (q (w 0x24d20b2cd7702c9 0x18dc32d8aa71d8a 0x30a2e4ce9100aa 0x3bc68045cb9aee) (w 0x2a4a2e7c2650112 0x143c48645d79d22 0x135626a88ac8bd3 0x164a2f7c63d1231)))) (q (q (q (w 0x20462245939d22 0x3a44719830e8be3 0x80c27d462580aa 0xd2a313c8831956) (w 0x133a1a5c815181a 0x180c2258c2b0446 0x24a4198893f0e42 0x2d9c4b38b650d02)) (q (w 0x18c674880990dfe 0x21ac4798b9d01ee 0xce42674679922e 0x18142258c2b0446) (w 0x24a449f87210c06 0x36c4b384fb0d02 0x3a440e1467d9d22 0x70674881c08387))) (q (q (w 0xbba0e3ce91038d 0x3a4417642ef9d22 0x36e74880da85db 0x37206fce9101bd) (w 0x3a4412540dd9d22 0x936748824c8497 0x922175ce9105d5 0x3a4412742499d22)) (q (w 0x1aee02a8a9a849f 0x280a27fce9109fd 0x3a4459c46ed9d22 0x1c367488b408def) (w 0x1cb2281ce910a05 0x3a445bc472d9d22 0x1d2e74887528e83 0x259a2c1ce910b05))))) (q (q (q (q (w 0x3a443bc47539d22 0x171674885c48ebb 0x193231bce910c6d 0x154001464d80aa) (w 0x194e02a86528007 0x2cda32ac0550ca9 0x12e23afce9100aa 0x15417f44b980aa)) (q (w 0x1b9602a86e485ff 0x1b9a3b9c0551451 0x15434746e780aa 0x191e02a86468d1f) (w 0x1cc2325c0550c95 0x3a445e847319d22 0x1e0602a8cba8ef3 0x2a222f0c0550bc1))) (q (q (w 0x3a443c547839d22 0xc3e748830e8f17 0x33a23cdc05519d9 0x3a4467347bf9d22) (w 0x1f8674888448fa7 0x3562401c05519c9 0x15469d481780aa 0x1e3602a878c903b)) (q (w 0x210a411ce9114a5 0x3a44429483d9d22 0x2116748892e9087 0x2702274ce9109d1) (w 0x1543a748479d22 0x214e02a8b6c8e9f 0x216674880551d01 0xb9a3c2ce910f09)))) (q (q (q (w 0x3a4471542e780aa 0x219602a8ea490bb 0x24d2438c0551a81 0x3a44271488b9d22) (w 0x223602a8ece89c7 0x2542447c05517d9 0x3a444ad48919d22 0x225602a89be9127)) (q (w 0x386244bc0551dc5 0x3a444b7489b9d22 0x227e74889b4913b 0x32245dce911421) (w 0x3a4405540c99d22 0x230e7488b248157 0x2dda112c0550449 0x3a4454348f79d22))) (q (q (w 0x11ae02a846a925b 0x1072497ce911771 0x3a44537441d80aa 0x1dee02a877a926b) (w 0x1ae748805500d5 0x199a115ce910455 0x3a4461b46679d22 0x25467488c92929b)) (q (w 0x80602a8e910401 0x31f24aace911a35 0x3a44546495b80aa 0x258e7488bfe92bf) (w 0x2eda4b3ce911901 0x3a446b2496f9d22 0x1fe748807e9323 0xa424cece9114c1)))))) (q (q (q (q (q (w 0x15450942919d22 0x7ce74881f2936b 0x15824dcce911479 0x3a4452645619d22) (w 0x27067488c10937f 0x3642352ce910d49 0x3a4465a49c79d22 0x67e02a819e93b3)) (q (w 0x83a4f0ce9115a5 0x15465c420f9d22 0x279e02a8dd493cb 0xd824f9ce9119b9) (w 0x3a440b743619d22 0x27d67488b2682df 0x38ca428ce9110a1 0x1fba4fbce9100aa))) (q (q (w 0x3a4407a47ef9d22 0x27fe7488bbe81eb 0x20ca501ce911bfd 0x302a419c0551d22) (w 0x1546f04a119d22 0x255e02a89569427 0x246a50ac055170d 0x13d248dc0551d22)) (q (w 0x1543fa44f59d22 0x245674889148feb 0xeea472ce9111c9 0x3a440c043bb9d22) (w 0x15474881fe8303 0x1547488b3083ff 0xc6e748831a943f 0x1d32513c0551e49)))) (q (q (q (w 0x154542474d80aa 0x28b67488b589453 0x185a519ce91197d 0x3a446fc46179d22) (w 0xe8e74883a2947b 0x2a521f9ce9107e5 0x3a444ca4a479d22 0x20e67488838932b)) (q (w 0x1a4a4a0ce911281 0x15423346939d22 0x106602a841888cf 0x3842070ce9101c1) (w 0x3a446634a4d9d22 0x29567488c5694a7 0x2a9a52fce9119ad 0x3a4468e4a619d22))) (q (q (w 0x168e74885a294c7 0x278e02a8e9113c5 0x260a536ce911a91 0x269a4c1c0551d22) (w 0x3a444d5405580aa 0x3a674880e8934f 0x6d217ace9105e9 0x3a4426d41b59d22)) (q (w 0x26ae7488d3c89b7 0x10a2205ce910815 0x3a4408244299d22 0x129e74884a6820b) (w 0x5622b2ce910ac9 0x3a4402241599d22 0x5ae748816a808b 0xb220a2ce910289))))) (q (q (q (q (w 0x3a4416842c99d22 0x8f63a0823c85a3 0x932537cc890499 0xc3c1c983690d7e) (w 0x6743554a7390d6 0x24b46fa892f0442 0x4cc097881501de 0x20c4479824d0496)) (q (w 0x15f432e88ad120a 0xda435f875d0d9e 0x21ac2da886b04ca 0x5b405b8b1494f3) (w 0x20406a896d0596 0x4a431c811d0236 0x2f8c587876d122e 0x5f4187825f04ea))) (q (q (w 0x1b3c175411d81de 0x35421782a51252 0x474586876d8102 0x85418780ef181a) (w 0x20544568a7902fa 0x29449480dc823b 0x1db417581a70d9e 0x97c2f882588edb)) (q (w 0x205415280ef0eda 0x8541878c0d01aa 0x1b022f8c8ad02fa 0x2c5404e476d817a) (w 0x1db605e876d17f6 0x21aa53cc2b90f19 0xa9403580d50112 0x7bc338865d0db2)))) (q (q (q (w 0x20c4479857d06d2 0x245c13a8455102a 0x11de71887d108ee 0x1ab413285b514e5) (w 0x4741cb815b10d6 0x29ee3ae86ce8b6b 0x1332542c1890192 0x2a14187857d0cba)) (q (w 0x17c4456886b04ca 0x11dc3e885b513d6 0x142c1ed84f2899b 0x226407d43db81c6) (w 0x13341ed803915da 0x1db423b844d0802 0x1bdc2b487808073 0x18e419e8919094a))) (q (q (w 0x24340b585f5047a 0x14f429d850d06c2 0xc3c51287370726 0x1ab41ba8a350b8a) (w 0x56c482810710d6 0x23cc1cb89eb0642 0x2c04471876d11a6 0x30341874361861a)) (q (w 0x246430580c706eb 0x7c437b86fb131e 0x6448683590afa 0x238c3b688d30656) (w 0x10041b088ad061a 0x113401c845107ce 0xc9408e87d087b7 0xf9c200836107b6)))))))) (q (q (q (q (q (q (q (w 0x47601c8451089a 0x2dc06381a70ab5 0x129c3a087f31232 0x2c04471876d11a6) (w 0x22b408e84550072 0x20540a2830e86c3 0xc3a1edc48f00a2 0xf6c0b584778d5a)) (q (w 0x8f41b0839702b6 0x1db4469811d08aa 0xe601c8b0111c6 0x4761cb815b0d59) (w 0x20408e8b8f14e5 0xe5c0ad886b0072 0x27843048916823b 0x173409485d11a9a))) (q (q (w 0x160c32c81f7049a 0x9944f584550b8a 0xe400d80810fa2 0x4741cb815b10d6) (w 0x164c5488582823b 0x3ec05b84ee82d7 0x205401c808105ea 0x160c0fb824d0252)) (q (w 0x19641b480390102 0x8f64358b8f0b8a 0xf9c11188950919 0x5ae2c1816b0b26) (w 0x88c3a18e8f0c01 0xd2c03b88950caa 0x57c486835902d6 0x245c469827f1062)))) (q (q (q (w 0x24fc6c087190b06 0x4ac0988a730a5e 0x1db42e28659049a 0xe4040811d115a) (w 0x8f4187886b173a 0x238c08287d082d7 0x20c4479816b020b 0xe4040876d11a6)) (q (w 0x22b411e830f10d6 0x23cc082416b823a 0x2043b688d31062 0x8f4187886b0072) (w 0x5ac320811d115a 0x30340778526820b 0x5f418787d1102a 0xe4040811d020a))) (q (q (w 0x4160c7862e8073 0x1022072c0e51269 0x205404981650172 0x1346d8411d9182) (w 0x34341da830f006a 0xdb408e899d061a 0x10344608369102a 0xec41eb8d8882d7)) (q (w 0x47431587ab009a 0xda4343881502d6 0x15fa08ec36d081a 0xdb424e80a50172) (w 0xc3a0b5c39702b6 0x56c05c84310b2a 0xec211ec405072e 0xdb400e823d0b3e))))) (q (q (q (q (w 0x11743d1423d8806 0x27b40ee83a71d76 0x171451a8b490e1e 0x3ec52e830f025a) (w 0x18fc191858710fa 0xe5c0ad8c250a5a 0xb8c1f389890936 0x186c186859f1b7e)) (q (w 0x1394028849d0806 0x110c39142f586da 0x1fac3ed89f68697 0x20844fb43618f22) (w 0xd2c253c79910f6 0x774457434b86c2 0xd2c3c988010fb2 0x25921a5c30f01f6))) (q (q (w 0x200440d836183ba 0x70a266c30f0f26 0x1eba142c2ed050a 0x77431f87a30092) (w 0x1a9c14280dc89df 0x36041b4865d0db2 0x133427784a709e7 0x47c187839702b6)) (q (w 0xbd41a584c10996 0xb8c272803500a2 0xdb424d839702b6 0x1840d2819085eb) (w 0xb41a28029172e 0x1341e6854f0062 0x36c440a402986da 0xd4028830f06d2)))) (q (q (q (w 0xe5c0ad802905b6 0xdb424e840305ea 0xd4028834a8053 0xb6c026839702b6) (w 0x3c0c35140298052 0xc3c01a804d15d2 0x29741c88bab09ca 0x135c2c3810714b6)) (q (w 0xe5c0ad80290eea 0x100c70982f51312 0xa61b6849b093a 0x249a030c32314a1) (w 0x646014801d06da 0xa411e8d2b1679 0x2e64753802e834b 0x161408585a91ef2))) (q (q (w 0x41c54185190b4e 0x14ac00e8023034a 0x2cf40c8887d06da 0xbe014823d0172) (w 0x8c52b816b061d 0xa411e801d005e 0x204c35287a88217 0x2dbc51e887882d7)) (q (w 0xb8c31f830702d6 0x10b42e681f70216 0x4b41db838d020e 0x295c4b883b1061e) (w 0x21f452e802f184a 0x2cf407d81910a56 0x8c05c801d047a 0xe5c0ad8029014a)))))) (q (q (q (q (q (w 0x3cc400402986da 0xc3c4fb8800805f 0xbe017882110f6 0x274c6fb85b10761) (w 0x1e62079c14300a2 0x147407982e3005e 0xd82017c36d0052 0xb8c1b683d51366)) (q (w 0x4a469484088217 0x42c01a801d14c2 0xda4353830f0052 0x25da085c36d01e6) (w 0x4b401b830d1292 0x152c61f855707aa 0x1fe4094803500ca 0x77407f888b135e))) (q (q (w 0xda438886a70216 0xc3c01481750afa 0x4b2032c36d01e6 0x3fe15689611eda) (w 0xc9c5ab83ff0611 0x204c4b0808101fe 0xc3c0328913055a 0xdb4014851d01e6)) (q (w 0xf9c5264065805e 0x4c007812d12ee 0x194c6948c3f0f22 0x1e4c6798129014e) (w 0x1e5401a89af14c2 0xda435382e30f4a 0x33cc22d88528027 0x26cc4ee884508b2)))) (q (q (q (w 0xec44db87a3076e 0x81c00983b507aa 0x243c6d486cf03fa 0x1e943d482ad0eba) (w 0xb8c03287b10f2a 0x1474079830f0a5e 0x4e017836d0052 0x27ac18484210889)) (q (w 0x1034009402f864e 0x1022009c029005e 0xa41b6843306ae 0x1e4c0ee89b080cb) (w 0x20458d40f3861e 0x1a9c0798ae101be 0x1442be83690cba 0x4c1718029006a))) (q (q (w 0x239c1c587c681e7 0x3fe22a83d30872 0x202c03f8d7910f1 0x211431f8f6280ff) (w 0x1134040807f0092 0xda44ef86d901fe 0x25dc4d983ff0afa 0xedc2cf83cb07fe)) (q (w 0x330417183d50762 0xdb40098065025a 0x158c2ce406581e6 0xa8c36487330236) (w 0x109c00f8407053e 0x126c66084e50036 0x103405e8bc10c7e 0xa41b6801300ca))))) (q (q (q (q (w 0x1e8c352880a8027 0x1ec4352881a80cb 0x1e64393879080ff 0x200439387d881e7) (w 0x19403f80f30d4a 0xf541db830f0b12 0x10c43948a5d01f2 0x29405c801d15e2)) (q (w 0x146c017840d0812 0xdb4171801311e2 0x75c5a440138052 0x15fa032ce15005f) (w 0x19418780a50026 0x1eaa032c0fb14ba 0x205444187f31336 0x134028830f15ce))) (q (q (w 0x19416d8013006a 0x1fe00d8b1a80cb 0xdb4079c05109c9 0xb7207fc0650172) (w 0xdb44bb83010642 0x46e4e283ac8217 0x1024014807f0215 0x5ae05c802906da)) (q (w 0x2e4014836d0811 0x8c410d419180ca 0x1844086825901a2 0xa6400d851d191e) (w 0x13400b842117fa 0x27ac31489f90216 0x3fc0b5819112e2 0xa41b680650172)))) (q (q (q (w 0xa944ec40658026 0x13400f811f053e 0x103400984e50aea 0x19405e836d0052) (w 0x20ac46d86248027 0x34625887a31016 0x19405e80f30025 0xf4c068401386da)) (q (w 0x29d4492803108a2 0x41c4258629097e 0x126c00d84d11626 0x2f043e589fb052e) (w 0xa41b6840d017a 0x212c08d40318026 0x126c14b801b04ae 0xa41b68409093a))) (q (q (w 0xd1c224401b8026 0x124412b83210766 0x19403f849480cb 0x4c014836d12e2) (w 0x6e00d801d0062 0x4c187863b0239 0x60a009c0290036 0x4a44788a63115e)) (q (w 0x295c0ea81d70a36 0x8c05c8e1501f6 0x14468684e5061a 0xdb401480310026) (w 0xdb44b88a068027 0xdb4272801300a2 0x262c4ce401b80a2 0x2d22014c12d0906))))))) (q (q (q (q (w 0x2f84014863914ba 0x2e400980bd061a 0x6c6868e1503ae 0x333c26d402986da) (w 0x297407c88151a06 0xa42f686410c7a 0x2e4052836d1a22 0x6e00d8013017a)) (q (w 0xa604c8a0f0dfd 0xc65a689b91031 0xdb4028801b09c9 0x22045d889108037) (w 0xe9a032c91310d2 0xbdc4d9407f9442 0x1341d4832d01f2 0xb6a068c2db01c6))) (q (q (w 0x13044d440f3823e 0x13407c80f301a2 0x151c03040d185b6 0x26cc1b6849b10fa) (w 0x18616d804d01a2 0x186030857501e5 0x190440a8ae71169 0x6c18780130c86)) (q (w 0xb6c030804d006a 0x28ac43e854715f2 0xedc6e940d186da 0x127c1ff861b075a) (w 0x184068836d0936 0x1b6457389c681e7 0xb6c026830f06d2 0x1e1207fc01b00c2)))) (q (q (q (w 0x7cc31f8ebb14ba 0x197c2be865d093e 0x161c07f821906d2 0x23c4079884b0642) (w 0x4c24d86290a36 0x7c01a801b061e 0xdb44c4806105b6 0x3ce1b6849d07fe)) (q (w 0xd4293809910d5 0x352c51084fe81ff 0x3fc30d830d0c7e 0x34403082db006a) (w 0x127c1f380f3025a 0xdb424e849b0846 0x26429340ff8026 0xd407f88610217))) (q (w 0x4b4068806105b6 0xf7207fc01301e6 0x3fc40584ff08ba 0x3cc09680d100c2) (w 0x1861b6849b093e 0x1e8c6ae803b01c1 0xd181d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,220454363217926),(9,14698537143),(12,1058472920454709362),(13,14698537135),(20,26297162157928485549760538),(23,11878760480),(24,614085966046476257412526637086),(25,8892389092256384262289),(27,9298276029016866521177),(28,131955825270898),(31,123157785034785),(34,74962256289203565623631904),(36,126456119107681),(42,3122240456195116118808366857746744139508269062),(43,104580717400684026562592794),(45,871585958248666644077842006032),(46,16174252062),(48,14698537114),(50,792357796619918102712984354848),(51,1117024664420090039),(52,986406528108871734),(53,435608955238972847604334823373357428449302),(55,9298276019114752237646),(63,6937198170416098758192057817808950),(77,118477903405421912725274630),(85,50583642456090),(89,1035858154019414039),(96,36574286124867380446691360),(97,623994321104870119437204930574),(98,1974305),(99,139100771704989),(100,11806758476523107713056),(101,1135039063265132731),(102,1013431426891849943),(103,121510397894859),(104,1410063534485788937897418795593772312511561874864527851542),(105,16174727225),(106,103366643867762),(107,94904624852840169098043423),(109,1288047087694594070),(110,1288047087694594062),(111,1288047087694561294),(114,67707889498576271679389727),(115,123155772473377),(117,1040455223410811022),(118,1116995523670302840),(122,436899746691670033),(124,10470162465),(125,1277985),(126,119309226369078),(128,74961887160650264221007992),(129,1179681),(130,1139539913844678770),(131,14228750536),(133,391843406298734606),(140,14905419600110310195234),(145,36573843362474465589395478),(146,132505044304017),(147,12081004712),(150,1753174),(156,10847144907794660253702),(157,10847144912192706764806),(159,9150643509288452178040),(162,9150666024529219026975),(163,136354475212833),(164,106393220434204796455190560),(169,68726725247035),(172,6714970653592272502815),(173,102816619053134),(174,1751930493898842135),(175,1058472921126355058),(178,1080966175620227090),(179,8486488680436583743642),(180,1841990941372784663),(183,7870322672225898957079418149060642),(187,1342104577880981547),(188,1342130966160048171),(189,1342130966965354539),(190,131953946189999),(192,37783175028475312430604314),(193,1277980),(195,1040449725315268631),(197,1058448728514576526),(207,3166841946426044148029137236295895989476368410),(211,842273745968218226),(212,1058470170803470504),(213,9150517408498885935224),(214,1135039063264977071),(215,1292586425544015904),(217,127001244287006),(218,1008859096780374042),(224,1360113478899417126),(225,1360113478899417102),(226,282276625233717865230715060255),(227,1360112928808026126),(229,792729753094307879),(231,792729752825872427),(247,4026990624),(248,481935743771099215),(249,86447494099214436525146126),(250,131953543487632),(252,10552501493737053216794),(255,168799163856272483143475468774585410043938),(256,247611886318976968973818789919),(260,11289668611578937106450),(261,11289920813158069854226),(262,11289920815357093109778),(263,409860003831472142),(264,100617462112370),(265,102816485367922),(266,102816619585650),(268,842273197286178931),(274,1072086298937728802744458010638),(275,1008923978100318286),(277,563016481593196636),(281,851283145722814619),(282,62476170258210127769589112657001414690),(283,12987052816778924843040),(288,4126125166683064173639764228620411048397471778),(289,72542412068264951022870554),(292,1396146674501828646),(293,1396146674501828630),(294,1396146674501730326),(295,1396146124410372118),(296,409860003831472150),(299,139103053766856),(315,614054529363309102598229131288),(322,792372901218956279758641651726),(324,1414163272303001642),(325,1414163272303001626),(326,1414163272302936090),(327,94909974516707936260407322),(328,37782510941182860168790047),(329,12987052816778589241376),(330,1121499123901980838),(343,14020088509751536082989),(350,1008885487341592592),(352,1139535512979595432),(354,100063678767134),(356,517963990765641781),(358,8892389116448727556210),(359,8855495628299160641650),(360,19109721485375612037220243545558081558),(361,37783396411922744837668895),(362,94905289007684416478355482),(363,10551947470165694996494),(364,463901001343385614),(367,1117019163707261025),(369,132505849684113),(370,131945086574615),(371,15053106169082507141192),(372,9298276030116714438770),(373,175925887434784),(374,175925887369248),(375,175925618933792),(376,8634058124470709272606),(377,1058472920455176367),(380,113652235457531251960594505),(381,8892389116448727556303),(383,1805998431794724936),(386,1035930181158510650),(389,9150666051479267770566),(391,1425454),(395,1085494518957351078),(397,355810211233259546),(398,12027664488512367419398),(399,846849518089030855946956030024),(409,31608697296444705490859237808514012121835503763462),(415,8560329705974331482318),(416,127008157278374),(417,15089887040847741313058),(420,74962256293718162583183475),(422,1049459124130234482),(423,1135030263950303325),(425,1612415116274950179),(426,132506923425937),(427,126458200187035),(429,8670983143871089336518),(430,1486246157188956235),(431,8523382166934332252302),(433,8302025743848803926161),(434,8670960626971792859293),(436,432),(441,16711630906),(442,131955221184527),(448,571983612963129055019895357466),(450,8782565638935489725668479102959648),(451,113813212414094),(452,8080493622092751953943),(457,1080990366620311591),(461,29319698144468330805903375),(463,986406530055766216),(464,1504246261309063182),(465,6775032974612055878588697816588305),(466,1504245711217672206),(467,1540279456911474758),(469,195611453197918226425913270294),(471,76171477279255118197964914),(477,623987673857896909578877263898),(479,32947139636544433706827810),(484,8670956121173276180594),(486,116562259992721),(488,8523382168583801094294),(489,136903762043084),(490,1085491219147604110),(493,614090803558089643885814005792),(495,1085491219280551951),(496,1080987069898670224),(497,132506923163803),(498,1058472918307430542),(500,247615514129579597174357114886),(501,284756435391235138336973930502),(503,9150593988386933588118),(505,856757880895007686586643243027),(506,11437526324480443850790),(508,12470404365078758055954),(509,12470512451469814947858),(510,12470512453668838203410),(512,118211795902578),(513,120410819158130),(514,120410953375858),(517,18136064199188913963876374),(524,517249969361716922252418954640481151582236),(526,247616118186611472178669068294),(530,14832836817),(531,121510733349021),(532,71946777681972486200700469567958466566),(533,1085496717980688557),(535,10551893420373096783894),(538,16644841592),(539,119861331779699),(540,1585320401054597152),(541,1540279456911474710),(542,1540279456911376406),(543,1540278906820018198),(544,977399330801049742),(545,287),(549,1585320401323098144),(551,1121523314097250473),(556,53332220182560),(560,16617317566374689056132723329823137815),(563,68457777371357753251562782948707270681),(565,15052993577442018426905),(568,9298167922282227040317),(570,8302016736099458162803),(571,1035941726299537454),(573,1121519466343170129),(574,28723388447),(577,14362787863),(578,109412029908202684592807978),(579,1558296054712647754),(580,708172733763010338040922243103),(581,1558296054712582170),(582,1558295504352788506),(583,1040449725315334286),(585,511825889608668849075781676435295168954422),(600,1117024664419754081),(603,130872971697813208642543630),(604,307039356319764441765379637276),(606,1585320401323032608),(615,2515308503280075556285756197109812),(617,2213825479221526577166),(618,1080987070234214431),(620,2066251526631850164238),(621,2213861508018545573910),(622,986407080079573106),(623,20106885878558996460207921833785753627),(625,563013731606028348),(627,12987052816778924777545),(628,29319845686869884500394006),(629,824257699667894444),(630,12765628834750780792858),(632,37781108803955435071840278),(633,2176931999320511864846),(634,15975272211790069760031),(637,16926990841650492131721238),(638,16926990841650492131688462),(639,53332488683552),(640,37781108803954884980383758),(641,563016481593032760),(642,10551803340134145040406),(643,1040449724912812182),(644,127005875363889),(648,194620672491619),(649,37783396502000237560561704),(650,1121523315238363340),(651,129208120270962),(652,15705358563),(653,15436898419),(654,15705333875),(659,17594266599438),(660,83015275634702),(661,1139531116342493384),(664,1080990919330308294),(665,16107618361),(666,389299645075102643614248539636182877913105),(672,1134986279256711183),(674,1058472920589369458),(680,13872496542763081728041),(681,1621353597059530792),(682,1621361843598065704),(688,55617339480852335115362330),(690,96723363845208145057464352),(700,1414162721943052317),(701,972895731307430002),(702,428),(703,1080966175619670042),(704,9298240006267967348906),(705,30790016974870),(711,32947139636544433371283490),(712,121510330515570),(713,66528238829624),(715,1035928531555762223),(716,34894770472832635583444979328982704157),(717,1837526379173314600),(719,132505379938511),(720,1135039063399415980),(721,767611684168065468537604784168),(722,9298276037810811986008),(723,1058466322915647630),(725,343),(726,1085481322938507406),(727,69823399137573463825432678),(729,11142297321521979711530),(731,1666451723256750181),(737,134705409581170),(738,420),(739,124808731189362),(740,17780452830676257372643791779796344850),(741,623994322211899951541754527758),(742,134154512908402),(743,4612203964823819771929),(747,32989040082969),(748,16106397727),(752,36272091640008665385730100),(753,136355616096376),(754,921139219441970303187357696050),(755,1121520566459342962),(756,1080992561147732067),(757,36574286205931623916429337),(759,16107970684),(761,9298276030114096889970),(763,1062978720179241074),(764,9298276029017134923869),(766,8523413677836462268531),(771,9298176929482153582706),(773,100954161428869262558674958),(774,104576326557677776622018591),(775,1121524412870746278),(779,4612231017210795745367),(782,1116958681976791063),(783,9187514494833447780466),(787,4868318102952822942996223997763606),(792,1349350269887736214376939605601358411091664922),(793,8302021240799134081227),(794,11585118278274758623263),(795,424),(803,213857293451270),(804,13651153631026661179442),(805,216056316706822),(806,218255339962374),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,222653386473478),(810,224852409729030),(811,15089887040847405711394),(812,3449143),(813,3481903),(814,3514655),(815,3547451),(816,138554237534383),(818,69823546729544850863652978),(819,1441218403963764753),(820,3481873),(822,6937391256114866212516770131591240),(824,3514649),(825,3547417),(826,8523377664983972364403),(827,3318043),(828,41210936098281900725735429453853745178),(829,3514653),(830,1349350269887736214376938461898709597021224982),(834,1117015865104793657),(835,3547423),(836,14499591230488700059682),(837,53330340937759),(838,14794739135668052885538),(839,1769969634775760968),(840,3187043),(841,1441218405239021600),(842,3186983),(845,3186987),(848,3350827),(849,2213825487468602064910),(851,3547439),(853,247603725700719154157431570448),(855,3186995),(858,3350835),(859,3383607),(861,264949393471234821048244518918),(863,3547447),(864,986406526230118514),(865,3383611),(866,32989308665882),(869,52174531574135881641439197620817240110),(870,9298240006267967332527),(876,3547457),(877,3187015),(878,15089999657227509891106),(879,1085494518890553551),(880,3285329),(881,3318091),(882,1824012830304206920),(883,1837523629186318408),(884,3318099),(886,4464634531777025081376),(887,32040223946949319195189320),(889,517946396431958042),(890,1121523315976298665),(891,563003285842837578),(892,3481935),(893,3514703),(895,10551929453568162258970),(896,554653357262693450726152552480),(897,3187027),(899,842273747646120104),(901,3383639),(902,1441220603993653277),(903,3449175),(904,3514711),(906,309514329630111443708645998618),(907,981884780364947479),(908,3514715),(909,1058466873409724530),(910,1067469673812541582),(911,846853145309220565352855535686),(913,10551803340134145040398),(915,37782916796570231252451357),(918,3579064710499651502097),(920,17594266632214),(921,1135011021960126620),(922,2029358041783033077782),(923,3449191),(924,3481959),(925,6899906535768945041562),(926,2957639),(928,563003285842886688),(930,1504253408134668358),(931,3416427),(932,3481963),(933,3579060201952221806617),(934,14315123814493904920648),(935,4021867635813772754988),(937,29319698112917294823981078),(938,396364600662482975),(939,3383667),(940,8486322008206566809616),(941,3449203),(942,413),(943,123623216985037856403873806),(944,487304289940056460222226387314046782455842),(945,104576031436796394391986205),(947,102266997989527),(949,3088737),(953,1747451636638908488),(956,10551893412126692425745),(957,145657469609199642671983077534381105168402),(958,3383355),(959,119854888337465),(961,4612208486565724749856),(962,563016481593065532),(963,995413729243398294),(964,100954161410918086504693774),(965,4243215057748501389391),(966,299613227610234533879222730786),(967,8523238036351483216022),(973,14942272545964605792262),(975,1139539912234213546),(982,856730678146176996341057290266),(985,986399382491603098),(988,15385665541237277081626),(991,14020966716625668972576),(993,8338910223695510675570),(997,1139513522344231066),(1001,1441220608355901472),(1008,37783396492985339107278880),(1010,20106885878558996460207921833785753618),(1011,132503634182202),(1014,1630431714076123171),(1015,70730425516595134570651674),(1018,963203790936997240536834424849),(1022,1040432681274720431),(1025,15089702383366206349318),(1031,1134975279509528599),(1035,2140029502325308669958),(1038,31133529438104465258635282),(1041,26599578080260235488075790),(1049,123314123386406114666217497),(1052,36573585126071830688751648),(1053,68723436568618),(1054,517972787932479526),(1055,12618090910408166268998),(1056,1040455772025577647),(1057,63779392733266),(1058,53332488618016),(1059,747805852612901954708832616486),(1060,247616118444883924500303011846),(1062,1040432130981044275),(1063,270246216292581401),(1064,25841274978329),(1065,14942425704640249831496),(1066,36574286124865180886564896),(1068,411077715827796721407849408258558233034758),(1070,409871001766641678),(1074,14942074387581001416719),(1080,14351832620417824284678),(1082,9150593984536695742522),(1086,123709890977992),(1090,53330005327897),(1093,26391433527334),(1094,27202970916779489044348934),(1095,7707625169460216035147098670899272),(1096,563003285641297949),(1097,436899196801646618),(1098,4206118886174890352646),(1099,1825612476385536330874805383479311),(1101,32342344752912628957028366),(1102,9298276037806315470904),(1103,66527433523256),(1107,8080516178031825715357),(1116,8892371076209278574706),(1117,26599578080260235488083990),(1118,1441220604195176480),(1121,11437526317883373985814),(1126,103916399558813),(1130,66524144861216),(1134,98967926169768),(1138,409868250168680467),(1142,1116992771535101984),(1144,129207784661199),(1146,842273747042107549),(1147,517964540790104090),(1148,132503232192687),(1150,72844680538322124993282214),(1152,136903761952919),(1155,4612167953620597448730),(1159,481918149437308975),(1162,542281209391555010140188172302),(1165,2535548817782980834687064454963226),(1166,1080990368231252039),(1168,986407080079966322),(1169,16107118649),(1171,113813011112078),(1172,3383583),(1173,37782289436121743336136726),(1174,10551893412126692392977),(1175,3758489632),(1176,11437373169657520209951),(1177,10552501410720838311962),(1179,10551947470165694996502),(1180,113257818472505),(1181,1058459725644046478),(1182,1116992767172804638),(1183,3449209),(1184,4464634540573118095392),(1185,8264979067335235330075),(1186,1058473471284658290),(1187,16980508768),(1189,463901001410535438),(1190,960738189015586722443776229393),(1191,16926990841650492131713038),(1192,463919145969901590),(1193,1585320401054597151),(1194,792375319070627035314632597536),(1195,435578046205519662110949182453532078579718),(1196,136353266909241),(1197,15052993577442018517068),(1198,32989308600346),(1199,58830449360938),(1201,11806974655902626807840),(1202,68723436552224),(1203,563003285104230429),(1204,4612095878432226017311),(1205,517946946456313882),(1206,14206428078128464511811598),(1207,24181431311140196295327761),(1208,1040449725315760270),(1209,136354475982937),(1210,1058466873409683663),(1212,1058466322848104590),(1213,990912328974811250),(1214,1139513522344288370),(1215,98967926202513),(1216,1360113478899384334),(1217,2312449737668424247267662166745110),(1218,1035945575932575886),(1219,1058448728514674830),(1220,986406529451376754),(1222,846779546565165170),(1224,66194370657973198062354454),(1225,117270269065076169429549090),(1226,136351656050720),(1227,11807033199945648136224),(1228,16980066362),(1229,2176931990524217401358),(1231,12322861933837510909966),(1232,9187460451637516640371),(1233,31738066224962816346259490),(1234,1080956830509482038),(1235,247724370401951767),(1237,792356586808438597562869219360),(1238,1017928976990388338),(1239,11142315338119512449038),(1241,15033565217),(1242,23575750736072334194630662),(1245,282280554095039643588122443794),(1246,1396182408629731366),(1247,23879015370789649801011222),(1248,63779392602162),(1249,9298276030114432434290),(1252,708163969013839053447290413078),(1253,10551974489564368805902),(1254,102266998014131),(1255,2629947),(1256,37782510797050629058805791),(1257,1044962122311065775),(1258,1085490661941551163),(1259,708167596529302768272017711126),(1261,4612172457768638611488),(1263,3514721),(1264,544999332492271641),(1265,19109680920556404770813436536220287007),(1266,1010265462141132823407404638240),(1267,5821299173575732080023232848306202),(1268,11621714496409299034126),(1269,127008090284239),(1270,3416379),(1271,37781108803955435071840270),(1272,86322065391674),(1273,7870515857365382719099762496520224),(1274,86447494243346117275869216),(1275,3689560502618242146321),(1278,2213825487468333629454),(1279,10551749296938616569873),(1280,8523229028602338467990),(1281,37783396411922746918273056),(1282,1445722004530806822),(1284,788221202644033568),(1285,990463861641951598581708652594),(1286,30789479956497),(1288,11807033165858908635191),(1289,130869909533786226404089873),(1290,17531416866987304116436998),(1291,37783211944482009621430304),(1292,11745468561),(1293,36574286124867380379582496),(1294,1040432131183337622),(1295,2535600812172690388554471153336337),(1296,9150593984536427307062),(1297,129207784661167),(1298,3416445),(1299,309515236545922659105659748386),(1300,2028481147634191950832189986496518),(1302,2176968032515577339926),(1303,109411771653782901061181479),(1304,130872972157180921396854798),(1305,195611150781955346336275677201),(1306,416),(1307,12617998514),(1308,31738066224962816346284066),(1309,8670811988390866919538),(1310,544988887064903712),(1311,1017933926604423282),(1312,9298276030116244635762),(1313,113812742430862),(1314,3416411),(1315,1012672735531866478068896120864),(1316,1135044010932404326),(1317,968388282987126926),(1318,47834259308566),(1319,15032655903),(1321,517946396499173398),(1322,563003285842821152),(1323,1040432130981970062),(1324,1040443126635159694),(1325,7896143326083057901743),(1326,138550948626493),(1327,517973337956999210),(1328,11142315338119445266446),(1330,1053905541636317214),(1331,1121511768218574962),(1332,8634112177563386011744),(1333,1017933926738837618),(1334,409870999954382877),(1335,6288304630892586417713187142393894),(1336,103366957998188231465033759),(1338,113812004274351),(1339,108816532386240517144068136),(1340,2535600813684069037527286237528098),(1341,321),(1342,1135030266030686301),(1343,1139534964968824946),(1344,1135039063399211180),(1349,3039543),(1351,102816753819802),(1359,13872496542212319518776),(1360,13872496542762679066649),(1361,1135043453391888414),(1362,3416435),(1364,124259109585010),(1365,76170591763467142023053466),(1366,16643465271),(1367,4611951757196500664346),(1368,9150639005139001606187),(1371,13208332681418425950255),(1372,123159932780577),(1373,1135007169977245719),(1374,8338914727845095194738),(1375,15772434587),(1376,15772434575),(1377,136351924568121),(1378,842273197621723251),(1379,1040432681274695830),(1381,2072606),(1384,1040455772025569454),(1387,103915594293390),(1388,96218677321870),(1389,11585073225236054728730),(1390,990912328907784307),(1393,9298086821201158496334),(1397,1035946125889749142),(1400,13960339611),(1405,118211594494102),(1406,120410617782426),(1408,16107962401),(1410,981897980947316763),(1416,12986944727088460570656),(1418,842273747041992818),(1419,119311374598343),(1421,8486340044054076768371),(1422,8892339564757392293904),(1423,6715263390866586460175),(1424,6715398548333900587023),(1425,837770147146154099),(1428,9298212975317508284491),(1429,124807925784691),(1430,57128644878783260614418486),(1438,14765744338),(1441,824254950284402785),(1442,118761685434439),(1443,62871485216827956612153484),(1444,4026925088),(1446,136351656124446),(1447,12987052816778052313120),(1450,1117024664017354841),(1451,1040449725517127830),(1455,32039965665507388009103366),(1456,1139539913509396685),(1457,1099002566443196530),(1460,1116994974383554617),(1461,1085494518957400233),(1463,481917599077490714),(1465,10588822942266880737311),(1469,16980033590),(1470,15827824379233628250182),(1472,8265082711149895884847),(1473,12765664862997775466522),(1474,9150638968851158327395),(1478,4746638487916962420415619037257760),(1480,1080966172868272179),(1486,136355549462585),(1487,1747464832456163372),(1488,1121523315976364201),(1489,1121520564311597170),(1490,927789357228875799),(1491,1414190210337841178),(1492,8338770595064497520754),(1496,11806479223651947700256),(1501,1135039055613829235),(1502,1630361895557636173),(1504,120410617757883),(1505,12765664863547799822362),(1506,1008919572671488015),(1507,13318999609771288756258),(1509,103367400792108542871592982),(1510,8670983144970466771151),(1513,9298140911124588765262),(1516,12987624852547017867296),(1517,927841582420713487),(1520,15033663521),(1521,842274297670320242),(1522,9298240006267967611082),(1523,1121511768487010418),(1524,9298240006267967471818),(1525,8671010163818981802098),(1527,1765468785135386664),(1528,1080977163420950543),(1529,108816532174561988472799270),(1531,1666430276203339874),(1532,120402764980251),(1533,120410953048178),(1534,129207382007965),(1536,1835041),(1537,12618117929806504124441),(1539,1378133375638200343),(1540,37480722140563735033741346),(1542,131955220144143),(1545,1085494518957662409),(1547,1121523315976626377),(1553,108203104088588605979025455),(1554,1058472919582457970),(1555,1058472919582482546),(1556,15100985398),(1557,12987070831177367224352),(1558,916177787583101432530488442964),(1559,1085496717980950733),(1560,7600878292668978028559),(1561,9150512881256066441231),(1562,12618036865563303231567),(1564,1058466323385000050),(1565,129207382007995),(1566,129207784669403),(1567,127008761258150),(1568,2312442300355490579888528234397719),(1569,1135043461982617789),(1570,355810211233259542),(1571,2312442301262406305528384630046738),(1572,123698749366295),(1573,1099007517198532722),(1574,103366643802269),(1575,129205234262173),(1577,132502896590993),(1578,1711436585663037499),(1581,7018293144695921571928420030791706),(1582,74962256293718162583183510),(1583,118761684885527),(1584,120960977158219),(1585,916151800548483178192161366066),(1586,8486484176836486152307),(1588,103371644007166285533864018),(1592,1121523315238314134),(1593,12618090908207934595091),(1594,1085496717980852429),(1596,6825511497648914481166),(1597,1441220604195110944),(1599,1504280895925338182),(1601,1135039063399309484),(1602,86441406101657428185833501),(1603,986406527706718322),(1605,1058473471284396146),(1606,6863017558368784269427),(1607,1044962122311327951),(1610,8154429267762761384050),(1613,127008023118031),(1614,9150666051479267631279),(1616,13651153627726985224245),(1617,1135043460572610649),(1618,1139528365683449910),(1619,14020088512500852293692),(1621,1080983769818849307),(1622,32947139713105627372126242),(1623,13208413748962376736809),(1624,10551929453568162258958),(1627,63140865388218089501526482497327923234),(1630,129206576603278),(1633,86441553801713007995387935),(1634,13651153631026661310514),(1637,1630397080533745738),(1638,1117010367546597430),(1639,16644489273),(1640,12214796342),(1641,1058448728716075162),(1647,9150593986729276547159),(1648,16643465246),(1649,1085494515534741673),(1653,14315123789751940145186),(1657,14905419600110645796898),(1658,102816485294234),(1661,1139531114798727325),(1663,132503365746742),(1664,37783174879837282938126358),(1667,1058449279075868826),(1669,3652689537967054798854),(1672,132505044115611),(1673,122105197404644304371384354),(1674,1085463728604979342),(1675,2072609),(1679,4243233054552609906714),(1680,1040428282691272873),(1681,1843230),(1684,1040455773166624934),(1686,1139531115805499549),(1688,8523413693780991590574),(1689,1666447868322136114),(1691,113811266068653),(1692,16711942240),(1695,11031603344631304355874),(1698,12322780866295170981919),(1699,11437499272096421175334),(1707,118211393167510),(1710,8486511180284925698087),(1712,916151799441142539984130727986),(1713,927827290380279867),(1717,113259361722383),(1718,12322888959833724805134),(1720,12617969311018801094687),(1722,927843788289327131),(1723,131953878859803),(1725,1085496717980573866),(1728,3506223),(1729,96768768688283),(1730,846779546095444138),(1731,120406858768467),(1732,131956429471833),(1737,101716571013289),(1740,842269349196808334),(1742,1080977166776803345),(1745,1117012560865607769),(1746,15101018170),(1748,481918149437284378),(1749,1135030266030170142),(1750,837701420219359255),(1751,8043618185727237677083),(1753,8634112154473641828406),(1757,1080987069696835665),(1760,86441553675605619815735313),(1763,12416573609),(1766,3825655838),(1767,12214280222),(1768,136345415245854),(1769,1080987062045900832),(1773,1135026959375114270),(1775,85770027606044),(1778,16174022686),(1779,213862125977699),(1780,1630361895557537869),(1781,1116994968142667834),(1783,1612345298024603689),(1784,8634112156672665083962),(1787,11812593830),(1789,129208119345182),(1792,1837534625711849512),(1793,111833718681875605451677746),(1795,13208386729564038815782),(1797,9298086833846011830353),(1798,1932087675817869326),(1799,1819512527466627115),(1802,11812593819),(1806,1116991675178483832),(1807,1058472370632253582),(1808,9298122849998177460310),(1810,13355924648408021327914),(1814,131951059394575),(1815,16106397721),(1816,1966113),(1818,124806650757288),(1820,1932092624492707862),(1822,9150404784419448447030),(1829,1085495068377850032),(1831,11437499272096421175318),(1832,8375664084311025746090),(1833,1040432130981970075),(1835,1139513522210095258),(1838,1843224),(1845,8265123242997524987979),(1846,1035883993079472151),(1847,8633913996085943459883),(1849,117660226895895),(1853,1035926881885814886),(1855,11437373169657520111647),(1857,549957784193497929607120731413282958934050),(1873,129208053096635),(1878,127005875372207),(1884,1639378441399263276),(1885,777502516148493539412450148399),(1886,123323642009937538569273382),(1887,59485386955573298366970991795922845730),(1889,86441553765684210439553055),(1892,1116992773615460380),(1893,9298276025712023183453),(1902,14020088509750865256508),(1913,16107405345),(1920,1080983767805583387),(1921,1080992565912002603),(1928,206716307021912),(1933,8043744286519219970071),(1935,86447494243346117275418638),(1940,32342123247850964247633937),(1943,16949685320931284633034605010952142854),(1946,13872496536165609562167),(1948,1117005969499996217),(1953,72538648572195291275821096),(1957,927843781712404495),(1958,10551974491763392094230),(1961,131953476337832),(1963,1117005963795832910),(1965,1116994968679555130),(1968,1135043453861503065),(1970,9298086840441269624910),(1972,1135039057962475613),(1978,284753715345052498618726211606),(1982,9298140900131283918875),(1992,129207784521915),(1996,1139531116342124698),(2003,74962256293718160435437736),(2004,1134973634403524632),(2015,131947234058263),(2025,6752314571529672384654),(2034,11745411121),(2037,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c06888451015 0x2040908a8105c6 0x127c3c381f7042e 0x10145e684c30b22) (w 0xedc1c7806912f6 0x169c70f851b0e3a 0x4c1b688f10b0a 0x8c052801b061e)) (q (w 0x18405e801d0172 0x1f644b3881a81a3 0x20f43d340e19016 0x3844ff87a90eb2) (w 0xffc295857d0cba 0xc341db859f157a 0x39c49383b1130a 0xdb417183b507aa))) (q (q (w 0x7405c80a50026 0x34428c8061017a 0x1e62070c01b061e 0x27fc59087a91a3e) (w 0xc3c2be865d01ba 0x26459080dc81cf 0x2af41ab40e98cba 0x18405e80d10a32)) (q (w 0xaac14640f38026 0x29473787dd10ae 0x2f41b4865f0172 0xc3c068801300c2) (w 0x347c44140ff8036 0x1cc407f80890f9e 0x6c18780a501e6 0x18405e80d101c2)))) (q (q (q (w 0x3ce102824e81a3 0x38440a8ef301a1 0x2f82068c0610172 0x3e2070c0610172) (w 0xec405c80e107ae 0x3861b68061003a 0x202a07ccaa51469 0x14ac5e6881b0e4e)) (q (w 0x1c7407c85c107ce 0x23c42c2850d0b12 0xc3c68f82031026 0x249c01180a50036) (w 0x1ffc07083b1076e 0x1f6400e836d0026 0x18405e88010172 0x6cc1558da881f3))) (q (q (w 0xc3c3ec880101f2 0x2f405c80a50036 0x1cc207cc06101a2 0x6c1af857d01d2) (w 0x3444b8812d014a 0x4c030801d06da 0x1fc2074c0f901c2 0x2dbc43489130b32)) (q (w 0x21d427f887881ff 0x7dc4e6861301fe 0x21f4212842d0b9a 0x26b459e853f093e) (w 0xc3c07484030a56 0x2f405c80a50036 0x4b41d883b5124e 0x384009801d12e2))))) (q (q (q (q (w 0x8c1b68c2501f2 0x1fa074c0d100c2 0x15f41eb87110c72 0x14ac1f3802901ce) (w 0xec449380a50036 0x3e407083b5061a 0xdb40688971025a 0x2f40748013003a)) (q (w 0xac44ae407f80c2 0x39bc3ee885710de 0x26439840e7861e 0x29400d807f01ce) (w 0x3e407080bd0172 0xdb40688971025a 0x1fe0098061003a 0x21e4474820309e1))) (q (q (w 0x2f3424f84e90fd2 0xa41f3852b12ea 0x2f405c80a50132 0xedc1da830d124e) (w 0x3a407c80e10762 0x161438e8971025a 0x741b6807f0046 0x372014c0d100c2)) (q (w 0x39e1eb8b210886 0x1c9c4378ca508b1 0x1f7442b80e710c2 0x1fc2c285890052) (w 0xec41db80e101f2 0x7405e80d112e2 0x18405280230172 0x4e1b680130036)))) (q (q (q (w 0x1d1422d84570971 0x18dc37c884512a6 0x37a00dc75d0e42 0x6744d140298102) (w 0x1a2c49783bd045a 0x3dc51e8593113e 0x99c463883700c3 0x101424c407f90de)) (q (w 0x814323877281a3 0x205a070c24b153e 0xd6471285710336 0x381c39c863681cf) (w 0x3e605c87b281d3 0x160c2be85b91c71 0x23e135808f13c2 0x3fe198837d1091))) (q (q (w 0x13e0a1804f1a29 0x24bc15c82730c9d 0x1d7436787d31692 0x46e2d5843a821b) (w 0x1f4208ecd770afd 0xa9c3278647010a 0x47e41888f31106 0x1f4413280890c4d)) (q (w 0x14251841c8243 0x28422584390676 0x1af433889df0146 0x3c44a7824b09f6) (w 0x1402a416b8112 0x36c4e5844b0872 0x19c432e89df0146 0x19aa002c08901e2)))))) (q (q (q (q (q (w 0x1b420f807d0c8e 0x3c405180a1000e 0x38444a40078446 0x10e400584a30672) (w 0x1cac06d89cb0896 0x1c33786731252 0x2a84302824d0446 0x5ac002876f0d7a)) (q (w 0x1623680f10112 0x6a2003c6470c9d 0x7fc52f40559c6a 0xc5422f882280db) (w 0xaec48d8b4880fb 0xc54706857c8143 0x3865c8886a8147 0x3c6135808909f5))) (q (q (w 0x3c20b5ca01158d 0x273c34940f18406 0x5743a6419195b6 0x20dc47f89df169e) (w 0x268c300419b894a 0x2d2433d819e834b 0x11f427f88450d16 0x19520ffc0a9033f)) (q (w 0x149c3988043015e 0x207c431883302d2 0xe841bc8844842f 0x86e2be86fb0772) (w 0x1dca111c0af0c8d 0x3ab4187422d8db6 0x8f60eb8cf30463 0x26a135c60b11a5)))) (q (q (q (w 0x1294115409b8c96 0x11842328772852f 0x534355429982ba 0x23544de82a70552) (w 0xc6c18742ab8d26 0xb6e11283688563 0x8be11c822f0b99 0x1baa11cce5d0f8d)) (q (w 0xd9c3d942dd8c96 0x114421b845285c7 0xbde28c8a4085eb 0x74c0ea816111b9) (w 0x3be0778e5c82c3 0x520e9c45513d5 0x5602f806302c6 0x112202fc2ad0f09))) (q (q (w 0x174c62a40638802 0x75632b86e682c7 0xc3a180c6411801 0x38bc72e430798a6) (w 0xc8660083098c86 0x1efc1de84170bc1 0x1d0476e81811406 0x224c15684a514aa)) (q (w 0x1d743678a35144a 0x114422084528647 0x1cc462f80aa865b 0x1934378835c8157) (w 0x94458882988677 0x1cc21a2c75d0e42 0x3441e4347815e 0x53c0e0400b8016))))) (q (q (q (q (w 0x79c187414f82a2 0x79e05e87ca8383 0xc3a1a5cd99061d 0x260c4674357889e) (w 0xab42eb435f9052 0x1a1c217830e86c3 0xdb61cd852686cf 0x1a0433e893f1e21)) (q (w 0xc3a1bcc9370162 0x324187438b8912 0x62e0c5830e8193 0xc3a1c6c9631001) (w 0x278c5be42cf859e 0x209407f438f88fa 0xdb427f8459114a 0x10ec3988527001a))) (q (q (w 0x10f407fc57d0e22 0x15f44a887111146 0x22a41b688de8723 0x258c18743918722) (w 0x3600689b48737 0xcc433686db0e99 0x13fc22c8711107e 0xfac61a43a18afa)) (q (w 0x1c3c37c8745077a 0x18dc27f8459012e 0xea618a89510b8a 0x23221d6c6530d31) (w 0xb8436543cb9286 0x9a41d6813887ab 0x1afc1018e4f049e 0xaa44a6413986d2)))) (q (q (q (w 0x25c32986470232 0x1b64343866701be 0x1cb421c80ad0e56 0x218c61887970782) (w 0x3e9a134c85b103e 0x20dc1c743dd8bfa 0x1d021ffc45d1856 0x25c32a440388ba)) (q (w 0xb44449895b0126 0xf5445e44078742 0x27b43ae86cf12ca 0x43c0e34409946a) (w 0x2ec41c6410f8222 0x21846d78406871b 0xfc451a8aa51fd6 0x1bfc16883ca881b))) (q (q (w 0x16dc7f5840d0132 0x15f451a865d154a 0x316a206c12d07e2 0x75c17644178dfe) (w 0x107e0b08ac6883b 0x21b2210c2670c61 0x4b442b8a2104d2 0x117407f875484d3)) (q (w 0x9a404c8cb11866 0x3fe096857d0cba 0x1eba211c2ad1279 0x109644388190a02) (w 0x1f4c4368c331961 0x1b642be865d01fe 0x200207fc12d06d2 0xe2207fc0ff0846))))))) (q (q (q (q (q (q (w 0x260c45843898132 0x1174211c8351212 0x2dcc658442d8722 0x10de0ec83848863) (w 0x25940ba843986d2 0x11063e98cea8877 0x23ea0e8c1d1061d 0x5ac20f44459e22)) (q (w 0xe64245416b8286 0x29740f7441f908a 0xd468a8c32889f 0x20401a816a88bf) (w 0x15f432e873101ba 0x18ec3808f7c8913 0x12241e580b1110e 0x236428489648917))) (q (q (w 0x122e24588770c76 0x221c42b8b4f0531 0x15f44ef8b1110f6 0x124610182aa8533) (w 0x2d3c0d2c2b90349 0x1a4c2e987d3125e 0x3df44108b69110e 0x277c1e580b11b5e)) (q (w 0x1da41b486d90afa 0x66c43744958eba 0x1cc420f85f9094a 0x66e2be865d01ba) (w 0x107e4308bb111d1 0x66c43c84a791ce 0x2914297863b092a 0x122c1b486d9146a)))) (q (q (q (w 0xe8e22a83a2892b 0xaac11a8f1b0782 0x80c349819d14a6 0x217c1008267169e) (w 0x232c464887711ae 0x14bc24584951052 0x15f44ef86fb0cba 0x1da41b486bf0db2)) (q (w 0xaae19081b70eba 0x280c36e84650dcd 0x18ec78f84a50e82 0x2c445a7822503b6) (w 0xb5c1e5887b110e 0x15f44ef865d0636 0xaac1878047021e 0x122e19083690d4e))) (q (q (w 0x175415389410275 0x1b9c67586970aa6 0x1954323864b0e86 0x351224ac1db001e) (w 0x1b8c329835d0022 0xa1e0e382871d06 0x76c0ec849514c2 0xc6c4eb8285015a)) (q (w 0x21dc46b8b4f0436 0x122c46588c91572 0xaac1878047021e 0x1bec4ef86d90d4e) (w 0x15f41b48aa50cba 0xaae1cb852f146a 0x145c00c87671385 0x22e44208c3f0652))))) (q (q (q (q (w 0x21e21aec5170286 0x145c33042998532 0x7c2245c2ab0c76 0x220411b84e70fca) (w 0x1294615887b110e 0x2c40578f7d1622 0x129c14c44cd8796 0x133439884890336)) (q (w 0x2914155848b0fda 0x15f44ef8a350e8e 0xa6631d83690db2 0x2043a0801910e9) (w 0x3b0c78f83cb099a 0xc3c023831b188a 0x15f432e89df0532 0xa6652782ab0c76))) (q (q (w 0x217c11ec8530479 0x1a4c1698b4f0fa6 0x259415689df0db2 0x18ec46c857d06d2) (w 0x232455c887711ae 0xa6614c88291196 0x180415c846f1345 0x2b0c0f7892f0a06)) (q (w 0x1d743b488210f7a 0xaae3e988870ba6 0x117c0408fe509a5 0x2b6a237c1430702) (w 0x122e436891f055a 0xa62253c0810701 0x213431a42998c86 0x24dc33f89ed1256)))) (q (q (q (w 0x13461568190899b 0x2c415684a70999 0x1600287bc899b 0x1f820f6c1ed1d59) (w 0x235c3e28da304ea 0x139601a818689af 0x24c5c18feb16bd 0x123c09683f111ee)) (q (w 0x2a9404080350082 0x28d4128820f0e32 0xec2277c0b10afa 0x3fac1a88407163a) (w 0x4b42db83f11706 0x20401a803b091e 0x9441078a45154a 0x13c6058852f146a))) (q (q (w 0x2c1424483bb061d 0xbcc43a43bb8532 0x2c47be83cb0e82 0x68c3a742f38912) (w 0x3b7419b837f08ca 0x174c52a8741052e 0x13c4443888910f2 0x28d451282f3061e)) (q (w 0x159c31d83bb0532 0x3df415588868347 0x1b6429784890162 0x300c3de429786d2) (w 0x13bc2be8711110e 0x4b41f88297061e 0xa642b381a30dbe 0x1d020d1c63b0776)))))) (q (q (q (q (q (w 0x2c47be83cb10ea 0xa5e0a184891a52 0x129427f81d30259 0x221c444887907fe) (w 0xa5c18784f110f6 0xeec14c857d13be 0x190c0d1851d0c76 0x216c5d888b28347)) (q (w 0x22220e9c8731162 0xa5e4438b690a06 0xa5c12884e5041d 0x37aa179c9eb08aa) (w 0xfc46148d711986 0x74c179812d081a 0xda432e87110db2 0x14bc31d81a30afa))) (q (q (w 0x1b6417641a38532 0x199c1548d1285e7 0xeee3238653129a 0xffe4b484cd061d) (w 0x2194359440d9226 0x13be11084e58416 0x944110807309c9 0x14061ff88b289e3)) (q (w 0x140442d884f0f81 0x21cc58288b3055a 0x152280c63b0532 0x145c1b787c3184e) (w 0x2dac63a854513d6 0x290c52b40558a2e 0x30ac3f3450980a2 0x4943cc8a130e56)))) (q (q (q (w 0xc9c22a8509061e 0x2224410887b13d6 0xbba092c63b0a02 0x142e0a186d91fca) (w 0x14b643c88751855 0x4943ae87210c86 0x2e32092c63b1112 0x2d5c04087531702)) (q (w 0xedc1ec859f0802 0x27ac22a80b11936 0xc9c284830f0c86 0x4940d1850100aa) (w 0x1a3c08b8bee8a7f 0x128425183c5099e 0x180c302844b0526 0x23fc48f803711d2))) (q (q (w 0x1ec439587710c86 0x22e412f84cd0a16 0x45e096852f009e 0x1ec2000c00105ad) (w 0x13bc6d442d787fe 0x2c441b8b6f11ca 0xf641d8835107fe 0x401a8f2905ae)) (q (w 0xc3c206852f047e 0x154092853f022e 0x45e0d1863b0a02 0x21ec22a88910009) (w 0x215c5b487e71042 0x23a2002c8871112 0x2d5c04087531256 0xedc2cf8401199e))))) (q (q (q (q (w 0x2c44f584551936 0x68c4f580050c86 0x1608b85010c76 0x24c479a81550ca1) (w 0x1afc49f82b905de 0x20e405785df0db2 0x18c450d872b0e4a 0x21e443a852d094a)) (q (w 0x221c410887b025a 0x222442b8b690c86 0x49608b863b0346 0xdc474842110dd) (w 0x239a16bc91f11fe 0xa44430440d8522 0x99c04c892a8523 0x2c416b840d0522))) (q (q (w 0x45c096863b0c86 0x160d18005024a 0x21dc15684d71191 0x142208bc8d90c86) (w 0xff418f4125864e 0x14d436d87030126 0xf0c1e284af0ee6 0x232466f8293046e)) (q (w 0x190c46b88cb1052 0x1b3c4948125025a 0x142c17587130e56 0x13c45c87a104be) (w 0x21dc46c82ad0a5e 0xc3a027c8a1022e 0x154468804f0876 0x18ec46c82ad022e)))) (q (q (q (w 0xa6445088cb047e 0x7ba027c00510ee 0x18ec46c8055855a 0x235c027885f04ce) (w 0x16062800510ee 0x2c415880b10911 0x45e0408a1c809f 0xc3a027c04f1159)) (q (w 0x234a0d1c31b0912 0x13e0028883009e 0x1182148c15d0c9d 0x21aa14cc34508d2) (w 0x13c090c0050242 0xac60028882809f 0x4b216bcc491851 0x20401a848f080e))) (q (q (w 0xf0e1b78970868b 0x14bc107834504a1 0x23cc1a2c0b1072e 0x4b21e2c8e31062) (w 0xff622a845d13d6 0xac402780050789 0x13c00288d2809f 0xf161ff85ee809f)) (q (w 0x234c00282b1009e 0xd6a027c121000a 0x1762090c9eb064e 0x4b2027c04f000a) (w 0x94401a809901d6 0xa6412840eb841e 0x22b447181a310d6 0x234c47988311106)))))))) (q (q (q (q (q (q (q (w 0xd6e0028cab122e 0x68c1288c4910d5 0x220c65588d306b6 0xc3a1adc005115a) (w 0x145c64e43ff82d6 0x5ae040816a881b 0x4b4186874b0fa1 0xdbc5608971076a)) (q (w 0x22ea210c8e30a2e 0x2d54186805102d6 0x32ac0928509025a 0x36a4278800082d7) (w 0x24340b5830f16de 0x220c4188cab0842 0x13c002823f0a5e 0xf14441400186b6))) (q (q (w 0x1446980050002 0xde404083da8003 0x238c48b89eb08aa 0x2d5433c416b90d6) (w 0x238c5ce816b025a 0x41ad804f000a 0x30a2027c2b10162 0xd6c158804f01d6)) (q (w 0x176400288d30002 0x2fe44cf4001800a 0x1e640d1803d01ea 0x15f437d887310f2) (w 0x13e0a18b22800b 0x204293803507c9 0x125414340eb809e 0x149c2be86fb015a)))) (q (q (q (w 0x76c1b486a7021e 0x2d3c10d831b03b2 0x1e743d787a502d7 0x35ac27981dd0f46) (w 0x2a9400280eb061e 0x14bc3ae8a350e42 0x3ae00085670902 0xa1e1dc84b30979)) (q (w 0x195c158c46b13c9 0x27f21adc28704da 0x9c4136813b19e6 0xa1c51489e484db) (w 0x9b445e86d713be 0x5a432586530d2e 0x9da136c2ad010e 0xde60fe827186b6))) (q (q (w 0x1f7c52e84b50f09 0x214c11543c59112 0x22243e98cf30b1e 0x86c0ed81d90c76) (w 0x7b41878f4b044a 0x21cc4438879169e 0x1b642b3887b1042 0xf6e3ae872106d2)) (q (w 0x176c0fe8e030f7d 0x76445e826d04ee 0x11c279891f03b6 0x7b4187863b188a) (w 0x239c0d180a5015a 0x14bc47d88351162 0x1ddc1b486d9047e 0x108651a8aa50eba))))) (q (q (q (q (w 0x5aa21dc1bb12b9 0x1d7439088b311fe 0x1884259858e82d7 0xab42e987d30f0a) (w 0xa140ed81d902d6 0xda435386d9021e 0x25920b5c75d0eee 0x209445988710882)) (q (w 0x11060238041114a 0x11863e98cb70f09 0x76447482ad0ba6 0x43c142816b03b6) (w 0xda435386d90882 0x25920b5c75d0eee 0x37445982ad0876 0xc3c31d816b0346))) (q (q (w 0x2a941ed842103da 0x3ac1b48a350d0e 0x159c00084810a5e 0xf6e2888c2c81d7) (w 0x24a451286cf08c1 0x78451344218cfe 0x235434580f508d2 0x221c410887b052e)) (q (w 0x3d64448b6910ae 0x268c25e876b0c01 0x215423482b5144e 0x21e407a88728877) (w 0x3d607587990c76 0xa1c33181990055 0x277c0ae828900b2 0x1b5436b86c30cd2)))) (q (q (q (w 0xab463d84d30d9e 0x247c10183c11336 0x20d443687af1866 0x259446a886e8057) (w 0x22c2015c02b00b3 0x1fd2015c02b00b2 0x193c32e819982ba 0x77c1ea82610d8e)) (q (w 0x194c34f43d583c2 0x2540bcc17908c3 0x2b41ea8d0113a2 0x247c10181df084a) (w 0x20d443687af1866 0x1bec1d143d591f6 0xda42be84590d0e 0x3a0c54585a28747))) (q (q (w 0x116632984258d32 0x78427e8091012a 0x1ec4101826703be 0x14bc437883711fe) (w 0xf041d180fe88d7 0x12862138bfc81ff 0x1f82251c451064a 0x128c1348a2104de)) (q (w 0x24b439180810fba 0x1e5c0ef81e10842 0x159c000881f01fa 0x174c07a82ad01d6) (w 0x654429842483bf 0x14840aa833d0222 0x25044e887e10f06 0x174c0ef820304ce)))))) (q (q (q (q (q (w 0xf54297846b055a 0x3ac07a863b0056 0x36468041df8ace 0x30c42a0826709a2) (w 0x18ec01583d503be 0xae2b380eb01ea 0x229442d84091165 0x3d407585670056)) (q (w 0x289420c402b8c76 0x77e3688415067a 0x27bc3f087831282 0xab42e982031762) (w 0x23a44308685007a 0x236c47388a30f46 0x20d44fb87ae807b 0x2a940b541e191f6))) (q (q (w 0x1e720b5c31b146a 0x5ac452882513ee 0x18ec01e802b03c2 0x4240852f01ea) (w 0x221a015c0eb0ace 0xad40d2403d91aa 0xa5c0f7876908d2 0x174c5b488210eba)) (q (w 0xf407ac8871112 0x14bc42b88790c76 0x159c204403d81d6 0x696436891f11f6) (w 0x914353815d02dd 0x694622836903de 0x22c4436891f055a 0xf6a0b7c8fb106a)))) (q (q (q (w 0xbfc22e872f0e0a 0x2d3c257849310a6 0x24fc4ef8ca7050e 0x1b4c36b8757144a) (w 0x174c43186cf0da2 0x18843be8776834b 0x22f40a886ab0342 0x174c0d287d318f6)) (q (w 0x218c40f886f055a 0x6962b384810a5e 0x4b43fc85070941 0x24c42bc81290102) (w 0x1adc36189bd1c9e 0x99c10182ef0d9e 0x2d3c7b0823483c3 0x1af435b89df0ed2))) (q (q (w 0xa9c355814d1a8e 0x99c029852f0552 0x1162122c8ff106e 0xa24007814d032a) (w 0x1adc36189bd1c9e 0x2b412286930d9e 0x99c10185670a5e 0xa3a122c8ff106e)) (q (w 0x351c35c89ed02f2 0x24404a86ab029a 0x64427d82a9054e 0x20dc47f81e1048a) (w 0x99c10180530ace 0x148432a82e682f3 0x2b4088809508d2 0x34043f089410f06))))) (q (q (q (q (w 0xab42e984d113a2 0x694101826702f2 0x5bc2b3848102d6 0xac029803d0c76) (w 0xae297800101d6 0x192423484b31091 0x1d5c3f08783012a 0x80c15684d11a02)) (q (w 0x3ce403788b30d9e 0x229441281d310b6 0xf431d816f0056 0x29c0ef402b81d6) (w 0x2ec43f089410f06 0x1a1415685d309a2 0x236c47388e910c2 0x3ac01e863b0056))) (q (q (w 0x220c015c0010902 0x35dc2658bfc807b 0x5be015800101d7 0x24a4367892305dd) (w 0x50c591808101b6 0xac0b7831b061e 0x3ac18d823082df 0xac000816f03ae)) (q (w 0x1f420b7c02b122e 0x443580eb01e2 0xf4015816f122e 0x191201ec02b115a) (w 0x8f2015c03d0056 0x13fc1de822504de 0x14bc51e836900c2 0xd741878f4b007b)))) (q (q (q (w 0x2224443882110f6 0x3ac5b4806081d7 0xb3431d812d10ea 0x208401580010a5e) (w 0x3ae4418879110e 0x1ebc555802d168d 0x75c0ee83711582 0x251419f812913fa)) (q (w 0x28fc0838559187e 0xb3428b8b6b185e 0x2940d140f18c76 0xab402380f102df) (w 0x18ec1ae891f061e 0x184438899281e3 0x1da43538445021e 0xda404b81db03b2))) (q (q (w 0xdb418d84f30eba 0xc3c0bcc45d008e 0x3ac29780f106ba 0x431d82cd025a) (w 0xa1c4ad40f18056 0x1cc402187211006 0x646293836d0eba 0x69647d8835123e)) (q (w 0x6940efc45d06d9 0xb3409680f10712 0x3ac01580010c76 0x69653f866481e3) (w 0x15140d281790259 0x428b852f16c2 0x245c322840d061e 0x69607880eb0056))))))) (q (q (q (q (q (q (w 0x4b41c481df122d 0x407881a5157a 0x33aa078c02b0a2e 0x7bc04b887104de) (w 0x11c622831b09e6 0x77e34281ee834b 0xab40d2830f06ba 0x18ec16688e9025a)) (q (w 0x20ac075802b0002 0x238c07888e711b6 0xcc438f40eb81e2 0x33ac679870310a6) (w 0xb4c1378711095e 0x28f4345847d12ca 0xc7a078c45d055a 0xf9c19c837d045a))) (q (q (w 0x312c3028293046e 0x1774385893f13be 0x1b3c36986d70ba2 0xab429788bd0dda) (w 0x22cc096895908ba 0x2294000863b059a 0xd320f0c8b110e6 0x29ac12a8c8b157e)) (q (w 0x22b2116c5170032 0xac07588a303c2 0x10d4015c0010026 0x29743c2888881d7) (w 0x78624f84c1097e 0x21cc0f0816f0935 0x20413a84da82df 0x297422880a71cba)))) (q (q (q (w 0x12fc06683250306 0x786000887d0982 0x7452b811d061d 0x78424d8bfd0046) (w 0xac075864302de 0x3ae00083710002 0x68a08ec6430055 0x13044568183014e)) (q (w 0x8c72941e18002 0x15f432e81f88047 0x294011830f0636 0x245c0b781e10936) (w 0x401580eb023a 0x3ae08e88828047 0x8e00083710045 0x30a41338c4914a5))) (q (q (w 0x47448b80eb0056 0x33c1d740238046 0x30f428b84bb17ca 0xac116811d0c7a) (w 0x33e01185170002 0x30a4075c2671459 0xe243218883122e 0x33c28b8abd025a)) (q (w 0x4c01580010046 0x10c09c40238002 0x3004011402b815a 0x21d2011c02301de) (w 0xf1427f82571826 0x127c28e888710f2 0x22cc02381f2819f 0x3ab41878ebb0f0a))))) (q (q (q (q (w 0x2d2432e865f03ae 0x18ec52e857d06d2 0x68a08ec49f0046 0x358c0cf41399aee) (w 0x209445187e31aea 0x4744418139114a 0x32143fb411d893e 0x26ac27f82371442)) (q (w 0x15f436787210cba 0x21ba0b7c12d0efa 0x29c56d848b0f0a 0xda40f7865f1d92) (w 0x304c0cfc25714ba 0x8c28e80cf02de 0x33e08e8001093e 0x1fdc3f1802b0fb9))) (q (q (w 0x1cc429389c91fd6 0x112404083e71e9a 0x1d6c2be865d08a2 0xc940cf402b8b8a) (w 0x26ac22584550056 0x1df40b786cf0e42 0x14bc08e80cf1106 0x21e2015c49f0002)) (q (w 0x2982067c887046e 0x4764588911008e 0x8dc4708bc514c1 0x1c8435380cf023a) (w 0x4a4187875d06d2 0x156461f812d13a6 0xa5a067c51d1826 0x2640c8411d90ea)))) (q (q (q (w 0x20d443688e7123e 0x8dc20f416f91f6 0x1b3c39081d302de 0x4b408e816f8eba) (w 0x8c28e8c13019e 0x1c845ec88e2819f 0x1b3c2b2419f8eba 0x33c0cf41e18eba)) (q (w 0x401584cb084e 0x17c474402b893e 0x51c5f080f70996 0x424f802b007e) (w 0xc0c6098adc8057 0xda436c82aa807f 0x18ec29788871112 0x1264171839e80bf))) (q (q (w 0x3c04d40cf8172 0x3de2238b228137 0x1a1c06f8081009d 0x125c1a883a50dfa) (w 0x294186845f01ee 0x67e23788410286 0x1b3c390835b1179 0x2984136809a83e7)) (q (w 0x67c1878047188a 0x247c0d182ad015a 0x20d445888e71222 0x8fc28e852f11f6) (w 0x26e21983690d4e 0x2d0c05280f70931 0x67e28e84891082 0x53400783ad0275)))))) (q (q (q (q (q (w 0x298405689af021e 0x5ac0d18047188a 0xda4353823f0a5e 0x1724007852682d7) (w 0x33ac103844110e2 0x25943e9883b12ba 0x22ac4598175055a 0x1b3c0b588a5104a)) (q (w 0x31fc52c416b8eba 0x3dc451849706a2 0x50c0cf80a5061a 0x5ac18784891082) (w 0x147431d84810136 0x15f437d80010056 0x256c4f2409b8046 0xa1c06c875f033f))) (q (q (w 0x239c48f81a30322 0x1c8447d88351162 0x7e62be865d0eba 0x5ac18783291081) (w 0x120404d812d03f2 0x8c02f851d0c76 0x1474000803f0002 0x3fa015c02b0046)) (q (w 0x9840b986ab00a6 0x22f4487883b02a2 0x247c1018201055a 0x20d4443886d11ce) (w 0x1b3c03281d311f6 0xfe01580230eba 0x21e442b80f511a9 0x17e1e083a280a7)))) (q (q (q (w 0x21bc41b88ff0921 0x3d613986aa8137 0x1f4c1578863103e 0x26c2e98bb1117a) (w 0x147c17e8c2c8137 0xc24a87050a4a 0x43c10d800f015a 0x11c6228a610636)) (q (w 0x1b3c5a7805f0136 0x19643ae87770e42 0xda435385c50eb6 0x14c20f80590866) (w 0x18ec0e98065007e 0x1b3c00084810a5e 0x14e011802b0eba 0x5e451e83c10135))) (q (q (w 0x19643ae87770d9e 0x47420f80590b8a 0x18ec0e98065007e 0x1d743678053025a) (w 0xae011852f0056 0x23cc486849514c1 0x13cc087821b015a 0x11c0d18c45169e)) (q (w 0x1c841b486a70a5e 0x220c47188ad0eba 0x14741ee830f122e 0x168a01fc02b0046) (w 0x193c34a88710636 0xaa41538095029a 0x23543498a2d1a8e 0x23cc4358b9d01c2))))) (q (q (q (q (w 0x1d7436788ad1062 0x245c44185c50cb2 0xae297802b007e 0xe044f380810a09) (w 0xfe15680a7096a 0x2792015cc010055 0xa1c5a786e708ca 0x26e009800080a7)) (q (w 0x219442c86990275 0x3862798b490082 0x9bc0708f2f0b91 0xaa070c17504e6) (w 0xce42ff402b8136 0xf0448a40ff8926 0x47645887af1866 0x2ac402384390d45))) (q (q (w 0xab408e81ed061e 0x4b4202863b123e 0x8fc473888711f6 0x18ec0fc411d9162) (w 0xac0a3811d110e 0x4c48b80010046 0xab4508411d8002 0x1d74367863b123e)) (q (w 0x47443688e7110e 0x12d4169411d922e 0x18ec3ef888914ba 0x1caa0a3c879023a) (w 0x3d6c2258a5706ce 0x20424f8bfb0042 0x27c44c486c101a2 0xc3a0b5c8730902)))) (q (q (q (w 0xdb40f680d9007a 0x18ec44480050346 0x51c0b5812d10ea 0x21ec08e80010056) (w 0x220c43c88731042 0x60c05384da800b 0x9f201ec8b904be 0x101445c8dc7045e)) (q (w 0x11540d7842e828f 0x132457d86650102 0x2cf424f8427098a 0x29c6ef416b880a) (w 0x18ec52e81a303de 0xc3a0d7c005023a 0x35d46b184891b52 0x1401181af1156))) (q (q (w 0x127c7ab844a835f 0x2e43ae80d10e42 0x6bc0a3830f02d6 0xf20b5c02b0002) (w 0x27a416a403d894e 0x29c01e830f178a 0x25b201ec2ad0fd2 0x2bec2a480810252)) (q (w 0x2f140ba8559064a 0x51c59e830f084e 0x238431d88e9007a 0x4011840502d6) (w 0x382a01ec0050056 0x97c3458a3d055a 0x51e45c81ed0c76 0x229441280f11165))))))))) (q (q (q (q (q (q (q (q (w 0x51c187863b02f2 0xac00084810a5e 0x47401e812d000a 0x6940eb823081e3) (w 0x18ec47482ad12ca 0x3c441588db1146 0x1408e803d025a 0x130c1a08664807b)) (q (w 0x101459e84c704ae 0x26442e3811681e3 0x122424f80a50932 0x3c4096845d09fe) (w 0x279a078c143193a 0x35dc59e8723093e 0x11c41888f30fe6 0x2cf20a3c8ad022f))) (q (q (w 0x51c0b5c4050996 0x5e44564147880a 0x3c41878147025a 0xac32280010a5e) (w 0x238c01e8005023a 0x26f2002cc01007a 0x14c0a686b514de 0x6744ef86590d56)) (q (w 0x11f42e2805f056a 0x18ec44488d50d16 0x215c439882110f6 0x4b443a8060807b) (w 0x20844398b69007a 0xac002811d0a5e 0x268c44f403d836e 0x22cc41b8b4f08aa)))) (q (q (q (w 0xab415389df09ba 0x1a2c23e819d0102 0x1a41338059145a 0x51e04a80de81e3) (w 0x5d6297863b01e1 0x1dea075c09901d5 0xb9c40f82731006 0x25c15688bd0fa6)) (q (w 0x1fc1de80990126 0x74c032844506da 0x28f43ae86cf0ed2 0x1174002852f02de) (w 0x196011811d025a 0x401e81750c76 0xf6002811d0056 0x20405286c10259))) (q (q (w 0x2da4622831b038a 0x19203fc87310ae 0x18ec03f806581e2 0x4297803d061e) (w 0xf6002811d0056 0x21e434289d503dd 0x220c01ec005007a 0x2940b5824280ff)) (q (w 0x99c51680810d82 0x3ac43540f180d2 0x403f80f1025a 0xf4002811d0056) (w 0x1fc032888280ff 0x47401580010a5e 0xf4471803d000a 0x2944c840058642))))) (q (q (q (q (w 0x26c002402b8e62 0xae22e802a800b 0x227c2ff82751f51 0x1963218004807b) (w 0xa14087887119d5 0x18f4002407f81ba 0x37c220873081d7 0x15f432e875d0d9e)) (q (w 0x3840078a6081e3 0x2464479890d117a 0x2fc406e810f015a 0x245c44180eb01e2) (w 0x1a9c03283dd061e 0x15f41b486cf0cba 0x147411f852f0eba 0x4e445640e18046))) (q (q (w 0x14a450e40f18982 0x126452c85c7006a 0x122464e80a50936 0x3c0c1568384823b) (w 0x13cc48c81d911e6 0x474187888317e2 0x3ac1b4864301e2 0x38411f80050046)) (q (w 0x604d83210002 0x3c0c4b282ad086d 0xda444188f31232 0x3ac0f04005861e) (w 0x25ea000c00100ca 0xc8400040238c66 0x1963f788c88003 0x1bcc01a81cf061d)))) (q (q (q (w 0x80c058820f01ae 0xc3a04dc3690cbe 0x4bc08f40d78396 0x28b46a382a9012a) (w 0x1244358b9d0d26 0x19643be86cf120a 0x18ec48b80010b8a 0x146c47840e19332)) (q (w 0x18ec07088e281d7 0x2d3c232888e81c3 0x174c2528a550e82 0x221c444887710e6) (w 0x1d743bb872110f6 0x22c4058832281e3 0x12408ec8d7123e 0x2e9c07a411f81e2))) (q (q (w 0x58c45e89650fa6 0x23a44518ec30ef2 0x21e441588db11ce 0x1ddc36788c90796) (w 0x197c2be865d0eba 0x66a07ac0e106d2 0x4e62be87190162 0x4e446c8bb110bd)) (q (w 0x3c408f811d03a6 0x43ae86cf01ea 0x154452340f181c2 0x14c024885716d2) (w 0x222443f88730ba6 0x1c8443d8821110e 0x4070875d0ed2 0x4761df862081eb)))))) (q (q (q (q (q (w 0x270208fc51b1445 0x176c0fe87bf1b0e 0x764052835b04ee 0x54408f830f0636) (w 0x247c45888bd12ca 0x1c8436788fb106a 0x12411f875d0eee 0x4e60ae8cea823f)) (q (w 0x25942048261188a 0x20d448f886d117a 0x58e3ae86cf11f6 0x1aac32788710ef1) (w 0xaa409b814d0266 0x80c34989bd054e 0x242c43788ff106e 0x207c13983be826f))) (q (q (w 0xab445e87d30c42 0x4dc2e98bb1050e 0x47c0e9816300b2 0x1ddc39086cf01ea) (w 0x19642be865d0eba 0x159c07880e10b8a 0x9cc65640f18002 0x25943e986230c42)) (q (w 0x23a42e982ad117a 0x3d643c882b11ce 0x1d74367877701e2 0x602078c56701c2) (w 0x247c46b8ecb0162 0x247c15688f1023f 0x11a44474137910e 0x129452a874108ca)))) (q (q (q (w 0x21da0b1c75d0eee 0x22242e9816301d6 0xa42075c56710f6 0xa3c15382a912aa) (w 0x12402c886f0d26 0x3df447f883704a2 0x19643ae86cf11b2 0x5ae1b4865f0b8a)) (q (w 0x12cc0d088290b1d 0xb4c31084e304e6 0xab44b288bd0fa6 0x1ddc367816b0ba6) (w 0x21c4327416b8eba 0x3ac478816a82df 0x42b3851b026e 0x1d74367877701ea))) (q (q (w 0x3ae078856701c2 0x21142c58a1f078d 0x214c029810d0456 0x1acc35a86af0dc2) (w 0x37a442240f18d62 0xae451384650f1a 0x1a4c65782970c02 0x3c4104823f04ce)) (q (w 0x1f4c17c85bd00f6 0x1da439b875b0e8e 0x171451a86d913be 0x174c2be88430eba) (w 0x222443f8df106d2 0x21ec41088871102 0x26c38483f881e3 0x4a404884130cae))))) (q (q (q (q (w 0x17042de82a70552 0x32bc0eb85831262 0x80c13386931a8e 0x1d6c024886f00b2) (w 0x171436c86bf0e6e 0x20dc48983690a1e 0x3c4485891f11fe 0x16600080e101d6)) (q (w 0x23ec15783790b79 0x16342b9409b906a 0x176c13b40f582e6 0x20d447d809b06b6) (w 0x7f440e85c88137 0x2ac46d4890f015a 0x244441a88fb061e 0x5ae00988b0826f))) (q (q (w 0x17143ad823f0136 0x259415681ef02a2 0x193c0cc86aa8137 0x6dc04d886d04c2) (w 0x1d1c0a880f5026e 0x7bc32e89df0eee 0x143c51a8965023e 0x2424488857d0efa)) (q (w 0x16415688fb106a 0x407080eb01e2 0x9bc139811c8137 0xb4c0f787770966) (w 0x476156875d12ca 0xbe40ea411f905e 0x36cc4338863103e 0x99c1378273055e)))) (q (q (q (w 0x1ddc39b84b3095e 0xb4c0f7811f0ed2 0x174c156875d0b8a 0x3c402c809b0092) (w 0x16600080e101d6 0x5445de841103a9 0x1e143e982f9055e 0x1ddc39b874703de)) (q (w 0x259442186cf0ed2 0x1df42e28a35055a 0x239c46f88e90ba6 0x238443c882b11b6) (w 0x384075805914d2 0x3ae44af40598002 0x1d942f282810ae6 0xa9c15486570ea2))) (q (q (w 0x3a204dc5c50eb6 0x24bc04d8155029a 0x194a04dc50f03de 0xa0c39880dd0012) (w 0x4643b285e5040e 0x197415382a90cae 0x3862e2875b0afa 0x162075c64300b1)) (q (w 0x16607589190c7a 0x220c156892303dd 0x16602c80eb122e 0x3ae7be863b1955) (w 0x2222078c12f1379 0x18ec48b411f9332 0x328c27f4137923e 0x53627b80d1093e))))))) (q (q (q (q (q (q (w 0x264404c804910dd 0x13dc0a6812d006e 0x300c0964037814a 0x1f5c24c80d107ce) (w 0x1fe401b88e90982 0x15f438880a70c76 0x3ac052811f026e 0x1fca01bc00100b2)) (q (w 0x96a0a6c4051f32 0xc3c5ce81739686 0x164c12f826f00fe 0xe9c19884b90836) (w 0x36404b849907ce 0x264424f837d0102 0x117451e8237088a 0x29c240814d025a))) (q (q (w 0x1d743b487210d9e 0x1a9c2be87110cba 0x29408f813706d2 0x251c01b805901d6) (w 0x3644c1407f806e 0x1fc48c40a38146 0x190c4744037806e 0xf34525810680ff)) (q (w 0x5cc5a1816081d7 0x5d612f8560829b 0x2d0c0a6821104b9 0xc3c31e88e3029b) (w 0xd4398808117e2 0x1642be865d01ba 0x5e601b81370c76 0x23cc469829910d5)))) (q (q (q (w 0x60639888ad1062 0x1cc44358c4911c5 0x4b437f886a8333 0x5e40c081988337) (w 0xdc08f81370c76 0x4024813682f3 0x26d20c0c63b128e 0x21ac0a280910776)) (q (w 0x241cb883111e6 0x5e408f81370c76 0x3743ae86cf0e62 0xdc0c0857d0cba) (w 0x5e64fa812c823f 0x606321804911d1 0x6661fd86550e11 0x409b81811231))) (q (q (w 0x47c3988abb023e 0x94295411f806e 0x4de20286c115f6 0xdd20c0c7310102) (w 0x1f544a38035029a 0x15f432e80dd0102 0x18ec0c0812d0116 0x1fa0c0c0130e62)) (q (w 0x4c459407f829a 0x247c03f830f008e 0x20448c80dd006a 0x6042be87310cba) (w 0x1fe08f803700b2 0x16408f81370905 0xdc03f87310102 0xdc03f87311576))))) (q (q (q (q (w 0x1fe3bf81ee806f 0x2d2208fc17503dd 0x12a40cc41378572 0xd6427688e5091a) (w 0x197406e80090e32 0x221a0a6c7310afa 0x235a0bac001060a 0x47c15680b100fe)) (q (w 0x1fe01b8175055a 0x5d64618c470495 0x57444a80f10c9d 0x3c60578175012a) (w 0x12943a084550155 0x3c46d687308157 0x2da43e986930572 0x221c43f887710ae))) (q (q (w 0x171432c887b1042 0xdc000875d0d9e 0x1b3c4cb805900fe 0x1fe03f80370eba) (w 0x21e456184c1089d 0x60644380d10092 0x223424f82bb13e5 0x1c404b849b0c8e)) (q (w 0x1204051898306a2 0x2943ae87770d9e 0x66400988728333 0x18540528181025a) (w 0x21ec02c807f006e 0x606000887f1042 0x2bec22980130655 0x33cc0864199880a)))) (q (q (q (w 0x1b3c3e988650c8e 0x664739410d8eba 0x1640c087310102 0xcea0c0c00100fe) (w 0x6666b683a506ee 0x1fdc262837105ed 0x8e413a81ee8343 0x262406881a10092)) (q (w 0x6620d0c0a5080a 0xc5406c8199812e 0x15f437d88b1085a 0x6be4738909106a) (w 0x13fc422837f12b5 0xd424f875f02a6 0x6bc1b589790936 0x2b405284810ace))) (q (q (w 0x20d447d857d0cba 0x1d7c4ad415391ce 0x10b41438c3501b2 0x19743ae87211162) (w 0x20d447d857d0e22 0xf9c00988e71212 0x54c28c8a3f1482 0x68409680a50902)) (q (w 0x54e30a82ad014e 0x126c1a880a302d5 0x24243fb81530982 0x4b40528481106a) (w 0x185415680a70342 0x260c21688de8147 0x54e2e2873706a6 0x464292811d11b5)))))) (q (q (q (q (q (w 0x1ac4105883b032a 0x54c04b80030ca6 0x1cdc4b2815106a6 0xab40f7826f0b8a) (w 0xab40f7823f1272 0x4640b988da823b 0x20ec4878195061e 0xc32986b10416)) (q (w 0xd4c0a98081012e 0x1cdc4b28151047e 0x7bc137825f0b8a 0x7bc49c811d055a) (w 0x2b42408013055a 0x29c0d080a3025a 0x1882001c2ad0c2a 0x2412056c5250a46))) (q (q (w 0x1cdc1a984811306 0x64c093411d8b8a 0x21c409e82110c9e 0x20404b825b04b2) (w 0x6941878643023a 0x1cdc4b2815106a6 0x7bc137825f0b8a 0xab43ae8777015a)) (q (w 0x47400987c0823b 0x7bc05182750006 0x405381a1025a 0xab403f80590c2a) (w 0x9c2001c0370302 0x31ec10f8151032a 0x27b436787210516 0x136c205867f1252)))) (q (q (q (w 0x20d447d82ad01b6 0x28c0408aea8147 0x5ac202823f072e 0x1c6c24f86228147) (w 0x29ac2e685190ba2 0x27b4512828b03ee 0xe5c57540a7880a 0x47401188b0823b)) (q (w 0x36c04084dd019a 0x28c47380a70cfe 0x26ea011c405055a 0x1cc051c195015a) (w 0x25740a8877704de 0x1d740f787310d8a 0xab411f802312ca 0x24c10f80a28047))) (q (q (w 0x1b144ae81510eee 0x25943ae81ef0e62 0xab40018023025a 0x164000823f0302) (w 0x225a001c07f006e 0x8e2c1852700ee 0x208430a84e1017e 0x3694439808110ae)) (q (w 0x2bf428c83c902ce 0x101455e86c101a2 0x1fc24080370002 0x2940018b6900b2) (w 0x1dc4618c4680ff 0x7bc2c186590572 0x4b404c80a38b8a 0x21ec02c803700fe))))) (q (q (q (q (w 0x443f88871042 0x1cc40018b6910ae 0x23b400188571b5a 0x372000c0370006) (w 0x25c199400393ce 0x1e2c18a83f31796 0x1c6438886fb0cba 0x293c00040378afa)) (q (w 0x18fc000c00101de 0x1fe31c800080b3 0x29e353810f0449 0x7d401a8c791919) (w 0x2046fb83e503ae 0x274a066c143009e 0x2462066c0cd0a3a 0x220c45680b10646))) (q (q (w 0x10c0a340b191a6 0x16431c80b081a3 0x2c602c88e30002 0x3be4bf8a1909d5) (w 0x1fca08ec0591105 0x51e6bb80038006 0x23cc418849f0996 0x127c21385ca82a7)) (q (w 0x35dc7b480c282cf 0x159c0b380cf02d7 0xf9418741678aba 0x40b38035008e) (w 0x5ce02583e482cf 0x184c49485d108cd 0x15240408253085e 0x109c23c832518e2)))) (q (q (q (w 0x3320c0c567093e 0xcbc0c040cd82e6 0x1f440b58bfd01f2 0xdc4066830f008e) (w 0x42b388f31232 0x2c403f805902ce 0x125c01a8a58819b 0x75c05c842709a6)) (q (w 0xfc6fb80810fe6 0x23cc5248b23055a 0x50c2ae852f1062 0x14740a1884101ee) (w 0x109c0a3403f8002 0x3de4798831093e 0x20c46bb8f690005 0x20c136400391e6))) (q (q (w 0x3dc067800281f3 0xc3c02380010aba 0x16403f80cd007e 0x7ca001c0b1023a) (w 0x76c0ec842f1252 0x1f4415686a301f2 0x20c44798f031232 0xc3c023852f047e)) (q (w 0x334001851d13a6 0xe02c811d00fe 0xe001805909a9 0xa1c04b8803033d) (w 0x20c447989190322 0x16400188ac807f 0x2e8c1b881a88007 0x2462066c5171742)))))))) (q (q (q (q (w 0x1fc00281431412 0x8fc00080cd0c7e 0xe058811d0006 0xea2002c4f9111d) (w 0x2d1441e40cd92b6 0x33e27f890d08aa 0xc440aa82291e85 0x22f425780f50b76)) (q (w 0x143c41e80e912ca 0x1d74367890d1232 0x4a406785c50eb6 0x2bac5918a2307ce) (w 0x146c10d85270102 0x78c43886a8819f 0x22f407a811f02a2 0x246428782ad12ca))) (q (q (w 0x1d743678831121a 0x33c0218a2300be 0x1d1c28d81b700fe 0x1644418905146a) (w 0x255a02fc0b10006 0x76447987d1010e 0x311408784f303b6 0x17c18780470636)) (q (w 0x1d741b486cf0d4e 0x33202fc0591106 0x37404b880311e6 0x15f432e821b0a4e) (w 0x2fc1dc801a819f 0x31cc4798165019a 0x6e2be8711062a 0xab414380ad0199)))) (q (q (q (w 0x33c02186550036 0x1ddc390831518e6 0x24142be87110eba 0x4b42e2873706a6) (w 0x120402c888300be 0x22b200dc0030162 0x6e00d805f80b2 0x36ec2028a6701dd)) (q (w 0x2c4202863f122a 0x3f4a05fc0010036 0x30e428c8a6b17f6 0x12643608afd09c2) (w 0xd420286390c3e 0x33c052811e819f 0x220c48c80bf055a 0x6c31f80030c72))) (q (q (w 0x126a05fc0010162 0x29401f835102a6 0x1d7439080dd0f12 0x33e2be86fb0cba) (w 0xd4c4828fbf1305 0x2fc09685c50e6e 0x6c31f80030902 0x248205fc0010162)) (q (w 0x20448089bf061a 0x12743608afd06a2 0x2e408b40ef880a 0xdcc20280ef0c7e) (w 0x4b431f80ce8173 0xc3c02383730172 0x6c0018001017e 0x38162)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,554659404142573524040682831903),(2,63140865388218089759947553059124158536),(3,30225064149929771279728646),(5,517972787932028935),(6,23576673127328011427905551),(9,1794255),(10,7674746342559309742220),(12,1058472920454709362),(17,122514779394514645811241173380281888104470),(20,1288112508703596558),(21,66193153172863779785138198),(23,11878760480),(24,614085966046476257412526637086),(25,8892389092256384262289),(27,2454456319384417372527687511588895),(28,131955825270898),(30,13873086517063852032088),(31,58491143575996957146911817702490497051),(34,74962256289203565623631904),(36,126456119107681),(39,8523233532201562980467),(41,1010265462141227400649450840096),(42,68723436617760),(43,104580717400684026562592794),(44,16174759967),(45,871585958248666644077842006032),(46,16174252062),(47,113262180548639),(48,2454424131129564483342029243564063),(49,972895731307823218),(50,70730425570698803507068954),(51,1117024664420090039),(52,986406528108871734),(53,435608955238972847604334823373357428449302),(54,20605366676720917908702815054700265506),(55,9298276019114752237646),(62,255044967754003262176997089294),(63,16980066335),(71,4464630028179209642009),(77,492749472769627472280798683270448347889696),(80,37782621648639761320222746),(81,1393961290517341956292065324026956777494110230),(83,130869909538296972857040910),(85,64984374927203939310100506),(86,208915598712892),(88,8265123243002826063903),(89,1035858154019414039),(96,36574286124867380446691360),(97,623994321104870119437204930574),(98,1974305),(99,139100771704989),(100,11806758473766678151200),(101,1135039063265132731),(102,555359932556746787041540696226421193048095),(104,10551893424771143294983),(105,16174727225),(106,103366643867762),(107,792727002435403815),(109,1288047087694594070),(110,1288047087694594062),(111,1288047087694561294),(112,168799994745446973664659886270752835764255),(114,67707889498576271679389727),(115,7342497225312352008643822783447046),(116,517972787999858726),(117,7933054828629254611086),(118,1116995523670302840),(120,1900385024037485898950414461840225947151402556483904462875),(121,11437499269896189689875),(125,1277985),(126,119309226369078),(127,34348054017427171135392283601096511687701870288950),(128,74961887160650264221007992),(129,1179681),(130,1139539913844678770),(131,14228750536),(133,391843406298734606),(134,20771641853303566356222539050877313030),(135,166029410197518),(140,14905419600110310195234),(141,48384350765078),(142,12482723871),(144,1058472921126330575),(145,36573843362474465589395478),(146,1040449725315604655),(147,12081004712),(150,1753174),(155,68722698330144),(156,247604632505777842019316785175),(157,10847144912192706764806),(159,9150643509288452178040),(162,9150666024529219026975),(164,106393220434204796455190560),(166,20771499893780801447213710688114696218),(167,1360118426701742121),(172,6714970653592272502815),(173,102816619053134),(174,1751930493898842135),(175,1058472921126355058),(176,833264898855452814),(177,309521584107510472900524859424),(180,1841990941372784663),(183,2028387053007461865898507810070534),(186,28317943573556630297682133257446462495304586543122),(187,1342104577880981547),(188,86447494243361514599710752),(189,1342130966965354539),(190,131953946189999),(193,1277980),(195,1040449725315268631),(197,1058448727105191982),(204,3724368744993824620565539639631365104235331598),(205,86447051503471744539418650),(209,8523219964218478682138),(211,842273745968218226),(212,1058470170803470504),(213,9150517408498885935224),(214,1135039063264977071),(217,127001244287006),(218,1008859096780374042),(224,132503030833198),(225,1360113478899417102),(226,282276625233717865230715060255),(227,1360112928808026126),(232,96768432914478),(239,9150593966938469662752),(243,1139531114798833832),(247,4026990624),(248,481935743771099215),(255,2028481148541439834960613202976797),(256,247611886318976968973818789919),(260,11289668611578937106450),(262,11289920815357093109778),(265,102816485367922),(266,102816619585650),(267,450639494108667310295430193177),(268,842273197286178931),(269,436892599731879950),(273,14351976735605900140550),(274,1072086298937728802744458010638),(275,1008923978100318286),(277,563016481593196636),(281,851283145722814619),(282,62476170258210127769589112657001414690),(283,12987052816778924843040),(284,786456),(288,4126125166683064173639764228620411048397471778),(292,1396146674501828646),(294,1396146674501730326),(295,1396146124410372118),(299,139103053766856),(309,100954161428939081547038734),(323,12987070831176561827872),(326,1414163272302936090),(328,247604632505755320172889235479),(330,1121499123901980838),(344,8276094665860160089348510792810521),(350,1008885487341592592),(352,1139535512979595432),(354,100063678767134),(356,517963990765641781),(359,8855495628299160141870),(360,19109721485375612037220243545558081558),(363,123707272192023),(364,463901001343385614),(365,30224916589484681816432654),(366,179772432990214),(367,1117019163707261025),(370,131945086574615),(371,15053106169082507141192),(372,9298276030116714438770),(373,175925887434784),(374,175925887369248),(375,175925618933792),(376,8634058124470709272606),(377,238048294338592),(378,981902929555538035),(380,113652235457531251960594505),(381,8892389116448727556303),(383,1805998431794724936),(384,2039841),(387,132502560841774),(388,1843233),(389,9150666051479267770566),(391,1425454),(395,1085494518957351078),(397,355810211233259546),(398,12027664488512367419398),(400,33),(406,968387732626915470),(417,15089887040847741313058),(418,38385657121833837486081225206396092447),(419,409845160357314579),(420,74962256293718162583183475),(421,842268248410013742),(423,1135030263950303325),(426,132506923425937),(427,1121523314097201198),(429,479138343840596640478122039811007288967193),(431,4665493985154719288114523450630166),(432,562982392705581081),(433,8302025743848803926161),(434,8670960626971792859293),(436,432),(451,113813212414094),(453,708172733762614003680923615263),(454,6490952957882115503517121709867038),(455,2332724721747608004249684594130975),(456,569520125517628268653828104214),(457,1080990366620311591),(461,11806974655894640771104),(464,2332729674414680884921992781348896),(469,195611453197918226425913270294),(481,1058472920455176334),(488,8523382168583801094294),(489,136903762043084),(495,1085491219280551951),(496,1080987069898670224),(497,132506923163803),(500,247615514129579597174357114886),(501,284756435391235138336973930502),(503,9150593988386933588118),(506,11437526324480443850790),(508,12470404365078758055954),(510,1040445321497026649),(511,1040432129304018990),(512,118211795902578),(513,4612231007314721300512),(514,120410953375858),(515,156546838469059099109592730127791477219354),(523,470998320466051795553780915749505871372314),(526,175933739204640),(528,390664928867130294257962794742765569982496),(529,41210733333608800110643659473311490070),(532,71946777681972486200700469567958466566),(533,1085496717980688557),(535,10551893420373096783894),(536,26296202859673312393682958),(541,93547158688892175056152168894401340796468004322033696),(542,1540279456911376406),(543,1540278906820018198),(545,287),(546,206724829847640),(560,164379270201350),(568,9298167922282227040317),(570,8302016736099458162803),(571,1035941726299537454),(573,1121519466343170129),(577,14362787863),(578,109412029908202684592807978),(579,1558296054712647754),(583,1040449725315334286),(600,1117024664419754081),(603,130872971697813208642543630),(606,1585320401323032608),(620,2066251526631850164238),(623,20106885878558996460207921833785753627),(625,563013731606028348),(626,2312328408058450683973249662074895),(627,12987052816778924777545),(628,29319845686869884500394006),(629,824257699667894444),(630,12765628834750780792858),(634,15975272211790069760031),(639,53332488683552),(641,563016481593032760),(648,194620672491619),(649,37783396502000237560561704),(650,1121523315238363340),(651,129208120270962),(652,15705358563),(653,15436898419),(654,15705333875),(659,17594266599438),(664,1080990919330308294),(665,16107618361),(674,1058472920589369458),(682,1621361843598065704),(701,972895731307430002),(702,428),(704,9298240006267967348906),(705,30790016974870),(715,1035928531555762223),(717,1837526379173314600),(720,1135039063399415980),(722,9298276037810811986008),(725,343),(726,1085481322938507406),(727,69823399137573463825432678),(729,11142297321521979711530),(731,1666451723256750181),(737,134705409581170),(738,420),(739,124808731189362),(743,4612203964823819771929),(747,32989040082969),(753,136355616096376),(755,1121520566459342962),(756,1080992561147732067),(757,36574286205931623916429337),(761,9298276030114096889970),(763,1062978720179241074),(764,9298276029017134923869),(771,9298176929482153582706),(774,104576326557677776622018591),(775,1121524412870746278),(779,4612231017210795745367),(782,1116958681976791063),(795,424),(803,213857293451270),(804,13651153631026661179442),(806,218255339962374),(809,222653386473478),(810,224852409729030),(811,15089887040847405711394),(812,3449143),(813,3481903),(814,3514655),(816,138554237534383),(826,8523377664983972364403),(827,3318043),(834,1117015865104793657),(835,3547423),(836,14499591230488700059682),(838,14794739135668052885538),(840,3187043),(841,1441218405239021600),(842,3186983),(845,3186987),(848,3350827),(851,3547439),(855,3186995),(858,3350835),(859,3383607),(861,264949393471234821048244518918),(863,3547447),(870,9298240006267967332527),(876,3547457),(878,15089999657227509891106),(882,1824012830304206920),(884,3318099),(887,32040223946949319195189320),(890,1121523315976298665),(891,563003285842837578),(893,3514703),(895,10551929453568162258970),(899,842273747646120104),(902,1441220603993653277),(904,3514711),(906,309514329630111443708645998618),(907,981884780364947479),(908,3514715),(920,17594266632214),(921,1135011021960126620),(922,2029358041783033077782),(923,3449191),(924,3481959),(925,6899906535768945041562),(926,2957639),(928,563003285842886688),(931,3416427),(932,3481963),(939,3383667),(941,3449203),(942,413),(943,123623216985037856403873806),(944,487304289940056460222226387314046782455842),(945,104576031436796394391986205),(953,1747451636638908488),(961,4612208486565724749856),(962,563016481593065532),(967,8523238036351483216022),(973,14942272545964605792262),(975,1139539912234213546),(982,856730678146176996341057290266),(988,15385665541237277081626),(991,14020966716625668972576),(1001,1441220608355901472),(1010,20106885878558996460207921833785753618),(1022,1040432681274720431),(1031,1134975279509528599),(1035,2140029502325308669958),(1038,31133529438104465258635282),(1053,68723436568618),(1054,517972787932479526),(1057,63779392733266),(1058,53332488618016),(1059,747805852612901954708832616486),(1060,247616118444883924500303011846),(1064,25841274978329),(1065,14942425704640249831496),(1070,409871001766641678),(1074,14942074387581001416719),(1090,53330005327897),(1093,26391433527334),(1098,4206118886174890352646),(1101,32342344752912628957028366),(1102,9298276037806315470904),(1107,8080516178031825715357),(1116,8892371076209278574706),(1118,1441220604195176480),(1126,103916399558813),(1130,66524144861216),(1138,409868250168680467),(1144,129207784661199),(1146,842273747042107549),(1147,517964540790104090),(1148,132503232192687),(1150,72844680538322124993282214),(1155,4612167953620597448730),(1166,1080990368231252039),(1169,16107118649),(1172,3383583),(1175,3758489632),(1177,10552501410720838311962),(1179,10551947470165694996502),(1180,113257818472505),(1181,1058459725644046478),(1182,1116992767172804638),(1183,3449209),(1189,463901001410535438),(1199,58830449360938),(1204,4612095878432226017311),(1205,517946946456313882),(1207,24181431311140196295327761),(1209,136354475982937),(1210,1058466873409683663),(1212,1058466322848104590),(1214,1139513522344288370),(1216,1360113478899384334),(1217,2312449737668424247267662166745110),(1218,1035945575932575886),(1219,1058448728514674830),(1222,846779546565165170),(1226,136351656050720),(1232,9187460451637516640371),(1234,1080956830509482038),(1235,247724370401951767),(1241,15033565217),(1246,1396182408629731366),(1248,63779392602162),(1257,1044962122311065775),(1261,4612172457768638611488),(1263,3514721),(1269,127008090284239),(1270,3416379),(1275,3689560502618242146321),(1282,1445722004530806822),(1285,990463861641951598581708652594),(1286,30789479956497),(1289,130869909533786226404089873),(1290,17531416866987304116436998),(1291,37783211944482009621430304),(1296,9150593984536427307062),(1297,129207784661167),(1298,3416445),(1303,109411771653782901061181479),(1304,130872972157180921396854798),(1305,195611150781955346336275677201),(1306,416),(1307,12617998514),(1308,31738066224962816346284066),(1309,8670811988390866919538),(1310,544988887064903712),(1311,1017933926604423282),(1314,3416411),(1315,1012672735531866478068896120864),(1318,47834259308566),(1322,563003285842821152),(1325,7896143326083057901743),(1327,517973337956999210),(1330,1053905541636317214),(1332,8634112177563386011744),(1334,409870999954382877),(1336,103366957998188231465033759),(1338,113812004274351),(1339,108816532386240517144068136),(1340,2535600813684069037527286237528098),(1341,321),(1342,1135030266030686301),(1351,102816753819802),(1361,1135043453391888414),(1364,124259109585010),(1365,76170591763467142023053466),(1366,16643465271),(1367,4611951757196500664346),(1371,13208332681418425950255),(1375,15772434587),(1376,15772434575),(1378,842273197621723251),(1381,2072606),(1384,1040455772025569454),(1387,103915594293390),(1388,96218677321870),(1393,9298086821201158496334),(1400,13960339611),(1408,16107962401),(1416,12986944727088460570656),(1418,842273747041992818),(1419,119311374598343),(1421,8486340044054076768371),(1423,6715263390866586460175),(1428,9298212975317508284491),(1429,124807925784691),(1430,57128644878783260614418486),(1441,824254950284402785),(1444,4026925088),(1446,136351656124446),(1447,12987052816778052313120),(1450,1117024664017354841),(1451,1040449725517127830),(1457,1099002566443196530),(1463,481917599077490714),(1469,16980033590),(1474,9150638968851158327395),(1486,136355549462585),(1487,1747464832456163372),(1488,1121523315976364201),(1489,1121520564311597170),(1490,927789357228875799),(1492,8338770595064497520754),(1501,1135039055613829235),(1504,120410617757883),(1505,12765664863547799822362),(1507,13318999609771288756258),(1513,9298140911124588765262),(1517,927841582420713487),(1520,15033663521),(1521,842274297670320242),(1523,1121511768487010418),(1524,9298240006267967471818),(1525,8671010163818981802098),(1529,108816532174561988472799270),(1531,1666430276203339874),(1536,1835041),(1537,12618117929806504124441),(1539,1378133375638200343),(1540,37480722140563735033741346),(1542,131955220144143),(1547,1121523315976626377),(1553,108203104088588605979025455),(1556,15100985398),(1557,12987070831177367224352),(1565,129207382007995),(1567,127008761258150),(1568,2312442300355490579888528234397719),(1569,1135043461982617789),(1570,355810211233259542),(1571,2312442301262406305528384630046738),(1572,123698749366295),(1574,103366643802269),(1575,129205234262173),(1582,74962256293718162583183510),(1584,120960977158219),(1585,916151800548483178192161366066),(1586,8486484176836486152307),(1588,103371644007166285533864018),(1593,12618090908207934595091),(1601,1135039063399309484),(1603,986406527706718322),(1607,1044962122311327951),(1610,8154429267762761384050),(1616,13651153627726985224245),(1619,14020088512500852293692),(1621,1080983769818849307),(1623,13208413748962376736809),(1624,10551929453568162258958),(1630,129206576603278),(1634,13651153631026661310514),(1637,1630397080533745738),(1638,1117010367546597430),(1639,16644489273),(1640,12214796342),(1641,1058448728716075162),(1648,16643465246),(1649,1085494515534741673),(1653,14315123789751940145186),(1657,14905419600110645796898),(1658,102816485294234),(1661,1139531114798727325),(1663,132503365746742),(1667,1058449279075868826),(1669,3652689537967054798854),(1672,132505044115611),(1675,2072609),(1680,1040428282691272873),(1681,1843230),(1684,1040455773166624934),(1686,1139531115805499549),(1688,8523413693780991590574),(1689,1666447868322136114),(1691,113811266068653),(1692,16711942240),(1695,11031603344631304355874),(1698,12322780866295170981919),(1707,118211393167510),(1710,8486511180284925698087),(1712,916151799441142539984130727986),(1720,12617969311018801094687),(1725,1085496717980573866),(1728,3506223),(1729,96768768688283),(1730,846779546095444138),(1732,131956429471833),(1737,101716571013289),(1742,1080977166776803345),(1748,481918149437284378),(1749,1135030266030170142),(1753,8634112154473641828406),(1757,1080987069696835665),(1760,86441553675605619815735313),(1766,3825655838),(1767,12214280222),(1768,136345415245854),(1769,1080987062045900832),(1773,1135026959375114270),(1778,16174022686),(1779,213862125977699),(1780,1630361895557537869),(1783,1612345298024603689),(1787,11812593830),(1789,129208119345182),(1792,1837534625711849512),(1795,13208386729564038815782),(1799,1819512527466627115),(1802,11812593819),(1806,1116991675178483832),(1808,9298122849998177460310),(1814,131951059394575),(1816,1966113),(1822,9150404784419448447030),(1829,1085495068377850032),(1832,8375664084311025746090),(1835,1139513522210095258),(1838,1843224),(1845,8265123242997524987979),(1846,1035883993079472151),(1853,1035926881885814886),(1855,11437373169657520111647),(1857,549957784193497929607120731413282958934050),(1873,129208053096635),(1886,123323642009937538569273382),(1887,59485386955573298366970991795922845730),(1893,9298276025712023183453),(1920,1080983767805583387),(1921,1080992565912002603),(1933,8043744286519219970071),(1935,86447494243346117275418638),(1948,1117005969499996217),(1961,131953476337832),(1963,1117005963795832910),(1968,1135043453861503065),(1970,9298086840441269624910),(1972,1135039057962475613),(1978,284753715345052498618726211606),(1982,9298140900131283918875),(1992,129207784521915)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2536538 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a00dcc87061d 0x34e400040038006 0x8c39840038006 0x22cc2e787c08047) (w 0x2e6479820080bf 0x2fe001805910d5 0x98c130819502dd 0xab445e883b12d6)) (q (w 0x20c447989190172 0x1974068875d0d9e 0x2fc08e82030afa 0x21ca05cc05900fe) (w 0x1fc05f80b900be 0x24641b087d080bf 0x18fc441863900ff 0x17c00180b100d2))) (q (q (w 0xfc441405f8002 0x1d7439080990e62 0x1644358639115a 0x4001805f025a) (w 0x351412b8c60807f 0x16ba02fc30d064a 0x2c629789eb08e6 0x17042de841307f1)) (q (w 0x88427280dc8173 0x36a4398865d00e6 0x13fa05fc57d16de 0x1d7c06640cf8822) (w 0x24416e831c819b 0x1aea077c099012a 0x93c020820503f6 0x3d62e286590a4e)))) (q (q (q (w 0x93c126821f1129 0x383a07bc1330082 0xb644a581950ca6 0x3e6048809501b2) (w 0x1afc06d80f701bd 0x312439840f78d0e 0x4762e98162822f 0x23a058c9a10161)) (q (w 0x29447b408f88c6 0x4f609e830e823f 0xc3a0a3c18d061d 0x7ac1874151839a) (w 0x5960c4830e82a7 0xc3a0a1c143061d 0x14418741678392 0x12e025830e80a3))) (q (q (w 0xc3a0b5c1e9061d 0x5fc187416f83ca 0x5fe53a830e82e7 0xc3a0c0ca5b061d) (w 0x2b64187418995ae 0x6460db8b1a831b 0x2b420c9cac5061d 0x6dc698419f836e)) (q (w 0x696690830e8343 0xc3a0d7cd85061d 0x364c18741b79b06 0x72e4c3830e8393) (w 0xc3a0e6cdf7061d 0x274c18741cf9a22 0x756728830e83a7 0xc3a0d6c1ad061d))))) (q (q (q (q (w 0x198418741e187c6 0x796626830e83c7 0xc3a0f4c6f5061d 0x385418741eb9a0e) (w 0x7ce669830e83db 0xc3a0bec17d061d 0x8cc18741f599c6 0x7f6275830e83f3)) (q (w 0xc3a100c7fd061d 0x23e4187420391fa 0x82e51d830e840f 0xc3a107c6cd061d) (w 0x404187413f827e 0x3b6076830e8203 0xc3a108c97d061d 0x22e418741ab8356))) (q (q (w 0x31e063830e843f 0xc3a114cb43061d 0x288c187422d9a6e 0x8c6238830e845f) (w 0xc3a119c38d061d 0x13c187416182c2 0x496092830e809f 0x1ed211ecbc30259)) (q (w 0x440a42438bd6 0x7ba125c63b048b 0x92c40d82ad0642 0x411f8801169a) (w 0x94e1528b4884a3 0x94202ac0551035 0x147c2de42558c72 0x95403f42578a4a)))) (q (q (q (w 0x25a4469407f9106 0x1904580807e84ab 0x1bbc37b407f84a2 0x94431f807e84d3) (w 0x94604c898280ff 0x1caa136c45d0741 0xc34526427185e6 0x9de2f4890484e7)) (q (w 0x282a13ec0011545 0xa0635d868d040a 0xa0e19383870a29 0x25ba142c6390489) (w 0x206c45987b11652 0xa2e5e385548513 0xa3e0b881d90b65 0xbac49782b50ec1))) (q (q (w 0x171439b875d0d9e 0xa5e1318ebe8527 0x93415a81db1881 0x1b3c175892f0492) (w 0xa661b486bf0eba 0x21aa153c6dd0b35 0x12440542a980fe 0x1fc3ff88190557)) (q (w 0x18e40d642af8002 0x32ac05541ad848a 0x4c47188d31232 0x4c4694285850a) (w 0x26141a8860d059b 0x4b4441857d0e32 0xa1640a8051050a 0x276a0fec22d03f9)))))) (q (q (q (q (q (w 0x129438a8aaf0ada 0x243446989191956 0x75c44188e3102a 0x4c5d1863903fa) (w 0x91414281ad0a32 0x27c1ff41ad8552 0x1440d682a9024a 0x6b612286411802)) (q (w 0x44008ce100a9 0x1643ff40558c7a 0x12402cc07f035a 0x46f280011032) (w 0x7f60d6863f035a 0x13a116c643055d 0x7f40d682fb013e 0x190c6d5404f80b2))) (q (q (w 0x338440d82ad0f06 0x4400827d009e 0x602027c1ad0c76 0x34a461f81cd0b62) (w 0x6b4027851d03a6 0x18fc02c81fd0286 0x30ac6f2404f835a 0x18ec40d88091ba2)) (q (w 0x206c45e86d713be 0x4b410f825f1002 0x431d8013024a 0x7f402c81ad009e) (w 0xaaa027c1ad0c7e 0x13a02cc8190c86 0x8b4122404f8642 0x6060098808824b)))) (q (q (q (w 0xff4125881b0e82 0x409288191016 0x4940008d22824b 0x440a86431802) (w 0xc2c1e783b2824b 0x73631c8124835b 0x7f6154863f0249 0x3df439880810321)) (q (w 0x146c47881fd04aa 0x220c0e68815009e 0xf4c2bd80ea8323 0x1ec4040893b02f2) (w 0x23646e08937006a 0x15f412a865d1e3e 0x4c0278125102a 0x3ae0e688830322))) (q (q (w 0x1454058801f0f3d 0x22c7ba401f8026 0x20544698d890fa2 0x4c00f812d1106) (w 0x236200fc0eb024a 0x238c41b88ff068a 0x7c075804f04aa 0x7e40a88830026)) (q (w 0x2e845d1836f0351 0x7f4075801f0a2e 0x30040928641024a 0xa3200fc1250c82) (w 0x32ac04d814f01c2 0x2414781890d04ee 0x1d1c353883111e6 0x17d451a836913da))))) (q (q (q (q (w 0x220c027801f024a 0x954441408b8026 0x4c40a804f0116 0x3df405f890c8117) (w 0x20c44418255039a 0x7c027807f0026 0xb42045c8150116 0x234a04dc40701b2)) (q (w 0x238c00988f3068a 0x32aa058c8311106 0x220c48680bf0026 0x13c03f88310162) (w 0x190440a801f0116 0x4943208c01024a 0x205200fc1250c7e 0x2182001c01f0006))) (q (q (w 0x7c03f87ff007e 0x190402a80038006 0x9143208c010006 0x7e4298cf28007) (w 0x33840f782ad00b9 0x600088010006 0x18fc00080c50005 0xa1c15840018006)) (q (w 0xfe13f80008007 0x2027c4770001 0x3a8c000405582fa 0xdec1598c0880bb) (w 0x297c34982b712be 0x1fcc4868277195e 0x21ac4188905122e 0x18dc39c875d0d9e)))) (q (q (q (w 0x40138d2c80ff 0x17430a807f004f 0x9c5f0405d82da 0x2e74064402780ba) (w 0x1b3c0138cfb17c2 0x9e32280010eba 0x202ec1930001 0x84c000407f82ca)) (q (w 0x2c615f80008117 0x205fc1850001 0x2f400040e1831e 0x2ee05d8000817b) (w 0x205bc0b70001 0xa7c00040eb8536 0x53e1508000824b 0x20b2c29d0001))) (q (q (w 0xa8c0004179858e 0x5ee01f817a82fb 0x8220c2c03f0419 0xfc0bb418f807e) (w 0x2d601f80b482ef 0x20c8c2150001 0x5fc00041938586 0x6a651b800082ff)) (q (w 0x20e6cc3b0001 0x2cb400041fd989e 0x8365e080008413 0x2109c03f102d) (w 0xfc60341af835e 0x72e0e58000842b 0x210fc34b0001 0x1c1c000422d951e))))))) (q (q (q (q (q (q (w 0x92e39d8000848b 0x212acb630001 0x2f8c000427d931a 0xa1601f884684ff) (w 0x2146cbe70001 0x395c000429b8f1e 0xa7e5d48000853b 0x2150c6070001)) (q (w 0xcc00041d583aa 0x7960f280008067 0x206ac0d50001 0x3e4400040c98192) (w 0xaa658a80008547 0x20f5c1eb0001 0x229c00041f383e6 0xab646680008557))) (q (q (w 0x2157c39b0001 0x56c00042b391ea 0xade160800082b7 0x20fcc1f90001) (w 0x80c0004295852a 0x69e0d380008407 0x210cc2190001 0x10ac00042bf869e)) (q (w 0x82e10580008583 0x2852082c1050001 0x83c00042c3807e 0xb1e3078000841f) (w 0x209fc13f0001 0x33d400041018202 0x3b6076800085a7 0x2108c2110001)))) (q (q (q (w 0x31c00041ab8356 0xb561b28000818f 0x2167c2cf0001 0xfc214418b8316) (w 0x8c6118800085bb 0x20e2c03f0389 0x32c00042e38716 0xe601c80008197)) (q (w 0x2073c03f01cd 0xfc051400183ce 0x8e01f80228147 0x3e20bac03f02e9) (w 0xfc07840f9807e 0x79e01f8c4681e3 0xa6207bc03f01ed 0x634093403f807e))) (q (q (w 0x1d46d985c0831b 0x63214cc09100e6 0x1fca10fc2d3043e 0x23cc47189190142) (w 0x17405280bb1062 0x9e71880270c72 0x2e7437f80990145 0x23cc48289171232)) (q (w 0xda4343886b1062 0x238c01584228147 0x120443588150132 0x9c01c8639025a) (w 0xd406b402b8026 0xbce013803881af 0x93a17bc6ff1029 0x1a1c04c8cb101ae))))) (q (q (q (q (w 0xa9420e40d78d7e 0x205406b886a849f 0x4940be81f7049e 0x21bc05087dc81af) (w 0x2ec17b881f10c6 0x1b3c09680d7014a 0x2861b486870eba 0x237c41582511145)) (q (w 0x120405088611016 0x4c01582f3025a 0x154600802700fe 0xd406e8814804f) (w 0xa52015c3690d0e 0x22c2050c27b027a 0x117440c890914e2 0x35e0968c691442))) (q (q (w 0x36cc4378e3d0b75 0x93e5c28908827b 0x86603f80bd0431 0x5f4152802f03f1) (w 0x35c3e3402f81d6 0x127c01885ab1806 0x4b4106849b07ce 0xa94027801b0042)) (q (w 0x6dc0d781d10202 0x864017808b040e 0xbe600802700fe 0xbe017863f004d) (w 0x51c154851b045d 0x33144744031817a 0x54411481f714d2 0x18ec03f810102fa)))) (q (q (q (w 0xc431f85c50eb6 0x64414f85f281af 0x592075c63f0c76 0x7040a9824504a6) (w 0x146407580d703ae 0xbc0138c010062 0x1a4c4354027817a 0x11946f48a78805f)) (q (w 0x246452a81fb0c02 0x2e7463185a504ee 0x2414469886b1776 0x1d243ae87691062) (w 0xbc2e2875b0c6e 0xc61b486d9121a 0x245a06bc1f702c9 0x8240ff40318062))) (q (q (w 0x207c431885f0fba 0xa940bc8693127a 0x4b2075c3690db2 0x21ac5ce803909ea) (w 0x2f820a9c369102a 0x191402e8153018e 0x21ac01c8932818f 0x121442d4153902a)) (q (w 0x22b20b2c86710be 0x243448288d3090a 0x1d240b6814703a3 0x7e602780270c6e) (w 0x4b40ffc08118c9 0xda434384170e62 0x1ffa104c57d0e32 0x75c104821991aa)))))) (q (q (q (q (q (w 0x29448b80eb035e 0x13c28d8abf03f2 0x2afc0188027018e 0xc606380270a36) (w 0xc41b4868702a5 0xc619080c7014a 0x31c43080a50369 0x66a018cc010062)) (q (w 0x172063c3690d0e 0x18e401840eb957e 0x243406880e68063 0x2ac0578277115a) (w 0xda4343851b041e 0x320a9c6370e92 0x2bc243843f0732 0x105c1f880991962))) (q (q (w 0x7440888153025a 0x234c52a84a51b3a 0x1c4438c87491232 0x15f431b886b0d0e) (w 0x146c40a820f06d2 0xc40278039001b 0x110c17140af804e 0x21ac0578153825a)) (q (w 0x29401a818a815f 0x22820cdc0db01be 0xfa40f841af86be 0x24340688b11094a) (w 0x20c447988ad1232 0x2641c8845b035e 0x1a1c3908039025a 0x2bc43583690eba)))) (q (q (q (w 0xc4027800d102a 0x364718c01004e 0xaba018c51b01d5 0xda413380af8db2) (w 0x6be437891f01d7 0x7ca075c0eb11ad 0x2040a485c703c2 0x1b5c49489df0336)) (q (w 0x129413382af0d9e 0x2aa0a4c63b03c6 0x52409f819b814a 0x6bc018815301d6) (w 0x17ec06440318c76 0xda43a081630db2 0xc4431886d10be 0x18ec0a38567035e))) (q (q (w 0x2d3453d82328063 0xc40d787ff1032 0xc6013800d0c76 0xc434280af06d1) (w 0x26ca018c00d0c7e 0x340a38031060e 0x2be31d800c8063 0x143c0298caf0db9)) (q (w 0x233c46888d90d26 0x228446b88291196 0x1c841b486d910be 0x3ae31b87390eba) (w 0x1b64133807f0191 0xfdc073413f86d2 0x244412781f101a2 0x1a1c09f8ecb1162))))) (q (q (q (q (w 0x3ac31b874906d2 0x65c35081768293 0x38f40b2805309c6 0x21a4436885b10de) (w 0x1c84075814910c6 0x3ae31b87490eba 0x29940298caf148d 0x204440c881b100a)) (q (w 0x3ac3ff87fb101a 0x18dc39c875d0e42 0xc40278027015e 0x4bc0c289bc81d7) (w 0x8c36e86b50122 0x1a4c02987d30e1a 0x232c46788d904ce 0x1b6445088d71052))) (q (q (w 0x1d7439083690d7e 0xef411187728047 0x2c4427681f1081e 0x24443a08a5501a2) (w 0x20d448f8ecb1162 0x1a1c011813f11f6 0x1c643ae872106d2 0x11743f240238afa)) (q (w 0x2d3c3a088e50dee 0x216c43783591622 0x218c434886d10be 0x8e3ae87210046) (w 0x8dc2738b1109bd 0x2014178805709fe 0x203440c88091bb6 0x1c8438c80eb0046)))) (q (q (q (w 0x9c057875d0afa 0x532011c031009e 0x18ec47482b501e2 0x84c24281750132) (w 0x1d2446a80d1033a 0x1a1447286870d7e 0x77c73583690c6e 0x232445188e111ce)) (q (w 0x202c46f88db1056 0x34013802310c2 0x3431f8031009e 0x1240d5400d9802) (w 0x2afc560818a8047 0x78432240318a36 0x82c13e8abf056e 0x340a380310552))) (q (q (w 0x8e03f80228063 0xbfc255858b0455 0xfb41fb818f0d62 0x1f4c42185bd05f2) (w 0x8fc31d88e90ba6 0x1d743b483690db2 0x17143ad86370e72 0x238446488db11be)) (q (w 0x239c02a832114d2 0x3401380310046 0x13e22e838e8047 0x5b43fb80b70201) (w 0x22c448884850ec6 0x1c6440c890911ae 0x12431b87490afa 0x8c018800d004e)))))))) (q (q (q (q (q (q (q (w 0x10c18c885c815f 0x228c19088e501ce 0x23244708a691cd6 0x1d24057880b11be) (w 0x9c01880230c6e 0x3541088c428047 0x8c0c882551552 0x8e00680310a32)) (q (w 0x59c09382790529 0x152013c0a102e6 0x3600680230c7e 0x83a011c265125d) (w 0xc628d863d0c86 0x318a021c63d0019 0xbc152814f03ee 0x1d6c3ae86cf0202))) (q (q (w 0xc403f863d0b8a 0xc60068643001a 0x3ce2057c2191031 0x1afc73f82dd01a2) (w 0xc401c40d18132 0x39c051812c81cf 0x190c40a80430062 0x45c40a4031801a)) (q (w 0xc4052800d10d6 0x1f62018c00d0c86 0x2064162881b0e1a 0x28e0b581028087) (w 0x32073cccf1cfd 0x3432080310612 0x36006864300aa 0x197406e80090e61)))) (q (q (q (w 0x195402940098afa 0x3ae03f817c8063 0x87c152802f01d9 0x333c124402f824a) (w 0x1b6403f802e81e3 0x28c0d2402f86d2 0xbc07d8193024e 0x1fc02e808b024a)) (q (w 0x241a017c00d01d6 0x216c42f87dd0152 0x28e3ff886910de 0x2a646c804f11d1) (w 0x333c24189730245 0x4b41f38e4b0a9a 0x6c24e849b1556 0x3ae50286928037))) (q (q (w 0x216c42f889b10c1 0x6c49e80eb10d2 0x60c094817f0042 0x64c0a885f701f6) (w 0x7dc01a80ed0362 0x87c1528127040e 0x7d409282d302fa 0x174321863b00fe)) (q (w 0x23da00dc00d005e 0xbe404881b095a 0xda436c8b9d0191 0x78400d40c980fe) (w 0x2f400d40eb8192 0x4060f6801a81db 0x45e06481cf0035 0x1fda064c63b0191))))) (q (q (q (q (w 0x244446b88b1120e 0x2dc05188d5123e 0x3b4064810103ae 0x6c05280eb022e) (w 0x6c05b80fa8193 0x15602a801b8192 0x70410081d5062d 0x50c03f81510406)) (q (w 0x6e006801b00aa 0x374a02ac09d0ce9 0xb2c0c4804b08f6 0x32600d863914fa) (w 0x1f62075c6ff1851 0x2022017c0eb005e 0x4b453e88f7018e 0x4b42be865d005e))) (q (q (w 0x18e405b80bd00aa 0x174052800d0036 0x1f642568056805f 0xbd202ac81b1012) (w 0x37401a81cb1656 0x15f4398865d0102 0x8f478d4057814a 0x28d43988057148a)) (q (w 0x29f410780a5102a 0x234a02bc6390c82 0x29f43d680650156 0x22472e857d0e32) (w 0x1bfc09680a50e62 0x15f432e871900aa 0x2dc02b80a50146 0x18e402e802f017a)))) (q (q (q (w 0xc0400d402f8036 0x32541ca402f805e 0x170c3098b1707a6 0x7a41ab855f0392) (w 0x18e40c982ad0b42 0xf8400b8021024a 0x5f402886410096 0x305a02bc00d043e)) (q (w 0x18c22481070b8e 0x41a02ec3d3001a 0x1742a183250bce 0x1760068c95072a) (w 0x120c1138a330579 0x21ac2d588151ae2 0x4b40fb820d07ce 0x544094805d0192))) (q (q (w 0x15c16587330362 0x12c010801707c2 0x6c320863900a2 0x87c092817d059e) (w 0x5e017800d00fe 0x792010c01d0319 0x74141404b8326 0x13a411880e4803b)) (q (w 0xafc40a83b70906 0x12c00e80bd15e2 0x6c32086390042 0x1fc00b80a5001a) (w 0x12f415d8270803b 0x2f415f88e30512 0x18e40eb816f1b76 0x840db80a50036)))))) (q (q (q (q (q (w 0x6c32080b70306 0x1fc00b800d059e 0x5e718802f003a 0x7600b807f05a5) (w 0xa943dc86d105d9 0x7b40d482bf03ae 0x22c3208639017a 0x7414680a507ce)) (q (w 0x3004017801b002e 0x6c31f801b0c82 0x7ac1258732802f 0xb1c0e9401d83e6) (w 0x2840a8801d0a3a 0x58401382a90c72 0x6c0a1829504f2 0xaa00ec017001a))) (q (q (w 0x58400e80a50602 0x50c00d829504f2 0x49a00ec00d002e 0x9c0a8801d0382) (w 0x28414a827902c2 0x3400d80170286 0x9240598582801b 0x205200bc5c50cb2)) (q (w 0xc84006801b828a 0x149c07c80dc803b 0x9e31c801c8043 0x462015cd3f0509) (w 0x922017c8cf0f36 0xa12025c1fb04c2 0x1a746798b490572 0xd44472864d10ca)))) (q (q (q (w 0x4c49d88d317d2 0x8401a8c0d0082 0x27dc3d589190ace 0x196c47988151062) (w 0xa5c14940518c6e 0x15e13b890d051e 0x1ce432c804b00a2 0x18dc2e2865d0cb6)) (q (w 0x241448c83931b02 0x9c41888f310d6 0x742fa800d0a36 0x814432401d9c62) (w 0x24444778cf3137a 0xed44124027905e 0xc34290835100da 0x143c41e80e912be))) (q (q (w 0x16cc01a8047004e 0x12c31b865b05b2 0x1aea013c5c50cb2 0x2540ed80e90a42) (w 0x149c4a580210532 0x12c3ad857d0cba 0x17608885c50cb2 0x65c47d824f0481)) (q (w 0x6ec4978b4911aa 0x1ce4013811100ba 0x9e2e2875b0c6e 0x1760df81b9014d) (w 0x2e7a031c63b0039 0x257c09a837b0c8e 0x18dc32d81c714be 0x12c09c824c80cb))))) (q (q (q (q (w 0x23fc133807f91aa 0x171432c891f106e 0x43c010408b8266 0x18dc32d857d0cba) (w 0x148408a810c8043 0xcb4186853b0a7a 0x18dc39c80810122 0x93402080350266)) (q (w 0x4cc2b38021199e 0x28600685c50cb2 0x3ce4452882500fd 0x1fe02385c50cb2) (w 0x1fc05080e70259 0x22c09985c50cb2 0x342b3802100c6 0x342c67981368143))) (q (q (w 0xc34472853d10ca 0x235c1d883b306a2 0x12c0a5897907b2 0x20d470e88b10f5e) (w 0x11c01d80a111f6 0x22c01080350082 0x159c031800d0266 0x1ce400e851b0582)) (q (w 0x2862e286590c6e 0x1804051c33d054d 0x99c349814b0a06 0x24244858e7b0ba6) (w 0x1da4050882d11d6 0xb04031875d0d9e 0x180a050c51b003a 0x1da434986010146)))) (q (q (q (w 0x26f2051c2670d9e 0x1714152865901ae 0x2064162813303de 0x28600680a11022) (w 0x71a059c8631039 0x1a6c05980c782f6 0x29c03881d919d6 0x207c2b3852701ba)) (q (w 0x15f432e836910c6 0x2392053c6370cb6 0xf6442f83b106a2 0x1045ed810d12f2) (w 0x1e5c3e980a7006a 0x21b43ae89f70d9e 0x218c43387ff10de 0x7400680a1103e))) (q (q (w 0xa4407a40a180c6 0x20f4657806d02e2 0x20dc47f89130a1e 0x4cc1fa86370e72) (w 0x462059c5c50cb2 0x308c3298caf0a42 0xa6404a81710a1e 0x149c08782d90042)) (q (w 0x1d6c31b87390cb6 0x171432c813307ea 0x55432a8ebc8193 0x149c4a58299012a) (w 0x4cc29c85c50eb6 0x1802072c6370e72 0x99c08680e78a42 0x1d6c3ae87690532))))))) (q (q (q (q (q (q (w 0x32402085d30b8a 0x99c12682490226 0x4cc2e286590166 0x11c2d688b08167) (w 0x3943d7830d006a 0x20d412789f7156e 0x18dc39c80b311f6 0x23540ed80a28167)) (q (w 0x23ac484890b0ba6 0x343ae80b3105a 0x2c2c680068193 0x932003c2d914be) (w 0x1c35d8011169a 0x2adc2de83f5040a 0x206c5328133195e 0x204455188191026))) (q (q (w 0x1ce406487fb101a 0x17143ad86590c6e 0xe0c4244007801a 0xb0c11087850c42) (w 0x4441e40c980f6 0x149c06e80c9026a 0x16f43bb857d0cba 0x1ce417c85c50eb6)) (q (w 0x3263ae87690c6e 0x218411082e70f09 0x10432182c30caa 0x16f417c807b0192) (w 0x36cc4368e3d10d2 0x219c3ff813d10de 0x1d6c003881f10c6 0x18dc2e287690e72)))) (q (q (q (w 0x7400680a10eba 0xf6402d406380c6 0x16e1d983b707be 0x1ee01a800d12f2) (w 0xb640aa81710515 0x195470040a19296 0x2604008833502aa 0x18a072c83d01d2)) (q (w 0x74062801d0c7e 0xa740fb80f0803b 0x4cc2e28659003a 0x18e31c8905001a) (w 0x15f432e813300a1 0x87428d8063120a 0x146435800d003a 0x512031c33501dd))) (q (q (w 0x15c48c40e98c72 0x6c2fa883111e6 0x196c10e813301d2 0x205448286370e72) (w 0x74006805110d6 0x146099888a8037 0x15e31b865b0385 0x22a406d8979005d)) (q (w 0x4ac4d380350572 0x2d240ac865d0262 0x342be888b00ae 0x23ac416801d043a) (w 0x2e2017c90b1022 0x37404882470f36 0x4c40de85271962 0x1d6c2be865d0dd2))))) (q (q (q (q (w 0x57407940b98b8a 0x196405c81c710ca 0x144431b85c50cb6 0xbc6798ceb0d22) (w 0x159c00e821d001a 0xbe40888eb105a 0x22401181bb0a4d 0x2044006802f0f9a)) (q (w 0xbe230817a8047 0x8e00d863b0045 0xaa05cc63f0035 0x235413182b911f6) (w 0x144088892f1692 0x22c31b865b0266 0x3ca015c00d0ace 0x1fc45840518122))) (q (q (w 0x342c29e830d00f6 0xac0ed81d900a2 0x104023803b0172 0x6c00e821d0042) (w 0x15f44ef81330ace 0x171432c86370e72 0x24ba015c00d0046 0x2c406b403b9b9a)) (q (w 0x2e440c8043137a 0x1b3c099801d0056 0x8c2e286590eba 0x8e00d863b001a) (w 0x2f6c08e897910bd 0x30a40538861006a 0x1ffc4318567043a 0x2e4437886d001a)))) (q (q (q (w 0x18ec0118867003a 0x18fc00340238036 0x6c31d80230036 0x5c414c881c800f) (w 0x196c02b89810a4e 0xae2e2875b0c6e 0xec41a88ccb05a5 0xd45ed8b1f07b2)) (q (w 0x21a43ff86370e92 0x4f471e80c88087 0x21bc021863f10da 0x218c40f85c50eb6) (w 0x21a46d987ff10ce 0x15dc02e883c8087 0xec41d98351061a 0xd45ed8b1f07b2))) (q (q (w 0x1d241b4821d0056 0x1ffc43388630c6e 0x14f2015c8691b66 0xa64329881d0022) (w 0x1d6c31b87390a4e 0x1b429e40518b8a 0x33cc02881bd0376 0x10c30a802b03b2)) (q (w 0x219c3ff8db310d2 0x1ce4003881f10c6 0x3400d80230c6e 0x1e190801d043a) (w 0x6e003851b157d 0x1cc200ec5d30145 0x14e2011c0a51cda 0x20c413b8ab700c6)))))) (q (q (q (q (q (w 0xae09986370e72 0x6c011863f0165 0x8c0158007001a 0x1c052831b0e62) (w 0x1aea011c00d0036 0x174c65785bd040a 0x1d6c65082d90142 0x4cc41e83350b8a)) (q (w 0xae31b87391846 0xac16280110499 0x20343fd86590142 0xcd42e2875b1942) (w 0x1ce46118133107a 0x941da402b8c6e 0x15dc0dd803a804b 0xd40128805073a))) (q (q (w 0x206c53287490056 0x204c41e830d0c6e 0x1c01188110266 0x20f2011c00d0036) (w 0x18e4013402580da 0x2243e681330c2a 0x9e00680a50e62 0x235449781570501)) (q (w 0x308c3ad800b0376 0x940b885c50e6e 0xda435f81330096 0x81400886528017) (w 0x28413389bd049a 0x12c005898119e6 0xcd41b486bf0d4e 0x20f42e287371846)))) (q (q (q (w 0x20344098a650266 0x185401388110ff6 0x6c00680070046 0x3342011cb7b0017) (w 0x21bc431881f021a 0x2406e82990046 0x1d6c00587ff0e62 0x2941b485c50d0e)) (q (w 0x1e00680070036 0x204096848f1159 0x11c01a87310dfe 0x2352004c3690d0e) (w 0x11c458807f037a 0x6e0de824c8017 0x9aa011c1a10019 0x96006830d00be))) (q (q (w 0x1612013c9a71301 0x149a015c37101c2 0x42c096403b85ca 0x3431d81448087) (w 0x6a025c6391596 0xda44ca801b8d7e 0x6540174051955a 0x72017c981038e)) (q (w 0x15e13385d301ce 0x1fec05781db0039 0x7640c875d101a 0xea02ec08f0f69) (w 0x149a01dc00d181a 0x1aec0e3405f901e 0x15c30e852680c7 0x1da4297802703b6))))) (q (q (q (q (w 0x3408785270eba 0x18fc02f83690d4e 0x1c01d863f0016 0x2054005c00d0096) (w 0x9c31f801c804f 0x206c00680070a5e 0xba005c00b0096 0x14341f385c1048e)) (q (w 0x20c4096802316ae 0x2040488099012a 0x171429386a70eb6 0x762b3800d06d2) (w 0x7428e80230085 0x341418050803b 0x9e01a80070016 0x514168864111c5))) (q (q (w 0x25e4013812d11a6 0x2405280d91062 0xd41cb852f001a 0xbe003800b003a) (w 0x234c0cf83f104e5 0x2409680d90026 0x74017851d0046 0x26003800b001a)) (q (w 0x143442185d30fa9 0x2d5c3eb83e70342 0x22404c812d0c7e 0x2400685270102) (w 0x76003804b0016 0x2c0038187004d 0x1440064023806a 0x8c09680990c7e)))) (q (q (q (w 0x2054004c009003a 0x8e009800a803b 0x2a8c40c8b4d0181 0x18fc4058dab08aa) (w 0x12c003812113d6 0x8c00e80090016 0x2a8c1218818804f 0x202401388070c7e)) (q (w 0x24025801d0046 0x18fc02e88188047 0x14740d08807003a 0x3400580090046) (w 0x1f4c1a14009800e 0x14c1b486d902b2 0x1ffc4368863103e 0x216c31f857d13be))) (q (q (w 0x344358cff10de 0x21aa005c04b0012 0x3fc11b401d8012 0x4b44308a21147a) (w 0x1da43218e3d10da 0x7431f875d0e42 0x3f4437800b13d6 0x1c297804b0012)) (q (w 0x734316802a800f 0x1fcc0bc81fc8013 0x3445688d314da 0x13c46940098012) (w 0x320a005c8e3122e 0x38401581250362 0x2400ec1cd017a 0x9ec0a082948047))))))))) (q (q (q (q (q (q (q (q (w 0x303478080c2804f 0x3407082b314fa 0x191401380230ace 0x3112004c0070012) (w 0x8e0238369096e 0x8b40a080bf024d 0xae12c825d02fa 0x20405285bd03ee)) (q (w 0x171462281a30eb6 0x32c28689171776 0x190431e800d115a 0x2640a80070012) (w 0x32a017c6dd0561 0xee004851b0c72 0x2401d8067000d 0x149a00ec01d0c7a))) (q (q (w 0x3400e8c0d03fe 0x86c066401d8012 0x22b447188c1120a 0x197441888f3181a) (w 0x74004800d0afa 0x24740cc403b8c82 0x245c4608905006e 0x311418d807111e6)) (q (w 0x22b42be86fb008e 0x3400e803b1062 0x2640a80090ace 0x1474012853108a1) (w 0x29429380810df6 0x22b4006857d0636 0x96c4d28000803b 0x13c03088d304be)))) (q (q (q (w 0x14bc00e88c116aa 0x238c41888f3047e 0x22b42938081122e 0x303447186390962) (w 0x6004800d000e 0x1f444ef81690561 0x23cc2be821b0a4e 0x238c48c88ad1062)) (q (w 0x60068001181a 0x2634380291461 0x113422a89231139 0x25c329401d922e) (w 0x19241f3801d1182 0x33cc67586af031e 0x1c431e89190fa6 0xc6c36c875b0102))) (q (q (w 0xda42e282db0a4e 0x3411f8641122e 0x76456883111e6 0x72012c0c91085) (w 0x340038001181a 0x6e40724001902a 0x43c038850f00ca 0x7ba00ec3690d4e)) (q (w 0x277c143835b005e 0x1b7417540298afa 0xc0ec81db06b6 0xde3678721005f) (w 0x33ac34a813b00c5 0x1cf418e403b83b6 0x20f47038bf3066a 0x10e2878041037a))))) (q (q (q (q (w 0x207412e85db17ed 0x20403880e50252 0x76c021852701ba 0x15f432e850f03b2) (w 0x1d6c39b83690d4e 0x1cfc53b40438b8a 0x97c6f78689052a 0x2d2449782b9056a)) (q (w 0x12e2e287370bea 0xf42027c63f0001 0xac0fb864907ce 0x119406785be80a3) (w 0x2d3c74186e50baa 0x277c474891f0436 0x17143ad82570afa 0x239c01b87d480af))) (q (q (w 0x1d6c12b875d00bb 0x1a9c08780570b8a 0x159c0ec81db06d2 0x16f202fc52f0c76) (w 0x1f4c2e98ceb1bce 0x7dc12b805700be 0x7640ed810f0056 0x1a9c3ad8081014a)) (q (w 0x311418d80230db2 0x11c29783690b8a 0x33ca02bc63b0ace 0x3202fc10f0ca6) (w 0x9d411a405780ae 0x2d3c48f8f610fae 0x18ec29788e9123e 0x1d743b4857d13be)))) (q (q (q (w 0x11c1b486a7021e 0x186006802303b2 0x43c3ae88fb00b9 0x18e00683690d4e) (w 0xb843c280ad003d 0x277c5a78a390c02 0x1d743bb87690afa 0x174c1b486d90fa6)) (q (w 0x71c2b785bc803f 0x44007818f1a8a 0x46675803b0d5e 0x174c00f88db11c2) (w 0x8fc03080630fa6 0x1b642be86fb0a5e 0xc6c03885c50eb6 0xda4353810f188a))) (q (q (w 0x3402b8023008e 0x7e0038001009e 0x17c34d800f018d 0x8e0ec807119d6) (w 0xa6c12d85430581 0x1e0c22a825f08a2 0x15e2ed82b5142e 0x18625284b50169)) (q (w 0x7e0008643003d 0x1d6c2be86fb0021 0xda4353810f0b8a 0x11940024011808e) (w 0xb84301843b08d2 0x1a042108a25127e 0x1d6c32440058cfe 0x4342e2807900ee)))))) (q (q (q (q (q (w 0x1406f80db0082 0x180a031c1d903b6 0x1b4c49f80659eae 0x2b8c49c88b105de) (w 0x18c033c63b1162 0x2094452852f001a 0x22cc02788b115c6 0x42b3863b003e)) (q (w 0x19603288b080c7 0xa6c65380331ec9 0x1ddc032825f05c2 0x2b8c02887570ed2) (w 0x1e7431d88b31162 0x1f02019c00d03ba 0x15c679879b010e 0x4b40198bd31142))) (q (q (w 0x209445280a5174a 0x34040863b1166 0x1cc03a86488067 0x1042e2810d0eb6) (w 0x76c002803301ba 0x2294297800d03b2 0x22cc4588ae3104a 0x18c03385670c76)) (q (w 0x1c000801f009e 0x1e403b8648800b 0x1cc42938041021a 0x8aa019c5c50eb6) (w 0x16f403081c70ad6 0x1c401d818f001e 0x19dc2e2875b01b2 0x3e67586af19e6)))) (q (q (q (w 0x14603980751381 0x33cc007886501b9 0x432007c03300a2 0x3c16d80578082) (w 0x1a1c3e9803300a2 0x22ac1b486d90d4e 0x14bc11f800d000a 0x22c45718825114a)) (q (w 0x18ec00f88b3009e 0x228a002c0070002 0x400f80050c86 0x23a402485e2800b) (w 0x400386430c76 0x8a00fc005009e 0x23ac48482250fa6 0x186353810f0db2))) (q (q (w 0x23ec006864300b9 0x43c3ae88fb044a 0x341b480470d4e 0x207434d80c680bb) (w 0x43c11281d919d6 0xc6416140638d4e 0x148428f82570a6e 0x18402e87d300c6)) (q (w 0x311418d810f00e2 0x1a9c36c823f008e 0x17143ad873706d2 0x18a02ec567001a) (w 0x1441b486d90fa6 0x14402b80618066 0x2094458806f0066 0x159c02e88a9114a))))) (q (q (q (q (w 0x7ba02ec615001a 0xad435985bd042a 0x4d440e86530bb6 0x93c11281d901ca) (w 0x1d6c47d89111212 0x1a9c023810f0b8a 0x311418d807106d2 0x240c008822480cb)) (q (w 0x1a9c023810f11d6 0x311418d807106d2 0x18428780248023 0x174c1b486a7021e) (w 0x381c09a82c2804b 0x9429088ef04ae 0x1942e987d30022 0x311418d810f00e2))) (q (q (w 0xda435386d9008e 0x462e2875b0e6e 0x94019805100ad 0x229441288b100de) (w 0x185402e80111152 0x340278005003e 0x160008007047e 0x297c12f861903dd)) (q (w 0x2fcc09481b9052a 0x17d42ed86890e7e 0x76c0ec85c50e6e 0x18ec00040118096) (w 0x195c0298de4803f 0x20343fd81d903b6 0x14c670892e80a7 0x1b6400f881b0fa6)))) (q (q (q (w 0x42be836913be 0x13c40c800d100a 0x18fc48c4001800a 0x2fc15588d2800b) (w 0x1efc7a984e31ed2 0x8c10e85db056a 0x37400488f311c6 0x15f432e85670a4e)) (q (w 0x20c43ae87770db2 0x234a00fc3690d4e 0x4b4011c8e30136 0x7c01a82830026) (w 0x19041cb852f004e 0x14479800d1062 0x32a002c63f0c72 0x18fc31c80050a36))) (q (q (w 0x2432002c0070002 0x240ec8905003a 0xda42fa852701ba 0x230200ec57d0cba) (w 0x115401d89eb012e 0x1b6425287410f7e 0x14bc3bb83690d4e 0x374038875d11e6)) (q (w 0xb34293857d0cba 0x2464486864111c6 0xda4418823f0012 0x1904011401f801a) (w 0xd414180131182 0xe5c41888f3003e 0x4002863f0a5e 0x2fda00fc639000e))))))) (q (q (q (q (q (q (w 0x241413b85970022 0x149c00e8081121a 0x23cc41885c50eb6 0xc4c2c583ea803b) (w 0x10c421883d14be 0x12c00881bd0376 0x2464486890504ee 0x20c4479801d0082)) (q (w 0x18fc2fa8397001a 0x1c0008639003e 0x7dc6994005800a 0x31740158b570a1a) (w 0x2e418800a8023 0x246402f87d3122d 0x16dc005863d0012 0x4409680970026))) (q (q (w 0x20406e80a500e2 0x197436c86a70eb6 0x15f41b485c50a4e 0x40038005001a) (w 0x38b41eb8cbc8013 0x1d6c2db88310046 0xf0c09685c50026 0xe5c0068009006a)) (q (w 0x7ba004c0010a5e 0x1e6c08c826f0592 0x234c0ec81db012e 0x16dc16d89171182) (w 0x197429380dd0026 0x20c42e2875b0afa 0x18f4011400b801a 0x16dc4188397025a)))) (q (q (q (w 0x2c00985c50eb6 0x46297851d0692 0x388401980510219 0x7602088c5118e) (w 0x4400e83970045 0x17143ad80130b6e 0xd24418852f0016 0x246200fc00d0a3a)) (q (w 0xc346398917021a 0x4400e801f035a 0xd402080130b6e 0x1c443ad88310016) (w 0x14741a4857d0b8a 0x14000800d0012 0x146c1b782a28013 0x42401680148017))) (q (q (w 0x18f4631401187ae 0x1cc4040859703ee 0x1eac02680111e02 0x23cc4fb88e308ea) (w 0x3441885c50eb6 0x4600580130962 0x234c13b86171231 0x238c31e89171182)) (q (w 0x2c25880130022 0x1c00080050012 0x235c615891e8013 0xd543d8401191ce) (w 0x20433a40158c76 0x3450980150066 0x20da00ac2fb06d2 0x540898115198a))))) (q (q (q (q (w 0xbec22a84450022 0x1da42be89df13d6 0x190c2e2875b0eba 0x20dc05440158c76) (w 0xcdc134401f923e 0x4442283f108ae 0x277c47388d71d96 0x17c16d40238afa)) (q (w 0xcc0498097021a 0xda436c87d30d4e 0x44c08a8d60804f 0x16dc00f8023004e) (w 0x1d6c00a812d0026 0x18ec1cb800d0b8a 0xf200ac6430ace 0x27ac22a875d0ed2))) (q (q (w 0x8c32180108047 0x4c64784550a9a 0x5428e863b13d6 0xb6a008c57d13be) (w 0x24c04b80d90076 0x17e416884070f7e 0xda435386d911ce 0x247c41a875d0eee)) (q (w 0x2444462864311ae 0x1d6c2db852f001a 0x7c463402b8b8a 0x7400782da803f) (w 0x197401388bf116e 0x1b643e986a70afa 0x209a007c5d306d2 0x7608981151ac2)))) (q (q (q (w 0x742db800f003d 0xac32185c50eb6 0x8fc00680110026 0x5431d852f072e) (w 0x40048005000e 0x2e000800b001f 0x239c46b819b05bd 0xb0c2de4011923e)) (q (w 0x174c019804100a2 0x236c47480250fa6 0x1244158a6911be 0xda436c823f0022) (w 0x18ec32185c50eb6 0x3c004800d0026 0x2c0038001000a 0x235c08f82de8023))) (q (q (w 0x5646288e70bf2 0x29a44648617116d 0x18ec00f80150092 0x190c2e2875b0b6e) (w 0x3c00580110026 0x1400080070012 0x302004c815000b 0xbec22a8dab19c2)) (q (w 0x2e405881913d6 0x2c40384030301 0x206440d8aa31016 0x2431f863b0c86) (w 0x162005c001000a 0x2c40a800f8c7e 0x8a005c007000a 0x18fc64788190a9a)))))) (q (q (q (q (q (w 0x14005851d0002 0x22005c0090c76 0x9b46f240118c7e 0x4440c80131012) (w 0x14bc004800b100e 0x144068001072e 0x400780088003 0x38c4000c007000a)) (q (w 0x140628000800b 0x1604e80188003 0x300431c800d008a 0x2f6c06f40078002) (w 0x10f4389868701a2 0x2fac0cf8129061a 0x400685171bf6 0xe4c2184009825a))) (q (q (w 0x333c40a8c0d10d6 0x120c4b980091802 0x18e40068007025a 0x1e31e863b1802) (w 0x2412005c0010209 0x238c3e888c100fa 0x300401c8815181a 0x3e000815b001a)) (q (w 0x37404080a5034d 0x40ad800d085e 0x40ad800d008e 0x2c31e800e8023) (w 0x42003c0070c76 0x24a401b400b8886 0x24644358cb109b2 0x22b43e888f31062)))) (q (q (q (w 0x120c0968c0d11c6 0x1f04132885a801f 0x34299800e802b 0x40028dfb000e) (w 0x22007c63f1802 0x120c600800f12e6 0x32004c001000a 0x37ec456800f988a)) (q (w 0x15141b140198002 0x2ec26082d5147e 0x145c07180fb0206 0x6200ec00102be) (w 0x120c004801d0c86 0xe2002c001000a 0xbc48540098002 0x357409987cd11d6))) (q (q (w 0x1b3c02384d90756 0x6621789290e42 0x21843dd802f10dd 0x43c00c801d90c6) (w 0x24a432d86cf0e42 0x11c26c842f0d06 0x22401087cc8033 0x85c38b401f801a)) (q (w 0x7c43087bb00d2 0x3400c80470002 0x3dc1b4401f8ace 0x1f0442d88a90112) (w 0x7e0068001003e 0x1cd412686b7006d 0x7640ed80288043 0x3440d880d0ff6))))) (q (q (q (q (w 0x277c32a80028047 0x23401182ef0dae 0x206c0998021010a 0x201440587ff1022) (w 0x7c3fd880d0f6a 0x300400480d3001a 0x216a001c007000a 0x340008019038a)) (q (w 0x206c09980208033 0x201440587ff1022 0x643fd880d0f6a 0x3c6e74019801a) (w 0x4b42418019002a 0x140038c010006 0xeac32183928007 0x6600682d71852))) (q (q (w 0xc00c86431159 0x76401f4019800a 0x206c099892f003f 0x1fec40687ff1022) (w 0x3400380010032 0x19046674005800a 0xe1908003000a 0x8ec2c08d7b024d)) (q (w 0x9fc06a80e10282 0x428b82550542 0x18fc0248818800b 0x2c4058005102a) (w 0x1600380031802 0xc002800b1a45 0xe00286431c62 0x22b2002c63b0011)))) (q (q (q (w 0x14241800f0c76 0x56400640079802 0x1f04442885a8017 0x1f52005c00b1146) (w 0x1f1c3e487d70062 0x43c00e8089012a 0x277c36c86a700e2 0x15f41b4831b188a)) (q (w 0x3401c863f008e 0x6f4293400f8002 0x216c4598089007e 0x3c45288250f82) (w 0x76401c863f199e 0x300400680010016 0x540e24007800e 0x340008c4510b6))) (q (q (w 0x1c005c12d0906 0xae401f40079802 0xdc442400f8bae 0x20343fd881b0eba) (w 0x201440587ff1596 0x3460080070f6a 0x43218038800f 0xc840058007002b)) (q (w 0x2b2a003c0071a46 0x30042be865d0022 0x4dc014400b800e 0x2144005881b006e) (w 0x1fec40687b51016 0x15f43ae865d0022 0x1c000815b001a 0x4600a800b9802)))))))) (q (q (q (q (q (w 0x56000809f034d 0x40ad831b0019 0x4400a80a50642 0x2f402a4019800e) (w 0x15f438c80b70c7a 0x4400a80a50032 0xe00180070016 0x35744748265001d)) (q (w 0x20ac46d87c710c2 0x2052003c001001a 0x34096886b038a 0x56c0028639199e) (w 0x18ec0008003072e 0x9940e240059a2e 0x21ac3e8800d0002 0x56c004812d102a))) (q (q (w 0x18fc0008003072e 0x1f3407c80aa8013 0x22411c87b70fae 0x3e00980028017) (w 0x4600081c50019 0x11fa009c03500b5 0x2d5c6ab84010c86 0xe400985270102)) (q (w 0xc9c3ae8a0d0e42 0x4e000800d13d6 0x1b3c337868700d5 0x207c43187bb199a) (w 0x120c0e2875d06d2 0x340078013025a 0x56c0048ccf000a 0x4e0008003072e)))) (q (q (q (w 0xfc30c8513145d 0x28d40ec80a30e8e 0x2bc49e88510eba 0x1ffc0d988191036) (w 0x4c3fd880d0f6a 0x333c002800d0a5e 0xc1cb815b0012 0x6c29340138002)) (q (w 0x560068369125e 0x21bc293834700ad 0x207c431885f10da 0x14006800f002a) (w 0xe5c0ad8009199e 0x25d2007c0010006 0x1a42028c4907de 0x56040839702b6))) (q (q (w 0xda40f782b500c5 0x21bc0438083021a 0x218c3dd886710da 0x5438b800b103e) (w 0x140068567001e 0x56c0048013199e 0x2e0008003072e 0x21bc007c46d0e81)) (q (w 0x1c3dd885f10da 0x149c0de8643049a 0x1afc0068145125e 0x41cb815b06d2) (w 0x1f243db81e6802b 0x340448091002e 0x3c00340178002 0x1eec436886f1852))))) (q (q (q (w 0x76c00a8717002e 0xba449781ef03b2 0x14006800b0a32 0x56c0048013199e) (w 0x1e0008003072e 0x46c02080790219 0x333443785270e62 0x4440f886310da)) (q (w 0x34003812d0906 0x56c0048ccf000a 0x1e0008003072e 0x20343fd801f0431) (w 0x4cc3ff8001001a 0x1ffc40888191036 0x246678013000e 0xc1cb815b001a))) (w 0x19080050002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h55 h56 h59 h61 h69 h76 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2536538 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3965 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1247,Z2093,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1452,Z2276,Z3463⟩,⟨⟨(R u32 Z793 32),Z4152,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u98 Z1735 98),(R Z2459 u64 64),Z3696⟩,⟨Z1053,(R u34 Z1918 34),(R (R Z2748 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3985,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u18 Z1293 18),(R u98 Z2145 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z588,Z4104,Z588,Z588⟩,(R Z1498 u125 125),Z2330,Z3525⟩,⟨(R u82 Z910 82),Z1777,(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨(R u18 Z1089 18),(R Z1982 u55 55),Z2801,Z3908⟩⟩,⟨⟨⟨Z317,Z4023,Z317,Z317⟩,Z1343,Z2198,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z694,(R Z4120 u56 56),Z694,Z694⟩,Z1533,Z2359,Z3582⟩,⟨Z952,(R u98 Z1827 98),Z2630,Z3799⟩,⟨(R Z1151 u55 55),Z2020,(R (R Z2938 u59 59) u61 61),(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z402,Z4041,Z402,Z402⟩,(R u32 Z1395 32),Z2231,Z3341⟩,⟨⟨Z750,Z4136,Z750,Z750⟩,(R u32 Z1617 32),Z2381,Z3635⟩,⟨(R u82 Z1007 82),Z1881,Z2696,Z3847⟩,⟨(R u32 Z1199 32),Z2061,Z2989,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3971 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1256,(R (R Z2114 u73 73) u97 97),Z3111⟩,⟨⟨Z518,Z4064,Z518,Z518⟩,(R Z1469 u61 61),(R Z2299 u61 61),Z3488⟩,⟨⟨Z818,Z4156,Z818,Z818⟩,(R u98 Z1742 98),(R u128 Z2477 128),Z3706⟩,⟨(R u69 Z1063 69),(R u98 Z1936 98),Z2753,Z3884⟩⟩,⟨⟨⟨(R u69 Z244 69),Z3997,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u18 Z1303 18),(R u98 Z2154 98),(R u128 Z3215 128)⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,(R u32 Z1502 32),Z2335,Z3545⟩,⟨Z917,(R (R Z1794 u67 67) u97 97),(R u98 (R u82 Z2583 82) 98),Z3763⟩,⟨(R u82 Z1109 82),Z1991,(R u128 Z2899 128),Z3913⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4027,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1363 u59 59),(R (R Z2217 u111 111) u123 123),Z3318⟩,⟨⟨Z713,Z4124,Z713,Z713⟩,(R Z1548 u96 96),Z2364,Z3596⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1837 98),(R (R Z2645 u119 119) u123 123),Z3806⟩,⟨Z1167,Z2039,(R (R Z2959 u123 123) u125 125),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4045,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1403,Z2240,Z3395⟩,⟨⟨(R u32 Z780 32),Z4140,(R u32 Z780 32),(R u32 Z780 32)⟩,(R (R u32 Z1628 32) u64 64),(R u63 Z2392 63),Z3642⟩,⟨(R u82 Z1011 82),(R u69 Z1888 69),Z2706,Z3858⟩,⟨Z1214,Z2065,Z2995,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3975 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1265,(R u34 Z2122 34),Z3117⟩,⟨⟨Z524,Z4085,Z524,Z524⟩,Z1478,Z2309,Z3495⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4160,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1752,Z2511,Z3722⟩,⟨(R Z1071 u81 81),(R u98 Z1948 98),(R Z2779 u56 56),Z3896⟩⟩,⟨⟨⟨(R u69 Z282 69),(R Z4009 u56 56),(R u69 Z282 69),(R u69 Z282 69)⟩,(R u82 Z1319 82),(R u98 Z2163 98),(R u128 Z3219 128)⟩,⟨⟨Z634,Z4112,Z634,Z634⟩,Z1510,Z2342,Z3559⟩,⟨Z934,(R u34 Z1800 34),Z2597,Z3774⟩,⟨(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),Z2904,Z3917⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4031,(R u69 Z342 69),(R u69 Z342 69)⟩,Z1370,(R (R Z2221 u111 111) u123 123),Z3324⟩,⟨⟨Z721,Z4128,Z721,Z721⟩,(R u63 (R u32 Z1562 32) 63),Z2371,Z3615⟩,⟨(R u18 Z981 18),Z1852,Z2656,Z3817⟩,⟨(R (R Z1179 u95 95) u119 119),Z2043,Z2965,(R (R Z3936 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4051,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1411 32),Z2250,Z3437⟩,⟨⟨Z784,Z4144,Z784,Z784⟩,(R (R u32 Z1632 32) u64 64),(R u63 Z2399 63),Z3665⟩,⟨Z1027,(R u69 Z1898 69),(R (R Z2721 u55 55) u61 61),Z3864⟩,⟨Z1227,Z2076,Z3016,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z3979 u79 79),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R (R Z1285 u73 73) u81 81),(R u34 Z2132 34),Z3195⟩,⟨⟨Z531,Z4097,Z531,Z531⟩,(R Z1494 u95 95),(R (R Z2325 u111 111) u125 125),Z3505⟩,⟨⟨(R u18 (R Z900 u2 2) 18),(R Z4164 u56 56),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1765,(R (R Z2537 u81 81) u97 97),Z3739⟩,⟨(R u18 Z1082 18),Z1962,Z2787,Z3902⟩⟩,⟨⟨⟨Z307,Z4017,Z307,Z307⟩,(R u82 Z1329 82),(R Z2191 u59 59),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u69 Z653 69),Z4116,(R u69 Z653 69),(R u69 Z653 69)⟩,(R u32 Z1515 32),Z2354,Z3574⟩,⟨Z940,(R u34 Z1811 34),(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨Z1130,Z2013,Z2922,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z377,Z4036,Z377,Z377⟩,(R (R Z1390 u95 95) u123 123),Z2226,Z3333⟩,⟨⟨Z735,Z4132,Z735,Z735⟩,(R u63 Z1571 63),Z2377,Z3619⟩,⟨(R u82 Z997 82),Z1866,Z2679,Z3835⟩,⟨(R u32 Z1184 32),Z2047,Z2971,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4056,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1424,Z2257,Z3452⟩,⟨⟨Z788,Z4148,Z788,Z788⟩,(R u34 (R u1 Z1669 1) 34),Z2446,Z3684⟩,⟨(R Z1046 u5 5),(R u34 Z1910 34),Z2732,Z3874⟩,⟨Z1236,Z2086,Z3086,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z3967 u79 79),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1248,Z2096,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z513,(R Z4061 u56 56),Z513,Z513⟩,Z1453,Z2283,Z3464⟩,⟨⟨(R u32 Z794 32),Z4153,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u98 Z1736 98),(R Z2460 u64 64),Z3697⟩,⟨(R u69 Z1057 69),(R u34 Z1922 34),(R Z2749 u119 119),Z3881⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z3989,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1297 18),(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z590,Z4105,Z590,Z590⟩,(R (R Z1499 u95 95) u125 125),Z2331,Z3536⟩,⟨(R u82 Z912 82),Z1778,(R u34 (R u18 Z2560 18) 34),Z3759⟩,⟨(R u18 Z1094 18),(R Z1983 u55 55),Z2804,Z3909⟩⟩,⟨⟨⟨Z318,Z4024,Z318,Z318⟩,Z1344,Z2200,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z695,Z4121,Z695,Z695⟩,Z1534,Z2361,Z3589⟩,⟨Z961,(R u98 Z1828 98),Z2636,Z3800⟩,⟨(R Z1153 u55 55),Z2026,Z2947,(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z403,Z4042,Z403,Z403⟩,(R u32 Z1399 32),Z2233,Z3372⟩,⟨⟨Z777,(R Z4137 u56 56),Z777,Z777⟩,(R u32 Z1618 32),(R u63 Z2385 63),Z3637⟩,⟨(R u82 Z1008 82),(R u69 Z1882 69),Z2697,Z3848⟩,⟨(R Z1205 u56 56),Z2062,Z2990,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3972 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1259,(R (R Z2115 u73 73) u97 97),Z3113⟩,⟨⟨Z519,Z4079,Z519,Z519⟩,(R Z1470 u61 61),(R Z2300 u61 61),Z3489⟩,⟨⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z4157,(R (R (R Z826 u76 76) u79 79) u96 96),(R (R (R Z826 u76 76) u79 79) u96 96)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2483 u111 111),Z3716⟩,⟨Z1064,(R u98 Z1937 98),Z2761,Z3885⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3999,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u18 Z1305 18),(R u98 Z2157 98),(R u128 Z3216 128)⟩,⟨⟨Z628,Z4109,Z628,Z628⟩,(R u32 Z1503 32),Z2337,Z3546⟩,⟨Z922,(R (R Z1795 u67 67) u97 97),(R u98 (R u82 Z2586 82) 98),Z3764⟩,⟨(R u82 Z1113 82),Z1997,(R u128 Z2900 128),(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4028,(R u69 Z329 69),(R u69 Z329 69)⟩,(R Z1364 u59 59),(R Z2218 u111 111),Z3319⟩,⟨⟨Z717,Z4125,Z717,Z717⟩,(R Z1552 u96 96),Z2365,Z3602⟩,⟨Z970,(R u98 Z1838 98),(R (R Z2646 u119 119) u123 123),Z3810⟩,⟨(R Z1176 u95 95),Z2040,(R (R Z2960 u123 123) u125 125),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4046 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1404,Z2241,Z3412⟩,⟨⟨Z781,Z4141,Z781,Z781⟩,(R (R u32 Z1629 32) u64 64),(R u63 Z2394 63),Z3644⟩,⟨(R u82 Z1012 82),Z1892,Z2707,Z3860⟩,⟨Z1215,Z2067,Z2997,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3976 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1268,(R u34 Z2125 34),(R Z3121 u123 123)⟩,⟨⟨Z525,Z4091,Z525,Z525⟩,Z1479,Z2311,Z3496⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4161,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1754,Z2512,Z3724⟩,⟨Z1076,(R u98 Z1949 98),Z2781,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,(R u82 Z1322 82),Z2170,Z3222⟩,⟨⟨(R Z639 u5 5),Z4113,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u32 Z1512 32),Z2343,Z3560⟩,⟨Z935,(R u34 Z1801 34),Z2598,Z3784⟩,⟨(R u82 Z1121 82),(R (R Z2009 u111 111) u119 119),(R u128 Z2905 128),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z353,Z4032,Z353,Z353⟩,Z1375,(R (R Z2222 u111 111) u123 123),Z3325⟩,⟨⟨Z722,(R Z4129 u56 56),Z722,Z722⟩,(R u63 (R u32 Z1563 32) 63),Z2374,Z3616⟩,⟨(R u18 Z982 18),Z1854,(R Z2670 u56 56),Z3823⟩,⟨(R (R Z1180 u95 95) u119 119),Z2044,Z2966,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4053,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1412 32),Z2252,Z3439⟩,⟨⟨(R u32 Z785 32),(R Z4145 u56 56),(R u32 Z785 32),(R u32 Z785 32)⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2401 63),Z3668⟩,⟨Z1032,(R Z1899 u97 97),(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨(R Z1230 u96 96),Z2077,Z3017,(R Z3957 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z3980 u79 79),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R (R Z1286 u73 73) u81 81),(R u34 Z2134 34),Z3196⟩,⟨⟨Z536,Z4099,Z536,Z536⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3517⟩,⟨⟨(R u82 Z906 82),Z4165,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1766,(R (R Z2538 u81 81) u97 97),Z3741⟩,⟨(R u18 Z1083 18),Z1965,Z2788,Z3904⟩⟩,⟨⟨⟨Z308,Z4018,Z308,Z308⟩,(R u82 Z1332 82),(R Z2193 u59 59),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z654,Z4117,Z654,Z654⟩,(R u32 Z1516 32),Z2356,Z3575⟩,⟨Z941,(R u34 Z1812 34),(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨Z1132,Z2015,(R (R Z2933 u59 59) u61 61),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z399,Z4038,Z399,Z399⟩,(R (R Z1392 u95 95) u123 123),Z2228,Z3335⟩,⟨⟨Z747,Z4133,Z747,Z747⟩,(R u63 Z1572 63),Z2378,Z3620⟩,⟨(R u82 Z998 82),(R Z1875 u5 5),Z2680,Z3837⟩,⟨(R u32 Z1187 32),Z2052,Z2972,Z3941⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4057,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1429,(R Z2272 u76 76),Z3456⟩,⟨⟨(R u32 Z789 32),Z4149,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u34 Z1714 34),Z2450,Z3686⟩,⟨(R Z1048 u5 5),(R u34 Z1911 34),Z2736,Z3875⟩,⟨Z1239,Z2088,Z3087,(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z3969 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1251,Z2102,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z515,Z4062,Z515,Z515⟩,Z1455,Z2285,Z3465⟩,⟨⟨(R u32 Z796 32),(R Z4154 u56 56),(R u32 Z796 32),(R u32 Z796 32)⟩,(R u98 Z1739 98),(R u128 Z2473 128),Z3703⟩,⟨Z1058,(R u34 Z1924 34),(R (R Z2750 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3993,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u18 Z1299 18),(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,Z1500,Z2332,Z3540⟩,⟨(R u82 Z914 82),Z1780,(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨(R u82 Z1103 82),(R Z1984 u55 55),Z2805,Z3910⟩⟩,⟨⟨⟨Z319,Z4025,Z319,Z319⟩,Z1349,Z2205,(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨Z701,Z4122,Z701,Z701⟩,Z1535,Z2362,Z3591⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1829 98),(R (R Z2641 u119 119) u123 123),Z3801⟩,⟨(R Z1154 u55 55),Z2029,Z2948,(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z404,Z4043,Z404,Z404⟩,(R u32 Z1400 32),Z2235,Z3382⟩,⟨⟨Z778,Z4138,Z778,Z778⟩,(R u32 Z1620 32),(R u63 Z2388 63),Z3639⟩,⟨(R u82 Z1009 82),Z1886,Z2699,Z3849⟩,⟨Z1211,Z2063,Z2991,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3973 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1260,Z2117,(R u128 Z3114 128)⟩,⟨⟨Z520,Z4081,Z520,Z520⟩,(R Z1471 u61 61),(R Z2302 u61 61),Z3491⟩,⟨⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R Z4158 u56 56),(R (R (R Z828 u76 76) u79 79) u96 96),(R (R (R Z828 u76 76) u79 79) u96 96)⟩,Z1746,Z2488,Z3718⟩,⟨(R u69 Z1065 69),(R u98 Z1942 98),Z2762,Z3886⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4005,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u18 Z1306 18),(R u98 Z2160 98),(R u128 Z3217 128)⟩,⟨⟨Z630,(R Z4110 u56 56),Z630,Z630⟩,(R u32 Z1504 32),Z2339,Z3547⟩,⟨Z924,(R (R Z1796 u67 67) u97 97),(R u98 (R u82 Z2587 82) 98),Z3765⟩,⟨(R u82 Z1115 82),(R (R Z2005 u111 111) u119 119),Z2901,Z3915⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4029,(R u69 Z330 69),(R u69 Z330 69)⟩,(R Z1366 u59 59),(R (R Z2219 u111 111) u123 123),Z3321⟩,⟨⟨Z718,Z4126,Z718,Z718⟩,(R u63 (R u32 Z1557 32) 63),Z2368,Z3613⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),Z2647,Z3813⟩,⟨(R (R Z1177 u95 95) u119 119),Z2041,(R (R Z2961 u123 123) u125 125),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1406 32),Z2242,Z3424⟩,⟨⟨Z782,Z4142,Z782,Z782⟩,(R (R u32 Z1630 32) u64 64),(R u63 Z2396 63),Z3651⟩,⟨Z1023,(R u69 Z1893 69),Z2710,Z3861⟩,⟨Z1218,Z2070,Z2998,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R Z3977 u56 56) u79 79),(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1274,(R u34 Z2128 34),Z3177⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,Z1481,(R (R Z2323 u111 111) u125 125),Z3498⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4162 u56 56),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1763,Z2513,Z3733⟩,⟨(R u18 Z1077 18),Z1955,Z2782,Z3898⟩⟩,⟨⟨⟨Z300,Z4013,Z300,Z300⟩,(R u82 Z1323 82),Z2174,(R u63 Z3246 63)⟩,⟨⟨(R Z643 u5 5),Z4114,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1513 32),Z2345,Z3561⟩,⟨Z936,(R u34 Z1802 34),Z2610,Z3786⟩,⟨Z1126,(R (R Z2010 u111 111) u119 119),(R Z2908 u119 119),(R (R Z3919 u76 76) u79 79)⟩⟩,⟨⟨⟨Z362,Z4033,Z362,Z362⟩,Z1381,Z2223,Z3327⟩,⟨⟨Z726,Z4130,Z726,Z726⟩,(R u63 Z1568 63),Z2375,Z3617⟩,⟨(R u18 Z983 18),Z1855,(R Z2673 u56 56),Z3830⟩,⟨(R (R Z1181 u95 95) u119 119),Z2045,Z2968,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4054,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1413 32),Z2254,Z3445⟩,⟨⟨Z786,(R Z4146 u56 56),Z786,Z786⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2402 63),Z3670⟩,⟨Z1038,Z1905,(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨(R Z1234 u96 96),Z2080,Z3071,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3981,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1288,(R u34 Z2135 34),Z3197⟩,⟨⟨(R (R (R (R Z559 u67 67) u73 73) u76 76) u79 79),Z4101,(R (R (R (R Z559 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z559 u67 67) u73 73) u76 76) u79 79)⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3521⟩,⟨⟨(R u82 Z907 82),Z4166,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1768,(R (R Z2539 u81 81) u97 97),Z3745⟩,⟨(R u18 Z1087 18),Z1971,Z2795,Z3906⟩⟩,⟨⟨⟨Z309,Z4020,Z309,Z309⟩,(R u82 Z1334 82),(R Z2195 u59 59),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u69 Z664 69),Z4118,(R u69 Z664 69),(R u69 Z664 69)⟩,Z1525,Z2357,Z3578⟩,⟨Z948,(R u34 Z1813 34),(R (R Z2620 u55 55) u59 59),Z3793⟩,⟨Z1135,Z2016,(R (R Z2934 u59 59) u61 61),(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z400,Z4039,Z400,Z400⟩,(R (R Z1393 u95 95) u123 123),Z2229,Z3337⟩,⟨⟨Z748,Z4134,Z748,Z748⟩,(R u63 Z1573 63),Z2379,Z3632⟩,⟨(R u82 Z999 82),(R Z1877 u5 5),Z2681,Z3840⟩,⟨(R u32 Z1190 32),Z2055,Z2977,Z3944⟩⟩,⟨⟨⟨(R Z484 u2 2),Z4058,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1446 u76 76) u96 96),(R Z2274 u76 76),Z3460⟩,⟨⟨Z790,Z4150,Z790,Z790⟩,(R u34 Z1726 34),(R Z2456 u64 64),Z3688⟩,⟨Z1051,(R u34 Z1916 34),Z2745,Z3878⟩,⟨Z1242,Z2089,Z3091,(R Z3963 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z3970 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1254,(R (R Z2112 u73 73) u97 97),(R u128 Z3110 128)⟩,⟨⟨Z517,Z4063,Z517,Z517⟩,Z1464,(R Z2297 u61 61),Z3467⟩,⟨⟨(R u32 Z797 32),Z4155,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u98 Z1740 98),(R u128 Z2475 128),Z3704⟩,⟨(R u69 Z1059 69),(R u98 Z1932 98),(R (R Z2752 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z3995,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u18 Z1302 18),(R u98 Z2152 98),(R u128 Z3214 128)⟩,⟨⟨Z621,Z4107,Z621,Z621⟩,(R u32 Z1501 32),Z2333,Z3543⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1789,(R u98 (R u82 Z2577 82) 98),Z3762⟩,⟨(R u82 Z1107 82),Z1985,(R u128 Z2896 128),Z3912⟩⟩,⟨⟨⟨Z320,Z4026,Z320,Z320⟩,Z1355,Z2211,Z3317⟩,⟨⟨Z707,Z4123,Z707,Z707⟩,Z1536,Z2363,Z3595⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1836 98),(R (R Z2642 u119 119) u123 123),Z3803⟩,⟨(R Z1155 u55 55),(R Z2034 u56 56),Z2958,(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z405,Z4044,Z405,Z405⟩,(R u32 Z1401 32),Z2236,Z3385⟩,⟨⟨Z779,Z4139,Z779,Z779⟩,(R u32 Z1623 32),(R u63 Z2390 63),Z3641⟩,⟨(R u82 Z1010 82),(R u69 Z1887 69),Z2700,Z3854⟩,⟨Z1212,Z2064,Z2994,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3974 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1262,(R u34 Z2119 34),(R u128 Z3115 128)⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,(R Z1473 u61 61),Z2307,Z3493⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4159,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1751,Z2499,Z3719⟩,⟨(R u69 Z1069 69),(R u98 Z1943 98),(R Z2776 u56 56),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4007,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1316 82),(R u98 Z2161 98),(R u128 Z3218 128)⟩,⟨⟨Z631,Z4111,Z631,Z631⟩,Z1509,Z2341,Z3553⟩,⟨Z926,Z1799,Z2594,Z3773⟩,⟨(R u82 Z1119 82),(R Z2006 u111 111),(R u128 Z2903 128),Z3916⟩⟩,⟨⟨⟨Z336,(R Z4030 u56 56),Z336,Z336⟩,(R Z1367 u59 59),(R Z2220 u123 123),Z3323⟩,⟨⟨Z719,Z4127,Z719,Z719⟩,(R u63 (R u32 Z1560 32) 63),Z2370,Z3614⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),Z2655,Z3816⟩,⟨(R Z1178 u119 119),Z2042,(R (R Z2964 u123 123) u125 125),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4049,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1407 32),Z2243,Z3432⟩,⟨⟨(R u32 Z783 32),Z4143,(R u32 Z783 32),(R u32 Z783 32)⟩,(R (R u32 Z1631 32) u64 64),(R u63 Z2398 63),Z3661⟩,⟨Z1025,(R u69 Z1894 69),Z2719,Z3863⟩,⟨Z1224,Z2074,Z3001,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z3978 u79 79),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R (R Z1282 u73 73) u81 81),(R u34 Z2131 34),Z3194⟩,⟨⟨Z530,(R Z4095 u56 56),Z530,Z530⟩,Z1490,(R Z2324 u111 111),Z3500⟩,⟨⟨(R u18 Z891 18),(R Z4163 u56 56),(R u18 Z891 18),(R u18 Z891 18)⟩,Z1764,Z2525,Z3735⟩,⟨(R u18 Z1081 18),Z1958,Z2783,Z3901⟩⟩,⟨⟨⟨Z305,Z4015,Z305,Z305⟩,(R u82 Z1325 82),Z2185,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u69 Z652 69),Z4115,(R u69 Z652 69),(R u69 Z652 69)⟩,(R u32 Z1514 32),Z2351,Z3572⟩,⟨Z937,(R u34 Z1810 34),(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨Z1129,Z2011,Z2912,(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z363,Z4034,Z363,Z363⟩,(R (R Z1389 u95 95) u123 123),Z2224,Z3328⟩,⟨⟨Z729,Z4131,Z729,Z729⟩,(R u63 Z1569 63),Z2376,Z3618⟩,⟨(R u18 Z985 18),Z1860,Z2678,Z3833⟩,⟨Z1182,Z2046,Z2969,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4055,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1418,Z2255,Z3447⟩,⟨⟨(R u32 Z787 32),Z4147,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u34 (R u1 Z1668 1) 34),Z2435,Z3680⟩,⟨(R Z1044 u5 5),(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨Z1235,Z2083,Z3085,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3983,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u18 Z1290 18),(R u34 Z2137 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79),Z4103,(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79)⟩,(R (R Z1497 u95 95) u125 125),Z2329,Z3524⟩,⟨⟨(R u82 Z909 82),Z4167,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1769,(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R u18 Z1088 18),(R Z1979 u55 55),Z2800,Z3907⟩⟩,⟨⟨⟨Z310,Z4022,Z310,Z310⟩,Z1341,(R Z2196 u59 59),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z671,Z4119,Z671,Z671⟩,Z1532,Z2358,Z3579⟩,⟨Z950,(R u98 Z1826 98),Z2623,Z3794⟩,⟨Z1141,Z2018,(R (R Z2935 u59 59) u61 61),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z401,Z4040,Z401,Z401⟩,Z1394,Z2230,Z3339⟩,⟨⟨Z749,Z4135,Z749,Z749⟩,(R u32 Z1607 32),Z2380,Z3633⟩,⟨(R u82 Z1000 82),Z1880,Z2682,Z3841⟩,⟨(R u32 Z1196 32),Z2057,Z2978,Z3945⟩⟩,⟨⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z4059,(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,Z1447,(R Z2275 u76 76),Z3462⟩,⟨⟨(R u32 Z791 32),Z4151,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u34 (R Z1729 u2 2) 34),(R Z2458 u64 64),Z3692⟩,⟨(R u69 Z1052 69),(R u34 Z1917 34),(R (R Z2747 u119 119) u125 125),Z3879⟩,⟨Z1245,Z2091,(R (R Z3092 u59 59) u64 64),(R Z3964 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

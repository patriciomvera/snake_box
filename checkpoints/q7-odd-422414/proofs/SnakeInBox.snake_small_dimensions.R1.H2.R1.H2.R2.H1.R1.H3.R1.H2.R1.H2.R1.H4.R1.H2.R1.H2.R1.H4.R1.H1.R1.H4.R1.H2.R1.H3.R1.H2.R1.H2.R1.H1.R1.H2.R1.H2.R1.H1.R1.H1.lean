import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2208577 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128657893703776) (lf 155655) (lf 155655)) (lf 26941189333009) (lf 119311374647496) (lf 3309881)) (node (lf 3154239495) (lf 33539064504349) (lf 893029) (lf 3391851)) (node (lf 6107127827) (lf 15638012041) (lf 70926084153393) (lf 548888)) (node (lf 1482925) (lf 63228026200147) (lf 8658034785) (lf 16912449582))) (node (node (node (lf 4764917767) (lf 131957099724906) (lf 4764917767) (lf 4764917767)) (lf 63225878470707) (lf 120410617757850) (lf 3293509)) (node (lf 792721505079378060) (lf 1548449) (lf 1908841) (lf 3424627)) (node (lf 85837127663781805736280084) (lf 129207314800843) (lf 1666395641519685682) (lf 113260167282716)) (node (lf 3825606697) (lf 133605361344659) (lf 3391755) (lf 14362001466))) (node (node (lf 2885902347) (lf 16443154611) (lf 6510338127) (lf 3359063)) (node (lf 12013723795) (lf 1630279) (lf 1630362445917470794) (lf 3391869)) (node (lf 1288081172622131214) (lf 129756131049612) (lf 112434676557187076642734132) (lf 1335354)) (node (lf 58827831894059) (lf 14295916693) (lf 3473695) (lf 16241279043))) (node (node (lf 24740957921293) (lf 31339772813337) (lf 1843416) (lf 3473761)) (node (lf 3691175955) (lf 127007486173319) (lf 110016824881924623227781164) (lf 113259361976336)) (node (lf 319523) (lf 53331750412361) (lf 14020102025498824900700) (lf 1335416)) (node (lf 15906218155) (lf 118211594469526) (lf 3440943) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 11879686289) (lf 51133398278219) (lf 3473723)) (node (lf 113809185431691) (lf 68723570860061) (lf 57731273482279) (lf 3539307)) (node (lf 50031738707987) (lf 58829979639883) (lf 13577380161131920359472) (lf 15033171992)) (node (lf 56628003282983) (lf 63228026183699) (lf 3195139) (lf 14362001462))) (node (node (node (lf 10134610055) (lf 133057014022256) (lf 10134610055) (lf 10134610055)) (lf 98968060313746) (lf 53332555816989) (lf 3342663)) (node (lf 1812111379) (lf 103366442483872) (lf 66527500754985) (lf 3342709)) (node (lf 846764701413228684) (lf 981897982156300426) (lf 134156727894226) (lf 10469810204)) (node (lf 11879653543) (lf 1089990970819895442) (lf 3178773) (lf 15435874362))) (node (node (lf 9597722763) (lf 16443220149) (lf 778331) (lf 3490135)) (node (lf 14161436819) (lf 47834057990151) (lf 130307900334283) (lf 3383707)) (node (lf 2214830097) (lf 44535523106831) (lf 139104664330421) (lf 14362632278)) (node (lf 94569476931722) (lf 48934106587159) (lf 3195173) (lf 119860592590926))) (node (node (lf 95118293082253) (lf 66524279021593) (lf 15101264032) (lf 3162467)) (node (lf 5838659591) (lf 1035945575462789254) (lf 139104127639757) (lf 126453501706256)) (node (lf 1368227) (lf 53331750412305) (lf 139104664527037) (lf 475182)) (node (lf 15906218125) (lf 66526963769431) (lf 3178801) (lf 14362280022)))) (node (node (node (node (lf 89070240874630) (lf 16241279077) (lf 89070240874630) (lf 89070240874630)) (lf 132503030800529) (lf 12765570287955625000986) (lf 3244349)) (node (lf 26940249612303) (lf 16980091061) (lf 1612345848116068390) (lf 3375473)) (node (lf 85772310036618) (lf 99740291179273090748661770) (lf 16175169712) (lf 16107044888)) (node (lf 56628003266567) (lf 120410953392339) (lf 3326211) (lf 15435874358))) (node (node (node (lf 13355901063) (lf 138554706460786) (lf 13355901063) (lf 13355901063)) (lf 3825639475) (lf 68725987057749) (lf 3359055)) (node (lf 5570224147) (lf 811075) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 2214813711) (lf 5436448843) (lf 133605831098546) (lf 133051376877596)) (node (lf 12416524425) (lf 7852433491) (lf 3424537) (lf 983098))) (node (node (lf 11476787339) (lf 31339772796951) (lf 1843297) (lf 3490139)) (node (lf 117110136348821) (lf 98531217821732469624815622) (lf 129758144315562) (lf 3506559)) (node (lf 6509830161) (lf 12322848423588720590862) (lf 13872528070710125199448) (lf 15033720928)) (node (lf 4094009387) (lf 12617996333166656798742) (lf 3162407) (lf 128656685744206))) (node (node (lf 1171471) (lf 33539064487963) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 31338296188951) (lf 5973352521) (lf 139104396091565) (lf 9664659472)) (node (lf 434217) (lf 62127843418129) (lf 16980476092) (lf 14630469678)) (node (lf 25841409253391) (lf 53332287332377) (lf 3309875) (lf 126458467762266)))) (node (node (node (node (lf 4764803079) (lf 131956831289446) (lf 4764803079) (lf 4764803079)) (lf 32439284441139) (lf 14698561738) (lf 3178821)) (node (lf 97316511015053) (lf 139100905971869) (lf 127558852821158) (lf 3506545)) (node (lf 1286173) (lf 113813212455051) (lf 64329148555347) (lf 10940022812)) (node (lf 92370185240710) (lf 133604958691475) (lf 3514795) (lf 983094))) (node (node (lf 1138699) (lf 7852204085) (lf 68725987057693) (lf 3162451)) (node (lf 10403094675) (lf 1679561) (lf 132506789159081) (lf 3539321)) (node (lf 6375530511) (lf 7315628109) (lf 66528306159669) (lf 1335342)) (node (lf 32438747504683) (lf 6241820693) (lf 3391773) (lf 14630469699))) (node (node (lf 13624500363) (lf 1396146674501828630) (lf 106390194929471084095537232) (lf 3318163)) (node (lf 1677910023) (lf 127008023060679) (lf 62129722712109) (lf 10939924496)) (node (lf 10805813393) (lf 13893189774) (lf 13872528070709319761976) (lf 16107044899)) (node (lf 7315365933) (lf 118211661586583) (lf 3244331) (lf 138552290541646))) (node (node (lf 43433863553039) (lf 1414163272303001626) (lf 133056343859362) (lf 3211625)) (node (lf 3959660571) (lf 14564270279) (lf 1135039063399170220) (lf 1335320)) (node (lf 1384611) (lf 62128917192721) (lf 8658067577) (lf 15704342574)) (node (lf 1360112928808026126) (lf 66526963769369) (lf 3473719) (lf 14630715482))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131956428636256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695688745) (lf 123159866687688) (lf 3359035)) (node (lf 5301723143) (lf 68723570860085) (lf 958565) (lf 3441003)) (node (lf 3959644171) (lf 1663051) (lf 13577380161132188991568) (lf 13825064984)) (node (lf 98967590600866) (lf 63228026216531) (lf 8657969249) (lf 475190))) (node (node (node (lf 4765048839) (lf 133056611369066) (lf 4765048839) (lf 4765048839)) (lf 63225610002451) (lf 53332555817045) (lf 3342661)) (node (lf 792721505079378056) (lf 1515697) (lf 66528037642343) (lf 3178869)) (node (lf 103914654638235) (lf 120410416439435) (lf 1666395090623021106) (lf 117658213859356)) (node (lf 7046832169) (lf 1089990970954121427) (lf 3457291) (lf 14630469690))) (node (node (lf 5033385995) (lf 12685090997) (lf 794719) (lf 3408215)) (node (lf 14161207443) (lf 47834058006599) (lf 1630362445917470762) (lf 3416479)) (node (lf 1288081172219478030) (lf 1695823) (lf 139104664576213) (lf 13825064995)) (node (lf 58827026554891) (lf 16443449557) (lf 3490079) (lf 983107))) (node (node (lf 86321394720907) (lf 66524279136309) (lf 15101264032) (lf 3490145)) (node (lf 5838659603) (lf 127008023044231) (lf 139104396091627) (lf 117657408552976)) (node (lf 352291) (lf 62127843434569) (lf 14020102025498824900668) (lf 16912449571)) (node (lf 12685025453) (lf 1777753) (lf 3457327) (lf 128657222615126)))) (node (node (node (node (lf 1204363) (lf 15435874405) (lf 1204363) (lf 1204363)) (lf 16174686381) (lf 51133398278171) (lf 3506491)) (node (lf 113809185431687) (lf 11658617006051033448476) (lf 57731273252903) (lf 3244397)) (node (lf 50031738707979) (lf 50033081278475) (lf 132507057856689) (lf 827416)) (node (lf 56628540153895) (lf 102157552558725185994768402) (lf 3227907) (lf 14630469686))) (node (node (node (lf 11208351879) (lf 16107110512) (lf 11208351879) (lf 11208351879)) (lf 133052988022946) (lf 68725718605909) (lf 3162443)) (node (lf 3422724115) (lf 581699) (lf 66528037642313) (lf 3252619)) (node (lf 846763051944411276) (lf 1053955576194228362) (lf 134156727894194) (lf 126454307012636)) (node (lf 12416524455) (lf 1744981) (lf 3277077) (lf 15704342586))) (node (node (lf 10403029131) (lf 16443154581) (lf 6376054863) (lf 3359067)) (node (lf 1220629) (lf 56630151012359) (lf 130307900137643) (lf 3408255)) (node (lf 6509830173) (lf 52232104534087) (lf 138554908754100) (lf 14630469667)) (node (lf 1053936882281627786) (lf 47834326425623) (lf 3227941) (lf 123159127523406))) (node (node (lf 112710479126669) (lf 11511308765289616048152) (lf 1859683) (lf 3309923)) (node (lf 5838921751) (lf 1646665) (lf 139104127639725) (lf 128652524994576)) (node (lf 1400995) (lf 62127843434513) (lf 16980541676) (lf 548910)) (node (lf 26941189349415) (lf 53332287348761) (lf 3211569) (lf 138552827412566)))) (node (node (node (node (lf 1105927) (lf 983141) (lf 1105927) (lf 1105927)) (lf 16174686353) (lf 12765570287955624935450) (lf 3309885)) (node (lf 44533509398537) (lf 12684992669) (lf 1612345298024710182) (lf 3441009)) (node (lf 119857237680274) (lf 99740291233316286277107722) (lf 16175136944) (lf 16241279000)) (node (lf 88858040197222780681601030) (lf 133605092925651) (lf 3350935) (lf 15704342582))) (node (node (node (lf 13356032135) (lf 16912449656) (lf 13356032135) (lf 13356032135)) (lf 4094074931) (lf 53332555767837) (lf 3440975)) (node (lf 3422773267) (lf 630857) (lf 132506789404873) (lf 3449251)) (node (lf 2214780943) (lf 6241755211) (lf 2007157) (lf 10469965852)) (node (lf 15637881001) (lf 6241853525) (lf 3490073) (lf 16912449594))) (node (node (lf 13624270987) (lf 31339772698647) (lf 53332555800657) (lf 3539291)) (node (lf 116560313360530) (lf 118211393167559) (lf 129207784521898) (lf 3539327)) (node (lf 18143888220177) (lf 12322848423038629232654) (lf 13872528070710125199416) (lf 15436374118)) (node (lf 7315234859) (lf 12617996332616565440534) (lf 3211559) (lf 131955220676686))) (node (node (lf 25839664226315) (lf 33539064422427) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 84628054252200188107210772) (lf 7047094345) (lf 132507057627309) (lf 138548129792016)) (node (lf 827433) (lf 62128917192777) (lf 139104597409980) (lf 15033172014)) (node (lf 1360113478899417126) (lf 66526426865689) (lf 3359031) (lf 128657491050586)))) (node (node (node (node (lf 1543626759) (lf 133056342933606) (lf 1543626759) (lf 1543626759)) (lf 63225610018867) (lf 120410617757850) (lf 3195205)) (node (lf 97317584773263) (lf 139100905906333) (lf 1044962122311188646) (lf 3539313)) (node (lf 33537319477275) (lf 129207314784459) (lf 64329148424243) (lf 10469359644)) (node (lf 1384489) (lf 133605361377491) (lf 3547567) (lf 16912449590))) (node (node (lf 1812062219) (lf 7852236853) (lf 105181121517887267174711324) (lf 3277139)) (node (lf 12013707411) (lf 1745097) (lf 128108541313192) (lf 3187075)) (node (lf 1288047087359016974) (lf 15906480331) (lf 68727597867093) (lf 442403)) (node (lf 58827026571307) (lf 7852433429) (lf 3359007) (lf 15435874371))) (node (node (lf 7453250302387237781643) (lf 1396146674501730326) (lf 106390194929471084095537184) (lf 3375457)) (node (lf 3691192343) (lf 118210990497927) (lf 68726792478765) (lf 9664053264)) (node (lf 123705863938193) (lf 13893157006) (lf 2072701) (lf 16107462768)) (node (lf 11879686315) (lf 118761685926086) (lf 3309867) (lf 119861129461846))) (node (node (lf 3154239499) (lf 1414163272302936090) (lf 133056612294818) (lf 3309929)) (node (lf 6107144219) (lf 15638012103) (lf 1974385) (lf 376856)) (node (lf 1482915) (lf 1728595) (lf 8658067569) (lf 16107044910)) (node (lf 1450033) (lf 123709622509781) (lf 3506487) (lf 138553095848026))))) (node (node (node (node (node (lf 1138823) (lf 133055940280416) (lf 1138823) (lf 1138823)) (lf 62125695688721) (lf 123159866671304) (lf 3391803)) (node (lf 43433863536647) (lf 33539064438813) (lf 1892455) (lf 3457387)) (node (lf 6107127819) (lf 50033081294923) (lf 13577380161132188991536) (lf 14362001432)) (node (lf 1368103) (lf 50033618214931) (lf 3162371) (lf 548918))) (node (node (node (lf 79187223900077411688054791) (lf 15704457322) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3162439)) (node (lf 792721505079361672) (lf 1450145) (lf 62129454243913) (lf 3277173)) (node (lf 720662262378037388) (lf 129206509461643) (lf 134706483716307) (lf 119857237147676)) (node (lf 7046897705) (lf 981902380739747986) (lf 3457297) (lf 15033172026))) (node (node (lf 5033517067) (lf 12416622741) (lf 6376087639) (lf 3424599)) (node (lf 12013756563) (lf 56630151028807) (lf 1630362445917274154) (lf 3441021)) (node (lf 1318945) (lf 44535523139655) (lf 139104664576181) (lf 13825761358)) (node (lf 58827831861259) (lf 1098997070630109332) (lf 3522847) (lf 16912449603))) (node (node (lf 112709673787531) (lf 66524279136297) (lf 1843360) (lf 3514795)) (node (lf 47832446984211) (lf 963883583378350214) (lf 132507057873101) (lf 119856431841296)) (node (lf 417827) (lf 44535523123217) (lf 14020102025498824769596) (lf 16912769148)) (node (lf 15906250925) (lf 53332287348821) (lf 3506479) (lf 131955757547606)))) (node (node (node (node (lf 1335435) (lf 15704342629) (lf 1335435) (lf 1335435)) (lf 11879653521) (lf 51133398212635) (lf 3522875)) (node (lf 79174434898054) (lf 11658900734476825231388) (lf 1612345848116297798) (lf 3342701)) (node (lf 120407060603027) (lf 58829174300683) (lf 16175169768) (lf 15435874328)) (node (lf 30239724199943) (lf 102158438002440724053245970) (lf 3260675) (lf 15033172022))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 133052920774802) (lf 51133398294557) (lf 3244363)) (node (lf 1812127763) (lf 614467) (lf 66528037642281) (lf 3375481)) (node (lf 846764701413179532) (lf 1053962173263995018) (lf 134156727763122) (lf 128653330300956)) (node (lf 15637749927) (lf 5973385299) (lf 3211543) (lf 16107044922))) (node (node (lf 13624254603) (lf 9002857885867424759956) (lf 778327) (lf 3391835)) (node (lf 10182981059645553156114) (lf 98530627489893313900199942) (lf 129758144512202) (lf 3441023)) (node (lf 2214797329) (lf 12322848423588720623686) (lf 134706416484532) (lf 14631067738)) (node (lf 1417261) (lf 12617996333166656897094) (lf 3309861) (lf 13825253454))) (node (node (lf 918828891648401546) (lf 12416614568) (lf 63229100089443) (lf 3342691)) (node (lf 84023517546404981246148614) (lf 5436416071) (lf 130307900154029) (lf 131951059927056)) (node (lf 1466531) (lf 62128917192781) (lf 139104597409980) (lf 13825065006)) (node (lf 26941189349391) (lf 66526426882073) (lf 3244337) (lf 123159932829786)))) (node (node (node (node (lf 1006706695) (lf 16912449637) (lf 1006706695) (lf 1006706695)) (lf 1080961228892078224) (lf 12765570287405265141786) (lf 3350935)) (node (lf 82208726765350394861289480) (lf 16980091053) (lf 128108608643271) (lf 3457393)) (node (lf 119857237680266) (lf 120410416455883) (lf 132506990739632) (lf 983064)) (node (lf 88859811120682653817520134) (lf 133605361361107) (lf 3449251) (lf 16107044918))) (node (node (lf 13745036271623) (lf 7852171315) (lf 68725987057741) (lf 3457359)) (node (lf 5570256915) (lf 696393) (lf 132506789404841) (lf 3473785)) (node (lf 1812127759) (lf 7315497035) (lf 68727597867123) (lf 138548935098396)) (node (lf 15637749897) (lf 7852466261) (lf 3522841) (lf 13825065027))) (node (node (lf 11476885643) (lf 30239992635415) (lf 53332555735073) (lf 3244381)) (node (lf 1237015) (lf 127007486189767) (lf 1941613) (lf 9663873040)) (node (lf 53328528777241) (lf 113813078204559) (lf 13872528070710125068344) (lf 15704342563)) (node (lf 4094042157) (lf 119311441748167) (lf 3326247) (lf 133054732320846))) (node (node (lf 3154255887) (lf 32439015923739) (lf 133606435250403) (lf 3506535)) (node (lf 84628054252200188107210760) (lf 5436416009) (lf 1080994218401956012) (lf 10469212184)) (node (lf 434221) (lf 53331750363153) (lf 1056863) (lf 827438)) (node (lf 1360113478899417102) (lf 66526963769417) (lf 3408183) (lf 131956025983066)))) (node (node (node (node (lf 2617368583) (lf 15436021862) (lf 2617368583) (lf 2617368583)) (lf 63225878454323) (lf 14698561690) (lf 3227973)) (node (lf 720655664502898824) (lf 1548473) (lf 127558852591782) (lf 3359091)) (node (lf 51129237069845) (lf 120410282221707) (lf 1666395641519816786) (lf 10469425180)) (node (lf 3288670247) (lf 120410953375891) (lf 3383707) (lf 548922))) (node (node (lf 2885804043) (lf 12416622771) (lf 6510338139) (lf 3293523)) (node (lf 14161191059) (lf 1745101) (lf 131957033337000) (lf 3219847)) (node (lf 1288081172622163990) (lf 13758980237) (lf 68727597867061) (lf 1335350)) (node (lf 58827831877675) (lf 14564368595) (lf 3408159) (lf 15704342595))) (node (node (lf 1155085) (lf 1396146124410372118) (lf 106390194929471084095471648) (lf 3408225)) (node (lf 5838675991) (lf 127008023109831) (lf 68727060930637) (lf 9664118800)) (node (lf 15100813469) (lf 113813011087502) (lf 68727329366109) (lf 16241279011)) (node (lf 12684992683) (lf 118761685926038) (lf 3359023) (lf 123159664394326))) (node (node (lf 5301723147) (lf 1414162721943142426) (lf 827491) (lf 3342697)) (node (lf 50031738724379) (lf 13490512009) (lf 62129722695761) (lf 442392)) (node (lf 1417385) (lf 50033618231379) (lf 8658067553) (lf 16241279022)) (node (lf 26941189365777) (lf 123709622509769) (lf 3522871) (lf 15033213024))))) (node (node (node (node (node (lf 1204359) (lf 15033368672) (lf 1204359) (lf 1204359)) (lf 11216124826914660876304) (lf 1794139) (lf 3440955)) (node (lf 5301985295) (lf 68723570860077) (lf 57731273482311) (lf 3506539)) (node (lf 6107389979) (lf 58829040082955) (lf 13577380161132188794928) (lf 14630469656)) (node (lf 30239724216359) (lf 63227757748243) (lf 3187075) (lf 13825065014))) (node (node (node (lf 13355786375) (lf 138554169589866) (lf 13355786375) (lf 13355786375)) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3211591)) (node (lf 1204243) (lf 12685025441) (lf 66527500755017) (lf 3309941)) (node (lf 846764701413228692) (lf 129207314768011) (lf 134706483716275) (lf 123155772080156)) (node (lf 7046766601) (lf 1089988771796639890) (lf 3490065) (lf 827450))) (node (node (lf 80396297311661228071944203) (lf 16443187381) (lf 6376087631) (lf 3473751)) (node (lf 14161240211) (lf 56630687948871) (lf 1630361895557480490) (lf 3359103)) (node (lf 2214830105) (lf 44535523139599) (lf 134706483601589) (lf 14362001443)) (node (lf 90067113590792198824411146) (lf 1761367) (lf 3178789) (lf 117661569302606))) (node (node (lf 112710479093899) (lf 66524279136281) (lf 15101264032) (lf 3539297)) (node (lf 3691175943) (lf 1035941177416278150) (lf 132507057873069) (lf 123154966773776)) (node (lf 811043) (lf 62128917192783) (lf 14020102025498287898684) (lf 442414)) (node (lf 15906349229) (lf 53332287348809) (lf 3522863) (lf 133055269191766)))) (node (node (node (node (lf 1335443) (lf 16107044965) (lf 1335443) (lf 1335443)) (lf 16174686377) (lf 12765570287955625001034) (lf 3178813)) (node (lf 1187857) (lf 12685058205) (lf 1612345848116297766) (lf 3285391)) (node (lf 120407060603019) (lf 99739700883462732043010058) (lf 132506990739632) (lf 15704342552)) (node (lf 56628540203047) (lf 102158438020455122562727954) (lf 3293443) (lf 827446))) (node (node (node (lf 11208417415) (lf 16241328242) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 68725718605853) (lf 3342667)) (node (lf 3422740499) (lf 680003) (lf 108807456308923179341512744) (lf 3408249)) (node (lf 2214813719) (lf 1679437) (lf 1099011914909499570) (lf 131951865233436)) (node (lf 15637815465) (lf 6241820755) (lf 3375385) (lf 16241279034))) (node (node (lf 10403045515) (lf 31339772796967) (lf 778319) (lf 3440987)) (node (lf 99516339626131) (lf 98531217785703672605851654) (lf 129758144512170) (lf 3473791)) (node (lf 6509830169) (lf 12322848423588720623630) (lf 138554908508340) (lf 15033172003)) (node (lf 3288703019) (lf 12617996333166656897046) (lf 3326245) (lf 126457662455886))) (node (node (lf 918828892453707914) (lf 33539064487979) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 10134634630) (lf 7047028807) (lf 139104396091597) (lf 133050571571216)) (node (lf 1859747) (lf 53331750395921) (lf 16980541628) (lf 14362001454)) (node (lf 26941189316623) (lf 66526963769429) (lf 3162419) (lf 14630559834)))) (node (node (node (node (lf 2617319431) (lf 128658296356966) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 120410684874907) (lf 3547567)) (node (lf 82209907429036952849072140) (lf 16980091037) (lf 127558852821190) (lf 3482023)) (node (lf 119857170497674) (lf 129206509478091) (lf 1990771) (lf 16912449560)) (node (lf 127004935774343) (lf 120410819158163) (lf 3482023) (lf 16241279030))) (node (node (lf 109962438189190) (lf 4094107701) (lf 53332555702301) (lf 3490127)) (node (lf 5570453523) (lf 11953940565911115726914) (lf 128108608430249) (lf 3506553)) (node (lf 6375563279) (lf 6241787981) (lf 66528306159701) (lf 376867)) (node (lf 1400875) (lf 7852499029) (lf 3375389) (lf 14362001475))) (node (node (lf 13624369291) (lf 1396146674501828646) (lf 53332287299617) (lf 3342685)) (node (lf 1677910035) (lf 113812943986823) (lf 68727060930667) (lf 85771570872336)) (node (lf 53328528744465) (lf 13893189830) (lf 13872496542763149099064) (lf 15704809578)) (node (lf 7315267629) (lf 119311441748119) (lf 3162411) (lf 13825409102))) (node (node (lf 5301739535) (lf 1414163272303001642) (lf 128658297348258) (lf 3178857)) (node (lf 1269787) (lf 7047028745) (lf 1135037413930401964) (lf 286744)) (node (lf 10773348927599370633250) (lf 62127843385361) (lf 25636634718) (lf 15435874350)) (node (lf 1360113478899384334) (lf 53332287234073) (lf 3424567) (lf 133055537627226)))) (node (node (node (node (lf 4764852231) (lf 138553901154406) (lf 4764852231) (lf 4764852231)) (lf 32439284424723) (lf 14698496154) (lf 3260741)) (node (lf 792713258540826760) (lf 1548465) (lf 127008761233574) (lf 3391859)) (node (lf 51131384569877) (lf 129206375243915) (lf 1666395641519816754) (lf 10469457948)) (node (lf 3825541159) (lf 133605092909203) (lf 3424519) (lf 13825065018))) (node (node (lf 5033287691) (lf 12685058227) (lf 6510338135) (lf 3342675)) (node (lf 10403111059) (lf 14228750536) (lf 1925227) (lf 3375485)) (node (lf 1288081172622163982) (lf 15906480269) (lf 112434676543674628493180980) (lf 475171)) (node (lf 32438747488267) (lf 16443416787) (lf 3440927) (lf 16107044931))) (node (node (lf 15944059559947) (lf 1515577) (lf 106390194929471083827036192) (lf 3440993)) (node (lf 47832447000599) (lf 118211393151111) (lf 68727060930605) (lf 9664151568)) (node (lf 15100813457) (lf 53331750412365) (lf 68727329235005) (lf 983075)) (node (lf 11611234445) (lf 118761685827734) (lf 3408175) (lf 14362124374))) (node (node (lf 43433863536651) (lf 1548349) (lf 860261) (lf 3359083)) (node (lf 3959644179) (lf 15638143177) (lf 62129722695729) (lf 475160)) (node (lf 1482921) (lf 63227757764691) (lf 8658034801) (lf 983086)) (node (lf 62125695688749) (lf 123159866687700) (lf 3178809) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d637382050ee5 0x20de1b384410699 0x19ba41cc07503e9 0x1b242dd483b8d92) (w 0x20f635985e08b77 0x1ac241fc1070279 0x1acc34948418d66 0x41c3d246938d62)) (q (w 0x211623a84969087 0x1ab22eec6c90bb9 0x128c2a848478b76 0x1fc408387a89093) (w 0x21362dd865a9097 0x213e2ce86c70aed 0x196a428c6c90d59 0x1b2436348538d92))) (q (q (w 0x215e2bb865b10ab 0x20ec356485988be 0x128c424848d10b7 0x180e364860290bb) (w 0x124c42fc5970ce5 0x215642a86ac90c3 0x219642488638aee 0x1c12433c8510be5)) (q (w 0xc8420c486987f2 0x21b60d684bc90d7 0x1a42437c02906b5 0x166c2e248718d92) (w 0x169e33285a690e7 0x1c2243ac18f03e5 0x1b442bb487787da 0x15dc2cd86d290f3)))) (q (q (q (w 0x1a5c2e045c58b8a 0xb041ad487b8bc6 0x21fe16083cc90fb 0x107a440c107027d) (w 0x11243f64883809e 0x7040fa48858886 0x17be35d85ee910f 0x22260bb82250b8e)) (q (w 0x15e429e82830ac5 0x140c438866e9117 0x156434985048cdf 0x1a4e2bc84d70946) (w 0x502438c87b027d 0x8a2446c14f01b6 0x138c286488f847a 0x224e14b81289123))) (q (q (w 0x1afa44ac7490021 0x1994331459d8b3a 0x18d634b8634912f 0x199431b48998d9e) (w 0x17da44dc5e50c6f 0x1b2432545958b2a 0x181244fc65b113b 0x228e2de88a18d86)) (q (w 0x1afa3a6c74d0021 0x1d4400848a5913a 0x1d063a08010914f 0xadc454c5930c45) (w 0xb741ab48ab8b9e 0x22be3668576915b 0x178a458c315083d 0x2c08948b38b2e))))) (q (q (q (q (w 0x11343e34113822a 0x1b242f94115889e 0x22de433825a916b 0x17ea45cc21704f1) (w 0x170c12d88bb8b32 0x22fe3598644917b 0x230e1e888c18b7e 0x16fa462c6c90c81)) (q (w 0x166c34d48c78b2a 0x1cf4008469b8a12 0x178c34b86ce8e7b 0x23260fb85e38aee) (w 0x7dc465c59b0bcd 0x1e241f48798919b 0x1b0c36048cf8f1a 0x16662cc85c291a3))) (q (q (w 0xada3a4c7490305 0x1d940c148d38c32 0x5dc2c985ce8ecb 0x173e191841e8b27) (w 0x17d246ac0c50021 0x11d426748d79142 0x236e364863091b3 0x1b0c32648dd8cb6)) (q (w 0x2386463813a91bf 0xd6a471c2dd06b5 0x18d42e048e585a6 0x15f42bc880691cf) (w 0x15fc2c1880691d3 0x1e342c0879891d7 0x17de41e85f691db 0x23241ec44d0edd)))) (q (q (q (w 0x23be1ad835700a6 0x1f6a478c44f0ed9 0x1062479c44d0892 0x11243fc48f58646) (w 0x23e6251849091ef 0x1fa247dc44f0fad 0x1ce400848fd889a 0x1d163a2801091ff)) (q (w 0x240622684430fb9 0x2002481c4430ffd 0x2416221880508da 0x20723a8c4430ea1) (w 0x502483c7ff0b02 0x144a484c1f710f6 0x1caa485c1a9035a 0x1b42486c7a901f2))) (q (q (w 0x170e2e186d18cca 0x20aa487c5c50281 0x23ae47588030b02 0x1a52488c2ff0a25) (w 0xfa43bf45978b2e 0x134248ac76f1227 0x19fa48bc1dd03ce 0x2466356867f8d92)) (q (w 0x9ea48dc2e106b5 0x9b248ec2890382 0x1a8248fc17d0302 0x248e30389218d66) (w 0xd6a492c6c90d39 0x63c3f8492785be 0xe4415f49298f16 0x16762ce869c9257)))))) (q (q (q (q (q (w 0x1aba34ec6ad0ab1 0x24b62a9856111a2 0x16122fbc5f703f1 0xc2e3892f8d76) (w 0x6ec0e1893182ee 0x70e25085528377 0x1552499c5370aa9 0x1b0c34f493587f2)) (q (w 0x24de49286ac8d3f 0xa49cc1c103f1 0x14822c2c5870b0a 0x219c2ac45878a6a) (w 0x1b0c2ef486784b6 0x1dfa302c6051277 0x72249ec7b10382 0x88413e493f80a2))) (q (q (w 0x250e0c781f89283 0x24d22cdc59b0c19 0x63c249460d84ce 0x11e60b78478926b) (w 0xd724a2c6030d7d 0x14c26949478642 0x128c34e494980a2 0x252e25185588d3b)) (q (w 0x1f2a4a6c4e3099d 0xc844a7c443089e 0x14cc2b54951910a 0x2556133870292a7) (w 0x1c124abc4e30ad5 0x110c384495984ce 0x2576221878c92b7 0x424afc2210a45)))) (q (q (q (w 0xf0c2a647518ea2 0x36c470825892c3 0x13544a948e184ce 0x110c3b949638a3a) (w 0x259e299856e92cb 0x1a124b4c4431001 0x25ae30486858d2e 0x1e940e08941098e)) (q (w 0x9242b5496d900a 0x88413c496f8ae2 0x25ce0e084c492e3 0x130a4bac6c30d01) (w 0x15c24b5c27b12d6 0x1acc341497789aa 0x166c13b46a18d42 0x1a0649d868092f3))) (q (q (w 0x143249dc4c703ea 0x1aec31c497b89aa 0x18aa4bec6190c73 0xc3c30c862b8d76) (w 0x12842ac497f856e 0x252e2ba894a9303 0xd6a4c1c8c50d21 0xfec15f498585aa)) (q (w 0x261e1f083dd05a6 0xafc4c4c3bd08c1 0x26361cd84209317 0xd624c7c6b30ce1) (w 0xcc1f0404f809e 0xbe41ee4991805e 0x214642886309327 0x12ea4cac315057d))))) (q (q (q (q (w 0x265e2868511035e 0x26661fd83fd057d 0x11824cdc2df07c1 0x233435c499d87aa) (w 0x267e46b8258919b 0x12624b1c9630981 0x23344a549a18332 0x1a6c2f348cd831e)) (q (w 0x1a6e37c80108bcf 0x1be64a08221133d 0xadc001892f0c31 0x86410f8930925f) (w 0x5e60bc8010933f 0x5da466c2051199 0xf0c2b548ab9156 0x1db4225876e9347))) (q (q (w 0x1dbc22287708897 0x1db42208772934b 0x1a663328698934f 0x10724d4c39b07b9) (w 0xc841ab49ab872a 0x264e4c983e0935b 0x26be3b380750db9 0x4f24d8c0c50221)) (q (w 0x16f24d9c44d01ba 0x57c23249b58d86 0x15dc42a8554936f 0x116a4ddc5351373) (w 0x237c36549bd90ae 0x27062bb840f137f 0x270e21e857d084e 0xc16182830b125d)))) (q (q (q (w 0x9ea4e2c4750a51 0x15c19549c79146 0x5024e4c41d0832 0x148a4e5c259118e) (w 0x15424e6c4c704ea 0x125c29484a10a66 0x2746107850e939f 0xd9c1a788dd08b1)) (q (w 0x275626b84c093a7 0x9e01382fd006d 0x24ba17ec9b50c99 0x15da4dac38506fa) (w 0x276634b89d78d9e 0x128428949db8ce6 0xc2407d841293bb 0x2786426845e93bf))) (q (q (w 0x1dc1b489e3827e 0x279e07c813c93cb 0x26cc06e83eb1185 0x1b540a486f49187) (w 0x27ae16e83e093d3 0x23ba4f6c4270825 0x13a4f7c35b0056 0x227c22d404f80ae)) (q (w 0x170c09f489f8822 0x185431745c38aee 0x27c600183110b22 0x198a4f9c4e90999) (w 0xdcc28146998d32 0x139c25e49f5894a 0x1bea4fbc5470306 0x23741a649f9829e))))))) (q (q (q (q (q (q (w 0x22ec32449fb88be 0x231c12c48bb84b2 0x1e024ffc13d13fb 0x15e4500c77b09c6) (w 0x23040a04a038afe 0x278409e4a05879e 0x281e1b3850293c3 0x117a504c4b50931)) (q (w 0x55c37d4a0b86c2 0x11cc24641578db6 0x4ac38d4a0d8cd6 0x15842b1842f04fe) (w 0x15dc36886488257 0x171441f46d187a2 0x28463658576941f 0x1da2509c4391379))) (q (q (w 0x109c4de4a15941e 0x286606e86fa942f 0x1b2a50dc3f90df5 0x15842bb86c10d86) (w 0x150c3c084270d97 0x188c15b4a1d8a66 0x3c607886fa8c47 0x190c2aa845b07a2)) (q (w 0x1b0436186af0cba 0x150c3c084270ac2 0xd9c5004a1f8a66 0x280622d845f084e) (w 0x1bea510c6bf0ac5 0x65c5044a2387da 0x12620cbc18309f2 0x5f44fb84970066)))) (q (q (q (w 0x14a42a38543032e 0x4f20cbc2bd08ea 0x276c2464a098b8a 0x1dec512c4a313b7) (w 0x1abc30686fa944f 0x109c2b086c10d86 0x1e04299876709aa 0x11843b94a298a86)) (q (w 0x28a61e18a291457 0x128c246885b0ab1 0x17ca516c7770ef6 0x53c12c845b10a6) (w 0x1e0421385f381b6 0xf841608a2d09c6 0x214e133843d042e 0x214c517c0c101dd))) (q (q (w 0x14b43b383e30df6 0x214e514852908d6 0x54436d808906b1 0xf7406a843d142a) (w 0x214c1ee80c10022 0x1ce43bf8a290a5a 0x19bc24648538ee2 0x1dcc51789868cdf)) (q (w 0x1dfc514852d10a6 0x1bea429c771057a 0x1a524c3c76704ce 0x285628189d993b2) (w 0x214e42982e906ad 0xf6c1e18a2f0a59 0xd9c3374a2987c2 0x1994324466f8946))))) (q (q (q (q (w 0x1b4607586d0945f 0xb1c2238a318ece 0x1dda519c7770eda 0x28cc3b74a27944e) (w 0x1dc442982e71452 0x28a43b7877f1446 0x722429c85305ce 0x1b4a514c2290016)) (q (w 0x15dc13e8a358b36 0x214e20c8852946f 0xb9c06083250021 0x97251cc3db07ba) (w 0x1d9c50f848b0796 0x17d43258551081e 0x1afc36186c90d5e 0x135421385610d82))) (q (q (w 0x14c410b85330606 0x14a42a187810efe 0x21943bd448b8992 0xf0c2458a2a9477) (w 0x132429487710eee 0x1dbc3bf89a51446 0xc9c46a841c8917 0x14c41e18a390916)) (q (w 0x214c26487390a52 0x17f630b85fc8917 0x214e2bb82590da6 0xf7206fc0df04ce) (w 0x17ca018c3db0062 0x1dfc37d876704ce 0xaf44cc8773084e 0xc41e1852d042e)))) (q (q (q (w 0x26643b983e3087a 0xd5a2f9c2bd0062 0xf0c2304a3d8582 0xd640168356947f) (w 0x290e42b84589483 0x17cc3b78a411465 0x1dfa519c48b0ee2 0x122c2f9876f1446)) (q (w 0xd722f9c7711466 0x28ce4cd82df0052 0x8a2522c2670ecd 0x291e39c856f047e) (w 0x122c2a1852d000e 0x8a22f9c5f30f02 0x14a429885470e72 0x1c2f98a498992))) (q (q (w 0x1c52484190916 0x1a6422c448b8916 0x51423245f38a06 0x26864fb89a08d33) (w 0x1ce41ee80c10451 0x14a429883c30a8e 0x26824fbc48b08ea 0x9724d0c47502fa)) (q (w 0x245450f4a498bfa 0x125c16084610ee6 0x268427c8183096a 0x1dc44fb876f134a) (w 0x1ce40cb82bd09aa 0x150c3bf83c30a8e 0x268624584750a52 0x26ac20c805711a9)))))) (q (q (q (q (q (w 0x11d40cb85311342 0x1dfa0cbc7390916 0x65e0cb848b9406 0xb9e01882e707b5) (w 0x5140fd80a10db5 0x1b2a048c0710122 0x1e042bd85290a66 0xb04512877e8143)) (q (w 0x1ddc3bd857b06ae 0x26861f183da91ab 0x128c33785f30582 0x23543b683670efe) (w 0x23563bb877b0af6 0x27de1ab8a4105d1 0x1db4163866f0efd 0x15ec46a876f13ee))) (q (q (w 0x4fa337c7770ef6 0xde40a8845d109a 0x4404486db020e 0x1ce41ac8a4100e2) (w 0x19ba426c769087a 0x2842358427087a 0x13943bd833b09aa 0x13a43c08427087a)) (q (w 0x15da050c197057e 0x1a5c367866f8892 0x1dfc251848d0ce6 0x1ce449f84d308d6) (w 0x118246ac7770ef6 0xb0446a4a1f87c6 0x1dec2bd835706b2 0xb1c51848d58f02)))) (q (q (q (w 0x28c6120854e944b 0x1b6a512ca250edd 0x1a44281836b136e 0x292e2bb86c70d92) (w 0x1dec2bd877f0946 0x1db422387810eee 0x13b4050877311aa 0xafc19d84e909ca)) (q (w 0x722050c4d5032e 0x10643b848d580aa 0xafc19d80a1149b 0x90451440a1832e) (w 0x11d4294853109a6 0xafc19d84ed0142 0x2132050c739032e 0x109c2c189f7073e))) (q (q (w 0x65e05084e90f02 0x1db41b38a1b0be5 0x160c21e84d5032e 0x109c3bb877f0946) (w 0x1dec3b984e90f02 0x140c4c183cc832f 0x17ce2c18367058e 0x15641e780f108bd)) (q (w 0x1a5c35a86470cc2 0x1db2330c5030d2a 0x1dbc48a85f313ee 0x128c0cb82bf0726) (w 0xdec26a877b0efe 0x1dcc21e87770142 0x46c093871a832f 0x10440a2827f01ee))))) (q (q (q (q (w 0x1afc3278a010ace 0x191436486b30cb6 0x1db416383cd0c82 0xf043b7891513ee) (w 0xafc2be84270726 0x65c27184e50f02 0x1ddc050837b09aa 0x14fa08dc773087a)) (q (w 0x11cc42e8a2d0472 0xd6c33586a70582 0x1b6c310808b0cb2 0xdcc1bc836d056e) (w 0x1ddc3ba87370ed6 0x270c330877b0b06 0x17cc3b683250022 0x160c3bf89150946))) (q (q (w 0x12fc28b87390ef6 0xc0c21e837b09aa 0xe4c3b783990756 0x1ddc050833b057e) (w 0x440458156832f 0xb1c3b6832506b6 0x245422d83cd0582 0x1b24361865b0c86)) (q (w 0x109c207864b0c9a 0x65c27187810afa 0xafc1cc83930ede 0x10f408d83030676) (w 0x1ddc050837b0e72 0x2441a8411b8ee6 0x1a44319845f0a0e 0x191436486b30cb6)))) (q (q (q (w 0xd9c21f83cd0c82 0x3ac09e40919226 0xb1c1bd809082af 0xcec19f89f70eda) (w 0x1dcc27487810afa 0xe5415f84e50ef6 0x46c3b8839b0ede 0x24626a87770142)) (q (w 0x292a08dc99d06ad 0x1dc408d876d088e 0x1ddc3bd84a30736 0x19a435d86188237) (w 0x14ec2398197856e 0x140c424848d06c6 0x199434886ad0cea 0xf3432086490d92))) (q (q (w 0x112c51182c70946 0x46c3b789f70eda 0xcbc19d84e90f02 0x145c3ba87370ed6) (w 0x2841bd84d5097e 0x1dfc3bd8a030122 0x284048898b0eee 0x46c272898a8237)) (q (w 0x1c6a048c0a10122 0x46e0a2814b024a 0x14fc31086590d4d 0x128c2464125856e) (w 0xf0645f83ce86c7 0x107a2f9c1c909a5 0xcec27684d311aa 0x1dc423a8395057e)))))))) (q (q (q (q (q (q (q (w 0x186630e82b689db 0x116c20880f70235 0x1b0c364865d0c96 0x92c2b086c10d7e) (w 0x109c21e85330a9e 0xd9c521411b8f02 0xe94456876d0c3b 0xdec08d852b0192)) (q (w 0x109c23a843d080e 0x13a419f8a1b0f02 0x28426a82bf0676 0x46e3bf877b0122) (w 0xcc008832505c9 0x12f426984970932 0x662319c17d03c2 0x12f424b849905c2))) (q (q (w 0x19140bf82288c8b 0x126401982e48c8b 0x192e2508649892e 0xf32322c4750c89) (w 0x1a5416086970c8e 0x12f40d68503093e 0x1db41b386490942 0x1dbc48a852b0c8a)) (q (w 0x46c1cc8393077e 0x2841bd84d50e72 0x10f43bd809108ea 0x125c436849e8237) (w 0x14ac299812a8c8b 0x31c06480bd0f02 0xafc1d284e9067e 0x24423a80a109aa)))) (q (q (q (w 0x46c276412b880e 0x46e04880a10e72 0xf32323c99d0141 0x1b043618643143e) (w 0xb04050837b0256 0x191c20389a50ede 0x11d4322811b0ee6 0x291c27c412b8122)) (q (w 0xe641df86330a56 0x28439c812b057a 0x191408d87730c8e 0x1ce4276809108ea) (w 0xd6208dc0910142 0x4419284d3127e 0xac1ad412b88ea 0x4ac170849f09db))) (q (q (w 0xca42f9412b88ea 0xb940cc849e8be7 0x192425a85f3000a 0x1ce409545f388ea) (w 0xe541c985f309ce 0x139c27282bf0732 0x24405087390236 0x41c13e40918916)) (q (w 0x14602883588143 0x27e44de411b89a2 0xe6618d84188257 0xc5c4fb448b8ee2) (w 0x196450645f3857e 0xc4da858f094a 0xf4418583850036 0x190441b8351079a))))) (q (q (q (q (w 0x199436486750c62 0x10fc22c86630cb6 0x1b6a1c2c367058e 0x10fe1b5846502b6) (w 0xada252c1070825 0x19bc52646218c42 0x123433986970d9e 0x13341ab846b0582)) (q (w 0x1dec251857f062e 0x21542ac46318eee 0x14a2319c2670cde 0x1234320c53308d6) (w 0x1acc35686711092 0x15fc36386cd0d92 0x28c429846438946 0x190c2bb46478a52))) (q (q (w 0x1dec321c77f0afe 0x22a42ea464d8eee 0x14ec1348193056e 0x19c44248559091e) (w 0x1b3436486b30d5a 0x1dac319866f0d8e 0x128c2bf87750e6e 0x156c323846b0efe)) (q (w 0x198643185588bab 0x193416282cb0ba9 0x122c3bb877b088e 0x1db417383e30df6) (w 0xafc19780910c62 0xb1c4ed42c58efe 0x15fc22285f30eda 0x1ddc3bd877f0946)))) (q (q (q (w 0x1dbc2ad864708d6 0xb1615f848b058a 0xd041ac80490391 0x12618b84d1122e) (w 0x111c1f188630aa1 0x14cc024876d05ce 0x24439c856b0ae2 0x1dfc251857f057e)) (q (w 0xb143c087770ef6 0x1dfc51186428093 0x17cc3b682c70ede 0x1dc4024876f134a) (w 0x1dec15f87770732 0x12404889968093 0xb1608387688093 0x1b6a165c97d056d))) (q (q (w 0x2843b444458426 0x1d9a245c217036e 0x128428645d584b2 0x18c633286508be7) (w 0x962321ca350aed 0x28e4266464d81d6 0x144451d46638062 0x133c19281c903b6)) (q (w 0x1ddc3bf8739099a 0x109c26e83848cdf 0x19c64cb877a870b 0x19bc3b68a1d070a) (w 0x149c331876f122a 0x1dd439c87370ed6 0x1ddc04884bf0a2e 0x150c3c083c30a66)))))) (q (q (q (q (q (w 0x265c51343858092 0x149e3bf83db0582 0x265c331ca3b0eed 0x1dfc0488527122a) (w 0x11ac02483c30a66 0x21221c2c3850a62 0xb1c338883710a2 0x1db4173876f122a)) (q (w 0x1dc420c83030642 0x1ddc3bf8091070a 0xe1602483c30a66 0x28aa293c86b0ee1) (w 0xe1602483c3070a 0x28aa337c4490ee1 0x1241e183850886 0x53c50b8526870b))) (q (q (w 0x117c1b386708a4f 0x15dc36386c90cb6 0x1bec293876d029e 0x1e041f183fb0ee6) (w 0x2441c280490ad6 0x1bec06f87668a4f 0x19ce296821701bf 0x1dfc1c285270ede)) (q (w 0x1dbc06f877e8a4f 0x1a5607e876881bf 0x1dbc1c286730efd 0x190e32182788ce7) (w 0x30451c811b0021 0x19cc1ee803105ce 0xe1429680910e72 0xfec17343858a4e)))) (q (q (q (w 0x19ba293c9a70896 0x1241c2852710d6 0x133402c8328870b 0x150c2b54527899e) (w 0x1b062bc87810ce7 0x109c363c56b0f01 0x1dfc36083848d93 0x1042024c0910092)) (q (w 0x7221c2c577137e 0x28fc29446c183ba 0x1b342b886468d9b 0x1334366c0590d82) (w 0x24402488d908ea 0x9f43b446cf8e72 0x85c0db89ab01ee 0x24542508550909b))) (q (q (w 0x2132324c77f0c92 0x192435886b30c0e 0x26ac06280110062 0xf0c29885330e72) (w 0xaf402c83290a52 0x41c4f646b18ee6 0x1da430586650ca2 0xf6a245c43d0916)) (q (w 0x122c3b8465185ba 0x150c3c086b10642 0xc0c294853111b2 0x1240488475099a) (w 0x1e02358c6cf0ee6 0xc6c3b885710916 0x1b3c3b986b1057e 0x133402c86c10606))))) (q (q (q (q (w 0x12446c84750a62 0x1b32245c7390122 0x16043bf46b18e72 0x1ac4366c7730d83) (w 0x11d446c84cd0916 0x15da024c0910092 0x1dc09f448b9132 0x1b3e13d87688d63)) (q (w 0x12239cc57f0efd 0x5bc23b484d9316 0x6660b4819888ef 0x72223dc16f08f5) (w 0x5ac0e541c982d6 0x8b60b6822c8397 0x8a2115c16d0455 0x5b4447422982da))) (q (q (w 0x21262bf884890a3 0x14fa257c47f095d 0xaac168453f8906 0xc4e156831285a3) (w 0xc3a188c2ad0621 0x11fc258430f855a 0x150624185408963 0x892113c165044d)) (q (w 0x5840c9422582ca 0x138624084e08327 0xe2a1c7c2af071d 0xabc1c6438b855e) (w 0x71e0b181c6871b 0xb3a0cac1610329 0xaac16642cf8556 0x11c60b38470859b)))) (q (q (q (w 0x11ca237c16708dd 0x110c446447382ce 0x18362c0860c90ab 0x27b241fc449107d) (w 0x15fc42e4863887a 0x21b64ac87e890bb 0x24fa444c1651111 0x160c4e9488d82d6)) (q (w 0x226615689f0911f 0xc120ddc1630375 0x11044fd4305855a 0x235622789e49153) (w 0x230a49fc43d142d 0xabc4da48c38886 0x260e22189e092fb 0x20fa44fc43d113d))) (q (q (w 0x163c001499d829a 0x16462c880028b1f 0xa2c4c5890005 0x1634001458b8b16) (w 0x962cf80248007 0x11a2c6c5a3008d 0x171c0bb40478b42 0x16862e481768b3f)) (q (w 0x5da2d1c5cb02ed 0x186c15b41778b9a 0xade30f82b68b8f 0x16e22bbc6d30aed) (w 0x1b0c02345b98d86 0x16c635985b0808f 0x1692012c6b30049 0x1a5c2c645a58d2e))))))) (q (q (q (q (q (q (w 0x16ce33285b28b1b 0x19a22dac6170b69 0x1aec31245c98d76 0x173635d85d08b97) (w 0x16222e8c6bb0bad 0x1af42d045898d7a 0x171e35e85c68b43 0x168a2c5c6ab0b15)) (q (w 0x1aac30c45a38d56 0xe34780028baf 0x18f215bc68f056d 0x19642c746178cb2) (w 0x186632c86208b1f 0x422c8c6150b21 0x5ec008416982d2 0x5be0b7801082f7))) (q (q (w 0x420b5c16b0021 0x1d4c008416d82da 0x186e3ad80108c2b 0x4230fc7190021) (w 0x1d5c00846218ec2 0x4636c80108c4b 0x60a004c0090305 0x3c0c1400d801a)) (q (w 0x60e1588470801f 0x11ca237c2b108dd 0x11f40c144718562 0x11be23e846e8307) (w 0x55a238c47d08e1 0x11044474157889a 0x18f60a888d488e7 0x230a32cc57d127d)))) (q (q (q (w 0x11343684665829e 0x1a3e39c86708cd3 0x19c234bca450ab1 0x22bc42086970946) (w 0x1ddc1f1877f0df6 0x19c6224809108c2 0x19c234bc2a508cd 0x19c63b880910d1e)) (q (w 0x1540e481df0681 0x19c418d84d1083e 0x8a20efc84d0122 0xa9428843418302) (w 0x10041ea86450ce3 0x262c15e846108ca 0x77c04884750092 0x1a3e338877a83bf))) (q (q (w 0x7940be84bb0a25 0x11dc29446ab89ee 0x1ace15f8a3f03be 0x1e0435dc2a10add) (w 0x57438d46bd8af2 0xafc4c486b28d87 0x34004816c8d67 0x261c06d88528da3)) (q (w 0x1bec22482170ece 0x1dc40ef84770a56 0x13bc2b546d38efe 0x15e42bf87810ef6) (w 0x1b4e35986d30efe 0x22aa36cc4ef132d 0x155238cc4a70952 0xf8c42786ad130e))))) (q (q (q (q (w 0x14cc3b884490efe 0xf3a369c4610da6 0x1d4e43c8a2f01ba 0x1b643bd47578df6) (w 0x1dfc2bc857f0f02 0x163c2f8475b8d66 0x1b4e3ad86d28ec3 0x442426c31911fd)) (q (w 0x31432385710246 0x16644d9488f8a62 0x235637d88c390f2 0xc7419d888f08c9) (w 0xaf423b841d0832 0x24fe18a89f6911f 0xf8c37d87530896 0xdec1cd876f08c2))) (q (q (w 0x1acc36981df111e 0xefc29846b38eb6 0x15e43bf46d38a56 0x1d6e2a187810ea7) (w 0xd4c447c8e7027d 0x1c6c03b80fb1317 0x5140af815d0db6 0xcb6029832c934f)) (q (w 0x71a4dac35b06ae 0xc407749bf8212 0xfec06f40ef87ba 0x28fc296821708c2) (w 0x79427b40df857e 0x11924e1c50d0a26 0x1a144eb49d38542 0x276e3bc877b13aa)))) (q (q (q (w 0x8a24f0c15d0221 0x26fc2c249e5847e 0xce430c88d30bb6 0xf416482c303a6) (w 0x1304263840f082a 0x1a14318834f069a 0x1dd44eb88790c6a 0x176e18487370ed6)) (q (w 0x15bc4dfc1e709e9 0x262406f49ed8ad6 0x27243b840df857e 0x1db422584470726) (w 0x2626328883c8897 0x26961ca83931349 0x26244f8c3fb1079 0x77c06f844b134a))) (q (q (w 0x164206fc2bf0d66 0x2626074844b81c6 0x229420949a58282 0xa2421780fd0ace) (w 0x27ee1608644914b 0x280616482c3125d 0x13024efc42f13bd 0x11ac3254a0388d6)) (q (w 0x60c2c8866c8c97 0x56e0ad8464941b 0xc24452c8a50ed1 0x122c03b834e942f) (w 0x1c6c21f815b0db6 0x1dec26b8309142e 0x1d9a21fc1df0ef2 0x574232448b8cd2)))))) (q (q (q (q (q (w 0x1dbc160848a942f 0x1b0a245c8ad06ae 0x122c1818465114a 0xf8c359843f0eda) (w 0x1de43bd84d708c2 0xdec43f443f83be 0xc24456876c8917 0xa94232487f8606)) (q (w 0x144a50ec513114b 0x12844ce8445888a 0x36c43c86330b32 0x1dfc37d87670ed2) (w 0x10fe230843f07c6 0x34007800911fd 0x26761bd852c8c67 0xaf4514c40108c1))) (q (q (w 0x223c1a74a2d81be 0x15c2447c07706d6 0x22b419d8a318542 0x28e62778a30946b) (w 0x1db44478a3b8ef6 0x1b6c38d80fb146a 0x51443f89b702ba 0x1acc0ef877908ca)) (q (w 0x28b406f843f0f02 0x1c6c07d89b283bf 0x10fe0a2815d0df6 0xf02359c14d111d) (w 0xf3a1e0c5bf07da 0x1acc347487f9432 0xc0c18a833b0eda 0xe6c20e841901ee)))) (q (q (q (w 0x26dc36d86fb0802 0x1a3e2308465057a 0x1dea359c2e311fd 0x1a3c3b8488f8a1a) (w 0x10720efc0df03be 0xb8c1f0468f86f6 0x106418a88f0945b 0x77c337883d0736)) (q (w 0x1af423240df81be 0x37c15f875b0efe 0x15fc51d878083bf 0x77c232877f0af2) (w 0xbf420840df81be 0x51437d80fb1366 0xbf60ae846283bf 0x27fa35ec3bf0add))) (q (q (w 0x261c3b480db0442 0x1a540a286fb0ece 0x1dfc23186c308c6 0x13e234ac0df0efa) (w 0xf7a27cc4d303c2 0x3741e046c381aa 0xf0637d8383087e 0x12ac25681d51155)) (q (w 0x140c28385631116 0x22ea21fc6910d7e 0x1da41e782670442 0x1d6e1f18a190ece) (w 0x22ee1a7803b0829 0x1dbc1c1875b0df5 0x37c3be82bf07f6 0x281234ac6950efe))))) (q (q (q (q (w 0x1d6e1f680dd029a 0x192e28e864b0aa1 0x11b4424891913a9 0x1c443e49198a6a) (w 0x2fc47f49b387a2 0x15c4ffc3dd0062 0xe4451ac419083a 0x235251fc2bf1477)) (q (w 0x23560a2841d01ee 0x288c46a837b0ead 0x1d5e2318a3f0ede 0x105c0278a4111fd) (w 0x1dc43ab877e91ab 0x1dc3ad47578d2a 0x28223adc37b0df6 0x230a511c0dd028e))) (q (q (w 0x107407b8465028a 0xef43b786fb1187 0x1a543b8875707f6 0x28ec41e4695857e) (w 0xafc34a89f10cde 0x1c6c07c86b08d2b 0x5140af815d0db6 0x22aa3abc57710e6)) (q (w 0x19124f8c4df09ba 0xe0c3b74a3b88f6 0x291e1818418947f 0x1b1a525c37b07b9) (w 0x15c2363c5330a6a 0x9242a64a4d8492 0x4a405c80d28493 0xb41f0454d825a)))) (q (q (q (w 0x17ce2f98550949f 0x192a327c64f1082 0x198c45789211082 0x193e327840e8c97) (w 0x9262b582490ae1 0x1b242b78091137d 0x1df452182bf0a86 0x25f24dfc77b06ce)) (q (w 0x20dc1a782c9007a 0x1dd418485db098e 0x28444ba83670e6e 0x19222edc8790c6e) (w 0x60c2ed877908ea 0x12ac21186190cd6 0x210444b855108b2 0x1dd43b788af10f2))) (q (q (w 0xd9c3be877f0ed6 0xb42521c4850eda 0x7c2e38a518c4e 0x154441b834f0956) (w 0x22bc43c88410c6e 0x1dac3ba842306ce 0x198c242832f0ef6 0x1dc418483c70efe)) (q (w 0xb4415a838c94a7 0x2d42c886290c7e 0x103c209801f0076 0x196c46d889d106e) (w 0xc24529845908e6 0x1dec1b387370ed6 0x198c2428771137e 0x1aca15ac3c70efe))))))))) (q (q (q (q (q (q (q (q (w 0xe7c2668645063e 0x1de4048804908ea 0x1dfc3318a43056a 0x26fc197877b0efa) (w 0x1c6a15ac76d0ee2 0x10a42b78473852e 0x21e444b84590c53 0xad4299877b06ce)) (q (w 0x15c215ac7710eda 0x1432359c42908e6 0x121425748db89de 0x171c294867908ee) (w 0x103c179835f06f6 0xeac2a1862908b2 0x12840d288db057e 0x210446f88970aa2))) (q (q (w 0x22bc50888791372 0x1dac3ba87790612 0x13ec3be87710eda 0xa6c0e484ce8c53) (w 0x1b242b8871b0a4a 0xc0c32748db8852 0x26fe23a89968c9f 0x236c3274a438122)) (q (w 0x290c29384cd063e 0x18a4048804906f6 0x18a63be87710efe 0x9e41e681091401) (w 0x1b4c294821706f6 0x130415f81c508d6 0x13bc3b4827f098a 0xedc364856f09aa)))) (q (q (q (w 0x1cdc3b58775084a 0x1382084c3090a66 0x280626384c103a6 0x14a42eb846b0d16) (w 0xdec1be836106be 0x225c084840f08b2 0x166c45f88df12ea 0x15dc4578a1110f2)) (q (w 0x1e043b587750612 0x1de2084c53309f6 0x18a4299810912ae 0x1e043b8876d0ede) (w 0xa5c2b8437d8efa 0x10a438d84ef0c53 0x14a426a8a029487 0xafc2a183930d92))) (q (q (w 0x84c28a4a039486 0x11ac2a1852894a7 0x135427784c1057e 0xdec1b486db14a6) (w 0x1284501840f08b2 0x237c4ba88970aa2 0x22bc50888791082 0xa5c2b74a038612)) (q (w 0x295e15f854314ab 0x2966214871b1486 0x78c52dc2910c65 0x15b42868511096a) (w 0x78c3194a5d89de 0x15b42868511096a 0xd7c165838c94bf 0x104c22c80b506c2))))) (q (q (q (q (w 0x1a1c3188897081e 0x1df205ac4d50982 0xc7c266438d9406 0x1a1e36488db0a4a) (w 0x1a1c4df864f0999 0x1241bd8393057e 0x1dfc1c687790122 0x29744cb438d8efa)) (q (w 0x8fc52f464f89de 0x11dc18480b50ada 0x14a4296877908d6 0xafc1d583930092) (w 0xe342998a590c9e 0x1dd415a837d078e 0x1e043b8876d0ed6 0x1b1c32540b58efa))) (q (q (w 0x1040568590856b 0xdf618484c5082a 0x2bc18288bb0b21 0x13541be846f0a46) (w 0x1864311866b056a 0xb0c16484250846 0xf341e78459058e 0x237c4ba8637112e)) (q (w 0x284443c88bf1242 0x1dd43bd8367115e 0xe0c3b687370ed6 0xdf431142b58ede) (w 0x103c16182c9084a 0x237c4ba83cd079e 0xc244578a11117e 0x138c15f87790756)))) (q (q (q (w 0x1dac3ba84d509de 0x1db41c186b30e6e 0xc244e043058ee6 0x103c1a28458871b) (w 0x22fc46f8897079a 0xc144578a1110f2 0x1dcc3b78383056a 0xb4215ac77f0eda)) (q (w 0xd3c41b8305803e 0x73c13d440f86ce 0x15bc0bb876904fe 0x1cdc3ba85330a72) (w 0x192c204851c8c97 0x103c184840d08de 0x171c30c86270cd6 0x141c25184ad0956))) (q (q (w 0x10943b587750a06 0x15dc2cd83670846 0x21e431b88af1242 0x18a2207c84f0d22) (w 0x1dfc207864b89aa 0x193e214871b078e 0xd8401e8083125d 0x125c160834d06a6)) (q (w 0xe2428c85510942 0x11b43bb82c5082a 0x1dd426a84c1098a 0x11ec18487370ed6) (w 0x138c3bc8517097e 0x237c4ba86370d66 0x22bc50888791082 0x1dec21184250efe)))))) (q (q (q (q (q (w 0xad43b687730c9e 0x193e0d284ae856b 0x1b1e4dc86878aa2 0x22bc420846d0a32) (w 0x175c33c868b1402 0xc241c683810b8e 0x1442345ca1112ea 0x1de427186c98426)) (q (w 0xd7c1b486db0d16 0x21e444b845906c2 0x1dec3c0876b0eea 0x1dcc15a877f0c3a) (w 0x130215ac7810eda 0x138c3bc830908da 0xad405a48bb89aa 0xc1205ac7710ee6))) (q (q (w 0x13041a7834d08da 0x1dec27187790612 0x18dc35984d5081e 0x1dfc508887912ea) (w 0x109422985c70c4e 0xfa41fa876b0eea 0x2d215ac77f07de 0x2d63bf87731436)) (q (w 0x1a32359c2bd0809 0x1b2436d48db8b26 0x225c22c89bf86d2 0x268c12449c190f2) (w 0x27364e684149403 0x11641b0835f0d15 0x14240d085528d17 0x128c2374a03895a)))) (q (q (q (w 0x8cc11b851f0aa6 0x18643358a0302ee 0x15842b284df09ba 0x23442cb83f507de) (w 0x275c30e89211082 0xd9c29a88af1422 0x297626b856089bb 0x2344213853509ba)) (q (w 0x286c30e44dd9422 0x11441a180b494bf 0x1cdc3bf84dd080e 0x1dfa530c7750ed6) (w 0xad43c04a5f94be 0x1dd43b5873709ba 0x21fa15aca5f0efe 0x92426a840f0706))) (q (q (w 0x298415d8a2f0a2e 0x1e0415a8a5f10f2 0x1dac39b877f09ba 0x30c1d442b58eea) (w 0x125a207c3df07b6 0x1dfa26ec2d90966 0x138c4e04a5f9436 0x12844bd49c18f02)) (q (w 0x270429a85510ac2 0x284446888af1082 0x69426d81769383 0x15442b08565046e) (w 0xe0429a89bb0c32 0x27043bc838d0d16 0x297c22c836106be 0x284444b884111a2))))) (q (q (q (q (w 0x1dac3ba8879115e 0xad43bd877f0e6e 0xaec16c840e871b 0x1ddc26e80b4881f) (w 0xd0c27188bb08f6 0x1e0428b840708a2 0x53c4df845e8ac3 0x21e444b85610df6)) (q (w 0x138c1be87788ac3 0xdf639b876b09aa 0xdf405a82bb0491 0xf3416482c30c46) (w 0x15843b78383079e 0x2844517863112ea 0xd0c3b5877510f2 0x109428b840708a2))) (q (q (w 0xe3421387810846 0xad652f82b50ef6 0xdf623a82d9092d 0x13721c6c3090ef1) (w 0x1a2e048856188ea 0xc161a783050699 0x4aa45dc2130a25 0x11d432349c194be)) (q (w 0xf4400d835294c3 0x21143bc4a638592 0x299e23a84cc94cb 0xc243bc837d0121) (w 0x12ac2e38627060a 0x1dd426a85030942 0xdf63bb83c70ed6 0xc0c15c89fb106d)))) (q (q (q (w 0xd0c23a84cd0a4e 0x1ddc1be8305071a 0xd9c1e384070efe 0x1dd42e386270ef6) (w 0x8e429f43058ed6 0x128c424837d8ab2 0xbac15b86a5060a 0x210431b8597016a)) (q (w 0x1dec457887913ae 0x1dfc1a1876b0eea 0x108c212840708a2 0xad43be89c1084e) (w 0xe4c29440b594be 0x11ac26e8a58860b 0x1a2c3bc83090982 0x18a4213878109aa))) (q (q (w 0x10a438d8a1112ea 0xad43be84270f02 0xc121c6c9c1016a 0xdf42a843058a86) (w 0x26e42998a5486fb 0xa5c154468b8f02 0x97c0ac821313f7 0xd341b486db0d16)) (q (w 0xadc352837d090e 0x130418282bf05d6 0x13bc3bc84770612 0x1dac3ba84d509c6) (w 0x1c6c21184250efa 0x210421387810852 0x18dc5088975115e 0xe34314877710f2))))))) (q (q (q (q (q (q (w 0x10a438d877f016a 0xad44e084270f02 0x102441b40b594be 0x176c532438d879a) (w 0x19ac3be87770306 0xb1c3b587750c32 0xadc352837d0942 0x18dc1c682c10586)) (q (w 0x22bc43c88bf1082 0x109c212876b0eea 0x424324438d8846 0x60c335861905d6) (w 0x1de418484c108d6 0x1dac3ba84d509c6 0x1e0421184250686 0x1dec3bb877d084e))) (q (q (w 0x297c05a876f071a 0x21043bf82b51382 0x18a45088975115e 0x109c3c084290e36) (w 0x13143bc41099382 0x1b3a2edc4d509c6 0xf42ed857104fe 0xd341a9836112fa)) (q (w 0xf34204840b14c6 0x166c45f89750c6e 0x15dc4578a1110f2 0xe343bd8109058e) (w 0x1cdc3ba80b50ede 0x109c3c084250efe 0x2d652f82b51382 0x14aa084c9f908bd)))) (q (q (q (w 0xccc1a642b58a8a 0x14cc2f9438d866e 0x1642204c77f0ad6 0xd441a6803f0036) (w 0x17ce48a8a248bb7 0x5c40d2853f1371 0x19e4353837d095e 0x22bc42085c70c32)) (q (w 0x14cc148856e82e3 0x128425a85510c66 0x13c436d82130a26 0x12be45788410eee) (w 0x270c530848b1089 0x122e15c82bb0966 0xf341e880b1071d 0x1de426083450c93))) (q (q (w 0x1df40c1848b0122 0x26ea048c4d50eee 0x18e404885350d0e 0x186446986790cd6) (w 0x12bc3c084310b8e 0x1dd41b0835f06d2 0x1dbc05a877f0ed6 0x22fc2f984fb122a)) (q (w 0x28444ba88af1082 0xf441c385da8123 0x195c2eb82c3079a 0x422245c43b0caa) (w 0xdf2257c879112e 0x172424b86a30942 0x1a1e23587770306 0x2c41c785db0c7d))))) (q (q (q (q (w 0x13022edc3cd07a2 0x273c23a8779148e 0x25d4457884106f6 0xb043be87711422) (w 0x245404884ae8d17 0xd8416185da8123 0x22bc42086c6895f 0x1de4186844a8d47)) (q (w 0x4cc1a7830314ce 0x1a8c2ae868b079e 0x192416489bf08be 0x19e433586390306) (w 0x186431188d302e2 0x1ddc27d87750b8e 0x18dc257877d112e 0x1cdc45788bf10f2))) (q (q (w 0x1a2c1e741718ed6 0xd3c16081330d0e 0xcdc199838d08be 0x1ddc0b884350672) (w 0x18dc4578841117e 0x1a8a0b8c879112e 0xd42164c5c70cf2 0xb0c22f83d10266)) (q (w 0x10d429a82c906c2 0x1dd40b884090f02 0x1dbc05a877f0ed6 0x22fc2f984fb122a) (w 0x225c31b88af1082 0x18ca0b8c09110f2 0xa6c14c849d0352 0x15c416084a10a1e)))) (q (q (q (w 0x1c6c3c083cd0aa2 0x10cc21883af076e 0x22fc420809102e2 0x24543b7877f115e) (w 0xada048c5f30eee 0xdec31d804905d6 0x1dac3ba83cd0c92 0x193c2aa41718efa)) (q (w 0x171c33c82c38aa2 0x141c0ea85628897 0x147c118817709be 0x12ac30c866b08de) (w 0x14d44dd8a030aa2 0x234445788411242 0x17ce4eb85971422 0x193e281855d0aa1))) (q (q (w 0x1df40b882c11089 0x1dac3ba84bf0be6 0x1ddc45788bf0e6e 0x8dc0ea828a82e3) (w 0x14d44dd8563087e 0x5dc44581c68517 0x276c261830d039e 0x135c283828b0306)) (q (w 0x1dac3ba81710ef2 0x23444ba884f0e6e 0x1dec4eb85971422 0x176430884a30cd6) (w 0x12b425585d70c32 0x10d4218864f0942 0x21043b587750872 0xd9c4eb8597115e)))))) (q (q (q (q (q (w 0x7ec4fd41718ef6 0x176619c843f8a0e 0x97c0a5871b0916 0xd9c39b876b0eea) (w 0x122a327c781028a 0x1cdc3b587750296 0xf3c28d85d48917 0x122c199834f0266)) (q (w 0x15dc2fe864f1372 0x165c31b88af117e 0x21e444b845f13ae 0x3c42ac45d586ce) (w 0x125c1bd84a1079e 0x176c23a82c1139e 0x1cdc3b585d50efa 0x18dc4578841117e))) (q (q (w 0xd9c43c889708be 0x245404881710ef6 0x3c605a877f0ede 0x13040998519079d) (w 0x122c19c8333069e 0x22bc45f864f1372 0x165c31b8a1112ea 0x21e444b845f13ae)) (q (w 0x195421d448b86ce 0x1a1c26045d58bae 0x52c2ea83390666 0x176c160876b0eea) (w 0x3c43bc848b095e 0x22fc39b876b0eee 0x28444ba88af1082 0x21e444b845f0c6e)))) (q (q (q (w 0x2440b8877b06ce 0x2d43bf876f122a 0xf3428c85da81e3 0x12141638849144e) (w 0x1dfc39b876b01e2 0xd9c48a876f016a 0x18dc4578841117e 0x246048877b10f2)) (q (w 0x3c628e846b092d 0x22fc04883af10fd 0x2463b78915115e 0x147c28e80b70715) (w 0xe6c2b0804882e3 0x139418d84cc8917 0xb8c4c8849c895f 0x1074193810d11fe))) (q (q (w 0x139449545198832 0x23fa28cc50d0a32 0x106420f839d021e 0x146423d849705c6) (w 0x1284177834d0606 0xb242a882eb06c2 0x1dac3ba85170a6a 0x21e431b88af1082)) (q (w 0x27fa28cc48509f6 0xae415e831d080a 0x122c4e48419083a 0xd0c28c877d0736) (w 0x1dc404884510efe 0x1c6c2188435016a 0xda4222431d8872 0xd3401f8312888b))))) (q (q (q (q (w 0x5c4243846d06a2 0x234c3168639088a 0x154425084a70bae 0x24843b587750a6a) (w 0x21e431b88af1082 0x1bea1a6c431086a 0x4f403e859101ae 0xd8422a8623027e)) (q (w 0x10d439b876b0eea 0x23fc08480130862 0x107407b8057021a 0x10e438d839b0832) (w 0xb241a6877a888b 0x1dac3ba836106ce 0xb2629a8431086a 0x1dfc18e834d0eed))) (q (q (w 0x225c222877d078e 0x2442bb887310f2 0x141a18ec0b50ee2 0x175c26b86110516) (w 0x1dec42484ab0be6 0x14d42a882c9063a 0x10d421884450efa 0x1cdc3b587750872)) (q (w 0xf1c05a87710efe 0x15dc439884f0122 0x284446888af1082 0x275c2cb8879112e) (w 0x117c1a3813e8517 0xc0c20f80f713f2 0x13743bb846d0982 0x11ec4e48391057e)))) (q (q (q (w 0x135427184ef0ef2 0x21cc04883430812 0x25d445788410aee 0x1e0443c88971422) (w 0x145c05a87710516 0x1c6c2ec85d48593 0x154412f84ab0296 0x21043b587751372)) (q (w 0x1e044eb8597115e 0x21e444b845f028a 0x15bc0a58472863b 0x117c3c0831d0a66) (w 0xc7643c889706ce 0x1c6c12f84d5087d 0xeac21989330492 0xd9c22f8145063a))) (q (q (w 0x1dfc28b82c90ef6 0x21e444b88af1082 0xa2c3c089d70b2e 0x13bc52942c9816a) (w 0xdf425088911392 0x1dac3ba86190d4e 0x101218ec7810ee2 0x128444889c90572)) (q (w 0xc741d583b70aa2 0xd7c1b4877b0db6 0x1dfc1a1836106ce 0x106402b89ff08a2) (w 0x1df41cd8781083a 0xa2c16481090ee2 0x22bc43c8841112e 0x1012048c0b50122)))))))) (q (q (q (q (q (q (q (w 0x286c04840b585f2 0xe6c51a40918efe 0xa2e10982a88213 0xf6a048c0910255) (w 0x12416c884505fe 0xb2629a8a5c8257 0x2463bf8a1b0121 0xc7624f82fb0931)) (q (w 0xf7a1a3c2bb0a9d 0xae4359434d85c6 0x10fe17f88908813 0x111620f80c7074d) (w 0x2443b9875708c9 0x14b407b88b88123 0x13fc2a94473883a 0x2460488768890f))) (q (q (w 0x230a245c0dd121d 0x198c37d80f106f6 0x11841f182f905fe 0x3c629a88af1242) (w 0x270a28cc5c90305 0x292a2b0c2b90966 0xdec29045d781aa 0xc0c20f45d9883a)) (q (w 0x17ce237851c8bb7 0x922308c3fd08c1 0xcac20f463989de 0x27241d3800b018e) (w 0x193e2eb8410874f 0x66232ac85708b9 0xc0c4b140338066 0x19e620e841f06f6)))) (q (q (q (w 0xce24c8033092d 0x1332343c4e50a19 0x1540e4468b89ca 0x1116222841880ab) (w 0x1a8e27589170ae1 0x156351805509a5 0x27ca352c10d0839 0x15420f46b38636)) (q (w 0x167c2e881c680ab 0x22bc490851c838f 0x193e327813c8ba3 0x1c6c275829b0ae1) (w 0xaec15e86948d8f 0xa6414d86328d9f 0x1b1e21486c68eaf 0x4f20f3c1e70add))) (q (q (w 0xcec20c483781b6 0x230e42f848c90af 0x119a48bc4f10ad9 0xc0c51e492b82be) (w 0x25f6440876892c7 0x26fe43583bd0889 0x25fa4e7c2dd092d 0xbe44fb497f808a)) (q (w 0xef443549f386ae 0x280e038813e93f7 0xafa222c3150889 0xacc1674a1b862e) (w 0x108407b813e8567 0xb0403883cd06f6 0x722210c35706b2 0x21bc1ef4a2583c2))))) (q (q (q (q (w 0x22447f4a3585be 0x18ac1884a478116 0x22341ac4a4b91a6 0x223626684d303c2) (w 0x3dc5014a538642 0xf3401082ce94ab 0x3540a04a59879e 0x13a41244a5d80e2)) (q (w 0x1442694a63857e 0xc5c3454a65864a 0x299451a88fe8d17 0x235606388d494d3) (w 0x29ae190886b083e 0xd6c536c02b0331 0x1592537c1ad05ba 0x171c3134a718a6a))) (q (q (w 0x27064e0877294e7 0x123a52dc29514b5 0x5020c5c4a90316 0xc0c1ac4a7581d6) (w 0x29e616a804894ef 0xb3a52eca5d06b5 0xbfc53442cf803e 0x4ac4228645073e)) (q (w 0x289a095c2dd08ea 0xd62320c6630c82 0xc941ac4a6980e2 0x29f652388ff14f7) (w 0x1c443c859912f9 0x2a0618b835894ff 0xd5a541c3d506ad 0x268c15f4a85862e)))) (q (q (q (w 0xd6a4d1c4e3087e 0xcb616e88ad065a 0x2a1e15c82d31369 0x1aae4cb833b0d55) (w 0x502544c4b513a1 0x1dc24d9ca191366 0x1c4190813f058a 0x1a9a162c35b06ae)) (q (w 0x29bc24f4a198c32 0x2a2e16e8a6f939e 0x165c26189f512fd 0x28444eb89db12ea) (w 0x2443b5877508da 0x25fe3bc877b09ae 0x22fc1e882cf121d 0xfc09f42cf915e))) (q (q (w 0x27d60e28103098a 0x234c2e58989059d 0x10c422983730c46 0x12844e142cf886a) (w 0x109c535877088a7 0x2443b687731382 0x25fc54587769313 0x2443b6898908f6)) (q (w 0x270421384350862 0x2a363c0877d0ee6 0x117c16789f50ed1 0x270439b876b0eea) (w 0x196c26b80910ee6 0x25d443c8599109e 0x1de44bf89151422 0x1dec546876f14d6)))))) (q (q (q (q (q (w 0x10d421880910eda 0x1dcc4e084270ee2 0x1db2167c7810efa 0xb2a4bfc09114d6) (w 0x14d42a8817105e6 0x1ab434f845f0efe 0x11b44278a110cb6 0x1dac3ba8a8b0eee)) (q (w 0x270421384350862 0x1dbc3bc87810ee6 0x1dcc52f80910eda 0x1544179844a8597) (w 0x112e32d86ad08be 0x23fc07b83970839 0x1c401582bf027e 0x125c1ad849f0966))) (q (q (w 0x23fc1bd86a4872f 0xe5c16082e1079a 0x1c6c2108323062a 0x1db421387710872) (w 0x112c46285bb0122 0x10d427d84850a6a 0x1dac3b989c10862 0x11ec165877f0eea)) (q (w 0x1df416787811312 0x161417988d2859f 0x3a41e5803d091a 0x107407b8a09027e) (w 0x147c28e80b706f6 0xc0c26384c10aba 0x1a7c4c7845f0842 0x196c2cc8a2f12ea)))) (q (q (q (w 0x213c43c8a11115e 0x1dd4167877708da 0x10d421887370ed6 0x1dcc4e084270ee2) (w 0xb2c3bc80910eda 0x1df43c0898908f6 0x11ec16583c7122a 0x1e043be87731312)) (q (w 0xb2e0e284c6816f 0x23fc16f886f1335 0xe6c47a841d021a 0x2443b684390e36) (w 0x1e042138771016e 0x276a167c7731382 0x12140c184210606 0x28bc2cc80910eda))) (q (q (w 0xe84352439790f2 0xdcc0cb83968797 0x1dec427865b08be 0x12720cbc76b0eea) (w 0xafc17084b309da 0xc8c18a839511fe 0x11ca1cbc41f083a 0x1dfc22585330abe)) (q (w 0x280c2de85bb1142 0x1dac3ba835b11aa 0x1da407b84fb090a 0xe5c08788ff05c2) (w 0xb3c3b7897f032e 0xf2c21884350a2e 0x1dc421c871b016e 0x27043b98781084e))))) (q (q (q (q (w 0x28da0cbc0910eda 0x1b4c0018217007a 0x2c432482bf0c76 0x4f409f82c105ae) (w 0x3dc501876906b6 0x4c43f837b083a 0x1084191831511fe 0x11dc43c8599145e)) (q (w 0x1cdc3b5819712fe 0xb3c3b785170862 0x2443b680b70796 0x109c3b884390e36) (w 0x244c4e087730f02 0x2de3b982cf0ede 0x25f20cbc3bd0751 0xe5e1ad82cf80e2))) (q (q (w 0xb741ef80c30ca1 0xb7453f835a8843 0x1dc4048876d0ede 0x31c05f89ea8897) (w 0x29f4523892689db 0x128c4c385588abb 0x213c35687770efe 0xc940e446498ef6)) (q (w 0x138c36384cd099e 0xe2401185908d4b 0x714247848d0d1a 0x1da425084e1139a) (w 0x1304263850d03a6 0xd5c4da830309de 0x10942ad87370ed6 0x1de423684fb0ee2)))) (q (q (q (w 0x103450183588713 0x143426a84c10606 0xe24160848d0942 0x18c44ba869f131e) (w 0x21e450888af0b32 0x1924352877908da 0x1df4225877708f2 0x270405b87730ee2)) (q (w 0x1dca1c4c0910eda 0xe261c4840d94be 0x112e24b82ff0c89 0x192646985cb14b1) (w 0x28bc1e682c1072d 0x2443b688790b32 0x1dc43be83890706 0x1b1e0d48198872f))) (q (q (w 0xe5a31cc2bd0c71 0xe263b983891226 0xb744bf847b14dd 0xe5e048876d0712) (w 0x26ca3b4c97f0711 0x21fe43c8599145e 0x2443b683970ede 0xe5e3b98397122a)) (q (w 0x123425084fd111d 0x13041ad84d50582 0x25d44c7845f14aa 0x2844457865b0b32) (w 0x1de4236884f10f2 0x106420e886b0606 0xe24048876d0ee6 0x13f63be83970eee))))))) (q (q (q (q (w 0x19e202ac32100a9 0x28444ba869f11aa 0x2dc02a877908da 0x11e4048876d0712) (w 0x13f43be83970eee 0x13c4ff891480ab 0x1543b983e311aa 0x2dc23689750cf2)) (q (w 0x1da43bc8a110d3e 0xe243be83970eee 0xd6a02ac0910eda 0x1924167837b14f2) (w 0x1664517845f06e6 0x1dd442788790cb6 0x121421184250ed6 0x15423a86a50ef6))) (q (q (w 0x1db43b989c1016e 0x1a94095876f0122 0x2704048876d08ea 0x2dc02a87730ee2) (w 0xb4c52e89928257 0x14944ab43898092 0x1b6c1bc877b0d4a 0xe261c4839f0aba)) (q (w 0xd6c16086410efd 0x154048876d059e 0x143425c8756872f 0x1241cb84e30ae2) (w 0x10a438d80b700aa 0xb12024c7731382 0x1241bd83cd0582 0x28bc22f83890ede)))) (q (q (w 0x213c43c865b0b32 0x1dcc4e080910eda 0x1dc409580b700aa 0xc0c32584c08093) (w 0xb3c2e483590306 0x25d422f837311a6 0x21e45088599112e 0x1db43b587750ef6)) (w 0x2dc02a85170122 0x10a438d8423084a 0x4ae3bc87731382 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(18,127242025229758921382625287),(19,13356040329),(24,118761685926023),(25,127558852821160),(35,126033247002113479417102347),(36,581899526353384077008992321568),(39,13892804747),(40,113813010866315),(42,8929233008367006760992),(72,70375053058094),(80,1414180314733232170),(90,123159866671303),(91,9298167889841197793312),(111,133605763907630),(119,118761685926034),(120,326708461223827769469512047108369465139246),(132,1094495120471547950),(137,14631010459),(138,14362984543),(141,1062978718568890507),(146,2515308503280075497729613917339700),(149,39881586512030557667630626189015892000),(171,1288077325875019802),(173,15100780689),(180,91819019944070),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,916177787583101432530488442964),(187,14905419600110310195234),(188,92918531571846),(189,99515601338502),(193,194621209362531),(197,13208413748962376736809),(201,10846928735012546469894),(202,10847144912192706764806),(203,1089990971155439762),(204,11275657350),(221,2170465435547780508135207559380998),(225,13873000952519625441336),(227,2028384577127457100133599765872650),(228,11544125578),(229,128654404575370),(239,398645105801264177266030919709),(243,139104597418157),(274,11289920813158069854226),(275,11289920815357093109778),(276,12081062034),(277,16241819827),(278,16241811602),(292,139104463192276),(325,1085470876638642321),(345,12027736546106740891654),(346,1139544311555596466),(347,14794739153262386675778),(353,7627077366491404415415201427030088),(356,940873120095347694268727517276),(357,13355924648406880313355),(358,12027664488512367419398),(359,10552181676591731294240),(360,12027736550504451858438),(371,8486475169637500305608),(382,15101264029),(386,1139544311555875029),(391,12175256455500821782538),(392,12175328513094859710474),(393,12175328519691929477130),(398,127008761258150),(406,8634116677871190270156),(416,12013904018),(419,138554908418228),(422,1040450275608019079),(433,13208413754460270772294),(446,7627107077052457967525339046019156),(450,4722789871818260496410),(453,12470404365078758055954),(454,12322848430735546228806),(455,12470512453668838203410),(459,389322909262936019129100032624073822814240),(460,129207314825421),(467,73148646149317541506957516),(480,557121681407290644006901047342),(485,133605360902291),(516,15034163405),(518,15033114670),(519,8929264583050610270409),(528,1040450275608486035),(543,1139543212648243401),(546,8929210537655790067917),(549,1080990919330308294),(553,1135039612953657449),(567,194620672491619),(568,194621209395299),(569,94909679945351480543248443),(571,15705358563),(572,16242229475),(573,16242262243),(579,930969599633468180381940777009),(581,4722789869065521537038),(594,12765570287955624935483),(599,1085496717980950733),(600,13282196226605859799080),(622,1085494518957662409),(624,13429788193594314162220),(630,1040449725315375251),(636,76171182140359338062610634),(652,213862662848611),(659,8707921672962785788108),(671,13724936101522781667380),(672,13724936103172250435636),(678,7822266262949580742796),(688,1135039612953878729),(699,28992077918),(706,14351864145614343323654),(707,13651153631026661179442),(708,14499438098204019736582),(709,14647012050793696149510),(710,128451098641342737766514699),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,3449143),(715,3481969),(716,3514655),(717,3547451),(718,3121523),(719,14315123789751604543522),(720,14499591230488700059682),(721,14647165183078376472610),(722,3481873),(723,3514641),(728,3449113),(729,3514649),(730,3547417),(732,3416349),(733,3383583),(737,576512431497625614),(738,19261292638),(739,14499591248083033849922),(740,3187043),(741,3187015),(742,3186983),(743,120410416038027),(744,4722888963654916227154),(746,2515266406971510306941989988876316),(747,118761684885527),(748,13651576987533643243570),(749,14698102859),(750,3383599),(753,20335034462),(755,11179303431549678649392),(759,3186995),(761,111838699131638170830815314),(763,1400645325454360590),(766,3547447),(769,3383611),(770,2580783),(774,13872496542762679066649),(776,15101255881),(778,1035908187906162790),(779,3318099),(780,14942313105852063088706),(781,1080944184179867760),(782,38689795628729639025442895),(783,702641815480746012),(784,80273610948728),(785,15052993570294320398402),(786,1053922586415644778),(788,16980476061),(789,3187019),(792,3514715),(793,98967590600750),(794,3481935),(795,3514703),(796,139104463233229),(798,4722803380417313587217),(801,4722789854223926706202),(802,1080990919330169030),(803,1135040711928479954),(806,1396163716999209010),(807,7018421889855875986733610400219162),(808,1040450275608510671),(810,4722803383716721328160),(812,563003285842886688),(816,4722911475605470642232),(817,594280736814521855331665641518),(818,436896997308579865),(820,576509136654090295),(823,14630510638),(824,16175169697),(825,139104530301141),(831,3383659),(832,2973999),(834,3481963),(835,132506923630797),(837,1085496717980852429),(839,14698102867),(841,309521583996834513706558095408),(842,1013422079767216174),(843,15101264049),(844,1843233),(845,80273610948632),(846,124524082331787358871683128),(847,3416435),(848,3039595),(849,139103993151661),(853,9298244509318107455688),(856,10551960991959693344785),(857,1139539913509396685),(861,16980541601),(862,139102516830396),(864,8657838126),(865,118761685827607),(867,11879637126),(868,16175169681),(869,4722929496601989464156),(870,15033442350),(871,123709353361454),(872,810746350761476242),(873,133605831123122),(876,1139543212312600776),(892,34758794281953105021190166),(908,20106703344301110340738612848971055138),(924,8657969198),(926,80273610948662),(928,80273610948666),(930,927821796849270862),(932,963869287847886934),(934,981864992377716826),(936,1008886590141939807),(937,8658067502),(941,63775301520123725707853841),(944,11326598117525976858630),(946,1135006073687965820),(1050,1008885488952279089),(1051,10551960978765553811481),(1052,1360113478899417105),(1053,3383655),(1054,14362075182),(1055,1288079525166710806),(1056,3449209),(1057,123151745507355),(1058,1094503917638443206),(1059,3088671),(1060,13872496542763753201752),(1061,126458467762203),(1062,7637875396049594531886),(1063,27717009502),(1064,12416606354),(1065,4722789852024635015190),(1066,1288082823433101326),(1067,130306826453197),(1068,4722803383716452892704),(1069,3088743),(1070,36574286196931022469922886),(1071,3481959),(1072,1914086473058533414),(1073,12765709902292852490266),(1074,38690090862213657397018712),(1075,316949223900419807795522879510),(1076,963836847221055574),(1077,129207314825423),(1078,117653516001335),(1079,113812742267015),(1080,1364642366287462414),(1081,3547423),(1082,11142297321521979711530),(1083,1008872843427651671),(1084,28723642462),(1085,2482463),(1086,13892698183),(1087,62566633954926678759555104),(1088,10551960998558575099918),(1089,120410080403595),(1090,15034171487),(1091,11142315338119512449038),(1092,282280554095039643588122443794),(1093,14020088512500382261301),(1094,129207784562890),(1096,139104396075240),(1097,1139498677192310924),(1098,963850593868234838),(1099,3514721),(1100,262466865186225991416331452422),(1101,2744623),(1102,3383643),(1103,316941969902793790644325449754),(1104,3416379),(1105,2580767),(1106,1843377),(1107,1008886590141939808),(1108,316941969755170293510409076768),(1109,2028448957264014187371642338213922),(1110,127008023109834),(1111,28186771550),(1112,120410416455834),(1113,3481903),(1114,3383607),(1115,1697887849535553558),(1116,1414228693312036890),(1117,16175136913),(1118,1292563883072208918),(1119,3449175),(1120,2810143),(1121,1914087023150121030),(1123,2547999),(1124,4722789847626051534862),(1125,3547439),(1126,20106865603576428544311360689992245262),(1127,123159664336950),(1128,3416445),(1129,14315123807345938333762),(1130,986404330763673646),(1131,2580791),(1132,1094504467595583658),(1133,13466573562360965169186),(1134,2892111),(1135,3416411),(1136,36572035410388215885144078),(1137,127008023109774),(1138,118211393167502),(1139,2744607),(1140,15033442429),(1141,16107962497),(1142,15033442358),(1143,113812742209670),(1144,13825204270),(1145,14631485535),(1146,120410617798795),(1147,14630715487),(1148,13208413754460270542886),(1149,13825409119),(1150,14362280031),(1151,80273610948654),(1152,15034138719),(1153,126458870415455),(1154,8929278097140443013215),(1155,126458870636646),(1156,28411527860064937077555214),(1157,16174620839),(1158,126454307012635),(1159,576512431497592846),(1160,132505715417264),(1162,117654254460974),(1163,1139544862318100653),(1164,309521584070648513799190675530),(1165,127007485706375),(1166,94905289007684416478355482),(1167,1515693),(1168,3449203),(1169,3039547),(1170,3383667),(1171,118211392684167),(1172,1035947767102824487),(1173,15101264017),(1174,316950433453554850310979813432),(1175,2028448957264014187361744988487686),(1176,2028404384168011861222355525255174),(1177,113643749955256794804297784),(1178,13208332681418425950255),(1179,3088755),(1180,11142315338119445266446),(1181,32342381569822541354450958),(1182,8053940267),(1183,8486488679886425268424),(1184,11585073224686030372890),(1185,11142297321521912561678),(1186,3121467),(1187,1058466322848465038),(1188,129207784038539),(1189,113643491664804369251631160),(1190,1139543212648317098),(1191,15034073183),(1192,129207650312287),(1193,16980476021),(1194,927808048926761015),(1195,139104597450987),(1196,963836846482595895),(1197,15033163800),(1198,15033163830),(1199,13651108582383788974135),(1200,134706416525492),(1201,13892149319),(1202,15033163822),(1203,16980082805),(1204,128657893703775),(1205,32644945174212514352021530),(1206,4908897753563685761874416963543066),(1207,16980476085),(1208,11585073225236054728730),(1209,13355929156954310008879),(1210,3416427),(1211,16980082797),(1212,1950091627960090666),(1213,16175136877),(1216,13873000952519625211960),(1217,38689205292379183065022486),(1218,127007486189710),(1221,28412671679812289194835982),(1222,1094495120404332698),(1223,3449191),(1224,118211594215559),(1225,118211594494102),(1226,986404880519880904),(1227,132506990723272),(1228,123709622509772),(1229,968389382498336903),(1230,134156727500883),(1231,16616688732438838669006218255830958086),(1232,118211594469465),(1233,1139543212648243404),(1234,8296213658008971232580548394336266),(1235,557121680411058369388050169902),(1236,1094495120471548054),(1237,133605361361050),(1238,129207314800838),(1239,9664118799),(1240,98416760938634),(1241,846837432704677987282070126624),(1242,1053962173465329862),(1243,1843345),(1244,4722911482202540408888),(1245,38690238458685344117882936),(1246,4722803383716721393696),(1247,73148683042807338327728330),(1248,1008876691584155694),(1249,1135039612953886924),(1250,1099011915513651410),(1251,1292566082363932698),(1252,1053962723422486732),(1253,28411823044005510519111694),(1255,1044962122311327951),(1256,132506990739625),(1257,1843389),(1258,13356005721448725102666),(1259,28455207006),(1260,24764219486),(1262,16174678121),(1263,104576695564620694282690589),(1264,1013398437247467658),(1265,316941969976567251738879541262),(1266,12685041810),(1267,10551960980964577091606),(1268,85771570913304),(1269,1040449725517127830),(1270,1139544862251368652),(1271,113812742398096),(1272,20771479616325677961960456857401491490),(1273,1035947225669820618),(1275,1035945575932575944),(1276,6509936673),(1277,1058466323519676623),(1278,1292563883072307222),(1280,139104463192281),(1282,28413003779759008192315406),(1283,111225898279994892219064399),(1284,576512431497625622),(1285,871548476862227118711013711904),(1286,282281160218219458583758716934),(1287,4722789871266356789270),(1288,27918336094),(1289,38690238350587407785787421),(1290,4722875449008146071632),(1291,1843357),(1292,13761721485134651785282),(1293,1058462474557808840),(1294,16175136993),(1295,1843289),(1296,15200693646216236204092),(1297,4722789869065320218649),(1298,15906201738),(1299,594280736814521845436060844078),(1300,123709421158600),(1301,14496301102),(1302,1040449725516660871),(1303,3514711),(1304,16980476065),(1305,968389382498762887),(1306,118761685901447),(1307,4722789853673566847002),(1308,139104395829409),(1309,8929305124244356137158),(1310,13893189703),(1311,963833548283469870),(1312,13893189767),(1313,76473450344560079470813230),(1314,66524279062553),(1316,1950088878576943126),(1317,2150183031385254387290908018622474),(1318,139104664518837),(1319,968389378673074311),(1320,14462706768234112671750),(1321,129207784661199),(1322,1288114715176452128),(1323,1139544310079357085),(1324,6937391252185562137352696987500616),(1325,139100905865262),(1328,9298253517067185193170),(1329,1139543762404016328),(1330,129207784562827),(1331,1094504467595583690),(1332,13893189647),(1334,11275657359),(1336,114852675792889122835365948),(1337,12064621030353373036610),(1338,10551960996359283408910),(1339,13892698187),(1341,129206508961931),(1344,129206509478030),(1345,977399330801049802),(1346,129206509478086),(1347,1053962174002225353),(1348,132506990731433),(1349,127008761372879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2208577,get4 s2208577 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2208577 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db44da82d514ad 0x290c214871b0122 0x15402484850256 0x1dcc4e080b70ee2) (w 0xb1619d83568257 0xb4c16f884d057d 0xf343b78305073e 0xb3c1ad83590582)) (q (w 0x2dc02a839706f6 0xafa167c0910eda 0xe5e54383898db2 0x1dba27ec477060a) (w 0x28bc16784fd1366 0x4ac23b88790b32 0x2dc02a80910eda 0x12620687710092))) (q (q (w 0x27ac276886f11fd 0x211c306412b85ba 0xf8406a8767027a 0x14a4202853305a6) (w 0x1bec0958477060a 0x1074435877f01ee 0x1dcc084839b11ea 0x1db402480b700aa)) (q (w 0x235420c40498122 0x295202ac3151162 0x21fc3b640b78b8a 0x426024876f0122) (w 0x422095c2d706b5 0x27e43b98049122a 0x28fc20a40498ee6 0xd641ad830305ba)))) (q (q (q (w 0xb3e245876e8213 0x281216bc5350cc5 0x122202c0dd0706 0x213c34e440d942e) (w 0xd5c18b847a89fb 0xb5a2aec2b90c8a 0x1db416e877f132e 0x12216bc3e30122)) (q (w 0xb742ae464188ca 0x1dfc048876d0cc6 0x127c04d89ee8abb 0xcec355847b0a22) (w 0x26e1ad8357062e 0x26c16b84d50d95 0x26643bf85350aba 0x2443b6804907fa))) (q (q (w 0x1e043b8842f0a2e 0xf8c320840d0e36 0x1dbc1c181de8137 0x1e043b8842f0136) (w 0x1184320840d0e36 0x2dc20d409b8092 0xd5c1ac814507aa 0x1244cc831508ca)) (q (w 0x100205bc0910eda 0x77e02486cf0572 0x1dfc0ef80f10d29 0x26c05b876f0092) (w 0x26b44e140f18f02 0x111434a82ff05f2 0x12436780b701e2 0x26c28b80910eda))))) (q (q (q (q (w 0xb3a04dc04908c2 0x51437d835b00e2 0x118423283fd05f2 0x1df406f80910eda) (w 0x101204dc0490136 0x1bec1f18465028a 0xd6c03883fd0ede 0x2443b6804905f2)) (q (w 0x12404d86cf14c6 0x11b451340b78efa 0xd6c08482c10eee 0x4fc03880910eda) (w 0x5140ae871b01f6 0x15dc439804908ca 0x1de43bf88790c62 0x2de3be8771016e))) (q (q (w 0x12404d86390d29 0xbe421f89b481e3 0x2dc07881098572 0x118404d80910eda) (w 0x29143bf40b78092 0x1ddc25186610df6 0x2443b689b5108a 0xbfc1f1877b0572)) (q (w 0x2dc06f877f05f2 0x118402440f18092 0x42423040f181e2 0x1db405b80df01e2) (w 0x26e024809b0122 0x26643b781450915 0xbe41ad80710df6 0x119423080550d2a)))) (q (q (q (w 0x124048876d0136 0x2463c087530093 0x272a04dc7390091 0x26c3bd40b781b6) (w 0x18400c80948137 0x9a4313859305a2 0xd942ab85c70c46 0xd3c1178533085a)) (q (w 0x269c31985730826 0x237c42085a50c6a 0x6bc10582a7090a 0x16fc2e0830903f6) (w 0x1de428889970b7a 0x298c19784ef0d62 0xfec4cc807701f6 0x1dbc37d871b0db6))) (q (q (w 0x5141e0815d02be 0xbfc06f877d08ca 0x1cdc3b587750942 0x15ba00cc3e30efe) (w 0xf043be80958a8a 0x296c319876f08ca 0x13bc278820f1332 0x1dfc00c850d0a26)) (q (w 0x3c62a2856c8033 0x1db43b8801908c1 0x26c04880490d9a 0x26e2cd827a8033) (w 0x1220efc5fd04b5 0x18e44cc42698d82 0x37c3be83c10ede 0x1dec23280910ee2)))))) (q (q (q (q (q (w 0x1dcc024877f0afe 0x15fc3bd810904d2 0x24400c80490efe 0x66134877308c2) (w 0x24615f83bd1391 0x37c50084ef09c6 0x27243ad876e8213 0x42415c83fd087e)) (q (w 0x15fc3bd815f0db6 0x1d4c3c084650efe 0x1243b682690ee6 0xba447741098032) (w 0x4442898007096a 0x23d420e8a5b054e 0xafc1e183bd0ade 0x2664232815f02ba))) (q (q (w 0xa94488405580aa 0x1dec232805504d3 0x15e42bf87730f02 0x124084877f0b02) (w 0x1b0451540198032 0x1b200cc0190092 0x3f42084049867a 0x3f623a864480ab)) (q (w 0x30e01780c302d1 0x4263c583210f25 0x134a153c3f90df9 0x12b44f842cf88ea) (w 0xc243c542d18956 0x3fc081859085af 0x3c006873c86cb 0x101601586c68783)))) (q (q (q (w 0x1bf21e0c0090781 0xef4294440d829e 0x41c31e442d8786 0x10fe06e86fc885f) (w 0x15ba222c4750859 0xfc44c448b847e 0x107c0638418895b 0x15761e184008aaf)) (q (w 0x100a2b9c8dd069d 0xdf21ffc3ff0576 0xa3c1e0437d9432 0x216c24844038526) (w 0x2e409645a58ab2 0x22439e40b98252 0x11d427c45c78116 0x112409f44f994ce))) (q (q (w 0xb5415f463381f6 0x253c18a85568c83 0x25b44b24649910a 0x25a42968303120a) (w 0xafc4fd83c30aae 0xf7406280f70c92 0xf8416984ed1206 0x253c442839d017e)) (q (w 0xd62324c95d1202 0x22c1ad464b811a 0xc8c1ab466385be 0x1a56110851e8cf3) (w 0x1a761ed80c307bd 0x127c250818510cd 0x1ab44c046a5892e 0x9644c888b5093a))))) (q (q (q (q (w 0x14b410b80c102da 0x201c13386a508f6 0x26b42ba83c312b6 0x19e44ae83e301aa) (w 0x221422182dd0ca2 0x1a964a7890113d6 0x99c2aa8185116d 0xafc17f8807093a)) (q (w 0x263429683150a66 0x25741f180d50aea 0x1d444ad80c109da 0x19e4352835b0052) (w 0x221422182dd0ca2 0x1b064a7890113d6 0xbfc15f83151159 0x1a94360847b092e))) (q (q (w 0x240416e8651135a 0x253a352c885129e 0x63c4b246c186ae 0x1ae42fe86c784b6) (w 0x240c2ba84a10ab2 0x1b36221880707c6 0x252c26a850d1005 0x22d434286ad0982)) (q (w 0x241436686c70bf2 0x26b44b486a51206 0x99c18180d507c6 0x256c1f0895d100e) (w 0xf6c442894f0d82 0x5b21edc4431202 0x14c41ad80c10052 0xf8423b867907b6)))) (q (q (q (w 0x22144a78901135a 0x192420e43db8d4a 0xb7c3a88443110a 0x23d44a7890107b6) (w 0xd5a1edc885129e 0xf54442894f082e 0x107a286c3db1202 0x7da324c88512a2)) (q (w 0xf5422545e78bce 0x19e627d83db1202 0x143444285cf129d 0x24ec0e087a48b9f) (w 0xf544a783570606 0x240c482896912ca 0xf6c1cd847b0cf2 0x14343248901110a))) (q (q (w 0x1d440458443106a 0xf6c1ce894f0b9e 0xd6c0388901110a 0xf6c48083d5129e) (w 0x173e4bd84c08a1b 0x2024488829f0add 0x248428e85330a6a 0x201c402837b0d06)) (q (w 0xafc26e8903120a 0x200c1c8894f062a 0xe6c221847b0a1a 0x2544480888507b6) (w 0xbfc48189050b9e 0x25a423d82bf09ba 0xe6c1818951062a 0x22141c8850d1006))))))) (q (q (q (q (q (q (w 0xf6c4808443129e 0xf6c4a783d506ae 0x220c3a844439202 0xe744a78a3506b2) (w 0x110c480888507b6 0xc8c51a87508a1b 0xe744a784430a1a 0xf6e480888507b6)) (q (w 0x8a20b6c0c102d9 0x14c429484438482 0x173e1cd85308a1b 0xe6c29482410a61) (w 0x19e60e889308c93 0xe6c32482290a61 0x127c0d681988c93 0xef41ef4497892e))) (q (q (w 0xd6a1dec2df1336 0x181413b46a5804e 0x2894266460583ea 0x1a0426246c189a6) (w 0x1272366c1f50d8f 0xb7424f46cf85fe 0x1c6e16084928db7 0x125a39bc2d9057d)) (q (w 0x624498473985ba 0x11b428e47518322 0x1d5e10286de8ea7 0xb361558a730599) (w 0x7ca3adc69f0a41 0x88412b47699196 0x1dc61ea835a8edb 0x1dce158847d1261)))) (q (q (q (w 0x11ba3bac2dd0939 0xb424f4777831e 0xb641ef402d8056 0x1df60c787fe8ef3) (w 0x9da35ec6bd0839 0x1b3a3bfc2190506 0x11941ed46cf85aa 0xba617c82e88f03)) (q (w 0x18602f80611261 0x134a423c46d0a3d 0x722426c4cf0676 0x1d4370431f863e) (w 0x21c48746e1810e 0x1df63be878c90b7 0x160c1b3857308bd 0x1e7c07c87208ae7))) (q (q (w 0x1eb407c872e8e43 0x21be1b3834e90cf 0x15da43fc583140d 0x243a0488392f2) (w 0xb923a0c00f001a 0x11d424f4885863a 0x226623a8498911f 0x152a0f3c1e70ad5)) (q (w 0x138c287454b8ae2 0x22de33681828a1f 0xcec4cc48c58b26 0x2376236879091ab) (w 0x117247ac5331339 0x10b423048ff86ce 0x240e25185049203 0x241625c890b0931))))) (q (q (q (q (w 0xaa2485c3e10229 0x255a489c1ab0352 0x148a48ac4e3149a 0x83c289493b9242) (w 0x15ec26b8a14929f 0x255e0e084c292a3 0x256e17f82f91089 0xe924aec0590391)) (q (w 0xca172c2e5000e 0x12cc15f49658352 0x1424b496989ca 0x25e6354853e92db) (w 0xd624bec057022d 0x1604419497f8642 0x275a474c8e91012 0x21da430c46d10c2))) (q (q (w 0xfac403487787d2 0x1f7243bc8770e2a 0x21a643b87e910d2 0x21de38183eb0f8d) (w 0x20122cec59d0ac5 0x110a4c0c71307d6 0xe4c1ee85290182 0x20da221c6d3085a)) (q (w 0x82c1e04837828e 0xcf41ac4987841e 0x21c4d7809d0f0e 0x15c24c4c76700e2) (w 0x834352498d89d2 0x21c4d789890f0e 0x1a963b382a500e2 0x1e1a4c4c4650f19)))) (q (q (q (w 0x1c724c8c79506ce 0x267607b80f90252 0x3dc07c81270e39 0x1744ce49a7827e) (w 0x169c2cc8097027e 0x26bc36e837910f2 0x8341e0405d8afe 0x7ec02e40978412)) (q (w 0x262404b89870f2a 0x1e643c1829f054a 0x1740a686fc80bb 0x1bf202ec0970dba) (w 0x1e1a04bc7891446 0xd643c345a7810e 0x261e3b38071010e 0xda43ca82130db9))) (q (q (w 0x116a4c4c45d11fe 0x14cc12642a7854e 0x9e42b280cb042e 0x16e445088d10242) (w 0x10fc3c4424d8512 0x16e6520864a887f 0x2e4068899512f9 0x13c2dc8049025a)) (q (w 0x60436e863d0f0e 0x12607b84650f1a 0x34415f86a50b85 0x1e3437e80f7029e) (w 0x1e0402e846511da 0x1ec2c840b9854a 0x35c06c813f0c46 0x2824439833706e6)))))) (q (q (q (q (q (w 0x53c2bb89bd10b2 0x4b403582bf0756 0x12410987950172 0x1e3c39d878501ee) (w 0x1bf41fc88ed0ece 0x1e3414f878100ba 0x1263cc82a508ca 0x1b743c5842f0f0d)) (q (w 0x1ac033841f0b72 0x4a406882bf067a 0x1bf41fc8049024e 0x1743cc8783053e) (w 0x1194476878d0f02 0xf7404b4049854a 0x193c08440678f02 0x1e1c1f188cf123a))) (q (q (w 0x116c301889d130e 0x19742db813f1312 0xa2412681210b7a 0x92c2b7879b0872) (w 0x1d9c14f82a30196 0x3e4476878100ba 0x11943c6814b0f06 0x19741534097854a)) (q (w 0x52c07c8439049a 0x21e42cc89a68173 0x152415f833b130e 0x2e43cd85710ade) (w 0x12438e814b012e 0x1e643c1829f0546 0x23b43c6878100ba 0x19a024c2a508ca)))) (q (q (q (w 0xb4c17c83210746 0x1e1c109835b09ea 0x1c404389af130e 0x1d9c09e813f01aa) (w 0x12415d82b90302 0x15142b8814b01f2 0x23b405c879b0ade 0x1e0402e84650f1a)) (q (w 0xa7c15282a30f32 0x23b43c085c50f06 0x1e22033c2a508ca 0xd6c16082d30cca) (w 0x21c1b389e28173 0xfe40a780b90f0e 0x84c04c87950dfa 0x4b407b804b00da))) (q (q (w 0xa7c033871d024e 0x1740c087990ece 0x1194476878d0f02 0x19e02482b9054a) (w 0x196c3ca836708bd 0x4fc36e85bb0426 0x170a065c0870c7a 0x32c3c380b900e2)) (q (w 0xfe402488ed0ece 0x1e0437e814f0f32 0x2e615284650f1a 0x4ac3c380870ae5) (w 0x1b410980990f2a 0x107c181804d02f6 0x3dc08381290f16 0x1bf41fc814f0172))))) (q (q (q (q (w 0x19c04b871d019e 0x11943c680490572 0x1e643c18767053e 0xa943c0805d0302) (w 0x1762a482be8093 0x1b42033c4490949 0x15e4538406d801e 0x26622786b0812f)) (q (w 0x220205cc44713bd 0x113453a40cb8892 0x3460b38772819f 0x292a084c58311fd) (w 0x15fc4324121855a 0x5ee2bc89ba8257 0x1872125c2b9127d 0x11fc168424d8b06))) (q (q (w 0xb460b08750854f 0x269219ec47f0e31 0x110443743a3889a 0x4262208108885f) (w 0x932164c57f0591 0x52c39a424d8882 0x153c29544479012 0xa452744a58da6)) (q (w 0x153e06d86fe8053 0x11b424745738f06 0x1640f081ca8b6f 0xb1c24841cb8996) (w 0x16e6336847083c3 0x170e24c831d0979 0x1716267895d0999 0x299c02c81db0391)))) (q (q (q (w 0x1464261461d91b2 0x3c31045198b3e 0x127a310c009001a 0x14d43f5449f910a) (w 0xc0401b463d8fce 0xc0619f806e806f 0xcfe278854b122d 0x24006800f02dd)) (q (w 0x192e00781688a97 0x1e620e3c1d1038d 0xe6c018464f8a6a 0x13ce27985108cbb) (w 0x199620888f50ac9 0x962352c20f0a21 0x167428f46b18442 0x1b4622687048b3b))) (q (q (w 0x1c0a38cc4490e0d 0x134c3874751889e 0x34007869a8ee7 0x2431247818012) (w 0x1e1a312c00f001a 0x1442432c7cf031e 0x3e4392486f89de 0x221609f80cb1103)) (q (w 0x1b1e0e086c7110d 0x11b44ab86a10a3d 0x24842df46a18442 0x70407c872c913b) (w 0x16f4450827704f2 0x41c44048f5910a 0x3ac06d87049103 0x1e0c0e0879291ff)))))))) (q (q (q (q (q (q (q (w 0x3c00488a6927f 0x160442c48a7801a 0x25f607d871e92bb 0x261e37f80dd0f41) (w 0x1c3221fc8ff087d 0x53c37348ff81b6 0x340084989829a 0x3c00486148023)) (q (w 0x226c1a74615801a 0xc0c262489b83ea 0x1da42bb499589aa 0x26761cd841c8ed3) (w 0x275a4c5c44f1315 0x3ac12d49a58af6 0x7cc01e8678934f 0x97c154403d83ee))) (q (q (w 0x26ce07c88368cf3 0x9724ddc16d07b9 0x270e05689c1843e 0x120c0cf823902ed) (w 0x273604387ca9397 0x17f42a984890ed9 0x122642785770d5a 0x221c3c9818f102d)) (q (w 0x135c4ab481783ee 0x30606083dc93b7 0x4fa32fc5b10cbd 0x1a5a4efc10700ea) (w 0xafc17d851305f2 0xc843e3469786ae 0x27c6218861893c7 0x188a4fac8690ab1)))) (q (q (q (w 0x282a4fcc4350862 0x10d44f849ff87ea 0x14d429e88c493e3 0x9941318592918b) (w 0x281618e82be9407 0x281e251818f091d 0x1a563f3863d0d29 0x246a505c07106b5)) (q (w 0x1c453b491b8116 0x2866083838a942b 0x130a511c60d0e09 0xc8c0614a258d0a) (w 0x289e08185848187 0x269626b8a251349 0x28ae289849506b5 0x218a04dc09b0aed))) (q (q (w 0xc0c19087db020e 0x27dc15d8696947f 0x139418b84d08577 0x45419088f28d2f) (w 0x26e41f1846893ef 0x190a234c52b0a66 0x290e3ed88f3020e 0x96a522c3450919)) (q (w 0x237c3324a47887e 0x285c391466591a2 0x50a526c0f91497 0x1612527c27b1146) (w 0x14cc0e14a5581ce 0x295e13888528387 0x15252dc1a30aa5 0xec42a04a5d8852))))) (q (q (q (q (w 0x1a7c07b85d88a83 0x17665218a110c86 0x154a085c10b146d 0x240c25184d512a6) (w 0x290e14a874892a7 0x123c24982ef0961 0x87c4e1864285df 0x255a258c5770bfa)) (q (w 0x11c40c549c389aa 0x16142c7859f0cd6 0x29ae10989dc94bf 0x24c2285c50b0065) (w 0x21543824a6f84ca 0x1f6a539c59914e3 0x9ec07b8107083e 0x50c0738a5e94eb))) (q (q (w 0x29ba52fc21904ea 0x97412b80e704c6 0x16640c784b114be 0x263c2bb85fd10f2) (w 0x297e0dc81bf115e 0x29be3e3808714e1 0x95a446c4751119 0xafa53cc265030e)) (q (w 0x11ac3f286d30ac2 0xc5426284c709ae 0x9dc10b8a750606 0x9ec08387db0fd6) (w 0x21e253ac7e30382 0x87c51b4a7394e6 0x4d412e4a7d81fe 0x61c0684a7f83f2)))) (q (q (q (w 0x40c1438a7f031a 0x1dfc53e8a3704ee 0x15dc2cd85fd1196 0x38407380d0950f) (w 0x63c244825d04ca 0x122611085770bfa 0x280c2c981870ed9 0xa0c244846f0cda)) (q (w 0x1d1c3ef84bf0bb2 0x6e40df85770bfa 0xd62244c221150e 0x1c404387c7147e) (w 0x1fac51fca710bb3 0x2a1e12a814294e3 0x18c42cc8a710edd 0x1fac3c4857d10f2))) (q (q (w 0x136c1034a718f42 0x158c2f581a109ae 0x4d4299858904b6 0x7e4295808100ea) (w 0x12140c7847703e6 0x1f8453a8a6e8bd7 0x9dc08182170bd6 0x15f43a387b704f6)) (q (w 0x291a2f5c7e30fd6 0x2042c2859f0342 0x1edc0f981f900f6 0x29be3c487470fbe) (w 0x40c03d8a87146d 0x6340c3859f0b0a 0x29c42f5828714de 0x166c35f89750efe)))))) (q (q (q (q (q (w 0x29f42cc88cb0bfa 0x21e42bb884f1422 0x1e243a387df0f6e 0x1fac2be87a10ede) (w 0x289e07f8a268bd7 0x1f742be83db14e5 0x7043f187890bb2 0x15f41ed88790c62)) (q (w 0x1f742f587eb0fba 0x17663b787a107b6 0x6340c38a270b3d 0x9dc3bf8a7f050e) (w 0x166c2fe88cb146e 0x166451f45eb8aee 0x7043f188790c62 0x1d1c2be82210bd6))) (q (q (w 0x17643f387b70fbe 0x1dbc3c483db0fba 0x1f822ecc7a10fd6 0x1dbc3c48943111a) (w 0x4544fb86091166 0x1fa42bc88a11422 0x4544fb8a690fd6 0x1fa42bc88a11422)) (q (w 0x14443f2488d8fd6 0x1b8a51fc4d509ae 0x23140fe8a69936e 0x61c51f896b0ac6) (w 0x250c0fa81f903f6 0x22cc2bc87470fbe 0x9ec30186bf0c12 0x231603a8a688c13)))) (q (q (q (w 0x9ec44687e30c12 0x1764526876f0f12 0x18263f587e90f42 0x1824446c2891495) (w 0x18263d085d90fd6 0x9440a2847508d1 0x297c0a1813f0fc2 0x145c3a387df0f6e)) (q (w 0x21e42cc81c10fc6 0x11a62bc8643042e 0x7c44cf8265148d 0x1edc32184690102) (w 0x29343c487470fbe 0x15dc2fe81b9037e 0x38452a44698af2 0x50c0f8825c9287))) (q (q (w 0x9bc53c859f1286 0x16642fe84690506 0x1f7c3db88790aee 0x15e452687890e8e) (w 0x1b8a234c1b9037e 0x240c10289f31256 0x128c247883b0d22 0x13540c782bb0fca)) (q (w 0x13443f0824b08d6 0x23cc4fb82cf09a6 0x7043f18469022a 0x1fa42bc8609036e) (w 0x17643f5876f0f12 0x11c4247424b8f42 0x11a623882ee8577 0x6fc0c68187133d))))) (q (q (q (q (w 0x28fc3f146098372 0x14842b1837b10d6 0x181c30189210d7e 0x884302827703f6) (w 0x1be2302c88d0af2 0x181409c813712b2 0x18f42f5811511e6 0x1d1c3ef87b70af2)) (q (w 0x1fa43f382210fd6 0x248434a46058f12 0x15e43f388af0912 0x118a244c63d0fd6) (w 0xa24391815d137e 0x134c26a846b0b3a 0x45447989f709a2 0x1fac2bc863d0912))) (q (q (w 0x1f8c3f487e70442 0x92c30281b70382 0x1dbc3c487a10bb2 0x118e4ac825a8497) (w 0x62a244c1c11105 0x87c4cf85910b72 0x167628787e489a7 0x11bc28f85410a45)) (q (w 0x167c2c985c90d52 0x14ac0e184988a83 0x6fc08541c388ea 0x14dc058838b0b1e) (w 0x284434f851f0a46 0x25dc262410b8c2e 0x4d423145b98086 0x63c231c27b03f2)))) (q (q (q (w 0x1284251859c8bb3 0x840fb849103f6 0x7ec287459d8036 0x128c00f87e503ee) (w 0x11c424784930942 0x167412d8a030cda 0x17640df81b909a6 0x1d1c3ef87b70fc6)) (q (w 0x70423144d3831e 0x98c2ce893088c7 0x95c12e81bf0372 0x1f7c3db827714f2) (w 0x134a2cec18f0e8e 0x118c3f1859d0442 0x228446585fd131e 0x28442bb88af0962))) (q (q (w 0xa4452144b1831e 0x14ac2998a228b3b 0x11d44578841042e 0x228446584630fc6) (w 0x1f842bb85fd1422 0x95a231c5810962 0x15dc2fe846312b2 0x3e439144638b02)) (q (w 0x60c4bb89568bb3 0xa5c2dc858f0cd6 0x70c13d87e30bb2 0x85c10f824f0c12) (w 0x145c3a387df0f6e 0x17660c681850fc2 0x135425085050fc9 0x11d446c8499129a))))))) (q (q (q (q (q (q (w 0x1f8c0db81eb0c0b 0x6142ec848904ee 0x228425887e108c6 0x22bc4208a1112ea) (w 0x118e2c0884f0d22 0x147a2ecc9590ed9 0x19ac0bb846f0a72 0x181c07f858e8c0f)) (q (w 0x6fc0dc85d9031a 0x25c4244827714f2 0x17f423187e70442 0x28442bb88a10d3e) (w 0x1d1c3ef87b70962 0x92c3b787890f42 0x1f743f4858107b6 0x12c6271851088c7))) (q (q (w 0x17660fd81ff0fca 0x128c3f2820f0a1d 0x138c07846178942 0x185c3f2859d0e92) (w 0x82c28746178946 0x128425186170fca 0x125c16a87c68a1f 0x2163b78013010a)) (q (w 0xe403f89e30d81 0x7cc2ec8085133e 0x1d1c3ef87b703f2 0xafc3b787890f42) (w 0x92c35982170da6 0x1ec2c7403988ea 0x2160bb807f8102 0x17660ea81b903e5)))) (q (q (q (w 0x1f743f4858113e9 0x17b403982068c2f 0x128c25485a3133e 0x1edc12d801b0c2e) (w 0x1fa40c787470fbe 0x99404240738432 0x2163a387df0f6e 0x9bc0fc81f300e6)) (q (w 0x21043f48219043e 0xaea039c18f0bb2 0xaee28b84bf0a1e 0x70451b813503f1) (w 0x280c33682bb0fc6 0x1764039825704ba 0x22bc46585fd131e 0x1f7c3f485810aee))) (q (q (w 0x63c3ee83db0e8e 0x1e24231824b0f42 0x21b43b640738ede 0x1fa42c085770bfa) (w 0x63c03987e70577 0xf6c3b787890f42 0xfc20a40738fba 0x68c01c899f0fb6)) (q (w 0x14c4299837b0aa6 0x1f7c3db84750a56 0x210443c86310e8e 0x6c0f98217115e) (w 0x7e43c485fd04b6 0x1e842bb88cb0ede 0x267c2998a5a8073 0x131c26a803f0ada))))) (q (q (q (q (w 0x1fc335452b92ae 0x1f8c29585a38306 0x21412d801b0072 0x9c413781f903e6) (w 0x1f7c3db8219043e 0x28444ba827f0e8e 0x176445788410bfa 0x1fa42c085771196)) (q (w 0x1cc3f082bb0fce 0x1dbc1ed87dd08c6 0xe612587a10f12 0x1e2401c886d04ad) (w 0x1fa42c085770bfa 0x283201cc3db0fba 0x221c2628957007e 0x121a042c1d503b2))) (q (q (w 0x15b427088870a66 0x131c26a8335007e 0x1724346818312ae 0x2144cf859f0b26) (w 0x9bc12781c30fc6 0x1edc10b8219043e 0x9fc2ad87470fbe 0x61c0c681850fc2)) (q (w 0x150c2b7424f8a2e 0x1f6c35982bf0577 0x121e23a831d020e 0x1a342a984ff09c1) (w 0x10c2b685910a66 0x255c26384d5066a 0x2142c888b70ab6 0x96409a80ad110e)))) (q (q (q (w 0x9fc2dc87470f6e 0x28dc24387e312b2 0x28444ba87e104fe 0x21042bb85fd1196) (w 0x1f8a042c517115e 0x6dc0e081eb0c0a 0x25d43f0824f010a 0x21042bb88cb1422)) (q (w 0x6144278691115e 0x40c2c74085831a 0x2b40fa81d50c0e 0x1d1c3ef87b7026a) (w 0x15dc4658a110d3e 0x93e2c08221146e 0x12fc127895914ad 0x93e2c08221146e))) (q (q (w 0x26e429083ef1431 0x75431f859f0476 0x2b444385910b0a 0x1f7c3db86b1026a) (w 0x232c508869f0e8e 0x8842c085770bfa 0x93c3f185b912b2 0x28444ba827f146e)) (q (w 0x2b63f382210b02 0x148433685390b25 0x181c08580b108de 0x214a085ca110d3e) (w 0x181c2c7810b10da 0x2b40e081bf0372 0x61c04287e70442 0x284434f8039031a)))))) (q (q (q (q (q (w 0x1f7c3db87e90b02 0x1dbc3c487a10e8e 0x118c3ee83db0496 0x1edc03f403980e6) (w 0x150c50240738e8e 0x293413d408588ea 0x96a056c5df1142 0x22842fe827b026a)) (q (w 0x5da085ca110aee 0x1f940ff820300e6 0x7e40f981fb0962 0x8643a387df015a) (w 0x1acc4794073843e 0x1b4c35682bf109e 0x1f8423a81c3063a 0x70e3f38185031e))) (q (q (w 0x15dc127c5fd148d 0x1d22231c7890386 0x82c107859d01e2 0x254a243c4e30962) (w 0x134a27fc6910d5a 0x177445a86031076 0x1f9427f84d38442 0x8843f387e3090e)) (q (w 0x1f844fb82ce89ff 0xed44bc42cf8fce 0x80c4a585530b26 0x143c26984ff0d5a) (w 0x118c24387e5059e 0x70c03981b70372 0x156c3a387df0fc6 0x8843f38219042e)))) (q (q (q (w 0x235c12d40738f12 0x42c09b813904f6 0x42e0e080ad03f2 0x4de03a814d0275) (w 0x182c2cc89b70dc6 0x954526827b0e0a 0x1e2403981c10216 0x2b446281f880e7)) (q (w 0x231452740ad8382 0x7040568255149a 0x15fc3f284870fc6 0x8843f380730aea) (w 0x93c3c440738f12 0x14cc50f8554815b 0x2b435c810b8ade 0x1b8c4398136815b))) (q (q (w 0x42c4db86b90e0a 0x9c413f80ad04aa 0xa32056c78900e6 0x7e441b807f0c26) (w 0x17ec45985990bb2 0x1c1421f825b0bf2 0x156c3c487470f6e 0x1d24259894e8217)) (q (w 0x13bc2a18545057e 0x1f842b8856f09e2 0x15fc3f2810b031e 0x9c413780ad0aea) (w 0x8643f4807304fe 0x1e2411087e7043e 0x1dbc3c487a112b2 0x1ce3f480390496))))) (q (q (q (q (w 0x1b8c03a814d11c1 0x1e2452689b70e0a 0x1e84039876f0fd2 0x21ec0fa40398072) (w 0x109c083866480e7 0x1342056c1071172 0x9da085c1db03ca 0x13a404241378382)) (q (w 0x15641da853e810b 0x236c27041398aa6 0x70e04380ca8277 0x25ca0edc4b9057d) (w 0x285426241e58612 0x93e3b082268497 0x7e2137c4b50a25 0xf4a167c14110f6))) (q (q (w 0x93a1dac2ab055e 0x1b5a127c1650166 0x21c0a0446380ea 0x18c41e48410890f) (w 0x134e4ec85088793 0x2092270c18f1191 0x282227fc82b09c6 0xf264de88790792)) (q (w 0x2824517840b079d 0x18ca205c879137a 0x41c1e4450990e6 0x143e13981f48793) (w 0x195446f83310825 0x4a2290c4251422 0x3c008406980d2 0x90403640118012)))) (q (q (q (w 0x14ae08387828253 0x2092034c29b00d1 0x16b40764553927a 0x846108826e81db) (w 0x2722b6c5f704b9 0x884321409d80c6 0x7860c781e08b3b 0x34004800f0c3d)) (q (w 0x24007861a8b5b 0x1efc45545b9801a 0xa322ecc759101e 0xdfc49745dd90c6) (w 0x148c491827c86ff 0x2860e080a08bdb 0x194a2fbc295067d 0xa442a545098a12))) (q (q (w 0x6642e145f9852a 0x1ccc07c891c8c07 0x2082302c7b11066 0x1eca30bc7ad0382) (w 0x142405c461b8196 0x5fc0c082148173 0x1426043879e842b 0x26230fc7570f59)) (q (w 0x3e436b409981f2 0x18ce43382050dbe 0x102e1f580dd0815 0x3c00680090e99) (w 0x53c0a586f48c7b 0x19962718a888ca7 0x1ec2346c7211411 0x1b7a34ac7f9020e))))))))) (q (q (q (q (q (q (q (q (w 0x53c36a46a980ea 0x55439746f982a2 0x82415447058e22 0x216c346472182b2) (w 0xdf61db837c8d1b 0x17122fbc1810bed 0xd9c42c474789c6 0x186e30d87fa8e93)) (q (w 0x1fea149c2930e41 0xf7a390c7b3020e 0x41c36f47578896 0x50409e80750dca) (w 0x181630288248ec3 0x22b23abc2dd0ead 0x1914328840f0186 0x30e2e182dd0896))) (q (q (w 0x192a207c2dd07bd 0x1f22322c00d0012 0x4f40438509020e 0x2d41f0464b8282) (w 0x56409340b587ba 0x1dbe107826e8ca3 0x22b4288833b1369 0xdcc1be47c785ba)) (q (w 0x26f409586ad06da 0xdf6251884f12ba 0x3ee38f80fb0f45 0x1c92269c4a309a5) (w 0x7d23edc9e7107e 0xfac3f247dd90e2 0xfac3d047df8e22 0x6d401b47e98dfe)))) (q (q (q (w 0xc060f48300806f 0x29723f5c1611395 0x11044ff486d887a 0xcfe0c0833e8883) (w 0x18220e3c163038d 0x120409d460982ca 0x21c60b2899e8277 0x2b242dc44f10b5)) (q (w 0x160422040ad887a 0x11062a189ec887b 0x2b2441c44913bd 0x18e402e40ad8afa) (w 0xfb436a405d8ade 0x2584230488d8de2 0x81437548ab8ade 0x1c1a30bc1c10c2e))) (q (q (w 0x1b5a45ac6e5029a 0x51c4f348b9829a 0x27a40a388b8918b 0xed61da87b69173) (w 0x1e863d083e90f49 0x1862464c5350e2d 0x20d4401437786ee 0x123c01182cc906b)) (q (w 0x236e0a3872691af 0xb32361c2c10d85 0xdc41bb45378a6e 0xe644cc82e686e3) (w 0x6b406143778736 0x30e4e786db0eae 0x9e20d6c39b0831 0x6523abc28901f2))))) (q (q (q (q (w 0x168444485d30002 0x12044ab400182ca 0x8cc0ce800108fa 0x28413d81f903aa) (w 0x25d445981c1110e 0x41c2de85c11142 0x6563d087b08003 0x168604380010385)) (q (w 0x1422e9c08914f5 0x77419f405180b2 0x265a3d0c747129a 0x26d41ab82b90676) (w 0x237e17684909113 0x14c2120c2410915 0xdfa063c0c5018e 0x11343f1437f870e))) (q (q (w 0x112422787c8870f 0x1b0417084788917 0xb860028321128e 0x1f4a3f1c44f0f9d) (w 0x11243f84903889e 0x1fee22487fa923b 0x1c1de83a91335 0xef622787448753)) (q (w 0x1d323a2c44f0fb1 0x11243fa474d8892 0x225622688949247 0x1f923f0c44d0fc1) (w 0xdec4d047e5889a 0xd8c3a985510582 0x1b1441d89251082 0x128c23685750d7e)))) (q (q (q (w 0x24c622487f68d8b 0x24f6491891d1232 0x1b924a7c4490fe5 0x215c50049538892) (w 0xf5e1ed83d71332 0x1f52164c6c50591 0x275423686c5889e 0x135c28186910cfe)) (q (w 0x113c3e849598aea 0x24941bd87528fa3 0x140c18186910832 0x15d4251853512b2) (w 0x256636287d109ae 0x14d43a989371091 0xb2249bc3e311f6 0x8144a942c98a6a))) (q (q (w 0x1fec4a789230d26 0x258c42e46938cde 0xfec1fe838890bb 0xc8c027841e92a7) (w 0x1a740b786da92bb 0x28ea210c2dd0842 0x1e7a4b0c39b07aa 0xc9c20c496b889e)) (q (w 0x113437149739392 0x3dc4a0871c92ef 0xcec2b1841b0512 0x221c0fd851109aa) (w 0x1abc465859b11a2 0x70425085510d72 0x15d447880330dc2 0x11841f1815f02ba)))))) (q (q (q (q (q (w 0xf6c23288fb0a6a 0x113e227878692f3 0x161c1bd876f12f1 0x24943e889990442) (w 0x1d1429a85550d5a 0x15d4227875104ce 0x11841f1811511f6 0x1b1431c896b07b6)) (q (w 0x4541ed84611332 0x36c358497988f6 0x155435c85fd12d6 0xf8c227875104ce) (w 0x1d1447d85350aea 0x9244b088568d73 0xfec36289790d72 0xf6c230899907fa))) (q (q (w 0x12bc22546b9822a 0x1ab4492851d08d6 0xdec1ea85350aaa 0x1ae453183990e8a) (w 0xfec1f186c50aea 0x1d44133899907fa 0x4541ed88fb08c2 0x1aac20c46b9889e)) (q (w 0x1ab4492875306f6 0x18e43a285350aaa 0x26641fe83e30aea 0x23ec230875104ce) (w 0x1f44227811507b6 0xb3231cc7e30d8a 0xbb41a283af0f9a 0x256416489371232)))) (q (q (q (w 0x8c4cc832f078e 0x1ab441d848f06c6 0x1d4413383e31296 0x128c227811507b6) (w 0xb2636287d108da 0xd2c17684830a6d 0xdec26085030ea6 0xf5c124890b09aa)) (q (w 0xb0401182c90e8a 0x24942cb8363091e 0x1ab435a883b0cfe 0x18e448184a31296) (w 0x1b142ba87d108da 0xcbc1fd83e3078e 0x11843a882671332 0x113c08a83db11f6))) (q (q (w 0x25aa011c6b90fc6 0x1ab449285870442 0x1d141bd89031296 0x8c5318399095e) (w 0x99c35c87e308f2 0xfec1fe89990ea2 0x113c362846107c6 0x8e08a83db11f6)) (q (w 0x10744b980bf0779 0x45401883dd0732 0x113c13387508493 0xbb618a89988593) (w 0xf6a1a2c0bf01dd 0x2a0c20c434b85da 0xf72011c0230696 0x11821a2c41d068a))))) (q (q (q (q (w 0x1e22011c3db0046 0x113401c434b889a 0x1442011c02307af 0x238c196833b080a) (w 0x1e2a226c8ad0db6 0x63c0e344498892 0x158c260804508fe 0x88410d848d0926)) (q (w 0xb0426a818b0986 0x22244cb846d108e 0x2494468844d123a 0x1ab4357883b0cfe) (w 0xff438c82670aaa 0xf6c2ba846107c6 0x14d4224848b11e6 0x8c4a7893111ee))) (q (q (w 0x217449e404588f6 0x11b449185350916 0x30c50f8931123a 0x122c47983db008a) (w 0x11ec011894f11ee 0x62e18b8998808b 0x22b44cb84e51331 0x71e23083fd0316)) (q (w 0xc940c58a350841 0x19ba281c3db115a 0x20ec47c8537831e 0x21241ab86ad0582) (w 0x23cc1ed83e30316 0x2474230848b0892 0xf6c0e389230a06 0x23dc29a848b11e6)))) (q (q (q (w 0x8c3fd80451262 0x11241338718808b 0x11ec22680c28a07 0x165e4a983da889b) (w 0x26d41ab833b1401 0x1ab441d83630582 0x11b42cb89231296 0xf8c281844d123a)) (q (w 0x122c49888f308c2 0x23dc4a783db008a 0xff4531444d8046 0x11341ed846107f6) (w 0x8e01188f3008a 0x9641de80d51459 0x14cc2968217018a 0x1a0c2fe88410aaa))) (q (q (w 0x99c1f185750d12 0x1192022c44f0ea2 0x275448183bd8ce2 0x15c18183db008a) (w 0x8c1cd841d0832 0x191c2358477068a 0x1d144e482bd10ae 0x8c1cd87d111f6)) (q (w 0xbb61768344808b 0xe6c20c83db008a 0x99c36840458046 0x57c4f743458696) (w 0xf6c20082f90d9e 0x17f4326444d822a 0x130410b86890072 0x10b41e1846b0a5a))))))) (q (q (q (q (q (q (w 0x8c20c8303089a 0x113e47e83450696 0x25742ab8a411129 0x1141eb4503822a) (w 0x23c40e084c6808b 0x173c33f846b12d6 0x48c2aa89b10d5a 0x15c41f182c90a66)) (q (w 0x215c23084650ad6 0x15d43e888fb1392 0x15c18183db008a 0x8c1cd841d0832) (w 0x8c1cd841905da 0x1354227412387b6 0x8c2268671072a 0xb261ed846508c2))) (q (q (w 0x11dc2168269057d 0x8c28183150592 0x11942308387022a 0x8a2134c12307b6) (w 0xb2620e8531018e 0x22c4bb88cd1079 0x11dc16483a1112a 0xd6c22680710fc2)) (q (w 0xc8c3f283450696 0xafc17c89ed0a8a 0xf8c28183150882 0x48c08a88fd08ca) (w 0x114230802304d2 0x2664124404587b6 0xf6c1cd886b0732 0x140a08ac0450046)))) (q (q (q (w 0x116022811513ee 0x456456833b0ce1 0x2224091c3d50c8d 0xfec08a84770b2e) (w 0x4561ed84651332 0x96c1cf80d513d5 0x12740c2802b02d2 0x17f442085590942)) (q (w 0xb742ba86890d06 0x275451887fa8057 0xcec18c846b0056 0xb74471844b0606) (w 0xf8c011848b115a 0x23dc38c82671332 0xf6c232844911e6 0x37a015c0451246))) (q (q (w 0xd5c16088f9031e 0x20ec1fe80230916 0x1c64133894b0d5a 0x112447983db11ee) (w 0x1a4a124c3e3008a 0x191c1cf874d0cc6 0x92418c83fb07c6 0x253c015891d08ee)) (q (w 0x1c6413381151246 0x266401188f70892 0x11424583db11e6 0x2664124833b1462) (w 0xac48e892308ca 0x23cc24583db022a 0x1184022894f0046 0x14dc2d2402387b6))))) (q (q (q (q (w 0x99c48e82c10946 0x62c38c88ad06ae 0x23dc224857507c6 0x122c01181c71246) (w 0x118402283db11e6 0x2f4069402387b6 0x11634785868057 0x34e2bf85791059)) (q (w 0x4562bc857b1055 0x62e01181070821 0x92637c89890e11 0x1c1a134c14f0e05) (w 0x8c4de42c9829e 0x63c2f181f885db 0x228405643238046 0x34e0698832815b))) (q (q (w 0xd163e483670fe9 0x4f21a5c023109d 0x9f21c3c023117a 0x15fc3e943a19146) (w 0x15fc41043d78fae 0x16043eb43db904a 0x160431044118f96 0x83c1058441914e)) (q (w 0x154c2c088008893 0x113601180190382 0x113e3fc85810fd9 0x2062245c20b0a29) (w 0x1bc2281c81d0afe 0x122a28ac57f06d6 0x454069448b89e2 0x1ba40c786dc81a7)))) (q (q (q (w 0x30606080ee8a6f 0x1b02077c0db0da9 0x63c3ca457588d6 0x53c37f45979032) (w 0xdac03c85e68b4b 0xe1601183848bc7 0x25e13c8945012d 0x50209ec0230279)) (q (w 0x8c1e641418046 0x117e011845e879b 0x4fa22dc02308b5 0x8c0a1413f8046) (w 0x104e01184128287 0x116222ec02308b9 0x8c1e844598046 0xf4e01183d287a3))) (q (q (w 0x10521e7c023079d 0x8c1a744158046 0xd460118350869f 0x243a1a9c02306a5) (w 0x8c48445e78046 0x5ee011817a8c73 0x214a337c02313cd 0x8c4dc46718046)) (q (w 0x15de01185768cff 0x2842341c023115d 0x8c43c46938046 0x1ad601189d68d5f) (w 0x282235cc023146d 0x8c1c646c58046 0x660118018871b 0x2162367c02314b1)))))) (q (q (q (q (q (w 0x8c02a46d18046 0x1be6011895080ab 0x174238cc02310c1 0x8c32a45d18046) (w 0x4ae011812a8cab 0x226a3a2c023106d 0x8c365474d8046 0x1d4601188848d97)) (q (w 0x26ca321c0230c85 0x8c47a47538046 0x1f4601189a48f13 0x17aa244c0230911) (w 0x8c52745eb8046 0x1da601187688fc3 0x13821e4c0230791 0x8c29044e18046))) (q (q (w 0x26e011809a8a43 0x2da205c0230815 0x8c2ce40b78046 0xdf6011837c8b3b) (w 0x13f23eec0230fb9 0x8c16744fd8046 0x1f6e01187da859f 0x23123b0c0230ec1)) (q (w 0x8c33047e38046 0x1a36011868c8cc3 0x284a325c0230c95 0x8c1da47e58046) (w 0x1d260118748876b 0x283a269c02309a5 0x8c24347fb8046 0x121e50b87308047)))) (q (q (q (w 0x1442410ca2f07a1 0xf4a085c4e70216 0x139c28848379182 0x4f441f897c89cf) (w 0x1b8e03a86e29077 0x50241ec0770281 0x1b0c1a8484780ea 0xfc41fb86228d87)) (q (w 0xc240e0874c87e3 0xe4419d82be87ef 0x3dc3fb841d083e 0x141a3a6c13f0196) (w 0x196c348845d0672 0x21c1a8433986da 0xd7c212845c8fef 0xd464738350909f))) (q (q (w 0x1642429c0f9027d 0x1cc0a040d781ae 0x7ca42cc07500e7 0x2a449741f3833e) (w 0xdc05140a98772 0xe761ce89ea8773 0x15da42ec14f0e25 0x21e60a1886190e6)) (q (w 0x217642e86991009 0x272442c60904b5 0x5fc25e409d8112 0x22560e086b8897b) (w 0x20e244dc2f91359 0x36c3894839840a 0x22f62c0882e915f 0xe22460c3830709))))) (q (q (q (q (w 0xae415e8687096a 0x23160ed88908d0f 0x20f2121c2430add 0xc021a8c07706a2) (w 0x23361ac809f009a 0x74e0ec81d304f5 0xd4a468c22104b9 0x88405b48e78606)) (q (w 0x23ce03a813e91e3 0x205c3d484e10f05 0x1f6c41d87a2902f 0x23d651783d28fb7) (w 0x131a3adc75b0d25 0x50a47bc16302ce 0x109c22d48fb810e 0x29603580a491fb))) (q (q (w 0x2882481c6850d69 0x15ee26b857b0696 0xd641ad83150c81 0x242631b86ae8c83) (w 0xd6a01bc037013d 0x1c7224dc49b080a 0x57c0ae86dd0132 0x22cc35a4099828a)) (q (w 0x7e430b861e9217 0xfc497461783ee 0x15403380b1075a 0x4fc00d86310a42) (w 0x3e436286af0b32 0xfe32a82ed05e2 0x188a02ac331061d 0x11821f2c3e507ce)))) (q (q (q (w 0x208435743e79332 0x1b2a410c2c70c3f 0xdd446946cb8a6a 0x1d43bd436f86de) (w 0x243e232815f0dda 0x176248cc4651005 0x163417883f30662 0xa14049887101ea)) (q (w 0x1843f080730b62 0x61c30485bf0b82 0x6343378219043e 0x99c06d88e1070e) (w 0x1e543bd87ad10ce 0x1cbc40787590f7e 0x5740a2890f1056 0x2464388815f0dda))) (q (q (w 0xcd409d40619006 0x24e48184c680e7 0xbc63fa81070f59 0x1ae2198ca490aed) (w 0x228c3ab43f38442 0x176611087530b1b 0x84c01bc0370a25 0xd6c16f8359009a)) (q (w 0x1bc0ac83b8809b 0x144401b833b03d2 0xb7c1ac82130a26 0x20ba01bc04d06b6) (w 0xb04341898f11f2 0xdc4148797031e 0xd6c16e881b0032 0x1be2bf882e809b)))))))) (q (q (q (q (q (q (q (w 0xde01b8829009a 0xf441e983ad071d 0xf8c2308980809b 0x15c40ee84ce83d3) (w 0xb7e43080ca83bb 0x1e821c7c861027d 0x1d342b843b988f2 0x4dc2f5827f1062)) (q (w 0x7e40c28255063a 0x21cc2cd881b0fce 0x15dc19180eb1196 0x1d7440887c110b6) (w 0x11ec0e0808710ba 0xc3426246b9897e 0x6342b8887109aa 0x7e413f8285030e))) (q (q (w 0x25d4459827b04fa 0x4fc2de85c11142 0x1f0450b873101f2 0x704043885d1022) (w 0x6435c88bd100a 0x15e4417474d8f2e 0x1d5c3a688308eaf 0x1ae600c87970d72)) (q (w 0x119a037c06f1051 0x138c2b88a010542 0x4fc2cc86af00de 0x217450b873101f2) (w 0x1ae44118019010e 0x1d36457885a8d73 0x217435c8805117a 0x1d3235cc0190f2e)))) (q (q (q (w 0x217435c88310eae 0x1c4a35cc0190f2e 0x21cc3cb87af0ea6 0x208a243c4870aee) (w 0x7ec25885111386 0x172403d81830fba 0x9ec142859f10e2 0x63c0c3818d0c12)) (q (w 0x99c12c825b0432 0x1d7440887c1105e 0x3e406d801910ba 0x16542de89751142) (w 0x1e5c38987530b7e 0x20c40378a170e62 0x1be3d784870eae 0x1f9c16081e90cd1))) (q (q (w 0x1d4377803706b6 0x1f5400c879700e2 0x201445e87af0d72 0x22bc2f3403780de) (w 0x201445e803710ba 0x1fea01bc79700de 0x21c217406f81b6 0x12c40d7889083d3)) (q (w 0xa1603a87dc84f7 0x18e2243c08706a5 0x20dc06746b980ea 0x53c38646ef81d6) (w 0x1a3c1e747138ffe 0x200a1e7c683117e 0x3740a0468f8fbe 0x11342c087a481bb))))) (q (q (q (q (w 0x109c1e4444d8aa6 0x41c000813e8793 0x16362c6866e8003 0x1bd4391807501b9) (w 0x15fc31040dd8dae 0x15e43b245b98b72 0x214c06e46218c42 0x1d444686e281bb)) (q (w 0x50406e89868daf 0x1b9c2c086f081bb 0xa1607c82848dc7 0x11820edc1db0a25) (w 0x1bba391c2bf1222 0xe5429646ef86f6 0x15f447e47318a86 0xce62c183388e9b))) (q (q (w 0x1f92205c14f0815 0x15fc26947578afa 0xdfe157837e89a7 0x1b2a27ec57f09f9) (w 0x160c3a446cb8af2 0x280446a841e8e93 0x131434081f88ebb 0x18628a80608ecb)) (q (w 0x15fc39980f90f61 0x15fc376451590ce 0x15e437846ed8de2 0x3540a046f38de6) (w 0x25614880948ef7 0x1e5e3d885790f65 0x1cbe399857f0e5d 0x1e863d6857f0f61)))) (q (q (q (w 0x1eb632988db0e11 0x1c0a3d7c24100d9 0x36c3c547b381b6 0x36c33847c18e0e) (w 0x1f56384880704ce 0x45c089804b0259 0x44e3ea878c8097 0x1e7a08bc2670cfd)) (q (w 0x1fe2096c7c9020e 0x3ec09f47d584ce 0x36c16747518ea2 0x1c2406d86c48fbf) (w 0x4c41a747e58f1a 0xfe214803e8fcf 0x1e1c3cf806f0e05 0x242421748058f92))) (q (q (w 0x206e21387d89023 0x49a411c0870fa5 0x206c3e4404b8096 0xf3616383cc9037) (w 0x20a636785cb0ced 0x14c2308c611132d 0x10740b680bf02de 0xe6c018832707ba)) (q (w 0xd844fc4031835a 0x24b20b6c45b08be 0x144c28884a109aa 0x11ac46186b4905f) (w 0x20de184834e9063 0x26a07dc88101f5 0x19cc462485d8382 0x14ac3c5467389c6)))))) (q (q (q (q (q (w 0x2186102882a8a57 0x22b41ad80530841 0x235c2464053946a 0x90e12382428843) (w 0x123a072c0e51381 0x7720cfc1a5033e 0x11d406341dd89d6 0x256c34e831c891b)) (q (w 0x26ea16cc47505b2 0x10b61c986d3085a 0x21d234ec8dd0f25 0x226c15f48818382) (w 0xbd4054488d93f6 0x226e31b83529123 0xafa451c39b0051 0x1052222c44512b6))) (q (q (w 0x22f61c188af820e 0x230e0db81fb0ed1 0x46a462c3170d81 0x1604412411b864a) (w 0x194028805a864b 0x13e044804f0632 0x181a028c7e70825 0x8c430340658c32)) (q (w 0x221c43a85a28113 0xc8c0c142318382 0x167c0bb85c900fe 0x276c11881ff0406) (w 0x28e423242318382 0x29b449343199332 0x722209c6db0e72 0x42e34b83170216)))) (q (q (q (w 0x27f22d1c0db107d 0x181e06d874504ce 0x92a34bc14911e5 0x92e35a85e70d0a) (w 0x188a39cc0db0045 0xbb4368842306c2 0x1abc44b884f07e2 0x1f9e2ed842e8e8b)) (q (w 0x40436280b10829 0x218a20ac6af0c62 0x35c1f8483f8606 0xfc60a6883c81af) (w 0x4aa0a1c1070285 0x145c427ca631192 0x20c432348c98e2a 0x46c0e446478ab6))) (q (q (w 0x1c5c27486a309a2 0x128c46480370c8e 0x22b416083d50e1a 0xff41f18317150a) (w 0x1c542bf83fb1332 0xf5416243178e06 0x4ac29985290ad6 0x1c4423b899907c6)) (q (w 0x1c3438a870312a6 0xdc44db86d4858b 0x14ec0d081cf02ee 0x1be428284c50472) (w 0x128c26b812b09fa 0xf8c38587010dee 0x1ad4342834b0d22 0xc0c38a870f0af2))))) (q (q (q (q (w 0x73c4cb8710839f 0x1c344cc83fd0676 0x48a0e7c2c50e2e 0xb140e7835707f6) (w 0xd8a091c4770e06 0x15fc35a885f147a 0xcf20e7c7150e06 0x158c261823703a2)) (q (w 0x1ab435f86850aa2 0x17441a586b5075e 0x14d42bc817b0d96 0x1b644cb871709aa) (w 0x1c5419787010dee 0x1c5a0e8c70d08da 0x73c29a833b1402 0x11b40e887110256))) (q (q (w 0xf8c3868123006e 0x1c3c4cc871507fa 0x1b6c20287c68247 0x238c28b847b0186) (w 0x1c0c09188ad062a 0x22943e341cf9332 0x1c0c09188ad062a 0x1dec4f541d19332)) (q (w 0x15ac2328525028a 0x112c23589d50e2e 0x21cc34281d10e22 0xb7438785770d6a) (w 0x238c038833b0606 0x26643818123115a 0x1f1a0e7c1cf006e 0x1c5c3888571053e)))) (q (q (q (w 0x73c38a85790afe 0x48c45683150676 0x1c42091c7031332 0x1c0c09181c7062e) (w 0x63c10285e28247 0x26dc37e80df0daa 0x128c2bf812307fa 0xda06fc70d0e2a)) (q (w 0xf8c06f8715109e 0x37e38683fb07fa 0x37c38884e50c21 0x13941de40df9332) (w 0x17242f941c79332 0x764153859f0702 0xa1c37f41cf8a6a 0x1b2c215861902ee))) (q (q (w 0x1c0437b8237039e 0x15fc34189210e16 0x2220e7c4ab034a 0x10ac26f82a70c32) (w 0x1bdc0e785650ac6 0x1afc29a870b0e02 0x15fc34189210696 0x112a044c4ab034a)) (q (w 0xdec1ea851d08d6 0x154404487070732 0xd2c34186ad1242 0xf8c01b853502f6) (w 0x121425f8999065e 0x1c4438a857f01be 0xf545304089838e 0xff42ad808901fa))))))) (q (q (q (q (w 0x2260e380df07f6 0x133446c81dd063d 0x1c5c53184e908ea 0x266406f83fb0112) (w 0xe6c239408987fa 0x12844bd871081bf 0x71e2a8857b0ac6 0x14cc29a80df006d)) (q (w 0x1bfc38a83e3038e 0x1afc35685770b36 0x37e044870f0696 0x37c1448a170de9) (w 0x26743ae40df8dfe 0x15c419d81ac838f 0x21741f9827f006e 0x3dc37e86fb0382))) (q (q (w 0x266406f8717038e 0x37e04486ff0e1e 0x13bc2b8829f0a21 0x15fc38b8711038f) (w 0x1c544cc80df0af2 0xdac10283f681bf 0x1bec03c81c70e22 0x1bfc044870f0246)) (q (w 0x26dc36a80df0e0e 0x1e405c41c79332 0x57436a86f50df6 0x2243878123136e) (w 0x71c38b80df0e0e 0x15ea044c465028a 0x22423040b98a6a 0x14e16e805281bf)))) (q (q (q (w 0x48e03b86c31079 0x234a0e3c88f006d 0x17aa0e7c423084a 0x6dc2f541d18382) (w 0x744387832700b6 0x16e37b87010e16 0x2524235893b0d05 0x15f40e8870f00b6)) (q (w 0xdec11088930e2e 0x43c4ce841d006e 0x1c2c38086f700c6 0x16e37f86fb0dfa) (w 0x1c5c1bd85870e29 0x107437f86fd0442 0x15f401b86831242 0x239c20c410f8e2e))) (q (w 0x21e406a83e10582 0xa41708703010e 0x15d429140298df6 0x1a6c014837b082e) (w 0x248408780f7021a 0x88435786830c6e 0x16c37f86fd006e 0x14c7170afa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135779342),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(12,46),(17,1288072927291637782),(18,127242025229758921382625287),(19,13356040329),(20,41875590792246948786285761740426453016),(21,116562393989269),(22,127008760782983),(24,1094503916765905111),(25,127558852821160),(27,1982578),(28,1753174),(30,3367548648892260790728930442054176270729756678),(31,2596396046595079620666413895909405),(34,111833718681880553656836146),(35,126033247002113479417102347),(36,1450038),(37,8043627180838777684114),(38,846853145309220564801958363154),(39,113813211979915),(40,856755455886031752880697458721),(41,127008090284239),(42,12175256457150223441930),(45,542282722873466095176432492568),(46,9335142504911431237813),(48,8855085744651869233231),(50,276877924064535709366595673838073737355698426647740450),(51,1558296054712582203),(52,9334831712004035788945),(54,98968060395688),(55,4722776342875020197913),(57,307042983687451524422865059874),(63,14942159963120948363279),(66,76473598089726430331855014),(68,123709622509592),(72,8634062634125302005960),(73,576519582752784426),(74,16980533429),(75,309521584070553912365539541018),(76,10552551008594010005558),(77,576493741612023834),(78,7637672708777528352904),(80,11585037213481465954351),(82,7563957791726800871560),(84,16617236399593237087901235419493253126),(86,126039482375448200147861563),(90,1008924528259776662),(91,2066283061724913541134),(92,4612231017211802509372),(96,118761685926067),(97,8929305122594753274063),(99,133605830647955),(101,1288079525166710798),(103,1288077325875019790),(104,29922832695026112912244742),(105,16913399937),(107,16617317561419301641822431885672923142),(110,86446092011550243540959246),(111,15101255704),(114,11437373171306787553299),(118,118477903405421912725274630),(119,79168528375824),(120,1139544312226742453),(125,14631010331),(126,8966198612941531054278),(132,12987016787981905813536),(133,1085496716705767562),(137,123153893031986),(138,16107184253),(139,4722911482202137485337),(141,129758144356491),(144,262473514573395310948597170186),(145,827030392408698227366784401425),(146,2515308503280075497729613917339700),(148,134702188298408),(149,544999334170386520),(150,119860592492571),(155,11585037196439035723823),(156,7627107077052457967525339045756980),(157,307042983687456028022492430370),(158,157232310468630),(159,157232310468622),(160,157232310435854),(161,1288079525166628878),(171,1288077325875019802),(173,15100780689),(180,91819019944070),(181,94018043199622),(182,67797767510161627584789409332214644768),(183,124804368777350),(184,916177787583101432530488442964),(187,14905419600110310195234),(188,92918531571846),(189,563016481593032760),(193,194621209362531),(197,1558296054712647739),(201,10846928735012546469894),(202,123159664336954),(203,1089990971155439762),(204,11275657350),(207,1612345298024603689),(214,133605361377482),(221,2170465435547780508135207559380998),(225,10551947481162623344672),(227,1058472919313989746),(228,11544125578),(229,15906463915),(231,117269494288334069109948482),(232,21270183498708504413061611276277768226),(233,1414190210337841178),(237,1085484072120484009),(239,1950089428668301334),(240,108202698242195238399959087),(242,109411771653779054783848495),(243,16980541613),(244,12322934001327489499183),(249,11142090152090762821673),(264,132506654679185),(266,131953543487632),(274,11289920813158069854226),(275,11289920815357093109778),(276,12081062034),(277,16241819827),(278,16241811602),(280,2219279538096384770845379163306883088590256057274513768466),(288,16980025523),(289,16980058293),(292,15033565217),(293,62566634017987515883192342),(294,508960090381549647),(295,282270278373146871828672757766),(308,113256207859745),(311,132506654736553),(317,139104396075177),(322,17833426938439130822189073),(325,1085470876638642321),(329,101166680875153),(339,2535600816102142132265419658395682),(345,12027736546106740891654),(346,1139544311555596466),(347,14794739153262386675778),(349,139104530112700),(353,7627077366491404415415201427030088),(356,119853277724705),(357,13355924648406880313355),(358,247614002861602096447494873094),(359,1734183115005916004366),(360,2089335797133173826439968242941962),(363,981843547941068854),(364,8966176092743297212554),(367,576510784042172430),(370,65894353330339971014918343),(371,8486475169637500305608),(372,1035947225669755014),(374,576514084792107040),(375,891425031574052344718489354278),(376,131956025983003),(382,15101264029),(384,130302598029450),(386,1139544311555875029),(391,12175256455500821782538),(392,12175328513094859710474),(393,12175328519691929477130),(396,1139543211977154775),(398,127008761258150),(401,4722830383870988599310),(402,128651518361697),(406,8634116677871190270156),(408,576490992228941846),(412,15200626076826045120544),(414,2454431560583041301546289728946210),(415,1139543762806472877),(416,12013904018),(418,8855419053355559501905),(419,138554908418228),(421,3383424),(422,1040450275608019079),(423,1504246261309063182),(424,2951834874649145163793),(425,1504245711217672206),(434,15089733922307694616582),(439,117269494288329120636485649),(443,601709891971112877298493800648),(446,174245177351909006016041879820547385737248),(447,2332724718724998253256490438705158),(450,576511335945879578),(451,2066283055127843782678),(452,1139543212312658120),(453,12470404365078758055954),(454,1504253408134668358),(455,70370891874318),(459,626470506293146374778295845071),(462,8523382168583599734931),(464,1292565532004139034),(465,1012721393541574235948188811274),(467,73148646149317541506957516),(468,8929206034605582499975),(474,188030850195478),(476,1139543762806857958),(480,98967590600758),(484,38690238350585758451458080),(485,133605360902291),(486,12618036865563303231567),(487,8080367529002049134614),(488,1540279456911376406),(489,1540278906820018198),(491,131955220815950),(493,131957099864170),(498,123314123386405015691821122),(499,15101255884),(504,1288072925815160849),(505,4722884429266077171738),(511,15034163414),(513,103915124400182),(516,15034163405),(517,576514084724989977),(518,6510002209),(519,1040450275608486038),(520,123159127793742),(521,1040455773166624936),(522,576510785048805395),(528,59485062437019639940397353020015870024),(534,8966135551550423122054),(535,12322934001327489499150),(542,12987052816778052313120),(543,1753111),(544,1008905284121591937),(545,133605831139541),(546,1094503917571219660),(547,1135030261869674529),(548,1085490667579646081),(550,128657893892139),(551,123159933100122),(553,1135039612953657449),(556,12987084341976316444752),(557,12987084341976316444704),(558,12987084341976316379168),(559,12987084341976047943712),(561,702640709861343247),(564,59822521789457141373682874577469112358),(567,194620672491619),(568,194621209395299),(571,15705358563),(572,16242229475),(573,16242262243),(579,1504245711217672239),(580,4722848401019082522671),(581,139104396050605),(582,1094503917570711699),(587,127008761233542),(589,8560329705973861630129),(591,8523413693231168536710),(594,1135040711928217778),(598,262466865186225991416331493382),(599,1085496717980950733),(600,139104396075184),(606,131957033337013),(617,544997684231667760),(622,1085494518957662409),(624,4722830383871055749134),(627,132506923172013),(630,1040449725315375251),(633,132504909906093),(636,76171292834334579537576138),(639,1139541005906608234),(641,131956831428710),(644,113253590360079),(645,8892398123648451748008),(646,133605831098514),(647,91276150149420264703877134),(650,131951865372699),(652,492747810991224017340240771176099479879714),(656,4722803382066446860314),(659,8707921672962785788108),(661,14630174747),(667,1035907082286850064),(671,13724936101522781667380),(672,4125806661722910743014263376384913609589063714),(677,124806650757288),(678,7822266262949580742796),(679,3892764695),(681,15704457259),(683,14698496147),(686,134704738779336),(688,1135039612953878729),(694,16624574905800796888285198),(697,475159),(699,3539072),(706,14351864145614343323654),(708,14499438098204019736582),(709,14647012050793696149510),(710,4611951758295341178902),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,3449143),(715,1080990361922691111),(716,3514655),(717,3547451),(718,4722884429816101527578),(719,14315123789751604543522),(720,2312459644815663563120083932143648),(721,10551947470167238508569),(722,6510034977),(723,113253321924623),(726,810742502202245148),(728,3449113),(729,3514649),(730,3547417),(731,13208386729564038815782),(732,1080962878159519873),(733,3383583),(737,1080990919329906854),(738,129758144512172),(739,932325396946477110),(740,3187043),(741,3187015),(742,3186983),(743,1094498968963571890),(744,576524531696156754),(745,129206508986507),(746,2515266406971510306941989988876316),(747,118761684885527),(748,4612203964823819755545),(749,14698102859),(750,57495520299320238845096499909224529946),(755,70370891841550),(757,21270183481367067735327128900281384994),(758,34760233245086644238106650),(759,3186995),(763,139104463233197),(764,139103456174248),(766,3547447),(769,1080990919329906822),(770,11585690314049026195503),(771,4464359791306953932825),(772,247607957310063223079140941863),(774,13872496542762679066649),(778,1035926881885814886),(779,91282754871981364071415822),(780,14942313105852063088706),(781,10552672637123050078222),(782,1094504467595583665),(783,576509136654090262),(784,1135006073687965825),(785,15052993570294320398402),(786,1053941280395296874),(788,16980476061),(789,3187019),(792,3514715),(793,8855139796090580492315),(794,3481935),(795,3514703),(796,1771099121151471960078),(798,981883686357368922),(800,1040451924674601102),(801,576493741612089370),(802,98967590600871),(804,1094498968963571858),(805,10552519508133482332182),(806,1396163716999209010),(807,68727329415222),(808,846763051944411281),(809,10469777441),(810,576514084792041504),(812,563003285842886688),(814,1094495120471548039),(815,2892057),(816,576527279736946744),(817,118211392708743),(818,1139543212648358057),(820,576509136654090295),(823,1288061931168702486),(824,576491542320398358),(825,9335147008513407549609),(828,103365905481785),(831,576527280542253112),(832,2973999),(833,3440768),(834,3481963),(835,1139543212648145065),(837,1085496717980852429),(838,7600761190282103619606),(839,1080987070233444441),(841,3408000),(842,14630715419),(843,1288055333897584657),(844,1843233),(845,80273610948632),(846,1053968764360220726),(847,3416435),(848,287236849716500806075570118703),(850,16175169705),(852,79168729899023),(853,9298244509318107455688),(855,3506304),(856,11437499272096421175318),(857,1139539913509396685),(858,3473536),(860,1771099121151471960081),(861,16980541601),(862,1139531116543705242),(864,129207784521866),(866,70370891874326),(867,32644945066125572801159182),(868,16175169681),(870,32644945066119525420056590),(871,846849518089030855946956030024),(872,576514084523606048),(873,133605831123122),(875,963849491067559951),(877,1040455773166624934),(880,113259361722383),(881,123154967044112),(886,131951060066320),(887,7784917850759610236942),(889,138548129832976),(898,1080949679992872993),(905,126458870415393),(908,4722884455657577693222),(909,1612398074918617126),(912,138553095847963),(913,1085491219483164848),(919,131951865372700),(920,1139544311086096562),(923,1040449725651321031),(924,10551893424772149936153),(926,80273610948662),(928,98967590600762),(930,8275540061166663158907882950623257),(931,1139543212648317100),(932,508960090113040416),(934,12987070831177367224352),(936,1288149350664634382),(937,1288061932712206361),(939,563003285641101341),(941,576524531696025650),(944,10552519474048621871126),(946,32644945066118975328665614),(948,576487143736950822),(950,11437499272096421175334),(951,16175128745),(952,977399330801049742),(953,1017924577869512728),(954,1044962121573064870),(955,13060772240176380764199),(956,1040450275608436886),(958,1035951066040360999),(959,11585118260682304167978),(960,98967590600728),(964,4746623636261940145002764738756622),(971,16912490554),(976,16107184186),(982,15033663521),(983,139100234809512),(985,113254932602903),(992,14630469655),(1000,563012083009732650),(1002,981834200615673881),(1005,1288149350664634390),(1006,1771099123350495248398),(1007,16624464202816157068238862),(1008,2213875024314650247182),(1009,1288061930967343126),(1010,1008876691717881882),(1011,100953386305342292403806222),(1012,117654254460986),(1013,1819518574713471015),(1019,1504246261309030447),(1021,576510784042172438),(1026,981897977055002656),(1032,4722875442959154233358),(1035,91282533493029285021474830),(1037,9298140911124588765262),(1040,4722830402015615115286),(1041,1080977167783157775),(1044,893896075285153764909821575240),(1047,596740296394545835536370335800),(1050,1080987065535692849),(1051,12322906976431257542670),(1052,1360149213027319825),(1053,1288115261442097174),(1055,12766061198457352970266),(1056,3449209),(1057,123151745507355),(1058,1094503917638443206),(1059,1288055334098878481),(1060,13872496542763753201752),(1061,126458467762203),(1062,129207784546474),(1064,12416606354),(1065,1288061931168702478),(1066,1288082823433101326),(1067,130306826453197),(1068,1771099123350495215633),(1069,576504186167099414),(1070,4722848401019082498074),(1071,3481959),(1072,1080929884555304977),(1073,12765709902292852490266),(1074,1035941169227751463),(1075,131951865233435),(1076,15034138713),(1077,129207314825423),(1078,12765583798204147130397),(1079,139104395829424),(1080,2028404386284037923462673126735878),(1081,3547423),(1082,11142297321521979711530),(1083,963883576465236046),(1084,70370489188366),(1085,2482463),(1086,13892698183),(1087,13577312604388730871887),(1088,91277847448039477437923375),(1089,10551947470166701637649),(1090,51509613241051774149857492653679403030),(1091,11142315338119512449038),(1092,8892384612299277197510),(1093,14020088512500382261301),(1094,1058466323519627468),(1095,1094503917571063974),(1096,136128400686889749762659555718424179056646),(1098,4722848400468722704410),(1099,3514721),(1100,1094503917638443174),(1101,1932087675817869326),(1102,3039519),(1103,316941969902793790644325449754),(1104,3416379),(1105,1094495120403849351),(1107,1008905284121591904),(1108,316941969755170293510409076768),(1109,1139543761732731060),(1111,1558295504352788539),(1112,120410416455834),(1113,3481903),(1114,119856431841313),(1115,224308023312483),(1116,10470162465),(1117,16175136913),(1118,12765664862997775466555),(1119,3449175),(1120,4722884447410435317786),(1121,797231150879072294),(1122,1058470171139219594),(1123,2547999),(1125,3547439),(1126,71636492556932600411832456),(1127,123159664336950),(1128,11437499272096353927190),(1129,14315123807345938333762),(1135,13208337187767570735142),(1136,36572035410388215885144078),(1137,127008023109774),(1138,118211393167502),(1140,16913268865),(1141,16107962497),(1142,15033442358),(1143,113812742209670),(1144,34758794281953104350093326),(1145,1288055334098911249),(1146,1932092074401251350),(1147,199018785882147),(1149,1288072927291588630),(1151,126450682748951),(1152,133605831221461),(1154,1085494518957547689),(1155,126458870636646),(1157,2482304),(1158,126454307012635),(1161,103365435777184),(1162,139104396075189),(1163,1139544862318100653),(1165,127007485730951),(1167,1515693),(1168,3449203),(1172,1035947767102824487),(1173,15101264017),(1177,113643749955256794804297784),(1178,13208332681418425950255),(1180,11142315338119445266446),(1183,128646484713515),(1184,11585073224686030372890),(1185,14351864157160289263626),(1187,1058466322848465038),(1190,1139543212648317098),(1194,927808048926761015),(1195,13355929156955920621615),(1198,14698537099),(1199,13651108582383788974135),(1201,13892149319),(1202,1044962122311016615),(1203,16980082805),(1204,8892398125847945208020),(1206,127008761233547),(1207,16980476085),(1208,11585073225236054728730),(1210,3416427),(1215,129207314800782),(1217,38689205292379183065022486),(1218,127007486189710),(1221,2914918868503589240846),(1222,139103993176252),(1223,3449191),(1224,1080977166776803382),(1225,118211594494102),(1226,1630433370859986986),(1227,132506990723272),(1228,123709622509772),(1229,968389382498336903),(1230,133605361377434),(1233,1139543212648243404),(1235,1396163716999208998),(1236,1094495120471548054),(1237,133605361361050),(1238,129207314800838),(1239,9664118799),(1243,1843345),(1250,1099011915513651410),(1251,1292566082363932698),(1252,1053962723422486732),(1254,1008919572671488015),(1255,1044962122311327951),(1256,132506990739625),(1257,1843389),(1261,109412398870107956040917039),(1262,16174678121),(1264,1013398437247467658),(1266,12685041810),(1269,1040449725517127830),(1270,1139544862251368652),(1272,122408351372412926619615298),(1277,1058466323519676623),(1280,139104463192281),(1283,108203325476538538166509615),(1285,13893156879),(1291,1843357),(1293,1058462474557808840),(1294,16175136993),(1298,1914089222441812010),(1299,14351864159359312551942),(1300,123709421158600),(1301,8892371099850389192846),(1303,3514711),(1305,968389382498762887),(1314,108202698242201285848326219),(1316,1950088878576943126),(1320,14462706768234112671750),(1321,129207784661199),(1328,9298253517067185193170),(1329,1139543762404016328),(1330,129207784562827),(1331,1094504467595583690),(1333,16174424169),(1339,13892698187),(1340,11437526291494759424041),(1343,767614100285683728870908674075),(1344,129206509478030),(1348,132506990731433),(1349,127008761372879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2208577 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97443c82750645 0xf8438180d5010e 0x63c24982c1128e 0x192423584750e1a) (w 0x1bfc37e80071146 0x217c2bb85fd0736 0x4344ce410f8d6a 0x1c5c2be810f0d36)) (q (w 0xa602d86fb0052 0x11ac26383030359 0x85c11080370b9e 0x70435a81d10d0a) (w 0x86410f8230821b 0x74446586850442 0xa2087c5770d6a 0x192423b84c90c52))) (q (q (w 0x74438741d98796 0x1bdc38b80290afa 0x1bec37e870b0e02 0x160c40841dd8dfe) (w 0x25343818711010e 0x14cc350870f0642 0x15c42b784d50396 0x11e411081dd052e)) (q (w 0x1bf418181d9006e 0x72e37d870d0dfe 0x1c3c0e0846d0bd9 0xdc23c82210d82) (w 0x107c0d6837b01ee 0x1c3437f86fb0832 0x72e02d86fd0396 0xa42be810d0e1d)))) (q (q (q (w 0x1c2c38086f70e2e 0xa637f86fb0dfa 0x6b407b83f3006d 0x1a142628303083e) (w 0x160438a410d8d6a 0x4360e0810c83b3 0x1c0a018c4450061 0x1b04529830303d2)) (q (w 0x18dc490851f08d6 0x88437d86af0d06 0x138c3888031006e 0x764086870f131a) (w 0x15c42b784d50a66 0x16c0e58029052e 0x1bec37f87ad0492 0xa60a286fd0e12))) (q (q (w 0xda018c2370b3d 0x1dc3c3405b815a 0x76438440778dba 0x1bc40a88806815b) (w 0x72e42c86e6821b 0x1fe20ecc58108bd 0xf4c1c1870707da 0x3e435441dd87a2)) (q (w 0x179c23186c50bce 0x8c634c814083d3 0xa2603a89b70dd5 0x3e413388850c0d) (w 0x1ac44638230853f 0x20043c9828901b6 0x8c63c98267064a 0x36c2df8595053d))))) (q (q (q (q (w 0x1e4c0ae872d0ea6 0xc9440087bd101a 0x1c3c192880108ca 0x1132144c7ab0aa6) (w 0x86c0dd429f88ca 0x9640c3818d0446 0x15fc3cc41bb84b6 0x7043d0421b8f2a)) (q (w 0x76c3a042c58512 0x15bc27884ef0a86 0xa9415080950ae2 0x16fc2ca81bb006e) (w 0x1e5c03a82670282 0x57c37f86df0aa6 0x7043d3879d089a 0xb1414f81450512))) (q (q (w 0x1c5c2bc87148377 0x1e0c2a781ba853f 0x20020ddc2890382 0x36c0564289864a) (w 0x43442c40ad91da 0x72a086c1bb0de2 0x2b408685810492 0x2b60fd82130376)) (q (w 0x436105820f0f5d 0x72e038835b0dc1 0xb163cd85790f31 0xa7c379885901b6) (w 0xc5e23282e1828a 0x84c056810d0376 0xa1437640ad83f6 0x5140ae815f0e5e)))) (q (q (q (w 0xa1623288ea821b 0x20aa056c0ad054a 0x81403a871111c2 0x57c08685150dda) (w 0x86c232814502ba 0x76c09442a58f42 0xa9428884f109de 0x8ac2b782170a86)) (q (w 0x1d4218fc0ad0376 0xc7a192c0fb0742 0x1dbc23b431f8482 0x32448b852900da) (w 0x12e4289406d8452 0xafc28884f10252 0x23ac056806d0a86 0x2b44378241063e))) (q (q (w 0x8aa036c31f11d6 0x1e0a036c06d0482 0x2dc16240998132 0x514379829f00ea) (w 0x1b4474412982be 0x1d44db86f28483 0x604480822a863f 0xd6419d84f7057e)) (q (w 0x232193c5611456 0xcbe116800b136e 0xb419789011451 0x1c1a0432f8826) (w 0x26dc19d88ef09ee 0xc9c197849506ae 0x15843b785130a22 0x3240d6822c864f)))))) (q (q (q (q (q (w 0xaf442b833b0802 0x5140ae83250122 0x1584193846108ca 0x2462888797042e) (w 0xc940bf85570451 0x5140ae84bb0d56 0x85c230846505fe 0x24628980910f2e)) (q (w 0x8b606d80df087d 0x90418f809101a5 0x1b60dd80ad00da 0x22e406e409193a6) (w 0x376107800e815b 0x90603a81490fb9 0xf1418282e90395 0x15a41808389013e))) (q (q (w 0x144c28884b9036a 0x2ec06e826f08ee 0x1104003800b0192 0xa5c14a89e50456) (w 0x1c4048806d047e 0x1ec204fc09111d2 0xe205dc7a50b02 0x16643c4899d019e)) (q (w 0x9fc0dd82770c16 0x2ec3d6821700da 0x279411588ed018a 0x244036823f052e) (w 0x23ac04888e9013e 0x1d43ef406d8122 0xa7c16286f3031e 0x15e440e4091828a)))) (q (q (q (w 0x36c3f0409f903e 0xa7c39a807501f2 0x214a064c2c502ba 0x1d407c8149138e) (w 0x205428c882681bb 0x1e5c30282210af2 0x5260b282c50376 0x17c0a48073008d)) (q (w 0x4a443882710466 0x20543e280c90e6a 0x25d4302857904ce 0x5840c685bd1142) (w 0x80406d82cf0282 0x244162879703fa 0x57c14f82e10de6 0x13ec0dd814502ba))) (q (q (w 0x23a423288e9063e 0x17e2988036808f 0x1aea064c31908c1 0x118417f80c90aba) (w 0x3260238a1d08ca 0xafc14885490add 0x52627884ef0882 0x14444b781e30881)) (q (w 0x11ec24d41cb8ae2 0x12cc16a80950a26 0x72c27881490882 0x11b401b41e38ede) (w 0x110426a80950986 0x8ae107820b0396 0x135424889630ec9 0x8ac28985110942))))) (q (q (q (q (w 0x177c2f08975131e 0x78c483818f03f2 0x11c47682890376 0x1102115c0c90822) (w 0x8aa11fca8912de 0xaf606486e300ea 0x241a11fc149047d 0xdc29986a103c6)) (q (w 0x23b414480950ade 0x84c28880bb09aa 0x11c14880c90822 0x56446640bb857a) (w 0x6d411580710146 0x144427880bb0882 0x11c15e82131176 0x110205dc0c90822))) (q (q (w 0xf32064c2950522 0x7820dac37b10d2 0x113c2e7803913ba 0x1d942f08309131e) (w 0x1b40dd808703f2 0x135410782890176 0x11dc476818f0d4a 0x1dbc48341e3890a)) (q (w 0x9bc48341e383c6 0x7e434084c28457 0x8ac15ec18f08da 0x13540f18037010e) (w 0x2ec0dd820f0d4a 0x14ba0f1c8ed0512 0x122c2208545036a 0x173c01c81e10942)))) (q (q (q (w 0xc2445f898f089e 0x7e43b280370bc2 0x11dc483818f057a 0xa2405d806d0376) (w 0x6d602381e311da 0x25d4261846b0065 0x144c0fd81f50bbe 0x78c14481bb0966)) (q (w 0x17dc11f41e1836a 0x7840f180470a2e 0x82c43741b5836a 0x1b4c15a82bf0882) (w 0x7ec0a485108457 0x130c34488cb03ea 0x6d401b822b08d6 0xa2403681bb03c2))) (q (q (w 0x15c20a4c04703c6 0x13540e540c98192 0x78c05d80870292 0x278420f4149808e) (w 0x1b1c184863d08ca 0x443a0832b00f2 0xd0c312800f001a 0x7ec1098095001b)) (q (w 0x15c427784f109aa 0x3e02380bb0292 0x1c8a008c095008d 0x3c008854b0da6) (w 0x1b42b884f109de 0x127a007c0470292 0x21c15e861507ce 0xf0431280090c8a))))))) (q (q (q (q (q (q (w 0x52405d83430376 0x1354007847b006e 0x2602384ef09e2 0x5242b785490e45) (w 0x26004804709de 0x13ec27f82310e1d 0x22d439c4011808e 0x440f2878b0e0e)) (q (w 0x177c2f289750b32 0xd0c0dd86e103ea 0x3c26a80370176 0x46004821303f6) (w 0x11844cc8549074d 0x1e4366406d8ade 0x1eac3d186df0612 0x84c006806d0022))) (q (q (w 0x13c4277800903f6 0xd0c02381bb09aa 0x15c400781490176 0x36c3c04009808e) (w 0xf0404380f90fc2 0xa5414885ad0e82 0x6ec004827f052e 0x1ea2004c0bb008e)) (q (w 0xc243b2818f0ede 0x1eac3c187a30a12 0x2405d83430376 0x1ce406f80ac801b) (w 0x464e98148801f 0xefc181841905ad 0x21bc26a8723098a 0x25d410785710ade)))) (q (q (q (w 0x1e4c23280990b7a 0x11c0a480bb0376 0x144a036c0110012 0x1e610782a90366) (w 0xdc07d89410019 0x15bc1df85431392 0x76c2de84d51142 0xd0c007851110de)) (q (w 0x57c0ae8145041e 0x21c004801100f2 0x6ec02380bb0292 0xc1c09d400980da) (w 0x60c2c78957098e 0x3610f818f031a 0x165a007c87104ed 0x7e40fa8537040a))) (q (q (w 0x1bb2008c0090376 0x23ac0dd815f01ba 0x43423240478012 0x2447587a10376) (w 0x4443d869680db 0x1e600482848023 0x1bb439780750021 0x9c403c815f02ba)) (q (w 0x1e840dd8485054a 0x130a008c00911d6 0x17240c184c700e6 0x203c2de859f12ea) (w 0x81434b82810eb2 0x57437686330e5e 0xf6c2ad81bb02be 0x24475819b0f42))))) (q (q (q (q (w 0x44475846503aa 0x11c39740118012 0x1b4008807902ba 0x4600487a111d6) (w 0x2dc0fc85c90019 0x22cc0bb859f04ce 0x1efc415871112ea 0x16f42e08759101e)) (q (w 0x1a5c1408201040a 0x11c28a80750482 0x57c0ae86ed0e5e 0x16e40e68079028a) (w 0x86c475855b0376 0xdc04a87a107b6 0x1bb2006c0110012 0x166434b8011936e))) (q (q (w 0x6ec28a827d0c16 0x343d0822111d6 0x285c004872f0436 0x16e2006c00911d6) (w 0x34a023c2950522 0x1d4a004c00d0012 0x120c23e851f113a 0x53435c400d8442)) (q (w 0x84c379806d81b6 0x1ce16280d303f6 0x9404f82c1111d 0x4c01a848f0332) (w 0x884438803708e2 0x144c2508797037e 0x1f0c40985930cda 0x263c12e825b04ce)))) (q (q (q (w 0xb3c2df81630b2a 0x1cc0a0820103fa 0x1bcc036807501b6 0xa7c232814502be) (w 0x2425f80d3058a 0x99c4304013845e 0x1bb406d838700da 0x574258821b0a2a)) (q (w 0x24154814502be 0x94123856e804b 0x15fc38840358522 0xd438a84b100e7) (w 0x245438840358012 0x1e600487150afe 0x4c04cc9150011 0x2b44db8214815b))) (q (q (w 0x1e5a009c013006a 0x53401ac2c511e2 0x1bcc14f82c504ce 0xc5a056c0370d92) (w 0x171205dc1f103de 0x27c05680dd88ea 0x240c082c5031e 0xb82056c6c90176)) (q (w 0x7c40f7846502be 0x111401a80368177 0x27c232814508c2 0xa7c1628267031e) (w 0x2ec00480ad09ca 0x1e5a01ac0990026 0x11940ae87330bb2 0x26441982c5053e)))))) (q (q (q (q (q (w 0x24044b440ad806a 0x2b401b889908ea 0x63c04f81850012 0x2b604c8013058a) (w 0x4a439982530b19 0x20cc162814502ba 0xdc3cb822108ca 0xb140c7809f01ba)) (q (w 0x4c04c80090302 0x150201ac035015a 0x9f40dc800d0c0e 0x19bc2de88a10d3e) (w 0x285c3978515028e 0x11d406d80370442 0x63c28187a10b86 0x45410d8079030e))) (q (q (w 0x6140b0803501a6 0x2425f822f0026 0x16e42758570801b 0x4e0238009001a) (w 0xd6004854b0e8d 0x4c01a820b0961 0x139a009c00d0012 0x4c06986210416)) (q (w 0x204a006c009001a 0x34a009c8150af2 0x11a201ac00d0ede 0x1e5c2e4867d0bb2) (w 0x167c2c988330e66 0x58c0fe826104ce 0x63c048806d04b6 0x11940ae8035013e)))) (q (q (q (w 0x4c27d819b097e 0x5042df898f0b2a 0x53403a82c501b6 0x344db86f3053e) (w 0x1182009c00901a6 0x223c25b8a6307f6 0x6ac0124035893a 0x960068013030a)) (q (w 0xb741eb806106a1 0x114401a808f0582 0x2400680130cca 0xf4c1bd89c4806b) (w 0x223c2e282c1010a 0xd401c88ab08ea 0x5042df88bf004a 0x5f40bf80db029a))) (q (q (w 0x24006801300ea 0xd60398714804b 0x86c01a80250021 0x2400680130cca) (w 0x6bc44c88aa8023 0x4c008817f0352 0xa12008c009001a 0x4c33280110542)) (q (w 0x123a008c009001a 0x172431c84710a02 0x6e4438859f0102 0x63c00484bf037e) (w 0x7fc43840258442 0x7e443a808100f6 0x1f0c409875f004a 0x984133825d1056))))) (q (q (q (q (w 0xe1c2ca898f1166 0x51c07c85bf0b82 0x36c3d0818f0ea6 0x285c39740258436) (w 0x140c006819b004a 0x19cc1dc40258022 0x9401a40478d0e 0x340098011008e)) (q (w 0xa2c124400d8012 0x21c0a14011828a 0x138c33280c88027 0x2400688e911d6) (w 0x12c410585c4804b 0x23a4475803589c6 0x17e2023c009001a 0x23ac00488e904f6))) (q (q (w 0x1122030c047001a 0x11e403084b101e2 0x23a42718025008e 0x64004800d11d6) (w 0x3618480508013 0x960048087071d 0x58c0b281610ad9 0x29842a389c4808f)) (q (w 0x8840f8833080a3 0xda030c00907e6 0x151401b406d8736 0x1e6296803680e7) (w 0x11ea042c475006d 0x149401b40918a2e 0x27e004845e8133 0x1552056c00908b5)))) (q (q (q (w 0x242ac40bb8012 0x34e00485508193 0xda078c393006d 0xe7c01b410d872a) (w 0x4a60048506822b 0x141209dc0090acd 0x242b141438012 0x5f6004845c8293)) (q (w 0x15920c0c00908b1 0x242f341a98012 0x6d628b8478835f 0xbb20ddc0091265) (w 0x26ac01b41cb8012 0x76e00488a8839b 0x260a0f0c0090ce1 0x2444f41e38012))) (q (q (w 0x806004866883df 0xda102ca61006d 0x211401b420f860a 0x86e004834a842b) (w 0xb0a115c0090cfd 0x242bb42318012 0x9060048682847f 0x1aba129c0090d25)) (q (w 0x2435a42618012 0x9f6369803684f7 0xda140c0090d89 0x145c500428594ce) (w 0x3f607e80368513 0xda145c3cb006d 0x2436842958c92 0xa8627c8036853f)))))))) (q (q (q (q (q (q (q (w 0x1742152c0090e31 0x240401b42b58012 0xb0e2528036857b 0x1952162c65d006d) (w 0x145c19f42cf8012 0xb86221803685af 0x190a174c50d006d 0x267401b42ed8012)) (q (w 0xc1600484888603 0x4e2183c61d006d 0x242f541398012 0xc5e00487688613) (w 0x216a18cc00909c1 0x24290431f8012 0x26e004809a864b 0x1672193c0090815))) (q (q (w 0x241be432b8012 0x30e28b80c2865f 0x172198c9c5006d 0xddc01b405d8a2e) (w 0xcfe00486608677 0x1fea1a0c0090d19 0x145c1d443438012 0x31e06380368697)) (q (w 0xda191c0090645 0x241c241ad835a 0xd8e00488c086a3 0x242a1b5c009102d) (w 0x241f943718012 0x1be004806e86ef 0x20821bec899006d 0x2404943818012)))) (q (q (q (w 0xfe004803e8127 0x21e21c2c009079d 0x2430f43898012 0xe4e00483c8871f) (w 0x1d6a0cbc517032d 0x1cc401b43958012 0xe6e004882e8733 0x45a1cfc0091129)) (q (w 0x2408941178012 0xb7e00482de8227 0x20120b6c00902d9 0x243f243a18012) (w 0xaee15d8036874f 0x217216cc2d9006d 0x123401b43a98012 0xef622280368773))) (q (q (w 0x230a1dfc0090e89 0x10b401b43c58012 0xf2e4d480368793 0x1052125c0090495) (w 0x240e843cf8012 0x43e004810e83a3 0xda004c00903d1 0x37401b4095812a)) (q (w 0xde028803681bb 0x14613d846d1449 0x7a63f683e90ff1 0xf46403886d0e65) (w 0x1cb21e9c22103c1 0x8841cf43d78296 0xf9e0aa875687b7 0x1b7416e85c706b5))))) (q (q (q (q (w 0xfb63a483790f0e 0x1c740a989b70db9 0x26bc429415381be 0x16640a989b707e7) (w 0x54e3c1871d04c2 0x14e402a833d1489 0x5c426081c5037a 0x1cec3c8869d00a2)) (q (w 0x1a141208921131e 0x18ac15b863b04f6 0x12fc3c2878f11a6 0x1e1c3a4879480ab) (w 0x1544e784dd02e3 0xa7c1e384bf0122 0x15617f82eb07c6 0x1e4c4d189ad02e1))) (q (q (w 0x1e2c1f182f900aa 0x27ec4d1817080ab 0x1dbc34e417187c6 0x5c43c989ed0982) (w 0x106414883030782 0xf0c1c8856f03ce 0x13542048055057e 0x10dc219878b0512)) (q (w 0x72c342879b0852 0xf8c3cc827b07ce 0x54c3c681550f06 0xa0202ac6fd0e3a) (w 0x15421f4153887e 0x16643f1878280ab 0x15438e86fd04c2 0x12602482a880ab)))) (q (q (q (w 0x9020aaca1700a9 0x35405a4171917e 0xf8c20681ca838b 0x8aa0f3c1550f1a) (w 0xa5c024825f12ce 0x874032422b87c6 0x4ac05c84ab09be 0x13544e88795054e)) (q (w 0x12413f84030292 0x12843c2873b0f1e 0x10c4069825f034a 0x1e6c327817b086a) (w 0x1541f181e70456 0x1ab43cc81550f1a 0x904490821b0d7e 0x53c3c640498f06))) (q (q (w 0x10fa032c6fd0d32 0x8fa05cc0d5081e 0x5ee09f812b90e6 0x5760ae815508cd) (w 0xb5a0d2c2df0f15 0x217c13d41e78536 0xf443fc4289891e 0x6960d287828523)) (q (w 0xe2214dc9130331 0x17f411f406180c2 0x1c940a587ec854f 0x61c10181f685af) (w 0x4ce09989430b3e 0x8dc14681d503e9 0x1fac28f41f784e6 0xc140dc82ff88de)))))) (q (q (q (q (q (w 0x19ac30981f704ee 0x3fc0c7818d0b1e 0x78412e81030262 0x17f4465822100c2) (w 0x904490823f0b36 0x1db43bb851e83ef 0x4cc33582370476 0xddc0dc81bf0b1e)) (q (w 0x384097839f0656 0x17f449081f701ce 0x88411f82411196 0xa540638300825f) (w 0xd9c4cb8794818f 0xcec264878d03b6 0xb6c171878708ee 0x1941f0899b0582))) (q (q (w 0x6b418180c700da 0xa020edc2c507c6 0x3dc0ed80d500ca 0x1d9a0edc06d083a) (w 0xc543c3898b0b4e 0xb0417c83c3057e 0x3141f083cb00f2 0x15c0ed873d017e)) (q (w 0x6b420e830301ee 0x10fc02bc06d00ca 0x193c22980d2817f 0x21042ad83e30f32) (w 0x19ec11840c58482 0xe41c186ce83b7 0x101c2428787065a 0x27c432781da83ef)))) (q (q (q (w 0x76e3cc87850f1e 0xedc1d788290461 0x234c2e581f68463 0x2a2c01c82310baa) (w 0xa7c42088bf066e 0x268c04881cb0482 0x1e3c24283e30ab6 0x15408c80650f0a)) (q (w 0x13ec3c381550f1a 0x90442081da83ef 0x13ec0fb879b0396 0x1e34032848507c6) (w 0xffa0edc79902aa 0x22342508091139e 0x1964327878b01a6 0x1e341f180650f0e))) (q (q (w 0x1e64120884102aa 0x7de0aa83fe81a7 0x3640828585039d 0x22340d7813f0f16) (w 0x1bf404880a700e2 0xb7406183ed06b6 0xa7c2cc837303ee 0x1e3c1f181cb04c2)) (q (w 0x1e3403287850e76 0x29e3ca878702aa 0x8441e0829900b9 0xbac1ba81e70dba) (w 0x34c053879b03b6 0x15403283e3053e 0x64a02ec1550f1a 0x12a41528883003a))))) (q (q (q (q (w 0x10841608783034a 0x1e4434e87931112 0x1e1c02e85cd1346 0xda41ba836f0f2a) (w 0x1bf436e832706f2 0x1e143c7822b02b2 0x1094211829f00aa 0x1664120898f0396)) (q (w 0x19643cd879904c2 0xf8c3c581550f1a 0xebc15a40a780ca 0x1a7406285d5076e) (w 0x1e543c3805d111a 0x1b741bc836906ea 0x1e143c7804902b2 0x29c20380550232))) (q (q (w 0x1e340e5829f066e 0x12603283e302aa 0x12602481550811 0x1f2a02ac9210481) (w 0x18d413d405d90ee 0x30e50581ae814f 0x1baa062c8f504c1 0xa443d840d3908e)) (q (w 0x56410980a481b3 0x64e10584f2814b 0xcdc079889101e9 0x29e0538486839f) (w 0x76e3db80eb0769 0xab400c81c10125 0x257a0f3c79d0562 0x22ba0fbc2af0562)))) (q (q (q (w 0x7da105c2af055a 0xaac053405580aa 0x1543ce40a7855a 0xac4155893480ab) (w 0x29e053876a83ef 0x2a2a108c08514a5 0x1b4435422b810a 0x19d4318820b0f72)) (q (w 0x76c11587bb03ee 0x79c02a81710f7a 0x1dac3ce80a70f6a 0x1c17440558f0a) (w 0x21415e40a7810a 0x25a41e2851082e3 0xb6415f80fd109a 0x6140538171074a))) (q (q (w 0x140038085042a 0x125a003c1c70032 0x1182003c007010a 0x21442680a7877a) (w 0x79e04282e883b7 0xb92053c4e9014d 0xb5450d41f787aa 0x29c4e985708417)) (q (w 0x1c0fb8204814f 0xae40fbc461014e 0x1c042820b0a4e 0x82e04282bd050a) (w 0x8a4042817f0065 0x7de0b881f6842b 0xbec15089650a25 0x1c04282b9063a))))))) (q (q (q (q (q (q (w 0x76c10584cb014e 0xafc53288c4800f 0x5c400381f7010a 0x1f4082813e800f) (w 0x1c2406d8280814f 0x107c2ab811082e3 0x76e08a816a8223 0x4f20fbc3f90395)) (q (w 0x108c092420b938e 0xe2092c055084a 0x80616082dd0402 0x2141e586b30779) (w 0xafc1de87788463 0xf741a681da8477 0xa1442680590812 0x8ec118800709d2))) (q (q (w 0x3720edc085041e 0xef407e84e50326 0x141a682e305b2 0x4541e48204800b) (w 0x85206ec0850016 0x180a07ec229097a 0xae407e82c302fe 0x21417480f10476)) (q (w 0xf7207ec00501ba 0xef411d819381e2 0x81427280fc840b 0x3740b58059050a) (w 0x214102884d000a 0x1cc198405983b6 0xd845284037806e 0x39c1a783530b12)))) (q (q (q (w 0x15413081af0c6e 0x964463813c80e7 0xbc17181c681bb 0xd2414f4005800a) (w 0xdc4443402f871e 0x5ae13f827681fb 0x4920edc8230711 0x2b43a6823505e6)) (q (w 0x210432d80bb0192 0x78c06e85bf0b76 0x1542c540bb827a 0xe02a8002840b) (w 0x164210ac0550b1d 0x1541d1422980aa 0x8ee02a85d48463 0x1862148c055056d))) (q (q (w 0x154469429580aa 0xa8602a86228533 0x1622152c0550b09 0x1541b242ab80aa) (w 0xabe02a82d0855b 0xf2158c05513e1 0x154184403d80aa 0x1fe02a807e856b)) (q (w 0x21c215bc0551285 0x15451342b980aa 0xb1602a8608857b 0xcba127c055049d) (w 0x15405442d180aa 0xb5602a83e48153 0xfa16cc05506dd 0x1540b6403f80aa))))) (q (q (q (q (w 0xb6e02a83be82db 0x3a087c055021d 0x15406b400f80aa 0x74602a81d081af) (w 0x4ba099c0550265 0x1540e7412f80aa 0x73e0ef823e80ab 0x77e3ca80190b2e)) (q (w 0x27aa01fc14b007d 0x1b7a0cbc053032e 0x23cc4d786eb07b6 0x641308599027e) (w 0x88c152829885c7 0x237a0ddc2590376 0x46c0854223894e 0xbc0d7410b89ca))) (q (q (w 0x46e18682ca805f 0x10613b804104f1 0x4ee14381d30275 0xbd400a84250151) (w 0x3d407980ad013e 0xec2fd85b3112e 0x53c05b825901ba 0x41402a403b81b6)) (q (w 0x2154056809f002a 0x166444b80f5027a 0x5606d814f0b66 0x414212851b03dd) (w 0x17bc1528291044e 0xeec06685a90b56 0x3cc17b80170156 0x2a611a814f01ea)))) (q (q (q (w 0x109417981bb049d 0x2b404f8105003a 0x16ec333813d10aa 0x8d405485af0b6a) (w 0x17ec30680c904b6 0x36c01d80150d6e 0x1f5a00ac3f9029e 0xa942cf401d92aa)) (q (w 0xc2c05880e704ca 0x62c19f888b0276 0x135408380670026 0x144c28885a50942) (w 0xda436a82130032 0x225c2cd86bf0302 0x8fc10d85990c62 0x1c2c126871104c2))) (q (q (w 0x109c03287150dee 0xc1a054c7170e0e 0x982055c0850a16 0xd42058c2c71136) (w 0xccc16740b781ee 0x98431b835f069e 0x3b615580ec820b 0x232c14181bf0265)) (q (w 0x18411f832b06ee 0xcaa099c065025e 0x1940978133050e 0x94a099c107025f) (w 0xa5c37f871700b6 0x247c149405b84fe 0x83402d82a88277 0xec41a8405b8e0e)))))) (q (q (q (q (q (w 0x7c16681311092 0x115c22a836706da 0x134c24883190446 0x86c356818f0946) (w 0xcb200fc241131e 0x60611580530812 0xc0c26a82850e1d 0xd9c2178129106e)) (q (w 0x1c340c08703010e 0x9843488637003e 0x1c1c38583c70436 0x1c44154801903f6) (w 0x16c3c0828f0022 0x51401480650e2a 0x114432982490276 0x2643b9401f829e))) (q (q (w 0x2d40f281c90652 0x35426a806b00c6 0x90c2b8856f0a9a 0x4ec38387030026) (w 0x1bfc14b80190576 0x4540e283888027 0x274051817900e2 0x90c136405b8362)) (q (w 0x1a14009866300b6 0xa8c130827b0b32 0xa5c15d86ff020e 0x9240148707028a) (w 0x7c0a7865308a2 0x91c11e80788027 0x1c342358a0680c7 0x22ec3ba82e10e22)))) (q (q (q (w 0x18c3c081b300b6 0xc0c1bd8a330536 0x41c033818b0546 0x924329813b0dfe) (w 0x4c38b8427003e 0x6422880290e0e 0x9044c782610c62 0x1940a78715028a)) (q (w 0x49c1bd80b680b7 0x49a033c24500c6 0x3c4015835101ee 0xd1c03c406b86f6) (w 0xdf403580c105ce 0x19c3c081b30356 0x18dc318800d0e1e 0x2a413083e308ae))) (q (q (w 0x4ec0a2805b0e06 0x109c00f82490ca6 0xa438380130e2e 0x7c14e8451029e) (w 0x8842138096801b 0xa5c37f8717020e 0x4bc00c401384fe 0x6409985a4803f)) (q (w 0x1bdc38580110e22 0x194c009811908a2 0x1c2c00f401180ca 0x3432981190dee) (w 0x11440148707020e 0x14d41cd4013829e 0x1c3c2588717084e 0x1c44109801907b6))))) (q (q (q (q (w 0x19412481070026 0x1c54006801104be 0x53c22880290e0e 0x37c384400d8b4a) (w 0xa94241859e8023 0x8840dc81bf0a3e 0xae2009c0d102c6 0x9e404d81b9037e)) (q (w 0x96a00fc23f0b36 0x1b402540298efa 0x1e941e98063022a 0x214014404b848a) (w 0xa3c02582a88053 0x201c09d8267114e 0x340a2801101b6 0x9c4007404b80ca))) (q (q (w 0x23ec08d81f503ae 0x11ac3e589cd0986 0x1df40c684990eea 0x17f42cd868504b6) (w 0x8fc13d85991196 0x1e940e0811304c2 0x200400880db0ffa 0x97c0d981ab0032)) (q (w 0x9bc23b405b8336 0x43c10b88030586 0x5fc3fe874f0226 0x884033c8091002) (w 0xaa43d282970226 0x34032814500b6 0xb0a02dc04b0032 0x85c11085fd0052)))) (q (q (q (w 0x201c089823f04ce 0x292411f402981b6 0xa400c406b8efa 0x5fc032800d0022) (w 0x1e940a282a9052e 0xa602d804b001a 0xdf404bc77d039d 0x6cc0d587a507a6)) (q (w 0x12c02d802904be 0x34008806501b6 0x62014c15b0032 0x43c404404b812e) (w 0x1402dc801012a 0xf4c3fe874f0096 0x84c00c88030f4a 0x16104820d114e))) (q (q (w 0x1404ac267100d 0x44014815b01b6 0x192002c065001a 0x2560068011012a) (w 0x200c3fe874f00b5 0xf640e3405b8f4a 0x12c02d803700b2 0x140cc809507a6)) (q (w 0x56c45380db0f4a 0xa4109820d0412 0x64006801100ca 0x360428032800b) (w 0x1600289b70f59 0x51400284650491 0x461eb8800800b 0x5da014c7051005))))))))) (q (q (q (q (q (q (q (q (w 0x3f43d240338562 0x1dc41f040379002 0x53c387404b87be 0xce29e803280b7) (w 0x25614085d706a1 0x2ea04bc0830559 0x5401d81070442 0x16c406875501b6)) (q (w 0x20941fc879304ce 0x157c11d40158e1e 0x2b41db82f3066e 0x210432d860d0192) (w 0xb142df85bb0416 0x78c06e8387027a 0xee06d83f904ce 0x1e4c41283f9022d))) (q (q (w 0x86c2d740998e1e 0xaf42d480cd01e6 0x6402d87550102 0x36c41283f904ce) (w 0x27607f870f0f26 0x764056801700a9 0x165432d80f504b6 0x99c2df85bb0b62)) (q (w 0x14ec04e401787f2 0x50441380990a7a 0x5401d8103002e 0x1d5440688250032) (w 0x16c387879301b6 0x1af4015865080ab 0x34c02a8297083a 0xec07b8103002e)))) (q (q (q (w 0x6402d880d0eaa 0x543f9872d104a 0x1eac387879301b6 0x784059809a802b) (w 0x157c2d581b9019a 0x69c11d82910066 0x32417a8337076e 0x3d40ec80ad0c1a)) (q (w 0x16bc32d86ad01e6 0x101c10d83f904ce 0x6402d880d0eaa 0x8bc3c9870f104a) (w 0x16ec2d14017802a 0x1fcc3c9870f00b6 0xf4c092402b802e 0x2b430680c905ee))) (q (q (w 0x196c35680f50e9a 0x5c3f9802b0b5e 0x1e4c133805b101a 0x8bc387882507f2) (w 0x1e4c06d87ab002a 0x36c3c940158e1e 0x8d40f040178e1e 0xae14a86a70a7e)) (q (w 0xbdc04f865f01e9 0x99c19f802b05e6 0x1c3c412801707f2 0x10cc406805b0f26) (w 0x45c00a8439086e 0x1e4c387882507f2 0x1c3c41283f90396 0x7dc412402b80b6))))) (q (q (q (q (w 0x25c2019c05b0e1e 0x2284079811d023e 0x1ac42fd85f50b66 0x5c01580330f56) (w 0x209413383f9002a 0x5602d87930e1e 0x7ca00bc1010501 0x10c058402b8342)) (q (w 0xf341bf807d027e 0x22fc31a838d06c2 0x72c14f80e910e6 0xe0411f824104f6) (w 0x210c3f64033858e 0x10e07588d08077 0x1563e787491031 0x7e203ec373053d))) (q (q (w 0xb4204ec16302c2 0xb443cc409f87d2 0x2fa051c7910f1e 0x8e40a440a981d6) (w 0x11c4114866c815b 0x2ce08787f28163 0x1e0c38e803f0f15 0x2d63c6878f0e76)) (q (w 0x17c205bc3e30245 0x1b6a05dc22500fe 0x2bc05d40c182d2 0xb0402640c98466) (w 0x8b40ad883a819b 0x13c46240d18dbe 0xd7c21a817c809f 0x21cc31b80b681a7)))) (q (q (q (w 0x2de11f8261053e 0x73408683b903cd 0x2de1b480b681bb 0x37e23f848110fd) (w 0x10f415083ef02d9 0x1c437740d381a6 0xd5c1ac841b0582 0x3dc18040f1862a)) (q (w 0x27ac06a80f38502 0x39c0a040f580da 0x406180803881fb 0x45614080f70709) (w 0x25c140411787d2 0x3841144097835e 0x97204bc09701ce 0x56c370411b84ea))) (q (q (w 0x9842cc81410682 0x38c19984ac823b 0x6e00d8363117a 0x38e0de84db0985) (w 0x47e0de81d70985 0x112091c22d0d61 0x3dc29a814904e2 0x4060758100808b)) (q (w 0xafa092ca170f19 0x83c1cb412791ca 0x64c15f412988ee 0x12c08582d31346) (w 0x23fc3c8410b8252 0x19641f180948253 0x12040a44095884e 0x41421d412f8906)))))) (q (q (q (q (q (w 0x86c34841338cae 0x20c07e40df81be 0x40c07f82ae8107 0xce16a803281fb) (w 0x4ca09dc303090d 0x1f443b141338766 0x4f60b181670eaa 0x224091806f0fa9)) (q (w 0x1f6a037c2410b2a 0x342091c2fd045a 0x22411687a307e2 0x9842cc812300de) (w 0x344037879e81a3 0x1be13085990246 0x3ac068c64b0031 0x9842cc806f0072))) (q (q (w 0x1de495807680df 0x1bc0ae81550ea2 0x62037c2610b32 0x48c04483a10e72) (w 0x342044c2610b32 0x3ac068c2610b32 0x62044c0890072 0x1e1c3c187930b42)) (q (w 0x1bc00380890f16 0x47400c4007890a 0x1dc429406f845a 0x1e0c130871d0b32) (w 0x1be037815d02aa 0x26dc07b86e102f5 0x1bc00c806d083a 0x3ac08e4007800e)))) (q (q (q (w 0x1e00c80070072 0x285c38e80f90049 0x6400387870f06 0x1be18f8018800f) (w 0x166400c81c30f81 0x41c04a407784c2 0x2263e087090e2e 0x34406d80770e05)) (q (w 0x8a416d86fe80ef 0x29c39f87a7002e 0x20c2a782610b32 0x1dc3d287a30f3e) (w 0x5e1308599000e 0x1e1c03bc0250031 0x44a00bc0170a56 0x29e3d280838442))) (q (q (w 0xecc21d40d1800e 0x37c08787490212 0x221c0c381d5040e 0x1cc18983051272) (w 0x40c31786570bd2 0x41442982ad057a 0x64043809d004a 0x2dc32d85991196)) (q (w 0x88410d8261047e 0x3840758407090a 0xe4439b407381ce 0x1bfa06fc3dd07be) (w 0x3ac06d803900e6 0x1ce03780d1002e 0x740f040d18f66 0x1cc3cf822101a2))))) (q (q (q (q (w 0xc0407b8076803b 0x3ac01c801d002e 0x1bc039c0db0e06 0x45c079803880ef) (w 0x1cc03b87d70f96 0x7600b8007003a 0x1c743b780270149 0x169c3fb88531322)) (q (w 0xf7c36e82c10032 0x1243c380b701be 0x35413086370b32 0x1e343c18017087e) (w 0x1e1c037801d000e 0x7405f8027803a 0x1e34467802f002e 0x15c01c8787000e))) (q (q (w 0x1e00b801d004e 0x147414b85350c35 0x2a2c046846b0ca2 0x248409f87510d2a) (w 0x2c27680bd0b32 0x65c1a582610482 0x238c03889eb06f6 0x1c06a80eb0072)) (q (w 0x760b780c0802f 0x7401689ad0121 0x238c00b895d073a 0x354075803905ba) (w 0x21f40ee4017800e 0x28bc03888e30072 0x5c0038261035e 0x6bc16e8a0a803b)))) (q (q (q (w 0x8040614027800e 0xf8c49586d6805b 0xbc100835a805f 0x1c0d78071014e) (w 0xbe00c8017004e 0x1fc11b860104d5 0x7043af83050056 0xfac11086b101fe)) (q (w 0x114401c819507d2 0x1c44bf8015005a 0x6bc14085951196 0x9c0038241047e) (w 0xbc00c8017003a 0x1f0406586fe802f 0x36c01c88e300e2 0x12405c401d81d6))) (q (q (w 0x30a013c017000e 0x1bf41f5838f0582 0x19bc38e8a170f1a 0xe41308599004e) (w 0x5c3c1804900a6 0x400c4017800e 0x238c3c5879300e2 0x35421f805700b2)) (q (w 0x1e0c00b8007090a 0x1c7408b81248003 0xe4140852b01f2 0x1e2a013c7990f06) (w 0x1c4320402f8686 0x12407b81cc8093 0x1c0d782810093 0x1e0c0178001002e))))))) (q (q (q (q (q (q (w 0x1240ab40018002 0x5c0008007019e 0x3d2017c12b0072 0x5e0178007002e) (w 0x23dc0498229116d 0xbe12989750382 0xfac38381070fd1 0x3ec50b803b005a)) (q (w 0x1c01c80eb0502 0x72016c0170002 0x1c413081af0b32 0x400b82dd06b6) (w 0x32000c007005a 0xda003c4b3120a 0x1e92006c88700b6 0x5ac15440178b4a))) (q (q (w 0xbfa00ec1fb03d6 0xab40dc82150cda 0x4dc020827701fe 0x90449082210656) (w 0x6340b0823f0b36 0x184098850e805b 0x64016c01d005a 0x232c2cd825f0086)) (q (w 0x90411f81e10b2a 0x1401c80eb028a 0x424280650442 0x41c164803a806f) (w 0x12612480008083 0x14e0008037002d 0x166c46581450059 0x3ac0f0825f047e)))) (q (q (q (w 0x9042ca80430442 0xb603280050072 0x51c36f815b0e3d 0xdc02986ff029a) (w 0x5bc24b40378002 0x31432082c10116 0xa2c20e837b021a 0x19c136405392ba)) (q (w 0x87c299802f0132 0x21440f082bb00f2 0x16612f829d00c6 0xea4030c05b1001) (w 0xc0c02c82a904fe 0x190408680dd0832 0xe24038808100f6 0x1214145805301ee))) (q (q (w 0xe403280eb028a 0xdc00c8001000a 0xba448d816e80a7 0x1c4320810d0516) (w 0x14c46581fb001a 0x644ae8001047e 0x1932029c0370422 0xae400782bd0062)) (q (w 0x1ca40ce81ff031a 0x40c02381f51272 0x1654075813101f2 0x8fc2cd88cb0482) (w 0x3e0e080050072 0xe6423589db088d 0x1c410b864104fa 0x440078389073e))))) (q (q (q (q (w 0x6407580530052 0xdc108825312ea 0x403280050072 0x462ed802e801f) (w 0x185c41a818d00b6 0x4c408180ff001a 0x8fc465801901ee 0xd64181802e8053)) (q (w 0x1bac1cf8031843e 0x1c4040807b00ea 0x84400780290712 0x19407584850032) (w 0xdc00080050072 0x11c3f780b2801f 0x4c408382f10e42 0xa6002803901d6))) (q (q (w 0xaa415c825f0c99 0x7ec10181ff031a 0x3449c87ef052e 0x41c08182f10052) (w 0x9042ca81450262 0x1401c823f1196 0xc2014c06100ca 0xc6038808100f6)) (q (w 0xa4029c389073e 0xe403280eb090a 0xdc00c800f000a 0xe2202cc00100c2) (w 0xb5c07d80a10062 0x3ac242806100b2 0x166c01b8019001e 0x1940028039047e)))) (q (q (q (w 0xd5424b400f8002 0xafc36089850116 0x1a3a018c04f0ba6 0xa4c2e284d50286) (w 0x128410087ad010a 0x61400e837d038e 0x85c326825d04be 0x3c042803104fa)) (q (w 0x8fc34885950b36 0x3ac0a2821b0482 0x4002803900ca 0x3e02480370032) (w 0x3fc49c818d0021 0x4607b81310206 0x273200ec23f1196 0xc61c488fb04d2))) (q (q (w 0xdc0758485003a 0x16640308019001e 0x194002803904c2 0xa407d40498002) (w 0x166402480310053 0xe403280eb04c2 0x640078001000a 0x97413a81f88093)) (q (w 0xc6c15f831d030a 0x3ac07b8131083e 0x8fc46582410b2a 0x3ac01880050072) (w 0x9842cc80850032 0x37403280050072 0xdc024800f0002 0xb044b686c0809f)))))) (q (q (q (q (q (w 0xd1421787f70606 0x41c178812d0076 0x79a02cc0190262 0xc0c1bd86c10016) (w 0x1f6440d886306a2 0x1f241308631010a 0x18dc02c80308017 0x19407582610b32)) (q (w 0x3c00080050072 0xdc02480850032 0x1214008400f809e 0x4611f88cb00c2) (w 0xc0c31d80cd06b9 0x59410f802f0006 0xe7c038808100f6 0x98451780eb0712))) (q (q (w 0x6424284070022 0x1401c8061006e 0x14a024c00100ca 0x12402080eb090a) (w 0xdc03280050072 0x12600080610032 0x6407580110061 0xe41308599006e)) (q (w 0x1240008065000a 0x81c0c1811e8023 0xaf415685e90cda 0x24e40a8819d031a) (w 0x4c401d8047001a 0x8fc465806101d6 0x1401c825312ea 0x166402480110062)))) (q (q (q (w 0x194075848504c2 0xdc00080050072 0x3600c800f09f6 0xafa003c085000d) (w 0x4604280dd095e 0xaa4083827f05d9 0x12d410080ab03d2 0x97c0c2837d038e)) (q (w 0x9f410b81e104ba 0x3ac0a2868b057e 0x1c00882410b2a 0x340078037010a) (w 0x403280050072 0x23ec00589cc8063 0x166401880410712 0xd4003801104c2))) (q (q (w 0x3ac00c800d010a 0x4002803900ca 0x400b800f006e 0x1c34c8000800f) (w 0x24fc3e8879a8003 0x1e34e87930f2a 0x207a005c0151001 0x5840c7880b03a2)) (q (w 0x1c11083db14fe 0x232c12085950382 0x18a40884007847e 0x14426384d50606) (w 0x25d40e087910d3a 0x2574000800704a6 0x1ba403484f4801b 0x22c439588390c52))))) (q (q (q (q (w 0x3dc07c8597031e 0x3411083db14fe 0x232c12085950382 0x3e0008007047e) (w 0x1ba2006c00d0015 0x63c395883902b2 0xf6c53f80f90b2e 0x704007800d0442)) (q (w 0x232c12085950016 0x1c72006c001047e 0x14442984d50c52 0x3e0e087910b4e) (w 0x15408480870265 0x165c0c78865012e 0x3e408181610efa 0x3c11083db14fe))) (q (q (w 0x86c32d81c1001a 0x9042ca82610b32 0x1c2ad823f1196 0x3620380010016) (w 0x194016818f0085 0x184a007c0050072 0x2bc10e828d042a 0xea40e9808100f6)) (q (w 0x14408c83430142 0x2d43c5852b034a 0x166c0e087910e76 0x9042ca800f047e) (w 0x24a453f40118002 0x4411083db0142 0x1c2ad800f001a 0x8fc2ca88cb0b36)))) (q (q (q (w 0x2c0e080010482 0x107c07b8152800f 0x1e6c26b84c50606 0x94c4ba8007018e) (w 0x6400581c10f2a 0x1e62006c00108ee 0x1e54006855b013e 0xe43c8878f0f1a)) (q (w 0x11dc00c8007018e 0x43c40f400d8002 0x4bc40a40119016 0x7fc12e82710572) (w 0x44440818f0406 0x9aa00ac103027a 0x1dfc300801787d6 0x1fc1c281170056))) (q (q (w 0x1d6440181df105a 0x1afc00581c1002a 0x232c12085950436 0x3dc075823f0b36) (w 0x33c040815701fe 0x5600c82610b32 0xae3148995083d 0xb610181ff0571)) (q (w 0x22040c7825d10ce 0x54015872b0e52 0x19bc07b81030102 0x340758157019e) (w 0x31c01c800b0382 0x9842cc8019000e 0x8fc46582410b2a 0x423b825312ea)))))))) (q (q (q (q (q (q (w 0x560088818801b 0xc60e08323008e 0x63c0fd867904b5 0x9fc00a80379102) (w 0x4c41cf83a902ca 0x232c12085950062 0x560328145047e 0x70409883230039)) (q (w 0x134159830e803b 0x18ec3168627005e 0xc10282ab006e 0x1ec0b2821f04fe) (w 0xe241cf83a90102 0x194075801d11f6 0x1654465800d028a 0x90411f8599145e))) (q (q (w 0x101c063803904c2 0x1c005800108ee 0x3241d440038032 0x1cec0d28343073e) (w 0x1c005852b0f16 0x43a006c0030032 0xbc4390874b0fde 0x11f4247401d820e)) (q (w 0x263c008802d08fe 0x70418b81650482 0x20b404a87f48023 0x95403d80111006) (w 0xe7c09f803901ce 0x166400e81570502 0x204016401184c2 0x63c19187ef14fe)))) (q (q (q (w 0x41c08182f11102 0x9042ca81c11096 0xae200ec23f1196 0x36409c847f0346) (w 0xdec0ea828d0232 0x17c18b86130d4e 0x954128807b00fe 0x39c0b282170432)) (q (w 0xe7c1d4813f01c2 0x442ad801d0502 0x98435685990c62 0x423b800d0436) (w 0x64003800b0382 0x1364146400d8006 0x20640c1814b12ae 0xdc33586130ffe))) (q (q (w 0x232c4ba855b00fe 0x86410f827f0b2a 0x94c00a838902ca 0xe7c1d48241047e) (w 0xe4032802901d6 0xc0068145000a 0x2c0008019000e 0x147c1d8838a8007)) (q (w 0x36c04440078a46 0x1e5446780a2801b 0x1c44bf87ca8023 0x1fc404a881e802b) (w 0xc4c2178710803b 0x27408282ad0c5e 0x4d407380db0f66 0x8fc46582610c6e))))) (q (q (q (q (w 0x219412e40298206 0x12fc0144031863e 0x6d45298031080e 0x9042ca82210006) (w 0x1c0a014c0010032 0x36c0148041804a 0x640018a530062 0x40da82410b2a)) (q (w 0x1f0412e40298442 0x165400c81071252 0x10e11080010482 0xce401f83110bb9) (w 0x12641588130ff2 0x8dc0248a790025 0x8143b6860f0c5a 0x6e40f881ed054a))) (q (q (w 0x384073807b02c6 0xa0409f832b06ee 0x8840148043004a 0x86c00c8003097e) (w 0x165413086310b32 0x21d2009c2411242 0x1f4c014c275005a 0x25fc01887cf0f9a)) (q (w 0x6bc18f80710102 0x165407b81030202 0x10e11f88cb0482 0xe4036886b0e05) (w 0x94140815701b6 0x12613085990086 0xa2026c1070f81 0x1340d7825d0102)))) (q (q (q (w 0x212c17889290fde 0x9042ca81070206 0xa6000823f1196 0x1c6a026c1670161) (w 0x104094804b031e 0x1c403d8039009a 0x35407080e701b6 0xa4140813f02ae)) (q (w 0xc25f80130092 0x263c13085990032 0x20c009c0010482 0x402180288083) (w 0xc0098041074e 0x169c3f340138032 0x3dc2958a530f0e 0xfd403e40298032))) (q (q (w 0x4841e782288083 0xeac3cc80410542 0xc9400d8039024e 0x1ec5408a530f16) (w 0x4fc3c380710102 0x18c401480250502 0x6d413085990c6e 0x1e3c0008019097e)) (q (w 0x107a00dc7950e76 0x2a418f40298642 0x15c01c80290f0e 0x49a014c0f70a56) (w 0x1e6c54082970576 0xb7c04a878700e2 0x1e3400c8025016a 0xa405f80418f16)))))) (q (w 0xc3c6801b0032 0xe4c00840438026 0x2fc3c580430072 0xc009878d0036) (w 0x6c01482810002 0x6400180130f1a 0x64153800e8023 0x1f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,131957100642363),(2,1761313),(3,916177787546131378791088799762),(4,702640709861376022),(5,15705309290),(6,623989487689478800279475585047),(7,7718002721),(8,131956428202016),(10,8670978641362986582031),(11,772510855867734948911365128232),(12,46),(14,623991301078208245865556213786),(15,247606143921333798935885725702),(17,1288072927291637782),(18,43433863675930),(19,117651368312854),(21,109417121713999877736587306),(22,2292159891054181044835429782732806),(23,2312459644815036283742985773989894),(24,767592345191869895453788340246),(25,67792960517181004277531823269826805792),(26,139104396075234),(27,51513710589879608631645259159558283286),(28,1753174),(29,123159932829723),(30,411077715827796721407849408258558233034758),(31,3689785713937504026653),(32,4766920919890132182382540725944346),(34,7708231791210006797421539622346779),(35,247723820377620494),(37,968387732626915470),(38,4206335084793312657414),(40,517973337956999210),(43,120410952581174),(46,1008923978100318286),(50,442401),(53,69521499201562003577888790),(54,120410953375858),(63,1823983689890152463),(73,58830449360938),(74,7932662954980949622810),(77,32989308600346),(78,166029410197518),(84,120404174364695),(86,14020088505350335438901),(93,282266651374322593258453221391),(99,124259512541298),(105,1010265462141227400649450840096),(107,2028481147634191950828891317288966),(113,13356005718149585920045),(114,11437373171306787553299),(118,212942008510136900825406062598),(119,79168528375824),(120,66196326499270054914744352),(126,255045873415228716078413963291),(128,986372988440338455),(133,5132046386344086547196200268972146),(138,986336702744494102),(139,8080218893171848118294),(141,93693927983656080322551830),(150,119860592492571),(157,1504313881274138671),(159,157232310468622),(169,14361559066),(171,1288077325875019802),(182,1010265462141132823407404638240),(184,1008859096780374042),(187,14905419600110310195234),(193,194621209362531),(207,1612345298024603689),(212,1711436585662906428),(214,120410953302130),(215,2147663886),(218,15436898419),(229,53332488683552),(232,309517352276634317415055220770),(237,8855364958479628582934),(266,1823976541990764550),(269,413),(274,11289920813158069854226),(278,15099944983),(280,123623216985037856403734538),(287,432),(288,420),(293,7637438494102201303062),(297,416),(304,428),(320,2147696662),(324,57181517660198),(329,101166680875153),(335,53332220182560),(342,1842004685469474822),(346,309515235143798960622326333474),(347,1751930493898776586),(348,247605841542286926641138581510),(350,1751932692922064902),(356,119853277724705),(362,15052993577442018517068),(364,14315123814493300858897),(369,1053921485359677466),(375,891425031574052344718489354278),(384,120410952908914),(386,481918149437308975),(391,12175256455500821782538),(395,26391433527334),(396,463901001410535438),(399,43433863675926),(401,463901001343385614),(437,11142887389280432676878),(450,986372986695770134),(452,1745010702),(453,12470404365078758055954),(458,63779392602162),(463,481917599077490714),(468,481918149437284378),(493,4243233054552609906714),(505,10552186160947422035997),(567,194620672491619),(571,15705358563),(661,14630174747),(697,475159),(714,3449143),(716,3514655),(719,14315123789751604543522),(731,13208386729564038815782),(792,3514715),(795,3514703),(846,1053968764360220726),(868,16175169681),(905,126458870415393),(909,1612398074918617126),(944,10552519474048621871126),(950,11437499272096421175334),(958,1035951066040360999),(985,113254932602903),(1037,9298140911124588765262),(1055,12766061198457352970266),(1061,126458467762203),(1074,1035941169227751463),(1088,91277847448039477437923375),(1116,10470162465),(1125,3547439),(1145,1288055334098911249),(1149,1288072927291588630),(1158,126454307012635),(1168,3449203),(1172,1035947767102824487),(1180,11142315338119445266446),(1187,1058466322848465038),(1210,3416427),(1215,129207314800782),(1223,3449191),(1225,118211594494102),(1227,132506990723272),(1235,1396163716999208998),(1239,9664118799),(1243,1843345),(1254,1008919572671488015),(1291,1843357),(1321,129207784661199),(1333,16174424169),(1339,13892698187),(1343,767614100285683728870908674075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2208577 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xc8a009c0010e25 0x4c00dc18f0236 0x19401c80eb0262 0x1412085950032) (w 0x9aa014c0110027 0x1804247819f0946 0x39410c807f009a 0x1d0c432825d04b6)) (q (w 0x263c2ca81db0f9e 0x9842cc88fb0482 0x3ac1c4807b0102 0xa41c4807112fe) (w 0x12fc0a7800f0032 0xe407580010006 0xa60088065000a 0xe407581310035))) (q (q (w 0x1c6c4a3401b800a 0x20403d89cd009a 0x87c00d838900e2 0x3c00c806b0efa) (w 0x1ffc1208595131e 0x400184bf0052 0x194002803901d6 0x3c00840298022)) (q (w 0xa408382c88087 0x75401e40498022 0x67c23f801f0572 0x59410c804d0512) (w 0x63c12e825b01ca 0x7e040807b0e26 0x10c02483890032 0x8fc2ca898f1196)))) (q (q (q (w 0x400184bf0482 0x194002803901d6 0x67c15c403d8022 0x96c18b804d0372) (w 0x20403d802d043e 0x263c00c806b0efa 0x90402183890b2a 0x1ff43ff88030076)) (q (w 0xc25f8029007a 0x1401c80eb0002 0x207a001c01100ca 0x202c48681d10056) (w 0x29fc0b08929031e 0xf6c11080f7020e 0x232c12085950382 0x41298975047e))) (q (q (w 0x40419187f08023 0x1bc2014c0f7026a 0x1d40638039022e 0x41c01481af0ec2) (w 0x9842cc81c108ee 0xb600c80110002 0xb447980ef0501 0xb600c82610b32)) (q (w 0x45408b85ff002d 0x96c15e81a10072 0x1d0c44080c70432 0x1f3c096803110ca) (w 0x8fc46582410b2a 0x20413085990046 0x440838029035e 0x92a00bc0010382))))) (q (q (q (q (w 0xa400b851109aa 0x4400081c1020e 0x25414640178426 0xb040254023807e) (w 0x8c3f887c90922 0x75410381730346 0xc5c06385e90c1e 0xe4038807b056e)) (q (w 0x59410c825501aa 0xea41408157027e 0x23c00b839f004a 0x16644c78011005a) (w 0x11dc27d82610482 0x5e00c81c10002 0x24e42db8a6b135d 0x35c07640238032))) (q (q (w 0x1e6c18f816d0066 0x1c74317802b061e 0x40c07f852b055a 0x1e3c07b80f9020e) (w 0xcd410d865b0e76 0x25d40e0879100a2 0xb8a016c00104a6 0x8c0c8802d0d92)) (q (w 0x24c26a898f1196 0x1a740288241047e 0x5c3c880190382 0xb5414f40238002) (w 0x6a4218843505b2 0xaf41418305046a 0x8c40fe80e901fa 0x26bc1b581af1272)))) (q (q (q (w 0x1e3c3c880190dba 0x86c35f81030e76 0x8fc46582610b32 0xa1c1128304805b) (w 0x17a42f8820702ea 0x24e415e82150312 0x1e4409a80e906d6 0xe407f81030e76)) (q (w 0x1e6c11f88cb00ae 0x412989750056 0x70407b80f90e3a 0xb404780270a56) (w 0x94c4ba802b0f36 0x14ac38e80570072 0x427d80f701f2 0x8c00b80190382))) (q (q (w 0x8cc05d813e804f 0xea41408599015e 0x8c0138261073e 0x2c00c80170e76) (w 0xebc0e540178006 0x8e41ca838b075a 0x1db40dc81a102ee 0x11bc0c783230632)) (q (w 0x19b431f800708fa 0x4d404e82ad042a 0x40c083822101ce 0x904490859501fe) (w 0x24a2003c23f1196 0x64018825d14a6 0x8c07580068047 0x12fc08382410b2a)))))) (q (q (q (q (q (w 0x1e11081b50032 0x940068a530f65 0xd400380eb0072 0xc00b8019036a) (w 0x5c00382810002 0x98c17740078002 0x263c12b819f02ee 0x6e433b82410b2a)) (q (w 0xadc10a804d04ea 0x1d2c3f887ef0052 0x41c08181011252 0x3607380e101ee) (w 0x264c0d684c9132d 0x72a011c0c700da 0xf7c02583e31036 0x740c784930582))) (q (q (w 0x1c4120898f004a 0x761308599027e 0x8c00e810b0e05 0x4fc038807b009a) (w 0x35425f82610b32 0xe406d80e701c2 0x64000802501d6 0x12fc27d8001001a)) (q (w 0x29ac247400d8032 0x7642589290dca 0x20403a804d0602 0x412081af131e) (w 0xe12011c0f7097e 0xe418f897f00ba 0x74013c1af00e2 0x263c0408075009a)))) (q (q (q (w 0x12fc0008241035e 0x40c07f802301ee 0x1c0068019020e 0x341408003002e) (w 0x1e00b8003000e 0x1354010813b0999 0x1e640698045055a 0x14ac5298787063e)) (q (w 0x1afc32d873b0f1e 0x6d401a879b0436 0x90449082610c6e 0x20fc1ac400d8032) (w 0x1e1c0388a530f16 0x18c40068025027e 0xd4130879b0b32 0x9a006c019036a))) (q (q (w 0x14ac02b80390152 0x1c006801901ee 0x7600b80010006 0x1c00680570081) (w 0x7400b80010006 0x62003c01d02a6 0x363c6800b0022 0x133c2cf84d50159)) (q (w 0x9cc0dc876d0342 0x1afc2ca8319036e 0x9044e682b7056a 0x1ac3be88090436) (w 0xec00c803514a6 0x1ffc3a787fd0206 0x1e341108001036a 0x5c40018007001a))))) (q (q (q (q (w 0x13da006c0070f1a 0x7ec07885110526 0x220401586e704be 0x1d40e0877d134e) (w 0x16544658975139a 0x94c0d780190072 0x2c0638241047e 0x43ff800308ee)) (q (w 0xec08080f90e4e 0x1c3c680f7001a 0xc7c00a81ae8023 0xec08080110032) (w 0x34003878d01ee 0x1e003878d02e2 0x60c071400d801e 0x207c2f4866d040e))) (q (q (w 0x63401582bd055a 0x24e4486884b030e 0x4c400d804703ea 0x19401c80eb01ee) (w 0x232c12085950382 0x141298975047e 0x29dc3e7400f8002 0x20403d8037005e)) (q (w 0x23ec10f827f00e2 0x3c1cf83a90712 0x8fc2cc85951196 0x2c00c82610482) (w 0x40a2800309f6 0x194002803901d6 0xe006800702a2 0x7a007c013000d)))) (q (q (q (w 0xe242ca898f1196 0xe40758241047e 0x3c008c065000a 0x3400184bf0032) (w 0x26a001c0070002 0x70400d803704fe 0x8fc00c85951196 0x3ac0a2800b0482)) (q (w 0x1ffc03280050072 0x1ac11080108017 0x2c25f800f0032 0xe403280eb0006) (w 0xe0008007000a 0x99c3d840058ae6 0x640c7825b0dfe 0x9042ca87830f52))) (q (q (w 0x60008003000a 0x285c0004003845a 0x44db8008800b 0xfcc38e4005800a) (w 0x285c00285730006 0x166400c846502be 0x57c45c800104c2 0x8a1708ca)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h76 h95 h96 h97 h104 h110 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2208577 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1188,(R (R Z2273 u76 76) u124 124),Z3586⟩,⟨(R u15 Z317 15),Z1506,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨(R u15 Z631 15),(R u98 Z1841 98),Z2877,(R Z3926 u76 76)⟩,⟨(R u82 Z910 82),Z2070,(R u63 Z3270 63),(R Z4033 u87 87)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1248,(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨(R Z403 u104 104),(R u96 (R u95 Z1635 95) 96),Z2647,Z3837⟩,⟨Z694,Z1892,(R (R Z2935 u59 59) u61 61),Z3949⟩,⟨(R u18 Z981 18),Z2109,Z3363,(R Z4054 u93 93)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),(R u63 Z2390 63),Z3716⟩,⟨(R u65 Z446 65),Z1746,(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨(R (R u15 Z749 15) u31 31),(R (R Z1955 u104 104) u110 110),Z2991,(R Z3986 u93 93)⟩,⟨Z1038,(R u98 Z2152 98),Z3464,Z4097⟩⟩,⟨⟨Z261,Z1397,(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3761⟩,⟨(R u15 Z524 15),Z1791,Z2779,Z3906⟩,⟨(R u18 (R u1 Z833 1) 18),Z2016,(R Z3198 u61 61),(R Z4014 u124 124)⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3539,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1222 96),Z2281,Z3594⟩,⟨Z330,Z1510,Z2598,Z3809⟩,⟨Z637,Z1866,(R Z2884 u55 55),(R Z3931 u76 76)⟩,⟨Z924,Z2083,Z3319,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1282 u91 91) u93 93),Z2333,Z3651⟩,⟨(R u1 Z411 1),(R (R u96 Z1658 96) u128 128),Z2656,Z3849⟩,⟨(R Z721 u110 110),(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),Z3953⟩,⟨(R u82 Z997 82),(R Z2115 u97 97),Z3412,(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1332 82),(R u63 (R u15 Z2398 15) 63),Z3722⟩,⟨(R u65 Z452 65),Z1764,Z2732,Z3881⟩,⟨(R u15 Z779 15),Z1965,Z3010,Z3996⟩,⟨(R (R Z1070 u87 87) u93 93),Z2174,Z3489,Z4104⟩⟩,⟨⟨Z287,Z1414,(R (R (R Z2487 u104 104) u110 110) u128 128),Z3765⟩,⟨(R u15 Z530 15),(R Z1796 u97 97),Z2787,Z3912⟩,⟨(R u82 (R u65 Z859 65) 82),Z2020,Z3221,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z1121 82),Z2229,Z3545,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4147,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1227,(R Z2299 u61 61),Z3601⟩,⟨Z361,(R u96 Z1539 96),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R (R Z665 u79 79) u93 93),Z1875,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3936 u76 76)⟩,⟨Z936,Z2091,Z3327,(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4166,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1290 18),Z2341,Z3680⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),Z2673,Z3860⟩,⟨(R u15 Z726 15),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z3958⟩,⟨(R u82 Z1010 82),(R u34 Z2125 34),Z3434,(R (R Z4063 u93 93) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z1344,Z2435,Z3739⟩,⟨Z504,Z1770,(R (R Z2750 u119 119) u125 125),Z3885⟩,⟨(R u15 Z786 15),(R Z1983 u55 55),(R Z3092 u59 59),Z4000⟩,⟨(R u18 Z1081 18),(R Z2195 u59 59),Z3498,Z4109⟩⟩,⟨⟨Z300,Z1453,Z2512,Z3787⟩,⟨Z571,(R u34 Z1810 34),Z2794,(R Z3916 u124 124)⟩,⟨(R u18 Z891 18),Z2027,(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z4024 u87 87)⟩,⟨Z1141,Z2236,Z3560,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4154,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1236,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3632⟩,⟨Z382,Z1545,(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨Z671,Z1882,Z2920,Z3942⟩,⟨(R (R Z964 u87 87) u91 91),Z2100,Z3337,(R (R Z4048 u91 91) u124 124)⟩⟩,⟨⟨Z194,(R u18 Z1303 18),Z2345,Z3697⟩,⟨(R u65 Z437 65),(R u98 Z1735 98),Z2692,Z3864⟩,⟨(R u15 Z742 15),(R u34 Z1922 34),Z2969,(R Z3982 u87 87)⟩,⟨Z1025,(R u34 Z2135 34),Z3452,Z4083⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u31 31) u59 59),Z2456,Z3756⟩,⟨(R u15 Z517 15),Z1780,Z2757,Z3899⟩,⟨(R u96 Z817 96),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3096 u59 59),Z4009⟩,⟨(R u18 Z1094 18),Z2211,Z3521,Z4113⟩⟩,⟨⟨Z310,(R (R Z1470 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3794⟩,⟨(R u15 Z621 15),(R u98 Z1827 98),(R Z2805 u114 114),(R Z3921 u76 76)⟩,⟨(R u82 Z901 82),Z2031,(R u63 Z3265 63),(R Z4029 u87 87)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2242,Z3577,(R Z4131 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4137,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1189,(R (R Z2274 u76 76) u124 124),Z3589⟩,⟨(R u15 Z318 15),Z1507,(R u34 (R u18 Z2561 18) 34),Z3805⟩,⟨(R u15 Z632 15),Z1852,(R Z2880 u55 55),(R Z3928 u76 76)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2076,(R u63 Z3272 63),(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1251,Z2330,Z3641⟩,⟨(R Z404 u104 104),(R u96 (R u95 Z1637 95) 96),Z2652,Z3842⟩,⟨Z700,Z1893,(R (R Z2938 u59 59) u61 61),Z3950⟩,⟨(R u18 Z983 18),(R Z2111 u97 97),Z3366,(R Z4055 u93 93)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1325 82),(R u63 (R u15 Z2392 15) 63),Z3718⟩,⟨(R u65 Z447 65),Z1751,(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨(R (R u15 Z750 15) u31 31),Z1958,Z2997,Z3993⟩,⟨Z1039,(R u98 Z2157 98),Z3465,(R Z4099 u124 124)⟩⟩,⟨⟨Z275,Z1398,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3762⟩,⟨(R u15 Z525 15),Z1792,Z2781,Z3907⟩,⟨(R u18 (R u1 Z836 1) 18),Z2017,(R Z3199 u61 61),Z4015⟩,⟨(R u82 Z1113 82),Z2223,Z3540,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4141,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1223 96),Z2283,Z3595⟩,⟨Z333,(R Z1521 u32 32),Z2604,Z3813⟩,⟨Z638,Z1867,Z2898,(R Z3932 u76 76)⟩,⟨Z926,Z2086,Z3321,(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4163 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1283 u91 91) u93 93),Z2335,Z3661⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),Z2664,Z3854⟩,⟨(R Z722 u110 110),(R Z1901 u97 97),(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨(R u82 Z998 82),Z2117,Z3417,(R Z4060 u93 93)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1334 82),(R u63 Z2399 63),Z3733⟩,⟨Z459,Z1765,Z2736,Z3882⟩,⟨(R u15 Z781 15),Z1969,(R (R Z3013 u114 114) u124 124),Z3997⟩,⟨(R Z1074 u93 93),Z2185,Z3491,Z4105⟩⟩,⟨⟨Z288,(R Z1420 u32 32),Z2488,Z3773⟩,⟨(R u15 Z531 15),Z1799,Z2788,Z3913⟩,⟨(R u82 (R u65 Z862 65) 82),Z2021,(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4020 u87 87)⟩,⟨Z1130,Z2230,Z3546,Z4123⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4149 u124 124),Z88,Z88⟩,(R u96 Z1228 96),(R Z2300 u61 61),Z3603⟩,⟨Z372,(R u96 Z1540 96),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨(R (R Z667 u79 79) u93 93),Z1877,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3937 u76 76)⟩,⟨Z938,Z2093,Z3328,(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4167 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1293 18),Z2342,Z3683⟩,⟨(R u1 Z423 1),(R u34 Z1719 34),Z2679,Z3861⟩,⟨(R u15 Z729 15),(R u34 Z1910 34),Z2965,(R Z3959 u124 124)⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3437,(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z233 65),Z1349,Z2446,Z3741⟩,⟨(R (R Z509 u66 66) u76 76),Z1777,(R (R Z2752 u119 119) u125 125),Z3886⟩,⟨Z788,(R Z1984 u55 55),(R Z3093 u59 59),Z4006⟩,⟨(R u18 Z1083 18),(R Z2196 u59 59),Z3500,Z4110⟩⟩,⟨⟨Z303,Z1455,Z2513,Z3789⟩,⟨Z588,(R u34 Z1811 34),Z2795,Z3917⟩,⟨(R u18 Z893 18),Z2028,(R (R Z3229 u110 110) u128 128),(R Z4025 u87 87)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2239,Z3572,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4155,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1239,(R (R Z2324 u110 110) u111 111),Z3633⟩,⟨Z387,Z1546,(R Z2643 u119 119),Z3832⟩,⟨Z674,Z1886,Z2922,(R Z3943 u87 87)⟩,⟨Z970,Z2102,Z3339,(R Z4049 u91 91)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1306 18),Z2354,Z3703⟩,⟨(R u65 Z440 65),(R u98 Z1736 98),(R (R Z2697 u114 114) u124 124),Z3866⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1937 98),Z2977,(R Z3983 u91 91)⟩,⟨Z1027,(R u34 Z2137 34),Z3460,Z4091⟩⟩,⟨⟨Z244,(R (R Z1366 u31 31) u59 59),Z2458,Z3758⟩,⟨(R u15 Z518 15),Z1781,Z2762,(R Z3900 u87 87)⟩,⟨Z818,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3177,Z4010⟩,⟨(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),Z3524,Z4114⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1471 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3799⟩,⟨(R u15 Z622 15),(R u98 Z1828 98),Z2859,(R (R Z3922 u76 76) u87 87)⟩,⟨(R u82 Z903 82),Z2064,(R u63 Z3266 63),(R Z4030 u87 87)⟩,⟨Z1182,Z2250,Z3578,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1192,(R (R Z2275 u76 76) u124 124),Z3591⟩,⟨Z319,Z1508,Z2594,Z3806⟩,⟨(R u15 Z633 15),Z1854,(R Z2881 u55 55),(R Z3929 u76 76)⟩,⟨Z917,Z2077,Z3317,(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z113,(R Z4160 u124 124),Z113,Z113⟩,Z1259,Z2331,Z3642⟩,⟨(R Z405 u104 104),(R u96 (R u95 Z1640 95) 96),Z2653,Z3847⟩,⟨(R Z719 u110 110),Z1894,Z2946,Z3951⟩,⟨(R u18 Z985 18),(R Z2112 u97 97),Z3395,(R Z4056 u93 93)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1328 82),(R u63 Z2394 63),Z3719⟩,⟨(R u65 Z449 65),Z1752,(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨Z777,Z1959,Z2998,Z3994⟩,⟨Z1043,(R Z2166 u110 110),Z3467,Z4101⟩⟩,⟨⟨Z277,Z1403,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3763⟩,⟨Z528,(R Z1794 u97 97),Z2782,Z3908⟩,⟨(R u18 (R u1 Z838 1) 18),Z2018,(R Z3200 u61 61),Z4016⟩,⟨(R u82 Z1115 82),Z2224,Z3542,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4143,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1225 96),Z2285,Z3596⟩,⟨(R (R Z347 u79 79) u87 87),(R Z1526 u32 32),(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨Z651,Z1868,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3934 u76 76)⟩,⟨Z934,Z2088,Z3323,(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4164,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1287 u91 91) u93 93),Z2336,Z3665⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),Z2665,Z3858⟩,⟨(R Z723 u110 110),(R Z1903 u97 97),(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3424,(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z227 65),Z1337,(R u63 (R u15 Z2401 15) 63),Z3735⟩,⟨(R Z484 u2 2),Z1768,(R (R Z2747 u119 119) u125 125),Z3883⟩,⟨(R u15 Z782 15),(R Z1979 u55 55),(R (R Z3015 u114 114) u124 124),Z3998⟩,⟨Z1076,(R Z2191 u59 59),Z3495,Z4106⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2499,Z3774⟩,⟨Z536,(R u34 Z1800 34),Z2789,Z3914⟩,⟨(R u82 (R u65 Z864 65) 82),Z2025,(R (R Z3225 u125 125) u128 128),(R Z4022 u87 87)⟩,⟨Z1132,Z2233,Z3547,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4151,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1231 u87 87),(R Z2302 u61 61),Z3613⟩,⟨Z374,(R u96 Z1541 96),Z2623,Z3829⟩,⟨(R (R Z668 u79 79) u93 93),Z1880,(R (R Z2911 u104 104) u128 128),(R (R Z3938 u76 76) u124 124)⟩,⟨Z941,Z2096,Z3333,(R Z4046 u91 91)⟩⟩,⟨⟨Z146,(R u18 Z1297 18),Z2343,Z3684⟩,⟨(R u1 Z424 1),(R u34 Z1720 34),Z2680,Z3862⟩,⟨(R u15 Z735 15),(R u34 Z1911 34),Z2966,Z3960⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3439,Z4079⟩⟩,⟨⟨(R u65 Z237 65),Z1355,Z2450,Z3745⟩,⟨Z512,Z1778,Z2753,(R Z3895 u76 76)⟩,⟨Z790,Z1997,(R Z3094 u59 59),Z4007⟩,⟨(R u18 Z1087 18),Z2198,Z3506,Z4111⟩⟩,⟨⟨(R u15 Z308 15),Z1464,Z2525,Z3791⟩,⟨Z590,(R u34 Z1812 34),(R Z2802 u114 114),(R Z3918 u76 76)⟩,⟨(R u18 Z894 18),Z2029,(R u63 Z3235 63),(R Z4026 u87 87)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2240,Z3574,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4156 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1242,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3635⟩,⟨(R Z401 u104 104),(R u96 (R u95 Z1633 95) 96),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨Z678,Z1887,(R (R Z2933 u59 59) u61 61),(R Z3944 u91 91)⟩,⟨(R u18 Z971 18),Z2103,Z3341,(R Z4051 u93 93)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),(R u63 Z2385 63),Z3704⟩,⟨(R u65 Z441 65),(R u98 Z1739 98),(R (R Z2699 u114 114) u124 124),Z3868⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1938 98),Z2978,(R Z3984 u91 91)⟩,⟨Z1032,(R u98 Z2145 98),Z3462,Z4093⟩⟩,⟨⟨Z247,(R (R Z1367 u31 31) u59 59),Z2459,Z3759⟩,⟨(R u15 Z519 15),Z1789,Z2767,(R Z3901 u91 91)⟩,⟨(R u96 Z819 96),(R (R Z2010 u111 111) u119 119),Z3194,Z4011⟩,⟨(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3536,Z4115⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z628,(R u98 Z1829 98),Z2871,(R (R Z3923 u76 76) u91 91)⟩,⟨(R u82 Z906 82),Z2065,(R u63 Z3267 63),(R Z4031 u87 87)⟩,⟨Z1185,Z2254,Z3579,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4139 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1208 u32 32),Z2276,Z3593⟩,⟨(R u15 Z320 15),Z1509,Z2597,Z3808⟩,⟨(R u15 Z634 15),Z1862,(R Z2883 u55 55),(R Z3930 u76 76)⟩,⟨Z922,Z2080,Z3318,(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4161,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1260,Z2332,Z3644⟩,⟨Z406,(R u96 Z1646 96),Z2655,Z3848⟩,⟨(R Z720 u110 110),Z1898,Z2947,Z3952⟩,⟨(R u18 Z986 18),(R Z2114 u97 97),Z3397,(R Z4057 u93 93)⟩⟩,⟨⟨Z218,(R u82 Z1329 82),(R u63 Z2396 63),Z3721⟩,⟨(R u65 Z450 65),Z1763,(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨(R u15 Z778 15),Z1962,Z3001,Z3995⟩,⟨Z1044,Z2170,Z3488,Z4103⟩⟩,⟨⟨Z282,Z1404,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3764⟩,⟨(R u15 Z529 15),(R Z1795 u97 97),Z2783,Z3909⟩,⟨(R u18 (R u1 Z840 1) 18),Z2019,(R Z3201 u61 61),(R (R Z4017 u87 87) u91 91)⟩,⟨(R u82 Z1120 82),Z2228,Z3543,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1226 96),(R Z2297 u61 61),Z3598⟩,⟨Z353,(R u96 Z1538 96),(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨Z653,Z1874,(R (R Z2907 u119 119) u128 128),(R Z3935 u76 76)⟩,⟨Z935,Z2089,Z3325,(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4165 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2339,Z3670⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1668 1) 34),Z2670,Z3859⟩,⟨(R u15 Z725 15),Z1905,(R Z2963 u125 125),Z3957⟩,⟨(R u82 Z1009 82),(R u34 Z2122 34),Z3432,(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z231 65),Z1343,(R u63 (R u15 Z2402 15) 63),Z3737⟩,⟨Z491,Z1769,(R (R Z2748 u119 119) u125 125),Z3884⟩,⟨(R u15 Z784 15),(R Z1982 u55 55),(R (R Z3017 u114 114) u124 124),Z3999⟩,⟨(R u18 Z1077 18),(R Z2193 u59 59),Z3496,Z4108⟩⟩,⟨⟨(R Z298 u66 66),Z1452,Z2511,Z3784⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u34 Z1802 34),Z2793,Z3915⟩,⟨(R u82 (R u65 Z866 65) 82),Z2026,(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z4023 u87 87)⟩,⟨Z1135,Z2235,Z3553,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4153,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,Z2320,Z3620⟩,⟨Z377,(R u96 Z1542 96),(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R (R Z670 u79 79) u93 93),Z1881,Z2912,(R Z3939 u76 76)⟩,⟨Z953,Z2097,Z3335,(R Z4047 u91 91)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u18 Z1299 18),Z2344,Z3686⟩,⟨(R u1 Z426 1),(R u34 (R Z1729 u2 2) 34),Z2683,Z3863⟩,⟨(R u15 Z739 15),(R u34 Z1916 34),Z2968,(R Z3981 u87 87)⟩,⟨Z1023,(R u34 Z2134 34),Z3451,Z4081⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u31 31) u59 59),Z2453,Z3749⟩,⟨(R u15 Z513 15),Z1779,Z2755,Z3896⟩,⟨Z795,(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3095 u59 59),Z4008⟩,⟨(R u18 Z1089 18),Z2200,Z3517,(R Z4112 u124 124)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1469 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3793⟩,⟨Z618,(R u34 Z1815 34),(R Z2804 u114 114),(R Z3920 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2030,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4028 u87 87)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2241,Z3575,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4157,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1247,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3637⟩,⟨(R Z402 u104 104),(R u96 (R u95 Z1634 95) 96),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨Z690,Z1888,(R (R Z2934 u59 59) u61 61),(R Z3945 u93 93)⟩,⟨(R u18 Z972 18),Z2106,Z3343,(R Z4053 u93 93)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),(R u63 Z2388 63),Z3706⟩,⟨(R u65 Z443 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z3873⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1950 98),Z2990,(R Z3985 u93 93)⟩,⟨Z1037,(R u98 Z2151 98),Z3463,Z4095⟩⟩,⟨⟨Z249,Z1394,Z2460,Z3760⟩,⟨Z522,Z1790,Z2768,(R Z3902 u93 93)⟩,⟨(R u96 Z823 96),Z2013,Z3196,(R Z4013 u124 124)⟩,⟨(R u82 Z1108 82),(R (R Z2221 u111 111) u123 123),Z3538,Z4116⟩⟩,⟨⟨Z316,Z1500,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨(R u15 Z630 15),(R u98 Z1839 98),Z2872,(R (R Z3924 u76 76) u93 93)⟩,⟨(R u82 Z907 82),Z2067,(R u63 Z3269 63),(R (R Z4032 u87 87) u124 124)⟩,⟨Z1186,(R (R Z2272 u76 76) u124 124),Z3581,Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
